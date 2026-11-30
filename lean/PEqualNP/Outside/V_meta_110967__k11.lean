import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110967__k11_aux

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

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffff0000000000cc00000000000000ffffff0000000000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffff0000a0a00000c0c0000000000000ffff0000a0a00000c0c0000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffff00f000f000ccc0000000000000ffffff00f000f000ccc0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffff00f0a0f000ccc0000000000000ffffff00f0a0f000ccc0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(26, 58), (40, 104), (42, 58), (42, 106), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (72, 104), (74, 106), (80, 112), (82, 114), (88, 120), (90, 122), (96, 104), (96, 112), (98, 106), (98, 114)]
def r1sG : List Nat := [26, 40, 42, 42, 48, 50, 50, 56, 56, 72, 74, 80, 82, 88, 90, 96, 96, 98, 98]
def r2sG : List Nat := [58, 104, 58, 106, 112, 58, 114, 58, 120, 104, 106, 112, 114, 120, 122, 104, 112, 106, 114]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [107933370839144, 107967596357744]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505000000000505050500000000a0a00000a0a00000a0a00000a0a000140014001400140014001400140014020202020202020202020202020202025050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x781fe0f3e219e3f2a36ffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffaf3eab9ebf2a76fff5a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(21, 85), (22, 54), (23, 55), (23, 87), (38, 54), (39, 55), (48, 112), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (52, 54), (52, 116), (53, 55), (53, 117), (69, 85), (71, 87), (80, 112), (81, 85), (81, 113), (82, 114), (83, 87), (83, 115), (84, 85), (84, 116), (86, 87), (86, 118), (96, 112), (97, 113), (98, 114), (99, 115), (100, 116), (101, 117), (102, 118), (103, 119)]
def r1sG : List Nat := [21, 22, 23, 23, 38, 39, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 69, 71, 80, 81, 81, 82, 83, 83, 84, 84, 86, 86, 96, 97, 98, 99, 100, 101, 102, 103]
def r2sG : List Nat := [85, 54, 55, 87, 54, 55, 112, 113, 54, 114, 55, 115, 54, 116, 55, 117, 85, 87, 112, 85, 113, 114, 87, 115, 85, 116, 87, 118, 112, 113, 114, 115, 116, 117, 118, 119]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [91478899897968, 56175275372598, 91359108558933]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff000fff000ffcffcff0f03f03fccce20f3eaa0dbccadfffff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffab4fff6ffffffffff0f4bf53fccce25f3eaa5dbccadfffffaac9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (22, 54), (26, 58), (28, 92), (30, 62), (30, 94), (38, 54), (40, 104), (42, 58), (42, 106), (44, 108), (46, 62), (46, 110), (48, 112), (50, 54), (50, 58), (50, 114), (52, 54), (52, 116), (56, 58), (56, 120), (60, 62), (60, 124), (68, 76), (70, 78), (72, 76), (72, 104), (74, 78), (74, 106), (80, 112), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (96, 104), (96, 112), (98, 106), (98, 114), (100, 108), (100, 116), (102, 110), (102, 118)]
def r1sG : List Nat := [12, 14, 22, 26, 28, 30, 30, 38, 40, 42, 42, 44, 46, 46, 48, 50, 50, 50, 52, 52, 56, 56, 60, 60, 68, 70, 72, 72, 74, 74, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 96, 96, 98, 98, 100, 100, 102, 102]
def r2sG : List Nat := [76, 78, 54, 58, 92, 62, 94, 54, 104, 58, 106, 108, 62, 110, 112, 54, 58, 114, 54, 116, 58, 120, 62, 124, 76, 78, 76, 104, 78, 106, 112, 114, 92, 116, 94, 118, 92, 120, 94, 122, 104, 112, 106, 114, 108, 116, 110, 118]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [99085737947212, 112538183289960, 112348597219432, 97118643172940, 112408659381360, 55105944177718, 55105947716662, 55105880607802, 97015563710540, 81802789795404, 79354658189388]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 33
  | 6 => 122
  | 7 => 41
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf1f2a0efef7e9df6eb5e0004e60e0095d7c9d7e3cf48e038cc6dab4dcad836f1c9ce4990c230481ec0cd31f2ba8f1a43b73daa5d9d5f6d07859860976eda01276c39fe0a6987ec6e67e164d867b922fd515f8bf445a210e24570ca414411d1de3ff133ec3c67f9123b69e30b377d98551d6528c31a24ab2416c37c060bd0de4500ecc170
  | 6, 0 => 0x74da41bc74ad7cdb7220ee19721a0e6b718be26f70baa95f701639aa6ef070336cce5ea969a9113f67d0031b672c3e166554d61063a15aab5eb6f9ee5e9aa0925de930955ce13a7959c88df7567c2955556cd20e535ce4495204903b4c14425a4900c2cb47d0e34d449e8a5c447971ea427ffe9d4121a499408d27343f7a7d82365b989033afad74321fc6b1313480692f2285752e50f9522cc3c1982c0bc92f2a39445f29bc494728dd5a3c2743674326aee9de24ddc689233de51b20b6c2f51fd30ae51e7f40b41c041e2e1b5ec6e91756431313cdc372122e55110bd32a630bd0de450b71a2b9089e33210794ed700466d66f045555b7017a20cc0114de3f
  | 6, 1 => 0xff2151d9fdfd1678fb022fcefaa842a3f8bc6304f7de0a95f77c9c79f76ec4ddf61df846f5897ae1f14685faef1d8f74e9698713e6641d04e630d416e1c87bdce0379701db788d68d5a02b4fd53f521ed3864eabd37497c9d2fd3a71cd2c8fb8c7524398c5920f95c54ddd47b9965a73b73daa5db6213bcdb21df2a0affe837bae5a0ed7adb1ba19abe7c392abe60cd3a5fb77a3a4a4584aa419e321a408a560a37427fba17fd5a8990ca5d296eb5c21941b8130938cfe1e90e8d0e190c14e078876d89f8870eb7687a19852821fa3607bbcf7f879629832793f9b2578a8109f77c76deb7541fa40
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451abe7047f6afb03a38a95904f9a6db6515a17fd5a89f0900429eb586be9ea5623e9629d1cc91edaff88ed5037677c76deb743552236b3ea21163fab46e635d6ed160b05f564900c2cb45cf79b544996c484121a499408d2734407e18383b20f4e134e3af23313480692faee1db2ebb9d352cdfff61183a16db17d70c3014e06d24112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00880088008800880155540001555400015554000155540002aaaaaaa80000000222222220000000055555555000000005555555500000000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142aaa80002aaa8000222200000000000055555555555555550000000000000000
  | 0, 1 => 0xa0a0a0a0a0a0a0a0808080808080808000000000000000015555555555555556aaaaaaaa8282828000000000000000055550000000000005555000000000000aa00aa00a000a000aa00aa00a000a00111111111111111111111111111111112aaa80002aaa8000222200002222000000000000555555550000000055555555
  | 0, 2 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b555555554141414141414141414141400002aaa80002aaa8888aaaa8888aaaa80000000555555551111111155555555aaaaaaaa00000000888800000000000155540000000000011110000000000002aaaaaaaaaaaaaaaa22222220000000055555555000000000000000000000000
  | 0, 3 => 0xaaaaaa00aaaaaa0000000000000000015555540000000001555554000000000222200002222000022220000222200005550555050505050555055505050505000aa00aa00aa00aa00aa00aa00aa00ab55540001111000011110000111100002aaaaaaaaaaaaaaaa22200002222000055550000555500000000000000000000
  | 0, 4 => 0x8888000000000000888800000000000000015554000000000001555400000002aaa80002aaa80002aaa8000000000001111111111111111111111111111111188888888000000008888888800000001555555555555555555555554000000000002aaa80002aaa80002aaa80002aaad5555500000000005555000000000000
  | 0, 5 => 0x88888888aaaaaaaa88888888aaaaaaab11111111010101011111111101010102222222222220000222222222222000055555555000000005555000000000000aaaaaaaaaaaaaaaaaaaa0000aaaa000111115555111155551111555511115556222222222222222222200002222000055555555555555554444444444444444
  | 0, 6 => 0x22222222aaaaaaaa22222222aaaaaaab55555555555555555401540154015402a802a802a802a800000000000000000444440404444404044444040444440400000000000000000888888888888888954015401540154015401540000000002aaaaa802aaaaa802aaaaa802aaaaa8044404440444044404440444044404440
  | 0, 7 => 0xaaaa000088880000aaaa00008888000155540001555555555554000155555556aaaaaaaa82828282aaaaaaaa828282844444444440044004444444444004400aaaa0000a0a00000aaaa0000a0a0000155551111555511115555111155551112aa22aa22aa22aa22aa22aa22aa22aa244004400440044004400440044004400
  | 0, 8 => 0x22222222000000002222222200000001555555555555555444444444444444448888000088880000888800008888000550055000000000055005500000000008888888888888888888888880000000155555555111111115555555511111112aa22aa22aa22aa2222222222222222255000000550000005500000055000000
  | 0, 9 => 0x8888888888888888000000000000000000015555555555540001555555555556222220022222200222222002222220000000000000000001111111111111111aaaaaaaaaaaa0000aaaaaaaaaaaa000155555555540154015555555554015402aaaaa802aaaaa802aaa80002aaa800055550000550000005555000055000000
  | 0, 10 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a151515151515151515151515151515152aaaaaaaaaaaaaaaa82828282828282855555555550055000000000000000000aaaaaaaa88888888888888888888888955551111555511111111111111111112a802a802a802a802a8000002a80000011115555111155551111555511115555
  | 0, 11 => 0x55505550555055505550555055505550
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x180cb0a00a101822a0143030450028606089805080c11200a18182224143030a3c028e0c0c1055180c10a1aa0c105120146030414028c16085005060848800a181050e0143030414028406080805
  | 5, 0, 1 => 0x80c48f00a38203042541820a8402a006085005080c11d3ea781823a0142060e3c028304149005080848700a181852e01461c0628028406084805080849b00a10182340142030464c2840624b805
  | 5, 0, 2 => 0x60414d805
  | 6, 0, 0 => 0x10302141c03000818182540180040c0c12900c0020304a1080600103023a6c030008181824e018004060852600c0022506085006000030304140280080c11d420180040c0c10900c007040c0c12460018182462003000818182147d801e0c0c10a00c0110606085106
  | 6, 0, 1 => 0x18182482003000818182660180040cc810a00c002060608e80600382060428db0008c41823a0180060628b8800c002060609800600181825e20030008181825c0180040c0c12d00c0020604a0d8060010602146c03000cb01821401800e080c10a42c0022b06085186
  | 6, 0, 2 => 0x1810a3620030008301823a018004740c11d00c00206068cb806001033904e0030008181826e018003042908800c0020604a038060038206060853000819b0214d580040c2c10a00c0020304284806001030304d00300081818250018004180c10a00c0020c06093806
  | 6, 0, 3 => 0x108303048c03001c10603042980040c0c14100c00231800850060011f8304280300080c128120180047c0c10a00c01e8c06085006001060304a00300080c11d0061800e081818266c002060609e00600382060608eb000818182143580040c0c10500c0023b06085006
  | 6, 0, 4 => 0x1818214140304180c10a00d5c0060608e8800c00206060a300600103030514030008181961401800c060850020c002060690b8060010302466c0300180e2021401800406091a100c0020606a07806001030304440300081818286018006060850800c007040c0c1286
  | 6, 0, 5 => 0x1818250140300081812436018000080c10900a0258c0608500600103030464030008185173601804a0d1010a00c0020304910806003830304284300092418214018004900c10a00c00206060a3806001018a2e8403000c0c1281001800c060850800c0020606091806
  | 6, 0, 6 => 0x1035104280300080c10a42018006060918020c00206060a800600103033a5c03000818e03140180040c0c1289ec00203042a7006003820606091b00080851b420180040c0c14d00c002060609200600f8182142003000830182460180040c0c12f00c00206060a6006
  | 6, 0, 7 => 0x4180c12400c007040c0c51760010302146c0300081818215518004060952100c10303048c03570010303054c03000818182a40180040c0d41700c0020c0628b806
  | 7, 0, 0 => 0x3820606085304ae181821401c206075810a00e00206060940060010603042803040c0c10a4201e1040c0c10a00e88206060850070010303047403040c0c10a013dc206060852300e103030428d8070819c83042803840c0ea821401c0040c0c10a00c103030429c007
  | 7, 0, 1 => 0x818182140083840c0e2021401c206070010a00e00206060918060819b03042803840c0c10a0061e5040c0c10a00ef42060608500708186030428038474181821401c006060850800c103580608500708181821401ab8456181821401c2310c0c10a00e1030304292007
  | 7, 0, 2 => 0x2060428d80600101821484034b08181821401c0040c0c12400c1030304a05007081818214200380081818a2e0187040c0c10a00e103030428e807
  | 8, 0, 0 => 0x20606085006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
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
  | 0, 0 => 0xf03c00366a00ffc0ffc07cff000003b680ff0000ffff8000f03cf03f7bf00f03cc38f700ffc0038000ffffff000000
  | 0, 1 => 0xf00f030030e6000000ffffffff0f03000000000000ffc000000000f03f73ccccb203b6ee00ffc003806c00ffff00007f
  | 0, 2 => 0xff0fc33c708ff0f03cc38f7ff003ffc7f9300fffffc497fff0000038000000000038000ffffff03b680ff0000000000
  | 0, 3 => 0xfffc000000000000ffff0000cc8003806cf00f03fc3ff7ff0fc30fc08400cc8003806cffffff03806c00ffc0000000
  | 0, 4 => 0x38000ff0000003f8000ffc0ffc00033334dfc4911cc000003b680ffffffffff80ff003f003f83000000ffc000
  | 0, 5 => 0xccffff03b6ffcc0c0203b6e6cccc8003b6ecff0000ffc000ffffffffc07cffccbf03bfefccccb203806cffffff03b6ee
  | 0, 6 => 0x33fffffc497ffffffff03f7b00f03c000000c0cc8203b0ee00000003b6ee00f03cf03f0000fffcffff7fc0cc320036ee
  | 0, 7 => 0xcc80ffc06c00ffffffc07fff0f03fffff7ccc03003b6ea000f00ffc074ccfff2fff6feccfcbef3bfff00c03000366a
  | 0, 8 => 0x330000fc4900fffffffc4911003340fc4010000000f03f00ccccb203b680ffccb2ffffeeccfcbe03b6ee00f000f00078
  | 0, 9 => 0xccccb2000000ffffff003fff00ccb003b66e000000fc4911ffffc0fffffcfff03cfffffb00fffcffc07c00f000ffc078
  | 0, 10 => 0xf0ffc3fff8fffccfb3cfbeffffffffcc38f7fff03c000000ffccb203b6eeccfff203b6ee00f03cf00078ff337ffc7f93
  | 0, 11 => 0xf0ff3ffc3fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55f53ff13f7baaffc0ffd2fcffaae8ffffacffaae8ffffac55f53ff13f7bf05f17ccb8f7aaffc0ffd2fcffffffaa6d53
  | 0, 1 => 0xf05f17ccb8f70000005592acffffffaa6d53aaaac0ffd2ac55f53ff13f7bccccb257b6eeaaffc0ffd2fc005517000053
  | 0, 2 => 0xfa0e8334708ffffffeefdf755003f002d03005517000053ffaae8ffffacaaaac0ffd2acffffffffffffffaae8aa6d00
  | 0, 3 => 0xffffffaa6d53ffaae8ffffac88cc805792ecf5ff3ffdbfffaa0ac00ec084aaeec0ffd2ecffffffffffffaaffc0aa4050
  | 0, 4 => 0x8888805792ac550028002d00aaffc0ffd2fc33334da84911cc88a057b6acffffffffffff55003f002d03ffaae8ffffac
  | 0, 5 => 0xccddb757b6ffccccb257b6eecccca057b6ecffaae8ffffacffffffffffffddccbf57bfefccccb257b6eeffffffffffff
  | 0, 6 => 0x33775fa84953fffffffb7f7b55f53fa02d53c8cc9257b2ee0000005592ac55f53ff13f7bffffffffffffc4cc3255b6ee
  | 0, 7 => 0xaaeec0ffd2ecaaffd7ffd2ffffffffffffffccccb257b6eeaaffc0ffd2fceefff2fff6feddfdbff7bfff44c43251366a
  | 0, 8 => 0x332248a84900ffffffaa6d53223340a8401055a028f13f28ccccb257b6eeffeefaffffeeddfdbff7bfff00f500f11278
  | 0, 9 => 0xccccb202244255553f002d53ccccb257b6ee000000000000ffffe8fffffcffffffffffffffffffffffffaaffc0ffd2fc
  | 0, 10 => 0xfaffd7fffafffcdfb7dfbeffffffffeefdf7ffffffaa6d53ffeefaffffeeeefff2fff6fe55f53ff13f7b77337fa86d13
  | 0, 11 => 0xf5ff3ffdbfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 89 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 89 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 89 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 89 then wireAt i else 0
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
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdf64ab5bcf097fc5cbfa0de6c9dcc0d1b8444e32a44baa918d5c9d228329b9df7829dace6806fd8b4d2160bd1f376cbd14e06d24
  | 7, 0 => 0xffa47019ce6306498a8e20287d9312505f44859727880699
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
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 122 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 122 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 41 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 41 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (14, 78), (15, 79), (21, 85), (22, 54), (23, 55), (23, 87), (26, 58), (27, 59), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (38, 54), (39, 55), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 54), (52, 116), (53, 55), (53, 117), (56, 58), (56, 120), (57, 59), (57, 121), (60, 62), (60, 124), (61, 63), (61, 125), (68, 76), (69, 77), (69, 85), (70, 78), (71, 79), (71, 87), (72, 76), (72, 104), (73, 77), (73, 105), (74, 78), (74, 106), (75, 79), (75, 107), (80, 112), (81, 85), (81, 113), (82, 114), (83, 87), (83, 115), (84, 85), (84, 92), (84, 116), (86, 87), (86, 94), (86, 118), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 104), (96, 112), (97, 105), (97, 113), (98, 106), (98, 114), (99, 107), (99, 115), (100, 108), (100, 116), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119)]
def r1sG : List Nat := [12, 13, 14, 15, 21, 22, 23, 23, 26, 27, 28, 29, 30, 30, 31, 31, 38, 39, 40, 41, 42, 42, 43, 43, 44, 45, 46, 46, 47, 47, 48, 49, 50, 50, 50, 51, 51, 51, 52, 52, 53, 53, 56, 56, 57, 57, 60, 60, 61, 61, 68, 69, 69, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 80, 81, 81, 82, 83, 83, 84, 84, 84, 86, 86, 86, 88, 88, 89, 89, 90, 90, 91, 91, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103]
def r2sG : List Nat := [76, 77, 78, 79, 85, 54, 55, 87, 58, 59, 92, 93, 62, 94, 63, 95, 54, 55, 104, 105, 58, 106, 59, 107, 108, 109, 62, 110, 63, 111, 112, 113, 54, 58, 114, 55, 59, 115, 54, 116, 55, 117, 58, 120, 59, 121, 62, 124, 63, 125, 76, 77, 85, 78, 79, 87, 76, 104, 77, 105, 78, 106, 79, 107, 112, 85, 113, 114, 87, 115, 85, 92, 116, 87, 94, 118, 92, 120, 93, 121, 94, 122, 95, 123, 104, 112, 105, 113, 106, 114, 107, 115, 108, 116, 109, 117, 110, 118, 111, 119]
def mpG : Nat := 0xfffffffffffffffffffffffff
def pool6G : List Nat := [113452420591720, 56209767550006, 113383633734741, 97118660015948, 98119053686384, 113641989885032, 56278688091194, 100189561319509, 94816221746544, 113512482760816, 98119391000140, 56209687202874, 113641398942284, 98119053097576, 56209771088950, 91478899897968, 80698999977548, 94778576882742, 56278691892282, 56209769326646, 111313530534476, 99154474266956, 109243943636072, 113641986083944, 111434376826472, 112348614062440, 100318076811888, 113693529501772, 100189561385292]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 57
  | 6 => 717
  | 7 => 1929
  | 8 => 874
  | 9 => 47
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfeadac9bfe93ee8df9135cf9f141bfeeefb02311eda59010eb5d583fe8c30e76e7d1766ed3e8ff60ce795689ce52f7ebcaf298c3c9217d46c58e488cc05465c0bd5748edba7ef405b5d9cb3eadeb83ccaa98e822a206f17f9daad5c28f64c5898f507ee88a9298a0799f2a6f740e437672d58a026f6762d06b2a355d6a885e5468e94e0866bb999b61e30fb95f3ea11a5eceaa5b5c4669e154b3a7c549d6f9184924888d461bec083bd599563b99e4713788df933570aaaf2608404322ce7eb91e2bcfb21b977c5319a986fe123046720d08e39f07075b080662ce46037ce588036b6d45
  | 6, 0 => 0x13c0e4d51374966b130099d91251234a123a186111cc76e7114ac3581083c4f6105993cc1022cfcd0feea7f80fa90c9c0f7060980efdc3110e5ae9000e540c240e2f11280e254f010db15bcd0d86b5eb0d830e4a0d7d733a0d61fcdf0cf95e9b0ce0f8200ccbaa900ca0e32f0b52a1470b2f43620a37119a0a1ac7250a0a612c09bc7b340937657f08e56f4c0863b3ff08621c51082c068508175e02080250c207e340a007a236cc0666d209060a17c30600066c057abe38054c0eab04b3d5d60453b61d0452a9eb044f42d704382ea103eb20ac0393412f0368ccbd0352a35002c8a657022ffac60229d7b001c6b552017ffa8901219ede00e06de40075a900
  | 6, 1 => 0x29a9316528bbb523286af7382803cf4127ffb37b27d53f092754c4342706883e26fd19df26d2ae112613a92f260f10692608404325a2c5cf258e8d7424d7ae0a2419a73e240e4ea223f63e7d2340942822d5feb622cb418722a31fad21f8890d21f79a6621778ac8206e010520081c342006b8cc1ffcacb41fe5d1c41fd2eb0c1fc67da81f9c4af31f6dd6861f477a551ddcf91c1dcb8f361db284aa1d09f74b1ca7590f1c8bfb3f1c0fd4731bcd58601aedb80819fcef7619e6ffca19c29e851930adba19160a37188c4aed183178d0182ff2731817e2ee17f6bf5a17d11c95166e1c4716641f9a159935941554fb2a1517617f14820ea5147e7bdc13c2c3e9
  | 6, 2 => 0x3d42b13a3c4089f13c37503e3c279c9a3beb87583b24c8303b244fc43ada8e933abe2df43a7f17023a738c8e3a01d90439f300b639e5ff1839bcc432397204dc394d737339227dda37eb151b37be24273701c37136d8de7a36bbd33436ba265636b29630357f75bc3561095234a75fce33f2a2a6339fadf73341b13f331a16a132f7e86f32db236132c8daff32c2aacf329ed8aa3185c4933114d51630dc548930c8bddd30b7d43430812b5f303c93cf2f88399f2f5af4462efa79d32ed93d622ed337b12ea383e62e8517e42e4616412dda08b02db2f07e2d73933e2caf5ab22c81572b2c3c3c5f2c1c2a962bc16db22ac437452ab338072a768a0f2a6dbd5c
  | 6, 3 => 0x5557f1ea5516e4b554c984905465a7a854467af952152ad95204b99a51c0945b511ec49950e9eade50d02883500d6e104f8c93cc4f639cad4f6153f44f2c16544e6e19e94daf9b284da0abbb4ca32eac4c22cad74c17bdf54be03b904a60501d4a219f0048a5a7e4481a4f02480dfa6947f345094794f8b446e616ac46db48c546a2868946a1efa34657780c464fa9de45d08528449d3c8044691f004446232d441ee503440bb15b43ac03d6438f24ff438b21d74359a3fa43498eeb433ce21e433c19964335c69142f52d9342a065814256378b422a65954134636740948b89402e950c40036f8e3fdc1ef93f7828203f77e2873f1055763ec91d133e6b8123
  | 6, 4 => 0x6ddacbff6dc456df6d72a3796d6232f56cddb0c06ca0db456c07696c68e9569368c43d4668a447f8684d1b5467eb9d29676b1146674139a96714447b6706e77b66a95b50667359f6662c3f0b6629f37d66169b51660a52e6650919f164fa8ce464cb906364312949638c16d46387d899632e383e62aca871629d1c4361de0ed961d23eb761c5fb546158d84a6106a8056103bdf860af4232601723f25f3556a65f14af785ed28d295ebdd8595e29367e5dcae3885d9dceec5d99017d5d9535075d7594cb5cf89e7c5cccce245bde2c915bbc2a8f5b79c0fb5a92d83059fb851e594311d4591270ca5910660457d0492e570b4af656ec540f55f236df55db7061
  | 6, 5 => 0x845fa80983b488b3837db00083314b1e8320425b8278e2c48222dd7d821c0210815e3d2c815dfc68809f068a809a94ce809a8e32808804cb808213eb801d32548018a0d77ff2ef657f298cbe7ef10b317ec31f3f7e7b405a7e37a26a7e13e55c7def08397dd947b47d7eabc57c8dd37c7c8658237becda7a7b42b25d7ae8deec795e3f35794e095b78ec0041789afcba789ab80a786ede69783f90547810f791779fcce0778b966e76b1026a767c1b6876799b6a76434fab755107677480e0677457e8f473ae27f0739da2f872e5d07f72615131722364c8704caddc70360f0b7009635a6f8054d76f70a9216f60a7786f173d306ed358fc6e9cca9f6df61279
  | 6, 6 => 0x99e30c13999d70b7997f9881994c300d9946918898237543980424f297c67a0e9771d7559729eb039695474a967649b995b99a3395932e60955c523895144a9a94f68e2794e8becf94a8fbd9942b75b5941812cf9415bcee93d72b1b939a59ba925e7df8921fbd43921c562f914badec910f91e990c23d769067fabc8ffe7bde8f6d5fe38ebbb25c8ea839f18e0bffcd8dba5b838db7f61c8db5f20b8cf978fa8cdb9e198cb968068c242d618c0acbba8bc6cc1b8b719ef88b431d898af7b1db8adc82fb8a6a0d1b89e9d2bb89cc2abe896030c88914ae4d890e09fe888c6e2f87e8ffe28756b368871a7f8886d5005786c6cdb785b680a3852f5ed3848b60f7
  | 6, 7 => 0xb3fdb45fb39db57eb25f5b53b20ff1dab1f7233db1c02771b1bb3701b161aa75b12feba9b0f17dfab07f2873b06512e1afac2f24af913678af787dd1af7516bdaecc1225aeb91515ae8ea0a3adf4fb33adeaa298adc9c00cad6eb792acc76f19ab4b83faaae46116aada023baad9e5b4aa756b52a9f110cfa9a41493a98b1a52a95ff4d4a94d4d24a8e6bf46a89f4905a884bf74a801e1eca7dd6525a78cb4a7a7632794a718ec7ea5ef579ba5aa549da4d2a253a4814d76a459562da456d904a27f0320a26647dea1e032ffa11e41faa10388bfa0cfd32a9f09c8409ed582f29db9c79b9daad5c29d58d6f79d481ffd9c4f287c9bf917b99a25432399e6940a
  | 6, 8 => 0xcad52075ca16c6e9c98b5632c8e6795ac877cf12c846a082c7371555c6fd90e2c6f586c3c6ca78cfc6c3ad40c68764cac665e1dbc61909f5c6122b69c5c81a34c53e18ebc53ab1d7c5332fcec4543bbdc405e489c3ac47a0c34a0c9cc2944a6ac289b0abc24e5b1ac1dce9c1c193f02dc1598f7bc11ed75ac11a2c95c09f86a1c06bec02c067cfb8be425b0fbe1282e5bdfee0eebda09499bd941212bd4b0b7bbc933cc5bc653acabba7de4ebba7aac4bb746f17bb11429bbaf6e95dbabd21f8b971f973b96108cfb94b8a9eb9416276b9187551b89c1280b87e17cab78b7677b75c288eb71abd9fb6a0276eb5db8346b56ba925b5212f16b4d4b8f8b4afe402
  | 6, 9 => 0xe3ecf5b4e395de76e3320c1fe2a20c3fe2006013e1939420e14748cfe131d703e10368b7dfe23e31dfcfd47cdf97470bdf4548b4ddd96a42ddb01667dd6b39cbdd456a5ddcab9879dbd0d86adb942ffadb0c99badafb0c80daaf2c15d9f164cfd9ad4ee8d99c9720d997b2b9d980f7e7d955b80fd939d423d92d93ced9207a6fd9206c68d8df1580d8cc6918d7e044e1d7ddda9cd7dcddcdd7bf5b53d7ac53a9d7598b47d6f62e2ad68bc355d6172ef2d4ae5fa4d2e1e150d29a0bffd2412f50d2025e84d1e7a088d1da0012d16e0ef4d12d4ba0d096eaa4d07fd519d0072103cfd68892ce5f95a2ce32ed67cdecce90cd307db1ccbdd4a7cc3dc148cb22809a
  | 6, 10 => 0xfc2e69effbae7769fb91f791fb62a076fa7dbec0f9c0893ff9248fb0f90e04e8f8c7bd17f7c715d1f7be7622f7670794f7576656f7060f76f6d214dbf6aaa26ff65e8ad6f65ba720f628ce39f5fe8b4af5d78a13f57024ecf490ecd5f41f8141f3c813f1f38a47aaf3853c73f28e4b8ef2713393f246bf21f1efd621f1cfc59ef121a7c7f0fb4b96f00b98c9efced604eeffbcc9eec0c024edcda615ed9dd6f6ed30d502ed110df9ecce47d7eca4063aebba5f6feb6a032eeb071cfbeafb0c20ea0b880de9ee76b4e92a14cde9091393e895af48e87485d4e84a6a51e7923307e78d6598e76567aee704dad0e69a245be57a78cfe56e2516e546a007e4e29818
  | 6, 11 => 0xfffd3761ffdf1712ffa66391fe7e3586fde4b463fdb72b8dfda6466ffd3afebffd393e57fd261b6dfd110da5fc69ddf7fc491ef2
  | 7, 0 => 0x7689f950758499e074762560703f3cf06e6a5af06e6829306d8467d06ba9c48067e8d7006702c4b064b59730630f1ee05f64e7405b0d54a0593684105566afd053fd13905356f3f0531292b052a474c05018f9104e85f4804dec94f04c274a20481648f047e33be046c56c70453a716043be55e0409a9b20402218f03d8d98203b66013039d8bc8039ca40c0388305a037b898703747a5c031333420307533202ebaa3b02d6b59702bae01d02b988bc0285c8da02793894026d5df4024a685702225ac90217f6ea01f1b2f401d9bbc601844485017ffa890169a9a5014b17eb0104198300fd4d7500e3454100bd337000b040de00957acb008cadbf002734cd
  | 7, 1 => 0xfc21ad20f86a24a0f6354fd0f1eed950e9dc66a0e9ae28d0e6fa2b50e3a65150e2f11280e262e370e150fb00e02eb100dc3bf030d783e9d0d6560e50d5877940cf472090cd661dd0ca660d80c7697f70c451f2e0c0f1ef80beef12f0bd989630bb50b650bb16cc90badf30d0ba052fb0b9faaee0b600fe40b4e86960b37ca880b30fd1d0b1edaba0ac3c2f00a8910280a8682730a35e04f09e8b8d709e815d909cbe13e098feb92098f4acd09717e680935c21c090bc326089a90f10891d3ec085e96e2080ed28007f0224907ea080907dca6b807d0f22207cf8fa407c2820207bd204807b3f6a507acd14907ab2e39079d593f07986884079798d607778738
  | 7, 2 => 0x16c52c0a16aed34e16ac241d16a92634165ad6cc1656649f165248d91649e23116266467161db57d15e1007b158ea45c15809823157ca56d157447001536f5a01525436f1519bf4e150d896314e9bf2214d8bc5c14bc4ede1475d86e143cdd421422267f1404aaa313fc2c5113f7d32513f3707213e0ed7c13ce85ae13cca60e13a5ece613870ab213207f3a130c41561248e20b1247350612373fbc122a50761210122411fd0d5211ed677b119491301192bda411925abc11691162116246ed115dfbf9115b715011415eb6112d10cb111164b510d0e74110c2f50510c2cbfe1090d493107ee1451066cc861019c3b40ff81bd90fe508500fcbe2810fc78a69
  | 7, 3 => 0x214a7dcd2115402d20bfad6f20ae55402014f6c62006b8cc200418632003596b1fb56d7a1fa8382e1f732c101f5186ed1ed15e401e8c7a9c1e51f3791e294cbd1e22fe391e15127d1e01f7391df8bd821d74b63d1d3ebb101d3c2d0e1ced881a1cd1546f1cbc460c1c9de1971c9b82401c71e4881bfface31bf5e1041bb75dc71b72578c1b5a390f1b10e6f41aefe2661ad056141a8ed1bd1a8af6b41a3cd7d11a2c8aec19edad7f197640ee1939f47c19011df918b8204618a60c7a188ddd57188bb06218696a681815c0da17e67a6017e62cd317c643f817c27b8817bbf6e5179f56e0175e0d31174d79111749f11a1749637517219a4d170455be16d7bf32
  | 7, 4 => 0x28b5ac2028b2690128a985ec289969d02891d3652877ab412839bed82831dca6282aaa3b2822d25f27c49a3a27b7cc6d279ef905276f88492757f5d6274a69cf274327e326fafb2926f7941526d21f01268e3f46265e2540265d765726354cc32616ccf42604191425fe02b425f663cf25b64e9e259602d125771f2b251ff9a024a7126b248b05f6246cacb8245a8f772457c97324115f1d23daaaca23d66c0123a126b0237cdf75237c27332378220f231151c2230a28642304fb0d22fa8dcb22ee679722e09e9722cbbd5722c0e18222a62f72227eed5022776461226f8be6224850102239875a221de1df21d7fe3c21833ea12175bda52169b057214d4358
  | 7, 5 => 0x30e7574830dca34430c8bddd30c18748307643023063c9b73037f13330166e86300cc5472ff316df2fc6405a2fa1bc442f9746aa2f89be502f86f8c52f4f3ae72f3605002ee83a8a2ea2529b2e8517e42e5863012e5488252de1a7bd2dcabd7e2d920e5c2d651ec72d62ead42d3c4e342d13142b2cff58222cee09c62cdf62d82cc663a72cb24ee02c8ff57a2c8965cb2c32f72c2c2992942c09cb8b2bebff812bc18b0f2b895bc02b5f5dba2b51879f2ae907422adb17f52abb391d2a97ccdf2a96d1fd2a6230c02a23f4e02a23e5d32a1133ed29ffda8d29e3487529d8b8d129c92c4f299da084295b6156292cd8e7290b1ed128e7344628d8faf328ca9ea3
  | 7, 6 => 0x3af7f12a3ad32eb03ac8ab9f3ab1f0823a92b8423a7ddcbe3a7525353a6769953a12801f3a0ea20039fa21cc39f0f12a39c4b5a939c3ebeb3985848b3976a0a939732b50395d73d239227dda386bca8c386882fa3844886a38305384382d9bbf381e1c90380140bd37fc627936c2c61036b585e236b1bf2b365c1b0335fecd0835d323af35cc0ec6358fd562352a87163517220734fe19b334ecad9534b92a0c34a3e2ec346fc1b1341521d833a88a1d33a2557d3395f47a3394978f3315346132f7c6e732efd1de32dee43232bdc41632988ce5328181fc327dfa0532607e9c32385ea931fd01b231e7888831d1d33131400f6730fdd95130fdb59830e893b3
  | 7, 7 => 0x43a802d243929960439270b4438943f4436df6ca434e2aa443438258433bbc604301d3e242a4fdf2429a14d5428bfec1424d1e514234e402422a4e424207394041f094fa417d606e4159fa664159779941551bd74128b85840d2088b40bc82d540948b894080d43740777f6240763086406732c94055f5ed4019330d4004bf4d40036f8e3ffb2f713fb540213fa462ac3f8ec7693f0028873ed3e4373ec6da993ec585cf3ec2225c3ebec2ae3ebc699f3e4b1ee13dff59f23dfd546b3df1af803dd4e5803dc114fa3d6d90453d555ee63d45f12b3d459d153cdabede3ccca0023cbe34743c5d4d5b3c2e3a943c1464d73bc6ce883b24c8303b05962c3afaf719
  | 7, 8 => 0x4c83a5fa4c73c2354c4da15a4c37c6724c30b8a94be2eb4c4bd606374bc468224b526d134b4d97c54b4cf95b4abae5dc4a9762b84a50ca294a43093d4a3c54124a38a5ba4a1511f049dd75b7498c6bec496f69e7496e25374966a7df496638ed494dc8ea493c1125491384b748e36a4a4891a86948529733484b38dc48471d16483e998a4800f8fb47f4ffc147f1fd1f47d4fca947670017472df71a472c79c2471f10cd471a17ac46eb99b446dbfe3246c83990467018b6464fa9de4635974446343317461875a546168c2a45ca2a99455c8fcf45553f884539ae0844e90a1544c5664a44b6707344a32a5d449dfa5c446d3ac644418a064412fe8643c02be1
  | 7, 9 => 0x53fe502253d021ab53be1ef953b74a9a5392541d537e13f95374d844536a91e2535350b2533f520a530a146a52f9014652f73cc452f4068052f107c852a8546b529265b75283bea7527fbf77522f72ed5222e8755206c58151f3d5ae51bceae6514be8835149e0dc513ee1765124aa0051234980510e3f3a510ba27b50da350a50ba21e5508cb812505c8c79502950cc5025c54b5020cc435000f1064fdeef984fd735c54fabcb124f95f2914f9125224f7a0c0e4f69438b4e6507c84e53b6504e50438c4e1bd2254e04f6154dfdcfab4deb255e4db334394daf738d4d9b1f0e4d8ff10f4d7ce0cc4d6c88044d599d444d4045134d32f97f4cafc42b4c87408b
  | 7, 10 => 0x5b3c467f5b2f385c5b222ae95b21f82e5b128f205b0e71645b0364165af7b6775aed484b5aa9b1995a9addfb5a91ffb75a68c5775a5679105a18f8a05a170aed5a04736659c7dc1a59b96e7759809cae59775ad45973576b593190ac59091d7257efe95c5760a7835756bf36572a366257119e3056f9ffcb56e7dcee56e1778d56de90ba56d087e556c449e256bd3f8856bc9d1656bbf29756b5173b56b3e7e056996fef56875f76566de42456522feb5648d1e2563011c7562077c355e8acb955e5f96d559ae243556ef3b35566d9d9554729e85517ad0b5506e36754f1538154d1ee7f54c5c3a154b6764c54adaf955465cdfe5462dc165452cfc05410e65d
  | 7, 11 => 0x6566451d64f9180e64e4a61b642cf16c6403b6576401096263e67dd563d7187c63a10d95636865346358c3c363420ca263321bf2630a18df6309a56b62fa3f2962f2ad8e62f1ace062d50a1d626fbeda6204a61d61f1b53461c5fb5461b5ab20619fade6617bcd02616d90ec6026668c6008f1465fbf91bb5fa1511e5f57bf115f4c0a025f4173ee5f2c42f95ed566845ecd45525ea905645e6694185e5e39bd5e3f459e5de5ef405ddd22a35dc52a045dbf7c615d9a97c35d99017d5d8b50955d378f395d36b9835d2251fb5c6f06355c16ec3d5bf9ce315bf5f1cd5becf1e45be193a55bde2c915bc1c96e5bc0aead5bb5aa935bb272975b4549cd5b3fd6e4
  | 7, 12 => 0x7098fe7f708c04e070607915705a60a2703e3a6a7025bfe46fbcbc376f640dca6ed9ebf36ea0082d6e93a4626e6c0d696e62309d6dfd06016dd475796da1d0876d71e4736d46661a6d25bd346d0af16d6cf638bd6cf2899a6cae71b66c5f0b096c30ddd46c27a52b6c0e6cfc6bfb4b7e6bf1dd566bb242846b9c4fa86b828e3b6b7f01cc6b40a50a6b34f9f16b04b8c36b0090816af45aa56acac4746a5d6d8d69d17f0b69b8671f69944ca76983ba136983752669745b966931d89668f9e0c3687ffb5a6861f12767f8662167f50e07678286006770f1946747949566fc8cd366e94840669225b2666ff89a66411bde6622f0a9660d3eeb65f834e665cb6ba3
  | 7, 13 => 0x792340e37907e91678bfda4378a61c1078a16cad787729be78756459786ac26e783dceec781d3cfb778b966e77805b8c776d562d776b85a17767d49b7759196a7756b3d07747599877210dc97713c9a1770b5dba7708e95a76f2570576db9df976981fb576547652762ea21e76178cb075ab53c27570a54975517b82754e146e754b767574cdec9b74bd7c1774bbd4ba747c71d474679e54744c28c07438f9e2742bb307738729f873631c9173405c567318b35072e6cfca72bce2ca72b1571272562a0c721be5d971f0a60171bb686171b9222871afdf0e718fe5f47184b8e471483d0f713c407e711e87ac710571fe70ec57cc70d40c7e70cca95270bbaed6
  | 7, 14 => 0x81b98ef281a401858159c9f080e6c36080d2003980b9885780b062338090e31c806297bd802f8b5e802d20f9801ee4e37fbbfeb07f9eb9e17f9b87777f98942f7f9565377f480f877f34ac6f7f16c98d7f0181c57ee6df907ebd748f7eb7d2ea7eb5b3787ea358697e738c597e1cc0b37e0913087ddef6827d641c687d475ee27d3b79e17d2cd0197d2177ed7d1437bf7d13eaf27d0d2faf7cff4c067cbc19257ca344277c5e952b7c5a822b7c4a36d27c35fc257c1a49637c0960437c09507f7be6b32d7ba056887b7562417b6057077b4e07a07b3cfa317b35e3317b205a2c7acfe91f7ac5a4297a33cbf279f6d08479decae479c76d92796f77757966c62c
  | 7, 15 => 0x89517772893d7c9f8917dd3b8914ae4d88f0527d88de689b88d88a2d88b9864e8882b6378850a225884a06e7883da61f883a1e28881bae09880948ff87f5ddf087ef607b87e2d2c0878a31d4876cedde8761b756875cc5a7875bae168750cffc872c744a8703f69c86a4b7d6864c54538645f255861c2e0f85d6897c85cbc2f48592eb8c8550838c854dafc3852758b684a2a973848f9194847892e4845e76be840328a083fff40483e04d1683af0ef983ad5b258395fa12838fa9fc8319158282ee477482e3420f82cf094782c48793829bc4ac82943467828287ca827827158268524c8266625e82649a208215a08081e5b6b781ce267c81c5efae81c22b92
  | 7, 16 => 0x920fd1ec91e919b991d10b01919c81539162ab09914badec9148ac6d91451bdd913bc67191377975913362cd9127c9dc911aad1d9113a2ba910866ae90fb7e4b90faa97290f0952e90e37b61909417779066cae39063591e901edd428ff611ae8fe80ac78fd9e90b8f9cdb348f89be728f7a01798f6d02cd8f5a87fa8f1981a38f156fc48ebddac68e8552348e756af48e642d778e51afca8e48a71f8e3dd48c8e0bc07a8dc931fe8d581d288d5449188d32f1478d289ce68cd964bb8cafb00e8c5bedf68c0fcc978bbaf12b8ba885288ba4d5568b4773958b41456d8b00c48f8ad8f9228aa9e6148a3541e58a34159e8a2dc2648a2888ea89f3052f8995473f
  | 7, 17 => 0x9c9822559c8f50789c1426b59c0444fb9c01ffb49beccdd89bd8e9f99b92527f9b875ffd9b7673659b680f909b32743d9b11dea19b0e5f319abc16a09a9081629a8db0ae9a552cae9a383f6a9a36bbe999ec7ff499a96ef6999572f699890587997d5677997b0665994f053598f6b6c898deb09c98dcbe0e98cd05709898255398935c5e9886f9ef985e99ff984822e498237543981dae729810e8aa980233ce97c0d07d97b27a7e97202e2097161e8997047a5c96ffd3bf96f297ca96ec295d96e4dc7b96c3850396673857960ed426958a33a093da54a193cbe0d293c53f13937bc7e49329b4689327b4eb92f3344992cbdb9a926ace639267466c9221ab10
  | 7, 18 => 0xa3b43106a39daa41a378b4b9a36f254aa30fcab5a2ccd645a2c9a55ca28f9fb3a2754b28a26a4718a2352e79a1f04adca1d567b1a1d49452a1bba7cca1808c45a1805d3ea16e3d08a1237ddaa0f3fa00a0c97d86a0c6f477a0a7792fa0801229a0761805a06a69f0a03ce3bda010f3e09ff356169fd7c7a49fa5e79f9f73db939f7181e09f5f6e149f5e7f6d9f56dc099f3874cc9f22ad409f21c3309f1e984e9ecfa8da9e5494c79e40d3f99e1fb2219e176ecb9e0b91d79e0341399dede79d9ddb5bdd9dd8ccc79dd551979dbd96649dbc557a9d6834e89d5e80fc9d56dcac9d16fe069d1299bd9d0baa739cec36ec9cc21ccf9cb6c4159caf28c39ca40442
  | 7, 19 => 0xac82173dac65e7a8ac5bd2c7ac523555ac2d1129abf13d3aaba21d90ab739c09ab22fdfcaaaf3a22aaa477dfaa9420a4aa7b3ef3aa5056b2aa1d5a1ca9f54c86a9f31830a9c70475a9c19100a9be5ca7a9a41493a975b853a9430d46a92d13a9a8ea8d03a8cdcb30a8c8c70fa8c1ba51a8984b13a84c7657a830697da82b1c4ca7beda6da7be0285a792c213a75597eda7504c7ea74bab4ca71f4004a70604ffa6eefa16a6daaecca6b712faa6971700a66ecf14a64b2e81a626013ea5feb2c4a5ecd2b1a5e463b6a5df2d46a5702216a56f79faa5414124a52e01a8a4dddfcfa49e2640a49346cba46dff1ca401d783a3fbf24ea3f43a8ba3e62296a3d65963
  | 7, 20 => 0xb3dd09e5b3c51639b374fb76b34f9867b34a013ab32dd002b2e6f780b2e2f42eb2e1e5f0b2c32d25b2b46f47b2a6cd1cb28eac9cb2863780b20a6775b2050e1db1ea7882b1d0b474b1c24a7fb1935d20b12eba5eb11cd10cb11c225ab0eb5c7fb0e010e0b0de1c51b0b93c27b0a89646b089b59fb06b73f1b05e22f7b0420868b029b0deb01f7f16afe89d7eafcbf7edafa095e0af912070af750a15af52cb6aaedc33f9aecd5a69aeb5fa57aea20834ae96334eae536968ae42d19aadcaebecadbefb81adadf519ada54cd5ad3a037dad3007c6ad1786daad166f31acf5c393acef2883ace65a85ace5c93aacc4bd5cacbd1471ac9d4b7eac910fbfac8c4250
  | 7, 21 => 0xbb878fc6bb70eca8bb45ae94bb1884c3badbbb63bace1b3bbabd21f8baa00935ba2c554eba1b9cc9ba0d184db9526c5fb94cd0e8b9375b9fb9279b05b90d6fc7b908a40ab88b34cbb87796e4b846c6edb83e8df4b81ab809b7f81430b7da7195b7d46b43b7a1f54db77241e9b71603e4b710088cb6d3c6f3b6d3c395b6c626e1b6a0276eb6223002b5e996d6b5de2ff4b5d52153b5cf45d4b5b8f130b5aeb4a0b5ae0107b5a3ebc1b5a3bbd3b58e7cbeb55bb435b5582c3eb54488cab5371cfab530286ab525092eb51290e2b50de9bfb50cda0bb50ca888b50a61c8b4c80584b4a42333b48073d6b45d2689b44b4698b422b83bb40e8a33b4098ec8b3e83fc9
  | 7, 22 => 0xc313fc70c2dd21f4c2c02331c2ad4645c22a08b0c2222bbac219e298c1ef4465c1dcdf04c1ae50e5c17e92afc1609695c1206a73c11c134cc11b9b0fc0f11e14c0c99b53c0b3447cc0a6a639c09cab98c04b1454c047c27ec040602bbffec577bffe1095bfaf6f4bbf87f530bf83f7c1bf7ad17dbf40bc43bea32e35be7f2bcfbe14056cbdf90521bde9c8c3bddf0d69bda7aab1bd91c566bd8f8998bd8c5b1ebd816734bd3de92cbd339cbebcf52ed7bcdf0d27bcd3d575bcb8b0f6bcb49530bc93dd40bc8a20bebc6486b8bc464da1bc413329bc346a2ebc315068bc30021abc21c0afbc1730b5bbf0c0d5bbe8989fbbe2090bbbc864ccbbc3745abb9d1ea8
  | 7, 23 => 0xcb9fec7acb84bd7ecb761153cb6777e5cb37e1d1cb26e944cb241b8dcb214f4fcb1e4658cb0790c2cb03894ccad384d9ca8a5dd7ca413250c9f7080bc9e741a6c9ce92a1c95c4183c945605bc91b24fdc8c84686c8a88f48c893cc48c8135c00c811f812c80901c9c7e7b523c7c73524c7acca24c7778c84c6e5d93ac6e1bd74c6b7e4fdc696291bc67ed741c66feddcc62bb459c61e73d1c608ab1ac5b4b80ac56630fac55b8a50c55a2a10c55a2346c537b917c5321e52c53154c8c522a6e1c51f6e61c5186684c4fbddbbc4f17584c4a6e923c4a1cf13c4871c5dc47e3942c465a25dc43be9b6c4276e0ac3fe2697c3eb2f98c3e66229c3376a2fc3246cf4
  | 7, 24 => 0xd321735fd30e7a80d2ba8ec5d28a48fcd27dc9bcd275bea4d25ed2d9d25b286bd2514c02d240b5b8d2306997d2053240d202a09cd1f036bad1d9f268d1a91410d1a4b4c8d130158dd12462ecd10db601d1051a4fd0f91e54d0dc7e4fd0a2f2ecd045cd86d02833bad0100f4bcff07d63cfe00e55cfdc54c3cfcce651cfc95142cf8f7048cf765337cf422c17cf007eb0cefcf6b9ceb75b5dce9ae0cdce860bb7ce619ee1ce50cfe5ce35ee21ce2f878cce2a00c4ce26e691ce2061b1ce143b7dcdb5eb8acd745317cd679067cd2dcdf1cd20acdacd054cf1ccc78e7cccb0237dcc9b2567cc99620dcc8bc1fbcc669e25cc478247cbedf5bbcbc5e90bcbaf31f0
  | 7, 25 => 0xdb7056dcdb6cb036db66ce22db4abb3edb264698db123a4adb0f74bfdb0c99badae8fa02daaf2c15da35eb6eda1b7230d9ec8cf9d9c529f5d9b69e25d969bdaed9521e35d9214256d8fd48c5d8c02ba6d8b711f5d8b3a6c1d8726130d860e58bd8540ed5d80e85afd8034276d7fe70a0d7f3419cd7eff94dd7bd6d74d7b78622d7962b52d7626a25d72631afd7244ef1d71006a7d70bcc77d69cffafd682427ad633f60ad600ba5dd5fe0f03d5f63ab4d5e9451cd5badec4d5aab7c9d582a74bd54286e8d5411c2fd4e10269d486754ad4550fcad43ee6d4d42d09d5d40d082cd3e51f19d3e17c61d3d6489fd3c5372bd3bf3db6d39f0defd39c51fed3885ee8
  | 7, 26 => 0xe3d9d697e37f4679e35afae6e3351cc2e331f3dee30ddaa0e2f11c14e2a2270fe1e899f6e1db59c8e1d7d1d1e1923675e18d4dece13de105e11054a8e0f2fbdbe0e9f8b1e0d2f4d5e0951d45e08e32fbe02fe6a6e02ea024e01c9ac7e0183b01e0166d60dfe566cfdfda46e1dfc005fcdfbdcb45df9b9c36df669d13df3b8e03df3923bedf358e02df0681a5dedefa8adec6529ade8b973fde8a0d08de5a3219de50faa1de096a95ddf25f6fdde397fcddd8f71addbba01fddae5ff1dda7b50cdd456a5ddd455094dd17d239dd0b76a4dc9f5b07dc48edbadc40dd8fdc2f9540dc2a033fdc203b73dc198727dc18dad0dbfb299cdbef145fdbbbd8b2dbb721d9
  | 7, 27 => 0xed853575ed784389ed772186ed4a3ecaecdf4bdaecd3d17eecc76811eca9b022ec551445ec1a5c24ec0c0acfebfa5a3aebba5f6feb693e5beb477ce2eb1eb0d8eab89a10eab87239eab46117ea5ac554ea2a57a9ea010cc7e9f30323e9dfdecfe9d6bf0ce9d2a346e9d08f45e988f496e984d8d0e973ebefe96eb876e8f75c4ae8e2a852e8c6632fe8b96856e8a85c02e8a59ddce8975068e7d97a98e7d186bee7911db5e79054c9e78d6598e7889a4fe772088ce744fa7de72f4d8be7216365e668c321e6503b9ae6422b07e603d098e5ffc96de5fdd998e5d3c32de5abbc3ae592816be5714e56e4aba412e485ba91e4205b86e3fe676ce3f062c0e3e5fccb
  | 7, 28 => 0xf5cfbdb3f5c285e8f5aa601df590d538f54c801ef53ae9b1f4f61812f4dc82a0f4cad83af4959a9af494a606f48dc47df481db33f47d0dc4f47c8197f4752f4af44badfaf447d024f43e127df4216b0bf41f13f2f3e65ab9f3a93316f2f19ae5f29d48ebf2967310f273dbfef264f621f2536c16f2366f09f1ee5b8bf1e5d68df1b5788ff1abf26df19ff405f18c39b8f181afd9f180fe26f14bf770f10c4031f0e6f45bf0b3f493f0806e1df0759afdf05a6807f05630cdf042d506efeb3a30efd50b66ef63cd83ef564f34ef2bee39eefe3d26ee936416ee232b98ee0f2c2aedc8dd90edc280a3edc161b4edb5ee6dedb4ffc6edb1d2a7eda63b9ded8889f2
  | 7, 29 => 0xfdacc1effd9c6aa0fd84175bfd7f85defd59d46cfd393e57fcadcda0fc821ce0fc792c06fc6ebbb2fc6db308fc6a6169fc67ec09fc64b55cfc5fb3e8fc5978d2fc2a0446fbe22561fbc92630fbc6e395fb7aca63fb626c70fb5e3d05fb48fb2efb44f4a7fae590ccfaa06856fa88a085fa6d2ca9fa06cc4ff9f4b883f9dc8960f9bdfba6f9b12052f98c18b1f9807218f968ac25f8e71a77f8e643b8f8e60afef8e4b3acf8d54773f8b68fc1f8b26794f8aa079bf88171baf87c35dcf874c9fbf8633169f85763bff837bb85f7fd7f57f7d9c261f7bb82e7f7ae3510f7a0f4e2f77781f7f743ed7bf73aca35f72cb833f6c39d6ef6c0d7e3f6b5523af5ef30d3
  | 7, 30 => 0xff3a73d5fe2600bafe172c6afe05eb91fded103bfde20363fdce2f63fdc22a3efdb3b671
  | 8, 0 => 0x14e4c63814d87607144d75e4143b447a13e03d4013d5d67113b0aa6913741cbf13525e1412afea6012621fea12034bf411f56dd811a74fbc1134d98b10cf47f7100ddd37100673930f6354fd0f3fa5900ebc67fb0ea2ab780e6e27760e2f11280dadfa5a0c7be21b0c5d09e50c3965cf0c0d30c80bfe0a830b907baf0b0609310a944c7d0a7c280e0a1fa6d609de22d109362f25091c8009090539cd089092cb0833f08107d6e69c07a8ecb807778738072f7f9a0703f3cf06e1b5240630f1ee04d926380455b239039fa6b5030285c302c61e3b02b1e7b602364b0c02211b0c021425eb020738450163536b01203cb5011ae94c0067243900274461002734cd
  | 8, 1 => 0x2a134ad929cf964b299e18fb28e43b1e28d33cda28c93b4a28c7ba9328b34ca62877513827dc96a027b71d74279ef9052788a41f26bb185826516308264ef7d7263c19f42617efd52603f20d25cf8ed225b8ea7e25050bbd24b7414724adcced24582c8423d66c0123d4433c237cdf752337f35b223364cd21b11340211ed87820e76f1520d53b2f20d44a15209f67772073dbac1f1de2f31e7a9e281e4a28f41d6cc1251d29cf891cf51ab41ca7503e1c726da01c21cf931bcad3701b5611741b3c369e1ac0a6871a80a4a91a69146e19cec221191da05119056fde17beeb92179e92531795e8971783eafc175364fb168f19c115ecdf7b15c9f8f41526407d
  | 8, 2 => 0x3e70b6583d4653de3cecc7523c72e43a3c47a3c83b860e3b3b833cf43b6409d33ab90383394fb8b4392c4c5d3918c5e238bf936638b598033878e26b3842a06a382406ff379bce5137933a55377c809f3758d8c13740a3f836703f8936650291360b263135d682b2351f4ba534f2412834a6bbf3348ca9593464a5e43415ef4933af252d3380ffa73271372f326090e23209bee4316461b03158e5f730f8a76830ef0df92fed1c872f822b562efd20052eeb9d9e2ecb0af82e8161812e5ad0f42e33970b2de250752dc2dfc42d9095e52d8fa4172d85324f2d5db3a82d3767d92d137bb42c54b4db2c15bd4a2c07c3d52b61d0852b1fd4852a6571862a23fcd8
  | 8, 3 => 0x4f47666b4f402cf04ef8d9b44d2c78994d1f0d0a4c976bcf4c5c6bea4bda97b44bc883e84bb054c54b9cd3284b7de2204b68370a4b1a6c944a80849f4a3e124249d14abc4974c047493fdda948f2133348c49ed048812873485d335648262bfc47ddb821479eb2bf4750e8494747e7a84732c7a14729fcca4719203d46a00c7e467d24f3462e36a1454ab35b451c491b451304ac44a1f91244542e9c438943f4431145a4422334834210a9cf41ee016441bedf3841a5e610416b83fa41579f7d4129e34b41270551411db98440c24e1740bb7374404bf1993fb6052e3f6bf1183f4c73e93f3c68383f2f8ff33ed3e4373ebff62d3eb9d19d3ea9d6383e8e344a
  | 8, 4 => 0x5ffebdc45fe8db155fdbcaf95f4c0a025f42f66a5f2c42f95ed814615e9179445e76f40d5e46c38d5e39d9dc5e2929975e10b92b5df314645d85382e5d2251fb5d220a4f5cf92bd15cd9d4965ccd19515c83f2055c2d37a15c09abb45bc117205bbbe13e5b75e7395b4549cd5b104e755b03cc9f5b0107145ad63cb15abc8ed05a659f515a3189ca5a126cd75a04d7e259e3bf545985c23759809cae595bcad858afec955843cc145759a0dd56d70d6f56cab36256bc14ea5627727b555817c954faa4b654645100536d36bc53580fea52f4ce4052d7e4e852c743405288adbf5259d3f651e8ca4851b693ab5193eedc5184b1505148bef550a4bc874fd86023
  | 8, 5 => 0x7124643071219ea5710a5196709f29e0709007b3702538916ffb47d66fefbffa6e9f6f316deb298d6ddf9bf86ddf391b6dd68e346dc9ac696d7021b16ccba2d86c7230226c6fb5386be756ea6be59fe46bc50eb06ba28d866b6945db6aad1ab56a08f33d69f7689d69f4777369a020e96990f250698745fb694327da6921447668cac95766a00faf6633c4bb65c297b665a3f96a65a071736589e6d0655ad61765386bc5650d018564f44a9f648b31c764551b28640b0b216388f31c633cdcc7632f3cb562e4a824629d57ab6256236e6252acaa623d59bb61ea5a3f61c4ca0961ba2ea661aab76f619d587e6176ff93615cecf961437d3a610435b360de9ed7
  | 8, 6 => 0x805cdfa18028538a7f4e6f717ee6df907eb1fcf27e6dab6a7e66cd0b7e64327c7e439ce07e29b6107e29734e7dbe67387d7af2fe7caee35a7cacc4a47c9d6db97c6652a27c35fc257bf5a68f7be224367b71e4607b6994847b560a617b4f81ea7b34b1e67adff66a7a915ed17a8977857a7d51517a5260d57a4a86af7a0189a879fe75a079fcbc39796de2c778bbf1df789c2ad678684b4e781bbe8877e7dc9d77666fac7761408c7718055976f5200b769239d87656ba3b7610422375ae762f757993917546e97a74b531aa74a1af3c747c71d4744b2fc67432ac4a742490e1741e585273d6544573c806ee739aba4d72f0848b723112c271e3484c712eded3
  | 8, 7 => 0x925f47ca924c0e4492251e7691890b86913ca0a890f3b9b090bb5efa9073265d9016997d8fd5b8278f76f72b8ed83cbc8ebcff4e8e8a72468e51afca8e446f9c8e2a5d028dec59b18dbb17a38d7050208d6ad0bf8cf9d90f8cf5db518ca08ee28c2c63ac8bf9ac1f8bf8ef468bd5dd3d8b313f378af699a08a80765f8a59084f8a4cadd08a4c21108a31c0758a2c30a989e55ab889a28962890870db88895147887fc3178836d176878bfb77873abcfc873a781286f6d09986b12f5d869920c38679d8ee863e8dca862c0e7884a4eb09846c584a84554d6183f51b858379858d8335bccb82912c5381825f16817a4a49815e91d7814eb24380f8674380761e00
  | 8, 8 => 0xa2dc573ea2856c09a22ad984a1f93924a1227608a0cdf1f5a0580e3aa01ea3699fdffdca9fb759849eb37de09eb0b8559ea809f79e80c2f39e7fde839e57715f9ddc40279d99e6009d88b8ae9d7dd3be9d74f3089d5b548d9d4346a79d31aa1e9cf57c319c8471599c702a6a9c5450049c2db8489b2729919af4a6149ac5a49b9a24df759a1f04419a1ae87b99f3538199e605dd999d40fd99563c299953801d98ede3119856c76d98237543980b978697a08bf0973ed5bb971b78fa971576b396f806e596c7ac3d96bfd52d96598bf0961097e395dafd7595a5e4029570bdbb943c37c09403e07a93ef512a93ed392e936e5d7d92e0a5cc92b76c1d9292db56
  | 8, 9 => 0xb6b87180b6ad522db574d8fab4c678f3b3a73663b38bd90ab36f1e86b34f9867b3415c51b3294770b2f97e81b2eae545b2de2e72b2b08fa7b29d1a79b270e6dfb1c7f7b8b1b9b89cb1935d20b1835a13b12b8a76b0ba412eb074c118aea6f46eae97cbcaae5f719fae42d19aae0204a9adeac070adb40031ad59fbe6acf5c393ac857047aba938e9aba72f48ab8d39dcab5143c1ab31a285aaf8f363aae6729eaaab0016aa8f5ebaaa2928b5a9dcb0daa990779ba9167427a8cdcb30a8adeb37a8836763a87d0737a7b45779a7451c10a6ccf1cda6ca2c42a69ea38aa693bdeea6132c8fa5979a20a53e5d47a5131d6fa4dddfcfa3bc95ada390573ea35d48d6
  | 8, 10 => 0xcb56f0a8cb510693cb4a5d35caa8a944ca6f605dca247a61c9c2ec3ac9a9074bc95ae30ec954b4f9c93813c2c88e04d1c8056c20c7b2b977c78ef939c74fc98cc749d4ecc6d9260ec665ab70c57e8c6bc50d2899c4fea445c4c3a943c4852277c42f1e97c3b68ee5c39c7c4bc397ce49c3951c46c28f7a3bc25b793ec24a4dcbc23db30dc2054b3fc1c7c6d9c1162fb5c0b1d38bc068b8e9c01f313fbf604b5fbe9151c1bdfb7090bdadf2e6bd29a123bd0b56b6bcfc50b1bceb6dddbca76cc7bc61b383bc25a7b5bc234ea6bb57e24fbaf6b536ba7e2584ba6412eab9797ea2b94a71c2b8fca74cb8a6039ab87c35b6b7f3667ab7304f88b6ec6992b6e81122
  | 8, 11 => 0xdf7e4a35df632782df333469df3041e7deea97d0ded08536dd836026dd4e61d9dd2676c2dcdb46dbdcae7700dc3c4b8bdb9cc1d4db22e5a3db1011a3da67937eda3bba91da117184d980a4dad9572f2ed94878acd92f797bd8bf007fd8a058a1d76b586dd7575791d74a8cf3d744e4e4d7244ef1d64c5e49d6324223d5a17579d56e1b5dd553ab03d513ef94d4f48d21d4a2d4acd4950c5cd46d5c29d4289873d422d79ed3e96be5d3803890d303e22ad2ef3c3dd2e7ae7fd2cc32a8d220727dd18f0176d170931fd134612bd0a58c92cf7e006acf2a06eacf0f4546cee80324cee4c0d7cdfdc547cd94c6eecd1d64afccb1442ecbba9cc1cb9ed109cb82b72c
  | 8, 12 => 0xf2b86089f29d48ebf2355aabf2301733f1c5a5a3f1551f9cf10c4031f0ec9208f0ca0198f09436ceefd70c9eefbf048eefac982cefa22a00ef8f5aa1ef56e089ef463ff4eeeb9debee9ef714ee936416ee4e9137ee43f5cfed4cb68ced407379ec06ed34eb9a0147eb6e52dfeb693e5bea5ac554e9b0e5b2e9ac4e8ae945017fe8c6632fe8975068e87f2d23e86b9dcae857eb01e8083267e7a23e5ee7919837e6c9add1e6b6c017e60659a2e5e6e061e5ca1755e5b3348ae591dc4ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e43e99c8e3e7eb29e3db6be9e37423f2e2699555e267e2dce05891e7e0119ff1dffc3c88dff6d8e6dfdf8bdfdfae7212
  | 8, 13 => 0xff8781e4ff4ee851ff350b83fea82cddfe9888c1fe2600bafe1aa226fdf36a02fdcbb131fdae81a5fcfd74c7fc53be82fc481500fbfa4a8afbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfa8ae9a3fa3b72c5fa0434e2f9eda84ff9cf5244f98187cef9073b8ff8213c27f81e769cf7e6fda7f7705476f5fca222f5d284e5f5cfbdb3f589f083f54c801ef50052a3f4e5aef1f4d26aa8f43e127df43ab31cf3481209f2d80fa1
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2c2f82f95b777c4cfb398956eb34acaf8ac905a35aa83b7faaa17977990a7af9c904481bd867a875885e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d93785158a5a4a12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0cccccccc00000000cccccccc00000000fffffffff0f0f0f00000000000000000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffcccc000088880000ffff0000aaaa00000000000000000000
  | 0, 1 => 0xffff0000aaaa0000eeee0000aaaa0000ffffffff00000000cccccccc0000000000ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffffffffffffffffff0000aaaa0000cccc0000888800000000ffff5555ffff3333ffff7777ffffffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xffff0000ffaa0000cccc0000cc880000ff00ff00ff00ff00cc00cc0000000000f0f0f0f0f0f0f0f0c0c0c0c000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000ff00ff00ff00ff00cc00cc00cc00cc00cccc0000cccc0000cccc0000cccc0000ffffff00ffaaff000000000000000000
  | 0, 3 => 0xffffffff00000000cccc000000000000ffffff00ffffff0000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff0a0f0a00000000000000000ffff0000ffff0000cccc0000cccc0000ffffffffffaaffaa000000000000000000000000ffffffff33333333ffffffffffff0000aaaa0000ffff0000aaaa0000
  | 0, 4 => 0xffffff0000000000cccc000000000000ffffff00ffaaff00ff00ff00ff00ff00cccc000088880000cccc000088880000ffffff00ffffff00ff00ff00ff00ff00ffaaffaaffaaffaa0000000000000000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffff0000ffee0000cccc0000cccc0000
  | 0, 5 => 0xffffffffffffffffcccccccc00000000ffff0000ffff0000cccc000000000000ff00ff00ff00ff00cc000000cc000000f0f0f0f0f0f0f0f0c0c00000c0c00000ffff0000ffff00000000000000000000ffff0000ffaa0000ffee0000ffaa00000000ffff5555ffff0000ffff5555ffff00000000ffffffff00000000ffffffff
  | 0, 6 => 0xcccc000000000000cccc000000000000afafafafafafafafafafafafafafafaff0f0f0f0f0a0f0a0f0e0f0e0f0a0f0a0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffeeffeeffaaffaacccccccc00000000ffff0000aaaa0000cccc000000000000ffff0000ffaa0000ffff0000ffaa00000000ffff5555ffff1111ffff5555ffff
  | 0, 7 => 0xffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc0000000000555555553333333377777777ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffffaaaaaaaaff00ff00aa00aa00ccccccccccccccccccccccccccccccccff00ff00ff00ff000000000000000000
  | 0, 8 => 0xff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000ffffffffaaaaaaaacccccccc8888888833333333333333333333333333333333cc33cc33cc33cc33cc33cc33cc33cc33cccccccc88888888cccccccc88888888f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffff0000ffff0000ffcc0000ffcc0000
  | 0, 9 => 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffccffccffccffccccccccccccccccccffff0000faaa0000ffff0000faaa0000cccccccccc88cc88cccccccccc88cc88ffaaffaaffaaffaaffaaffaaffaaffaa0000ffff0000ffff3333ffff3333ffffffccff00ffccff00cccc0000cccc0000ffffffffffffffffff00ff00ff00ff00
  | 0, 10 => 0xff00ff00ff00ff00cc00cc00cc00cccccccccccccc0000cccccccccccc00000000ffff0000ffff0000ffff0000ffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc833333333cccccccc33333333ccccccccffffffffccccccccffffffffcccccccc
  | 0, 11 => 0xffffffff00000000ffccffcc00000000ffff0000ffff0000ccc00000ccc00000fffff0f0fffff0f0fcfcf0f0fcfcf0f0f0f00000f0f00000c0c00000c0c00000ffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000ffffffffffffffffcccccccccccccccc00000000555555550000000055555555
  | 0, 12 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000033333333aaaaaaaa33333333aaaaaaaaffff0000ffff0000ff000000ff000000ccccffffddddffffccccffffddddfffffaaafaaafaaafaaafaaafaaafaaafaaaf0e0f0e0f0a0f0a0f0e0f0e0f0a0f0a0eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa
  | 0, 13 => 0xccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0fff0fff0f0f0f0f00000000000000000cccccccccccccccccccccccc00000000ffffffff00000000ccc0ccc00000000000000000555555551111111155555555ffffffffffffffffffff0000ffff0000ffffcccceeeeccccffffcccceeeeccccfcfcfcfcfcfcfcfccccccccccccccccc
  | 0, 14 => 0xff00ff0000000000ff00ff000000000000000000ffffffff3333ffffffffffffccccffffccccffffccccffffccccfffffca8fca8fca8fca8fca8fca8fca8fca8c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fffffffff0f0f0f0fffffffff0f0f0f0ff00ff0000ff00ffff00ff0000ff00ffcccccccccc00cc00cccccccccc00cc00
  | 0, 15 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0ffffff00ffaaff00ffff0000aaaa000000ff00ff00ff00ff33ff33ff33ff33ffffff0000ffff0000cccc000088880000ffff0000eeee0000ffff0000eeee0000ffffffffaaaaaaaaeeeeeeeeaaaaaaaaffffffffaaaaaaaa0000000000000000ffffffffff00ff00ffffffffff00ff00
  | 1, 0 => 0xffff0000ffff0000cccc0000ccccffffff0000000000ffccff0000000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0fff0ff00ffa0ff00fff0ff00ffa0ff00ccccccccaaaaaaaaccccccccaaaaaaaaffff000000000000ffff000000000000ffaaffaaffaa0000ffaaffaaffaa0000ff00ff00aa00aa00ff00ff00aa00aa00
  | 1, 1 => 0xff000000ff000000ff000000ff000000ccccc0c0c8c8c0c0ccccc0c0c8c8c0c0ffaa0000ffaa0000ffaa0000ffaa0000ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc00000ffff0000ffffffffffffffffffffffffffffffffffffcccc0000cccc0000
  | 1, 2 => 0xffaaffaaffaaffaaeeaaeeaaeeaaeeaaf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0fffffffffaaafaaa0000000000000000ffff0000fcfc0000cccc0000cccc0000ff00ff00ff00ff00ff33ff33ff33ff33ffaaffaaffaaffaacc88cc88cc88cc88aaaaaaaaaaaaaaaafffffffffffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 1, 3 => 0xf0f0f000f0f0f000f0f0f000f0f0f000ffff0000ffff0000cccc0000ffff0000fff0fff0f0f0f0f0ccc0ccc0c0c0c0c033333333777777773333333377777777ff00ff00fa00fa00ff00ff00fa00fa003333cccc3333cccc3333cccc3333ccccff00ff00f000f000ff00ff00f000f000ffffcccceeeecccccccccccccccccccc
  | 1, 4 => 0xccccccccc8c8c8c8ccccccccc8c8c8c8ffffffffffaaffaaffeeffeeffaaffaaffff0000ffff00000000ffff0000ffffffffffffffffffff3333333333333333ffffff00ffaaff00ffffff00ffaaff00ffffff0000000000ffffff0000000000f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffffffaaaaaaaacccccccc00000000
  | 1, 5 => 0xffffffffeeeeeeeeccccccccccccccccffffffffffaaffaaff00ff00ff00ff00ffff0000aaaa0000ffff0000ffff0000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000fafafafaaaaaaaaaeaeaeaeaaaaaaaaaffff0000aaaa0000ffff000000000000ffffffff00000000ccccffff00000000
  | 1, 6 => 0xfffff0f0fafaf0f0fffff0f0fafaf0f0f0f00000a0a00000f0f00000a0a00000aaaaffffaaaaffffaaaaffffaaaafffffcfcfcfcfcfcfcfc0000000000000000fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000cccccccc55555555cccccccc55555555ccccccccffffffffccccccccffffffff
  | 1, 7 => 0xffaaffaa00000000ffaaffaa00000000ffff0000f0a00000ffff0000f0a000000f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cf0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0000000000550055ffffffffffffffffff00ff00ff00ff00ff00ff00cc00cc0033330000222200003333000022220000
  | 1, 8 => 0xffffffff00000000ffff000000000000ff00ff00ff00ff00ff00cc00ff00cc00fffffffff0a0f0a0fffffffff0a0f0a0ccff0000ccff0000cccc0000cccc0000fffffffff0f0f0f0ffffffff00000000ffffffffffffffffcccc000000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 1, 9 => 0xfff0fff0aaa0aaa0fff0fff0aaa0aaa0ffffffffffeeffeeccccccccccccccccf0f0f0f0f0f0f0f0f0f00000a0a00000ffffffffffffffffcccccccc88888888ffff0000eeaa0000ffff0000eeaa0000ffffff00aaaaaa00ffff0000aaaa000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f
  | 1, 10 => 0x3333000033330000333300003333000033333333222222223333333322222222ffffffffffffffffffffffff000000003333ffff3333ffff3333ffff3333ffffffffffaaffaaffaa0000000000000000ffffaaaaaaaaaaaaeeeeaaaaaaaaaaaaffffffffffffffffffff0000aaaa0000ffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 1, 11 => 0xff00ff00f000f000fc00fc00f000f000ffff0000ffff0000fcfc0000fcfc0000f0f0f0f0a0a0a0a0e0e0e0e0a0a0a0a0aaaaffffaaaaffffbbbbffffbbbbffffaaaaaaaaaaaaaaaaccccccccccccccccff00ff00ff00ff00ff00ff00aa00aa0000000000ffffffffffffffffffffffffffffffff00000000ffffcccc00000000
  | 1, 12 => 0xffffffff00000000ffffffff0000ffffffff00000000fcfcfcfc00000000ff00ff00ff00ff00ff000000aa00000000550055005500550055005500550055aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffffaaffaaffffffffffaaffaafffffffff0f0f0f0fcfcfcfcf0f0f0f0f0f0f0f000000000c0c0c0c000000000
  | 1, 13 => 0xffaaffaaaaaaaaaaeeaaeeaaaaaaaaaaffff0000ffff0000cccc0000cc000000000000ff000000fffffffffffffffffff0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0cc88cc88cc88cc88cc88cc88cc88cc88cccccc00cc88cc00cccccc00cc88cc00f0f00000f0f00000f0f00000f0f00000fffff0f0fffff0f0ccccc0c0ccccc0c0
  | 1, 14 => 0xfafafafaaaaaaaaafafafafaaaaaaaaaff000000aa000000ff000000aa000000fcfcfcfcf0f0f0f0cccccccc00000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffccccaaaa8888cccccccc88888888cccc3333cccc3333cccc3333cccc3333fffffffffafafafa0000000000000000ffffffffaaaaaaaacccc000088880000
  | 1, 15 => 0xffff000000000000cccc000000000000ffff0000ffff0000ffff0000cccc0000ffffffffff00ff00ffccffccff00ff00ff00ff0000000000cc00cc00000000000000000000000000ccccccccccccccccffffffcc00000000cccccccc00000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaacccccccccccccccccccc000088880000
  | 2, 0 => 0xffffffffccccccccccccccccccccccccffffffffffff0000cccccccccccc0000cccccccccccc8888cccccccccccc8888cccccccccccccccccccc0000cccc00003333ffff7777ffff3333ffff7777fffff0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffffffffffff0000ffffccccffff0000
  | 2, 1 => 0xffffff00aaaaaa00ffffff00aaaaaa00ffffccccffffccccccccccccccccccccffffff0000000000ffff000000000000f0f0f000f0f0f000f0f00000f0f00000ffffffff00000000ffffffff33333333ffff0000aaaa0000aaaa0000aaaa000033333333000000003333333300000000ffff0000f0f00000fcfc0000f0f00000
  | 2, 2 => 0xfff0fff000000000fff0fff000000000fffffffff0f0f0f0ccccccccc0c0c0c0ffffff00ffffff00cccccc00cccccc00ffffffffff00ff00cccccccccc00cc00ffffffffffff0000ffffffffcccc0000ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00cccc0000cccc0000cccccccccccccccc0000000000000000
  | 2, 3 => 0xccccccccddddddddccccccccddddddddffff0000eeee0000cccc0000cccc0000fcfcfcfca8a8a8a8cccccccc88888888ffff0000f0f00000cccc0000c0c00000cccccccccccccccc3333333333333333ffff0000ffaa0000ffff0000aaaa0000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3f0f0f000f0a0f000f0f0f000f0a0f000
  | 2, 4 => 0x3333333333333333ccccccccccccccccfffff0f0fffff0f0fffff0f0fffff0f0ffffff00ffffff00ffccff00ffccff00ff000000ff000000cc000000cc0000000000ffff0000ffff3333ffffffffffffff00ff00ff00ff0000ff00ff00ff00ffffffff0000000000cccccc0000000000ffffffff00000000f0f0f0f000000000
  | 2, 5 => 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f00000000ffffffff00000000ccccccccffffffccffffffcc0000000000000000ffaaaaaaffaaaaaaeeaaaaaaeeaaaaaacccc0000cc880000cccc0000cc880000ffff0000ffff0000ffff3333ffff3333cccccccc33333333cccccccc33333333ffaa0000ffaa0000cc880000cc880000
  | 2, 6 => 0xf0f0f000f0f0f000f0c0f000f0c0f0000000ffff0055ffff0000ffff0055ffffffffffffffaaffaaffffffff0000000000000000000000003333ffff3333ffffeeeeeeeeaaaaaaaa0000000000000000ffffaaaaaaaaaaaacccc888888888888ffffffff00000000cccccc000000000000000000000000003333333333333333
  | 2, 7 => 0xf0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0ffffff00ffffff00ffff0000ffff0000ffffffffaaaaaaaaf0f0f0f0a0a0a0a0cccccccccccccccccccccccc88888888ffffffff0000000000000000ffffffffffffffffaaaaaaaaeeeeaaaaaaaaaaaafff0fff0f0f0f0f0fcf0fcf0f0f0f0f0ffffffffffaaffaacccccccccc88cc88
  | 2, 8 => 0xffff0000ffffffff0000ffff0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffaa0000ffffffffffaa0000ffffccccaaaa8888ffffccccaaaa8888cccccc00cccccc00cccccc00cccccc0033333333ffffffff33333333ffffffffff0000ffff0000ffff0000ffff0000ffffff0000ffff0000cccc0000c0c00000
  | 2, 9 => 0xffffffffffff0000ffffffffffff0000cccccc00cccccc00cccc0000cccc0000000000000000000033333333ffffffffffffffffaaaaaaaa3333333322222222fff0fff0fff0fff0ccc0ccc0ccc0ccc0ffff0000ffaa0000ffff000000000000ffffffaa00000000ffffffaa00000000ffffffff00000000ccccc0c000000000
  | 2, 10 => 0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeecccccccccccccccccccc000000000000eeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaafaf0000afaf0000afaf0000afaf0000cccccccccccccccccccccc00cccccc00cccc0000ffff0000cccc0000ffff0000a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffccffccffccffcc0000000000000000
  | 2, 11 => 0xffffcc00ffffcc00ffffcc00ffffcc00ffffffff00000000ffffffff0000fffffff00000fff00000fff00000fff00000ffffffffffffcccccccccccccccccccc00ff000000ff000000ff000000ff0000aaaa0000aaaa0000ffff0000ffff0000fffffffffafafafafffffffffafafafaffff0000ffff5555ffff0000ffff5555
  | 2, 12 => 0xffffffff0000f0f0ffffffff0000f0f0aaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafaffffffafaaaaaaaaafffffafaaaaaaaaaccccffccccccffccccccffccccccffccffffffffffffffffcccccc00cccccc00ffffff00ff00ff00ffffff00ff00ff00
  | 2, 13 => 0xeeeeeeeeeeaaeeaaeeeeeeeeeeaaeeaa0000000055555555ffffffffffffffffffcc0000ffcc0000cccc0000cccc0000ffff0000ffff0000ffffffffffffffffffffffffffffffffccccccccffffffffffffffccffffffccccccccccccccccccccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffff
  | 2, 14 => 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0afafafafafafafaf0000000000000000ffffccccffffccccffffccccffffcccc333333333333333333333333ffffffffeeaaeeaaeeaaeeaa0000000000000000ccccffff0000ffffccccffff0000ffffbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaffff0000cccc0000cccc0000cccc0000
  | 2, 15 => 0xffffffcc00000000ffffffcc00000000ccc0cc00ccc0cc00ccc0cc00ccc0cc00eaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaa0000cccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaffffffffffffffffffffffffaaaaaaaaffff0000ffffff00ffff0000ffffff00
  | 3, 0 => 0x33333333333333333333ffff3333fffffcfcf0f0fcfcf0f0cccc0000cccc0000cccc888888888888cccc888888888888fffffffffffff0f00000000000000000ffffffffaaaaaaaaffaaffaaaaaaaaaacccc0000c0c00000cccc0000c0c00000ffffffff000000003333333300000000ffffffffffffffffffff000000000000
  | 3, 1 => 0x3030303030303033333333333333333cccc0000cc000000cccc0000cc000000fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffccffccff00ff00cccccccc00000000ffffffff00000000ffffff0000000000f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0fcfcfcfca8a8a8a8fcfcfcfca8a8a8a80000000000000000fffffffff0f0f0f0
  | 3, 2 => 0xffaaffaaffaaffaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaac0c0c0c0c0c0c0c0ccccccccccccccccf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffaaaaaaaaaaaa00000000000000008888888888888888cccccccccccccccc
  | 3, 3 => 0xfffffffffffffffffcfcfcfcfcfcfcfccfcfcfcfcfcfcfcfcccccccccccccccccccccc0000000000cccccc0000000000cccc0000ffffffffcccc0000ffffffffffffffffeeaaeeaaffffffffeeaaeeaaf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ccccccccc000c000ccccccccc000c000
  | 3, 4 => 0xf0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ff33ff33ff33ff33333333333333333333333030333330303333303033333030ccccc0c0ccccc0c0cccc0000cccc0000ffffccccffffcccc0000000000000000ffccffccff00ff00ffccffccff00ff00cc00cc0000000000cc00cc0000000000
  | 3, 5 => 0xccccccccc0c0c0c0cccccccc00000000ffffffffffffffffffffccccffffcccc000000000000000000ff00ff00ff00ffccccccc0ccccccc0ccccccc0ccccccc0ffffffffffffffff3333ffff3333ffffccccccccccccccccccc0ccc0ccc0ccc0fcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0cccccccc00000000cccccccccccccccc
  | 3, 6 => 0xffffffff333333333333333333333333f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030ffeeffeeffaaffaaffeeffeeffaaffaaf3f3f3f3f3f3f3f33333333333333333ccccccccccccccccccccccccc0c0c0c0cccc0000cccc00000000000000000000ffffffffffffffffffffffffcccccccc
  | 3, 7 => 0xcccccccc00000000cccc000000000000ffffcccc00000000cccccccc000000000000ffff0000ffff0000000000000000ff00ff00ff00ff00fff0fff0fff0fff011551155115511551155115511551155aaffaaffaaaaaaaaaaffaaffaaaaaaaaffffffff00000000ff00ff000000000000000000ffffffff0000ffffffffffff
  | 3, 8 => 0xeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaffffffffcc00cc00ffffffffcc00cc0003030303030303030303030303030303ffaaffffffaaffffffaaffffffaaffff00000000000000003333000033330000ccccccccccccccccccccffffccccffffccccc000ccccc000ccccc000ccccc00000550055005500555555555555555555
  | 3, 9 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffffffffffffccccccccc0c0c0c0ffff0000ffff0f0fffff0000ffff0f0f000000000f0f0f0f0f0f0f0f0f0f0f0fffff0000fafa0000ffff0000fafa0000aaaaffffaaaaffff000000000000000000000000ffffffff00000000ffff00003333333333ff33ff3333333333ff33ff
  | 3, 10 => 0xffaa0000ffaa00000000000000000000fffffffff000f000fffffffff000f000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaffffffffffffffffffccffccffccffccccccccccccccc0c0ccccccccccccc0c00000000000000000cccc0000cccc0000
  | 3, 11 => 0xffffccccffff0000cccccccc00000000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccffffff0000fff00000ffff0000fff00000cccccfcfcccccfcfcccccfcfcccccfcfcccc0000cccc0000cccc000000000000ffffffaaaaaaaaaaffffffaaaaaaaaaa
  | 3, 12 => 0xffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeccccccccccccccccffffffff00000000ffffffffffffffffccccffffccccffffccccccccccccccccfffffff000000000fffffff000000000ccffccffccffccffcccccccccccccccc00000000555555555555555555555555ccccffff00000000ccccffff00000000
  | 3, 13 => 0xffffffff0000000000000000fcfc0000fcfc0000cccc0000cccc0000ffff0000ffff0000ffff0000f0f00000fcfcfcfc00000000cccccccc00000000ffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaaffffccccffff0000ffffccccffff000000003333000033330000333300003333
  | 3, 14 => 0xaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00ff55ff55ff00ff00ff55ff553333ffff000000003333ffff00000000ccccffffccccccccccccffffccccccccccccc0c000000000ccccc0c0000000003333333333333333ffffffffffffffff00555555005555550055555500555555fffffffff0f00000fffffffff0f00000
  | 3, 15 => 0xc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0ccccffffffffffffccccffffffffffffccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000ccccffffffaaffffffaa000000000000000033333300333333003333330033333300
  | 4, 0 => 0xffffffccffffffccffffffccffffffccff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300ffffffffaaaaaaaaffffaaaaaaaaaaaa00ff00ff00aa00aa00ff00ff00aa00aafcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0aaaaaaaaaaaaaaaaffffaaaaffffaaaacc00cc00cc00cc00cccccccccccccccc
  | 4, 1 => 0xffffffffffaaffaaaaaaaaaaaaaaaaaaffff3333ffff3333ffff3333ffff3333fcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0ccc0ccc000000000ccc0ccc000000000eeaa0000eeaa0000eeaa0000eeaa0000ffeeffeeaaaaaaaaffeeffeeaaaaaaaaffffffaaffffffaaffffffaaffffffaa333333333333ffff333333333333ffff
  | 4, 2 => 0xffff0000ffff0000ffff0000aaaa0000ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffff0000ffff00003333000033330000cccc0000cccccccccccc0000ccccccccf0f0f0f0f0f0f0f0fff0fff0fff0fff0cccccccccccccc00cccccccccccccc00afafafafaaaaaaaaafafafafaaaaaaaa
  | 4, 3 => 0xfffff000fffff000fffff000fffff000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0cccc0000cccc0000cccccccccccccccc000000000000000000000000ffffffffcccccc00cccc0000cccccc00cccc0000ffff0000ffff0000ffff0000ff000000
  | 4, 4 => 0xfffafffaaaaaaaaafffafffaaaaaaaaa11111111555555551111111155555555333300000000000033330000000000003333333333333333333300003333000000000f0f00000f0f00000f0f00000f0ffffafffaffaaffaafffafffaffaaffaaaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00
  | 4, 5 => 0xffffffffffffffffccc0ccc0ccc0ccc0ffaaffaaaaaaaaaa0000000000000000ffffffff33333333ffffffff33333333ffffffffffaaffaaffffffffaaaaaaaafcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0c0c0c0c000000000c0c0c0c0000000000000ffff0000f0f00000ffff0000f0f0eeee0000aaaa0000eeee0000aaaa0000
  | 4, 6 => 0xffffffaaffaaffaaffffffaaffaaffaaffffffffffffffff000000ff000000ffcccccccccccc0000cccc0000cccc0000cccccccccccccccccccccccccc00cc00ccccccccfcfcfcfcccccccccfcfcfcfcffffffff000000ffffffffff000000ff00003333000033333333333333333333ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 4, 7 => 0xffaa0000ffaa0000aaaa0000aaaa0000fffffcfcfffffcfcccccccccccccccccfffcfffcfffcfffcccccccccccccccccf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0cccccc00cc00cc00cccccc00cc00cc000000000000000000ffff0000ffff00000000000000000000cccccccc00000000ffffffffaaaaffffffffffffaaaaffff
  | 4, 8 => 0xf0f00000f0f0f0f0f0f00000f0f0f0f0fff0fff0ffa0ffa0fff0fff0ffa0ffa0aaafaaafaaafaaafaaafaaafaaafaaafffffffffffffffffcccccccccc00cc00f0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffff0000ffff0000ffff0000ffffff00ffff0000ffffff00ffff000000330033003300333333333333333333
  | 4, 9 => 0xffff0000fcfc0000ffff0000fcfc0000000000000f0f0f0f000000000f0f0f0fffffccccffffccccffff0000ffff0000ffffffffcccc0000ffffffffcccc0000aaaaaaaaaaaaaaaafafafafafafafafa00000000ffaaffaa00000000ffaaffaaffff0000ffff0000f0f00000f0f00000fffffffffcfcfcfccccccccccccccccc
  | 4, 10 => 0xffffffffffaaaaaaffffffffffaaaaaa00000000000000003333333300000000ff00ffffff00ffff0000ffff0000ffff0055ffff0055ffff0055ffff0055ffffffffffffffaaffaaffaaffaaffaaffaaffffffffffffffff000000000f0f0f0f0000ffff0000ffff0000ffffffffffffffff0000ffff0000ffff0000ffffffff
  | 4, 11 => 0xffffffffeeeeeeeeffffffffeeeeeeeeffccffcc00000000cccccccc00000000aaaaffffaaaaffffaaaaaaaaaaaaaaaa0055000000550000005500000055000033333333330033003333333333003300fffffffffff0fff0000000000000000000550055005500550000000000000000ffffffffcccccccc0000000000000000
  | 4, 12 => 0xfefefefeaaaaaaaafefefefeaaaaaaaaffffffff00000000fffff0f000000000ffffffffffffffff3333000033330000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae00ff00ff00f000f000ff00ff00f000f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0ffffffffffffffff33333333ffffffff00330033003300330033003300330033
  | 4, 13 => 0xcccccccccfcfcfcfcccccccccfcfcfcfffffffffffffffffccccffffccccffff00000000555555550000000000000000000f000f0f0f0f0f000f000f0f0f0f0fffffffffc0c0c0c0ffffffffc0c0c0c00000ffff0000aaaa0000ffff0000aaaaaaaafafaaaaafafaaaaafafaaaaafafa00000000005500550000000000550055
  | 4, 14 => 0xfffff0f0aaaaa0a0fffff0f0aaaaa0a0f0f0fffff0f0f0f0f0f0fffff0f0f0f0cccccccccccc0000cccccccc00000000ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0ccccccccccc0ccc0ccccccccccc0ccc00055005500550055ffffffffffffffffffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffaaaaffaaaaaaffffaaaaffaaaaaa
  | 4, 15 => 0xafaaafaaafaaafaaafaaafaaafaaafaa000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffffffaaffaaffaaffaaf0a0f0a0f0a0f0a0e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0cccccccc000000000000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaa00000000cccccccccccccccccccccccc
  | 5, 0 => 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaaccccccccc0c00000ccccccccc0c000003333ffffffffffff3333ffffffffffffffffffffffffffffffaaffaaffaaffaa00000000ffffff0000000000ffffff00ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c000000000555500000000000055550000cccccccccc000000cccccccccc000000
  | 5, 1 => 0xccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffff000000ff000000ff0000ffff0000ffffffaa0000aaaa0000ffaa0000aaaa0000fff0ff00fff0ff00fff0ff00fff0ff00ffffffffffccffccccccccccccccccccfffffff0fffffff00000000000000000ccccc0c0cccc0000ccccc0c0cccc0000
  | 5, 2 => 0xffaaffaaffaaffaaffaaffaa00000000ffff3333ffff33333333333333333333000f000f000f000f000f000f000f000fccccccccccccccccccccc0c0ccccc0c0ff00ff00ff00ff00ff00ff00fffffffffffffffffaaafaaafffffffffaaafaaaff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 5, 3 => 0xffffffffaaaaaaaaffff0000aaaa0000ffff3300ffff3300ffff3300ffff330000000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000ffffffffff000000ffffffffff00005555555555550000555555555555
  | 5, 4 => 0xccccccccccccffffccccccccccccffffffccff00ffccff00ffccff00ffccff00fffffffffcfcfcfc0000000000000000eeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaa333333333f3f3f3f333333333f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffff0000000000000000000000550055555555550055005555555555
  | 5, 5 => 0xf0f0f0f0f0f0f0f33333f3f33333f3f33333f3f33333f3fccccc0c0c0c0c0c0ccccc0c0c0c0c0c0cc000000cc000000cc000000cc000000ffffffffffffff0000000000000000000000cccc0000cccccccccccccccccccc00ff00ff00ff00ff00ff000000ff0000aaaaffffaaaaffffffffffffffffffff
  | 5, 6 => 0xffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffc0c0ffffc0c0ffffc0c0ffffc0c0cccccccccc00cc00cccccccc0000000033333333333333333333333300000000ffffffffffffffff33333333000000000000000000000000ffffff00ffffff00
  | 5, 7 => 0xaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ffabababababababababababababababab00000000333333330000000033333333ccccccccccccccccffffffffffffffffffffffffffffffffccccc0c0ccccc0c0f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0
  | 5, 8 => 0xc0c00000c0c00000c0c00000c0c0000000000000333333333333333333333333ffaaffaaffaaffaaffaa0000ffaa0000333333ff333333ff333333ff333333ff0000ffffffffffff0000ffffffffffffffaacc88ffaacc88ffaacc88ffaacc88ffffffffccccccccffffffff0000000000000000000000000000ffff0000ffff
  | 5, 9 => 0x33303330333033303330333033303330fffafffafffafffafffafffafffafffa33330000ffff000033330000ffff0000ffffffffffffaaaaffffffffffffaaaa0000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000cccccccccccccccccccccccccccc00000000ffff0f0fffff0000ffff0f0fffff
  | 5, 10 => 0xffffff00ff00ff00ff00ff00ff00ff00cccfcccfcccfcccfcccfcccfcccfcccf000000000f0f0f0fffffffffffffffffccc00000ccc00000ccc00000ccc00000ffff0000f0f00000ffff000000000000cccccc88cccccc88cccccc88cccccc88ffaaaaaaffaaaaaa0000000000000000333f333f333f333f333f333f333f333f
  | 5, 11 => 0xff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff0033333333333333330000000000000000ffffffff00550055ffffffff00550055ff00ff00ff0fff0fff00ff00ff0fff0fffaaffaaf0a0f0a0ffaaffaaf0a0f0a0fffffffff0f0f0f0fff0fff0f0f0f0f0ffffcccccccccccccccccccccccccccc
  | 5, 12 => 0xffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbbccccccccffccffccccccccccffccffcc000000000000ffff000000000000ffffffffffffffffffffcccccccccccc0000bbaabbaabbaabbaabbaabbaabbaabbaa33333333303030303333333330303030ffffffffcccc0000cccc0000cccc0000
  | 5, 13 => 0xffffffffff000000ffffffffff0000000f0f0f0f000000000f0f0f0f00000000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfccc00ff00ff0000000000ff00ff00000000ccc0ccc0cc00cc00ccc0ccc0cc00cc00ffffffffffffffff0000ffff0000ffff
  | 5, 14 => 0xfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffff0000ff000000ffff0000ff00000000ff00ff00ff00ff0000000000000000ffccccccffccccccffccccccffccccccffffccccccccccccffffccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000ffffffffffffffffc0c0c0c0c0c0c0c0
  | 5, 15 => 0xffffffffff00ff000000000000000000ffffffffffffffffff000000ff000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffccffccffffffffffccffcc
  | 6, 0 => 0xffffffffff00ff00ffffffff00000000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000fffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffff0000cccc0000ffff0000cccc0000
  | 6, 1 => 0xfffff0f000000000fffff0f00000000000cc00cc00cc00cc00cc00cc00cc00ccffffffffff00ff00ff00ff00ff00ff00ffccffccffccffccff00ff00ff00ff00ffffcccc00000000ffffcccc00000000fffffffffffffffff0f00000f0f00000ffccffcc00000000ffccffcc000000000f0f00000f0f00000f0f00000f0f0000
  | 6, 2 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff0000000000000000000000000000ffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffffff00ffffffffffffff00fcfcfcfc00000000fcfcfcfc00000000
  | 6, 3 => 0xfffffffffffffffff000f000f000f00000f000f000f000f000f000f000f000f0fffffffffcfcfcfcfffffffffcfcfcfcfffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00
  | 6, 4 => 0xcccccccccccccccccc00cc00cc00cc00ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffcc0000ffcc0000ffcc0000ffcc0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f000000000000000000f000f000f000f000f000f000f000f00ffccffccccccccccffccffcccccccccc
  | 6, 5 => 0xfffff0f0fffff0f0ffff0000ffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x100302c1d02540800c020181c5010030081b06941800c020640950080f0381202541800c02038095030030080f03940400c0205c095020160541404d4040080b048095010030081104140203c0e0340950300400c0202d40400c020280950200301c0601540400c02004005
  | 5, 0, 1 => 0x1018048210254180080e0340950102d0b0140ad42a00c0203809500c020382902541800c0207c09500c0202c28025403008270501e5010260082502540303c0e074095010240081108d40400c2206c095060030382102540400c020801a500c0207c1407941800c02018055
  | 5, 0, 2 => 0x100302c2102541800c0e07409501003008250414030080f064095020030083304d40800c020381a5010030083202543100c0203809500c1f0b0140ad4030080e0c0095060030082f04d40409802044095060020381202540400c0202c0950301800c020394020b816050135
  | 5, 0, 3 => 0x207c2d0502b500c0203c1f02540800c350380950100202c0d02540303c0e08409500c2e0541404d4030080e02c095020030880e02541800c34018095
  | 6, 0, 0 => 0x411c460e4140ad80000c0e06c1407409600004020031141d0258000100800c22110096000040200210c1402580003004060030e41d600004060031081d025800020031040e0500960004000c0203814025800010180fc020f809600004020030083d0258000f03b008390501360000c020030080e051800010080e8020e43860102400c020dc14025c00010030081b0d8096
  | 6, 0, 1 => 0x800c34018540258000100800c5314809600008060030080e0258000200300814144096000500600300806025800020030084f03809600004020220e40d02580000c020e4290a009600004060030084e0258000104d00c020e409600004020030884c0258000104b00c1b07409600003008141282802580001003008490502b6000040c40300806025800010480081b050386
  | 6, 0, 2 => 0x400c0206c1402580017c030081b0500960000400c02178140258000101800c020e4106000040200300806069800010030081b0242360000400c5d1701402580016c0316839050056000030082e0502802580003004060030085960000400c0206c58025800020020381415c0960000800c020181308d8000101b0501d0340960000406003008560258000100300845154096
  | 6, 0, 3 => 0x6a00c02038140ad8000106900c020940960000c02003008140658000101800c021a00960001800839034280258000203b19c390501360000306c21050280258000100800c021980960000419402044140e180001003008640a40960000400c4606c140258000100318c0206c09600004020031880602580002003008610bc1360001800c0211028025800180080080e034096
  | 6, 0, 4 => 0x4020030082f1e58001e0181dc020e40960000800c02050760258000101800c021d409600004020031d0730258001c8031681b050096000081c4020e4140258000103100c021c009600004060030181d0258000100306c2c050096000030082f0b81404d80001008090020e42360100800c6f050091b9c000200319c6d0501360000800c021b014025800020030080e1ac096
  | 6, 0, 5 => 0x40200300883025800010030084506c09600004060021641202580018004020120840960000c0100800c220e58000204b00c0e0840960000402003088420258002088100c020e4096000040208000839069800020031687f050056000041f8030083902580001008084141f409600060010030087c0258000200303815050096000041ec0300842025800020021e80e034096
  | 6, 0, 6 => 0xc1800800c0203980001003008250a4096000042300206c140258000200322c0e0500960005b00c0203814025804020030088a0242370008901003008880518000200e08414034096000030080e05087025800218030081b0500960000402003214391e58000100800c021c01a60000800c020bc1404d8000300400c1b0501d60000406084008390258001800400c020441e6
  | 6, 0, 7 => 0x80081f0b41402580002003008450a00960000424c0206c140258000101800c390840960000c06003008390a180006003008420a00960000402003248210258000100800c53228096000910300400c0206d80001018240030e40960000423c02044140798000101800c0223809600000060030080e02540002002048140640960000402003228140158000108d00c0206c096
  | 6, 0, 8 => 0x30082e0500904d8000081b0500d0a00960000400c02220140ad80001018008250340960000409002044140e180001003008142680960000406003008010258000204b00c0207c0960005b2645a0e4140258000101800c670e40960000406003008980258000100825c120840960000800c96038140258000100800c020e49560004b00c0206c280258000100300894050096
  | 6, 0, 9 => 0x40600327c3902580002003038360740960000400c02278140258000101800c340e40960000406c120501d0258000103100c390740960000410002048140258000200207c1403409600060010030081b0258000100800c220180960000402003274140258000101800c022700960000c020030087a03980001047008110502b60000400c021842e0258000100826c070e4096
  | 6, 0, 10 => 0x428c0300811025800010030081412809600008298030080e0258000300800c0e0841460000400c020e414295800010030080f164096000600200203812025800010032202c0502b60000406003008a40258001e0770081b0500960000428c8f008390258001c81800c02018096000a22340300839025800010032841b050096000080080e0507d0258000100800c02280096
  | 6, 0, 11 => 0x400c0225c1b02580002003008aa0380960000400c021e81b0258000101800c021b40960000800c0214c0e02580001003008390a40960000812c020380d02580006003008060a0096000040c403008590258000108f27c390501e60000800c0203814015800010a900c020e409600003008a8050550258000101800c0229c09600004020030e41d069800010180ec020e4096
  | 6, 0, 12 => 0x42400306c140258000200225c0e0480960000402003008590698001800800c020bc13600004020ae008390e1800020021e80e0480960000406003008390798000200303814074096000042b40300839025800010030082e05009600004020800883902580006003008390380960000400c020e4550698000101800cac0e4ab60000800c02038920258000100327c110501e6
  | 6, 0, 13 => 0x400c0206cb50258000300800c0207c1460000800c670181404d80000c02038141540960000800c02038142d1800010182ccb20e40960000c00c0206c140a1800010030081b02c096000082645a0e414015800030040600300825600004060030084c0258000100800c022c4096000080082f0581404d80006003008b00a00960000406003008af0258000100800c221c0096
  | 6, 0, 14 => 0x40200301c39015800010be00c020e40960000800c0e050bd0258000104b00c020441e60000400c1b050bc0258000100812c1208409600004060031641d0258000200e048210500960000800cbb0e4140258000100319c1b050096000ba0100800c020e5800010b90081b0500960000800c02038540258002440800c020380960000406003008b8025800010b700cb60e4096
  | 6, 0, 15 => 0x400c020dc14079800030080080e0500d60000831802038140258003140800c020180960000400c02310140258000200305019074096000c302003008391e580001003008c20502b60006001003008880ad8000300812c030080e600004008110500d079800020030080e30409600004300030081b0258000c4bf00c020e40960000400c9f06c14025800010030d01b050096
  | 6, 1, 0 => 0x432c0300839025800010ca00c020e40960001800c020180904d8000100800c0211409600060010030084a025800010032b01b050ab6000040081b0b414025800020990080e050096000c90200300839051800010083203905009600004020960481402580000c02050191540960000206c120502802580031c03008390501e60003100c020e4280258000103b0081b050096
  | 6, 1, 1 => 0x811c02038140258000100206c1403409600004020030083934d800010b32c81b0500960000800c340bc1404d80001008098020e40960000400c023481b025800010d100c020e400600004340030081b0258000100833cb20e40960000402003008ce06980002003008390a01a6000040600333439025800010030081b0501e60000412c030081b0258000100800c02330796
  | 6, 1, 2 => 0x4060da00839025800010030084502c096000d9020030082f0518000100800c22164096000d800c0206c1402580003004020120841460000406003008d702580001003008110ac2360000406003008d60258003541800c020e41360000812c0203812025800010020b81605009600060020030381d025800010030883915409600060010030082e02580001003008143501e6
  | 6, 1, 3 => 0x40c4030083906980001018008390480960000400c0206ce302580000c0206c14064096000e2010030081b02580002003384e00500960000837c0203814025800180030080e1540960000400c021640b02580001003378210500960000800c023740e02580001003008110a40960000400c0206cdc0258000300402003008db60001800c39074280258001800400c1b084096
  | 6, 1, 4 => 0x30087a038550258000100300825024006000080082f0500d04d8000101800c023a80960000412c240081102580001018008110340960001800c0216428025800010033a4e80500960000300839050e702580000ce60081b0500960000812c030082f04d800010030841412809600004060e500839025800010030081b3900960000800c7a0381d02580001008264070e4096
  | 6, 1, 5 => 0x400c4106c140258000101800c023d00960000402003008f302580001003008f2050096000040200301c393c58000100800c023c00960001831c030083902580002003008ef03809600060010030080b0258000300400c0206c1460000400c023b8140258000101800c022c0096000ed01003008110518000100800cec3ac096000030081f050090ad8000101826c020e4096
  | 6, 1, 6 => 0x33780203814025800020f900c020380960000406003008f80258000101800c0206c096000030080e2d455025800180030080e06c0960000400c0213c1b025800020033dc020380960000412c03008880ad800010a33d8020e40960000c020020381205180000c0e0841415409600060020030d00602580001008048142f40960000800c023d41404d800010022202d0502b6
  | 6, 1, 7 => 0x600100206c0d0258000101800c023ec0960000306c14074280258000101800c0235009600004060030941d02580002003008fa05009600004060030082f02580001002220140342b6000040081b0505702580002003088390a00960000800c0201c0e025800354030081b0501360000400c0203c0e0258000100800c0202c096000040600300870025800020030080e024796
  | 6, 1, 8 => 0x400c0211029025800020030080e0d8096000030087a0381b025800020fd008fc0500960000406003214390258000103100c020e4096000c711c020e4140ad8000104b00c021280960000c0101800c020458002888f27c390500960000800c021840e02580000c02038141280960000402003008390718000200307c140740960000400c0203c3902580000c0203c59038096
  | 6, 1, 9 => 0x412c030082e025800010020e40d0a40960000812002038140e18002881800c020e40960000800c060541404d8000101800c0240c096000030080e0b81402580001003408390500960010100c020e414025800010020504a0340960010000c023fc140258000101800c021fc0960000800c022a01402580000c0207c14154096000a200c9f044140258003f8030080e050096
  | 6, 1, 10 => 0x342002038140258000101800c0241c096000c700c0206c140258000200e0501d0340960008200c02418140258000101800c020e40560000412c0306c21025800010020b8140340960000400c023704a02580000c0e06c210500960000402003114210258000100800c020e41a6000040c403088390258000101800c024140960000400c02410140798000204b00c0e074096
  | 6, 1, 11 => 0x800c46038140258000200318c02038096000a200c02044140798000100322c1b050096000040200308839069800020030080e0500960000406c210500d02580042c030081b0500960000800c020380908d80001003008114280960000800c020385802580001008230210500960004b00c02038550258002888f008390501e60000406003009090258000101800844034096
  | 6, 1, 12 => 0xc01003008141298000100206c120511060000800c2f0541404d8000101800c02114096000030081b07c14025800010032581b050096000040202d0b01402580000c021e80f0380960000443c03008110258000000400c0202c0950000402003008330258000101800c024380960000800c0203c0e02580043403430390500960000c1800400c0206d8000080e0500d154096
  | 6, 1, 13 => 0xc010030082e0518000100206c141f40960000400c1b0d81d02580002003169160500960000800c023081404d8000108f0091505009600004008c40500d02580006003008250a0096000081dc024501402580044c03008ff05009600004060260083902580001003044140741e60011223c02038140258000300400c020e42960000400c024441402580001003008420a4096
  | 6, 1, 14 => 0x8234030080e02580003004060020e40d600004060021080d0258000100800d190500960000823002038140258000300400c1b084146000040600346039025800180040081b0480960004b00c020381b0258000211700c390500560000404821050550258000300406003008446000a200c0206c140258000300800c0e0501d60000800c0205019025800030042b403008396
  | 6, 1, 15 => 0x400c024701402580001018264020e40960000824c0203814025800010020442d0502b60000400c0214c1b0258000100800c020511b60000406003009040258000101800c022280960000412c0206c0d0258002440c020030080e60000400c0206c140158001e0311dc020e40960000c00c02038141558000111a00c020e4096000020381b0500d0258000100800845034096
  | 6, 2, 0 => 0xc0203c0e02540001008008390512260000800c02484140258000100225c1b0480960000800d20018142ad8001e0081dc020e41a600004060030091f02580001003008110240060000400c0201829025800010030083902c0960000400c1b0501d0258000103100c020440960000400c02478091e580001002048141280960000400c0206c920258000100800c02474096
  | 6, 2, 1 => 0x406c12084140258000100800c0249c1460000406003008393c58000100800c020441a60000400c0206c540258002440400c0206c0960000800ca103814025800498033a40e05009600008038120501d0258000112500924050096000080080e058140258000101800c02165106000040604700839025800010030081448c096000c306003008390258001800800c02038096
  | 6, 2, 2 => 0xc00c020381b05180003004020030084560012a00c020381402580003004060030084260000800c024a4140258000100306c142f4096000040200319c391e58000f0030080e0500960000411c02410140ad8000080e048141540960000400c2e054140258000101800806034096000030088807c140ad80031c03118390502b60011200c0207c14025800010030081b4a0096
  | 6, 2, 3 => 0x43180206c1402580000c02044140a01e6000080482105028025800010030092c06c0960000800c2f0501d04d8000100800c020e41060000800c0225c0e0258000101800c110740960000c0104b00c0206d8000103100c024ac0960000406003008640258000101800c023300960000817c0204814025800010030081b3040960000400c02220140798000101800c0202c096
  | 6, 2, 4 => 0x82e4020381402580002003008fa0501e60000800c024c4140258000101800c024c009600004020030e4144bd800020030080e2d4096000040203b008391e5800010990081b0500960000800c020bc5404d80000c0206c144b8096000030082f0505504d80001003008110512d60000824003038140258000100300894050056000600200300819025800030040081b0500d6
  | 6, 2, 5 => 0x400c020e5360258004d40800c020e4136000040c403008440258000080e06c120500960000411c0206c1402580001008008450480960000400c02051340ad800020030087a0640960000c0101800c0201980001003220140742b600004060030083906980002003038142f009600004020030082f4cd80000c0203c390380960000800c67038140258000100800c024c8096
  | 6, 2, 6 => 0x800c0207c140258000103100839034096000780207708839025800020034e40e050096000030081b050280258000103100c021300960000406003008250258000100800c024e0096000040600316421025800208033a4390500560000412c0206c120258003000800c020380960000800c9f038140258001800400c1b0740960000400d3706c14025800020030d00e050096
  | 6, 2, 7 => 0xc0100800d3f0e5800010030e41d0a409600004020030084c0698004f8030080e0500960000800ce608414025800010030504a0740960000402003088110258000100800d3d0e4ab60000402003008440698000200308414064096000080ec02038140258000101800c024f00960000800c020e4144ed8001800800c020180560010d00c020e414079800020030093a07c096
  | 6, 2, 8 => 0x800c023480e0258000101800c44074096000040600300942025800020d000c020380960100800c8a05009015c00010030b8140740960000406048008390e1800020030080e0501e60000812c030080e0258000101800c0222009600004504020e41402580002003038210511060000800c1f0b014025800020032b00e050ab60000400c025001402580001008008390341a6
  | 6, 2, 9 => 0x1800c021640e0258001800800c0e08409600060010030091e0258000100805815050096000720200301c0602580000c0e0501d15409600004060390740d0258000114400c0204409600004060030080e0258000300406003008fb60000400c021642902580002003008830a0096000080080e0500d02580006003008110a0096000040600300943025800020b32c80e050096
  | 6, 2, 10 => 0x149234030083902580002003009480500960000400c0206c091e5800010f900c0206c0960000451c0300839051800010a300c020940960003c00c670e41404d800010033dc0206c0960000400c0244414079800030040081b0481460000406003118390258000108f009430501e60000c0103100c020e58000103100c021080960000406003518730258005148200c020e4096
  | 6, 2, 11 => 0x400c02538140798001c81800c5a0e40960000800c020514d04d80000c02220140a02b60000402003008420698000101800c220e409600082264e90e4140258000204b00c020640960000800c02038e40258000100800c0253009600004020b252c14025800020030080e38c0960000452803008390258000101800859034096000e2020030080e025800010030080706c096
  | 6, 2, 12 => 0x1801800c0203809600060020030081f02580000c02278140a00960000800c5a018140158000100800c0236c09600004020da008391e5800180030081b0a009600008008140640d02580001003008110501e60000400c021841b025800010030081b0515060000800c7a0382102580053c03008ff050096
  | 7, 0, 0 => 0xc0100800c02544397000600106a00c020e42b700004020032201407409700004020021b4140340970006000c020e4550a0097000000300800c02038146000040201800c020440970000800c02038141100970000400c02184391540970000812c030083903809700004020032b014110ab7000d50f0030083905013700004020030084f044097000040204b00cac0e4ab700008008060500d0a0097000a20200300839050097
  | 7, 0, 1 => 0x402003051420740970000402003009560500970000402002018160500970000402003008065540970000c0100800c3908414700004020030e554074097000d502003008110501370000402003008141101e70000406003200020e409700004020480e4140743870000402003008144d0097000040204b00c020e41e70000402003009530500970006001008008390480970000800c02548140a00970000c01008240030e4147
  | 7, 0, 2 => 0x4498033a4060500970000c0100856803008397000040204b00c021300970000800839038140340970006002003008590a0097001590101800c020e40970000812c03008b00a009700004020ac0e414034ab700004020030086116409700004020d000c021100970000402003008590515070000400c020e4361540970000400c0216414128097000040200348039050ab7000600115800c020e409700004020030083955c097
  | 7, 0, 3 => 0x7802077008060500970000402003008390253370000400c0206c144c00970000402003009070500970015e020030083905009700004020020e4140341e700060010080081103409701082574030083905009800004020030095c05009700004020b32c81411009700004008110500d56c0970000402003008390500570000800c110501d0a00970000c0100800c020e4b57000040200350c140740970000300875050550a0097
  | 7, 0, 4 => 0x43f8030085905009700072020031687f0500970000458c0800c020e40970208245c03008390500980000400c02588141540970000402003008590d8097000e20101800c020e40970000402003009610500970000402003038140740970000c0100800c670e41470000400c02220141540970000444803009040500970000c0100800cfb0501d70016002077008390500970000457c0300811050097000040200300814424097
  | 7, 0, 5 => 0x600100800c022c00970016700c020e41415409700004020030e41d160097000040f003008060500970000402003008392480970000400c141101d1540970000800c020e5660a00970000412c030e41d1540970014f0101800c020e409700008120030080e0500970000402003008145940970000400c0205142154097000600100826c020e409700008008b00500d0a009700004020030083959009700004120020e414154387
  | 7, 0, 6 => 0x60020c700c020e4097001122888f0083905009700004020020441205009700004020030082f051107000041a803008110502b70000402048008590503870016c010030081105009700004020030096b05009700004020030096a0501e70000300811050550a00970000800c590381407409700004020030e41d0242370000800c025a4140a0097000600100800c020dc0970000400c0250c14154097000040200300968050097
  | 7, 0, 7 => 0x402003009700500970000400c5906c2105009700004020030090e05009700004020030096f0e4097000910300402003008fb70000c010c0020030083970000c0100800c9f0e41470000c0100800c340e414700000010030081b0500960016e0100800c020e4097000040e4140740d154097000600100800c023d009700004020030096d0500970000400c0203814154097000040204b00c590740970000c01003008fb050557
  | 7, 0, 8 => 0x402003008390257370000400c020e455024237010082cc0300839024238000600105b00c020e4097000720100800c8a05009700004020032b039050057000d50200319c3905013700112288030081105009700004498033a4f40500970000400c020e4551600970000800c02051300a00970007202003168390500570000400c0206c120500970000800c34018140241370000400c025c814154097000040200300971424097
  | 7, 0, 9 => 0x600100800c0206c0970000400c63008391540970000412c03008591540970000800c02038140242b700004020032b0530e4097000e20100800c021100970000400d461cc141540970000c0100800c02050a4700175020030080e050097001490204b00c020e40970000402003008145d0097000040204800c020e42370000800c020181404cab700004020590501d0340970000300859038141540970000402003008880502b7
  | 7, 0, 10 => 0x40209000c060500970006001003008390a4097000d902003008060500970000c010080ec020e41470000402003008590242370017800c020e4140a0097000e20100800c0213009700004020030084439009700000020020381205009600004020b300c3905005700004020030085916009700004020035dc730500970000402003008390257670000400c0206c14024ab70000406003518020e40970000400c460e414154097
  | 7, 0, 11 => 0x4020030097d0180970000800cf7008390a00970000800c02480060500970000400c020e4110501e70000400c021d4145f00970000402003018210500970000c02003008060502870000800c02038fc050097000e2010080083903409700004020390482105009700004020030e4145ec0970000400c020e57a1540970000817c030085905009700004020b300c530e4097001790101800c020e4097000600100800c021c0097
  | 7, 0, 12 => 0x402003008062d4097000600100800c023ec0970000460003008390502b70017f0200300839050097000600100800c0235009700004020030097e05009700004020020bc160500970000c0113e00c020e41470000c0100800c021b414700003008392d4550a009700004008590500d154097000040200311859050097000d5020030d0390501370000831c0300811050097000040200318c02164097000600100800c020bc097
  | 7, 0, 13 => 0x600101800c021100970000416c03008110500970000402003008390ac2370000c0200300839038147000043000800c02614097000040200319c06050097000040200300839051847000040218300c020e40970000416c03009820500970007802077008700500970000402003008146040970000800c0201c390a0097000044488f0e4140740970000800c020e4280247970000800c59084140a0097000083e403008390a0097
  | 7, 0, 14 => 0xc0100834003008397000600100800c850e40970000402003008390a4097000d50203b008390501370000402003624020e40970000400c022201b050097001880100800c020e4147000044480304414074097000890100300811050097000040203f0f8140740970000c180040200300811700004020030081461c097000d93540800c020e41470000402003008141280970007200c5a0e414154097000040200300986050097
  | 7, 0, 15 => 0x40200327c0605009700004020030d006050097000600100800c021fc097000d5020030086d0501370000c010082ccb20e414700000020030082f0501360018b0200300839050097000c302003008390501370000800c02184390a00970000402003628141100970007202003168590500970006001018008390340970000c02003008b0050287000000101800c020440960000812c03008060241370000c0101800c020e4097
  | 7, 1, 0 => 0x50020030181407409700004020030082e050097000040200300839025917000602880800c020e409700004020021840603409700008008060500d024137000040fc020f814154097000040200313814074097000910100800c02640097000044488f0085905009700004020030081463c09700004020030098e05009700004634033a439050097000043000800c0201809700004020030098c050097000042080327c39050097
  | 7, 1, 1 => 0x4020031581407409700004020033a439050057001960100800c020e4097000040201800c0211009700004020030e5950740970000800c020e4144b80970000c010030e41407455700004020030090405009700004020030084f11009700004020030088a0500970000800c020441f0500970000c0100800c026501470000400d930e4146480970000400c020381b0500970000800c020e4360a0097000040208d00c39074097
  | 7, 1, 2 => 0x8120020e4140a038700003008590381b0500970000402003008591140970019b0100800c020e4097000040204b00c0235c0970000800c02220140a00970019a0100800d990e41470014f010030081b050097000040200300998050097000d50200300814110137001970100800c020e409700072020030080e050097000d50204b00c020e4137000040200311904050097000600100800c024140970009103004020030e41d7
  | 7, 1, 3 => 0x423403008391540970000412c030085906c0970005000c02018141540970000812c030e41d0a00970000400d9f0081b050097000040204b090020e409700004020180083903409700004020030099e0500970000400c02138141540970000800c02051420a0097000040203b0080605009700004020030099d0500970000400c020e41b0500970000800c02670140a00970000c0100800c590501d7000040200306c21050097
  | 7, 1, 4 => 0x44f803008060500970000400c0215814154097000040200300814690097000043000800c020dc097000600100800c024240970000800c0250c140a0097000d5020020e4140341370000402003009a3050097000600100800844034097000600100800c0241c097000040200300859051a270000800c020381415409700004020030091f1600970000800c141101d0a009700004021a1009a0050097000600100800c020e4057
  | 7, 1, 5 => 0x80e4140740d0a00970000402003009a8050097000ed0100800c020e4147000040200300916050097000040208d00c021640970000800c02038140a00970000c02003008fb0502870000c3880402003008397000e20100800c0210809700004020030e41469c097000040200304436074097000040208c00859050097000046980300839050097000910300400c020e45570000402002050d7034097000040200300814694097
  | 7, 1, 6 => 0x41a803008141102b7000041a84b00c020e42b70000300814110550a00970000001003008880502b60009103004020030085970004b00c020e4550a00970000c0100800c020e4e470000800c02038060500970000800839038120500970000402003008146ac09700004020032b006050ab70000402003009aa0500970000c010030085905055700004020036a406050097000a20200300811050097000040085906c14034097
  | 7, 1, 7 => 0x46b8030081b050097000082089000c39050097000001800400c0206c09600004020020e4146b438700004020030084905009700004494030081b0500970000400d460081b0500970000402003009ac0500970000800c020e4280242370000800c02038730500970000402093008590500970007202099168390500970000402002048141100970000420803008390501e70000402003008060501e7000040204711839050097
  | 7, 1, 8 => 0x4020030081105005700004020b32c8060500970000402003008146cc09700004020031d4140740970000400c021a014154097000020e414034550a00970000800c460e4140a00970000402003009b20500970000800c63008390a0097000600100800c02438097000040200300888051b170000812c03008590a0097001b0020030080e05009700004020d000c020180970000402003009af0500970000800d461cc140a0097
  | 7, 1, 9 => 0x600100800c021140970100800db9008110500980000402003009520500970000800c020e4146e00970000c18004060030083970000402003008146dc097000600101800c021080970000402003008e80500970000428c1800c020e409700004020030085304409700004020036d8146d4097000040204b0081103409700078020770e4140740970000400c02044140ac38700004021b400c020e4097000041a8020e4140342b7
  | 7, 1, 10 => 0x402003009be050097000781dc020e4141540970000001003008141280960000c0100800c02184067000d50101800c020e40970000c0200300806050137000040204b00c020dc0970000400c0204414025bd70000c010086f0020e4147000040204b00c022c0097000040600300839044097000040f0030e4140740970000400c060501d1540970000402003008396ec0970000402003008396e809700008008590500d0a0097
  | 7, 1, 11 => 0x402003009c2050097000040204b00c023d00970000402003009c105009700004498033a4590500970000c010030081b0500970000400c020441435c0970000406003008390740970000402003008397000970000831c030081411009700004020031d0020e4097000040205904814074097000720100800c070e40970000831c4b00c020e40970000831c03009bf0500970000800c770080e0500970000800c020e42f050137
  | 7, 1, 12 => 0x40201800c021080970000402003009c70440970011223c020e4140a00970000444803008880500970000c0100800c0213c397001c6020030080605009700078020770085905009700008208030d039050097001450100800c020e409700004020020dc1403409700004020022c01403409700004020031cc1471409700004021c400c020e40970000001003008390a409600004020030081470c097000040200328459050097
  | 7, 1, 13 => 0x10030082e050096000040f003008590500970000400859048141540970000402003008147200970000c180040200300844700004020023d0140340970000400c0204414154097000e20100800c0201809700004020030093d0e40970000402003009690500970000800c020381b0500970006a020030080e0500970000416c03008141100970000c01008060030083970000416c4b00c020e40970000831c020e414034097
  | 7, 1, 14 => 0x800c020bc0e050097000000101800c021100960011200c02044140a0097000a20200327c3905009700060011cb00c020e4097000080fc020f8140a0097000040200300839025ca70000402003008063900970000002003038140740960000c0100800c02050d77000040200300811150097000040204b00c0206c0970000800c020e4147240970000406003008b60e4097000910100800c0204409700100020030080e050097
  | 7, 1, 15 => 0x40204b00c020bc09700004020030087a1640970000c0100800c027401470000402003008144c00970000c18004020020e40d700004020030083973c0970006001008008420340970000402003009ce0500970000800cac0080e0500970000c010030085906c147000044a803008590500970000c020030e41407428700004734030083905009700004020030e4147300970000416c020e414034097000040204b00c021c0097
  | 7, 2, 0 => 0x4020021c014034097000040200300839025d77000600100800c02228097001d60200300806050097000000101800839034096001d500c020e414750097000040204b00c023ec0970000402003009d30e409700004020030e4b5074097000040204b00c02350097000040200206c14034097000040200300897164097000000100306c2105009600004748030081b05009700004020993a4390500970000402003009d1050097
  | 7, 2, 1 => 0x476c030083905009700004020030d1070500970000400c020e4880502b7000600101800c0201809700004020020bc140340970000823403008390a009700004020030d0390500570000402003009da0500970000402003009d905009700004240030e414154097000047600800c020e40970000800c02138140a00970000800c8f0080e050097000600100800c024100970000000c0203814154096000082cc030080e050097
  | 7, 2, 2 => 0x60010030083906c0970000800c0205142024137001de00c020e414774097000910300800c020e42870000402003168390500570000c0100812c0300811700004020023ec140340970000402003009dc0500970014f20803008560500970000c01008008390481470000800c02158140a00970000402002050d40340970000402003008113040970006001008264020e40970000400c39084141540970000c00c020e414154287
  | 7, 2, 3 => 0x400c670e4141540970000402003009e6024237001e50300800c020181470000400c0279014154097001e3020030083905009700004021a10083e0500970000400cde008390500970000c02003008590502870000402002788140340970000402003008397840970006001003008110242b70000402003009e0050097000040209000c59050097000600117500c020440970000402003009df050097000040200300861508097
  | 7, 2, 4 => 0x4020030d8440740970000800c0203814024137000047b403008390500970000402003008592d4097000e201008200020e40970000402003009ec050097000043000800c390740970000c01008008110500d7000040204b00c021fc097001eb030040200300839700004020037a8020e4097000047a40300837050097000040200300839428097000600100800c0247c0970000400c02044147a009700004021e700c023ac097
  | 7, 2, 5 => 0x402003009f3050097001f20100800c02164147000600100800c02165107000600100811c020e40970000402003008397c409700004020030084f018097000040200319c59050097000a20200300814110097001f020803008390500970006030c0800c020e4097000a202003008390501e7000a20204b00c020e40970000402003008f505009700004020b9008590500970000800c0201814025ef70000402003009ee050097
  | 7, 2, 6 => 0x400c020e414128097000d5020030080605013700004020990081105009700004020390d81d0340970000c0100800c020dc1470000400c0206cff0500970000c0100800c022c014700004020021fc14034097000e20100800c021c00970000800c021a0140a00970000402003050a4074097010086e4020e4140243880000800c02051424240970000402003009f405009700004020030f821050097000040201800c02018097
  | 7, 2, 7 => 0x40203b0e4140740970000443c0800c020e4097000a2020020e4140340970000c020c700c020e41470014f1808200c020e40970000402003164142f009700004021f600c020e4097000043000300839154097000500101800c020e40970000400c9f0e4141540970000400c340e41415409700004020030094b050097000600100800c020e4f170000402003009140500970000402003008147d4097000041a41800c020e4097
  | 7, 2, 8 => 0x12600ce90e4140a0097000040204b00c020e40570000402003008397ec0970000800c060501d0a0097000040085906c12050097000040204b00c021480970000400c027e814154097000040204b00c020e5f97000d5010030081b0500970000c0100800c023d01470000800c0241c0e05009700004020030d0391500970000400c0206c110500970000402003008147e00970000402003008390241a70000c0100800c027dc397
  | 7, 2, 9 => 0x400c0206c14074097000044f8030e4140740970000402003009fe0500970000402003008391e4387000040200327c590500970000800c023a40e050097000043f8030083905009700004020031b414074097000040204b0084403409700004020030d059050097000040204b00c0241c0970000400c027f41415409700060010080080603409700004020030e5fc07409700004020030083904c237000040200300814110057
  | 7, 2, 10 => 0x800c390381407409700004020020e414034057000040ec020e4141540970000402003008880500970000402003808730500970000400c020e42e0500970000c01201020030083970000c18004020030084270000c0105b00c020e4147000040200300853110097000040200300a000500970000800c021d4140a00970000800cb07fc140a00970000400c02050a4154097000043000800c02164097000040204b00c02424097
  | 7, 2, 11 => 0x600100800c023300970003c00c020e4140a00970000003004060030083960000300806050550a0097000600100300875154097000040200205109034097000040200300839550097000000101800c02108096000040600300839110097000040220600814814097000040200241c1403409700004020030099c0500970000c0100800c0206c14700004020470081105009700204020c700c020e409700004020030083980c097
  | 7, 2, 12 => 0x4020d000c39074097000040203b008590500970000402003009430500970000400c021b4141540970000402002018120500970000c0100800c021c0147000780103100c020e40970000481c03008110500970000000c020381b050096000000100800c021140960000402003008144c110700004020030e4140741e7000041a803008060502b7000600100800c11074097000040200300814508097000040200214c39034097
  | 7, 2, 13 => 0x4020030080e050097000048248d00c020e40970000c0100800c023ec14700112020030080e050097000040204b00c024380970000c0100800c02050d470000800859048140a0097000044488d00c020e40970000402002048730500970000800cb00501d0a00970000400c3906c210500970000402093008144c00970014f20803008110500970000c0100800c020bc147000000104b00c0206c096000040200300814820097
  | 7, 2, 14 => 0x434003008391540970000800c022c80e05009700004020032b059050ab7000040200300a0c050097000040200300915050097000040200301815050097000000100206c1403409600004020032202c0500970000402003009720500970000400c020e4141541e7000600100300811154097000040200300a0b0e4097000044f80300859050097000030083903814154097000040220a00c020e40970000400cac0e414154ab7
  | 7, 2, 15 => 0x4020030e6100740970000402003008590501e7000042ccb20e414154097000780100800c020e41a700004020030083983c09700004020031642105110700004838030081435c0970000817c030083905009700003008b0050550a00970000402003008541100970000402003834060500970000406003008390a4097000040604800c020e4097000910100800c02110097000600103100c020e4097000040200243814034097
  | 7, 3, 0 => 0x800c020383e05009700004020b32c859050097000040208100c020e40970000c0100800c390d81d70000c0100800c021fc147000040200300a1105009700004020020e4540340970000800c39084140a00970009101008008390340970000831c030080605009700004020d000c02164097000044f803008390502b7000600100800c024c00970000800c02038140243870006a31c03008390502b700008240030e4140a0097
  | 7, 3, 1 => 0x48600300839050097000600100800c020e41a70000800c670e4140a009700078020030080e050097000e20100800c39074097000600121700c020e40970000416c030080605009700004858020e414854097000044488f009430500970000402003008148500970000800c0284c140a00970000c2880800c020e41470000c01008848030e41470005002003008610180970000800c020e4b50a00970000402003284144c0097
  | 7, 3, 2 => 0xd8020030085905009700004208030081b050097000040200300a1b050097000040200206c1205009700004020030e41d3900970000800c020e4148681370000406003008390242b70000c0100812c030084470000402003008395c40970000400c590501d1540970000c1800402003008067000040200300a19050097000040203100c020e4097000045d41800c020e40970000402002228140243870000402003008c1110097
  | 7, 3, 3 => 0x44a803008144c00970000c01008008141100d70000c0100800c0241c14700004020030e4148800970000c0100812c020e40d70000487c030081105009700050010030081b050097000600100800c020940970000860003008390501370000800c0203821050097000040200300839878097000040200300a1d050097000600100800c59084097000000101800c02018096000040200387039050097000040200300839024007
  | 7, 3, 4 => 0x14f3008200c020e4097000c002003008390a00970000800c9f0e4140a00970000800c340e4140a00970000402003008880511070000402003009d3044097000040f003009d90500970000800c0203814034097000040222200c020e40970000402003008398840970000843403008390500970000c0100800c0214c3970000400c021d4b51540970000c0100800c02051097000040200300814064097000e20100300839154097
  | 7, 3, 5 => 0x16c0300400c0204414700004020030085938c0970000800c02164140640970000400c02220110502b7000044480300811050097000040600300839108097000600100800c024f0097000e20100800c02164097000600101800c390740970000402003628144240970000800c0203814025107000040204b00c024100970000400ce90e41488c097000040204b00c022280970000400c02438110500970000400c020e4e4154097
  | 7, 3, 6 => 0x400c0206c141100970000400c02044b5154097000045d44b00c02044097000040200222814034097000041a803008390501e70000412c030083906c0970000402003008148900970000800ce60085905009700004020033dc0204409700004020b32c88a05009700004020030085939009700004020030bc150500970000800c02050a40a009700004020990081411009700003008390381b050097000040200300839114097
  | 7, 3, 7 => 0x402003008070440970000400c020e4148a40970000c0100800c02438147000040200300a2801809700004020030081102479700004020f900c02044097000040222700c020e4097000080ec020e4140a00970000402003008398980970000412c03008110242b7000000300400c0206c146000040200318406074097000040200241014034097000080fc030080e0500970000402003008148940970000800c060501d024137
  | 7, 3, 8 => 0x402003008396540970000800c021680e0500970000800c021640e05110700004022300083e050097000045d402044140340970013e00c020e4140a0097000040083906c140340970000800c021b4140a0097000040200301836074097000040200300a2f0500970000402003008390262e70022d02003008144240970022c0100800c020e40970000402003084144c0097000d5020030090705013700004020038ae2a050097
  | 7, 3, 9 => 0x400c0218406154097000040204b00c021651070003c00c020e414024137000030080605055024137000040201800c390740970000c0100800c020e45470006001008120020e43870000402003008c20500970000402003009f73ec097000a20200300806050097000040200313c3907409700004008110500d0242b7000040200300856050097000600100800c022200970000402003008148c409700004020030e8020e4097
  | 7, 3, 10 => 0x402003050d7074097000040200300839052367000040200300a35050097000040200300a3405009700004020030086f0500970000c0100800c02164147000d5020030e4140741370000800c02018540241370000800c028cc140a0097000600100800c440740970023202003008390500970000402093008390500970000800cac0e4140a0ab7000600100800c02508097000600101800c02164097000040204700814110097
  | 7, 3, 11 => 0x400c5906c140740970000834003008390a00970000402002164140351070023801003008391540970000400c020dc140242b70000402003104590500970014f2080300814110097000048dc0800c020e40970014f2084b00c020e40970000410003008590500970000800c020e4140a01e70006002003008110a0097000600100800c0250c09700004020030086104409700004120030081b050097000720101800c020e4097
  | 7, 3, 12 => 0x402003008110d8097000040200300a3d050097000040600300839154097000040204b00e3c0e4097000040200300a3b05009701008208030088a05009800060010080e41d034097000040200304821050097000040200300806050057000c700c020e4140242b70016c0123a00c020e41470000400c0213c39154097000600100800c0203809700126020030080e0500970000c1800402003008fb7000040200300a39050097
  | 7, 3, 13 => 0x4020030084f1640970000400c02050d71540970000490403008110500970000c0100800c020e4c170000400c0204414025a270014f208020e414034097000d500c020e4141541370006001003008441540970000402003008390512d70000402003008149000970000402003008530180970000402003008398fc097000040200300a3e050097000082ccb20e4140a0097000040200300806025337000040204b00806034097
  | 7, 3, 14 => 0x41a8030e4140742b70000412c0300875154097000040200300a44050097000040600300839018097000780100800c220e4097000040200390c39050097000030e414074550a00970000402003008395540970000402048008110503870000400c5d0081b050097000600100800d461cc097000040201800c02164097002422080300839050097000d502003008391501370006002003008590380970000406003008390a0097
  | 7, 3, 15 => 0x40200328439050097000043441800c020e40970000400c0206c140242b7000000103100c020e4096000040200322814024ab7000e2020bf00c020e40970000416c030087f05009700004020021641415c097000040204b00c1107409700004020390481407409700004020030083991409700060010020e40d154097000600100800c460e4097000045d4030081b050097000720200348039050097000d50200300859050137
  | 7, 4, 0 => 0x45d4030081435009700004008750500d1540970006001008008590340970000400c0292411050097000910300402003009907000040200300a480500570000400c6500811050097000041a8030090e0502b70000800c590501d0a0097000600107b00c020e40970000800e470e4140a009700004020032c1ff050097000000100206c12050096000040224600c020e409700004020020e5ba0340970000406003008391cc097
  | 7, 4, 1 => 0xc01008264020e41470000c0100800e4b0083970000402003008391e4ab7000600100800c220e40970100800c0248011050098000040f003008390500970000402003008ff0500970000412c03008111540970000400839048141540970000c65804020030083970000400c02050d40242b700004020030087a0380970000c0100800c024101470000800c020e4289280970000c0100800c0222814700004020110501d034097
  | 7, 4, 2 => 0x800c5a0e414938097000044a803008390500970000416c03008390500570000300859050550a0097000049340300811050097000721800800c5a0e40970024c0200300806050097000040200300811024237000040200300806150097000040c44b00c020e409700004020030094e050097000910100800c02018097000040200300982050097000e202003008390a0097001970300402003008397000040200300811160097
  | 7, 4, 3 => 0xc01003008110502b700004020030087a0e40970000494003008390500970000406003008070e40970000800c020e4e40a0097000000100800c020e41a6000040200319c390501370000800c021e8590380970000800c02038144c009700004020030dc140740970000493c0300839050097000041a803008590502b70000406003008390247970000c0117500c0204414700004020032c0140740970000c010030083906c147
  | 7, 4, 4 => 0x60010080fc020f80970000400c022c014154097000720211700c390500970000c0100800c026a014700004020030382105009700004020033d014074097000040225300c020e40970000402003008390525270000400c020e414944097000600111223c020e409700004060031dc020e4097000040204b00c024c00970000831c030e41407409700004008110500d154097000040200311811050097000040200318c02044097
  | 7, 4, 5 => 0x2570100800c020e4097000c700c020e414154097000041a81800c020e40970000c18004020030e41d700000020030080e050096000600100800c42074097000040204b00c020e41a70000402003008063040970000402003008149580970000400c020e414954097000040200205130034097000600111200c020440970000416c030e4140740970000402003008399500970000400c020dc141540970000c0100811c020e4147
  | 7, 4, 6 => 0x4020030081496c0970000c53c8200c020e41470000400c022d444154097000000101800c390740960000800c02038120500970000402003008390525a70000400c023d01415409700004020033dc02110097000040200306c140740970000800c59038210500970000402003008390265970000800c02018140265870000c0100812c0300806700004020030442c0500970024c02003008370500970006006003008390a0097
  | 7, 4, 7 => 0x600100800c02138097000040204b00c027980970000402003008071100970000831c030085905009700072010030081b0500970000800c02184060a0097000040215a00c020e4097000040200300844024797000040200300a5e0500970000400c020e65d15409700004020f900c02110097000040204b00c59084097000040200367c2105009700004020031c014074097000040200300839970097000720200316811050097
  | 7, 4, 8 => 0x4020030096f1c00970006001003008421540970000800c0203814024ab70000402003050d40740970025f0101800c020e409700004020f7008390340970000402003008af024797000044488f00811050097000501800800c020180970000800c021b4140241370000c01008008060500d70000402002048210500970100845c0300811050098000040200300a1305009700004020030bc1407409700004060032b0020e4097
  | 7, 4, 9 => 0x4020020e40d0247970000402059084140340970000400c021641421c097000c50100800c020e40970000400c0206c141540970000400c02050d435c0970010b0200300859050097000e20103100c020e4097000600100800c02158097000040200327d4305009700004020033ec1407409700008208030083905005700004008392d40d1540970000402003009e40500970000c1800400c020e455700004020020f814980097
  | 7, 4, 10 => 0x806003008390a009700004020030081499409700004020030e6640740970208200db9008390500980000400c021c0141540970000800c0213c390a0097000040200322c5905009700004020020e41498c09700004020030087f050057000040600323c020e40970000416c03008590500970000400c020e662154097000040200201c3903409700004060b300c020e4097000040200300814984097000041a803009040502b7
  | 7, 4, 11 => 0x45100800c020e4097000040083906c120500970000400c02050d4154097000000101800c021640960006002003008440a00970000402003008e34c0097000040200399c020e40970000402003008611100970000c0100800c110501d70000400c020bc141540970000400c0206c140a00970000402099008060500970000c010030087505055700004020030e4142f00970026602003008390500970000c1800402003008597
  | 7, 4, 12 => 0x40200300a6f05009700004020022202d0500970000402003008361100970000400c029b8141540970000402003008390266d7000910100800c023ec09700004020030e4149b009700004020030d0390500970026b02003008060500970006001003008399a809700004020030081f0500970000800c02050d70a00970000400c023ec141540970000400c020e6691540970000402003008399a00970000400c020181b050097
  | 7, 4, 13 => 0x2720100800c020e4097000040600300839024137000040600300839160097000e20100800c020e41a7000040208d00c02044097001b0010030081b050097000049c40800c020e4097000600100800c021a009700060020020e40d0a00970000402003009fa050097000049c00800c020e409700004020031fc14074097000040200218439034097000083f4030080e050097000030085906c140a00970000400c0206c73050097
  | 7, 4, 14 => 0x400e760e41415409700004020470080605009700004020021641205110700004020020e436034097000000200300814064096000910300402003008117000040200300a75050097000041a847008390502b7000040204b00c02220097000040200300814290097000040227400c020e4097000040900300811050097000a2020030e414074097000040200300a730500970000c0100300811050557000040200325859050097
  | 7, 4, 15 => 0x1790100800c020e47970000800c020e4149f5ef70006a00c020e4140a02b70000400c021fc14154097000040200300a7c0e4097000040200300a7b018097000600112600ce90e4097000040204b00c44074097000600100800c06074097000040204b00c0250809700004020030082f0527a70000400c020e679154097000040200300a780500970000831c0300904050097000040204800814110387000049dc0800c020e4097
  | 7, 5, 0 => 0x402003008397f009700004020020e40d80c097000040200300a8005009700004020030e67f0740970014f2080300806050097000040200222014034097001350100800c020e40970000800c02018140a00970000812c03008110a0097000600100800c021d40970000c0100800c020513070000400c390d81d1540970000800839048140a00970000423c020e4149f80970000402003009430501e7000040204b00c0250c097
  | 7, 5, 1 => 0x14f020030080e050097000040200300a8205009700004020030510907409700004021b400c0201809700004020141101d0340970000400c770081b050097000040200341c14074097000040204b0e41d034097000040200205142034097000040200300839a04097000040204b00c0203809700004020030e4140740570000c0100812c03008fb7000a200c020e41415409700004020030086d05009700078180081dc020e4097
  | 7, 5, 2 => 0x40228400c020e4237000a20200300859050097000044488f27c390500970000800c020e40e0500970000412c03008441540970000800c020e414a0c09700008008110500d0a0097000600103c00c020e4097000040200300859050a47000600100300806154097000040200250c140340970000402002164141f40970000400c02044149f80970000416c99008390500970000406003008e90e4097000040200316436074097
  | 7, 5, 3 => 0xc01003008392d4557000040200300814a14097000040204b00d461cc0970000402003008390501e70000402003009bf0500970000c0100800cf70083970000402003008440242370000402002038140340970000406003008390240070000c01008008fb0500d70000400c020441456c0970000812c030085903809700004020038ac730500970000800d9f0080e0500970000402003008441600970000400c020e557154097
  | 7, 5, 4 => 0x400c0241c141540970000c0100800c59084147000040200318c021100970000412c020e40d1540970000c010083e403008397000040200300842024797000040204b00c460e4097000041a8030081b050097000600101800c02094097000000100800c220e40960000400c020e414154057000040200300a86050097000600100800859048097000040209000c6f0500970000831c4700839050097000040204b00cec0e4097
  | 7, 5, 5 => 0x100306c14074096000040200300a8805009700004020020e40d1600970014f20803008370500970000400c0214c3915409700004498033a4110500970000c0100800c0201c397000044480327c110500970000800c020bc060501370000800c020dc140a00970000400c020510915409700004020030080710809700004008141100d1540970000402003118141100970000c01008a1c030083970000c0100800c020e4797
  | 7, 5, 6 => 0x40228c00c020e4097000040204b00859034097000044481800c020e40970000800c023d0140a0097000040228b12c020e40970100845c020e41402438800078020770081105009700004020030085905005700004020034381407409700004021461cc14034097000040200300a8a0500970000800c022c00605009700004020030083905289700008008590381403409700004020030090715009700004020020e40d024237
  | 7, 5, 7 => 0x6001008240030e40970005b00c020e4140a0097000040204b00c220e4097000040f00300811050097001ae020030080e0500970029101008a40020e4147000001800800c020380960000800c02a3c140a00970000800d460080e05009700004020030099405009700004020cf00c020e4097000040200300853164097000040228e0083905009700004020460e4140340970000400c020e414a340970000400cac0081b050097
  | 7, 5, 8 => 0x406003008b20e40970006002003008420a009700004020030e41d02576700004020030096a050097000042cc030081b0500970000c0100800c02184397002920100800c020e409700004020030085924809700004020030e454074097000044f803430390500970000800c02038e00500970000402003009711100970000400c02410140242b7000d80200300839050097000910100800c390740970013e4340300839050097
  | 7, 5, 9 => 0x800db9008060500970108200c02924390500980000800c0206c140a00970000800c02184060241370000820899008390500970108200c65008390500980000400c0243814154097000040201800c0209409700072020031681411009700004020ae00c020e4097000720204b00c5a0e40970000402003008398400970000406003008590e40970000400c8f0081b050097000600100800c390840970000c1800800c020e4287
  | 7, 5, 10 => 0x402293008390500970000c0100800c02800147000042dc1800c020e4097000040200225c59048097000040200300839928097000044488f008141100970000400c02044140241e7000044488f008390501e700004020990087f0500970000406003008390243870000402002048144c00970000c0100800c020e43670000800c021c0140a0097001590100800c070e40970000006003008390a00960000800c0203814064097
  | 7, 5, 11 => 0x800c020e4140640970000c0100800c022201470000402003008752d40970000800c023ec140a00970000800c02050d40a00970000406003008390f8097000040200300814a5809700004020b20e414a540970000400c020e4541540970025f0100800c02108097000910100300839154097000720205a0e4140340970000402003009d3018097000040200300a940500970000800c020bc140a0097000600100800c670e4097
  | 7, 5, 12 => 0x72208033a4390500970000c0100812c030e41d7000910100800c02164097000600100800c02270097000780101800c020e40970000c0100800c020514270000c020030080e050097000040200300839a60097000040229700c020e409700004020030e4c10740970000400c0206c14024137000a2020030099d0500970000444803008110501e7000044484b00c02044097000040200300859050b4700004020030083938c097
  | 7, 5, 13 => 0x400c02018b51540970000400c0206d240500970000c0100800c0250c14700004020650083905038700000020030087a0380960000800c022c014a7409700004020033dc02018097000040209000c110500970000c0100800c141101d700004858030081105009700004020030085915009700008a700300839050097000040200300839a6c0970000800ce600839050097000040200300839a680970000800c020e414a64097
  | 7, 5, 14 => 0x402003009d30dc097000721800800c020180970000c010080e4140740d70000402003008112d4097000040f00319c390500970000c0100800c0203814700004020030080701809700004448020441403409700004020030080602479700004020990083905005700004020f900c02018097000040205904821050097000600100800c9f0e4097000600100800c340e40970000402003044210500970000c0200300811050287
  | 7, 5, 15 => 0x40204b00c021580970000402003008421600970000800c390d81d0a0097000600100800c02290097000040229f00c020e409700004060030083903409700004a7803008141100970000c0100300814110557000040200319c110500970000402003164142f40970000800c021fc140a00970000c0104b00c020e4557000e20100800c220e4097000040208d00c021100970000400c020e4c1154097000500204b00c02018097
  | 7, 6, 0 => 0x40200300814a8c0970000402003008593040970000c0100800d461cc1470000402003a88390500970010b02003008144c00970000406003008390251070000400c023a41b0500970008200c020e414026a170000444803008370500970000c02003008590381470000c0100800c020e4237000910300402003008447000040200341014074097000040200322814074097000040200300839a800970000c0100800c020e4587
  | 7, 6, 1 => 0x6002003008060a0097000d50100800c020e479701008240030e4140246e80000c010020e4140345570000c0100800c460e41470000c0100800c63008397000600100800c0229c0970000410003008390500970000002003038210500960000c0100812c0300859700008748030080e0500970011231c030083905009700004020990e41407409700060010080ec020e4097000040208d00839034097000500200201814034097
  | 7, 6, 2 => 0x4020030d011050097000040200300839052a570000400c110501d0242b7000040603f00c020e409700113010030081b050097000600113e00c020e4097000600100800c021b40970000402003678140740970009103004020020e40d7000045d403044140740970000400c3906c140740970000402003628390500970000812c03008440a0097000040200300aa4018097000040200215814034097000040200300814534097
  | 7, 6, 3 => 0x400c024381b0500970000800c020e4140a0057002380100800c020e40970000402003008590525870000c01008008590500d700004020020e414aa40970000402003008060d80970000800c397fc140a0097002a80100800c020e4097000040200300aa705009700004020c600859050097000043000800c020440970000400c024101415409700004022a60083e050097000040200327c110500970000400c0222814154097
  | 7, 6, 4 => 0x4060030085a0e409700004022a600aac05009700004448030081b0500970000800c0214c390a00970000800c02051090a0097000040200300839052ab700060020030083903809700008008141100d0a009700004264020e4141540970000800c0241c140a0097000040204b00c021a0097000600100800cac0e4ab70000812c020e40d0a0097000048100800c020e4097000890106a00c020e4147000040200300aaa050097
  | 7, 6, 5 => 0x800c020dc140241370000402099008590500970000c1c80800c5a0e414700004020030081435c09700004020020e41415c097010082cc030e4140240580000402048008060503870000c0100800c0286c14700004020031641407510700004020470e414074097000040f03b008390500970000800c0201814424097000600100800c020e41e70000800c02164144b80970000400c020182e0500970000800c0241c06050097
  | 7, 6, 6 => 0x60010082ccb20e40970000444803008143500970000400c022c81b05009700004498033a4141100970000800c025ac140a0097000040f0030086d050097000044984b00ce90e4097000600100800c02130097000040203b008110500970006002003008b00a009700004020021a014034097000600100800c022bc097000040204b00c06074097000040200300814ab80970000402003008610dc097000040200300aad050097
  | 7, 6, 7 => 0x44981800c020e409700004ac00800c020e41470000400c0206c5c050097000040200203812050097000044f803008110500970108209003008390500980100809003008060500980000000c0206c140a0096000780207700814110097000000101800c020940960000402003009d0050097000044f8030094e0500970000c0111223c020e414700004020030e414abcab7000040204b00c021d40970014f208030e414074097
  | 7, 6, 8 => 0x20030081f0500960000402003ad43905009700060010030e41d15409700004020020442d05009700004498e90e41403409700004ad003008110500970000800c02438140a0097000040200300ab3050097000040208f008390501e700004020060501d034097000040200300814ac80970000400c0206c140243870000800c02038ff0500970000400c02164141551070000411c020e414154097000040200300814ac4097
  | 7, 6, 9 => 0x40204700859050097002b72080300839050097000040200300906050097000040200300814291307000d5020030080e0500970000400c0206c3e0500970000402003008061600970000800c0203811050097000040200300839ad8097000040f0030081411009700004020032b011050ab700004020021d4140340970000c0111200c02044147000040f04b00c020e40970000412c03008061540970000c010080fc020f8147
  | 7, 6, 10 => 0x400c750501d1540970000800c0203814074097000600100800c590740970000800c020e4540a00970009102003008390a00970000800c0201814af0097002bb0100800c023ec1470000402003008060500970000402003008110501e7000040200300aba0500970000456003008391600970000800eb90e414ae00970000400c0206c141280970000800c021e839038097000040200300806024237000080085903812050097
  | 7, 6, 11 => 0xc1400800c0201814700004020b32c8110500970000c0100800c021381470000402003008610bc097001d82880800c020e40970000800c020bc14024137001e502003008060500970014f2080300859050097000040f0020e41403409700004008060500d154097000040200311806050097000040200318c0201809700004020d000c02044097000041a803118390502b700078010030081b050097000040204b00859048097
  | 7, 6, 12 => 0x14f00c020e414b0c09700060010030085915409700004022c200c020e4097000040203b19c390500970000c0100800c027dcfb7002c102003008060500970000400c020e414b002b7000040200300839afc0970000c0100800c021581470000402047008390502b70000400c0206c21050097000081dc020e414af8097001eb0100800c020e4097000040200300839af40970000402024008390503870000c0100823403008397
  | 7, 6, 13 => 0x4060033d8020e4097000040200300837050097000040200319c6d0500970000800c020e4c10a0097000040209000c141100970000402003008b0050097000040200300814b180970000800c390382105009700004022c500c020e40970000400c0206c14034097000000204b00c0203809600004020030d039050ab7000040200300814b100970000400c110501d15409700004020030082f050137000040200383439050097
  | 7, 6, 14 => 0x4020020e414b28097000040200300ac90500970000402003009f70e40970000831c03008390500970000400c020e414b20097000720200316806050097000047100300839154097000e21e0081dc020e40970000402003084141100970000c02003008141102870000400c020bc2e050097000040204b00c390840970000c0204b00c020e428700004020035dec70500970000400c0206c14025107000040200300a48050097
  | 7, 6, 15 => 0x402047009040500970010b0200300839050097000040fc030081b05009700004020030083997409700004022ce00c530e4097000040200300814b34097000044488f00806050097002cc0101800c020e40970000800c022201f0500970000831c03118390500970000402003008b51100970000402003051300740970000002002038140340960000402003008f40500970000400c020e414b2c0970000c0100800c028e4147
  | 7, 7, 0 => 0x48040800c020e40970000428c0800c020e4097000e20100800c02044097000040200300839026d170000400c020e455025ca70000416c0300839050097000040200300814b40097000040200319c141100970000c0100800c021a0147000040200300a8f050097000040204b00c670e40970000402039084140340970000400c020e41421c0970000c020020e4140342870000400c021d411050097000040200300814b3c097
  | 7, 7, 1 => 0x400c02051301540970000400c021681b050097000040200300ad60500970000400c02220140242b70006002003008060241370000400c021641b05110700004020030081139009700004020030081b050097002d50100800c020e41470000800c02410140a0097000040200300ad40500970024120803008390500970000800c02228140a009700004b4c0300839050097000040204b00c02b4809700004020020e4b5034097
  | 7, 7, 2 => 0x4020030e41d024797000040204b00c340e409700004020030082f05009700004020f900c3907409700004060030083909409700004022da00c020e40970000c0100800c021d41470000400c392d41d15409700004020030087005009700008264020e4140a009700004022d900c390500970000c0112600ce90e4147000040200300ad805009700004022d70083905009700004020670e4140340970000c0100800c060501d7
  | 7, 7, 3 => 0x402003008fb050097002dc0100800c020e40970005002003008145080970000300811050280242b7000040200300814350097000047a40300811050097000043000800c0211009700004022db00839050097000040200327c1411009700004020030d0141100970017500c02044140a00970000c1e0081dc020e4147000040200327c390501e7000040204b00c9f0e4097000030083906c140a0097000040200300806898097
  | 7, 7, 4 => 0x40200300ae005009700008b7c020e414b78097000040204b00c022900970000400cf70083915409700004498030081b0500970000402003009e20500970000c0103c00c020e41470000c0100300806050557000040600300839024ab7000040200300a6e05009700008208030080e050097000040200300814292dd7000042088d00c020e4097000040208d00c020180970000800c020e41f050097000040203b0086d050097
  | 7, 7, 5 => 0x600100800c0235c09700050020030080e0500970208200c0248039050098000600100800c02358097000a202003009430500970000400c0278014154097000910300402003008067000603540800c020e4137000040200300ae2110097000043000800839034097000040200300814b84097000040200300839990097000040209f0e414034097000600101800c020440970007216c031683905009700004020340e414034097
  | 7, 7, 6 => 0x400c02164b515409700060010030085906c09700060020030e41d0a009700004020039d83905009700004020033dc02164097000040200300ae30500970006001008368020e4097000040200318439074097000040203b008141100970000c01008008590481470000800c02164140a11070000400c0201c391540970000811c020e4140a00970000400c020e4550247970000400c5908414154097000043e40300839154097
  | 7, 7, 7 => 0x40204b00c021b40970000400c020e414ba1bd70000402003008590247970000400cde0085905009700004020f900c021640970000001003008110501e600000010080482105009600004021d200812050097001e5b9c0800c020e4147000040200300a280e4097000040200300839b980970000800c02b94140a00970000402003008399e40970000402002050a40340970000812c03008060a00970008200c020e414b90097
  | 7, 7, 8 => 0x400c027d01415409700004020030087f050097000044f803008141100970000402003008071640970000800ce10080e0500970000402003008593ec147000044f803008390501e700004020030e473050057000040200300ae9050097
  | 8, 0, 0 => 0x402003008393d014026000010c00208200c020e409800078020030083905028026000000040204b00c02110097000040200300839051e8026000000600100800c020180970000402003008390dc140260000100800d4600806050098000040204800c02044140260000100800c022c039050098000600100800c020e4090ae0000100800c020e4149f40980000800c020e43e05028026000180045d40800c020e409800004020020e4140740d026000000a20200300839050097
  | 8, 0, 1 => 0x45d40800c02044140260000100800c020e41b0500980000800c020e414034280260000100800eeb00839050098000040200300839052ea02600018004020030083910809800004020036e4020e4140260000100800c020e414a74098000040220600c0205044026000930040200300811050098000000100800c0214c39025c000000402003008144240970000001008008141100d025c00000040200300907050097000000100812c020e40d025c00000040200300839050057
  | 8, 0, 2 => 0x720100800ce90e4140260000203f00c020e4140a0098000000100800c0243814025c000100800c020e4fb050098000040200300839050d40260000100800c02164144c0098000040204b00c0214c3902600000000010030081b0500960000402003008390bc1402600003004020030080605009800004022ec00c020e4140260000106a02003118390500980000402003008391c014026000020030083905028025108000040200300811050090ae000010030083905055774098
  | 8, 0, 3 => 0x402003008390524e026000140040204b00c020e409800072180040200300839026000020030085a0e4140a00980000c35404020030083905200053c082080300839050098000000100800c020e454025c0003004020030083904414800000244040200300839025c00010082080300814110098000040208212c0300839026000012070200300839050098000040200300814290440260000100800eed00839050098002bb0100800c020e4140260000100800c020e414b00098
  | 8, 0, 4 => 0x40200300859050092ae000010086840300839050098000600100800c020e4280260004980800c020e4140a00980000400d9300839050550260000100800c020e414ba00980005001008008390500d026000010030083905055024ab800004020030083905009a860000100800c020e47f050098000600100800c020e4550260000100800c02164120500980000402082008390500d0260000300402003008390501d800004020030083905009542000140040200300814110098
  | 8, 0, 5 => 0x40200300839051090260006680402003008390500980000003004020020e414035c000100800839050440340980000402003009070e4140260000100800c020e414bb8098000720100800c02044140260001800402003008391cc098000040204800839050090e20000100800c020e414a5409800000030040200300814111c000000c0100812c03008397000040204b00c020e444026000180040200300839018098000000100800c020e4c1025c000100800c021d414154098
  | 8, 0, 6 => 0x487c0800c020e4140260000100800c020e6f00500980000c012e702003008390520001800402003008390247980000001008264020e414025c00010081200300814110098000040204b12003008390260000100800c02044140a00980014f0100800c390501d026000000040200300904050097000044480800c0250c1402600000004020030088a050097000048380800c02050440260000300402003008fb05009800004020030081105055026000bbc040200300839050098
  | 8, 0, 7 => 0x14f010030083905055026000012f202003008390500980000485803008390505502600001008120020e41403409800004020030090e0e4140260000100800ef1008390500980000402003008060501d0260000000400c02044140242b70000402003008111cc1402600018004020031dc020e4098000000117500c0204414025c000000400c020e41b050097000047a40800c0201814026000354040200300806050098000600100800c0201c390260000100800c0201811050098
  | 8, 0, 8 => 0x40204b00c020e4090ae000794040200300839050098000000100800c0216414441c0053c040200300859050098000000100811c020e414025c000117502003008141100980000402003008392d455026000011750204b00c020e4098000600106a0200300839026000030040208200c020e4148000040200300811050096c600001008bcc03008390500980016c0300402003008390520000100800c020e414af009800004020030085903814026000adc040200300839050098
  | 8, 0, 9 => 0x1008008060500d025c00030040223a00c020e41480025f18004020030083902600001008008390500d0242b800004020031dc020441402600001175020020e414034098000600100800cac008390260000014f2080300839050097002c10100800c020e4140260000100800d9f00859050098000000100812c0300806025c000100800c02044370500980000018004020030e41d025c00030500100800c020e4148000040200300814110090ae0000100800d460e414074098
  | 8, 0, 10 => 0x180040200300859025c000100800c020e41488c098000040200351802164140260040200300839050090e0ab9000040200300839052af0260000106a02003008110500980000800c020e4140a0092ae0000300402003008390504480000c0100800c02664390520000100800d7700839050098000600100800c8f008390260001c8040200316839050098000001800400c020e455025c0018004020b300c020e4098010082084800c020e41402640001003518020e414154098
  | 8, 0, 11 => 0xc0100300839050550260000100800c020e50405009800004020030083922814026000180040200300839024138000600100800c020e4580260000100800cac00811050098000040200300811050d40260000124102003008390500980000402003008390500968a000020030083905028750098000040209000c020e41402600000004020030441407409700004022ce12c030083902600003004020030e41407409800000010030087505055025c00011ae0200300859050098
  | 8, 0, 12 => 0x402003008390521a0260000117500c020e411050098000720100812c03008390260000100812cbf00c020e4098002f70100800c020e4140260000100800c020504435c0980009103004020030083902600001008bd80300839050098000040200323c020441402600001008bd40300839050098000040208200c02018140260000000400c02044141540970000402003008068a814026000010082cc03008110500980000c0100812003008390520000100800c020e414026f48
  | 8, 0, 13 => 0x49340800c020e41402600001008be403008390500980007201008008390500d0260000100800c3400839050098000600100800c023a4390260000100800c0205044154098000040204b00c020e4550260000000402003008144c0097000040218000c020e4140260000100300839044140242b8002f80100800c020e414026000030040200300859050098000040200300a490e414026000140040200300806050098000720100800c02050440260000100800c6500839050098
  | 8, 0, 14 => 0x100800cf700839025c000000c0100800c02018147000040200300806050440260000100812c03008390180980014f02003008390502802600001008008390500d154098002910100800c020e4140260000300402003008390502b8000040208200c020dc140260000100800c02050440a0098000040204b00c020e4280260000100800c020e414b900980000402003008590e414442000030045d40800c020e414800004020030e414076fa0260000100800c0204414024138
  | 8, 0, 15 => 0x4020020e4730500d0260000100800c023a411050098002fb0100800c020e414026000180044480800c020e409800004020020e4060500d026000010030083905055648098000000100800c0201c39025c00000040200300839024797000000100800c5908414025c0000004020f900c020e409700004021d200c021641402600001008008390500d0a0098000040200300873050440260000100812c03008391cc0980000001003008392d455025c00010088c00300839050098
  | 8, 1, 0 => 0x4020031dc0205044026000180040200300839024388000044480823c020e4140260000006002003008390a0097000d50100800c390501d0260000000402003008610e40970000800d4600839050280260000100800c390441407409800078010081dc020e41402600001003008750e4141540980000402003bf4020e4140260001800402003008590e4098000040204800c02018140260001800402003008b20e409800004020038ac0201814026000bf0040200300839050098
  | 8, 1, 1 => 0x1008120020e4140e1c000106a020030081411009800004020b300839050090e2000011750200300806050098000041a80812c03008390260000100800c02018140267a8000000100800c0222014025c001e0600100800c020e4098000d5010030083905055026000010030083904414154098000044480800c02044140260001800402003008390f8098000040230000c020e4140260000100800c020e414026ff8000000100800c020e436025c000100800efe00839050098
  | 8, 1, 2 => 0xc0200300839050280260000100800c020e4144c0098000040200300839051dd02600001008008390500dba8098000040200300839050132ae000354040200300859050098000000100800c141101d025c000100800c0216411050098000000100812c030e41d025c000100800c022c811050098000000100800c0205142025c00030720100800c020e4148000042080300839050090ae0000100800c02018140242b800004020030d0390500904e00001003008390501d154098
  | 8, 1, 3 => 0xd90100800c020e41402600000004020390501d034097000600100800c020e40d02600000004020030080e0500970000402003c04020e4140260000000c0100800c023ec147000040202400c020e4140260000100800c020441402438800004020032b002050440260000300402003008390505580000402003008590501d0260000100812c032b0020e4098000041a808008390500d0260000100800c020e41471409800000020030081105028025c00000040200300943050097
  | 8, 1, 4 => 0x100800c020e40908dc0003004020030083901814800004020035dc0204414026000010082b0020e414034098000000100800c020e458025c000100800c8f00814110098001f20100800c020e4140260000000400c0205044154097000600100800c020e409442000010082cc03008141100980000402003009200e4140260000000412c030083915409700004020b312c03008390260000300402003008390502880000402003008110f814026000c08040200300839050098
  | 8, 1, 5 => 0x402003008390515b0260000100800c020e4149f80980000800c020e4140a0097be000180040203f00c020e409800000010020e41403455025c0000004020031183905009700004020b3008390500d026000000040200318c020e4097000040200316439084140260000300402003008391cc148000000100812c0300859025c00013030200300839050098000040200300811ab014026000000040200351873050097000780100800c02044140260000000800c021640e050097
  | 8, 1, 6 => 0x40200300839051d40260000100800f06008390500980000402003008110500944200001126020033a439050098000044480800c9f0e4140260000100800d9300839050098000040208200c390501d0260000130502003008390500980000402003008110500d02600018004020030085a0e4098000040204b00c020e40908e0000100300839050558540980000402003008141100904e0000100800c390501d027048000040204b00c020e40904e000000040200216414034097
  | 8, 1, 7 => 0x42080300839050550260000100800c020181415409801008208b300c020e4140264000100800c0205044424098000000111223c020e414025c00180044980800c020e4098000040211700c020e414026000010080fc03008110500980000c0100800c77008390520001c8040200300806050098000500100800c390501d026000c1c04020030083905009801008208032b0020e41402640000072020031683905009700004020020e4140340904e0000100800c020e414980098
  | 8, 1, 8 => 0x4020030e4141101d0260000100800c020e414026dd800004020030083905142026000010082080300859050098000000111200c0204414025c00000040203f0083e05009700004020032b039050092ae0000100800c021681105009800004020030080605028026000030041a80800c020e414800004020030e414077080260001400400c020e414154098000040200300839220140260000100800c023a414110098000040204b00c023a439026000010080f00300839050098
  | 8, 1, 9 => 0x100800c0213814025c00011120204b00c020e40980000800c020e414074280260000100800c020e40e0500980000c0100800c020e4fb0520000100800c020e414b0c0980000c0100800cac008390520000100800c020187305009800004020b300c39050092ae0003540800c020e4140a0098000500100800c02164140260000200300839044140a009800004020030083950c140260000100800c020e4140241e800004020023a4390500d0260000000c0100800c390501d7
  | 8, 1, 10 => 0x720105b00c020e414026000000040200300856050097000040230900c020e414026000030040200323c020e4148000040221600c020e4140260000000c01003008390505570000402003808020e41402600003004020b300c020e41480000400c020e41411055026000012090204b00c020e4098002bb030040200300839052000000040208d00c020e4097000001400800c0201814025c00011260200300811050098000044480800c02050440260000111202003008390501e8
  | 8, 1, 11 => 0x4c2c0800c020e4140260000000812c03008390a009700008b7c0300839050280260000000c0100800c02164147000040200300859050440260000100800c02018370500980000402003008b2050440260000100812c03008590e4098000040200367c020e41402600001112020020e414034098000040200300b0a0e41402600001008120030e4140740980000402003518391cc140260000009103004020030083970000800c0216439038140260000100800c022c0140a0098
  | 8, 1, 12 => 0x780100800c020504402600001175020030e414074098000780100812c030083902600001008c300300839050098000000100800c021a014025c0000008008390500d0a009700004020030083e050440260000104800c020e4141540980000c0100800c020e41404e00001008008590e414034098000040200300814110090e20000100800c7700806050098002cc1800402003008390260000100812c8d00c020e40980000400c020e4141557c0260000000800c02050440a0097
  | 8, 1, 13 => 0x100800c021d414025c000100800c02438140242b80019a0300402003008390520000100879c4b00c020e409800004020030082f018140260001c8082080300839050098000000112600ce90e414025c000000402003018140740970000c0100800e90008390520007180402003008390500980000402003008390530e0260000100800c390501d0242b8000040230d00c020e414026000010081200300859050098000041a80800c0201814026000011ae0200300839050098
  | 8, 1, 14 => 0x4020b300c02018140260000111200c020e411050098000040203f008390f8140260000100800f1000839050098000040200300806680140260000100800c02050440340980000400c020e414154090ae0000130f0200300839050098000600100800c020e4092ae0000117500c020e414154098000720100800c021fc140260000300402003008e90e4148000001e0081dc020e414025c000100800cac00806050098000040215d00c020e4140260001e004020020e414034098
  | 8, 1, 15 => 0x4ad00800c020e4140260001400800c020e4140a009800004020020e41403409bd2000000040200216412050097000044f80800c020e4140260001a80831c0300839050098001d60100800c020e4140260000100800c02164140242b8000040200300839052be0260000208200c020e4140a0098000045d40800c02164140260000100800c0205044025108000040200323c02018140260000100812c0300839025108000000103c00c020e414025c000000400c0201814154097
  | 8, 2, 0 => 0x4021a100c02018140260000100812c030085a0e4098000040203f008390500d0260000100800c0204414024ab80000402003008060500904e0000100812c03008393ac09800004020030083915814026000388780100800c020e40980014f0100800c02158140260001c80402003008390500580000c0111202003008390520001400800c020e40605009800004020030084e0e414026000010080fc030081411009800004020020e41403409442000010080fc4b00c020e4098
  | 8, 2, 1 => 0x720100800c390501d02600000004020030e421050097000000300800c020e4140a1c000100874803008390500980000800c020e41411028026000564600100800c020e4098000040200300839050097be0003540800c020e4140241380000001008240030e414025c000300402003008590e4148000000000800c02038140258000300402003008b20e4148000600100800c80008390260007940c0100800c020e4148003110100800c020e4140260000100800c0216814110098
  | 8, 2, 2 => 0x402003008680e4140260000300402003008390f81480022d0100800c020e414026000020030083905028ae0098000d50100800c020e41404e0000100800c390501d154098000044980800c02050440260000208200c7700839050098000044980812c0300839026000388600100800c020e40980000400c020e414154096f60000000402003008392d4097000040200300839c48140260000300402003008390503880000402002168390500d0260007c0040200300839050098
  | 8, 2, 3 => 0x4c500800c020e4140260000106a00c020e4140242b8000081200300839050280260000100800c39018140740980000449808008390500d02600001008a98030083905009800004020030e41407428026000030780100800c020e4148000720100300839050550260000100800c02220110500980000420803008e90e4140260000100800c023a406050098000040200300839052fa02600053c600100800c020e409800004020030083905009c4e000000040200319c39050097
  | 8, 2, 4 => 0x600100800d46008390260000300402003008390511080000400c020e4060505502600002003ae4020e4140a0098000044488200c020e4140260000111202003008060500980000c0100800c020e4140360000100800c02164141540980000400c020e414154280260000100800c020e71505009800000010c00200300839025c00000040200327c39050097000000100800c340e414025c000100800c021d43905009800004020036d8020e4140260001c8040200300859050098
  | 8, 2, 5 => 0xc010080fc03008390520000100800c020e4146b40980000800c020e4140a0090ae000000040203b00839050097000047a40800c020e4140260000100800c0216406050098000040200216439048140260000100800c022c806050098001750200300839050280260000100800c020e4140271680017918004020030083902600001003008391cc14154098000040200300859050280260007780400c020e414154098000000100800c02050a4025c0053c040200300811050098
  | 8, 2, 6 => 0x820803008390500904e000a440c0100800c020e414800000020030083903814025c000100831c0300839050098000000100800cac0e4142adc0003004020030085a0e41480000402003008060f8140260006c004020030085905009800060010080600300839026000000044f80300839050097000000100800c021b414025c000100800c02018140243880000402003c5c020e4140260000100800c770e4140740980000402003008591cc140260000000800c02018140a0097
  | 8, 2, 7 => 0x10082ccb20e414025c0001008c6003008390500980000002003008b005028025c0000004020d000c020e4097001d50200300839050280260001c80402099008390500980000400c7700839050550260000000402003008390501e700000180040200300811025c00011600200300839050098000780100800c02018140260000106a020030e4140740980000c1800402003008390260000100800d460081105009800004020030083e1cc1402600001008b7c0300839050098
  | 8, 2, 8 => 0x4020020e4140355b0260000100800c021641b050098000041a80800c02164140260000100800c0201814025108000040200323c390501d0260000000400c390501d15409700004020b300c390501d0260000100800c0201814034098000040200300814110092ae0000100812c0300839024ab8000041a803008390505502600001008818030083905009800004c640800c020e4140260000100800cac0e41407409800004020031dc0216414026000030044980800c020e4148
  | 8, 2, 9 => 0x40200300839050a40260005b00402003008390500980000800c020e414154280260000100800c020e4140270480000400c8f00839050550260000100800cac00859050098000042cc030083905055026000010080fc0300806050098000720200300839050280260000000402003164140740970000457c0800c020e41402600001008008390500d024ab80000c0100800c02044140260000100800c0241c140241380000400cac0083905055026000012e70200300839050098
  | 8, 2, 10 => 0x400c020e414ba055026000448a202003008390500980000800c020e406050280260001e0040200300870050098000040228412c03008390260000100800c0205044026dd80031a0100800c020e414026000000040200300839390097000040200323c02164140260000000400c021641415409700004020b300c0216414026000020030083905028b7809800004020030085a01814026000000e20100800c020e4097000041a80800c020e4140ae0000100800c390501d024138
  | 8, 2, 11 => 0x402003008390530802600053c040204b00c020e4098000040204b00c020e4e402600001008c700300839050098000041a80800c0241014026000010088e80300839050098000044980800c02018140260000100800c020e454024138000040200300b1b0e414026000388040204b00c020e40980000402003008390500901600002003008391cc140a00980000400c020e4141540904e0000100800c020e46d05009800004020030e414076ee026000010a20200300839050098
  | 8, 2, 12 => 0x4020b300c02228140260000100816c0300839050098000049080800c020e41402600001003008e90e4141540980014f01008008390500d026000180040200300839074098000000100800c0218406025c000000800c02018140241370000800c022c0390502802600002003008390527d0a009800004022a600c0204414026000180d50100800c020e4098000600100800c020e411026000000600101800c020e40970014f0100800c02050440260000100800c0216414024138
  | 8, 2, 13 => 0x800c020e4140a29d0260000100812c03518020e4098000044980800c023d014026000354040f0030083905009800000010080600300839025c000100800c020e414024b4800004020038ac020e4140260000106a02047008390500980000402003008e91641402600000004020030084f0e4097000048380800c020e41402600001112020030e4140740980000c0100800c020e4142ae0002240402003008390500980000402003008390517c026000020031dc020e4140a0098
  | 8, 2, 14 => 0x4020030e414074090e20000006001008008390340970000402146008390500d0260000100800c020441407409800000010030085906c14025c000000800c390501d0a00970000444803008390505502600001008008390500dc780980000402003164390501d0260001a80800c020e4140a0098000d50100800c0204414026000c74040200300839050098000000100800c02050d7025c00000d5020030083905013700000180040200300844025c000100800d4600814110098
  | 8, 2, 15 => 0x106a00c020e4140adc000200323c020e4140a0098000780100800c390501d02600001008c8003008390500980000000c020e41415428025c00020b300c020e4140a0098000040200300b1f0e4140260000100800c020e4140267a80000400c02164390505502600001003008b20e41415409800004020030e43e0501d0260000111202003008590500980000800cac008390502802600001008008390500dc380980024c0100800c020e4140260000100800eb900839050098
  | 8, 3, 0 => 0xc53c040200300839052000354040200319c39050098000780100300839050550260000100800c390501dc840980000001008008110500d025c000100800c020e4140265880000c01008008390500d0260000100800c02164140243880000400c020e43e050550260000000800c02164140a00970000402003008b216414026000000040204b00c020440970000c0100800c020504402600001003008390505502438800000010080083904814025c00030040204b00c020e4098
  | 8, 3, 1 => 0x100800c020dc14025c000000402003008b00500970000402003008610e4060260001e00402003008590500980000800c020e4060500904e000140600100800c020e40980000402003c8c020e4140260000100800c390501d025108000047540800c020e414026000020030083905028024138000046340800c020e4140260000100800c021643e050098000040200300806050092ae0000100800c390501d034098000600100820803008390260000100800c020e414027228
  | 8, 3, 2 => 0xc0100800d46008390520000100800c0216414034098000040228b00c020e4140260000000416c0300839050097000044486a00c020e4140260000100800c020e414025bd80000400c020e414154094420008b404020030081411009800004020030085908414026000010080fc030e4140740980000400c020e414034550260000000402003008f405009700000020c700c020e414025c0001008c9003008390500980000402003008390502b0e20001c804020030e473050098
  | 8, 3, 3 => 0x400c021643906c14026000000040200300870050097000500100800c0204414026000354040203b00839050098000000000406003008390258000103f00c020e414154098000000100800c0206c14025c000100800c0201814508098000040200300859050094420000100800c020e41435c09800000030600100800c020e5c0001008208030081105009800000180040200300842025c001800402003008391100980026b0100800c020e41402600002003008e90e4140a0098
  | 8, 3, 4 => 0x14f0108200c020e41402600053c040200300806050098000600100812003008390260004480800c020e4140a0098000044980800c390501d026000013260200300839050098000000100800c023ec14025c00010030085a0e414154098000000100800c02050d4025c000100800c0205044814098000d50100800c021b414026000010080fc0300859050098000000100800c020bc14025c0030c04020030083905009800004020036d80205044026000c94040200300839050098
  | 8, 3, 5 => 0x1b00100800c020e4140260001c804020032b0390500980000402003008141101d0260000100812c03008390740980000800c0216439050280260000112600c020e41415409800004ca00800c020e41402600002003008b20e4140a0098001de0100800c020e4140260000100800c020e727050098000d50100800c02050440260000000c0100800c02044147000d50100812c03008390260000100800c0204414110098000040204b00c020e4110260000100800c0216859050098
  | 8, 3, 6 => 0x72010082cc030e4140260000100800c020e414025b18000044980800c0216414026000020030083905028024388000000100800c390d81d025c0000004020030087f050097000d501008008390500d0260000100800c02046c7050098000040200300814111b5026000010080083904414034098
  | 9, 0, 0 => 0x100800c020e43e0500980100800c020e4140243880000800c020e4140a00970100800c02164390500980100800c022c8390500980111202003008390500980100800c023a4390500980100800c020e4140241380000402003008590500970100800c8f008390500980000400c020e414154097010082cc03008390500980100800cac0083905009800004020030e4140740970106a02003008390500980100800c7700839050098
  | 9, 0, 1 => 0x40204b00c020e40970100800c020e4140740983540402003008390500980100800c020e411050098000040200300811050097030040200300839050098000600100800c020e40970100800d460083905009853c0402003008390500980100800c020e414024ab80112602003008390500980100800c0216839050098010080fc03008390500980100800c020e4140251080100800c020e4140340981e0040200300839050098
  | 9, 0, 2 => 0x100800c020e4730500980100800c020e4060500980100800c020e4140a00980100800c020e4141540981c80402003008390500980000402003008060500970100800c020e4140242b80117502003008390500980100812003008390500980000c0100800c020e41470100800c020e41411009814004020030083905009801008208030083905009800004020020e414034097000040200300814110097
  | 10, 0, 0 => 0x40200300839050097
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
  | 0, 0 => 0xff000000000dbc3c03f03c8daf0f0000000000003f3cf30000ffff00fc000fc000000000000ffff000000003ffffffff00000000ff000ff03fc003ffcff0fff0000fc000ffc3c03f03fcffffffffffffffc003f0000c2c00000cc0360000000000000000
  | 0, 1 => 0xcc0360003333f8000cad0ffff000000000003f3cf30000ffff00fff00fc03ffc00300f00000000000003ffffffffffff0000cc0360000003f0000c2c0ffff33fc9ffffffc0ffff3d3fffffffffffffc0000000000000000fffff0003ffffc000fff0
  | 0, 2 => 0xff0360000003f0000f3c00000ff000ff0000003cf00000ff0000fc000fc00003c030000cccccc036ccdb3338b2cacadaffff0000000000000000000000000ff000ff0000003cf0f30c0000f0e380000003f0000f3e00000ff036ff00000000000000
  | 0, 3 => 0xffff000000000003f000000000000fffffff0000000000000000ffff03fff003c3fc0fc0300ffff0000000d80000000000000000fffff0000003f0000f3e0ffffff036ffd80000000000000000fffffffffffc0c30cffff0000cc0360003ffffc000cad0
  | 0, 4 => 0x3f000000000000ff036ff03fc003ffcff0f0000c00300000003f0000c2c00000fffffff03fc003ffcff0fccccff036ffd8000000000000ff000000000dbc3c03f03fcdfff0000fc000fc00003c03f0ec0000ffe3e0000003f0000f3e0
  | 0, 5 => 0xffffffffffffc003f3cf300000000fffff0000003f000000000000ff000ff0000000000f300ff0000fc000fc00000000f0e00000fffff00000000000000000000ff0360003ff3f8000ffd0ffff33fc9fffc00003fff352f0000ffffffffc00000000ffff
  | 0, 6 => 0x3f00000000ccffff03fffdb3f3ff2fecbdaff000000000dbc3003f03fcdfffff00fc000ffc3c03f03fcfffcfcff036ffd8003f3cf300000000cc0360000003f000000000000ff0360003ffffc000ffd0ffff33fc9fffcccc07fff352f
  | 0, 7 => 0xf0f0ffe38ffe3fc3f3fffffef0000f0000f00000003cf0f30c000033fc93327ffc0c30c3d370000fffff0003ffffc00000000000ff000ff03fc003ffc0000ffffcc036ccdbfc003ffcca0af0f0f0e38f0e0003f3cf3f3ec0000ff000ff00000000000000
  | 0, 8 => 0xff000ff03fc000000ff00ff0000fc000ffc3c00000fcf0ffffcc036ccd8003f3cf3c2c80f0f0f1c70f1fffc0c30c0c130f0ff01c7f01c03c0fcf0f31cf0f0c0030c0c0003f3cf3c2c8ff0000fc000ffc3c03c03fcfc0000fffff0003fc3f0000ffe0
  | 0, 9 => 0xccccfc036fcdb3338befafbdef0f0ffe38ffe0003f3cf3f3ec0000cc0360003ffffc000fed0f0f0f0030f0c0003f3cf3f3ccccccff036ffdbff38bffeffdfffff00000ffffffc0ffff0c1f0000ffe38ff00003f0000f3e0ffffffffffffffc003ffcff0f
  | 0, 10 => 0xffff00fff00fc003f000300e0f0f0f0e380000003f3cf3f3e0ffff00000fffc00003fff000fffffcc036ccdb3338b2cacadacc000000000dbc3003f02fcdff0c0f0e30f0e000383cf3f3ec0f0ff0e38f0e3ffc0c30cf3ecfffff0e38f0e3fffffffff3ec
  | 0, 11 => 0xffff000000003fc3f3fff00000000fffff000000000000f3e0ff00fffff00ffc3ff3f03ffff000000fc0000000000000f0e0000000fc00003ffffc000fcf0ff00000000003c3c03f030000ffffffffffffc003f3cf3f3ec000033fc93324000000003525
  | 0, 12 => 0xff0000fc000ffc3c03f0300000f0fcc036ccdbffc0c30ccada0000fffff0003fc000000ff00fffff3ff9fffc003f3ffff7efcccccc036ccdbf338bfcafedffc000000000dbc3003f03fcdffcfccc036ccdb333fbefbcadaffffcc036ccdbffffffffcada
  | 0, 13 => 0xf00000e0000e000003cf3f0ecff0000fc000fc000000000000f0f0f0e38f0e0003f3cf30000ffff00000000000003cf30000000033fc93324ccc041043525fffffffffffffffffc000fff0f0f0fce3ef0e3fffffcf3fbfcfff0f0ff8f0fc003f3cf3f3ec
  | 0, 14 => 0x3fc003ffc00000000fffffffffffc0fffffffffffff0e38fffc003f3ffff3efccc0f0030f0dbc3383ff2ffdff00000e0000e000003c03f0ecffff00fc000fffffffffffcff000000fff00fffc003ffc00f0f0f0f0000f000003f3cf3f30c
  | 0, 15 => 0xf0f000e0000e0003f3cf3f0ec0000ff036ff03ffffc000cad0ffff00fff00ffffffc30f0cf30000fffff0000003f0000c2c00000fce3e0003ffffc000fbf0ffffcc036ccdb333fbefbcadaffffcc036ccd8000000000000ffffff000ff03ffffffffff0f
  | 1, 0 => 0xffff00000fffc00003cf3000c0000000000003fc3f3ffc0000ff0000fc000ffc3c03f03c8da0000ff000ff03ffc03ffcffdff0f0cc036ccd8003f3cf3cada0000000000003ffffc0000000ccccff0360003ff38bffeffd00000cc000cc03fc003ffcca0a
  | 1, 1 => 0xff0000003fc000000ff00f000c0e3000e0003f3c03f2ec0000ff0360003ff388000ffd00000ff000ff03c0003ff0ff0fff0000fc000ffc3c03f03f0ecf000f0e00f0e000003cf3f3ecffff00000ffffffffffffffffffffffffffffc003f0000f3e0
  | 1, 2 => 0xccccff036ffdb3338befafbdeff0000fc000ffc0003f03fcefffffcc036ccd80000000000000000f0ff80000003f0000f3e00000ff000ff03ffc0fffcff1fccccff036ffd800383cf2f3cccccccc036ccdbffffffffffffff0000fc000ffffc03ffffcff
  | 1, 3 => 0xfc00003c3c03f00fcff0000fffff0000003f0000fff0ff0000fc000fc00003cf3f0ec0f0f3ffcf3f3fffc0c30c3d370000cc000cc03fc003ffcfe0ff0f00f1c7f0e3ffc0fcf30c1c0000000000003fc003ffcfc0ff0f0fce3ef0e0003f3cf3f3ec
  | 1, 4 => 0xf0f0c0e30c0e0003f3cf3f2ecffffff036ffdbff3fbfffffdf0000fffff000000003fff000ffffffffffffffffc0c30c0c130000ff036ff03fffffffcffdf0000000000003fffffffc0000ff0000fc000ffffc0ff0ffcffffffcc036ccd8003f3cf30000
  | 1, 5 => 0xfffffce3efcf8003f3cf3f3ecffffff036ffdbfc003ffcff0f0000cc0360003ffffc000fff0fffffffffffffc3c03f03fcffff0000fc000fc000000000000ffcccc036ccdb3338becbcada0000cc0360003ffffc0000000ffff000000000003f3fff0000
  | 1, 6 => 0xff00ccff600ffffffff03feff0000000000003c3c00000c8d0ffffcc036ffff3338bfffcadffff0f0ff8f0fc000000000000ff00fffc0ffffffc03fffffff0000000000003c0003f00fc0ff0f033fc93324003f3cf33525f0f0ffffffffc003f3cf3ffff
  | 1, 7 => 0xcccc000000003ff38bffe00000000000000003ffffc000fcd000ffff03fff03ffffc3fc0f1300ffff03fff00003f00f00300ff00ff03fff03c3c03f030300000000fc90027ffffffffffff0000ff000ff03fc003ffcf30c00000c0060003ffc0c0000810
  | 1, 8 => 0xffff000000003ffffc00000000000ff000ff03fc003cf0ff0cffff0000000dbfffffffffcdf0000f0fff0000003f0000f3e0ffff00fc000ffffffffff0000ffffffffffffc003f00000000ccccff036ffdb3338b2cacadacccccc036ccdbfffff2cacada
  | 1, 9 => 0xff00cc000ccdbffc03fffcadaffffffe3efff8003f3cf3f3ecff0000fc000ffc3c00000c8d0ffffffffffffc003f3cf3c2c80000fc0360003ffffc000fbd00000cc036cc03ffffc000cad00000fffffffffffffffff000000ff0003f0003c03fff00fc0f
  | 1, 10 => 0xf1c70003ffc0c0000c100f0f0c0060c1bffc0c30c0812fffffffffffffffffffff0000ffff0f1c7ffffffc0ffff0c1fccccff036ffd8000000000000cccccc036ccdb333fb2cacadafffffffffffffffffc000cad0cccccc036ccdbff38bffecada
  | 1, 11 => 0x3c0003ff0fc0f0000fffff0003c3ff0000fff0ff000000000db03003e03c8daffffcc036fffffff8ffffcedfcccccc036ccd8003f3cf3f3ec0000ff000ff03fc003ffcca0a0000fffffffffffffffffffffffff000000003fffffcf30000
  | 1, 12 => 0xfffffffff000000003ffffff0ffff000000003c3ff3ff300000000ff000ff03fc000000ca00333300fc9002400c740010020cccccc036ccdbfff8f3cecedbffffff036ffdbffffffffffdfffff00fc000ffc3ff3ff3fcffff0000000000000003c030000
  | 1, 13 => 0xcccccc036ccdb3338befacada0000fffff0000003f0000f300ffff0000000fffffffffffffffc0000e0000fbc3003f03fcffc0c0f0030f0c000383cf2f3cc0000f0030f000003f3cf0f3cc000000fc00003c3c00000fcf0ff00fffff00fc003f3c03f3ec
  | 1, 14 => 0xffcccc036ccdbf3f8bfcbcada0000cc0000003fc000000ca00fff000fc000fc003f3cf30000f000f0e3800e0003f3c03f3ecf0f0cc036c0c0003f3cf3c2c80f0ff0e380f1c003f030cf3e3ffffccff6ccfc000000000000ffffcc036ccd8003f0000c2c0
  | 1, 15 => 0x3f000000000000fffff0003ffffc000f3e0ffffff000ff03fc3f3fffff0f000000000000000003cf000000000000000000003f3cf3f3ecf0f0000000000003f3cf30000ccccff036ccdbff38b2caffdaf0f0f0e38f0e0003f0000c2c0
  | 2, 0 => 0xfffff0e38f0e0003f3cf3f3ecfffffffff0000003f3cf3f3e0f0f0f0e38c0c0003f3cf3f3e8f0f0f0e38f0e0003f0000f3e0ffff3ffcfffffffc0ffff3d3f00ff00fc0ff03c3c000fcfcf0000000000ffffffffc000000ffffffffff0003fffffcf3fff0
  | 2, 1 => 0xcc036cc03fffffffccadaf0f0ffffff0e0003f3cf3f3ec0000000000003ffffc0000000000000fc00003c3c00000fcf0ffff000000003ffffffff0c130000cc036000333388000cad00f0f000000003ffc0c30c0000000000fc00003c3ff0000fcf0
  | 2, 2 => 0xff00000000003ffc03fff0000ffff00fc000fc003f3cf3f0ec0000fffffff00003f3cf0f3ecffffff000ff00003f3cf3f30cfffffffff0003fffffffff3e00000fffffff03fffffffcffff0000fffffff00003f0000f3e0f0f0f0e38f0e0000000000000
  | 2, 3 => 0xf0f0f3ff9f3e4003f3cf3f7ed0000fce3e0000003f0000f3e0fff0c0030c0d8003f3cf3c2c8000000fc00000003f0000f0e0f0f0f0e38f0e3ffc0c30c0c130000ff0360003ffffc000cad0f00f0fe070fe03c00fc0ff0ec0000000000003c3c03f00fcdf
  | 2, 4 => 0xf0f0f1c70f1c003f3cf3f3ecff00fffff00ffffffff03ffff0000fffffff03fc3f3ffcffef0000ff000000000000000f300ffff00000ffffffc0ffffffff0000ff000ff0003ffc00300f00000000000000003f3cf00000ffff000000003c3c03f030000
  | 2, 5 => 0xff0000fc000fc3c3fc0fc03000000ffffffffc00000000f3ecf0f0fffffffe0000000000000ccccff036ccdb3338b2cafbda0000f00300000003f0000f3c00000fffff0003ffffc30cfff3f0f00f1c70f1c003f3cf30c130000ff036000000380000f3c0
  | 2, 6 => 0xfc00003c0003f00fcefffff00fc9fffc00003fff002fffffff036ffdbffffffff00000000000000003ffc0ffff0c1ffcfccc036ccd8000000000000cccccc036ccd8003f30c2c2c8ffff000000000003f3cf000000000000000003ffc0c30c0c13
  | 2, 7 => 0xcc000000000dbc3c03f03fcff0000fffffff03ffffc000fff0ffffcc036ccdbc3c03f03c8daf0f0f0e38f0e0003f3cf3c2c8ffff00000000000000000ffffffffcc036ccdb333fb2cacadaff0000fc000ffc3c03ff3fcffffffff036ffd8003f3cf3f3cc
  | 2, 8 => 0xffff00000ffffffffc000fff0fff0f0ff8f0ffc3ff3ff3ffffffffff0360003ffffffffffd0f0f0cc036c0c3fffffcf3cad80000f0e38f000003f3cf0f3ec0f0ffffffffffffc0c30cffffffffff00000fffc000003ff000000fffff0000003f0000f0e0
  | 2, 9 => 0xfffffffff0003fffffffffff00000f0e38f000003f0000f3e00000000000003ffc0c30cffffffffcc036ccdbffc0c30c0812ff00fffc0fffc00003cf3f3ec0000ff0360003ffffc0000000cccc000000003fffffffe0000ffff000000000003f3c030000
  | 2, 10 => 0xfcfccc036fcfb3338befbcadef0f0f0e38f0e0003f00000000fcfccc036ccdb3338b2cacada0000ff03f00033f3fc000cbd0f0f0f0e38f0e0003f3cf0f3ec0000fffff0000003f0000fff0cc000000000dbc3c03f03fcfff0f0ffe38ffe0000000000000
  | 2, 11 => 0xffffff003fffffcf0fffcffff000000003ffffffff000f0000fffc00003ffc00000fff0ffffffffff0e0003f3cf3f3ec000000fff000003ffc00000f00000cc0360003ffffc000fff0ffffccff6ccfffffffffffeff0000fffff3327ffffc000fff5
  | 2, 12 => 0xffff0000000ffffffffff000fccccff036ffdb3338b2caffdf0f0f0f1c70003ffc0c30c0c10ccccff03fffdb3338b2cacbdaffcccc036ccdbffffffcbcadaf0f0f0e38ffe0003f3ffff3efffffffffffffc003f3cf0f3ec0000ff000ff03fffffffcff0f
  | 2, 13 => 0xfcfcfc036fcdb333fbefbfbde000033fc93327ffffffffffff0000ffe380000003f0000f3e00000fffff0003ffffffffffffffffffffffffc003f3cf3fffff0f0fffffffe0003f3cf3f3ecf0f0ffffff0e0003f3cf3fffcf0f0f0e38f0e0003f3cf3ffff
  | 2, 14 => 0xff00f0ff800ffc3ff3f03ffffccffff03fffd8000000000000f0f0ffffff0e3fffffcf3fffc0f0f0f1c70f1fffc0c30cffffccccfc036fcd8000000000000ffff00000fffc003f3fff000fcfcfcc036ccdbfff8f3cecada0000f0e380000003f0000f3e0
  | 2, 15 => 0xf0f0000000003ffffffff00000000f0e00f00000003cf0f3ecfccccc036ccdb3338becbcadaf0f000000f0e000003cf3000c00ffff03fff003c3fc0fc0000cccccc036ffdb3338bffecadffffffffffffffffffffffcada0000fffffff03ffffc000ffff
  | 3, 0 => 0xf0f0f1c70f1fffc0ffff0c1fff00f0ff800fc003f0000f3e0c0c0c0030c0c0003f30c2c2c8fffffffff00fc000000000000ffffcc036ccdbff38bffecada000000e000000003f0000f0e0ffff000000003ffc0c30c0000fffffffffffffffffc0000000
  | 3, 1 => 0xf0f0070f03ffc0c30c0c130000f00000000003f0000f300ff0000fc000ffffffff03fcfff0f0ff000ff00003f3cf30000ffff000000003fffffffc0000ff0f00fc000ffffc0ff0ffcfffff0c0030c0dbc3ff3ff3cada0000000000003fffffffffcff
  | 3, 2 => 0xccccff036ffdbffffffffffffcccccc036ccdbffffffffcadaccccff03fccdb3f3ff2cacbdaf00000e0000e0003f3cf3f3ecffff00fc0ffffc3c03ffffcffff000000000fc00003f03000fcccccc036ccd8000000000000c0c0c0030c0c0003f3cf3f3ec
  | 3, 3 => 0xfffffffffffffc3ff3ff3fffff0ffffe3fffe0003f3cf3f3ec0000000000000003f3cf000000000ffffffffc003f0000fffffffffc036fcdbfffffffffbdeff0000fc000ffffffffffffff0000000000003c3c03f03fcfff0f0000000000003f3cf3f00c
  | 3, 4 => 0xffff03fff003c3fc00003000000fffff0003ffc00000fff00f0fff1c7ff1fffc0c30c0c130f000f1c7001fffc0c3000c13f000f0e3800e0003f0000f3e0f0f0ffffff0e0000000000000f0f0ff000ff03fc3f3fffff0f000000000000000003cf00000
  | 3, 5 => 0xf0f000e0000e0003f3cf30000ffffffffffffffffffcf3fffc000000000000003ffc00300f0f000f0e38f0e0003f3cf3f3ecfffffffffffffffc0ffff0c1ff0f0f0e38f0e000003cf3f3ecff0000fc000ffc3c03ff3fcfff0f0000000000003f3cf3f3ec
  | 3, 6 => 0xffff0f1c70f1fffc0c30c0c13ff0f0ffc70fffffc0ff0ffcff0f00001c0001fc3c003000c13fcfcff036ffdbff3fbfffffdfff0f0ffc70fffffc0c30c0c13f0f0f0e38f0e0003f3cf3f0ec0000f0e380000000000000000ffffffffffffffffffffff3ec
  | 3, 7 => 0xf0f0000000000003f00000000f0f0000000000003f3cf30000ffff00000fffc0000000000000000ff000ff03ffc03fffffff333303fc90324ccc741050421ffffcc036ccdb33fff2cbcadaffff000000003fc003ffc00000000ffffffffc00003fffffff
  | 3, 8 => 0xccccfc036ccdb3338b2cafbdafffff0000f003fffffffff30c000f0f0070f003c00c00c0000ffffff036ffffff38bfffffdf0000000000003ffc0c0000c10f0f0f0e38f0e0003f3ffff3ef0000f0e380000003f3c00f3ec333300fc90024ccc74d353525
  | 3, 9 => 0xcccccc036ccdb33fff2cbcafaffffffffffffc003f3cf3f0ec0000fffffff03ffffc000fff00000ff03fff003c3fc0fc03000000ccff60003ffffc000fef0ffffcc036fffc0000000000000000ffffffffc00000000fff00f0f0ffff0fffffc0c30c0cf3
  | 3, 10 => 0xff0360000000000000000ffff000000003fffffffffc0f0000fffffffffffffc000ffff0000fffff000000000000fff0cccccc036ccdb333fb2cacadaffffffffffffffc3f3fffffeff0f0f0e3800e0003f3cf3f3ec0000000000000003f0000f3e0
  | 3, 11 => 0xf0f0fffff0000003f3cf30000ffff00000ffffffffffff000fffff00000000000003fff0000f0f0f0ffff0fc003f3cf3f3fc0000fffc00003ffffc000fff0f0fff0e38ffe0003f3cfff3ec0000f0e380000003f00000000cccccc036ccdbfffffffecada
  | 3, 12 => 0xfcfcffe3efffbff3fbffffffffcfcffe3efff8003f3cf3f3ecffff000000003fffffffffffffffff0e38fffc003f3cf3f3ecff00000000003ffffffff0000fffff0ffff0fc003f3cf3f3ec000033fc93324ccc74d353525ffff000000000003f3fff0000
  | 3, 13 => 0xffffffffc0000000000000000f0ff80000003f0000f3e00000fffff0003ffffc000fcf0fff0000000000003f3cf30000ffffcc036ccdbffffffffffffffffcc036ccdbf3f8bfcbcadaf0f0fffff0003fffffcf3fff00f0f000000f1c0000030c0003
  | 3, 14 => 0xcccccc036ccdb333fbefbfbfe0000fffc9ff27fc003ffcff2fffff000000003ffc0ffff0000fffff0e38f0e0003f3ffff3ecf000000000000003f3c0300000f0f0f1c70f1fffffffffffff333300fc9332400c74d350025ffff00fc00003fffffffffcf0
  | 3, 15 => 0xf00000fc000fc00003c03fcffffffffffffffc003f3ffffffffff0f0e38f0fc003f3ff3f3efccffff03fffdb3338b2cacadaccffcc036ffdb3338b2fecadaf0f000000f0e0003f3cf3000cccccfffffffd800000000000000000f1c70f03ffc0c30c0c13
  | 4, 0 => 0xf0f0fffffffe3ffffffffffff0f0fff1c7ff1fffc0fffcff1f00000f0000f03fc00030c0c03ffffcc036ccdbfffff2cacadaffff0003600d803ffc00300d0ff00f0fc0f0ffc3c03ff3ffffcccccc036ccdbfffff2cafffa0000f0000f000003f3cf3f3ec
  | 4, 1 => 0xffffff036ffdb3338b2cacada0f0ffffff0f1fffffc30cfff3fff000fc000ffc3c03f03fcfff00000000000000003cf300000000fc036000333388000fbd0fcfccc036ccdbff3fbfffcadaccccfffffffdbfffffffeffff0f0f0f1c7ffffffc0c30c0c1f
  | 4, 2 => 0xfffff0003ffffc000cad0ffffff000fffffc003fffff0f000000000ff0000003ffc000f0000fffff0003ffc0c0000c100000f0e38f0e0003f0000f3ecff0000fc000ffffc03ffffffff0f0f0e38f000003f3cf3f3ecccffcc036ccdb3f3ff2fecada
  | 4, 3 => 0xfffff0003ffffff00ffffcccccc036ccdb3338bfffcadffffff0e38f0fc003f3cf3f3ecff0000fc000ffc3c03f03fcff0000f0e380000003f3cf3f3ec000000000000000000000ffff0000f0e380000003f3cf0f3e00000fffff0003ffffc000ff00
  | 4, 4 => 0xffcccc036ccdbfff8bfffcada030333fc93324ccc0410435250000000000003ffc0c00000000f0f0f1c70f1fffc0c0000c1000ff00000ff00000000fc0000ffccff036ffdbfff8bfffffdfffffcc036ccff3338b2cbcada0000ff03fff003c3fc0fc0300
  | 4, 5 => 0xffffffffffffc00003cf3f3eccccccc036ccd8000000000000ffff0f1c70f1fffffffff0c13ffffff036ffdbffffffffcadafff000fc000ffc3ff3ff3fcfff00000000000000003c030000ffff0000000fc00003fff000f0000cc0360003333f8000cad0
  | 4, 6 => 0xccccff036ffdbfffffffeffdfffffffffffffc000000030000f0f0f0e380000003f0000f3e0f0f0f0e38f0e0003f3cf3f30cf0f0f0ff8f0fc003f3cf3ffffffff0000000ffffffffff00000f0f000000f1fffc0c30c0c13f000ffe00ffe3fc003fffffef
  | 4, 7 => 0xff036000333388000cad0fff0ffffff0fc003f3cf3f3ecfff0ffff8fffc003f3cf3f3eccc0000fc000dbc3c03f02fcff0000f0000f000003f3cf0f30c0000000000003ffffc000fff00000000000000003f3cf30000ffffcc036ffffffffffffcadf
  | 4, 8 => 0xfc000ffc3c00000fcffff00ff000ffdbffc03fffffdfccffcc03fccdb333ff2cacadaffffffffffffc003f3cf3f30cffff00fc000ffc3c03f03fcfffffffffff0003ffffc000fff00000fffff0003fffffffcfff00f0f001c7001fffc0c30c0c13
  | 4, 9 => 0xf0ff80003ffffc000fff00000ff03fff00000000000300f0f0ffffff0e3ffffc000fff0fffff0e380003fffffffff3e0cccccc036ccdbf3f8bfcbfeff0000ff036ffd800000000ffdf0000fffff0003c3c00000fcf0fffff0ff8f0fc003f3cf3f3ec
  | 4, 10 => 0xffffff036ccdbffffffffffda0000000000003ffc0c30c0000ffffff000fffc00003fff000fffff00fc9fffc00c77fff002fffffff036ffdbff38bffeffdfffffffffffffc000000000300ffff00000fffc00003fffffff0000fffff0003ffffc000ffff
  | 4, 11 => 0xfffffce3efcfbfffffffffbfef0f0000000000003f3cf30000ffffcc036ffff3338b2cacada000000fc9000000c7400000200f0f0f0000f03ffc0c30c0c03fffffffc0fffc000000000000333300fc90024000000000000fffff0e38f0e0000000000000
  | 4, 12 => 0xfffccc036ccdbf3ffbffbcadaffff000000003ffffff030000fffffffffffffffc0c0000c10ccfcfc03efcdb333fb2facbdaffff00fc000fc03ffc00300f0ff000000000ff03003f03c8dffffffffffffffffc0c30cffff0f0f001c7001c03c0c0000010
  | 4, 13 => 0xf0f0ffe3fffe0003f3cf3f3ecffffffffffffc003f3ffff3ef000033fc9332400000000000000ffff03fff00003fc0000300ffff00e0000e3fffffffff0ecffff00000ccd800003fff000affcccc036ccff3338bfcbcadf000000fc90024000000000020
  | 4, 14 => 0xff00cc03600dbffffff03cadaffff00fc000ffc3c03ffffcfff0f0f0e380000003f3cf30000cc00ff03600dbff38bf02ffdff0f0f0e00f0e0003f3cf3f3ec333300fc90027fffffffffffffcfccc036ccdbfffffefbcadaccccff036ccdbfffff2caffda
  | 4, 15 => 0xccccff036ffdb3f38b2fecbdaffff0000000fc000000030000ffffffffffffc00000000ffffccccff036ffdbc3003f02fcdffc000000000db03003e03c8daf0f0000000000000000000000ffffcc036ccdb3338bfffcada0000f0e38f0e0003f3cf3f3ec
  | 5, 0 => 0xcccccc036ccdbff38bffeffdff0f000e000000003f3cf3f0e0fffffffffffffffc0fffffffffffffffffffffff38bffeffdf0000fffffff0000000000fffff000f0e0000e000003c03f3ec000033fc90000000000003520f0f0f00000000003f3cf3f300
  | 5, 1 => 0xf0f0ffffffffc003f3cf3f3ec0000ff000ff03fc003fffff0fffff0000000fc00003fff000f0000cc0360003ff388000cad00000fffc0ff03ffc03ffcffffffffffe38ffe0003f3cf3f3ecff00ffffffffc000000000000f000f0e380000003f3c03f3e0
  | 5, 2 => 0xccccff036ffdbff38bffe00000f0ffffff0f1fffc0c30c0c1300ff0003f0000003fc0000000f0f0f0e38f0e0003f3c03f3ec0000ff000ff03fc003ffcffffffffcc036ccdbfffffffffedf0000ff000ff03ffffffffffff0000000000003fc003ffcff0f
  | 5, 3 => 0xffffcc036ccdbffffc000cad00000fffff0f03ffffc30cfff30000f0e38f0e000000000f3ecffff000000003ffc03fff0000cccccc036ffff3338b2cacadfcccccc036ccdb3338b2cacadaffffffffffffc00000003ffff333333fc9332400000d353525
  | 5, 4 => 0xf0f0f0e38fffc003f3cf3f3ef0000ffe38ff03fc3f3ffcffeffffff0ff8f0fc000000000000cccccc036ccdb3338befacada0f0fff1ffff1fffc0c30c0f13ff0000fc000ffc3c03f03fffffffffffff0000000000000000333333fc9332400c740013525
  | 5, 5 => 0x3c3fc0fc03000fff0f1c7ff1fffc0c3fc0c13f00000e0000e0003f3c03f0ec0000f0000000000000000f300fffffffffff00000000000000f0f000000f0e0003f3cf3f3ecffff00fff00fc03ffc00000f0ffffcc036ffffffffffffffff
  | 5, 6 => 0xfffffffff0003ffffffff0000cccccc036ccdb3338b2caffffff0000fc000ffc3c03ffffcfff000fffff00e3fffffc03fffcf0f0f0000f000003f3cf300000f0f0f1c70f1fffc0c30c0000fffffffffffffffc0c30c00000000000000003fffffffcffff
  | 5, 7 => 0xcccccc036ccdb3f3ff2fecbda000000fff00fc0000000000f0cccfcf037cfdb3f38f2cecada00000f1c70f1c000000000c13f0f0f0e38f0e3ffffffffffffffffffffffffc003f3c03f3ecff00fffffffffc3c03f03ffff000000fc000fc00000000fcff
  | 5, 8 => 0xe00000000000000f0e000000f1c70f1fffc0c30c0c13ccccff036ffdbff388000ffd0ffff0f1c70fffffc0c30f0c13ffffffffffffc00003fffffffc0c0ff036f0c3ff38bcf2ffdcfffff0e38f0e3ffffffff0000000000000000000003fff000f
  | 5, 9 => 0xf000f1c00f1fffc0030c0c13ffccffff6fffffff8bfffffff0000fffff0003ffc0c000fff0fffffffffccdbfffffffffffaffff00000fffc00003fff0000ffff00fff00fc03ffc0030000f0f0f0e38f0e0003f3cf3f3e0ffffff03ffffc00003fff030f
  | 5, 10 => 0xff000ff03fc003ffcff0ff0fff0e3ff0e0003ffcf3f3ec0000ff03fff03ffffffffffff0000f0e00000000000000f3e0000000fc00003ffffc0000000c0c0f0e38f0c0003f3cf2f3ecccccff036ccd80000000000000fff0f1ff0f1fffffc30c0c13
  | 5, 11 => 0xffffffffffc003ffcffff0000ff000ff0000000000ff0f0f0f0f1c70f1c000000000000ffff00fc90027ffffffff00200000ff03fff03fc003ffcff0fcccc0000000dbff38bffefcdfffff00fc000ffffc03ffffcfff0f0f0e38f0e0003f3cf3f3ec
  | 5, 12 => 0x3ffffffff0000cfcfcc036cfdf3338b3cecadbf0f0ffe38ffe0003f3cf3ffef000000000fffc00000000000fffffffffffffc003f3cf3f3e0cccccf036cfdbff38b3cecedb0f0f001c0001fffc0c30c0c13fffff0e380000003f0000f3e0
  | 5, 13 => 0xffffff0000003ffffffffff0000ff0000000003c3fc0fc0000fff0f0ff8f0ffc3c03f03fcfffff0ffff8ffffffff3ffffffff0f0f0e38f0e3c03f3ff3ffefffff00000000003ffc0030000f000f0000f00000003cf3f30cffffffffffffc00003fff000f
  | 5, 14 => 0xfffffffc0ffffffffffffffffff00fffc0fffffc003ffcff0f0000ff0000003ffffc000ff00ffff00fff00fc000000000000f0f0ffe38f0e3fc3f3cf3ffecf0f0f0e38f0e3fffffcf3f3ec0000f0ff80003c3ff0000fff0ffffffffffffc00003c03f0ec
  | 5, 15 => 0xffffff000ff00000000000000ffffffffffffffc000000ff00ffffffffffffffc003ffc0000ffffffffffffffffffffffcfffffffffffffffffffffffff0f00f0f0038f000003f00f00300ff00fffc000ffffc03f03ffffffffffe38ffe3ffffffffffef
  | 6, 0 => 0xffffff000ff03ffffffff0000f0f0f0ff8f0e3c3ff3cf3fffcfff0ffffff0fffffffff3ffff00ffff03fff00000000000000ff00fffff0003ffffff03fff0ffffffffff0e3fffffffffffcfff0f0e38f0e3c3ff3ff3f3ec0000f0e380003ffffc000f3e0
  | 6, 1 => 0xff00000000003ffffff030000f0f000e3800e0003f000300e0ffffff000ff03fc003ffcff0ff0f0ffe38ffe3fc003ffcff0ff0f0000000003fffffcf30000fffffffffffffc3c00000fcf0f0f0000000003fc3f3fff00000000ff03f00003c3fc0000300
  | 6, 2 => 0xff00fffc0ffffc3c03f03fcff0000000000000000000000000ffffffffffffc00003cf0f30cff00fffffffffffffffffffffff00fffc0fffc000000000000f0f0f0e38f0e000003c03f0ecfffffffffff03fffffffffffffff0000000003c3ff3ff30000
  | 6, 3 => 0xfffffffffffffc0003f00fc0fff0000fc000fc03c0000300f0fffff0ff8f0fffffffffffffffffffffffffffffc03ffffffffffffffffffffc3c03f030000ffffffffffffffffffffffff0fffffffffffffffffff03ffffff00ff000ff03ffc03fffff0f
  | 6, 4 => 0xf0f0f0e38f0e000003cf0f30cffffffffffffffffffffcfffffffffffff00ffffffffffffff0000ffe380003fc3f0000ffe0ff00fffff00ffc3c03f03fcffff00fffff00fc0000000000000000ff000ff003c0000fc0300f0f0f0e38f0e3fc3f3ffff3ec
  | 6, 5 => 0xff00fffff00ffffffc000fff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0044b5244dbc3c93f03d8faf0f0a0828a001557f3cf35360ffffffffffffeaaa4ebacac9fffffaa92daa03ffffffff53605555ff480ff6ffc123ffcff0fff0055fd255ffc3c93f03fcfffffffffffffffffffffffffffaaaaeeb7f0092aaa4c0008890
  | 0, 1 => 0xaaaaeeb7f0093ffffd453dbf0ffffaa92daa03ffffffff5360aaaa00b7f009003edc00300f00000000000001555b14535360aaaaeeb7f0093ffffd453dbf0555511480ff6c00002bac240fffffffffffffeaaa4ebacac9faaaafffff0093ffffd453fff0
  | 0, 2 => 0xaaaafffff0093ffffd453fff05555ff480ff6ffc123ffcff0fff0055fd255ffc3c93f03fcffcccccc276ccdb3338b2cacadaffffaa92daa02aaa4ebac00005555ff480ff6ffc123ffcff0fa0a0f0e380081557f1453f3e0ffffffffffffeaaa4ebacac9f
  | 0, 3 => 0xffffaa92daa03ffffffff5360ffffffffffffeaaa4ebacac9f00ffaa02daa003c36c0fc0300ffffffffffffeaaa4ebacac9faaaafffff0093ffffd453fff0ffffffffffffeaaa4ebacac9f0000556d255fc00000000ac9faaaaeeb7f0093ffffd453dbf0
  | 0, 4 => 0xffffaa92daa03ffffffff5360ffffffffffffffeb6fffcff9fa0a0e0a380081557f1453d3e0ffffffffffffffeb6fffcff9fddddff6f6fffeaa20abacac9fff0055fd255ffc3c93f03fcffff0055fd255ffc3c93f03fcffaaaafffff0093ffffd453fff0
  | 0, 5 => 0xfffffffffffffffffffffffffaaaafffff0093ffffd453fff05555ff480ff6ffc123ffcff0fff0055fd255ffc3c93f03fcffaaaafffff0092aaa4c000ac90aaaafffff0093ffffd453fff0555511480ff6c00002bac240f0000556d255fc00000000ac9f
  | 0, 6 => 0xa0a0a08280001557f14535360ccffee27feedb3f3ef2fecbdaff0055fd255ffc3c93f03fcfffffffffffffffebedffaffcfffdfdffefeffffff7fbfffffffaaaaeeb7f0093ffffd453dbf0aaaafffff0093ffffd453fff0555511480ff6c00002bac240f
  | 0, 7 => 0xf5f5ffeb8ffeffd7f3fffffef5050f0400f06154123cf0f30c0000114801124000000002405aaaafffff0093ffffd453fff05555ff480ff6ffc123ffcff0fffffeeb7feedbfeb6fffcdb9af0f0f0e38f0e1557f3cf3f3ec5555ff480ff6ea8002bacac0f
  | 0, 8 => 0x5555ff480ff6ffc123ffcff0fff0055fd255ffc3c93f03fcffffffeeb7feedbffffffffdbfa0f0f0f1c70f1eaa80c30c0c135a5af0547f0715692fcf0f31cf0f0e0a38e0c1557f3cf3d3e8ff0055fd255ffc3c93f03fcffaaaafffff0093ffffd453fff0
  | 0, 9 => 0xdcdcfc676fcfb773abefafbdef5f5ffeb8ffeffd7f3fffffefaaaafffff0093ffffd453fff0f0f0f0e38f0e1557f3cf3f3ecddddff6f6ffffff3abffeffdf555500000ff6c00002bac000ff5f5ffeb8ffeffd7f3fffffefffffffffffffffeb6fffcff9f
  | 0, 10 => 0xaaaa00b7f009003edc00300f0f0f0f0e38a081557f3cf3f3e0555500000ff6c00002bac000fffffeeb7feedbbbbcfbeecadadd00556d255ffc3083f02fcdff0d0f0e30f0e1557b3cf3f3ec0f0f5a7155ae2aa80c30ca08cfffffaf3dfae3fffffffff3ec
  | 0, 11 => 0xffffaa92daa03ffffffff5360aaaafffff0093ffffd453fff0ffaafffff55ffffffff53ffffaa0055fd20093c3c91403fcf0aaaafffff0093ffffd453fff0ff00009000003c3c93f035060fffffffffffffffffffffffff0000114801124000000002405
  | 0, 12 => 0xff0055fd255ffc3c93f03fcff0f0f4e3574edaaa80c30c889aaaaafffff0093feb6d450ff90f5f5f1eb8ffed557f3ffff7efddccdd6f6ddfff338bfcafedffd0055ed255ffc3493f03fcfffcfceca7eecdb777fbefbdbfaffffeeb7feedbffffffffdbfa
  | 0, 13 => 0xf050f0e10f0e1555b3cf3f3ecff55fffd2fffeaa802bacac9ff0f0f0e38f0e1557f3cf3f3ecffffaa92daa03ffffffff53600000114801124000000002405ffffffffffffffffffffffffffafafef7ff0f3fffffcf3fbfcfff0f5ffaf5ffd7ff3ff3ffff
  | 0, 14 => 0x5555aa000aa03fc123ffc53000000556d255fc00000000ac9ff5f5f0e38ffed557f3ffff3efddd0f56f2f5ffd73a3ff2ffdff00050e1050e141493c03f0ecfffffffffffffffffffffffff5555aa252aa93fc123ffc5390f0f0f0c28f061557f3cf3f36c
  | 0, 15 => 0xf0f0f0e38f0e1557f3cf3f3ecfffffffffffffffffffffffffaaaa00b7f009003edc00300f0aaaafffff0093ffffd453fff0aaaafef7f0093ffffd453fbf0ffffeeb7feedbffffffffdbfaffffeeb7feedaaaa4ebac889affffffdadff6fffffffffff6f
  | 1, 0 => 0x555500000ff6c00002bac000fffffaa92daa03ffffffff5360ff0055fd255ffc3c93f03fcffff55fffd2ffffffdb3ffffffff0f0e4a7ae4d9557f3cf3dbfaaaaaaa92d0003ffffd4535360ddddff6f6aa93ff3abffeffd05555ee000ee4bfc123ffcdb0a
  | 1, 1 => 0xff4800003fc121450ff00f0a0f0e3850e1557f3c53f3ec8888ff6f60093ff3a9452ffd05555ff480ff6ffc123ffcff0fff0055fd255ffc3c93f03fcfff050f0e10f0e1555b3cf3f3ec555500000ff6d555b3fff536ffffffffffffffffffffffffff
  | 1, 2 => 0xddddff6f6ffffff3abffeffdfff0055fd255ffc3c93f03fcffffffffffffffeaaa4ebacac9faaaafffff0093ffffd453fff05555ff480ff6ffc123ffcff0fddddff6f6ffffff3abffeffdfcccccc276ccdb777bb6dbdbfaff55fffd2ffffffdb3fffffff
  | 1, 3 => 0xff0055fd255ffc3c93f03fcffaaaafffff0093ffffd453fff0ff55fffd2ffffffdb3fffffff0f0f1f5c71f3eaa80c30c2c175555ff480ff6ffc123ffcff0f5a5a0f1c7f072aa80e8a00c1c5555ff480ff6ffc123ffcff0ffafafef7ff0f3fffffcf3fbfc
  | 1, 4 => 0xf0f0f0e38f0e1557f3cf3f3ecfffffffffffffffffffffffffaaaafffff0092aaa4c000ac90ffffffffffffeaaa4ebacac9ffffffffffffffffffffffffffffffaa92daa03ffffffff5360ff0055fd255ffc3c93f03fcffffffeeb7feedbffffffffdbfa
  | 1, 5 => 0xfffffef7ffefbfffffffffbfeffffffffffffffeb6fffcff9faaaaeeb7f0093ffffd453dbf0fffffffffffffebedffaffcffff0055fd255fe82802b00ac9fffccccb76ccdbf3f9bfcbdafaaaaaeeb7f0093ffffd453dbf0ffffaa92daa03ffffffff5360
  | 1, 6 => 0xffaafffff55ffffffff53ffffaa0044b520093c3c91403d8f0ddddcc276ffff3338bbeecadffff0f5ffaf5fe82a42ba0ac9fff55fffd2ffffffdb3fffffff550055480556fc0003f00fc0ff0f0b1ca8b125557f3cf37765f0f0f5efaf5fd557f3cf3ffff
  | 1, 7 => 0xddddaa024aa03ff3abffe5340aaaafffff0093ffffd453fff000ffaa02daa003c36c0fc030000ffaa02daa003c36c0fc0300ff00009000003c3c93f0350600000000000001555b145353605555ff480ff6ffc123ffcff0f0a0a0e1470012aa80c0000810
  | 1, 8 => 0xffffaa92daa03ffffffff53605555ff480ff6ffc123ffcff0ffffffffffffffffffffffffffaaaaf0f7f009157ffd453f3f0ffffffffffffffffffffffffffffffffffffffffffffffffffddddff6f6ffffbb38bbeeeedfeeeeeeb7fccdbfffff6dbdbfa
  | 1, 9 => 0xff55eeb52eedbffdb3fffdbfafffffffffffffffffffffffffff0055fd255ffc3c93f03fcfffffffffffffffffffffffffffaaaafef7f0093ffffd453fbf0ffffeeb7feedbffffffffdbfa0000556d255fd555b1453ffff55aa554ad556fc024ff00fc0f
  | 1, 10 => 0xa0a0f1c70012aa80c0000c100f0f0e1470e1aaa80c30c0812fffffffffffffffffffffffff5f5f0f1c7ff7eaa80ebac0c1fffffffffffffeaaa4ebacac9feeeeeeb7fccdbfffff6dbdbfafffffffffffffffffffffffffddddee276eedbff3abffedbda
  | 1, 11 => 0x5555ff480ff6ffc123ffcff0faaaafffff0093ffffd453fff0ff0044b5244dbc3c93f03d8faddddcc276ffff3338bbeecadfcccccc276ccdb777bb6dbdbfa5555ff480ff6ffc123ffcff0f0000556d255fd555b1453ffffffffaa92daa03ffffffff5360
  | 1, 12 => 0x5555556d2aa9000002bacac90ffffaa92daa03ffffffff53605555ff480ff6ffc123ffcff0f222200909000000c540010020cccccc276ccdb3338b2cacadaffffffffffffffffffffffffffffffffffffffffffffffffffff00009000003c3c93f035060
  | 1, 13 => 0xddddee276eedbff3abffedbdaaaaafffff0093ffffd453fff00000000000001555b14535360fd0055ed255ffc3493f03fcffd0d0f0630f0e1553a3cf2f3ccf0f0f0e38f0e1557f3cf3f3ecaa0055fd20093c3c91403fcf0ffaafffff55ffffffff53ffff
  | 1, 14 => 0xffccccb76ccdbf3f9bfcbdafa0000ee0000003fc121450db00fff0f5ffaf5ffd7ff3ff3fffff0a0f0e3850e1557f3c53f3ecfafaeeb7fe0d3fffffcf3dbf8a5a5f0e380f8d557f175ff3e3ffffffffffffeaaa4ebacac9fffffeeb7feedbffffffffdbfa
  | 1, 15 => 0xaaaaaa92d0003ffffd4535360aaaafffff0093ffffd453fff0ffffffdadff6fffffffffff6f5555aa000aa03fc123ffc53000000000000001555b14535360ffffaa92daa03ffffffff5360ccccff6f6ccdbff3ab6daffdaf0f0f0e38f0e1557f3cf3f3ec
  | 2, 0 => 0xfffffaf3dfae3fffffffff3ecfffffffffaa93fffffffffff0f0f0f0e38e0c1557f3cf3f3e8f0f0f0e38f0e1557f3cf3f3ec5f5f1f5c7ff7eaa80ebac2c1faa5555fd2aa93c3c914affcf0aaaaaa92d556fffffd453536ffffffffffaa93fffffffffff0
  | 2, 1 => 0xffffeeb7feedbffffffffdbfafafaffffff0f3fffffcf3fffcffffaa92daa03ffffffff5360ff0055fd255ffc3c93f03fcffffffaa92daa03ffffffff5360aaaaeeb7f0093bbbcd042cad00f0f0a1050a02aa80c30c0000aaaafffff0093ffffd453fff0
  | 2, 2 => 0xff55aa900aa03ffdb3fff5360ffffffffffffffffffffffffffffffffffffffffffffffffffffffffdadff6fffffffffff6ffffffffffaa93fffffffffff0fffffffffffffffffffffffffffffffffffffffffffffffffff0f0f0e38f0e0002428a0a08c
  | 2, 3 => 0xf0f0f1eb8f1e5557f3cf3f7edaaaafef7f0093ffffd453fbf0fff0e4b7ae4dbd7ff3ff3dbfaaaaafffff0093ffffd453fff0f0f0f0e38f0e0002428a0a08caaaafffff0093ffffd453fff0f00f5ae155ae16949fc0ff0ecff0055fd255ffc3c93f03fcff
  | 2, 4 => 0xf0f0f1c70f1fffdbd75f5f73ffaafffff55ffffffff53fffffffffffffffffffffffffffff0000ff4800003fc121450ff00555500000ff6c00002bac000f5555ff480ff6ea9492bafac6fffffaa92daa03ffffffff5360ffffaa92daa03ebedffaf5060
  | 2, 5 => 0xff0055fd255fe96922b50af9f0000556d255fc00000000ac9fffffffffffffeaaa4ebacac9fccccff6f6ccdbff3ab6daffdaa0a0f0e380081557f1453f3e0aaaafffff0093ffffd453fff0f0f0a58eaa51d557f3cf35f738888ff6f60093ff3a9452ffd0
  | 2, 6 => 0xff0055fd255ffc3c93f03fcff555500000ff6c00002bac000ffffffffffffffffffffffffff0000000000000000000000000fcfceca7eecda2224aaa8889aeeeeeeb7fccdbfffff6dbdbfaffffaa92daa03ffffffff53600000000000000000000000000
  | 2, 7 => 0xdd00556d255ffc3493f03fcfffffffffffffffffffffffffffffffeeb7feedbebedffafd8faf0f0f0e38f0e1557f3cf3f3ecffffaa92daa02aaa4ebac0000ffffeeb7feedbffffffffdbfaff55fffd2ffffffdb3ffffffffffffffffffffffffffffffff
  | 2, 8 => 0x555500000ff6d555b3fff536ffff0f5ffaf5ffd7ff3ff3fffffffffffffaa93fffffffffff0fafaeeb7fe0d3fffffcf3dbf8f0f0f0e38f0e1557f3cf3f3ec0f0f5f7d75ffeaa80c30cac9f0000ff4800003fc121450ff00aaaafffff0093ffffd453fff0
  | 2, 9 => 0xfffffffffaa93fffffffffff0f0f0f0e38f0e1557f3cf3f3ec0000000000000000000000000ffffeeb7feedaaaa4ebac889aff55fffd2ffffffdb3fffffffaaaafffff0093ffffd453fff0ffffaa92daa03ffffffff5360ffffaa92daa03ffffffff5360
  | 2, 10 => 0xdcdccc276fcfb3338baeacadef0f0f0e38f0e1557f3cf3f3ecfcfceca7eecdb333cbaeacada88aaee27f00933f3ed052cbd0f0f0f0e38f0e1557f3cf3f3eca0a0f5efa0091557f1453fff0cc004425244db43493603d8faf5f5ffeb8ffeea8242bacac8f
  | 2, 11 => 0xfafaffffff0f3fffffcf3fffcffffaa92daa03ffffffff5360aa00fffd20093ffdb1453fff0ffffffffffaf3fffffffffffcaaaa00b7f009003edc00300f08888cc2760093777b9453dbf0fffffffffffffffffffffffffaaaafffff11b7ffffd453fff5
  | 2, 12 => 0xffffaa92dff6fffffffff536fccccdd6f6ddff3338b2caeedf0f0f0f1c70a12aa80c30c0c10cccccc276ccdb3338b2cacadaffeeeeb7fccdbffffffdbdbfaf5f5f0e38ffed557f3ffff3effffffffffffffffffffffffffffffffdadff6fffffffffff6f
  | 2, 13 => 0xfcfcfce7efcfb777fbefbfbfe0000114801125555b14537765a0a0ffeb80083fd7f1453ffe0aaaafffff0093ffffd453fff0fffffffffffffffffffffffffffffffffffffffffffffffffff0f0f5efaf0f1557f3cf3fffcf0f0f0e38f0e1557f3cf3f3ec
  | 2, 14 => 0xffa0f5ffa55ffd7ff3f53ffffccffee27feeda2a24e2ac889afafaffffff0f3fffffcf3fffc0f0f0f1c70f1eaa80c30c0c13dcdcfc676fcfa2220aaa8a89ef5f5a0828ff6d557f3fff536fcfcfce377cedbbbb8f3cecadaaaaafaf3d0083ffffd453f3e0
  | 2, 15 => 0xffffaa92daa03ffffffff5360f050f0e10f0e1555b3cf3f3ecfccccca76ccdb7379becbdafa505000000f060000028a0000c00ffaa02daa003c36c0fc0300ddddcc276ffff3338bbeecadffffffffffffffffffffffffffaaaafffff55ffffffd453ffff
  | 3, 0 => 0xf0f0f1c70f1eaa80c30c0c13ffa0f5ffa55ffd7ff3f53ffffe0e0e0a38c0c1557f34d3d3e8ffffffffffffeaaa4ebacac9fffffeeb7feedbffbefffedbdaa0a0f0e380081557f1453f3e0ffffaa92daa02aaa4ebac0000fffffffffffffffffffffffff
  | 3, 1 => 0xf0a0050a002800c00c0000a0a0f0c280001557f1453f360ffaafffff55ffffffff53fffff5f5ffca8ff6ffd7f3fffff6fffffaa92daa03ffffffff5360ff0f5ffd75fffebc9ff0ffcfffff0e4b7ae4dbd7ff3ff3dbfa0000000000001555b14535360
  | 3, 2 => 0xddddff6f6ffffff7bbfffffffcccccc276ccdb777bb6dbdbfacceeee27fccdb3f3ef2dacbdaf00050e1050e1555b3c53f3ecff5555fd2ffffc3c93faffcff550000000556c00002b00000feeeeeeb7fccdaaaa4e288889ac0c0c0230c0c1557b34d3d3e8
  | 3, 3 => 0xffffffffffffffffffffffffff0fffae3dfae17d7ffcfff3ecf0f0a0828a001557f3cf35360a0a0f5efa55fd557f1453fffffffffef7ffefbfffffffffbfeff0055fd255ffd7db3f53ffff0000000000001414914035060f0f0f0c28f061557f3cf3f36c
  | 3, 4 => 0xffaa02daa003c36c0fc0300aaaafffff0093ffffd453fff05f5fff5c7ff7eaa80ebacac1f0f0a0f1c7051eaa80c3000c13f0a0f0e3850e1557f3c53f3ecfafaffffff0f2aaa4e8a0ac9cf5f5ffca8ff6ffd7f3fffff6f5050a0000a00154123cf05300
  | 3, 5 => 0xf0f0f0e38f0e1557f3cf3f3ecfffffffffffffffffffffffff0000000000000014900030060f0f0f0e38f0e1557f3cf3f3ecffffffffffffeaaa4ebacac9ff0f0f0e38f0e1557f3cf3f3ecff50f5fd2f5ffd7db3ff3fffff0f0a0828a001557f3cf35360
  | 3, 6 => 0xffffaf9efaf1eaaa4ebac0c13ff0f5ffd75fffebc9ff0ffcff0f00051c2051e828003000c13fdfdffefeffffff7fbfffffffff0f5ffd75ffeaa80eb0cac9ff0f0f0e38f0e1557f3cf3f3eca0a0f0e38008000240000a080fffffffffffffffffffffffff
  | 3, 7 => 0xf0f0a0828a001557f3cf35360fafaaa92da003fffffcf35360555500000ff6c00002bac000f5555ff480ff6ffd5b3fffff6f232303989030488c541050421eeeeccb7fccdb33fdf2cbcafaffffaa92daa03feb6fffc53000000556d255fc00000000ac9f
  | 3, 8 => 0xccccfc676ccdb773ab6dafbdafffffad2dfa63fffffffff36c000f0a0050a002800c00c0000ddddff6f6ffffff3abffeffdf0000000000000000000000000f0f0f0e38f0e1557f3cf3f3ecf0a0f0e3850e1557f3c53f3ec222200909000044c744111120
  | 3, 9 => 0xcccccc276ccdb3379b2cbcafafffffffffffffffffffffffffaaaafffff0093ffffd453fff00000000000000141200500300aaaafffff0093ffffd453fff0ddddcc276fffe2220abac889f0000556d255fc00000000ac9f0f0f0f3d70f9eaa80c30c0c93
  | 3, 10 => 0x8888ff6f60092aa208000ac90ffffffdadff6fffffffffff6faaaafffff55ffffffd453ffff0000556d2009000000000ac90ecececa7eccdb777fb6dbdbfaffffffffffffffffffffffffff0f0f0e38f0e1557f3cf3f3ec0000000000001555b14535360
  | 3, 11 => 0xfafafffffa093fffffcf3fff0ffffaa92dff6fffffffff536f555500000aa0000002bac0000f0f0f0e7af0f1557f3cf3f3fcaaaafffff0093ffffd453fff0f0f5f0e38fae1557f3cfff3eca0a0f0e380081557f1453f3e0ffffeeb7feedbffffffffdbfa
  | 3, 12 => 0xfdfdffefeffffff7fbffffffffdfdffefeffffff7fbfffffffffffaa92daa03ffffffff5360f5f5f0e38ffed557f3ffff3efffffaa92daa03ffffffff5360fafaf0f7ff0f157fffcf3f3fc0000114801124444304113525f5f5a0828aa01557f3fff5360
  | 3, 13 => 0x556d255fc00000000ac9faaa0f5ffa0093d7ff1453fff0aaaafffff0093ffffd453fff0fff0a0928a003d7ff3ff35360ffffeeb7feedbffffffffdbfaffffeeb7feedbfbfdffefdafafafafffffa093fffffcf3fff00505000000f0c0000030c0003
  | 3, 14 => 0xcccccc276ccdb777bb6dbdbfa5555ff480ff6ffc123ffcff0f5f5f0a105aa02aa80ebac0000f5f5f0e38fae1557f3ffff3ecf0a0a08280001557f3c5353600f0f0f1c70f1fffdbd75f5f73333300909332400c549250025fffffffffaa93fffffffffff0
  | 3, 15 => 0xf00055ed255fd41493c03fcfff5f5f5efafffd557f3ffffffff5f0f0e38f5ed557f3ff3f3efccffee27feedb3b3cf2eecadaccddcc276eedb3338b2eecadaf0f0a0828f061557f3cf3536cffffffffffffeaaa4ebacac9f0f0f0f1c70f1eaa80c30c0c13
  | 4, 0 => 0xfffffffffffffffffffffffff5f5fff5c7ff7ffe92fffcff1f05050f0800f0ea800030c0c03ffffeeb7feedbffffffffdbfaaaaa00b7f009003edc00300f0ff50f5fd2f5ffd7db3ff3ffffcccccc276ccdb777bb6dbdbfa5050f0400f061555b3cf3f36c
  | 4, 1 => 0xfffffffffffffbbbcfbeeeedfafaffffff0f9fffffd75ffff3fff0f5ffaf5ffc3ed3fa3fcfff050a0800a001555b3cf353608888fc6760093773a9452fbd0fdfdeea7eeedbff7fbfffdbfafffffffffffffffffffffffff0f0f0f1c75f7eaa80c30c0c1f
  | 4, 2 => 0xaaaafffff0093ffffd453fff05555ff480ff6ffc123ffcff0f555500000ff6c00002bac000faaaafffff0092aaa4c000ac90a0a0f0e3850e1557f1453f3ecff0055fd255ffd7db3f53fffff0f0f0e38f0e1557f3cf3f3ecccffee27feedb3f3ef2fecbda
  | 4, 3 => 0xffaafffff55ffffffff53ffffcccccc276ccdb3338b2cacadaf0f0f0e38f0e1557f3cf3f3ecffaafffff55ffebedff03fcffa0a0f0e380081557f1453f3e00000000000000000000000000f0f0f0e38a081557f3cf3f3e0aaaafffff0093ffffd453fff0
  | 4, 4 => 0xffddeeb76eedbfffbbfffdbfa03031358113248880410424050a0a0a1050002aa80c00000000f0f0f1c70f1eaa80c30c0c13005500000aa00000000ac0000ffddffff6fffffffbbfffffffcccccc276ccdb3338b2cacada00ffaa02daa003c36c0fc0300
  | 4, 5 => 0xfffffffffffffffffffffffffddddee276eedaaa20abac889affffaf9efaf1fffffffff5f73ffffffffffffffffffffffffffff0f5ffaf5ffd7ff3ff3fffff00000800000141493c035060555500000ff6c00002bac000fa8a8eca7e0093777f9453dbf0
  | 4, 6 => 0xfffffffffffffffffffffffffffffffffffffeaaa4ebacac9ff0f0f0e38a081557f3cf3f3e0f0f0f0e38f0e1557f3cf3f3ecf0f0f5efaf5fd557f3cf3ffffffffaa92daa03ffffffff53600505000000f0c0000030c0003f555ffe90ffeffd5b3fffffef
  | 4, 7 => 0x8888ff6f60093bb389042eed0fffaffffff5fffffffff3fffffff5ffffaffffffff3fffffffff0055fd255ffc3c93f03fcfff0f0f0c28f061557f3cf3f36c0000000000001555b145353600000000000001555b14535360ffffeeb7fffffffffffffdbff
  | 4, 8 => 0xaa0055fd255ffc3c91403fcffff55fffd2ffffffdb3fffffffcceecc27fccdb333cf2cacadafffffffffffffffffffffffffff0055fd255ffc3c93f03fcfffffffffffaa93fffffffffff0fffffffffaa93fffffffffff00a0a0014700100280c0000010
  | 4, 9 => 0xaaaafffff0093ffffd453fff00000000000000000000000000fafaffffff0f3fffffcf3fffcfffffaf3daa83fffffffff3e0cccccc276ccdb7379b6cbdafa0000556d255fc00000000ac9faaaafffff0093ebedd403fcf0fffffffffffffffffffffffff
  | 4, 10 => 0xfffffffffeedbfffffffffffa00000000000000000000000005555ff480ff6ea8002bacac0f777700909ff6c00c56bad002ffffffffffffffffbefffeffdfffffffffffffeaaa4ebacac9f555500000ff6c00002bac000faaaafffff0093ffffd453fff0
  | 4, 11 => 0xfffffef7ffefbfffffffffbfef5f5aa828aa03fd7f3fff5360ddddcc276ffff3338bbeecadf222200909000000c5400100200f0f0f1850f0eaa80c30c0c03ffffffffffffeaaa4ebacac9f2222009090000008440000000fffffaf3dfae2aaa4ebaca08c
  | 4, 12 => 0xfffcecb7eecdbf7ffbffbdbfaffffaa92daa03ffffffff5360ffffffffffffeaaa4ebacac9fccfcec27eecdb373eb2facbdaaaaa00b7f009003edc00300f0dd004425255ff03083b02c8dfffffffffffffeaaa4ebacac9f0a0a0014700100280c0000010
  | 4, 13 => 0xf0f0f0e38f0e1557f3cf3f3ecfffffffffffffffffffffffff000011480112400000000240500aa0002d00000024c0000000fffffaf3dfae3fffffffff3ec555500000ee4800002bac000addcccc276ddff3338bbcacadf0000000000000000000000000
  | 4, 14 => 0xffaaeeb7f44dbffffff53dbfaff5555fd2ffffc3c93faffcfff0f0f0e38a081557f3cf3f3e0dd88ff6f655ffff3abf52ffdff0f0f0e38f0e1557f3cf3f3ec222200909000155df54535360fefeeeb7fecdbfffffefbdbfaeeeefffffccdbfffff6dbfffa
  | 4, 15 => 0xccddee276eedb3f3ab2fecbda0000000000000000000000000ffffffffffffeaaa4ebacac9fddddff6f6ffffeb28bfaefcdffc0044a5244db43493e03d8faf0f0a0828a000002428a00000ddddcc276eedb3338bbeecada00005061050e1555b1453f3ec
  | 5, 0 => 0xcccccc276ccdb773ab6dadbdaf0f0f0e38a081557f3cf3f3e05f5f5f7d7fffeaa80ebacac9ffffffffffffffffbefffeffdf0000556d255fc00000000ac9ff000f0e1050e1555b3c53f3ec0000114800000000000002400f0f0f0c28a001557f3cf3f360
  | 5, 1 => 0xf0f0f5efaf5fd557f3cf3ffff5555ff480ff6ffc123ffcff0f00000000000000000000000008888ee2760093ff3a9452dbd0ff55fffd2ffffffdb3ffffffffffffffbdffefffffffffffefffffffffffffeaaa4ebacac9ff0a0f0e380081557f3c53f3e0
  | 5, 2 => 0xddddff6f6ffffff3abffeffdfafaffffff0f9eaaa4c30cac9300aa0002d00000024c0000000f0f0f0e38f0e1557f3cf3f3ec5555ff480ff6ffc123ffcff0ffffffffffffffffffffffffff5555ff480ff6ffd5b3fffff6f0000000000001541214505300
  | 5, 3 => 0xffffeeb7feedbffffffffdbfaafaffffff0f9fffffd75ffff300005061050e000000000a08cffffaa92daa03ffffffff5360cccccc276ddff3338b2cacadfeeeeeeb7fccdbbbbcf2cacada0000556d255fc00000000ac9f1111114803324000009242405
  | 5, 4 => 0xf0f0f0e38f5ed557f3cf3f3eff5f5ffeb8ffeffd7f3fffffefffffffffffffeaaa4ebacac9fdcdcec276ecdb773abefadbda0f0f0f1c70f1eaa80c30c0c13ff0055fd255ffc3c93f03fcfffffffffffaa92aaa4ebacac90222211d89112400c540012425
  | 5, 5 => 0x1412005003000f5f0f1c7af1eaa80c3ac0c13f0a0f0e3850e1557f3c53f3ec0000f0400000154121450f300ffffffffffffeaaa4ebacac9f505000000f061555b3cf3536caaaa00b7f009003edc00300f0ddddcc276ffff777bbfffdbff
  | 5, 6 => 0xfffffffffaa93fffffffffff0cccccc276ccdb3338b2cacadaff0055fd255ffc3c93f03fcfffaaafffff50f3fffffc53fffcf0f0f0c28f061557f3cf3f36c0f0f0f1c70f1eaa80c30c0c13ffffffffffffeaaa4ebacac9f0000000000001555b14535360
  | 5, 7 => 0xcccccc276ccdb373ab2dacbda0000002520090000000000090cccfce277cedb3b38f2cecada0000050c2051c000000000c13f0f0f0e38f0e1557f3cf3f3ecfffffffffffffffffffffffffff0055fd255ffc3c93f03fcff0000556d255fc00000000ac9f
  | 5, 8 => 0xa00050e10008141491403f0e00000050c2051c000000000c13ddddff6f6ffffff3abffeffdf0f0f0f1c70f1eaa80c30c0c135555556d2fffc00002bacac9fd8d8ff6f6f0f3ff3abcf2ffdcfffffaf3dfae3fffffffff3ec0000000000000000000000000
  | 5, 9 => 0xf050f1c20f1eaa80030c0c13ffddffff6fffffffbbfffffff0a0a5f7d70092aa80c000ac90fffffffffeedbfffffffffffa555500000ff6c00002bac000faaaa00b7f009003edc00300f0f0f0f0e38f0e1557f3cf3f3ec555500000ff6c00002bac000f
  | 5, 10 => 0xffffffdadff6ffeb6fffcff0ff0faf0e3df0e1557ffcf3f3ec0000000000001555b14535360a000f0e100081555b1453f3e0aaaafffff0093ffffd453fff0f0f0f0e38f0e1557f3cf3f3ecccccff6f6ccdaaa20a288ac9a0faf0f1ef0f1eaaa4c30c0c13
  | 5, 11 => 0x5555ff6d2fffffc123ffcff9f000055480556c00000000ac0f0f0f0f1c70f1eaa80c30c0c13ffffaa92daa03ffffffff53605555ff480ff6ffc123ffcff0fddddff6f6ffffff3abffeffdfffffffffffffffffffffffffffafafaf3df0e3fffffcf3f3ec
  | 5, 12 => 0x1555b14535360cdcdcc276cfdf3338b3cecadbf0f0f5eb8f5ed557f3cf3ffef000000000556c00000000000ffffffffffffffffffffffffffcdcdcf2f6cfdfbb38b3cecedb0f0f0f1c70f1eaa80c30c0c13fffffaf3daa83fffffffff3e0
  | 5, 13 => 0xffffffdadaa03ffffffffff6000ffaa02daa003c36c0fc0300fff0f5ffaf5ffc3ed3fa3fcfffff5ffffaffffffff3ffffffff5f0f5eb8f5efd57f3ff3ffefaaaa0092d000003edc0030060f050f0c00f061555b3cf3f36cffffffffffffeaaa4ebacac9f
  | 5, 14 => 0xfffffffffffffffffffffffffff55fffd2fffffe923ffcff9faaaaffdad0003ffffd453ff60aaaa00b7f009002a4c0000090f0f0ffeb8f0e3fd7f3cf3ffecfafafaf3df0e3fffffcf3f3ecaaa0f5ffa0093d7ff1453fff0fffffffffffffebedffaffcff
  | 5, 15 => 0xffffffdadff6eaaa4ebacac0fffffffffffffffeb6fffcff9fffffffffffffffeb6fffcff9fffffffffffffffffffffffffffffffffffffffffffffffffff00f0a0028a000143600f00300ff00fffd255ffffdb3f53fffffffffffbdffefffffffffffef
  | 6, 0 => 0xffffffdadff6fffffffffff6ffaf0f5ffaf0f3d7ff3cf3fffcfffaffffff5fffffffff3ffff00ffaa02daa002824c0ac0000ffaafffff0093ffffff53fff0ffffffffffaf3fffffffffffcfff0f0f38f0e3d7ff3ff3f3ecaaaafaf3d0083ffffd453f3e0
  | 6, 1 => 0xffaaaa92d0003ffffff535360a0a000a380080016d000300e0ffffffdadff6ffeb6fffcff0ff5f5ffeb8ffeffc363ffcff8ffafaaa92da003fffffcf35360fffffffffffffebedffaffcfff5f5aa828aa03fd7f3fff536000aaaa02d00003c36c0500300
  | 6, 2 => 0xff55fffd2ffffebc93faffcffaaaaaa92d0002aaa4c0000000ffffffffffffffeb6fffcff9ffffffffffffffffffffffffffff55fffd2fffeaa802bacac9ff0f0f0e38f0e1416d3ca3f0ecffffffffffffffffffffffffffff0a0928a003d7ff3ff35360
  | 6, 3 => 0xfffffffffffffeaa4ffacfc9faa0000b52009003c9000300f0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebedffaffcffffffffffffffffffffffffffffffffffffffffffffffffffffff55ffd80ff6fffdb3fffff6f
  | 6, 4 => 0xf0f0f0e38f0e154363cf0f38cffffffffffffffffffffffffffffffffffffffffffffffffffa0a0ffeb80083fd7f1453ffe0ffaafffff55ffebedff03fcffffaafffff55feaaa4eb00ac9f0055aa000aa003c1200fc0300f5f5fae38fae3fd7f3ffff3ec
  | 6, 5 => 0xffaafffff55ffffffff53ffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 100 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 100 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 809 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 809 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 809 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 809 then wireAt i else 0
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
  | 5 => 1
  | 6 => 231
  | 7 => 1063
  | 8 => 553
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb971f973
  | 6, 0 => 0x45dde895455c8fcf45486145437d6c724321184c41c74e3a417d606e3eb0b1da3e88c29f3e7ebca23ca653873b91ec243a69f5a839de84f138ff12d938cda44a387b11c2383c884f37afcc983725dc0035c20f51334a0d4a3182a9c7315b969b3131c435304bfece2eedfdc62e698fb62d86e9d22a90e0792a4f9a832a05236b29677c8f28eb16c028687856282dc50726f9ce3a26be30a5231ed2ca208ad6f720020a771e8c7a9c1d6388311c7d50e51b6cbf431a7621ae183fd18d183d510b1772a5851768155516d3e188161fedd713ad367f120c57980f0a37a70c5b3f400b925632093d9a5607756f5c0669dfa3066829e90138ac99011484c8009c1dbf
  | 6, 1 => 0x8b08e8e3895e8fbd8517d38b8515d38c848c62d48484b6c58380612f8266db25819df21780fc8fc7803066ce7f49363b7dca9e287dc542da7d3426df7a90706e7866bced7744487e76ab2e2f7653352b754f4658742a1754742000bb7398f4a37394900471bc8b5e6fc4af2f6eb93b606dfd06016c5e46686c3b3ed06bb5cf356a6acbb4682ea229680481a367579e7065d56c176523ff9164866405644a41eb62eb2eee62a910dc62a121d361a7d2996187eb5e5d37701d5b222ae959ff14155966900f57f0f90956b56a435653017756403415542c2cc1541aac66521615f651f35c1e5152ddd05085ff9f4d120b264bc250444b7162034b5fc879476d2439
  | 6, 2 => 0xd1ef6ff1d1618854ce2e3f12ccc10628cc4bcffac87320bdc7e204c2c75e79b5c69ab7a2c62bb459c508eeaac26f75ddc1add0d1c1a430b3c101130ebf44f7cebea32e35bd366c42bd15e38abb53fd2ab9890857b85df3d1b77b4dedb6ea31f2b663ad18b56e5d90b4c380fdb4bc4dbfb48073d6b475cb8cb443fe9eb4104876b35be0aab25cdc71b2222922b19d8809b02d3181b009403eaf0aaebeaed9402fa990af0ea7e54e00a73d601aa671b500a59cedc4a56bda48a5407afaa36f254aa1dd2d54a0c845a3a09c7c5e9ef6b2a59c3c30609c2df6779c00bbb39a36bbe999124af696ed7b30960da65c93a069839339003a92d292c49169d377905c8e04
  | 6, 3 => 0xff6a2ba2fe1e7b6ffa4bd933f9f61041f9b9134af8ad9f7bf5725718f4e6e661f3d63a0df3d0debff1c5a5a3ee7258d2ed170ce4ec46a98feb9c36b4eb7c4f79e9a49088e7c82743e6d4cbe4e6aa2290e5c9311be3f37830e3c028d9e3b16a1ae35af42ae1e55d24e1ce062de0ac1c9cda7a63bad9f9597fd983f9ead8acbdb8d5de096fd5c4644cd5b6b45fd57e831ed5542c94d345b27bd2c85609
  | 7, 0 => 0x1101aadf10e7060f106aac061067e67b0fd4a5750fd0eae90f944e600f0a37a70ef32bf10ed0b87e0dcbec5d0d69f8b30d2eb4f20c970ea40c51f0e90c4aed7e0c33e2950c18ba750b20270b0a91bd830a5779500998f6710975d7d208ff05a508facc2e086fcdea085d631f0854b33407a8ecb8079c6dbe076ca8b5072b8fbc06d5952e06c574c4069d8393067b72fa066829e9062261d5057d9fd90538722e052e909a052b320004bc783904149159034829b802df34f902bb12e202b1e7b602af43b6025be6850218019b01f65bcb01dfd2d501dd0ad401db3ac101c1d4af01c0a2e70139acb00133703400fe0bba00e7463600ddacaa00bfe91600053e41
  | 7, 1 => 0x202c095d20020a771ff036351fd811c61fb48d941f989a2d1e9c7e4d1e2f2aaa1df2033f1dd37b561d69b1791d6063d91d1043301caf01861cadccc41c1b4f211c0f84c21bc4a2331bb5f8361b8667f21abab8251aa030a61a609bfb19f6988819c44b9919a3723619a315671967a0ba195e111b19564e121931313f190d62d618fa93691874ded0181c0ca317bf34b4175808f016ff47ca16d3e18816792ffd16658c1a166030cc163044fe162304d015e7beba158a5a4a152e337514f44be614a27132146ac20b1455064213db80c413cdcef5137d159a13525e14130fd46b12f79db5124f981e12344f22122b4304120d0f3e119b4df5118e29a21164664f
  | 7, 2 => 0x2cf1b2a32cdd6e902cbc75032c76e7bc2c6000622c5b9b5e2c46766c2c0bc31d2be83dee2bc41b672ba14e5f2b4fb9e82b4a4e572aee3edf2aafe87f2aa9d01f2a365acb29dce86d29da22e22993a3d42931c0292899f5ac2891e9e2287a1f8428727a44283e1289278b7ca52780561127658a0526cf67d3268b58172650a4c826360693260300c025fbf88525f71a8025e3487a25c8bcd825c807b925b8ea7e25463403252993fe24e8c70d24bed15324b2ba81248f15d723dc85f723d89a0723c3d3e623bd7fd6236221852273fc40226f297821fd997521f97daf21811b9d216f51192141864720ec656720cc78452095c482208cfc252086e9f0205b4efb
  | 7, 3 => 0x3b7ba0d23b56b80b3b2e2d9b3a9d51493a13611739cae2fd39c351b3399a680e397b149c3971f2543927368d3926d0fb39170b0e390a1faa3878e26b37e6fc043734ec3337235dc3370cfcf836e9b4de3652973f363e06d3362166ce35d2ac5935c4d8d834e232f434d71e5234d458c73416267d338ca333336bcf1033007504328d461d327d376f3229cf8a31e4291431cb1f3231aae3a5316ec9ce3164e7e83151dea330c2c5b130be633530ba657c30b1fb2c30ac6064308333003043c9653020404e2fce003c2fc3c1782fb9dcdc2f890e292f497c342f30353c2ea3ef8d2e51cea52e3cf7822e2d98992dc2b55f2d8fa4172d8598e42d457aa52d401883
  | 7, 4 => 0x50163bdf4f39a49c4ec86d5b4ea8df604e0b11554deb8f024dd2f6ac4dcababa4d68f0c54d5727714d3931b74d3320ad4cdeec904c940c4e4c5c6bea4bf6ce9c4bda97b44bc883e84b9524194b5fc8794b4b224f4af7ca634af6c6034ae764b14ad4bf8d4abd17144a80849f4a182dc1495d7fa149485ef2493fe198492d725747b7d86d45da05c445cec588459003fa45639814453a480944a83e89449cab7f446036eb4434ab2044019ca943bbe51b4361a93f42652395425cbab84233104941add908407c88213fd65ae43f61959f3f0ca2f23f0b15ba3e9706b43e5784fc3d57ec1e3d53b7463d536e2e3cc7f79a3c711df53c01a6cb3bc25cb53b8dcaae
  | 7, 5 => 0x5fad25935f7e12cc5f4c422b5f02e4255ef28c9d5e861e9a5e2af37d5e0501665ddd122b5dd98a345d81b6995d448e255d414e7f5d2738d75c8581a55c7829765c4423e25c19f3645bcef71f5b75f5885b255c2c5ae63bb05ac5f2ec5a3f1ea55a25d20559fde2ca594ea54058ff5b2158a89c8e585f81d55821f3d657e148c157896fd0578522c357655bba57105f8757070c4f56c95de356c6985856c64e4356650c995627727b55d15a3455cf124055be50ef555b6abc54bedd225476faa35463fdb55442c47553f4d42853e2c52953ba1c82537e628e531d996652f5349d529eb81251b9b56f516870d55132601450ffbcde50dcfa9550bcc399502f3b10
  | 7, 6 => 0x70eaf74670dfdc7e70abd6ca70a4f86370833a4e7075e59c705096566f61bd9c6f4ed3d16e295eb96df22b9e6de78ef06cd6c8606cb680176cb58a956c85ab036c8448876c3342826c1d2efc6c15e9156bc734426b24d4e16af397156ac05b686a4678106a40c5b769fc764669840b4f6938c57869031bbb68e3348068c920746889e0736861b2b6684275cb67f3029567be2113679e9220675cdf6966c92d046602c52a65e403f765a07173657a267a64e7d4c564cfb05663e0daa3633cdcc7632f3cb5630d969562e9a1cf62d1bbfe62ccf2c4625000bf61b8fef3615a5d37614187b861270de0610e0eaf6107235260c1d93160ad96c65fe2f2035fc44400
  | 7, 7 => 0x7deab6337dae52e77d86fec27d6c15fc7d3698b97d2b15527d17b4527cf9946c7ce131137cd451587caee35a7ca5710b7c8e66227c1ca7b17c049b887bfd909a7bf5e21c7b8560767b3c6fc47b2246947aa4048c7a8977857a804b167a7bde1f7a618aea79fe75a079a807f8796ca7a078ead56578af36c17897571878860f8278273e62780e3b13775bb929771ff851770df73176ec3a3b768628ac7671f94a764ed88176497d33761484827610da267609b9cf75a999bc7567283f7522dad3750cc31e746f70fc746f14e673fad5ba73a2ad457347d38f732c3d9a731551ac72b66a1272395a8872378e61722a8a6e72186c61719afeef719899b970f06965
  | 7, 8 => 0x90a7af9c9091e7ae905fae46905c8e048f561c6c8f212ce38f0e14ce8eec82708ee289038ed7b53c8eb5d9028e0f87228deb1aab8d31ab898caf76fd8bee0bd78bcf54e98bcb13fc8b7232308b4205528afb01f28ac96ee18abe55c88a7a5d728a6c67b38a4cadd089c2244789a815928955c37588f93b39882df2678805ca0187c41d70876543ae86c4cffe86a5779886a47f5d8698f625868ac88b867d885d867a8758864a1761860495ee857a9b808515d38c846c584a846045eb8422344c841b593183b3d1098386b1e2836a57f8832734518285c691821fca3381e2ca168141899c80c26a0880b9fb457e9f91a07e5e499c7e36f1407e1641fe7e09bf00
  | 7, 9 => 0x9fd19a899f9a0f0a9f473ef19ef5ef599ef5815a9ee8b0019ee8402f9eacf58c9eaa30019e9ddfd89e85bb699e57715f9e103f359dbfc3e49d94ea5e9d693aad9d577f529d4c36309d1eedb49d1992669d16f8909c9face29c7cc1539c5cfa4a9c5450049b8fb2109b69b2ca9abd2e659ab5ef7f9a8f70539a63a1d99a53094c9a1f04419a0adbb499eba47299e8769b99d39a8b993fbe53993a630598ede31198d1428798c5d5839876011e97bb0c7997acbdb1979656a29752cf479741ea3196b153ff96908a20960da65c94c06ab993dbdd1893646bf0928f374992581d029254013c919a97cf91890b869126fbd29114064c9110daea90e1406c90c20f4b
  | 7, 10 => 0xb044a1abb032b5edb01a02feafff8846afd7ac95afc067caaf95b2a8af86b081af7d8e39af5fa4cfaf12edf9aef18a41ae98a93cae5f719fae30b330adc0bf04adb2e3d5adadf1bbad977fb2acc838f7ac124d99abe01b03abb50135ab8d39dcab88b128ab5b74a9aafa63baaae116caaaa6637baa95e791a9de97f6a9cf8fa6a9cc75e1a964a337a8b2df49a7f7c580a7df69cca6d67604a6988a60a67bea5ba651fbc7a63b1d6aa637c91aa5b7b460a56db6dba52edc54a5131d6fa4e4364da4d3afe8a4a9a228a476667ba454e127a3c6529da2d4b0bba2d128c4a2b7fc6fa20951b7a1d88848a17419bfa13bc272a106e3f1a0b572eaa06d94189fdc26a5
  | 7, 11 => 0xc0e45179c0ad224fc05b82abc057779fc03e47a5c03691f8c023c9a6bff9f808bf4c849dbe9f11fbbdc37452bdb64b1ebda6d551bd67066dbd57b953bc9c0c5fbc1796e1bc09f5bcbbefa7a6bb907fecbb8dba61bb8b5491baaa81e8ba700658ba286b0cba28122bb9b416a7b9b1511cb966b376b9042b79b9012b50b8f8d12bb8f1c043b8d73c9cb89f86c5b89a4bd5b88be143b8326cf4b7b1508bb7ae08a2b7abe818b78e6097b777c4cfb7599c14b739b4d9b72f2cf1b69bac16b665f7e0b6348951b5baa69bb5a4d64fb5a174f8b57b861fb574d8fab56e394bb398956eb34acaf8b2e488ceb2df2d80b2b73e45b1cfdef2b1ad2925b17be717b091e1da
  | 7, 12 => 0xd09f043ed0675f12cfb91ec9cf5d67b2cf1008b0cf0f4546ced100d5cebd5b67ceb9c2d7ce85770ace2f2bf1cdf784aecdf549fdcdd1fc9ccd97494dcd955fcccd88ff95cd88a925cd3d5fe9cc6437cccc63f5ddcbc0b069cb82671bcb7526edcb67d928cb09da04cae3e5e9ca82e4d1ca148ff1c9e5c2adc9dbe0cfc96865f5c952a32ec8844109c87f4718c861f688c77d6521c7211be5c6db6c58c6b2796bc6ac3bd8c6658210c639282cc62dc337c5c6048cc5bf63e6c5bb06c0c5ba0898c57678aac506b13dc490a242c46b04dbc403ad38c3b5201bc344cd9cc2cd0c77c2af464cc28f7a3bc24e5a2fc1e6d52bc19d0f9bc18604b2c1816788c0f75b16
  | 7, 13 => 0xdd1950dedc8abbcedc77b289dc71d6f2dc3ecb7bdc185a64dc16dd87dbdf2e83db8b9fa6db89aee9db8828b0db640746db57c61adb126aabdb089521dafe5c63dac79d07daa0fb9dda9b2f8cda706628da69977dda239f2bd94878acd8ab8c6dd818a4a0d7c9d0fdd7b762f6d75d54e0d74fbb92d74b9fccd739dc77d723b091d6cf9d79d6cee20ad632cc66d61e9a62d613055dd5542c94d4f9c91cd4d75b0cd4a2d4acd491ba7fd46bfa92d42cda16d41c4f4ad40fa247d409145fd3a7191cd3984e2ad2fe9e13d2f411f7d2f06e18d2ca58bcd2b03036d22c0c31d1b7081dd1b12bfdd181916dd17678aed168923cd1561b06d153557bd14c61b5d108534d
  | 7, 14 => 0xeb9028f0eb7388ebeb633438eb5b6847eb31f22aeb1b71fbead661aceaa74662ea7e72b0ea267ae4e9a35f3de95de944e94558f2e8bdf12de875cb50e857d366e835be74e8240846e804970ae7c77049e776ca17e776c717e74541a6e73c13c8e735b29ae72a9f36e70ad82de6e9c486e6e25abfe6d02b6de6cc7cd7e5fe8281e5eb0704e5ba54d6e563cd62e52a800ee500e72fe453c108e43dce63e430f61ee42b15fce3e840e8e3a2571ce323df01e2d72b5fe293de15e24d3f82e2443485e243d4c0e20e9720e1ed490ce15f31e2e10d5344e0ff7bf0e0f8803fe0d06929e0cbc117e0c3e70de00806dadfdf8bdfdfcc4edcdedfcd84de6f68a2ddf1c139
  | 7, 15 => 0xf9b11091f905cab7f8b10098f86e9ce7f8604d8ef84907b6f82b6618f7db01daf7cbc771f7b43823f7aedcd5f766e720f75ce064f6be1b59f6819ca5f65f197bf64e45d9f5fd26dcf5ef83e5f5cda1f4f5a8419df4e6690cf4cd8230f3e928d1f3cf99bdf31cbe89f2a5904bf25616d1f25056e8f2426102f23d4da3f1f919cef1e4bf45f1c5a5a3f16413b5f0ffd9aaf0efa983f0e53804f0804fb8ef505835ef4cb20aef237065eefdf988eee42dfdeec41471ee9f484bee667abeee5ea42fee5c41c7ee587d50ee08d674ed8598dfed828e9eed7f06a7ed0991efecdf1e4cecd6a87fec953893ec84cd3dec772b3eec3446d8ebe9a055ebbf6fd7eba62559
  | 7, 16 => 0xffdf9f6affb09ff9ffa51c9eff7013abff68985bff5e4a71ff3d0c90ff3a2508feff169ffed01455fe9888c1fe6a0aaffde618fefdc961f4fd8d0b63fd5a7d4ffcef2995fcd4e632fc5b0708fc38c45cfc29c4fafc09642efbcc198dfb762a92fb531aaefb50a668fb48ea22fb3c0fc5fb3647f0fb31832ffb2c27e1fb15e084faf72a31fa5467bafa51a22ffa16eee0f9fde3c6f9ceb346f9bce6f2
  | 8, 0 => 0x1afe2ed51aea0a4d1ab270b8194af0fa18f6971718d249fc188644d0182316f1165c07191398ef5013172ba7127e084312125046120700081203cd3d11aa665d1133706110fb98ac0fd78a7a0fccaf800f3ad1d20f0eb80d0e5a47ce0e0815b50df8ccb50dd52f760dcb36fc0dc84fe20dc3730b0d82bce40c773f860abeb7b10ab35a530a7b81a90a6e173a0a4627ff0a39349c0a332f510a2c15650a165c0407db97c8078e7200074f616d074f5184072b442106f85203069910f8068a022605dedabf053879fc04c06354048b09aa0449746d03c5ab72030b9f2e02b2e7c002aad2c5029f3d0301dbcf08012c952500e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x353ad8eb351f28e73517af45346eef69340a2dc333fa8a6f32624d2e321af59831f62cad31cd2cc231a908833157935130290db42f2a78582efb36e42ee480802e5e87332d4e2c012d3e919c2c76797b2b7606152b6edaf12adb030f2a7f57d22a709c152a4383fa2a03bd0c29c1469029bd37e2298a64c92946da27292cd5a028f77bf62770017727335ae826e82b012629e4ba254a64ef24ebbc022406283b23c8f7f123771c9922e9472922cbe4a522a83ace2272cfa3224ab559216a7a5e20fe59dd20413c611f6c42e51f598dcd1f54e0291f521a9e1f233dd11dedaf2f1d48f2521cb620801c4f9d401c4f95081bfa5e071b7a5e6c1b5837d81b23c168
  | 8, 2 => 0x4d625a1e4d4d1ae64d0926484c3413564c197ce34beff0934b8bd0864ad6c4c94a46c813498803884982a83a48729a8747fa03ff47e83f4847aa8650465f8381460f732745c4a49d455186bb4518904744cc331244bce07c4424224d43ef3faf43cc671743007ac4429c681a4273a13c41063c8740fbaa51404f1c0b403c12c63ff68f7c3f96d4a93f565a033ef803273e95daab3d79f0be3d5b38783d421e443ceb48163c82caf53c5548163c1a0eb13bef7fd43b7a38d33b772aa23b6203c23ac240543a93fdb63a5d6d8d3a4ff2593a4adc8f3a3de66b39def1f938e13390378e462f37839df3375cae6737599ab236b8da2f36749073357b370535758c3a
  | 8, 3 => 0x6bd100ab6a9ca6ba696c7d4d689a8b93687be4eb686b79bd67f995c067f6d03567c38335670c27f966a83bea668492776673a3f3661c891c65ac0cb865a9e554658d4dec657e3cb164fe0ced649c97a163e0daa3632cf89861ef8f4561cbcfb86123ef47611f4c9560e283725faa0f485f0070025ec4e5225e6fdd7c5dfdfb1f5d9313835d2be6265c99a7b05b642e405ab1743c5aa50f2358d9d4175709eed657071c3856fefd6556f6dacc5628883b55b0691a55802c59551bf51d54e7127f54c439e754b439e854acda40547a381d53af9a6d52d9dbb352bb119b5169f3c25146eedb4fb656414f3dc68f4f23b3f54ee79c974eca5aec4ddd2f934d654bd9
  | 8, 4 => 0x85096e7584cb225e848e7339847d64f584515c62843c7a3583a7510f838f11738338b34d8245fc6c8166b81281609163813494a080bf2f298059a252800163fe7fd0a08c7fc58d287f3218677f19460a7e22d36f7e1a41d17e1902957ddf8e827d6c23487cd1c3137cc8d37b7c5cd0ed7c5139427c493b477c29ac4f7b0410d47a73dcc57a72d59579eed83c79eac4a479925e63775fe21d7703944875a3384475835276757c98e97433b9e774202eff73f2d574731551ac72973ea3722f1a6071df6540716e180b706ee5426ff842d26fe334a96fdeeb236fbcfbd86efb5b9c6ecdba586def1a866ce1db266c3fb0cc6c3b3fd86c2af9786c21c35c6bdfc991
  | 8, 5 => 0xa637c91aa5e1048ba595d4a4a54897d8a4c972f6a445f1fca4219285a2bcd0bba250b03aa1b7ccb9a1798e489fe86e8d9f7083209f665d639ed6f20d9e6b37349d68ef7e9d5b9bb69d1eedb49a6fb1559a64342499eba47299d191d899601a5b98a02c33988a940b976cea5a969dce7695f6170295cf9faa9575775e9430861d92e93b1e92586433920cf37f916cbbed90bff9e990bdf752904481bd8fac9e2b8d8d8c8c8d6196138d217f1f8cac0e998c711cae8c564a1f8b44b64e8af104c38abc432d8a1e349e896c6154891d8b738916220788f3d1a288e0c85d88d9bf08887d9a7e87eccaff87d44ae6878f7c00866a8faf85a5fba685618e778533b156
  | 8, 6 => 0xc3c94e1ec35c2706c31a71ffc28895cfc1c961a3c1a17268bffa6377bf932072bee9bc69beaa9bedbea0b357be46a967be447e4cbe3cff8dbda79e73bc493651bc1bf5eebbec2fc5bbe65413bb73ec4ebb314856bac7e909ba5dd02cba193071ba0fad65ba0d321fb9a9397fb917cd8fb91526ddb8d96746b89cf869b873dd03b6e1f9a3b6d8d75bb68da774b6074455b5f3d32ab428e0a8b359fd8cb2716118afe6373aafb0dd90af18598aaec60e88ae13f666ada8e087ada2c284acd12ef0ac905a35ac0707d9ac03c689abd1ae2fab8343f3ab24231eaa57ed2ba8b166afa85be6eea854886da8249728a7a52599a787170ba7325707a6c36e48a641cd3d
  | 8, 7 => 0xe9b49d18e98d012ee955a311e90c618ae7b46f4be7484ecae6dd75bfe646e807e5b9d19ce4f1973be39c45fae2b31bb3e1daa23be1b418c1e079795be052c65fe02ff8c6dfdc66f4dfb9ecf3dbed03a1da3e4308d9ce1a0cd8a178c2d886ad6cd85ec19bd85153c2d7202886d702bf77d6069045d5785759d56a2110d4faffb6d4a43cbbd4029aa7d3261dd9d12c9509d0a04b2ccfe18f39cf3c511ccf2bfc21ce88a557cdd866edcd8669b3cd75390ecd087d4bccf611f9ccaea0ebcb4cccc0cb0bf4d2cb078035caea6e3dcad798a1caada87dc77f12c8c6ff1725c6961c3bc5d12534c5abd254c57678aac541960cc520b378c51ebd74c4724e40c401c7bc
  | 8, 8 => 0xff86af3aff59cf87ff42f187ff1600c5fe02d276fd7c02acfcd07d12fb7f6cb6fa551912fa15893bf9305a69f889789af7e6f7f4f7cc7253f6ba45b7f6b1a46cf65a6128f4ea3e47f4d53b27f4a87c20f3e99500f2d2750bf2cdd8a2f1c13b9ff1714c2bf16dda4df110d2ecf0fd7c3cf0fa02bdf0cb414af0c94cbff02010b5efced22eef7f5168ed235708ec49cb77ec02065ceb937f53eada512ae9ece1f0e9c11186
  | 9, 0 => 0xebbf6fd7dac79d07d292fa8ecbc2a3a1be137c31b2f317faa31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d3dd5d1c115d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xdc46015300
  | 6, 0 => 0x6e02a2a18002918054c01b06482a60041360153002c1300a98035195300c003c6c02a6001e46015300cea2880180000c0430801b80a824600d8214153000000000000c7195300c032a8a200600dc05412300ea19260180474d8054c01b80c9a86011c364943000000000000b6098054c033a8a20060098460153002c2300a98030518054c02326c02a60000000000016e0326a18047015454c01b04c02a6000000000001
  | 6, 1 => 0x6c2300a9800000a430800b08c02a6011c054553008632882980078d8054c0000012184011c05416300072300a980018d8054c00b06c02a600c546015300ea1926018016098054c01b28c02a60006460153002c1b00a98037195400c01aa6c02a6005d460153006ea300a980470d8054c003c8c02a6001e360153002ca300a98003918054c00000000000258360153006e02a0318001918054c01b80a92a6000005500200
  | 6, 2 => 0x6c0140a98000000000005b80c9a8600006010c200000000000047195300c01b08c02a6011c324c0300091b00a9806210c414c00148c02a600d8264153006e02a0b18065514400c00000b218400d8028153006e02a82980310d8054c01a88c02a6009d360153002c2300a98047195300c01b08c02a601d5460153006e02a0918026118054c01b80a8246005836015300051b00a980170d8054c01b80c9a8600d802815300
  | 6, 3 => 0x4c2300a98047015058c0180ca192600dc064d43002c1300a98047195300c001c8c02a600d8260153002c1b00a98037118054c01b80a82c600d830415300052300a98001918054c01b8caa0060000000000018e02a0b18037015454c0000c02184001e360153000000000000b6098054c03a8649806000a460153002c1300a98043518054c01b80a82c60058360153000020086100000000000040000000000d4654c0300
  | 6, 4 => 0x2a2300a98032518054c00828c02a600c5360153000f2300a980078d8054c01b26c02a600dc05406300002300a90065514400c00b26c02a60118214153008e1b24a18035195300c0000ca200400000550c2000f2300a98036118054c000c6c02a600d8028153008e02a861800010c414801308c02a600000190c2006c2300a98065514400c01b80c9a86001e460153000000000000b6098054c02328c02a6019d45100300
  | 6, 5 => 0x602306498002918054c001c8c02a600d4360153006c0b00a98001918054c01b8caa00600d8260153002c2300a98000118054800246c02a60058460153000f2300a98035518054c003c6c02a600dc05406300000248610003918054c03a86498060058360153006e02a2a98016118054c000c8c02a600dc655003006a32a6018037195300c01b80ca28600dc054163000000000000800000000052a8c02a6011c36015300
  | 6, 6 => 0x2c1300a98037015028c01b80a80c600000490c2006e02a0b18035195300c00000000000099460153008e02a0b1803600a054c021a6c02a6001e460153002c1300a98000100414800148c02a600d8460153006e02a0918047015414c01888c02a6005d4510c3006e32a8018047015048c032a8a2006005d360153006c0140a98043185420c01a8ca9806000a460153008e32a6018067514400c01b80a824600d846015300
  | 6, 7 => 0x37015058c01308c02a600004310d2006e32a8018005918054c00b08c02a601d4324c0300
  | 7, 0 => 0x2300a90000015058800006c02a4000002816200001b00a900000000000080000000002006311520000000000008000e4008000000000000006010d2000001c0b10000000000000006c02a400000010010000014829000010140080000842124000000000002000000000000019250800008c01c40000304c02000000000001000c4028800000c81c40000000000000002a071000000000000000ca9804000046015200
  | 7, 1 => 0x240b100000c4314800000321840000019002000030a8410000000000000000902c40000460152000000000001001190548000000000002000000000100000000000001a400800000302440000064542000001409100001144008000000000000004350c2000021a09100000d5400800000000000200354d4200002300a900000980548000000000004000081220000000420800001935080000c222a400001640e200
  | 7, 2 => 0x8010505880000000142000005414200003008a900000c4058800006c02a400003601520000024051000000604880000c622a4000003900200000000000100015058800000102c4000036015200003108a90000000000008006c00440000460d5200000000000080114454800000002c20000421092000000000000000000000080000000000000640e2000000407100000d805480000000000020000000002
  | 7, 3 => 0x118054800006098040000360152000032a011000001504880000000000000036015200003108290000000000000000d2184000006454200001300a900000d5350800000122a4000003812200003006a9000005945080000c010a4000001812200000240a90000085018800008c19240000000000020032a0110000000000004000aa18400002601520000000000008000a40080000000000020002816200
  | 7, 4 => 0x3088a90000000000004000a828400006010c200001b00a90000188354800000c8244000000000002001b24a10000180454800004a20040000054122000000460900001950088000009200400002141520000000000000000000000000000000000062115200000248010000058054800000902c400000000000000014601000000e048800006a180400006150820000000000008000a4548000000000004002140e200
  | 7, 5 => 0x3086490000000000004002ca2840000310c5200000000000080019048800006481c400000384120000014801000018c41480000000000040040105200001b28010000019048800000000000400000000000032864900000c4430800006220040000000000010021a8610000180314800000518240000460152000012a0310000000000000008c1aa4000000000002000000000000000000000006480c4000001841200
  | 7, 6 => 0x8001a3008000000000000000000000000300429000001525480000caa00400000180e2000000c60100000151508000003024400000000000000032071000019500880000c2a104000036015200003188290000180424800006482a40000000000010002a2090000000000008000002420000431052000000000000000d8054800004a81c400000000000000000000010001a05480000070a84000000000001
  | 7, 7 => 0x18041480000ca192400000540e20000000000000018c41480000000000020000000000002300a9000011805480000ca81c4000000000000003086a90000054154800000c81c40000654c0200001800b10000000000004000718040000000000000022a0b100000d925080000c022a4000035406200000b00a90000015018800000921840000049002000018a601000000000000800c422a4000060016200
  | 7, 8 => 0x2300a90000015018800008a2004000002806200000320910000000000000008c0044000000000000000140110000019450800002c02a4000000000000003288290000059400800000700c400004210c2000002c8010000000000008002c02a40000451152000010a09100000d505480000429084000030416200002306490000000000000000c8244000000000001001b00a90000055300800000d02a400003540e200
  | 7, 9 => 0xc09100000d4300800000502a4000001812200001b0011000000000000800c622a4000000000000001b00a90000180354800008c02a40000451152000012a091000001935080000002082000015012200000008a08000058054800000702a40000360152000001407100000c904880000000000020000000001000000508000012104800000001c200004601520000300829000011805480000c21924000045500200
  | 7, 10 => 0xc829000011805480000c002c40000620d5200000046290000114430800008a2004000026015200001aa6a100000000184000007024400006010d200000246010000180324800000000000200000000020001c09100000020188000000000000000000000200000000008001a400800000502a400006500a200001284a9000019530080000ca20a40000400c1200000b2091000000043040000000000020036015200
  | 7, 11 => 0x3008610000019048800006202a4000036002200000042a90000118054800008a22a400000281620000014071000018435480000000000040003905200001b00a90000000000000002a0aa4000065105200000802090000000000000006201c400004601520000014601000000a31480000000000040035412200000040b10000002038800000a8244000000000000001b20910000000000008000500c4000005412200
  | 7, 12 => 0xd8054800002c9804000036015200001300a90000000000004006a9a840000038122000020882900000d4300800000000000200631052000018260100000d805480000000000000046015200000004a0800000000000000c420a400000285520000000000000018031480000000000020002815200002306a900000d8054800000302440000600d52000002a829000018021480000000000020000000000
  | 7, 13 => 0x1800b1000000a400800006282c400006010c20000000000010001904880000000000020000000002000b28a1000010d430800000000000200018162000000000000001800588000064980400000000000000102401000001a30080000051804000000000001000000000080195400800000a82840000620d52000002a091000010d30080000050244000060109200000326a10000099054800000a82c40000324c8200
  | 7, 14 => 0x8000000000800c01924000005416200002306490000000000004004a12a4000063105200001800510000006300800002c02a4000036015200000146a10000019038800000322a400000000000200300829000000000000800c021a40000000000010001c0b1000018031480000ca1924000000012100002028010000118354800000c92840000008d4200002300a9000000000000400000000020062105200
  | 7, 15 => 0x328a10000180058800008c02a400003040620000000000000001a30080000ca20a4000000000002001b00a90000058028800000002c200000645420000014091000019540080000071804000000000001000248290000098054800000000000000039152000002a601000000032040000620244000060109200001b2011000000000000800000000040000000002001b00a90000002048800002a82c4000006412200
  | 7, 16 => 0x34801000000000000800000000040040016200001820a9000000000000800c622a400000390020000000000000001935080000c020a4000000000002001b00a9000000000000400000000000000000000000b00a900000000000080062a0040000421092000001c6090000019038800008c02a4000030016200001886290000006400800000d02a400000551520000230011000000000000400050044000010041200
  | 7, 17 => 0x1460100001180548000000000000004601520000230011000018435480000050044000000000000000328a100001803148000064980400006510520000000000008010d008800008c02a4000065109200001a80b100000d9048800002aa0040000000000000000000000000c9320800000000c200000010c100000000000000019038800004c02a4000000000000000000000000058054800000000000000460c9200
  | 7, 18 => 0x80195400800000001c20000000000000022a0910000002028800000100c4000000000002001826010000000000004000d2004000002816200000000000000094254800006c01440000064d42000032a6010000184454800006c02a400003010c200000040b1000000000000400000000020016015200000240b10000000058400004c02a400006150820000000000000000a434800002c0244000061416200
  | 7, 19 => 0x32809100000d4300800000000000400214c02000000407100001180548000000000000003510c200001a880100000c1300800006c02a4000000000001001aa6a10000000000008000102a400000000000000000000008018432480000000142000002806200000b28a10000188414800008c02a4000060016200000000708000118054800000000000200600d520000024601000000000000000c010a40000600c9200
  | 7, 20 => 0x2300a90000054154800000502c40000054062000021a861000010d058800006c9284000060115200000140a900000944008000000000000000000000200000000000001240080000000000020000000002000040b1000001505080000c41aa4000000000001003108a9000000a03880000c21aa40000000000010000000000800c1048800000502a40000100412000032a0110000000000000008c02a40000048c0200
  | 7, 21 => 0x100000000004000000000200018c0200002300a9000000631480000609804000036015200001b00a9000001903880000000000000021484200000b20a9000000000000800caa0040000324c82000002a071000001904880000c420a40000254c020000000070800005430080000c01aa4000000000002003286490000180214800008220a40000324c020000180209000000a40080000000000020000000002
  | 7, 22 => 0x10010d43080000000000000003816200000000000000000000008000121840000405002000000c2a90000000000008000502c40000000000000002a0b10000019250800000000000200364152000002a031000000e300800000000000400054142000001c629000001904880000c41aa400000080e20000000000000000a058800000302c40000038062000000000000800c9300800004090040000350c0200
  | 7, 23 => 0x2a2a90000019048800008002c400000640e200000000000100000000000006c02a40000000000020030864900000d8054800006c02a400000000000000004091000000e154800000000000200000121000002a0b10000000400400000a81c400000290c20000014801000018445480000000000020006815200001aa60100000000000000086a184000043500200003008690000000000000008220a40000054c5200
  | 7, 24 => 0x8000000000400000000040042109200000320710000114400800006c82440000038c0200000140910000118054800006218a40000000000000010a0510000100028800006c9284000001900200000000b0800008521080000000000040016015200000000000080000000008006c02a4000000812200000b00a9000000042440000000000040021402200000322a1000000a048800000000000000018c0200
  | 7, 25 => 0x1c6a10000195300800000112a400003600220000000000008000040040000010a84000036012200001300a90000114454800006c02a4000000000000000326a100000c900880000010824000000000002003286490000000000004000902c4000005412200000a82a9000000000000000c622a4000003900200000340a9000000000000800031a84000000000000002000a9000000a300800004c02a4000000000002
  | 7, 26 => 0x140310000000000008008c02a4000061508200003000b10000118054800000000000000000000000000086080000d8054800000918040000048c52000002a6a1000000000000000c019240000160152000012a05100000123008000000000000000080620000188629000000a150800000d20040000000000010019205100000d805480000050824000001812200002180b10000100058800004a12a4000000000001
  | 7, 27 => 0x1aa011000000a03880000051804000004816200000000000000012154800000000000400301052000010a0b1000000000000000c222a4000000000000000000000100000000000006c02a400000000000100000000000001504880000000000040000000002001886010000118054800006c02a400000080e200001300a90000000000000006a9a84000046015200000b00a9000001205880000000000040003812200
  | 7, 28 => 0x21a03100000000000040009180400000000000200300649000000000000800c6212400004010c20000000030800000201880000c018a400000690020000000000008011835480000000000000025095200003086490000059450800006c02a40000654c020000000000010018043080000051aa4000006412200000b20110000000000000000502a400000000000200000000000000000000400000000020000000002
  | 7, 29 => 0x1b24a100001804548000064980400000000000000102401000011805480000c0212400000000000100000860800001240080000070044000025416200001b00a90000188454800002a02c40000000000020000000000000d8054800000000000000028062000019264100000c9058800006a1804000010416200002300a9000011805480000c002c400000000000200000000000000000000000c620a4000065402200
  | 7, 30 => 0x800004304000080a00400000281520000000000000001925080000ca19240000048d420000024801000010d05480000000000020000000001002300a900000000000080042a004000065412200000a82a9000000000000800c002c40000068c0200000140710000184354800004c824400006010c200000140110000006058800000000000400655002000000000000000401048000000000000004340e200
  | 7, 31 => 0x1b00a90000000000004000001c20000324c820000230649000018d058800006c02a400000000000100032091000000e028800000700c40000631152000000409100000d5058800000000000200601052000000c0a900000000000080001024400000541620000208829000000000000400000000020021484200000000000000180434800000c82440000460152000001c0b10000000000004000b180400000180a200
  | 7, 32 => 0x80000000008000120a400000000610000328829000000000000000000000040001816200001880110000000000000000000000000324c02000012a8010000081200800000702a4000063101200000000000000019150800002a2004000000000000000140910000000000000000a81440000054062000000000000800000000080064a184000032500200002002090000000000000000502440000454c0200
  | 7, 33 => 0x58400008c00440000000000000000c801000000a00880000000000000006514200
  | 8, 0 => 0x908000000038400000002c200000000e100000000108000000400400000010a200000001510000000000008000030040000000042000000000000000000b08000000154400000001c200000000a100000000000080000000000000000c2000000006100000000000080000434400000019020000000d5100000000108000000404400000001c2000000104100000000000000000000000000000c200000010c100
  | 8, 1 => 0x608800000000000000001882000000000002000000a8800000003840000001802000000016100000000000080000454400000000c2000000095100000008a080000004004000000000002000000a1000000000001000000000080000202200000000000100000000000000003840000002002000000000001000000a8800000000000000000042000000041100000000a88000000018400000002c20000000c8100
  | 8, 2 => 0x908000000058400000002a200000008410000000050800000004840000000000000000006100000000000100000018400000001420000000c9100000000000080000000000000000420000001151000000060080000002144000000024200000000a10000000860800000040040000000000040000000001000008008000000210400000002c2000000015100000006a0800000000840000000000020000000001
  | 8, 3 => 0x5840000000242000000006100000000b08000000354400000022a200000000e1000000060080000000000000000180200000000000200000000010000040040000002122000000105100000000508000000000004000002a200000008010000000648800000000000800001aa20000000021000000009080000000544000000128200000000e10000000200800000000000000000000020000012100
  | 8, 4 => 0x100000410400000001420000000000000000000000800000000000000000002000000a10000000828800000000000800002022000000000002000000b080000000000040000004200000008110000000408800000001840000000000020000000002000008008000000048400000021820000000401000000000001000000484000000000000000001410000000800800000000000000000142000000000000
  | 8, 5 => 0x10000040440000000000020000095100000002088000000154400000000c200000010c100000000000100000000000000000c200000001210000000800800000000000800001aa2000000014100000002a8800000031440000000000020000000000000006488000000000000000002c2000000002100000000a8800000000000800001802000000108100000000000000000000004000001c20000000c0100
  | 8, 6 => 0x254400000021820000000061000000000001000000000080000000004000011410000000010800000040040000000000020000000002000006a08000000434400000002c2000000002100000000a880000003044000000000004000000a100000000708000000000008000002a2000000000001000000708000000320400000001c200000008510000000608800000040040000000000000000000002
  | 8, 7 => 0x708000000300400000001420000001051000000000000000000000040000218200000010010000000648800000002840000001a82000000006100000000000000000000008000018220000000000020000001080000000000080000000000000001510000000000000000000840000000000040000054100000000000080000038400000000000000000c410000000090800000043440000001802000000000002
  | 8, 8 => 0x100000028400000001c2000000109100000008288000000000008000020a2000000095100000000000000000000004000000c200000010d1000000084880000000484000000080200000000000000000600800000020040000002002000000012100000000000080000000000000002a20000000941000000009080000000484000000000004000000e10000000620800000005440000002102000000084100
  | 8, 9 => 0x800001504000000208200000000000000000000000000005440000000000040000040100000000308000000000008000020020000000d510000000000010000003840000001022000000000000000000908000000048400000002c200000000000000000208800000000000000000000040000000000000000a88000000058400000001c2000000000002000000a0800000000000800002102000000006100
  | 8, 10 => 0x3544000000200200000000a100000008a08000000008400000002c200000010010000000010800000000000000002102000000000002000000a8800000000000000001002000000012100000006288000000000004000019020000000c510000000600800000003840000001802000000085100000000b0800000000000400000000040000115100000008008000000154400000000000400000c0100
  | 8, 11 => 0x5440000001082000000000002000000308000000000008000000000200001151000000060080000004504000000192200000004110000000090800000000000400000000020000000001000000a8800000035040000000142000000000002000006408000000038400000010a20000000c41000000009080000000000040000180200000005510000000000010000000000000000142000000006100
  | 8, 12 => 0xa8800000005440000001082000000014100000000308000000028400000000000400000c9100000000508000000028400000000000000000000000000000000800004244000000000000000000000100000030800000000840000000142000000002100000000000100000200400000018820000000941000000060080000000584000000004200000001210000000000008000005840000000a82000000054100
  | 8, 13 => 0x8000030440000000822000000000001000000b08000000038400000000000200000000020000060080000000000000000212200000000610000000820800000002840000002022000000000001000004008000000000008000000c2000000000002000008608000000000008000000420000000551000000040880000004004000000128200000010d10000000000010000000000800000242000000000001
  | 8, 14 => 0x8008000000058400000012820000000000010000000000800003004000000208200000000a100000000000100000300400000012a200000001610000000010800000000000000000000020000002100000008a0800000020440000000000020000000000000000b0800000005440000000282000000000000000000000080000058400000002c2000000002100000000508000000054400000018a200000000e100
  | 8, 15 => 0x100000000008000010a200000000a100000008a88000000300400000020020000000061000000005080000000584000000000004000001210000000010800000000000800000a820000000121000000000001000000000080000180200000001510000000030800000000000000000000000000100100000000000080000400400000000000200000d4100000006088000000000008000018a2000000000000
  | 8, 16 => 0x10000000000800001802000000012100000008008000000000008000001420000000000020000007080000000000000000014200000004010000000010800000043440000002002000000054100000004a88000000000000000018820000000c510000000000008000000840000000242000000000001000000a880000000384000000024200000000e100000000000100000300400000020a2000000006100
  | 8, 17 => 0x15100000006008000000000008000000000200000d4100000008408000000104400000002c2000000000002
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 57 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 57 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_704 : ∀ i, 704 ≤ i → i < 717 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 704 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 717 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 (range_split z6_544 z6_560)) (range_split z6_576 (range_split z6_592 z6_608))) (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split z6_672 (range_split z6_688 z6_704))))))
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
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1929 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 1920 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1929 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)) (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)))))) (range_split (range_split (range_split (range_split (range_split z7_960 (range_split z7_976 z7_992)) (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056))) (range_split (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 z7_1120)) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 z7_1184)))) (range_split (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296))) (range_split (range_split (range_split z7_1312 z7_1328) (range_split z7_1344 z7_1360)) (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424))))) (range_split (range_split (range_split (range_split z7_1440 (range_split z7_1456 z7_1472)) (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 z7_1536))) (range_split (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 z7_1600)) (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 z7_1664)))) (range_split (range_split (range_split (range_split z7_1680 z7_1696) (range_split z7_1712 z7_1728)) (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 z7_1792))) (range_split (range_split (range_split z7_1808 z7_1824) (range_split z7_1840 z7_1856)) (range_split (range_split z7_1872 z7_1888) (range_split z7_1904 z7_1920)))))))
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
private theorem z8_864 : ∀ i, 864 ≤ i → i < 874 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 864 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 874 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416))))) (range_split (range_split (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 z8_528))) (range_split (range_split z8_544 (range_split z8_560 z8_576)) (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)))) (range_split (range_split (range_split z8_656 (range_split z8_672 z8_688)) (range_split (range_split z8_704 z8_720) (range_split z8_736 z8_752))) (range_split (range_split z8_768 (range_split z8_784 z8_800)) (range_split (range_split z8_816 z8_832) (range_split z8_848 z8_864))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 47 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 47 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282346712999823682675021740534398976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110967__k11_aux

theorem PEqualNP.Outside.V_meta_110967__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346712999823682675021740534398976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346712999823682675021740534398976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110967__k11_aux.upper, PEqualNP.Outside.V_meta_110967__k11_aux.lower⟩
