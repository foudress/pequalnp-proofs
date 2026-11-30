import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109977__k11_aux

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
def goal_120 : Nat := 0xffffffffff000000ff00000000000000ffffffffff000000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffc00000f0000000ffc00000f0000000ffc00000f0000000ffc00000f0000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffc0c00000c0c0000000000000ffffffffc0c00000c0c0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffff000000ff000000f0000000ffffffffff000000ff000000f0000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xff00a000ff00a000f0000000f0000000ff00a000ff00a000f0000000f0000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffc00000ffc00000f0000000f0000000ffc00000ffc00000f0000000f0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffc0a000ffc0a000f0000000f0000000ffc0a000ffc0a000f0000000f0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffff00a000ff000000f0000000ffffffffff00a000ff000000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffc00000ffc00000f0000000ffffffffffc00000ffc00000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffc0a000ffc00000f0000000ffffffffffc0a000ffc00000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 96), (72, 88), (72, 104), (80, 88), (80, 112)]
def r1sG : List Nat := [24, 24, 32, 40, 40, 48, 48, 64, 72, 72, 80, 80]
def r2sG : List Nat := [56, 88, 96, 56, 104, 56, 112, 96, 88, 104, 88, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79337044326496]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6f7a5f78
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x10100000101000001010000010100008000800080008000800080008000804040404000000000404040400000002000000020000000200000002000001010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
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

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(12, 28), (14, 30), (20, 28), (22, 30), (22, 54), (24, 28), (24, 56), (26, 30), (26, 58), (38, 54), (40, 56), (42, 58), (44, 60), (46, 62), (48, 56), (50, 54), (50, 58), (52, 54), (52, 60)]
def r1sG : List Nat := [12, 14, 20, 22, 22, 24, 24, 26, 26, 38, 40, 42, 44, 46, 48, 50, 50, 52, 52]
def r2sG : List Nat := [28, 30, 28, 30, 54, 28, 56, 30, 58, 54, 56, 58, 60, 62, 56, 54, 58, 54, 60]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [28682634016796, 55087623183416]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555500000000aaaa0000aaaa000154015401540154028282828282828284444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe00f83f80f78f190f9ab9a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff50fffff5f7bf595fbab9a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

namespace S_118
def pairsG : List (Nat × Nat) := [(22, 54), (22, 86), (32, 96), (34, 98), (36, 100), (38, 54), (38, 102), (48, 112), (50, 54), (50, 114), (52, 54), (52, 116), (64, 96), (66, 98), (68, 100), (70, 86), (70, 102), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116)]
def r1sG : List Nat := [22, 22, 32, 34, 36, 38, 38, 48, 50, 50, 52, 52, 64, 66, 68, 70, 70, 80, 82, 82, 84, 84]
def r2sG : List Nat := [54, 86, 96, 98, 100, 54, 102, 112, 54, 114, 54, 116, 96, 98, 100, 86, 102, 112, 86, 114, 86, 116]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [77129397450336]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbcecb3b8
  | 4, 0 => 0x8f8d6770
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x15400000154000001540000015400028002800280028002800280028002850000000500000005000000050000088008800880088008800880088008954015400000000015401540000000200000002000000020000000200000550055005500550000000000000000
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
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 24, 28)] (by decide +kernel) (by decide +kernel) low_120

def isoMv_93 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_93 : Lower dom_93 roots_93 goal_93 6 :=
  lower_iso isoMv_93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62

def isoMv_94 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_94 : Lower dom_94 roots_94 goal_94 6 :=
  lower_iso isoMv_94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62

namespace S_95
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (13, 77), (14, 30), (15, 31), (15, 79), (20, 28), (21, 29), (22, 30), (22, 86), (23, 31), (23, 87), (24, 28), (24, 88), (25, 29), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (69, 77), (70, 86), (71, 79), (71, 87), (72, 88), (73, 77), (73, 89), (74, 90), (75, 79), (75, 91), (76, 77), (76, 92), (78, 79), (78, 94), (80, 88), (81, 89), (82, 86), (82, 90), (83, 87), (83, 91), (84, 86), (84, 92), (85, 87), (85, 93)]
def r1sG : List Nat := [12, 13, 13, 14, 15, 15, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 69, 70, 71, 71, 72, 73, 73, 74, 75, 75, 76, 76, 78, 78, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85]
def r2sG : List Nat := [28, 29, 77, 30, 31, 79, 28, 29, 30, 86, 31, 87, 28, 88, 29, 89, 30, 90, 31, 91, 77, 86, 79, 87, 88, 77, 89, 90, 79, 91, 77, 92, 79, 94, 88, 89, 86, 90, 87, 91, 86, 92, 87, 93]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [27553478563868, 91375820741720, 91582784490840, 28683189836060, 82528255351885, 78164366531670, 78130141600845, 82579592911960, 91358708112470, 14659919762972, 29786996365340, 92686591085852]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 9
  | 5 => 38
  | 6 => 66
  | 7 => 19
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd15ceeaca3e6320d8334ceee658dd2363eacb99f2cf654e12c98b23109febf0f0447b357
  | 5, 0 => 0xf68e4b86c988cf29c8c562f1c487ebaebfcc49c8adf944e8a9985bef97a77e9f8d167a8b82e8c8347c32ae067a60ffd36b3ffc18594f1ec85541d24e5417bf174fedf46b4ea6701f402174883e178a6530994fe52bf4de3e281e40af24c2955e1cebe4071bd7fda6119594940db7c8170d3aa1340acf78d20a917ce10a5251ef09330b1d07e03740034c2d1001c9fae101c914b1015c59c6
  | 6, 0 => 0xc819a5d8baaba8f4b9bf8a758e6a348985baf2e183ab731981e072d37a88689d77e853b5770742aa755dd770755d2e147345504872f21ec06f4ac0156eca75c560ff67905ed87361556cbada5479077d50338ef64fe819444ede626f4e5a15a944274e6f437bdd8a40670f133ff00e5c3fc7b3753e11ed763d43f705387342f035e7c7fd350479c9337f83453178bb00314287673113e9d4307215ee2f5bec6925082fe9241be5fc232e4dfb2143b81620ec9bd02045feb61dd6fe441d317e921c5cb4241aff400d19d97745196cd320175ab447122a02340cf1e20a0aee0a780acf78d20a5251ef092fefa807f1a7f906e3527b0409fbe7017914a90007b398
  | 6, 1 => 0xebf5d373d0550bda
  | 7, 0 => 0xf0660ed2de7714cddd0337f1dc0183aa981c673a937eb9948d056f3f755dd770635a9ce359870de039b48ded2e5a3822263adc0220ec9bd02045feb61a9ed4b00ab1a88408bdcc8708374284
  | 8, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00f0f0000000000000f0f00000cccccccc00000000ccccccccffffa0a00000000000000000ff00000000000000ff000000f0f0f0f000000000f0f0f0f0aaaaaaaa00000000aaaaaaaaffccff000000000000000000
  | 0, 1 => 0xffffaaaa0000000000000000ffc0000000000000ffc00000f000f00000000000f000f000f0c0a08000000000f0c0a080ffff000000000000ffff0000ff00aa0000000000ff00aa00f0c0e0c000000000f0c0e0c0ffffffff0000000000000000
  | 0, 2 => 0xff00aa0000000000ff0000000000ffff000000000000ffffffccffcc00000000ffccffcc0000000000000000fffffffff0f0a0a000000000f0f0a0a0eeccaa0000000000eeccaa00f0c0f0c000000000f0c0f0c0ffcc000000000000ffcc0000
  | 0, 3 => 0x33ffff000000000033fffff0c0f00000000000f0c0f000a0a0a0a000000000a0a0a0a0ffffaa0000000000ffffaa00aa00aa0000000000aa00aa00fff0000000000000fff00000ffccffcc0000000000000000c0c0c0c000000000c0c0c0c0
  | 0, 4 => 0xfff0fff00000000000000000ffccffcc00000000ff00ff00cccc888800000000cccc88883333333300000000333333330f0f5f5f000000000f0f5f5fffff00000000000000000000ff00ff000000000000000000f0f0f00000000000f0f0f000
  | 0, 5 => 0xcccccccc0000000000000000ffff000000000000ff000000ffccaa8800000000ffccaa88ffcceecc00000000ffcceecccccc000000000000cccc0000cccc88880000000000000000ffff000000000000f0f00000f0f0f0f00000000000000000
  | 0, 6 => 0xffffaaaa00000000ffffaaaaffffffff00000000ff00ff0000ff00ff0000000000ff00ffffccff0000000000ffccff00cfcfcfcf00000000cfcfcfcf0f0f0f0f000000000f0f0f0ffafaaaaa00000000fafaaaaa333333330000000000000000
  | 0, 7 => 0xaaaaaaaa0000000000000000f0f0f0f000000000f000f000ffffff000000000000000000ffffffff00000000f0f0f0f0cccccccc00000000ffffffff555555550000000055555555333300000000000033330000003300330000000000330033
  | 0, 8 => 0xffffffff00000000ccccccccfffff0f000000000fffff0f0eeeeeeee00000000eeeeeeeeccccffff00000000ccccffffffaaaaaa00000000ffaaaaaaffffff0000000000ffffff000000aaaa000000000000aaaaaaffaaff00000000aaffaaff
  | 0, 9 => 0xffffcccc00000000ffffcccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x608908420281084161c88f4201c10f41c340884161c6084162848840e18284406080804
  | 5, 0, 0 => 0x2c3823a65400b1408c085005058a0415401c06082885001c1052c3d40100e08d885002c382366540100e08088500686850221400b0e080995002c3933021400b2e082885001c8812c21400b0e082845002ca87043d4014161c9855
  | 5, 0, 1 => 0x2c5024a21400b14092085002c3821ea9400752140a85002c685029d400b4c080a15002c3824a3d400b0e0920f5002c385462141820a05121600281052c21400340140885002ca8a0421400b0e089085001c1013e21400b0e780885
  | 5, 0, 2 => 0x2d6870421400b140828f5002d60a0421400304acd8850e1828144a1800b0e4c28f5
  | 6, 0, 0 => 0x2c3823a90430016d03820221800b0ecc0b210c0058762082886002c3820221830706082811089c0070404b085ec2c3861a140887000080704044280002c3820265400704ac09610c0058714082886002c38202857b0b0e0829d1085c00b0e08da410c003ae04140886
  | 6, 0, 1 => 0xec58704044300161c11b10bd8014161c11802c005820ae9a886002c382566c4300161c1017221800b0e082811ec2c38256044287002c11802d443000e094850221800b0e14db210c005870405c08600dc58704144300161c2816421800b6c0828142c00a0b04140b56
  | 6, 0, 2 => 0xe0830502211380161c1085efd8037161c12510c0038304ac088600082816a584300161c11d10bd8014165438202c005877c140886002c3820a05eb006e2c3824821800b2a080b510c00a0b0e082ba6002c3820220cb00161c29d6421800b0ef028150c005a60e080886
  | 6, 0, 3 => 0x505870a059300161c13a482180070414d9610c2c38d0a044287002e18704144300840c105022180150e0809610c00a900e080886001c1052d0443006e2c38210bd800b04140b510c01b8b0e0828f600dc58704ac43000e082ba2c21800b041603510c0058a04140886
  | 6, 0, 4 => 0x37165438210c0058705100886
  | 7, 0, 0 => 0x2c3820a044300161c1057421a40b0e0828110e2c3820a059087002c10502d4430b0e0a3850221c587041828110f1858704140887002c3825604430b0e0a2850221c037161c10510c005870a0590866e2c3820a04438b0e0c1050221c00b0e082887ec2c3820a05a887
  | 7, 0, 1 => 0x42161c1050221c587780828110e2c3820a044287
  | 8, 0, 0 => 0x58704140886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0ff03ff0000000fc00f338ef0f38ffc00d00000000000ff000f03c0f00fffcc836dcccb60f3ff000000
  | 0, 1 => 0xffc36d00000000000fff00003c000003f00000c00f36ffc000fffc0000360ff03600300e00f3effffff00000
  | 0, 2 => 0x360ff000003fff0003f0f3ffefff3f000000ffffff0000d00ff60f0360fcf36003c0e00f3f0f0000fff00
  | 0, 3 => 0xf0ffff000ff003c0000f3fc0000d00cb6ffc360ffff6000360cc036f00000fffc00f3ffe0000000300e00f38
  | 0, 4 => 0xf03fff000000f3ffeff03f0f030cf0f30f0cc710f0c70ffff2ff009ffc00000000003ff000000f03c0000fff
  | 0, 5 => 0xf338e00000ffc000ff0000f036cfff360f33eefff3e0f0000f0f000f030c00000ffc00000fc0f03c0f00000
  | 0, 6 => 0xffc36dffff6ffffffff03fffc00f00fc00f3ff0fff3f0ff3fefff380fc3f0ff000fc836dccff6f0cc7100000
  | 0, 7 => 0xcc836d00000f03c0f0003ffffff000000ffffff00fff0f338efffff337c9233349f0c0000f0c0f0c001000c0
  | 0, 8 => 0xfffffff0f38fffc0ffffffcfb3effcfbe0f3ffff0f3fcc836dffcb6fffff0fffff00036d00036ffc36fccff6
  | 0, 9 => 0xfff38effff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaafff5ff5fff5280a55fdb5f338ef0f38ffffffaaa24aaead0ff5dbf53d2f55fffcc976dcccb6ffffffaaa24
  | 0, 1 => 0xffffffaaa24ffeadafffdba03d25555fff53d2f55fffffeadafffdbaafff5ff5fff53d2f55fffffffffaaa24
  | 0, 2 => 0xaafff5ff5ff00152500024fffffffffff000000555dbf53d2f55fffdfb7effcfbef53d2f55fffffeadafffdb
  | 0, 3 => 0x152500024f53d2f55fffc4152d44cb6fffffffffff889765cc4b6ffeadafffdbffffffaaa2455310e50f38
  | 0, 4 => 0xffffffaaa24fffffffffff5f338ef0f38a0cc710f0c70ac2d0aa000ffeadaaaa00aafff5aa024f53d2f55fff
  | 0, 5 => 0x5f338ea0a20ffeadafffdbffffffffffffffffffffff5f228af0f185f338ea0a20ffeadafffdbf53d2f00a24
  | 0, 6 => 0xffffffffffffffffffffff55000a00a00fffffffffff5ff3defaf380ac2d0aa000fdbf6fddfffa0cc710a004
  | 0, 7 => 0xcc976d88824f53d2f55fffffffffaaa24fffffffffff5f338ef5ffb33689233349a0c8500f0c300000000000
  | 0, 8 => 0xfffffffaf3cfffffffffffdfb7effcfbe5f37aff0f3ceefffdffdfffffffffffff00152500024dd976fcceb6
  | 0, 9 => 0xfffbdeffffb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 73 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 73 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 73 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 73 then wireAt i else 0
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
  | 6 => 21
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdc0183aab5bdb607981c673a90709fcb83ffe2376db588ec5fd5ebf555b9ec48525fead3506ae5bf482f42f8318011822e5a382217de92e513f27ec211cf43e61081a2b40e9cbaf50b902f880974d91a08bdcc87
  | 7, 0 => 0xd309f04a91cea01a681b1772315bc64502700567
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xb2b94
  | 7, 0 => 0x10
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 1 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 38 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 38 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 66 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 66 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 9 := S_95.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (13, 77), (20, 28), (21, 29), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (32, 96), (33, 97), (36, 100), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (64, 96), (65, 97), (68, 100), (69, 77), (69, 101), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (76, 77), (76, 92), (76, 108), (80, 88), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117)]
def r1sG : List Nat := [12, 13, 13, 20, 21, 24, 24, 24, 25, 25, 25, 32, 33, 36, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 52, 52, 53, 53, 64, 65, 68, 69, 69, 72, 72, 73, 73, 73, 76, 76, 76, 80, 80, 81, 81, 84, 84, 85, 85]
def r2sG : List Nat := [28, 29, 77, 28, 29, 28, 56, 88, 29, 57, 89, 96, 97, 100, 101, 56, 104, 57, 105, 60, 108, 61, 109, 56, 112, 57, 113, 60, 116, 61, 117, 96, 97, 100, 77, 101, 88, 104, 77, 89, 105, 77, 92, 108, 88, 112, 89, 113, 92, 116, 93, 117]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [80372479844440, 27716851884088, 83671487698972, 83752287549792, 80458047560781, 93652652941389, 27682341150776, 80372483038296, 93652187101280, 27853753966680, 26578488216860, 93652187166816]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 3
  | 5 => 46
  | 6 => 124
  | 7 => 35
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdf0e0beabc3cee85325d666e
  | 5, 0 => 0xfc30b6afefbe809bef831191e909c9b4e3c2ca22e05089b1d8befccfd2d67269cdcccd30c9f3123ec6d1b82ec2831b7fbf9902f4bd7f6c4cbc125da7b638d9b6afb750aba496a5b8a2e476649fd9752f9b851cd0998c3a8e97dff3328daf92f3807e88977ef79d4d7dd7081876124bb17559d01974f11e636ea811cc6e17243b6cf79c6662bf36f6552a98c24a71794d3d90965238021f2432eea1ae20ac850b20457bad189df2e015ec796f129e54f411670c5c09abec4c
  | 6, 0 => 0x79b19fd678a78b397451403e731587a7731430b772b00a0c721698877151dd386f868d206ea831c66e8678806b6a8dd46817faf6668cf6836478d9876422a2ec62bf36f66248cd755cc76fa45b719aa55b39f38a5ae2ed6055c45e0c4f975d44470e2b124596fb2644bcb20b445cfd9b4406d36a43459c033fe498da3e8d54623cc3300e3c4285ed3b42634e3ab3b6093a24a2f539449ceb34ca3c1f34311f7530e16dc22e574ab92bfbe48727d1060b2501f3f023d79c13230fc9072253daa82187f9741fd7840e1a3d0cf519e070a7172ef736171a6844159f1e9e12ba7a710fee54940fa4fddf0ea60ebf0e3ddf2e0a89ffb009a8cf5e040579be03c590ed
  | 6, 1 => 0xff52d293fd5160f5fa0dd59ef341b56cf23c4207ef75c688ebb7bc15eab8ccf5e9b1ff7ee1fafc93e04a872ddd22299eda017a96d7ca5fdad61221bdd3aa1b22ce86975fcc8fa5d9cb8884becb359005c600064cc57e3c9cc568cf9fc54e5d6bc067124bbdc46414bd54db6ebcc574f4bc8bd3f4b77b577db5cae217b4cbf2f7b4767facb3e497bcb355ea77b1d9f837b0f9ce72ab927ca7aaf3836caa2f3cf5a5d9237fa426f42ba418ba4d9d952cbd9c79d0819aceb855974c2026969d4bd6959baac09245cfde91a37d2890b8b1df8da78dc28c700fe18b63455085f13fbb856292767f1985df7df7bdbe7a9f80fe
  | 7, 0 => 0xfe062aa8f36265a2f2c48082f0619e8fd61221bdcfc91526ce189fc0cdd223a0cccb0285c3e03a50bcf88b7eb31c75feab927ca7aa938d87a916c3b2a3933c6a90b8d5e98b63455082fe92577f48a6dc73bf584e7330ab097225d74b66f7d17c62c57de85c5491135588ceb150560ced4962669d459f7b62328aca9e27f2bb88159f1e9e13fcf838040579be
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc88008800cccccccc880088033333333300030003333333330003000cccccccc88888888cccccccc8888888b3000000330000003300000033000000ccccccccc0008000ccccccccc00080033330000333300003333000033330000cc008800cc008800cc008800cc0088033333333333333330000000000000000
  | 0, 1 => 0x8888888888888888888888888888888a20022002200220022002200220022000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0303030303030303030303030303030888888888800880088888888880088033333333000000003333333300000000c0c08080c0c08080c0c08080c0c080833333333303030303333333330303030
  | 0, 2 => 0xcccccccccccccccf3332222303020203333222230302020cccccccccc00cc0000000000000000033333333303020203333333330302020cc00cc00cc00cc00cc00cc00cc00cc033332222333322223333222233332222c000c000c000c000c000c000c000c0033003300300030003300330030003000
  | 0, 3 => 0xcc008800cc008800cc000000cc0000000331133003311330033113300331133cc888888cc888888cc888888cc88888a02020202020202030303030303030300000cccc0000cccc0000cccc0000cccf030300030303000303030003030300000000000cccccccc00000000cccccccc0330033003300330033003300330033
  | 0, 4 => 0xcc00cc00cc008800cc00cc00cc008803300200033002000330020003300200000cccccc00cccccc00cccccc00ccccce2222200222222002222220022222200c0808080c0808080c0808080c08080833003300220022003300330022002200cccc8800cccc8800cccc8800cccc88030303030300030003030303030003000
  | 0, 5 => 0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cf3333333330033003333333333003300808080808080808080808080808080822222222222222223333333333333333cccc8888cccc8888cccc0000cccc00033330033333300333333003333330033cccccccccccc888800000000000000030002000300020003000200030002000
  | 0, 6 => 0xcc00cc00cc00cc00cc000000cc0000033333333202020203333333320202020000000000c0c0c0c000000000c0c0c0e2332233223322332233223322332233888888888888888800000000000000033333333333333333300330033003300cc00cc00cc00cc0000000000000000011111111111111111111111111111111
  | 0, 7 => 0xcccc8888cccc8888888888888888888b3003000330030003300300033003000cccccccccccc8888cccccccccccc888b3332020333320203333202033332020ccccc0c0ccccc0c0c0c0c0c0c0c0c0c03000300030003000300030003000300ccccccccccccccccc0c0c0c0c0c0c0c11001100110011001100110011001100
  | 0, 8 => 0x444444444444444400000000000000033300000333000003330000033300000ccccccccc0c0c0c000000000000000000000000111111110000000011111111000044440000444400004444000044473333333222222220000000000000000cccc0000cc000000cccc0000cc0000033333333222222223333333300000000
  | 0, 9 => 0x888800008888000088880000888b3333333333333333333000033330000cccc0000cccc000000000000000000033220000332200003322000033220000cccccc00cccccc00cccccc00cccccc033330000333300003300000033000000cccc8888cccc888800000000000000022222222202020202222222220202020
  | 0, 10 => 0x33223322332233223322332233223322ccccc0c0ccccc0c0ccccc0c0ccccc0c33333333333300003333333333330000cccccccccccccccc888888888888888b3303330333033303330333033303330cccccccccccccccccccccccc000000000003300000033000000330000003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x101c20040c14200406080804
  | 5, 0, 0 => 0x140809100a2821a1e0141011864028a04046005140849800a5c50202314516044c028714106005141060f2aa50502260145120844028a20107805102820e00a281011a014504182c028a04044805
  | 5, 0, 1 => 0x83071900a5c504223d45220830028a42106005140420c00a2898936014504403c0297141060e5044c49900a2811f180145021878028a3a1088050a2821100a5c50226714b8a044c4a8a0230d805
  | 5, 0, 2 => 0x50226314a8a0405400514447a500a28127180145024c3002880e089805084479900a2860e4a0145130824028614107805102810100a2820c48014513088c02860a089805
  | 6, 0, 0 => 0x2890226440300240898c32018017140898c60c0050226407806002050226380300140978f3001800a240898c00c0170a083078060028984223c03002e20502263d800814089ad00c00984183cc80600b05022630030014ac1131801800a261060f00c0052a183cc006
  | 6, 0, 1 => 0x898c6064030014a898c1e01800a043c69800c0028a0430c00600205131e6c03000e281131801800a04dc60f00c005022630795600d850226300300140898f6a01800a0431a1800c005122630d806002898c1e940300140861800cd8005140898d00c0050264307b16
  | 6, 0, 2 => 0x5020230028014f01131801800a044dd8f00c00b8a044c78d60028104223c03002e145022631800a244c20c00c0050226bc780600281131ee8030014089b95a01800a263181b00c00504183c0316005c50226319b00140898c7001800a040460f00c0050208307006
  | 6, 0, 3 => 0x20512044c0300140898c8601800a047498c00c00b8a04307986002811318021300144c20c6001800a043169800c0054126307806010050226300300140898c7e01800a2630d8066c005027c3078060020513083c0300044c61900cd800a044c63400c01e8a044c6006
  | 6, 0, 4 => 0x2898418019b002e281131839800a044479800c0040a044d8006000860f306403002e2811318b5800a240808c00c20502263c0457000050226240280140898c8801800a043079800c005131e34d8060014513186c03000a2811322018002263c69900c005021838c006
  | 6, 0, 5 => 0x28902262403002e28113223d8017044c60f32c0011318b4c8060028e9308300300144c20f1a018005144c20c00c0000a083070050028113443003002e28113183d800814089c800c005022630047600290822630030014089811801800a8c4c60f00c0050c1e60d806
  | 6, 0, 6 => 0x89911e640300153898c1f35800a263079b00c0054c263078060000504223c0280152c20c1e01800a083079800c0030a044c780600289ca183c030014481131a01800a044c60092c005131838d806002050226019b002e2898c1e6d8002263071900c0051318b4d806
  | 6, 0, 7 => 0x2898c1f4003002e289022631800a043181800c005130830700600b0b8a044c6300102810f30018017144c20c1ec0051308316806002898c373c0300144c88f36018013183cd9900c005120430c006
  | 7, 0, 0 => 0x140898ca63c0380140898f1a018005140898c00c2050226307807140a913183c038a044c60f3601c00a044c60066d44502263078070a28113183c038a044c60f0135c502263078062e00502263180060020502263c030014481131801970a044c60f00e0051308307806
  | 7, 0, 1 => 0x1538113183c0380144c60f3601800a044c88f00c00113183cc806152c113183c038a044c60f3001c00a044c60f00c5c502263078070028113183803002e28113183d800a044c62d00c28113723078071554113183c038a044c20c1e01c00a043079800d5050226307807
  | 7, 0, 2 => 0xa055898c1e01c502644c60f00e2890226307807
  | 8, 0, 0 => 0x50226307806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 53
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
  | 0, 0 => 0x1c07fffff0600e007ffff807cc1cd7fffff1600000000007e0000007ffff806ff0007f8007f8001c0006607e6fffff80000000
  | 0, 1 => 0xcc1cd66665716001c0006607060f1f187879fe0f0e0e7878601f001c066665706000007ffff800f000c7860401ef0e0e7ffff81f
  | 0, 2 => 0x7ffffffff000c7fe6501e00ff000000000f000c7ffff81e00ff0007f87e7ff1cd7fe657fe00e000078000700e00007f8007
  | 0, 3 => 0x1c0000007e0ffe3fff99f819cc1cd666657f6c000c7878601f00fff807ff807f0e007878001ffffff800007ffff00fff807818
  | 0, 4 => 0x1c0007f87e600000006007e6ffffffffff81fcc1c066660716c000c60604016001c0007f8706ff1c07fe607fe00e0078786007
  | 0, 5 => 0xffe0ffff8781f00ff07fffffe7c000c60604016cc1cd7fffffffff1cd7f8007f8ff00fff807ff8ff1cd000000000000000600006
  | 0, 6 => 0xff0000007e0c000c7ffff8160f1f1800007e0ff1cfffe67f1ecc1cd00000000fffff807f87e700ff00000000033e329999a8e9
  | 0, 7 => 0xff1cd6666571600e00007807e7ff1cd7ffffffeff00c7fe047feffe0e7878601f001f0000787e0ffffff878601f00e30001980e1
  | 0, 8 => 0x33e3280000000f0000780007f8f0e0e0000000033e32800000e900e328019a801cc1cd00000000000007f8007e0cc1cd7ffff800
  | 0, 9 => 0x1cd00665006fffffff8007f8ff00000000000cc000660007f0ffff07fff87ffff000000007e0ff1cd00000000c000c66665016
  | 0, 10 => 0xccffd667fd7f7ffe0e7ff867ffff0007ffffff8fffffe6665716f0ffe787fe7ffffffffffff80000ff0007f8007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xeebefffffff56faf6ffffffb7feebefffffff56554902aaa87fbfaf6ffffffb7fff4907faa87fb557d42aee87fffffffd5557c84
  | 0, 1 => 0xcc3cd66665716443c4226607160f1b187879ec0f0e4e7878613fcc3cd66665716aa92bfffffa40f064c7868413ffaf6ffffffb7f
  | 0, 2 => 0x2aaa837bfa74d7feed37ffffffd5557c84faf6ffffffb7f55ff42aff87ffff7dd7feed7ff50e442878013f50f642aff837f
  | 0, 3 => 0x557d42aee87ffaa82bd5117800dd7dd6eeed7ffc024c6868413f00b6f80557804f0e447878013f556d4000005bfaa00bd5007800
  | 0, 4 => 0x55ff42aff87ff556d42aea87ffaab6fd5557804cc3c466660716d064c6868413f44be42aff8756ff7d47fee87fff0e4e7878613f
  | 0, 5 => 0xfae4ffd78793ffffffffffffffc024c60604116cc3cd6eeed77fff7dd7feed7ffff49bffaafffbfffffd5557c84506442868013f
  | 0, 6 => 0x55ff42aff87ffeab6ffffffb560509000000480ee3cff7667f16cc3cd44445404fffffffffffff55ff40055048433c329999a8e9
  | 0, 7 => 0xff7dd7766579655ed42afa87fffffffffffffffff6dc7feac7ffffede7d7865bf051b0028786c0ffffffd7d7dbf11c30089980e9
  | 0, 8 => 0x33c3291112880f54907aaa87fbfaf6fd555780411410000000a90082280112800eebefd5557c04ff4907faa87fbeebeffffffe44
  | 0, 9 => 0x34d00445004fffffffffffffff49055000480dd4906eaa87fbffff47fff87ffff4907faa87fbff7dd55445484c834d66665316
  | 0, 10 => 0xddffd6effd7ffffede7ffae7ffffdbbfffffffbffffff7777f96f5ffe7affe7ffffffffffffec400b6400550004
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 87 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 87 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 87 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 87 then wireAt i else 0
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
  | 3 => 1
  | 4 => 3
  | 5 => 25
  | 6 => 71
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xb5168a1d
  | 4, 0 => 0x7a290bfe748eb2657277a44a
  | 5, 0 => 0xfc367617f314b5b8f2631219e67a3743e3c7c834de68cd3ece86975fbdc2d30db539ea96b1d9f8378e60095a8da78dc2817e999b7f73c3867b6b89c573ba22116e99d7ee66faee2261b91635547c790a51e1593f4ea829333d3127ad3193ac520fd93f42
  | 6, 0 => 0xd7432c41d5ff1043cfc91526ce189fc0c812d1f5c3e03a50c3c59946bff9652cbf0550d4be60291ab67c685db598b56bb31c75feae2f43c7abdaa921aa938d87a07f801a9ff5a5989cc79a9796a7afdc954d414492e15c968eff5a1b81c111387e417bfd7d6910797d33b5df76eb40fe746d3b2273bf584e7330ab096fd08d8f6f59a2026accefa6683d6be9663b838f62fb93fc5c5491135a72ab8553a46f215323d7064feaa6fa488d192b46e102343e73a5743c5dacc6345f24ad328aca9e322b20f83178ef1d2c07dfb329605de027f2bb882516073023fd6e6c2034d4b718b9b32212a98a23111bbd090fd7db610c33af110b3484ef0656eec804958a0f
  | 6, 1 => 0xf56a379cf3a58fe0f11d51c2e7bcb50ae269e89cd7daa985d7801811
  | 7, 0 => 0xf0d71c25d19c27b9bdf274119b78a8689041d7e28bf79fb68b1f343287b8ef6b68cbee9b5d899d493979f2f73012a4f72b929a811a9e14f319fc30e90fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x40100
  | 4, 0 => 0x401004010040100
  | 5, 0 => 0x40100000004010084101841010000040100401004010084101000000000084101000000000000000401004010040100000004010084101401000000084101
  | 6, 0 => 0x200000000010000000001000000000100000000010000000002000000000100002000000000200002000020000000001000014010000001000010000200000000010000100002
  | 6, 1 => 0x200001000000000200000000010000100001000000000000000000010000100000000010000100001000000000000001000010000284101000020000100002000000000000001000000000200002
  | 6, 2 => 0x100001000000000000001
  | 7, 0 => 0x2000010000000000000010000100002000010000200002000010000200000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 46 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 46 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 124 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 124 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 35 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 35 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(12, 28), (14, 30), (20, 28), (22, 30), (22, 54), (22, 86), (24, 28), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (32, 96), (34, 98), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (52, 54), (52, 60), (52, 116), (64, 96), (66, 98), (68, 100), (70, 86), (70, 102), (72, 88), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [12, 14, 20, 22, 22, 22, 24, 24, 24, 26, 26, 26, 32, 34, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 50, 52, 52, 52, 64, 66, 68, 70, 70, 72, 72, 74, 74, 76, 76, 78, 78, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [28, 30, 28, 30, 54, 86, 28, 56, 88, 30, 58, 90, 96, 98, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 112, 54, 58, 114, 54, 60, 116, 96, 98, 100, 86, 102, 88, 104, 90, 106, 92, 108, 94, 110, 88, 112, 86, 90, 114, 86, 92, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [55087623183416, 28923085217880, 83752237020768, 28682634016796, 57287116208156, 92472027273244, 28923083382872]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 11
  | 6 => 54
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9f5f2e229748ccac741175aa5f28dc4c5441e0b646b6c43842a96e17230076e60a3ef7620545a8f5022c8dd0
  | 6, 0 => 0xf8bc6304f8b87f5ff20c0009f0a615cdef1d8f74eed5a2e6d53f521ed13923f7ccbbaca8bf1ea4f5b9965a73b82a80b4affe837badb1ba19ac45e05aabe7c392a91deb29a7c69533a757f69ba419e321a29f36c09f458d099151a8c790e8d0e18bba1d157ebd19ab7803080a72d879516554d610653b719e4f3ab7d23ffaa2fb3ff120033fbeb21a3391c0273225e66831349e7b2f2285752e62305c2cc3c1982c8154962b0886a529f9e92f2863fb7d233de51b1e7f40b41d8a736a17564313149880960eb9392b0b71c0cb0b71a2b90794ed70062913b1
  | 7, 0 => 0xfb022fceef1d8f74d37497c9d208be0ac9dcc0d19ea5623e989b57018ed503768afe4f4e74fd95827435522363fab46e635d6ed14900c2cb45cf79b5407e18383b20f4e134e3af2331348069183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa00000001410141014101410141014101410141000002aaa80002aaa80002aaa80002aaad5440000554400005544000055440000aa00aa00aa00aa00aa00aa00aa00aa014141414141414141414141414141414000000002aaaaaaa800000002aaaaaaad5555555555555550000000000000000
  | 0, 1 => 0x8888000088880000888800008888000000000000000000015555555555555556aaa80002aaa80002aaa80002aaa8000050505050505050505050505050505050022aaaa0022aaaa0022aaaa0022aaab54000001540000015400000154000002828000028280000282800002828000044444444444444444444444444444444
  | 0, 2 => 0xaa00aa00aa00aa00aa00aa00aa00ab54015555540155555401555554015556aa22aa22aa22aa22aa22aa22aa22aa2505055555050555550505555505055552222222222222222222222222222222301010101010101010101010101010102820000028200000282000002820000055400000554000005540000055400000
  | 0, 3 => 0xa0a00000a0a00000a0a00000a0a000044440000444400004444000044440002aa02aa02aa02aa02aa02aa02aa02aa05544550055445500554455005544550000220022002200220022002200220023554000015540000155400001554000022222aaaa2222aaaa2222aaaa2222aaad5555555505050505555555550505050
  | 0, 4 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa155555555555555555554000155540002aaaaa802aaaaa802aaaaa802aaaaa8055555050555550505555505055555050aaaaaaaa88888888aaaaaaaa8888888955555555555555554141414141414142aaaaaaaaaaaaaaaaaaaaaaa8000000000550000005500000055000000550000
  | 0, 5 => 0x2aaaaaaaaa802a802aaaaaaaaa802a8055554444555544445555444455554444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x710344051d00c2014e1ca08f5387343194710330051c308b014710318051c40c9014a24804051c318501440c20405
  | 6, 0, 0 => 0x73550c6018034320c04060071030880180007343180500734a20c01801da0c2200600e1c308815801cd0c264060181cd0d201801cd08f5c0600735608801801cd54324060070d420501801c308f140600e1cd0c24d803873430926
  | 6, 0, 1 => 0x734a08f01801cd0c2780600735d0c201801cd2485c0600735c0c201801c3248140600e1cd0c23d801d50c2140600728220501801cd54330060001ca08f01401cd0c26c0600734a09301801cd282480600734350801803873422176
  | 6, 0, 2 => 0x70885c501801cd088800600e1cd0c921803873550c260073424d701801cd0925c0600734831701801c309314060070c2485018038d0c2201600e1cd28221801cd0c87c060001ca24801401c320c14060075440c201800071030805
  | 6, 0, 3 => 0x70c264501801cd289200684734309201c01cd10308060070c220501801d60881406
  | 7, 0, 0 => 0x73432480187a0d0c220070073550c201801cd28220061cd9c308801c798d0c220071e534308801c038734308861e434308801c734308814078c734308801e11cd0c2200700734308f01873550c220071cd0e208801c01cd0c22006
  | 7, 0, 1 => 0x734221701801c3088140600734309301801cd0c2480600734320c01a91cd0c22007
  | 8, 0, 0 => 0x1cd0c22006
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
  | 0, 0 => 0x7ffffc00003c3001e1803b00fff807ffc00c7000038000ff800ff0007f83f0f83c39c1e1c03ffffff800003fffffffe00000000
  | 0, 1 => 0x1c0000e00038e000001ffffffffff0007f8003ff07c3c63e1e3fc0e3ffff1fffc01c0000000000fc0e00007000000f0733343999ae3a
  | 0, 2 => 0xff00fff807c0f003ffe01ffffc31cffd0e7febfef83fffc1fff03fe3332f19994714030300181803a000000000000e00000000000ff8
  | 0, 3 => 0x1f0000f8003f038c001c60001c400ffc007fe3fec73fc039fe0ffbe3002f1801401380001c0000ffc1cfff8e7fff8ef83c39fffff03f
  | 0, 4 => 0xe0ffe707ff3fffffffffe000ffcffff07fff83fffffc39ffe1cfff1cccd7fffff8ebfffffc1e1c03fffffffffffc003fc001fe00003c
  | 0, 5 => 0xff07ffffff0fff335ff99affe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x92aabfffffd24193c30c9e1827f00aab80555c001f5550faaa8fff49ff024ff83f3f93c39c9e1c27f6d554000002dbffffff25557920
  | 0, 1 => 0x3c4441e22238e800000daaa86dfff5547faaa3ffc6c3c6361e3d8082aabc1555c0012554092aa0fcfe45047228209fcf33347999ae3a
  | 0, 2 => 0xb600fdb007c0c127fee93ff7fcf7dffd3effebfff93ebfc9f5f27fc3332e19994714930304981823a645043228209fdb5550daaa8fff
  | 0, 3 => 0x1b0500d82836030c441862201c56dffc36ffe3ffdf7fd0fbfe8fff82002c10014003b5551daaa8fff3ceef9e777f8ebdbebffffff6ff
  | 0, 4 => 0xedffe76fff3ffffffffffffffffffff47fffa3fffffd79ffebcfffbeeefffffffaebfffffedf5fb7ffffffffffff6c2d80116c008030
  | 0, 5 => 0xdbffbfffffff7fff775ffbbafff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 42 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 42 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 42 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 42 then wireAt i else 0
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
  | 4 => 2
  | 5 => 25
  | 6 => 59
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x967ae64a424ae746
  | 5, 0 => 0xff62b567f520bc9ef4ed73b0dbe03eb9d3661617c3ac09e0b8fd33bb9f458d098b25af0387be46b086bfa7a485674fb37b838dba69b40fc965ec214064804781582554dc5709ceb451965d2336bc37af2b0886a51d98f4c01d75d8c5112a494f0a5dbef5
  | 6, 0 => 0xfba11f5bfb022fcef0d81135eb1b77ace6641d04e630d416dd1fa5e3d935c62ed3864eabd37497c9d208be0acd2ce790cd239f1fc9dcc0d1b8444e32b4ef6a46b07a5041aee8a837a83d884ca61d5513a44baa91989b57018afe4f4e8870eb76870511b786a2d2a28329b9df78a8109f7829dace74fd958274da41bc721a0e6b71ceef96712011f866e4770a60d035ed60b214fe59c88df7572f81a655c3a7e7556cd20e4f1910f24968b54249292ca14900c2cb47d0e34d45a37942427ffe9d3238b51c313480692c0bc92f29bc494724ddc68920b6c2f51f376cbd1c041e2e17bcb80914e06d240114de3f
  | 7, 0 => 0xffa47019ce630649c4b9451abe7047f6afb03a38a6db651591edaff87d9312506b3ea21160b05f565f44859744996c482ebb9d352cdfff6127880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2884010025040200
  | 5, 0 => 0x80100001082040010040400200808008410000080202002104000040080000041000000000200200400004008000084100001082040010040400200808008410200000002002004000020080000401000000000200210400000208000040101
  | 6, 0 => 0x40000000400000000000000200000000002004000000000000000010000000200000000000000100000001000000020000000800000008000000200000000000000100000000000000010000000400000004000000100000002000000040000000c0000002000000000000000400000000000000100000003
  | 6, 1 => 0x4000000000000000000000000000000800000008004010100108200000000080000001000000020010820400000004000000080000001000000020000000000200800000000200000004000000040000000800000000000000200000004000000000000003
  | 7, 0 => 0x200000004000000200000002000000060000000000000018000000400000000000000080000001000000010000000400000000000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 54 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 54 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (13, 77), (14, 30), (15, 31), (15, 79), (20, 28), (21, 29), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 96), (65, 97), (66, 98), (67, 99), (68, 100), (69, 77), (69, 101), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 77), (76, 92), (76, 108), (78, 79), (78, 94), (78, 110), (80, 88), (80, 112), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117)]
def r1sG : List Nat := [12, 13, 13, 14, 15, 15, 20, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 34, 35, 36, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 50, 51, 51, 51, 52, 52, 52, 53, 53, 53, 64, 65, 66, 67, 68, 69, 69, 70, 70, 71, 71, 71, 72, 72, 73, 73, 73, 74, 74, 75, 75, 75, 76, 76, 76, 78, 78, 78, 80, 80, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85]
def r2sG : List Nat := [28, 29, 77, 30, 31, 79, 28, 29, 30, 54, 86, 31, 55, 87, 28, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 96, 97, 98, 99, 100, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 57, 113, 54, 58, 114, 55, 59, 115, 54, 60, 116, 55, 61, 117, 96, 97, 98, 99, 100, 77, 101, 86, 102, 79, 87, 103, 88, 104, 77, 89, 105, 90, 106, 79, 91, 107, 77, 92, 108, 79, 94, 110, 88, 112, 89, 113, 86, 90, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [56191446555704, 82579592911960, 93686513153632, 28682650859804, 85959934294368, 25491941384246, 82666094747725, 93661548662044, 56174333926454, 27716283414044, 78268048367693, 29889941495864, 85959867053920, 93652220787296, 93575850645532]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 27
  | 6 => 193
  | 7 => 407
  | 8 => 206
  | 9 => 22
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfce1d530f55df597f4597b82ed7dc22deb5e512be92022ede71c3a16e0a2fdf6d0b6d57fcdac595eaf89cc2d9c96f1eb99e6d801963569d47677d1db45f39b9a3aba43053a48bfe9376340db31e50f332fc59e312bda9f932b83871c127c08b30742b01e03435d470123ec45
  | 6, 0 => 0x591270ca58283312568e4fa556654e8f565162f8546cde845426508b5083e0054d5bb0c349ef562a47b553fe467b2bc8465b63a746435e3c462d46e74600354f43aad2e24397e47640a056c13f98919f3aae7e9f3a55e29c3a25414d39c05bfd3701c37136cfb7053663b34d35e8849334e3dcaf33fea7c433c3b936331e6ac02e96119829d2f685294fdd3f27ec9db926817ed5264723091d1310e81c4a57c31975e40f191bcf341913a21218afcb7c17cacb7a176e0ed4168c565d1610d8b31565204313fd840712f4ad271227029f11bea0500d7672e70d33e8530bb430b0082eaf3d0746d2a706e8a886063f4cef0631d783048e3d64034e06f801c8a0ff
  | 6, 1 => 0xa2993d11a09a674ba049b04b9e4452569d8feb2a9d1b0b699cd5523d9c7af0069c7661739b96d7d39b35a1309b21124d99ebaed299e6d80198e8d2069884fefc97c766ff93854fea91ce773f8ffef7698ffc489b8cf978fa8c01536a8a3b499b8846341f881b7cea87ca501085b60a38859cfe3985700616846840f4816a23fc800490ce7e178e147cc4070a7a36ad817a0fe6e779c0850c792ee85f770f775d76627ef37491b53f745c7f2173b8753372ddb3b572cd60486e3a438b6aef9a9969ab5da468e03a3d6851f2fa682fd3eb667394b9662d16ee64e6fdea644fd418644a4bcd61a62f775fbd98f75e6a0ef05c0c814d5bdf13d559d92c2e59706dfc
  | 6, 2 => 0xffa92ffdff4a56e1ff316a58fcef3ac7f7ef47faf5ee9596f4b32773f2c731c9f181378df02244b1f013e8b6ef23659cee521863edbfa262ec6cae0ee96bcf3ee8f31155e86049dbe768ec66e704dad0e66bb033e5a608fae4fbeba0e25f9a7fe1adce11dfaa66a4da12ad4cd72641ead63c2847d3e1b467d3e01c27d314b544d12d4ba0d02a7c36cfda8442ce61ea7fce06bb95cdb7d596cd57534acc319d16c76f5402c5418763c3d9d7afc32525fcc2e73d69c0ea7e5bc02136febf1ae52dbedf963cb9f81189b96108cfb9578a06b92477e7b8882488b7ade4d4b7129840b5c54178b2cd0633b26736b6b0e3ea9eae0f0fe5ad4ecbf3acd56ee0aa573e3e
  | 6, 3 => 0xffdec430
  | 7, 0 => 0x250799662457c97323daaaca23d7e801239e6b4b237647aa231151c222c9928a226f8be62116864820cf6a47204dcd232042c9562014f6c61e2d3a7e1d79596f1bff9afc1bce40da1baa94c31a689af619fed26a19c775e619011df917f36915162a77ff1626f00815eb03f415c215b014bb08ce14b64af313cca60e137b76421130f2d911212c4810ffcc9c10b361a1106f59aa1063ffc61043e4080f69e99c0e6fa2b50e150fb00dc3bf030c7fb08e0c18f2de0c0c0fe80b7defd80b35b8ad0aec1de60a5befed0a397468097cf25e0891d3ec07dca6b806e6a5af05e7d3b304c274a20453a7160439375003e23990031c44c002d6b59702225ac90187ef96
  | 7, 1 => 0x485b9b8f4776b23b472c79c2439c06ff435ae090434e2aa442870bdb417fc0944141bd0540fab8f83e43a00d3e1dd5573cc78af23cabcc2d3c018eec3b869eb03b3596cf3af7f12a3ad32c653a6728ad399d831b398eef70393cb7cb390ca1733846089136134e5e3608647035a094a8359605a0357a787a349c32e3343365e433aaa6273352c3963315346132bdc41631d91bea31cf58a031bf095030c187482fa12ac32f4f3ae72f45eb3b2e8b45ee2e2e78a52e2c747f2dd66be52d46e0c92c2916912bf013192bba257a2b895bc02b7c21eb2b7899f42ae907422adb17f52a84f4352a45dbab282aaa3b269fc3552671e1712634f4c425c10396251ff9a0
  | 7, 2 => 0x787a557c77823ac77703b2f7767a75a575e3f3c5751cf5707318b35072bf3727723db8eb713c407e70e76e86709b34bc705a60a2702172806f6568216e93a4626e6c0d696d7b6fd76d79edae6d5798886b04a4196aeb45f06a8396e16a5d6d8d69e5f38469c0783c6944775e684c9adf67f50e07673ef01566e9484064e4a61b63face04629c576161b2090b60171ebd5fe289355f57bf115ed0451b5ece81bf5a91c50559cac03a593190ac58fc3f3e5829c5eb56c0541256522feb563011c755999c04556ef3b354d6a6b053c3432c533f520a52e18ab5522f72ed50145d9c4ee0995c4c68bc324c37c6724afd9c0d4a5ed8904a35a3c049ba94ef48a08456
  | 7, 3 => 0x9dfb63cf9dea4d619b86401d9b75f0cd9b6496b69b0d9c679a3e723998422d6b971c66b796ec295d962e6086962e593b95dffe0e95d4e512945e343893fcc32893e5cbe99388ab5b92944bd5923af09790fc68cc90e847ba901e67d39004c8ca8eff2d2a8ebddac68d47d5e18d391bff8d3346fe8c97af848c4661908c0fcc978bb224cf8b4ec28a8b4cafeb8a55d226886bb654884a06e787ef607b87c77d85875cc5a786e9adc2868b433b856d995c83fff40483134f6282b097ff81d05a2781ab1ba0815f164480c77c6a8094519480564e057e6d32707d58310d7d325dbf7bf4613e7be6b32d7b22aca07ae76db079c0691e7911f3f078b2141b78952a9f
  | 7, 4 => 0xce183ed9cded8847cc517cf3cbdc9702caf15b03c945605bc6de2ca1c553b921c470b142c31e5a8dc2aac395c1ef4465c17e92afc0c41093bfd1185dbf83f7c1bf6c937fbf08a825be901873be7605d9bda3342ebcb84041bcb499b3bc6486b8bc59c526bbc3745abb424277bb08f23eb9bf602db94cd0e8b9375b9fb6fcd834b6a0808bb68be1d9b5f03dbbb54488cab50cda0bb415c00db1c24a7fb08b28f8b0108e69afb71cccade04cb2ad49e388ad3a037dacc4bd5cac9d4b7eabfc4c20aa8b77f5a9be5ca7a999d69aa92d13a9a8621b0aa7a34756a55672b6a3c54633a2feb719a257ab6aa1d567b1a16d477ca11e80c9a0f4b9899f4ced1d9e9a6f8f
  | 7, 5 => 0xf264f621f19ff405f0e7b5d2f013e8b6effb71ffefd50b66ef62260bef189e53ed096c95ecf4ddb2ec63bf3bec0c5124eb1cbbc8eb10593ee9c52779e8ff6100e8773174e7ce666ee6ac7296e5d3c32de5abbc3ae575d4bfe3e115d3e1a2321ce13de105e0e9f8b1e0a04c60dfdd4bbcdf8a22f0de4dad80de1622acdde397fcdd455094dc9f5b07dbbbd8b2da222d67d9ec8cf9d9c529f5d9499f46d92a8695d8124109d7f90f4ad75e0c44d743d17bd715d519d70e8005d69f0554d69cd7bbd63c0c59d600ba5dd5b7f70fd58d2b10d471cf30d2f117bfd2b1965ad275bea4d2655fdfd2178536d15ac8aad0a2f2ecd045cd86cf5bf914cf007eb0cefcf6b9
  | 7, 6 => 0xff7a5a54fe95b362fd9c6aa0fd31deb4fbccd141fb3a3182fa7ade33fa0eb0fffa0e9511f9dc8960f992519bf8aa079bf7e6c98af64e9701f5195d9ef4d3bca8f4216b0bf403192cf3a93316f3412ecff315ab20f2affc07f295e96d
  | 8, 0 => 0x6256236e5fe8db155fcb7c025ed814615e46c38d5e10b92b5d16d8ca5abc8ed05a659f515627727b561caa3e55b56957555817c9536d36bc535bbafb4c976bcf4bb054c54881287346a7880d462e36a14483c76c41bedf3841579f7d40cb00524005044c3f6bf1183ea9d6383e70b65839a40a0839a231d338b598033878e26b379bce513758d8c1360b26313380ffa732a3cb59326090e2322fe9df31b117212f6adf782d8fa417299e18fb28e43b1e278bc274263c19f423eb509b20d44a151d29cf891b5611741a19358c19cec221191da0511884162217beeb9215ecdf7b1363b45d13525e141297dbf810cf47f71063e3d80c3965cf033360f900274461
  | 8, 1 => 0xb0a24d24af890e33adeac070ac65906aaba938e9a7a34756a69ea38aa570bcdca5131d6fa4a1cf37a2dc573ea12276089d5b548d9c702a6a9b257973980b978693ef512a9315886a92251e76913ca0a88f50254b8d0962348cf5db518bd5dd3d8a80765f8a4cadd0890870db887fc317873abcfc85d3cf8783ace74f8379858d7f1aac2e7e29b6107e29734e7dc3de7e7dbe67387d4fed507caee35a7be224367b71e4607b6994847b4f81ea79fe75a07845acd6781bbe887610422375ae762f73d6544573c806ee726882b6709007b36be59fe46bc50eb06ba28d8669a020e9698745fb68cac95767fe436466a00faf65a3f96a65a071736589e6d062f4f7ad
  | 8, 2 => 0xe8518078e7a23e5ee5b3348ae48b24f7e3db6be9e25122e0dff6d8e6df7e4a35df3590d5de1a2cf5dd836026dcdb46dbdbfc84aadba22175db6181a4db194a79da3f81b9da3bba91d8bf007fd8a058a1d8233b4ed7e537bfd7db7475d7cb2525d4e71ac7d49761c3d4289873d303e22ad2ffd68cd2353266d22a196ad0a58c92d051f780d040fdd5ccabdf2acb56f0a8caa8a944ca4e20e1ca247a61c749d4ecc30c1d85c2938dd3c2797b39c25b793ec0b1d38bc01f313fbf45b7d7be91cc00bd29a123bceb6dddbcd86f7ebc61b383bb004d94baf6b536bac266c8ba7e2584ba6412eab8a6039ab7f3667ab7304f88b6e81122b6b87180b2eae545b12b8a76
  | 8, 3 => 0xfe9888c1fe120a71fbb7c077fba678c4f5fca222f5d284e5f4eb2b32f06e3af4f06af465ee9ef714ee40ed3bedc89cd9ed63cecceb6e52df
  | 9, 0 => 0xf4ea3e47dec9a6b6d54d50f2cd3d5fe9b777c4cfac905a35904481bd6992b6f74d8b8bdc3d421e4431caa44b2eaf12402a92cbe429b90324227957f71467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffff0000000000000000ffcc0000ffcc0000ffcc0000ffcc0000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a00000000000000000ffffffffffffffffffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0c0a080f0c0a080f0c0a080f0c0a080
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f1f5f5f0f1f5f5f0f1f5f5f0f1f5f5ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ff0e0a0a0f0e0a0a0f0e0a0a0f0e0a0a00000ffff0000ffff0000ffff0000ffffff00aa00ff00aa00ff00aa00ff00aa00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 0, 2 => 0xaaaaaaaaaaaaaaaaffffffffffffffffffeeaaaaffeeaaaaffeeaaaaffeeaaaaffffaaaaffffaaaaffffaaaaffffaaaa0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f00ff00ff00ff00ff00ff00ff00ff00ff0f3f1f3f0f3f1f3f0f3f1f3f0f3f1f3ff0c0e0c0f0c0e0c0f0c0e0c0f0c0e0c00033ffff0033ffff0033ffff0033ffff
  | 0, 3 => 0xffccaa88ffccaa88ffccaa88ffccaa88f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffcceeccffcceeccffcceeccffcceecccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffffffffffffffffff00ff00ff00ff00ccccccccccccccccccccccccccccccccff00ff00ff00ff00000000000000000000331133003311330033113300331133
  | 0, 4 => 0xff000000ff000000ff000000ff00000000ff00aa00ff00aa00ff00aa00ff00aaff00ff00ff00ff00ff00aa00ff00aa00ccccffffccccffffccccffffccccffffff00ff55ff00ff55ff00ff55ff00ff55f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaa0000000000000000
  | 0, 5 => 0xfff0aaa0fff0aaa0fff0aaa0fff0aaa0f000f000f000f000f000f000f000f00000330033003300330033003300330033f0f0f000f0f0f000f0f0f000f0f0f000ffccffccffccffccffccffccffccffccffccffccffccffcccccccccccccccccc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cffffff00ffffff00ffffff00ffffff00
  | 0, 6 => 0xfff00000fff00000fff00000fff00000ff00ff00ff00ff00ff000000ff00000000115555001155550011555500115555f0f0f0f0f0f0f0f0f0f00000f0f00000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffccaa88ffccaa88cccc8888cccc8888ffff0000ffff00000000ffff0000ffff
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0c00000f0c0000000005555000055550000555500005555ff00f000ff00f000ff00f000ff00f000ccccddddccccddddccccddddccccddddaabbaabbaabbaabbaabbaabbaabbaabbf00ff00ff00ff00ff00ff00ff00ff00ff0f00000f0f00000f0f00000f0f0000000ff0fff00ff0fff00ff0fff00ff0fff
  | 0, 8 => 0xafafafafafafafafafafafafafafafaff0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0fffc0000fffc0000fffc0000fffc0000fffaaaaafffaaaaafffaaaaafffaaaaafffff0f0fffff0f0fffff0f0fffff0f0ccccaaaaccccaaaaccccaaaaccccaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaf0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0
  | 0, 9 => 0xfffcf0f0fffcf0f0fffcf0f0fffcf0f0f0c00000f0c00000f0c00000f0c00000ffeeaaaaffeeaaaaaaaaaaaaaaaaaaaaffeeaaaaffeeaaaa0000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000000fffff000fffff000fffff000fffff
  | 0, 10 => 0xffccccccffccccccffccccccffcccccc0f0f0fff0f0f0fff0f0f0fff0f0f0fffff00ff00ff00ff0000ff00ff00ff00ffffccfcccffccfcccffccfcccffccfcccffffffffffffffffffcc0000ffcc0000ffcc0000ffcc00000000000000000000faeaaaaafaeaaaaafaeaaaaafaeaaaaa00ff55ff00ff55ff00ff55ff00ff55ff
  | 0, 11 => 0xff0000ffff0000ffff0000ffff0000ff0000ffcc0000ffcc0000ffcc0000ffcc0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffccf0c0ffccf0c0ffccf0c0ffccf0c0ffff0033ffff0033ffff0033ffff0033fafaaaaafafaaaaafafaaaaafafaaaaa
  | 0, 12 => 0xccccffccccccffccccccffccccccffccffffffff00000000ffffffff0000ffffa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffff0000ffff0000ffcc0000ffcc0000f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f500335577003355770033557700335577ff00fa00ff00fa00ff00fa00ff00fa00
  | 0, 13 => 0xffccffccffccffccffcc0000ffcc0000aaffaaffaaffaaffaaaaaaaaaaaaaaaaff00ff0fff00ff0fff00ff0fff00ff0fcfcf0000cfcf0000cfcf0000cfcf0000ffcc0000ffcc0000cccc0000cccc0000ffffffaaffffffaaffffffaaffffffaafff0ffa0fff0ffa0fff0ffa0fff0ffa0ffffffffffffffffffffaaaaffffaaaa
  | 0, 14 => 0xffff0000ffff0000fff00000fff00000afafaaaaafafaaaaafafaaaaafafaaaaffffffffffffffffffccffccffccffccf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffaaaaffffaaaaffaaaaaaffaaaaaaffffaaaaffffaaaafafaaaaafafaaaaafff0fff0fff0fff0fff0fff0fff0fff0
  | 0, 15 => 0xfffffafafffffafafffffafafffffafaffccffccffccffcc0000000000000000fff0ff00fff0ff00fff0ff00fff0ff00aaffaaaaaaffaaaaaaffaaaaaaffaaaaffffffccffffffccffffffccffffffcc000000000000000000ff00ff00ff00fffffcfffcfffcfffcfffcfffcfffcfffc0f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 1, 0 => 0xaaffaaffaaffaaff0000000000000000aaffaaffaaffaaffaaffaaffaaffaaffcccccfcfcccccfcfcccccfcfcccccfcfc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0aaaaaaaaaaaaaaaaaaffaaffaaffaaff00ff00f000ff00f000ff00f000ff00f0ccccccccccccccccccccffffccccffff00333333003333330033333300333333
  | 1, 1 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfccccccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafccccffffccccffffccccccccccccccccfff0faf0fff0faf0fff0faf0fff0faf0ffccffffffccffffffccffffffccffff
  | 1, 2 => 0xf0f0f000f0f0f000f0f0f000f0f0f00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00fffff0c0fffff0c0fffff0c0fffff0c0aa00aa00aa00aa00ff00ff00ff00ff00fcccfcccfcccfcccfcccfcccfcccfccc
  | 1, 3 => 0xcfcccfcccfcccfcccfcccfcccfcccfccf0f0f0fff0f0f0fff0f0f0fff0f0f0ff00330033003300333333333333333333fff0f0f0fff0f0f0fff0f0f0fff0f0f0003300000033000000330000003300000000fff00000fff00000fff00000fff000000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 1, 4 => 0xff000000ff000000ff000000ffffccffccffccffccf0c0f0c0f0c0f0c0ffff000fffff000fffff000fffff000fa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0fffffffffffffffff0c0f0c0f0c0f0c0ffffaaaaffffaaaaff00aa00ff00aa00aaaaaaaaaaaaaaaafafafafafafafafaaaafaaafaaafaaafaaafaaafaaafaaaf
  | 1, 5 => 0xffffaaaaffffaaaaf0f0a0a0f0f0a0a0afafafafafafafaf0000000000000000ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccccfcfcfcfcfcfcfcfaaaaaaaaaaaaaaaaffaaffaaffaaffaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaccccccccccccccccffccffccffccffccafaaafaaafaaafaaafaaafaaafaaafaa
  | 1, 6 => 0xaaaaaaaaaaaaaaaaafafafafafafafaff0f0f0f0f0f0f0f0f0f0fffff0f0ffff00000000000000000f0f0f0f0f0f0f0faf00af00af00af00af00af00af00af0000ff00ff00ff00ff00ff000000ff0000cfcfcfcfcfcfcfcfccccccccccccccccfffffffffffffffff0f0a0a0f0f0a0a0000f000f000f000f000f000f000f000f
  | 1, 7 => 0xffff0000ffff0000fffff000fffff000fffff000fffff000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffffffffffffff00aa00ff00aa00aafaaafaaafaaafaaafaaafaaafaaafacccfcccfcccfcccfcccfcccfcccfcccf00000000000000000000ffff0000ffff
  | 1, 8 => 0xf0f0f0f0f0f0f0f000000000000000000ff000000ff000000ff000000ff0000ffffff00ffffff00ff00ff00ff00ff00ffffffffffffffffff000000ff000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000fff0fff0fff0fff0ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f0
  | 1, 9 => 0xfffffffffffffffffffff0f0fffff0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffff0fffffff0fffffff0fffffff000ff00ff00ff00ff0000000000000000ffffff00ffffff00ffff0000ffff00000000000000000000ff00ff00ff00ff00fffffffffffffffff0f00000f0f000000f0f00000f0f00000f0f00000f0f0000
  | 1, 10 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffff0f0fffff0f0f0f0f0f0f0f0f0f00f000f000f000f000f000f000f000f00fffffffffffffffff000f000f000f00000f000f000f000f000f000f000f000f0fffffffffffffffffff0fff0fff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x30105100750306010507503010b100750306090f0750301000a075030601000750306010e075040306090d503060905075030209000750306010c0750306090b0750309080a075030609080750403060105504030201005
  | 5, 0, 1 => 0x40306010b5030209140750309110a07503060513075030200130750306091107503060b130750302091207503090d100750403020908504030209115
  | 6, 0, 0 => 0x3021f01000760302091e1a07603021d090f07603051a130a07604030209051a6031d06090d076031606010b076040302011a0c60302091c0f07604031506010d603021b051a1960302090d1807617040306010d60302090d080760316060d130760315060105076
  | 6, 0, 1 => 0x306012c2107603022b05130760301082110076040301051a0a6030201052a0760306012129076032827051a0760302051a26076030225051a07603090d240a07604031606010d6031d090d0a076030223051a07603060122210760306010d072060315020111076
  | 6, 0, 2 => 0x30d21131007603022b090807604030208211360403022b0105603060133213260302091a0c0760306010d050760302010d3107603010d1a21306030201052407603021d0105076031506090d07603022f2e1a0760302090d2d0760306010d0b0761703020108076
  | 6, 0, 3 => 0x3023a1a21076031606010f0760309051a0a07603391a2138076040302091a0f60403272c1a216033701051a07603011a0c0a076030236082107603021f0108076031606090d0760306010d35076031506010f076030209341a07600030209110750302160108076
  | 6, 0, 4 => 0x34309391a07603010d420a076030221141307603022b010c0760302010841076030140210a0760306013f21076000302090807503021f0d130760306010d3e0760302090d1c07603063d0d210760403090d1a0a6030201053c0760306010d3b0760403010d21106
  | 6, 0, 5 => 0x3060146210760403020121146030206010507603060821130760403021f010d604033d391a216032b06010507603022b0100076030206010b07603021f010507603450108210760403022b090d60344372e1a076032b06010b07603022b09050760302090d24076
  | 6, 0, 6 => 0x3020100075000306010b075030209331a3260302090d3c076040306010821603014b1a21076034a01051a496032e1a21480760337090d1a076030601470f07603150208130760302092c1a07603021d0911076030821130a076032b01050a07603023d051a076
  | 6, 0, 7 => 0x403020d1a5060315010d100760353010d21526030601510d07604031502010860302051a50076170306010d0761704030201086034f014e210760315272c1a07604030108210a603091a0f0a0760306010d4d07600030601050750306010d074c60301210f10076
  | 6, 0, 8 => 0x31f010d0a07603271a215607603020d1a2155603543d392107603021f010f076032b090d0a07603060121140760306360d210760403372e1a21603022b090f0760316010d10076030206090d0760315020911076032b06090d07603020108072060403060d21136
  | 6, 0, 9 => 0x302011a215b60306010d4107603022b010b07603021d0905076000306090d075035a013921076040302051a1360315020908076033701082107603150201140760359010821076030601580d076030121140a07603153d391a076034a090d1a4960302570105076
  | 6, 0, 10 => 0x316060108076030260051a076030d1a500a076035f0d1a210760302090d11076030108215e076030105240a076031501080a07603021a0f500760306010d47076030236051a0760315060108076032b3d39210760302091a5d0760403021d090d60306015c21076
  | 6, 0, 11 => 0x315020100076034a01082149604030601210f60315372e1a076030201083e07603021a0c1307603023d0821076030209641a0760315060d13076030201083b07603010d211007603060134210760363010821076030209621a0760302010d610760306210f13076
  | 6, 0, 12 => 0x30201052d076
  | 7, 0, 0 => 0x315021b0d1a1970003022b090d076031502011a0c077030206010821077031b0d1a210a19703010d67210a0776602010d1a21077032b060108210770302331a211332703010d1a470a07703020d051a13077031502010d2d0770302090d391a07703021b1a210f197040302010d651a703010d212d0a077
  | 7, 0, 1 => 0x306010d2107527032b0108210a077040337010d1a2170003021f010d0760315021a0f1307700033d391a2107603150209051a07703022b015c21077040302012c1a217031a210f130a0770302010d6b2107703022b010d41077036a02090d1a07703026901051a077036802090d1a077032802090d1a077
  | 7, 0, 2 => 0x3022b010d47077031502230d1a07703020d1a6e1307703452b010d21077040302010d051a7040306010d210770328271a210f07703026d0d1a2107703150d1a130a07703150201341a0770302016c210f07704031502090d1a700030201211407603020108210a0770301341a210a0770315022b0108077
  | 7, 0, 3 => 0x302090d1a072070302011a760f0770403011a210f0a70302060d21130770302010d3c3e077037506010d210770301741a2173077030272010d1a0770302012a210f077032815270d1a077030201710d1a0770315020d1a26077032b060d2113077040302702e1a21703026f010d21077031502250d1a077
  | 7, 0, 4 => 0x30279010821077040315010d1a0a703020d1a133e0770302011a2178077032b0d21130a07703022b0134210770377010d1a21077170403010d1a0a7031502010d2a077034a0201082107703010d2a210a077000306010821076031501051a0a07704031502011a0f703022b210f1307717040302011a0f7
  | 7, 0, 5 => 0x4030201090d1a70302010d1a7c077034a0d1a211349703020124210f07700030108210a076037b0201082107703027001082107703020d1a217a197031502010d1c077030236341a210770302372e1a21077030201330821077034302090d1a07703020109051a0770315022b0d1307703010d1c210a077
  | 7, 0, 6 => 0x3010d1a0a072070302010d8121077031502010d240770315021d010d07704030206010d21703431501391a0770003020d1a500760302015c212d0770302010d21800770306010d210f07704032b06010d217037f0201051a0770302010821077e70302011a0f07207037d270d1a21077000315020108076
  | 7, 0, 7 => 0x3020d1a1307877040302010d1a8670302010d8521077040315022b010d703010d84210a0770302010d1a83077170403022b010d7040302010d1a3e704032b010d210a70003060d21130760403023d0d1a2170315022b010507704030201051a07703020d1a2182077030201051a3e0770403022b01210f7
  | 7, 0, 8 => 0x31502012c1a0770302010d1a8b077031502091a0f07703022b01222107703012c1a210a07703022b010d0720703021a470f130770337011a210f07703432b0139210770003372e1a2107603010d8a210a077030289090d1a0770328020108210770302090d1a07327030288010d210770302090d051a077
  | 7, 0, 9 => 0x302051a1307603022b01212907703150201331a32704030201910d1a7031502010d3c0770301331a210a32703061b010d2107703010d051a0a0770315090d1a0a07704030201900d21704038f02010d1a70302018e210f077031537010d1a07700040306010d21603010d8d210a0770302011a8c0f077
  | 7, 0, 10 => 0x302010d952107703372b010d210770302010d6c210770343020108210770315011a0f0a07703022b012c210770003021d090d07603940d1a219307703592b010d21077037f02090d1a0770392020108210770306010d2107497040302011a470f7031502702e1a0771703020d1a1307703702e1a210a077
  | 7, 0, 11 => 0x301090d1a0a07703020d08211307703022b01332132703022b010d050770306010d2110077032b0601210f0770301391a2199077030201091a0f0770315022b090d0770302010d1a98077040302090d1a077034a02010d1a2070302011a21970770302090d1a3e077030275010d217e70302010d1a96077
  | 7, 0, 12 => 0x39c01391a21077030201621a3e07703150206010d0770302011a0f3e077032b01210f0a0770306010d210a07703023d1a210f07703152b06010d07704030257010d2170302010d1a7607703021c210f130770302010d219b0770004030201051a603010d1a219a07703020601210f0770315021f010d077
  | 7, 0, 13 => 0x32b010d215e07703270d2c1a21077030201051a07497030244010d1a07703152b010d0a0770302010d1aa0077034a011a210f4970302019f210f0770302019e1a2107703020d1a7c130770302011a860f0770315023d0d1a0770302010d219d077033d0d1a210a0770315022b010f07703021b01051a077
  | 7, 0, 14 => 0x30201a20d1a0770359010d212d07703021606010d07703025a010d21077036802010d1a207040302011c210f703022f010d1a07703154a010d1a49703162b06010d07704030201a10d1a7040302010d082170302580d1a130770302090d1a0f07703020108212d07703010d1a860a077030d2421130a077
  | 7, 0, 15 => 0x3022b010d3e07700031506010d076037b06010d21077037006010d2107703020d1aa4130770403020d1a8613703020d1a4113077030601330d21077030201a30821077040302360d1a21703022b010d3b07703013d391a21077037906010d2107700030601210f076032b63010d21077034a06010d21077
  | 7, 1, 0 => 0x302010da62107703020d1a471307703a5010d1a21077034a360d1a2149700030209051a0760337010d1a21077034a2b010d21497031502011a5d07704030201580d1a7000302011a0c0760403010d24210a7030201051a0a0770315020d1a5007703150201900d0770306010d21077e70301900d210a077
  | 7, 1, 1 => 0x302010dac2107703022b08211307703021b090d1a077040302ab010d1a7040302aa010d1a7032806010d210770328272c1a210770302010d8e2107704030201082107700031606010d07600040302090d1a6040302a9010d2170302011aa80f07703011a470f0a07703270d1a21a70770306010d3921077
  | 7, 1, 2 => 0x302090d1a0749703020127051a077000301051a0a07603027001051a07703150201621a077040302010d212d70302010daf1a0770302011a0f07ae703022b014621077170302011a0f07703020133051a07703025701210f0770302750108210770302ad0d1a210770302341a2113077034a0201051a077
  | 7, 1, 3 => 0x34437010d1a0770302272c1a210770403022b0108217031502051a13077030201b1051a0770403021a210f1370306010d0821077035306010d2107703022b01470f07703150257010d07703150201641a07703022e1a21b00771703010d1a0a0770357010d210a0770302010d3b2d077040302010d1a477
  | 7, 1, 4 => 0x3022b01050760302361a210f07703011c210f0a0770302090d1a0a077031502010d080770302010d211007703020d1c211307703020d1a21b30770315021d090d07703010d08210a077040315020d1a137030201b2210f077170403020d1a137032b010d211007704030d1a21130a704030201341a217
  | 7, 1, 5 => 0x30201b61a210770343391a211307703360d1a210a07703021a860f13077040328270d1a2170302011a21b5327034f06010d210771703022b010d077031502011c0f077036a0201051a07703680201051a07700030208211307603280201051a077034306010d210770306010d4e210770302011ab40f077
  | 7, 1, 6 => 0x40302010d1c2170301580d1a0a0770403022b0d2113703010d1a21b84970302010d1ab707703010d1a2148077031502011e1a0770403150201051a7034a01341a21497030124210f0a07703020d1a1307207030d1a86130a0770302230d1a3e077030201051a07197031502360d1a07703020d242113077
  | 7, 1, 7 => 0x4034301391a2170302010db921077030201051a072070003010d211007603022b1f010d077038f02010d1a077030209330d1a0770302011a410f077000403020108216000302091a0f076031502600d1a0770302162b010d077034a02090d1a0770003272c1a21076030201051a130770315010d240a077
  | 7, 1, 8 => 0x3433d391a2107703430201051a07703aa010d1a0a07703020d1aba1307703022c1a21130770388010d210a0770306010d212d07703021b01082107703010d1a410a0770302aa011a0f07703022b012114077040302010d2421703023d391a210770306010d21073270003090d1a0a076030270090d1a077
  | 7, 1, 9 => 0x3022b01580d07703020108210749703010d1a21bdbc70302bb090d1a077030201210f2d07703370d1a21130770370372e1a21077
  | 8, 0, 0 => 0x302010d1a21b00780302010d24210a078031502010d1a073280301740d1a210a0780302010d1a21bd078031502010d051a07803010d1a210a07328040302010d1a210f80343022b010d2107800170302010d1a07700030257010d210770302010d1a21b80780000030201051a076034a0201341a2107803022b010d082107803020d1a210f13078
  | 8, 0, 1 => 0x302010d1a21990780302010d1a21b5078040302010dc01a218040302bf010d1a21803022b010d212d07803020d1a21130749803150201090d1a0780003020d1a861307703022b010d2107328000302360d1a210770394010d1a210a07803021b0d1a2113078000302011c210f07703be02010d1a21078000302010d0821077000403020d1a21137
  | 8, 0, 2 => 0x302aa010d1a07703020d1a21130a078000302010d1a4107703029c010d1a2107800000302090d1a0760302010dc31a21078030201c20d1a2107804031502010d1a078031502010d1a3e0780302c1010d1a210780403021b010d1a2180403010d1a210a078037f1502010d1a07800030201580d1a077040302011a210f0780003010d24210a077
  | 8, 0, 3 => 0x302330d1a21130780003021a210f130770302752b010d210780302c5010d1a21078040302010d1a210a8034a020d1a2113078031502010d1a0f07803010d1a210f0a0780003021b0d1a21197000302010d1a470770403022b010d21078037037010d1a21078030201c40d1a21078032802270d1a21078000302010d212d07703010d1a210a73078
  | 8, 0, 4 => 0x4034a02010d1a2180302011a210fc807803022b010d210f078000328270d1a2107703430201391a21078032802012c1a21078030201740d1a2107803010d1a210a930780302011a210f07c780302010d1a21c6078000315020d1a130770302010d1a21a707800030d1a21130a07700030201341a210770302700d1a21130780003022b010821077
  | 8, 0, 5 => 0x302010d1c210770328020d1a21130780302010dc91a210780004031502010d1a703021b011a210f0780003022b0d21130770017040302010d1a704030201270d1a218030294010d1a21078000403010d1a210a704030270010d1a218000302010d2a210770003150201051a07704030201330d1a21803020d391a211307800040302011a210f7
  | 8, 0, 6 => 0x4032802010d1a218000403022b010d21703020d1a211307cc803cb02010d1a21078031502010d1a07498000302010d1a0720703010d1a210a07498040302010d391a218030237010d1a21078000302010d242107700034301391a2107704030201ca0d1a2180302011a210f074980315021b010d1a07800000302010821076031b010d1a210a078
  | 8, 0, 7 => 0x302010d051a07703022b06010d21078030201ce0d1a2107800031502090d1a0770302010d1a217a078000337010d1a21077040302010d1a21138031502010d1a0a078000302012c1a2107703022b010d210749803cd02010d1a210780343020d1a21130780302011a210f0a07803010d1a210a07bc803022b1b010d21078040302010d2e1a218
  | 8, 0, 8 => 0x3020d1a2113073280301330d1a210a07800031502011a0f07703020d1a2113c607803154a02010d1a078030201271a210f07803022b010d210a0780003011a210f0a077030270011a210f078034a010d1a210a07803cf02010d1a21078030201331a210f07804034302010d1a218000302702e1a21077034a02011a210f07800030201331a21327
  | 8, 0, 9 => 0x34a022b010d2107800030206010d2107700032b06010d210770302010d1a21c80780302d0010d1a2107800030201090d1a0770302bf010d1a2107803010d1a21bd0a07803150201270d1a078000315010d1a0a07703150270010d1a078034a02010d1a214980301270d1a210a0780370010d1a210a07803150201330d1a0780343023d0d1a21078
  | 8, 0, 10 => 0x315022b010d0770302011a210f071980328010d1a210a07803020d1a2113d1078000302010d1a3e07700032b010d210a077037b022b010d210780302702b010d210780003023d0d1a2107703022b01330d21078034a02360d1a21078032802011a210f078031502010d391a0780302792b010d210780003022b01210f07703010d391a210a078
  | 8, 0, 11 => 0x3022b010d3921078030201d40d1a210780302011a210f130780302011a210fd30780403020d1a2113078031502010d1a0719803010d1a210a0719800034a010d1a21497031502010d2e1a078000302010d1a860770302010dd21a2107803010d2e1a210a078036a1502010d1a07803022b010d21077e803681502010d1a07803281502010d1a078
  | 8, 0, 12 => 0x302011a470f07703431502010d1a0780343010d1a210a07803d602010d1a21078034302011a210f07803d502010d1a21078031502010d1a0720800030201900d210770328022b010d2107803027d010d1a210780301270d391a21078031502010d1a1307800000306010d2107603010d1a21130a078
  | 9, 0, 0 => 0x40302010d1a210780302010d1a2107328034302010d1a210780302010d1a21130780302010d1a21071980302010d2e1a21078032802010d1a210780003022b010d210770302010d391a2107800031502010d1a077030201270d1a210780003010d1a210a077030270010d1a21078030201330d1a21078000302011a210f077034a02010d1a21078
  | 9, 0, 1 => 0x302010d1a210a0780302010d1a210749803021b010d1a2107800040302010d1a2170003020d1a21130770302010d1a210f078
  | 10, 0, 0 => 0x302010d1a21077
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 52
  | 7 => 60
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
  | 0, 0 => 0xfffffffffff0000000000000000003f0000000003f00000003ffff00fc000000e60fc00cc00c80003ff600000000000fffffffffffffffff00000000000ffffffffffc000000ffff0000000ffff0000003ffffc00000ffff0000000ffff003ffc03f00000000e000000cc00c00003f36
  | 0, 1 => 0x3ff03ff00f03ff00ff03fffc0001fffffff19f1fff33ff37fffc049fc00fc00ff0fc00ff00fc0003fff03ffffff19f03ff33ff37fffc009e0000000e60e000cc00c80003fb60000fffffff0000ffffffc00003f0000039c0000000cccc003ffc0360000fc00f800000ff00f00003f3f
  | 0, 2 => 0xe38c039ce6afffffffffffffffffe3fc039ce6ae3fccccccabffffb6ffff039ce6affffcccccabfffff6ffff03ff07fffff00ff0ffffc0c0ffff0000fffffff0000ffc003fc0ffff1fff07fffff03ff0ffffc0c10000e000f800000fc00f00003f3efc0fffffffffc0fffffffc0000ff
  | 0, 3 => 0x3f0039ce0803f0ccccc23ffff36fc00fc00e60fc00ff00c80003fff03f0e3fcf8c03f0fcfcf33ffff3e03ffe3fff8f03fff0fff3fffff38fffffffffff0000ffff003ffc03f03f0e3e0f8c03f0f0f0f33f03f380000ffff00000000000000000000fc0f1c03073fc0f03030cc0000c1
  | 0, 4 => 0x3ffc000ffff0000e6affff0000ca8003fc00000ffff0000000cccc003ffc03603f0fffffff03f0ffffffff03f3f0000ffff1950000ffff357ffc03ffc00fc00f80fc00ff00f00003fffe38c039ce6ae38ccccccab8e38b6ffff039ce6a00000000000000000
  | 0, 5 => 0xfc00039ce60fc00ccccc83fffff60000fc000000000ff0000000003ffc0f0000073fc0f00000cc0000c0fc00fc00000fc00ff00000003fff03f0fffff8c03f0fffff33ffff3f03f0fffff8c03f0f0f0f33f03f3803f003ff00c03f000ff033ffc000ffffffff000ffffffff003ffffff
  | 0, 6 => 0xfc000000000fc000000003ffffc00000ffff00000000000003ffc0001c03fc631951c033333354000049fc00fc00ff0fc000000000003fc0ffffffffffffc00ff00fc0003ffffc00fc00ff00000000000000000003f0039ce0803f0c0c0c23f03f30ffff00000000000ffffffc00003f
  | 0, 7 => 0xfc00fc00ff000000000000003f000000fc63195000033333540000090000fc000000000ff00003ffc03f03f0ffe3f9d03f0f3f3f77f03f39ff8f039ce7bff8fcccccef8e38f603fffc0000f03ffff0003c00003ffc000000000fc000000000003fc0ffff03fffffffff00ffffc003fc0
  | 0, 8 => 0xe3ff03ffe6fe3ffccffcbffff8b6fc00fc00ff00000ff00f00003f3ffff00000000fff00000003ffffc0ff8c039ce6aff8ccccccabfffff6fffffc00ff0ffffff00fc3ffffff03f0039ce6a03f0cccccabf03f36ffff039ce6ae38ccccccab8e38b60000fc00ff00000ff00fc0003f3f
  | 0, 9 => 0xfff0fc00ff0fff0ff00fc3ffffff0000000000000000000000003f00e3fc039ce6ae38ccccccab8e38b6e3fc039ce6a00000000000000000fc0003ff00ffc0000ff03c003fc0fffffffffffffff0000003ffffc0ffff00000000000000000000000003fffffffff03ffffffffc00003f
  | 0, 10 => 0x3f0e3e0f8c03f0f0f0f33ffff3803ff03fffff03ff00fffffffc0000000ffff000ffff0000ffc003fc003f0ffe0f8c03f0fff0f33ffff3ffffffffffff03f00000003ffff0003f0000000000000000000000000e38c039ce6ae38ccccccab8e3fb6fffffc63fffffff3333ffc003fc9
  | 0, 11 => 0xfff00000000fffffc0000000fffff8c0000fffff3000003f03ff039c00a03ff00cc02bffc000fc0ffc00ff3fc0fff00fcc003ffffc00fc00ff003ff00ff03fffc00003f0fc00f8003f0ff00f03ffff3fffff0000073ffff00000cfffffc0ff8c039ce6aff8ccccccab8e3ff6
  | 0, 12 => 0x3f0fffff8c03f0fffff33f03f3f00000000000ffffffffffc00003fe0000000e60fc00ff00fc0003ffffc00fc00ff0fc00cc00c80003ff6ffff000000003f00000003ffff00fc00fc63ff5fc00ff33fd4003ffffc0ffc631f7fc0f33333dc0000c90000ff9c0000000ffcc003ffc03f
  | 0, 13 => 0x3f0fffff8c03f00000003ffff00ffff039cfffe38ccccccab8e38b60000ffff00f0000ffff03fffc03f03ff000000003ff0000003ffff0003f0000000003f00000003f03f00ffffffffe6affffffffcabfffffffc00ffffe60fc00ffffc83fffffffffffffffffffffcccccabfffff6
  | 0, 14 => 0xffff0000000fc000000003ffffc0e3ff039ce6ae3ffcccccabfff8b6fffffffffff03f0fffff33ffff3ffc00ffffffffc00ffffffc003fff0000fc00ff00000ff00fc000003fffff039ce6ae38ccccccabfff8b6ffff039ce6aff8ccccccab8e3ff6fc00ffffff0fc00fffffc3ffffff
  | 0, 15 => 0xffffff9cffaffffffccfebffffff03f0fffff8c00000000000000000fc00ffff000fc00ffff003ffffffffff039ce6affffcccccab8e3ff6fffffffff8cfffffffff33ffffff00000000000ffff0000ffc003fc0fff0ffffffcfff0ffffff3ffffff03ff03ff00f03ff0000003ffc000
  | 1, 0 => 0xffff039cfff00000000000000000ffff039cfffffffccccfff8e3ff603f0e3fff8f03f0f0fff3ff03f380000fc00ff00000ff00fc0003f3fe38c039ce6affffccccfff8e3ff6ffff0000ff0ffff0000fc0003fc003f0e3e0f8c03f0ffffffff03f3ffc0f1c1f073fc0f0f0f0cc0000c7
  | 1, 1 => 0xe38c039ce6affffcccccabfffff603ffe3e0f8c03fff0f0f33ffff3803f0ffe0ffc03f0fff0ff3f03f3fe3ff03ffe6fe38ccccccab8e38b6e38c03ffe6fe38cccffcbf8e38b603f0fffffff03f0f0f0f33f03f38fc00ff9cff0fc00ffccfc3ffffff03f0fffffff03f0fffffffffff3f
  | 1, 2 => 0x3ff03ff00003ff00ff003ffc000e38c039ce6ae38cfffffff8e38bf03f0e3e0fff03f0f0f0ffff03f380000fffffff0000fffffffffc03f0000ffff0000000ffff00000003ffffffc00f80ffffff00f03ffffff0000039c0000000ffff003ffc03f03f0ffe0f8c03f0fff0f33f03f3f
  | 1, 3 => 0x3f0e3fff8c03f0f0fff33ffff38fc00fc00ffffc00ff00ffc003ffffc0f0000073fc0f0f0f0cc0fc0c7fc00fc00ff0fc00ff00fc3fffffffc0f0000000fc0f00000000000c00000ffffff00000fffffc000003f000003ff00f000000ff03c000000e38c039cfffe38cccccfff8e38b6
  | 1, 4 => 0xfff00000000ffc00000003f0fffff8c0000ff00f00003f3fffff000000fffff000003fffffc0fc000000ff0fc00cc00fc0003ff6fffffffffff0000ff00f00003f3fffff039ce6a0000cccc003ffc036e38c039ce6aff8cffccfeb8e3fffe3ff039ce6fe3ffcccccbf8e38b6
  | 1, 5 => 0xffff039ce6afc00cc00c80003ff6e3ff03ffe6f000000000000000000000ffff0000000fffffffffc03f03f0e3e0f8c03fff0fff3fffff38e38c039ce6ae38cffffcabfff8bfe38c039ce6ae38ccccccabfff8b603f0e3e0f8c03f0fffff33ffff3fe38c03ffe6ae38cccffcabfff8b6
  | 1, 6 => 0xe38c039ce6ae3ffccffcbffff8b6fc00fc00ff0fc00ffffffc003fff0000000000003ff00ff03fffc000000003ff0000000ccff003ffc036ffff0000fffffff0000000003fc003ffe3fff8f03f0f0f0f33f03f38ffffffffffffc00cc00c80003ff603ff000000f03ff000003c000000
  | 1, 7 => 0xffff0000003ffffc0fffffc00000ffffff00003fffffffffffffffff0000ffffffc00003f0000fffffff00000000000000000fffffffffff0000cccc003ffc036ff8c039cffaff8cccccfeb8e3ff603ffe3e0f8f03fff0f0f3ff03f38000000000000000ffffffc00003f
  | 1, 8 => 0x3ff03ff00f00000000000000000ffff0000000ffff0000000003fc0ffffffff0000000ffff003ffc03ffffffffffff00000000003ffc000ffff0000000fc000000000003fc0ffff000000000000000003ffc000fc00ffffff00000ffff003ffc03f00000000000fc00ff00fc0003fff
  | 1, 9 => 0xfffffffffffffffff00fc3fffffffc00ffffff0fc00ff00fc0003fffffffffffff0fffffffffc3ffffffffff0000fff00000000000000000ffffffff000ffff0000003ffffc0000000000000000ffff003ffc03fffffffffffffc000000000003fc003ff000000003ff0000003ffc000
  | 1, 10 => 0xfffffc00ff0ffff0000003ffffc0fffffffffffffffffff003fffffffffffc00ff0fc00ff00fc0003fff000003ff000000000ff003ffc000fffffffffff0000ff0000000003ffc000000ff0fc000000fc0003fc0ffffffffffffc00fffffc3ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffff924aaaaaafe4924246ff549294806ff55555503ffffdbfc906c84ee0fc90dd00d80927fff000000000006db55555501b6dbdb924a925295fffffffffffd249200ffff4929480ffff5555503ffffdb4925ffff2204925ffff003ffc9ff6c906c84ea06c90dd00d00927fff
  | 0, 1 => 0x36f037b00f036f00ff03f6d8000136f937b11f136f22ff27f6d8000fc90fc84ff0fc90ff00fc0927fff036f937b11f036f22ff27f6d8000ec906c84ee0ec90dd00d80927fff0000b6d6b7f0000aaaaafc00002449256fbd2204925dddd003ffc9ff6c90fc84fa06c90ff00f00927fff
  | 0, 2 => 0xe38c279ce6aefbddddddabbefbffeffd6fbdeeaeffddddddabffffffffff6fbdeeaffffdddddabffffff936f037b05f936f00ff0ff6d8000b6da0000ddfb6da0000ffc003600936f137b05f936f02ff0ff6d80006c90ec84fa06c90fd00f00927fff900ab6d6b7f900aaaaaafc000024
  | 0, 3 => 0x6ff56fbdea86ff5ddddd23fffffffc90fc84ee0fc90ff00d80927fff6ff5effdfac6ff5fdfdf33ffffff27ffe3fbf8f27fff0fff3ffdbf38fffffffffffdb6fffffaffffedff27f0e3e0f8c27f0f0f0f33f03f384925ffff2200000aaaa002490024900a1002053900a02020cc000000
  | 0, 4 => 0x4925492900049255555003ffc9dbb6da0000ccab6da0000da80036004925ffff2204925ffff003ffc9ff27f0f7f6fff27f0fafaffff03f3c4925ffff3354925ffff257ffc9fffc90fc84fa0fc90ff00f00927fffe38c279ce6ae38ccccccab8e38b6ffff6fbdeea924a88888aa492424
  | 0, 5 => 0xfdb56fbdee0fdb5ddddd83ffffff4800fc842204800ff000009249ff900a0000053900a00000cc000000fc90fc846a0fc90ff00500927fff6ff5fffffac6ff5fffff33ffffff6ff5fffffac27f0fafaf33f93f3c0365037b00c036500ff0336d8000ffffffff6a0ffffffff503ffffff
  | 0, 6 => 0xfdb54929480fdb55555503ffffdb4925ffff2204925ffff003ffc9ff1002904211510022222254000000fc90fc84ff0fc90ff00fc0927fffffffffffffffedaffaaffedb7ffffc90fc84ff09000aa00ac00024246ff56fbdea827f0d8d8d23f93f3cffff4929480924a0000002492400
  | 0, 7 => 0xfc90fc84ff0fc90ff00fc0927fff00009042115000022222540000004925fdad2204925ff55003ffc9ff27f0f3e2f9d27f0f2f2f77f03f38f38e279ce7bf38ecccccef8e38b64a4afc8422f4a4aff0003c9249fffc904800480fc905500500927fdbb6da0252ddfb6da00aaffc003600
  | 0, 8 => 0xe3ef27ffe6fe3efccffcbfefb8b6fc90fc84ff0fc90ff00fc0927ffffff54929480fff55555503ffffdbffbd6fbdeeaffbddddddabfffffffffffdadff0ffffff55fc3ffffff27f067b4eea27f0d8d8dabf03f3cffff6fbdeeaf3cecccccabcf3cb66c90fc84ff06c90ff00fc0927fff
  | 0, 9 => 0xfff5fdadff0fff5ff55fc3ffffff6c9048004806c905500500927fdbeffd6fbdeeae3cccccccabcf3cb6effd6fbdeea824888888aa492424fc904a5248ffc9055aa53c927fdbffffffffffffffffffffffffffffffff4929480924a0000002492400024ab6d6b7f024aaaaaafc000024
  | 0, 10 => 0x6ff5ebe9f8c6ff5f5f5f33fffffb036f037b95f036f00ffaff6d80004925ffff2202490aaaa5024912246ff5ffedfac6ff5fff5f33ffffffffffffffffffffffffffffffffff6ff5492948002400000002492400ef9c6f9ceeaef9cddccdab9e7fffb6da9042ddfb6da2222ffc003600
  | 0, 11 => 0x4925492995f49255555affffc9db0000b6d6b2c0000aaaaa30000024036f033900a036f00dd02b6d8000fc9afc84ff3fc9aff00fcc927ffffc90fc84ff09125aa55ac124a4246ff5fdadfa06ff5ff55f03ffffffffff49294d3ffff55555cfffffdbff9c6f9ceeaff9cddccdab9e7fff
  | 0, 12 => 0x27f0f7f6fac27f0fafaf33f03f3c924a925295fffffffffffd249200e0802484e60ec90dd00d80927bfffc90fc84ff0fc90ff00fc0927fffffff4929480ffff5555503ffffdbfc90fcc6ff5fc90ff22fd4927fff900a9042157900a22222dc0000004925ffbd2204925ffdd003ffc9ff
  | 0, 13 => 0x6ff5fffffac6ff5fffff33fffffff7de279cffff3cecccceff8e3cb64925ffff22f4925ffff03fffc9ff27ff412948027ff5055503fdbf186ff5492948027f05050503f93f18ffffffffeeaffffffffdabfffffffdb5ffffee0fdb5ffffd83ffffffffffffffffffffffffffffffffff
  | 0, 14 => 0xffff4929480ffff5555503ffffdbe3ef27bde6ae3efccddcabefb8b6fffffffffffffffffffffffffffffc90fed6ffffc90ffaaffc927fff0000b484b700000aa00ac0000024ffff6fbdeeafbefddddcabfffdffffff6fbdeeaffdeddccdabdf7ffffdb5ffffff0fdb5fffffc3ffffff
  | 0, 15 => 0xffffffbdffaffffffddfebffffff6ff5fffffac0240aaaaa32492424fdb5ffff6a0fdb5ffff503fffffff7de279ceeaf7deccccdab8e3eb6fffffffffacfffffffff33ffffff0000000000024900000500001200fff5ffffffcfff5ffffff3ffffff036f037b00f036f00ff03f6d8000
  | 1, 0 => 0xf7de279cfff924a8888afe082424f7de279cffff7deccccfff8e3eb627f0e3f2f8f27f0f0faf3ff03f382490f484ff02490fa00fc0903f3ce38c279ce6ae79cccccdab8e3ab6b6da0000dd0b6da0000fc000360027f0e3e0f8c27f0f0f0f33f03f38900a1416073900a0a0a0cc000004
  | 1, 1 => 0xe38c279ce6aefbddddddabbefbff27ffe3e9f8c27fff0f5f33fdbf3827f0f7e4ffc27f0faf0ff3f03f3ce3ef27ffe6fe3cecceecbfcf38b6e38c27dee6fe38ccceecbf8e38b627f0f7f6fff27f0fafaffff03f3cfdb5ffbdff0fdb5ffddfc3ffffff6ff5fffffff6ff5fffffffffffff
  | 1, 2 => 0x36f037b000036f00ff0036d8000e38c279ce6ae38ccccccab8e38b627f0e3e0fdf27f0f0f0ffff03f384925ffffb7f4925ffffaffffc9ff0000b6d62200000aaaa000000024fffffdadfa0ffffff55f03ffffff4104279c2204925dddd003bec9ff6ff0ffe4fac6ff0fff0f33f27fff
  | 1, 3 => 0x27f5e3fbf8c27f5f0fff33fdbf38fc90fc84ffffc90ff00ffc927fff900a0000053d80f05050cc06c0c3fdb5fdadff0fdb5ff55fc3ffffff900a0000000900a00000000000000000b6d6b700000aaaaac00000240000025200f000000aa03c000000e38c279cf7fe38ccccceff8e38b6
  | 1, 4 => 0x95f00000000afc0000006ff5fffffac6ed0ffaaf32db7fffffff492948fffff555553fffffdbf4902484ff0f490cc00fc0823eb6ffffffffffffedaffaaffedb7fffffff6fbdeeadb6fdddd8abffedffe38c279ce6aef9cddccdab9e7bffe3ce279ce6fe3cecccccbf8e38b6
  | 1, 5 => 0xffff6fbdeeafedadd88daadb7fffe3ef27ffe6f824a88aa8be4920244925ffff2204925ffff003ffc9ff27f0e3e0f8c27f5f0f5f33f4bf38e38c279ce6aebadddddcabbef9ffebad6fbde6aebadddddcabfff9ff27f0e3e0f8c6ff5f5f5f33f6fffbe3ad27ffe6ae3adccffcabefb8b6
  | 1, 6 => 0xe38c279ce6ae3adccddcabaeb8b6fc90fc84ff0fc90ff00fc0927fff0000000000001250055001248000412527ff2204125ccff003ef88b6b6da0000ddfb6da0000ffc00360027ffe3fbf8f27faf0faf3ff93f38ffffffffffffedaffaaffedb7fff024a000000f024a000003c000000
  | 1, 7 => 0x6db55555501b6dbdbfffffdad6a0ffffff55503fffffffffffffffff924aaaaaafe4924240000b6d6b7f0000aaaaafc000024fffffffffffdb6fffffaffffedfff79c279cffaf79cccccfeb8e3eb627fae3e0f8f27faf0f0f3ff03f380000000000000000000000000000
  | 1, 8 => 0x36f037b00f024a00aa03e490000b6da0000480b6da0000500003600ffffffff6a0db6fffff003ffedfffffffffffffdb6fffffaffffedffffff4929480feda5500502db7fdbffff4929480db6f5555003ffeddbfdb5ffffff0d925ffffac3ffedff000000000006c905500500925bdb
  | 1, 9 => 0xfffffffffffffffffffffffffffffdb5ffffff0fc90ffaafc2db7fffffffffffff0fffffffffc3ffffffb6da0000ddf924a0000afc002400ffffffff6a0ffffffff503ffffff0000000000049255555001b6c9dbffffffffffffedaffaaffedb7fff036f0129000036f00550036d8000
  | 1, 10 => 0xfffffdadff0ffffff55fc3fffffffffffffffffffffffffffffffffffffffdadff0fedaff00fc2db7fff0125037b000012500ff0036d8000fffffffffffda4affaaafedb6dffb4900000dd0b4900000fc0003600ffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 215 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 215 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 215 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 215 then wireAt i else 0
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
  | 5 => 18
  | 6 => 310
  | 7 => 913
  | 8 => 633
  | 9 => 43
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc2bfabf49ae4442797c766ff951f375993854fea66c4609364a4ef91644fd4186062d87c5908c4774f818431462d46e73ae63746334eb9d9312d5caa2196d11d130acf790afcf3d5
  | 6, 0 => 0x2fe1b5352f40d9a02f06de7e2e5e23952d44a0072c7289ff2c7210212c4006712b9db5632a3a23e62a1234ab29b05f142964e0a22841108f280f663c271b5e3026c226ff26c1d4c92667c4c8239ddca4223969082139316a2107be142097e66e1f76d1001ed8dc161ba76d5e1a9f1ccf19bbb2ab194644c417d72e3716e48a3c14bb08ce147488cc14049f3212ad956b1240e4b310b361a110a229ae1063ffc61063e3d80fa3194a0f5476e30e47d33e0de33a140dd8418a0daa05f30cf4218f0cbba7760c04c1040afd6ddb0a5befed0a26d20009a55b300984582708f24e15089d1887089c3a33079d35fa061a405d0549c06c047958ca041fcc3e0110ee76
  | 6, 1 => 0x63c3cbad639465ad6360bd3462e5352562b26da46273d2f8620f902361f71ba2601bba915ffe1b885f5f76395f3c87405ab6fbef5aa162695a9fcb6e59bfba9c598169cd596e3e7f5955289f57d69f4757c4b7fd56c0541256594c9c564aac7e5472c89f53d1150a51ebc01f517d23cd5159c227507c2b114ef96cd34e2a93df4d94b7174d5bede64d04f6b64c68bc324939700a469df1b044a1d4f34483c76c4267b6d240dc903d40851164403b65a93dc53ec43d2ad4bf3cefd2323cac987d3ac8140939492d1c393cb7cb3933d1b9384db1653805d04b37611f733754b583343365e4330a2d3232fdac7b3211281831d91bea30ec8ee230d8569630390459
  | 6, 2 => 0x99c75a9398fca8d498bdc5fb985f99f597ec637e97ec479096ddce899628210895d4e5129476ea1393f10b6391fb270c90d245ad90c1a2fd906e5327905c145f8fe1033e8f71a4c18f3d1d678e0dfdd38b6da10589997383891fc8f2890e09fe88f4729683ace74f83a3252882a4a538817bd17a7fdb30cc7e2b70497dfc48b77c94a55e7abdd5447a31abfd79c0691e795a00c7792f912b777f7a5075f37f27753fa39c73fa32ad73ddb97d7141c4d4710fb5c6706566886f3533fc6f09d33b6f0268e76e3606fb6d8a53176b5497716b37741d6ac7d5f36a8396e1697012fd66faab1a66038cc46468b82b6458e7ed643fd24f63face0463f02ef963d07aa6
  | 6, 3 => 0xd11127bdd06e59d0d0597536cfffe8aacf7cea3ccf1e8063ce1f9fa8cda71676cc0c2b24cafdb21dc97823e9c95345b5c8d5fc1fc735a765c35ce37bc11ed75ac00193fbbf8d8499be901873bcf17148bb340b4abab405a2b9e6f527b9d26644b86e91c7b800e253b7ede1d0b7e17b5cb79c718ab53515ddb3d276a7b3b288cfb3a63da7b25a026cb1bbaaa7b0e881bfafb71cccade04cb2ad475e6cad2da2bfac969a02aa3bf8e1a8bfde4ea8b198d3a73d268ea6873e17a4854a1ca42c5297a4215a0da31994eba257ab6aa1ad76c49fcd70aa9f0718749dea4d619de64e7d9d8685b99cf144299cd6dce39c2c05039c2076fd9be423e99b1a5bd39a3b4232
  | 6, 4 => 0xff6eeca7ff1624fbff14e04cfefe2cf3feb6a47cfd98077dfbb20e89f9dd7e30f84af811f82022ddf819d5d5f77cc70ff37d4be7f33ac8c1f332014bf2affc07f20f6635efca8250ed63cecced5a0ca5ed517e0aed096c95ecf4ddb2eb56ed6ceb10593eeaad56cbea1a2d8de954f971e84d0177e7a2daaae62556f6e624240ce5428556e451d096e3e8937ae399db1ce34971ffe25a87c3e1989160e12d79b7e043ab3cdd90ea33dd418858dbd7c590daa721abd9084facd8f61c83d739787fd725a8c0d63c0c59d528f003d3059c63d2dfd360d2bfca34
  | 7, 0 => 0x120d0f3e11b81fcf11887d46117fd5db11614ffe10c61fff1090d4931063e3d810215d4f0ffd7b810f9d2ef00f9bb3750f63c4990f5ad0bb0f51ff090e2b22870e00591e0da8d0900d71b5260d69f8b30d314a0d0cf5c3750c902a490c51f0e90c451f2e0b691bf30b5397580b4e86960b47ee570ae101ee0ad0f4b90a74d4000a448bfe0a35e04f09fc4ace09dc967b08ff05a508314331072b8fbc0708e14206efe27e067fba6506702c4b05f4b6be05b5f86d0593684105789ab8056a0a6705566afd05433d890518061e04ea104704e05b26042dcdd10393a4050285c8da0217f6ea01c0a2e701adefc00133703400fe0bba00e34541005a07ef002483ea
  | 7, 1 => 0x25c8bcd825a9658c259602d1250ef697249ed59223eb509b23e7ab3f23cbd7ca2304fb0d22e324e6222cbc9922253089211932722095c4822078c91f205b4efb203dc7d22039438d200418631fc4db351fc36eba1f4709081ea2922f1e8a09ba1e84beb01e42d59d1de50b0d1dc68fde1d9db5ae1d8b96251caf01861c4848351c24695c1ba5db991b6db82a1ae869901aa030a61a1c587a1a05dbac19f6988819d25a4c190d62d6188ddd5717c643f817b304a017650aec168d29e01615c02c15e7beba15d8d4401588fb13157da31b1515ef1014e04d83146ac20b1467593813f370721385109f13525e141307e7a912e3be4f126d9114124b489e1217d218
  | 7, 2 => 0x35a19fcd3580e82b353188ad34dbcbf63442dad0343c79b93406ac2333aec01133ac294e33abf1fe33444f0033414a7933125080328181fc327dfa05326cc3e33251ab9c31fa49f931b117213164e7e830ea050630ce2a6530cdbf4d30b1fb2c30166e862fd2803f2fc5c9d62f3605002f0206e32eecde952e8bd2fe2e2d98992e2bc1752dd1e7c02dc2b55f2d9ef2452d8fa4172d457aa52d3c4e342cc663a72c9dae692c76e7bc2c46766c2b5f5dba2b2ee6b12b0f830c2ac54a292a94861d2a50e61e29d8b8d129b9032429af40fd29aa2f7d28727a44286a1f73283e12892800a8b127daf619278bc274274327e3268b5817265d7657263cde6826030115
  | 7, 3 => 0x4a2d75e24a256f2949a8dea7498c6bec497468f2493fe1984910dbce48addaa048471d1647cdac8a4727c03946dbfe324684fd5045d98c7f4523356844f16e8b4483c76c4405252043f26a524392a18e436df6ca4345d1d1429614b6428bfec1424ae69e424564a34238d4a8421faba541c1df4a412677a840f347924019330d3f67d1eb3f0028873ed3e4373e87bd2c3df1af803d9558c63d6d90453d6696e63d2ab8d13d1c0abf3d1524cf3c766e513bec50183b8dcaae3b6b59533b38293d3b28c4d63ac8ab9f3a13611739a5443139823dbe3927368d3926d0fb39170b0e38dddf433878e26b380742e137235dc336e9b4de3668303435ed1f1335d2ac59
  | 7, 4 => 0x5c6f7e7f5c19f3645c15eeb75bd1ca755b2e106e5b128f205ae63bb05a8e4d005a82492a5a56791059e6eac6594ce2995913636a58ff5b2158da27b5585f81d55821f3d657b36da4572a366257105f875706c12f5705487256a50eb5569aa0ae568e2acf5682f50d56650c995627727b55e5f96d5595cf54554597ca54d37ec054c5c3a15498acb353b74a9a5346d4865339be9451f84f4f51d1fa475196b0f7515f634650f773b7508a6fe1502950cc5025c54b4fdab0ff4fc893494f29e0d14ecbfa234e7b1eec4e50438c4df529104de81f684d9b1f0e4d7ce0cc4d5669bc4cb89b3b4c7b23be4c350c634bf834c04bcddd2b4b94d3bc4aa167104a386e6c
  | 7, 5 => 0x6fdf303b6f7b38ca6f5f618a6ef1ab4c6eeaaa406de78ef06d41c33a6ce81dd76cd6c8606c543ca86c3955c36c0f96cf6ac05b686a24140c6a0a1eee69d17f0b68c9207468432bc1679e92206754fd58673f4c28672a9d2f6729c8946712673566991e53668ca777666906cc662ec62465f834e665e8e1c765a0717364bc79c5644a913063e0daa363175b57631001db630a18df62d1bbfe62ccf2c4627e365561dcb67b61b8fef3611c07ec603d677f6039df88601b9ea35ff310fc5ec9c80b5ea340ce5e7a48b85e77ec1a5e0501665dde03f45ddd122b5dd98a345da1de6d5d8e65c25d81b6995d49a8ce5d158cab5d0e2af05c8a03075c8581a55c79e6b4
  | 7, 6 => 0x8168d1ec8141899c7ffa9d427f631a387f1aac2e7e8f65687e4655647e1f40d17e0913087ddaa5077d7fd5b67d475ee27d31c4957cff4c067caee35a7c909a017c1b59ba7be600107bc7bc8f7b3c6fc47b36bd587b286e4b79b41a43798b8680794318fc78975718787729be785591a87838e909776d562d77658d677753c4ef7713c9a176abe47e768628ac76547652762ce7f97603029975f567b075a999bc758906117497e3b57480cfe87468dbe8746689eb7415c86473fad5ba73a2ad45739859d4736e5d0672397c5b72378e6172226be571f18ee771f0a601719899b9718e1014714a9c6570dab2b370abd6ca708c04e070833a4e7047e4446fdf3261
  | 7, 7 => 0x93da54a193646bf09329b4689306621792cbdb9a926ace639267466c91b217d3919a97cf913fc5b290ab792990a7af9c908c724c902649628f9cdb348f7116658f212ce38ec5de148ec39d978daef67f8d32f1478d2c90848d0962348cd964bb8cafb00e8b4ea12b8b41456d8b26a4c38afb01f28ac96ee18abe55c88aba84428a72220d8a5080b98a4cadd089b5f81089a81592897e9e5c895ec3a38959ec9e883da61f883a1e28875e0a18875bae16872c744a8698f625864f6fe9858ea4628550838c84e61be58493198883f37ebe83ae5f9e83ace74f83a36f5383a1def08395fa128384427082ee477482a18ab28285c691828287ca82649a208169ec1d
  | 7, 8 => 0xa23cb56ba20951b7a1ff49c0a1c4a359a1bba7cca1b458e3a025aefe9fe99a059fdc60179fac8b849f73db939f58874a9f473ef19f3403d49f0c4dd99f07a1fc9e6d2d9b9e5494c79e36d2649e0341399d8085719d693aad9d577f529d56dcac9d4c36309d1e86679d1992669cf831f69c9822559c60dd669c534fe09c0893199befbcf09bc1b33b9bb322ea9b6fb6219b69b2ca9b680f909b611ea19ae143e99ad212ff9abf43489a3f8c8b999572f6998be164998967bc98df513a98c5d58398935c5e9886f9ef984822e497bb0c79979656a2972ba973970883a0969ecea0965f42d895e2726695d69e259537cc96952eabf594c5185d94a40e89943b8237
  | 7, 9 => 0xb37d6ce8b2e5cbcfb2df2d80b2b73e45b1eef41cb1c5f320b0b93c27b0ac76d7b0a26912b0a24d24b032edd5b032b5edb01f7f16b010d0e0b0040d53afc067caafa095e0af5fa4cfaef18a41adc0bf04adab6a14ace65a85ac5bd2c7abef5dd6abc4f88baba21d90ab4a57d0ab1e6490aaf7b587aa8ab377aa1d5a1ca9873909a975b853a8338574a830697da74de5aaa7474a8ea71d0a4ba6f4aca9a6f2a527a6746854a6469404a611727ba60b2c13a5fdff43a5df2d46a5131d6fa50c81cfa500c3e0a4c2c051a476667ba46c371da46a0129a454e127a44971a1a3ff13cfa3f25576a3b624f0a39b1c5ea35c2baea30a8dd4a2d4b0bba2d128c4a2754b28
  | 7, 10 => 0xc65511a7c639282cc5cbca26c5c6048cc5c38ed1c56630fac55a2346c50741ccc506b13dc4e94653c4e4f7ebc445347dc2e6c6ecc2e3812bc244f79fc1b2fdc6c11c134cc10ff2eac0f31e4bc0dd9ea0c047c27ec045124cbfdf6843bf4c849dbf071140bef9d990be70644dbd67066dbd56e148bd4bc386bd343ab3bd2d7484bd0b3f82bc9cfae4bc4b637fbb4d9874bafc974ebace1b3bba80a4a1ba41575eb9d3c315b9d0372db9388b3db89a4bd5b8320669b801eb92b7b5fe2fb7abe818b78e6097b777c4cfb72f2cf1b69c38cdb5f18713b5cf45d4b5af351fb5a4d64fb58ab7feb57b861fb55bb435b5582c3eb5179399b4f9721ab4acccbbb4098ec8
  | 7, 11 => 0xd4f9c91cd4e71ac7d4872c3ad46a1c4fd45cea96d4035e0ad3c5372bd39c51fed3984e2ad2b03036d29b90dad27ea5d4d256b5f8d23315a7d202a09cd1d9f268d1b12bfdd1a91410d14c61b5d10f5981d0e0b011d0463fbbd040fdd5d01e5080d008803ecff30c36cefc612ccec838b8cdbe22e3cd955fcccd88a925cd7b9949cd3d5fe9cd277a05cd203388ccc3877fcc669e25cc63f5ddcc5c66e1cc478247cc363796cbedf5bbcb939df8cb761153cb214f4fcada6beaca63322bca4fc4a6ca4e20e1ca427d5fca3cf40bca100e84c90df1b9c87a1696c7fd67a1c7acca24c799ca83c77d6521c76058dbc758c5eac7454d3fc6c5126dc67ed741c65c40ba
  | 7, 12 => 0xe65dfd23e5e5d6b4e5d24137e59ce78de56d3d5be4fa7372e4d3fea7e42b15fce4205b86e403b329e3ae8bf7e37f4679e35afae6e3452758e2c43c41e24d3f82e243d4c0e2409462e2134819e1efd086e172a024e0f8803fe0c069efe02fe6a6dfcc4edcdf75648adf5e8ecfde635fcdde4894d4de1a2cf5ddf25f6fdd99ddf7dd69221ddd416c6add191330dd17d239dce44364dcc11cffdc8abbcedc536908dc3ecb7bdb8b9fa6db7d4b5cdb640746db43e105db321b75dac79d07da706628da2b0fa7da17b84ad9dbba11d9521e35d92c6563d8c55910d8c02ba6d889e4bdd77898e0d73a597fd739dc77d7244ef1d6cf9d79d654ba97d56c63b2d512fa53
  | 7, 13 => 0xf88a04c2f7b57b24f7aedcd5f7893fa2f780c77cf75b0221f714f5daf6be1b59f6ba9977f6a56695f665e77af6016e92f4e6690cf4cad83af4c4b163f4c3c61ff4694b06f436afb4f429098af40e2feef3e928d1f3e0c51df367cc98f3288bb9f2daaa8af25f073af25056e8f0f52b22f0e53804f0c8d92df0b138d6f0806e1df0771b39f04df056f040f900efabf436ef5a62ccef458bdfef2bee39eeefc172ee5c41c7ee3566a3edb1d2a7eda63b9ded853575ed63ceccecee2738eca7257eec953893ec3446d8ec1a5c24ec1a55b1eba38b26eb8eb04deb07a909eaf3ab7de99f4477e95de944e8a753b5e7fd3ce1e776ca17e776c717e744fa7de6912d39
  | 7, 14 => 0xffdf9f6affa51c9efe9888c1fe8e9fb3fd1e2335fca4eae2fc56c853fc23983dfc1d4b35fb0e9d19fb0084e5fa93a9b3fa7ee474fa7c244efa6d2ca9f9c94e43f905cab7
  | 8, 0 => 0x1783eafc168f19c1165c071914577e2613e03d4013741cbf13172ba7127e08431203cd3d12034bf411aa665d1134d98b100ddd370f4b63b70f3fa5900f3ad1d20f0eb80d0ea43b7c0d82bce40d35e4690d1f0d050cd062b30ca67d530c8c6ab90c773f860c5d09e50b907baf0b0c56a20b0609310abeb7b10a7b81a90a6e173a0a4627ff0a2c15650a1fa6d609de22d10958a75709362f25090539cd07e8d25007db97c8074f5184072f7f9a072b442106f8520306eb5efe069910f8068a022605dedabf05133d1404d9263804c06354048b09aa03adfa42031a46c5030b9f2e02b2e7c0021425eb01dbcf080163536b00e490f200e34df100ddf2a3009a68d5
  | 8, 1 => 0x2e5ad0f42de250752d9c2f0a2d137bb42c6d94d32c6412602c54b4db2c07c3d52b7606152b6edaf12b61d0852af013f42adb030f2a23fcd82a134ad92a03bd0c29c14690298a64c9294880552946da2728d33cda2770017726e82b0126404a902629e4ba2603f20d252c39f925050bbd247c3e7f24582c84245271392406283b23d66c0123d4433c23c8f7f1237cdf7523771c9922cbe4a522643afd2227758f21f21be521b11340211ed87820d53b2f209f677720413c611f598dcd1f233dd11f1de2f31e4504de1dedaf2f1d6cc1251d12c60c1cf51ab41cb620801c4f9d401bfa5e071b5837d81ab270b81a69146e198c7073194af0fa19056fde18d249fc
  | 8, 2 => 0x460f732745c4a49d455186bb454ab35b451304ac44cc331244bce07c44a1f9124424224d43007ac441cdcf1041bf3ebf416d3a76412e2e3140fbaa5140bb7374404f1c0b3ff68f7c3fb6052e3fa2db913f4c73e93ef803273ed3e4373eb9d19d3eaffdf93e8e344a3d4653de3d421e443cecc7523c82caf53c1a0eb13bef7fd43b860e3b3b7a38d33a93fdb63a909cad3918c5e237db8c59378e462f375cae673740a3f83674907336703f89367039433665029135d77e8e357b370535758c3a351f4ba5351f28e734a6bbf3348ca9593415ef49340a2dc333fa8a6f321af59831cd2cc2316461b03158e5f7307e3de22eeb9d9e2ecb0af82e8161812e5e8733
  | 8, 3 => 0x5dfdfb1f5d2960755d2251fb5d220a4f5cd9d4965ccd19515c6f44e05c09abb45b75e7395b642e405b104e755b0a368f5ab1743c5aa50f235a9e160e5a3189ca58d9d41758afec955843cc1457fb0ff157b36da457897d185759a0dd56f6dacc55b0691a547a381d5464510053af9a6d53ad0ab152f4ce4052d9dbb35288adbf51e8ca485169f3c25148bef55146eedb4fd860234fb656414f47666b4f402cf04f3dc68f4f23b3f54ef8d9b44d654bd94d2c78994d1f0d0a4d0926484c52afd94c3413564beff0934b9d19a84b8bd0864b7de2204a558d76498946894982a83a485d335648262bfc4824f9f147e83f4847aa8650477d573b4729fcca4719203d
  | 8, 4 => 0x769239d87656ba3b76552a8075f5044775df2cbd75a3384475835276757c98e9757993917551ef977433b9e77432ac4a73e2a59b739aba4d737eae2a7349f806723112c2722f1a6071246430705be07b702538916ffb47d66efb5b9c6e9f6f316e1c139a6ddf9bf86ddf391b6d7021b16ce1db266c6fb5386c3fb0cc6bdfc9916bd100ab6b6945db6aad1ab56a08f33d696c7d4d68f2e2c1686b79bd67c38335670c27f966e9ba7566849277661c891c657e3cb1650d018564fe0ced642c250c641f140363e0daa362e4a824623d59bb61cbcfb861c4ca0961aab76f619d587e61437d3a611f4c9560e283725fdbcaf95faa0f485f9c88fb5e9179445e76f40d
  | 8, 5 => 0x90e558af90bb5efa906cc8fd9052b663904481bd8e53f6198d6196138d1ef3018cf9d90f8ca08ee28c2c63ac8c11d1b58bf9ac1f8addefd28abc432d8ab1aaa88a59084f8a31c075896c6154891d8b7388f3d1a288d9bf0888d988be88d05816887d9a7e87eccaff87d44ae6878bfb778754b390869920c3863e8dca85a5fba685618e7785096e7584cb225e84554d618338b34d8335bccb82bdd06b82912c538245fc6c81825f168160916380f8674380bf2f29800163fe7f3218677f19460a7e66cd0b7e439ce07e1a41d17d8efbe07cd1c3137b34b1e67b0410d47a915ed17a73dcc57a72d5957a5260d57a4a86af79eed83c796de2c7789c2ad6775fe21d
  | 8, 6 => 0xaba72f48aa8f5ebaaa0ea173a9dcb0daa9873909a9167427a8f285a3a8b166afa87d0737a86d7689a854886da7b45779a787170ba7699ab9a7325707a729c84aa6c36e48a641cd3da6132c8fa595d4a4a4c972f6a4219285a3bc95ada2856c09a23a47c4a22ad984a1f93924a1798e48a0d911b6a09fc588a0580e3aa01ea3699fdffdca9ed6f20d9ea809f79e7fde839e6b37349ddc40279d99e6009d4346a79c2db8489b2729919af4a6149ac5a49b9a24df759a1ae87b99f3538199601a5b988a940b986b230f9856c76d973ed5bb971b78fa96bfd52d96598bf095f617029575775e936e5d7d92fa430d92c712f792b76c1d919acc22916cbbed90f3b9b0
  | 8, 7 => 0xc7d6cdfec7ca2bc0c78ef939c74fc98cc6961c3bc5d12534c5abd254c57678aac4c3a943c4724e40c401c7bcc3c94e1ec24a4dcbc2054b3fc1c961a3c1c7c6d9c1b2fdc6c1a17268c1905420c13ca045c1162fb5bffa6377bf932072beaa9bedbe46a967be3cff8dbe28080dbdbf2075bd0b56b6bca76cc7bc493651bbec2fc5bbe65413bba1d803bb73ec4ebb3c7291bac7e909ba193071b94a71c2b91526ddb8d96746b7bcad2cb78bf1b0b77b7096b5f3d32ab5c96880b428e0a8b36f1e86b359fd8cb2de2e72b21132e4b1b9b89cb1835a13b0ba412eb07cfb78b02a5e0aafe6373aafb0dd90adb40031ad0ecbffac905a35ac857047ac36fad4ac03c689
  | 8, 8 => 0xe7489cb8e646e807e5b9d19ce548998ee5439b84e4f1973be4ee52bee4c3df4fe43e99c8e2699555e144e1cae079795be02ff8c6dffc3c88dfdc66f4dfb16006df80c0bcdf632782df333469deea97d0ded08536dd2676c2dcae7700dbadbba2db9cc1d4db22e5a3da3e4308da117184d9ce1a0cd980a4dad96314cbd9572f2ed94d664ed92f797bd8a178c2d85ec19bd85dc771d76b586dd7575791d7202886d702bf77d5785759d513ef94d4029aa7d3261dd9d2ef3c3dd2e7ae7fd2cc32a8d18f0176d12c9509cfe6bf07cf7e006acf2bfc21cf2a06eacd8669b3cd75390eccaea0ebcbeb459bcb1b126ccaea6e3dcaada87dca6f605dca5fb61ac8056c20
  | 8, 9 => 0xff8781e4ff4ee851ff42f187ff1600c5fea82cddfe1aa226fe02d276fdae81a5fc9a46a4fc53be82fc481500fb8c9ad2fb7f6cb6faea3f8cfa8ae9a3fa551912fa0434e2f921b10ff83aaf27f7e6fda7f7e43a7df7a2ccccf7705476f6b1a46cf6968bb6f65a6128f589f083f4ea3e47f4a87c20f4873ac1f43ab31cf3af6996f2d80fa1f16dda4df1551f9cf0fd7c3cf0fa02bdf0cb414aefd70c9eefced22eefa70086ef83ac5cef56e089ef463ff4ee43f5cfed4cb68ced235708ec02065ceb9a0147eb693e5bea5ac554e9c11186e98d012ee955a311e90c618ae7f270b6e7919837
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fe2409462ddcd7784dac79d07d292fa8ecd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b398956eb2f317faaa83b7faaa179779a31aba40a11191f49222e77090a7af9c867a875885e9baae7be7163e7b9511f56aa6156163e0daa35e7a48b85c4f4d0e5c19f364586cdc5d475dbbe84328eb013f2081f13dd5d1c136c21e23343d60ba30be63352efa422719d9378515d5932113753dcd0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x801026311c3150140000000000000030000000084102001c4360813044718831501400781883150140000084620c1301821c1460c540000000000041020000000040103001c4604c83040000000004102000c4324c8304631c8315014000000000040103821c5631014000000000000003
  | 6, 0 => 0x3001c42040a30400000320c52040001e460c530000000000841020000036081204001c42040a3040000000084102000000000000300016620c53000001e610813040000e610c1301000d8614813040011c3140e3000010c6210d3000001e610813040000636081304000843608530100188310c530400000620c120100115620c5300000c9610c1301000d825481304000c8610c1301000c4620c53040005436081304000d8324813040001e63101300001c4324c830400188354c130100085620c1301001c831501300
  | 6, 1 => 0x1e620c130100055610c13010005561081304001d5610813040001e36081304001840388130400000310c5204001c83041630100000000000030001661081304001840388130400000000000020000000040103000c8610c930400000000000030018431481304001843608130400184620c1301000166108130400016460c53000018865501300000d861081304001d536081304001c1460c530000188038c1301000d861081304001c5360813040000a610c1301001c83040630100118320c9300001c4324c8301000d536081304
  | 6, 2 => 0xc4620c530400189610c13010000000000003000000008410200118620c53000001662101300000d82108530400000320162040000e620c1301000d865481304001c42040a3040000000080102000c9620c130100188310c53010000e610c1301001c830406301000c8610c930100194654c53000000000000002000dc2040a30400184620c13010000000000003001c5631013000001e620c530000000210c1201000d8038813040010863109300000d821085304000002100e2010011c31501300001880390130000185610c1301
  | 6, 3 => 0xc8610c93010011c3140e30000055620c130100000000000030000a460c53000009d610c13010001e36081304001c4324c8304000c4620c5301000d8610813040001e3608130400000000000020008436085304000000000000200184028c1301000c4620c5304001943608130400000000000030001e36081304000000000000200184028c130100000320162010019563101300000166108130400188048c530000000000801020001e610813040000000004102000163608130400194455013000001636081304001c42040a304
  | 6, 4 => 0x1c1460c5300001cc40416300000000000410200000058c420400016460c5300000d821085301001840388130400000000000030018863101300000003208520100115460c530000000000000030000e620c1301001c4304163010001e62101300001840388130400118320c930000184028c130100016610c130100006620c130100184038813040011c3150130000000604c8204001c4324c83010001e360813040001e620c1301000d96108130400185620c1301000c4620c530100000028c4204001c420416304000d861081304
  | 6, 5 => 0x841020001e610c1301000553608130400188310c1301000c4620c530100184314c1301001884550130000000000000030000032006201000000008410200016360813040018421481304000d83148130400184028c130100006360813040000000004102000d86108130400000324c8204000c8610c930400006360813040001262101300000d821085304000000000000300114631153000001e620c1301000000000000300195620c5300000d83108130400189620c13010001e620c1301000dc2040a3040001e61081304
  | 6, 6 => 0x360812040000e610c1301001c5620c1301000000008410200000360812040000032016204001c436081304000d5610813040000000000003000dc2040a304001840388130400000620c1201000003248420100016610c130100016620c13010018461481304001c83140e3000018831501300000000000000300000310d5204001842548130400184620c13010000036081204000c96108130400184360813040000000000003000000000000300184620c1301000d821085301000000000000300184038813040000000000003
  | 6, 7 => 0x2000000000000300184354c130100085610c1301001c42040a3040001e610c1301000d836481304000163608130400188314c13010018c4550130000016610c13010000e610813040000000000003001c83150130000184654c130100114621153000001636081304000126310130000000038c42040001e460c53000000000080102000000000000500016620c5300001cc4040a3000000a460c530000000000000030010c6210d300000dc2040a3040001e620c13010000e610c1301000c4620c530400184028c1301
  | 6, 8 => 0x3200620400184038c130100000000841020001e3608130400000000041020000e620c13010001e3608130400016610813040000000040103001d5460c53000001661081304001c4324c83010000000080102001c830406301000c8610c930400184028c13010001e620c5300001d5610c1301001c4604163010019c3150130000108631093000019465501300001c830416301000d82108530100000000841020018c31501300001956108130400000204c420400184620c1301000063608130400000000841020000000000003
  | 6, 9 => 0x20000636081304000000000000200000320d520400188048c5300001c830416301000d821481304001c83140e300000dd6108130400016610c130100184620c130100195620c130100118620c530000000604c8204000000008410200000038c82040001e610c13010019461081304000dc2040a30400118654c530000000000000030000021016201
  | 7, 0 => 0xa10400000038062010000020416204000003608120400000354d420400000610c1201000001640e20400000610c1201000006310120000000605082000000021085201000000000e104000000640e200000003240620100000460c520000000460c52000000016412200000000640a201000003608120400000068c1201000003200620100000610c1201000006310120000000000000010000045514200000000000000200000620c5201000000640e2040000000000004000001545420100000610c12010000003806204
  | 7, 1 => 0x38062040000000000003000000000000200000620c52000000063101200000004041620000000310c520100000000c4104000002600e20400000460c520000000620c120100000000000030000000000002000002040620400000000000020000000000003000003608120400000324c12010000036081204000000000000600000604c820400000320c12010000030406201000000380620400000354d420100000650c1201000003100a20100000038c92010000062101200000000640a20100000604c82040000036481204
  | 7, 2 => 0x610812040000036081204000000281620400000000000020000021406204000000000000200000620c1201000000000000200000000000030000002816204000006050c200000000000000100000620c52000000063101200000000180a20100000000000030000000000002000006108120400000621012000000000000006000000388120400000620c12010000000000002000000000000400000000000060000006514200000000001610400000614c82000000003816204000000000000200000038c120100000620c5204
  | 7, 3 => 0x620d520400000310c520400000610d520100000620c520000000620c52010000000084101000000000000300000620c1201000000640a2000000000000001000000000a10100000064062040000031016201000000000000300000610c1201000002140e204000000000000200000068c52000000000000000000000640620400000620c12010000000000002000003040a2010000036085204000006108120400000620c5204000000000000200000610c920100000610c1201000000388120400000354d4204000000380a201
  | 7, 4 => 0x2000000640a20100000000000040000060484204000000000000200000038542040000000000001000000380a200000003608120400000310c520400000038c920400000064062010000001855201000000281620100000620c1201000003608120400000000c81010000000000001000000688120400000654c52000000000084101000002540620400000621012000000000000004000006310120000000068c1201000000640620400000354d42000000032406204000000000000600000655012000000036085201
  | 7, 5 => 0x6108120400000038c8204000006150c2000000003901200000003608520100000614c120100000460c520000000620c52000000000000003000000651420000000154c12010000061081204000000640e2040000003812200000006211520000000610c12010000000004102000000000a104000000000a104000000180e20400000038552010000000000001000000640e204000000640e204000000000000100000620c5200000003200620400000354d420100000610c120100000000000040000000000004000002540e204
  | 7, 6 => 0x63101200000003140a201000000000e1010000000000001000004540e2000000000000002000004350c200000000000000300000610c120100000460c520000000000061010000000000006000000640a201000003540e204000002040620400000018c120100000620c12010000000000001000000000000400000620c52000000036081204000006540e204000000000000400000610d5204000000180e201000000640e204000002148120400000000000030000000000004000000000000200000360812040000035406204
  | 7, 7 => 0x3140e200000001640a20000000631012000000060416200000000000000400000610c9204000000188120400000620c120100000048162000000000000003000003608120400000164d420000000620c520000000254812040000062101200000002045420400000000c81040000000000002000003248120400000360812040000003816200000000000000200000000000030000002816200000001640e2040000000000003000000000000400000621012000000000000006000000388120400000038c12010000060416201
  | 7, 8 => 0x3141620100000620c1201000004541620000000620c5201000003548120400000038062040000000000002000000000410200000624c120100000620c120100000620c520000000631152000000000000002000004040a20000000604c82040000000000001000000388120400000000841010000006406201000000688120400000651012000000002816201000006041620000000460c5200000003100a20400000460c52000000000000006000001640a20000000620c5204000000688120400000404162000000061481204
  | 7, 9 => 0x620c520100000000000040000036081204000000000000300000610812040000016412200000003140a2040000061081204000000180a20400000620d52010000065101200000000640e20000000000000030000000000004000000640a20100000000000020000002806204000000000e104000001641220000000620d520400000621012000000000000002000003608120400000610c120100000620c520000000068c120100000354d4204000000000610400000421092000000004901200000003608120400000000c4104
  | 7, 10 => 0x360812040000000000004000006108120400000310c8204000006041620100000028552040000000000004000003101620400000620c520000000000000030000061081204000000380a20400000610d520400000610c12010000031416200000000000000300000028c12010000000000004000000640a201000000281620400000354d4201000000280e20400000610d520400000610812040000061081204000000000000200000610812040000000000001000000000410200000631012000000015454204000000640a201
  | 7, 11 => 0x610c120100000621012000000003881204000006310120000000610c120100000058062040000031501200000000000000300000000000040000003894204000000000000200000610c120100000620d52040000002806201000000008410100000324c820100000324c820400000310c1201000000000000300000604842040000036085201000000000000300000620c52000000036081204000000189420400000620c120100000604c420100000000000020000045514200000003100e20100000000000030000006406204
  | 7, 12 => 0x2140a2010000000006101000002549420400000210852010000021016201000000381620400000068c5200000000640e204000002040a204000000649420400000460c92000000030416201000006108120400000620d520400000000000030000003816204000006050820000000064d420100000028c12010000006494204000006500e20400000610c1201000006210d2000000000000003000000000000600000620c120100000000841020000031416204000000281620100000000000020000001816204000000280e201
  | 7, 13 => 0x640a20100000310c5204000006510120000000620c5200000000640620400000000000060000061081204000000640e20400000254942000000000000002000006210120000000620d5201000006548120400000354d420000000000161040000000000002000006108120400000610812040000000000002000000000000400000460c52000000000000002000000640620400000610c12010000063101200000001541620400000604c820100000620c52040000061081204000003540a20100000000000020000006406204
  | 7, 14 => 0x6108120400000610c1201000000640e204000004040a200000000000000400000604c8204000000000000300000604c4201000000381220000000621152000000000000001000000480a20000000254942010000000000002000000000e10400000620c5200000000000e101000000640e204000001649420400000620c120100000650c12010000000084101000000000000200000310c520400000320c920000000310c82010000006406201000000640e204000000640e204000000380a200000000000000600000460c5200
  | 7, 15 => 0x314062010000000000003000004350c2000000000084102000004540a200000000380a20100000610d520100000604162010000000016104000000000000600000610d52010000000000001000000688120400000000000020000000000001000000490120000000610d520400000460c520000000610c120100000204162040000035416201000006108120400000000d410400000214162010000002806201000002041620400000360952010000063101200000000000000400000324c8204000000000610400000620c1201
  | 7, 16 => 0x314c120100000620c520000000620c5200000001600e204000000000000300000604c82010000061081204000004550120000000610812040000000000002000006048420400000038c5201000000000000300000460c520000000000000030000000000003000006050c200000004541220000000028162000000002816204000002549420400000631012000000036081204000000000000300000064d42010000062101200000006508120400000460c9200000000000000300000028c1201000000000000100000620c1201
  | 7, 17 => 0x360852040000000000003000003600620400000631092000000000000000000001640a2000000061081204000003140e200000003608520400000610c920400000354d42010000036081204000000000000200000028162010000000000001000003140a200000002640e20400000610c92010000062101200000000481620000000000c41040000000000004000000640a20000000324c820100000610c920400000460c52000000002806204000003608120400000164d42000000021085204000006108120400000000c8101
  | 7, 18 => 0x6041620100000610c12010000003816201000003100e20400000610c1201000003150120000000324c8204000000000a101000000000000300000620c520000000620c120100000610c120100000621012000000006406201000000000000300000610c1201000000690120000000048c520000000620d520400000610c120100000621012000000000000003000006108120400000620c1201000000000000200000604c4201000006310120000000460c520000000620c1201000000280e20400000610d52040000001816201
  | 7, 19 => 0x3040620100000210162040000001816204000000380620400000610812040000062101200000003240a201000003600a201000000004010300000000c410400000454c520000000000000020000000000001000000640a201000000000000600000314062040000002806201000000640e204000002108520400000324c820400000620c12010000016412200000004551420000000620d520100000154542040000042109200000000280e2040000000000006000000640e200000003041620100000254942010000000000004
  | 7, 20 => 0x61081204000000688120400000064062040000000080102000002100e2010000000000006000002040a20400000460c5200000000000000200000650c120100000038c12010000003816204000000008010200000604c420100000028c120100000018552040000000000002000000280e20400000064942040000000000003000003608520400000310c52010000031416200000000000000200000000c810100000038c5204000000280e20100000610d52010000003806204000000000000300000254942040000063115200
  | 7, 21 => 0x100000310c52040000032016201000002140a20400000164d42010000001816201000000000000000000064d4201000002108520400000310c820400000360812040000036081204000006108120400000620c12010000000000006000000000a1010000000000001000000381620400000620c1201000006108120400000324c820100000460c5200000000690120000000610c92040000000000002000003108120400000620c1201000000385520400000210c120100000614c82000000000000004000001600a201
  | 7, 22 => 0x3816204000003148120400000620c5204000002040620400000604162010000015454204000000000000300000354062010000061081204000002140620100000460c5200000000640a20000000038162010000036081204000002040620400000620c520000000000c8104000000688120400000460c920000000604c82010000000000003000003608120400000610c1201000006210d2000000000000001000000640e20400000654c120100000360812040000036081204000000008010200000324162010000062101200
  | 7, 23 => 0x400000000000020000006406201000003608520100000354c120100000214c120100000254942000000000000006000002540a204000000285420400000610c1201000000388120400000631012000000000084102000003540e20100000610c9201000003240a204000002140e2010000025494204000001640e20100000460c5200000002041620400000000c810100000038812040000015454201000000640e20400000000c410400000068c12010000006494204000000000000200000000000030000030416201
  | 7, 24 => 0x610c12010000062101200000002640e204000000480a20000000310c520100000650c1201000000280e20400000620c12010000000000004000002141620400000610c12010000000000004000000000000300000000000030000000000004000000000000200000620c120100000354d4204000006108120400000320c920000000620c1201000002549420100000310c5201000006310120000000028162010000000000002000000000000200000000000010000002806204000000285520100000000000030000020455204
  | 7, 25 => 0x28c120100000631012000000036081204000003608120400000000000040000000000002000003608520400000000061040000060416200000000280e20100000000c810400000210852010000000000006000006210120000000620c5200000000000000400000610c920400000000000010000000000003000003608120400000000c8104000003540a20400000610c120100000604162000000000000004000006150c200000000000000100000000000040000002806201000000000a1040000015454201000003600a204
  | 7, 26 => 0x1640e2040000000000002000002640e20400000610c120100000038c120100000460c5200000000000000200000324c8201000001545420400000000000030000003816200000000000e10100000620d520100000000c810100000610812040000000040103000000181620400000000000040000062115200000001541620100000610c1201000006108120400000604842040000000000002000003040620100000254162040000060484204000003608120400000324c820400000324162040000003806201000002040a204
  | 7, 27 => 0x1000002100e204000000380620400000000000020000063109200000003608520100000620c12010000035416204000000000000200000610c120100000000000060000006406204000000640a20000000610c92010000000000006000003140a200000001640a200000002040a2040000036081204000000181620100000210852040000062101200000000000000200000000c810400000460c5200000006108120400000038162040000000000004000000649420400000620c520000000320162040000000000001
  | 7, 28 => 0x1610400000000000040000000006104000000640e200000000380a20400000000000030000020416204000003041620100000620c120100000604162010000003901200000006108120400000048c52000000063101200000006311520000000038162010000000000003
  | 8, 0 => 0xe1040000000085104000000000e100000000008410100000000551040000000000000000000000000000000000c510000000000000030000000000004000000000a101000000001610400000000551040000000006104000000000e104000000000a104000000000000300000000d51040000000000001000000000610400000000061040000000081104000000000000200000000c810400000000d51040000000095101000000000e10400000001141000000000000004000000000000400000000061040000000081104
  | 8, 1 => 0x12100000000000e100000000000000000000000841040000000016100000000001610100000000061040000000095104000000000000300000000c9101000000000a10400000000161010000000108100000000010110000000000000010000000000004000000000e1040000000016101000000000610400000000c510000000000c81040000000084101000000000e10400000000851040000000016104000000008510100000000d410100000000c1101000000001210000000000c8104000000000e1040000000016104
  | 8, 2 => 0x100000000c910100000000000020000000000001000000000610400000000c910400000000d510000000000811040000000081104000000000e101000000010c1000000000000006000000000a1010000000085104000000000a104000000000000200000000000000000000081104000000000a100000000000000600000000c410400000000161010000000084104000000001610400000000d4104000000000000300000000c4104000000010910000000001011000000000000002000000000a101000000000e104
  | 8, 3 => 0x610100000000161000000000055101000000011510000000001011000000000094104000000001610000000000c810100000000c910400000000000020000000000006000000000610100000000d5104000000011410000000000121000000000094104000000000e10400000000000040000000084104000000000000300000000d4101000000001610400000000841040000000084101000000000a104000000001610000000000c9104000000009510100000000c1101000000000a10000000000811040000000006104
  | 8, 4 => 0x5510100000000000030000000006104000000000e1040000000006101000000000a1040000000000001000000000000400000000d51010000000000004000000009410000000000c11010000000016101000000000a101000000000a1040000000000004000000010c1000000000016104000000001210000000000c9100000000000e101000000001610400000000d5104000000000e1040000000000004000000000a10100000000951000000000081104000000000a100000000001610100000000d4101000000000a104
  | 8, 5 => 0x5510400000000c51040000000000003000000000e100000000010810000000000c91040000000000004000000000e1010000000016104000000000000200000000c510000000000c5100000000008110400000000c1101000000000610100000000c9100000000000e10400000000000000000000000006000000011510000000000c81010000000000004000000000e101000000008510100000000c810400000000000060000000000001000000000a1040000000000001000000000000200000000000020000000016104
  | 8, 6 => 0xe101000000000000300000000c8100000000000e104000000009510000000000c8104000000000a10100000000c4101000000000e104000000008510400000000d51000000000000000000000010d100000000000a101000000000000300000000c51000000000095104000000005510400000000161010000000006104000000000e1000000000081104000000000000400000000061040000000000006000000000000600000000c5104000000000000200000000d5104000000000a10100000000161010000000006101
  | 8, 7 => 0x200000000d4101000000000000100000000161000000000000000000000000e10000000000c8101000000000610100000000841010000000006104000000001610000000001011000000000000002000000000000200000000c110100000000d5101000000000e1000000000012100000000000e1010000000081104000000000e104000000000000200000000c9101000000000000300000000d4104000000000a10400000000d4100000000000e1040000000095101000000000a100000000000a1010000000006101
  | 8, 8 => 0xe104000000000a10000000000c5101000000000a101000000000a1040000000081104000000000000300000000c9104000000000a104000000008110400000000061040000000000002000000000000200000000161010000000000004000000005410400000000c11010000000000004000000001610100000000c81010000000054104000000000e101000000008510100000000000000000000016100000000000e1040000000000004000000000e10000000000c4104000000010c10000000000941010000000055101
  | 8, 9 => 0x1000000000000600000000c410100000000c110100000000c810100000000951040000000000004000000000a100000000000610100000000c81000000000006104000000000000600000000c1101000000000e1010000000101100000000000e10100000000c41010000000000004000000001210000000000c510000000001091000000000000000000000009410400000000161000000000000001000000000610100000000d4100000000000e100000000000000200000000c4101000000000e1040000000084104
  | 8, 10 => 0x200000000000030000000054104000000000e100000000000610400000000161000000000000001000000000a1010000000000002000000009410100000000d5104000000000e101000000000e10400000000000040000000016104000000000000400000000841010000000055101000000000000400000000c11010000000016104000000000e101000000000610400000000161010000000000002000000000a10400000000c510100000000c9101000000000e104000000000a10000000000161010000000000002
  | 8, 11 => 0xc810100000000c8100000000000e1010000000085101000000001610400000000c110100000000000040000000055101000000000a101000000000000000000000941000000000094104000000000e101000000001610400000000c51040000000006101000000000e100000000000000600000000c810400000000c5104000000000e104000000008510400000000d510100000000c510000000000161040000000000003000000000a101000000000000100000000c810400000000d510100000000061010000000055104
  | 8, 12 => 0x1210000000000000030000000000001000000000000600000000000030000000054101000000001610100000000c510100000000000010000000000006000000000e1000000000108100000000000a1000000000016100000000009510100000000c41040000000006101000000008110400000000161010000000016100000000010d100000000000a1010000000054101000000000e100000000000a1040000000094101000000008110400000000c1101000000000a1010000000081104000000000a1040000000115100
  | 8, 13 => 0x114100000000000000000000000c1101000000000e1010000000000004000000001210000000000c91010000000094104000000001610100000001011000000000016104000000000e1010000000000003000000010110000000000161040000000006104000000005410400000000541040000000012100000000008410400000000061040000000006101000000000e1010000000000006000000010110000000000d5100000000000610100000000c910400000000c41010000000081104000000000a1000000000016100
  | 8, 14 => 0x6104000000000a1010000000000002000000000000200000000000020000000055104000000005410100000000000020000000000001000000000000100000000c5100000000000000200000000061040000000101100000000000a104000000001210000000000000020000000016100000000000a10400000000000060000000000000000000001610000000000c41040000000094101000000000a104000000000a104000000000a10000000000841010000000006104000000001610100000000c1101000000000a104
  | 8, 15 => 0x161040000000000003000000000a10000000000000000000000000004000000000000600000000161040000000016104000000011510000000000c5104000000000e1040000000000003000000000a100000000000000600000000161040000000012100000000000a101000000000e1040000000000006000000000000200000000000060000000000003000000000000100000000000040000000006104000000000a104000000000000400000000c51000000000016101000000000000000000000000000000000000002
  | 8, 16 => 0x81104000000000a10000000000000040000000000001000000000000200000000061010000000115100000000000000300000000d4104000000000000200000000c510100000000161040000000094104000000000000600000000000060000000000001000000008510100000000000010000000095104000000000e100000000000a104000000000a10000000000951040000000016104000000000000300000000c510100000000c51000000000000003000000001610400000000d510100000001011000000000012100
  | 8, 17 => 0x1011000000000006104000000000a104000000000000600000000161000000000016104000000001210000000000c1101000000000a101000000000e1010000000101100000000005410400000000000020000000016101000000000000000000000c510000000000c1101000000010c100000000000a100000000001210000000000c9100000000000e101000000000610100000000811040000000095100000000000a1010000000006104000000000e1000000000000004000000000a10100000000d41040000000006101
  | 8, 18 => 0x20000000012100000000000e104000000000a1040000000000002000000009410000000000c110100000001091000000000095104000000000e10100000000c410400000000c510400000000000060000000016100000000000a10000000000c1101000000000e104000000010810000000000161010000000000006000000000e101000000000e104000000000e1040000000006101000000000000100000000000000000000006104000000000e1000000000085104000000000a10400000000541010000000006101
  | 8, 19 => 0xc91000000000000001000000000a101000000000000300000000d4100000000000e10000000000d4104000000000a10100000000c51000000000095100000000000610100000000c81000000000016104000000001210000000000000010000000000002000000001610100000000c4104000000000000300000000d510000000001011000000000000002000000010d100000000000a10400000000c5100
  | 9, 0 => 0x4000000000000100000000000040000000000000000000000000100000000000040000000000004000000000000400000000000010000000000000000000000000100000000000000000000000004000000000000400000000000040000000000004000000000000400000000000040000000000004000000000000000000000000010000000000001000000000000400000000000000000000000001000000000000000000000000010000000000000000000000000400000000000040000000000000
  | 9, 1 => 0x10000000000001000000000000000000000000000000000000001000000000000100000000000040000000000004000000000000100000000000040000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 3 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 5 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 6 => checkCutEntry dom_62 roots_62 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 27 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 27 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 193 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 193 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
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
private theorem z7_400 : ∀ i, 400 ≤ i → i < 407 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 400 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 407 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)))))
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
private theorem z8_192 : ∀ i, 192 ≤ i → i < 206 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 192 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 206 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 22 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 22 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920861847807985259987047809024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [16, 14]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109977__k11_aux

theorem PEqualNP.Outside.V_meta_109977__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920861847807985259987047809024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920861847807985259987047809024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109977__k11_aux.upper, PEqualNP.Outside.V_meta_109977__k11_aux.lower⟩
