import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113147__k11_aux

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
def goal_121 : Nat := 0xffffffffaa00aa00ff00000000000000ffffffffaa00aa00ff00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffff0000000fff0000000000000fffffffff0000000fff0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfac0aa00fac0aa00c8c00000c8c00000fac0aa00fac0aa00c8c00000c8c00000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffaa00aa00ff00000088000000ffffffffaa00aa00ff00000088000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffa00aa00fff0000000000000fffffffffa00aa00fff0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffff0c00000fff00000c0c00000fffffffff0c00000fff00000c0c00000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffac0aa00fff00000c8c00000fffffffffac0aa00fff00000c8c00000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_121
def pairsG : List (Nat × Nat) := [(9, 73), (24, 56), (25, 57), (25, 89), (32, 96), (33, 97), (40, 56), (40, 104), (41, 57), (41, 105), (48, 56), (48, 112), (49, 57), (49, 113), (64, 96), (65, 73), (65, 97), (72, 73), (72, 104), (80, 112), (81, 89), (81, 113), (88, 89), (88, 120)]
def r1sG : List Nat := [9, 24, 25, 25, 32, 33, 40, 40, 41, 41, 48, 48, 49, 49, 64, 65, 65, 72, 72, 80, 81, 81, 88, 88]
def r2sG : List Nat := [73, 56, 57, 89, 96, 97, 56, 104, 57, 105, 56, 112, 57, 113, 96, 73, 97, 73, 104, 112, 89, 113, 89, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [89236959737952, 53984807706680, 89168641810505]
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
  | 0, 0 => 0x3ff0f83c0ec603cf31b32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad7ff6f83d4ed697cf73b32dffeab9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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
def pairsG : List (Nat × Nat) := [(20, 52), (24, 56), (28, 60), (28, 92), (32, 96), (36, 52), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 52), (48, 56), (48, 112), (64, 96), (68, 100), (72, 104), (76, 92), (76, 108), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120)]
def r1sG : List Nat := [20, 24, 28, 28, 32, 36, 36, 40, 40, 44, 44, 48, 48, 48, 64, 68, 72, 76, 76, 80, 84, 84, 88, 88]
def r2sG : List Nat := [52, 56, 60, 92, 96, 52, 100, 56, 104, 60, 108, 52, 56, 112, 96, 100, 104, 92, 108, 112, 92, 116, 92, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [83752338076768]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3ff0f8380fc7078e36866dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xadfff7fa3aafd7178e768e6dffe558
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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

namespace S_95
def pairsG : List (Nat × Nat) := [(6, 22), (7, 23), (9, 73), (11, 27), (11, 75), (13, 77), (14, 30), (15, 31), (15, 79), (18, 22), (19, 23), (19, 27), (20, 22), (21, 23), (25, 27), (25, 89), (26, 27), (26, 30), (28, 30), (28, 92), (29, 31), (29, 93), (65, 73), (67, 75), (69, 77), (70, 86), (71, 79), (71, 87), (72, 73), (74, 75), (76, 77), (76, 92), (78, 79), (78, 94), (81, 89), (82, 86), (83, 87), (83, 91), (84, 86), (84, 92), (85, 87), (85, 93), (88, 89), (88, 92), (90, 91), (90, 94)]
def r1sG : List Nat := [6, 7, 9, 11, 11, 13, 14, 15, 15, 18, 19, 19, 20, 21, 25, 25, 26, 26, 28, 28, 29, 29, 65, 67, 69, 70, 71, 71, 72, 74, 76, 76, 78, 78, 81, 82, 83, 83, 84, 84, 85, 85, 88, 88, 90, 90]
def r2sG : List Nat := [22, 23, 73, 27, 75, 77, 30, 31, 79, 22, 23, 27, 22, 23, 27, 89, 27, 30, 30, 92, 31, 93, 73, 75, 77, 86, 79, 87, 73, 75, 77, 92, 79, 94, 89, 86, 87, 91, 86, 92, 87, 93, 89, 92, 91, 94]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [99021784421915, 91385450010139]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff000fff803c03f03fc1fc0f0f3cf0c78f03b2e830fdb0cd037c3b6fbfffffc00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffa28fffb2fea7f5ffc9fcaf6f3cf8df8f17b2e977fdb5cd5f7c7b6fbfffffe88134
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 25, 27)] (by decide +kernel) (by decide +kernel) low_121

namespace S_125
def pairsG : List (Nat × Nat) := [(9, 73), (13, 77), (20, 52), (21, 53), (24, 56), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 96), (33, 97), (36, 52), (36, 100), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (64, 96), (65, 73), (65, 97), (68, 100), (69, 77), (69, 101), (72, 73), (72, 104), (76, 77), (76, 92), (76, 108), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 89), (88, 92), (88, 120)]
def r1sG : List Nat := [9, 13, 20, 21, 24, 25, 25, 28, 28, 29, 29, 32, 33, 36, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 48, 49, 49, 49, 64, 65, 65, 68, 69, 69, 72, 72, 76, 76, 76, 80, 81, 81, 84, 84, 85, 85, 88, 88, 88]
def r2sG : List Nat := [73, 77, 52, 53, 56, 57, 89, 60, 92, 61, 93, 96, 97, 52, 100, 53, 101, 56, 104, 57, 105, 60, 108, 61, 109, 52, 56, 112, 53, 57, 113, 96, 73, 97, 100, 77, 101, 73, 104, 77, 92, 108, 112, 89, 113, 92, 116, 93, 117, 89, 92, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [96882402811996, 93653043011636, 54002054673464, 41047492741472, 54002106251316, 76060401623113, 83688196169820, 93583868256585, 96951577894968, 54242624430132]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 85
  | 7 => 36
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe4426ebc
  | 5, 0 => 0xe584ec83e05787cfdd234e1ccf593ca5c5962462009c75d2
  | 6, 0 => 0xb1657212b0f9ce72ab927ca7ab643628aa2f3cf5a8e289bea418ba4d9d952cbd9aceb855959baac090afef778c700fe18b63455085f13fbb8562927681c1113881aa9b9181a30468812d86d27df7bdbe7d6910797a9f80fe79d3d5817330ab09731587a7731430b77151dd386fd08d8f6f868d206e867880668cf683663b838f6478d98762fb93fc5b719aa55ae2ed6057f7917056afb06e500a0f0c45c5aa0344bcb20b4406d36a43459c033fe498da3e8d54623cc3300e3c5dacc63beb15943b42634e3ab3b60939449ceb34ca3c1f34311f752c07dfb32bfbe48723d79c13230fc9072253daa82184be2c1a3d0cf51835ab3a0c33af110a89ffb000cc62f9
  | 6, 1 => 0xfa0dd59ef67356c6f4efec1bf391662bf23c4207eb97e42ee269e89ce04a872ddad52ea2d7d784a2d7ca5fdad61221bdd09bba6ccf57856ece189fc0cc8fa5d9c911c115c54e5d6bbdc46414bd54db6eb5cae217
  | 7, 0 => 0xfe062aa8f36265a2f2c48082f0d71c25f0619e8fe15f7ebed61221bdce189fc0cdd223a0cccb0285c3e03a50bcf88b7eb31c75feab927ca7a916c3b2a3933c6a90b8d5e98b6345508b1f343282fe92577f48a6dc73bf584e7330ab097225d74b68cbee9b66f7d17c62c57de85c5491135588ceb150560ced4962669d459f7b62328aca9e3012a4f71a9e14f313fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccc0000000000033003300330033003300330033003300c0c00000c0c00000c0c00000c0c000022222222222222222222222222222222cccccccc00000000cccccccc000000033000000330000003300000033000000c8c08800c8c08800c8c08800c8c088033333333333333330000000000000000
  | 0, 1 => 0x8888888888888888cccccccccccccccf3330000333300003333000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33300000303000003330000030300000cccc0000cccc0000cccc0000cccc00032322222323222223030000030300000880088008800880088008800880088033003300330033003300000033000000
  | 0, 2 => 0xcccccccc88888888cccccccc8888888b3333333333333333300330033003300cc00cc00cc00cc00000000000000000000000000000000033333333333333334444444444444444444444444444444733333333333000033330000333300000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0e2222222222222220000000000000000
  | 0, 3 => 0x88888888000000008888888b3333333222222222222222222222222cccccccc88008800cccccccc880088033333333330033000000000000000000cccccccccccccccccccccccc00000003333333300000000000000000000000088cc88cc88cc88cc88cc88cc88cc88cc0330033003300330033003300330033
  | 0, 4 => 0xcccccccccccc0000cccccccccccc00033330000000000003333000000000000cccc0000c0c00000cccc0000c0c0000303033333030333330303333303033330000cccc0000cccc0000cccc0000cccd1001100110011001100110011001100cc008800cc008800cc008800cc0088000000000333333330000000033333333
  | 0, 5 => 0x4444444400000000444444473333333330033003333333333003300cc00cc0000000000cc00cc00000000033303330303030303330333030303030cccccccccccccccccccc0000cccc00033333333222222220000000000000000cccc0000cc000000cccc0000cc0000033333333222222223333333300000000
  | 0, 6 => 0xcccc0000cccc000000000000000000033332222222222223333222222222222cccccc00cccccc00cccccc00cccccc033333333330033003300330033003300cc00cc0088008800cc00cc00880088033003300330033003300330000000000444444444444444400000000000000033300000333000003330000033300000
  | 0, 7 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c33333333333333332222222222222222ccccccccc0c0c0c0ccccccccc0c0c0c33303330333033303330333033303330c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cb3223322222222223322332222222222ccccccccc0c0c0c0c0c0c0c0c0c0c0c03030000030300000303000003030000
  | 0, 8 => 0x33223322332233223322332233223322cccc8888cccc8888cccc8888cccc888b3333333333333333030303030303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6080804
  | 5, 0, 0 => 0x18b0c04028318182005062c30a00a0c105120141880a1002870c142005
  | 6, 0, 0 => 0xc584226003002e0c58d3001801d062c30d00c0018b10342006000c5861a10e300362c30d086980031634c9800c0018b1a600106005c18b0c440300062cb0d085580030c0828400c00a0316186936000c9061a100300062c3110041800f062c30d00c0018e0c342006
  | 6, 0, 1 => 0xc5861a640300062c30922018014062c30422c00a17062c30d6000c324088c0300069430d08018003161829300c0018b0c902006000c30d268c0300280c5861a41800316186a200c0018b42342006000c5821a24030016186934001800b0c3501f00c0018b0c34f006
  | 6, 0, 2 => 0xc5ac0c100300069830508018003561828400c0058608450006005c5861a800300062c68930018003161828020c00b8316186806005018b1a10c300062c30d00a98003521868400c005870c34200600a018b0c34030006186a30041800b0c3500020c013a60c342006
  | 6, 0, 3 => 0xc5b41a100300062c3331a018014062c30d08c0018b64342006000c5861a018b00062c28430018003601868400c0018d08611806005018b0c344b00163421840018017062c30500c0018b0c357806000c58d0860030006182114601801706186a300c0170b5a342006
  | 6, 0, 4 => 0x2c30508800300062c313220180061a111a000c0018b0ce42006000c58608e0030006ac30d08dd80030c3422300c0018b0c144806000db0b0c3403001618684400180036a0868400c00a0316182846000c30d128c0300280c30d088d800b0c344a000c00a0b0c342206
  | 6, 0, 5 => 0x18b1a4cc006000c5ba0c340317062c30d0055c0030c1422300c00794062c30d6
  | 7, 0, 0 => 0x62c30d7c100380062c30422018017062c30d00cf418b0c342007062c30d0800d38316f030d0801c18b0c3422300e0018b0c340106360c5861a100397062c30d0801c18b0c342006ee0c5861a100157000c5861a4c0303161968d0801c18b0cec68400eb818b0c342007
  | 7, 0, 1 => 0x6ac5861a100380062c305080180030c3422300c005861a11000606d45861a10038316186843001c003161868400c5018b0c342007000c5861a240300280c5861a11818b0d0068400e0df8b0c342007062c3021a100380062c6843001818b0c3422000e9c18b0c342007
  | 7, 0, 2 => 0x62e1061a100383165830d0801c1c1161868400e0c5a60c342007
  | 8, 0, 0 => 0x18b0c342006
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
  | 0, 0 => 0x7e000000e03e001fe07f31e0000000078c1981b7199966b000007ffff800e0000000007f01e000019807effffff80000000
  | 0, 1 => 0x1981b7fffffffffc007e0000001e39c01e1e78e1e0000000078cffc007e0007fc1f81b0000078c0000001980663e03e0000007f0
  | 0, 2 => 0x1981b7ffffe6bfffff81fe07f3e03e000000000000007fffffffe67e48e666994ffc007e0007fce1c63fe1e18711981b00000000
  | 0, 3 => 0x1981b0000066b1981b7199966b000007ffffe63e03e000000000ffffffffff80000000000000001fc1fff99fe6f1fc1ffe01f80c
  | 0, 4 => 0xffc007ffffffc000007e0000001e0007e00078c1e3ff81ffff8f003ff81fff803e03e000660190e0000019807f3fffff800007ff
  | 0, 5 => 0xe67e480000194e03e07ffffff30000001fe00001e39c01ffe78effffffe0007fc1981b00000000e00007e0007f01981b7ffff800
  | 0, 6 => 0xffc00000000001981b7f99966bfffe07ffe07ffe03e001fe07f30000001fe0663e03e001fe0000e67e480000000fe000000007fc
  | 0, 7 => 0xfff9c7fe1e7feffffff199966b1e39c7fffff8efe3fc01ffe7ff1fb9f71f9f7ef1981b71ff966b1e39c01e1e78ee1c007e000070
  | 0, 8 => 0xf9bfb71ff97fbffc1b7f9997fffffff81e1e78e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x95656fffffabceabe925fe07f35e10012a0a78c398bb7199966b95656fffffabcea90024aa07f07e9a933b8a7effffffc9555d43
  | 0, 1 => 0x398bb77bbb6ffffd007eaaa7fc5e39c13e1e78ede10036aaa7bcffd007eaaa7fc7f9bb53b1b7cf288a921980663eabe925fe07f3
  | 0, 2 => 0xbdefffffffefffffffedff5ff3eabe9015405430000036aaa2bcc67448e666994fff56fffffffca1c63ec1e1871398bb41111443
  | 0, 3 => 0x288a900000443bdefff9ddde6bbdefffffffefffffffc9555d43fffffffffffff95656c95558003dcbffb99fe6f15416da01f80c
  | 0, 4 => 0xfff56fffffffc954007eaaa2bcdf5007eaaa7bc5e3ff93f5ff8f002ff81555803c234004660190ea9a925ba07f36a9a900000543
  | 0, 5 => 0x4210000000100fffffffffffff8024025fe02b0de3dc37ffe7befffffffffffffbdeffc9555c43ffd007eaaa7fcbdefffffffeff
  | 0, 6 => 0xffd0048000540bdcbb7fbbb6fffffe97ffea7fffffffedff5ff3a8ae925fe06f3eabe925fe07f3c674488444900fe90036aaa7fc
  | 0, 7 => 0xfff9c7febe7feffffff9dddf6bdf7deffffffbefebfd37ffe7ff7fbbf73f9f7efb9afb75ff96fbdf7dedbf5ff8ea1c006c0a0070
  | 0, 8 => 0xfbbfb75ff97fbffdbb7fbbb7fffffffdbf5ffcf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 38
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf28f2bdae637040ae15f7ebed5ff1043c3e03a50c3c59946c0fceff2bff9652cb71e4c67b598b56bb31c75feabdaa9219ff5a5989cc79a9796a7afdc954d41447e417bfd7d9a8d12746d3b2273bf584e6f59a2026accefa66307640c5c54911353a46f214feaa6fa36bfb7fc345f24ad328aca9e322547563178ef1d251607302034d4b712a98a23111bbd090656eec804b6b3e704958a0f
  | 7, 0 => 0xd19c27b9bdf274119b78a8689041d7e28bf79fb687b8ef6b5d899d493979f2f72b929a8119fc30e90fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x31784c3
  | 6, 1 => 0x18
  | 7, 0 => 0x316
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 85 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 85 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 36 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 36 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(6, 22), (14, 30), (18, 22), (20, 22), (20, 52), (24, 56), (26, 30), (26, 58), (28, 30), (28, 60), (28, 92), (32, 96), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (64, 96), (66, 98), (68, 100), (70, 86), (70, 102), (72, 104), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 112), (82, 86), (82, 114), (84, 86), (84, 92), (84, 116), (88, 92), (88, 120), (90, 94), (90, 122)]
def r1sG : List Nat := [6, 14, 18, 20, 20, 24, 26, 26, 28, 28, 28, 32, 34, 36, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 48, 50, 50, 50, 64, 66, 68, 70, 70, 72, 74, 76, 76, 78, 78, 80, 82, 82, 84, 84, 84, 88, 88, 90, 90]
def r2sG : List Nat := [22, 30, 22, 22, 52, 56, 30, 58, 30, 60, 92, 96, 98, 52, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 52, 56, 112, 54, 58, 114, 96, 98, 100, 86, 102, 104, 106, 92, 108, 94, 110, 112, 86, 114, 86, 92, 116, 92, 120, 94, 122]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [92480078372956, 30985204162612, 92575238723124, 99154930046522, 83752338076768, 31173712961628, 92746366326364, 31122106245212, 55363543785528, 55097356466228, 92557855318068]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 19
  | 6 => 117
  | 7 => 42
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3c1f39cb
  | 5, 0 => 0xdbe03eb9db784c42d3661617c3ac09e0b8fd33bbb3084a2ba757f69b930c76177b06c8a8680b04bf65ec214064804781573827a2446d4340405cb6cb2d629a3123a0e7130a5dbef50a3ef762
  | 6, 0 => 0x8870eb7688224fa4870511b786a2d2a28329b9df82877e708091dd527ebd19ab7829dace77c76deb74fd958272d879517220ee19721a0e6b66e4770a6554d61063b46ff863a15aab62e1810160b214fe5e9aa0925de93095572f81a655c3a7e75204903b4f3ab7d24f1910f24900c2cb47d0e34d46c0ecab45a37942449e8a5c3e29456d365b989035b0a3a634efbed1345918ca3391c0273238b51c3225e668321fc6b131a0173131349e7b2f2285752d59dd0c2cc3c19829f9e92f2863fb7d24ddc689233de51b20b6c2f51f376cbd1e7f40b417bcb80917564313154a00fa1498809610cc2e1b0e0255b20b71c0cb0b71a2b90794ed70062913b10114de3f
  | 6, 1 => 0xfdfd1678fba11f5bfb8257c8fb022fcefaa842a3f8bc6304f8b87f5ff77c9c79f14685faef1d8f74eed5a2e6eb478e99e630d416e20582fbe1c87bdce1b66decdd1fa5e3d935c62ed7e49649d53f521ed13923f7cf097fc5cd239f1fccbbaca8c9dcc0d1c4481111b9965a73b82a80b4b6213bcdb4ef6a46b07a5041affe837bae5a0ed7ade52d54adb1ba19ac45e05aabe7c392a91deb29a7c69533a757f69ba44baa91a419e3219cefd9f0989b570196551587941b81309406effe93a27af19151a8c790e8d0e190c14e0790a725958d5c9d22
  | 7, 0 => 0xffa47019fb022fceef1d8f74dd5a9d66d37497c9d208be0ace630649ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38ade52d54a95904f9a6db65159f0900429eb586be9ea5623e989b57019629d1cc91edaff88ed503768a8e20287d93125077c76deb74fd9582743552236b3ea21163fab46e635d6ed14900c2cb45cf79b544996c48407e18383b20f4e134e3af23313480692cdfff6127880699183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa0000000014155554141555541415555414155556222222222222222222222222222222200000000555555550000000055555555aaaaaaaa80800000aaaaaaaa8080000154000001540000015400000154000002828000028280000282800002828000055555555555555550000000000000000
  | 0, 1 => 0x8080808080808080808080808080808155555554000000015554000000000002aaa8000222200002aaa80002222000050505050505050505050505050505050aaaaaaaa88888888aaaaaaaa8888888955540001555400015554000155540002a802a802a802a802a802a802a802a8055005500550055005500000055000000
  | 0, 2 => 0xaaa00000aaa00000aaa00000aaa0000140014001400140014001400140014002222000022220000222200002222000000555555005555550055555500555555a0a0a000a0a0a000a0a0a000a0a0a00154014001540140015401400154014002aa80000282800002aa800002828000011111111111111111111111111111111
  | 0, 3 => 0x888888880000000088888889540155555401555554015555540155568282aaaa8282aaaa8282aaaa8282aaa80005555000055550000555500005555aaaaaaaaaaaaaaaaaaaaaaaa0000000155555554000000000000000000000002020000020200000202000002020000000000000000000005555555555555555
  | 0, 4 => 0x22222222000000002222222214141414141414141414141414141416aaaaaaaaaaaaaaaaaaa80002aaa800055550000555500000000000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa111115555111155551111555511115556a8022002a8022002a8022002a80220000550055005500550055005500550055
  | 0, 5 => 0xaa00aa00aa00aa000000000000000001551155111111111155115511111111122a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2d5005500500050005500550050005000aaaa888888888888aaaa88888888888941414141010101014141414101010102828202028282020282820202828202055005500550055005500550000000000
  | 0, 6 => 0xaa88aa88aa88aa88888888888888888955555401555554015555540155555402828282828280000282828282828000055555555444400005555555544440000aaaaaaaaa0a0a0a0000000000000000155540001414000015554000141400000808080808080808080808080808080855555555555555555500550055005500
  | 0, 7 => 0x2222000022220000222200002222000155555555414141414141414141414142828282828282828282800002828000055555555505050505555555550505050a0a0a0a000000000a0a0a0a00000000155555555010101015555555501010102aaaaaaaaaaa8000000000000000000055555050555550505555505055555050
  | 0, 8 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa000155540000000000015554000000000002a802a802a8000002a802a802a80000055555555550055005555555555005500aa00aa0000000000aa00aa000000000014140000141400001414000014140002a2a2a2a222222222a2a2a2a2222222255555555555500005555000055550000
  | 0, 9 => 0xaaaaaaaaaa00aa00000000000000000155555555111111111111111111111112aaaaaaaaa802a802a802a802a802a8055505550505050505550555050505050aaa0aaa0aa00aa00aaa0aaa0aa00aa0001540000015400000154000001540002aaaaaaaaaaaaaaaa82828282828282850505050505050500000000000000000
  | 0, 10 => 0xaaaaaaaaaaaaaaaa888888888888888955551111555511115555111155551112a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a55445544554455445544554455445544
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6080804
  | 5, 0, 0 => 0xe0809500a1c0852801438226140287040428050e4808500a1c8890a01438d12040287040480050e0808f00a384810a01438d0430028b0e080805062848100a1c4010a0143820a18028202142005
  | 5, 0, 1 => 0x1c10132014c0704042a872e582805
  | 6, 0, 0 => 0x143848c0a018c07123029c60e9448c0a91838a465828060e2848c4401838a423028060e28615400185091810f8060e28f0c0a01858a12302006161c502180183893a14e0060e2461538018c0714246106301c509183d8d8a123029a6
  | 6, 0, 1 => 0xeac50918018509184020060e2868918018509183c20060e2848c5401838a043080060e284a90a01838a043078060e2940c0a018587142408060e2849d0a018c0714302a060e2848c4e0185090a9820060e281054c01839712302806
  | 6, 0, 2 => 0x681c5091801838a12302b36161c5094c01838a243028060ec848c0a01850c0a8020060e284812001838a12047806123029c080183821814e0060e2848c62018c07142460560e2980c0abd838a5c2460060e284ad4c01838a58302806
  | 6, 0, 3 => 0xe284904c0185871230e0060e2848f4c01838a1814a00678284bb0a019d07142460060e2848c0ae5838a021500060ee04810a018509181420060e2810c0a0183890214e0060e2848c6e0183b6043028060e284b50a018c0714246156
  | 6, 0, 4 => 0x301c5021815838a12161006001c1010a01438a124c28060e242a63801838a130460060e284810a0183a512042806142461508018587143100060f0048c0a01838a0430a8060e2848c7e01838a12f828060e2848c5a01838a12f42806
  | 6, 0, 5 => 0xe284c90b21838a1204c806301c5090215838a121530060f184810a01838a184100060e2860f4001a3c6123028060e284812a01838a8a3028060e282a64001a20a86302806161c509180183891840e0060e2460f38018c0a12302846
  | 6, 0, 6 => 0xe246223801838a040428060e2848c9c01838a103028060e246053801839e1814e0060e2a68c0a01838a12553006302c38a1231838a982428060e2a58c0a018382180428060e241010a018502181420060e302a03801838a18165006
  | 6, 0, 7 => 0xc0714242a660e284850c018509021420060e286054001838a12302cf6
  | 7, 0, 0 => 0xe2918918140387142460500bdc3a5142460500e1db0a12302807006038a12302b07702848c0a01c38a134460500e1c5091814e007161c5091814039b0e2848c0a01c007142461500c1c509181500070e2848c2c140387154048c0a01c38a132460500e0038a12302806
  | 7, 0, 1 => 0x301c5091814038714246050069c00b0e2848c00c1c509863028070e284821814038714c048c0a01c38a123028048f1038a12302807001c5090214033c0e2848c0a01c38a8c2460500e1e90a123028070e2848c7614038714246050121c00a123028400c0038a04302806
  | 7, 0, 2 => 0x38a12302a600e0038a18150006001c48c0a7003470e2848c0a01c007142461000c0038a123078060e2848c0214038714246530a01c38a123028400e0038a12153006
  | 8, 0, 0 => 0x38a12302806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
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
  | 0, 0 => 0x7ffff800f1ffffffff8e7c1b2d719990c7fffff800007ff000007ffff800f0000000007e00e00000000718fffff80000000
  | 0, 1 => 0x30c01818003000007e000000c18007e0000c40e3ce01e1e71bc1b2d7ffff8c7ffc007e0007fcf03f001fe07e2f03f0000007e0
  | 0, 2 => 0xfe000000007f8003c001e00702c1800700000c40fffffffff81f0e3c001e0071af03c001e007e20e000000007183e4d28e666f38
  | 0, 3 => 0xc1b2d000000c7f03ff81ffffe30e3ff81ffff1b003ff81fff803ffffffffff80000000000000000000000000000000007fffffff
  | 0, 4 => 0x3e4d280000738f1c31fe1e18e4ffffffe0007fcffc0000000000fe3fe01ffe7fbc1bfff1fff8c7f0320019807e20fc0ffe01f81d
  | 0, 5 => 0xf03f000000000c1b2d71ff90c7f1f3dff9f98e7003c001fe0702c1b2d7f9990c70030c01e1e0030e30c0181871bf03f001fe0000
  | 0, 6 => 0xf1bfd719990c7ffff07ffe07fe0e00001e1e718c18007ffff8c40e3ce000000000e0007e0007180e0c200606718fffff81fe07e2
  | 0, 7 => 0x3e4000e0007380e3ce01e1e71b0e3ce000007180e3ce7fffff1b0000001e1e0000030c7ffff803ffc0000000000fffce7fe1e7ff
  | 0, 8 => 0xffc007ffffffc000007e000000f000001fe07e0f03f07fffffe20000001fe0000f1c007e0000e4c1b2d71f9f0c7ffc007e0007fc
  | 0, 9 => 0xf03f000000000c1b2d719990c7f03f001fe07e20e3ce01ffe71bf03f001ffe7e20fc007e00001cfffff81e1e71b0e3ce00000000
  | 0, 10 => 0xffffff19990c7fff2d7f9997ffcfbef71f9f7dff1bfd71ff97e7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa96bbfffffab0a16bbed5f58a0c3b2d719991cf569440000054febfbffffffbfff414024aa07e25e94412a0a75ffffffc9555c00
  | 0, 1 => 0x42b0c1181814fa96bbfffffab0ebd047eaaa3ff5ebce13e1e75febfbffffffbffffd447eaaa7fff43f025fe07e2f43f025fe07e2
  | 0, 2 => 0xfe94436aaa7ff543c001e00742c3904708881cf0bebfdb55f81d5ebc413e0a75ff43c025ea07e2fe94436aaa7ff3c4d28e666e30
  | 0, 3 => 0x429040000014ff43fba5ff5fe25ebff93f5ff5f002bb81555800ffffffffffeb0a96bbc9555800429041080814f0000036aaa3ff
  | 0, 4 => 0x1404000000400a1431ec1e18a0fffffffffffffffd4448000400febfe37ffe7ffc3bbff1ddd9cff436025ba07e20bc0fda01f81d
  | 0, 5 => 0xf43f001540400e3bbd75ff93efe3f3dfd9f99eff43f025fe07e2ebf2d7fbbb3ff4ab8e13e1e35f5eb4c13a1a75ff43f025fe06a0
  | 0, 6 => 0xf7bfd71dd95cfffff47ffea7ff5ebce13e1e75febfbffffffbfffffffc9555c00ffd447eaaa7ff1c0c202606610fffffedff5fe2
  | 0, 7 => 0x3c4400e222630fffffdbf5ff5f5ebce13e1e75ffffffffffffff0828a13e1e210ebfbffffffbfffffffc9555c00fffce7febe7ff
  | 0, 8 => 0xfffffffffffffa94007eaaa2b0f43f025fe07e2fd7fbfffffff2a02b025fe02a0a14006c0a00a0cbbaf73f9f3dffffffffffffff
  | 0, 9 => 0xfd7fbc9555c00ebfbff9ddd9cffd7fbedff5fe2febfe37ffe7fffc3fa37ffe7f20bc045a00a01dfffffdbf5ff5f5ebce01414400
  | 0, 10 => 0xffffff9ddddcffff6d7fbbb7ffdfbef73f9f7dff7bfd75ff97ef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 84 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 84 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 84 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 84 then wireAt i else 0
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
  | 6 => 22
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe6641d04e0379701d3864eabd37497c9d208be0acbfa0de6b2630033a83d884ca44065f597485f9574da41bc59c88df7556cd20e4968b5424541cdfd427ffe9d313480692c0bc92f29bc494728dd5a3c1c041e2e14e06d24
  | 7, 0 => 0xbe7047f660b05f565f4485972faee1db2ebb9d35112cbf77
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
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 117 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 117 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 42 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 42 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(6, 22), (7, 23), (9, 73), (11, 27), (11, 75), (13, 77), (14, 30), (15, 31), (15, 79), (18, 22), (19, 23), (19, 27), (20, 22), (20, 52), (21, 23), (21, 53), (24, 56), (25, 27), (25, 57), (25, 89), (26, 27), (26, 30), (26, 58), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 96), (65, 73), (65, 97), (66, 98), (67, 75), (67, 99), (68, 100), (69, 77), (69, 101), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 73), (72, 104), (74, 75), (74, 106), (76, 77), (76, 92), (76, 108), (78, 79), (78, 94), (78, 110), (80, 112), (81, 89), (81, 113), (82, 86), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (88, 89), (88, 92), (88, 120), (90, 91), (90, 94), (90, 122)]
def r1sG : List Nat := [6, 7, 9, 11, 11, 13, 14, 15, 15, 18, 19, 19, 20, 20, 21, 21, 24, 25, 25, 25, 26, 26, 26, 28, 28, 28, 29, 29, 29, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 65, 65, 66, 67, 67, 68, 69, 69, 70, 70, 71, 71, 71, 72, 72, 74, 74, 76, 76, 76, 78, 78, 78, 80, 81, 81, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85, 88, 88, 88, 90, 90, 90]
def r2sG : List Nat := [22, 23, 73, 27, 75, 77, 30, 31, 79, 22, 23, 27, 22, 52, 23, 53, 56, 27, 57, 89, 27, 30, 58, 30, 60, 92, 31, 61, 93, 96, 97, 98, 99, 52, 100, 53, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 96, 73, 97, 98, 75, 99, 100, 77, 101, 86, 102, 79, 87, 103, 73, 104, 75, 106, 77, 92, 108, 79, 94, 110, 112, 89, 113, 86, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117, 89, 92, 120, 91, 94, 122]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [91385450010139, 99081457655900, 99159223375387, 93652253226080, 56200086951476, 99176484134968, 93678925668404, 85959965493600, 99159107704376, 55363326003512, 99082031404571, 99159337492536, 93794691782236, 93661549565492, 54002137568820, 78267681420384, 78284860240992, 99159224639544, 78268048367689, 55097354098228, 93583901745244]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 5
  | 6 => 75
  | 7 => 557
  | 8 => 428
  | 9 => 33
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe8aa82436ca0203c4ed6676e37d6026c19726393
  | 6, 0 => 0xdd26353ad2690e5cd23688f2d12d4ba0cde138fbcd47af05cc6e9ab0ca39d1b5c9439cb4c6418d36bce81844b96108cfb12a4c48b008b36fa8926eb7a225b7ba9e8e043c9b715d3991d891608ec7f8698cf978fa8cdb9e198bb7ad508ba635cb820d69f2811d383880942fb47ed1b22a7e73a8517ab7051678d7a5f575e9b6d86c3fa82a6be19e516a1f20c7690c891668fca16167b553d0591270ca51ad06545164a3b94e9907b44dfed65a4a722e714a219f0045b5391642c299714149f1783ecde0463743ce3e3701c37135ea11a8303ef3ac26a2e46d2202e4a91ca7590f1a90d5fc1a8f8f5217f6bf5a15ed4b270e1b1e9006b4c6d0024989b701219ede
  | 6, 1 => 0xff002cbefdb72b8dfa1e4ffdf80c42edf5d78a13f30b4596ef8673c7e893e5bde704dad0e23435cadf4548b4
  | 7, 0 => 0x1a1c587a19f6e38119f6988819574436191619d019011df918c4be3a185335d217c28e8f1631152715e7beba15a62dff146ac20b13cca60e1381e76c12d43c9011427efe113ef71310ffcc9c10d0e741107ee1450fc21ad20fa57d720e9ae28d0e977a600e6fa2b50e3a65150e3120a60e150fb00dc3bf030cb1462a0c52c6710ac3c2f00ac27edd0a606dbb0a385417094af2620935c21c092260c908b4d95c0891d3ec085d631f07dca6b806e6a5af067fba6506287a7605cd0c7905cb050505c9580405b5f86d05a15f6005566afd04c274a2049854cd044f8bc20313303703037fac02d6b59702af72fa029be8b6024a68570217f6ea01c0a2e701844485
  | 7, 1 => 0x395d73d2390150a338766c82381e1c9037f4cfd0371bbcba365eb06d34c0a980349c32e33449995d33b5372333a2557d338ca3333352c3963315346132bdc416328181fc327dfa05320abe713144371030c1874830672346300a00b02f4f3ae72f1cdf502eb9c2762d8fa4172cc663a72c6000622b895bc02b18875c2b00135a2ae907422a71b0ff29e348752831dca6282aaa3b279c0d67274327e327085b0227081a18265d76572637f027255e07d724d9ce6d2421e4f823daaaca23c3db1f233bb589231151c2226f8be6222f34b6214d3cad2014f6c61fca32a51efb0e661e22fe391def9c091c98c68b1bf5e1041bbad30e1bb80b2e1baa94c31ae00c81
  | 7, 2 => 0x594ce29957b3b768577b60b0572a366256d2f67356ab2ee356522feb55e5f96d5516ce4e549a855053d021ab53b74a9a536a91e2533f520a530a146a5300cffb52f73cc452f646eb502950cc50145d9c500b2b294fd24aa64f52bb704deb255e4db234114daf738d4d974eeb4d5c95d24c4c2cf64c37c6724be9b81f4b4d97c54b0bb0284afb74aa4aa28d5949dd75b74968042248471d16483e998a4776b23b4775ea88472c79c2471a17ac46dbfe32466de16745f6b3fe44331118436df6ca434e2aa4428bfec14234e40241ee1c4e41e127b141551bd7406732c93f2e5e1d3df1af803dbcd7213d6d90453c26095c3b8d52153af7f12a3a6cd1d93a14e716
  | 7, 3 => 0x79bc33b47911f3f078d7b08478c7fc7178bfb3597884e67878804a33786ad3de77919002770960d075ad67497480cfe873ec8ea5739859d47372886073364a8e7318b3507283d81771f0a60171b223f2713c407e70dab2b3709c30a470833a4e70607915705a60a27058a8d56efde4a66e93a4626e6c0d696e3170506cf2899a6c11d7556bd7c96d6b40a50a6acca3e36a5d6d8d690c891668f20d4768d99ab1689060b3684b1c9a6819581967479495670364cb66b49a3c661cab1865f834e66566451d6546d6d464e4a61b63f6989a62f2ad8e6275014360927ba8606b45c55ff4783a5f57bf115ef794da5d378f395bb4df8d5b128f205a9addfb59b0721d
  | 7, 4 => 0x96ec295d96c8486896b9a3f3962e593b9621f422962047219537cc9694750ca2946084ed93b4f316936090b09329b46892cbdb9a9248a43491f26ddc90faa97290f1b5b190d4fcc88eea1bbb8ebddac68e8f31768e1477308dc931fe8d391bff8c4661908c394d238c0fcc978a891d6489f3052f884a06e7883da61f883a1e2887ef607b875cc5a7875bae1686e9adc28698f625868b433b848f9194847892e483fff40483fe0d728395fa12828287ca82649a208218446381bff50581ab1ba080acc0b2809a22397f6653577f570ff07ebd748f7eaf71887e0913087dd0fff87d0d2faf7cff4c067cd4847c7cc47f257c09507f7b0c71ee7ab94d3779ceda53
  | 7, 5 => 0xafbc9d27af9c5338af750a15af533944af2f93d3ae3a189dadc1bc9cadbe34a5ace65a85ac9d4b7eac82173dac5bd2c7aba21d90ab933007aaf7b587aa9420a4aa706fdca9f31830a9e134e3a999d69aa98b533fa92d2baba92d13a9a8a6c1d8a8472532a8069e47a7a34756a71f7285a6eefa16a6b750cba52e01a8a2feb719a2af6169a2836283a1d567b1a1996e1ba0fb21b0a08d7b9ca01a090d9ffe549f9ffc2c029ed2da6d9e0b91d79e0341399de5a7b69d6834e89cbc98229c9822559c8253ef9c2a058a9b196dfa9b0d9c679a552cae9a3f7dfe99c3a88c99a96ef699a7df6a998d9e2a9969f8b99886f9ef985889a8984822e49841accc97363a6f
  | 7, 6 => 0xd23315a7d230cccfd126340dd0a2f2eccf007eb0cefcf6b9cd955fcccd274301ccb985a7cc731093cc709eafcbc5e90bcbaf31f0cb64243acb37e1d1ca3cf40bc9b8d592c9505111c945605bc90df1b9c813aa97c7acca24c5fd5b5ec47e3942c45d49c2c398714fc38757b6c1ef4465c1dcdf04c1ae1c07c1609695c158cb21bfdc2143bf6b2baebf40bc43bea16afebe8be309be4758f3bdd57c3cbdcc3961bcb49530bc8f5deebc21c0afbbfcbba2bb0557aabace1b3bba2102eeba0d184db94cd0e8b9375b9fb8d0c4b4b8adcae5b874fc83b78e6097b77241e9b75f0935b64e9fcbb5e996d6b5a4d64fb530286ab4098ec8b32dd002b20f071eb1c24a7f
  | 7, 7 => 0xed30e0a1ecf25e92eca9b022ec84cd3dec1a5c24eb870020eb6ced86eb50b2f4ea14b0c9e7d97a98e7ce666ee76805c1e74bdd42e7465a5ce734feb3e685ffaae5dd8716e5d3c32de5cbe1cbe575d4bfe485ba91e41a6e12e35afae6e35992b9e2ecde1be238abade13de105e0e9f8b1dfdd4bbcdf12aa53df0f2d53dde397fcdd455094dd17d239dc9f5b07dc05a8dadbd2b648dbbbd8b2db57c61ada706628da655b93da50f94bda222d67d9ec8cf9d9c529f5d969bdaed9653f2fd9521e35d95125ffd944bbf7d739dc77d72631afd600ba5dd566688fd4d97a80d43ee6d4d3c5372bd39c51fed387fbd7d3407cefd3208cfbd29e3991d275bea4d240b5b8
  | 7, 8 => 0xff3a73d5fed634b2fe8e9fb3fdd85e3dfd9c6aa0fd44abd8fc792c06fc7440fdfc5978d2fbc92630fb5e3d05fb3a3182fa7ade33fa6d2ca9f992519bf9573119f9494da8f8d54773f8aa079bf874c9fbf86b858cf7fd7f57f7f60feef76914c4f6f0d14df4ba3161f4a67251f4920bdcf48dc47df3ff4328f3a93316f3704b79f264f621f23e7812f1cff767f19ff405f06eead0efc2b789efc10a88eed6e28beed2b9b3ee587d50edfdd0efedd8a7d4edb1d2a7
  | 8, 0 => 0x2de250752d8fa4172d194d4a2d137bb42c54b4db2c05ae5b2b6edaf12b61d0852b18875c2a23fcd82a134ad9299e18fb28e43b1e28d3e30726e769e826516308263c19f42603f20d25cf8ed224bbdf5924582c8423c8f7f1239cfdf322643afd211ed87820d53b2f20d44a151f62a8161f233dd11d6cc1251d6b14241d29cf891b5611741a69146e19cec221194af0fa191da05117beeb92179e92531783eafc168f19c116410bfc15ecdf7b155b231b14e4c638144d75e413e03d4013d5d67113b0aa691344524f11afeca810fb98ac10cf47f7105fae6e100ddd370cf90b1c0c3965cf0b0609310a1fa6d60703f3cf039fa6b501701e9d0163536b00274461
  | 8, 1 => 0x4fd860234f18773d4ef8d9b44e0283ef4d2c78994c976bcf4b7de22049d14abc48ecdfec48c49ed048812873485d335648262bfc47e83f484747e7a8462e36a145f6b3fe45d30e8d454ab35b451c491b451b37f9451304ac431145a441bedf3841579f7d4129e34b40bb73743fa2db913f6bf1183f3c68383ea9d6383e8e344a3e70b6583d5acb853d0801793c82caf53c47a3c83c1a0eb13b6409d339d18c6139a231d3394fb8b4392c4c5d38b598033878e26b38334b8d379bce513758d8c136703f89360b2631351f4ba534a6bbf3348ca9593380ffa7326090e231b117213158e5f73157935130f8a76830e2f8b830dfb2f830672346304d10ac2eeb9d9e
  | 8, 2 => 0x6dc9ac696d7021b16ce1db266c7230226be59fe46bc50eb06ba28d866b6945db6a971b2969a020e9698745fb68cac95766a00faf669636966633c4bb661c891c65a3f96a65a071736589e6d0657e3cb1648b31c76341849a6256236e6252acaa61437d3a5fe8db155fdbcaf95f9c88fb5f09e6af5ed814615e46c38d5e10b92b5dfdfb1f5d220a4f5ccd19515c6d87de5b9c324c5b104e755abc8ed05ab1743c5aa50f235aa362225a659f515a2ad2705a126cd75a10bfd6595bcad858d9d41758afec9557fc45db56dcfc7456bc14ea55b56957555817c9551c322b546fb41b54645100536d36bc53580fea52f4ce405297923151b693ab5148bef55024b853
  | 8, 3 => 0x980b978697a08bf0973ed5bb971b78fa95f6170295a94f0e93ef512a93b4f31692251e76913ca0a890f3b9b090bb5efa9016997d8cf5db518c2c63ac8bd5dd3d8b313f378a80765f8a59084f8a4cadd08a31c0758a2e6d01890870db887fc317873abcfc873a781285618e77855fe17684554d618379858d8335bccb8245fc6c815e91d77edfe1557e29b6107e29734e7dbe67387be224367b71e4607b6994847b4f81ea79fe75a079e8677d799058d5796de2c778dc2667781bbe887761408c775fe21d76ccd5727656ba3b7610422375ae762f7432ac4a73d6544573c806ee733d97b772b08f16712eded371246430709007b3702538916e9f6f316ddf391b
  | 8, 4 => 0xba7e2584ba6412eab91fb8a3b91526ddb8a6039ab7f3667ab77b7096b7304f88b6e81122b6b87180b6ad522db4c678f3b36f1e86b359fd8cb3294770b2eae545b2de2e72b1b9b89cb1b07a29b12b8a76b0ba412eae9e95c5ae97cbcaadeac070adb40031aba938e9aba72f48ab8343f3aa2928b5a9167427a8fc6209a7a34756a69ea38aa6132c8fa53e5d47a5131d6fa4dddfcfa4d49b60a2dc573ea2856c09a22ad984a1227608a0580e3aa01ea3699fdffdca9ee876949e80c2f39e7fde839d7dd3be9d5b548d9c8471599c8387569c702a6a9b3bcf879b2729919af4a6149ac5a49b9a412a469a24df759a1ae87b999d40fd99563c299953801d98ede311
  | 8, 5 => 0xe152439de02ff8c6dff6d8e6df7e4a35df632782df333469deea97d0ded08536de1a2cf5dd836026dcdb46dbdb9cc1d4da3bba91da117184d92f797bd8bf007fd8a058a1d86244efd7575791d64c5e49d5d1d8d7d4289873d303e22ad2ef3c3dd2e7ae7fd170931fd134612bd0a58c92cfa4cb5dcf7e006acf2a06eace984a8acd1d64afcb64243acb56f0a8caa8a944ca58b1ddca247a61c95ae30ec93813c2c8ddcc02c8056c20c78ef939c749d4ecc5c05a0ac4c3a943c404d970c397ce49c25b793ec24a4dcbc2054b3fc1c7c6d9c1162fb5c0b1d38bc01f313fbe9151c1bdab94d2bd29a123bceb6dddbc61b383bbec2fc5bb73ec4ebaf6b536bac7e909
  | 8, 6 => 0xff958801ff8781e4fea82cddfe1aa226fd23babefc53be82fbb7c077fba678c4fb8c9ad2faea3f8cf7e6fda7f7705476f6ba45b7f65a6128f5fca222f5d284e5f589f083f4ae1d67f43ab31cf3a764faf2d80fa1f2a17b2cefd70c9eef56e089ee9ef714ee573222ee43f5cfee40ed3beb9773f1eb6e52dfea5ac554e98d012ee7ab06f8e7a23e5ee6351d4ae60659a2e5b3348ae548998ee5439b84e4ee52bee48b24f7e3db6be9e28d7487e1b418c1
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2cd3d5fe9c2f82f95b777c4cfac905a35abfe9dd5aa83b7fa904481bd867a8758823aeeab7be7163e6992b6f74d8b8bdc475dbbe83d421e4436c21e2331caa44b30be63352eaf12402a92cbe4227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa00aa00fa00aa00fa00aa00fa00aa00ccccccccccccccccccccccccccccccccffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000fff0ff00ccc0cc00fff0ff00ccc0cc00ff00ff00ff00ff00ff00ff00ff00ff00fafaaaaafafaaaaafafaaaaafafaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff000000000000000000fff0ff00faf0aa00fff0ff00faf0aa00ff000000ff000000ff000000ff000000fffffffffa00aa00fffffffffa00aa00ffffffffccccccccffffffffccccccccf0f00000f0f00000f0f00000f0f00000fff00000fff00000fff00000fff00000
  | 0, 2 => 0xffcc0000cccc0000ffcc0000cccc0000ff00ff0000ff00ffff00ff0000ff00ffffffffffffffffffff000000ff000000ffffffffaaaaaaaaffff0000aaaa0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaff00ff00aa00aa00ff00ff00ff00ff000000000000000000ff00ff00aa00aa00ff00ff00aa00aa00
  | 0, 3 => 0xfffff0f0ccccc0c0fffff0f0ccccc0c0ffffffffaaaaaaaaffffffffaaaaaaaaffff0000ffff00000000ffff0000ffffff00ff00ff00ff00ff000000ff00000000000000ffffffff00000000ffffffffffffffffffaaffaa0000000000000000ffff0000cccc0000ffff0000cccc0000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0
  | 0, 4 => 0xfff0ff00fff0ff00fff0ff00fff0ff00fff0fff0ccc0ccc0fff0fff0ccc0ccc0f00ff00ff00ff00ff00ff00ff00ff00f00ff00ff00ff00ff00ffffff00ffffffffccffccffccffcccccccccccccccccc00ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffff00000ccc00000fff00000ccc00000
  | 0, 5 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffffffffff00ff00ffffffffff00ff000f0fffff0f0fffff0f0fffff0f0fffffffffffffff00ff00ffffffff00000000fff00000faf00000fff00000faf000000000ffff3333ffff0000ffff3333ffff
  | 0, 6 => 0xfffffffff0f00000fffffffff0f0000000ffff0000ffff0000ffff0000ffff00f0f0f0f0f0f00000f0f0f0f0f0f00000ff00ff00ff00ff0000ff00ff00ff00ffff00aa00fa00aa00ff00aa00fa00aa00fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00fa00aa00ff00ff00fa00aa00ffff0000fcfc0000ffff0000fcfc0000
  | 0, 7 => 0xff00ff00ff00ff00ff00f000ff00f000ffffffff00000000ffff000000000000ff0000ffff0000ffff0000ffff0000ffffffffff0000000000000000ffffffff0000000000000000fffffffffffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffff0000ffcc0000ffff0000cccc000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 8 => 0xffff0000ffff00000000000000000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff00000000ffff0000ffff0000ffff0000ffffff00ff00ff00ff00ff00ff00aa00aa00ffffffffaaaaaaaa0000000000000000ffffffffccccccccffff0000cccc00000000ffff0000ffffffff0000ffff0000
  | 0, 9 => 0x550055000000000055005500ff00ff00aa00aa00aa00aa00aa00aa00cfcfcfcfcccccccccfcfcfcfccccccccffffffffffffffffff00ff00ff00ff00f000f000f000f000f000f000f000f0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffffffffffffffff0000ffff0000
  | 0, 10 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaaccccffccccccffccccccffccccccffccffffffff00000000ffffffff0000ffffffffffffaaffaaffffffffffaaffaaff0000000000000000ffff0000ffff0000ccccffffccccffffccccffffccccfffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000
  | 0, 11 => 0xf0f0f000f0f0f000f0f0f000f0f0f000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffcc0000ffcc0000cccc0000cccc0000ffffffffffff0000ffff0000ffff0000ffffffffff00ff00ff00ff00ff00ff000000000055555555000000005555555500ff00ff55ff55ff00ff00ff55ff55ffff00ff00fa00fa00ff00ff00fa00fa00
  | 0, 12 => 0xf000f000f000f000f000f000f000f0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000ffff0000cccc0000cccc0000cccc0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaf0f0fff0f0f0fff0f0f0fff0f0f0fff0
  | 0, 13 => 0xffffff00ffffff00ffffff00ffffffffccffccccccccccffccffccccccccccffffff00ffffff00ffffff00ffffff00fffffffff000f000fffffffff000f000ffffffffffff00000000000000000000ffffffffccccffffffffffffccccffffffffffffffccffcc0000000000000000f0fff0fff0fff0fff0fff0fff0fff0ff
  | 0, 14 => 0xaaffaaffaaffaaffaaffaaffaaffaaffffffffffcccccccccccccccccccccccc0000f0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000aaffaaffaaffaaffaaaaaaaaaaaaaaaaffff0000ffcc0000ffff0000ffcc0000
  | 0, 15 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffff0000ffff0000fff00000fff00000f0f000f0f0f000f0f0f000f0f0f000f0ffffffffffffffffffffffff00000000ffffffff000000000000000000000000cfcfcfcfcfcfcfcfccccccccccccccccf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 1, 0 => 0xaaffaaaaaaffaaaaaaffaaaaaaffaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaa000000000000000000ff00ff00ff00ff00000000333333330000000033333333ffffccccccccccccffffcccccccccccc050505055555555505050505555555550f0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000
  | 1, 1 => 0xffffffff00000000ffff00000f0f0f0f0f0f00000f0f0f0f0f0f0000f0f00000f0f00000ffff0000ffff0000ccccccccccccccccccccffffccccffffff00ff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff0000000000ff00ff0000000000ff00ff00f000f000ff00ff00f000f000
  | 1, 2 => 0xffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffff0000fff00000ffff0000fff00000cccccfcfcccccfcfcccccfcfcccccfcf00000000333300000000000033330000aaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000f0f0f0f0f0f0f0f0f0f0f0fffff0000fafa0000ffff0000fafa0000
  | 1, 3 => 0xffffffffffaaffaaffffffffffaaffaa0000000000ff00ff00ff00ff00ff00fffa00fa00aa00aa00fa00fa00aa00aa0000000000000000000000ffff0000ffffccccffffccccffffcccccccccccccccc00000000555555555555555555555555fff0ff00f0f00000fff0ff00f0f00000000000000000ffff0000ffff0000ffff
  | 1, 4 => 0xccccfcfcccccfcfcccccfcfcccccfcfcfffff0f0fffff0f0fffff0f0fffff0f0ffffffffffffffff0000ffff0000ffffffffff00aaaaaa00ffffff00aaaaaa00fffffffffafafafa00000000000000000000000000ff00ffffffffffffffffffffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000
  | 1, 5 => 0xff000000ff000000ff000000ff00fffffffff0f00000f0f00000f0f00000fffffffffffffffff0f00000f0f00000fff0fff0faf0faf0fff0fff0faf0faf0afafafafaaaaaaaaafafafafaaaaaaaaffffffff0000ffff0000ffff0000ffffffffffffffffccccffffffffffffccccffff0f0fffff0f0fffff0000ffff0000
  | 1, 6 => 0xf0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00ffccffccffccffccffccffccccccccccaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff000000000000000000000000ffffffffff00ffffff00ffffff00ffffff00ffff
  | 1, 7 => 0xffff0000ffff0000ff000000ff000000ffff0000ff000000ffff0000ff0000000000fff00000fff00000fff00000fff00033003333333333003300333333333300003333333333330000333333333333ffffffffffffffff0000000000ff00fffffffffffafaaaaafffffffffafaaaaaccccccccccccccccffffffffcccccccc
  | 1, 8 => 0xf0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffff00330033003300333333333333333333ffff0000ffff0000ffffffffffffffffffffaaaafafaaaaaffffaaaafafaaaaafff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffff00ff00ff00ff00ff00ff00ffff00aa00aa00aa00ff00aa00aa00aa00
  | 1, 9 => 0xf0f00000f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0ffff000000000f0f0f0f000000000f0f0f0faaaaaaaaaaaaaaaafafafafafafafafaff00ffffff00ff00ff00ffffff00ff00aaaaaaaaaaaaaaaaffffffffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaafaaafaaafaaafaaafaaafaaafaaaf
  | 1, 10 => 0xffffffffcccccccc0000000000000000000f000f00ff00ff000f000f00ff00ffffff0000ffff0000ffff0000cccc0000fafafafaaaaaaaaafafafafaaaaaaaaafff0fff0ff00ff00fff0fff0ff00ff00fffffffffff0fff00000000000000000fcfcfcfcccccccccfcfcfcfcccccccccff00f000ff00f000ff00f000ff00f000
  | 1, 11 => 0xffffffffffffffffffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0ffff000fffff000fffff000fffff000fccffccffccccccccccffccffccccccccffffffffffffaaaa0000000000000000000f000f0f0f0f0f000f000f0f0f0f0fffffffffffffffffffffffffcccccccc
  | 1, 12 => 0xff00ff00ff00ff00fff0fff0aaa0aaa0fff0fff0aaa0aaa0ff00ff00ff00ff00ff00ffffff00ffffffffffffffccffccccccccccccccccccffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffff00cccccc00ffffff00cccccc00000000ff000000ff000000ff000000ff
  | 1, 13 => 0xffccccccffcccccccccccccccccccccc0505555505055555050555550505555500005555555555550000555555555555000f000f000f000f000f000f000f000ffffffffffafafafafffffffffafafafaf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffff0000f0f00000f0f00000f0f00000ff00ff00ff00ff00ffffffffffffffff
  | 1, 14 => 0xffffffffffffff0000000000000000000000ffff0000fffffffffffffffffffffff00000f0f00000fff00000f0f00000f0fff0ff00ff00fff0fff0ff00ff00ff00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffffff00ffffff00ffff0000ffff000000550055555555550055005555555555
  | 1, 15 => 0xfffff000fffff000fffff000fffff0000000000ff00ff0000000000ff00fff0f0f0f0f0f0f0f0f0f0fffff0f0ffffff00ff00ff00ff00ff00ff00ff00000000000000000000000f0f0f0f0f0f0f0fffffffffffccffccffffffffffccffccff00ff00cc00cc00ff00ff00cc00cc00fffffffffcfcfcfcfffffffffcfcfcfc
  | 2, 0 => 0xff00ff0000000000ff00ff00000000ffffffffffccffccffffffffccccccccffffffffffffaaaaffffffffffffaaaa0000000000000000ffffffffff00ff00ffff0000aaaa0000ffff0000aaaa000000000000333333333333333333333333f0f0f0f0f0f00000f0f00000f0f00000ff00ff00ff00ff00ff00ff00cc00cc00
  | 2, 1 => 0xffffffff00000000000000000000ffff000000000000ffffaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaafffffffffffffffffffffff0f0fffff0f0cccfcccfcccfcccfcccfcccfcccfcccfff00ff00ff00aa00ff00ff00ff00aa00ffffffff00ff00ffffffffff00ff00ff
  | 2, 2 => 0xff00ff00ff00ff00ff00ff0000000000ff000000ff0000000000000000000000ffffffffffff0000ffffffff00000000fffff000fffff000fffff000fffff000ffffffffff000000ffffffffff000000ccccffffccccccccccccffffcccccccc0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff
  | 2, 3 => 0xffffffffffffffffffffffffff00ff00ffffffffffffffffffff000000000000ffff0000ffff0000f0f00000f0f00000fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00ffffff00ffff0000ffffff00ffff000000000000ffff000000000000ffff0000
  | 2, 4 => 0xffffff00ffffff000000000000000000ffff0000ffff0000ffff0000000000000f0f0f0f0f0f0f0f000000000000000000000000ffffffff0000000000000000fffff0f0ffff0000fffff0f0ffff0000ffffff00ffffff00ff00ff00ff00ff00ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0
  | 2, 5 => 0xff00ff0000000000ff00ff00ff00ff00ff00ff00f000f000f000f000ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff0000000000000000000000000f0f0f0f000000000f0f0f0f0ffffffffffffff00ffffffffffffff00
  | 2, 6 => 0xfffff0f0fffff0f00000000000000000ff00ff00ff000000ff00ff00ff000000fffffffffffffffff000f000f000f000ffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f0000000000f0f0f0f000000000f0f0f0f00000000ffffffffffffffffffffffffffff0000
  | 2, 7 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xa020401e0e5000141a0c030014160a02008120060001410070300140a040180802006
  | 6, 0, 0 => 0x1438010481800c0005078080207839800050103c0c130eb00038090304c360060001432020083c00c00028101a0203001800050803012060030000a040803c0c1a60001432020c04c00c000285c040909801800040b03c0c130030000a1504818261160501410020484c00e000285004090300180a040180812130038000a040903c0c116
  | 6, 0, 1 => 0x501408270100400e0a02808180104801c00051383002060030000a1c0481826006028104c020484c00e0002810200f0303980005020940c130030000a0807818260e60001412060989000c000286404010480180005020401e230030000a041103c0c1360001004210304c00c000c80812130d80180a08100081e130038000a1f0102426006
  | 6, 0, 2 => 0x1408310781800c000f014320204801800050c808262b0030000a30010bc2600600014042e0304c00c00168081e06098018002c05010200f0030003c050e0240c006000143806098ac00c050c820040f09801c1405020080e090038000a041381c0c0060001418070481800c0015010200f030018001e028a404060030000a020484c50006
  | 6, 0, 3 => 0x1410020081800c001d81438090304d85405060240c130038000a0401018263a60581408020481800e00028e4040f09801800050c82426380030006e190103c26006000141e06098d800c000286404350980180005020c412060030000a040781826346000280a1c0484c00c00028a404100300180005020cc1e060030000a041901c0c006
  | 6, 0, 4 => 0x502080040f09801c00050210c1e062130000a4101024260060001418090304c1cc0002900040f0304d800051f8240c130030007c1c0481826006000dc32020484c00c00028f41e06098018003b02864040909b000080207818263c6
  | 7, 0, 0 => 0x280a04010401e007001500a040103c0c00700014a6020481826007000081e5209910360070001408510304c70507000ec0a0401018262b7000140802078189e007000140802078189c0070001408022684c9400700014084c0304c941170001408100792c0c007000280a020992888007000ec0a04248080c137000780a480103c0c477000148c0f0304c8a00700078040f0311036007
  | 7, 0, 1 => 0x14080203128b4007000b00a040803c0c00700014080207818b20070001032020784c3600700014380f0481826007000780a042c03c0c0070001432020603c26007000107c02048182600700014980f0304c88117000140857078187000700014040f2b04c88007001540802078182600700010040107818360070001404010481888007000143e040103c260070001408100781800117
  | 7, 0, 2 => 0x14081007818700070001408023201826007000ec0a080103c0c137000140802288182663700014040f03110b4007000140802079882600700014901c0481826007000ec0a61020081e0670001404600304c88007000ec0a040117c0c137000ec0a04011780c137000ec3c050200812067000140c13250e088007000140802079742600700014b802048182600700014085b0781826117
  | 7, 0, 3 => 0x1408020383c0c007000280a700103c2600700014da0f0304cde00700014086e0784c70007000143202078242600700014da0c0304c94007001b00a04190182600700014900207818266b7000280a04010d426007001a80a040103c2600700014080f0304c48007000280a040103c266970001408680304cce0070001404660304c88007000280a0401194260070012004090304c36007
  | 7, 0, 4 => 0x1408350304c700070001404650304cea0070001408021184c94007000283c050203c700070002808020992836007000ec0a041912c0c13700014085b04818260070001408650304c70007000ec0a042b8081e067000280a040484c70007000780a04011d00c007001cc04720304c88007000dc14040103c26007000149002008240c00700014080f031c4700070000818090304c36007
  | 7, 0, 5 => 0x14fc02078182600700014087d0304c70007001f0080f0304c707b7000140802079e82600700014040f1184c88007000280a480103c2647700010980f0304c3611700028040f0991036007000ec0a04010401e067001e40a04011e00c137000280a040103cee007000140802049d8260070001004010481836007000140827010040c007000ec0a020304c9444700014040c008240c007
  | 7, 0, 6 => 0x3c0c131c110360070001004660304c36007000140802048190c00700014085b07818260e700014080f0304d0a1170001404090304c880070001408020484d0800700014081c3301826007000ec0a04370081e137000150604010242600700014081c0781826007000100c13250e03600700014080207819040070001408020304d020070001408020304d00007000280a04011fc26007
  | 7, 0, 7 => 0xb1120f0304c88007000ec0a04010d40c137000140802038240c007000ec0a044583c0c137000ec141e02810040f7000280a04012282600705014040c0782426008000ec0a04011940c137000144e0c0781826007000780a040103d08007000ec14050200812137000b008890304c940070001408324401826007000140802078190e00700014900f0304c704770001408022904c94007
  | 7, 0, 8 => 0x1408020781924007000ec08020304c941b70001408020304d2200700014b80f0304c7000700014040f0304c880e7000780a900103c0c00700010040f0304d1e007000ec0a040481826387000107c0f0304c700070001408020304d1c007001b4180f0304c360070001408020304c940e7000ec0a8d0103c0c13700014080207a30260070001408020784c50007000dc14040102426007
  | 7, 0, 9 => 0x140899010182600700014040f0304d300070001408260103c260070025c040f0304d2c007000140406098ac88007000ec040f0304c881b7000152a020781826007000ec0a040103c0c777000140832010040c00700014080207a50260070001492020304c8800700010040f1184c3600700008ca06099103600700014900204818260070001408020784d26007000ec3c050203c0c387
  | 7, 0, 10 => 0x780a040103c0ca37000144e0c0481826007000780a040e03c0c0070001410020304c94007000140809031dc70007002880a040103c0c13700285400204818260070027c0a040803c0c007000780a04010190000700014c204010189400700014080f0304d3c0070001408024e83c0c0070001404090304d3800700014040f4d84c8800700014081c04818260070001408020781934007
  | 7, 0, 11 => 0x1500a040781870007000ec0a5c0103c0c137002a40a190103c2600700010040f2904c360070001404092904c880070001550020304c9400700014040f5384c880070029804090304c3600705014082701024260080001404090304d4a0070001548040103c0c007000ec083e0103c0c13700014c202078188800700014045f0304c8800700014045e0304c88007000780a020481888007
  | 7, 0, 12 => 0x140802032ac9400700014080f098e10800700014644b0304c880070001506040784c7000700014ae02078188800700014040f0304d5400700010040f0304c360e70001408023001826007000780a040c8081e0070001404510304c885070001490020304c5600700014085701018940070001408190102426007000780a02079488800700014080f3b04c700070001408020795826007
  | 7, 0, 13 => 0x280a0401060260070001404100781888007000780a040103c0c1a7000ec0a042d83c0c13700015600f0304d5e007000000a1c0481826006000ec14050203c263870001408025701826007000780a48010240c0070280818ad0481826008000100406098ac3600700014080f032187000700014040c0304c56007000780a04560080c0070001408020801894007001207c020781826477
  | 7, 0, 14 => 0x1404090304d6e007002840a190103c2600700010045f0304c360070007808020481836007000140802078196c00700014040c2f81826007000780a02060240c00700014084c0788c26117000ec0a040103cec1370001408020304d6a0070001408b40103c26007000ec0a53010240c137000140802078196600700014080207ac82600700014086e0104c9400700010040f0304d627b7
  | 7, 0, 15 => 0xec0a83020081e13700014040f0304d7a007000000a1901024260060001408020784d7800700014084c0481826117000280a020484c880070001408020784d7600705014083201024260080001408020781826ba7000283c050200894007000280a040e03c2600700020040f0304c3600700014dc020784c88007002e40a040103c0c007000ed7005020081e137000280a040104d00007
  | 7, 1, 0 => 0x14080204818b400700014080f0304d820070001408026003c0c00700014084c07818260e7001f008020304c947b700014080609a00700070001004510304c365070001404350304c88007000ec0a040103c0c867000780a042603c0c1170001404bf0481826007000283c050103c880070001408020903c0c007000ec0a040103c26847000157c020481826007000280a04079dc70007
  | 7, 1, 1 => 0x1490020304c944770001408026381826007000080c13251103600700014080f0321c70007003180a042603c0c137000140802031dc9400700285400f0304c70007001f0040f0304c887b70001408020784d8a007000141206098e08800700010644b0304c36007000780a040312870007003100a530103c0c1370001586040103c0c007000280a04010041e0070001584020481826007
  | 7, 1, 2 => 0x1408190784c70007000140415048182600700014da0c0481826007000ec0a04013301e06700015960f0304c88007000280a480102426007000ed9405020081e067000140801078187000700014040f031dc880071501408020481826008000141e52098e088007000100410078183600700014080f03324700070001408020781990007000780a0f030e088007000780a04011980c007
  | 7, 1, 3 => 0xec0a040e03c0c13700014b8020304c9400715014080c07818260080001404d004818260070001418090304c00117000280a020602426007001cc0a080101826007000ec0a040101826807000ec0a040133c0c13700014080207818260e70001490021a81826007000780a6d0603c0c007000107c020304c940070001408026701826007002e40a04010240c0070001004720304d9a007
  | 7, 1, 4 => 0x1004350304c36007000780a023281888007000b00a0c0481826007000ec0a0407818ee387000ed42a00103c0c137000ec0a046983c0c137000ec0a0204818264470001408020781826d27000a8080207818267b70001490090304c700070001408d10784c70007000f8040f0304c880070001408020488c26007000ec3c05020080c4a70001004650304c360070002808020484c36007
  | 7, 1, 5 => 0x101206098e036007000280a042603c26117000ec0a0207948264470001418090304c70007000148c020481826007003600a040103c26d77000280a04010041200700014080f0304dac0070001404652904c88007000280ad50103c2600700014080207a6c26007000ec3c050103c0c4470001408ac010400c0070001408d407818700070028540021a81826007000780a040103c46007
  | 7, 1, 6 => 0x280a040103cb40070001404dd0304c8800700014085b0304c9400700015b8020781826007000b00889048182600700014080f6d84c7000700014901c07818264770001408020494826007000780a040103c0cda7000280a0409928700070001410020781826007000140465048182600700078080f030e036007000ec0a040c8081e1370001408020304db2007000ec0a04010041e067
  | 7, 1, 7 => 0x15c2040103c2600700014b60f0304c880070001408023b04c94007000ec0a48010240c137000ec0a04013441e1370001550020781826007000280a0f098e088007000280a040119826007000780a040103ca400700014180f0304dc00070037c0a040103c0c42700120040f0304c36477000780aa6010240c007000140801048187000700010040f031dc3600700014040f0337888007
  | 7, 1, 8 => 0x1408e507818260070001408660304c700070001506040104c94007000280a6d0603c26007000ec080204818261b700014083f078182600700014080207b9026007000ec0a02060240c137000780a040103c0c0e700014080f030e0b400700014080f0304dc6e2700014040f3b04c88007000107c1c0781826007000ec0a04013501e06700014080204818260e700014da0c2f81826007
  | 7, 1, 9 => 0x14040f09911080070001404640304c88007003ac0a04013a80c0070001408410103c260070001506020784c880070001408027481826007000780a040101856007000ec140502008264a7000ec3c040103c0c1b700014080c07818260e7000140802032189400700014083207818260e7000b0088907818260e7003a00a047383c0c13700014080209929080070001408e60103c0c007
  | 7, 1, 10 => 0x14080207bbc260070007854040103c0c007000ec0a040304c9438700014080207819dc00700014080207818e2007000780a040117c0c007000141002048182600700014080207819da007001a80a020784c8800700014c204010240c007000ec14050103c2644700014084b0304dd800700014040f0321888007000280a023284c88007001cc08720304c70007000ec0a040100412067
  | 7, 1, 11 => 0x1410022581826007000151a020781826007000280aa601024260070001408023d04c94007000ec0a0f0304c70447000ec0a04011980c13700014080f1184c7000700014ca06098e08800700015e202048182600700028080f098e036007001207c02048182600700014080207819e0007000ec0a040103c0c5a700014080232818260070001408140103c0c007000780a080103c0c007
  | 7, 1, 12 => 0x280a300103c2600700014040609a008800700015e20c0781826007000ece604011c80c13700014081c0304c940070001432020784c00477003e00a04010bc260070001408020781826f77000780a04011440c507003d80a480103c0c1370001408f501018260070001408f40781826007000140857010240c0070501408080103c2600800014080f0304de600700014080207bc826007
  | 7, 1, 13 => 0x1408027e81826007000780a020312888007000154c090304c70007000140802080240c007000280a040103c260e700014380f0304c880070001408fc07818260070001408150781826117000280a190102426007000b0141e020081e0070001408063b92870007000ec0a6d0603c0c1370001408020304df65070028540020304c94007003e80a047c83c26007000780a041912c0c007
  | 7, 1, 14 => 0x280a048003c2600700014040f0304d384770001408190104c9400700014040f0304dfe00700011120f0304dfc00700014086e0102426007000ec0a040103c46137000280a040104c56007000ec0a023281826447000ec14040103c261b700014900233018264770001404520992888007000141e063b8e0880070001408170103c2600700015a60f0304c8800700014080f2904c70007
  | 7, 1, 15 => 0x280a040117c26007000283c050200812007004140b030103c0c0070001408490304c70007000107c0233018260070001432020784c880070281032320103c26008004100a040103c0c137000780b03010240c0070001408020784e04007000140401078188800700014080204819dc00700014080f0304c700e700014080207b90260e700014b80280818260070001408100603c0c007
  | 7, 2, 0 => 0x1404d10784c88007000ec0a040103ca41370001616020481826007000ec0aa6010240c137000780a04010d40c007000140802329482600700014080207c2826007000780a048483c0c00700014100f0304c00117000280a080103c2600700014041c0481826007000140806098ac7000700420080f0304e0e007000780a04011940c007004180a040103c26007000ec080f0304c701b7
  | 7, 2, 1 => 0x10380f0304c3600700014080f03434700070001408020781a18007000280a04011442650700014c204078187000700014085f0304c7000700014085e0304c70007000780a0404818700070001404d4078188800700010040609a00360070001404090304cde0070001404090304d5e007000b00a080781826007001f0080204818267b7000148c090304c70007000ec58044483c0c137
  | 7, 2, 2 => 0x14040f8904c88007000280a041912c26007000101e063b8e036007000149002048182647700014040f0304d4b1170000812060991036007004421e040103c0c13700014080204818ee00700280040f0304e1c0070007808020312836007000780a042183c0c00700014100f0304c700070001464082581826007
  | 8, 0, 0 => 0x140802078190c0070281004090304c880080001408020784d08007160100489078182600802810040f0304d380080001506040103c260073981408020481826008028104e0204818260080292008023301826008028081e06099112c008020081e06098e036008000140802079d82600716010040f0304c3600800014085b07818260070f01408020781800478028101e060992870008
  | 8, 0, 1 => 0x2810040f2904c8800853010040f0304c3600802808ca0f0304c88008028100468078182600802810040f0304d4a008028081e06099100050802810040f0304c006b80f0140802078188800802811400f0304c700080281004090304c360081d814080207818264a8000ec1405020081e13702810040f0304d9a008398780a040103c0c0081d9f00a040103c0c1385081140020781826008
  | 8, 0, 2 => 0x2c50080207818260081d8161e040103c0c1380f0140802078180042802810040f0304cf61185081408020304c9400802810040f0304dc6008028100489048182600816014084c078182600889814080207818260083c81408020781826008000ec0a0407818263877c0280a040103c260080281004e7078182600802810980f0304c0011805014084c0103c2600802810040f0304dd8008
  | 8, 0, 3 => 0x880140802078182600800014081c078182600702810045104818260080f01490040103c0c0081d81408a00103c0c1380501408020784c00d7802810040f0304c01168620ec0a040103c0c1380001408020304d000078a8140802078182600850814040f0304c8800802ac0040f0304c8800802810980f0304c7000802920080204818260080501408020784c004780f014080207ba80c008
  | 8, 0, 4 => 0x20081e060986c005081d8140802079e00c1380f01408020603c0c008000780a0207818880070f01408320103c0c0081d81408530103c0c138028101e06098e00047800014080f031dc700070f01408022883c0c008028100517078182600800285400207818260070001408d3078182600702810040c04818260080001404090304c880070281064020481826008000780a040101894007
  | 8, 0, 5 => 0x1d814040f0304c880080001408190103c260070501408020784c8800802810640225818260080f014080207818b400802810040f0304e3400802c6408020781826008398280a040103c260080001408020083c0c007020081e060986e3000802810920207818260081d81408020304c9400800014040f2904c880070281004090304c007b802810040f0304d6e00802810040f0304df6008
  | 8, 0, 6 => 0x14900204818260070001408026883c2600739814080f0304c7000802810045e07818260086c0280a040103c260080f0140802078240c008028123c02078182600802810040f8e818260080281004bf078182600802810040f0304d620088e0140802078182600850814900207818260080281236020781826008028117c0207818260081d814084c0103c0c13802810040f0304c00e28
  | 8, 0, 7 => 0x90014080207818260080001004090304c360078f8140802078182600800014040c04818260070f014da040103c0c008028081e0609910ea008028101e06098e0360080001408026a03c0c007029b40802048182600850810040f0304c36008028101e06098e08800874014080207818260081d8140802078182647802810040f1184c0011802810040f0304e1c0080281184020781826008
  | 8, 0, 8 => 0x3e014040f0304c88008000140802008240c0070501408022883c2600802810040f0304c000e8028c81002078182600802810041507818260081601408020481826008000280a040104c940070f01408020781800118029b4080c078182600800078080207818360073e01408020304c940080501490040103c2600802810052107818260080f01408020792c0c0080281004090304c00118
  | 8, 0, 9 => 0x63014080207818260081d810040f0304c36008028101e06098e20e0080281004650304c880080281004090304c700081d9cc0a040103c0c138028081e0609928880080281004d0078182600802810180f0304c001180501408020603c2600800014084c0781826117000280a020784c8800702810640f0304c001180501408320103c26008160780a040103c0c00802811120f0304c70008
  | 8, 0, 10 => 0x141e06098e088007000140802330182600702810640f0304c70008029180802078182600802c8c08020781826008050140802078bc2600802810a20f0304c7000800014080207818b40071d814080207818261b800014080609928700070f0140802078187000816014080c0781826008160140832078182600802812440207818260081d8140802078182644802920080f0304c70008
  | 8, 0, 11 => 0x1cc08023901826007028101e06098e0007b802810d00f0304c7000802810040f0304e3000802a9808020481826008029b408022f8182600802810046507818260080281140020304c940080501408020782426008028081e06099115e008028100406099280125802810040f0304c8a00802810040f0304dc000816014080207818260e8020081e060986c0124802810180f0304c70008
  | 8, 0, 12 => 0x28101e0609b8c700080501408020792c2600802810040f0304c01278028101e090304c70008000ec0a0401018264a70281004510304c005081d81490040103c0c13802810040609929000080501408020784d0800805014da040103c26008028124c02078182600802a80040f0304c8800800014da0c07818260070f0154c040103c0c0081d81408024483c0c1381501408020781826008
  | 8, 0, 13 => 0x828780a040103c0c008160280a040103c26008029b4080f0304c7000802810040f56818260080281098020304c940081d81408020603c0c1380281160020781826008000ec0a0207818264471d81408320103c0c1380001408020788c260070501408020784c001180001404650304c88007020081e0609928360080002808020784c360071d81408022883c0c1383e010040f0304c36008
  | 8, 0, 14 => 0xb008890781826007028101002078182600816014080f0304c7000800014080207948260073c8ec0a040103c0c1387d0280a040103c26008000154c0204818260071d81408027383c0c138028100406099280047802810b6020781826008028101e06098e0001180501408020784c70008000101e06098e03600702930040f0304c880081d814080207818267b8028101e4b0304c70008
  | 8, 0, 15 => 0x1d81408020792c0c1380f01408020803c0c008880ec0a040103c0c13894014080207818260088401408020781826008050154c040103c260081d814da040103c0c13800014080207818260e7028101e06098e000e2802bc408020781826008240107c020781826008360140802078182600802810040f0304dfc008028081e0609910004780f014080207818005081d8140802078240c138
  | 8, 1, 0 => 0x20081e060986e5200802810040609928880084f8780a040103c0c0080281004ad0481826008028081e0609910011180001408020304c560071d81408020781826118028101e720304c700081b8140802078182600850814080204818260083981408020304c94008000ec080207818261b7758780a040103c0c00802810040f0304c012483e010040f0304c007b80001408490101826007
  | 8, 1, 1 => 0x1d81408020781826388028081e06099103600800014c2040103c0c0070001408022f818260070001408022f01826007000780a04010240c00702cac0802078182600802920040f0304c0047802130040f0304c3600802a98080f0304c7000802810040609928360081d8b00a040103c0c13839814040f0304c880080501408190103c26008508780a040103c0c00802810040f0304c012a8
  | 8, 1, 2 => 0x1d8780a040103c0c008740ec0a040103c0c1380501408020784c0050800014080228818265071d8140802079c80c1381d814080204818260080f01409030103c0c00802810052c07818260080281004890304c9400802810040f0304d0a008020081e060986c0047802810048807818260086f8780a040103c0c0084b814040f0304c88008548280a040103c260080001410020781826007
  | 8, 1, 3 => 0x14040609928880070281064020304c940081b8140802048182600802918080f0304c7000802920040f0304c8800802c2c0802078182600802810040f031dc700080281004510304c940081d8154c040103c0c138000140832258182600702811a60207818260080001408570103c0c00702809120f0304c8800802810041c078182600802cb4080207818260080292008020304c94008
  | 8, 1, 4 => 0x29200802078182647802810040609928007b86201408020781826008020081e06099103600802810040f0304c0125802808180f0304c88008028c8040f0304c8800839810040f0304c360080001408020803c0c007028101e06098e00050802808a20f0304c88008028101e06098e08a00802810040f0304cde00802810040f0304d5e00802810040c0304c9400802810040f9701826008
  | 8, 1, 5 => 0xf1f00a040103c0c008000140802328182600702810040f0304d000080281266020781826008000280a04010242600702810a602078182600802810040f990182600802810040f0304c006383e01408020481826008028081e0609910007b80281004060992a62008028081e0609a948800800014086e0103c260079801408020781826008508280a040103c26008020081e060986e5e008
  | 8, 1, 6 => 0x28101e06098e0ce0081d8280a040103c2600824010040f0304c36008001f0080207818267b70001408090304c7000702920081c0781826008029b408020304c940081d814080207818265087b0140802078182600802812680207818260080297008020781826008028081e090304c880080001408021a8182600750814080f0304c700080f01408020781894008000283c05020081e007
  | 8, 1, 7 => 0x2811400204818260080281098020781826118028081e060991000118000149002078182647702008180f0304c360081601408020304c94008000081e060991036007020c8040f0304c3600800014080207818ee00702810040f9a81826008028081e4b0304c8800802008a20f0304c360080281004060992800118000780a0407818700070001004060992836007029b4040f0304c88008
  | 8, 1, 8 => 0xec0a04010240c137028081e06098e088008000107c02078182600784014080f0304c700085081408021a81826008028100539078182600802920040f048182600802ce008020781826008028100406099287000802810040f0304c013781da840a040103c0c13816014040f0304c880080281004060992a340081d814080f0304c700080501408027c83c260080281005360781826008
  | 8, 1, 9 => 0x2810040f0304e5e008029b4040c078182600802a9808020304c9400802cf008020781826008028081e720304c880080501408020784c940089d8140802078182600802810980204818260089d01408020781826008051f00a040103c26008000ec3c05020081e067020081e090304c36008028104e02078182600800014b802078182600702810040f0304c0111802808180f0481826008
  | 8, 1, 10 => 0x280a040784c700073981408320101826008020081e060986c001183e014080f0304c700080281004090304c00478398140802288182600802a98040f0304c8800802cf408020781826008020081e4b0304c360084b814080207818260080f014084c0103c0c00836810040f0304c36008
  | 9, 0, 0 => 0x2810040f390182600802810040f0304c70008160140802078182600802810040f0304c0011800010040f0304c3600702810040f2581826008029b40802078182600802810040f048182600802810040f0304c007b802810040c078182600800014040f0304c88007028106402078182600802810045107818260080001408020304c9400702920080207818260080281004890781826008
  | 9, 0, 1 => 0x2810040f0304c88008398140802078182600802810040f0304c004780281098020781826008000ec0a040103c0c137028114002078182600800014080f0304c7000702810040f0304c94008000280a040103c260073e014080207818260081d81408020781826008000780a040103c0c0070001408020481826007508140802078182600802810040f0304c0050802a9808020781826008
  | 9, 0, 2 => 0x2810040f0304c36008
  | 10, 0, 0 => 0x1408020781826007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 58
  | 6 => 67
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
  | 0, 0 => 0xcccc000fc700de7007c719f1c7e0787878601c03f6c00000000003fffffffffc0000001ffffe000001ffe0000001ffffe00e0000e30000000ffff00003800ec7e0007fe0000007fff8007ffc07f00ff9800e6db8e3333332bf1dfb7dffffffffffe00000000000000000
  | 0, 1 => 0x3f00fc3fc0000ff00ff0fc078f1fe0007fe0000000000000000000000fc00000000003fffc003f1de379f80000000000000000001fff000000000000000fffffffffffc700de7007c719f1c7fffffffff81c03f6c0fc000000000000000003f01e001ffe000000000000000001ffff000
  | 0, 2 => 0xe00f8000000fc00000000038070001fff801fff8007fff8000003f80fffffffffffc0000000003ffe0000071cc00736dffe0000001c0ecc00038e60039b6e38ccccccae0766df01c73001cdb0007fff800703806f3f0003ff00000000000000000000000000000000001fffe001c0e01bc
  | 0, 3 => 0xe00f8e03e00fffff00ff003807e181c73001cdb7ffffffffff03b36fbffffc000000003ffffffc00003fff8001ff80000000000001fff0000fffffffffff0000000000fffffffffc737ffcdb000000000000000003803e0000003ffc00000000e01c0007e01c07c00001fe01fe1f80f1c3
  | 0, 4 => 0xfff00ffc000000ffff000ffff8fe70000719f000007fffff801c0076c003fff000ffffffc0003ff001fc007ffe007ffffffffffffe000fffffc0f8fffe38fc0f0f0f0c03807ed81fff801fff8007fff8007ffc07f3f03fc0f00fc003fc03fc00fe1c39c000000000000000000000700000
  | 0, 5 => 0xe03e00000ff00ff000000e181f8001e01f800007f807fe03c07000003ffffffffc000000000003fff8001ff8001fffffffffffff01fcfc0ffffffffffffffffff03f87fffe0007fe0007fffffffff800000000fc000000000000000003f1de0003fe0ffffffe001ffffffff8ff1ff
  | 0, 6 => 0x3f00000000fffffffffffc0780001fffffe0007ffffff8000003fff00fc00000000003fc03fc3f01e001f8001ff8001ffe0001ffe000fe0300000000000000cccc000fc700de7ff807fffe00007fffff87fffc7fc00000000000003fffc003f1c0379c7ff0000001ffe0000001ff0fe00
  | 0, 7 => 0xfc000ffc000000ff00000fff80f0000000000007ff800000000000003f000000fffc0000003fffffe0006000000000000000000001fffffff00000000000fffffffffffffffff81f807e1fe07ff807f80781fc3873f03e0000003ffc00000000e01c0007ffe007fffffe0001ffe000fe03
  | 0, 8 => 0xfffff000000000000000000000007ffff801ffffff80007fffffff80c0fffc000003ffc0000000001fc0000001fffffe001ffffffe00001fffc000ffc000000ffff000e0700de01c73001cdb000000000000000003803e38cf8e3ffc00000000e01c0000001ffffffffe0000001ffffe00
  | 0, 9 => 0xfc000ffc00000000000001f88020000000000000006666000703806f3803e38cf8e3fffc3ffc3c0e01fb7ffffffffffe001fffe001fff01fc00000fc0000000ff00000fc000f07e07f81e01ffff807f80781fc38700fc03f0ff00003fffffc3f01e3c7fffffffffffffe0000001ffffe00
  | 0, 10 => 0x38e60039b6e38ffffccae0766df7007c7fff1c7e07ffff8601c03ffc00000000003fffffffffc00003fe07ffe007fffffffffffffc0effbf00000000000fff0000000fffff007007c7ffffffe07ffffff81c03fffffffffffffc003fc03fc3f01e3c607e01f87f8000000000000000000
  | 0, 11 => 0x3f00fc0000000ff00000fc078f001f807e1fe00007f807f87e03c78ff03e0000003f0000000000e01c01ffffe000001ffe0000001ffffe00fc000ffc000000ffff000fff80fe7e38cffe32480000000000fc4c907fffffffffffffc0003ffc7e3fc8600001f80000001fffe001f8e01fc
  | 0, 12 => 0x3f00003fc00000000ff0000780181f807e1fe000000000007e03c0000fc03fffffc003ffffffff01e3fe07e01fffffe001fe01fe1f80f1e303f00fc3fc0000000000000000007007c0000007e0000000001c038000e39800e6dbfff333332b81d9b7c07e01ffff80001fffffe1f80f1ff
  | 0, 13 => 0x3fffffffffffffffffff0007ffff007c719f1c7e07ffff8601c03f6ffffffff0003ffffffc003ffffff800001f80001fffffffffff8001e0fffff000000000000000000000007007c7fffffffffffffff81c03ffff03e3fff8e00000000000000000007ffff87fffffffe01ffff80ffe3
  | 0, 14 => 0x3fff003ffffffccccfffe077fdff007c719f1c7e0787878601c03f6c00003f0ff00003fc03fc000003c607e00007300001fe01fe1f80f1a203f00fc3fc0fffffffffffc078f1800000000000007f807f8000000000fffc00ffff8e3333332b81d9b7df81f0000001ffe0000001fff0e00
  | 0, 15 => 0xfc3e00000ff00ff0fc000f1fffff80000000000000007fffc0000fc0000ff000000003fc3f01e007ffffffffffffffffffffe000000000000000000000000000000000007e07ff1ff1ffe0787878601c03f6c0fc03f0ff03ffffffffffffffffe00000000000001fe01fe1f80f1e3
  | 1, 0 => 0x3fff0039b6fffccccccae077fdf01c73001cdb71c6666665703b36f800000000003ffc0003ffc001fc063fe0e39838e0000000001f8ff024e00f8e33e38ffff0f0f0c03807edfe38cffe3248e380198028fc4c907f03fc0f00ffffc00000000fe1c01f81fe000001ffe000000007f0e00
  | 1, 1 => 0xfffffffffff0000000000fffff007e07f8000007ff807f80781fc38000fc00000003ffc0000003ffffc01c01f1c67c71f81ffffffe0700ffffc000ffc000000ffffff0ffff8ff81f807e1fe00007f807f80000070c00000000000003fffc000000000000001f80000001fffe001f8001e0
  | 1, 2 => 0xffffffffffffffff00000ff800000000000007ffffff80000003ffc00000003ffc0000003fffe001c01f1c7fc7ff81e1ffe1e0700fdf1ff070000000000000000fc7f80001c73001cdb7ffe6667fff03bfefff03fc0f00ffffc03fc03c0fe1c3807fcc000001ffe0000001f8efc00
  | 1, 3 => 0xff8e6fff9b6fffffffffffffe6ff01fff801ffffff80007ff8003f80c00000000000003ff3000381c037800000000000001ffffffe00001ffe00f8fffffffc0f0f0f0c03807edfe38cffe3248e3999999a8fc4c9040fc00000000003fffc003f01e00000001fffffe001ffffffe00001ff
  | 1, 4 => 0xe00f8ff3ff8fc0fff0ffc03807fdffffffe1fe07ffff807f87fffff8fffffffffffc003ffffffc00003fe071cc000001ffffffe001c0ecdbc03fe6fc3ff60000000000000000001fff801fffffffffffffffffffffffffc000003ffffffffffffffc0000000000001ffe00000000000000
  | 1, 5 => 0xffc000000ffff00000000fe01f8000000000000000007e03c003ffffffffffc0000000003f01e00007e01f87f80001fffffe1f8ef1ff038e60039b6fffccffccfe0766df000007fffff8007ffffff800007fffffff8cf8e3fffffffffffffffb7ffffe07807fffe0000001ffffe00
  | 1, 6 => 0x3c03f00000ff00f000000e01c73001ffff1c66667fff03b36fff03fc0f0003ffc03fc0000fe1c39f81f1fffc71f81ffffe180700fdb038e60039b6e38fffffffe0766fff007c719ffffe078787ff81c03f6c000000000000000000003ffffffff8001fffffe001ffffffffff01ff
  | 1, 7 => 0xfffff0000000000000000fff80007e0000000007ff80000007ffc000000003ffff00003fffffc000003fe3fe0e39838e07e00001e7f8ff0241ff071cc1c70000f0f0f3fc7f8127ffffffffff80000000000003f80c0ff9800e6dbfffffffffff1dfb7dc01f1c67c71fffffffffe0700fdb
  | 1, 8 => 0x3f00fc3fff000ff00ffffc078f181fff801ffffffffffffffffffffc0fc1c00071c0fc3c3c3cff1fe049ffffe000001fffffffffffffffff03fe60039b6fffccccccafc77edf7ff807e1fe00007f807f87fffc78c0fffc00ffffffc0003ffc001fc06000000000000019998001c0e01bc
  | 1, 9 => 0x3f00000000000ff00ff0fc078f181f807fffff8007f807f87e03c7fff03fc0f00fc00000000000fe1c38071cc00736dc71ff99ff5f8efdfffc000ffc000000ffffffffff80fe01c73001cdb7ffffffffff03b36f80e39800e6dbfff3333fff81d9b7c071fe00737ffff999999fc0ecfbe
  | 1, 10 => 0xe00f8e33e380000000000000000001fff801ffffff80000078003f80fffffc000003ffc00000000e01c00071cc00736dc71ff99ff5c0ecdbefc000ffc000000ffffff0fff80fe7ff807fffe0000000000000000003803e38cf8e3f03ffc3ff00e01fb7f8001f80000001fe00001fff01e0
  | 1, 11 => 0xfffffffffffffffffffffe0766df01c73001cdb71c7fffffff03b36f80fc03f0ff00003ffffffff01e3c7ffffe00007fffe000001fffffe00e00f8e33e38ffff0f0fff03807edfffff801cdb000000000000000003f03fc0f00ffffc000003c0fe1c39ffffffffffffffffffffe0700fdb
  | 1, 12 => 0xffff000fff80fe01c00001cc00007fffff8703b06fbf0003ff0000003fffffffffe03fff81f1fffc71f81e1e1e180700fdbffffffffffffff0000fff0007f0181fff801fff800000000000000003803e38c0003ffffffc0000e01fb000000007ffe0000001ffe0000003
  | 1, 13 => 0xfc0f8e33e38fc0f0f0f0c03807edfe00cffe3248e3999999a81c40907f1c67ff1924000cccccd47e26482001fe00007fffe000001e0000e0003fe6fc3ff6fffffffffffc77eff81c00001cc00007f807f8700306880fc000000000000000003f01e001f8001ff8001fffffffffffffffff
  | 1, 14 => 0xfffffffc00000000000000000000000007ffffffffffffffffffffffc0fc000000000000000003f01e00007ffe007fffffffe01ffe000fe0303fff003ffffff00000000007f007007c7ffffffe0787878601c03ffffffffff0003ffc0000003ffffc01f8e33ff8c9238e000066a3f13241
  | 1, 15 => 0xffffffffffffffffff00007ff81fff801fff80000000000003f80c0fc03f0ff00003ffffffff01e3fff8001ff8000001fffe001fff000000000000000fff00ff00f03f870e7e07c7fff1c7ffffffffffffc3fff800038c0000003fffc0000e003b1c7ff1fe7ff1ffffffffffff0fffb
  | 2, 0 => 0xfff0000fff00000007e07c7fff1c7fffffffff81c03f6fffffc00e6dbfffffffffffffff7c00000000001fffffffffffff01fc038e6000000fff0000000e0766000ff838e60e381f8787879fe3fc0900fc000000000000000003f01e001f8001ff8000001fffe00007001d8
  | 2, 1 => 0xffffffffff0000000000007fffff8000000000000007fc0ff9800ffdb8e33333feb81dfb7e07ffe007fffc719999995c0effbfffffffffffffffff00ff0ffffff1f007ff19f1fffff87878781c03f6ff0000000000003fffc003ffe037807ffe007ffffffffffffe000fe03
  | 2, 2 => 0xfc000ffc000000ffff00000000007e000000000000000000000000003ffffc000003fffffffffc0000001ffffff80001ffffe00001fffffe0fc000000000fffffffffffff80007007c719f1c7e07ffffff81c03f6c00003fffffc0000000000000000000000000001fffffffffffffffff
  | 2, 3 => 0xffffffffffffffffffffffff80fe7fffffffffffff800000000000003ffffc0000000000000003f01e001ffe01ffff81ffffffffffffff1fffff00ffffc0000ffff000fff80fe7e00001e000000007f80001fc0073ffffc000003ffffffc003ffffc01ffffe0000000000000001ffffe00
  | 2, 4 => 0xfffffffc000000000000000000007ffff8000007ff800000000000003f03fc0f00fc00000000000000001ffffffffffe00000000000000000fffff000000fffff00ff0fffff007ffffffe0000007fff8007ffc07f3ffffffffffc003fffc0000000001ffffffffffffffffffffff80f1e3
  | 2, 5 => 0xfc000ffc0000000000000fff80fe7e0007fe0000007f800007e000783f0003ff0003ffffffc003ffe03f9ffe01ffff80001fe01fe1f80f1e3fffffffffc0fffffffff0ffffffffff807fffe00000000000000000000fc03f0ff000000000003f01e3c7fffffff8001ffffffffffffffffc
  | 2, 6 => 0xffffffc3fc0000000000000000007e0000000000007fff8007ffc0003ffffffffffc003fc00003f0003c007e00000001ffe0000001f80f000fffffffffff000ffffff0ffff8fffffffffffff8007f807f80000000000000000003ffc03fc03c0000001fffffffffffffffffffffffffe00
  | 2, 7 => 0x3ffffff0ff03ffc0000003ffffc01fffffffffffffffffe001ffffffc03f00fc3fc0ffffffffff00000007fffffe1fe07fffffffffffffff8fffffff0ff00003fc03fc3f01e3c607e01f87f81ffffe01fe1f80f1e3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d2426d4892410ddcc000fdf04fe704fc719f1c7e0787878613c97f6e492564a95b7fffffffffd28b4001ffffe902401ffeaaaaaa1ffffecbf2d68f39a106dbffff5506fbffedfe9217fe4492497fff8007ffc27f1bffb9b5eedb9e7773376bf7dfffffffffffffff249555555f2080134
  | 0, 1 => 0x4bf28fc3fc0249ff00ff0fd07bf1ffb6bfff6ffc925555557c82004d3ffdabff6a49b6ffffd543ffffffffa484900000924aaaa001fff08c8ff6d7ffedfffffffffffffffd4fe796fef9dfbeffffffffffb7dfff6d2fca12048009255401543f41ed87ffed4902400db6aaaaaa1ffffecb
  | 0, 2 => 0xf09f8401200fd255555006fbaf65c84944949002497fff8002515580ffffffffffff6dbfffeabfffe13f96f9ef6ffbffffffffffffd5fedbe278e62579b6e38ccccccae0f66df5be7bdbfeffedb7fffd57f57c26f3f490bff2248002aaa800241002696a0856f9124925fffe001d5f09bc
  | 0, 3 => 0xf2dfdf03f40fffff55ff06fbffe5dbe7bdbfefffffffffffff57fb6fbffffd20480249000000024100001fa485ff9124925fffe001fff09fc6db6a6d5a920000000000b5d2ffffff7bfffeffc925555557c82004d3cb7f5004803ffd5555541beffd9697e51f07e80493fe01fe1fa0f7c3
  | 0, 4 => 0xfff6affda926dbffff550ffffffff96b479dfa836dffffff837dfff6d24a57f022b6493fc0003ff4003c005b7a006edb6da0001ffe000f603fdbfafffebafc0fafaf0cb7d2fff816de801bb6edb2aaad57b7dc23209910a459548927fc03fc12355039e5ad0802400db6aaaaaa0df7fecb
  | 0, 5 => 0x42d28f03f40249ff00ff06d07be1a5f9425e91f924aad52affe83db5e4925495224bffd555554128b4269fedafffdbfffffffffffffffa9fcb40d7b7edffdb6aaffaaf02f849e7fb6bfff6ffffffffffffed3684d3ffda9204801b6d5555543ffffd961a4057fdbfe001555555f2080134
  | 0, 6 => 0xdbfbddab76dffffffffffff2fb61816dedbed495b6d5552a80003dcdd2fca360dd00927fc03fc3f41ed87fa485ff91244935554aa1208f737fd2426d4892492dddd000fff84fe7ffb57fffe936dffffff87ffffffff490bff224924bfffc003ffe13f9f7ffa902401ffeaaaaaa1ff7fecb
  | 0, 7 => 0xfd242ffc892492ffff000fff84fe4924ac952b6ffffffffffa5168003f49092095b52495556abfffe11912492b254adb249555555e4b25ecb000000000006db55555506fbff65a5f947e1fe0249552ad50495c24a3ffffd204803ffd5555543ffffd9605b7a006edb6da0001ffe000f603
  | 0, 8 => 0xfffff481200924000000090400007ffffa41bb6fffaaaaffffffffb2c0b6f4004802db40001540001ec06000016fdbfe001555555e0000134fd242ffc892492ffff000faf84de5be7bdbfeffc925555557c02004d3cb7f7cefdf7fffffffffdbefffb6000016fdbfedb7ffffffedf7ffff
  | 0, 9 => 0x48200480000000000000015000205a8215be4492087777000707826f3c27f78ef8f7fdbc3ffc3c9eebfb7fffffffffffb6dffff55ffff09fc49200fc0880000ff00000fd000f05a06b81e01fedb007f807817c20736fca3faff01b6ffffffc3fcbefc7ffffffffffffffffffffffffffff
  | 0, 10 => 0xb78e6b7f9b6ebaffffccaeafe6df704fc7bff5d7e07d7d78613c97ffe492564a95b7fffffffffd28b40016fbff6fffffffffffffffd5fffbf000000000006db55555506fbff65f04fc7bfffffe07d7d7d793c97fffffffffffffedb7feabffff51efee97e51f87f8000154015412000120
  | 0, 11 => 0x4bf28fc1a80249ff00550fd07bf1edfdeff5ff6db6ffd57fffe83df8ff6fe9204803f014141402df4bd97fffffb56edbffffffffffffffecbff6d7ffedffdb6ffffaaffff84fe2418424010000000000000a8049052bef520ddb6db40003ffc541ec87fa485ff9124925fffe001fff09fc
  | 0, 12 => 0x2d280037402490000ff00007b01a5f947e1fe0124ff807f87e83df8d2fca3fffffc927feabffff41efee97e51fffffe493ff55ffffa0f7f7dbfbdfebfed924aaaaaaf9000090796fea009007f2282828013c97b2edf3dc95e6dbfff777776babfdb7c97e51ffffa4493ff55fe1fa0f7f7
  | 0, 13 => 0x2dbdb7ffffb6daaaafff0007b9bf84fc79df1c7e97ffff8637dd7f6ffffffff6a4bffffffd543fffffffb6d2bfd5bdbfffffffffffe5a1e0fffffdab76d924aaaaaaf9040000796fefbffffffffffffffb7dfffffffffffffffe492aaaaabe410026897f7bf87fdb6dbfe01ffffa0f7e3
  | 0, 14 => 0x27dff257ffff7dccccfffe0f7fdff96fef9dfbeff27d7d7d793c97f6c00002d0b700002a802a80000024097e51f87f80493fe01fe1fa0f7e3dbfbdfebfedffffffffffff2fbf1812004812a0124ff807f8240280009f7fc95ffffcf33333bbf83d9b7dffffe902401ffeaaaaaa1ffffecb
  | 0, 15 => 0x4bf28fc3fc0249ff00ff0fd07bf1fffffa409007ffaaaaaa87ffffb2d2fca120dd009255403fc3f41ed87fffffffffffffffffffffb4da1349249592a56d924aaaaaaf00000007a4fff1ff1fff2787d78793e97f7d2fca3f0ff01b6ffd57fc3fefffd600000000000492aa00aa0da0f6c3
  | 1, 0 => 0x27dff257bb6f7dccccddae0f7fdfdbe7bdbfefff9e7777777f07b36f8000000000009240001540001ec061a40418810400000000012080024f2dfde33e38ffff5f5f5c6fbffedec18ca541048c300198028b844906d035c0f00ff6d803fc03c0be1039681ae000001b6c00aa00005f0808
  | 1, 1 => 0x6db6a6d5a920000000000b5d2fffda06b814016edb007f807817c20212fca1204801b6d5555543feffd97c13f1c67c71f81e1e1e184f25fdbfd242ffc8926dbffff550fffffffa5f947e1fe0124ff807f87e83df8e400024a000124bfffc00128a0001b2401fd1100925fffe001fe501e0
  | 1, 2 => 0x92495b7edffffffffffff4a2d09a000004952b6800555555780000003ffffd204803ffd5555543ffffd97c13f1c7fc7ff81e1f5e1e4f25fdf0d2020800000000000000904000013c7312bcdb73ce6666ed707bfefc9010805004924801540000be1039ffffe902401ffeaaaaaa1ffffecb
  | 1, 3 => 0xffef7fffdffffffffffffffff6ff0049400090012480002a80003d80c9410ad52249043ff30003a3c13780000000000000000000000000000e09f8f7fffffc0fafafaf2792fffa418424010006188888880f84c9076fca36a4801b6ffffd543fcbed86000004a912400000000000000134
  | 1, 4 => 0xe09f8f73ff8fc0faf0fac2792ffdffffffe1fe07ffffaaff87fffffafffffffffffe492aaaaabe41002696f9ef6fb125ffffffeaa1d5fedbefffffffffff924aaaaaaf904009a0049400090036daaaaaa837dffb2ffffff6addb7ffffffffffffffd972492a000001ffeaaaaaa0945a000
  | 1, 5 => 0xb7c892000aaaa000000009a6dfdeed5bb6db6ffd57fffe83db0fffffffffffedb7feabffff51efefffed5ffffa4db7fffffe1fffffffb78f727f9bffbeccffccfe2fe6df4924adbf6ffc925555557800004d3fffffeefdf7fffffffffffffffb7ffffe97a47fffeabfeabfffffedf
  | 1, 6 => 0x3c03f00000aa00f000000a13c7312befff1c6666777f07b36fad035c0f004b6d803fc0000be1039fb7f5fffd75fa5ffffe19fff5fff278e62579b6e38ccccccae0f66df704fc719fbefe078787d793c97f6c000000000000000000000964bd97fa485ffdbfe925ffff55ffff09fc
  | 1, 7 => 0xfffff481200db65555000fff84647fb6ba400007ffaaaaaa87ffea32000002dfb748002aaaaa8000002681ec0e18838e05a00001e7208a0240d2021cc1c70000a0a0a390400127ffffffffffc925555557c8215cdfffffffffffffffffffffffffffffc13f1c67c71fb7ebebeb8df7ffdb
  | 1, 8 => 0x4bf28fc3fed249ff00ffffd07bf1816de801bb6fffaaaafffb7dffb2c090140005140fc14143cd20b4001ffffe902401ffeaaaaaa1ffffecbfffff6d7bb6fffddddddaffffffffffb57e1fe036dffaaff87fffffae4b6f64addb6db6aaabffc001ec076a0844a9124925bbba001d5f09bc
  | 1, 9 => 0x4bf284812002495500550fd07b61a5f947ebfe9124ff807f87e83dfdc90108050048000000000003410384f1cc4af36dcf3bb99bb5dbefffffd242ffedff492ffffaaffff84fe13c7312bcdb77deeeeeed757fb6f89f3dc95f7ffdf73333fff83ddb7c4f1ee4af37fe79999999fc1ecdbe
  | 1, 10 => 0xf2dfdf3bf7d924aaaaaaf0000088004de800916c9200000078001580fffffd204803ffd5555543ffffd964f9cd6afbedcf3ff99ff5d1eedbeff642ffedd26dbffffff0fffd4fe7ffffffffffc925555557c82004d38b7e3ccfde3f27ffc3ff1be5ffb7fa485f81100925feaa001fff09e8
  | 1, 11 => 0xffffffffffffffffffffffaff6df13c735bfefff1c7777777f07b36f92fca3faffb4927feabffff41efc7ffffe90245bffeaaaaabfffffecbe2dfde33f7dfedf0f0fff2797fedfffffffffffc925555557c82004d09035c0500fe490000003c0341039ffffffffffffffffffffffffffff
  | 1, 12 => 0x49255550006fb84645be315bfee936dffffff8757fb6fbf490bff224924bfffc003ffe13f9ffffffffffffc9f5f5f5f6fa5ffffffffffffffb6daaaafff9047b9b816de801bb6c92000055780000003cb7f7ce6843ffffffd541befffb600000004ada000000155e0000000
  | 1, 13 => 0xfdbfaeb3e38fc0f0f0f0cb7d2fedc8008c942248c311199128104000120c236a1924000888889454024820012a00005b248000001e0000000ffffffffffffffffffffffffffff81e105a1ee0124ff807f87403968b6fef5204802db55401543f41ed87fa485ff9124db7fffeaa1fffffff
  | 1, 14 => 0xfffffffffff924aaaaaaf904009a000005bf6ffb6dfffffffb7dfffff6fca1204801b6d5555543fcbed8605b7b206edb6dbfe01ffe900f60302dbd00376db6d0000fff0007b01f04fc73bf5d7e0787878613c97ffffffffff6a4bffffffd543ffffffe90e32900c9228a000066a2a03241
  | 1, 15 => 0x95b7edff924aaaaaaf000009a0049400090000000000000001580d2fca3f0ff00927fc03fc3f41efc7fa485ff9124925fffe001fff09fc00000000000492005500002b84047ffffffffffffffffffffffffffffc0103ce204124bfffc001bee13b1f7ffbff7ffbffffffffffff7fffb
  | 2, 0 => 0x249500256db6d0000fff00050007fffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000db6aaaaaa0df7a8c8b7cf7001000fff5555550eaff6450690106204100d82828286c3680912fca360dd00927fc03fc3f41ed87fa485ff9124925fffe001fff09fc
  | 2, 1 => 0x6db55555504a2d0000000012a4490000000000000004d09f7b895ffdb9e73333feb83dff7e4f3dc4af76dc719999995c1edfbffffffffffffffffffffffffffffff04fef19f1eff2787878793c97f6ff490bff224924bfffc003ffe13f925b7b256edbfffffffffe945f603
  | 2, 2 => 0xfd242ffc892492ffff000da6809a7e921240000000000000048200003fffff6addb7ffffffffff69b4001ffffff83501ffffeaaaa1fffffebff6d7daa56dfffffffffffffd464704fc79dfbefe07d7d7d793c97f6c00002dfb7fc002aaaaabc00002692492b254adbfffffffffedf7fecb
  | 2, 3 => 0xffffffffffffffffffffffffd4fe7ffffffffffffffffffffed3684d3ffffd204802db55401543f51ed87fffffffffffffffffffffffffffffff6affffd2492ffffaa0fff84fe5a02101e009249007f800017c2073fffff6a4803ffffffd543ffffd96db6d490240000000000016ba5ecb
  | 2, 4 => 0xfffffffda92924aaaa000904009a7ffffa409007ffaaaaaa86d368002d035c0f00fe49002a803c0100028db6d4dab52400000000012080134fffffd83740fffff55ff0fffff65fffffffed496db7fff8007ffc27f3fffffffffff6dbfffeabf69a0269ffffffffffffffffffffffedf7f7
  | 2, 5 => 0x6d2426d48920000000000b5d04fe7e9217fe4490007fd50007ea007d3fdb5fff224bffffffd543fff53f9ffed5ffffa4493ff55fe1fa8f7f7fffffffffd2fffffffff0ffffffffffb57fffe90005555550482004d126ca1b06a000000000002d40afc7ffffffffffffffffffffffffffff
  | 2, 6 => 0xffffffc3fc0924aa00aa090400907e9216d40002497fff8007ffc2323ffffffffffe493feaaabff5003e9b7f7a902401ffeaaaaaa1fe5f6c3fffffffffffffffffffffffffffffffffffffffdb6ffd57ffec2284d2402540a00b76d803fc03c08a0001ffffffffffffffffffffffffffff
  | 2, 7 => 0x3ffffff0ff03ffffd57fc3fffffd7ffffffffffffffffffffffffffffdbfbdfebfedffffffffffda2d0907ffffff5ff6ffffffffffffffffafffffff0ff02db7fc03fc3f51efc7b7f7bf87f81ffffeabfe1fe5f7e3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 318 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 318 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 318 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 318 then wireAt i else 0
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
  | 5 => 1
  | 6 => 31
  | 7 => 614
  | 8 => 557
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe13be553
  | 6, 0 => 0xe5cd3bb1e5a9c753e27191a8dbd2796bb8c443e1b60867d5af92ad63a63d40679e0cd85a9d7e20d29b3ea98495d35e0f928d44868faf21217df1756978d7b08473711e996c38296463a5f72b60b7bda65ab6fbef529e7f4c4f5865c347022a472c2e1dd529021a741d71a1c71008a00b0afd6ddb0aef5bc10549c06c
  | 7, 0 => 0x1b1bdf051aa030a61a82b8fc1931313f18fa9369185e48ea17c643f81749637517294bbb17219a4d16db87d516aed34e166030cc13db80c4137d159a1302902812b0971f12344f22120d0f3e10f0ded71090d4930ff491300f951dac0f944e600e56e7f80e02eb100d7abef60d69f8b30d634f9d0cf472090cd582ae0c51f0e90c495abd0c451f2e0bb16cc90b4e86960af91c830ae101ee0a448bfe0a35e04f09c3526309ab03ee0975d7d208ff05a50894db8b0789692e06d8467d06d3d5a70693111506702c4b05f64e7405ec455c059368410562d82e04f27c6e047e33be0469870f0313334202f1115b0298add00285c8da019d61e401701e9d00e34541
  | 7, 1 => 0x3278888631fa49f931b1172130e2f8b830be633530bb446530166e862fc5c9d62f3605002f30353c2eecde952ea2529b2e36f3962e2d98992dd1e7c02d3c4e342c46766c2b92157d2b87e9732b7c66cd2b3be98d2b03ffa72b00915b2a6230c029ffda8d29d8b8d129c92c4f299da08428fb3b4428e7344628c82b4228727a442829122c278b7ca5276fbca3268b58172604191425b1f571259602d1258993a225771f2b255ab8c624a7126b2409cb522378220f214186472095c482205b4efb20525893200418631fd4b6831f83d1e61f5c86281e7de7211e777df81e6a217b1caf01861c9de1971c71e4881c1b4f211b8667f21b6db82a1b5a390f1b1e071b
  | 7, 2 => 0x54c5c3a154c440855476faa35463fdb554323c2253ba1c825392541d537ca56d528bda6c5127d9684fbbe0534f3d0cc04f0922304ee0a3f94ea8df604d9b1f0e4d9065bf4cdeec904af7ca6349b1e552498de1cf494dc8ea491384b7489bf204467018b646168c2a45d1dfad45553f884434ab2043c02be142b7951a4230800941d6f37d41795f664090221340777f62406c7ca23f8ec7693f0ca2f23f0028873ed3e4373ea0d5ee3e0eeced3d5acb853cc63f523b8dcaae3b4f2ebc3acbca7e3ac8ab9f3a12801f39c351b33926d0fb3878e26b37f4399a37235dc336e9b4de3674f5543620580035d2ac593580e82b352a87163442dad03312508032f95b23
  | 7, 3 => 0x70fd26b7708c04e07047e4446f776f6e6ed9ebf36e295eb96e13b0096d97da976d25bd346bfb4b7e6b2975c86ac05b686a2a681b69d17f0b6989a0f669031582686cbb4268631a7e68493ead682b5ec4679e92206770f194673f4c28666906cc65cb6ba365a07173646f49c6642d229563e0daa363686534631001db62ccf2c4628ff35b61b8fef3616d90ec6105ed176101f15c60c2b5c8603d677f6039df885ec9c80b5e7a48b85e77ec1a5e0501665dbf7c615da9cdb15d81b6995d2df83f5cbea7345bce6d9b5bb272975a9eb6445a82492a5a5679105a3f1ea55a18f8a0587d3034580f9c8b57fc45db57df5c555780e50357105f8756832d6154ff0d66
  | 7, 4 => 0x8985c13e8959ec9e89260e28880948ff872c744a867a87588645f255861c2e0f85caad4c8550838c84e61be584c31ad4845e76be842f35f48418d0d183a1def083276b4f8303c5de823aeeab81d34bb581a401858168d1ec80b06233809ab383801ee4e3801ede117fbbfeb07f34ac6f7eeebb767ea358697d475ee27bdf4c367b7c66037b3c6fc47ad042277ac958e87a8b82d67a2ce2f8799058d5796f7775794fb8d079166a9a7900bbea776d562d7713c9a176981fb5768628ac765476527603029975fda0f175a999bc74d11cd37497e3b57429c6ea7415c86473fad5ba73dba2437375947c731551ac72bd88f772562a0c721be5d971bb6861719899b9
  | 7, 5 => 0xa20951b7a1bba7cca00816c69fac8b849f774de49f73db939ee8402f9ed032089ecfa8da9e6d2d9b9e5b78069e5494c79dba3eba9d8085719d693aad9d56dcac9d4cdf899d1992669c7455d99b75d31c9b69b2ca9b3bcf879a9081629a90102d999572f69989058798ede311979656a29791c134975b89c1971cf56b9667385795d53d9c95ae6ec994b4569093da54a19387512693646bf0929de29c926ace639267466c91ef0dee91a06b6c916f65b490a7af9c90892e689063591e8f9cdb348f212ce38f1981a38f1371988ef38f198e4e612b8d4c72af8d32f1478cd964bb8cafb00e8c492e8e8b333b408ac96ee18a6c67b38a4cadd089fa684089a81592
  | 7, 6 => 0xbd6812adbd0f724abc9c0c5fbbfe3380bb878fc6bb34bab4bb3314debb1884c3ba4cdd92ba1b9cc9b9042b79b89a4bd5b846c6edb7f81430b777c4cfb72f2cf1b6c11026b6223002b60cddb8b5f18713b5e76f9bb5cf45d4b55bb435b5582c3eb5179399b2df2d80b21132e4b20a6775b151df95b11c225ab0b93c27b01f7f16afa095e0adcaebecadc0bf04ac65e7a8abfe9dd5abc4f88babbbaa1baafa63baaa66fef0aa5056b2aa1d5a1ca920185fa84c7657a830697da7ce4ed5a7b400a6a6f4aca9a6572dcea626a7f1a5aec798a544fc09a5131d6fa4dddfcfa454e127a3b624f0a3120dc9a30fcab5a2d4b0bba2d128c4a294f7bea2754b28a23cb56b
  | 7, 7 => 0xd3c8e790d3984e2ad34f0269d2053240d202a09cd1d9f268d1b12bfdd1a91410d1a4b4c8d19b7059d16ba524d0e5cc5ed0e5aa67d06b46eccfcce651cfa4cb5dcf8088dccf7276c2ce9ae0cdce4da72fcdf784aecdbe22e3cd88a925cd3d5fe9cc478247cbedf5bbcb214f4fca3e3972c952a32ec94813a0c861f688c81f2730c802a480c77d6521c7778c84c6ebced0c6e1bd74c6ac3bd8c67ed741c639282cc6380503c5fd924fc5c6048cc5b4b80ac56630fac55a2346c506b13dc4f21ff2c491dd22c3cfae4fc2d1988fc25f657ac21038f8c1a029c6c18604b2c11c134cc07bc80fc059c81fc047c27ec03e47a5bf9eb5febf4c849dbdab94d2bd816734
  | 7, 8 => 0xea5ac554e9d2a346e95de944e8f0a037e8a59ddce85a06bfe83190e8e7f9ecdfe7e1bd1ee776c717e744fa7de668c321e630e206e604cd1ce5d9d306e592816be4f43369e4d3fea7e37f4679e36cade1e243d4c0e2269ec9e2134819e20e9720e18d4dece10ba643e0f8803fe0c3e70de08e32fbdfcc4edcdfc005fcdf293675dedfcd84de97e035de8d753ade635fcdde1a2cf5ddf25f6fdd99ddf7dd777b33dd3d3700dd191330dc9b34e1dc71d6f2dc16dd87db8b9fa6db126aabdae8fa02da584788da17b84ad98405e5d9540efed8c02ba6d86c86d8d74b9fccd7244ef1d6dac6d3d682427ad61e9a62d57f5945d4f9c91cd46a1c4fd40d082cd3e17c61
  | 7, 9 => 0xffd35075fdc0814afce43c25fc6ba056fc098cb2fa2ef616f9ceb346f905cab7f8e60afef85763bff82af933f7aedcd5f75b0221f6be1b59f5e99d22f4f61812f4cad83af4959a9af48c562bf3e928d1f2426102f0b3f493f0b138d6f0806e1df05a6807f040f900ee5c41c7ee573222ee4424d3eda63b9ded853575ed5c2079ed10be9eecfba301ec3446d8eaf38a52eab87239ea7269cb
  | 8, 0 => 0x1795e897165c07191472a59a145fd9fd143b447a13e066d313741cbf13172ba712afea60127e08431203cd3d12034bf411aa665d1134d98b11337061100673930f5790440f3fa5900f2555520f0eb80d0e0815b50d82bce40d1f0d050ca67d530c96cc030c8c6ab90c773f860c5d09e50c0d30c80bfe0a830b907baf0b15f2c70ab35a530a7b81a90a6e173a09de22d10958a75709362f25091c8009090539cd089092cb07db97c8072f7f9a06eb5efe069910f8068a022605dedabf05133d1404d9263804c063540455b239030b9f2e02364b0c021425eb0207384501dbcf08012c952501203cb5011ae94c00e490f200e34df100ddf2a3006724390028e6e6
  | 8, 1 => 0x3415ef49340a2dc333fa8a6f3271372f321af5983209bee431cf51d531cd2cc2316461b0315b8c382ee480802ecb0af82e8161812e5ad0f42d4e2c012c6412602c07c3d52b7606152b57d14a2adb030f2a709c1529cf964b29c14690298a64c9294fefd2294880552946da27292cd5a028d33cda27dc96a0277001772629e4ba254a64ef252c39f925050bbd24adcced2406283b23d66c0123d4433c237cdf7521b11340209f67772073dbac20413c611f6c42e51f598dcd1f1de2f31e7a9e281e4a28f41dedaf2f1d12c60c1cf51ab41cb620801c4f9d401c21cf931bfa5e071b5837d81aea0a4d1ab0bdc01a80a4a91a0a904719056fde18d249fc17e236e6
  | 8, 2 => 0x4f47666b4f402cf04f3dc68f4f23b3f54d654bd94d60ad1d4d54562f4d1f0d0a4d0926484beff0934b8bd0864982a83a48729a874824f9f147aa8650479eb2bf4729fcca4719203d46a00c7e460f7327455186bb44cc331244bce07c44a1f91243007ac44273a13c4210a9cf41f729fd416b83fa40fbaa51404f1c0b4004bb263ff68f7c3f4c73e93ef803273ed3e4373eb9d19d3eaffdf93e95daab3d4653de3d421e443cecc7523c72e43a3bef7fd43b860e3b3b7a38d33a93fdb63a4ff2593a3de66b39b588833918c5e237db8c59378e462f37839df3375cae673740a3f8367490733665029135758c3a351f28e73517af4534f2412834b61b21342fa729
  | 8, 3 => 0x67226952670c27f9668492776673a3f365c297b665b7cff0650d018564fe0ced642c250c63e0daa36388f31c62e4a824623d59bb61f6fab761c4ca0961ba2ea661aab76f619d587e6182ff09611f4c9560e2837260de9ed75ffebdc45faa0f485f42f66a5f0070025ec4e5225e9179445e76f40d5df356535d9313835d85382e5d7a95f95d2251fb5cd9d4965c99a7b05c2fe5c95c09abb45b9300ff5b75e7395b642e405ad63cb15a3189ca59d44cdb5843cc1457f54dac5759a0dd5709eed656f6dacc56d70d6f5628883b54faa4b6547a381d53af9a6d52d9dbb352c74340529774c25288adbf5259d3f651e8ca485193eedc5169f3c25146eedb4fb65641
  | 8, 4 => 0x81825f1680f8674380bf2f2980761e00800163fe7fd0a08c7f4e6f717f3218677e66cd0b7e439ce07e1a41d17cd45cc07cd1c3137c35fc257b34b1e67b0410d47aa961167a915ed17a73dcc57a72d5957a5260d57a4a86af79eed83c79eac4a4789c2ad678684b4e7703944876f5200b76c6f065769239d87680845375a3384475835276757c98e9757993917433b9e7742490e173f2d574739aba4d731551ac723112c2722f1a606ffb47d66ff842d26fe334a96fdeeb236f7703606efb5b9c6def1a866ddf9bf86d097f346c6fb5386c3fb0cc6c21c35c6bdfc9916aad1ab56a2305c36a08f33d69f7689d6990f250696c7d4d687be4eb686b79bd67c38335
  | 8, 5 => 0xa641cd3da637c91aa51d260fa46d1040a44f8f04a443ceb6a4219285a3bc95ada1f93924a08a9f8f9f7083209f665d639ea809f79e6b37349ddc40279d99e6009d74f3089d4346a79c2db84899f3538199ef25fd99e605dd98cdf0cd98a02c33988a940b9856c76d971576b396bfd52d96598bf095a5e4029575775e943c37c0936e5d7d92b76c1d924c0e44916cbbed904481bd8fd5b8278f7b7f1a8d6196138cf9d90f8ca08ee28bf9ac1f8af104c38addefd28ac9c9408abc432d891d8b738900296987eccaff87d44ae6878f7c00878bfb778754b390869920c38679d8ee863e8dca85f394f385096e75848e733984515c62835820f58326c83f82912c53
  | 8, 6 => 0xc9a9074bc88e04d1c871ab81c7d6cdfec7b2b977c74fc98cc6961c3bc665ab70c5d12534c5abd254c401c7bcc3c94e1ec3b2d527c28895cfc1c961a3c1a17268c174ce48bffa6377bf932072bf6ba5fcbeaa9bedbe46a967be3cff8dbd919daabd0b56b6bcfc50b1bca76cc7bc493651bbfe3380bbe65413b94a71c2b917cd8fb8d96746b873dd03b7687b7fb5f3d32ab3a73663b3415c51b2c3d893b270e6dfb21132e4b1c7f7b8b1835a13b07cfb78afe6373aaf01c3a4aec60e88ac905a35ac857047ac03c689aaab0016aa8f5ebaa9dcb0daa8adeb37a8836763a87d0737a854886da7b45779a787170ba7451c10a7325707a729c84aa6c36e48a6980bea
  | 8, 7 => 0xe955a311e92f5526e90c618ae8083267e7b46f4be7919837e6c9add1e6b6c017e646e807e5b9d19ce591dc4ae4f1973be43e99c8e3c899bae2b31bb3e2699555e052c65fdffc3c88dfdc66f4df3041e7dd4e61d9dd2676c2dcae7700dc6d9039db22e5a3da67937eda40aaa2da3e4308d9ce1a0cd980a4dad96314cbd9572f2ed8a178c2d85ec19bd76b586dd74a8cf3d744e4e4d7202886d6324223d5785759d56e1b5dd513ef94d4029aa7d3261dd9d2cc32a8d220727dd1f2a976d18f0176d14d2c02d12c9509d0a04b2ccfe6bf07cf2bfc21cee4c0d7ce88a557cdfdc547cd75390eccb1442eccaea0ebcb9ed109cb0bf4d2caea6e3dcaada87dca6f605d
  | 8, 8 => 0xffdc5800ff4ee851ff42f187ff1600c5fe02d276fdae81a5fcfd74c7fc481500fc278b8cfbd7cab9fb7f6cb6fa8ae9a3fa3b72c5fa0434e2f83aaf27f8213c27f7e6f7f4f6b1a46cf4ea3e47f4d53b27f4a87c20f2806609f16dda4df1551f9cf110d2ecf0fd7c3cf0ed0e96f0cb414aefced22eefbf048eefa22a00ef86a911ef83ac5cef463ff4ef20aaeeed4cb68cec4d3744ec49cb77ec02065ceb9a0147eb693e5beb629153eb387d72ea1cb7a9e9c11186
  | 9, 0 => 0xfbb07c3ff98822deddcd7784d292fa8ecd087d4bcbc2a3a1c56e85b2be137c31b398956eb2f317faaa179779a31aba40a11191f49222e77090a7af9c85e9baae7b9511f56aa6156163e0daa35e7a48b85c4f4d0e586cdc5d4328eb013f2081f13dd5d1c1343d60ba2efa422715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x99320c4300
  | 6, 0 => 0x31118354c0590c2192600c4320c93000d19062180720d5310c079880988601c8354c4300e41aa62180424c8310c01326418860000264c4200e41aa62180b1188354c002464188600c8631013000018886100f3101310c003c64188600c4620d53000010a62100210d8214c01888c1aa602c4460d53006e10a42180058c8310c0188c41aa602dc615083010020284900720c5310c020264188600c8610c9300
  | 7, 0 => 0x3480900000d5350804000901c402003240e201003028610000019028804000001420000038062010018a62100800d9450804000000000400354d4200000b2071000010131080000052024020000000002000248490000085210804000900c40200354c42010019203100800000000080000000000006050820100000000000011445480400c0a10400003100a20100000000008001945080000000000060015454201
  | 7, 1 => 0xb20710080006214800006c81440200000000020000000001000c40588040000000002000000000300310809008011835480400000000040000000003000240310000118354800008a22a400003100a200000000000180000000000000701440000000000030018a621008010105880000090144020004816200001b009100800c54048040009188402000000000200310809008000000000c00c221a4000003806200
  | 7, 2 => 0x3106a9000011835480000000000040032406200002288a900800d801880000c21aa402003100a2010031a8090080012058804008680c40200000000030030a0b100800120388000000000004002140e20000310829000000000000c0000000004000000000300308869008000000000400000000060000000003001aa6a100001010588040000000006000480e20000024031000000a05880000c620a4020036514201
  | 7, 3 => 0x18000002840000000142000000000002000240b1000001a32080000000000020032006200001aa6a100800000484000000000000000480e201001328a1008000e254800000c814402000000000100192071000010d430800006ca284000026504200001888610080000000008006201c400004340e20100192091008000000000400052024020000000003003120b10000012018804006202c4000025406200
  | 7, 4 => 0x10a6210080000000004006a9884000006514201003028210000101058804000910a400003140a201000000708080099450800006ca28402000010c1010020205100000d5038800006202c40200000000020000000000801183548040000000004000000000000032071000018c40480000000000040000000000000000000180099310804006a80c400003200e2000000000001800d8214804000c81c4000000000003
  | 7, 5 => 0x18a0b100801010388000000000006000480e20000190091000000000000800000000060000000003002020b100000994508040000000004000000000200202031000001a404800000900c4000002816201003028610000012254800006482440000048c420000000000018010d430804008682440200320c4200001aa809008008540480400000000060000000003000328a10000000000004000901440200354c4201
  | 7, 6 => 0x19084900000000000080007202402004210920000000000010000000000c000701440000610d5200000000000100000000000000c81440200028162000021a86100800994108040000000004003100e20100000000010000000000c000320240200265142000000c051000018835480400091aa4000000000003000240b100800c44248000000188200003600620100132621000018835480000c421a4000025095200
  | 7, 7 => 0x10000a058804000302c40000354c420000000000018010d430800004ca08400003100e200000000000080000000004006419240000620d52000002407100800c832480400ca2124000062501200000000000180104414800006c00c4000000000002000000000100000000004006c10a40200604c4201000000000180000000008000900c402000000000200000000000001945080400641884000000000000
  | 7, 8 => 0x1926210080000000000006c00c40200320c42010031880900000c8310800002c81c400000000000300034621000000000000c0000000006003540a2010010a0510080181410804004a12a40000214842010001c0b10000098048800000c81c4000000000003000324a1000005903880000c41aa4000000000002000000000180012404800000002420000354c420100000000018000000000c00000000060000000002
  | 7, 9 => 0x8018131080400c62124020000000003001284a9008000000000000000000060000000003002108490000000038404000c81c40000604c42010001c8090080000048404000000000200314c4200001aa6210000181410800000000000400405092000000000001800190288040086a1840200265042010002480900800c40388040064a02402000000000100024051000000640480400c41aa40200048c4201
  | 7, 10 => 0x3462100000d5310804000902c40000018c52010030a84100000000000080000000006000280e201003086a9008000000000c008080c40000048c420000000000008008531080000000000060000000001003086a9000001a4048040000000000000000000300328849000000a424800006a82c4020021416201000140310080012310800006418840000320c920000000000000001903880000000000060000000000
  | 7, 11 => 0x10000000000c000000000400610c9200000b28a100000d5350804000000000000048c42010021a8090080099038800006212a40000610c9201001906210080000310400000000000000320c920100024071008000a01880000649884000000000003000000000100000000008008220a40200434c42010018a07100801814108040000000006002509520000024031008010103880000ca9884000000000003
  | 7, 12 => 0x14031008000000000c00641924000000000003000000000080055150800006a9884000041105200000000000000118354804004a12a402000000000000000000008000e058804000000000400604c420100190649000005903880400c422a40000320c42000032a8090000000000008000000000600000000020030262100801090588000009202402000380a200003086a90000000000004000302c4020036085200
  | 7, 13 => 0x1800000000000000024200000001210100000000018000000000c000920240000631152010010a80900000000000040000000000000381620000024629008010842480400070144000006494200000b20710000000000004000920240000360852000000000001800c5310804000701440200610d52010001c0310000006058800000001420000069012010010a421000001202880400648144020000000001
  | 7, 14 => 0x34621008001903880000000000060000000001000240b10080012028800006482c40200314c4200001928090000059038800004281440000615082010000c0b1008000000000c004290840000404c420000024621000000000000800641884000063101200003026210080000000004000901440000000000010032884900801814208000064192402000000000300000000000018432480000002102000041105201
  | 7, 15 => 0x2403100000950288000000000006006050c201001aa07100801843248040064814400002140e201000b28a100800c4404804004ca0840000451152000032884900000c4028800008681440200000000020031062900000c840480000c2a02402000000000300000000000001925080000000000040004816200001aa0310080006214804000702c402006110d20000000000010005903880400842124000040495200
  | 7, 16 => 0x10001240480400000242020000000000000000508000055150804006c014400000000000300000000018009903880000000000080004816200000000000180085058800000000000000421092010002462100800d5350800000901c40000000000020018a621008001a310800000902c400000000000100000000010018d05880400c2a1040000404d52000000000000000d821480400090144020000000003
  | 7, 17 => 0x180012058804004a82c40000365142000030a841008000000000c0000000008006110d2010001c84900000c9058800000301c4020000000003001880b1000000000000c00000000040043416201002306a900000d8214800004290840200651092010030864900000064248000000000004001651420000302841008000000000c006a814400000000000000000000018000000000000000000060000000002
  | 7, 18 => 0x24051000000000000800000000060000000003000b2071008000e018800006c10a402003541620000000000018018143080400c21924020016514201001888090080085210800000000000400048d5201001900b10000000000004000910a402002640e200000aa2a1000000000000c0000000004000000e101003106a9008000000000c0000000006000000000300000000000001a31080400000000020062101201
  | 7, 19 => 0x6c10a4000000000003000000000180184434804004ca28400004040a200
  | 8, 0 => 0x908000000038400000002c2000000084101000002a8800000000000c0000202202000000000300000000008000000000800000142020000006100000000708000000028400000000000400000d5100000000000080000018400000000000600000c81000000000000800002544040000024202000000e10000000820800000000000c000002420200000000000000000000000000184000000202202000010c100
  | 8, 1 => 0x8000000000800002282000000000002000000000180000404400000002c2020000006100000008608080000254400000000000400000c9101000000508000000058404000000000200000121010000062080000000000040000000004000000e1000000000001000000184000000190200000000e100000008488000000214400000002c200000008510100000000008000004840400001a82020000000003
  | 8, 2 => 0x908000000324400000012a202000001210100000030800000000000400001922020000000001000000708080000028404000022820200000851000000009080000000284000000000006000010510100000808808000000000800001882000000016101000004208000000058400000020220200000d410000000000010000000000000002022000000000003000006208080000028404000001c20000000c4101
  | 8, 3 => 0x70808000005840000001aa200000010110100000070800000042040400001882000000000000000000508080000424400000020a2000000016101000006a0808000001840400000000040000094100000006408080000324400000002420000000d5100000000908000000430404000001c200000000000000000000010000021040000000000040000012100000006a0808000000000c000002c200000000a100
  | 8, 4 => 0x1000003204040000000000000000e1010000042880800003204000000000004000000000100000050800000000000400000000060000016100000002a88080000000008000000c2000000000003000000908000000000000000000c202000000a100000000000080000048400000000000000000d51010000000000000000584040000000000000001610000000090800000000000c000000000400000c4100
  | 8, 5 => 0x508080000310404000001c200000008510000000000018000000000c0000188202000000a101000000000100000154400000000c200000000610000000090800000031440000001aa2000000012101000000b08080000018404000022820200000551000000000001000003244000000000000000000e10100000000010000042040000002122020000104100000008288080000018404000001c2000000000003
  | 8, 6 => 0x62080800000000040000000006000010c1000000062080000000184040000202200000008410100000030800000000000c00001aa20200000000020000007080800004044000000192202000011410000000000010000040440400000000060000108101000000508000000038400000001420200000121010000062080800000184040000000006000000e101000008088080000000008000001c20000000c8100
  | 8, 7 => 0x180000028400000000c2000000000000000008088080000000008000002c2020000000000000002a080000000000000000212202000001610100000640808000000000c000001c202000010110100000428808000000000c0000188202000000e100000000000000000434404000000000600000c4100000008208080000048400000021a2000000094101000002a8808000040440000000000000000012101
  | 8, 8 => 0x8000000c2020000006100000008208080000424400000001c20200000121000000062080800000000000000000006000001210000000000010000000000000000000060000094100000000908000000018404000020220000000c4101000000708000000420400000010820000000c510100000428800000002840400000000060000114101000000508000000000000000000000400000c9100
  | 8, 9 => 0x4a08080000038404000001c200000001210100000000000000004840000000000060000016100000004208080000154404000000000000000c4100000000b08000000000004000001c20200000061000000062080000000584040000000004000000a100000006288080000324404000001c2000000109100000000b0808000000000c000020a2000000012101000006208000000000004000021a2000000095100
  | 8, 10 => 0x4a080800000284040000024202000000a100000000b0800000000000c0000000006000000000000000050808000000000c000001c2020000012100000000b08000000310404000018a20000000c51000000062080000000000080000014202000011510000000000008000032040000001aa2020000109101000000308080000404400000000000400001041000000000000000003104000000024202000000a101
  | 8, 11 => 0x2a08000000000000000022a2000000101100000000000180000310404000000c202000000e1010000003080800004044000000024200000000000200000000008000000000800000a8202000001610100000000018000031440400000000020000095101000006208000000048404000000000400000121000000003080800000584040000208202000000a101000002a080800000000040000014200000010d101
  | 8, 12 => 0x80000000008000000000600000061000000000001800004044040000202200000000000300000050800000000000c000000000600000c410000000050800000031040400000000000000006100000000b080800000284000000024202000000000300000070808000043440400002022020000016101000000b0800000003840400000000040000000003000000b0800000001840000000a82000000101100
  | 8, 13 => 0x1800000484040000188202000001610000000000008000000000c00000000000000012101000000000100000058400000001c2000000000002000008088000000000004000002c200000000e100000006208000000000008000000000200000c41000000000000000000184000000014200000010c100000000b0808000000000c0000000006000000000200000090808000001840000000a8202000010d100
  | 8, 14 => 0x4000000c202000011510100000828808000000000800002022020000000002000000908080000314404000002c200000009410000000000008000000000c000018820200000851010000062080000000000040000000004000009510000000050800000004840400000000060000000003000000b080000004044040000000004000010d101000008a08000000000008000002c20000000d5101
  | 8, 15 => 0x428800000040440000000142000000101101000008a8800000001840400000000060000000003000000308000000028400000000000600000161000000005080800003104040000024200000000e10100000090800000005840400000000060000108101000000000080000038404000000c20200000c410000000050808000000000c0000202200000000610000000000000000002840400001a82000000006101
  | 8, 16 => 0xb08080000000008000000000600000121000000005080000000384000000000000000000a100000000908000000254400000001c2020000000000000006208000000310400000000000400000000020000086080800004044040000188202000000e100000000b08080000000004000001c2020000105100000000908000000038400000000c202000000000100000620808000040440000001882000000006100
  | 8, 17 => 0x108100000000000080000028404000000000400000d4100000000508080000454404000000c20200000c410100000090808000005840000000000020000115101
  | 9, 0 => 0x100000000008000000000400000000000000000001000000000000000000004000000000000000000010000000000000000000040000000000000000000000000000000000000000400000000020000000000000000000000000000000000000000000000000000000000000000000000040000000002000000000000000000008000000000400000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 3 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 4 => checkCutEntry dom_121 roots_121 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 75 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 75 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_544 : ∀ i, 544 ≤ i → i < 557 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 544 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 557 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 428 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 428 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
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

def target (x : Fin 7 → Bool) : Bool := (340282366919314469982556874138099646464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [11, 4]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [15, 10]⟩, ⟨.or, [16, 14]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113147__k11_aux

theorem PEqualNP.Outside.V_meta_113147__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919314469982556874138099646464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919314469982556874138099646464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113147__k11_aux.upper, PEqualNP.Outside.V_meta_113147__k11_aux.lower⟩
