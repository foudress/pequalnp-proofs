import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109510__k11_aux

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
def goal_125 : Nat := 0xffffa00000000000a000000000000000ffffa00000000000a000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffe000c000c000a800000000000000ffffe000c000c000a800000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_125
def pairsG : List (Nat × Nat) := [(29, 61), (45, 61), (45, 109), (48, 112), (49, 113), (52, 116), (53, 61), (53, 117), (56, 120), (57, 61), (57, 121), (60, 61), (60, 124), (77, 109), (80, 112), (81, 113), (84, 116), (85, 117), (88, 120), (89, 121), (92, 124), (93, 125), (96, 112), (97, 113), (100, 116), (101, 109), (101, 117), (104, 120), (105, 109), (105, 121), (108, 109), (108, 124)]
def r1sG : List Nat := [29, 45, 45, 48, 49, 52, 53, 53, 56, 57, 57, 60, 60, 77, 80, 81, 84, 85, 88, 89, 92, 93, 96, 97, 100, 101, 101, 104, 105, 105, 108, 108]
def r2sG : List Nat := [61, 61, 109, 112, 113, 116, 61, 117, 120, 61, 121, 61, 124, 109, 112, 113, 116, 117, 120, 121, 124, 125, 112, 113, 116, 109, 117, 120, 109, 121, 109, 124]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [111279069805936]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5c21dc12
  | 5, 0 => 0x606071c4
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c22222222222222222222222222222222cc00cc00cc00cc00cc00cc00cc00cc020202020202020202020202020202020cccccccc00000000cccccccc000000033330000333300003333000033330000800080008000800080008000800080033333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | 6, 0, 0 => 0x1abf06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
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
  | 0, 0 => 0xc73338e736aaa6d7f83c3f07062220c7ffc01ffe003fdff900202007ffffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd7333ae776aaaed7fa3c3f4756222ac7ffffffffadffdffb52202a47fffff5bc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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

namespace S_127
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (27, 59), (29, 61), (30, 94), (31, 63), (31, 95), (43, 59), (45, 61), (45, 109), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 114), (51, 59), (51, 115), (52, 116), (53, 61), (53, 117), (54, 118), (55, 63), (55, 119), (56, 120), (57, 59), (57, 61), (57, 121), (58, 59), (58, 122), (60, 61), (60, 124), (62, 63), (62, 126), (70, 78), (71, 79), (74, 78), (75, 79), (76, 78), (77, 79), (77, 109), (80, 112), (81, 113), (82, 114), (83, 115), (84, 116), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 120), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (92, 94), (92, 124), (93, 95), (93, 125), (96, 112), (97, 113), (98, 114), (99, 115), (100, 116), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 15, 27, 29, 30, 31, 31, 43, 45, 45, 46, 47, 47, 48, 49, 50, 51, 51, 52, 53, 53, 54, 55, 55, 56, 57, 57, 57, 58, 58, 60, 60, 62, 62, 70, 71, 74, 75, 76, 77, 77, 80, 81, 82, 83, 84, 85, 86, 86, 87, 87, 88, 89, 90, 90, 91, 91, 92, 92, 93, 93, 96, 97, 98, 99, 100, 101, 101, 102, 102, 103, 103, 104, 105, 105, 106, 106, 107, 107, 108, 108, 108]
def r2sG : List Nat := [78, 79, 59, 61, 94, 63, 95, 59, 61, 109, 110, 63, 111, 112, 113, 114, 59, 115, 116, 61, 117, 118, 63, 119, 120, 59, 61, 121, 59, 122, 61, 124, 63, 126, 78, 79, 78, 79, 78, 79, 109, 112, 113, 114, 115, 116, 117, 94, 118, 95, 119, 120, 121, 94, 122, 95, 123, 94, 124, 95, 125, 112, 113, 114, 115, 116, 109, 117, 110, 118, 111, 119, 120, 109, 121, 110, 122, 111, 123, 109, 110, 124]
def mpG : Nat := 0x3ffffffffffffffffffff
def pool6G : List Nat := [56535450205552, 62940269858363, 101542577126222, 94824813247344, 60676736184379, 62806837382717, 68373403496507, 95791582244942, 62806872191035, 56467402280507, 100189662441550, 113452487766125, 111279069805936, 62806838636605, 60608016707645, 95924726231118, 56466461310320]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 88
  | 6 => 1249
  | 7 => 3072
  | 8 => 1422
  | 9 => 62
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbf7526e4bd65c5eabd342342bc292d44b7df7754b6a1d26eb31f1b19b190e1a2a290d660a1b9f65a9ff840b39f78b5f09e035b4c9b4af4b593f2ba098dbc17758c538a658a6d878587e91718805a5e9d7eb312547e5415d97bc6b0e5790ed82b75513d707452642472d5e1a36c3f67126b7bdadb682c245864eed9c1642f0b0363fea9dd60ad38205bb29c205b3ac98d515dbb0b50edd2ba50630b2c4e3d94fe4e3244ba49c295d3458ca28e4541b34444ac5b20428f02a53fc2ce9b3e59f1123a98fd17347094f231a46d9530d753592a228b9126c24b3023f5ff7c229f564b1ce1930d0dc469260d1d80b50cb72e86081d5af3056ba81401ae0d590118b46c
  | 5, 1 => 0xff32b18cfbfc9436f6445f5af44ba6f2f233ac19f05b79c6ee1742a9ed224cffec0e188beaf9e2a3e3a99204e279e784e232f000ddacd264d4fd6bcccebcbbc7cc7078e2cbe4fa97cbe40842c6e65cf7c49102d1c25fe22fc1d574d1c12982e5
  | 6, 0 => 0xcf95e9b0cc3e3a70c7a1ccd0c17f1bb0bd6b3660ba877a50b6fcb420b39fd0f0b2cbf290aca6ca00aa64aaa0a2d13900906655208e8307408d0c58a08afeee108aa9c3408899e30085434c0085054d5082292180808b1a80807c6fe07bdea2907a0ed1c07953ec807179c1a06e7a05b06e46e1a06d2705e05e3350a05730ba204ee6d6704eb2c5504d3032204a32038047c4d100453b61d042afcf20425aabe03eb20ac033fe550033fbd9402cde62a02c2a34502941f4d024d9353021a9c8b0208112301ea45f501e5ae7c01c6b55201bf6e1501884782012cd39a01294fc50123acfa011de03c00e4b97b00d3bc6e00bef6510088576d008228d00069f1ef
  | 6, 1 => 0x1a4f16f019f772eb19ecb57819def9cd19dc344219afad3b19ab2a9d196ea3d5195b887e190809db18a0510e17f6bf5a1763b868175ee7b816f48f3c16d2771816acae38168b0583161cb8371616782e16068e2b15e735e715634e771492722a148a0baa1488676d1486977c14820ea5146de57c146a5dc913f5d53913ee828513d034a813907ecd13863b64137f6384136587f3134c674a133958aa132311d0131a027812dbb3c612b3e27b12b26ad511d4cbcd11cc76e710ee93a110eb2a9210b4e7a61034fc57100e58180fcf085e0fc615a70f01ab7d0edd4a3d0ecf0e0a0ebba2c50e228d240d9f67260d61db800d4e51050d37ac4d0d2aabd60d00aa46
  | 6, 2 => 0x28de678728d42da228a8250f28a7772b289b413a285fab5d282affec27ab0406275e69d9274de0562737d30b270d9af626d336fb26ba059f26b1db302644ceba26432896262a656b25aa154a2595c2112554cb7b2524581a251540ed24f74fc124dc53a524c6d8da23dca28723d2d13b23c6f6a123b9815f2388e11422a202c3225ba2a72244aed62220e81b21d4b07321bc6efc21b7d722216e12bf212a0d3920e5f25220cdb16020c3762420a331bd1febdaa21fd500f11fcb8df51f606eab1f2e06811e2bd6b41e0a5fcc1e08f3a11db2516b1d7b666a1d1b50391d0ffff51cf9c8bd1c99fdad1c8bfb3f1c1324611b9f17f71b9b70011ae076081ac87775
  | 6, 3 => 0x364881dd363ec82836382c0035e8517935b7eedc3582591c354d4bbe34f46af734e9ff36344bb36234304be83423e797340cab3d33ace38c334a799e3339bb6433354f043313d60733136e5032ed99d632b83d01325f98c731fe715f31eca4c831e81035319ed99730d6b87e30b5568d3037f6f02ff6e9462fcf4c5c2fa831a22f71d9be2ef9eb742ebb746f2e9800da2e8298612e5bee082e23c5ff2e1b38512dd0582c2db092bb2d7d67b82d23ed9e2ca9bbbb2ca4b8d92ca296382c9fc4dc2c9620a62c81572b2c7c1a702c14dabd2c0753bf2be2e7a72b3792ec2ae3a6f12a9cdbc52a90575b2a7904972a0fd5f3298944ab297d09ae290463c228ef72ff
  | 6, 4 => 0x422eaf8941f1857841c11710413c401040c4e22c40709ca1406b1781402b5c934000cd713fc4d69e3f9476383f8ac88b3f83c2793f65e7f43f3a15c83f11dd093ed470ff3ec0429a3eab0d143dc8c2183d83a5a93d63938e3d3f83913d221aef3cfdaff03cba86bc3c637e093c54ddc43c0201a33bcd13a23b8b1ec73b7618c03b49e89c3b305d4b3b2368913b22f5be3a9caae63a7f17023a6464d23a2f7f913a1572e339cc400b39a6803c3979cb6c394a068a3940ea1438e75d88386e5ce638539c15380da3c337dbcef537aecd1437abf5cd379b9937378053da3701c37136fc8761369b6fb8368cab0d368c5a8d367d8b87366681b73659d4b5364b4768
  | 6, 5 => 0x4f4bbe074f2c73cc4ed471e94e9c85234dfd2a944da1b48b4d90cd8f4d31d1144c9c7c2f4c576c0f4c489f864c1573b74c0a16a64c0723424becd0d14bcfacc34afbab384aa46c204a8180af4a7939da4a722e714a45772c4a4150294a219f0049c7996949c295d34956ed19491a439a49048f0148958f7f487fd2fd487f2d4b487d011347571cdb471d0bca46fb06d346f2ac1646dec34a465a3d9746226c14460cd86a45ee496845d4af0944bbc995447c7a3a44786ef444352748442f1a90441ee50343ebabbc43c6a2da43c694e443301f5f432f1956432d5dd74320af3f42fa222a42dd394442b61fe8427d2396426ba3564251483642433cb3423adf90
  | 6, 6 => 0x5cb01ed05c988ded5c7a160f5c6dce415c6255f95c2d643e5be8072e5bd947e35b75dbc85b457f7d5b1dbef95ac7c5415ac3896d5a7f16b65a69aca759faac6d59b35e0659a5c11f596abf9f59595037595609c8594b42c0594311d45912eafc591270ca58b8397f58a63bc35855fc755835374858216028580bef8b5770af83575116b156a83b6c568e8de7564b8a3756459dd256140c0c55f1f0d7555d4c1f5540bb7454e4f3f254d3452054c0502353b5d43d5390061453450ba9530bc9c952f7a01b52f7785f52bdff3452ae7b58528a1792524bda185229badd52020a5551e79df5514e4e22513bb3da50cc37c550ba33bc4ffe9f304ffc6e7e4f783313
  | 6, 7 => 0x6904157a68fef44a6858906968580bd9683faae067ebded367d001e367bd7f8a67baf87d67a0e4976756decf670d02c566ac4a07665eb8fe665c32d2663dc21466202a50659e7264655d0c4e65566b85650847f864d6dd14645e3a136425a819642595716419547d63dc410d6398d2396377049163327db06301649a62ed0c3662dc3fd362cc3c0c62297c7e61e3050461dfa97361d4e726618e8d3b618753d06176cd2560f5a0e760cce5f660bfc141608a24d760771a2e60726b075fced0e35fca10c35f9e91de5f93c5ed5f6c19bc5f6839fa5f4d35705f19eff15ed1518a5ec7d5325ebf03865e0cd01e5da42f365d78d8875cb52d155cb45a425cb08e77
  | 6, 8 => 0x753bd518753338ac752128087510fa6774c11053747e93a57431789273a4ff35733c6a987324aeaf72e207f472ac802472a6bb4f728d3149728cd00e7259bd8e72313fcc7227ff50720c742771fb1f4671d095da71b0ba0671827a67717429c7716e919b716cde8a714cac3770ff1c2270be65cc70b43eed7028ea4b7027dbb97009635a6fd01d646fa7dfea6f6609b36f60b2816f5a7e686f0b996a6ee46e526eaec0066eadc2756e95811f6e56712b6e49aba06dbf22546d9857e86d8dc5216d7a05e56d5270be6d474d4a6d27a0976d21e3f16d1e13036ce116876c9c6a966c9c42da6c6c7df86c373b3a6aebe5e56a1f98226a14e89b69643f5069248b96
  | 6, 9 => 0x834807d0833ef38c83334adf82525e9b81fcd65481de880c80e8ed2380d2419380c8175280a79a6780a38744807a0c738079e4b780511482801d4ce47fc6f6717faea4117f79e37d7f54d1e87f2704c37f02a1967edd2d267ea1c8c07e8978c37e732f3a7e6370c57e497ac17df38ad07de191a77d19791a7d0bd1087d07ac8f7cf543917c92dc6b7c6b488c7c095f767bc5c22f7b5e8ff67b0aef867a879e317a7e853a7a392a6879cd74b179bf3df879758934794b58b67923f4497922e6d878fdcaf378b5f001789afcba779c3eb176e90c5276e68b3f76e082727692f8b2766e88ec7638ecef75e2df4975ab413a75a14cd6757427f175535928755077ac
  | 6, 10 => 0x8f6fe7a38e7705c18e427e658e235e208df247078d6b5f038d07e7708cff973b8cf978fa8cdef8b98cdb9e198caaba7e8c70764b8c58b6358c11de7d8c03d5198bfe88098becbb1f8bb06ac38b72df238b6276388b18f4428b06e87f8ac8214c8ab13d718a8d7b978a7fb9ec8a59df148a36234e8a0d258589d64fe289bfe84e89b9a84589b5add98960f98589485fe8890e09fe88f80cb9887d42da8868fa4f881aec0987990550876aa607875e0c5e8756b368873668448709e46086b6d7bc86b41231867234da86319cca85e076a285876bed858214c68531ec9b84ef160b8491c3b8848e5aa9846c4b5e8404cd1d83cee11c838dd3728380cccc836b2d9e
  | 6, 11 => 0x9c4aa7429c26008b9bda2ff19bd9d0d69bce30039bac10fa9b1c9c839afc982e9ae519939ad4445c9aa0f1cd9a7f5d0d9a75ad7699947c3699855f43997a9b2e99536e8c9938f228992c03d49920b39098fa75b6987f83bc9817f9b5980642bf975d8d0696967e15965048c5960b632f95e8326295b046c395932e60959005c695679b999553d65d95390b8f951fdce394ce4e8594b104a9949ef8559467039793e7d620939557909394e275938a7fd2937e5da59358e156934267df932eb52592e8a07492caffd992a0a6529209030191fc2bdc91cf06cb91c41ad0915c244d90f9bbb490a0942490952a70907b1164906ec040904fd62f8f9c8d7d8f7d43e1
  | 6, 12 => 0xaab9d2a0aa9e0f16aa2edd2daa092a69aa0902ada9ce6c48a9ba4c02a9782022a92efbeba91f7129a8fc67b4a83c61afa7fb9da1a7f9c59ba7459feca725475ea6b57597a6a10af6a6686398a63bc9b6a6293863a5e7ec29a5b85867a58fd4dfa54fc23ea52998e8a4c83a88a4416bbaa440311ea3db2707a38cea23a359ab5da34b61b9a2ccde73a2b3650ba2792b4da2599b23a251b87aa200fffda1faef8aa1c28296a1bdea7ca16a2909a1432e0ea100fec3a0e6db93a042f4f3a03b9f6ea038174ba023536ea01c54489fa937339f8617be9f395bfc9f10b2649e08a7cb9d9a77029d8eb8249d84e3ab9d7a1f5f9d3a01dc9d17338b9cd7f5529c4c29e1
  | 6, 13 => 0xb91b3adcb82d62e1b8114c45b7da9ad5b72dd5e8b6ff4604b680695bb66a49b1b6594fffb5ef3dd4b53d67bbb4c423b5b4bcb726b4bc7b46b4833cbcb46a896fb447c9acb419c3a3b40e045ab3c1ef72b36cc8c7b337a64fb2b15729b2874d3fb2779262b2577b20b1c02771b16bf22fb169cf96b1462378b14341cfb0ceb3ccb0704765b06c5cffb0629df8b04f315cb03b4890b0397270b02ed4f9b0165148b0139e27b002e146af97c921af8bd001af6be562af1d79d9aeed18b3aed1aabcae9645edae184edbadf4fb33ad232820aced36a1accfa52eac7093ecac2e49a4ac115b1aabf617d6abadcd7caba05800ab7ed8a2ab4e7e14ab053593aaefd9a5
  | 6, 14 => 0xc62a5cc8c5d69b55c5c9e877c575afe5c56417d6c55d643bc520c3d7c5143fbfc4f17e39c4e27c13c450571fc4102e3dc405e489c3da987dc3c5f988c3c30b92c3ad4fadc3468fe8c3390253c3354ef2c32cd1ffc3112df3c2dbc266c289b0abc214bec5c1f81d05c1a05aabc18e893ec18e6182c17bc38ac146cf1fc11ed75ac1116754c0f7b7efc08d0569c03fac46c02964e5c001035dc000c8c3bf92edb9bf72dcdabf70a5f0bf64126cbf557c39bf44c99abf40d2fabf393501be129e3abdf8c20abdeaaff3bdbdd455bd6cd272bd65c5eabc8bb8d4bc53fda5baeeb89dbaaef098ba7d9b82ba2c838aba2c5bceba26dc2bba0d62a4b980bd87b96108cf
  | 6, 15 => 0xcf71a7dfcf319e48cf2207dbcf190bdfcec49cddcebdc6aace66b984ce2c89c7ce180f3dce106cc7cde12d76cdd62be9cdd47d32cda9f147cd990ff9cd7e540fcd776b43cd368852cd21c2b5ccfc804ecce242e2cce186cbccb591dfcc761ce2cc600834cc5b6996cc25d3d6cc22ef93cbbe8197cb94dcafcb901df3cb2f77c3cb2bff1fcb21e7e3cb131909cab14746ca7bb90bca132439c9d39f74c9d24ddcc9b6e90ac9a1812ac9a12d9cc9439cb4c94284afc9031381c8f8c591c8d88206c8c1956fc8ba167ac8767537c82024bbc7f33917c7e7eeb0c7c16fc3c797583fc77fc5a7c779f236c752be7ec732998ac7160065c6f4f36dc6b51fbbc6960889
  | 6, 16 => 0xd9cc54e7d9c0cd35d991a198d98ea0fdd905a54dd8c11deed8b43bf8d8aa864bd8a90d36d877d6ddd83b04ded8121e7cd776d666d755e02bd753b9fed741f93bd72c8ab5d71ba79ad6e2bbc0d6ca350bd690940ed63229f2d616a2f6d5f25a7fd5aeb8a3d591f6f8d531bd52d519fd3cd4fd6bccd4f25f68d4dca2e6d44e0a73d449634fd3b25371d3960f1fd3668000d2f30d75d2db946dd2d785eed29fd7f4d2993c44d28379a8d24818b6d201c310d1ef4e40d1c5cb73d12d4ba0d0ced049d08bc894d07810f2d07391b3d0578a59d03bbe04d0236fbbd01d6de2d01d4626d0078f45d0058610cfd293a9cfd13b14cfb8b818cfae7c1ecf9f976fcf8cef48
  | 6, 17 => 0xe913a929e8d668c3e824142ae7d1f96be7ac0757e78e1589e769a3abe74f12ace704dad0e6e38780e6c9c847e6a219eae639d85ee639638be6102defe5fc3eaae5a812a9e56704ffe55accb7e546c071e508611de507d68be5033277e4bcb1e9e4a24c39e4432cace3d217cee392bed3e38b0330e34c9d40e3157cc8e2bd823fe2a7ddfce29fc211e29658bbe270dbf5e237b80fe21e6466e20defede179280fe13bafbbe13b87ffe0bb6683e0a272b6e0459198e00fae0fdfe73059dfa1f175df9f2beadf4548b4df0b4b41dee128dfded8d5f3de5eda3ede2c2ce8ddec45d7dce73d50dca8b956dc1bd68cdbb37714db94e9c1db8943b5db5e2894da278e90
  | 6, 18 => 0xf8734460f865fa3af84cf3f4f7721133f76ad94cf723fce3f6d3b274f6c07937f6b22716f6857fd9f67609ddf603dffbf5d78a13f5ccfb91f51ee0b1f490ecd5f446b75bf3e6424bf3d9e6b5f392e1d2f3284a41f323323bf28e4b8ef28b81e8f275d807f1f2d775f1b9dc37f1a4616cf19b40c0f184c1bef13d2f5bf133acfdf10d2761f0fff00fefd09638ef67062cef63c25cef4fd990ef3cfbe8ef0badbfeefb4defee6d53a9ed615263ed220435ecf6d7f8ecf4126decc96334ecb9990aec37b920ebd37cadeb76bfdaeb24a51beb1bd36feaec39f0eae6af89ead5c886eac25e7cea87124dea5198daea44cf73ea2f3ccbea1f7193ea03c2e0e9447ced
  | 6, 19 => 0xffb3482eff64e739fed3f6a6fe80fb11fe554accfe2d65c3fe0d89effdd95365fdcb6184fdacdc39fd8f7035fd2d8d62fd110ed6fcf167bbfcc3a50afcae589dfc85ba34fc8134ecfc7bca18fbbe1c20fbb74e51fb8af428fb3d87bdfab34114faa67b89fa9a7e07fa9489c9f9c0bd78f9b2cffef94cd436f93de670f90046ccf8f912c3
  | 7, 0 => 0x587632c057f31cc056c0a58056a15c805443cf205382aab05154b0104f4d72604f27c6e04e6a7b704d84fa104d04f7504c274a204bc783904a0aa3104999e050469870f045d2b9c04597f0c0409a9b203ec7ec803e6db61039d893d03652a72034602490342b742033fe550033fbd940307533202d6b59702c14a7a02af43b602a8b17402941f4d02802b100273eb4802608f5602451e7e02364a08023627df0217769f01d9bbc601c8edaf01c0a2e701b4c169019b0ddb0195f83c016e37730149ad36010daddf010903cc00fe0bba00e3454100ddacaa00dc2c9a00ca600300bd3370008f734a006f4674006590fa0064240c002bd691002734cd0013caee
  | 7, 1 => 0xa614bb00a5779500a54bc5a0a52c2c80a448bfe0a3b04730a35e04f0a3338700a27a3d70a0e18860a0c35e00a04f85209e8b8d709d4292b099bbbfc09892a5e097a66210979dcf50975d7d209380fd4091783d608ff05a508f32e1e08f199e808a9fb46089a90f10891d3ec085b4148085434c008426d4b0827c1c5081c9ca10812d5e4080ed28007c4f17b07b3f6a507986884076ca8b5076b6520074f5184072f7f9a071e47420702ce9706eb86ba06eb5efe06e6a5af06e6829306a079db069a9c1e069311150679547206702c4b065e0f1506477c68064302cb0635cb100630f1ee062a64c90625404d061fa530060a6a3f05d95f5205a2884c05936841
  | 7, 2 => 0x1062d7fb105286ac1019c3b4101383e81002ae950ff63e310fef18ff0fd0eae90fba4e5f0fa26a3a0f544ec70f3ec5f50f3385cf0efe9d130ef2a0f10eb4685e0e9bbe830e7231730e6fa2b50e617db40e34febe0e18e35e0e150fb00e0758090dfd8ba00dfabeab0deb65410db22c3a0d903e330d69f8b30d5176070d4662230cdaac260cd661dd0cd142340ca67d530c6a32600c52c6710c51f0e90c4ce6190c1b80000c19d8830bffd62a0bfe21200bf902b20be626c50bda75390bd6b3660baad0170b5aefaf0b54e87e0b4e86960b3e5f010b39e2650b37ca880aef37990ae7b09c0aacf1fd0aaacedd0a91bd830a8dbed60a8559900a6f5a300a6e173a
  | 7, 3 => 0x15670eae1566e6f21565edc3152fb4ee15104eee14fe3c5e14ea93a514e9bf2214e2356714c20e4a14c0bcb214c0460a14be8abf14bc4ede14a557e014a27132146ac20b1454879413f1825713e7346713db80c413d5607813cca60e13b0044513a885501399e5af138e48961385109f137d159a1364e40d135c295e134d365e134bd769131525f9130cb9c812e1a7ed12d65d8612d4184f12a4a4ad127d75521268faa01268610c123acfc012373fbc12344f2212244500122108601217d218120d0f3e11ec4a0911eb65c011baf47f1198a3781195832f1193db231184775f116fd0db11523d8b1137c776111afa5210c2f50510b8574d1090d49310820ec2
  | 7, 4 => 0x1abfa9ea1aad67fe1aa030a61a9197481a8af6b41a7b5e1e1a64ce491a609bfb1a35a33b19f6988819edad7f19d2bfb619cc541719c58f4719a37236199cc2f1198d37cb196005fc195f3bea1956f515193520121931313f1923326719230430190ee44f19011df918c6294d18c2ec0818a0510e1874ded01865da191838238b1815cb4e1815c0da17f3691517e67a6017d2649717d0b1b817c4581e17ac946717a400b517a0c91f179f56e0178e88c9175808f01727759e17115e6916fa6d0e16f48f3c16d5794f16aee9a8166030cc165ad6cc16550e64163d2d171634d81616338ce7160187df15f90cac15f0300115e7beba15e1007b15c9631715bcb092
  | 7, 5 => 0x200418632003596b1febdaa21fe44d121fb84cc91fa1abf61f97eef71f8a97fe1f3c79491f384a711efd96b61ec9a6f71ec642f01ec5cdd51ebb6f221eaa42ab1ea2837a1e99ebb21e89ccb61e6fda161e54eed61e4bb9171e42d59d1e1783081e164d8a1df8bd821d8e46ca1d8d76151d821bb21d71e87e1d6f7c091d4bb7dd1d3c2d0e1d2d173c1cf51ab41ceaccc41cdae5cf1cd9d5571cbc460c1cb43a491caf01861cadccc41c9097a41c8e841f1c8d0fad1c71e4881c6614f51c5e9a9f1c5b2ca51c463f541c1b4f211bf5e1041be5404a1bd09ae21bbca6341baa94c31b7a376a1b6db82a1b591b101b45f92f1b265ac11af3f4e61ae869901ad7126d
  | 7, 6 => 0x249ed592247d0fd32465667b2460f1862429b755241e76af2413e44d23f78d4323f4142323dd783523daaaca23b1005b23af8cc423a2aace2398168023977c0c2378220f231151c22303c0fb22f12d2222ee679722e906b422d3ded422a202c3228d49a22281b2db227764612271615e226dbbd322508b89224177ba22296db4221f1fc421be607321bc6efc21b8a3e121833ea1214d4358212098c82119934a20f6840120eef90520e5525020e0c95520dc0ae720d44a1520cdd00120b904b820ae554020a7991220a5f1212095c482208cfc25208cecac2086e9f02084c1bd2081c225205b4efb205258932037593c202c095d201b7f3d2014f6c620086c12
  | 7, 7 => 0x28e9d3af28e7344628dfbbe028b5cf0b28ab0abf28a985ec2899f5ac28727a44285c4dd928487ada283efa6928370b722831dca62829122c27f85c1027f01d0327c75fc527b0a806279faeed279a93582795f4ba278b7ca5277ca5ed2774b6b727658a05275d7ab72757fe6827531fb9274327e32738bc4926ff1b6326f90cbb26cf67d326bde4b62699e792268b58172688cd3c267858ab266ee02626668a43265d76572650a4c8264284b0261edfee26089d152604191425d0e70c25ba81a225b8ea7e25b0bb0a259602d1256d331d254d36b025489d9f25469b432534f6d3252e773f250cd90024f4c5d324f07c4d24dbb8c024c6d8da24b64aa324b20196
  | 7, 8 => 0x2d8fa4172d65b05f2d4537f32d2626e52cfc5ec32cf0b8ef2cc663a72caedf972ca043cc2c9b14692c8ff57a2c8b66352c76e7bc2c6796e52c5edd722c5170532c4f33532c46766c2c0bc31d2bffecee2bc6852c2bc41b672bb7946e2ba9d5592b92157d2b8dda0b2b895bc02b7649282b6264c42b57f9062b57d14a2b527f732b4d2cc72b4494192b41ce8e2b4011342ae907422ada22932ab7031e2aaf75172a9d14172a90604b2a8e2a132a7cf7832a7509e22a6c296c2a5c92ff2a5397032a52b6292a23f4e029ffda8d29fb7a3429e3487529bbf25329a144a8296f7d68296a5fe529689b0729529a61293cc1c1291bb89a29118cb728fb3b4428ef72ff
  | 7, 9 => 0x31cb1f3231bf4deb31b117213181ca61316cb516312a6a6f3122f443310737b930ff640830fe9cc530f8a76830ed730b30e943c730e893b330c1874830c0c03f30be633530a6a31f306f2de5306c48763065364c305d900f305488603037f6f0301a41eb2ff925e82ff6e9462ff1a14d2ff032952fd35c222fd2bb572fce003c2fc86d672fab20bf2fa98a592fa364ae2fa1bc442f96fda92f89be502f4f3ae72f45eb3b2f43b5982f3605002f2ce4cc2efc0c8a2eecde952ed47f692ec2e0ed2ebb746f2ea2529b2e7c4d192e4b58cd2e450da42e44bd4a2e2d98992e2af0ab2e1b1a982df7d7e62dd1e7c02dcef4e22dcd83092db8c1c32daf0cc52d964cd2
  | 7, 10 => 0x36ee023836e9b4de36d52de636c2c61036ae235836a54b323698b3b8368252be367e9fd2367e3a473675ac1536652eb0365c1b033652973f364a8554363581d9361313f135fff72035eabe0035d2ac5935758123354007b03539ee0d352a8716351daba13506e00b35001e8d34fde58b34ee810e34cc2cbc34b1ebf2347febe2347ab70e3449c64134195c8b34063028340361eb33d34bc133b1eab833a2557d338539b5335a973e3352c3963347d5dc3315346132f7a62632f2976932ca9fd232869453328181fc327e91ab327dfa05327c845f32574ada325632be3254bfcc3233e70f321b92e73206d5b7320592b631fa49f931df1fd531da967a31d1f656
  | 7, 11 => 0x3d306db33d0b30453cabcc2d3c9cdd8f3c7aba583c766e513c763adf3c7613233c58ab683c26095c3c1464d73bff9f2c3bf33cf83bee5ee53bdd40a63bce382f3bcd13a23b8dcaae3b801cbc3b7ba0d23b56b80b3b4a39333b41eb9b3b30234f3b0067963af7f12a3a7bb9cc3a7aec1c3a73dc373a6dfa2b3a6460413a5873ea3a268ca03a1361173a12801f3a04e49639f0b0df39cae2fd39b5888339a0046339900e2339886664397f8a9a3969f3d6395d73d2395bc27f3935733c3926d0fb38b4604b38ae67c7389862be386169bc38474df53841fa8b380da3c337e546ce37e3d60a3780058e377d400337754f5e37364ba437235dc337230fee36fff846
  | 7, 12 => 0x424d1e514246cc51422a4e42421dfd19421ddd714211d02241f71efa41e127b141dca50e41c9edef41c2214a41b2200c418a3b5f4173eeaf416b7ab1416478b3415977994128b858411d361940fe280f40f24ed140cb0ceb40c821be409b8bc2407c88214073ed75406ff8b6406732c94062af31404261af3ffd49f73ff6b5433ff50f153fdcd75d3fd7371e3faf4df33f8e0aaf3f78b50c3f61959f3f4e59103f4384b93f3a145e3f3526313f30f0a73f0ca2f23f0028873e8150a83e4b1ee13e43a00d3e4151ca3e29e5f33e02b9c43dfc328b3df1af803dc8c2183daeaf7e3dab0aa53da1925e3d79f0be3d6d90453d6446dd3d57ec1e3d4862a03d46296d
  | 7, 13 => 0x493037e248eba98648dd97c348d1af4748a6f85548a074f0485aadf048471d16483e998a4803ee5847f5327947dec64c47db862e47c2e0ae47bfe5134784e9054776b23b47690df24735225e472c79c246f7d7e646f3f95746f2ac1646f04e6046dec34a46dcc42c46da2e1f46a7880d46a5bd2746516fa546343317462bf69345ea10404598f8e74594ea5f458405e8455d472e45553f8845436948453e4e04452fd3f844f49c9a44f1f742449cab7f447f08114464c03a446036eb444e344d441990534410f3e743eeb5a243c6a2da43bfb6e44361a93f43544937434e2aa443031a04428ebcaa428bfec14281e14a42799d3142608009425f5adc42514836
  | 7, 14 => 0x4f2366ae4f0acf314eec50ff4edfaee24e95a0e14e67cd534e663a524e5dbd5f4e350ad14e0cadc64e04f6154deb8f024d65dc454d5727714d51dbb64d005ddb4cdeec904cd1460b4cbf4ce24cafc42b4c9ddf6c4c83a5fa4c7a7c9d4c77ba7f4c76b6584c5066e54c30b8a94c2c9c364c2707dd4c0c4f124bef3d264bd606374bc22b444b7097a64b6418664b526d134b4903c74b0b215c4b07a82c4af7ca634af02cde4ac5b9a74abd17144ab3b23d4aa191504a77870c4a5d0efc4a4e73654a476bf94a4638e34a07da0049e29aeb49dd75b749a7decd4991c11b4982a83a497785d249767a6a496f69e7496638ed495d7fa1495c40754958754d4943b9a2
  | 7, 15 => 0x54ff0d6654c5ed8654c5c3a1548b00045476faa35462dc165430fa39542b245f5428944e54096d665403f6e653fe502253f4d42853f1ac0b53e2c52953d69f4a53be1ef953ba0d8353b74a9a53a4399353990b0a538940e053404fd4533f520a5302960f52f7785f52f635d452e892b352c8439f52bede4352ac9c5752868432525e88075251faeb5246ebc55225c30b5204715751f0fd5b51d60f3151bceae651aa5b7b51920652517d8ba0516870d5512140b0510786b550d1a3e050a69b45509c515d506eadc55048b8cf500991ba5006373e4ff74e764fee32ef4fdeef984fd735c54fd24aa64f95f2914f81427f4f56b0d64f56601e4f3dc68f4f2f8ef0
  | 7, 16 => 0x5a6289a85a5452de5a3f1ea55a25d20559dc7d0d59cbb91359c7dc1a59b96e7759b50b985991bd9f598bd127595d7527593432a1592b844c5913de8958c9fb5958b8397f58b6388d58936914588dd5fc587bc3b7586b5a9a5852ae15584ff6c558384a375834936258261b23581f7268580e903957fe302e57efe95c57d5f08357cf97e557bbc0105795859a5790f39457896fd0578368f4577cac4657725e565744d1d65738a9f557365bbb57105f8757070c4f56f8a74456cf2e8f56b5173b56b3e7e056a319c9566cd1dc56659ea3564e7ebe563011c755e8acb955e79f9b55e5f96d55e389065596417f556ef3b355699f6455440f99553cfb7f54ff3522
  | 7, 17 => 0x5ea479365e7eeda35e7b632a5e7a70745e7a48b85e542e935e41b9095e21f32a5e1458e55e1180a65e08714e5e0501665dfd2e695dfc1d035dd1ec855dca229c5da43b845da35a4a5d8657255d81b6995d725f225d5527af5d448e255d2738d75d2039a05cc839fb5cb7b4485ca815a85c96a4085c7a160f5c6f7e7f5c6f06355c5f392f5c5e381e5c40e5725c2887bf5c09abb45c00def55bffbba95bff5dc45bf9ce315bf685265be1c1aa5bc1c96e5bc0aead5baf4fea5ba8fc525ba47d135b8875b95b7aa5f55b72c7095b5bdba75b4e31865b3671705b2f385c5b2b97465af9d14a5ae63bb05ab5f5015aa98e8b5a9d85b65a82492a5a6ac51a5a659f51
  | 7, 18 => 0x645d12ab64456bb1644556d4643c4cfc643191986414c61363f9c22763f0acfe63e5275863d7187c638ebfe4638adff9637cb3906374073062f609ef62e9a1cf62cfc9ec62ccf2c462c5915b627dd0fd6279d8166268a4d7625712866252273e6236c44d62369c916220231a621c3cdc6213a720620d2f93620cfb826200f11861e2c01a61c56d4a61c4ca0961ba7c1961b8fef3617e618d617bcd0261644d166135c44a610723526105ed1760f4fd0160b4ef9f60b1a4a160ad96c660927ba8608021b660771a2e603d677f6039df88601628c4600d8e46600c5bfc5fe8db155fd157055fc444005f80e1005f7e4f5f5f722f0b5f58cc9f5f57bf115f19eff1
  | 7, 19 => 0x6a367b926a31dc946a1c89146a09992e69fa57be69f62de969d17f0b699823836991849b6989a0f66983ba13695d18486937a9b769374aad68fdd11e68f7627768e6710468e44eaa68c8312968c73c9868b92df768afb5526889e0736884795d6880bd9d68631a7e685f1858681828b06810f87c6810395f6809bf0f67fe6ecb67d9a4b667ba188f67a36444679e9220679d2e7c67886c836782860066ea559366b227d966a7d9e96694eb3d668d86cd6689ded7665c32d266411bde662be2156604f7c465f834e665cee4de65cbd25865a3f96a65a24d6f65a07173659035e765774867655879f064e7d4c564e4a61b64db244e64cd68a364b2fce3647e4f74
  | 7, 20 => 0x6fb564ed6f6e1e206f6cd7e26f2750e36f0d31046ee49ddb6ed9ebf36ed76ed46e93a4626e8d91ff6e86f26e6e7d88a06e7d7d3d6e7094f26e6c0d696e64e69e6e6463096e37b2066e295eb96dff6f096def1a866dee6d9f6de910696dd75a706dd475796dc9ac696dbf22546da50fba6d9071996d856e2d6d49040e6d0f56f16d0372a86cfe579d6cf2dada6cf2899a6cd6c8606cc31f496caaddd26c9c42da6c99d2e26c6c735f6c67603c6c3955c36bdbbe3f6bc734426ba53ddb6b91a0936b7f01cc6b34f9f16b2975c86b2186926b181bb96b12ba756b03bbc66af397156ac05b686a93f15c6a91573a6a7ae5b86a7750716a714c586a5d6d8d6a3c36a1
  | 7, 21 => 0x74ffc07c74fe44c974d73a4a74c31e3374ac5b9f74ac33e3749613a27477b381746f70fc7415c8647407542373fad5ba73ed845973b93c3b73a5f5c373a42ebe7395e6017377417d734e1a337321822a731dec5973196ec27318b35072d14ab6729972dc726aa55e7265fc27725cb801722f1a60722a6edb7228215c720425c371f9328571f1dd7f71f0a60171b9cb217199e6aa719899b97187a637716ac3be715ac77b7141194f713c407e7137565e711e87ac7118d44170ff8aad70f0696570e2a20970c409cc70abd6ca70988420709007b3708c04e0706e7105705baf72705a60a2705096567047e444703d20ac7029b86d7001187e6fe36aab6fc496ce
  | 7, 22 => 0x7acfa6757abdbb327aad0ea97a9af9cf7a94adbc7a8016dc7a6026a37a2c394f7a12c5ce79fca58d79f31e1879cd94e079a807f879945916794b58b679473eb6793b1da0792b006d790c87ae7907e91678bec702786ac26e78683396785591a878431196782b518078005bb377fcaf7477d0a06477951792779190027791050e77848f7c776d562d775bdef5775bb929775359f7774daf857713c9a176f2570576e90c5276e5e75976d780d6769aab27768628ac7655c9c1765476527603029975fe789e75e9fdec75d861e675b65fd375ae762f759330d275904a58758b4a9b757ec6317570a5497567283f75490a0e754723c5752eb9be751984f17516bf66
  | 7, 23 => 0x802d20f980109374800163fe7fefb15a7fd7b1b17fcc1aaf7f79e37d7f7740317f6643967f480f877f1ebabe7f172dab7f0d5c5f7efd350a7ef40c837eeebb767ec36c387ebd748f7e738c597e706ff17e5022147e36f1407e2b6b0d7e2889a77e1a41d17e09bf007e0913087e01dd267de662fe7ddf8e827ddc08ac7dadb6747d9d1b4f7d7f39fa7d66ed9e7d58310d7d4e079d7d475ee27d2c5a757d2177ed7cea26557ce243177c6f5e147c674eb07c64985d7c615ab67bf5e21c7bc7bc8f7bad60697ba5d1cc7b92d5907b6994847b621a007b4e4f277b4e07a07b3c6fc47b2df68d7b2cdee67b2665c67b2246947b205a2c7b0f8c157ae5581c7ae2c92f
  | 7, 24 => 0x847892e4846045eb845ae46884554d6184518e92843d8d4b842fadd2842f58ea842ce8478429fe2384289c5e84288f3784219e82840eb8c684068842840328a083ff176483e2b03383d8973a83d5cc5e83d55b4e83d28e6d83c1538f83bdb7d783b6b3ff83b3d10983b1fbbd83af9dc383a1def0839a36818395fa12839010148389776d8369a58383631c42834844aa83420aeb832584e783134f6283089a6582f8317e82af60f1829a64a3828dfe7f826b17d78266625e82649a20822613d181f99a1681ee2d0a8168d1ec8159c9f08146080f8139b63e812d36fe812ca25780b0623380980f6f80761e00806c4422806bd010805e5dea8056f254804fcc11
  | 7, 25 => 0x890a3ec5890a1709890870db88eb1ddf88dc4f8288db1f0e88d88a2d88d0d83988bb8eed889e29b8888c16d288856b3a8861bad6885e78c2884a06e7882df2678822531b881d97e088100a5d880cee86880affe887ef607b87e6404787d8f01a87bd0df287b6a59487b2204c87acb57887a8c8a68778908f875cc5a7875bae16872f0a3186ef078086e9adc286e0833686d4761386d07f6f86b8561086a83d238698f625868e9052868b433b8681511886798d9d86721e108645f2558644defa8611d76785e076a285d766e985d32e1385caad4c85b1dc56858b4554857a9b808549693685325e8684f56da284f1a8d884a63bd98496e31e8494ef12848f9194
  | 7, 26 => 0x8f4736618f43dacb8f212ce38f156fc48ee76eb08ed7b53c8eac1c1c8e70a8f48e51afca8e4e612b8e4a8ecf8e441ff08e1e8e358e1d882c8e1bccad8e112fb38df3f5888df2c8258deb1aab8de891008de4625f8de12f728dd2c9618da15e9c8d7cb7618d6196138d5a122c8d4c72af8d44168d8d38fc838d32f1478d31ab898d1b7e4b8d1a424e8cf93f138cf059758cd964bb8c8f94688c70764b8c54985a8c4661908c3351a28bd8affb8bd3b9018bbf66068bb7d2648b313f378af201d28adf24788ac96ee18aac553d8a89fb078a6c67b38a0e8f9289fc154189f3052f89da4aa789c1a69789aeb17089a81592898c180c896d434e895e51238955c375
  | 7, 27 => 0x94c45f1a94b4569094b35c5a94b104a9944ae957944921389441d311941a97b6940ad7a193ff3e4593e0da4193da54a193c53f1393b4f3169394e275939290c4937bc7e493646bf09347b7de9334d6a1933492f792ec477e92cbdb9a92a0c6cd928f3749928210369274313992165aca91d5fadc91d10b0191a10cdb91945fd991853520918494559181ceca9172b72491519451914b90ad9148ac6d913362cd9117501e9113a2ba9112ac209110daea90faa97290f27a0090e37b6190df7dc990dcb83e90c31ddf90c20f4b9033c7bb902ba84090274c7890248a5a9021a2cd901c17b58ffa59268ff1716e8fd40b988faa386b8f9c8d7d8f9568fc8f599bbe
  | 7, 28 => 0x9a8db0ae9a5d01ff9a5a1d339a552cae9a53094c9a3e72399a3a2cdd9a3551279a1ae87b9a03286599ffa31e99d39a8b99c2e0bf99a96ef699a7df6a999572f6998ff080998af3f99987e4d79980fa6c993a6305992f409d98f97c5398f4315a98f0df7498e705cf98d826ea9886f9ef987f3c65987ee8d798203fea97ed280797b63d4197acbdb1979656a29745dae597457b0a97079ec697047a5c96ec295d96db3fa796c9241496c5a9eb96be1b99969f2afe969ef4329675137a966ae86f9661c83b965f42d8965daa89965d80e296334f2995d7360a95c5ea9c9592daf6958b1c4595738f3a955296eb954ffe07954e69d1951bd0ed9506cb2f94edf81e
  | 7, 29 => 0xa04373e3a02e964ca01091ea9fc1b3f69fb7055e9fac8b849f73db939f55cc2d9f505e7f9f4f3b7b9f3a78fd9f0120089ef5815a9ee8402f9edafe179ec525f09eb28dda9eb04ee49ea443139e9e92589e9673539e7e74ea9e7d52aa9e7b9da39e57715f9e5494c79e4b06549e2165459e1e2fe69df5cf459dede79d9dbfc3e49db7aeba9d693aad9d65f69e9d1ccf2c9d1aef3e9d1992669d1829b39d0e6ffe9d020e569cf5ca789cc42ee09cbee8b19ca0039b9c76cb349c663a479c54ffba9c542b6c9bdba5659bdb3efb9bc412cd9bab27c59ba8a2929b69b2ca9b5438c19b53d81d9b1fd6049b0f5f309b0e5f319b0d9c679b02a3d69afff3be9a9a9c9d
  | 7, 30 => 0xa699e0a7a699b8eba6971700a669eeeca6292400a626a7f1a5fb676fa5fa450da5f962d5a5ecd2b1a5e05e28a5d11986a5b70c88a5b63417a5aeffd0a5a8c2cda5800250a5285e4ba5131d6fa50fe52da50d1fa2a4e06358a4d64457a4d55030a4cde5cda4bc5e18a4b7ded9a4a1ccdca4a0ebcba48c73dea454e127a43281f9a3db2707a3d01aa3a3ba5e21a37e4e9ca37e26e0a3120dc9a30fcefea30438a1a2e7a993a2d4b0bba2d128c4a2c6791ca23591f7a20951b7a1f31067a1dd5d1fa1d039e3a1c4a359a1bba7cca1b94fa8a17cfcbda147638ea13f0550a13bc272a1340ca8a133486ea12ecd69a11d15f3a11191f4a0c97d86a0801229a0761805
  | 7, 31 => 0xac941813ac910fbfac65e7a8ac653bfbac5d950eac5bd2c7ac52b293ac523555ac16f3faabe0428aabcbd6e1abc7603fabc4f88babae3017ab951a5aab8d39dcab658904ab40e85fab3fa912ab3a1dbdab392a54ab2b35feab05ec51aafa63baaaf7b587aa91324faa66fef0aa5056b2aa1d5a1caa0902adaa085ec7a9fd05ada9e6cc51a9d8b1f0a9d072bba9c9db72a9c9ca00a9b64408a93d9ef2a93d05c2a93b4b2ca92d2baba92d13a9a920f00ca8dc3fafa8aa1022a8984b13a89574a1a8929e0ca890d603a872fa8ea86f5cd3a86871caa7dcc229a7a2c918a791f733a78d6583a7732e94a750c4cfa71bd314a711bd3ba6eb05f3a6d67604a6c8dad4
  | 7, 32 => 0xb1df68cbb1c24a7fb1bad7c1b1a7239cb1a56d88b17be717b17413f6b16bf22fb151df95b14e9730b14d27d4b12b8a76b128a6f7b11e3baab11cd10cb0b93c27b07fffe4b070b436b06b73f1b05be5f4b055437ab0545d2cb03607c1b0121dedb0040d53affadb47aff6235bafdf39f1afc067caafbf71ebafa095e0af4ca8e9af31cc0faf18598aaee51bb2aec08c48aeb9cc74aeb1f0d4aea20834ae536968ae500f21ae46bcf3ae322b3fae320383ae27b593ae20ec86ae1e1c33adfba401adf88a58adeb3d0aade9067cadcf8617adcaaea9adc0bf04adbefb81ad97e07ead89a750ad87244fad5428b2ad3c9579ad222919ad17eb54acf8891eac9d4b7e
  | 7, 33 => 0xb7f16464b7cf8f64b7c8b347b7b0ce2db7ae08a2b7a1f54db78e6097b777c4cfb7599c14b754e947b74b13ccb7437d1fb73af671b732f888b72d5cdeb725aa10b718c96fb713d307b710088cb7006928b6b87180b678c9cab6687e4cb6584a1db63d3effb62bb33ab6149251b5f12616b5efae6cb5c10d88b5a4d64fb5a419bfb59fa9bab57b861fb55bb435b5582c3eb5386053b5179399b4ede92ab45d2689b41eef73b40f1e9bb4098ec8b3f28450b3a34628b38e477eb35d48eab35beb4cb34f9867b3467aafb3098fafb2df2d80b2de4f3db2d420beb2cbb00fb2b0923cb29f5499b2754e97b268be6bb25f9167b2115aa0b21132e4b2050e1db1e481e1
  | 7, 34 => 0xbdde9a4abdd7fd38bda6d551bd816734bd7b3ee4bd482c64bd2f0dafbd2c47f6bd1d9028bd18fb95bd166e26bd0f724abcb82618bc62989dbc5b4d60bc53f60abc150371bc003497bbe8538dbbc864ccbbc5da1cbbacd4a2bba7e2a8bba71e6fbb70eca8bb623642bb4021c0bb3418a8bb238155bb0557aabade83e6bad91d02bace1b3bbabe8c3aba9b07fdba7e2584ba547b15ba48ed3eba2c5bceba026056b9f98eaab9d1c433b9b416a7b9b383c1b99d2edcb9940769b98de3f4b94fde4eb94cd0e8b9381a76b9375b9fb9012b50b8e17e1bb8cf8988b89c9b0fb89a4bd5b894ad2bb8853853b84bc6d0b846c6edb8160f6db8118d79b80c81d9b8016024
  | 7, 35 => 0xc2dfd697c2d5e48fc2d18c7bc2931cfdc25b691bc24e5a2fc244f79fc21db6f2c2152753c1fad848c1ef4465c1e6d52bc1d83ae8c1bd966dc1976d17c18604b2c1816788c16ce0f6c1609695c15ab574c1275bc5c0c99b53c0b3447cc0ad0e6bc0979772c07bc497c078fbfbc047c27ec041c7fec03f2f62c03691f8c02a43eec01bb681c01aea96c0116838bffec577bffe1095bff9dccdbfee360dbfaf7f29bf9f4a40bf9eb5febf9b2b24bf96f89dbf92edb9bf82158cbf7ad17dbf6b8354bf602095bf4c849dbf1fe768bf16cc31bed35d5dbec32b5fbeb6a4dfbeb18fb5beaf6eedbe44c167be3befbebe31eb63be2ad96ebe16caf7be1065d6bdec3783
  | 7, 36 => 0xc88e6ccdc871f6cbc861f688c85d960dc8425451c820d431c813aa97c80901c9c807e7f0c7f61b65c7ee892cc7e3b267c7d6f5bac7d6cdfec7846e85c780eba3c76ff2e0c75b8179c73cdfefc72e71cbc712a89fc6f4f36dc67ed741c66feddcc66834e2c6582877c639282cc62dc337c61e73d1c5fce653c5f95e5cc5c6048cc5bcce23c5bbbe75c5afee9bc59b4121c59afce5c5850d05c577fa23c56630fac55a2346c544ca0dc537b917c5321e52c53154c8c526a1a9c522a6e1c506b13dc5054226c4aab6ccc463f80ac45af3f8c44999e7c439c78cc4308c9bc42598aac3e8b2adc3a53f24c3931b8dc3569fdbc3455f8dc33e8f23c331fdcfc2e1adf6
  | 7, 37 => 0xcde70b48cdd1fc9ccd97494dcd938fb9cd8b460ccd88ff95cd88a925cd886acdcd679067cd3d5fe9cd333cd1cd2dcdf1cd221a8ccd0b20feccfe52ceccf611f9ccf20270cceb452acce242e2ccbd058bccb0237dcca371dacc88d239cc6e1a3acc6d2b70cc6544b9cc5b6996cc493475cc478247cc057ca9cbeeca11cbedf5bbcbd7efcecbc0b069cba16045cb91f61acb82671bcb8040fecb63756fcb421529cb214f4fcb03894ccab28e00caaacbaaca9d12e7ca95098cca37d1a7c9f1aed5c9f1106cc9ca8099c9b6e90ac9b46058c98436c4c952a32ec951df9bc945605bc92ddc4bc909674cc9031381c8f9ad78c8c84686c8c44279c893c583c89102e4
  | 7, 38 => 0xd37dfa44d30e7a80d2ff4059d2f4a8c9d2cd0fbfd2c617f7d2bbd396d275bea4d271b2e9d202a09cd1d9204fd1b12bfdd1a91410d1a54692d181a991d1817556d17678aed16d7dc2d1534cfad1516c83d144a0a0d140a754d130158dd129873cd0f9b3c2d0e8f49cd0e5cc5ed0e5aa67d0ca075ad0aaf3fad0a2f2ecd0942b99d06dac55d0563805d0355292d02833bad01d4626d0070b00cffb9b77cff4336ccfb91ec9cf8088dccf6612a8cf1008b0cf0cfdf0cf007eb0cefcf6b9ceeac8afced66d1acebd4ff2ceb9b6ddce860bb7ce7c4248ce638dd7ce592518ce53eee3ce4fd9a5ce3f13f1ce2a00c4ce229952ce21b9b5ce170108ce143b7dcded8847
  | 7, 39 => 0xd8b84927d8b3a6c1d84c0d0fd843d19dd7cd678fd7c9d0fdd7c0e84fd7b888aed79fc674d7992954d788576fd755e02bd74b9fccd747250bd739dc77d72631afd7081d77d70629ebd7004d53d6ecf6dfd6cee20ad69fc53ad64c5e49d63f6ad4d633f60ad63069a2d62ee011d625efdbd6210114d61d082dd6076318d600ba5dd5fe0f03d5f9003fd5f55755d5f25a7fd5c22955d5b26c0fd5856cd6d5723b89d568b0f1d4fca1f7d4fa2533d4f9c91cd4e71ac7d4c61c2dd4c4beb8d4a41cafd4a27a0dd46da0e1d45d71fcd4467142d43ee6d4d4385617d42cda16d40d082cd3e51f19d3c8e790d3b0be5dd3a96ad8d39c51fed39c43abd39c40ead3984e2a
  | 7, 40 => 0xdc9f5b07dc9dc650dc3e8f5edc31a644dc2a033fdc2300fedc222343dc1e7956dc198727dc0b7ceedc02a276dbef145fdbc2816ddbbbd8b2dbb49797dbb46fdbdba99926db9571fcdb8b9fa6db8828b0db6cb036db57d808db57c61adb5596eadb4e918ddb3e4505db2d59dedb2c0f0edb126aabdaeafa2fdae8fa02dad903c5dad63e3adab46ea1da78f9f4da706628da6bb2b7da559276da4d867dda222d67da208f12da17b84ada0c126ed9fd4d2cd9ec8cf9d9cd7083d9c529f5d9b4fd8bd9a827dbd98405e5d969bdaed9657497d95c77e4d95a882ed92f797bd92e15f4d917b965d90c5cb6d8faaf55d8d29febd8c49050d8c1d1d4d8c02ba6d8bcdf0b
  | 7, 41 => 0xe16874dae14cbadce13de105e12d21b4e123dac1e0f8803fe0df838de0cf0ae9e06c77bfe056ecece045310ae03165afe02ea024e0277a65e01c9ac7e01b008cdfdd4bbcdfcc4edcdfc8e5cddfc005fcdfa6d682df9f142bdf7e4a35df752a01df6f9a27df565032df55726ddf4ebc90df358e02df0e1470deea97d0dedfcd84ded644f6debad3e1de8292f4de7f64e2de6f68a2de635fcdde5662c5de50faa1de4dcd44de2863bfde1e15cfde1a2cf5de096a95ddf1c139dde89aaddddf66b8ddc08684dda7b50cdd995e00dd8c6fafdd749ccbdd5f9754dd4a099fdd455094dd34b4b2dd1950dedd191330dd188955dcd3cf97dca5f28adca588b8dca10135
  | 7, 42 => 0xe5714e56e542d710e53031e4e52a800ee4fa7372e4f43369e4e44966e4d7559fe4cb9d88e4c4065ce4ae3a4ae491634be485ba91e482eb0ce47c4251e44b1e65e441dd62e43165f4e42b306ce4069780e3fe676ce3f6a68ee3f062c0e3e8e48ce3dc9c22e3db78dee3d9d697e3d75465e3d1af63e3932ba4e392bed3e36f4b14e36d6b55e36cade1e36622a8e3592ad3e353018ae31ab5a9e2f3e19fe2e37376e2e25028e2d39074e2a7ddfce2a5312be29b2344e2989782e287cdf2e272fb5ee270f368e2690cf4e25f5db5e2446f84e243d4c0e2269ec9e2079320e1ed1569e1e899f6e1db0a1ce1da975ce1d46842e1b23c2ee19bcdc4e1843e2ce182e072
  | 7, 43 => 0xea9e88f2ea86bbddea5ac554ea4dbb54ea2a57a9ea29406fea27aeb4ea0e9b62ea03d252e9e44460e9d2a346e9cf2f0be9ca9782e97b99cce969a5c0e96612c8e9615dc4e95de944e92cd22be9220671e8e503bbe8d49d57e8bdf12de8b96856e89db55be888e5d8e83f33b2e83a225fe824142ae7ff7344e7fd78a1e7e61875e7e545a2e7e1bd1ee7df2e94e7ab016fe7962871e7934159e7889a4fe776c717e74bdd42e74256dbe73c13c8e7391618e7234e29e6f6c964e6e9c486e6bc9ed9e6a219eae69c1567e668c321e651a75de61d1459e616bed8e603d098e602ac70e6009f23e5f923f7e5eb0704e5d3c32de5d309aae5d2496ce5cd9ef2e5717096
  | 7, 44 => 0xf08555aff0804fb8f0759afdf05a6807f05630cdf008d9a9f007c874efb97255ef728f91ef68ee2cef1f004cef189e53ef03871eeefdf988eec995ddeeb3e26feeaa9cb3ee9f484bee936416ee84adb0ee694049ee5c41c7ee587d50ee0f2c2aedd4fa86edbe51e7edbb4d49edb1d2a7ed8889f2ed853575ed36b700ed0991efecea6ecdece180a5ecd489f7ecb0f16cec6d7210ec48cf8fec3446d8ec319ce4ec268c47ec1a5c24ebf694d3ebea2dceebdb1f48ebcdba36eba62559eba35667eb936030eb8a2c20eb795483eb76bfdaeb7388ebeb5b6847eb50b2f4eb477ce2eb1ba777eb1411dceb135492eaf3ab7dead474f3eab89a10eab7cf05ea9f905b
  | 7, 45 => 0xf50820a6f4eb92e3f4dc82a0f4d3bca8f4cad83af4b52652f4a87c20f494a606f48dc47df481db33f47bcb1df477ebd1f47418e3f4737d4cf473714bf469caf3f4668ef8f4628877f43500daf43424c9f417d57ff40ddffff4008562f3e928d1f3ba0ee0f3897bc9f3709640f3643e79f35e7998f345da00f3412ecff337f597f335e1abf32ad085f2eaf353f2967310f28b81e8f287ca2ff2801299f2669c4ff264f621f2536c16f2467e6df2366f09f22ac0b5f1ee5b8bf1e89c18f1e0d0a8f19ff405f19517eaf176b8b7f15d236df12a388cf10d2761f0efa983f0e6f45bf0ca90eaf0c94cbff0befecff0b3f493f0b3b958f0af8180f0a226bdf09c7637
  | 7, 46 => 0xfa5467bafa1d8ca5fa19b46bfa0eb0fff9deadd5f9d88315f9c1622cf9c01992f9ac929ff992519bf97a9700f968ac25f9573119f94cd436f92f15eef926833ff906bdb1f905cab7f8f912c3f8d8aad7f8c94348f8bf6ecff8b68fc1f8aa079bf893c2a6f87c35dcf860be5ef85763bff8534844f8458c3cf7cd2e3af7cbbf4ef7bb82e7f7b1e8ddf7aedcd5f7ae3510f7a652a3f785e04af7853266f77e567bf771dbe4f766e720f7608baff74cecf1f7481018f71f7e05f71cb87af708bb27f6be1b59f6b7773af6819ca5f67c0887f65173b6f64cebb7f5ef30d3f5e4092ef5c9ffdaf5b44a2ff574474bf55246cef546ad97f5353541f5240c81f51d4c03
  | 7, 47 => 0xffd52eb8ffcfb59fffaaea1cff76e918ff71ab92ff6babe3ff58593dff27f417fefc7330fef5b678fee7a18bfed5ea95fed01455fecccd56feb05e48fe8e9fb3fe85ecddfe4ead68fe4df67ffe445f51fe3e28e3fe3a0db3fdd7a6affd9c6aa0fd942647fd75bc15fd3d5f87fd3b8b21fd01813afcef2995fcd36892fcc3a50afcb7da38fcb365c7fcb043e9fc86c718fc868856fc792c06fc6f4d12fc5b1017fc5978d2fc3f4841fc3b89e7fc34924efbb3eaeffbae2ffffb9fd784fb7d8017fb7b65c8fb763187fb762a92fb70d7b5fb59d5abfb44f4a7fb21ed43fb1d43cffb0291e7fafeb6b5facdb0a8fac0a2e2faa06856fa73d564fa6d2ca9fa6b5027
  | 8, 0 => 0xab35a530aaacedd0a944c7d0a7c280e0a7b81a90a79ceff0a7084620a6e173a0a39349c0a332f510a1fa6d609de22d109d68ccf09bf261d09b19a35095975070958a75709362f25090539cd08f35af2085d45d508132e7707db97c807c4f17b078c2302074f5184072f7f9a06eb5efe069910f8068a02260630f1ee0611f02b05dedabf0542e9eb053879fc05133d1404f0cf2c04c0635404782a160449746d03ec7ec803b7b653039fa6b50373a729033fbd940335e21d030b9f2e02c61e3b029f3d03022591170223e0970207384501dbcf08012c952501203cb5011ae94c00e490f200e34df100ddf2a300cfb35b0028e6e600274461002734cd000825aa
  | 8, 1 => 0x15c9f8f4158378621566e6f21526407d14e4c63814a557e01472a59a143b447a13f1825713e03d4013d5d67113b9b2991398ef501383d228137f559c13753dcd13741cbf136e7e03134c04e3133beb4813172ba712dcf80212d340b412afea6012859ef0127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f7100673930fd78a7a0fc3b1df0f597a970f3808bd0f1efb710f0eb80d0ebf39420e5d0d590e0eabe20e0815b50dcb36fc0dadfa5a0d82bce40d3268a60d1f0d050ce9471e0ca67d530c96cc030c8c6ab90c7ea7a60c773f860c5d09e50c51f0e90c3965cf0bfe0a830bec28f30b0609310adca4e3
  | 8, 2 => 0x2276c645224ab559224177ba224067692192b39b21746136213adaef211ed87820e76f1520e0c95520d53b2f20d44a15209f6777207f55312073dbac20413c611f7a0c981f6c42e51f598dcd1f54e0291f233dd11f1de2f31ec5cdd51e6c691a1dedaf2f1d6cc1251d4bb7dd1d29cf891d12c60c1cf51ab41cca14431cb620801c4f9d401c4397801c429a3b1bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51aea0a4d1acd78dd1ac0a6871a8a871e1a69146e1a64ce491a512f1a1a017ca419d9378519cec22119adf713194af0fa191da05119056fde18d249fc17d0b1b817beeb92179e925316fa6d0e168f19c1166637bb165c071915ecdf7b15d59321
  | 8, 3 => 0x2d85324f2d616a342d0125432c6412602c54b4db2c1b908a2c07c3d52b7606152b745f432b6edaf12b61d0852b57d14a2b1fd4852b0034712adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad929d9da5e29cf964b29c1469029bd37e2299e18fb2993b03c298a64c9294880552946da27292cd5a028e43b1e28d33cda28ca801e28c93b4a281f543527b71d742795f4ba2770017726c984a326bddde32651bd6226404a90263c19f42629e4ba2617efd52603f20d25c7729b25b8ea7e258b0893254a64ef252c39f925050bbd24ebbc0224bbdf5924582c842417f12f2406283b23d66c0123d4433c23c8f7f1237cdf7523511c7e22a83ace227957f7
  | 8, 4 => 0x3758d8c136c21e2336b8da2f3674907336703f8936652eb036650291360b263135d682b235c8138a35a63ddb35758c3a353ad8eb3539ee0d351f28e73517af4535099d5034f2412834ee810e346df1223415ef49340a2dc333fa8a6f33c6600133b1eab83380ffa732f7a62632ebe77732d3b4783281b02f326090e23242a89b321af5983211bcff31e4c1ee31cd2cc231caa44b31b1172131a90883316461b0315b8c383157935130f8a76830ef0df930be633530a6a31f2fd2bb572fd2b83c2f636d592f407caf2f2d3de32efa42272ee480802ed6cecf2ecb0af82eaf12402e8161812e5ad0f42e4d59812de250752dc2dfc42dbc729b2d964cd22d8fa417
  | 8, 5 => 0x41bedf3841a8ab9b41a5e610416b83fa41579f7d4129e34b4123d2d441082a1641063c8740fbaa5140c7e70740bb73744073ed7540656172404f1c0b404bf1993ff68f7c3f6bf1183f3c68383f236fb03f22939f3ef803273eeef4383ea9d6383e95daab3e8e344a3e70b6583e26646d3e050c1e3dd5d1c13dc259163d79f0be3d5b38783d421e443d156d413ceb48163cd658e83c9cdd8f3c82caf53c5a87423c1a0eb13bef7fd43b7a38d33b6409d33b26574a3ac240543ab903833a93fdb63a5d6d8d3a4da21a39b9f00639b588833969f3d63958a0f3394fb8b4394f0793392c4c5d38e1339038b59803386f3fd637db8c59379bce5137839df3375cae67
  | 8, 6 => 0x4ef8d9b44ecd20774ea4dd984d8b8bdc4d654bd94d625a1e4d1f0d0a4d0926484c976bcf4c197ce34beff0934b8bd0864b7de2204a46c8134a3e12424999d4f84982a83a4979bcf2497785d24942a334490f85aa48c49ed04881287348729a87485d335648262bfc4824f9f147fcc98a47b97a1f47aa8650479eb2bf475dbbe84747e7a84745eed147311ff74729fcca4719203d46f7d7e646a7880d467d24f3466ebc01465f8381462e36a1460f732745f21165455d472e455186bb454ab35b451c491b44fac76444cc331244bce07c44a1f912446905d64464ac9d4328eb01431145a443007ac44273a13c426ce242423154884210a9cf41f729fd41dca50e
  | 8, 7 => 0x5c5f392f5c5a729c5c4f4d0e5c2887bf5c09abb45c0969285b642e405b4e31865b104e755b03cc9f5ad971495abc8ed05ab1743c5aa50f235a659f515a3189ca5a079d6d5a07587a59e10fc7598a107858d9d41758afec95586cdc5d5843cc14583fe4dd57fe302e57897d185709eed656f6dacc56e8bb2356cab36256bc14ea55eec6f455802c59555817c955432b3055229a3554faa4b6547a381d53af9a6d53a138d5536d36bc53064a7252f4ce4052d9dbb352c743405288adbf52877815526dcb4f5259d3f6520cb61851e8ca4851b693ab518776db5169f3c25146eedb50cbe84550a5f51e4fd860234fd5168d4fb656414f47666b4f3dc68f4f23b3f5
  | 8, 8 => 0x6633c4bb661c891c65a9e55465a3f96a65a07173659bd6d4658d4dec6589e6d0657e3cb1653f8376650d018564fe0ced648b31c7642c250c640b0b2163edca6b63e0daa3638ebfe4637cf86f632cf89862e4a82462c0d36d6256236e62407f8b623d59bb61c4ca0961aab76f619d587e61705634615fcb716151ec7461437d3a611f4c9560e2837260de9ed76067bfc35ffebdc45fe8db155fd157055faa0f485f42f66a5f0070025ed814615ecd2f0b5ec4e5225e7a70745e7a48b85e76f40d5e46c38d5e10b92b5dfdfb1f5df503545df314645dd1ec855d9313835d5d45e55d2251fb5d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c84385a5c83f205
  | 8, 9 => 0x709f29e0709007b3701cc08b6ffb47d66ffad12e6ff842d26fe72bac6fe334a96fdeeb236f18262b6efb5b9c6ecbe70b6e9f6f316e6463096def1a866dedef186ddf9bf86ddf391b6dc9ac696db8b9526db13d6a6d9071996d9049156d7021b16ce1db266ccba2d86caaddd26c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bc50eb06ba28d866b6945db6ad2bbe86aad1ab56aa615616a865dcd6a64da1869b0504269a020e9699823836992b6f76990f250698745fb696c7d4d6905f1de68cac957687be4eb686b79bd6865a0126810f87c67fd978d67d1ec9567c38335679d2e7c670c27f966a00faf66963696668492776673a3f3
  | 8, 10 => 0x7a7d51517a73dcc57a72d5957a4a86af7a32246e7a12c5ce7a0189a879fca58d79eed83c79eac4a479e4cdcf796de2c7794b58b679413ee2790c87ae78bbf1df789c2ad678684b4e781bbe88781b5a2d77eaa2287761408c775fe21d7703944876f5200b768084537656ba3b763302ef762e800a7610422375c248c775ae762f75a3384475835276757c98e975799391756a51b37546e97a7506df3b75001a6b749a9120748f851c744b2fc67433b9e77432ac4a74211ddd73f2d57473ed845973d8428573d6544573ce2ab673c806ee739aba4d72f0848b72de8bd97265fc27724be98d723112c2722f1a6071ed8a39716e180b712eded37124643070c409cc
  | 8, 11 => 0x848e733984833e2e847d64f584554d6184515c628429fe238379858d8335bccb831979238315e72a82fcaaae82d244e082af41db82912c53826e74648245fc6c81a96b4a81825f16817d0fd480f8674380bf2f29808328c380761e00805cdfa18059a252800163fe7fdacc907fd0a08c7f4e6f717f3218677f07cb617eb1fcf27e7070f57e66cd0b7e439ce07e29b6107e29734e7e1a41d17df89e587ddf8e827dbe67387cd1c3137c6652a27c64df8a7c5b23ec7c5139427bf5a68f7be7163e7be224367be06ce07ba151157b9511f57b71e4607b6994847b560a617b4f81ea7b42f7367b34b1e67b2665c67b0689127b0410d47ae5581c7a915ed17a8016dc
  | 8, 12 => 0x904481bd9016997d8fd5b8278faf63b68f9c8d7d8f7e85b78f532f108f07ff298f0439188ebfc4d98e70a8f48e6174548e51afca8e2d228d8d8d8c8c8d7d2b808d7050208d6196138cf9d90f8cf5db518cbc55858ca08ee28c564a1f8c39ef2c8bfe1f158bf9ac1f8bf8ef468bd8affb8bd5dd3d8b44b64e8b313f378af95f2b8af104c38aebb8cd8addefd28abc432d8a80765f8a59084f8a31c07589b41fc0897f98c8891d8b73890a1709890870db888c16d2887fc3178836d17687eccaff87d44ae6878f7c00873abcfc873a781286df1b5f86ca8c4986b3f4e8869920c38679d8ee863e8dca85e9baae85ac8cf985618e778552cf1785096e7584a4eb09
  | 8, 13 => 0x9d7dd3be9d74f3089d5b548d9d4346a79d31aa1e9d1ccf2c9cc887c49c702a6a9bdba5659b53d3019b2729919af4a6149ac5a49b9a6fb1559a24df759a1ae87b99f3538199e605dd99a889eb9980045f99563c299953801d98a02c33988a940b9856c76d980b978697f29c19973ed5bb971b78fa971b0b0c971576b397079ec696d0746a96bfd52d96135d6e95f6170295beaa3695b644f0958b1c459575775e9535e3b294ba15be94964da3942285489403e07a93ef512a93b4f316936e5d7d92e0a5cc92b76c1d92962d02925f47ca924c0e4492271bc392251e76922391349222e770920fb90a916cbbed913ca0a89117501e90f3b9b090bdf75290bb5efa
  | 8, 14 => 0xa920f00ca9167427a90c755aa8a06769a87d0737a854886da850758ba8249728a7d86a90a7d6ccb2a7b6a8d1a7b45779a787170ba7451c10a7325707a729c84aa6ccf1cda6c36e48a69ea38aa699b8eba676e48fa641cd3da624e046a6132c8fa609bc34a5b90342a5979a20a54897d8a51d260fa5131d6fa503ab16a4bc5e18a4b1058ea4219285a3bc95ada381d7eaa37e26e0a31aba40a2dc573ea2856c09a22ad984a1f93924a1dd5d1fa1227608a11191f4a0cdf1f5a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9f796eda9f7083209f665d639eb37de09e7fde839e6b37349e57715f9e3da5289e2ebeaa9ddc40279db428559d9b0b2d9d99e600
  | 8, 15 => 0xb38e477eb38bd90ab36f1e86b359fd8cb34f9867b3491b5db3294770b3098fafb2fc440cb2eae545b288bb04b2840b19b270e6dfb21132e4b1c7f7b8b1c03c6db1b9b89cb1835a13b12b8a76b0ba412eb07988ffb07786a3afe6373aafb0ccd5af22ab5caf18598aaedf1bd4aed3962eaec60e88ae42d19aae320383ae13f666ae04ca34adeac070ade478c5adb40031ad8c860fad59fbe6ad3efc7bad2b887facf8891eacd12ef0ac905a35ac857047ac6a2aeaac0707d9ac040c56ac03c689abd6dc81aba938e9aba72f48ab8d39dcab8343f3ab658904ab623f55ab5143c1ab346810aae93829aaab0016aa913bfaaa8f5ebaaa83b7faaa085ec7a9dcb0da
  | 8, 16 => 0xc0b1d38bc05ae385c01f313fc007f3c7bffa6377bf92edb9bf6310eabf4b6b8dbf344d4bbf203be4bf043721beaa9bedbe91cc00be9151c1be46a967be3cff8dbe33af47be137c31bdadf2e6bd919daabd29a123bceb6dddbcb2b5c1bca839f7bca76cc7bc61b383bc493651bc2f8825bbec2fc5bbe65413bb73ec4ebb5aa7dabb4b2d4bbaf6b536bad4500ebac7e909ba9b07fdba7e2584ba6412eaba5dd02cba547b15ba0ff7aab97c442db94a71c2b917cd8fb91526ddb8c5c946b8acea46b8a6039ab873dd03b7f3667ab77b7096b777c4cfb74b13ccb7304f88b6e81122b6c6f64cb6b87180b6ad522db5f3d32ab54ee1f2b5416367b3a73663b398956e
  | 8, 17 => 0xcba16045cb9ed109cb644391cb56f0a8cb4cccc0cb0bf4d2caff024acaea6e3dcacc134fcaada87dcaa8a944ca6f605dca61dc07ca247a61c9eba3e0c9c5b1c5c99f71c2c9723d2ac95ae30ec93813c2c8f9ad78c8df9adec8d4d1d4c88e04d1c8056c20c7d6cdfec7a1eb60c78ef939c74fc98cc749d4ecc6d9260ec6961c3bc665ab70c65c11b6c5d12534c5abd77cc5abd254c57e8c6bc577fa23c57106b6c56e85b2c4fea445c4c3a943c439c78cc401c7bcc3cac511c3c94e1ec397e1d1c397ce49c35c2706c33e8f23c31a71ffc319c056c2f82f95c2838668c25b793ec24a4dcbc2054b3fc1c961a3c1c7c6d9c1a17268c1905420c1666d39c1162fb5
  | 8, 18 => 0xd866e599d76b586dd7575791d744e4e4d7202886d70629ebd6d9413cd64c5e49d5a17579d57b2f68d5785759d56e1b5dd54d50f2d513ef94d513864bd4f48d21d4e71ac7d4a765cad4a70246d4950c5cd46d5c29d4289873d4029aa7d33ae6d7d3360f72d3261dd9d303e22ad2ef6187d2ef3c3dd2e7ae7fd292fa8ed271b2e9d2239776d220727dd2093797d18f0176d170931fd134612bd0cad57cd0ca075ad0c5d5bfd0a58c92d0a04b2cd037d80ccfe6e6c3cfe6bf07cf7e006acf539ec1cf2bfc21cf1e1ca8ceeac8afcee4c0d7ce88a557cdfdc547cdaa8891cd75390ecd3d5fe9cd2c68a3cd221a8cccf611f9ccc2315bccaea0ebcca371dacbc2a3a1
  | 8, 19 => 0xe39c45fae3693597e2b31bb3e2699555e2079320e1daa23be1b418c1e17f6a1ee1693461e145aa89e11b01c6e052c65fe04b7191e02ff8c6e01b008cdffc3c88dff6d8e6dfdc66f4df995cf2df7e4a35df752a01df632782df4c7c1bdf333469df3041e7def13f23deea97d0ded08536dec9a6b6de635fcdde2863bfde2301cdde1a2cf5ddcd7784dd836026dd82e64bdd2676c2dcdb46dbdcae7700dc73032bdc400327db9cc1d4db9571fcdb22e5a3db1f1e4fdb1011a3dab46ea1da67937eda3e4308da3bba91d9d7a6ccd9ce1a0cd98aad38d980a4dad965f631d96314cbd92f797bd909a4cbd902d596d8d3cd99d8bf007fd8a178c2d8a058a1d88972f7
  | 8, 20 => 0xf09d6ea6f09436cef08bbb4af023cf4beffe5403efced22eef8f5aa1ef83ac5cef602a22ef56e089ef463ff4eec995ddee9ef714ee936416ee43f5cfedd61869edaebc5ded87fde6ed4cb68cec4d3744ec49cb77ec02065ceb9a0147eb6e52dfeb693e5beb5d2db6ea6b2033ea5ac554ea52f08fe9c11186e9b0e5b2e9ac4e8ae98d012ee98519f3e955a311e90c618ae8b74285e8a34a82e815afe5e7b46f4be7ab016fe7a23e5ee7919837e7484ecae6e03b4ae6c9add1e6b6c017e646e807e642a797e60659a2e5e6e061e5d309aae5ccdce0e5b9d19ce5b3348ae59bb07ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e3e7eb29e3db6be9
  | 8, 21 => 0xfcfd74c7fc959272fc6f4d12fc481500fc1715cdfbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb7dff07fb692170fb443382faea3f8cfa3b72c5fa15893bf9305a69f886cad6f8213c27f7e6f7f4f7cf37def7cd2e3af7984b9cf7965a78f7705476f6ba45b7f6b1a46cf65a6128f65271f2f649ea54f6288c93f5fca222f5d284e5f589f083f50052a3f4ea3e47f4e5aef1f4d53b27f4c26ffbf4a87c20f4a27137f43ab31cf42ebc7ef42190f3f412b20ef3f7ad9df3b5d1abf2d80fa1f2d2750bf29d48ebf2806609f27bd459f2721ab8f2301733f1b3c92ff16dda4df1585dc2f1551f9cf110d2ecf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbf
  | 8, 22 => 0xffdd1f43ffdc5800ff6babe3ff42f187ff27f417ff1600c5fea82cddfe4a5a22fe2600bafe1aa226fe02d276fdcbb131fdae81a5fd22c8df
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fe01b008cdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd8e70a8f485e9baae7be7163e7b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd19d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa00ffffffffcccccccc0000000000000000ffff000000000000ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aa00aa0000000000aa00aa000000000033ff33ff33ff33ff33ff33ff33ff33ffffffffffffffffff0000000000000000
  | 0, 1 => 0xf000f000f000f000f000f000f000f00033333333333333333333333333333333ffff0000ffff0000ffff0000ffff0000ffffaa0000000000aa00aa0000000000ff00ff00ff00ff00ff00ff00ff00ff00e0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c088888888888888888888888888888888ffff0000aa000000ffff0000aa000000
  | 0, 2 => 0xa8a8a8a800000000a8a8a8a800000000ee00ee00cc00cc00ee00ee00cc00cc0088888888000000008888888800000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a8a8a8a888888888a8a8a8a888888888ffff000000000000ff00000000000000ccccccccccccccccccccccccccccccccaaaaaaaa00000000aa00aa0000000000
  | 0, 3 => 0xffffffff00000000ffffffff00000000f000f000f000f000f0000000f0000000aa00aa00aa00aa00aa000000aa000000ffff0000ffff0000000000000000000055ff55ffffffffff55ff55fffffffffff0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000ffffffffffffffff
  | 0, 4 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000aa00aa0088008800aa00aa0088008800aa88aa8888888888aa88aa8888888888ff00ff00ff00ff000000000000000000cc00cc00cc00cc00cc000000cc000000f0f0f000f000f000f0f0f000f000f000aaaaaaaa00000000aaaaaaaa00000000f0f0f0f0c000c000f0f0f0f0c000c000
  | 0, 5 => 0xffffffff0000000000000000000000000fff0fff0fff0fff0fff0fff0fff0fffaa00aa00aa000000aa00aa00aa000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0fc00fc00cc00cc00fc00fc00cc00cc00fc00fc00fc00fc00fc00fc00fc00fc00ffffaa0000000000ffffaa0000000000aa000000aa000000aa000000aa000000
  | 0, 6 => 0xffffffffcc00cc000000000000000000f000f000c000c000f000f000c000c000aaaaaaaa88888888aaaaaaaa888888880000ffffffffffff0000ffffffffffffaaa0aaa000000000aaa0aaa000000000ee00ee00cc00cc00aa00aa0000000000f000f000f000f000f000f00000000000aa00aa00aa00aa00aa00aa0000000000
  | 0, 7 => 0xffffff00ff00ff000000000000000000fa00fa00f000f000fa00fa00f000f000a0a0a0a000000000a0a0a0a000000000ffffaaaa00000000aaaaaaaa00000000ffff0000aaaa0000ffff0000aaaa0000cccccccccccccccccc00cc00cc00cc00ec00ec00cc00cc00ec00ec00cc00cc00cc88cc88cc00cc00cc88cc88cc00cc00
  | 0, 8 => 0xc8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0ff00ff00ff00ff00ff00000000000000ffff000000000000000000000000000055555555ffffffff55555555ffffffffcccccc00cc00cc00cccccc00cc00cc00ffffaaaa00000000ffffaaaa00000000aaaa0000aaaa0000aaaa0000aaaa0000ff00000000000000ff00000000000000
  | 0, 9 => 0xa000a000a000a000a000a000a000a000f0a0f0a0f000f000f0a0f0a0f000f000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ff00ff00ff00ff00ff000000ff000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0aa88aa8800000000aa88aa8800000000aaaaaaaa88008800aaaaaaaa88008800cc00cc00cc00cc00cc00cc0000000000
  | 0, 10 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0cccccccccccccccc8888888888888888ccccc0c0ccccc0c0ccccc0c0ccccc0c0fffff00000000000fffff00000000000ffff0000cc000000ffff0000cc000000fc00f000f000f000fc00f000f000f0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fc800c800c800c800c800c800c800c800
  | 0, 11 => 0xff00ff00ff00ff00ff00ff0000000000f000f000f000f000a000a000a000a000aaaaaaaa80808080aaaaaaaa80808080f0f00000f0f00000f0f00000f0f00000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fffff0f0fffff0f0000000000000000055ff55ff55ff55ff55ff55ff55ff55ff0000ffff0000ffff0000ffff0000ffff
  | 0, 12 => 0xcc33cc33cc33cc33cc33cc33cc33cc33ffff0000ffff0000ff000000ff000000ffffffff00000000ff00ff0000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffffffffffffff00000000ff00ff00ff00ff00aa00aa00aa00aa00ffff0000ffff0000ffff000000000000
  | 0, 13 => 0xffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000ccccccccc0c0c0c0ccccccccc0c0c0c000000000ffffffff00000000ffffffffcccccccccccccccccccccccc00000000f0f0f0f0f0f0f0f0f0f00000f0f00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a055555555555555555555555555555555
  | 0, 14 => 0xf000f000f000f000f0f0f0f0f0f0f0f0ee00ee00ee00ee00aa00aa00aa00aa00cccccccccc00cc00cccccccccc00cc00ffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00ff00ff00cc00cc00ff00ff00cc00cc00cc00cccccc00cccccc00cccccc00ccccff00ff0000000000ff00ff0000000000
  | 0, 15 => 0xffffaa00ffffaa00ffffaa00ffffaa00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c800ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffff0000ffff0000cc88cc88cc88cc88cc88cc88cc88cc88aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8aaaaaaaaaaaa0000aaaaaaaa00000000
  | 1, 0 => 0xff00ff00ff00ffffffffffffffffffffffff00ffffff000000000000000000cc00cc00cccccccccc00cc00cccccccc55555555777777775555555577777777cc00cc00c000c000cc00cc00c000c000aa00aa00a000a000aa00aa00a000a000a800a800a800a800a800a800a800a800fffffffff0f0f0f00000000000000000
  | 1, 1 => 0xffffffffff00ff000000000000000000ff00ff00f000f000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f000000000aaaaaa00aaaaaa00aa00aa00aa00aa00ffffffff00000000cccccccc00000000cccccccccccccccc0000000000000000cc00cc00cc00cc008800880088008800f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 1, 2 => 0x33773377337733773377337733773377ffffffff00000000aa00aa000000000005ff05ff05ff05ff05ff05ff05ff05ffff000000ff000000ff000000ff000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffff0000cccc0000ffff0000cccc00000ff00ff00ff00ff00ff00ff00ff00ff0aaffaaff00000000aaffaaff00000000
  | 1, 3 => 0xffff000000000000ffff00000000cccccccccccccccccccc000000000000ff00ff0000ff00ffff00ff0000ff00ffaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffff0000ff000000ff000000ff000000ff00aa00ff00aa00aa00aa00aa00aa00ffffffff00000000ffff000000000000f0f0f0f0f000f000f0f0f0f0f000f000
  | 1, 4 => 0xaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa00000000aaaa000000000000fcccfcccfcccfcccfcccfcccfcccfcccc000c000c000c000c000c000c000c000ffffffffc0c0c0c00000000000000000ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000ffffaaaaffffaaaa0000000000000000
  | 1, 5 => 0xff00ff00ff00ff00aa00aa0000000000ffff0000ffff0000aaaa0000aaaa0000fcfcfcfc00000000fcfcfcfc00000000c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0aa00aa00aaaaaaaaaa00aa00aaaaaaaaff00ff00f000f000ff00ff00f000f00000000000fffffffffffffffffffffffff800f800f800f800f800f800f800f800
  | 1, 6 => 0xccc0ccc0ccc0ccc0cc00cc00cc00cc00aa00aa00ff00ff00aa00aa00ff00ff00ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0ffffffffaa00aa00ffffffffaa00aa00cccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffffffffffff00ff0000000000fffff0f000000000fffff0f000000000
  | 1, 7 => 0xaa88aa88aa88aa88aa88aa88aa88aa88aaaaaaaaaaaaaaaaaaaaaaaa0000000000ff00ffffffffff00ff00ffffffffff55aa55aa55aa55aa55aa55aa55aa55aafffff000fffff0000000000000000000cc00c000cc00c000cc00c000cc00c000f000f00000000000f000f00000000000c888c888c888c888c888c888c888c888
  | 1, 8 => 0xa8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0ececececccccccccececececcccccccccc80cc80cc80cc80cc80cc80cc80cc80ff00ff00cc00cc00ff00ff0000000000ffff0000ffffffffffff0000ffffffffa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffff0000000000ffffff000000000033003300330033003300330033003300
  | 1, 9 => 0xeeeeeeeeccccccccaaaaaaaa00000000eecceecceecceeccaa00aa00aa00aa00eeeeeeee00000000aaaaaaaa00000000ffffffffaaaaaaaaffffffffaaaaaaaaaa55aa55aa55aa55aa55aa55aa55aa55fa00fa00fa00fa00fa00fa00fa00fa00fffff000fffff000fffff000fffff000f0000000f0000000f0000000f0000000
  | 1, 10 => 0xaa00aa00ffffffffaa00aa00ffffffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0aaaaaaaa00aa00aaaaaaaaaa00aa00aaffff0000ffff00000000ffff0000ffffcccccccccccccccc8800880088008800fffffffff000f000fffffffff000f000cc00cc00cc00cc00ccccccccccccccccff00ee00ff00ee00aa00aa00aa00aa00
  | 1, 11 => 0xaaaaa0a0aaaa0000aaaaa0a0aaaa0000ec00ec00ec00ec00ec00ec00ec00ec00f000f000f000f000fc00fc00fc00fc005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fff00ff00ff000000ff00ff00ff000000f0f0f000f0f0f000f0f0f000f0f0f00055005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaff
  | 1, 12 => 0xaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0ffffaa00ffffaa00aa00aa00aa00aa00ffff0000ff000000ffff0000ff000000aaaaaaaaa000a000aaaaaaaaa000a000cccccc00cccccc00cccccc00cccccc00ffff0000ffff0000aa000000aa000000a888a888a888a888a888a888a888a888cc88cc88cc88cc88cc00cc00cc00cc00
  | 1, 13 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa0000000000000000faf0faf0faf0faf0faf0faf0faf0faf0aaaaaaaa00000000aaaaaaaaaaaaaaaaffffffffffffffffccccccccccccccccffffffff00000000aaaaaaaa00000000eecceecceecceecceecceecceecceecc88008800880088008800880088008800
  | 1, 14 => 0xccffccffccffccffccffccffccffccfff0f0f0f0f0f0f0f0a000a000a000a000ff00f000f000f000ff00f000f000f000ffffa0a000000000ffffa0a00000000000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fff00ff00ff00ff00aa000000aa000000cccccccccccccccc8888888800000000
  | 1, 15 => 0xccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0aa88aa88aa88aa88aa00aa00aa00aa00ffffaaaaffff0000aaaaaaaa00000000aaaa000000000000aaaa000000000000aa00a000aa00a000aa00a000aa00a000ff00f000ff00f000ff000000ff000000f0f0f0f0f0f0f0f0a0a0a0a000000000aaaaaaaaaa000000aaaaaaaaaa000000
  | 2, 0 => 0x55555555000000005555555500000000e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fcccccc00cccccc00cc00cc00cc00cc0000ff00ff33ff33ff00ff00ff33ff33ffffffaaaa00000000ffff000000000000aa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
  | 2, 1 => 0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3faaaaaaaa55555555aaaaaaaa55555555fa00f000fa00f000fa00f000fa00f000ffffffffffff0000ffffffffffff0000aaaaa000aaaaa000aaaaa000aaaaa00055ff55ff0000000055ff55ff00000000ffffff0000000000ff00ff0000000000ffff000000000000aaaa000000000000
  | 2, 2 => 0xcccc000000000000cccc000000000000ffffffffffffffffaaaaaaaaaaaaaaaaffccffcc00000000ffccffcc00000000eeeeeeeeeeeeeeee0000000000000000aaaaaaaaaa00aa00aa00aa00aa00aa00fffff0f0f0f0f0f0000000000000000037373737373737373737373737373737fffffffff000f0000000000000000000
  | 2, 3 => 0xcc44cc44cc44cc44cc44cc44cc44cc44ffffffffcc00cc00ffffffffcc00cc00f080f080f080f080f080f080f080f0800000ffff0000ffff00ffffff00fffffff0a0f000f0a0f000f0a0f000f0a0f000aaaaaaaa88880000aaaaaaaa88880000fcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0ffffccccccccccccffffcccccccccccc
  | 2, 4 => 0xeeeeeeeecccccccccccccccccccccccce000e000e000e000e000e000e000e0000000ffffffff00000000ffffffff0000ffffffffffffffffff00ff00ff00ff00c8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c0aaaaaa0000000000aaaaaa0000000000ffff0000f0000000ffff0000f0000000ffffffff00000000fff0fff000000000
  | 2, 5 => 0xcccc3333cccc3333cccc3333cccc3333cc88cc00cc88cc00cc88cc00cc88cc00aaaaaaaaaaaa0000aaaa0000aaaa0000ffffffff00000000ff00000000000000ffffffffffffffffaa00aa00aa00aa00aa00aa00aa00aa000000000000000000000000ff000000ffffffffffffffffffff00f000ff00f000ff00f000ff00f000
  | 2, 6 => 0x11ff11ff11ff11ff11ff11ff11ff11ffffffffffffffffffffff000000000000f0f0f0f0f0f0f0f0f000f000f000f000fafafafaf0f0f0f0fafafafaf0f0f0f0ffffeeee00000000aaaaaaaa0000000000000000ffffffff00ff00ffffffffffaaaaaaaaaaaaaaaaaa000000aa000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 2, 7 => 0x555f555f555f555f555f555f555f555ff0f0f0f0f0f0f0f0f0f0000000000000ffff000000000000ffff0000ffff0000fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0aaffaaff00ff00ffaaffaaff00ff00ffaa00aaaaaa00aaaaaa00aaaaaa00aaaacc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0caaaaaa00aaaa0000aaaaaa00aaaa0000
  | 2, 8 => 0xffff00000000ffffffff00000000ffff0000ffff5555ffff0000ffff5555ffffaaaaaaaaaaaaaaaa5555555555555555ffff0000aaaa0000ffff000000000000fffffffffffffffff000f000f000f000f000f000f000f0000000000000000000ffccffccffccffccffccffccffccffcc00005555ffffffff00005555ffffffff
  | 2, 9 => 0xfaaafaaafaaafaaafaaafaaafaaafaaa333f333f333f333f333f333f333f333f55775577557755775577557755775577ffff000088880000ffff000088880000aaa0aaa0aaa0aaa0aa00aa00aa00aa00aaaaaaaaffffffffaaaaaaaafffffffff0fff0fff0fff0fff0fff0fff0fff0fff0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 2, 10 => 0x55555555aaaaaaaa55555555aaaaaaaa5555aaaa5555aaaa5555aaaa5555aaaafffffffff0f0f0f0fffffffff0f0f0f0e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0aaaaaaaaaa00aa00aaaaaaaaaa00aa00ff00ff00ff00cc00ff00ff00ff00cc00f000f000f0f0f0f0f000f000f0f0f0f0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0
  | 2, 11 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffcccc0000000000000000aaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a000ff00ff00ff00ff00ff00fffffffffffcfcccccccccccccfcfccccccccccccc0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f00000000000000000
  | 2, 12 => 0xffff0000ffff0000ff00000000000000333333333333333333ff33ff33ff33ffaaa0aaa0aa00aa00aaa0aaa0aa00aa000000000033333333ffffffffffffffff0000000000ff00fffffffffffffffffff0f0f000f0f0f000f000f000f000f00000ffffff00ffffff00ffffff00ffffffccc0ccc0cc00cc00ccc0ccc0cc00cc00
  | 2, 13 => 0xcccccccccccccccc33333333333333330f000f000f000f000f000f000f000f001f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1ffa00fa00fa00fa00aa00aa00aa00aa00cccccccccccccccccc000000cc000000fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0000000000000f0f0000000000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 2, 14 => 0xea00ea00ea00ea00ea00ea00ea00ea00aaaaaaaaaaaa8888aaaaaaaaaaaa8888555555555555ffff555555555555fffffffff0f0fffff0f0fffff0f0fffff0f0ff00ff00c000c000ff00ff00c000c000f050f050f050f050f050f050f050f0500f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f05a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
  | 2, 15 => 0xaaaaaaaaa0a00000aaaaaaaaa0a00000cccccccc33333333cccccccc333333330f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f11ff11ff11ff11ff55ff55ff55ff55ff99999999999999999999999999999999ccc0cc00ccc0cc00ccc0cc00ccc0cc00ffff0000aaaa0000aaaa0000aaaa0000ff00ff00ff00ff0000ff00ff00ff00ff
  | 3, 0 => 0x555555555555555555ff55ff55ff55ffaaaaaaaa88888888aaaaaaaa00000000ffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000fffffffffffffffff0f0f0f0f0f0f0f0ccccccccc000c000ccccccccc000c000ffccffccccccccccffccffcccccccccceeeeeeeecccccccceeeeeeeecccccccc
  | 3, 1 => 0xffffff00ff00ff00ffffff00ff00ff00ffffaaaaffffaaaaffffaaaaffffaaaafff0fff0fff0fff0fff0fff0fff0fff0aaaaaaaaaaaaaaaaaa00aa0000000000fff0fff000000000fff0fff00000000000ffff0000ffff0000ffff0000ffff00aaaaa0a000000000aaaaa0a000000000e000e000e000e000a000a000a000a000
  | 3, 2 => 0xfafafafafafafafafafafafafafafafa57575757575757575757575757575757ccccccccccccccccccc0ccc0ccc0ccc0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fccccc0c0c0c0c0c0ccccc0c0c0c0c0c0ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff00000003ff03ff03ff03ff03ff03ff03ff03ff
  | 3, 3 => 0xffffffff0000000000000000ffffffffaaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0aaa0aa00aaa0aa00aaa0aa00aaa0aa00ccccc000ccccc000ccccc000ccccc000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0cccccccccccccccccc00cc0000000000ffffffffcccccccccccccccccccccccc
  | 3, 4 => 0xc8c8c8c8c8c8c8c88888888888888888ff0000ffff0000ffff0000ffff0000ff5555555555555555aaaaaaaaaaaaaaaa0f0ff0f00f0ff0f00f0ff0f00f0ff0f0ffffffffffffffffaaaaaaaa00000000aaaaaaaa000000000000000000000000ffaaffaaff00ff00ffaaffaaff00ff00f0a0f0a0f0a0f0a0f000f000f000f000
  | 3, 5 => 0x55005500ff00ff0055005500ff00ff000000ffff0000ffffffff0000ffff0000fcfcfcfcccccccccfcfcfcfcccccccccaa80aa80aa80aa80aa80aa80aa80aa80ffff0000a0a00000ffff0000a0a0000000ff00ff00ff00ff00ffffff00fffffff0f0f0f0c0c0c0c0f0f0f0f00000000000ff00ffff00ff0000ff00ffff00ff00
  | 3, 6 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaaa5555aaaa5555aaaa5555aaaa555500005555ffffffff55555555ffffffff5555ffff5555ffff5555ffff5555ffffcccccccccc00cc00cc00cc00cc00cc00cc88cc88cc88cc8888888888888888880000ffff0000ffffffffffffffffffff
  | 3, 7 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0c0f0c0f000f000f0c0f0c0f000f000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff000000000000ffffffffffffffffcc00cc00cc00cc00ffff0000ffff0000ffff5555ffff5555
  | 3, 8 => 0x3333333333333333222222222222222200000000ffff000000000000ffff0000ffffffaaffffffaa0000000000000000aaaaaa00aa00aa00aaaaaa00aa00aa00aaaaaaaaaaaaaaaaaaaa8888aaaa8888ffff000055550000ffff0000555500000f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fffffff00ffffff00ff00ff00ff00ff00
  | 3, 9 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffaaaaaaaaffffffff00000000aaaaaaaaafafafafaaaaaaaaafafafafffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffff0000ffffdddddddddddddddddddddddddddddddd44444444444444444444444444444444
  | 3, 10 => 0x555055505550555055505550555055500000ffff0000cccc0000ffff0000cccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaccccccccccccccccccccccccffffffffff00ff00ff00ff00cc00cc00cc00cc00ffff0000ffff0000aaaa000000000000ffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 3, 11 => 0xffaaffaaffaaffaaff00ff00ff00ff0000000000aaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaaa00f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a00f0f0f0f0f0f0f0fffffffffffffffffffffff00ffffff00ffffff00ffffff00ffffffffff00ff00ff00ff00ff00ff00ffffffff0000ccccffffffff0000cccc
  | 3, 12 => 0xcccc0000cccc0000cccc0000ccccffffffffffffccccffffffffffffcccc0f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaaaaaaaaaaaaaaaaaaff55ff55ff55ff55ff55ff55ff55ff55ffff0000ffffff00ffff0000ffffff0000f000f000f000f000f000f000f000f000ff00ff00ff00ff00aa00aa00aa00aa
  | 3, 13 => 0xffffcc00ffffcc00ffffcc00ffffcc00f0f0f0f0f0f0f0f0f0f0f0f0f0f00000fc00f000fc00f000fc00f000fc00f000ffffffff88888888ffffffff88888888ff00ff0fff00ff0fff00ff0fff00ff0fffffffcc00000000ffffffcc00000000f000f000f000f000ff00ff00ff00ff00ccccffffccccffffccccffffccccffff
  | 3, 14 => 0xff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000ffffffff00000000ffffffff55555555ff00ff00aa00aa00ff00ff00aa00aa00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfffff0f0ffff0000fffff0f0ffff0000ffffcccc00000000ffffcccc00000000
  | 3, 15 => 0xffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000ccfcccfcccfcccfcccfcccfcccfcccfc0000ffff00ffffff0000ffff00ffffffffff0000fafa0000ffff0000fafa00000000000000000000fffffffff0f0f0f0ffff0000ffff00ffffff0000ffff00ffaaffaaffaaffaaffaaaaaaaaaaaaaaaa
  | 4, 0 => 0xf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0aaaaaaaaaa88aa88aaaaaaaaaa88aa88ffff5555ffff55555555555555555555fffffffffffffffff0f00000f0f00000ff00ff00ff00ff00ff00cc00ff00cc00ff00ffffff00ffffff00ffffff00fffffcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
  | 4, 1 => 0xf0f0f0f0f0f0f0f03333333300000000333333330000000005050505050505050505050505050505f0f0f0f0f0f00000f0f0f0f0f0f0000000ff00ff00ff00ff55ff55ff55ff55ffff00ff00ffffffffff00ff00fffffffffafafafa00000000fafafafa00000000c0c0c0c0c0c0c0c0cccccccccccccccc
  | 4, 2 => 0xaa00aa00aa00aa00aaaaaaaaaaaaaaaacfcfcfcfcfcfcfcfcccccccccccccccca0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa0000ffff0000ff000000ffff0000ff00f000f0f0f000f0f0f000f0f0f000f0f0ff00ff00ff00ff00ffffffffffffffffff00aa00ff00aa00ff00aa00ff00aa00f0f0f0f0f0f0f0f0ffffffffffffffff
  | 4, 3 => 0xf0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaffffffff0f0f0f0fffffffff0f0f0f0fdddddddddddddddd555555555555555533333030333330303333303033333030ffccffccffccffccff00ff00ff00ff00f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0
  | 4, 4 => 0x55555555505050505555555550505050ffffffffffffffffaaaa0000aaaa00000000000000000000ff00ff00ff00ff00fe00fe00fe00fe00fe00fe00fe00fe0000cc00cc00cc00cc00cc00cc00cc00ccf0fff0fff0fff0fff0f0f0f0f0f0f0f0ffff5555ffff5555ffff5555ffff555555550000555500005555000055550000
  | 4, 5 => 0xaa00aa00aa00aa00aa00aa00aa00aa000000000000000000ff00ff00ff00ffffffffff00000000fffffffffffffffffffffffffafafafa0000000000000000ff00ff00ff00ff00f000f000f000f000fff00000fff00000fff00000fff00000f0f0f0f0f0f0f0f0f000f0000000000011111111111111111111111111111111
  | 4, 6 => 0xaaffaaffaaaaaaaaaaffaaffaaaaaaaa5555555555005500555555555500550000000000ffffffff0000ffffffffffff00005555000055550000555500005555f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0aaffaaaaaaffaaaaaaffaaaaaaffaaaa00000000ffffffff0000000000000000ffffaaaaffff0000ffffaaaaffff0000
  | 4, 7 => 0xff00ff0000000000ff00ff00000000ccccccccccccccccfcfcfcfcfcfcfcfcf0faf0faf0faf0faf0faf0faf0faf0faff0fff0fff0fff0fff0fff0fff0fff0ffffff0f0fffff0f0ffff0000ffff00005555555555ff55ff5555555555ff55ffaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa055555555555555555500550055005500
  | 4, 8 => 0x555500005555555555555555555503030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00a8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a000000000ffffffff55555555ffffffffccccccccccccccccccccffffccccfffffffff0f000000000ffff000000000000ffffffff55555555ffffffff55555555
  | 4, 9 => 0xf1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f100ff00ff0fff0fff00ff00ff0fff0fffffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000fffffafa00000000fffffafa00000000fffffcfc00000000fffffcfc0000000000ff00f000ff00f000ff00f000ff00f0ecececececececececececececececec
  | 4, 10 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffff0f0fffff0000ffff0f0fffffffff0000ffffffffffff0000ffffffffffffffffffff555555555555555555555555555555550000000000000000ffffaaaaffffaaaaffff0000ffff0000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa55005500000000005500550000000000
  | 4, 11 => 0x5555555555555555ffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000ffaaffaaffaaffaaaaaaaaaaaaaaaaaacccccfcfcccccfcfcccccfcfcccccfcff0f0f0f0f000f000f0f0f0f000000000aaaaaa88aaaaaa88aaaaaa88aaaaaa88
  | 4, 12 => 0xffffa0a0ffffa0a0ffffa0a0ffffa0a000003333000033330000333300003333fffffff000000000fffffff000000000ffff0000ffff0000fcfc0000fcfc0000ccffccffccffccffccccccccccccccccffffffff00ff00ffffffffff00ff00fff0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ccccccccccffccffccccccccccffccff
  | 4, 13 => 0xfc00fc00fc00fc00fc00fc00fc00fcaaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0ff00ff00fc00fc00ff00ff00fc00fc00ffaaff00ffaaff00ffaaff00ffaaff00fffffffff0f00000fffffffff0f00000ff00ff00ff00ff00ff55ff55ff55ff55ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000
  | 4, 14 => 0xffffffff00000000aaaaaaaa0000ffff0000ffff0000aaaa0000aaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000afafafafafafafafaaaaaaaaaaaaaaaaccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafaf33333300333333003333330033333300
  | 4, 15 => 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdaaaaaaaaaaaaaaaaaaaaaaaa88888888ffffffffccccccccffffffff00000000ff00ff00ff00ff00ee00ee00ee00ee0000000000000000003333333333333333fff0fff0ff00ff00fff0fff0ff00ff00fafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 5, 0 => 0xffffff00ffffff00ffff0000ffff0000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffccffcc00000000aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffffeeeeffffeeee0000000000000000ffffffffeeeeeeee0000000000000000aaaaaaaaa0a0a0a0aaaaaaaa00000000
  | 5, 1 => 0xff000000ff000000ff000000ff00f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ff11ff11ff11ff11ff11ff11ff11ff110f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aaaaaaaaaaaaaaaaaaaaa000000000000ffff0000eeee0000ffff0000eeee0000aaaaaaaa0000aaaaaaaaaaaa0000aaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f000
  | 5, 2 => 0xffffffffaaaaa0a0aaaaa0a0aaaa0000aaaa0000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000ffffffffc0c0c0c0ffffffffc0c0c0c0ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
  | 5, 3 => 0xfffffffffffffffffff0fff0fff0fff00000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffff00cc00ff00cc00ff00cc00ff00cc000f0f0f0fffffffff0f0f0f0fffffffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeff00ff00ff00ff00ff00aa00ff00aa00
  | 5, 4 => 0xf0f0f0f0000000000000000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaffffffff0000000000ffff0000000000000000ffff3333ffff0000ffff3333ffff111111111111111155555555555555550f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f0000fa00fa00fa00fa00fa00fa00fa00fa
  | 5, 5 => 0xffffffffffffffff0000000000ff00ff33333333333333333333000033330000ffffffff00000000ffffaaaa00000000555555555555000055555555555500000f0f0fff0f0f0fff0f0f0fff0f0f0fff00000f0f00000f0f00000f0f00000f0fcceecceecceecceecceecceecceecceef0f0f000f0f0f000f0f00000f0f00000
  | 5, 6 => 0xaaaaaa00aaaaaa00aaaa0000aaaa0000555555555f5f5f5f555555555f5f5f5fffff0000fffff0f0ffff0000fffff0f033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff0000ffff0000f0f00000ffff0000f0f00000ffff0000ffff5555ffff5555ffff
  | 5, 7 => 0xffff0000c0c00000ffff0000c0c00000ffffffffffffffff000000ff000000ffffffffff000000ffffffffff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000f0fff0fff0f0f0f0f0fff0fff0f0f0f0fafafafafafafafaaaaaaaaaaaaaaaaaffff0000ffff3333ffff0000ffff3333ff00ee00ff00ee00ff00ee00ff00ee00
  | 5, 8 => 0xffffffffffffffffa0a0a0a0a0a0a0a000ff00ff00cc00cc00ff00ff00cc00ccaaffaaffffffffffaaffaaffffffffffffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ff0fff0fff0fff0fff00ff00ff00ff000000ffff0000aaaa0000ffff0000aaaaffffffffa0a0a0a0ffffffffa0a0a0a0
  | 5, 9 => 0xffffffffffff0000ffff0000ffff000000000000f0f0f0f000000000f0f0f0f033223322332233223322332233223322aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8f0fff0f0f0fff0f0f0fff0f0f0fff0f0ffffffccffffffcc0000000000000000afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 5, 10 => 0xffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00ffff0000ff000000ffff000000000000aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ff0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c
  | 5, 11 => 0xffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00ffff0000ffffaaaaffff0000ffffaaaaccffccccccffccccccffccccccffccccffff000000ff0000ffff000000ff0000aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00
  | 5, 12 => 0xffff0000fcfc0000ffff0000fcfc0000000000000f0f0f0f000000000f0f0f0fffffffffcccc0000ffffffffcccc0000ffaaffaaffaaffaa000000000000000055555555555555555555ffff5555ffffff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0
  | 5, 13 => 0xffffffffccccccccffffffffffffffff000000000f0f0f0f0000ffff0000ffff0000fffffffffffffff0ff00fff0ff00fff0ff00fff0ff00ffff0000ffff0000eeee0000eeee00000f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffffffffff0000000033333333ffff0000ffff0000ffff0000ffffffff
  | 5, 14 => 0xfffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a80f0f0f0f0f0f0f0f0fff0fff0fff0fffffffffffaaaa0000ffffffffaaaa0000ffff00000f0f0000ffff00000f0f0000ff00ff00000000000000000000000000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5
  | 5, 15 => 0x330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00ffffeeee00000000ffffeeee000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff00ffffffffaaaaaaaa00000000000000000f0f0f0f0f0f0f0f0f0fffff0f0fffff33333333330033003333333333003300
  | 6, 0 => 0xf0fffff0f0fffff0f0fffff0f0fffffffffffff00000000fffff0f0000000003232323232323232323232323232323200ff00ff00f000f000ff00ff00f000f0aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0555555ff555555ff555555ff555555ff55555f5f55555f5f55555f5f55555f5faaaaaaaaffffaaaaaaaaaaaaffffaaaa
  | 6, 1 => 0xff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ff00ff0000000000ff00ff00ffaaffaa00000000ffaaffaa00000000aafaaafaaafaaafaaafaaafaaafaaafacccccccccfcfcfcfcccccccccfcfcfcfffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000
  | 6, 2 => 0xffffffff00000000eeeeeeee00000000ccccccccccccccccddddddddddddddddaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee555555555555555555555555ffffffff00000000ffffff0000000000ffffff00ffffffff00005555ffffffff0000555555445544554455445544554455445544aaaaaaaafafafafaaaaaaaaafafafafa
  | 6, 3 => 0xaaaaaaaaaaaaaaaaaa88aa88aa88aa88ccccccccffffffffccccccccfffffffffffffff0fffffff00000000000000000aaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000000000555555550000000055555555
  | 6, 4 => 0xffffffff00000000ffaaffaa00000000eeeeeeee00000000eeeeeeee0000000000000f0fffffffff00000f0fffffffffffffffff00000000ffffcccc00000000ffff0000ffffffffffff0000ffff0000ff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000
  | 6, 5 => 0xf0f0f0f0f000f000f000f000f000f000000f000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ff00ff00ff00ff00ff00ff00fffffffff0c0f000f0c0f000f0c0f000f0c0f000aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0ffffffff00000000fafafafa00000000ffff0000ffffccccffff0000ffffcccc
  | 6, 6 => 0xa8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a000000000cccccccc00000000ccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000000000ffffffffff000000ffffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0effffffaa00000000ffffffaa00000000
  | 6, 7 => 0xffffffff00000000aaaa000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0fffffffffffff0000000000000000000055555555555555555555555500000000ffffffffffffffff00000f0f00000f0f00000f0f00000f0fffffffffffffffff0f0f0f0f000000000f0f0f0f00000000
  | 6, 8 => 0xffff0000ffcc0000ffff0000ffcc0000fffffffffcfcfcfc0000000000000000aabbaabbaabbaabbaabbaabbaabbaabbf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050ffff0000ffff0000ffcc0000ffcc0000ffffffffffccffcc0000000000000000
  | 6, 9 => 0xf0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00ff88ff88ff88ff88ff88ff88ff88ff88ffffffffff000000ffffffffff000000ccddccddccddccddccddccddccddccddffffffffffffff0000000000000000005555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000
  | 6, 10 => 0xaaaaaaaaaa00aa00aaaaaaaa00000000333333333333333333333333000000000000000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00000000000000ffffaaaa00000000ffffaaaaaa88aa88aa00aa00aa88aa88aa00aa00f0f0f0f0f0f0f0f0a0a00000a0a00000aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00
  | 6, 11 => 0xffffffffffff0000ffffffff000000005555555555555555ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f055555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0fffffffffafafffffafa000000000000000054545454545454545454545454545454
  | 6, 12 => 0xf0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcffff0000ffff5555ffff0000ffff555500000000333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff
  | 6, 13 => 0xff00ff00fa00fa00ff00ff00fa00fa0000000000000000000000ffff0000ffffff00ff00ff00ff00fa00fa00fa00fa000000000000ff00ff0000000000ff00fffff0fff0fff0fff0ff00ff00ff00ff00ffff0000ffff0000f0f00000f0f00000abababababababababababababababab00ee00ee00ee00ee00ee00ee00ee00ee
  | 6, 14 => 0xffffffffff00ff000000ffff0000ffff0000ffff00000000fff0f0f0fff0f0f0fff0f0f0fff0f0f000ff00ff00ff00ff00ff00ff000000000000ffff0f0fffff0000ffff0f0ffffff0f0f0f0f0f0f0f0f0000000f0000000f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcfffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 6, 15 => 0xffffff00ffff0000ffffff00ffff0000ffff0000f0f00000ffff000000000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f00033303330333033303330333033303330ffff0000ffff0000fafa0000fafa0000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0
  | 7, 0 => 0xcccccccccccccccc0c0c0c0c0c0c0c0cff03ff03ff03ff03ff03ff03ff03ff03f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ff00ff00ff33ff33ff00ff00ff33ff33cccfcccfcccfcccfcccfcccfcccfcccfaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8000000000f0f0f0fffffffffffffffff00550055005500550055005500550055
  | 7, 1 => 0xffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000033333333303030303333333330303030fc00fc00f000f000fc00fc00f000f0000000000000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ff00ff00ff0fff0fff00ff00ff0fff0f0000aaaa0000aaaaaaaaaaaaaaaaaaaa
  | 7, 2 => 0xffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f55555550055555500555555005555550000000000fffff0f000000000fffff0f0aaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 7, 3 => 0xaa88aa00aa88aa00aa88aa00aa88aa00fffffcfcfffffcfc0000000000000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8ffffeeeeffffeeeeaaaaaaaaaaaaaaaaf0c0f0c0f0c0f0c0f000f000f000f0000000000000000000ffffffff00000000
  | 7, 4 => 0xfffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaa8888888888888888f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffaaaaaaffaaaaaaffaaaaaaffaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaff05ff05ff05ff05ff05ff05ff05ff05
  | 7, 5 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffccffccff00ff00ffccffccff00ff00ffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000eeeecccceeeecccceeeecccceeeecccc
  | 7, 6 => 0xffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccffffccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000ffffffffffffffffc0c0c0c0c0c0c0c0
  | 7, 7 => 0x33330000333300003333000033330000ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a00000000000000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffaa0000ffaa0000ffaa0000ffaa0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
  | 7, 8 => 0xffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffffccccffffccccffff0000ffff0000fffffffffffffffffafafafafafafafaeeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffcc22222222222222222222222222222222fffffffffff0fff0fffffffffff0fff0
  | 7, 9 => 0xffffffffffffffffcccc0000cccc0000fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0a0a00000a0a00000a0a00000a0a00000ffffffffffffaaaaffffffffffffaaaafffffffffffffffffffffffff0f0f0f0
  | 7, 10 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcfafa0000fafa0000fafa0000fafa0000ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000
  | 7, 11 => 0xfcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0fafafafafafafafa0000000000000000aaaa8888aaaa8888aaaa8888aaaa8888fffffafafffffafafffffafafffffafa
  | 7, 12 => 0x30303030303030303030303030303030fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffccccffff0000ffffccccffff0000fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fff0fff0fff0fff00000000000000000
  | 7, 13 => 0xfffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0fffffffffffffffffffff0f0fffff0f0
  | 7, 14 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fafaaaaafafaaaaafafaaaaafafaaaaaf0f00000f0f000000000000000000000eeeeeeeeeeeeeeeeccccccccccccccccffcc0000ffcc0000ffcc0000ffcc0000fffafffafffafffafffafffafffafffaaaaa0000aaaa00000000000000000000
  | 7, 15 => 0xffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x102001c0600141f078110741c50100f01c1901540403c1106c0050101a01c190014180100f0440250100b0501700140400c160540050100b0501300141203c110400050100f0080e00140d00c070300050100b0280900140800c070080050100301c0601540400c02004005
  | 5, 0, 1 => 0x100f0442d00140d00c110302450102c01c060014040ac140640050102a0502100142900c070a000507c0308c1d07140403c0709c0050100301c2600140400c070080050100301c2500141200c1108424507c1e08c190714040881100800501003058090014180100f01c215
  | 5, 0, 2 => 0x100f0840100140f01c210d00050100301c060dd40d03c110300050103601c1900140403c070d4005010070842e00140803c110080050100f0440601540403c0700800503c110083400140403c110cc005010030443200140d0c4110c02f50480f04421001404044020b8005
  | 5, 0, 3 => 0x118030442111540403c110080050100301c1b00140403c071100050100f01c190dd40400c110083f50600400c0700940400c430080051080f01c4100144000c110843f50103e0443d00140d03c070f00050ec0f01c2100140403c3a084005010030e41900140400c38008005
  | 5, 0, 4 => 0x104e0440200140402c0a0540050104d01c2100144c00c110f01c503403044320bd40403c4b0840050100f01c2100140400c071280050100f01c4900140d0c4480642f5010360442600140403c110400050a40f044280014040d8110180050100f0442600140402c470f4005
  | 5, 0, 5 => 0xc07008340014041481108400503403120300bd40400c39084005010070085100140400c070b4005048030441009141f0345013c005
  | 6, 0, 0 => 0x1880d00c070182f607c0d15c111840060345f03c110642f61805f00c110642f607c0d044061780060100b00c1117400607c0b1701116c5a607c0d01c5914400607c0f0180e1600060100301c1900800607c0d02c571580060100b00c5508400607c0d00c480180061500d03c070640060100b03c1106405607c5303c07064006
  | 6, 0, 1 => 0x1bc0b1b86d06400603407018511b000607c3b03c0706400607c04088110180061800b00c6b0642f607c4c1a8110641c607c0d02c501a40060346500c111a024607c0d00c6706400607c6603c1106400607c0d03c1101800607c0d03c070643760346503c1119000607c4c00c110641c607c0d18c0914400607c0403c3a064006
  | 6, 0, 2 => 0x100f01c191b000607c4000c110643f607c0d03c1100800607c0d03c111d800607c0d00c0706c00607c0318c091600060100b00c750840060100b00c740840060107300c110840060104003c1108400607c0d03c071100060107200c111a000607c0301c5916000607c0f1c41916000601070044190b800607c0d03c4b1a0006
  | 6, 0, 3 => 0x1bc0b1b81106480607c0d03c1109800607c7f00c070a000607c0d02c470f400607c0400c0701800607c0d1f8691f400607c0d134071a000607c7c00c070181c60601f034031ec06607c0d03c071e800600c07018581b000607c0b050791600060100b00c111e00060100b044441440060342a050191b000607c0d1dc11018006
  | 6, 0, 4 => 0x340b00c8b0848a607c0d00c0622400607c0d00c5900400607c042201101800621c1f1980304419607c0d03c070648660100b080110640060340f214191b00060340f01c210002f607c6603c110642460100b00c1121000607c0d00c8320800607c0d0d8110180060600402c0f04421607c0d0f8111a400607c0d03c07204006
  | 6, 0, 5 => 0x3403018011b00060100b00c6d08400607c9400c1124c86607c0d078110180060601f034110182e607c9203c1101800607c0d044192440060100b00c111a00560100b00c0706437601003044901f40060347003c110648f60348e00c110642f607c0d03c110400060345f234110642f607c0d00c0723000607c0400c07008006
  | 6, 0, 6 => 0x346500c1903824607c9b00c1106424607c0d00c072680060349900c070180060107003c0706400602c03044440d00061509403c110640060100b260110840061c00f044190d000607c070642e1600060345f00c111a02f60340b2346b0642f607c0d00c0625c0060100b00c110940060340301c0625800607c0d04469254006
  | 6, 0, 7 => 0x7c6f00c0701800607c0d294a40180060100b00c11064a362880403c110180062880d03ca101800607c0d00c11184a0607c0d00c071280060107200c1903800607c0f0440627c0060100b00c9e0840060100b00c110080060349d00c110640060100b00c0711000607c0d03c0712400607c0d03c1127000607c0d0d811098006
  | 6, 0, 8 => 0x7c0d02cac13c0060340301cab1b000607c0400c7b018006010aa1b81106400607c0d064010b80062a40d17c030441960100b03c1109c0060100b00c1109800607c0d2a0111a4006010030840e1f40060340b1b86d06480607c0d03c590380060100b00c1129c0060100b00c110848060100b00c112980060601f03c11018586
  | 6, 0, 9 => 0x7c0b00cb32c81c6034b103c110642f60100b00c1104000601003058110840060100b044211440060345f00c6b0642f60601f0340b1f86962c00d03c0706400603403044212bc2f607c0b15c112b800607c6600c111a02460100b2b41406400607c0d03c070840060340f0180e1b00060a40b00c110a000607c6603c11190006
  | 6, 0, 10 => 0x7c04044060b8006010032e4070640060100b00c190380560340301c591b00060347000c111a08f607c0d03cb801800607c0f0640116000607c0d03cb706400607c0d00c072d800607c0d03c1119000607c9403c110648660346503c111a000607c0d03cb50640062d00d03c110080060601f0340f01c0660100b00c110d4006
  | 6, 0, 11 => 0x340b050791b000607c0d03c072fc00607c0d03c072f80060107000c071a000607c0d03c4b0840060100f044192f4006010031b8070180060100b00c0712400607c0d00c112f00060346500c1108424607c0d03c11018bb60345f00c190382f607c0d02c7e13c0060340318c091b000607c0d00cba01800607c4600c11064456
  | 6, 0, 12 => 0x100b00c8b0648a61bcaa1b81106400630c0f01c191b000607c4c00c112c81c607c0d02c113080063040d00c0701800607c0d03c0630000607c0d260070180060100f01c190002f60100b0b0110180060340b234110842f60107200c1108400601003044191f40560ec0b00c111100060100b088110840060601f0340f01c196
  | 6, 0, 13 => 0x7c0d00c2301800607c0d0c40706400602c03044210d000607c0d1340708400607cc93201101800607c0d02c471a400607c0f01c192b800607c0d03c1131c0060100b00cc608400607c6003c110180060104600c110642f607c4c03c110641c607c0d0e8190b800607c0d03cc5064006010c400c110640060340400c07008006
  | 6, 0, 14 => 0x340b234112f82f607c0d03c110188f6060041c8030441960100b00c113340063300d03c070840060600402c030840e61880d03c070642f607c0d00c0701880607c0d138110180060601f0340f12c19607c0d00c1132c00607c0d03c480640060100b00c070840060100b0b011064006010ca00c1108400607cc300c07018006
  | 6, 0, 15 => 0x340b00ca10840560600400c110847d607c9b03c1106400607c0d02c0a0540060601f0340f0445960601f0340334406607c0d00c113400060200b00c1108400607c0f044060d000607c0402c7e1a40060100b220110840060340b00c1133c2f607c0f0e81916000607c0d03c1133800607c6600c19038246034070642e1b0006
  | 6, 1, 0 => 0x1003044d51f400607c0d01c061440060347000c190388f60345f00c110842f60100b00c110845a60601f0344d01c19607c0d134072fc00607c0b00c11064d4607c0d1381100800607c0d03c0634c00607c0d0a8140180063480d2e40706400607c9400c111a086607c0403c070180060346503c190380060100b00c11084056
  | 6, 1, 1 => 0x7c0d00c070b400607c7c03c070641c6010aa00c1108400607c0803c1101800603c07064581b000607c94368110648660340b00c6b0842f61080d00c1118400607c0d03c0736400607c0d03c073600060100b0b0110d40060600d03c110186c60340301cd71b00060100b00cb30840060100b00c4b0840060340b04419358006
  | 6, 1, 2 => 0x7c0d00c073840060100b00c1104c00607c0d0645e22400607c0301c0616000607c0d00ce001800607c4c078110641c60100b00c1137c00607c0d01c0214400607c0d00cde0240060601f034dd04419607c0d0c4110c000607c0d02c7e37000607c0d03c1934c00607c0403c07064006010db03c1106400607c0d15c091f4006
  | 6, 1, 3 => 0x7c0d03c1139c00607c0d03c8506400607c88044061600061080d03c1101800607c0d3286903800607c6603c111a00060345f00c112f82f607c0d03c192240062480b0b0a106400607c4c00c111a01c607c0d00c073980063947000c7506400607c0d03c073900063049400ce306400607c0d00c3908400607c0304406388246
  | 6, 1, 4 => 0x34aa1b81106480607c6600c110842460340b00c110f00060340f064011b00060100b03c110080060106500c110642460100b00ceb0848a60340b00c6b2f82f60104c00c1108400607c0301c021600060340301cea01800607c0d03ce93a00060100b00c7b0840060ec0b00c110840060100b00c2703800607c0d00c83018006
  | 6, 1, 5 => 0x347000c110848f607c0d3b40713c0060601f034030447660346503c1108400607c0d00c060040061080b00c111040060100b234110642f601003044271f40060349903c070640060107200ca10640060100b00c1105c0060100b00c113b000607c0403c4b06400607c03044193882461500d03c110180060346500c3a064246
  | 6, 1, 6 => 0x3d00b00c111040060100b044210b800607c0d2200701800607c041340706400607c0d3cc0304419607c6f03c0706400607c0d1ec061440060340b3c81106400607c03044193c41c60000400c070080050340b00c213c02f607c4c00c110741c607c9400c1903886607c0403c1116400607c3b03c1101800607c0b044ae3bcee6
  | 6, 1, 7 => 0x100b00c113e000607c0d03c11074006010033dc211f400601003044060bc24607c0d00c070185a607c0d03c6b0180060100b0d8110640060100b03c110d400607c0d00c070180560100f044061b000607c0d01c063d80063947026011064006010f51b81106400607c0d00c020040060103e00c110840060107000c07084006
  | 6, 1, 8 => 0x7c6603c1903800607c0d03c060380060340f0e8191b000607c0d03c110188661080b00c113f000607c4c00c190381c60100b00ca106405607c0d03c113ec00607c0d03c0615800607c0d00c072ac0060601f0340b15c09607cfa00c110641c60100f2e4070640060600d1940f04419607c031ec061600060340b044213e42f6
  | 6, 1, 9 => 0x7c03044ae184ee607c0d03cba064006010030441940800607c0b00cae158ee60100b00c6b0642f607c0d03c1120400607c0d0a8141e40064040b00c1110400607c0d01d0014400607c0d03cff064006060041c00301c19607c0d03c113f80060100b00c113f40060105f00c110642f60107000c4306400607c0d02c0a024006
  | 6, 1, 10 => 0x107003c1101800607c9400c1108486607c0d4180701800607c0d00c070c000607c4c00c230641c602c0f044210d00064140d02c030441961080b00c112b800607c0d4101106400607c0d00c0716400607c0d03c710640060107000c110643f607c110182e1600060106e03c0706400607c0d03c0203800607c0d03d03064006
  | 6, 1, 11 => 0x7c0d03c0742c00607c0d00c074280060340301c061b000607c0d02cb81a40060100301c210180060100b00c110643760600402c030442763040d03c070640060350900c0706400602c030442142000607c0d03c0741c0060100b03c0708400607c0d00c0720800607c4600c110641c60601f034ca04469607c0400c111d8006
  | 6, 1, 12 => 0x347000c1106510607cc303c0706400607c0d18c5702400607c0d0781107400607c0d03c2306400607c0d01c1943c0060107003c1106400607c0d418070640060107003c1100800607c0f044063880060340b00c114380060100303c1100800607c0d434111a400607c0d2207b0180064300400c0701800607c0d22011164006
  | 6, 1, 13 => 0x106503c1106400607c04148110640060111500c0706400607c0d03c0706480607c0b00c112b914607c0d03c1144c0060340301c021b00060100b1b8110651260100301c2100800607c0d01c060b800607c6600c3a064246010030440200024607c0d02c694440060100b00c1111000603488044061b000607c0d3281113c006
  | 6, 1, 14 => 0x601f0340f01c6860100b464110840060340f044b61b00060340b15c113a80064600b00d170840062c00d03c110180060107000c110648f607c0b1a8112c81c607c0f0441938800607c0402c570240060346503c3a06400607c6603c1108400607c0d03c07458ee6010030440700800607c0d03c0716c00607c4c00c110841c6
  | 6, 1, 15 => 0x4780400c0701800602c1200c1104000607c0f01c061600060100b00c0203800607c0d47411018006034030440625824607c0d02c1404c00607c03044194702463947000c070640060601f0340301cbf607c0d46c1101800607c0d03c0706510607c0d03c9c0380060100b00c1146800607c0d01c190b800607c0b1f869160006
  | 6, 2, 0 => 0x7c0d03ce0064006034030441925824607c04328111a40060100b0b0111a000607d2103c070640060100b00c470840060ec0b03c110840060601f1980f0441960601f0340f04406607c0d00c0735c00601003044021f400607c0d00c7b1640060352003c1106400607c0d03d1f06400607c0d03c07384006010f500c11084006
  | 6, 2, 1 => 0x2c03044194940060112400c1108424607c0d07823064006034650441914424607c0d02d231a40060100f0440600800607c0d12c190b800607c0d02c1405c0060100b00c11488006034031ec061b000607c0d3287e1a40060340b03c110f00060100f044060002f607c0f01c191600060346500c0701800607c0d00c16054006
  | 6, 2, 2 => 0x7c0d03c8306400601072044191440060601f034770440662c1281701106400607c0f044ae0180060601f0340f04402607c0d03c060040060100b0840e1440061080b03c111040060100b00d270640060345f0c4110642f60a40d00c070180060100b00c111240063049403c1106400630c0f044061b000607c0d18d26024006
  | 6, 2, 3 => 0x100303c070840060601f0100301c066194030441916024607c0d068070640060100f0441900800607c0d03c640380060100b00c3808400607c0400c430180060102a00c1108400607c0d044590b800607c0d00c631580060340f01c193a800607c0d0c4110180064a41f250030441960100b00ce30840060100b00c35038006
  | 6, 2, 4 => 0x7c0403c071a000607c0400c110183f607c0b00d2f06400607c0d00d2e01800607c0d03c19004006034110182e1b00060347000c750648f60100b00c114b400607c0f12c1916000601003044351f40060352c00c110642461880d03c110182f607c0d00c074ad2a607c0d00cba3ec00601011084511f400607c0d32811370006
  | 6, 2, 5 => 0x100b4d0110f400607c0d03c0706405607c4d01c191600060340b00c114cc00607c0d03c1106c00607c0d00c230740060100b1a81108400607c0f0445916000607c0400c072fc0063480d2e41101800603403044194c824607c0d03c114c40060100b4c0140840060100b00c1108400607c0d0a8141a000607c0d03cac018006
  | 6, 2, 6 => 0x100b0b01903800607c0403c110180062640b00cb30641c61c803044190d00060100b15c1108400607c7c03c110181c60100b00c1108512607c0d03cac06400602c030840e0d00060100b0441914405603c11018581b000607c0d03c070645a60346500c070642460102b00c110640064d80b00c110844560100b4d411084006
  | 6, 2, 7 => 0x7c0d03c071640060100b4f0110840060100b00c114ec00600c110847d0d00060600402c0304402607c0f0453a16000607c0d4e4061440060100b00c114e000607c0d03c7e01800607c0d00c094dc0060107200c0706400607c6603c3a06400607c0d03c3a0180060601f0340f0449c607c7f03c110a00060345f044191442f6
  | 6, 2, 8 => 0x347200ca10640560100b4f8110642f607c0d0447614400607c0d03c3a06400607c0d0800701800617c03044191602f607c0d03cf70180060340b1f8691b000607c0d03c1123000607c0403c1100800607c0d03c630240064f40b00c110840060100301c211f40060102c044191f40060340301c020002f603470260110648f6
  | 6, 2, 9 => 0x349903c110180060114100c0708400607c0d0a8142040060601f0340f01c2162644c00c110641c602c03044415000062c00b1705506400607c0d0881101800607ce500c070180060340f0440625800607c0f0441947000607c0d03c114fc006304943681106400607c0d03c114acee60340f01c061b00060107200c11064056
  | 6, 2, 10 => 0x600402c0304435607c030447616000602c030442151800607c0d02c0304545602c03044190d00560600402c110845160100b03c1111000607c0d03c5501800607c0d00c160240065100b00c1108400607c0d50c070654260347003c1106510607c6600c070180061941200c110642460100b0281106400607c0d03c11268006
  | 6, 2, 11 => 0x7c0d02c142040060100b524110840060345f00c070642f60601f0340f04464607c6f03c1101800603465044190b80060340b044ea3bcee60340f0441925800607c0b520110640060100b00c0706405651c0b00c110640064300403c070640060340f01c191b00060100f01c190840060100b00c1106c00607c6604419144246
  | 6, 2, 12 => 0x7c0d03c1953800607c0318c112b800607c0d00c075340060ec0b00c2103800607c0d03c750180060340f044ab1b00065300b00c1108400607c0d1a80701800607c0d03c1152c0060340f01d4a1b000603470044191448f607c0d00c070940064847003c110640060100b0b01108400607c0d00c070180060112403c11084006
  | 6, 2, 13 => 0x7c0d03c0754c00607c0d15c070180060115200c110640060340f12c191b00061940f0441916000607c0d00c070080060355101c191b00060100f2e4110180060107001c1914400607c0d5400701800607c0d2201101800607c0d00c113982460340b00c3c03800607c0d4d40701800607c0d53c0713c00607c0403c11270006
  | 6, 2, 14 => 0x600402c2c0441960340f044591b000607c0d03c0709c00607c0d00c070980064780403c0706400607c0d03c112d80060600b00c110843460100b00c43084006034030443c1f40061080b00c410380061c003044191608f607c0b15c091600060ec03044211f400607c0d044765500063049400c110648660352c03c11064006
  | 6, 2, 15 => 0x107003c111a000607c0403c070840060340b00c1155c00603403044ea184ee60106e03c110180060345f00c110c02f60344d01c191b00060100b044271440060104600c110840060340b00cea158ee607c0b00c1155800607c6600c0706424610803044411f40060600402c0301c2165540d1b8070180060340f044194c8006
  | 6, 3, 0 => 0x3403044195702f602c030443c10400607c0d0c44806400607c9200c070180063040d03c1101800607cca044691600060347000c070648f60100b56c030840060100b00c111280060346503c0706400607c0d03c6d01800607c0d044065680060340b564110855860100b00c110843f607c0d3781406400607c0d0a814084006
  | 6, 3, 1 => 0x7cc303c110180060107000c1900400607c030441958486607c0d03d6006400607c0d03c0757c00607c0d00c5001800607c0d03c3a19000602c030443c4200060100b00c110655e607c94044191448660601f034070185160100b00c2130000607c0403c111900061c00301c190d00060340403c1100800607c0d03c11574006
  | 6, 3, 2 => 0x7c0d01cbf14400607c0d0b0070180060340b00c113a91462880400c0701800607c0d0ac1406400607c0d4980701800607c0301c0627c00607c0d03c110188060601f0342a0501960601f0100f01c19607c0d5240701800658c0d1c00304419607c0d588070640060100b03c1108400607c0d01c680b8006034c400c110642f6
  | 6, 3, 3 => 0x7c0d03c1101910603403044761b000601003044212bc00607c66044190b800607c0d044060b800607c0d03c195980061941203c110640060100b00c0709c00607c0d03c115940060100b00c110848f607c0d02ca43840065900402c0304419602c03044270d000607c0d328071a400607c0d03d1f1a00060601f00c07018586
  | 6, 3, 4 => 0x5a80b5a4110840060600402c03044ec607c0d02d680640060600d02c030443c60340f044d71b000607c0d00c0740000607c0301cbf1600060100b0b0a106400607c1200c1106424607c0d02d060240060603b02c030442160100b00c9e0642f607d6700c1106424607c0d4980706400607c4c044191441c607c0f01c68160006
  | 6, 3, 5 => 0x19803044191b024607c0d02cac1a400607c0d02c095b40060601f034030180160604202c0304441607c9400c070648660100b00c440380062d00d00c0700800614c7000c0706400607c0d0456c1a400607c0d050791f400607c0d03d6b0640060350900c1106424607c0d044020b800607c0d03c110b40060107003c19038006
  | 6, 3, 6 => 0x7c0401c0614400607c0d03c6800400601003044441f40060100b2341108400607c0d02d7104419607c0d03c1139800607c0d02c115c00060100b134110840060347000c0706437602c030443c2b800607c0d02c030656f607c0f0440616000603403044192f48f60100b044215b80060344600c110642f607d2103c11018006
  | 6, 3, 7 => 0x100b5641106558607c040a81406400607ce503c070640060340403c0708400607c0d03c110cc00607c0d5dc111a400607c0f0440216000607c0d00c110c80060340f044ea0180060100b00c115d80060100b00c115d400607d74170070180060340b15c091b00060100301c192f40060117300c1106400607c0d5c807064006
  | 6, 3, 8 => 0x347000c1154c8f6034ca044691b000607c0d0449c0b80060100b00c1133c0060000403c1100800507c0d03d7a0640060601f0340f0180e602c03044215e400607c0d328501a40060100b3681108400607c6603c0706400607c0d03c070180060100b044213bc00607c6000c0701800607c4c00c070641c607c0d00c11065786
  | 6, 3, 9 => 0x100b044021440060105f00c1108400603403044192bc2f607c0d03c1101805602c1200c1108400607c0d02c035ec0060100b00c110f000607c0d03c070640060107003c1108400607c0d00c070188f61f00b00c110f01c62c00b170110645a60100b00c1124000607c0d03c070080060100b00c110b400607c0d01c19178006
  | 6, 3, 10 => 0x100b00c6b0840060107000c750640060601f0340318c09607c0d03cb301800607c0400c0600400607c0d03c3a1a000607c0d03c4b01800607c4c00cb30641c60601f0340301c59607c0d00c115f000607c0d03c110185a61946600c110642460346500c11018246010030581106400607c0301c060d00062640b1a8110641c6
  | 6, 3, 11 => 0x25003044191b08660600d00c070186c60100b0800706400607c0d03d820180060118100c070640060601f0340b05079607c0f0449c1600060100b00d8005400607c0d03c112ac0060100b00c115fc0060107200c110180060100b044a71440060340b00d7e06400607c0d02d063a00060100b044195f400607c0d03c07528006
  | 6, 3, 12 => 0x100b00c116240060100b00c11084866060041c00f04419607c0d044766200060100b00c21158006010db00c0706400607c0d5440706400607c0d01c065b800607c0800c070180060100b00c110cc00607c0d03c1161c0060100b00c1161800607d8503d840180060346500c1106424607c0d01c210b80060100b60c11085586
  | 6, 3, 13 => 0x7d6703c110640060340301cbf1b00060100b04435144006034654d41106424607c0d00c480c000607c0d234070180060600402c030444460118b03c110640060107200c1106400607c0d0d8070640060340f01c681b000607c030441962800607c0d03c070d40060100b00c21038006010030442118400607c0d13407018006
  | 6, 3, 14 => 0x100b00cc606400663c4000c1108400607c0d03ceb0188a607c0d03c110c000601003044211f400607c0d03c500180060109403c1108400607d8e03c0710400607c0d03c7b01800607c0d03c1116400607c0d00cd10180060118d03c1108400607c1203c1106400607c0d03c1163000607c0d044640b800607c0d02cb813c006
  | 6, 3, 15 => 0x13003044191b01c607c0403c0603800607d9103c110641c60350903c1106400607d28170110645a607c0d0501964000607c0d03c1120800607c0d50c1101942607c0f01c2116000602c03044020d000607c0d03c0727000607c9400c11064bb60107200c1109800607c9400c110643f61080d00c070180060340b1b8111e8806
  | 6, 4, 0 => 0x100b00c1101805607c0d01c063bc00607c5300c070180064300403c1101800607c0d03c114280060346500c110402461980f044191b00060340f044061b00060100b1b9930640060100f0442101800607c0d0780706400601070260110640060601f034070642e607d9203c1106400607c9203c070640060100b00c07008006
  | 6, 4, 1 => 0x200b00c1100800607c0d03c114e800607c0d00c380180060107200c110d400607c0f0446416000607c0d65c0713c00607c0d00c070183760100b00c213c000607c0d02c146580060100b1381108400607c0d03c5006400607c0d03d950640060345f00c110182f60100b00d2708400607c0d02c1106594607c0d36807018006
  | 6, 4, 2 => 0x2c11084510d00060601f03c0706458607c0d04406668006010030453b1f400607c0d03c4b2700062880403c0706400607c0400c630240060100b00c1106405607c0f01c1927c00607c0d03d990640060340f044021b00060100f044210080060000403c0708400507c0400c0716400607c3b00c070180060100b00d980648a6
  | 6, 4, 3 => 0x7c0d03c0724c0062487200ca106400607c0d03c071e40060100b00c070d40060100b66c110640060100b044213e40060100301c061b000607c0d00c380080060100b01c2114400607c0d00d3901800607c0402c141e400602c03044350d000603403044020bc2460345f00c110642f60340318c113a800607c0d03c21004006
  | 6, 4, 4 => 0x340b00ca10d40560340b00c110659f607c0d00c0701886607c0d00c3906400607c0d03c1167800607c0d00c073ec00607c6600c1101824607c0d03c1167400607c0d60c0701958607c0d540110180060347000c110643f607c0d03c071900060340b00c1103000607c0d00c070740063947003c1106400607c0d03d9c018006
  | 6, 4, 5 => 0x600402c030442160340b1b81108480607c0401c190b800607c0d00c072040060100b00d8002400663c0400c1100800601149044211f4006011a100c110080061946603c110640060346503c11018006010720b0110640063947000c110648f60601f0340f06401607c0d03c1135c00607c0d680110180060100b00c110d4056
  | 6, 4, 6 => 0x2c0301c210d000602c2c044190d000607c4c00c1157c1c607c0b170550645a607c0b0441969000607c0d03c0731c0060100b00c1168da260100b00c113540060a40d03c1101800601070088110640060340f0449c1b000607c6600c1106424607c0d03c07064bb607c0d220060380060346500c111902460347000c110188f6
  | 6, 4, 7 => 0x7c0d03c072c80060601f0100f0440660347000c110648f60347000c110088f603403044196a00060100b00c2100400607c0d02c6969c00607c664d41106424607da600c110640060100b0b00706400607c0d02c03045a560346503c1106400607c070185116000607c0d03c3a0840060107000c070180062480b00ca1064056
  | 6, 4, 8 => 0x340b0443c14400607c0d02c143840060107000c070640060107000c0700800607c0301c0638800607c03044196a81c607c0d0f8110f400607cc9320070640060ec0b044211440060100b6a4110640060112800c110840060a40b00c111040060100b0281108400607c2a0501916000607c6003c0706400607c0d03c114ad2a6
  | 6, 4, 9 => 0x7c0d328111a40060100318c110840060346503c1104000607c0d03c070648f607c0d018011440061080b044411440060601f0340f0e819607c0d03c116b000607c0d498110180060100f044070840060613d02c030442160100b00d930840060100b0b0110640560340b0b0a10640560340f01c211b00066ac0b00c11084006
  | 6, 4, 10 => 0x107203c1106400607c9400c110188660100b4f8110840060100b03c2103800621c0d1940304419607c0403c1900400607c9400ce30648660100b00c1109c0060100b6b41406400602c030443c1600060340301cb61b00060340f044641b000607c0d5c8071a00060346503c1106424607c0f01c190d00062c00d00c07018006
  | 6, 4, 11 => 0x7c0d02d2602400607c9403c11064bb607c0d03db20640060100f044211f400607c0d00c430180060340f044020002f60100b00c7e08400607c0d00c066c40066c01f130030441960100b00c3a0840060100b1b86d0640060100b00c116bc00607dae02c030441960600d03c070646c607c03018011600061800b234110642f6
  | 6, 4, 12 => 0x7c0d03ce301800607c0d00c110183f607ce503c110180060100301c060080060347000c110643760100b00cf70840060340b00c070f00060100301c060002f607c0b1a8b30641c607c0d00cb801800607c0d0180e0b80061080b00c116cc00607c9400c110648660ec0b00c070840060100b068110640060601f0340301c066
  | 6, 4, 13 => 0x345f00c480642f607c0b00c116d40060100b1b811064806010720d81106400607c0301cae0180060601f0340301c02607c6603c110180061080b00c071040060340b00c116d00061080d03c0706400607c4c00c110181c63049400c070640060601f0348804406607c0d03c071a000607c0d00cc501800630c0301c061b0006
  | 6, 4, 14 => 0x7c6600c11190246
  | 7, 0, 0 => 0x7c0d03db901c19001c1f6e00b00c1106400707c0d4900301c06001c1f0340b00c1142c00707c0d02d830640e561c1f0340b00c115d80071880d02c0f044190bdc1f0340b00c110188071886002c03044190bdc0400c110647d1b000707c0d02c071a051001c1f0340b6dc111a40070601f0100b00c07065c1f0340b00c115d40073040d02c0304419001c1f034036d811018007
  | 7, 0, 1 => 0x2c00d02c0304468001c0007c4c00c110641c607c0d02c0347c68001c041c0030441900024707c0d00c1106537001c1f0340b6f8110640071080d02c0304421001c1f03403064611580070340b044190b86c001c1f034031ac191f400707c0d00c060387d001c1f6f403044196f000707c041180304419001c1f6ec0b00c111040073300d02c0f04421001c1f6e80b00c11064007
  | 7, 0, 2 => 0x7c0d02c0304565001c1f0340301c060a000707c0d02c11065c1001c1f0340b5641106558707cc302c0304419001c1f0100b00c110643f707c0d7000f04419001c1f0340b044196fc00707c0d00c191840e001c0d1c00301c191b00070001f1980f0441900180007c0d03c1101800607c0d02c030640e219c1f03524044191442470340b00c21038000bdc1f034030447a1f4007
  | 7, 0, 3 => 0x7c0d02c0304419715c0d0100b00c110d400707c0d02cda04421001cd20340b2e41106400707c0402c0f04406001c1807c0d02c110656e707c0d02c11084ef001c0b1941200c1106400707c0d02c03045c4001c041c0030440706400707c0402d5b00c19001c1f3940b0441914400707c0d60c110647d561c1f0340b00c1170c00707dc202c0304468001c0d0100b04421144007
  | 7, 0, 4 => 0x7c0d00c070642e001c0d02c03045531b00070601f0340b13411065c1f0358d03c1903800707c0d02c4d044bf001c0d00cf70647d1b000707c0d0a81106451001c6207c0d03c0706400707c0d02c0304419201c1f02c0301c6816000707c0d03c6304419001c1f03403064561f400707c0d02c03725c8001c1f0340b00c1971c0070340b00c11085c6001c1f0340b38c19144007
  | 7, 0, 5 => 0x7c0402c03064c0001d550340b1b86d06400707c0d02c03045163b9c1807c0d02c8d04419763c0d1c00304419001c1f0340b234112f800772c041c00304419001c1f0340b00c1116c00707c0d00c190387d001d550100b00c1108400707c0d2500f0640e001c1f02c660441914400707c0d02c1101851001dca0340b00c1106400707c0d00c110647d219c0d00c110847d0002f7
  | 7, 0, 6 => 0x2c0f044191606c001c1f0ec0b00c1108400707c0d02dcf04419001c0d02c03738091b00077340d02c0304421001c1f1f00b00c112c81c707c0d02c0f044d9001c1f0340f0440600158707c0d02c0f044d8001c1f0340b00c1173000707d2400c1106458091c1f0340b00c1133c0070001f0340f0440200181f0340f01c191440070340b00c1135c6c001c1f30c0b00c11528007
  | 7, 0, 7 => 0x7c0d1c00f04421001c0d02c03044271b00070100b00c1108458001c1f0340f0640603800707c0d00c1136006001c1f02c030441974800707c0b0640e14458001c1f0340b00c1124000707c0d02c030442d001c1f1f00b03c110641c70100b1c0030640e001c1f035d103c110180070340b00c117406c001c1f03549044681f400707c0402c03044b2001c1f6140d00c07018007
  | 7, 0, 8 => 0x7c0d02c0f0e819001c1f0340b00c1106510707c0b00c11065d6001c1f02c0338c1916000707c0402c03045d5001c181080d02c0304419707c0d02c0375019001c1f0340b00c110f00071bc0b00c6e04419001c1f0340301c0616400707c0402c0f04419001d0c0100b00c1109c00707c0d00c11018d9001c1f0340301c060001c707c0d03c1174c19001c1807c0d02c03044687
  | 7, 0, 9 => 0x601f0340303c11019dda3049400c110640073480d02c6e04419001c1f02c030440616000707c0d00c1604419001c1f035d900c1106424707c0d02c1106451001dd802c03044191600070100b00c111a0000bdc1f0340b4e41914400707c0d02c1100851001c1f0a8030441916000707c0d02c0f1f819001c1f0345f00c1108400707c0d02c03045d7001c0007c0400c07018006
  | 7, 0, 10 => 0x7c0d02c031ac21001c1f0340b00c113980070601f0340b36811065c1f0340b03c1139000707c0d1c0031d419001c1807c0d02c11064ef707c11064511f458001c1f1080b00c1110400707c0303c0706458001cc302c03044681b00070107000c110647d001c1f0340b00c1138400707c0d03c11065bc001ddb07c0d02d830441970100b00c110846c001c1f6ec0b00c113f0007
  | 7, 0, 11 => 0x7c0d02c0f3dc19001c1f0358100c070640075540d02c6e04419201c1f0340301c1916400707c0d02c0360015001c1807c0d00c1101824707c0402c030441923dc1f0340b00c115fc0073480d1c00f04419001c1f02c03044ae1a000707c0d02c031a001001c1f0347200c110180070340b00c113a8003b9c1f0340b044a71440070100b00c1128421001c1f0340b044195f4007
  | 7, 0, 12 => 0x7c0b00c1106458001c0d02c030448b0840070100b00c110649f001c1f02c03044021600070340b00c1108434001c0402c03044190bd5870340b00c113a806001c1f0340b60c1108558707d2102c0304419001c1f0352400c0706424707c0d00c6306409001c0402c03044140840071880d02c8d044190bdc1f0340b0800706400707d7402c5c15419001c1f0340b0454a144007
  | 7, 0, 13 => 0x7ce502c0301c19001c0d0100b00c0708400707c0d77c0304406001c1f0340b00c2115800707c0d36c0301c19001c0d0100b0b0110640070100b00c11065de001c1807c3b02c030441970601f0340304407019c1f0340b00c110cc0070340b03c070646c001c1f02d300501916000707c0d02c03045dd001c1f0340b7701106400707c0d02c0304586001c1f0352800c111a0007
  | 7, 0, 14 => 0x7c0d52411065e1001c0402dad00c1106400707c0d02c030840e001c1f03403044211840070349902c03044b2001c0d00c07064061b000707c0b1a81106458001c1f0340b00c1162400707c0d02c0304421219c1f0340b0881106400707c0d00c11065e0001c0d02c030455f1b00071880d02c03044680bdc1807c0d1c00f04419707c0d02c1406479001c1f02c11064ae3bc007
  | 7, 0, 15 => 0x7c0b1980301c19001c1f0340b00c0701800707d6a02d6904419001cb00340b00c190380072a40402c0304419001c1f034ca00c110180070349902c0f04419001c1807c0d17c0304419707c0d03c11018004a9c1807c0d02c0304444707c0d62c0f04419001c1f035e303c1106400707c0d0a80301c19001de202c03044191b000707c0d1c80304419001c1f0345f00c112f8007
  | 7, 1, 0 => 0x1f0340f0449c00181f03407064511f40070100b00d5904419001c0d02c111a0511b000707c0b00de8065e7001c180100b00c110646c707c0b00c1152858001c1f0340b3b41113c00707c0d03c1101c68001c1f0340b0443514400707c0d02c0f15419001de60100b00c1106400707c0d00c11065aa001c1f0340b0441979400707c0b4d41106458001c1f0340b00c11790007
  | 7, 1, 1 => 0x7c0402c110656e001c1f4d80b00c110641c707c0d7ac0304419001dea0340b00c110640070100b00c1106444001c1f03403044211f400707c0b15c1106458001c1807c0d7a40304419707c0d2500f04421001c0402c03045170840070601f0340b00c6b065c1807c0d02c030180e707c0d02c031acbe001c1f0340303c1900400707c0d6340f04421001c0d02c03044193a8007
  | 7, 1, 2 => 0x7c00d02c0304421001c1f7bc0d03c0706400707c0d02c8804406001c1f0100b1341106400707d8e02c1110451001c1f0340b7b81106400707c6f02c0f04419001c1f035ed00c110640072c00d00c110647d001c1f768940441914400707c0d00c6304468001c1f0347200c110980070000402c030440200181807c0d02c030447a707c0d02c0331819001dec0340b00c11084007
  | 7, 1, 3 => 0x7c0d1c09804419001c0402c7000c1108400707c0d02c1127051001c1f0100b2341106400707c0d02c03044197d9c1f0340b00c0700800707c0d3280304419001cc10340b00c1124c0077d40d02c0304419001c1f768030441958400772c0d1c0031d419001c1f0340f3201101800707c0d7d00f04419001c1f0340f7380706400707c0d02df3065f2001df10100b00c11064007
  | 7, 1, 4 => 0x7c0d524190387d001ccc0ec0b00c1108400702c03044681606c001d5502c6e044191600070601f0340b00c19159c1f0340b0441955000707c0b00c110d458001c1f03403045f81f400707c0d02c0304406015c1807c0d00c110187d707c0d02c0f1a00e001d0c07c0d03c1101800707c0d02c11018f6001c1f0340f0442101800707c0d00c11065f7001c1f02c1108451160007
  | 7, 1, 5 => 0x7e81f0340b00c11065c1f0340b03c750640070601f0340b00c19039c1807c0d00c1106461707c0d02c0304406169c1f0340b00cbf03800707c0d5040706451001c1f0340b00d2708400707c7c02c0304468071c1f0340b00cbe03800707c0301c191f458001c1f7e40b00c1106400707c0d02c6a01c19001ca91880d02c030441970600d02c03044210bdc1f2480b04419144007
  | 7, 1, 6 => 0x100b00c19038000bdc1f0340b00c7e1a000707c0d02d3501c19001c1f0340b00cb301800707c0d1c80304435001c1f0340b00c3a1a000707c0d4a003044fb001c420100b00c1106400707c0d02c0312c06001c620345f00c110642f707c0d02c03084f0001c0402c0304419001a2707c0d02c6a04419071c1f0340b138110840075541f0340301c06001c1f0100b00c111a0007
  | 7, 1, 7 => 0x7fc0d02c0304419001dfe0340b00c110642f70001f0340f01c2100187c0100b00c1108400707c0400c0f04406001c1f0342a00c190008a70100b03cb904419001c1f0340b00dfd06400707c0d02c0366019229c1f0340f044681f400707c0d02c0301d4a001c1f02c03044197f000707c0d02d5001c19001c1f0340b2201106400707dfb02c0304419001c1f0340403c07064007
  | 7, 1, 8 => 0x1880d02c031ac190bdc1807c0d2500f04419707c0d00c0701858001c1f0340b80c1106558707c0d00c112f87d001c1f0340b044193d800707c0d8080304419001c1f0340b15c0706400730c0b00c190386c001c1f02c030449c16000707c0d2a80304406001c1f0360103c1106400707c0d02c03044ab001c1f0360003c110640070601f0358d03c11065c1f0340f04421008007
  | 7, 1, 9 => 0x7c03044192b861001c1f02c03044195e40070000402c110845100181f034030453b1f400707d6a02c5c04419001c1f0100b368110640072881f0340f01c19001c1f02c03064ae15800707c0402c11064ef001c1f0340b15c1145800707c0d02c0304605001c1f0340b00c1106405707c0d490110642e001c1807c0d00c110647d707c0d02c0304604001c1f03403044bf1f4007
  | 7, 1, 10 => 0x601f0340b00e08065c1f02e070441981800707c0d02c033dc68001ca20100b044191440072880d02ca106451001c1f0352800cba06400707c0400c1101800091c000100b00c110d400607c0d02c0304587001c0400c110647d0002f707d4100c0706458001c1f0340b00c750648f707c0b044191449f001c1f6140b00d8401800707c0d02c0304419169c1f02c03064ae038007
  | 7, 1, 11 => 0x7c0d4a0030640e001c1f0340b00c070d400707c0d00c110660b001cc300c110647d1b00070100b60c0304421001c1f0340b045001440070360a03c110646c001c1807c0d03c1106406707c0d02d9b04419001c0402e0900c110640070601f02c1106451161c180100b1c00304419707c0d02c11084f9001c1f0340301c061b000707d8e02c03045b3001c1f0340b01c21144007
  | 7, 1, 12 => 0x7c0d2a80304419001c0402c030640e83800707c0d02c6a2cc19001c1f02c03044b20001c707c0d02c111a60d001c1f0353003c1101800707c0400c1101c06001c0d1c00301c190002f70343b02c0304421001c0462c0b00c110640070100b00e0c04419001c0402c03044190f40070340b00c071a06c001c0007c0d03c111900065540d02c6e01c19001c1f2487200c11064007
  | 7, 1, 13 => 0x7c0d02c030458c001ccc0340b00c2103800707c0d02e1304419001c1f0340b044931440078481807c0d00c11019dcb034702601106400707c0d8440f04419001c1f02d6700c110640078401f0340b83c11065c1f0340b0447914400707c041c00f04419001c1f0340303c3a06400707c03044192b87d001c620340b00c190382f72c00d02c0304421001c1f03403064011f4007
  | 7, 1, 14 => 0x7c0417c0304419001c1f6380b00c0710400707c0402c0304444001c1f0340b00c7b01800707c0d02c0304459001c0d2640b00c111a000707dda2500301c19001c1f6380d03c0706400707c0d02c0304615001c046340b00c1108400707c0b00c1106614001c1f035a100c110180070352400c110646c091c1f02d49044191600070100b1b80f04419001c1f02c1200c11064007
  | 7, 1, 15 => 0x100b4d00304421001c0d02c19038511b00070100b00c11084003b9c1f0340b03c6d06400707c0d02c110655a001ca202c032841916000707c0d02c0315468001c1f0340b0446414400707c0d02c033ac06229c1f0340b4181101800707d2403c1106458001c1f0340b00c110c000707c0d02c0385819001c1f0344c00c1101800707d8f0340304406001c0402c9400c11084007
  | 7, 2, 0 => 0x7c0d02c030461b001c1f0340b00c198680070340b00ce30646c001c1f0340b03c1141c0071880d00c110647d0bdc420340b00c1110400707c0d02c0304482001c1f0340b00c6915800707c0d8640f04419001c1f0340b8601106400707c0b00c0708458001ce502c03044191b000707c0d02c0301c9c001c1f02c2c044191600070601f0340b00c1185dc000601f0340f01c196
  | 7, 2, 1 => 0x7c0d00c630640e001ca20107200c110640072880d1c80328419001c0402c030442101800707d9202c0304419001c1f2480b00c070640073040d02c0f04419001c0d0a803044191b00073300d00c110847d001c1f0340b00c110d40578700402c0304419001c1f0100b00c6b06400707c0d00c1118469001c1f0100b00c0603800707c0b6440304419071c0d02d0900c11064007
  | 7, 2, 2 => 0x7c0d888110647d001c1f02c030449316000707c0b00c111e458001c1f035d903c110640070100b00d6904421001c1f1bc0b00c111a000707e2102c0304620001c1f034720b0110640074300402c0304406001c1f0340b03c1142c00707c0d02c110661f001c1f0340b00c114280078781f0340b00c11875c0b19803044191b00070340b00c110186c001c1f0100b00c111e8007
  | 7, 2, 3 => 0x7c0d1300304419001c1f0100b60c110655870601f0362503c11065c1f0340b00d8002400707c0d524110847d001c1f034030452b01824703411064511f46c001c0d00c0f01c191b000707c0d00c070184f001c1807c0d02c070645174a41f0340b00c11065c1f1fc0d00c0701800707d7402c5c0445b001c1f035a100c1100800707c0d8900304419001c1f0340f0441988c007
  | 7, 2, 4 => 0xb00c110843400180b00c19038581b000707cc302c0f04419001c1f01003044061f400707c0d03c0745819001c1f0340b8a41106400707c0b00c1119058001c1f0340b0441943c00707c0d02c033640e001c1f0340b00c098a000707c0d02c033600e001c1f0340b00c1189c0070100b00c1122c19001c1f0340b00c11898ee707c0d02d0604419001c1807c0d02c03044217
  | 7, 2, 5 => 0x7c0400c1106461001c1f0340b00c1135400707c9400c110641c091c1807c0d03c110180075540d2a86e04419001c1f034038ac1101800707c0402c0304419219c1f0344c1a81106400707c0d8a80f04419001c0402c03044210002f707c7c02c030640e071c1f035d100c0603800707c0d02c980441923dc1f0340b00c114e8007060b00340b00c11065c1f0100b00c19158007
  | 7, 2, 6 => 0x340b00c110646c001c0402c03044190840078b4180340b00c11085c0d02c03044021b000707c0d00cf701c19001c1f0340b00c110662c70100b00c1108402001c000100b00c070840063481f0340f04406001c1f0340b524070640070000402c2c0441900181f0340b00c1168da272880b00c1106434001c1f0340b044060b800707c0402c030640e001c1f0340b00c751a0007
  | 7, 2, 7 => 0x7c0d02c0312c9c001c1f0340f0640e1f400707c0d00c113607d001c1f0340f044061a40072880402c0301c19001c1f0340f01c190b800730c0b00c110846c001c044540b00c1106400707c0d4900f01c19001c1f0347000c070180074300402c0304419001c1f2480b00c1106405707c0b00c070649f001c0d02d30050191b000707c0d00c110662e091c1f0340b03c11064807
  | 7, 2, 8 => 0x340b00c11084008c5c03044191f4581b000707e3002c0304441001c0d02c6a044191b000707c0d02c0308401001c1f03403044194ac2470601f02c0301c19161c1f0340b03c11458ee707ce502c0304553001c1f0340b044195b400707c0d00c070644f001c1f0340301c198bc00707c0d00c113647d001c1f0340b03c1116c0070340b00c1168c210bdc1f0340b0b007064007
  | 7, 2, 9 => 0x340b4d4110646c001c1f0340b064c01440077b00402c0304419001c1f63c4000c1106400707c0d00cf70187d001c1f034032201101800707c0400c110647d001dcb034700441914400707c042500f04419001c1f0340b8cc1106400707c0d02c0304632001c1f034033a40701800707c7c00c110647d071c1f0340b65c111a400707c046340f04419001c1f02c03044212b8007
  | 7, 2, 10 => 0x7c0d1c00301c02001c1807c0d524110647d707c0d02c0f04419441c1f0340b044b214400707c0d02da904419001c1f0352800c1108400707c0d02c110642e001c0d02c03044198d400707c0d02c0a04421001c1f0340b00c0724c00707c0d00c7e0647d001c1807c0d02c0f0446870340b00c115286c001c1f0340b00c071e400707c0d00c3a0647d001c1f02c03044418d0007
  | 7, 2, 11 => 0x7c0d02c0301c64001c1f0340b00c118e400707c0403c1106406001c1f1800b0441914400707c0d02c0304638001c620340b00c110842f73940b1c00304419001c1f0343e00c110640070601f0340b00c112fdcb00352800c110640070340b15c110646c001c1f0347000c0706400707c0d02c0304637001c1807c0d02c03044be707c0d02c0304636001c1f1f00d00c07018007
  | 7, 2, 12 => 0x7c0d02c0304516281c1f034033a40706400707c0d8f01101851001c0d4906500c110642470600402c03044190bdc1f0340b03c113840070001f034070185100181f0340b0b0110640570100b00c5c04421001ca20100b00c110640572880d02c0328419015c1f0340b045d514400707c0b03c1101858001c1f8ec0b170110640070340b00c1111107001c1f0340b00c118e8007
  | 7, 2, 13 => 0x60c302c03044191b1c1f0340b00c116780070349902c030640e001c1f02c03064c01600070601f0340b8f803065c1f1bc0b00c111e800707c0d02c0304553001c0402c031b8111a000707c0d8f4110647d001c0d02c11084511b000707d850340f01c19001c1f034033dc191f400772c7000c1106458001c1f0340f0440708400707c0d50c0f01c19001c1f0340b00c11674007
  | 7, 2, 14 => 0x1f0100f01c1900181f02c03044b21600070601f0340b00c19005c1f0340b00c1191000707c0d02c031b468001c1f0340b00c1135c0070340301c191f46c001c0d02c030441990c00707c0d2940301c19001c1f0340b00e4206400707c0d03c0706400071c1f0358300c070180070364102c0304419001c0d02c03044351b00079000402c0304419001c1f0340301c198fc007
  | 7, 2, 15 => 0x7c0b00c1175458001c1f0340b00c1174000707c0d00c1106649001c1f02c0f0441916000707c0d02c0392009001c1f0340b00c1191c00702c651980304419001c0d02c6500c1101800707c0d02c9804468001c1f0340b044191448f707c0d02c1406646001c1f4840b03c110640070001f0342a0501900181f0340318c1108400707c0d9140304419001c1807c0b00c11064ae7
  | 7, 3, 0 => 0x601f0352800c11065c1f0349400c0701800707e3002c03044fc001e4b0340b00c1106400707c0b0441914434001c0d26403044191f40070001f00c070185800181f0358d00c070180079280d02c0304419001d8e02c03044411b000707c0d02c0304427001dda25003044191b000707c0d02dad05019001cc10340b00c111a00074780402c0304419001c1f0340304419254007
  | 7, 3, 1 => 0x7d7402c5c01c19001c290340b00c1101800707c7c02c0304421071c1f0340b00c790008a707c0d3280f04406001c1f0100b01c191440071880d02c03044be0bdc1f0342a03c0706400702c03044211606c001d180100b00c1108400707c0d1c80f04419001c1f0340301c06000ee70340b00c112706c001c1f03403154191f400707c0d02c0f0840e001c1f1bc0b00c19038007
  | 7, 3, 2 => 0x3040d02cda04419001c0d5040301c191b000707cc302c0304468001c1f0340b00c1194000707c0d02c03045af001c9202c03044191b000707c0d02e4f04419001c1f0340b170110645a707c0d00c110664e001c1f0100b00c1108400707e4d02c0304419001c0d02c0304419930007060cc0340b00c11085c1f0340b00c0731c0077680402c0304421001c1f0340b03c07018007
  | 7, 3, 3 => 0x7e5602c0304419001e5502c030442116000707c6f00c110647d001c1f0340b00c1195253772c0d1c00301c19001c1f0340b73857024007034041c00f04419001c1f02c03044191608f70340b1940304419001c1f9480b00c1110400707c0d02c031f821001cb00100b00c110640070340b03c11064ea001c1f0340b00c3a08400707c0402c0304651001c1f0340b1b86d064007
  | 7, 3, 4 => 0x100b00c0f04421001c1807c0402c0304406707c0d02c1a04419001c000340b00c110f00060340b00c1108400115c1f0340b00c111a08070340402c0304444001c1f0340b00c1195c00707c0d77c0f04419001e300100b00c110640070600d02c11064511b1c0402cad00c1106400707c0d03c1110406001c1f0340f044211f40070601f0340f04407065c000ec0b00c11084006
  | 7, 3, 5 => 0x340b524110646c001c0d02c654d41106400707c0d00c07018000bdc1f0345f0c41106400707c0d02c0f01c19001cc302c03044197180070a40d02c0304419001c1f1800b00c0706400707c0d02e5904419001c1f034ca03c110640070601f0340318c11065c1f0340b00c1196000707c0d02c030452b4a9c0402c033ac1108400707c0d00c680387d001c1f0340b00c072c8007
  | 7, 3, 6 => 0x601f0340b00c11361c1f5d00b170110645a70100b00c1108400091c1f0340b00e5a06400707c0d00c0706406001c1f0340b045d55500070001f034030180100180d4900f044191b00070004202c030444100181f03549044d81f400702c030441927c6c001c1f0340b00c1157c00707c0d00c0701802001c1f034a800c1106400707c0d00c750647d001c1f0340b00cf7084007
  | 7, 3, 7 => 0x7c0402c03044be001c1f0340b00c1197cee707c04524110647d001c1807c0d7440304406707c0d02c0304419979c1f0340b045163bcee707e5d02c0304419001c1802c03044191606c707e5c02c0304419001c0d02c0301c211b000707c0d00c1196c06001c1f7880b00c1106400707c0402c0f04468001c0d02c2c044191b00070601f0340b00c11365c1807c0d02c0f0640e7
  | 7, 3, 8 => 0x7c0d00c110182e001c1f0340b00c116b000707c0b044195b858001c6207c0d03c110180079540b00c110649f001c0402c030440708400707c0d02e6104419001c1f0340b044681440070601f0100b00c11065c1f0340f0458401800707c0d02c6e04419201c1f0340b00e6006400707c0d02c031b47a001c1f0100b00c112fc00707c0b00c112b869001c1f034720d811064007
  | 7, 3, 9 => 0x7c0d02c0315421001c1f0340b03c110640570601f0340f044191f5c1f0340398c191f400707c0b1341106458001c0d02c6500c110400079880402c0304419001c0d02c03044931b000707c0d2201106406001c1807c0d02c031f81970340b00c111e46c001c0d2640b00c1108400707c0d02c0301c1923dc1807c0d02c030e819707c0d03c116e419001c420340b04419144007
  | 7, 3, 10 => 0x340b00c111906c001c1f0340b03c110645a70340b1940304419091c1f02c036101999800707c0d03c114ac06001c1f02c8d0441916000707c0d8f00301c19001c1f02c0301c190d000707c0d02c030445d001e2d0600402c030441979940d02c0304419001dcb0100b00c110840070100b00c6e0640e001c1f0340301c1900800707c0d03c1101851001c1f02e6400c11064007
  | 7, 3, 11 => 0x7c0d02c0341c0e001c1f034110185100024707c6f02c0304421001c1f0340b2601903800707c0d524f70647d001c0402c030441900231707c0d02c0f2cc19001c1f0100b00c1900400707c0d00c5c01c06001c1f0340b03c4b06400707e6902c0304419001c1f0366800c110640075541f0340f01c19001c1f0340b00cb32c800707e6702c0304441001cb00340b00c55064007
  | 7, 3, 12 => 0x7c0d03c0706458001c1f0340f044198b800707c0d2a80f04419001c4202c0304419160007010031b8110647d001c0d02c030442141c00707c0d9b00304406001cc10340b00c190380079ac0402c0304419001d6307c0d02c030441973040d02c0304419219c0402c7200c1106400707c9403c1106400071c1f0366a00c1106400707c0b00c111a058001c1807c0d02c033dc197
  | 7, 3, 13 => 0x340b00c11008000bdc1f0340f0440602400707d8502c0f61019001c1f0340b03c1116400707c0d03c110652b001c1f035e303c111a000707c0d1c80304468001c1f034031b4191f400707c0303c1101858001c1f0ec0b0441914400707c0d0440701851001c1f0340b00c111e880707c044a00304419001c180340b00c070646c707c0d1c0110642e001c1f0340b03d82064007
  | 7, 3, 14 => 0x3040d00c110647d001c1f034f500c110640070600d2640b00c11065c1f30c0b00c1903800707c0d03c070646c001c1f6ac0b00c110640073300402c0304421001c1f02cda0441916000707c0d00c1141c7d001c0007c0d03c0603800607c0d02c031d421001c1f02c11064ef16000707c0d02c070656e001c1f03498044191f40070100b00c110847d001c620100b00c110642f7
  | 7, 3, 15 => 0x7c0d4900304406091c1f00c11018580002470601f0340b00c55065c0402c03044210008a772c0d00c11064bd001c1f0340b00c199c00070601f4f40b00c11065c0d02c03044ea1a000707c0d00c110666f001c1f0340b1340706400707c0402c030466e001c1f0345f0441914400707c0d02c0304478001c1f0100b00d9306400707c0d9b40304419001c1f0340b04444144007
  | 7, 4, 0 => 0x7c0d02c6b06451001c1f0340b0180e14400707c0d02c03458563b9c1f034037381118400707dda0340301c06001c1f0340b0467314400707c0d02c030640e201c0d02c0f044061b00075d00b170110646c001cc10340b00c1148800707c0d02c039c819001c1f0340b00c119c40070100b044191446c001c1f0340b2340706400707c0403c1101c19001c1f4906600c11064247
  | 7, 4, 1 => 0x7c0400c6304419001c1f0340b00ce301800707c0d3280304468001c1f0340b03c7b06400707c0d02c111e851001c1f30c03044191f400707c0d02c034580e3b9c1f0340304516184ee707c0b00c1106676001c1f00c1101c0616000707c0d8280f04419001c1f0344c00c112c800707c0d02c0316c0e001c1f3940b00c1101800707c0d02c0304675001c1f9d00b00c11064007
  | 7, 4, 2 => 0x1f0340301c5900180d02c03064c01b00070114102c0304421001c1f0340b00c112100074d80402c0304421001c1f0342a00c1101800707c0d02c0f3ac19229c1f0340b00c7e1a400707c0d03c1129006001c1f1c00f044191600070601f0340b03c11085c1f0344c03c11064007035241940f04419001c1f0340b00c071a00070601f1bc0b00c11065c0d02c11064ea3bc007
  | 7, 4, 3 => 0x7c0402c0f0640e001c1f0100b00c113600070340b00c112c86c001c1807c0d02c031a00e70001f0340318c0900181f0340b0801106400707c0d00c110647d201c1f17c03044191600079000d02c0304507001c1f02c03044441600070340b00c1106677001c1f0340b50c110654271080d02c0304516001c1f034031ec1901800707c0b1980304406001c420340b00c07064007
  | 7, 4, 4 => 0x4300402c0f04419001c0d02c11084510002f707c0d9e40f04419001c1f03403045161f4ee70340b03c110646c001c0402c0f044190840071800b00c110646c001c1f0340b9e0111a400707c0d02c1915851001c1f034030445b1f400707c0d00ceb01c06001c1f0100b4f81106400707c0402c03044d9001c1f03411018511f400707c0d00c0f01c06001c1f0352400c11064247
  | 7, 4, 5 => 0x7ce502c0304419001c1f02c030180e16000707c0d03c113607d001c0d0100b00c1108400707c0d02c1903851001c0007c0d02c141e400607c0d02cda01c19001c1f03411064611440070601f0340b00c75065c1f0340b220111a00070340b00c117546c001c1f0340b00c199e88a707c0d02c1106451219c1f011d100c1101800707c0d02c07064ef001c1f14c0b00c07064007
  | 7, 4, 6 => 0x7c0d02c039f819001c1f0100b00c7e06400707c0d00c0701800091c1f0358d044190b800707c0d03dce04406001c1f0100b00c3a06400707c0b00c111e858001c1f0340b00c119f40070340b17c03044190bdc0402c031b8110840079f00d02c03044190bdc1f034039ec1106400707c0d03c070644f001c000340301c061b000607c0d4a00315419001c1f02c031ac19160007
  | 7, 4, 7 => 0x7c0d02d3005006001c1f0340b00c6d08400707c0d00c110181c091c1f02c6600c1106400707c0d02c0304406001c1f0367f00c1101800707c0403c110647d001c1f035244d41106424707c0d250110642e001c1f0340b00c111a005707c0d02c0301c190ddc1807c0d00c111a07d70340b1940304464001c1f035300a81406400707c0d0a80304419001c1f03403044901f4007
  | 7, 4, 8 => 0x3040d02c0304421001c000100b00c1111000607c03044061f458001c1f0340b1a81101800707c0d02c0304419a05c1f0ec0b00c0706400707c0d02c033dcd8001c1f03411064511f400707c0d00c0f01c19001c1f0340b00c11a0000707c0d02c9804421001c0d02c0f0454a1b000707c0d02c0304468169c1f0340b00c1109400707c0b60c1106458561c000107003c11064006
  | 7, 4, 9 => 0x100b1b81106400561c1f0340b00c1106682707c0b00c1903858001c1f00c110646116000707cc902c5c04419001c1f0340b00c1153400707c0b00c1106458219c1f03411064060b800702c0304421160000bdc1f0340b00cb31a000772c0d1c00304553001c1f0347003c0706400707c0b00c1915858001c1f0340f0441958400707c0d02c0312c68001c0d02c03044191b08f7
  | 7, 4, 10 => 0x100b1000304421001c1f0340b00c11a0c0070100b1c01106451001dcb07c0d00c0701800707c0d17c0301c19001c0b00c11064341b000707c0d0100f04406001c1f0340b00c0711000707c0b1993504419001c1f0340b4d41101800707c0d02d4f0444f001d6a0340b1b81106400707c0d02c110659a001c1f0100b00cf706400707c0b00c7106458001c1f0340b00c11459147
  | 7, 4, 11 => 0x7c0d1c8030640e001c1f30c0b00c1108400707c0d02c0f04553001c0d02c030468508400707c0d02c5704406001c1f6380d00c1118400707c0d03cf70647d001c0402c03600110640070100b00c070646c001c0da100b00c1106400707c0d02c0304402001c1f0340b00c111d80070340b544110646c001c1f0340318c111040075d00402c0304421001c1f034aa00c111a0007
  | 7, 4, 12 => 0x7c0d02c0301c7a001c7c2640b00c110641c707c0d02c03044a6001c180100b00c6e04419707c03044191f458001c0d02c03064ea15800707c0d02c6a04419001c1f034a503c0706400707c9403c1106458001c1f0340b03d9c06400707d8502c0361068001c1f6340f0441916000707c0d02c030441928dca207c0d03c1101800707c0d78c03044d9001c1f0340ba1811064007
  | 7, 4, 13 => 0x7c0d02d5004419001c1f02c030468916000707c0402c0315419001c1f0340ba201106400707c0d02d3504419001c1f034030840e1f40070601f0340b00c6d065c1f0340b03dce0240070340b00c193a80e001c0d00c11064ea1840072640402c0304419001c1f0340b00c1129c00707c0d02c0304421201c0007c0d01c190b800607e8702c0304419071c1f1f00d03c07064007
  | 7, 4, 14 => 0x2c00d02c030445b001c1f0368d00c110640070601f0340b00c1141dc1f03c11064061600070340b044195b86c001c1f0340b04419a3000707c0d02c030468b001c1807c0d02c9804419707c0d00c0f12c19001d550340b1b81101800707c0d1301e04419001c1f0340b60c0706558707c0d02c030454a001c1fa280b00c1106400707c0d02c0f04427001c1f0340b00c11098007
  | 7, 4, 15 => 0x7c0d03c11018e8001c1f0340b00c7b1a000707c0d328030640e001c0d02c03214191b00070340b134110646c001c0d02c0301c210002f707dda2500338c19001c1f0340b15c110640073301f0340301c06001c1f0340b00c1154c8f7060c10340b00c11065c1f02c6600c1106424707c0d02e8e04419001c1f0340b00c1106512707c0d00c070187d001c1f034aa1b811064007
  | 7, 5, 0 => 0x7e9202c0304419001c0d02c8d044191b000707dda2500304406001c1f6380d03c1101800707c0d02da004419001c1f0340b00e9106400707c0402c0f04421001c1f0340b00ceb1a08a707c0d1300304468001c1f02c030442174800703403044193a87d001c1f0340301c1918400707c0d00c11a407d001c1f0358303c0706400707e0100c110668f001c1f0340b00c07064867
  | 7, 5, 1 => 0x7c0402c031a00e001c0d02c03046991b000707c0da600304419001c0d02c0304419a5c2f707c0d02c0304696001c1f034030581108400707c0d02c1108451001c000601f0340f04406607c0d00c0f04459001c0d02c6503c1106400707c0d03c110180e001c1f3249400c1106400707c0d02e9504419001c1f0340ba5011065587a4c0d02c6e04419001c1f0340b2b414064007
  | 7, 5, 2 => 0x7c0d00c070647d001c1f0349403c070640074300402c0304468001c1f0369b00c110180070340b00c111a06c001c0d02c7000c110648f72c00d02c1106451001c0402c03044211a000707c0d02d3c04419001d550340b1b8110640070001f03c070645800181f0358d03c0706400707c0d02c0304435001c0402c0304419a680070601f30c0b00c11065c1f0340b00c11040007
  | 7, 5, 3 => 0x7c0d00c1116400091c1f0369f03c1106400707c0d02c7e06469001c1f0340f01c19000ee707c0b00c110669e001c1f0354100c070180070353602c03044190bdc1f0100b00c7506400707c0d02c030469d001c1f0100b00c7406400707c9202c0304406001c1f0340b2201903800707c0d00c4d01c19001c1f0107300c1106400707c0d02c03a7019001c1f0104003c11064007
  | 7, 5, 4 => 0x7c0400c111a07d001c1f6380b00c111040070601f0340b00c1116dc1f0340b00c1903805707dda2500304419001c1807c0d00c190387d707c0d02c03046a3001c0d00c0f044061b000707c0d02c11066a2001dfe0340b1b8110640070601f0340b04406145c1f0340b04419a8400707c0d3b40f04406001c1f0340304419a8000707c0d17c0304430001c0b1c003044190d0007
  | 7, 5, 5 => 0x7c0d02c030640e169c1f0340f045160180070340b368110646c001c0402d9700c110840070340b044193bc6c001c1f0340baa01106400707c0d03c0706406001c1f02c07064511600070100b00c1106400a9dc0402c7000c0706400707c0d02c03046a6001c1f0340b03c1157c007036a502c0304419001c1f034032e40706400707c0b00c11066a4001c1f034aa00c111e8007
  | 7, 5, 6 => 0x7c0d1c00301c68001c0d00c110186c00024707c0d03c11064bd001c1f034037f4191f400707c0d02d6204419001c1f034031b80701800707c0b17011066aa001c1f0340b00ea906400707c0d02c0301c49001c1f0340b044680b800707c0b00c1108458001c1f03488044191f400707c0d02c030449c001cb407c0d00c0701800707c0d00c1101c59001dbb0100b00c11084007
  | 7, 5, 7 => 0x7c0d02c03046ac001c1f0347200c1108400707c0d03c110182e001c1f03403044193c400707d241980f04419001c1f0352403c1101800707c0b00c110189f001c1f03403044191f405707c0d00c110655c001c1f0344c00c110740070601f0100b03c11065c1f0340b04419aac00707c9202c0304419001c1f4600b00d8406400707c0d02d4904406001cb002c0304419160007
  | 7, 5, 8 => 0xec0b00c110646c001c0d00c1101c061b000707c0d00c110647d169ead0340b00c110640070601f0340b04419145c1f0340b044bf14400707c0d3b40f04419001c1f0340f01c190002f707c0d02c2c04406001c1f034aa00c1903800707c0d02c112f851001c1f02c03738112b80072c00d02c0304589001c0b00c11064ea4200072880402c0304406001ca20340b00ca1018007
  | 7, 5, 9 => 0x7c0d02c0322c19229c1f034032cc191f40070100b04419144000bdc1f0340b00ce324c0070340b00c113a821001c1f0340b00c5903800707c0d00c4b0647d001c1f0340b00c19ab80070001f0340f0640100180d1c00f044191b000707c0d02cca04469001c1f034033dc681f400707c0d4900304464091c1f02c03045162b8ee707c0d6340f12c19001c1807c0b00c11018587
  | 7, 5, 10 => 0x30c0b044191446c001c0d1c003044190bc24707c0d02d4904419001c1f02c0304419ac400707c0d02c0331821001c0d17c03044191b000707c0d53c0f01c19001c1f0352800c1116c0070340b00c111106c001c0402c030442111000707c0d03c1101828001c1f02c0304419ac000707c0d0a80304479001e400100b00c111a000707c0d02c0304419abdc1f034c400c11064007
  | 7, 5, 11 => 0x7d49044191f458001c1f034ca00c11084007ad40b00c110646c001c1f02c6600c1119000707c0d02c1900451001ca20100b00c1106400707c0402c031b419001c1f0340b4981106400707c0d4900f04419001c1f02c030441927c00707c0d02c03066b4001c1f02c0f0446816000707c0dacc0304419001c1f0340bac8110640070000402c030442100181f5d00d00c07018007
  | 7, 5, 12 => 0x7c0d02c0304500001c1f0100b00c1141c00707c0dae00304419001c1807c0b00c1106458707c0402c9804419001c1f02c03044bf16000707d8500d840647d001c1f0340b00c11adc00707c0d02c03046b6001c1f03403044591f400707c0d02c0301c21001c1f02c03044be1600070340b00c6b0646c001c0d02c030180e1b000707c0d02c2c04419001c1f02c11064ae144007
  | 7, 5, 13 => 0x7c9202c0304435001c0d02cb100c110642f707c0d03c1106428001c1f03528044191440070601f0340b00c21039c1f0344c00c1903800707d850340f04406001c6002c03044190002f707c0d02c11ae869001c1f0354303c1101800707d8e02c03044fc001c1fae40b00c110640072c00d02c0301c19001cc10100b00c110640070340b00c111e86c001c1f034fa00c11064007
  | 7, 5, 14 => 0x601f0340b00c07019c620340b044191442f7af40d02c0304419001c420100b00c1108400707c0d03c1101859001c1f0340baf01106400707c0d1700f01c19001c1f0340f044060001c707c0d02c0304493001c1f0340b4c0141e40070340b60c110646c561c1807c0d1c8030441970100b00c1108400689c1f0340b00c111e400707c0d02c03044cd001c1f0340baec11064007
  | 7, 5, 15 => 0x340b00c110646c219c047440b00c1108400707c0d02c0304464001c1f0340b50c1106558707c0402c0327819001c1f0341101c190b80070001f0100f044060018cc0340b044211440070340b00c191586c001c1f0340b00c11066be707c0d02c8804421001c1f02c9400c110648670340b1940304468001c0402c03044210015872d00d02c0304402001c0d00c110187d1b0007
  | 7, 6, 0 => 0x7c0b00c11066c1001c1f3240d03c0706400707c0d00cd80387d001c1f034033ac191f48a7b000d02c0304421001c1f0340b00c110840570601f03403044211f5c1f0100b00c117100074300402c030640e001c1f034031ec191f40070340b00c190386c001c1fafc0b00c1106400703403044191846c001c0402c03064210380070600d02c03044193a9c1f02c0306401160007
  | 7, 6, 1 => 0x7c0402c030445b001c1f010030640e1f400707c0d00c11066c6001c1f0340b5c81106400707c0d00c113547d001c1f0100b0440614400707d2800c1106458001c1f0340b00c11b1400707d8e02c03044ae001c1f0340b65c6903800707c0d02c0304421169c1f0340b03c071a000707c0402c0304419201c9902c03044190001c7b101fb0c0b00c11065c1f036c204419144007
  | 7, 6, 2 => 0x7c0402c03045163b9c1f0340b00c072f80072c00d02c0304419169c1f0340b00c4b08400707c0d02c11b26c8001d8f0107000c110640070601f034ca00c11065c1f0340b4d41119000707c0d03c1106459001c1f034033dc1988c00707c0d02c11066c7561dcb3947000c1106400707d7402c5c04406001c0402c03044192f40070358d03c110646c001c1f0354901c191f4007
  | 7, 6, 3 => 0x1880b00c11064580bdc1f0340b00c11b3000702c03044190d0000bdc0d00c110647d1b000707c0d1300308c19001c0400c11064211f40072880402c0304435001c1f0340b00cb30840072880d02c0328435001c1807c0d02c0301c1970349403c110646c001c1f0340301c061a000707c0d02ecb04419001c1f0340b00c072fc00707c0d18c1106451001c1f0340b00c11066ca7
  | 7, 6, 4 => 0x7c0d2a80304421001c0007c0d03c3a0640060100b00c07064000bdc1f0340b00ce902400772c0d1c00304406001c0402c0304419b3800702c03044193a8ae001c1f0344600c110640070100b00c110843d001ccc02c030442116000707c0d4900f04419091c1f0340b0640e0b80070340b00d4a0386c001c1f0340b00c19b3400707c0d02c2c04435001d0c01003044191f4007
  | 7, 6, 5 => 0x7c0f0440706458001c1f3940b03c1106400707c0d00c118c87d001c0d1940303c1106400707c0d02c1136451001c1f0350d00c110640070340402c0f04421001c1807c0402c0304468721c1f0352400c11065c1f03597044691f400707c0d02c1136051001c1f0340b04419b4000707c0d36c0f04419001c1f0340b00c06300007b3c0402c0304419001c1f7680d03c07064007
  | 7, 6, 6 => 0x601f0340b22011065c1f0340b00c5702400707d8502c0361021001c1f0340bb4c1106400707c0d65c0301c06001c1f1f00b044191441c707c0d7441101851001c1f0340b00c11064bb707c0d02c03046d2001cc302c0301c191b000707c0d02c0f38c19001c1f0340b00c110643f707c0d044190b96e001c0d03c11064061b000707c0d02ed104419001c0b04419144581b0007
  | 7, 6, 7 => 0x7c0b1980f04419001c1f0340b03c1101800707d7402c5c04419001c1f1800b00c1101800707ed702c0304419001c1f036d600c1106400707c6f02c031b419001c1f034110642e1f400707ed502c0304419001c1f0340b56c0306400707c0402c1106451001c0d00c115287d1b000707c0d0a80f04419001c1f02c4c00c110641c707c0d02c03046d4001c1f0340b00c1137c007
  | 7, 6, 8 => 0x72c0d1c00304402001c1f7689400c1124c00707c0d03ceb01c19001ca22480b00ca106400707c0d02c03046da001c1f0340bb64110655870346500c1106400091c1f03403046371f400707c0d02c7e06451001c1f00c630441916000707c0d02c0304413001c1f0340b00c11b6000707c0d02c3a06451001c1f0340b00d5303800707c0b00c07064ae001c1f0340b00c1131c007
  | 7, 6, 9 => 0x7c0d00c6301c06001c1f0340b04419b78007b740b00c110646c001c1f0340b044191780070601f0340b00c4b065c1f02c03044d91600070000d03c070646c00181f02c0f0640e16000707c0b00c1136058001c1f3940b00c110648f707c0d02c03064c0001c1f0352800c0706400707c0d02c03b7019001c1fb6c0b00c1106400772c0d1c00304419001c1f2480b0b011064007
  | 7, 6, 10 => 0x7c0d02ee104419001ccc0340b00c0708400707c0d02ee004419001c1f0344c00c1108400707c0d02c981d419001c0d02c03044ea1a40070100b00c1108434001c1f744030440616000707c0d03c0706400091c1f0340b00c112c800707c0d02c031ec21001c1f03403045531f400707edf02c0304419001c620340b00c070642f70601f0340b00cb3065c1f0340b00c27038007
  | 7, 6, 11 => 0x7c0b00c3a06458001c1f034aa00c8306400707c0d02c6a044b2001c1807c0d2a80304419707c0d02c03044ce001c1f0340b00c5516c00707c0d02c03046e3001c1f0340b03c1106400707c6002c0304419001c1f0340b00c110188f707c0d9fc0f04419001c1f0340b3dc1914400707c0d02c0f04402001c1f0346500c1106424707c0d02c033ac21229c1f036e200c11064007
  | 7, 6, 12 => 0x7c0d1c80328419001c1f0340b00c1105c0070601f0340b00c11855c1f03c110647d16000707c0402c030840e001c1f0363c00c1101800707c0b00c1101834001ee50100b00c110640070340b01c191446c001c1f035c000c0706400707c0d00dce0247d001c1f0100b0881106400707c0d02c03044ec001c0007c0d00c0701800607c0b00c7e06458001c1f0340304406002e47
  | 7, 6, 13 => 0x7c0d53c0304406001ca20100b0b0110640072880d02c2c28419001c1f02c9b00c110640074300402c0304421001c1f034ca00c111a400707c0d02c8d044190bdc1fb9c0b00c110640070340b00c110846c001c1807d8502c036101975541f0340f04406001c1f03403044271f40070340b1b811066e6001c1807c0d02c0304459707c6f02c0304419201c1f0107200c11064007
  | 7, 6, 14 => 0x7c0b00c11066ed001c1f036ec03c1106400707c0d4a00304419169c1f02c03bac110640070100b00c11064ea001c1f0340318c114580070349902c1106451001c1f0340b03c1152800707c0d02c11066ea001c1f0340318c0706400772c1f0340f01c19001c1f0340b00c11066e9707c0d02c03018d3001c1fba00b00c1106400707c0402c0301c06001c0d02c6500c19038007
  | 7, 6, 15 => 0x7c0d00c11064af001c180340b00c110186c707c0d02ef004419001c0007c0d00c07008006bbc1f0340b00c11065c1f0340f044061600070118102c0304419001e550340b00c1108400707c0400c110847d001c1f02c033dc1916000707c0d02c7704419001c1f0340b1541914400707c0d02c0304419bb9c1f0340b00c110648f70001f034880440600191e0347000c07064007
  | 7, 7, 0 => 0x7c0d7440301c06001c1f0340b00d5f0380070601f0340b00c7b065c1f0200b00c1101800707c0d4900f04464001c0b00c07064581b0007bcc0d02c0304421001c1f0340b044210b800707c0b00c1106434001c0d19403044191f400707ef202c1106451001c1f0340b00c0736400707c0d00c0701800561c1f03403044191d800707c0d02c0301cd8001c0402c0304419002f17
  | 7, 7, 1 => 0x7c0d02c4d04406001c1f0340b00c11bd400707c0d4900304468091c1f0340f044061b000707c0d02c11066f4001c1f0100b00c0706400707c6f02c1106451001c1807c0d1300304419707c0d0f80304421001c1f3249403c110640070100b36c0304419001c1f0347000c0708400707c0d02d5104419001c1f010ca00c1106400707c0d02c110196e001c1f1f00b00c070641c7
  | 7, 7, 2 => 0x7ce502c0304468001c1f03403044060bc2473301f0340f01c19001c0d524110647d1b000707c0d02c6803851001c1807c0402c030640e70100b00c1106400015c1f0340f01c191f400707c0d02c8d04406001c1f0340f044a10180070347003c11064000bdc9902c030441916000707c0d02c3604419001c0d02c0f044681b000707c0d02c0f04435001c1f034ca00c7e064007
  | 7, 7, 3 => 0x7c0d02c03066f8001c0d17c03044190002f707c0d7448804406001c184300402c0304419707c0d02c0338c68001c1f034030455f1f400707c0d02c03044f8001c0d02c03044440002f70600d02c03044191b1c180100b00c110642170340b00c112fc6c001c0d02c03044be1b000707c0d00cf70847d001c1f0340b00c11066f77bd80d02c03044190bdc1f02c0315419160007
  | 7, 7, 4 => 0x601f0340b65c111a5c1f0340b044195b800730c0402c0304419001c1f0200b00c1106400707c0b1980304468001c1f0340f2e40706400707c0d02c11066f9001c0402d3000c1108400707d8e02c0f04441001c1f7689403c1106400707c0d03c1105006001c1f0340b1d4191440070601f03403044d81f5c1f0342a00c111a000707c0402c8804419001c0d02c030454a778007
  | 7, 7, 5 => 0x7c0d02c033a4e8001c1f0340b00c1139c007bf40d02c0304419001c1f0340b1341106400707c0402c0304419015c1f034111a0511f400707c0d02c0328419015c1807c0400c110647d707c0d00c0f01c68001c1f02c0f0442116000707c0d02c11066fc001c1f0340b03c112700070340b00c11066fb001c420340b00c110180070340b00c1108400be9c1f0340b92014064007
  | 7, 7, 6 => 0x7c0d03c0706400509c1f0340b0781106400707c0d02c03044fd001e6201003044191f40070601f0340b044190b9c1f0345f00c110642f707c9202c0f04419001c1f0100b00c110645a707c0d02c8d04419001c1f0340b368e30640070600d02c030454a1b1c1f0340b00c11c040070340b00c11c006c001c1f0369b03c1106400707c0d00c07066ff001c1f036fe00c11064007
  | 7, 7, 7 => 0x7c0d03c110184f001c1f1fc0d03c1101800707c0402c032cc19001c1807c0d1c00301c19707c0402c0312c19001c1f0340b3681101800707c7c02c032cc19071c1f0340b044063bc00707c0d03c110e819001c0b00c11064ae1b000707c0d02c5706409001c0d02c03064011b000707c0b00c6803858001c1f0340b00c11c0c00707c0d5040f01c19001c1f0340b00c11c08007
  | 7, 7, 8 => 0x1f034031ec0600180d4a003044191b0007c180d02c0304419001c1f0340b65c1113c00707c0d00c1106502001c0d2640b00c0706400707c0d00c07018004a9c1f0340b4c0141a000707c0d02c031ac190bdcb002c031701106400707c0d02c0306705001c1f035e300c0706400707c0d02c0304468001c1f02c031d41916000707c0d00c1106704001c1f0340b00c6d064807
  | 7, 7, 9 => 0x402c0f0442100181f0100b00c1116400707c3b02c0304406001c1f1980303c1106400707c0d00c0f04406001c1807c0d02c0304553707c0d1b80f01c19001c1f02c030455f1040078c00402c0304421001c1f00c111a07d16000707c0d02c6a04468001c1807c0d00cf70647d70340b1940304421001c1f5d00b04419c1c00707c042a80304419001c420340b00c11064007
  | 7, 7, 10 => 0x7c6f02c0301c19001c1f0340b294a406400707c0d02cda04419001ca20100b03c110640072880d02c0f28419001c0402c6e044191440071500d02c0304419001c1f7009400c1106400707c0d02d3504468001c1f0340b044193bc00707c5302c0304419001c1f0347003c11018007a4c0402c0304419001c1f02c0f0441927c00707f0902c1106708001c1f63c0400c11018007
  | 7, 7, 11 => 0x7c6600c1106400091c1f034030440600024707c0d02c6d06451001c04c300b00c1106400707c0d7d00301c19001c1f0345f00c1101800707c0d02c030470b001cf40340b00c110640070601f02c0f04419161c1f0340b00f0a0640070340f044070646c001c1f1fc0b00c111040070601f0340b00dce025c1f0340b03c070840070600402c0304421001c1f0340f044198bc007
  | 7, 7, 12 => 0x7c0d00c0f04402001c1f035d100c111640070340318c110646c001c1f0340b03c111e400707c0d3281106469001c1f0340b045071440074301f0340301c06001c0402c03044061b00070100b00c1108469001c1f0340b3b4111a400707c0d00c0708406001c1f0340b00c1106437707c0d8000301c06001c1f0340f3a4110180070601f0340b00c1109dc1f0340b15c111a0007
  | 7, 7, 13 => 0x100b00c1106427001c1f1f00d03c110180070601f0100b00c11085c1f0340b00c550645a707c041300304419001c1f0347003c1100800707d740340f01c19001c1f034a503c1101800707c0402c031ec19001c1f034039c8191f400707c7c1300304419071c1f0ec0b00c1106400707c0d02c031ac06001c1f0340b03c1124c0073040d02c1106451001c1f035d100c7b018007
  | 7, 7, 14 => 0x7c0d02c0304444001c0d02c03044d91b000707c0d0a80304481001c0402c03044210540070600d02c6500c11065c0d1c003044190008f70340b03c190386c001d550340b1b8111a00070340b00c113606c001c1f0340b03c1119000707c0d02c030441d001c0d2640b00cb306400707c0d490030640e091c0007c0d044060b800607c0d1c00f04419001c1f0100b00ceb0648a7
  | 7, 7, 15 => 0x34041c80304419001c1f0340b00ce30648670340b00c110670e8c5c1f0340301c2100800707cc302c1106451001c7c02c03044191b01c7035d100c110186c001c1f02c031b41916000707ce502c030640e001c0d0100b00c210380070100b00c110670d001c1f0340304461000ee707c0d02d8304406561c1f034030440200024707c0d00c071a07d001c1f0345f00c11064007
  | 7, 8, 0 => 0x340b00c3a0646c001c1f01003044d81f400707c0d02c0304406219c1fad40b00c1106400707c0d1940f04419001c1f7689400c111a000707c0d02c0304673001c1f02c030450716000707c0d0a8030640e001c1f035411340706400707c0b2601106458001c1f0340b00c113ec00707c0d02c0301856001c1f0351500c070640070100b00c110646c001c1f2500304419c3c007
  | 7, 8, 1 => 0x7c0402d9704469001c1f0340b00c111e80070340f044191f46c001d8e1080b00c111040070601f0340b03c07065c0d02c03047101b000707c0d02c1106451201cc102c030441916000707c0d7a40304419001c0d02c031f8191b000707c0b198030640e001c1f0340b00c0603800707c0d00c1118406001c1f034030440700800707c0d60c0f04406001c1f0340f044198fc007
  | 7, 8, 2 => 0x7c0d02d971f869001c0d8280301c191b000707c6f2a80304419001c0d4040b00c1106400707c0d02c0f2e019001c1807c0d00c0706406707c0d02c11458513b9f120340b00c110640070601f0340b00c1157dc1f0340b00c113f800707ce500c110647d001c1f0340b00c11c4400707c0d02c1116c51001c0d01003044211f400707c0d0640e1447d001c1f0347000c110648f7
  | 7, 8, 3 => 0x2c031b81106434001c1f768943681106400707c0d02c0304714001ef30100b00c1106400707c0d4c00301c06001c1f0354100c071a000707c0402c110642e001c0007c0f0440616000607c0d6340f04406001c1f0340b00c1120400707c0d02c030451a001c1f0340b60c110655870100b00c115286c001c1f2480b00c111a00070340b00c1106713001c1f0340338c191f4007
  | 7, 8, 4 => 0x7c0d02c0304419219c1f0340b00c020380070340b00c11084000bdc1807c0d02c111a05170340b00c1108718001c1f0340f04406000ee707c0d8440301c19001c0d02c033dc191b000707c041c00301c19001c0d02c03c5c1106400707c0d02c0f044192edc1f0340b00f1606400707c6600c110647d001c1f03403044061f400707c0b00c11c5458001c1f0349403c11018007
  | 7, 8, 5 => 0x7c0d00c07064bf001c1f02c030445b16000707c030640e1f458001c1f0340b1a81903800707c0b00c1157cae001c1f02c11018511600070100b1c00304406001c1f02c030441916080707c0d03c0706468001c1f0340373863024007034991300304419001d1e07c0d00c0701800707c0d00cf73607d001c1f034030441918400707c0d00c1101800c65c0402c031b807064007
  | 7, 8, 6 => 0x100b00f1e04419001cc10340b00c0706400707c0d02c0304419c75c1f034036d80701800707c0d6340f04419001c1f02c030471cc6c00707c0d02c0f064c0001c1f0340b00c0741c00707c0d02d4904468001c1f0340301c1978400707c0d02c9801c19001c1f02c0304516160ee707c0402c0304553001dcb0347003c1106400707c0d00c110671ac65c1f010033dc191f4007
  | 7, 8, 7 => 0x7c0d02c0f044b2001c1f034030440600142707c0d02c035280e001ca20100b00c111a00072880d02c0328468001c1f03530050191f400707c0dc800304419001c1f03403044191f400707c0d02c030471f001c1f0340b4d41903800707c0d2500f04419001c1f0352403c111a000707c0d02d97044dc001c1f0340303c1127000707c0b00c111a09f001c1f03403044021f4007
  | 7, 8, 8 => 0x7c0dc880304419001c1f0340f044060002f707c0d1a8110647d001d550340b1b8111e800707c6002c0f04419001c0d0100b00c110640570340b00c1152821001c1807c0b00c111a058707c0402c0373809001c0402c0304421104007c840d02c0304419001c0d02c03154191b000707c0d02c2c04468001c0007c0d02c7e1a400607c0d02c0311c21001c1f0359703c07064007
  | 7, 8, 9 => 0x8481f0362500c11065c1f0352400c1108424707c0d03c1106406001c1f02c11064511600070100b1c00304419001c1f0340f044060080070001f0340f01c0600180402c7000c1100800707c0b00c11018e2001c0d02c03738113a800707c0402c0304427001c1f3240b3201106400707c0d02c0304522001c1f0340b03c1175400707c0d02c0304689001c1f0340b15c19038007
  | 7, 8, 10 => 0x7c0d53c0f04406001c1807c0d00c070180070340b00c1106725001f240340b00c110640070340b00c112f8000bdc1f0340b00c1112400707c0d00c115287d001c0d02c0f044211b00071bc0b00c110646c001f2302c03044191b000707c0d00c111ec06001c1f03535044191f40070100b00c1168c21001dcb0347000c110648f70340b00c11458ea3b9c1f30c0b00c07064007
  | 7, 8, 11 => 0x7c0d00c0701869001c1f0340b01c061440070340b00c680386c001d550340b1b81903800707c0d02c0338c21001c1f0340b00c3503800707c0d15c110647d001e1207c0d00c1101800707c0d02c0301c19201c1f0340b1381106400707c0d1c81106451001c1f0340b00c1144c00707ce502c0304421001c1f0340b0840e14400707c0d02c0349c19001c1f2500304419000867
  | 7, 8, 12 => 0x7c0b00c11064e2001c1f0340b3681124c00707c0d02c030e021001c0d02c6500c3a06400707c0b1980304421001c0402c03c981106400707c0d00cde04419001c1f0340b00c07458ee70340b00c110f000071c1f0340b03c110648f707c0d02c0301c5b001ccc0340b00c1111000707c0d0a80304421001c0402c6500c1106400707c0d5240f04419001c0d02c03044210bc247
  | 7, 8, 13 => 0x7edd02c0304419001c1f02c0f044190d00072c00d02c0304406001c1f7689400c1106486707c0d2a8031b419001c0402c03044210004571880402c0304421001c1f0340f044190080070340bca40304419001c1f0340b00c1185c007ca00b00c110646c001c0dc9c0b00c110640070001f0340f01c1900180402c03045840840070340b00c750646c001c0d02c11064ea144007
  | 7, 8, 14 => 0x7c0d02c030452d001c1f0340bcb4110640075540d1b8110647d001c1807c0d02c0301c68707c0d00c110d47d001c1f0372c00c110640070601f0340b00cd1065c1f0340bcac110640070340b00c112d86c001c1f6380b00c4103800707c0d02d7204468001c1f7689400c1903800707c0d044211447d001c1f03403045d51d800707c0d02c030472a001c1f0340303c07084007
  | 7, 8, 15 => 0x7c0d02c1106731001c1f034ca0441914400707c7200c1106458001f300340b00c1106400707c0d02f2f04419001ef60347000c1106400707c7c02c030455f071c1f02c030840e16000707c0b00c1106508001c0402c030442114400707c0d03c110672e001c1f0340b00c9c03800707c0d1700f04406001c1f0340b0a81406400707c0402c0f01c19001c0d00c111a07d1b0007
  | 7, 9, 0 => 0x7c0d00c0f04464001c180340b03c110646c707c0d02d3005021001c1f63803044411f40070100b00d8004421001c1f0340b00c110840070100b00c11084fc001c0d02c03047321b000707c0d8940f04419001c1f2480b00c1903800707c0b00c0701858001c1f0340b044193e400707c0d0a81106400561c1f0340b01c1914400707c0400c0706406001c1f0100b00c1157c007
  | 7, 9, 1 => 0x7c0402c111a051001c1807ce502c0304419707c0d02c030445b169c1f13003044190001c707cc90340f04406001c180340402c030442172c00d02c0304419001c1807c0d02c190385170352002c0304419001c1f0340f01c1900158707c0d02c0304735001c0d02f3400c1106400707c0d02c0304651001c0b00c11064ea1600070340b00c1106733001c1f0358d03c11270007
  | 7, 9, 2 => 0x7dc202c0304419001c0b00c110643427c00707c0d524110187d001c1807c0d0a8030441978b40d02c0304421001c000346500c110642460601f0340b00ce3065c1f0346600c1106424707c0d00ea90647d001c1f035d103c0706400707d7402c5c04468001c1f0340b00c11cdc0070340b00f1e06736001c1f00c110847d16000707c0d02c6a04421001c1f034030449c1f4007
  | 7, 9, 3 => 0x7c0d03c110671a001c1f0340b00c7554c00772c0d1c00304468001c0402c03044210240070001f0340f12c1900181f034030446400024707c0d02c03045f8001c1f034aa00c1106480707c0d0ac0304419001c1f0340b4d411084007011a102c0304421001c1f0340b4d0110f40070601f02c6600c11065c1807c0d02c0304406707c9200c110647d001d8e0340b00c113a8007
  | 7, 9, 4 => 0x7c0d02c5704421001c1f0352403c19038007000041c8030441900181f02c030640e27c0070100b00c11018000bde1c0340b04419ce000707c0d02c1106451015c1807c0d044191447d70601f0340303c07065c1f0340b00c683000070000402c030840e00181f02c0301c1916000707c6002c8d04419001c1f0340b5241903800763c0402c0304421001c1f3280304419160007
  | 7, 9, 5 => 0x7d1802c0345c19001c1f0340b00c114e000707c0d02c0f04468001c1f0347200c0706400707c6002c0304468001f3907c0d02c0304419730c0b00c110186c001c0d02c03044210bc8a70601f02c030640e161c0d02c031b4191b000707c0d02c1106451169c1f02c03044ae000ee707c0d02c2c0640e001c0402c03044060080072880402c030640e001c1f7680d03c11018007
  | 7, 9, 6 => 0x7c0b2201106458001c1807c0d02c030440270000400c110847d00181f0340b00c060040070100b00c1106400cf1c1f03549044191f400707c0d02c030473b001c1f0100b464110640071080d02c0f04419001c1f0340b00c110673a70001f0340f0445900180d02c03045071b000707c0d02cb306451001c0d02c98044191b00073040b2500304419001c1f0340b12c19144007
  | 7, 9, 7 => 0x340b00c07064ea001c1f0340b00c9303800707c0d02c031e40e001c1f00c110647d27c00707c0b00c1106626071c1f0340b00c1124c86707c0d8f0110656e001c1f0340b00c110674070601f0340b4c014065c1807c0d02c030441970340b00c110673f001c1f0340bcf81106400707c0d02c03044bf001c1f02c03044ae018007cf40d02c0304419001c1f0340b00c112f8007
  | 7, 9, 8 => 0x7c0d00c0710406001c1f0340301c211f400707c0d02f4304742001c1fd040b00c1106400707c0d0b0110647d001c1f8040f0441916000707c0d03ceb04406001c0d0107000c0706400707c0d03c110649c001c0007c0d1340706400607c0d2a81106451001d550340b1b81108400707c0d02c030453b001ca201003044191f40072880d00ca10647d001c1f0349436811064007
  | 7, 9, 9 => 0x7c0b00c1106458169c1f0340b00c11d140070100b00c2c04419001c1f6140b610191440070000d03c110186c00181f0340b044591440070100b00c1106402001c1f010f500c1106400707c0d02c031900e001c1f0352800c110180071500d02c0f04419001c1f0340bd101106400707c0b00c1106458015c1807c03044191f45870601f0340b1a811065c0402c03044190002f7
  | 7, 9, 10 => 0x7c0d00c111e47d001c1807c0d02c030454a707c0d00db901c06001c1f034ca00c0706400707c0daec110647d001c1f0340b00c11c0000707c0d02c0304419d19c1f0340f044060002470601f0340b4d411065c1f7689400c110840071880d02c03044060bdc1f0340b00c111a08f730c0b00c110646c001c1f8ec0b00c110641c707c0d02e1606451001c1f0340b8f803064007
  | 7, 9, 11 => 0x100b00dce04421001c0d02c03044191b08078700402c1106451001c1807c0d02c5704419721c1f0340304406001c1f0340b00c11d2400707c0b00c111a034001c1f0340304419d2000707c0b00c11064ae001c1f02c032cc1916000707f4702c0304419001c1f03403044931f400707c0b00c4b06458001c1f0347200c110640570340b00c11065a30bdc1f0340b0447e1a4007
  | 7, 9, 12 => 0x340b00c114586c3b9c1f0340b00f4b06400707c0d02c032b006001c1f2480b00c1108400707c0d02c0304419d29c1f0100b00c071a00070340b00c1116c6c001c0d00c190387d1b000707caa00c1106458001c0d02c11018511b000707c3b02c0f04419001c1f03403044593640076c01f1f00b00c11065c1f0340f0440701800707c0d17c0312019001c1f03403044641f4007
  | 7, 9, 13 => 0x7c6017c0304419001c0402c030441983800707c0d02c0f04444001c000100b00c1106405607c0b00c1116458001c1f0340b220070640070100b00d9804419001c1f0340b1ec191440070340402c0304427001c1f0340b2601154c00730c0b00c115286c001c1f0340b00c114c400707c0d4a00304419001c1f02e130441916000707c0d02c0a04419001c1f0354100c07084007
  | 7, 9, 14 => 0x7c0d8000f01c19001ccc0340b00c1108400707c0d02c030441b001c1807c0d02c0304435707c0d2c40304419091c1f0112400c110642471880d02c03044190bdc6207c0d00c0701800707c0d02ceb06451229f4c0100b00c1106400707c0d00c6304406001c1f0340f3200706400772c1f0340f04406001c1f0345f03c110640070601f0340b04421145c1f0344c04419144007
  | 7, 9, 15 => 0x7c0d02e2204419001c1f1800b00c6b06400707c0d00c0701851001c1f0100b0640e14400707c0d02c0301c19015c1f0340b00c119b80070601f0340301c191f5c1f036cb044191f400707c0d490030e819091d0c07c0d03c070640070100b03c110646c001c000345f00c110642f60600d02c03044681b1c1f0340f01c1908400707e872500304419001c185540d02c6e044197
  | 7, 10, 0 => 0x7c0d02c0f0447a001c0b00c11018581b00074300402c1106451001c1f0340b5241108400707c0402c0338c19001c1f03403044195b00070340b044191446c001c1f0340b00c070645a70100b0441908451001c1f0340b044685b800707c0d00c074ac06001c1f0340b03c6b06400707c0dd380304419001c1f0340b03c0603800707d7402c5c0640e001c1f0374d00c11018007
  | 7, 10, 1 => 0x2880d02c0328421001c1f0100b00c1101800707c0d00c1174c06001c1f0359100c1106424707c0d4900f04421001c1f02c030442127c00707c0d02c4d04468001c1f03411360511f40070601f6380b00c11105c1f1f00b00c110181c707c040a80304419001c0402c03044190d40070601f7689400c11065c0402c03044190bc24707c0d02c110674f561c1f036c200c11064007
  | 7, 10, 2 => 0x35d91c00304419001c1f0340318c110640070601f0340b00c11271c1f0340b234111a000707f550340b00c11065c1f1fc0b00c110a000707c0dd500304419001c0d02c0304419d4c00707c0d02c0304752001c1f0340b0b01108400707c0b00c7b06458001c1f0340b04419d4400707c0d02c0304750001c1f0340b00c1168cee772c0d1c0030640e001ca20100b00c11084007
  | 7, 10, 3 => 0x7d74170110647d001c1f034110646117800707c0d02c0304758001c1f0342a00c1406400707c0d2500304419219c1f01011064511f400707c0d03c1106464001c1f0340b00c11d5c00707c0d02c0306756001c1f0100303c0706400707c0d02c031f806001c1f02c033ac191608a70601f02c0304421161c1f130030441916000707c0b198030e819001c1f0340b00c3a018007
  | 7, 10, 4 => 0x1f034030447600181807c0d5040301c1970340b03c11084000bdc1f0354100c072fc00707c0d02c030475b001c0d02c11528511b00070601f2480b00c11065c1f0340bd68110640073301f0340f04406001c1f0340b00cb203800707c0b00c114e858001c1f0340b03c1915800707c0d02c0304419d65d1e0347000c1106400707c0d2a80301c19001c1f0340f044061f4007
  | 7, 10, 5 => 0x7c0d1c00706451001f5e07c0d02c0304516707c0d02c0301c59001c1f0340f044060008a707c0d02d3e04419001c1f0340b00c113640075a80402c6e04419001c1f0340b00c11d7400707c0d78c0301c68001c1f0340b03c1903800707c0d03c1106461001c1f0340b00c1136000707c6002c030640e001c1f0375c03c110640070340b00c1157c3c001c1f0340b03c11064867
  | 7, 10, 6 => 0x7c03044d81f458001c1f0340b00c1123000707c0402c0304402001c0d02f6004419b3800707c0d02c0318c09001cb40340b00c1108400707c7c02c0304419071c1f035d100c1101800707c0d00c193007d001c1f03403b70191f400707c0d03cb904406001c1fb6c03044191f4007d7c0402c0304419001c420340b00c111a000702c03044191606c001d550340b04419a68007
  | 7, 10, 7 => 0x7f6402c0304419001c1f0346315c1106400707c7c02c6a04419071d8e0100b00c1108400707c0b65c111a458001c1f03403044b21f400707c0d03c110656e001c0d02c030840e1b000707c0d02c033dc06001c1f034035dc1106400707c0402d3005019001c0402c0304419d8c0070340b00ca106763001c1f0355200c11064007d881f0340b00f61065c1f0100b00c11064007
  | 7, 10, 8 => 0x7c0d02c030452b3b9c1807c0d02d4904419707c0d03c1101800509c0d02c0301c061b000707c0d02cda04468001c1f0340b0455314400707c0d03c110647d001c1f0340b044ef1a000707c6000c110647d001c1f034f7064511f400707c0402c6a04419001c1f0340b00c11c4000707c0d03c1112c19001c1f0353003c0706400707c0dd94110647d001c0d1c803044191b0007
  | 7, 10, 9 => 0x7c0d00c1106768001c1f0340b00c190388f707c0b044190b858001c1807c0b00c110649f707c0d02c111e400561c0b00c11528581b00078b40402c0304419001c1f0340b04419d9c00707c0d02f6604419001c0d02c0304406258007000180100b00c1108581f02c030441947000707c0d00c117547d001c1f0340b00c114fc00707c0d5040f04406001c0402c0304421038007
  | 7, 10, 10 => 0x601f0340b0b011065c1f0376b03c1106400707c0d02f6a04419561c1f034ca00c5006400707c0d02c0304769001c0d02c030441950000707c0d7000304419091d1e07c0d03c07064007060a20100b00c11065c1f4d80b00c11064457060a20340b00ca1065c1f0100b4d41106400707c0d02c03044e4001c1f0360a00c070640070001f198030441909181807c0d4900f044197
  | 7, 10, 11 => 0x7c0d1300304419071c1f02c030640e0d000707c0ddb40304419001cd20347000c1106400707c0d02c030449a001c0d2640b00c110180070100b1c00f04419001c1f0340b4d43a06400707c0d02dce02451001c1f0100b00c11a2c00703403044211f46c001c1f1c00301c191600070347000c110676c001c1807c0d02c0301c21707c0d1300301c19001c1f0100b00c11528007
  | 7, 10, 12 => 0xd1940f0441900181f0376f00c110640074300b00c1106434001c1f0ec0b00c111a000707c0d1980f04419001c0b00c11064210d000707c0d17c8d04419001c1f0340b00c550180079f00402c0304419001c1f0340b8f41106400707c0d02c1109c51001c1f02c0304419db81c707c0d02c033dc19001c1f0100b15c110640072d01f0340f04406001c1f0100b00c11065127
  | 7, 10, 13 => 0x4300402c0301c19001c1f02c03045531600070001f0340b15c0900180d02c0301c191b000707c033dc191f458001c0402c0301c1908400707c0d02f7004419561c1807c0d02c0304493707c0d00c110647d23dc0d32803044191b00070601f0340b00c111e5c1f0347003c111a00070100b00c110642f229c1f0340f6d80706400707c0d2380304419001c1f0346e03c11018007
  | 7, 10, 14 => 0x7d7402c5c04421001c1807c0d02c0304464707c6f02c0304406001c1f00c110647d0d000707c0402c1108451001c1f0340bdc81106400707c0d17c0304468001c1f0340b2346b06400707c0d00c073607d001c1f0340b00c111280070601f0340bdc411065c0d02c03044192580070000d1c0030441923d81f0340b294140640070100b00c1145821001c1f0340b2207b064007
  | 7, 10, 15 => 0x7c0400c070647d001c1f02c03738091600070349902c0304419001c0d02c650441914400707c0b00c1106773001c0402c03044681b000707c0d02d3404469001c1f0100b4f0110640075540402c6e04419001c1f0340b65c071a40070600d02c030640e1b1c1f034037380701800707c0402c0304435001c1f03597328111a400707def0340301c06001c1f02c0304441000a07
  | 7, 11, 0 => 0x7c0d02c190396e001dcb0347000c1108400707c0d2a80304482001c000107000c0706400607c0d02c031ac68001c1f0340b00c11de0007ddc1f0340b00c11065c1f02c0304419dd800707ce502c031d419001d360100b00c110642f707c0d00c1918489001c1f0377503c1106400707d3d02c0304419001c1f0340304419dd00070112402c0304421001d742c00b17011064007
  | 7, 11, 1 => 0x7d740340f04406001c1fbc80b00c1106400707c0d02c4d0640e001c1f0340b00c110655e73481f0340f01c19001c0d2640b00c1129800707c0d02c030454b001c1f0340b00c2130000707c0d02c070642e001c0d2640b1a8110640070601f0340f01c19001c1f034038ac070640070340b00c075286c001c1f02f7900c1106400707c0b00c1109c58001c0d02c88044191b0007
  | 7, 11, 2 => 0x7c6002c0304421001c1f0377b00c1106400707c6f02c0304419001c1fc8c0b00c1106400707c0402c030449c001c1f0340b60c111a15879880d00c110663f001c1f0340b2341903800707c0d03c0706469001c0d02c03044191b005707c0d1c00306401001c1803403044191f46c707c0d02c030677a001c1f0344c00cb306400707c0d02c031d406001c0d02c03044ab1b0007
  | 7, 11, 3 => 0x7c045040301c19001c1f0340b00c111a0867dfc0402c0304419001c0d02c0312c191b000707f7e02c0304419001c0b19403044191600072c00d02c0f04419001c1f0340b00c561a000707c0d044195b87d001c1f03407064061440070340b00c110646c169c1f0340b0455f14400707c0ddf40f04419001c1f0340bdf01106400707c0d02c0f04421001c1f0340400c07018007
  | 7, 11, 4 => 0x7c0d02c03e0c19001c420340b00c1903800707c0d02c5704441001c1f5100b00c110640072881f0340301c06001c0007c0d328111a400607c0d02c0304782001f8107c0d02c030441970340b4b00304419001c1f0340b00c6803800707c0d00c1118468001c0d02c032cc191b000707c0d134110647d001c1f0340304406e0000707c0d02c0301d53001c1f0340304419640007
  | 7, 11, 5 => 0x7c0d00c0f0180e001d6407c0d02c0304419707c0d02f8504469001c0d2a803044191b00070000402c030442700181f0340b46c1106400707c0b00c1106546001c1807c0d02c0f0440670601f5d00b17011065c1f0340b00c7406400707c0de100304419001c1f0347300c1106400707c0d1000f04419001c1f0348d044191f40070601f0100b04419145c1f0346349811064007
  | 7, 11, 6 => 0x7c0d02c0301c27001c1f0340b06451e1c0074780402c0301c19001c0402c03044210001c707c0de180304419001c1f0340b00c110848f70100b1b81105019001c1f0358d03c111a000707c0d02c03044b6001c1f02c0f01c1916000707c0d02d1d04419001c1f0340b064ef15800707c0d02d4f04469001c1f0340b5241136000707c0d4a05c04419001d850100b00c11084007
  | 7, 11, 7 => 0x100b00cb904419001c1f0363c01c1914400707c0de240304419001c1f02c030455f16000707c0d02cda0640e001c0d02c03044194c800707c0d00c111a07d001d8502c03610191b0007061cb0347000c11065c1f0340b3681106486707c0d2500f04468001c1f0340b00c1165800707c0d02c193bc0e001c0d02c03044591b000707c0d02c0304788001c1f03411064613bc007
  | 7, 11, 8 => 0x601f0340b00c112c9ca20100b00ca106400707c0d02f8a04419001c1f034b103c1106400707c0d00c0603800091c1f0112403c1106400707c0d17c031ac19001c1f02c03044210d00076ec0d02c0304421001c0d02c03044210bd5871080d00c110647d001c1f03403044d88bc00707c0402d4904419001c1807c0d02c03064c0707c0301c1901858001c1f03403044212bc007
  | 7, 11, 9 => 0x7c0d02c0398c19001c1f0340b03c112fc00707c0b0446814458001c1807c6002c0304419707ce502c9804419001c1f0340b03c112f80070100b1c00304468001c1f6380d00c0701800707f8b0340b00c11065c1f1800b00c112f800707c0402c0301c21001c1f0352403c3a06400707c0d02c0304732001c1f0100b0b01106400707c0d02c2c28419001c0402c031b811018007
  | 7, 11, 10 => 0x601f0340b00c113b1c1f0340b04419e3f8e70001807c0d00c0701981f0ec0b00c190380070340b1940301c19001c1f0340b00c6d01800707c0d02c030678d001c1f034da044191f400707d4c02c0304419001d551bc0b1b8110640070601f0340b00c11755c0d8280304419c3400707c0d044193bc7d001c1f0378c00c110640070601f0340b03c11065c1f0340f044061a0007
  | 7, 11, 11 => 0x7c0402c0304493001c1f0359103c1106400707c0402c0304479001c1f5d128170110640070340b00c7b0646c001c1f034030440678400707c0d02c9804406001c1f0347003c190380070ec0b00c1106421001c1f034030470b1f40070100b03c11064000bdcc10340b00ce306400707c0d02c0304790001c0007c9400c110648662a40d02c0304421001c1f63c9400c11064007
  | 7, 11, 12 => 0x7c0d02f9404419001c1f0340be4c1106400707c0d02c030455d001d6a0100b00c1108400730c0b03c110646c001c1f0345f00c190380070340b00c110643c001c1f0340b00c4403800707c0d02c0304792001c1f0340b524f70640070340b00d5904421001cc10340b00c110180070340b00ceb0646c229c180340b00c110846c70344c00c110646c001c0d02c0304419e44007
  | 7, 11, 13 => 0x7c3b00c110647d001c1f0340b03c190040070100b00c190386c001c1f0340be641106400707c0d3b40301c06001e2de600d02c030441970100b00c6e04419001c1f034030440688c0070100b00c1106797001c1f0340b00c141e400707c0402c0304464001c1f0340b044215b800707c0d02f9604419001c1f0359703c1101800707c0d02c0304795001c0d0100b00c11008007
  | 7, 11, 14 => 0x7cc302c0304406001c1f0340301d1601800707c0d00c1901801001c0007c0d00c072fc00607c0d02c0304419e79c4202c030441910400707c0d02c3104419001c1f02c0304419e779c707c0d02c0301d5f001c1f0340b134110840070601f0340b1dc11065c1f0340b00c3a19000707c0b03c11064ae001c1f0340b00c11e6c00707c0d02c030479a001c0007c0d03c071a0006
  | 7, 11, 15 => 0x340b65c111a46c001c1f037a000c1106400707c0d00c07064bd001c1f0352803c1106400707c0d5cc0304419001c1f0340b00c1141c0070107000c0f04419001c1f0340b2601106400707c0d00c111107d001c1f0340b00c11e7c0070601f02c03044190d1c1f0100b00c4306400707c0d02c031e80e001c1f0340f01c1910400707c0d02c8d04421001c0d00c113607d1b0007
  | 8, 0, 0 => 0x2881f0340b00c111a000807c0d02c033a41101800807c0402d3000c1106400807c0d02c03c781106400807c0b00c11c701916000807c0d02fa100c1106400807c0d02c0304419c380080340b00c1101c191b000807c0d02c030441913c00807c0d02c03044198bc00807c0d02c110646814400807c7f0340b00c1106400807c0d0100b00c111a000807c0d00c11064511f4008000c10340b00c1106400707c0d02c0f044190b8008
  | 8, 0, 1 => 0x7c0d02c031a81106400807c0d02c7000c1106400807c0d02c0304419e9000807c7c0340b00c1101800807c0d02c7000c1100800807c0d02d970441914400807d740340b00c0706400807c0d02d3000c140640080001f30c0b00c1106400707c0d02c03e8c1106400872c0d02c03044191b000807c0d02c03044211040080000007c0d03c1101800607c0d02c0304419002fa807c0de880b00c1106400807c0d02c0304419998008
  | 8, 0, 2 => 0x7c0d02d8300c1101800807c0d02c03044198fc00807c0d02c6500c1106400807d8e0340b00c111a000807d850340b03c1106400807c0d02d4303c1106400807c0d02c034d4110640080001f0340b00c11458ee707c0d02c033a4110640080001f0340b00c1116c0070001f034030640e1f40070001f0340b0440614400707c0b00c110646816000807c0d00c11064091f40080001f0340b00c1106480707c0d02c03045a3084008
  | 8, 0, 3 => 0x3300d02c03044191b00080001f0100b03c1106400707d850340b00d8406400807c0d02c03047a606400807c0b65c030441916000807c7c0340b00c1106400807c0d02c03045840840080001807c0d02c0304468707c0d02c030446803800807c0d02c03e94110640080340b00c110647d1b000807c0d02ca500c1106400807c0d02c0315c11064008638420340b00c1106400807c0d02c03c981106400807c0d02c0f044190001c8
  | 8, 0, 4 => 0x7c0d02c03046c906400807c0d02c03ea01106400807c0d02c9400c1101800807c0d02c03044211440080001f02c030440616000772c1f0340b00c1154c00807c0d6340b00c110180080601f0100b00c110640080601f0340b00c1106441807c0de9c0b00c110640080001f0340b0441914400707c7c0340b1a8110640080340b00c110646c0008a807d740340b00c110645a807c0b00c110645827c0081881f0340b00c11084008
  | 8, 0, 5 => 0xd881f0340b00c1106400872c0d02c7000c1106400807c0d02c0304419db80080354102c03044191b0008ea81f0340b00c1106400807c0d02c03045161a000807c0d02c0301c191a000807c0d02c036001108400807c0d02c03044213f000807c0b00c1106458c6c00807c0d02d8300c1106400807c0402c03044191a400807c0d02c0304406000ee85540d02c031b81106400807c0d02c037381903800807c0d02c03047a9064008
  | 8, 0, 6 => 0x601f0340b00c1161019807c0d02c11458193bc00807c0d02c030442102400807c0d02d9700c0706400807c0d7440b0441914400807c0d6840b00c1108400807c0d65cca00c1106400807c0d0100b00c1903800807c0d02c9400c1106400807c0d4900b00c111a00080001f02c030441916000707c0d02c110645100158807fac0340b00c1106400807c0d6340b00c1106400807c0d00dce044191f400807c0d02fab00c11064008
  | 8, 0, 7 => 0x7c0d02c0304419003ad807c0d02c03044060080080001f0340b00c070180072881f0340b00c1903800807c0d02c0304419b980080001f0347200c1106400707c0d02c03044060002f80340b00c6e044191b00080001f0340b00c210380070606207c0d02c030441984300d0100b00c1106400807c0d02c030441997c0081881f0340b00c112f80080340402c030441908400807c0d02d3400c1106400807c0d02c0304419000ee8
  | 8, 0, 8 => 0x7c0d02c03044190002f807c0b81c030441916000807c0d02c0304419c6000807c0d02d4900c1106400807c0d02c0304419e740082881f03403044191f400807dd102c03044191600080001f03403044211f400707c0b00c110645800158807c0d02c03044190033c80000d02c03044193a800707c0d01003044191f400807c0d02c030441937000807c0d02c035a4110640080601f0340b00c1106451807c0d02c0304419018008
  | 8, 0, 9 => 0x601f0340b00c110640985541f0340b03c1106400807c0d02f8500c1106400807c0d02c03044680001c807d8e0340b00c1903800807c0d8f00b00c1106400807c0d02c030b01106400807d850340b00c111a000807c0d02c03044190080080001f0340b00c0706400707c0deb80b00c1106400807c0d02c0304419002e485d00d02c03044191b00080001f034ca00c1106400707c0d4900303c1106400807c0d02c03044411a4008
  | 8, 0, 10 => 0x7c0d02c0f0441916000807c0d02c030454a06400807d8e03403044191f400807c0402c030441910400807c0d02e2500c1106400807c0d02c0304419ce00080001f0340b2201106400707c0d02c03738110840088701f0340b0441914400807c0d49003044190002480001f0100b00c111a000707c0d02c0304419cb800807c0d02c03170110180080001807c0d02c030640e707c0d02c030446800253807c0d02d4f00c11064008
  | 8, 0, 11 => 0x7c0d02c0f044191b000807c0d02c03458190380080001f0340b00c110645a707c0d00c114581918400807c0d7440b00c0706400807c0d02c030441907158807c0d02c0345819158008d301f0340b00c1106400807c0d02c03044198380080001f0340b00c110640578401f0340b00c110640080001807c0d00c110647d707c0d00c110640e1f400807c0d02c0301c1900158807c0d02c036601106400807c0d6340b00c11270008
  | 8, 0, 12 => 0x7c0d7440b220110640080340b00c11064681b000807dda0340b00c1101800807c0d4900b00c1903800807c0d02c03044190d400807c0d02c03044190bc2484301f0340b0441914400807c0d02c0f044a106400807c0d02c11064211440080001f0340b00cb306400707dda0340b00ce306400807c0d02c0304419c680080001f0340b00c4b06400707c0d0100b00c1108400807c0d02c03ebc1106400807c0d02c0317011064008
  | 8, 0, 13 => 0x7c0402c030441914400807c0d02fb100c1106400807d8e02c03044191040080001f6140b00d840640070001f0340b00c111640070601f0340b00dce04419807c0402c03044190004581881f0100b00c1106400807c0402c030458406400807c0d02c0f0441406400807cc90340b00c1106400807c0d00c11458191f400807c0d02c03047b00640080601fe600d02c030441982881f0340b00c110840080001f034aa00c11064007
  | 8, 0, 14 => 0x340b00c110646c77800807c0d02c03ecc11064008d7c1f0340b00c110640084301f02c030441916000807c0d02c030446902400807d180340b00c1106400807c0b00c110642116000807c0d02c036dc1106400807e0102c030441916000807c0d02c033ac1101800807c0d02c030441927000807c0d02c0303c1101800807d7402c03170110640080340b65c03044191b000807c0d49003044191f400807c0d02c03ec811064008
  | 8, 0, 15 => 0x7d850340b00c1903800807c0d02c03044210380080001f0340b00c7b06400707c0d02c03044060002480601f0340402c0304419807d8e0340b00c1108400807c0dedc0b00c1106400807fb60340b00c1106400807c0d02c0f0441913c00807c0d02c0304419003b58b101807c0d02c030441980000d02c03044061b000707c0d02c0304419d8c00807c0402c03044193f000807fb40340b00c1106400807dda0340b00c11064008
  | 8, 1, 0 => 0x7d8f0100b00c1106400872c1f3940b00c1106400807c0402c030441902400807c0d02c033ac110640085541f0340b00c111a000807c0d02c0304407018008060a207c0d02c0304419807c0d02c0303c1106400807c0d02c030640e0001c807c0d02d300441914400807c0d02c03044687200088b41f0340b00c110640080001f0340b00ceb0648a707c0d02f4300c111a00080001807c0d02c030442170001f0344c00c11064007
  | 8, 1, 1 => 0x7c0d02c030446816000807c0d02c03044190bc8a807c0dee40b00c1106400807c0d02c0304419b2000807c0d02c03044190002480001f03403044d81f400707c0d02c03ee01106400807d8503403044191f400872c1f0340b00c1101800807c0d02c5f00c110640080010c0100b00c110640079f01f0340b00c110640080000d02c03044191b00070000402c03044190840070001f0100b00c1903800707c0d02c7003c11064008
  | 8, 1, 2 => 0x7c7c0340b03c110640085541f0340b1b8110640080000d02c030454a1b000707c0d02ca503c1106400807c0b4c003044191600088781807c0d02c0304419807c7c0340b00c112c800807c0d7440b00c7b0640080001f01003044191f40070601f036c302c030441980001f0340b65c111a400707c0d02c03045160840084301f0340b00c0706400807c0d02c0301c1908400807c0d00c110647d0001c807c0d02e0000c07064008
  | 8, 1, 3 => 0x7c0d02c0304419d3c00872c1f0340b00c1106400807c0d02c03044a11a000807c0d02c0304419003bb80340b00c110646c0015880001f0347000c070640070601f0340b00c110640e80601f0340b00e0f04419807c0d02fba00c1106400807c0d00dce18c1106400807c0d4900b00c1108400807c0d02c030441924c00807c0d02c03044191e40080001f0340b044190b80070601f6380d02c0304419807c0d02c03044681b0008
  | 8, 1, 4 => 0x7c0d02c03047bc06400807c0402c037381106400807c0d02c03044060008a80001f0340b00c1154c0070001f034033dc191f400707c0d02c03044191840080340b00c110646c71800807c0d02d8303c1106400807c0dd700b00c1106400807c0d02c03044141a00080601f0340b044191440083301f0340b00c1101800807c0d02c03044061f400807c0d02c0304419aa8008035d102c03044191b000807c0d02c0304419190008
  | 8, 1, 5 => 0x7c0d02c031341106400807c0d02c03044191f400807c0d02c9403c110640085541f0340b00c111e800807c0d02d3000c070640080001f02c0f0441916000707c0d6340b03c110640080001f0340b00dce02400707c0d02c03044195b80080601f0340b00c1145819807c0d02c0304419c1c00807f7f0340b00c1106400807c0b00c11064410001c807c0def80b00c1106400807c0d02c0304419003bd807c0d02c1106469144008
  | 8, 1, 6 => 0x7c0d02c032e41106400807c0ddac0b00c1106400807c0d3940b00c110640084781f0340b00c0706400807c0d02c03044210001c807c0d02c030441987400807c0d02c6e044140640080601f0352402c0304419807c0d02c032341106400807c0d02c03044190031980601f02c030441916000807d850340b00c1108400807c0d02c0f04419000ee83301f0340b00c1106400807c0d5040b00c110180080001f0340b00c1109c007
  | 8, 1, 7 => 0x7c0d02c03da8110640082881f0100b00c110640082881f0340b00ca10640085541f0340b00c1903800807c0d02c6600c1106400807c0d02c0304419a5c00807c0b00c11458192b80082d01f0340b00c1101800807c0d02c0304419f0400807c0d02df30441914400807c0d02c0304419950008f001f0340b00c110640080001f0100b00c1108400707c0d02c0f0441901800807c0b00c110646916000807c0d02c030640eefc008
  | 8, 1, 8 => 0x7c0d02f7000c1106400807c0d02c03044193bc00807dda0340b00c1124c00807c0d02c03044192c800807c0d02c030640e16000807c0d02c0f044190002f807c0d02c0304419000a0807c0d5040b00c1106400807c0d4d80b00c1106400807c0d02c030441900142807c0d02c7000c111a000807c0d02c03f0c1106400807c0d02c036d807064008f081f0340b00c1106400807c0d02c031b8110180080000d02c6500c11064007
  | 8, 1, 9 => 0x7c0d02c0304419e5c00807c0d02d4f03c110640080601f0340b00c070640080601f6140d02c0304419807c0d02c11064517c80080001f0340301c190180070001f0340b00c1157c00707fc50340b00c110640082d01f0340b00c1106400807c0d02c03045d506400807c0ddd40b00c1106400807c0d02fc400c1106400807c0d02c03738111040080001f0340b03c0706400707c0d02c03368110640085541f03403044191f4008
  | 8, 1, 10 => 0x1f0340b0446814400707c0d02c03045161a40080001807c0402c0304419707c0402c030441903800807c0d02c0301c191a40084300d02c03044191b000807c0d00c110647d1600080340b00c11064211b00088481f0340b00c110640080601f0340b00c110641c807d740340b00c1101800807d8e0100b00c1106400807c0d02d3000c190008a807c7c0340b00c111a000807c0d02c030640e1b000807c0d02c031b811064008
  | 8, 1, 11 => 0xf1c1f0340b00c1106400807c0402c030451606400807c0d02c030441983400807d740340b00c1106400807c0d02c4000c1106400807c0d1c0030441900024807c0d00c11284191f400807c0d02c5c03c1106400807c0b00c110645881800807c0d02fc600c1106400807c0d02d8300c111a000807c0d02c110644114400807c0d00c110647d1b000807c0d1c00303c1106400807c0ddf40b00c1106400807c0d02c0372411064008
  | 8, 1, 12 => 0x7c0d02d49044191f400872c1f0347000c110640085541f0340b00c1108400807c0b00de80441916000807c0d02cb100c1106400807c044900b00c1106400807c0d02d8300c1106558807c0b00c110644116000807cc90340b03c1106400807c0d02c0304468000ee8f201f0340b00c1106400807c0d1c0030440706400807c0d02c9400c111a000807c0d00c11050191f40080001f02c030446816000707c0d6340b00c111a0008
  | 8, 1, 13 => 0x7c0d02c03044196cc0084301f0340b00c1109c00807c0d02d9100c1106400807c0d02c030442116000807dda0340b03c1106400807c0d02c7000c1903800807c0d00c110647d8bc00807c0d02c030471c06400807d8e0340b00c1110400807dda0349400c1106400807c0d02c03044061a00081881f0340b0441914400807c0d00cf7044191f40080340b4c003044191b000807c0d02c116101914400807c0d4900b00c3a064008
  | 8, 1, 14 => 0x7d850100b00c1106400807c0d02c0301c1910400807c0d02c03044a108400807c0d02c0f3ac1106400807c0d1c003044191f40081881f02c030441916000807c0d02c03044191a000807c0b00c116101916000807c0d02c03044211b00080001f0340b00c071a000707c0d2500303c1106400807c0d02c03044680002f807c0d6340303c1106400807c0d02d9700c1101800807c0d2480b00c1106400807c0d02c03044190008f8
  | 8, 1, 15 => 0x1f3940b00c1106400707c0d02c0f0441900024807c0d02d9700c110640080000d0100b00c110840070001f0340b0640e14400707c0d02c030441408400807c0d02c11064091440080000d02c0f044191b00070615507c0d02c0304419807c0402c03044190001c807c0d00c0f0441901800807c0b00c110645116000807c0d02d2800c1106400807c0d25003044190002480001f0352400c1106424707c7c0340b00c19038008
  | 8, 2, 0 => 0x601f0340b00c1106458807c7c03403044191f400821c1f0340b00c1106400807c0d00c110640600024807c0d02c03044199180080001f0342a00c1106400707c0d02c03044197780082880d0100b00c110640080001f0340b00ce30640070600d02c03044191b000807c0d02c03044199e800807c0d02c030441927c00807c0d00c110647d8fc00807dbb0340b00c1106400807c0d02c036e40706400807c0d02c03044190bd588
  | 8, 2, 1 => 0x7c0b00c110640916000807c0d02c0304419c6c0087981f0340b00c1106400807c0d00c1101c190180082a41f0340b00c110640080001f03411064511f40070001f0340303c0706400707c0d02c03170111a000807c0d02dad00c110640080340b00c11064691b000807c0d7000b00c1106400807c0d02c0f04407064008f241f0340b00c110640080001f02c6600c110640070001f0340b00c1101800707c0d02d8300c19038008
  | 8, 2, 2 => 0x1f0340b00c110640070001f0340b00c1100800707c0d02c0301c1914400807c0d02c030640e000ee80601f0340b00c1128419807c0d02c030441911000807c0d60c03044191f400807d6a0100b00c1106400807c0d02c9400c190380080001f02c030640e16000707c0d6340b00c1903800807c0d02c03564110640081881f0340b00c0706400807c0d02c0318c1106400872c1f0340b03c110640080601f0340b00c110646c8
  | 8, 2, 3 => 0x340b00c110646c00231807c0d25003044191f400807c0d02c03045d30640080001f00c110647d1600070001f0340b1a81106400707c0d02c7000c1108400807c0d02c030640603800807c0d63403044191f400807dbd0340b00c1106400807c0d7440b00c110180080601f0340b00c1105019807c0d02c0304419f2800807df10340b00c1106400807c0d02c03044060015880001f0340b4c01406400707c0dd340b00c11064008
  | 8, 2, 4 => 0x7c0d00c11064061f400807c420340b00c1106400807c0d02c03044196f000807c0d02c0304419001a2807f090340b044191440083301f0340b03c110640080001f0340b00c1152800707c0d02c03f2c1106400807c0d02c0f044191f400807dda0340b00c111a00080001f0340b4d41106400707c0d00c110647d000ee807c0d02c0304419c3c00872c1f0340b00c110648f807c0d02dce0441914400807c0d02c03044191e8008
  | 8, 2, 5 => 0x7d740340b1701106400807c0d02c0303c111a000807dda0340b3681106400807c0d02e0700c1106400807c0d0100b0441914400807c7c0340b00c1108400807fcc0340b00c1106400807c0d7440b00c1106400807c0d02c0f2e4110640080340b00c11064210002f807c0d02c0f044190008a807c0b00c1106458a3c0080001f0340b15c1106400707c0d02c030441900158807c0d02c030640e0002f807c0d02c11064510038e8
  | 8, 2, 6 => 0x2881f0340b04419144008bd81f0340b00c11064008001550340b1b81106400707c0d5040b03c1106400807c0d02c03044190011480001f0340b00c110d400707c0d02c0f0441900142807c0d00c110647d0002f807c0d52403044191f400807c0d02c0304419bfc0080001f0340b0442114400707c0d02c030441971800807c0d02fce00c1106400807c0b00dce0441916000807c0d02c033ac111a000807c0df340b00c11064008
  | 8, 2, 7 => 0x7c0d02c030640e8380080001f7689400c1106400707c0d02c03044060012a807c0d62c0b00c1106400807c0d78c0b00c110640080340b00c11064411b00087341f0340b00c1106400807c0d02c038301106400807c0d02c03044190f400807c0d02d8300c1108400807c0d02c030446800024807c0d02e0900c110640080601f0340b1c0030441980001f0340301c191f40070000d02c03044681b00075541f0100b00c11064008
  | 8, 2, 8 => 0x7c0d02d3400c110840080601f1f00d02c0304419807c0d02c0304421000ee807c0d02c1106451c200082881f02c030441916000807c0d02c03047cf06400807c0d02c9400c110840080001f02c030442116000707c0d6340b00c1108400807c0d02c03170190380080001f0340b00c1127000707c0d02c6e03c1106400807c0d02c03044071a000807c0d1800b00c1106400807c0402c03044191600080001f6380b00c11104007
  | 8, 2, 9 => 0x7c0df440b00c1106400807c0d02c03044190012a88701f0340b00c1106400807c0d02c110640e14400807c0d02c037381145800807c0d02c0304419003d0807c0d02df400c1106400807c0d02c037380706400807def0340b00c0706400807e210340b00c110640080001f0354100c0706400707d8e0340b0441914400807c0d02d830441900158807c0402c03044191b000872c1f0340b00c111a00080001f2480b00c11064007
  | 8, 2, 10 => 0x601f0340b00c11d8419807c0d02c03044190d00080601f0340b60c0304419807d740340b03c1106400807c0402c03044140640081880d02c03044191b000807c0d00c110671a1f4008f481f0340b00c110640080340b00c11610191b00084301f0340b00c1101800807c0d02c03044190008682881f0347200c1106400807c0d02c030442101800807c0d00c5c044191f400807c0402c03044a10640080001807c0d02c11064517
  | 8, 2, 11 => 0xa20340b00ca106400707c0d02c033201106400807c0d02c03044681f400807dda0340b00c1903800807c0d02c03044210002f80001f0352403c1106400707dda0340b00c110648680001f02c030441927c00707d8e02c0304419160008f4c1f0340b00c1106400807c0d0100b00c070640080340b00c11064511b0008000000100b00c1108400607c0d00c0f044070640080001f0340b5241106400707c0d02c030448b064008
  | 8, 2, 12 => 0x601f0340b2500304419807c0d02c0304419e0000807c0d02fd400c1106400807c0d02c030441908400807c0d8040b00c110640080001807c0b00c1106458707c0d02e0000c110640080601f0358d02c0304419807c0d02c030442100800807c0b00c110640e1600080001f0340b00c070840073301f0340b00c111a000807c0d02c11458191440080001f0340b0b011064007d881807c0d02c03044198000a20100b00c11064007
  | 8, 2, 13 => 0x7c0402c030451706400807c0d02c0303c1903800807c0d02fd500c1106400807dda03403044191f400807c0d02c0380c110640080001f0340b00c1124c00707c0d02c03046541a00080001f0340b00c111e400707c0d4900b044191440080601f0340b00c11064ee85541f1bc0b00c1106400807c0d5040b134110640082881f0340b00c0706400807c0d02c03044680008a807c0d4540b00c110640084301f0340b00c11064008
  | 8, 2, 14 => 0x7c0d02e1100c1106400807c0d02c030640e00024807c0402c7000c1106400807c0b00c110645879c00807c0b00c114581916000807c0d02d3000c110180080000d02c030640e1b000707df00340b00c1106400807c0d5040b00c111a00080001f0340b00c1119000707c0d4c02a00c110640080340b00c11064091b00080360a02c03044191b00080601f0340b00c110640687b01f0340b00c1106400807c0d02c033ac19038008
  | 8, 2, 15 => 0x7c0d02c031b8111a000807c0d02e7800c1106400807c0d02c03044192fc0080000d00c110647d1b000707c0d02c03044192f80080001807c0d02c0301c19707d2402c03044191600080601f0340b00c110642f807d8e0340b00c114580083301f0ec0b00c1106400807c0d02c0f044191a000807c0d02c031701108400807d8e0340b00c0706400807c0d00ceb044191f40082881f0340b00c1106405807c0d00c0f044191f4008
  | 8, 3, 0 => 0x7c0d00c1101c191f4008f5c1f0340b00c1106400807c0d02c11064510001c807c0d7640b00c1106400807c0d02d9703c1106400807c0d02c03724111a000807c7c0100b00c1106400807fd60340b00c1106400872c1f0340b00c1903800807d850340b0441914400807c0d02d3000c110640080340b00c11458193a800807c0d00c110647d0002489001f0340b00c1106400807c0d02c030441978400807c0d8640b00c11064008
  | 8, 3, 1 => 0x340b00dce044191b000807dda0340b00c110840080601f0340b00c1101800807d740340b00c111a000807c0d8a80b00c1106400872c1f03403044191f40088401807c0d02c0304419807c0d02c11050191a400807c0d02c0301d1606400807fd80340b00c110640080001f0340b03c110180070001f5d00b170110640070001f0100b044191440070601f0340b894030441984781f0340b00c1106400807c0d02c5c04419001588
  | 8, 3, 2 => 0x7c0d02cad00c110640080001f0340b00c112c800707c0d02c030640e1f400807c0b00c11064580001c807c0d02c03044061a400807cb00340b00c1106400807c0d02c0304419f6400807c0d4900b00c0706400807c0d0ec0b00c1106400807d8502c03044191600085541f0340b00c6d0640080001f0340b00c193000070601f0340b00c5c04419807c0d02c036d811064008001cb0347000c1106400707c0402d8300c11064008
  | 8, 3, 3 => 0x601f0340b00c1106400807c0d02c0304419db00080340402c03044191b000807c0402c0304419000ee80000007c0d00c0701800607c0d02c03044198d000807c0d02c033ac1108400807c0d02c0303c110840080001f0340b00c1175400707c0402c9400c110640080001f0340b03c110640073300d02c03044190840080001f1800b00c1106400707c046340b00c110640083301f0340b00c1903800807e300340b00c11064008
  | 8, 3, 4 => 0x7c0d5040b00c1903800807c0d00c110647d0008a807c0402c035a41106400807fdb0340b00c110640082880d02c03044191b000807c0d02c0304419003da807c0d00c110647d00319807c0d02c030442100024807c0d02c03044191a400807c0402c03044190180083301f03403044191f400807e870340b00c110640080000d02c03044211b00071f00d2640b00c1106400807c0d02c030640ef040083481f0340b00c11064008
  | 8, 3, 5 => 0x7c0d744030441901800807c0d50403044191f400807c0402c03044190002f89881f0340b00c1106400807c0d02c030441936400807c0d02c0301c190001c80001f02c03044190d000707c0d02c03044d806400807c0d7440b03c1106400807d850340b00c0706400807c0d02c030440708400807c0d02c0f044190015885541f0340b00c110648080601f7680d02c030441980001f0340b00c110648f707c0d02c03f7011064008
  | 8, 3, 6 => 0x7c0df780b00c110640080340b00c110640e1b000807c0d02c0304419d0800807c0d02d9700c111a000807c0d02c03044190023181880d02c03044190002f86380d02c03044191b000807c0d02c037cc110640080601f0340b00ceb0441980601f0340b00c0f04419807cc302c03044191b00088b41807c0d02c03044198f741f0340b00c1106400872c1f0340b00c1108400807c0d02c031b8190380080001f0100b00c07064007
  | 8, 3, 7 => 0x340b00c110646cb380081881f0340b00c110642f807c0d02c110645116000807d740340b00c190380080340402c7000c110640080001f0340b1341106400707e520340b00c1106400807c0b00c11064580039c80001f0340b044195b800707c0d02c0304441000ee80601f0340b00c1106424807c0d00c6e044191f40089ac1f0340b00c1106400807c0d02c7200c110640085541f0340b04419144008000180340b00c110646c7
  | 8, 3, 8 => 0x61cb07c0d02c0304419807c0d02d3000c111e40085541f02c030441916000807c0d02c03044210008a80340b00c11458191b000807c0d02c032601106400807c0402c031701106400807c0d02c0304419003e0807c0d02c03044198180080001f0340b2341106400707c0d77c0b00c110640083301f0340b00c1108400807c0d02c03f7c1106400807c0d02c030444101800807c0d02c03044211f40080601f0340b00c1101c198
  | 8, 3, 9 => 0x7c0d02c030458401800807c0d02c110501914400807c0d02c037a01106400807c0d5040b00c110840080001f0340303c1101800707c0d02c030441910400807fe20340b00c1106400807c7c02c03044190001c80352402c03044191b000807c0d02c1128419144008000420340b00c1106400707d7403403044191f40080001f0340b00c111a000707c0df840b00c1106400807c0d02c11064511b000807c0d02cca00c11064008
  | 8, 3, 10 => 0x7dda0100b00c1106400807c0d02c03044680015880601f0340b00c110647d80001f03403044060002474301f0340b03c1106400807c0d02c03046ba06400807c0d02c0f0441908400807c0b00c11064581b000807d180100b00c1106400807c0d02c030441968c00807c0d02c03045b906400807c0d02c03044193000081881f0340b00c110180080001f0340b3681106400707c0d02c0f320110640080001f0340b044193bc007
  | 8, 3, 11 => 0x1f0ec0b00c110640079541f02c03044191600080001f03403044070180075541f0340b00c070640080601f0340b00c110648a80601f0340b00c110661d807e670340b00c1106400807c0d02c030646803800807c0d02c030452b01800807c0d7440b00c111a000807c0d02c031b81108400807c0b00c112841916000807c0d02c110678f1440080340bd8003044191b0008060cc07c0d02c0304419807c0d02c0304406144008
  | 8, 3, 12 => 0x7c0d02c0301c1916000807c0d02c03044198b80080340b00c110646c0001c80001f0345f00c1106400707c0d02caa00c110640080001f0340b00c1111000707c0d02c0304419f9000807fe30340b00c1106400807c0402c033ac1106400807c0402c0303c110640086140d02c03044191b000807c0b25003044190001c807c0d02c03044190004581881f0340b00c110640080001f0347003c1106400707c0b00c1105019160008
  | 8, 3, 13 => 0x7c0402c030441900024807c0d02fe600c1106400807d740340b00c1108400807c0d02c700441914400807c0d02c030440602400807c0d02c033ac1406400807c0d02c03044194ac00807c0d78c0b00c111a00080000402c03044191b000707c0d02c6e0441900158807c0d02c03044191440080601f0354102c0304419807c0d5040b00c112fc00807c0d02d9700c1903800807fe50340b00c1106400807c0d00c11064681f4008
  | 8, 3, 14 => 0x8481807c0d02c0304419807c0d2640b00c110640080001f0340b60c110655870601f0340b00c6e04419807c0d02d3003c1106400807c0402c030440706400807c0d65c03044191f400807c0d02c03044198a00085d0b00340b00c110640080001f0340b00c111e800707c0d02c036001106400807c0d02c0301c191b000807c0d02c03044193f00080001f0340b00c6b0640070001f0340b00c0603800707c0d02c0304419f9c008
  | 8, 3, 15 => 0x1f03403044191840075541f034aa00c1106400807c0b1c0030441916000807c0d02c4c00c110640080001f0340b00c110648670352402c6500c1106400807d8f0340b00c110640080000d02c03044210002f772c1f0100b00c1106400807c7c0340b044191440080001f0340b00c1915800707c0d6840b00c1106400807c0d8280b00c110640080001f03403044061f40070340402c03044190002f807e210340b00c111a0008
  | 8, 4, 0 => 0x7c7c02c030441916000807c0d02c0304419a6800807fe80340b00c1106400807c0d02c03044d81f40080001f03403044191f40070001f0349403c1106400707c0d02d83044191440080601f5d00d02c0304419807c0d02c030441941c0080001f0358d03c1106400707c0d9e40b00c1106400807c0d02c11b241914400807c0d02c03044192b800807c0d02c030441988000830c0d02c03044191b00080001f0340b00c19038007
  | 8, 4, 1 => 0x3481f0340b03c1106400807c0d02c94044191440080601f0340b03c1106400807c0d02c038ac110640080001f0340f044190180070001f02c110645116000707c0d6340b0441914400807c0d7440b00c190380080000402c7000c110640073301f0100b00c1106400807c0402c03044191f400807c0d02c030640e0015884301f0340b00c111a000807dbd03403044191f400807c0d02c03044211a000807c0d02c0373811018008
  | 8, 4, 2 => 0x7c0d02c039201106400807c0d02c037381106400807def0340b00c1106400807c0d0100b00c1101800807c0d00c110647d00158807c0b60c030441916000807c0d02c0f044191a400807c0d02d9700c1108400807f980340b00c1106400807c0d00c110647d6f000807c0d02c0304419002a7807c0d02c7000c0706400807c0d02c030441958400807c0d02c1106451000ee807c0d02c0304419a3c00807c0402c03044190008a8
  | 8, 4, 3 => 0x7c0b250030441916000807c0d02fe900c1106400807d8d02c03044191600082881f0340b00c1101800807f090340b00c110640080000007c0d03c0706400607c045040b00c1106400807d360100b00c1106400807c0d02c033dc191f400807c0d02c0304516064ee807c0d02c032201106400807c0d02c030441916c00807d740352800c110640085540d02c03044191b000807c0d02c110640614400807c0d74403044191f4008
  | 8, 4, 4 => 0x340b00c110646cc3400807fea0340b00c110640080001f0340b01c1914400707c0d02d3000c111a000807c0d02c030442111000807c0d0100b00c110640089001f0340b00c111a000807c7c0340b00c110641c807c0d02c11064510002f8b101f0340b00c110640080601f0340b00c110646880340b00c11064581b000807c0b00c1106458000ee807c0d02c030455f0001c807c7c0340b00c0706400807c0d02c03044190038e8
  | 8, 4, 5 => 0x340b00c11284191b000807d8e0340b00c1101800876c1f0340b00c1106400807c0d02d8300c070640080601f0340b65c0304419872c1f0340b00c75064008000b00340b00c1106400707c0d02c03044063a00082881f0340b00c1106400807c0d02c030640e003d08fac1f0340b00c110640080001f0340b00c1108400707c0b00c110640616000807c0d02dce15c1106400807c0d8f00b0441914400807c0402c031b811064008
  | 8, 4, 6 => 0x7c0402c4000c1106400807c0d02c9400c0706400807c0d02c03a501106400807c0d02c03044190008080001f02c0301c1916000707c0d6340b00c0706400807c0d02c0304421001a280340b00c11050191b000807c0b00c11064580002f80001807c0d02c0304406707c0d02c030440603800807c0d02c1106451ce000807cc10340b00c1106400807c0b00c110679d160008768c10340b00c1106400807c0d02c0304419fb0008
  | 8, 4, 7 => 0x1f0340b03c111a00074301f0340b00c1903800807c0d02ced00c1101800807c0d02c0304419c2000807c0d02c030642103800807c0d02c030468506400807c0d7440b00c1108400807c0d02c5c0441914400807c0d02c0304516000ee88781f0340b00c1106400807c0da7c0b00c1106400807c7c0340b00cb306400807c0d02c0301c19000ee807c0db0c0b00c1106400807c0d02c030442100158807d740100b00c11064008
  | 8, 4, 8 => 0x7c0d00c11064211f40082881f0340b00c110d40080000402c03044190002f70340b00f1e044191b000807c0d02c03044192f40080340b00c110670e1b000807c0d02c0f044191040080601f0340b00c111a00080001807c0d02c0304419707c0d02c03045160180080001f0340b00c112fc0070001f0340b00c112f800707c0d02c0301c1901800807c0d02c0383c110640080001f03549044191f400707d8e0340b00c11064008
  | 8, 4, 9 => 0x1f0340b00c190040070340b1c003044191b000872c1f0340b2601106400807c0d6340b00c4b06400807c0d1bc0b00c1106400807ecf0340b00c1106400807c0d02ced00c11064008000c302c03044191b000707c0d02c0301c190002f807c0b00c5c0441916000807c0d02c0304419b3800807c0d02c03044210f400807d2402c6600c1106400807c0d4900b00c110180084301f03403044191f400807c0d02c03044691a0008
  | 8, 4, 10 => 0x1f0352800c1106400707c0d02c0f0458406400807c0402c03044191a000807c0d02c0304419003ee807c0d02fed00c1106400807c7c0344c00c110640080601f035d102c0304419807c0d02c03044060a000807c0d02d9700c111a400807c0d02c030465b06400807dda0340b0441914400807c0d02c03044683640080601f0340b00c110655886c01f0340b00c1106400807c0d02c03045160640080001f02c03044192b8007
  | 8, 4, 11 => 0x7d850340b00c1101800807c0d02ceb044191440081f00d02c03044191b0008fbc1f0340b00c1106400807c0d02c0f04419144008000cc0340b00c1108400707c0d02c0304468d08008000620340b00c110642f707c0d02d3000c190380082881f2480b00c1106400807c0d02c03044190b80080340b00c110646ccd800807c0d4900b00c1106400807d740340b00c550640081881f0340b03c110640081881f1800b00c11064008
  | 8, 4, 12 => 0x7c0d02c1106451b2000807c0d02c110645100024807c0d02d9700c7e06400807c0d02c0304419003f0807c0d02c030440616400807c0d4c003044191f400807c0d02c031700706400807c0d02c03044060001c80000d02c11064511b000707c0d4900b4d4110640080001f0340f0440706400707dbb0100b00c1106400807dda02c030441916000807c0d02c03044190a000807c0d00c110647d78400807c0402d9700c11064008
  | 8, 4, 13 => 0x1f0340b00c1136000707d850340b00c1106400807c0d02c0350c1106400807c0d02c0f0441902400807c0b00ceb0441916000807c0b00c0f0441916000807c0d02c1101c191440082881f0340b0b0110640084301f0340b00c110840080340b60c03044191b00080001f0340318c1106400707c0d00c110647d88c00807c0d9b00b00c11064008b941f0340b00c110640080001f0100b00c1101800707c0d02f6000c11064008
  | 8, 4, 14 => 0x7c0b00c110645800024807c0d02c0304419002f1807c0d02c03044190025380001f1f00b00c110641c70001f035d100c110180070340b25003044191b00080340402c031b81106400872c1f0340b0441914400807c0d6040b00c1106400807c0d02c03044191640080000b00c11064581b00070358d02c03044191b000807c0d02c03044190001c80001f0340b00c113640070001f0340b03c1903800707c0d02c03044193a8008
  | 8, 4, 15 => 0x7c0d02c2a00c1106400807c0d02c0f044a40640080340b00c11064061b000807c0b00c1101c191600080001f0340f044191f400707c0d02c030646903800807c0d02cdb00c1106400807dda0340b00c070640080001f0340b00c7e06400707c0d02c0304419b1c0080001f0340b00c3a0640070340b00c110646c000ee807c0d02c03044411a000807c0d4900b00c110642480001f0100b00c110640070601f0340b00c19038008
  | 8, 5, 0 => 0x7c0d02d3000c1108400807d6a0340b00c1106400807c0d02c033ac070640080001f0340b00cf706400707c0402c030441900158807c0d00c11064691f400807c0d02c11064511f400807c0d02c0303c0706400807c0d02c03044190005a80610c07c0d02c030441981881f0340b234110640080601f0340b00c1106421872c1f02c030441916000807c0d02c11064515b800807c0d02c03044190000580601f03403044191f4008
  | 8, 5, 1 => 0x9881f03403044191f400807c0d9fc0b00c1106400807c0dfc40b00c1106400807c0d00c11360191f400807c0d02c0301c1900024807c0d02c0f73811064008b001f0340b00c110640081881f0340b00c111a00080000d02c0301c191b000707c0d02ed900c1106400807c0d02c11064510008a807c0d02c03045841a000807c047440b00c1106400807cc30340b00c110640080340b00c110646c0002f83301f0340b04419144008
  | 8, 5, 2 => 0x72c1f0340b00c0706400807c0d0100b03c1106400807c0b00c11064580008a85541f0340b00c110180080340b00c11528191b00083301f02c030441916000807c0d5040b0441914400807c0b00c110647d1600080001f0340b00c5506400707c0d02d3004419001588d781f0340b00c110640080000d2640b00c1106400707c0d02d97044191a400807c0d02c030446814400807c0dfc80b00c1106400807c0d02c0304419070248
  | 8, 5, 3 => 0x601f0340b00c1108400807c0d02c0304419efc00807c0d02f4300c1106400807c0d02c03044091a00082881f0340b03c1106400807c0d02c6e04419144008a4c1f0340b00c1106400807c0d02c030440616000807c0d02c03fcc110640080340b00c5c044191b00080601f0340b4c0030441980001f0340b03c1108400707c0dbb00b00c110640080001f1bc0b00c1106400707c0d02c03044190039c807e300340b00c11084008
  | 8, 5, 4 => 0x7c0d02c03064410380080001f0340b00c7506400707c0d02c03044061b000807c0d02c03044211a400807c0d02c03044688800081881f0345f00c110640085541f0340b00c1106400807c0d4900b00c1119000807c0dc300b00c1106400807d4102c030441916000807c0d02c030441954c00807c0d02ff500c1106400807d740340b00c1116c00807c0d02c0304419003f4807c0d02c033ac190008a80001f0340b00c68038007
  | 8, 5, 5 => 0x7ff70340b00c1106400807c0b00c6e0441916000807c0d02c030640e30000807c0d02c03044191600081881f0340b00c6b06400807c0d02c030441909c0083301f0340b00c070640080001f03403044681f400707c0402c03044190d00087f81f0340b00c1106400807c0d02c0301c191f400807c0d02c03044a10180080340b1c003044190002f807c0d02c030446841c00807c0d02c0373819024008fd81f0340b00c11064008
  | 8, 5, 6 => 0x7c0d02e9b00c1106400807c0d02c03044198980084301f0100b00c1106400807c0d02c03044191b000807c0402c03044190840080001807c0d02c0f04419707c0d02c0f0441903800807c0d02c11064690015887680d02c03044191b000807c0d02c0304419c3400807c0d00c11064411f400807dda02c9400c1106400807d8e0340b03c1106400807c0d02c030441401800807c0d02c030442105400807d740340b04419144008
  | 8, 5, 7 => 0xfe01f0340b00c11064008bcc1f0340b00c110640080000402c031b81106400707c0d02c030640e14400807c0d02c030454a1b00080340b00ceb044191b000807d7402c030441916000807e3b0340b00c110640080340b00c0f044191b00080601f0340b00c1106469807c0d02c030440613c00807c7f0340b00c1101800807c0d02c03738111a00089541f0340b00c110640081881f0340b00c1903800807c0d5040b00c07064008
  | 8, 5, 8 => 0x7c0d4900b03c1106400807c0d02c7000c110180080001f0340b00c1141c00707c0d02c033dc110640080001f0340b2601106400707c0d02c0304419e3c0080340b00c110646c00024807c0d02c031b8070640080001f0340b00c6d0640071881f03403044191f400807c0d02c030455f06400807c0d02c030640ef9c00807c0d00c11610191f400807c0d02c0f04516064008
  | 9, 0, 0 => 0xd02c03044191b000707c0d02c033ac1106400807c0d02c0303c1106400807dda0340b00c1106400807c0d02c03170110640080001f0340b00c0706400707c0d02c03044190002f807c0d02c030441901800807c0d02c0304419000ee807c0d02c9400c110640080001f02c030441916000707c0d6340b00c1106400807c0d02d8300c110640080001f0340b0441914400707c7c0340b00c1106400807c0d02c7000c11064008
  | 9, 0, 1 => 0x7c0d02c030441908400807c0d7440b00c1106400807c0d02c03044190015880001f0340b00c110640070001f0340b00c1101800707c0d02d9700c1106400807c0d02c03044191a000807d740340b00c1106400807c0d02c031b81106400807c0d5040b00c1106400807c0d02c03044190008a83301f0340b00c1106400807c0d02c03044191f400872c1f0340b00c1106400807c0d02c030440706400807c0d02c0304419000248
  | 9, 0, 2 => 0x1f0340b00c1108400707c0d0100b00c1106400807c0d02c03738110640080001f03403044191f40070001f0340b00c1903800707c0d02c030441902400807c0d02c03044191440081881f0340b00c1106400807c0d02c030458406400807c0d02c03044191040080001f0340b00c111a000707c0d02c03044191a40080601f0340b00c110640080001f0340b03c1106400707c0d02d3000c110640084301f0340b00c11064008
  | 9, 0, 3 => 0x7c0d02c030441406400807c0d02c03044a106400807c0d02c03044191b000807c0d02c03044191600085541f0340b00c110640080001f0100b00c1106400707c0d02c03044190001c807d850340b00c1106400807c0d4900b00c1106400807c0d02c03045160640080001807c0d02c0304419707c0d02c030441903800807d8e0340b00c110640082881f0340b00c11064008
  | 10, 0, 0 => 0x1f0340b00c11064007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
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
  | 0, 0 => 0x1e000078000ccc00073dc6600199001a00e001beefffff879e60f000000000000000000003ffffe000e03f8781f873f03f07dec6600000000000e001b80e1ffff87fff333fff8c23fffffffffffc00000000
  | 0, 1 => 0xe00007800070f00007def870e7e1867c0cf1c6308000007ffff80fffff81f06600000000000e001b80ffc007fe007cffc007ffc00fc0007800f00f81f7318304061840a0030c6398000019900003ffffe06c
  | 0, 2 => 0x1833400000000036c6e007e0001e000333e001ff71830400000000030c620000f00007800f00e01c7318334061840a0036c6f98000000000003ff0000001e3c6079e60fcc38e73dc66cd400000000e001b80
  | 0, 3 => 0xfffff8000000ffffffe0380001e0001c3c00000781980066400680380001b000001ffffe0000000000e67ffffffffffc7ff91ff80f00007800fc0e01f7319b35665956a03b6d6fb8000000000003ffffffff
  | 0, 4 => 0x19b35665950003b6d6fb06600018000200e001be619b04061840a03b0c6f9bff001ff801f0000000001e000078000ccc00001d380001e0001c3c0fc1f7b19b35000000003b6d6e0380fe00000003c0fc1f73
  | 0, 5 => 0xfffff80000000000000007fffe1fffe3c3fffe084198006640000038006fb380fe0007800fc0fc1f73fe000078000cfc0007fdff8001fe001f3f0001fff198000000000fffffee000000199000000e00006c
  | 0, 6 => 0xfffff878000c000000003800000000003c0001f7319b35061840a03b6d6f9bfffffffffffc00001fff19b30000000003b606e007e0001e000300e001b80e00007800070f00007c006600199001a00e001b80
  | 0, 7 => 0xffc007fe007c000000003e6001e0001c3ce001ffb003300000000003606c0066cd400000000edb5b80000006659500fffff81b078f181e7983f30001cf71e000078000ccc0007fdc78c101e0003330c31cf7
  | 0, 8 => 0x183c4001e003c038c73cfff001ff801f3ff0000000000000000000000000039932bffffffff124a47f1e000078000ccc38e73dc66cd40000003fffffb8000000665950003b6d01b0000000000003ff000000
  | 0, 9 => 0x6000060000006dab80cc1e0001c3c0d81f7be03c0781e073f03807defff001ff801f3ff00007c1e3c0079e00fcc38073dc66c1000000000ec31b8019b35060000803b6d6f98780001e0003330001c80
  | 0, 10 => 0x3f0601f063c03e07dec78f181e7983c00c318e6003c0079e603cc38e71df800000000003ffffff00000000780000fffff81d380001e0001c3f0001f7b1fc0787e078c0fc0f821060000180002300001cf7
  | 0, 11 => 0xffc007fe007cffc007e0380001e0001c000001b6a19b35001800203b6d6f8800001e07e003c0fc007800330665956203b6d6dbb80fe1fffffcc00000000e67ff99bff97fc7ff9047ffffe00001fc00001f83
  | 0, 12 => 0x1e039878198ccc071f3dc00001ffffe03ff00007cfffff8000000ffc007e0066cd599655a80e001bee1f80067c006ccf8007fffffffffffffffffffff80ffc007fe007c038006fb800001ffffe03ffffe000
  | 0, 13 => 0x781f800fffff81e380fe00000003c0fc1f001e3c6001e003cc38e73cc00001ffffffc0000007f1e3c6079e60fcc38e720380fe1e07e1cfc0fc0078003306019062003606dab9932a669aa57f124a411
  | 0, 14 => 0xe00007800070f03f07dec7e0019f001b00e001bee1e3c6078000ccc38e73dc78f181e7983f30e39cf7ffc007fe007cffc007fffff0001e00033ff001ff71e3c6078000fcc00073dfff0000000003ff001f80
  | 0, 15 => 0x198007ffffe8fffffeff860f10187902f00e31cf7003ff801ff83003ff8003ffffffffffffffffe07c1e304079840ecc30c73dc66cd580641880edb5bea18334661946a0036c6fb866cd599654000edb5b80
  | 1, 0 => 0x3ff801ff83fffffffffff001ffffff0000000001e000079e60fcc00073df9932be79efd7f124a4191e0000000000cc00073cc6600180001800e001bea180006600068000006fbbfffffe07e1cc00000000
  | 1, 1 => 0xfffffffe007c000000003ff001e0001c3ff001f80e03f8781f873f03f07c006600199655a00e001beefffff8000000cc38e720078f181e7983c000000001e000078000c00000639b80cc1e0641cbc0d81f7b
  | 1, 2 => 0xe1cfbf867bf133cf38c23ffffe00000000e001b80067ff81bff870c7ff800000001ff80003ff00007c19800665956803b6d6fb8000001e79803ffffe0741fff807ff80f0fff0021066ffe00000000efffb80
  | 1, 3 => 0xfffff8000000000007e0078f181e7983f30e38000ffc00001ff83ffc007e0066cc199641a80ed81bee000007fe0000ffc0001f066001ff801a00e001beefffff8000000fffff800380fe1e0001c3c0fc1f7b
  | 1, 4 => 0x19b35064050803b6d6e1066cd400000000edb4000fe3c67f9e67ffc38e7ffc00000000000300001c73fffff801e003000000003ffffe1e7983ffffffff71e3c60000000cc38e720066cd5fffffa800000000
  | 1, 5 => 0xffc007fe007c038006e0000001ffffe000edb406cfe3fe0000000fc3fe7e0060f00187802f00e01cf719800665956a038006fbbff001e0001c3ff001ffb000007fffffffffffffffe0001f8001e3c0001fff
  | 1, 6 => 0x1e3c0079e00fcc00073dc66001ff801f00e001bff1e3c0001e003cc38073cffffff99001a3ffffffee1e3c6079e60fcc38e01d066cd599655a80edb406cffffffffffffffc007e0380fe00000003ffffff00
  | 1, 7 => 0x19b04665846a03b0c6fb866cd599655a80edb5b80003fffffffff003ff81ff99cd466e545bf1db4411e00007fffff0000000000000001e0000330001c77e00000000000f00007c0060c10186102b00c31cf7
  | 1, 8 => 0x18330661906a003606fb878fd81e7983f30fb9ff71e300079800ecc30073dfff0001e00033ff001f80000007fffffffffff81fc19ccb86e4b9831d8bb6affc000000000ffffffe0387001e1801c0cf000308
  | 1, 9 => 0x1fbf7079e60f03b6d6e007ef199f799bc0e001bee1fbf7000000003b6d6e03fffff99655abffffffee198cae646ae903892efbbe6001f9001e3ce001fffe00007fffff0ffffffdfc00001e000003c0000078
  | 1, 10 => 0x198007ffffff038006ffc7f01fe07e1cc3f03e0fb19b35001950203b6d6e0000001ffffe0000001f831e3c6079e60f00000639bfffffe0001c3fffffffb1e000078000ccc38e73dc7e001ff801b00e001bee
  | 1, 11 => 0x330665950003b6d6db0780019e001b330001fffe00007800070fc0007fffff33e7f9be77ff27e495ffc007fe0000ffc007ff380001e07e1c3c0fc1f7be640019a0014fc400104466fff997ffac0efffbee
  | 1, 12 => 0x19b35665956a03b606fb866001fffffa00e001bee000007fe0000fffff81f066cd580001800edb5bea1e000079e60ccc38e73dc00001ffffe000e00006c18304661846a0030c6fb878c101e6103b30001cf7
  | 1, 13 => 0xe03f8781f873003606da866cd599655a800000000f9bf87e5f87bf3bf07ffc66cd400000000edb5beeffffffffffffcc38e73dfffffe00000000edb5b801fbc667de66fcfb8e7ffc600001800020000018e6
  | 1, 14 => 0x1e3ff879ff8fcc3fff3df80fe1e07e1cc00001b6ae00007800070ffc007dec00cc00000003fffffb00003ff801ff83ffc007fff80fe01f81e33c0fc1f04ffc007fe007c0380001b078f181e7983c00c31880
  | 1, 15 => 0x3c0079e003cc38071dc66c1199611a80e001bee19b357ffff8003b6d6e000000000000000edb4000000006640060038006dbb80001ff801c3ff00007ce03f8781f873003606c0066cd599000000edb5bec
  | 2, 0 => 0xe64ca8000000fc492900000f01807818f00e01f7b000007ffffffffffffe038001fe001fc3c003ff7b1e000079e60ccc00073dc00fffe1fffcc00ffe00819b350000000fffff80006601599015a00e035bee
  | 2, 1 => 0x1fc3f87e1f8c0fc7f821066cd4669aa540edb5b91e00007e40070f38007dfffffffffffe03fffffffc00000665956003b6d6dbb99ffe0000003f1ffe400ffc000000000ffc007e000000000000000edb4000
  | 2, 2 => 0xcc38e0003fffffffffffc0edb5beefffc60000000fff8e7e007efdd9f7ddbc0000000019b356640068038006fbb80fe1e07e1cc00000000e7c3bf9e1bf43fc738c23fffffe0001c000000000
  | 2, 3 => 0x1e0c2078620dcc08273dfffffe1e00033fffffff7e03007818072f03007defffffe00001fc00ffff83e00007819070f03607dec66cd418610000edb5be4e03f8781f873fc3fe7dec78f181e7983ffffffcf7
  | 2, 4 => 0x1fbf7079e60fcc38e73dc00001800018300001f7bffffffffff80000007ff3ffffffffffffff001fff003c0061e403c038c71dc6600000000000edb5b80000007800000fffff81e3ffffe0000003fffc1f80
  | 2, 5 => 0xe1c39879e670cc38e0dd0780001e6103330c31cf719b35665950003b6d01b3ffffe0000003ff000000ffffffffffff038006fb86600199001a000000000003ff8000003fffffffff80001ff801c3ff001f7f
  | 2, 6 => 0xe07ff983ff93307ff8003ffffffffffffffffe000e03f8781f873f00007defe6ff5e07e1cfceff5ffb1fbf7000000003b6d6e0000001ffffffc00ffe07f19b35665956a0380001b3f8ff9fe7f9fff0ff9fff
  | 2, 7 => 0xe64cf99a6f95fc49f904780fe1e07e1cfc0fc0000000000000000fffff81f380fe1e07e1cfc0fc1f7b19bff801ff8303bffee0066cd599001a80e001bee1e006078060ccc00e73dc6600199654000edb5bec
  | 2, 8 => 0x7ffffff800fffffe669abfc00001f9319b35665956afc4929044000019965403ffffe000fffffffffffff00007def80001e0001c000000000fffc67ffe67ffff8e7fff9932bffffffc0000047f
  | 2, 9 => 0xf9b357e5957af3b6d7fff870ffe187fc0cf1fe308e64fb99a7b95fc4f39044000001861003ffffe06419b30665906a038006fb866cd5ffffffc0edb5bffe03fff81fff3f03fffdec7f01fe07e033c0fc00f8
  | 2, 10 => 0xe64cae65956afc49291b866cd4669ababf124bb92ffffff81f873fffffffec00fc1807c18c00d81b6a19b35664006803b6d6fbbff001ff80033ff001fffe0000781f873f00007dec00cc1806418b00d81f7b
  | 2, 11 => 0x19b357ffffea03b6d6fbbfffffffffe3c0000000019b30601906203b606fa800ffe007fe0c00ffe07f1e3c6079e60ffc3fe73dc7f33e1f9be343f27e084fffff8000000f03f07c0380fe1e07e1cc00000000
  | 2, 12 => 0x7ffff80ffc000003870e7e1867c0cfffe30819b30664006803b606fb800001e1867c3ffffffff00000001ff83fffffffff80001e07e1c3c0001f7bfffff801ffff003fffe0c78f001e0003330e01cf7
  | 2, 13 => 0x1e3c6079e60f33c718c207f0001f800303f000084ffc0f9fe0f9c3fc1f8213e6001f9001e00e001bee1e3c6079e60fcc00001d380fe1e07e1cfffffff7b000000000000f03f0000007f0601f860f0fe07c73
  | 2, 14 => 0x198006640068c38007ffc66cd599654280edb5beee64ca99a6afffc492904f80fe1fffffcfffffff7fffc000000000ffc007fcf80321e01a1c7c0241f7b1fc0787e078cf03f07defe6334791b467ce274495
  | 2, 15 => 0x19b35601900003b6d6fa078f19e1867c330e39c881fc07ffe1ffc0fc0f823381ffe60ffe4ff1ffe411f870c9e38c9a3071ce398780001e7803330e01cf700000665950003b6d01b3ff001ff801f000ffe000
  | 3, 0 => 0xe64ca99a6a95fc7ff904466cd418610280edb5b801e3c67ffff8fffffff3fc000001e7980330e38074fffffffffffff03f07dec78f18000000330e39cf3fffc6079e60ffff8e7fdc7efdc1e7983f3efbdff7
  | 3, 1 => 0xffc007fe007cffffffffc66cd5fffffabfffffbfeffff87fff87fffff07ffc66cd599655a80e001b80ffff80000000ffff07e03ff000007fff000ffff8300330000000003b6d6c0000001800018000001b6a
  | 3, 2 => 0xf9bfd7e5fd7bf3bfd7fff9f32e679ae57ff24e4111e3c6079e60fcc38073df80fe1e07e1cc3f03e084003c0001e003cc38e71cc00001ffffe03fffc007cffffffffffffffc0001f007ffe01ffe0c0fffe000
  | 3, 3 => 0xfffff80000000000001fc00cc199641880ed81b6e19800665906803b606fb8000001e7980330e39c77e03f8781f803f03f07def80cc1e0641c800d81b6a1e3c6079e60fcc0007203ffffe1e7983f30e39cf7
  | 3, 4 => 0x183c4061e40b0030c639800fffff8000fff00007ce64ca99a6a9503b6d6fbb80fe01f81fcc3f03ff07ffffffffffff03b6d6e0066cd4000000000000000fff357fe007cfff6d7fff80cc1e0641cbc0001f7b
  | 3, 5 => 0xe64007fe007cfc40011ffffffe00001ffffffe07cfe3fe079e60ffc3fe7fdc66c0199601a80ec01bee000006019000fffff81a000ffe007fe0c00ffff83e03f8001e003f03f07c0000fffff801f000ffe07f
  | 3, 6 => 0x19bf5665f56bc3bed7ffc7ecd59f655bb3edb5fffe64cae65951503b6d11b79932bffffffff124a47ffffff99a6afffc492fe4c78f181e0003330001cf71e304079840e0030c639bffffe00001ffffffffff
  | 3, 7 => 0x1fc0787e078c0380d021380f01e0001c3c0e01f7b003fffffff83fffff81f000000007fe0000ffe00019b35665956afffffefb8000001e79803ffffe000ffffffffffffcc00073dc00001ffffe03ffffe47d
  | 3, 8 => 0xe1c39f8619f0038610c2000001ffffe000000007cfff357fffffe0000000006600199001a00edb5bee19b35665956a03b6d63b800000669aa03ffffe0101fc0787e078cffc9f9257ff001ffffff3ff001fff
  | 3, 9 => 0xe03f8781f870f03f07dec7efdd9f7ddbf3efbdffffffffe65956affffffe0066cd59fe5fb80edb5beefffffffe007cfffffffffffffe0000003ffffff83fe7ce9fbee9ffc79ef3dc18308061881730208411
  | 3, 10 => 0xe64c819a6815fc4901047ffffe000003c00001f831fbf767df76f03b6d6fb878f181e7983f30e39cffffc007fe007ccc00073dc00001ffffe000edb4000fff357ff957efff6d7ffc66cd5ffe55f80edb5bff
  | 3, 11 => 0xfff357ff957effc007ffc0000199655a80000006e19b35665956803b6d6fbb80fe1e07e1cfc0fc1b7a1fc0787e078cfffffffffff001ffffff3fffffffffffffffe007cffc007fffffffe000003fffffff83
  | 3, 12 => 0x1e3c6000000f00000720ffffffffffe3fffffffff1fc0787e078c0fc0f820066cd5f97f5a80edb5beeffccaffe6afdffc92fffc00001ffffff3ffffe07f003f8001f803003f0000000ffe007fe0c00db4000
  | 3, 13 => 0x1e0007ffff8cffffff3ff80fe1e07e1cfc0fc1f78e00007f80070fc0007dffffffe186102bffffffe6ffc07ffe007cffc007ffffff180000003ffffff80e00007800070ffc007fffffffe1e799ff30e39ff7
  | 3, 14 => 0x1ffff801ff8f003ff8203ffffffffffcc00000000fffff8000000ffffffe47ff00199001a3ff001fee1ffc787fe78fcff8ff3dc780181e0183030038084e03f87ffff80ffffffdf078f180000003fffffc80
  | 3, 15 => 0xfffff8000000ffffffe03fffffe07e1cfffffff801e3fe079fe0fcc3fe73dfffffe007fffc00001f83000007e5fd00fffff81f0000000000003fffffffb000007ffff83fffff81f066fff997ffac0edb5bee
  | 4, 0 => 0xffffff81f87ff03f07fef80fe000001cc00001f0319b35665846a03b6d6fbb9932bffffe57f124a411fffffffffffff03f001e3ff001ff801f3ff001cfffffffffe007fffc007ffff8fe1fe7e1fff0fc1fff
  | 4, 1 => 0xf03f07def870e60000000cf1c63000640281a02840c402800380fe1e07e003c0fc1f78003ff801ff83fc7ff9047ff001fffffffff001ffff9bfd0000000f3bfd7e0000f00007800f30e39cf7
  | 4, 2 => 0x19800664006803b6d6fb87ff1e1ff9e3f30e39cf700330601906203b6d6fbbffffe00001f000001f83e03f87800073f00007defff001ff801f3ffffffff198007fe0068ffc006ffb80fe1e07e1cfffffffff
  | 4, 3 => 0x1fc0787e078c0fc0f801066cd599655abffffffff00000000000003b6d6fbbffffe1f81e33ffffff84fe7ce9fbee9ffc4929047800e1e1867c0cf1c6308fffc67ffe67fffc007fff80fe1807c18fc0fc1f7b
  | 4, 4 => 0xe64ca9806811fc4929047fffffffffffc0edb406c000000000000ffc007ffffe001ff001f3fe001fff003c6001e6030038e000380fffe07ffcfc0fc1f7be64cafffff95fffff91f400000669aa03f124a010
  | 4, 5 => 0x33500195020036d000000000000000000ffe000fffff8000000fffffffffffffff97f5ec00000000ffc007fe007cf00007dec00001fffe003fffc007ce03f8781f873f00007c03810226082240c1042000
  | 4, 6 => 0x19bffe65956a03bffefbb9932a6680053f124a411000007ffffff000007fff9932a000005400000401e0330781f872f03f07dec66cd5997ffa80efffbee000007ffffff00000000066cd5ffffe03fffffbfc
  | 4, 7 => 0x3ff8000000003ff800078f181e7983ff0ff9fffe03fd781fd73f03fd7defff01fff81ff3ff03ffffe03f87fffff3fffff81f39932a66ffe5ff124a41119b30665956a03b6d6fbb9932a669aa57f1000411
  | 4, 8 => 0xe64ca8000015fc49290440700601806000f006000f98007fe0078ffc007ffc00cc1986518800db1b6e000007fffffffc49291fc78f181e7983f30e39ff7e03f80000000fffff8003ffffe669aa57ffffff91
  | 4, 9 => 0xe07f8f83f8f3f07f0fdec00ffe1fffe3c00ffe004000007ff9500fffff81f000001ffffffc0000007cf9bfd0000000ffffffe03f8ff80000003ffffff80003f8001ff83003ff800078fd99e7d9bf30fb9fff
  | 4, 10 => 0x19b35665956a03bffefb800001ffffe33ffffe07cfffff800007fffffffe0ffffffffffffff124a411e64ca99a6a9500000000066cd5fffffabffffe07c19b35665956a03b6d6fbb990000000003f1000400
  | 4, 11 => 0xfc4929047fffffffe55f800000000000007ffff80fffff81b000001fffe003ffffe07cfff357ff957e03b6d6fb87ff1e1e7983f30e39cf7e03f87800070f03f07c0066c1199655a80edb5bee
  | 4, 12 => 0x3307ffffe2fffffedfb870e600001c000000300ffff80000000ffffffe0000001ffffe03f0ff807c1e3ff879ff8fcc38e73dfffffe007fe0fffffff80e03f9f81f9f3f03f1fdec78f181e7fe3f30e39cf7
  | 4, 13 => 0x3fe001fe03003fe000000cc180641880edb5b6affc007f8007cffc007fffff001ffe55f3ffdb5fffffffff81f800fffffffe3ff001ff801f3ff24bfff000007ffff80fffff81e3ff001ff801c3ff001fff
  | 4, 14 => 0x7ffffff0000001bbffffe00001fc00001b8219b357e79dfa03b6d6fb800001ffffe03ffffe0741ff37e7f97ee03b6d6fb878ffe1e7983f30fffcf71ff37e65956e03b6d6fbb87001e1867c0cf1c6308
  | 4, 15 => 0xfff307ff907efff607ffc79f1a1ef9a3f31e3bcf719b35665956a03b6d6f9bffffe1e7983fffffff80ffc007fe007ccf8007ffc000000000000cf1c6308ffff87fe007cffff07fff80fe1f97f5cfceff5f7f
  | 5, 0 => 0xffc007fffffcfffff81f380fc1e07c1cfc0f81f7bfffffe65956a03b6d6fbbffffe0000003ffe39f8019b35665956a03b6d6db87efddfffffbc00000000fffffe7df76f00000000066cd580641880edb5b80
  | 5, 1 => 0xffc00000007c000007e0f80fe1e1fe7cfc0fc1f7bffc08ffe08fcffc10fffc7f0141f814303f03408419b35665956a03b6d0000000019f7dc03ffffe07c19b35000006a03b6d6e0b80fe1e07e1cfc0fc1f7b
  | 5, 2 => 0x1fc00cc199655880edb406ce03f87819072f03f07defffffffffffffc0fc1f00fffff801e003fffffffcc00001ffffe03ffffe07c1e3c6079e60fcc3fff3dc66fdd997ddac0efbdbee
  | 5, 3 => 0xffffffffffffffff07fffffffe00001fc00001f8319b35665956a03b6d7fbc78ffe1e7983f30e39cf71e0007fe000cffc0073fc7f01fffffffc3f03e0ff19b3567df76f03b6d6fffff001ff801f3ff001bfe
  | 5, 4 => 0xe03f8000000000000000066fff99655ac0edb5beeffc000000000fffff8003fffffe1867fc00001f8be04089820890fc49290447f0001f81e303f03e0841fc0787e078c0fc00021000ff4007f40c00ff4000
  | 5, 5 => 0xffffffffffff000000003870e7e1867c0cf1c6008fffff8000000fffffee039932a669aa03f124a4101ffff87e078f0fc0f82107f01e0000030000000801e3f7079f70fcc3ef73df80001e07e1c3c0fc0078
  | 5, 6 => 0x19800665956803b6d01b39932a7f9be77f124a415000007fffff3fffff81ff870e7e1867c0cf000308ffc007fe007cfc0007fff80fe1e07ffcfc0fc1f7bfffff8000073000007e0fffffe00001fff124bf93
  | 5, 7 => 0x1e000fffff81c3fffffffffffc00000000fffff8000003ffffffe0380fe1e07e1cfc0fc1f7be03fff81f873f03fffdefe6ff5f97f5ec0edb5bee000007fffff0fffff81f07e001ff801b3ff001fff
  | 5, 8 => 0xffffffffffff003606da800ffe007980c00ffe00019bfffffffff03bffeffc00001ffffe03ffffffff000000000000fffff81f3ff01fff81ff3ff001ffffffff800006a000007e0bfffff806418bffffffea
  | 5, 9 => 0xffffffffff80fffff81f000001e07e1cc0000007be1c31786117033c610c2066cd199651a80edb1beee03f8781fff3f03fffdeffff19ffffffc000000001ff37e7f97ee0ff6fefb86601419014200e034084
  | 5, 10 => 0x7ffff80fffff81f3ff0019f001b3ff001fff000007fe0000fffff800066cdf9965fa80edbfbeee03f8781f873f03fffdec66cd5ffe55a80edb5beee03fff81f873f03f07dec7f01e1e018303f03e084
  | 5, 11 => 0x7ffff80fff6d01f07f01e1f800303f03e084000007ffffeafffff81f878f181e7fe3f30fffcf700000001ff80fffff800066cd599655a80edb5bece03f87fffff3f03f07dec66cd599655a80edb5bee
  | 5, 12 => 0x7f9fe00fffff81f0000001f81e3000000004fffff879e600fffffffd3ffcd5ffe55f800000000e64ca99a6a95fc492fe4ff8001ff801f3ff001fff003f0781f863f03f07def80f01e07e1cfc0fc1f7b
  | 5, 13 => 0xfffffffdffffffffffffc00000004fffff800007f000007fffff001fffe1f3fffc1fff000007ffff80cfbef01f07f01e1f81e303f03e0ffffffffffffff00000002000001ffffe03ffffe07f
  | 5, 14 => 0xfffffffff87f000000003fffffff801f3ffffff8018334665956a03b6d6fb87f01e1f81e303fffe084fffffe659500fffffffb0000001f81e03ffffe004ffc00000000000000000380fe1e07e1cff1fcbf7b
  | 5, 15 => 0x398001980000718003ff001ff801f3ff001ff71fbf70000000ffffffe007f0181f818303f038084000007ffffff0000001fffffff99655a8000000001fc0787e078c0fc0ffe1f870e7e1801c0cf1c6308
  | 6, 0 => 0xfffff87e07ff0fc0ffe1fffffe0000003ffffff00e18397841970338710c2000ffe007e00c00ffe00019b35665906a03b6d6fbb99ffe669aa5ff124a411ffccf99a6a9dfc492924466cd5fffffa80edb5bfe
  | 6, 1 => 0x3ff8000003000000003fffffffffffc0000007f000007fe007c0000001ffffcd40000003ffdb5f8019bfd665fd6b03bfd6fb878f181ff9e3f30e39cf71fc07fffff8cfffff83f0000001f81e003f03e004
  | 6, 2 => 0xfffff8000000cfbef7e0078f181e7983ff1e7bcf71fbf7665956f03b6d7fbf9932a669aa57f124a47f000007fffffc0000001ffffffe0000057ffffff81e64c219a6215fc482104466cd5f97f5ec0edb5bff
  | 6, 3 => 0x19b35665956a03b0c6fb878f19fffffff30e39cffffff87ffffff000000003fffff99655fc0edb5fef19b35000006a000006e0bfffffffffffc00ffe000003ff801ff8300000000000000669aa5400000011
  | 6, 4 => 0xfffff8000000fff6d7e007efdc00000033efbdf801fc07fffffff0000003ffffffe0000003fffffc80000007fffffffffff81f3ff001ff801f3ff001ffffffff8000000ffffffe03ff001ff801f3ff001f7f
  | 6, 5 => 0xe03f87800070f00007dec0001e0001e000003e000e03f8781f873c03e07defff001ff801f3ff001fffe0000781e070f03807dec66cd599655a80edb5beafffff8000000f3bfd7e0000001ffffe3fffffe07f
  | 6, 6 => 0x1833460190620036c6fa8000001e7983c0000007719b35665957f03b6d6fbfffffe0000003f0ff9f80003fffffffff0000001fc66cd5ffffffc0edb5bee1f80707c070c0f80f0213ffcd40000003ffffff80
  | 6, 7 => 0xfffff800000003b6d000380fe1e07e1cfc0fc1f7ffffff800000cffffffe03fffffffffe0000000000e64ca99a6a95fc4929003fffffffffffc000000801fc07800000cffffffffc7f01e00000003f03e080
  | 6, 8 => 0x7ffe600fffff81f3ffffffe7f9fc0000000019b3de659dea03b7defbb80fe1e07e1cfc0fc1c7be67faf9bfaf7fc7f2fdef80320601a047c0240411000007ffff80fff8e01f3ffffffff99fc00000000
  | 6, 9 => 0xfc0f8213ff001ff801f3ff001feefff047ff847efff0c7ffffffffff80003fffffffc1e3ce879ee8fcc39ef3dffffffffffff000000000e64ca8186205fc492904400ffe007fe0c00ffe000
  | 6, 10 => 0x19b35664006803b6d6e03870e7e1867c0cf1c6300000000000000fffffffffff001ff801f3ff001ffc000007ffffea0000001f866c1199001a00ec31beee03f8781f8730036001a066cd599655a80edb5bee
  | 6, 11 => 0xffffffffff80ffffffe039932a669aa57ffffffff19b35665956a03b6d6ffffffe1e07e1cffffc1ffbe00c819a6a91fc492904780fe1e07e1cfc0fc1ffbf9bfd7fffffb00000000398328661a857f0248411
  | 6, 12 => 0x1fc0787fff8f0fc0f821380fe1e0781cfc0fc1f7be03fe781fe73f03fe7dec00001ffffe57ffffe07d0000078619f000000002078f181e7983fffffffff000000000000cc38e73df80fe1fffffffc0fc1f7f
  | 6, 13 => 0xffc007e40078ffc007ffc00000000000000001f83ffc007fe007cf38007ffc00000007fe0c00000000ffff87fff87fffc007ffc00001ffffe03c0fc007819f35e6795ea03f6defb800fdc007dc0c00fbc000
  | 6, 14 => 0xfffffffffffffe00001fc00001f80e03f87fff873ffff07dfc00ffe007fe0c00ffe000fffff87e07ff000007e1f80fe1e07e1cfc0000078e03f8781f873fc3fe7ffffffffe07e1cfc0fc1f7b
  | 6, 15 => 0xffc007ffff80ffffffff000001e07e003ffffe000fffc07ffe07ffff807fff80fe1e07e1cfc0fc1f73ffc007fe007cffc007fef870e1e1861c0cf1c0308000007ffff80f3bfd01f066cd599655880edb5bee
  | 7, 0 => 0x1e3c6079e60f0c00e0213ff007ff807f3ff007ffff83fc7e1fc7bf03fc7fffff001ff867f3ff001fff1e3c7879e78fcc38ff3dc66cd598651a80edb5bee0000007e078cffffffffc0032a001aa040024a000
  | 7, 1 => 0xffffffffffff0fc0f82107f01e1f81e3000000000e1c39f80187033c718c23f8001e0001c3f0001ffb000000000000ffffffdff80fe1e07e1cfc0e01f7bffc007fe07fcffc007ffc66cd400001a80edb5bee
  | 7, 2 => 0x7f00000000f80fe1e07e1cfc0d81f7be64ca99a6a95fc492804380fe1e07e1cfc0fc1f6ae03faf81faf3f03f2fdef99000669aa53f124a411000007fffff30000001fc66cd5997ffac0edb5bee
  | 7, 3 => 0x19800665846803b0c6fbbf8ff9ffffffc00000000ffffffffffff000007e0fffffe00001fc0000000019b35665956a0036c6fb87efddfffffbc0edb5beee03c0781e073f00007dec000000000003ffffff80
  | 7, 4 => 0xffffe7fffe7fffffe7ffc00001ffffe0330e380741fbf7665956acfbef7fb866cd599655a800c318e6e03f86019062f03f07da866cd5ffe55abffdb5bfef9bfd665956af3bfd7fbbff00bff80bf3ff00bfff
  | 7, 5 => 0x3c0781f803f03f071effff19ff801f3ffe39ffffffc67ffe67f000000003fff19ffffffffffffffffe3fe7f9fe7ff03f07deffffff9f7ddbfffffffffffffffffffffcc38e720078f199f7dc3f3efbdcff
  | 7, 6 => 0x1e3c67ffe60ffff8e73ffffcd5ffffffbffffffff000007fe0000000000003fffffffffffffffffbfeffffffffffffcfbef7ffc78f19ffffe3f30e39cf7000007f9fe00fc3fe01f3ffffffffffff00e01c73
  | 7, 7 => 0x786198033c718023fffddfffddfffffbdfff1e3c67ffff8f00000000380fe1e07e1cf00e01c7300330601906200000000380fe1fe7f9cff0ff9f7f000007ff9500fff6d01f066cd59f7ddab3efbdbfe
  | 7, 8 => 0xffffffffffffffffffffffeffdff7fdfffeffdfff1e3c67ffff8ffffff81f3ffffffffffffceff5fff0000067df700cfbef01f3ffffffff99ffffffffff018316041160038610c23ffffffffe1ffffffffff
  | 7, 9 => 0xffffffffffffcc38e01d078f19fe7f83ff0ff9cfffff35665956afff6d7fbbf8ff9fffffffffffffff00330781f862f03f06de800001806400000d80068ffffffffffeaffffffffbfffffffffffffffffffb
  | 7, 10 => 0xfffffffffffffffffffbbfffffffffffffffffcfffffffffffffffc3fe7ffc00001f97f403ceff407cffffffff957efffffffffffffff97f5effffffffffffffffffffffff6d7fff870e7e1867c000000000
  | 7, 11 => 0xfe3fe7f9fe7fcc38e73dfffffffffffffffe39ffffffffffffffcffffffffffff19fff99ff30e39cf7003c07ffff83ffffff1ffe6ff5f97f5ec0000000018304665950a03b6d63bbe6ff5fffffefffffffff
  | 7, 12 => 0xe00387801870300700c23fffe1fffe1ffc0fc1f7b183047ffff8afffffe3fbfffffffffffc00c318e61e3c67ffff80ffffff3f3fffe1fffffffffffffffffc007ffe67cfff8e7ffffffe1fffe1fc00000000
  | 7, 13 => 0xfffffff9fe7fffffffffff8ff9fe7f9fc00000000fe3fe781f873fc3fe7fec66cd599655a800d81b6affffffffffffffffffff07efddfffffbffffffffff9bfd7e5fd7bf03f07defffffffffffffffffff7f
  | 7, 14 => 0xfffffffffffffffffffffffffffffffcfffffffff19b357e5fd6af3bfd6ff800001e07e000000000001fbf767df76fcc38e73dc00001fff9803ffe3807cffffd7fffd7fffffd7ffc00001996540000000000
  | 7, 15 => 0x3fffffffffffffffffff7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5e1402f8a03fcc90473dce644199201a95e491beeffffffffffffaa6dbd94e55abf55d7e03ffffe9aceabf87a9f87ff13f07dece644111001015e491baca1ebfd075fc0336fb8c23fffffffffffea9b6f653
  | 0, 1 => 0xea9507a8a07ff11207dee870e74186700cd1c6308956affffff80fffffa7f2f7eff55d7f03fffffbacffd507fea07fffd247ffdaafc1aa7c1ff44f81f7b18304261842a44b0c639a55abfddf7e03ffffe9ec
  | 0, 2 => 0x38b34441144055b6c6eb1fe541bf281ff7e491fff18304041040044b0c629128f00aa780ff00e01c7338b34661946a55b6c6fba55abf55d7e03ffffe9ac5e3c62f9e63fccb8e73dce6cd511455015edb5bac
  | 0, 3 => 0xfffffd575fc0ffffffeb3aa541ea281ffc4481f7b39910664806a579246fba55abfffffe02a9b6e050c66efbbbffbfa86db914faaf41ea781ffc4e81f7b39b35665956a57b6d6fb8000000000001564909ac
  | 0, 4 => 0x39b35665954057b6d6fb0e644199201a95e491bee39b14665846a57b2c6fbbff541ffa81fea90016535e1402f8a03fcc90473dfaafe1ea7e1ffc4fc1f7b39b35445154057b6d6eb3aafe1ea7e1ffc4fc1f7b
  | 0, 5 => 0xfffffd575fc0aa6dbd80055abe15d7e003bb7e084399106648040579246fb3aafe1ea7e1ffc4fc1f7bfe9507f8a07ffd9247ffffa541fe281fff6491fffbdfbfd575fc0fffffeeb04400199200015e4909ec
  | 0, 6 => 0xffffffffffffaa6dbd94faa541ea281ffc4481f7b39b35665956a57b6d6fb9aa540aa281fc0000165339b30445104057b646eb1fe541bf281ff7e491fffea9507a8a07ff11207dece644199201a95e491bee
  | 0, 7 => 0xffffffffffffaa6dbd94fee541fb281ffde491fff28b304011040513606ca2f7eff55d7f03fffffbac956aff77df80fffffa7b178f18be798ff32e39cf77e9506f8a07fdd9247ffd78d10be690ff32c31cf7
  | 0, 8 => 0x5a3c42e9e43fc4b8c73dfff541ffa81ffff491fff956afd575f80aa6db80031932aeebaafea124a4535e3c62f9e63fccb8e73def7eff55d7f03fffffbac11225665950057b6d27b2550015580003ff4909ac
  | 0, 9 => 0x28910620806a511206dabaadc1ea6c1ffc4d81f7beabd07a9e07ff13a07defff541ffa81ffff491fff5e3c02f9e03fccb8473dce6c5111411015ecb1bac39b35665956a57b6d6fb978500be280ff32411cf7
  | 0, 10 => 0x6abf06a9f07fd13e07ded78f18be798ff32e39cf75e3c62f9e63fccb8e73dffffff55d7f03ffffffac956affffff80fffffa7f3fa541fe281fff6491fff1540785607800ec0f821168500ba280ff12411cf7
  | 0, 11 => 0xffd507fea07fffd247fffaa541ea281ffc4481f7b39b35665956a57b6d6fba00aa1ea7e003c4fc097839b35665956a57b6d6fbbfffffffffffea9b6f653c66ef99b7f95a86db9045aa54000001fc00001603
  | 0, 12 => 0x5e169af8b9bfcc955f3de55abfffffe03ffffe9fcfffffd575fc0ffffffeb0e6cd599655a95edb5bee7f9506fca07fdf9247fffffffffffffffffffffffffd507fea07fffd247ffe55abfffffe03ffffe9fc
  | 0, 13 => 0x956affffff80fffffa7f3aafe14056103c4fc1f285e3c62f9e63fccb8e73dc00000aa280fc000000535e3c62f9e63fccb8e73dfaafe1ea7e1ffc4fc1f7b28b30621906a513606dab1932a669aa56a124a411
  | 0, 14 => 0xea9507a8a07ff11207dedfe541bf281ff7e491fff5e3c62f9e63fccb8e73df7dfbfffffeffbbf7fcf7fffffffffffffffffffffff541ffa81ffff491fff5e1402f8a03fcc90473dfff5415580103ff491fac
  | 0, 15 => 0xbdfbffffffeafffffeff968f10ba790ff12e31cf7002af8015f80002db8003ffffffffffffffffffff5e3442f9a43fccb0c73dce6cd599655a95edb5bee38b34661946a55b6c6fb8e6cd599655015edb5bec
  | 1, 0 => 0x2af8015f8055bffa6b3fffffffffffea9b6f6535e1402f8a03fcc90473df1932a669aa56a124a4115e1402f8a03fcc90473dce644199201a95e491bee38910660806a559246fbbfffffffffffea9b6f653
  | 1, 1 => 0xffffffffffffaa6dbd94fff541ffa81ffff491fffeabf87a9f87ff13f07dece6cd599655a95edb5beefffffd575fc0eefdffa9178f18be798fe20a294535e1402f8a03fcc90473dfaadc1ea6c1ffc4d81f7b
  | 1, 2 => 0xa1cbbd065bc0334f38c23fffff55d7f03ffffffac046af8135f80086db800255001ffa8003ff4909fc39b35665956a57b6d6fba55abfffffe03ffffe9fc156a805758000eed40210e6eff1157f015efffbac
  | 1, 3 => 0x6a950000004000000580178f18be798ff32e39cf7ffd505560040ffd247eb0e6cc199641a95ed91bee956affffff80fffffa7f2f7441ffa81abff491bfefffffd575fc0ffffffeb3aafe1ea7e1ffc4fc1f7b
  | 1, 4 => 0x39b35445154057b6d6eb0e6cd511455015edb5bacfebd67f9e67ffdbae7ffd28500aa280ff00401c73ffffffffffffaa6dbd94fffffffffffffffffffff5e3c60514600ccb8e7292f7efffffffaaa9b6f252
  | 1, 5 => 0xffd507fea07fffd247ffe55abfffffe03ffffe9fcfebfe5515e40fdbfe7eb168f00ba780ff12e11cf739910664806a579246fbbff541ffa81ffff491fff000002a8a03f5592427ffea541fa281ffd6491fff
  | 1, 6 => 0x5e3c02f9e03fccb8473dce6441bb281fd5e491bff5e3c02f9e03fccb8473dffffffddf7fabffffffee5e3c62f9e63fccb8e73dce6cd599655a95edb5beeffffffffffffffffffffffffff55d7f03ffffffac
  | 1, 7 => 0x39b14665846a57b2c6fb8e6cd599655a95edb5bee002afaa9ffbf002db814f1999466cd456a1924411ffffffffffffaa6dbd94d78500be280ff32411cf7ea9505000040f11207ca168d10ba690ff12c31cf7
  | 1, 8 => 0x38b30661906a55b646fb9fafd9be7d9ff76fb9fff5e3402f9a03fccb0473dfff541ffa81ffff491fff956affffffbffffffa7fcb3ccb8ce4ba965d8bb6afffffd575fc0ffffffeb2870414180100cd080308
  | 1, 9 => 0x7fbf76fdf77fdfbef7ffdfef59bf799ff7eeb9fff7fbf74555740dfbef7eb3fffffddf7fabffffffee3999ae64caea579b6efbbee541fb281ffde491fffffffffffffffffffffffe00001ea28003c4480978
  | 1, 10 => 0x399106eca07f579246ffc5501ebfa9efc3b03e0d739b35445154057b6d6eb255abfffffe02a9b6e0505e3c62f9e63fccb8e73dfffffffffffffffffffff5e1402f8a03fcc90473dfff541ffa81ffff491fff
  | 1, 11 => 0x39b35665954057b6d6fb1fa541be281ff76491fffea9507a8a07ff59247fff5d33e779be56bb27e495ffd507fea040ffd247ff3aafe1ea7e1ffc4fc1f7bc644019a2015a84001044e6eff9977fa95efffbee
  | 1, 12 => 0x39b35665956a57b6d6fbaf7efffffffabfffffbfe956affffff80fffffa7f0e6cd599655a95edb5bee5e3c62f9e63fccb8e73de55abfffffe03ffffe9fc38b14661846a55b2c6fb978d10be690ff32c31cf7
  | 1, 13 => 0xeabf87a9f87ff13f07dece6cd599655a808925242fbbf87edf87ff7bf47ffce6cd511455015edb5bacffffffffffffeefdffbdffffff55d7f03ffffffac7fbd66fde67fdfbae7ffc6040098200a9124118e6
  | 1, 14 => 0x5e3efaf9ffbfccbdff3dfaafe1ea7e1ffc4fc1f7bffd507fea07fffd247ffef7eff55d7f03fffffbac002af8015f8055bffa6b3aafe14056103c4fc1f28ffd507fea07fffd247ffd78f18be798ff32e39cf7
  | 1, 15 => 0x5e3c02f9e03fccb8473dce6c5199611a95ecb1beebdfbffffffc0fffffeff04489511454015edb49ac39910664806a579246fbbff541ffa81ffff491fffeabf87a9f87ff13f07dece6cd599655015edb5bec
  | 2, 0 => 0xc64ca9124a80a84929001aaf41aa781ff44e81f7b000002a8a03f5592427ffaa55fea29fffc44aff7b5e3c62f9e63fccb8e73dc00abe0057e0000b6e000bdfbfd575fc0fffffeeb0e645599215a95e4b5bee
  | 2, 1 => 0x1542f8561f800ec5f8210e6cd5334d5555edb5bbdfb9507eca07ff79247fffffffffffff03fffffffc39b35665956a57b6d6fbb19bbe44d7e02a1b6e400fffffd575fc0ffffffeb255abf55d7e03ffffe9ac
  | 2, 2 => 0x142860514600ccb8e2293fffffffffffffffffffffffd65574640fffae7eb1fefddbf7ddfe28b2d65339b35665956a57b6d6fbbfffffffffffea9b6f653a5c3bd161bc03b4738c23fffffffffffea9b6f653
  | 2, 3 => 0x5e1c22f8e23fcc98673dfffffffffffffffffffffeab507a9a07ff13207dedaa54000001fc00001603eab707a9b07ff13607dece6cd599655015edb5becfebfe7f9fe7ffdbfe7fff7dfbfffffefffffffdff
  | 2, 4 => 0x7fbf76fdf77fcebcf7bddaa541aa281ff44481f7b6a9502a8a040000005943ffffffffffffffffffff5a3c42e9e43fc4b8c73dce6cd511455015edb5bac956affffff80fffffa7f3fffff55d7f03ffffffac
  | 2, 5 => 0x34a962f9e640ccb8e2bd178d10be690ff32c31cf739b35665954057b6d6fb3fffff55d7f03ffffffacffffffffffffffffffffce644199201a8080012420000000000005592426b3ff541ffa81ffff491fff
  | 2, 6 => 0x806af9035f80206db8003ffffffffffffffffffffeabf87a9f87ff13f07defeeff5fb7f5ffdeff5ffffffffd575fc0ffffffeb000000aa280fc0000005339b35665956a57b6d6fbbfaff9fe7f9fff6ff9fff
  | 2, 7 => 0xc64cf99a6f95a849b9047aafe1ea7e1ffc4fc1f7b956afd575f80fffffa6b3ffffffffffffedfeff7b39bbfc455fc057bffeeb0e644199201a95e491bee5e1462f8a63fcc90e73dce6cd599655015edb5bec
  | 2, 8 => 0x956afd575fbffffffa6bdaa54022081fc0000161339b35665956a02249490a55abfddf7e03ffffe9ecfffffffffffffb7fbfdefaa541ea281fe80001653fffd67ffe67ffffae7ffd08100aa280fc00000453
  | 2, 9 => 0xfbb757edb57ff7b6d7ffe870ff4187f00cd1ee308c64eb99a7b95a84d3904655abfddf7e03ffffe9ec39b30665906a57b646fb8e6cd5bb6d5fd5edb5bffeabfffa9fffff13fbfdee00aa1ea7e003c4fc0978
  | 2, 10 => 0xc64cab32caaaa8492910ab366a669abaaa124b212ffffffffffffffffffffdaafc1aa7c1ff44f81f7b39b35665956a57b6d6fbbff541ffa81ffff491fffea9507a8a07ff11207dedaadc1aa6c1ff44d81f7b
  | 2, 11 => 0xbdfbffffffeafffffeffbfffffffffffea9b6f65339b30665906a57b646fb800abe0057e0000b6e000de3ee7f9fe3ffdbfe77fc5523e1593e003b27e084fffffd575fc0fb7fbfca3aafe1ea7e1fe80b41653
  | 2, 12 => 0x956affffff80fffffa7f2870e74186700cd1c630839b30665906a57b646fb8000000000001564909ac0000000000005592426b3aafe1ea7e1ffc4fc1f7b6abff8015fff002dbd80d78f00be780ff32e11cf7
  | 2, 13 => 0x5e3c62f9e63f992aa556c5500015800003b0100849540f9560f802ec1f8213ee541fb281ffde491fff5e3c62f9e63fccb8e73dfffffffffffffffffffff802a85015800f13f024a12df06abf86ff09e07c73
  | 2, 14 => 0x7b9506eca07fd79247ffce6cd599655a95edb5beec64ca99a6abfa8492904fffffffffffffffffffffffd507fea07fffd247fffaa761ea3a1ffc46c1f7b1540785607805b52ba4a34c334731b4569a274495
  | 2, 15 => 0x39b35665954057b6d6fb178f18145180332e39ca41540785607800ec0f821201abe40d7e0081b6e0009870cb638caa64f1ce39978f00be780ff32e11cf7956aff77df80fffffa7b3ff541ffa81fea9001653
  | 3, 0 => 0xc64ca99a6a95a84929044e6cd599655a95edb5beedf7effffffbfffffff7fc50a18be7980332e388f4fffffffffffffb7fbfded78f18be798ff32e39cf7fffd67ffe67ffffae7ffdfefddbf7ddff7efbdfff
  | 3, 1 => 0xffffffffffffffffffffef7efffffffabfffffbfeffff87fff87fffff47ffce6cd599655a95edb5beeffff85575840ffff47eb1aaffe0057ffc00b6f60339b35445154057b6d6eb1aa541aa281ff44481f7b
  | 3, 2 => 0xfbbfd7edfd7ff7bfd7fff1d32e679ae56a924e4115e3c62f9e63fccb8e73dfaafe1ea7e1fe92b516d75e3c62f9e63fccb8e73de55abfffffe03ffffe9fcffffffffffffffffffffc05abe01d7e0009b6e000
  | 3, 3 => 0xfffffd575fc0aa6dbd800e6cc199641a95ed91bee39b30665906a57b646fb978f18be798ff32e39cf7eabf87a9f87ff13f07defaadc1ea6c1ffc4d81f7b5e3c62f9e63fccb8e73dfffffffffffffbbf7fef7
  | 3, 4 => 0x5a3c42e9e43fc4b8c73de55001ffa8003ff4909fcc64ca99a6a95fddb6b6f5ff55e1581ffc3b03f687ffffffffffffffffffffce6cd5114550008925200fff757ffb57ffff6d7fffaadc1ea6c1ffc4d81f7b
  | 3, 5 => 0xc64403baa03fa8400114daa54000001fd56491faffebfe7f9fe7ffdbfe7ffce6c4199601a95ec91bee956aff77df80fffffa7b000abe0057e0000b6e000eabf87a9f87ff13f07dec00abeaa7fefc00b6e053
  | 3, 6 => 0x7bbf56edf57fd7bed7ffdfedd5bf6d5ff7edb5fff53265665951557b6d37b508100aa280fc00000453eedda99a6affa8492d84d78f18be798ff32e39cf75e3442f9a43fccb0c73ddaa54000001fd56491faf
  | 3, 7 => 0x1540785607800ec0f8213aaf41ea781ffc4e81f7b956affffff80fffffa7f000abe0057e0000b6e000bdfbff77dfeafffffefba55abfffffe03ffffe9fcffffffffffffeefdffbde55abfffffe03ffffe9fc
  | 3, 8 => 0xa1c39d0619c0334718c2000000aa2800000000050ffffffffffffaa6dbd94ce6cd599655a95edb5bee39b35665956a57b6d6fba55abf77dfe03ffffe9bc1540785607800ec0f8213ffffffffffffffffffff
  | 3, 9 => 0xeabf87a9f87ff13f07dedfefddbf7ddff7efbdfffffffff77dfeafffffffb8e6cd599655a95edb5beeffffffffffffffffffffffffff55d7f03ffffffacde7cebfbeebfecf9ef3dd18308261885620208411
  | 3, 10 => 0xc64c819a6815a84901045aa54000001fc000016037fbf76fdf77fdfbef7ffd78f18be798ff32e39cf7ffd507fea07feed047bde55abfffffe03ffffe9fcfff757ffb57ffff6d7ffce6cd5bb6d5fd5edb5bff
  | 3, 11 => 0xfff757ffb57ffff6d7ffc0000088200a80000004239b35665956a57b6d6fbbaafe1ea7e1ffc4fc1f7b1540785607805fd2fa6b3ffffffffffffffffffffffffffffffffffffffffffffff55d7fffffffffaf
  | 3, 12 => 0x4a140000003f00000500fffffffffffffffffffff1540785607800ec0f8212e6ef5fb7f5abdeff5bfeffddaffeeaffffdb6fffe55abfffffeffffffe9ff002a80015800002d0000000abe0057e0000b6e000
  | 3, 13 => 0xdf7effffffbfffffff7ffaafe1ea7e1ffc4fc1f7bfe9507f8a07ffd9247ffffffffddf7fabffffffeeffd507fea07fffd247ffffffff55d7f03ffffffacea9507a8a07ff59247ffdfaf58be799ff32e39ef7
  | 3, 14 => 0x2af8015f80002db8003fffffffffffea9b6f653fffffd575fc0ffffffeb3ff541dda01abff491fee5f7c7affe7bfcef8ff3dc50018140180032038084ffffffffffc0ffffffff37dfbf55d7e03fffffdac
  | 3, 15 => 0xfffffd575fc0ffffffeb3ffffffffffffffffffff5e3ee2f9fe3fccbde73ddaa54000001fc00001603956affffff80fffffa7f0000000000001564909ac956affffff80fffffa7f0e6eff9977fa95efffbee
  | 4, 0 => 0xeabf87a9f87ff13f07dedaa54000001fc0000160339b35665956a57b6d6fbb5dbbfffffe56a9b6e451fffffffffffffb7fbfdefff541ffa81ffff491fffffd507fea07fffd247ffffafe1fe7e1fff6fd1fff
  | 4, 1 => 0x5112024a2870e74186700cd1c6308044028120280084028003aafe1ea7e103c4fc1f78002af8015f80002db8003ff541ffa81ffff491ffffbbfd5455d40f7bfd7eb128f00aa780ff12e11cf7
  | 4, 2 => 0x39910664806a579246fb97df1ebff9eff3be3fcf728b30621906a55b646fb9aa54000001fc00001603ea9507a8a07ff11207defff541ffa81ffff491fffbdd107fea06affd246ffbaafe1ea7e1ffd6fd1fff
  | 4, 3 => 0x1540785607800ec0f8210e6cd599655a95edb5bee0000000000005592426b3fffff55d7f03ffffffacde7cebfbeebfa869ad14e870e74186700cd1c6308fffd67ffe67ffffae7fffaafe1ea7e1ffc4fc1f7b
  | 4, 4 => 0xc64ca99a6a95a84929047ffffffffffffffffffff0000000000005592426b3fe541ff281fffe491fff0028600146000028a0003aafffea7ffffc4feff7bd76effffff95fffffb7f61122a669aa02a124a010
  | 4, 5 => 0x225001150000249000000000000000000000000fffffd575fc0ffffffeb3fffffffffffea9b6f653ffd507fea07ffb5207dee55aa1fffe003fffd09fceabf87a9f87ff13f07dee01022408220081042000
  | 4, 6 => 0x39bbfe65dfea57bffefbb1932a669aa56a124a411000002a8a03f00000014d08100000005400000401eabf87a9f87ff13f07dece6eff9977fa95efffbee000002a8a03f00000014ef7efffffff03fffffbfc
  | 4, 7 => 0x2af8015f80002db800178f18be798ff76eb9dffeabfd7a9fd7ff13f97defff55fffa9fffff4bfffffffffffffffffffffffff1932a669aa56a124a41139b35665956a57b6d6fbb1932a669aa56a124a411
  | 4, 8 => 0x42040000001500000100405006018060009006000ffd507fea07fffd247ffce2cd198651a956db1bee000002a8a03f00000014d78f18be798ff32e39cf7fffffd575fc0ffffffeb3fffff77dff57ffffffbd
  | 4, 9 => 0xeaff8fabf8fff17f0fdec00abe0057e0000b6e000956affffff80fffffa7f000000aa280fc00000053fffffd575fc0ffffffeb3fffff55d7f03ffffffac002af8015f80002db8001fafd9be7d9ff76fb9fff
  | 4, 10 => 0x39b35665956a57b6d6fba55abfffffe03ffffe9fcfffffd575fffffffffebffffffffffffea9b6f653c64ca99a6a95a84929046f7efffffffabfffffbfebdfbff77dfeafffffefbb191004480002a1000400
  | 4, 11 => 0x3fffffffffffea9b6f653956affffff80fffffa7f255abfffffe03ffffe9fcfff757ffb57ffff6d7ffd78f18be798ff32e39cf7eabf87a9f87ff13f07dece6cd599655a95edb5bee
  | 4, 12 => 0xbdfbffffffeafffffeff882040000010000000200fffffd575fc0ffffffeb255abfffffe03ffffe9fc5e3efaf9ffbfccbdff3dffffff55d7f03ffffffaceabf9fa9f9fff13f1fded78f18be798ff32e39cf7
  | 4, 13 => 0x2ae0015e00002da0000e6cd599655a95edb5beeffd507fea07fffd247fffffdd5ffed5ffffdb5fffffffffffffc0ffffffff3ff541ffa81ffff491fff956affffff80fffffa7f3ff541ffa81ffff491fff
  | 4, 14 => 0x2a8a03f00000014daa54000001fc0000160339b35665956a57b6d6fba55abfffffe03ffffe9fc3df37e7797ea5ff6fefb978fbebe7feff32f7fcf739b35665956a57b6d6fba870e74186700cd1c6308
  | 4, 15 => 0xfff707ffb07ffff647ffd79f1abef9aff33e3bcf739b35665956a57b6d6fbbffffffffffffffffffffffd507fea07fffd247ffc00000000000044080108ffff87fff87fffff47fffeeff5fb7f5ffdeff5fff
  | 5, 0 => 0xfffffffffffffffffffffaafc1ea7c1ffc4f81f7bffffff77dfeafffffffbbfffff55d7f03ffffffac39b35665956a57b6d6fbbfffffffffffea9b6f653ffffffffffffaa6dbd94ce6cd599655a95edb5bee
  | 5, 1 => 0x6a950000007f00000580faafe1ea7e1ffc4fc1f7bffd58ffea8ffffd34fffc5501415814003b03408439b35665956a57b6d6fba55abfffffe03ffffe9fc39b35445156a57b6d6ebbaafe1ea7e1ffc4fc1f7b
  | 5, 2 => 0xe6cd599655a95edb5beeeabf87a9f87ff13f07defffffffffffffedfeff7bffffffffffffffffffffe55abfffffe03ffffe9fc5e3c62f9e63fccb8e73dce6edd9975da95efbdbee
  | 5, 3 => 0xffffffffffffffffffffdaa54000001fc0000160339b35665956a57b6d6fb978f18be798ff32e39cf7df5407fea03fffd2477fc5501ebfa9efc3b03e0d739b356edb57f57b6d6fffff541ffa81ffff491fff
  | 5, 4 => 0xeabf85015840a02d05800e6cd599655a95edb5beefffffd575fc0ffffffeb1aa54000001fc000016038040890208802041080005501e1581e003b03e0841540785607800ec0f821000ab4005740000b64000
  | 5, 5 => 0xffffffffffffaa6dbd94e870e74186700cd1c6308fffffd575fc0ffffffeb31932a669aa02a124a4101540785607800ec0f8210000000000000000000005e3e72f9f73fccbcf73dfaafe1ea7e1ffc4fc1f7b
  | 5, 6 => 0x39b35665956a57b6d6fbb1932a669aa56a124a411956affffffbffffffa7fe870e74186700cd1c6308ffd507fea07fffd247fffaafe1ea7e1ffc4fc1f7b6a950000007f00000580daa54000001fc00001603
  | 5, 7 => 0x956affffff80fffffa7f3fffffffffffea9b6f653fffffd575fc0ffffffeb3aafe1ea7e1ffc4fc1f7beabfffa9fffff13fbfdefeeff5fb7f5ffdeff5fff956affffff80fffffa7f3ff541ffa81ffff491fff
  | 5, 8 => 0xfffffffffffffb7fbfdec00abe0057e0000b6e00039bbfeedffff57bffeffe55abfffffe03ffffe9fc0000000000005592426b3ff55fffa9fffff4bffff6a950000006a00000580bfffffddf7fabffffffee
  | 5, 9 => 0xffffffffffc0ffffffff000000aa280fc00000053a1c315061140334610c20e6cd199651a95edb1beeeabfffa9fffff13fbfdeffffffffffffea9b6f6533df37e7797ea5ff6fefb84401411014001a034084
  | 5, 10 => 0x956affffff80fffffa7f3ff541ffa81ffff491fff956affffff80fffffa7f0e6cdf9965fa95edbfbeeeabf87a9f87ff13f07deef7cd5ffed5abffdb5bfeeabf87a9f87ff13f07dec5501e1581e003b03e084
  | 5, 11 => 0x956affffff80fffffa7f05501e1581e003b03e084956affffffaafffffa7f978fbebe7feff32f7fcf7956afd575f80fffffa6b0e6cd599655a95edb5beefffffffffffffb7fbfdece6cd599655a95edb5bee
  | 5, 12 => 0x956affffff80fffffa7f000000000000000000000ffffffffffc0ffffffff3ffdd5ffed5fea9925653c64ca99a6a95a84929047ff541ffa81ffff491fffeabf87a9f87ff13f07defaafe1ea7e1ffc4fc1f7b
  | 5, 13 => 0x5592426b3fffffffffffea9b6f6536a950000007f00000580ffffe1fffe1fffffd1fff956affffff80fffffa7f05501e1581e003b03e084ffffffffffffaa6dbd94e55abfffffe03ffffe9fc
  | 5, 14 => 0xffffffffffffaa6dbd94fffffffffffffffffffff39b35665956a57b6d6fb85501e1581e003b03e084ffffff77dfc0fffffffb255abf55d7e03ffffe9acffd505560040aa4005803aafe1ea7e1ffc4fc1f7b
  | 5, 15 => 0x298001980000518003ff541ffa81ffff491ffffffffd575fc0ffffffeb05501815818003b038084000002a8a03f00000014ffffffddf7faaa9b6f6421540785607800ec0f8212870e74186700cd1c6308
  | 6, 0 => 0x7fd5785607ff0ec0fda1ffffff55d7f03ffffffaca18395041940330710c2000abe0057e0000b6e00039b35665956a57b6d6fbb1932a669aa56a124a411c64ca99a6a95a84929044e6cd5bb6d5a95edb5bfe
  | 6, 1 => 0x3fffffffffffea9b6f653000002a8a03f00000014fffdd555c5503ffdb5fac39bbd665dd6a57bfd6fb978f18be798ff32e39cf7956affffff80fffffa7f05501e1581e003b03e084
  | 6, 2 => 0xfffffd575fc0ffffffeb178f18be798ff32e39cf77bb75665957f57b6d7fbf1932a669aa56a124a411000002a8a03f00000014ffffff55d7f57ffffffadc64c219a6215a84821044e6cd5bb6d5fd5edb5bff
  | 6, 3 => 0x39b35665956a57b6d6fb978f18be798ff32e39cf7ffffffffffffaa6dbd94deedd599655fd5edb5fef28910000006a00000480bfffffffffffea9b6f653002af8015f80002db800000000220805400000011
  | 6, 4 => 0xfffffd575fc0ffffffeb1fefdd1555d037efbdfac000002a8a03f00000014ffffff55d7f03ffffffac956affffffbffffffa7ffff541ffa81ffff491ffffffffd575fc0ffffffeb3ff541ffa81ffff491fff
  | 6, 5 => 0xeabf87a9f87ff13f07dec0001e0001e000002e000eabf87a9f87ff13f07defff541ffa81ffff491fffeabd07a9e07ff13a07dece6cd599655a95edb5beefffffd575fc0ffffffeb255abfffffeffffffe9ff
  | 6, 6 => 0x38b34661946a55b6c6fb800000aa280fc0000005339b35665957f57b6d6fbffffff55d7f03ffffffac000002a8a03f00000014ce6cd5bb6d5fd5edb5bff1500705407000e80f0213fffff55d7f03ffffffac
  | 6, 7 => 0xfffffd575fc0ffffffeb3aafe1ea7e1ffc4fc1f7bfffffd575fc0ffffffeb3ffffffffff02a9b6f650c64ca99a6a95a84929047fffffffffffea9b6f6530000000000005592426b05501e1581e003b03e084
  | 6, 8 => 0x956affffff80fffffa7f3fffffffffffea9b6f65339b3de659dea57b7defbbaafe1ea7e1ffc4fc1f7beeffafbbfafff97f2fdef08320621a05680240411956affffff80fffffa7f3fffffffffffea9b6f653
  | 6, 9 => 0x48040213ff541ffa81ffff491ffffff547ffa47ffff2c7fffffffffffff03fffffffc5e3ceaf9eebfccb9ef3dffffffffffffea9b6f653c64ca99a6a95a8492904400abe0057e0000b6e000
  | 6, 10 => 0x39b35665956a57b6d6fba870e74186700cd1c63080000000000005592426b3ff541ffa81ffff491fff000002a8a02a000000148e6c5199611a95ecb1beeeabf87a9f87ff13f07dece6cd599655a95edb5bee
  | 6, 11 => 0xffffffffffc0ffffffff31932a669aa57f76dadbd39b35665956a57b6d6fbbfffe1fffe1fffffd1fffc64ca99a6a95a84929047aafe1ea7e1ffc4fc1f7bffffffffffffaa6dbd94f18328661a856a0248411
  | 6, 12 => 0x1540785607800ec0f8213aafe1ea7e1ffc4fc1f7beabfe7a9fe7ff13fa7dee55abfffffe57ffffe9fd00000000000000000000178f18be798ff76eb9dff000000000000449042293aafe1ea7e1ffc4fc1f7b
  | 6, 13 => 0xffd507fea07fffd247ffc00000000000000000000ffd507fea07fffd247ffc00000000000000000000ffff87fff87fffff47ffe55abfffffe03edfee97839f35e6795ea57f6defb800a9c0055c0000b2c000
  | 6, 14 => 0x5592426b1aa54000001fc00001603ffff87fff87fffff47ffc00abe0057e0000b6e0006a950000007f00000580faafe1ea7e1ffc4fc1f7beabf87a9f87ff5bf47fffffffffffffffedfeff7b
  | 6, 15 => 0xffffffffffc0ffffffff255abfffffe03ffffe9fcfffd07ffe07ffffa47fffaafe1ea7e1ffc4fc1f7bffd507fea07fffd247ffe870e14186100cd1c0308956affffff80fffffa7f0e6cd599655a95edb5bee
  | 7, 0 => 0x5e3c62f9e63f8ca8e535fff547ffa87ffff497ffffabfc7e9fc7ff5bfc7fffff541ffa81ffff491fff5e3c7af9e7bfccb8ff3dce6cd599655a95edb5bee0000000000005592426b00022a0012a000024a000
  | 7, 1 => 0xffffffffffffaeedfdb5c5501e1581e002902e000a1c39d0619c0334718c23fa541fe281fff6491fff0000000000005592426b3aafe1ea7e1ffc4fc1f7bffd507fea07fffd247ffca244000001a956491bae
  | 7, 2 => 0x3f00000000faafe1ea7e1ffc4fc1f7bc64ca99a6a95a84929047aafe1ea7e1ffc4fc1f7beabfafa9fafff13f2fdef1932a669aa56a124a411000002a8a03f00000014ce6cd599655a95edb5bee
  | 7, 3 => 0x39b14665846a57b2c6fbbfffffffffffea9b6f653ffffffffffffaa6dbd94daa54000001fc0000160339b35665956a57b6d6fbbffffffffffffffffffffeabd07a9e07ff13a07dec000000000001564909ac
  | 7, 4 => 0xffffe7fffe7fffffe7ffe55abfffffe03bbf7e8f47fbf7675d76adfbef7fb8e6cd599655a91ad35ae6eabf8721d86af13f07daaf7cd5ffed5abffdb5bfefbbfd765dd6af7bfd7fbbff54bffa8bffff49bfff
  | 7, 5 => 0xca3e87a9f83ff13f075effff59fff99ffffeb9ffffffd67ffe67faa68a594ffffffffffffffffffffffebfe7f9fe7ff93fa7defffffffffffffffffffffffffffffffffeefdffbdd7cf9dbf7dcff7efbddff
  | 7, 6 => 0xdf7c67ffe63ffffae77ffffffffffffffffffffff954007fea000aa4000143fffffffffffffffffffffffffffffffffffffffff7dfbfffffeffbbf7fcf7942ae7f9fe00fdbfe27f3ffffffffffffa9f6fe73
  | 7, 7 => 0x81429d061980334718423fffddfffddfffffbdfffdf7effffffbfaa6dbd14faafe1ea7e1ff80f41e7328b30621906a00240490bfaff9fe7f9fff6ff9fff956257ffb500fff6d27f0f6eddbf7ddab7efbdbfe
  | 7, 8 => 0xffffffffffffffffffffffeffdff7fdfffeffdfffdf7effffffbfffffff7ffffffffffffffffffffff152a76fdf700dfbef27f3ffffffffffffffffffff218314041140130610c23ffffffffffffffffffff
  | 7, 9 => 0xffffffffffffeefdffbdf78fb9fe7f8fff6ff9dfffff75777956afff6d7fbbffffffffffffffffffffa8bb87a9f86af13f06de800881886400144d80968ffffffffffeaffffffffbffffffffffffffffffff
  | 7, 10 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe44ab5fb7f403deff49fcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe870e7418670089146200
  | 7, 11 => 0xfebfe7f9fe7fecbde7bdfffffffffffffffffffffffffffffffffffffffffffff59fff99ffbbe39ef7df7effffffbfffffff7ffeeff5fb7f5fe88b6565319325665952a57b6d67bbffffffffffffffffffff
  | 7, 12 => 0xa08385001840310700c23fffe1fffe1ffedfc1f7b9d7affffffaafffffe7fbffffffffffffbbf7fef7df7effffff80ffffff7f3fffffffffffffffffffffffd67ffe67ffffae7ffffffe1fffe1fea9b41653
  | 7, 13 => 0xffffffffffffffffffffffaff9fe7f9fea0b69653febfe7f9fe7ffdbfe7ffce6cd599655a94cda5b6affffffffffffffffffffffffffffffffffffffffffbbfd7edfd7ff33f97defffffffffffffffffffff
  | 7, 14 => 0xfffffffffffffffffffffffffffffffffffffffffb9bbd7edfd6af7bfd6ffa00aa1ea7e00280b400507fbf76fdf77fcebcf7bde55a19fff9803ffeb89fcffffd7fffd7fffffd7ffc44895996540008924040
  | 7, 15 => 0x3ffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 82 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 82 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1017 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 1017 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1017 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1017 then wireAt i else 0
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
  | 5 => 3
  | 6 => 60
  | 7 => 189
  | 8 => 91
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc6ce79358a8d6b92489fe210
  | 6, 0 => 0xffc3af3bfe445f51fe05306ef9b65f74f91c27fff9047cc5f74454a3f1cf5330eab64c2ee7df2e94e620afc7e11d200cddc08684d666dcafce3f13f1c9bfff38c9984b1ac8425451c635b6e2c009b375b8118d79b59a7deab31d30daa44f13aaa1d039e39aef8e7b9a17a5f399a1eade96030ac894ad24be8b6f5a7b8595328a7b687da871c0fdb4701d1236677713e85e9df7fd5c00def559dc7d0d500f70394925ac993bf33cf839d3bc6838af2451336763433017fb3d2da90bdd2d78414f2c6866e528f24002249ffeef2492db052472c018199cf1451929c9fc18a18254154593981362dbfe0c70d65209dd5c2c
  | 7, 0 => 0x4f794c924bf172314be2eb4c4745926945f0d75243c02be140b9507d3fa462ac3e06d4c33d459d153cef233b3c5a87423ac8ab9f34623512341521d832607e9c30fdb59830cc821c30166e862dc2dfc42da87be62d82a3da2d4b4a562d3c4e342d0125432ba14e5f29d8b8d128ba906127b71d74276c2f192689abb72616ccf42543d5b824d2d63e23d66c01237cdf75217042062133f6281c9b82401b4533881acd78dd17c643f817b4472e174f322d16d9da4616a045db148b7a5c13f7d32513a9910b11ed677b10c14a930ea52b100c7697f70ac65b25098bc15f07fb2ad1079798d605c9aa8f05adbcb60508f76c039d8bc802cd2a110285c8da014f1671
  | 7, 1 => 0xa0d8e4b19f9ed0dc9d2c109c9b65e7b79ad2950798b85969973c8cc795100f30950e478c934059459066cae39058f42f8f9cdb348f0439188dc0fb368c5bedf68befe1b189e1cbbf87df43fd85c5752983b5fb24829bc4ac81f164978031dae57f16c98d7f0181c57d6d98b07d0305217b694c667b6057077a7d515179f6d08478273e627570c6d2744b2fc6734c64ea71b922286f9d0d7d6ce583776adc34cb6770f194640b0b2163e67dd563e0daa363a8c23d6349f909606293f35ec6fa7f5d41aa925d2251fb5aa9b19959775ad458e63e3957b394f057628f555756bf36556324d555601229553a35f454f0ea98543f07e953877f1851b27c0b508cb812
  | 7, 2 => 0xff17005dfe2600bafdb3b671fa63eaaef8c43025f72cb833f6934b7bf5aa601df29d48ebee232b98eb693e5beb4ed34ceab87239e7aefbcee772088ce5fdd998e4951a20e1693461e11b01c6debbf3e3deaecad4ddac1979dc53bb0bdc48edbadc2f9540d9c403e7d902d596d7eff94dd7b78622d66adc9dd5d34a53d2239776d1f036bacdb5eb8acd6bcaf0c8b49109c54f73bfc4a68e92c11c134cbd3559e1baa2c51eba1b9cc9b5f8e53db5c738d6b5c72fceb3e0c6e7b398956eb2ab3aa7b28eac9cb288bb04b1e2c690b01f7f16ae42d19aacf9655dac013418aa2adcf2a90c755aa84c7657a80442f3a49e2640a46037bd
  | 8, 0 => 0xbb57e24fb8d96746b87c35b6b2f317fab29d1a79b074c118aa179779a390573ea2801d8d9ea809f79d88b8ae9c2db84895cf9faa95a5e40293ed392e92e93b1e8ed83cbc8dbb17a3878bfb7783f51b8581c436db7d7af2fe77e7dc9d769239d8767fbeac74c2d76b74b531aa73f5bfea6fc605806be756ea6a43e06669dfb63461ea5a3f610435b357071c3855ca6f1f4b68370a493fdda94732c7a146710d2045189047412705513f2081f13d4653de3cecc752378e462f343d60ba3152d1b9287751382337f35b1795e89711f56dd8113370610fccaf800f3fa5900ebc67fb0dd52f760c0d30c8089092cb0833f081074f616d04d9263802aad2c502364b0c
  | 8, 1 => 0xff4ee851fbb07c3ffad91c3efa8ae9a3f9cf5244f98822def60d202bf4062968f3481209f11ca230ee7ae469ed407379eb937f53e682d354dd4e61d9d85ec19bd3803890d2cc32a8d12c9509cd087d4bcbf8a2e1cad798a1c8200e9bc7b2b977c28895cfc23db30dbf932072
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x401000010820000200403004210016080200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x40
  | 6, 0 => 0x4934a45136dc69a523723492
  | 6, 1 => 0x8a36db7224da6da8a44a2
  | 7, 0 => 0x56db6bb52b5db6bb6caedb6c
  | 7, 1 => 0xb6bb6db55aadb6d555b6ba9d
  | 7, 2 => 0xb2aadab6da9576db5d75db6d
  | 7, 3 => 0xb6d76daebb6db6db6db6ab6d
  | 7, 4 => 0xaadb6db6daedb6db6d76ab6d
  | 7, 5 => 0x5b6aaadb5576ab6aaedaed
  | 8, 0 => 0xb6db6db6db6db6db6db6db6d
  | 8, 1 => 0xb6db6db6db6db6db6db6db6d
  | 8, 2 => 0x16db6db6db6db6db6db6d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 88 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 88 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1249 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 1248 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1249 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 (range_split z6_352 z6_368))) (range_split (range_split z6_384 z6_400) (range_split z6_416 (range_split z6_432 z6_448)))) (range_split (range_split (range_split z6_464 z6_480) (range_split z6_496 (range_split z6_512 z6_528))) (range_split (range_split z6_544 z6_560) (range_split z6_576 (range_split z6_592 z6_608)))))) (range_split (range_split (range_split (range_split (range_split z6_624 z6_640) (range_split z6_656 (range_split z6_672 z6_688))) (range_split (range_split z6_704 z6_720) (range_split z6_736 (range_split z6_752 z6_768)))) (range_split (range_split (range_split z6_784 z6_800) (range_split z6_816 (range_split z6_832 z6_848))) (range_split (range_split z6_864 z6_880) (range_split z6_896 (range_split z6_912 z6_928))))) (range_split (range_split (range_split (range_split z6_944 z6_960) (range_split z6_976 (range_split z6_992 z6_1008))) (range_split (range_split z6_1024 z6_1040) (range_split z6_1056 (range_split z6_1072 z6_1088)))) (range_split (range_split (range_split z6_1104 z6_1120) (range_split z6_1136 (range_split z6_1152 z6_1168))) (range_split (range_split z6_1184 z6_1200) (range_split z6_1216 (range_split z6_1232 z6_1248)))))))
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
private theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2672 : ∀ i, 2672 ≤ i → i < 2688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2688 : ∀ i, 2688 ≤ i → i < 2704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2704 : ∀ i, 2704 ≤ i → i < 2720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2720 : ∀ i, 2720 ≤ i → i < 2736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2736 : ∀ i, 2736 ≤ i → i < 2752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2752 : ∀ i, 2752 ≤ i → i < 2768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2768 : ∀ i, 2768 ≤ i → i < 2784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2784 : ∀ i, 2784 ≤ i → i < 2800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2800 : ∀ i, 2800 ≤ i → i < 2816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2816 : ∀ i, 2816 ≤ i → i < 2832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2832 : ∀ i, 2832 ≤ i → i < 2848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2848 : ∀ i, 2848 ≤ i → i < 2864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2864 : ∀ i, 2864 ≤ i → i < 2880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2880 : ∀ i, 2880 ≤ i → i < 2896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2896 : ∀ i, 2896 ≤ i → i < 2912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2912 : ∀ i, 2912 ≤ i → i < 2928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2928 : ∀ i, 2928 ≤ i → i < 2944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2944 : ∀ i, 2944 ≤ i → i < 2960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2960 : ∀ i, 2960 ≤ i → i < 2976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2976 : ∀ i, 2976 ≤ i → i < 2992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2992 : ∀ i, 2992 ≤ i → i < 3008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3008 : ∀ i, 3008 ≤ i → i < 3024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3024 : ∀ i, 3024 ≤ i → i < 3040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3040 : ∀ i, 3040 ≤ i → i < 3056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3056 : ∀ i, 3056 ≤ i → i < 3072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3056 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 3072 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split z7_720 (range_split z7_736 z7_752)))))) (range_split (range_split (range_split (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split z7_816 (range_split z7_832 z7_848))) (range_split (range_split z7_864 (range_split z7_880 z7_896)) (range_split z7_912 (range_split z7_928 z7_944)))) (range_split (range_split (range_split z7_960 (range_split z7_976 z7_992)) (range_split z7_1008 (range_split z7_1024 z7_1040))) (range_split (range_split z7_1056 (range_split z7_1072 z7_1088)) (range_split z7_1104 (range_split z7_1120 z7_1136))))) (range_split (range_split (range_split (range_split z7_1152 (range_split z7_1168 z7_1184)) (range_split z7_1200 (range_split z7_1216 z7_1232))) (range_split (range_split z7_1248 (range_split z7_1264 z7_1280)) (range_split z7_1296 (range_split z7_1312 z7_1328)))) (range_split (range_split (range_split z7_1344 (range_split z7_1360 z7_1376)) (range_split z7_1392 (range_split z7_1408 z7_1424))) (range_split (range_split z7_1440 (range_split z7_1456 z7_1472)) (range_split z7_1488 (range_split z7_1504 z7_1520))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1536 (range_split z7_1552 z7_1568)) (range_split z7_1584 (range_split z7_1600 z7_1616))) (range_split (range_split z7_1632 (range_split z7_1648 z7_1664)) (range_split z7_1680 (range_split z7_1696 z7_1712)))) (range_split (range_split (range_split z7_1728 (range_split z7_1744 z7_1760)) (range_split z7_1776 (range_split z7_1792 z7_1808))) (range_split (range_split z7_1824 (range_split z7_1840 z7_1856)) (range_split z7_1872 (range_split z7_1888 z7_1904))))) (range_split (range_split (range_split (range_split z7_1920 (range_split z7_1936 z7_1952)) (range_split z7_1968 (range_split z7_1984 z7_2000))) (range_split (range_split z7_2016 (range_split z7_2032 z7_2048)) (range_split z7_2064 (range_split z7_2080 z7_2096)))) (range_split (range_split (range_split z7_2112 (range_split z7_2128 z7_2144)) (range_split z7_2160 (range_split z7_2176 z7_2192))) (range_split (range_split z7_2208 (range_split z7_2224 z7_2240)) (range_split z7_2256 (range_split z7_2272 z7_2288)))))) (range_split (range_split (range_split (range_split (range_split z7_2304 (range_split z7_2320 z7_2336)) (range_split z7_2352 (range_split z7_2368 z7_2384))) (range_split (range_split z7_2400 (range_split z7_2416 z7_2432)) (range_split z7_2448 (range_split z7_2464 z7_2480)))) (range_split (range_split (range_split z7_2496 (range_split z7_2512 z7_2528)) (range_split z7_2544 (range_split z7_2560 z7_2576))) (range_split (range_split z7_2592 (range_split z7_2608 z7_2624)) (range_split z7_2640 (range_split z7_2656 z7_2672))))) (range_split (range_split (range_split (range_split z7_2688 (range_split z7_2704 z7_2720)) (range_split z7_2736 (range_split z7_2752 z7_2768))) (range_split (range_split z7_2784 (range_split z7_2800 z7_2816)) (range_split z7_2832 (range_split z7_2848 z7_2864)))) (range_split (range_split (range_split z7_2880 (range_split z7_2896 z7_2912)) (range_split z7_2928 (range_split z7_2944 z7_2960))) (range_split (range_split z7_2976 (range_split z7_2992 z7_3008)) (range_split z7_3024 (range_split z7_3040 z7_3056))))))))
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
private theorem z8_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1408 : ∀ i, 1408 ≤ i → i < 1422 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 1408 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1422 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336))))) (range_split (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416))) (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512)))) (range_split (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592))) (range_split (range_split z8_608 (range_split z8_624 z8_640)) (range_split z8_656 (range_split z8_672 z8_688)))))) (range_split (range_split (range_split (range_split (range_split z8_704 z8_720) (range_split z8_736 (range_split z8_752 z8_768))) (range_split (range_split z8_784 (range_split z8_800 z8_816)) (range_split z8_832 (range_split z8_848 z8_864)))) (range_split (range_split (range_split z8_880 z8_896) (range_split z8_912 (range_split z8_928 z8_944))) (range_split (range_split z8_960 (range_split z8_976 z8_992)) (range_split z8_1008 (range_split z8_1024 z8_1040))))) (range_split (range_split (range_split (range_split z8_1056 z8_1072) (range_split z8_1088 (range_split z8_1104 z8_1120))) (range_split (range_split z8_1136 (range_split z8_1152 z8_1168)) (range_split z8_1184 (range_split z8_1200 z8_1216)))) (range_split (range_split (range_split z8_1232 (range_split z8_1248 z8_1264)) (range_split z8_1280 (range_split z8_1296 z8_1312))) (range_split (range_split z8_1328 (range_split z8_1344 z8_1360)) (range_split z8_1376 (range_split z8_1392 z8_1408)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 62 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 62 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340281717943253175202089681085137944576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [13, 3]⟩, ⟨.and, [10, 14]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109510__k11_aux

theorem PEqualNP.Outside.V_meta_109510__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281717943253175202089681085137944576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281717943253175202089681085137944576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109510__k11_aux.upper, PEqualNP.Outside.V_meta_109510__k11_aux.lower⟩
