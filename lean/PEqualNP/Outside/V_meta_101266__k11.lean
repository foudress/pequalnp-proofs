import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101266__k11_aux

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

def dom_112 : Nat := 0x10001000100010001000100010001
def goal_112 : Nat := 0xffffffffffff0000ffff000000000000ffffffffffff0000ffff000000000000
def roots_112 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_92 : Nat := 0x111111110000000011111111
def goal_92 : Nat := 0xfffff000fffff000f0000000f0000000fffff000fffff000f0000000f0000000
def roots_92 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffffc0c0f0000000ffffc0c0f0000000ffffc0c0f0000000ffffc0c0f0000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xfffffa00fffffa00f0000000f0000000fffffa00fffffa00f0000000f0000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffffff0000ffffc0c000000000ffffffffffff0000ffffc0c000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffffff000ffff0000f0000000fffffffffffff000ffff0000f0000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfffffffff000f000c0c0c0c000000000fffffffff000f000c0c0c0c000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffffaa00ffff000000000000ffffffffffffaa00ffff000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfffffffffa00fa00c0c0c0c000000000fffffffffa00fa00c0c0c0c000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffffffa00ffff0000f0000000fffffffffffffa00ffff0000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffffff000ffffc0c0f0000000fffffffffffff000ffffc0c0f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffffa00ffffc0c0f0000000fffffffffffffa00ffffc0c0f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_112
def pairsG : List (Nat × Nat) := [(16, 48), (16, 80), (32, 48), (32, 96), (64, 80), (64, 96)]
def r1sG : List Nat := [16, 16, 32, 32, 64, 64]
def r2sG : List Nat := [48, 80, 48, 96, 80, 96]
def mpG : Nat := 0x3f
def pool6G : List Nat := [35254171619376]
def xsM : List Nat := roots_112.map (· &&& dom_112)
def goalM : Nat := goal_112 &&& dom_112
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xca5d4b37
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4000400000000000400040000000200000002000000020000000200010001000100010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 113 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_112 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_112 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_112 == dom_112) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_112 goalM u ys) : RunD dom_112 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_112 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_112 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_112 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_112 roots_112 goal_112 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_112 goal_112 := by
    have h0 : isConstB dom_112 goal_112 = false := by decide +kernel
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

end S_112

theorem low_112 : Lower dom_112 roots_112 goal_112 4 := S_112.noCircuit

namespace S_92
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (16, 80), (20, 28), (20, 84), (24, 28), (24, 88), (64, 80), (68, 76), (68, 84), (72, 76), (72, 88)]
def r1sG : List Nat := [12, 12, 16, 20, 20, 24, 24, 64, 68, 68, 72, 72]
def r2sG : List Nat := [28, 76, 80, 28, 84, 28, 88, 80, 76, 84, 76, 88]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74852896349264]
def xsM : List Nat := roots_92.map (· &&& dom_92)
def goalM : Nat := goal_92 &&& dom_92
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x22aea694
  | 4, 0 => 0x6fe31625
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x110011000000000011001100808080800000000080808084444000000000000444400020002000000000002000200111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 93 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_92 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_92 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_92 == dom_92) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_92 goalM u ys) : RunD dom_92 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_92 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_92 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_92 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_92 roots_92 goal_92 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_92 goal_92 := by
    have h0 : isConstB dom_92 goal_92 = false := by decide +kernel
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

end S_92

theorem low_92 : Lower dom_92 roots_92 goal_92 5 := S_92.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(6, 38), (12, 28), (14, 30), (14, 46), (16, 48), (18, 50), (20, 28), (20, 52), (22, 30), (22, 54), (24, 28), (24, 56), (26, 30), (26, 58), (32, 48), (34, 38), (34, 50), (36, 38), (36, 52), (40, 56), (42, 46), (42, 58), (44, 46), (44, 60)]
def r1sG : List Nat := [6, 12, 14, 14, 16, 18, 20, 20, 22, 22, 24, 24, 26, 26, 32, 34, 34, 36, 36, 40, 42, 42, 44, 44]
def r2sG : List Nat := [38, 28, 30, 46, 48, 50, 28, 52, 30, 54, 28, 56, 30, 58, 48, 38, 50, 38, 52, 56, 46, 58, 46, 60]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [46274215025712, 28648139010076, 46240055963686]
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
  | 0, 0 => 0xffc000003ff0f83c0ec603cf31b32d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeab9ad7ff6f83d4ed697cf73b32d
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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

namespace S_93
def pairsG : List (Nat × Nat) := [(9, 73), (12, 28), (12, 76), (13, 29), (13, 77), (16, 80), (17, 81), (20, 28), (20, 84), (21, 29), (21, 85), (24, 28), (24, 88), (25, 29), (25, 89), (64, 80), (65, 73), (65, 81), (68, 76), (68, 84), (69, 77), (69, 85), (72, 73), (72, 76), (72, 88)]
def r1sG : List Nat := [9, 12, 12, 13, 13, 16, 17, 20, 20, 21, 21, 24, 24, 25, 25, 64, 65, 65, 68, 68, 69, 69, 72, 72, 72]
def r2sG : List Nat := [73, 28, 76, 29, 77, 80, 81, 28, 84, 29, 85, 28, 88, 29, 89, 80, 73, 81, 76, 84, 77, 85, 73, 76, 88]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [75956719524944, 27544838230044, 75974030676041, 79221095996492, 23146741190684, 74852910057808]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc33b6c61
  | 5, 0 => 0xd90b74ad8275208479ab10217038abde5d05abd8387c41f91e233b2e
  | 6, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000cc00cc030003000000000003000300088888888000000008888888803300330000000000330033cccc000000000000cccc000320032000000000032003200c0c0c0c000000000c0c0c0c333333330000000000000000
  | 0, 1 => 0x333300000000000033330c0c0c0c000000000c0c0c0f23232320000000032323232cccc888800000000cccc888800000000000000033333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x715c05375b0537a105937105837155376505315405
  | 6, 0, 0 => 0x371505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe03c0f800007866ccb23f87e0003ff0001807c780f3dff8000
  | 0, 1 => 0x1ff801fe1fc308fd9f7c66fff2007fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xeabd4fa50aa78e6ccb22a8560957ff5355aa7d785f3dffd575
  | 0, 1 => 0xd50015a1e830bfdbf7ef7fff6002a8a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x6aa5e03c
  | 5, 0 => 0xdcc6ccf1cc23a9d2b785e98b3711957c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_92 roots_92 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 7 := S_93.noCircuit

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x440044004400440044004400440044, 36, 38), (0x500050005000500050005000500050, 34, 38)] (by decide +kernel) (by decide +kernel) low_112

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 24, 28), (0x11001100110011001100110011001100, 20, 28)] (by decide +kernel) (by decide +kernel) low_112

def isoMv_110 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]
theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62

def isoMv_121 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_iso isoMv_121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000aaaa0000aaaa, 72, 73)] (by decide +kernel) (by decide +kernel) low_110

theorem low_125 : Lower dom_125 roots_125 goal_125 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33333333000000003333333300000000, 16, 48)] (by decide +kernel) (by decide +kernel) low_93

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 38), (12, 28), (12, 76), (14, 30), (14, 46), (14, 78), (16, 48), (16, 80), (18, 50), (18, 82), (20, 28), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (24, 28), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (32, 48), (32, 96), (34, 38), (34, 50), (34, 98), (36, 38), (36, 52), (36, 100), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (64, 80), (64, 96), (66, 82), (66, 98), (68, 76), (68, 84), (68, 100), (70, 78), (70, 86), (70, 102), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106)]
def r1sG : List Nat := [6, 12, 12, 14, 14, 14, 16, 16, 18, 18, 20, 20, 20, 22, 22, 22, 24, 24, 24, 26, 26, 26, 32, 32, 34, 34, 34, 36, 36, 36, 40, 40, 42, 42, 42, 44, 44, 44, 64, 64, 66, 66, 68, 68, 68, 70, 70, 70, 72, 72, 72, 74, 74, 74]
def r2sG : List Nat := [38, 28, 76, 30, 46, 78, 48, 80, 50, 82, 28, 52, 84, 30, 54, 86, 28, 56, 88, 30, 58, 90, 48, 96, 38, 50, 98, 38, 52, 100, 56, 104, 46, 58, 106, 46, 60, 108, 80, 96, 82, 98, 76, 84, 100, 78, 86, 102, 76, 88, 104, 78, 90, 106]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [77060543093840, 46291394894896, 77147449090086, 46275158364208, 48490887917596, 74956009252448, 77026314440780, 24250564759580, 46240055963686, 46274415702054, 26577494484528]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 5
  | 6 => 32
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcc251fee9a3faa8d87c3fe185747faf439a5ed52
  | 6, 0 => 0xf09a1cf2da632fedc2d926cab6958f96ad86dbc8a419e3219f2c69aa8ea3d2b87d0ad8a47bbcf7f864803cb06085fd585de9309559806170589137cd5204903b4704b4fb44c47e50374bd0e22f2285752cc3c19829ca8cad27436743233de51b21eb6e7b21c3e658212305541b5ec6e91aa769eb199158640794ed70062913b1
  | 7, 0 => 0xfb022fcef5aa3706d37497c9d208be0ac9dcc0d1a17fd5a89ea5623e9629d1cc8ed5037677c76deb6cc792ab63fab46e635d6ed14900c2cb34e3af2317d70c3014e06d2401993be9
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888888888888888888888888888889010101010101010101010101010101000002aaa80002aaa80002aaa80002aaad5555555000000005555555500000000aaaa8080aaaa8080aaaa8080aaaa808155540001555400015554000155540002800280028002800280028002800280055555555555555550000000000000000
  | 0, 1 => 0x2222000022220000222200002222444444444444444444444444444444440000000000000002aaaaaaaaaaaaaaad5005500550055005500550055005500a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a155555555555555555554000155540002aaaa2222aaaa2222aaaa2222aaaa22250505050500050005050505050005000
  | 0, 2 => 0x888888880000000088888888000000015555111155540001555511115554000000000002aaaaaaa800000002aaaaaaa80550055005500550055005500550055aaaaaaaaaa00aa00aaaaaaaaaa00aa0014141414141414141414141414141416aaaaaaaaaaaaaaaa22222222222222255555555500050005555555550005000
  | 0, 3 => 0x2aaaaaaaa82828282aaaaaaaa828282855555500555555005555550055555500aaaaaaaaaaaaaaaaaaaaaaaa0000000000000000015401540000000001540156aaaaaaaaaaaaaaaa82828282828282855555555555555555555444455554444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x8a104c060112240140441ca0501026281404188205
  | 6, 0, 0 => 0x4c8b3940c450961381c13209070301a412cf46009879540c06904b09d80412e340301a462ce560104b0c40c09904790188a1316603808c5c4a060408259c0c02098b78180d2098b7301a4131666
  | 6, 0, 1 => 0x2284c5dc0e020967d01804164270300891324060008241c0a0230f2281804c098b030083131606000820980a0231772818091317503009613160600967a540c099122581802584f503018b396a06
  | 7, 0, 0 => 0x104c5b80c02098b301804130f203008262ee069904c59c0fd2098b381c891316703804c59ea0604c8259c0c45098b381c9c131670381a4131676d904c59c0e41332b381c0413167030089131606
  | 7, 0, 1 => 0x412cf4030082584e06
  | 8, 0, 0 => 0x8262ce06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 39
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
  | 0, 0 => 0xe38c1c1ce38ce40e0000000e039ffffffff0000fc0003fffc0000003800000ffffe400000003fffc00000e0000000fbfffc000000000
  | 0, 1 => 0x1c73e3e300001871cf8f8c71cc60000fffffffffff003fc03f003e03f0e0e003f0fffffc0003fffc0e38c1c1cffffe4000383800003e
  | 0, 2 => 0x1c1c00000000007073fffc0ffff0000fffffc0ffc03fc0ffc1fc00fffffc00fbf03c7c7ff03c0ffff1c1ce38ce40003fffc0003e
  | 0, 3 => 0x3f0ffff03f0fff003fc03ffffeffffffff0000000ffc00000ffc1ffffe0e003f0fffffc7073ffff9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe38c3c3ce38ce48e0090908e039b6dab6b60000d6492bfffd249516ba56d6dffffed24952527fffca2490e4002490fbfffe4a4a492a4
  | 0, 1 => 0x1452828200001071cf0f0c71cc600006d6d6db56ff243fc03f243e27f0e4e427f0ffffff6f6ffffeeebad7d7dffffec9b43939096c3f
  | 0, 2 => 0x82083c3c4104472cb5f5f7fffdb6db50000b6dab80dbc03fc0dbc1fedafffffdb5ff603c6c6f603c0ffffbebef3cef6db6bfffdb6d7f
  | 0, 3 => 0xb7faffff6ff5fff6d7fd27ffffeffffffffdb6fd40494000009280fffff6f6b7fafffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 30 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 30 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 30 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 30 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 18
  | 6 => 68
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xffd2acbadff1d96bd291646ead86dbc8a2080b8985c6b77181e15c2d704ea9df6cfb50da6c1b066d602683155460b6c6533fa2e6424a7a2f3a26444c106ddc8f07a751fe061efef3
  | 6, 0 => 0xf14685fae34e8b10df64ab5bdac49cd7d37497c9d208be0acfae9372c9dcc0d1bf13639db9965a73b82a80b4b524687bb43e61abb2d287ecaffe837baee8a837ae5a0ed7aaa68ab3a83d884ca4a4584aa17fd5a89e3982379db399e08870eb7687a19852870511b78329b9df82499f8a7b5b2cdd7829dace77c76deb7541fa406cc792ab67b02c59672c3e1660b214fe5eb6f9ee5ea12fa059c88df7567c2955535ce4494f1910f24900c2cb47d0e34d45a37942449e8a5c427ffe9d365b989035903ac234efbed12b5bbd502a39445f29efe39129bc494728dd5a3c20b6c2f51d8a736a1d37a65c195438b614e06d240a46a0310466d66f01993be90114de3f
  | 6, 1 => 0xfb022fcefa80ba8ff966fb2ff5aa3706
  | 7, 0 => 0xffa47019caad8994a95904f99eb586be91edaff88a8e20287d931250743552236b3ea21160b05f565f44859744996c48407e18383b20f4e12faee1db2ebb9d352cdfff6127880699183a16db112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x300004000100002c0103000030040a008080000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x110110431120201110
  | 6, 0 => 0x36783770705808731333377637072365
  | 6, 1 => 0x80007730300700048073703000308635
  | 6, 2 => 0x8838
  | 7, 0 => 0x3866350877063778807
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 1 => checkCutEntry dom_92 roots_92 5 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 4 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (9, 73), (11, 75), (12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 48), (16, 80), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 48), (32, 96), (33, 49), (33, 97), (34, 38), (34, 50), (34, 98), (35, 39), (35, 51), (35, 99), (36, 38), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 73), (72, 76), (72, 88), (72, 104), (74, 75), (74, 78), (74, 90), (74, 106)]
def r1sG : List Nat := [6, 7, 9, 11, 12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 72, 74, 74, 74, 74]
def r2sG : List Nat := [38, 39, 73, 75, 28, 76, 29, 77, 30, 46, 78, 31, 47, 79, 48, 80, 49, 81, 50, 82, 51, 83, 28, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 28, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 48, 96, 49, 97, 38, 50, 98, 39, 51, 99, 38, 52, 100, 39, 53, 101, 56, 104, 57, 105, 46, 58, 106, 47, 59, 107, 46, 60, 108, 47, 61, 109, 80, 96, 73, 81, 97, 82, 98, 75, 83, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 73, 76, 88, 104, 75, 78, 90, 106]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [47395218267184, 78181677420617, 27681788929564, 38582888714288, 78164366597200, 46240072806694, 81557857919052, 78250466947168, 25354388131868, 40772379221552, 81428742741068, 47343879467558, 46292355076400, 78130137813068, 78251255685158, 77146593767776, 73852219303520, 78164837544016, 38582147882022, 48490904760604, 29752484974620, 73783499824208, 47344671023142, 81462901152850, 37478139370800, 46291411737904, 23284214277680, 49594241522736]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 15
  | 6 => 181
  | 7 => 779
  | 8 => 445
  | 9 => 38
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf4d04252d17f1828c35ecdf0c0687df8b56f51c8a87d1fa5a181262c6dcc204a62d8b4d558ec04d63eb555f93aff8f3935001b741c0c2afc164ec77d
  | 6, 0 => 0x66fd2ddb66b128a36642c81d66269f6863cc556e6224115661a7c3ee60ed73465fa8e1ee5efe8c3c5e54ec365bd619345839464252defb8452c86796515f7ecf50e8dca35084b18a4afe44584af7acbc4ac993354ac5c2e549ee62e4489d698446f2ebeb468c7e4f4459398542b1ed31416271943d24c53d3c36bc953a8701c539e0c05138c2df9138bd232637945eab3701c37136bac117362b75e43417139f337b22f332ae2ad8313d90652d5ed50c2ce2be2a2193114d1f52f8da1efca6191df5ec811c1dc3f11bd5adce1727f9561588c0ca136996ed11f962570e8bfe3a0d87aafc0c2121de0bd0b1350bb502350a0a612c0513977f044f42d702b70ade
  | 6, 1 => 0xba80ecc2b9a6cec1b96108cfb746f5c4b367c663b23a356eb0c6f5a3af7516bda9123e3ba8c392ffa83a6ed3a69508a2a4c3339aa46caf41a149afeba01f01879ad6839b999885f5994391b8989d5044973f3145966d6492964318b294f56622936fa5da910a0521908ad4579063c1768fbd80028f95723a8f21eb908ebe12398d6d18d98cf978fa8c866efb8649b84d82e159dd827da965804fa1407e0f88cd7cea0dfe7bcc390f7a923dc17818092a77ed09ae776fd0fe775fed3d76ea9a39754c38ee74d71f6c737c55e0734e897271b26d7f6f7b8ee46ec9cb006d71d6ff6cf869db6c51e2236c0746636bf74f2a6a0584906870c67f682292e267022811
  | 6, 2 => 0xf89d1b84f879bf90f85515e8f723fbb2f5ef671bf512d775f366bbbaef47644aef422d6bedde7b83ec0932f2eb31d2f1eabdc861e9e0d991e9bba6d3e87edf9be86bfbe8e704dad0e6679408e4feab41e4eeb0dce36ba4f1e20fc557e20f2fc3e1908c19e0ea4aa5dfe76bf6dea6f372de13410ddd6cff99dc0f7aadd85822b8d839cd88d705fe79d6db500cd3d674b4d2dc819ed12d4ba0d090d974ce262e37c89c9ba1c53ab1d7c51f5095c4c158e1c2df3822c19c5ebec09c0d74c0372637bf643240be515cd6bd6133febd2419cdbb636b47
  | 7, 0 => 0x162a77ff159a4f2c14b3038714415da413fc2c5113870ab21385109f133f340b1327c2ea124b489e11a83f7a11925abc1135b87b10cd78f010c61fff107ee145106f59aa1066cc861035a7921010acfc0ff995ac0fb2c18e0faa77de0f618e650f22631f0e9f10b40e820af00e150fb00de7e27f0d5877940d2175f20c902a490befe3130b7a9a260b6c7e5f0b691bf30b37ca880b125a9b0af09fa90aec1de60ac3c2f00a35e04f09ef598909cf7e1109a42ae609a3bfc109a2783c0940c2920935c21c0891d3ec08188a6807e64fbd079d593f07950f8f0765b01d067fba650679547204c9b6e704892bf4032ae2240247ab310217f6ea01db182600a61875
  | 7, 1 => 0x2b8d7b032b51879f2b3117002adb17f52ad8a0572a84f4352a695e602a23f4e029cf483329bb75212975de822904cf2528c575b728557edd28354ee3282aaa3b2814a99327e2bb6527daf6192757f5d6274327e3271b948827081a1826f794152634f4c425592b36253a2559251ff9a02457c97323f9ae8823daaaca237b0ade22b8d0112264a4d92239875a2179fbd5216076332155d0df20b3f9e7209172372024fee32014f6c61fffbe7b1ffdbfd21fdd55ed1fd36d2d1ed92b151e2849d61dafb77b1d79596f1d5524821baa94c31b556d811afada881a42a17d1a20e2ee19a7c30b18f07d3e188ddd5717650aec174d791117352684170455be16f31bfa
  | 7, 2 => 0x3b38293d3b1ec6503ab1f0823a8e26883a52722a3a06c17839ac2e7f39920fad390fcfdc38dddf4338087fa73737d64936d8025a36c27c4136b585e2366d206935fecd0835eac76035ad2d64357a787a35513a7f353188ad34f2d6df34dbcbf634b92a0c343c79b933abf1fe33aaa62733444f003315346132c67f7432988ce5328181fc323ef60e32385ea931fd01b2318250eb30ea050630e7574830c187482ffa5d812fe70c722fa77c282fa12ac32f8cbdb42f6d5e252f40cafe2f3605002ebbdde12e22eb642df3b1b72d46e0c92d1c51b62d13142b2cc663a72ca847262c9534402c8965cb2c4f33532bf70fc82bf013192bd1ffa62bcb58562bba257a
  | 7, 3 => 0x5230629b51bb169f5149e0dc50767cff5053c1a2502950cc5021fac9500285444fdab0ff4f6337d84f4a9ac84ec64ed34e5c30d94df9a1684de81f684dbb2ffa4db7fa7f4da34dc14cb435194c37c6724bf834c04bc468224b5f680a4b526d134b4903c74aa167104a43093d4a256f29498c6bec496638ed4950925948f312d648f1714b485b9b8f48471d1647d4fca947a1cc1a4776b23b472c79c246dbfe32466e1b244575c7ca45381c64452a8d1e438943f443873265436df6ca434e2aa442d04324428bfec14267da79426384a341c196ce417fc09440f34792400f8be3400d907f3f674cd43ecaee313e96e1f93d6d90453ced208a3bfd6cdf3b48865e
  | 7, 4 => 0x6a58b33e69fd81c76884795d6861f12768196025673ef0156732415f66e948406622f0a96617eb9e654e7b8d64e4a61b64271bc163b00b98630a18df62fa3f2961e7721761d0533a61b2090b613d779f6069481f603ef22460171ebd5faec6035fa4a91b5f57bf115ee5f0345ed23b835e0842b65dde03f45dc02c935d9a97c35c7a3f085c39152f5bde2c915bb5aa935ba7b3515b6771f65a5ddc5a5a11f82659e6eac6594aa4c2593190ac59131a605907a1d558fc3f3e57973c49576d74ab5746a60f568cc1dd5682f50d564f3cfc5638337355e5f96d559d21375595cf5455451b4a54c5c3a1545a9bac5341691552f4068052b2bba452a49ade5287a1b4
  | 7, 5 => 0x828287ca817ed1328150ff1981039ef480fa3ff280b9885780b0ace9809451947fee75a57e69d7817e0913087cff4c067c71808a7c0960437bf7a0887bf4613e7bf363917b0fbf7b7ad0fef87a3357507a29086879945916798842d376b37fda763b0d3e762ce7f9762c3d8576048d3e75997a107596029f7538e7a874cdec9b74a2ac7f743d0d7a73cf131873c3aba073a8c54e739859d47318b3507294d837728b6a447151c986713c407e70a87291708c04e06ffacb6a6fc629b76f5514796ef1ab4c6ecd3cef6e93a4626e81ef256e2ca7766e046fbb6dd47e7a6da979336d2938e66c79c3e76c38d4e96c27a52b6bd7c96d6b04a4196ac8f50c6a8a8e1b
  | 7, 6 => 0x97202e20971b8fdd970011f096ec295d967d22f8965f42d895e60261957a4498952370f7947abf1d93be721893a074e59329b46892ee617192bb025b92974956922dcc2591c74ca491b934fc91b217d390e847ba90a02dff909417778fc3ac9c8fc2e59b8f89be728f7116658f6d2afa8f6852a28ef890a28ebddac68e756af48e0c591b8d5206248d1a424e8cd964bb8cb041aa8c4661908bd8e1a98bbaf12b8ad8f9228a87e8498a4a0af689ccbaf589b5f810892ff27389188cf688f805f58876fd14884634b0883da61f87ef607b875bae1686e9adc286b91bde85eadf04859514ce84eb44ee849c6bf68492fcc78481f63d83bc0cd48395fa12836bc0b1
  | 7, 7 => 0xaaf7b587aa660666aa346c78aa0d11a7a9bea70da9ac6137a92d13a9a89ba768a85d9abca82b1c4ca7a959eca70604ffa6b7216ca6563c48a5ecd2b1a5eb437ea593597ca500c3e0a4c49112a40e901ba3fbf24ea3f43a8ba3b46c57a37f2e3ea2feb719a2d7f20ba2ccd645a26a4718a1e98882a1b458e3a1808c45a03f6afba037214ba016b766a00af08b9fc2967e9f7181e09f3403d49f1ea91d9e9fc99c9e5a14da9e0341399d12b76f9d0baa739cbd756f9caf28c39c9822559c833c3a9befbcf09b11dea19b0d9c679afabf3e9a7d5cfc9a7c02f69a3e723999dcb4f3999572f698c73ed098aede1498935c5e984822e497826af9972ba97397258909
  | 7, 8 => 0xbe57f228bd56e148bd2e868dbd13b98abc83d1adbc7cbc86bc5c52a1bc315068bbf5bfafbbf4ab4fbbc40b66bbc3745abb1f6992bafc974ebae25455bad43c93bad2be9dba99dcc8ba4022f1ba0287efb9e58ff8b9bed186b94cd0e8b895ebd7b87874a3b7d46b43b7b5fe2fb764878cb72246f2b6c19e31b6a0808bb6925245b633bef0b5e996d6b5b165e7b5a020d3b59b6368b55bb435b54488cab5191e3eb50cda0bb4812493b39cec44b369570fb340fc54b2c32d25b2c13eabb2bd564eb2b322e4b271c022b17cad53b0d173beb0125224afae72acae3c60e8ade1cdefad5428b2ace5c93aacbb9326ac9d4b7eac9838f9ac5bd2c7ac574cb8aba21d90
  | 7, 9 => 0xd1a91410d1834255d17ff0ffd1740445d15ac8aad122d2a6d0e504acd0a890fed0a2f2ecd045cd86d0298d22d01ebc8fcfc95142cf57979ecf19ba4bcf007eb0ceb75b5dce70edc0cd7b9949cc9c318dcc864a19cc669e25cc660926cc319639cbfdc99bcbaf31f0cb4ddb4bcb214f4fcadac889ca483f32c9c5cd65c9505111c945605bc8807e8fc87af868c873b82fc7155fabc6ab4321c620ae6ec5f8f7c1c5d78b1bc5c38ed1c5687563c56630fac510c30fc50741ccc4d47b91c39b3570c38638e4c3246cf4c2e1893ec2dee86bc2cf61aec2c5603ac23c49c4c1faf847c1daae58c1d53d34c17e92afc0c02312c0b23c22c0659019bffa0792bfa0ae4d
  | 7, 10 => 0xe3342eb0e329c42fe25d25b7e24be533e1db59c8e1a4f3d6e19905d6e1693d9fe15b21d8e0a04c60e0951d45e091dd9ee02fe6a6dfdd4bbcdf75648adf58acbddf565032df40e43edf3923bedf32c877df0681a5de50faa1de409382de1622acddf24ff3dd2b985edd17d239dcf620c1dcc11cffdc62365ddc40dd8fdc154f48dbe64988dbbbd8b2db354156db2e107dda312c59da204c3fd9ec8cf9d9c529f5d9521e35d85866f3d82d9777d8124109d7cfe505d7b888aed6dfe4e7d685be2cd661ee86d62b2b33d61f5ae6d615db83d5b7f70fd475fa2fd41d58d6d4035e0ad3c5372bd2f483e6d295f810d27dc9bcd275bea4d24e403bd240b5b8d2306997
  | 7, 11 => 0xfcaae203fc821ce0fc23983dfc160255fba767a1fb914d86fb3de12afb0e9d19fb0084e5fa979d7ffa6d2ca9fa6b12bdfa06cc4ffa01c4e5f9fb3edcf9c94e43f9573119f90298b2f8e643b8f88bc68ff7c64833f7a0f4e2f7502fe2f71e18f8f6e9d742f6ccd831f4694b06f44badfaf412e784f40fc289f40e2feef3cdfd05f373d2a8f264f621f1e5d68df1b5788ff197618bf0dc726cefd19e52ef189e53ee67cfafee4601d1edcb0e42edb1d2a7ec63bf3bec1a55b1ebfa5a3aeb4bb17ae956365ee8c6a878e8773174e83f0724e6a70f3be65dfd23e6503b9ae5d3c32de5abbc3ae5840e29e5784610e4d20265e4607d3ae435a3c2e403b329e35a96c8
  | 7, 12 => 0xff4bb2c3ff0e9892ff0e5f39fe8e9fb3fe427481fe0093cffde85dc9fd998430fd59d46cfd04cf7ffcc55cb7
  | 8, 0 => 0x2fed1c872eeb9d9e2e8161812dba14ed2d9c2f0a2d9095e52d8fa4172d137bb42c6d94d32be090c12a23fcd82a134ad928e43b1e28d33cda278bc274263c19f425050bbd24582c842353bc64227c5c6322643afd212b6303211ed87820ed85b020d44a151fdcceb81ee09f861cf51ab41a69146e1a5449f41a19358c17f479d317beeb921783eafc175364fb166078f41634e8be15ecdf7b14e4c63813e03d4013c22d4213525e141297dbf812034bf4117479b210cf47f7102bbd8d0f6354fd0f4b63b70ea43b7c0ea2ab780e5087eb0d0d0f390cd062b30ca807f80c7be21b0b006cfe0a4c40080a1fa6d6093852f1072f7f9a0570b7a902c61e3b0163536b
  | 8, 1 => 0x52ffcd5b52f4ce4052307e335184b1505148bef54fd860234fd261444ef8d9b44d7b386b4d6518eb4d2c78994c976bcf4c3ede224bda97b44bb054c54b9d19a84b9cd3284b8cf7014974c047488128734763d5124747e7a84729fcca46b54ddb46a7880d454ab35b451304ac44a1f912438943f4420128524129e34b40cb005240bb73743fa2db913ea9d6383e70b6583b20111c39a40a0839a231d3394f079338b598033842a06a382406ff379bce5137933a553758d8c136703f8936703943360b263135fd664935d77e8e35ca05f6351f4ba534fd8f9434a6bbf3348ca9593415ef4933af252d3380ffa732c6f131326090e231b11721316461b03158e5f7
  | 8, 2 => 0x709007b370253891700d6a296f96aa0c6f9042026f3bee466ddf391b6d2938e66ccea5ed6ba5f3e66af684036aad1ab569a020e9698745fb6921447667fe436467887f6666a00faf65a3f96a655ad617641f14036342d33f630983e062fb681962a144556256236e6252acaa61c4ca09617e43435fe8db155fdbcaf95f9c88fb5f2c42f95f23f9495f09e6af5ed814615e76f40d5e46c38d5e39d9dc5e10b92b5d2960755d220a4f5d16d8ca5cf92bd15c2d37a15c09abb45bd6234d5b77f64b5b104e755b0a368f5b0107145abc8ed05a659f515a3189ca59ad0f6d5968daf458afec95582b812f5790b90a569d824c555817c95464510053ad0ab153203740
  | 8, 3 => 0x8e53f6198e446f9c8e158a828dd25d7f8d1ef3018d0962348c5352438c2c63ac8bf9ac1f8bd5dd3d8b0f80e88af699a08ab1aaa88a59084f890870db88d988be88895147887fc317873abcfc87229b2986f6d09986b12f5d869920c3863e8dca85d3cf87846c584a84554d618379858d8324efd282912c53815e91d77f1aac2e7ee6df907ee18e567e439ce07e29b6107e29734e7dc3de7e7dbe67387caee35a7be224367bc5fc4b7b6994847b4f81ea7a4a86af79fe75a0796de2c778ef5fed781bbe88781b5a2d77d5462577a9b5ef75ae762f7551ef9774e40e3c73e2a59b73d6544573c806ee7349f8067289c442728000f8726fb1a871d18b3771219ea5
  | 8, 4 => 0xb7f3667ab7304f88b6e81122b6b87180b6a9a102b5582d9eb2eae545b2de2e72b12b8a76af93f7f8aea6f46eae0840e0ac857047aba938e9aba72f48aa2928b5a8f285a3a7699ab9a6ca2c42a69ea38aa693bdeea3d2fef5a3a5a005a35d48d6a2dc573ea23a47c4a22ad984a1227608a01ea3699fdffdca9dbed3489d5b548d9d4346a79d1ccf2c9c8471599c702a6a9c0fc3bf9b35b8879ac5a49b9aa275e79a24df759a1ae87b99f35381999d40fd9856c76d980b97869749932f973ed327971b78fa94a40e8993ef512a92c712f79247594f92251e7691e15be4913ca0a8913b183990bb5efa909eb996906cc8fd9016997d8f76f72b8f2bc7448e9eb3de
  | 8, 5 => 0xde1a2cf5dd836026dd5b6bc8dd2d8388dd2676c2dcdb46dbdc63cb42dc3c4b8bdbfc84aadb9cc1d4db6181a4db194a79dacbd15ada117184d92f797bd90dbaecd8bf007fd8233b4ed76b586dd7575791d548069cd513ef94d4289873d422d79ed303e22ad2093797d1c2410ad157a9bfcf7e006acf2a06eacbeb459bcb29cfb9caa8a944ca4e20e1ca30b375ca0f6bfbc9c2ec3ac610d8dfc4c3a943c42f1e97c3b68ee5c39c7c4bc2938dd3c2797b39c1c7c6d9c15b53dbc068b8e9c01f313fbfa849dfbf6fd654bf45b7d7bdfb7090bdab94d2bcfa3e40bceb6dddbcd86f7ebc61b383bc25a7b5bc234ea6bb6cf243bb004d94ba7e2584b8a6039ab816bc4a
  | 8, 6 => 0xff350b83ff27f417fea82cddfe1aa226fe120a71fc53be82fbb7c077fba678c4fb8c9ad2fb615ed6f9a74440f88aecd1f7e6fda7f7705476f5fca222f5d284e5f4d26aa8f4abbd70f43e127df43ab31cf3af6996f2d80fa1f20aecb0f1551f9cf0c136c1efd70c9eef56e089ef463ff4eeeb9debeee682d4edc89cd9ec7d476eec06ed34eb96dffceb6e52dfe956365ee8d3dd55e86b9dcae7a23e5ee7489cb8e715d5c7e6f73c5ce6666fb2e5439b84e4ee52bee4326305e3db6be9e267e2dce25122e0e144e1cae05891e7dffc3c88dff6d8e6dfdbee33df80c0bcdf7e4a35df632782df3590d5df333469deea97d0ded08536
  | 9, 0 => 0xf4ea3e47f1b3c92fe2409462e0183b01dec9a6b6ddcd7784d54d50f2cd3d5fe9c45d8fa7b777c4cfb398956eb0f7c4aeac905a35aa83b7faa4f402a5904481bd867a875885e9baae7be7163e6992b6f74d8b8bdc4328eb013d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f7158a5a4a1467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000fffffffffffffffffa00fa00fffffffffa00fa00ffff0000ffff0000ffff0000ffff0000ffffffff00000000ffffffff00000000fa00fa00fa00fa00fa00fa00fa00fa00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00000ffff0000ffff0000ffff0000ffffffffffffffffffff0000000000000000
  | 0, 1 => 0xfffffffffffffffff0f0c0c0f0f0c0c0ffffffffffff0000ffffffff00000000ffffffffffffff00ffff0000ff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffcccccccc00000000
  | 0, 2 => 0xffffffffffff0000ffffcccc00000000ffffffffff00ff00ffff0000ff000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0fffffafaff00fa00f0f0f0f0f000f000ffffffff00000000ffffcccc00000000fffffffffa00fa00f0f0f0f0f000f000ffffffffffffffffffff0000ffff0000
  | 0, 3 => 0xffffffffffffffffc0c0c0c0c0c0c0c0fffffffffafafafaf0f0f0f0f0f0f0f000ff00ff00ff00ff00ff00ff00ff00ffffffffffaaaaaaaacccccccc888888880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffff00ff00ffffffffff00ff00ffffccccffffccccf0f0c0c0f0f0c0c00000000000000000ffffffffffffffff
  | 0, 4 => 0xffff0000ffff0000000000000000000033333333333333333333333333333333fffffa00fffffa00fa00fa00fa00fa00ffff0000ffff0000ffff0000ff000000ffffffffff00ff000000000000000000fafafafafafafafafafafafafafafafaffffccccffffccccffffccccffffccccffffccccffffcccccccccccccccccccc
  | 0, 5 => 0x5ff05ff0000000005ff05ff000000000000ffff00000000ffffffffffff0000ffff00000000ffff0000ffff05ff05ff05ff05ff05ff05ff05ff05ffffffffffffffaaaaffffffffaaaaaaaaff00fa00ff00fa00ff00fa00ff00fa00ff00ff00ff00ff00ff000000ff000000ffffffffffffffffcccccccccccccccc
  | 0, 6 => 0xffffffffffffff000000000000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffaaaaff00aa00ffffaaaaff00aa00f0f0f0f0f000f000f0f0f0f0f000f00000000000000000003333333333333333fafafafafa00fa00fafafafafa00fa00fafafafafafafafac8c8c8c8c8c8c8c8ff00ff00fa00fa00ff00ff00fa00fa00
  | 0, 7 => 0xfffffafafffffafaffffc8c8ffffc8c800000000000000000f0f0f0f0f0f0f0ffafafafafafafafa0000000000000000ffffccccffff0000cccccccc00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cccccccc00000000cccccccc00000000ffff0000ff000000ffff0000ff000000
  | 0, 8 => 0x505000005050f0f0f0f0f0f0f0f0000cccc0000cccc0000cccc0000cccc00000000050505050f0f0f0f0f0f0f0ffffffafafffffafaf0f0f0f0f0f0f0f0ccccc8c8ccccc8c8c0c0c0c0c0c0c0c0ff00ff00ff00ff00ff00cc00ff00cc000000000000000000ccccccccccccccccffffaaaaffffaaaaffffaaaaffffaaaa
  | 0, 9 => 0xfffffffffafafafaccccccccc8c8c8c8ffffeeeeffffaaaacccccccc00000000ffffeaeaffffeaeac0c0c0c0c0c0c0c0cfcfcfcf8a8a8a8acfcfcfcf8a8a8a8affffffffffffffffffffccccffffcccc00000000000000000000ffff0000ffffffffffffff00ff00cccccccccc00cc00ffffffffffffaaaacccccccccccc8888
  | 0, 10 => 0xf0f0f0f0f0f0f0f0ffffffffffffff00ffffffffff00ff00ffffccccffff0000ffffccccffff0000f0f00f0ff0f00f0ff0f00f0ff0f00f0fccccccccccccccccc0c0c0c0c0c0c0c0ffffffffaaaaaaaaffffffffaaaaaaaaffffc0c0ffffc0c0ffffc0c0ffffc0c0fa00fa00fa00fa00f000f000f000f000
  | 0, 11 => 0xffffffffff00fa00ffffffffff00fa00fffffafafffffafaccccc8c8ccccc8c8ff00ff00ff00ff0000ff00ff00ff00ffcccccccccccc0000cccccccc00000000ff00fa00ff00fa00fa00fa00fa00fa00ffffffffff00ff00f0f0f0f0f000f000ffffc8c8ffffc8c8ffffc8c8ffffc8c8ffffffffffffffffffffffff00000000
  | 0, 12 => 0xffffffffffffaaaaffffffff00000000ffffffffff00ff00ffffccccff00cc00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffffffffffafafafafffffffffafafafafffffafaff00fa00fffffafaff00fa00ff00fa00ff00fa00f000f000f000f000ffffffffffffaaaaffffccccffff8888fafffafffafffafff0f0f0f0f0f0f0f0
  | 0, 13 => 0xff00ff00ff00ff00f000f000f000f00005050505050505050505050505050505ff00ff00fa00fa00f000f000f000f000fffffffffafafafaffffffff00000000ffffffffffffffffc8c8c8c8c8c8c8c800003333000033330000333300003333ff0000ffff0000ffff0000ffff0000fffffffafafffffafafffffafafffffafa
  | 0, 14 => 0xff00ff00ff00ff000000000000000000ffffffccffffffccffffffccffffffccff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffaaaaffffffffffffaaaafafaaaaafafaaaaafafaaaaafafaaaaaf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffffffffffccffccccccccccccccccccffffffccffffffccffffccccffffcccc
  | 0, 15 => 0xfffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ccccccccccccccccccccccccffffffffffffc0c0ffffc0c0c0c0c0c0c0c0c0c000000000555555550000000055555555ffffffffffffff00ffffffffffffff00ffffaaaaffffaaaa0000000000000000ffffffffffffffffff00ff00ff00ff00
  | 1, 0 => 0xfff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000faaafaaafaaafaaafaaafaaafaaafaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f00000000000000000fffffffff000f000fffffffff000f000fafafafafafafafaeaeaeaeaeaeaeaeaffffaaaaffffaaaaeeeeaaaaeeeeaaaa
  | 1, 1 => 0xfcfcccccfcfcccccfcfcccccfcfccccc0000000000000000ffffccccffffccccff00ff00aa00aa00ff00ff00aa00aa00ff00ff00ff00ff00ff00aa00ff00aa00aaffaaffaaffaaffaaaaaaaaaaaaaaaaffffff00ffffff00ff00ff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaffaaaaaaff00aa00ff00aa00ff00aa00ff00aa00
  | 1, 2 => 0x5555000055550000555500005555aaaaaaaaaaaaaaaaffffffffffffffffafafaaaaafafaaaaafafaaaaafafaaaaffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000fffffffff0f00000fffffffff0f00000f0f0f0f0f0fff0fff0f0f0f0f0fff0ff0000000000ff00ff0000000000ff00ff
  | 1, 3 => 0xfffffffff0f0f0f0ccccccccc0c0c0c0f0fff0fff0fff0fff0f0f0f0f0f0f0f0ffff0000ffff0000ffffccccffffccccff00ff00ff00ff00fc00fc00fc00fc00aaffaaffaaffaaffaaffaaffaaffaaff33333030333330303333303033333030ffccffccffccffcccccccccccccccccc0000fafa0000fafa0000fafa0000fafa
  | 1, 4 => 0xfcfcfcfcfcfcfcfcccccccccccccccccccccccccccccccccffffccccffffccccffff0000ffff0000cccc0000cccc0000000000000000000000ff00ff00ff00ff0f0f0f0f0fff0fff0f0f0f0f0fff0fff33333333333333333030303030303030ffffccccff00cc00ffffccccff00cc00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 1, 5 => 0xfafafafafafafafaaaaaaaaaaaaaaaaafffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000ffffeeeeffffaaaaffffeeeeffffaaaa0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affccccccffccccccffccccccffccccccfffff0f0fffff0f0ccccc0c0ccccc0c0ccccc8c8ccccc8c8ccccc8c8ccccc8c8
  | 1, 6 => 0xccccccccccffccffccccccccccffccffaaffaaffaaffaaff0000000000000000fffffff0fffffff0fffffff0fffffff0cccccfcfcccccfcfcccccfcfcccccfcfaaaaaaaaaaffaaffaaaaaaaaaaffaafffffffffffffffffffafafafafafafafaaaaaaaaaaaaaaaaaaaffaaffaaffaaff30303030303030303030303030303030
  | 1, 7 => 0xfffffafafffffafafafafafafafafafaf0f0f0f0f0f0f000f0f0f0f0f0f0f000fffffffffff0fff0fffffffffff0fff0ccccc0c0ccccc0c0ccccc0c0ccccc0c0000033330000ffff000033330000ffff00000000000000000000333300003333ccccffffccccffffccccccccccccccccccffccffccffccffcccccccccccccccc
  | 1, 8 => 0x55550000000000005555aa00aa00aa00aa00ff00ff00ff00ff00ffffff00ffffff00ffff0000ffff0000ffffccccffffccccffffcccc000000000000ffff0000aaaa0000ffff0000aaaaffff0000ffff0000ffff3333ffff3333aaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfcccc
  | 1, 9 => 0xffffffff00ff00ffffffffff00ff00fffffffcfcfffffcfcfffffcfcfffffcfcffffffffff00aa00ffffffffff00aa00aaaaaaaaaaaaaaaaaaaaffffaaaafffffffffffffffffafafffffffffffffafaffffccccffccccccffffccccffccccccfffffafafffffafaffffaaaaffffaaaa0000ffff0000ffff0000cccc0000cccc
  | 1, 10 => 0xfffffffff0f0f0f0ffffffff00000000ffffff00ffffaa00ffffff00ffffaa00ffffffffffffffff3030303030303030ffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbfffffffffafaaaaafffffffffafaaaaa00000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 1, 11 => 0x3f3f3f3f3f3f3f3faaffaaaaaaffaaaaaaffaaaaaaffaaaafffffffffffffffffa00fa00fa00fa000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0affffffffffffaaaaffff0000ffff0000ffffccccffffcccc000000000000000000003333000033333333333333333333ffffffffffff0000ffffffffffff0000
  | 1, 12 => 0xffffffffffaaaaaaffffffffffaaaaaa00000f0f00000f0f0f0f0f0f0f0f0f0ffafafafafaaafaaafafafafafaaafaaafffffa00fffffa00fffffa00fffffa00aaaaaaaaaaaaaaaafafafafafafafafaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a00f0f0f0f0f000f000f0f0f0f0f000f00ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 1, 13 => 0x505000005050000050500000505f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0cccccccccfcfcfcfcccccccccfcfcfcfaaaafafaaaaafafaaaaafafaaaaafafaffffffffaaaaaaaa0000000000000000fffffffffffffffffcfcccccfcfcccccffffffffffffffff0000333300003333fffffffffffffffffcfcfcfcfcfcfcfc
  | 1, 14 => 0xfafaeaeafafaeaeafafaeaeafafaeaeafffffffffaaafaaafffffffffaaafaaaffffffffffffffffffccccccffccccccff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccccfcfcfcfcfcfcfcfaaaaaaaaaaaaaaaaffaaffaaffaaffaaffffffffff00ff00fffffffff000f000000000ff000000ff000000ff000000ff
  | 1, 15 => 0x33333333ffffffffff00ff00ff00ff00ff0fff0fff0fff0ff0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffffffff00ff00ffffffff00000000ffffffffffffffff0000cccc0000ccccccccc0c0ccccc0c0c0c0c0c0c0c0c0c000003f3f00003f3f00003f3f00003f3fffffffffffffffffffffccccffff0000
  | 2, 0 => 0xffffccccf0f0c0c0ffffccccf0f0c0c00000000005050505000000000505050500ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccfffffffff0f0fffff0f0ffffc0c0ffffc0c0cfcfcfcfcfcfcfcfcccccccccccccccc000000ff000000ff00ff00ff00ff00fffffffafafffffafaffff0000ffff0000
  | 2, 1 => 0xaaaaaaaaaaaaaaaaafafafafafafafafffff3030ffff3030ffff3030ffff3030fffffffffafafafaffffffffaaaaaaaaccffccccccffccccccffccccccffccccffffffffffff0000cccccccccccc0000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0fff0f0f0fff0f0f0fff0f0f0fff0f0ffffeaeaffffeaeaffffeaeaffffeaea
  | 2, 2 => 0xff00ff00ff00ff00cc00cc00cc00cc00ffffffffffffffffffffffffff00ff00ffffffffffffffffffffc0c0ffffc0c0fffffaaafffffaaafffffaaafffffaaaffffaaaaffaaaaaaffffaaaaffaaaaaaf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0fffffcfcfffffcfcffffccccffffccccff0fff00ff0fff00ff0fff00ff0fff00
  | 2, 3 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc0000000000000000ffff0000ffff0000fffff000fffff000fffff000fffff000ffffffffff000000ffffffffff000000000000000f0f0f0f000000000f0f0f0f00ff00ff00ff00ff00f000f000f000f0ffffffffff00ff00ffffffffff000000ffffffffffffffffffccffccffccffcc
  | 2, 4 => 0xf0f00000f0f00000f0f00000f0f00000000ff000000ff000000ff000000ff000f0f0f0f0f0f0f0f0000000000000000ffffffffffffffffff000000ff000000fffffffffffffffffffffffff0f0f0f00000f0f00000f0f00000f0f00000f0f0000000000000ffff000000000000ffff000000000000000000000000ffffffff
  | 2, 5 => 0xffffffffffffffffffffffffaaaaaaaaffccffccffccffccffccffccffccffccffffffffffaaffaaffffffffffaaffaa0000ffff0000ffff000000000000000000ff00ff00ff00ff00000000000000000000000000000000ff00ff00ff00ff00fffffffffffffffff0f00000f0f00000ffffeeeeffffeeeeffffeeeeffffeeee
  | 2, 6 => 0xffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffffffffffccccffffffffffffcccc00ff000000ff000000ff000000ff0000fffffffffffffffffffff0f0fffff0f0ffffffffffffffffffffffffcccccccc
  | 2, 7 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffffffffffffffff000f000f000f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x100a030c801430040280c04a1708054180a507058180b05283820150a029408050982c00a120280c1800502014220b00283820030602d408050183c00a0e06830160a502014060904281406020380140c040280800a040180802005
  | 6, 0, 0 => 0x90402a0c0509d830040280c182660200c120b0080180805128301600602090180b0508d830040285444026020840a150f001808050183040006090142a140500181c100a82c141b602014060c0f8018301202854180a602054181c00801808050f02c3a006020142a1c0d801834040285014006
  | 6, 0, 1 => 0x2014600905801808050602c5e00608054180b050b980805060a05800602054180b050b5808050a8883200602014540c140018080c058b0020061583820150602d8082a0602c02006020402a140509d81c1014830160a60c01042050183180c040282416006020140609140018300402854280a6
  | 6, 0, 2 => 0x20fc0a1506001824150602802006020142a0b1f0f5808100a830780a6090142a0a0d801830040280c183b60c0100a03060e9830040280c18396020e0180b050dd80805018d816006020d40a34058018080501830660060201464090580180815060c40200602058180b0509d80a030482c0e006
  | 6, 0, 3 => 0x20142a0b2380180803060048c006020142a0b2280180840028542800602054280a0080181c050183016006020142a4421801808030609802006020543c0b008018240521030140060c0100a030610580a15060c40e0060205444020080182440028541800602830162c0380180a2a0602c0e006
  | 6, 0, 4 => 0xd0100a4405801830040280c161b6020142a0c27801808050a8309c00602084060c008018340402824163d6020142a0c26801808050a930360060712c2015060298084b0280c1800609014520c05001808210280c3600607054180b05129808051a12414006000100a0301001408050a83090006
  | 6, 0, 5 => 0x200c183900801808152a02c14006020140609298018a40e08054180b6020840a15048f580a150a0280e0060c01808050602d830040280c18286020142a2204821808052202c3a0060c010060c05805808510280c18006020142a441300180c0410814180060201412500580180a15110080e006
  | 6, 0, 6 => 0x20142a2207801808050a824620060c014060c0581d83004028c0180b6020840a320600180c58028301600602014060b1f001830040280cae0b62b038200c05829808550280c1800602014120b1600184205018300e006020840a300600180803060ec020060201454090580180803060e802006
  | 6, 0, 7 => 0x20142a0c2f001808030586c0200602014180b0517581c100602c141d6070402a0c0509980c04028d0160060d038200c0582980805060703a006070402a0c2e029808052d8d81600602014445a05801808050a91076006070402a220602d808050a91072006021640a030600183004028c8180b6
  | 6, 0, 8 => 0x20142a0b05195808150482c023d6020840a030480180c0402830500060c0100a150607180c040602c02006320100a150100180803060a0020060218c0a0c05801808052218816006021840a150600180c040282c3600602014c00b0e80180805018244c0060201406280d8018be040283016006
  | 6, 0, 9 => 0x90142a220600181c100a830760a6020840a030100180a03060a00e00602014600c1400181c100a830720a602040060c0589d8060c058040e006020c0180b008018340402830620060280c161b038018a40402854280060c0100a030482d8086802854040060d19c0a0c05801808660283014006
  | 6, 0, 10 => 0x2854880b038018080501830100060c0100a0c058b180a150482c0e3d60c0100a2a0602d8080501824760060201406091d0018080501830d60060201406091c801808051a02c1437602014060c35001808051903050006021a4180b05001808210283058006020840a2a06001808320602c02006
  | 6, 0, 11 => 0x8050f1b4160060d1b00a0c058018300402854183160d0100a220100182405060283a006
  | 7, 0, 0 => 0x1480805180301600700010f00c058280277700010ec053a83014007001d0082102854180070006008050a904141b700068080b0506c02007000100a0c2d02c14007000142a730602c0e0070006008050a9c8160a7000102a22060a002007000680805061c414007000100a220482c3a00700010e0050a830140070014808100a8301627700014186f058280e0070006008050a830166e7
  | 7, 0, 1 => 0x14808050a830d40070000008050182c36006000380a150582836007000100a15060ec00797000100a15061f4140070006808051402836007000100a15061f0140070001080053c03016777000100a150586cf6007000102a0a1306c020070006808400282c36007001e808380602c140070001044030602c0200700068080519030160070001020050183016007000100a15060e400797
  | 7, 0, 2 => 0x1080050586c3a007000142a0c050cc0e007411600a150602c140080001042050a88812007000102a0a0d8048c00700060084002854184170006808400602c020070001808051103016007000100a150620450007000100a150620050007001fc08050a9f81400700010160a0d87402007000100a0304830160070006008150610414017000100a2201830500070001080050a89836007
  | 7, 0, 3 => 0x10800c05874020070001096050a828360070000008050183050006000142a36058280e007000100a15060a0f6007000102a850602c02007000142a0c05a100e0070019008050602c3a007000680840028305000700010801506098020070001042050a82414837000100a280506c3a0070000008030602c0200600068080c140280200700060e80402854180b7000102a0c05804f6007
  | 7, 0, 4 => 0x109640028541800700010800546030160070001042400285436007000100a0c05a2c3a00700010961506028020070001042150506c02007000142a220586c0e007000100a8a1103016007000108005060a03a0070006008050a888120b70001512150602c0e0070006808054403016007000101828050740200700010420543a1814007000100a154283050007000000c040283016006
  | 7, 0, 5 => 0x6008050a830144670000008050a824163d6000112893060a01400700010d0050a8304c00700010a2050a828360070006808050602c143770006924050602c140070001020151103016277001900821028541800700060080543a18160a7000100a91058292000700054440c058040e007000142a8f060280e007000111c050a8301400700068086802830160070001042050aa3418007
  | 7, 0, 6 => 0x102a0c05805300070006808050602c003d7000100a15060992e0070006008050a8a0141b700014f00c058280e77700010a21506028020070006008050aa34180b7000100a15060a03800700060084002854161b700010d0050602c3a0070006808050602d2e00700258300402854161b7000100a1505a54360070001042050a888040070006008150582836017000142a22060a00e007
  | 7, 0, 7 => 0x100a15049f814007000100a9c060a0140070006808050602d360070025830040a830160170003808100a830160a70001080050a83132007000100a1511030d4007000100a1506029340070001096052103014007000112805018301600700010a240028541800700060c80402854180b7000100a8a060284c0070001444030602c0e0070000008050a91016006000102a0c4c82802007
  | 7, 0, 8 => 0x6808a10283014007000100a03060a016007000100a151102476007000102a0c5002802007000100a151102474007000600815060a01401700014160a0d8740e007000100a1511030d60070006808100602c14277000100a150627c14007000100a9e058283a00700060089d02854180a70006008400a830160170014808050a83004007000100a151102472007000100a0c058752e007
  | 7, 0, 9 => 0x30160a0e8040e00700010d0210285418007000142a850602c0e0070014808050a830400070006008a602854180a7000102a0c29828020070001096150629414007000100a0c05829487770006808050582946007000000a030602c0e006000100a1506029440070001080050a831400070001042050a8501400700060084002854182870000008051803016006000102015060284c277
  | 7, 0, 10 => 0x141828050740e0070006808050183016007000100a150586d56007000100a150586c00797000100a15110301000700148080555054180070001080050a8314e007001000a0c058740e007000100a15062a4140070001080050a83150007000ac08050a830160070006008050aa20180b70001080050a830a600700010200c058283a277000ac1c050a83016007000102a0c5382802007
  | 7, 0, 11 => 0x1080050a8ec3600700060086802854180b7000115c15568a014007001480821028303a00700010aa050a828360070012c0a15060280e007000840a150506c0e00700011585502854180070001080050a8e436007000102a3b0506c02007000142a0c058285c007000100a154307c1400700010960514830140070000008051903016006000102a390506c0200700068080506028d4007
  | 7, 0, 12 => 0x102a0c052c002007000600a15058283607700010aa40028541800700190080518030160070008480050a8300e0070006008050a83016977000108015060ec020070001128051a02c1400700010aa150602802007000842a0c050040e007000108015060e4020070001042050a8313600700251260c058280e007000100a0c05074d40070006808050602d5e0070001042050a830003d7
  | 7, 0, 13 => 0x4820050a83014007000100a0c0587400b67000602a0c0582802077000100a0c040283a007000116a054302c140070006008050a830169b7000100a15062d014007000142a0c4c8280e0070006808050602d66007000102a0c059b802007000100ab201830160070001080050a83160007000100a1506028660070014808050a830fc00700060a40402830161d7000100a150602d62007
  | 7, 0, 14 => 0x112805430ec140070001080050a9c816007000115c050183016007000102a0c5c82802007000142a0c500280e007000600a15060a014077000100a220602d20007000100a0c5c0283a007000102a7205828020070006080050a83016077000100a15060f0140070014808050aa80360070025830050a83016077000100a15062dc140070001042050a80c18007000100a15060a0dc007
  | 7, 0, 15 => 0x6008050a80c180b7000100a150f03016007000142a0c538280e007000100a15110304000700060a404108142a0c7001480805148301600700010d0050a83076007000100a150602976007001d008050a82c360070001042050a8315e00700010d0050a83074007000100a15390a014007000100a15060297400700010d0050a830720070019c08050a83016007000100a15110303e007
  | 7, 1, 0 => 0x100a155f8d8160070006808055f02c14007000100a15060ed2e0070006808050600814007002f408051a02c14007002b82aad058280e00700010aa100a83014007001d008150602c02007000100a8a060e4140070006008050a831780a7000100a15060e52e0070001808050183016007000100a1506124140070006008050a830146a7000115c050a808140070006808210288818007
  | 7, 1, 1 => 0x68080506080140070001020050a850140070000008050a83038006000102015060e414277000102a0c058058600700060340402888180b70001184050a83014007000100a15060a062007000142a0c0581c0079700010d0050a831780070006008c102854180b7001d008050a83050007000104205110303a007000100a156002836007001480805061bc16007000100a8a060ec14007
  | 7, 1, 2 => 0x60080511030161d7000100a150602d8e0070001080050a82416837000100a1511024500070025834040283016007000100a0c0f8283a0070006008050ab18180b700068080555030140070001042050a8d014007000102a0905828028370001080c50a830160070001188050a830140070006008050a88818267000102015060ec14277000102a220482c020070006008050a830100a7
  | 7, 1, 3 => 0x1192050a830160070014808050a8d8160070006008050a8d0160a7000100a87430a0140070019008050a82c3600700010800543a1816007000100a160602c140070025808050602c3a0070014808050a83066007000100a220182416007000102a0c0500590007000110e860582802007000142a0c059b80e007000001c100a830160a60025808050a8304c007000100a0c100283a007
  | 7, 1, 4 => 0x33408050a8301600700060082102854440c7000100a150602d980070001080050a8a036007000115c051503016007000680805061f8140070019008150602c0200700000080501824160060001096050a830140070032c08050a83016007000100a340582800237000102a280506c02007000102a8d0602c020070001080150586c0200700010420506029200070006808ca0283014007
  | 7, 1, 5 => 0x6808055002836007000108015060a0020070025808210285418007000100a155f830160070006008050602c149070034808050a83016007000102aad05829a20070006008050a830040a7001b008050a830160070019008050a83050007000100a150602da00070033c08210283014007000600805060284c1d7000100a154282416007000119c050a80814007000100a154683050007
  | 7, 1, 6 => 0x6808350283016007003600805018301600700060340410814180a700010d0050a82c3600700069ae050602c14007000100a154882c14007000619e0402830160a700011ac050a83016007000100a1506029aa0070006008050aa18760a700190080501830160070006008050a8303e0a70014808050aa3c18007000100a15060a1a80070033c0a0c0582920007000100a15060a1a6007
  | 7, 1, 7 => 0x14808050586c3a007000100a8a058283600700060082102830141d700010420521030140070001096050a83014da7000100a150a0a014007000100a22049bc16007000100a150586d2e00700010d0150602c02007000115c053782c14007000142a09058280e8370014808053c03016777000142a220482c0e007000100a1506029b2007000100a15440305000700060080555054180a7
  | 7, 1, 8 => 0x100a15110d81600700010d005018301600700148080c0587402007000102015058283627700054160a0d8040e007000100a0c05b783a00700068080539830160070000008050602c58006001481c050a83016007000100add0183016007000100a151103066007000100a150586db8007000000805150301600600011b6050a83016007000150e86058280e00700010d0050a83050007
  | 7, 1, 9 => 0x1042051483014007000680805110d016007000100a1505829c20070006008050a831c00a70006008050a888183b7000102a0c05a6c020070006008050a888183a7001480805060a03a007000142a280506c0e0070006008050a888183970006008050a830fc0a7000100a15060a12e007001000a150586c0e00700060088e02854180a7000100a1506029be007000102a0c05804003d7
  | 7, 1, 10 => 0x1042050626c3a007000100a150506cd400700011c80501830160070025808050a830760070006008050aa80141b70006808050602866007000541828050040e007000100a15060a13600700148084b02854180070025808050a83072007001002a0c058040e007000600805018301600700148082102854360070000008050a830620060006008050ab8c180b70014808050ab8816007
  | 7, 1, 11 => 0x100a0c050cc3a007000100a151b0284c007000102a030602c0200700060080514830160a7000680805062dc14007000100a15062104c007000100a150606414007000104205061bc140070014808210a830020070006808051b02c140070006808050602d080070015808050602c140070014808944983016007001000a15060a00e007001581c050602c14007000680805728d016007
  | 7, 1, 12 => 0x1080050a83178007000100a15741f8140070006008050602d361d7000100a36058283a007000100a1501830500070006808051102c36007000100a0c05a103a0070001080050a830d4007000102a0c5e028020070006808054483016007000115c550a830140070039c08050a8301600700060a40402854161b7000102a0c05004d4007000142a880602c0e007000100a1505829cc007
  | 7, 1, 13 => 0x6808220602c0200700068080547830140070006808050612414007000100a0c05acd20007000100a0c0587400eb7000600805060ec141d7000100a157503014007001a00a150602c0e007000600805061bc160a700060a4040a83016017000102a0c05abc02007000600805060e4141d70001808050a83016007000100a1504028360070014808050a83132007000100a1506029d2007
  | 7, 1, 14 => 0x100a340582920007000142a0c05a5c0e0070001080050a83010007000380a151103016007000102a0c2082802007000102a0c05bb002007000680805110305000700010a2050aa18140070006008050a9cc180b7000102a220609802007000100a150634c66007000102a0c0402802007000100a150482cdc0070014808050a8314000700060a40402854182870006008050a88818417
  | 7, 1, 15 => 0x142a0c05a6c0e007000100a150602dde007000100a22060a03a0070000008050a8880400600010d005150301600700160080501830160070001020290602c14277000102a22060048c007000380a150617014007000100a15770a014007000142a0c0581c003d70014808050a8314e00700010440c05874020070001080050a83082007000100a15063b41400700015140c058280e007
  | 7, 2, 0 => 0x380a15060284c00700068080542830160070000008050a87816006000100a151a0a014007000681c050602c140070001080050a8d0160070001096050a888180070001042050a88836007000102a3405828020070006008050a83014337000680821028d01400700011260c05829e0007001e808051a02c14007000402a0c058280e2770001042050a83000eb70014808ae0aab416007
  | 7, 2, 1 => 0x142a0c051a80e007000100a0c05874f6007000142a030602c0e0070000008050a85014006000603404028d0160a700010180a130740200700060080579054180b7000100a150f8283600700060080544854180b7003c408050602c140070001042151103002007020400a15430ec14008020400a150607c1400800060080506104141d7000000805018304c006000100a0b0506d20007
  | 7, 2, 2 => 0x1080050602d20007000100af50a8301400700068084b028301400700010a2050a8881800700068082102828360070001080050a83004007000100af40602c140070006808240602c1400700010180b0500520007000100a151002836007000108005060983a007000102a0c0102802007000100a1506029900070006008050a888161b7000100a15063cc14007000380a0c058283a007
  | 7, 2, 3 => 0x33c080c05828020070001080050aa18760070001080050a8303e007001fc080518030160070001042050abdc1800700060081511030160170006008050aa3c180a7003d808050a83016007000100a0c14029200070001042051100c18007000142a0c05abc0e0070025808050a82c3600700010180a0e8048c007000102a861d828020070001042053c03014777000102a0c0f82802007
  | 7, 2, 4 => 0x8210280c18006000100a150602da6007000100a151b3e814007000100a15060e5080070001042050a830f60070006034040282c141b7000100a1506029f2007000680821200141800700011f0050a830140070033c0805060a0140070025808150602c02007000109605060283a0070033c084002830160070001042050506c3a0070006008050a888182870006808210602802007
  | 7, 2, 5 => 0x60080505828361d70006034040602c14017000104240028303a007000100a15220301600700068080506264140070006808054882c1400700010420c0507402007000102a0c05005f60070001042050aa1418007000100a151b0ec1400700014440c058740e0070006008050a8284c1b70012c24050a83014007000100a15060ed080070006008051100c180b7000100a151b0e414007
  | 7, 2, 6 => 0x6008050aa14180b7000100a1511024a60070006008400285418267000100afe0602c1400700010a205060283a00700258300402854182670000030040280c180b6000680805062801400700060340402830500a70006008050a830167b70006808057e82c14007000600815060284c01700060340420014180b70019008050a8241600700258301a02014180b700149f8050a83016007
  | 7, 2, 7 => 0x102a0c70028020070006808050629c14007000102a22060ec020070001080050a830fc00700060084002830161d70001206050a830140070006008150602802467000102a22060e802007000100a15810283600700258300402830161d7000100a0c0582a020070001200050a83016007000100a1506029fe007000102a22060e402007000102a0c3f0280200700060080c058283a017
  | 7, 2, 8 => 0x121051028541800700060082102854141b70006808ae5682c14007000142a0c010280e007000102aa00506c02007000100a780183016007000120e050a830140070001080050a831c00070014808050a8241683700010aa050a88818007000100a150602e0c007000600805060a0141d7000100a0c0582a0a007000840a15110300e007000100a150641014007000100a42060a014007
  | 7, 2, 9 => 0x6008210a8301401700010520c058280200700011c8050a83016007000600a15110301607700068080505829c20070006808050602c0079700060089449830160a7000100a15058287c83700148080543a18160070001096050a85014007000100a151102c7c0070001080050aa80360070001020050a830100a7000100b09058283a0070006008050a888ae0b700060084b02854180a7
  | 7, 2, 10 => 0x100a0c860283a0070000008050183072006000100a29060a014007000380a15060e414007000100a150642c14007000100a150602e14007000600821200142a0c70001080051483016007000100a030602c00277002583004108142a0c70014808150586c020070001042050183016007000100a15060980079700010d0050a82416007000142a0c100280e007000100a1504830100a7
  | 7, 2, 11 => 0x10b2050a8881800700010186f0582802007000121c050a8301400700060085102854180a700010183905074020070001142050a830140076c2080a150602c140080000008050183076006000380a15060ec14007000100a0c05874007970014808050a8a0360070000008050183074006002580a150602c0e00700010180b4d87402007000155415060280e0070043408050a83016007
  | 7, 2, 12 => 0x100a1506028d40070001096100a830142770006008050a831400a7000100b100582836007000100a0c378a014007000108005060ec3a007001480815060a002007000102a0c0582894277000100a150602e1e007000108005061bc1600700010aa05060283a007000840a0c050740e0070006808050602cdc007000108005060e43a00700010183b0507402007000100a0c1426c3a007
  | 7, 2, 13 => 0x100a1501824160070006008ae0aab4160a70006008050a8e4141b7000102a0c050cc0200700010d0050a83150007001fc08050183016007000100a0c5b82920007000100a1505a10360070001042050ac48140070001222050a83014007000142a0c3f0280e007000600a0c058283a07700010800515030160070006008050a830a60a7000100a15050cc36007000100a153983050007
  | 7, 2, 14 => 0x100a150602d660070045808050602c142370025830040285418397000122a050a830140070001042050a830dc007000600815060e41401700068080572830160070001228050a8301600700010d0ae0aab416007001fc08050a80814007000142aa00506c0e007000100a150586c00eb7000100a030602c020070001080050a830660070006008050a8ec141b70006809130283016007
  | 7, 2, 15 => 0x6808051102416007000100b180645c1400700060084002854183b700360b0100a830160a70014808054503016007000102a220586c0200700060085502854180a700258300402854183b7001d008050602c3a0070006042050a8301407700014520c058280e0070006808340582802007000102a0c0580400eb7000100a150603c140070006008400285418397000600815060ec14017
  | 7, 3, 0 => 0x100a15110244c007000100a15110a036007000100a0c0582a3400700014180b4d8740e0070006808050482c148370006008050a83014b070006808051a0a0140070001042050a9c814007000100a890a830500070046408050602c14007000680840028d016007
  | 8, 0, 0 => 0x1d0084002854180b004000300402854183b0500200004028541828050cc010000006008050a888180b70001042050a830141b0040000004028550c3b05001c0000020142a0c0f82800e000c0100a15060e41400800160082102854180a004000000402830160a48001c00050a830160a0e81c01000000100a150600814007000000805060284c1d0038000004108142a2206001c000402854180b051a801000290100a150602c00278
  | 8, 0, 1 => 0x102a0c05828020041c000a40402854180b00802000040285418288b8280100002014f01511030160080001128053c030160a004000300402854180b0506e0000402854180b0546c010000c16008050a830160a800010961002854180a0040000096020142a0c05801c00000201554150602800e00021d80a150602c1400800000340410814180a00380008050a830160a2500200000678100a0c0582800e00000100a150608014007
  | 8, 0, 2 => 0x100a780a8301426004001b00402854160a0d80200000020142a22060ec00e00000100a1511030740070006808053c030160a004000000402854440c1c801c011c020142a0c0582801000000100a15061f81400700000300402830160a0eb80008050a888180b0009e00004108142a220602c010000006008050a83014267002b80a150602c140700400000180d0100a0c05829c0004200142a0c0580107000000104205060283a007
  | 8, 0, 3 => 0x100a1574030500a0040000052020142a0b0d801c000402854180a130004f00000060082102854180a7000100a1504830a60a004001b004028541828050020000002014520c0582800e002901020050a8301600800360084002854180b004000340402830160a0009e0000e020142a0c05828010006c0102a0c0582802008000100a780602c141d00400008050a830400b0500200000020142aa00506c00e00024740a150602c14008
  | 8, 0, 4 => 0x6008050a830ae0b05400008050a888180b008020000002014183b0507400e00020840a780a830140080014808050aa4c180b004000000402830de0b05001c0000290102a0c0580400e00290100a870a83016008000102b1f0602c1401004000000402830720a0e801c0018020163c150602c150003f8100a151103016008000100a0c058283a0013c000000402830169b0e801c000410814180b0507401000290100a150483016008
  | 8, 0, 5 => 0x2f408050a830160a004001b00408054180b050020001802014f0150602c150000c0102a0c0582802008001fc08ae02854160a0040000868200142a0c0580200000020142a730602c00e00020142a094302c140080006008050a82c141b004000084b0285418280500200000290100a15060a000e00020142a0c05829a2008000100a158f830500a00400008050a830160a1f002000050a830160a0380107000021000a158f83016008
  | 8, 0, 6 => 0x100b180a830500a004000081002854440c05802000000c0100a15060e414e0002014180b05074020080000008050a8d8160a00380008050a830160a9080200018020840a150602c150d8020142a0c4302c140090000008050a8301684003800fe0402830160a0e80200052020142a0c5682c01000020142a0c05098020080000008050a8301433003800340402830160a008020000402854180b05480010000c01080050a83016008
  | 8, 0, 7 => 0x8050aa3c180a003800b00402854160a0d8020007f020840a15060280100002014f015060e4140080014808050a8310c0b004002460402854180b05002000040285444090602c010008b0100a150602c1400800190fe0402854180b004000000402854440b0d801c0052022500a150602c0100002054180b0500644008000003404028d0160a003800000402854180b003adc00000201512150602c00e000006008050a830760a7
  | 8, 0, 8 => 0x60fe0402854180b054000b004200142a0c0580200004028541839050004f00002054180b0506c020080000008053c030160a3bb800081002854180a1300200004108142a75060280100000068080505828360070016008150602c140100400008ae02854120b050020001a020400a0c0582801000000100a151103050007000100a1592030160a004000a40402854180b001de00004029e02a0c1d82801000000102a220602c02007
  | 8, 0, 9 => 0x3004028541841053800001a02030160a00801c001a020150e0c05828010000201514150602c14008000100a15048301426004000300402854180b05006000040285418280506c01000020400a0c058283a008000100a15060ec140013c00030050a830160a0380200004200142a0c0586c01000020142a0c05828660080016008050a830500a00400000040285414260d801c001a02014120c0582801000000100a220183016007
  | 8, 0, 10 => 0x81506028024600380008050a830160a780020000002030160a0e80400e00000100a154283016007000000840028541826003800082102854180a3500200000000100a030602c00c00000380a150602c1400700000340402830500a003800080504830160a0e80200000020142a0c059ec00e00000102a0c050980200700000340420014180b00380000040282c141b0e801c0052020142a0c05874010000d0100a930602c14008
  | 8, 0, 11 => 0x89449830160a003800a404570142a0c058020000402854440c1402c01000022500a0c4302c14008000680805062b4160a004000082102854120c05002000fc020142a0c05828010000001096050a8301400700000082102854141b003800089402854440c0580200004108400a150602801000023380a150602c14008000102a0c05828032600400008050a82c141b00496000000201418280507400e000001080050602c3a007
  | 8, 0, 12 => 0x6008050a824180b05400008ae028550c0b050020001a020142a220602c010000d01128050602c1400800000300402854160a0db96008050a8310c0b05002400000208480050a83000e00024a080050a8301600800060081002854180b05400008050a82c141b938020000402854183b0500401000000104215060280200700010ec2102854180a004000082102a1c2a0c050020000002854440c0581c00e00020142a0c1c82802008
  | 8, 0, 13 => 0x3004028541828053800340402830160a001de0000402855d00c0582801000022500a0c058283a008000100a15064a4160a0040000018021000a150602dc0004029e02a0b0506c0100000258300402854180b70006008050aa4c180b0540003404028310c0b05002000000c0102a0c0582802e000c0100a870a830160a80001128050a8301426004000000402854189905001c00050a830160a0d81c0100000010a2050a83014007
  | 8, 0, 14 => 0x8050a8e4141b003800300402856540c0582a0000402854160a0d8004f000020142ab21103016008000100a780a830500a00400008100285418390500200004258142a0c0582801000020840a1505828360080001080053c054180b00400000040285418a705001c000002830160a0e81c00e00021e02a0c05828020080001042050a830040a0040000805060a0160a0e80200074290100a150602c01000000100a150628014007
  | 8, 0, 15 => 0x10424002854180b00400000040a830720a00801c0058020400a150602c150005e86808050602c14008000100a1504830760a004000000402854180b001e5c001a02014700c0582801000290100a150602c008380001042150602c140100400030040285418ad0582a000044a0840a150602801000020142a09060e4140080000008050a8ec141b003800340402830160a0e80200000022b82aad0582800e00020400a15060ec14008
  | 8, 1, 0 => 0x1e808050a830160a004000000402854180a58001c0018022500a150602c150000001080050a830760070001042050a83014003bc00008050602c141d004ae00000021540a150602800e00023140a150602c140080000042050a8301407003801040402854180b0500200000021000a15060e400e00000102a0c1d82802007000100a150602c149000400008210285418280500200004108142a0c4302801000022b80a151103016008
  | 8, 1, 1 => 0x115c050a8301426004000000402854e40b05001c012d290100a150602c0100002054180b05004012c800458340402830160a004000082102854180a0036a00092020142a0c05828010000d0115c050602c14008001fc08050a82c141b004000001802854180b0501dc000402c602a0c05828010003214808050a830160080006008050a830500b05400030040285418860582a00000020142a0c059b800e000d01042050a83014008
  | 8, 1, 2 => 0x1128050a830760a0040000074020142a0c05801c00044a0142a0c1c828010000c0100a150602c141d8000100a15060a01401004000340402830160a0008e00004108165c1506028010003f8100a15060a014008000116a050a830160a004000fe04200142a0c05802000053c054180b0501c01000022b80a0c058283a00800060340402854180b054000fe040a830160a0080200004108142a0c0507401000020142a0b0506c02008
  | 8, 1, 3 => 0x1262050a830160a00400008050a824160a0d80200018022b80a150602c15000000100a874302c140070006808050602c140041c01020050a824180b0500240004080142a0b0506c010000c14808050a830160080000008050a824160a41b800000402854440905801c0130020142a0c1402801000022b842050a8301400800060080597054180b05400008050a830160a52002000050a830160a038004f0009794808050a83016008
  | 8, 1, 4 => 0xc80402854180b003800e8d8020142a0c0580200004200142a090602c01000000100a1514028360070000008050aa34180b003801b00402854440c05802000040a824180b05004010000001080050a82c36007000100a0c058283b3200400008050a83050a50500200004080142a0c1402801000021a15c050a8301600800010801002854180b00400000040a82c141b00801c000408054180b0500401000320100a151103016008
  | 8, 1, 5 => 0x100b350a830160a004000000402855100c05801c0004340142a220602c01000020840a150602800838000115c050a830720a0040000004200142a0c14001c0134020142a0c0582801000020142a93060a014008000000815060a0140100380008054385418280500200000021002a0c0580400e00021000a870a83016008000142a0c0582802070040026604108142a0c050020000402854120c14028010000221c2a0c0582802008
  | 8, 1, 6 => 0x1128150602c1401004000000402854180b4b801c000402854500b0506c01000080142a0c058280e008020400a1506218160a00480008ae0285418bc050020000408014520c0582801000020142a0c568a0140080001128050a82c141b004000340402854680b0500200000021a00a150602c00e000c0100a1511030160080036008050602c141d004000a40402854180b0d80200004570142a0c1d828010000233842050a83014008
  | 8, 1, 7 => 0x8050a830169b00380008050a832700b05002000180d0100a0c05828010000d0100a0c0582920008000102a0c1402c1401004000081506218160a00802000d8020840a150602801000022500a15060a014008000126e4002854180b0040000a1504830160a03802000049b1000a150602c010000225080050a830160080000008050a83016001eb800005202014180b0e801c000002854160a0d81c00e00000100a8a0602c14007
  | 8, 1, 8 => 0x1e8340402830160a004000300402830160a0e802000000285418280501c00e00021000a150602c007780000080050a830160700380008050a8310c280500200018020142a0c050980100002054180b0500400778000100a09061bc160a00400008400285418280580200000020402a0c058284ee0002855260c058280e0080001080050a8310c0b004000340402854160a0d802000000a830160a0081c00e0002a1c2a0c058280e008
  | 8, 1, 9 => 0x8050a83016af003800084002854180b0e8020001a0201418340582801000020142a0c141f8140080016008050a888180b00400008150602c141d0080200000020142a0c051a800e00000100a1501830160070006808050a830500a00400008050a8d8180b050020001a021000a150602c010000212c42050a8301400800000a404108142a0c0038000821028563e0c05002000186c0100a150602c150000d0102a0c0582802008
  | 8, 1, 10 => 0x2500a150602c140700400008ae02854160a0d802000049d0142a0c0582801000020165c15060a0140080000008050a8881826003800000402854180805001c00d7020142a0c0582801000021000b2e0a83016008004e408050a830160a004000001a02014440c05801c000497054180b05004010000c01042050a83014008000003052020142a0c05b8000a15062b4160a0380200018020142b1f0602c15000020142a0c140283a008
  | 8, 1, 11 => 0x22b80a15060a0140080000008050a8d0160a0038000a150602c1407001de0005802014180b0507401000022b880050a83016008001fc08050a824160a00400008ae0a830160a00802000049d8142a0c0582801000028541886058280e00800360b0050a830160a004000340402830160a0d8020000002014440c0587400e00290100a780a83016008
  | 9, 0, 0 => 0x20142a0c058283a0080d0100a150602c14008020142a0c0582800778000142a0c058280e007020142a0c1402c14008020142a0c4302c14008022500a150602c14008020142a0c5682c14008000100a15060a0140070001080050a83016007020142a930602c14008000102a0c0582802007020150e150602c14008020142a090602c14008000100a150582836007020400a150602c14008
  | 9, 0, 1 => 0x2014f0150602c140080006008050a830160a70001042050a83014007000100a0c058283a007000100a15060284c0070006808050602c14007020142a0c05828360082c0100a150602c14008000100a1511030160070c0100a150602c140080014808050a83016007020142b1f0602c140086c0100a150602c14008020142a0c0582800838022b80a150602c14008020165c150602c14008
  | 9, 0, 2 => 0x20142a0c05828020083f8100a150602c14008000100a15060ec14007000100a15060e414007020142a0c0582800278020840a150602c14008
  | 10, 0, 0 => 0x100a150602c14007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 76
  | 8 => 85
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
  | 0, 0 => 0xfffffffc00000003fffffffffff00000003ffffffff8e000003ffc0000000000000003fffffffc00000000003fffffffc0000000000000000003fe3000038e000003ffc00fc000000000000003ffc03f03fffffffffffffffc00000003ffffffffffc0000000000000000000
  | 0, 1 => 0xfffffffc00000000003ffc03f0300000003fffffffc00000000000ff00000000000003ffc0000000000fff003f003f000003ffc03ff3f0fc0f800fc00fc3f03f03c3f0b00e38e738e338e338e38e3338cefffffffff003f000003ffc03ff3fffffffc0fc00fc000000000000
  | 0, 2 => 0xfc00fc000000000000ff00000000000003ffc00000000ff000003fffc0003ffc00003ffc00fff00000000000003ffc03f0300000003f003f00000000003ff0000000000fc00fc00000000000000000003f003f00000000003ff0fffffffc00000003fffffffc000
  | 0, 3 => 0xfffffffc00000000003f0003f0300fffe73f003f000003ffc03ff300fffffc0003fffc003ffffc00300e38e700fc00fc38038030380aff000ffc0ffc0fffffc003fc00cff000003ffffffffffc00003ffcf0fc0f8000000000003ffc03f0300000003fffffffffffffffffff
  | 0, 4 => 0xf03f07ff03ff03c0fc0fc3c0f400000003fe3000038e000003ffc0000000000000003ffc00000000ff000000000000000000000000000fffe73fe33fe338e3fff33ffff0fc0f800fc00fc3fffffffff0bf0fc0f800fc00fc3f03f03c3f0b
  | 0, 5 => 0xfffffffc0000000071fffffc003fffffffc00000003fffffffffff00000003fffffffc00000003ffffffffffc01cffffc71fffffc00300e38e73ffffffff8e38e3338ce00000003fe300003ffc00003ffcff00000000000003ffc00000000fffffffc0fc00fc3f03f03c3f0b
  | 0, 6 => 0xff000000000000000000000000000fff003f003f000003ffc03ff3000000038e338e33ffc000038cc00000003f003f00000000003ff000000003f03ff03c0fc0fc3c0f400000003fe33fe338e000003ffc00fffe700e000e03803f0303f0b00000003fffc00038e000003ffc
  | 0, 7 => 0xfffe700e000e03fffffffff0b000000000ffc0fffffc003fc00c00fffe700000000000000000000000000000fc00fc00000000000000fc000000000000003f0003f0300fc0e000e000e03803f0303f0b000000000fc00fc0000000000000000000000000003ffc00000000
  | 0, 8 => 0xff00018c0ffc0fffffc003fc00cf0fc0f800fc00fc000000003f0bff00018c0ffc0fffffc003fc00c00fffe73f003f000003ffc03ff300fc0e0000000000003f0003f03ff0000000fc00003ffc00003f08000000000fc00fc3f03f03c3f0b00e38e738e338e33ffffffff8ce
  | 0, 9 => 0xfffe700fc00fc3803f0303f0b00e38e700fc00fc00000000000000ff8e7000000000003f0003f0300e00e700ffc0fff8e38033380efffffffc0fc00fc3fffffffff0b00000003fffffffc00000003fffff0000000fc00fc3f0000003f0800e38e700fc00fc3f03f03c380a
  | 0, 10 => 0x3f003f000003ffc03ff3ff000003ffffffffffc00003ffc000000000fc00fc3fffffffc000ff000ffc0ffc0ffc003ffc0000cf0fc0f8000000000003f0003f0300e38e73ffffffff8e38e3338ce00fc000000000003fffffffff0300000003f000000000000003ff0
  | 0, 11 => 0x3ffffffffffc00003ffc00fffe700e000e03f03f03c3f0bff0000000003fffc003ffffc003000000000fc00fc00000000000000000003fe3000038e000003ffcff000003f003f00000000003ff000fc0e000e000e03fffffffff0bfffffffffffffffc00000000000
  | 0, 12 => 0xe38e73fffffffc00000000000ff0000000fc00fc3ffc00003f0800fff0000ffc0fffffc003fc00c00fffe73ffffffff8e3fff33fff00000003fe33fe33ffc00003ffc00000003f000000000000003ff000e38e700fc00fc3ffffffff80a00fffffff003f000003ffc03ff3
  | 0, 13 => 0xff000003f000000000000003ff0ff00018c01cc01cc71c000cc00000000003f000000000000003ff000fffe73fffffffc00000000000fffffffc0e000e03803f0303f0b0f03f07ff03ff03c000000000f400fffffc0003ffffffc0000000300fffe73fe33fe33fffffffffff
  | 0, 14 => 0xff0000000000000000000000000fffc0f83fffc0fc3ffffffffffff00000000fc00003ffc00003f0800e38e73ffffffffffffffff8ce00e38e738e338e338e3fff338ce00fc0003f0000000003f0003ff3fffc0f800fc00fc3f03f03c3f0bfffc0f800fc00fc3fffffffff0b
  | 0, 15 => 0xfff003fffffffc003ffc03ff300fff00000000000003f0003f03f0fc0f800fc00fc3fffffffffff00fc000000000000003f0003f03ff1c718c0000000071c71ccc731ff000003ffffffffffffffffffc00e38e700000000000000000000fffffffffffc0003ffc00003ffc
  | 1, 0 => 0xfffff003fffff003fffffc03fff00000003f000000000000003ff000e38e73fe338e338e38e333ffe00e38e738e338e338e38e3338ce00fff000000000000000000000000000003fffffffc00000003ff000fffe738e338e338e3fe333fcf00e38e738e338e33fe3fe3f38ce
  | 1, 1 => 0xf0fc0f800fc00fc3f03fffc3f0b000000000fc00fc3fffffffff0b00000003fffc00038e0000038ccff0000038e300003ffc000038cc00ffffff8e338e338e38e3338ceff000003fffc0003ffc00003ffc00e38e738e338e33fff8e3338ce000000038e300003ffc000038cc
  | 1, 2 => 0xff1c718c71cc71cc0000000073100e38e73fffffffffffffffffff00e38e738e338e33fff8e3ff8ceff000003fffc0003ffffffffffc0000000000000003ffc0000000000000003fffffffc003ffc0000000fffffff003f000003fffffff300fffffc00000000003ffffc003
  | 1, 3 => 0xfff0000fc00fc0003f0003f0300fffffff003f000003ffc03ff3000000000fc00fc3fffffffff0bff000003ffc00003f0000003ff800ffffff8e33ffff8e3fffff8cf0003f003f003f0000fc0fc3c0f0fffc0f800fc00fc3f03f03c3f0b00fffe73fe33fe3000000003fff
  | 1, 4 => 0xf0ffff800fc00fc3f03f03c3f0bf0fc0f800fc00fc3fffffffff0b0000000000000003f03f03c0000000000000003fffc003ffffc003fffffffc0ffc0ffffffffffc00f0f03f07ff003f0000000fc000f0f00000000fc00fc3ffc00003f08fffc0ffc0ffc0fffffff03fff0f
  | 1, 5 => 0xfffe738e338e338e38e3338ce00fff003f003f003ffffffffff30000000000000000003ffc0000000e38e738ff38ff3ffffffff8ce00000e700ffc0fff8e00033000cf0fc0f800fc00fc3ffff03c3f0b00fff00000000003f03f03c3f0300fc0e000e000e03f03f03c3f0b
  | 1, 6 => 0xf0fffffc0fc00fc3f03ffffff0b00fffffc0000000000000000000fffff003fffff003ffffffffffffffc0ffc0ffc0ffff03f03c3f0f00ffffff8e338e338e3fffff8cffffffffffe33fe338e3fff33fff00e38e738e33ffff8e3fffff8cf0003f003f003f0000000fc000f0
  | 1, 7 => 0xfffe73fe33fe338e3fff33fff00000003f003f000003ffc03ff0fffff003fffffffffffffc03fff00fc000000000003f03f03c3f03fffffffff03ff03c00000003fff00000003f03ff03c000000000f4fffffffc0fc00fc3f03f03c3f0bf0fffffc0fc00fc3f03f03c3f0b
  | 1, 8 => 0xff1c718c000000000000000073100000003fffc0003ffc00003ffcff00000000000003fffffffc000f0fc0f800fc00fc00000000000000e38e73fffffffc000000038ce00000003f03ff03ffffffffc0f400e38e738e338e33ffffffff8cef0fc0f800fc00fc3ffff03fff0b
  | 1, 9 => 0xfffffffffffffc003ffffc003f0ffff83ffc3ffc3ffffffffffb00000003ffffffffffc000038cc00e38e73ffffffff8e38e333fff00fffe73ffffffffffffffffffff0fc0f800fc00fc3ffff03c3f0b00fffe738e338e33ffffffff8cefffffffc0fc00fc000000003f0b
  | 1, 10 => 0xfff003fffffffc0000000000000000003fffc0003ffffffff8ccfffffffff003f0000000fc000f000e38e700e000e03f03f03c380a00e38e73fe3ffe3f8ff8ff3f8fe00e38e73ffffffff8e3fff338ceff000ffc0ffc0ffc0000000000c00ffffff8e33ffff8e38e3338cf
  | 1, 11 => 0x3ffffffffffc0fffc0fc00e38e738e338e338e3fffff8cefffffffffe3000038e000003ffc00000e700e300e33ffc003fc00c00e38e7000000003fffffffc000f0fc0f8000000000000000000000f03f07ff03ff03c0fc0fc3c0f400000003fffffffffffffffc000
  | 1, 12 => 0xe38e73fffffffffff8e3338ceff000ffc0ffc0fffffc003fc00c00e38e73fe33fe338e38e333ffe00000003fe300003ffffffffffc00e38e73fe33fe338e3fff33fff00e38003f003f0000038e003ff2ff0000000ffc0fffffc0000000cf0fc00000fc00003f03f0003f0b
  | 1, 13 => 0xff00018c01cc01cc0000000000000fff003f0000000003f0003ff3fffc0ffc0fc00fc3ffff03fff0f00fffe73fe33fe338e38e333fff00e38e700000000000000000000fffffffc0fc00fc3f03fffc3f0bfffffffff03ff03c000000000f4ffffffffffc3ffc3f03fffc3ffb
  | 1, 14 => 0xff8e738e338e338e3fff33fcf00e38e73ffffffff8e38e333ffefffffffc0fc00fc3ffff03c3f0bff000003ffffffffffc00003ffff0fc0f800ffc0fffffff03fff0f00e38e73ffff8e33fff8e333ffeff000003fffffffc00000003ff000fffffc0003fffc00000000003
  | 1, 15 => 0x3f03ff03ffffffffffffff000003fffc0fffffc003ffffc00fff003f003f00000000003ff0ff000003fffffffc00000000000fffffffc0fc00fc000000003f0b00fc000000000000003f0003f03ff03fffffffffffc000000000fcfffffffc0fc00fc3fffffffc000
  | 2, 0 => 0xfc00000fc00fc0003ffc03f03ff00018c0000000071c000cc00000fffffc00000000003ffffc000fffffffc0fc00fc3f03f03c3fff00fff00000000003fffffffff03fffc0ffc0fc00fc3f03f03c3f0b00fffffc0003fffc003ffffc00300fffe7000000003fffffffc000
  | 2, 1 => 0xe38e738fff8ffffff8e3ff8ce0003f003f003f003fffffffc0f000fffe73ffffffff8e38e3338cef0fc0f800fc00fc3f03ffffff0b000000000fc00fc3f03f03c000000e38e738e338e33fffffffffff00fff003f003f000003fffffff300ff8e738e338e33fffffffffcf
  | 2, 2 => 0xff0000000fc00003f0000003f08ffffffffffffffffffc00003ffcfffffffc00000003fffffffff0300e38e73fe338e33ffffffffffe00e38e738e338e33fff8e3338ce00fc0003f0000000003ffc03ff3f0ffff800fc00fc3fffffffff0bff000003fffc0003ffc003ffffc
  | 2, 3 => 0xf0ffff83ffc3ffc3f03fffc3ffb0000000000000003fffffffc00000000003f0000003ffffffffff000000003ffffffffffc00000000ff000ffc00000003ffc003fc00c00fffffc0003f000003ffc00003ff000003ffffffffffc00000000fffffffffffc0fc3ffff03c3fff
  | 2, 4 => 0x3ffc003fc000ff000003fffc000000000003ffcff000ffc0000000000000000000fffffffc00000003ffc00000000fffffffffffffffc003ffc03ff300fff003f003f00000000003ff3fffffffc0000000000000003fff0000000000000003fffffffffff
  | 2, 5 => 0xffffffffffffffff8e38e3338cefffc0f83fffc0fc3ffff03c3fffffe38e73fffffffffff8e333ffefffffffc000000000000000000000fffffc000000000000000000000000003fffc0003ffc00003ffcfffffffc00000000003ffc00000f0ff8ff38ff38ff3fffffffffcf
  | 2, 6 => 0xffe38e73ffff8e33ffffffffffeffffffff8e338e33ffffffff8cefffffffffffff003fffffc03ffffffffffffffffffffffffffc000f0fc0f83fffffffffffffffff0b0000000000000000003ffffc000fffffffff003f003ffffffffff3fffffffffffffffff03f03c3f0b
  | 2, 7 => 0xfff00000000003fffffffc000fffffffffffc0003ffffffffffc00fff003ffffffffffffffffff3fffffffff000000000000003ff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x776db6b400000002db6db6aadfcbbb6db5bffffffffbedb6d57fff444924a524952497fffffffc9508892494bfffffffd2492495520333249213fe7000039e492403ffc20fd2001b241b240927ffc03f53bbb6db5adb6adb68000000036affffffffe492a492a492492aa4ac
  | 0, 1 => 0xfffffffffb6bfb6adb7ffeabfffccdb6defffffffff6db6dbfd203ffffffff6dbf6dbffffffffedfc22fff003f243f240927ffc03ff3f0fc0f809fc09fc3f03f03c3f0b11e38e738e338e338e38e3338cefffffffffb6bfb6adb7ffeabffffffffffedfeadfeb693693eb6af
  | 0, 2 => 0xccdb6defffffffff6db6dbfd203ffb6db5b6dbf6dbfffdb6d56dfcff249213fffc0003ffc92403ffc22fff003f243f240927ffc03ff377b6da53fa63fa62db5b6c03fff8892494bfffffffd24924955203bbb6db5bfb6bfb6a9a5b6c03fffffffffff6dbf6dbffffffffedfc
  | 0, 3 => 0xfffffffedb6adb6ad93f92abfafbbffff7bfb6bfb6a9a7ffe23fff00db6dec0003fffc0036dbfc00399f3cf7adfeadfeba83a8363a8fdd000ffc0dbc0dbf6d8003fc00cffb6db5bffffffffffdb6d57ffff4fd2fa5bb41bb42db7ffeabf5b00000001b6d5b6d5b6db6d55b53
  | 0, 4 => 0x444924a400000002492492a80000f03f07f603f603c0fc0fc3c0f4776db6b7fe700003df6db6abffc444924a524952497fffffffc950ffb6db5a492a492a490000024ac33fffe73fe73fe739e7fff33ffff4fd2fa5bfd5bfd7fffffffff5bf4fd2fa49fc09fc3f93f93ebf0b
  | 0, 5 => 0x444924a400000000412492a8000332492100000000092492402dfc444924a492409242492492a9203ccdb6dec018ffffc61b6dbfc003ddfbefffffffffffefbefbffacf77249213fef40003ffc92403ffcff2492136dbc0003ffc92402dfcfffffffedfeadfebf93f93ebfaf
  | 0, 6 => 0xfffffffe492a492a492492aa4ac66fff4a7f243f242db7ffeabff355a28a53aeb7aeb7ffdb6d579de22b6d003f243f240925b6c03ff3000000012015201406c06c1405033b6da53fe73fe739e5b6d13fff33fffe72de62de63983f9323fafbb249213fffc0003bec92403ffc
  | 0, 7 => 0x77fffef7fef7fef7fffffffffff00000000049404952480015400033fffe7248224822082492224acc4d92da49fc09fc3693693e920320fc000092409240903f0003f0330fc0e009e409e43903f0303f0b809009009fc09fc1201201412034400000124952497ffdb6d54950
  | 0, 8 => 0x88000108059c059d24800154000b0b40b009b409b400000000360b4400008404940495658001dc00077fffef7fa63fa62db7ffeabfff70fc0e809a409a42d03f0283f0bff249213fffc0003ffc92403ffc0000000096c096c1b01b0141b0355ebaef7aeb7aeb7ffffffff9de
  | 0, 9 => 0xbbffff7adfeadfebb83f9363fafd5fbaff69fe29fe3693693eb28f75ffaef69a629a62d93f92abf8f99f00f789ffc9fffacba0377a0ffffffffffffffffffffffffffff000000009240924000000001203ffb6db5adfeadfebf91b0143fafddfbeffedfeadfebf93f93ebb8f
  | 0, 10 => 0x1b241b240925b6c01b53fffffffffffffffffffffffffffc4d92da5bfd5bfd7fffffffdb5399492b5929292928927ffc0095cf0fc0f809b409b42d03f0283f0b99f3cf7bffffffffaebaeb77acf64fd24a5b6d5b6d7fffffffff5333249213fa6000029a492403ffc
  | 0, 11 => 0xffb6db5bffffffffffdb6d57fff77fffef6dee2dee3f93f93ebfafff2492124929b6d6491249564afc0d80d809fc09fc3603603c120377249213fe700003df492403ffcffb6db5bfb6bfb6adb5b6c03fff74fd2ea5bed5bed7fffffffff5bffffffffffffffff6db6dbff6af
  | 0, 12 => 0xddfbefffffffffff6db6dbff28fffb6db5bffffffffffdb6d57fff22fff0024496449524a491564a0bbffff7bffffffffbeffff77fff77b6da53fef7fef7ffdb6d57fff77249213fa600002db492403ffcddfbefffffffffffffffffffbdf33fffffffa63fb6a9a7ffeabfff
  | 0, 13 => 0xff249213fb680002db492403ffccc00018c018c018c618000cc000bb249213fb6800029a492403ffcbbffff7bffffffff2cb6db776affffffffedf6adf6bd93f93abfaf0b02d05a402a4028000000000a4449249492496db6bffc9240095377fffef7fef7fef7fffffffffff
  | 0, 14 => 0xff24921249280002490000024acfffdbfb7fffdbfd7ffffffffffff4240201bfd40003ffc92403f58ddfbefffffffffffffffffffbdf11ebae73ae33ae339e7fff339de22fc9003f2409240927f2403ff3fffedfdadfeadfebf93f03c3faffffdbfb7fffdbfd7fffffffffff
  | 0, 15 => 0xaafff94bfffffffdb6fffd57ff322fff002d242d240903f9003fa3f0fc0f809fc09fc3f27f27c3f5b64fd24a492409242d93f92abf03660c30840000000051451488530fffffffffffffffffffffffffff55ebaef608220822492492aa08cfffffffffffe492bffedb6abffc
  | 1, 0 => 0xfffff213fffff243fffffc03fff22249003f240000092492403ff033e79e73fe738e339e79e733ffe55ebaef78e338e33cf3cf3bb8ce22fff00240024000002490024a0aab6d94bfffffffdb6db6d57ff333fffe73de73de739e3ff333fef55ebaef78eb38eb3ff3ff3fb9ce
  | 1, 1 => 0xf0fd2f81bfc1bfc3f27fffc3f5b00000001b6d5b6d5b6db6d55b5399208213fffc0003ae882003accff249213efbc0003ffc92403dfc11fbefff8e33cf3b8e3cf3bb8ceff6db6b7fffc0003ffedb6abffc55e38e73aeb78e33fff9e7339de55208213aeb40003ffc924039dc
  | 1, 2 => 0xaa145108514851480000000062111e38e73bef7bef7befbef77bdf55e38ef78eb78eb7efb8e3ff8ceff6db6b7fffd2497ffffffffffc4400000124940003ffc9240095088db694bfffffffdb6fffd55b5322fff4a7f243f240927ffeabff3004924a400000000002492a8000
  | 1, 3 => 0xaafff94adfeadfe9b03f9143fa322fffdeff243fb68927ffeabff3444924a5b6d5b6d7fffffffdb53ff249213ffe80003fb492403ffc11fbefff8e33ffff8e3efbff8cf0603f027601760140fc0fc3c0f0fffc9f92dfe89fc3f93f03c3faf33b6da52da62da60000000036af
  | 1, 4 => 0xf2ffff82dfc2dfc3f03f93c3fabf0fc0f81bfd5bfd7f6ff6fd7f5b444924a404800483f93f93e8900000000000001b6d400124954003dd492ffc0dbc0dbf6da493fc00c0f03f07f602b60280b40fc280f4f4b40b01bfd5bfd7ffdb6d57f5bfdfc0ffc9ffc9ffffdbf03fff0f
  | 1, 5 => 0x33fffe73ce33ce338e3cf333cee66fff4a7f6d7f6d7ffffffffff30049200120012000927ffc00950d5fbaff7bff7bff7ffffffffbdf99000f780dbc0dbf2c80037400cf4fc0f81bfd49fc3ffff27c3f5b66fff4a6d6c2d6c3f93f93ebfa370fc0e809ec09ec3f03f03c3f0b
  | 1, 6 => 0xf0fd2fa49fc09fc3f03f93ebf0b11fbeffe0822492a082492aa08cfffff6b7fffff6d7ffffffffffff9fc0fd89fe89febf03f03c3f0f11ebaef78e338e338e3cf3bb8ceffffffffff7bff7bdf7fffbbfff11e38e738e33bef78e3aeb778cf0203f003600360000240fc000f0
  | 1, 7 => 0x77fffef7fe73fe73df7fffbbfff22fff003f243f240927ffc03ff3fffffb5bfffffffffffffd57fff60fc048096c096c3f03f03c3f033b26d25a402a4028000000024ac000000000000000000000000000fbfedfdadfeadfebf03f03c3faff0ff6fec9fc2dfebf03f93ebf0b
  | 1, 8 => 0x22041000000000000000000042011208213bef40003bec92403bdcff6db6b76dbd2497fffffffedfcf4fd2fa5bfd5bfd76db6dbff60b99b2cb5adb6adb680000000328f444924a524952497fffffffc95011e38e73aeb7aeb7befbef779def4fc0fa49fd49fd7fdbf03fff0b
  | 1, 9 => 0x88db6deffffffffd24b6dbfd203f6ffffa7ffd7ffd7ffffffffffbddb2cb5bffffffffffdb6d57bdf11e38e739e739e738e38e333acfffffffffffffffffffffffffffff4fc0f81bfd5bfd7ffff6fd7f5b77fffef7eeb7eeb7ffffffffdfebbb6db5adb6adb68000000036af
  | 1, 10 => 0xaafff94bfffffffd24b6d9576a3dd69a6b7fffd2497ffffffffbdcffffffff692b692a4b64feaa4fc55ebaef68ea28ea3f93f93eb98e11e38e73ae37ae378ef8ef378de99fbef7bffffffffbeffff77bdf99000b58092809280000000000c11f3cf7b8e33df7b8e38e3338cf
  | 1, 11 => 0x12495249526c06d5405011ebaef78e33aeb78e3efbff8ceffffffffff7a492bdf6db6abffc55000ef40cb40cb76d8003fc00cddfbefff6dbf6dbffffffffe9dcf4fd2fa409000902492492aa4080b02d05b603f603c06c06c140f4ccdb6deffffffffffffffffdb53
  | 1, 12 => 0xddf3cf7bfffffffffffbef77bdf99000b580dbc0dbd2480015400c33f7de73fe73fe739e7bef33fff776db6b7fef52497ffffffffffc11e38e73be73be739e7bef33bdf22f7d003f243f240927bec03ff3dd000b580dbc0dbf6d80015400cf0fc02009fc09243f03f0003f0b
  | 1, 13 => 0x88000108010801080000000000022fff003f242d240927fb403ff3f5fc0fb49fc09fc3f93f03ebf0f33f7de73de73de738e38e333eef99f3cf7a492a492a0820822208cffffffffffebffebfb7fffebffffffffffe492a492a492492aa4acffffffffffebffebfb7fffebfff
  | 1, 14 => 0x31ffae73be73be739e7fff33fdfbbf7df7bffffffffbefbef77ffffffffffffffedfebffffb7ebfffff249213fffc9243ffc92403ffff0fc0f809fd49fd7f4bf03d7f0b11e38e73bef78e33bef9e733bdeffb6db5bffffffffffdb6d57fff009249480002db6800000000003
  | 1, 15 => 0x12015201496c96c14950ff249213fffc0497ffc92557ffc22fff003f243f240927ffc03ff3ffb6db5bffffffff6d9249576affffffffedb6adb6a492492ab6af60fc048092409242d03f0283f039b02db5a492a4928000000000acfffffffffffffffffffffffffff
  | 2, 0 => 0xa0fd2901bfd5bfd5b6fffd57f5344000084000000004100008800000db6dec00036dbc0036dbfc000f3fc9f909fc09fc3f03f03c3faf66fff4a7f6d7f6d7ffffffffff3fdfc0ffc9fe89febf93f03ebf0f009249480003fffc0012495400377fffef76cb76cb7fffffffedfc
  | 2, 1 => 0x11e38e738eb78eb7aeb8e3778ce464bf4a764976497fffffffc9f0bbffff7bffffffffaebefb77eeff0fd2fa49fc1bfd7f03fdbfff0bccdb6deedfeadfebf93f93e9b0311e38e738e338e339e79e7339de22fff4a7f243f6d4927fffffff375ffaef7bef7bef7fffffffffdf
  | 2, 2 => 0xff249212dfe80003f9090003facffffffffffffffffffffffffffffffffffffffffffffffffffffff77efbef7fef7aeb7ffffffffffe55e38e73aeb7aeb7fffbef779de22fdb003f241b240927ffc03ff3f6ffffa7ffd7ffd7ffffffffffbff2496b7fffc0497ffc927ffffc
  | 2, 3 => 0xf2ffff83ffc3ffc3f27fffc3ffb0000000124952495b6db6d54950666db4a7f6d52497ffffffffff0cc92494bffffffffffdb6d55b53550006b400000002490002a800c00db6dec0003fb680036daa8003ffb6db5bffffffffffdb6d57ffffffffffffffedfebffffb7ebfff
  | 2, 4 => 0x440004a4049404976d8003fc000bb249212db680000000000036acdd000ffc0928092a490002a800cffffffff6dbe492bffedb6aadfcfffffffffffffffffffffffffff22b6d002d242d240000000036a33324921000000000000000024ac000000000000000092492400950
  | 2, 5 => 0xffffffffffffffffefbefbffeeffffc9f93fffc9fc3ffff27c3ffffff7df7bfffffffffffbef77fffbbb6db5a492a4928000000024ac00db6dec00024928002492a800000000001b6d40001b6c92401b50ffffffff692b692adb7ffeaadfcf5ffaff7bff7bff7fffffffffdf
  | 2, 6 => 0xffefbef7ffffaeb7ffffffffffeffffffffefbfefbfffffffffdfefffffffffffffb6bfffffeabfffffffffffffffffffffffffffffffcff6feffffffffffffffffff5b004924a4000124940036dbfc000ffffffffffffffffffffffffffffffffffffffffffffdbfdbfffaf
  | 2, 7 => 0x66fff4a764976497fffffffedf0ffffffffffff6dbfffffffffffceefffdefffffffffffffffffff3fffffffffb6a492adb6db6abffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 316 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 316 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 316 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 316 then wireAt i else 0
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
  | 5 => 19
  | 6 => 263
  | 7 => 1457
  | 8 => 926
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xeb5e8466de205a8adad6071dc6f5bffdb4c8ca10b394ee29af194c1c8b03ee06899b053f79dd3e96682292e252d6a45c4f0c6ad34c35fc3c4ae1485d3bdb8b433459da00230d9f3e0da7307c
  | 6, 0 => 0x39299cc43769a6e836c27c4135e641c7359eb862357e178c348c67ad32fd994832edc7e1302150a530187a812fe70c722fdc67122fcbabee2f40cafe2ed93d622e5bf54a2db40db12cf30c832ceb89012b98e0dc28bbb52328386baf28354ee327b10f2126dfc6b126b46bb125a0885e22233d5221327d2520162eed1f4523761cc085e21ad932991a6aaf7719e1aea0184e42de17c7785a16f31bfa16ed646b14b303871157c2f81135b87b0f2594a30c9fb7a50c0a59f50bf90bf009370aff08e03ec20860fc2e06a0307504ef5d78049d28bd044a98c303a004d3037338c202e1affc0229d7b002223f62020a4ffb01bb66db0134681e00dbc82900b9569b
  | 6, 1 => 0x890a74fc8902f3e488b203e788311a1887b1fa84879e2598867a370c8481f63d83a23af982dea46181e679a881927abf7f9ec73d7f4eea477ef885c97e5a35e57ba76f887b5ea562778e690f7761247375fb8f057376444772463020721c5fa47032e1346da979336cf255a66cbff7ea6b7a467d6a73e51967b790ed66aad6c56615a10163b00b986371d02563262cfa630983e06091054d5ed28d295e74b33f5e4979ad5e0040b65b3254f15ab593a35a6df30a59c0627459106604567bbe695432080953c29c4c51cbd1554ad313b048a7b67b46c4e32c457c844844ec4ecb43341a854211d07d41419aa13fdc1ef93f95bfc43d2f7e003b9ff17839dde4c1
  | 6, 2 => 0xc08bdcdbbd740a9fbc5819fcb938f9f0b88ecdc8b884f408b878ea9bb7b0db5ab77942e3b5d819dbb5a020d3b5223600b49d8237b465002eb421a9c4b38e9ecfb2f9dc9fb17cad53b05433b3b0398ee8afaefd86ae46c631add93994ada084bdad6f6630ad6b7ad7ad218307ac1e6cd0ac06eae9ab782b5cab29dd55aaca58e6aa0d11a7a9a98c75a8f5169ca841572fa7f6746da45716bea3e31daca2587cefa13f706ca0e0c2e9a0c45e989fecfe979f9c75c39f78f4079e9c05379d2cbae39c6e16199c62a2319b3509fd9872dbd2967649b9960a36fb9552d5b9947b75b893ccb7c6939701d0932a7c589191d4298f025e688ef890a28d30c70889da53e5
  | 6, 3 => 0xfd4ea9f7fc1e5390fbb9981df7be7622f6b348d5f58570e0f57f6ceef4f866f0f4af4412f3ff91d6f3a5fe6bf38159caf2d0d824f1c5f228f12c9683f12b7a0df046cf3aef6f66faee0a9ba3edecec57ed734f7ced0c3b79eafbfc99ea91e798e720e98fe649898ee4f8902ee3d0a48ce28f7acee27ae010e207d4a9e1693d9fdfe4e05cdfdaff69dfcae0e0df339287df20dc43dd8bb547dd538dfdd9dece8ad8e8987fd7b1e144d661837ed5a299cfd5750786d473bdbbd439b108d40e2480d21db516d20995b5cefdc2dfcecd749acc660926cbd9385fcb052e01c985f115c93de4d4c92420c2c57eea89c5409890c500c0b9c4f229a4c38638e4c1583655
  | 6, 4 => 0xffc351a7ffab988bffa506b5fe93975efe509d54fda3fbd3fd5e7d1d
  | 7, 0 => 0xa606dbb0a4c4fb20a448bfe0a106d0709fcc31209ad92730998f67109882cc40975d7d209717e68095ced4b093852f1090bc32608ff991c08ff05a508b920dd0864d64e07c8a35407bd2048079c6dbe0769d0c807682a9a0741760d06a58873068d92eb067334d606702c4b05f4b6be05b5f86d058a739a053fd13905097b7405018f9104e5ae1d04e120b904c274a204bc7839046c56c7046b9328044f8bc203fadbe403e90c9103d1c10603b6601303864bf0036ac18802d6b59702b5072002af72fa02a5da07028558c901d9bbc601c0a2e70184448501716bb201701e9d015e94f7012c01f600e7463600e3454100be4ace00a4a32e008cadbf002483ea
  | 7, 1 => 0x12e3be4f1297dbf8128de7e8128d62b512753338126d911412373fbc12344f22122a5076120d0f3e11cfb3ee11ae482d11427efe11279cb4111ba5e110e841a410d0e74110b7f35f10a7b39f109bab8d1090d4931050cf87102d9294102bbd8d10215d4f0fd288970f6354fd0f6004aa0f5e0e0a0f51ff090ed0b87e0e9dc66a0e4a5e270e262e370e1b81cd0e04d67c0e02eb100dd501a00dcbec5d0da73adf0d9fcfca0d783e9d0d69f8b30d634f9d0d314a0d0d1c85c60cf334f70cea597a0cdaac260cd142340cbf33ea0ca807f80c51f0e90c18f2de0c0f1ef80c0de7c70bcbc8620bc14fd20bb538790b3ef2180b35b8ad0ae9daa00ad0f4b90ac27edd
  | 7, 2 => 0x1f545e271f4709081ed15e401ea4bd111e502afe1de50b0d1d3f06c81caf01861c4519d01c1b4f211bf5e1041be46c4e1bdec9bd1bd8fca61b86f3c51b8667f21b7c88eb1b6db82a1b5175891ad317441a858e851a3b5f241a1c587a1a05dbac19f6988819a027c1196f8b1319542f8a1931313f19269e71191c66b4190d62d61901e0c219011df918b82046187aa23a18696a68185335d2180efdfb179f56e0178e88c917737659175f864b16d7bf32166030cc165248d9163e723d15f90cac15e7beba15a94cee158a5a4a157da31b152e337515192c5f14edb80914d1eced14a4e7c0149189b61467593813fbf5b4139f8e6f1381e6ae1380f38d13525e14
  | 7, 3 => 0x29e3487529c92c4f295b6156290b1ed128e7344628da5ab3289e16f428727a4428538302283e1289282954b627e6f2c827af3d69278bc274276fbca326b72d6c268b58172686edaf267858ab265d765726466386264359e62616ccf425f32dae25d052f325c9547825c8bcd825be996725771f2b250832b524d1ae5b24bed15324a7126b2490f63623d89a0723a0fb172372d72e236cd5f9236c03ce2353bc64231151c2231042d722e2f89f22a62f7222776461226f8be62248501022253089221de1df22138c0221c1a0cc21a2013421418647213c928e2116864820ed85b020ec95f4208cfc252086e9f0205b4efb1fc4db351f989a2d1f83d1e61f732c10
  | 7, 4 => 0x32efd1de32c56a4232607e9c31fa49f931b1172131aae3a5316ec9ce31400f6730fdb59830fc9c9530f34d8830e2f8b830be633530166e862fc3c1782f8b44352f7ecce72f6a0f682f41b4ad2f3d88d42f3496002f30eeac2f30353c2edc79862ea2529b2e8bd2fe2e62bb862e5bcbd52e5863012e2d98992e2af0ab2e17c79a2e10974f2dd7bb7d2dd1e7c02d9ecf902d8fa4172d8598e42d72c6fd2d62ead42d5eedfb2d4018832d3c4e342d36a8552d20ab452cfe0c6a2ce5ecbd2ce16d0d2cdd6e902cbc7aba2c7c665d2c46766c2c1b62002c09cb8b2c0181db2be83dee2b9c88de2b5253202b2ee6b12acad5e52a838c252a6230c02a23497e29f3164c
  | 7, 5 => 0x3f8ec7693f4799b83f3928bc3f0ca2f23f0b15ba3f0028873ec585cf3eb2e1db3e9e3d9f3e492b2e3e22b2093e1cca2a3e08039e3d9558c63d30a39d3d1524cf3cedf6a93cdabede3c766e513c6ac7813c58ab683c3132a73c0b4e913c09677a3bdfaa3d3bc25cb53bb7bdcc3b8dcaae3b3596cf39e2f530398eef70398a6ff039732b50395d73d2393e297539319ee8393070e138fac1bc389ff052388b9820388028663875f235386bca8c3846089137ffac03376fefa536e9b4de36e2e5b536c9134d367e9fd23652973f35d323af35d2ac5935a094a834fd8f9434f8a729346607f8340e266733c8214233b070ed33a2557d336609f7336560ba33386e2b
  | 7, 6 => 0x4c3ede224b7d54014b4226204b38e61c4b032b994af7ca634a4b7af34a171b3c4a011a0449f3b1cf49d8bf49497468f24966a7df48addaa0488aaf3a4842a79c477cf7594763d512474f6aeb4747644a46d84c37468d3aa1468665254685813f46690a424666328c463687bd46343317461b34f446168c2a45cce87f45ca2a9945c9e80e45c7f05645805f4b4516d8b5449cab7f4477f6e3446036eb4458916444567f4d442856a0440e2e5c43d6326943c3903843c02be14343825843269b2242e6a7be427d6d00426a40324251943e41fd432741c2a77b41c1df4a41add90841add06c4154fc88412de94d403b1c193ffaff393fbaa9753fb322fb3f9cedd3
  | 7, 7 => 0x575d120a57542c315744e28d57258dd657105f87570331b856f9ffcb56b3e7e056a319c95648d1e255de8a1f5566d9d95527a6875525312454f92f2554efd2e654ab2a7e54aaae38545d04a75442c475543b8d5a54096d665402490953da855c53d021ab53ab03fa539de95c531d996652ffcd5b52f9014652bede435240d57251f84f4f51bceae651aa5b7b51a1f3b55189c438513ee58f513ee176511fbe8b50d1b4cd50ba21e5506bb8a35025c54b5012f0aa4fc893494f9b58fd4f52c2784f3248824edfaee24ea531034e04f6154deb255e4de38ab54dcd86d54db334394d993b704d7ce0cc4d5c74de4d3e1ed84cdeec904cafc42b4c9d99454c940c4e
  | 7, 8 => 0x60674cdf603d677f5fe378585fd8ab745fc198275fb94ce95fa49b895f739b2f5f4c0a025f4b392d5f2c42f95ef28c9d5ec9c80b5ec9502f5ebee4765e7a48b85e1e3d015e0501665de5ef405ddd122b5d94d62e5d81b6995d7c42285d4a518f5d3ab26a5ccf3d1d5c8581a55c79e6b45c6f06355c5e381e5c51bbdd5c19f3645bf9ce315bc1c96e5b3480da5b30b8b05b21f82e5b0e71645ada5d165a518d535a3f1ea55a25d2055a1e2c7e5a0cd1305a03fad359fde2ca59ed6ff659e74cbe59c5b10e59bef20359bd675e599f2c87595449c5594ce299592b8b1959091d7258712b43585f81d558542b185843081a5821f3d657b36da4578f333a57850145
  | 7, 9 => 0x6d2332576cf2899a6c88d6456c543ca86c0e6cfc6b7f01cc6b1de3326aeacc3e6ac2dd036ac05b686a96cf486a5d6d8d6a0c04bf69fa57be698111ae69031bbb68e3348068ca457668c9207468c12fd068bb6034689eea76683c854e680b800c67c2a6fb67887f66678286006770f1946768140267506bad6748e19f6733971466ecf7c4669225b26683e52d665c3713665459e0662ec624661cab1865fb578f656251a765392d3d650b3db36507beae64bc79c56439404763e0daa363bab28b63a10d95630983e062fb681962d50a1d62d1bbfe62ccf2c4629bae85628166f96221ed7b6200adb261cd61116181971b61685c10615a5d37612fa23b60834485
  | 7, 10 => 0x787a557c7827639377ed71b477805b8c7753c4ef76eaa69076abe47e768628ac7679e2cb7664c19b76547652761865427613468f7610b796760302997567283f74c24d2f7497e3b574846fdc7481677e744c28c07447234b7415c86473f708b773dafdd973a2ad457388ce02730835df72bf3727729ab36a72378e61722e46e572226be5720bcf6a71e38252712878ae70efec4270dfdc7e70d40c7e709b34bc7093c98070833a4e706aa66f705baf72705255ab7047e4446ff9e2aa6fb786d66f93466e6edcaf6d6ed88ad76ed607c66eabc5f96ea2cc196e424d0e6e3e3e586e36c65d6df680d76df490486de78ef06d835fa16d71e4736d6340dd6d463c93
  | 7, 11 => 0x819f77538168d1ec8159c9f0814a9d728141899c8139cd1f8112a17f80c75af880c26a0880b9fb45805b9837800a23d07feaedc87f570ff07f1aac2e7f19fcc57f16c98d7f05c65f7eeebb767eea481e7ee09cd67ecb9a337ebd748f7eb966ab7ea358697e9f91a07e8f65687e89b94e7e6789327e59516f7e36f1407e014e3d7d475ee27d3b79e17cf068a87caee35a7ca5710b7c8e66227c09507f7c0287a97bebc72c7b87862a7b873a9a7b7fc5097b643d287b5f54757b4e4f277b4e07a07b3c6fc47b286e4b7b22aca07b2246947ac9fa527a8a32b679fe75a079e874f879c1189579b41a4379a807f879a554e779804da578ef5fed78bfda4378975718
  | 7, 12 => 0x8ba4d5568b7232308b0637128b05909f8b02c9b08b00c48f8ac96ee18ab73a938a891d648a6c67b38a650fdf8a222c1b8a1a74a589a81592899439818986a479897430fa896f95738959ec9e88ddddb188cdd0f988abf9c788a5e1be881bae09880948ff87f5ddf087c8eeca8767030d8739ef8786d2dcde86a577988698f625868b433b8683a066867d885d867a8758864f6fe98639d35d854b18bd853af10a851263eb84b54a5f84948c63848f9194847892e4846c584a845e76be8450dc3e83fff40483fc4f4283b60a8a83a36f5383a1def08372f6d3835fada3833ce7a08322bf5c82eac36982649a2082483f6781e5b6b781c5efae81c22b9281bda5fe
  | 7, 13 => 0x9b78c7539b680f909b0e5f319a552cae9a323d879a1ee6d7993a63059932bd7e9908ae5098f181bf98b403b3981dae7297c0d07d97b63d41979656a29757991a970770f096a9f456969ecea096999245968baa529555e7ed94b4569094a40e899412f55d93e5cbe993da54a19254013c91e15be491bbdcff919a97cf91755c6c91594fe8914fc5009144f39b913fc5b29127c9dc9113a2ba910cf41090fc68cc90faa9729043c37b903084ac901e67d39004c8ca8f3d7c9e8f2cd8398f1371988ef38f198e8b774c8deb1aab8de4625f8d9a8b918d4c72af8d3c171e8d391bff8d0962348cdd274a8c85d2718c7ac9f98c7551018c631deb8c3f7de58bd4864e
  | 7, 14 => 0xa7699ab9a729fa1aa7243d11a6eefa16a6e34638a6971700a696b787a668c145a651fbc7a5b7b460a56f79faa5577d20a5196083a4f402a5a4dddfcfa4ca57afa4b936b7a488fc3ea454e127a323c780a3120dc9a2d4b0bba2b7fc6fa2587cefa20951b7a1bba7cca17419bfa142b25ea113d58ea0fc0317a0c97d86a090027ba05f3204a02c928aa02c1f6aa022a53e9feabf7b9fd1fba69f78bc5b9f6208409f473ef19f1a58fd9ef5815a9ef1b5419eeddbd39ee8402f9ecddde99e4a29d89e40d3f99dd8ccc79d693aad9d5e80fc9d46d0fb9d1cd3b69d1992669cc227399c5cfa4a9c5871cf9c54b09a9c444d279bf698ed9b92527f9b890ca29b875ffd
  | 7, 15 => 0xb1a32fb5b135fe0eb134eff2b1144080b0f7c4aeb0e010e0b0de1c51b0c05a58b010d0e0b0040d53afe89d7eafba7b93afa095e0af6996b5aef18a41aedcd46baedc33f9aedbb414aeac7f4fae98a93cae59e497ae30b330ae1e1c33ae186c7fade8777fadc0bf04adb2e3d5ada54cd5ad7b7eb6ad4d9ebcad4b575dad2eddccac82173dac62f40dac523555ac432d04ac2d09c9abef5dd6abc4f88babb90372ab4a57d0ab2fb116ab22fdfcab1e6490aa59f037aa1d5a1ca9ff5d3ea9c70475a96d16baa9430d46a94040b6a93fb1fca92095bfa910b83ca90f65d9a8cdcb30a868787fa84df81ca84c7657a8001fc6a7f7c580a7e08a16a7c9973aa76b286f
  | 7, 16 => 0xbbefa7a6bbc864ccbb119da2bb08f23ebace1b3bba83e1f0ba1050b3ba0d184db9d3c315b99ec3b6b95c4acbb918c9e5b8f1c043b89cd3d3b89a4bd5b894dea5b88be143b846c6edb8326cf4b83022a8b801eb92b80069d2b7fe05cdb7ca9ea0b7abe818b78e6097b777c4cfb7599c14b73dbb3eb739b4d9b72f2cf1b6fad843b665f7e0b6348951b620173eb5d99231b5a4d64fb5a3bbd3b5371cfab5179399b51290e2b50b2473b4acccbbb49f6971b48a66c7b487db9fb47b0899b44b4698b403e1cfb3d4c4eeb399a7ccb398956eb363f10bb35d4953b30c7f63b30675b2b2ff64dbb2e2f42eb2df2d80b2b73e45b21d5ff9b20a6775b200db57b1a96937
  | 7, 17 => 0xc788cc64c6ac3bd8c639282cc60649f8c5d810bac5ba0898c5aec93ec57f804cc506b13dc4fbddbbc4c92326c4a1cf13c4972eefc45d8fa7c403ad38c3ec82f8c3d0f86dc37cf984c3781d1dc3376a2fc31e5a8dc31e1ff9c30144a4c2ad4645c2a30e25c244f79fc2392c1fc220d8d2c219e298c1ef4465c1b42c05c19d0f9bc1894602c18604b2c1609695c11c134cc11b9b0fc10ff2eac0e45179c0c41093c047c27ec03691f8c02dd430bfe9d392bfdf6843bfbebc3bbfb67be1bfa849dfbf59e20bbf46046bbf40bc43bf071140bee87542be4ffcfabd8f8998bd67066dbd492427bd343ab3bcb499b3bcb49530bc9c0c5fbc8cd5b6bc4b637fbc1796e1
  | 7, 18 => 0xd3162454d2b1965ad2abcf64d2a1eb78d1d4c5dad1c2410ad1b7081dd1b12bfdd168923cd146d3add10f2d3ad10cbcb7d0c9ffecd0497d0ad02833bad008803ecff37eb9cfd4ba76cfcce651cfb91ec9cf765337cf121335cf1008b0ce9ae0cdce6bcf8ace46616dcdf784aecdd1fc9ccdbe22e3cd9d804ecd955fcccd679067cd3d5fe9cd184e09cc6437cccc57ed5fcc446739cc312688cc2db398cc2a122ccc057ca9cbc4d2aacb7526edcb37e1d1cb312bdccaf61bb6caf4f3c1caed72a9ca9e97e1ca7fe95aca4e20e1ca3a5173ca1b98ddca100e84c99c7949c9911ba5c96a27d9c95e9bf6c90df1b9c8a88f48c8763e80c811f812c7e7b523c7e261f9
  | 7, 19 => 0xdc2f9540dc21e681dc203b73dc1e7956dc185a64dbf5f780dbef145fdb8b9fa6db640746db5b59a7db57c61adb357291db126aabdafb4c6adaee975ddacbd15adaa0fb9dda78801eda706628da4d867dda222d67da17b84ad9d7b00ad9adeb45d985908ad98405e5d969bdaed90dbaecd9005009d8fdc39bd8c55910d8c02ba6d8b711f5d860e58bd83d9c09d8034276d7c894b3d7af56a9d74b9fccd73a597fd739dc77d729c89ad72631afd723b091d69cffafd654ba97d633f60ad6132763d600ba5dd5b7368bd5a03b52d4fca1f7d4f9c91cd48c7846d43ee6d4d411b917d40d082cd3eace02d3c8e790d3a87c43d3a72901d39c51fed3984e2ad39206b0
  | 7, 20 => 0xe7e1bd1ee7ce666ee776c717e7492792e731d286e72f4d8be7014dfae63e8b1ae5ffc96de5fce83be592816be56d3d5be56bc6ade5661d35e4fa7372e485ba91e4205b86e41a55bfe4002b32e3efa473e3ce679fe3ba8fd6e3ac261ee35afae6e2e37376e2a2270fe241f56be2409462e2269ec9e2134819e1baf894e1923675e18f4f1fe17f25fde0f8803fe0b26669e07e1902e05786c3e020ede8e0183b01dfddfd02dfcc4edcdf5e8ecfdf2f56a6def845efdedefa8adec6529ade98d7abde96f6d5de8a0d08de635fcdde520244de495e59de4894d4de1a2cf5ddb5a3a1dda7b50cdd83b308dd6ea5dadd1950dedd09461fdd0150f1dc9f5b07dc71d6f2
  | 7, 21 => 0xf6819ca5f665e77af64e45d9f5ffd47cf5e99d22f5cfbdb3f59009adf5636062f4d3bca8f4c4b163f48dc47df48084c4f43e127df4216b0bf3e928d1f30616abf23eb278f0b3b958f05a6807f03ab18bf03144f6f028f7d4efc08131ef76f47bef70b1ceef59e4f5ef55f99cef2bee39eeefc172eed78092ee9f484bee5c41c7ee573222ee53f369ee08eb95ede06791edde4b17edc8dd90ed87eefbed861738ed145c1aecea6ecdecd489f7ecc76811eca9b022ec772b3eebff2a3aebf9a96febadf43beb5f082aeb1eb0d8eae07d5beab87239ea33b937ea2bd5f4e9e0f332e9d2a346e98525dfe97db2a0e95de944e8d3dd55e87fa702e83af8b5e825493c
  | 7, 22 => 0xffdf9f6affa51c9eff68985bff2c0fadff27f417fe611dbdfde20363fd9c6aa0fd84175bfd1e2335fcef2995fcaf981efca4eae2fc79fb90fc64b55cfc5978d2fc38c45cfc09642efbc92630fb70e3a1fb2c27e1fb2378b5fad9257cfac55874fa6f72cdfa51a22ffa3c8d38fa01c57bf9f3480af9dc8960f9c1622cf9867827f93ef3d4f90d54b9f905cab7f8b0cc1bf8718d19f85107b4f7ea53a7f7aedcd5f7610cd8f73f9542f7215584f70fa131f707a615f6be1b59f6ba9977f69e2314f68800fc
  | 8, 0 => 0xf3ad1d20f0eb80d0e5a47ce0e1ba54d0e0815b50df8ccb50dc3730b0d82bce40d1f0d050ca67d530c96cc030c8c6ab90c773f860c5d09e50c0d30c80bfe0a830b2a663c0b0609310abeb7b10a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a2c15650a165c0409de22d10958a75709362f25091c8009090539cd0833f08107db97c80777873806f8520306eb5efe069910f8068a02260681adb405dedabf053879fc05133d1404da411704d9263804c06354048b09aa0449746d040b5797039fa6b503976f44030b9f2e02b2e7c002b1e7b602211b0c01dbcf08018e46f8011ae94c00e490f200e34df100ddf2a300af7f790067243900274461000a0205
  | 8, 1 => 0x20413c611fa9e4991f714bb31f598dcd1f521a9e1f233dd11f1de2f31e9031351e4a28f41dedaf2f1d6cc1251d48f2521d29cf891d12c60c1cb620801c4f9d401c4f95081c21cf931bfa5e071b7a5e6c1b5837d81b3c369e1afe2ed51ab270b81a80a4a91a1f675619cec221198c7073194af0fa191da05119056fde18f6971718d98dac18d249fc18841622179e92531795e897168f19c1165c071915c9f8f4144d75e413d5d6711398ef5013741cbf136fccfe13172ba712afea6012856fbd127e0843120700081203cd3d11f56dd811aa665d11984aaf1148f4dd1134d98b112dad7010fb98ac10bf01891082a12f1023c85f100f19a0100673930f3fa590
  | 8, 2 => 0x2ecb0af82e5ad0f42de250752dc2dfc42d85324f2d3e919c2d2f250c2c6412602c54b4db2c3f58a52c07c3d52b7606152b6edaf12b61d0852b57d14a2af013f42ae4618f2adb030f2a709c152a68cb132a6571862a4383fa2a03bd0c29c14690299e18fb2993b03c298a64c9294880552946da27292cd5a028f77bf628e371b928c93b4a28c7ba9327dc96a027b71d742788a41f2770017727335ae826e82b0126bb18582651630826404a902629e4ba2603f20d25eb3ab625cf8ed2254a64ef252c39f9247c3e7f2406283b23d8dc0a23c8f7f1237cdf752374e4992337f35b22e2f89f22cbe4a522a83ace224ab559223364cd217a73ff20d53b2f209f6777
  | 8, 3 => 0x4005044c3ff68f7c3fb6052e3fb432f63f6bf1183f465bba3f3c68383f2f8ff33ef803273ecab33a3ebff62d3e95daab3e8e344a3e27bcf73dcd74d43dc259163d5b38783d4653de3d421e443cecc7523cc3a4413c82caf53c72e43a3c47a3c83c1a0eb13bef7fd43bec44403b7a38d33b6203c23ac240543ab903833a9b4ae03a93fdb63a909cad3a5d6d8d39b58883394fb8b438fa1ff637db8c59378e462f37839df3375cae67373921053674907336650291357b370535758c3a353ad8eb351f28e734f24128340a2dc333fa8a6f330faf923271372f322fe9df321af59831cd2cc2315b8c383157935130f8a76830290db42f577e6d2efb36e42ee48080
  | 8, 4 => 0x5398c6f2536d36bc53580fea530624a652d9dbb352c7434052bb119b5288adbf5259d3f651e8ca485193eedc5169f3c25146eedb50f2b44d50a4bc874fb656414f8c4ec84f47666b4f3dc68f4f23b3f54eca5aec4ddd2f934d654bd94d1f0d0a4c197ce34beff0934b8bd0864b7de2204a65ae6f4a225d604982a83a48c7664a48c49ed0485d335648262bfc4824f9f147fa03ff47e83f4847aa8650479eb2bf4732c7a14719203d469f0ce9465611ed462e36a1460f732745c4a49d455186bb44fde1ff44cc331244bce07c43cc671743007ac44210a9cf41ee016441bedf38416b83fa4157e95441579f7d4127055140fbaa5140e84f8e404f1c0b404bf199
  | 8, 5 => 0x6633c4bb661c891c65c297b665bf9eef65a9e554658d4dec6589e6d0657e3cb1650d018564fe0ced649c97a1642c250c640b0b2163e0daa3638c7ff9632cf89862ec7d2c62e4a824623d59bb61cbcfb861ba2ea661aab76f619d587e61437d3a611f4c9560e2837260de9ed7608c27d85faa0f485f4c0a025f0070025ec4e5225dfdfb1f5df314645cd9d4965ccd19515c2d31435bc117205b642e405b4549cd5aec5f875ad971495ab1743c5aa50f235a9e160e5a04d7e25985c237595bcad859241ad358d9d4175863acf85843cc1457b36da457071c3856f6dacc56d70d6f56be7b5a56bc14ea5566f34b54faa4b654c439e7547a381d53f686ff53af9a6d
  | 8, 6 => 0x7656ba3b765248257646b1b37610422375f5044775a3384475835276757c98e975799391755088bc74a1af3c744b2fc67433b9e77432ac4a74202eff741e585273f2d57473f1f2d1739aba4d737eae2a731551ac730253f472ddcc4d723112c2722f1a6071ed8a39712eded371246430709f29e0701382ee6ffb47d66ff842d26fe334a96fc23a426fbcfbd86efb5b9c6e9f6f316def1a866def14606deb298d6ddf9bf86dc9ac696d7021b16ce1db266ccba2d86c6fb5386c3fb0cc6c2af9786be59fe46bdfc9916ba28d866b6945db69f7689d6990f250696c7d4d68cac957686b79bd67c38335670c27f966f0219066ef426166ecf7c4668492776673a3f3
  | 8, 7 => 0x878bfb7786cc728e8679d8ee866a8faf85618e7785096e75847d64f584515c62843c7a35843c130383a2a3aa8335bccb82f60cfb82bdd06b8245fc6c81825f16817a4a4981544ac580f8674380bf2f29808328c380761e00805cdfa18059a2528033a9f3800163fe7fd0a08c7f4e6f717f3218677eb1fcf27e6dab6a7e66cd0b7e5546467e22d36f7e1a41d17dd54d407d8efbe07d7af2fe7d6c23487cd1c3137c64df8a7c35fc257c112c327bf5a68f7b71e4607b34b1e67b0410d47a915ed17a73dcc57a72d5957a71e2597a55ec8979eed83c79eac4a478bbf1df789c2ad67761408c775fe21d771805597703944876f5200b76ce8273769239d876808453
  | 8, 8 => 0x9953801d98a02c33988a940b9838f14497a08bf0973ed5bb971576b396f806e596bfd52d961097e395f6170295a5e4029575775e94ba15be9474a5f3943c37c094354ce0936e5d7d92e0a5cc92b76c1d920cf37f91d4f78c916cbbed90e558af90bdf7529073265d9052b663904481bd903fd50c8fb8059a8fac9e2b8f50254b8f2793da8ebcff4e8e2c693f8e2a5d028dbb17a38d8d8c8c8d7050208d6ad0bf8d6196138d2ca4e58cf9d90f8cf5db518ca08ee28c564a1f8c376bfc8c11d1b58bf8ef468b313f378af104c38aecbbcc8addefd28abc432d8a80765f8a4c21108a31c0758a1e349e89e55ab8891d8b73887d9a7e8870e3ea87d44ae6878f7c00
  | 8, 9 => 0xac0707d9ac03c689abd1ae2fab9132c3ab8343f3ab31a285aae6729eaaab0016aaa5def9aa8f5ebaaa0ea173a9dcb0daa990779ba9873909a9663719a930dd6fa918adf2a9167427a8cdcb30a8836763a87d0737a86d7689a854886da8249728a81cf1a1a7da70eca7b45779a787170ba7451c10a7325707a729c84aa6c36e48a641cd3da6132c8fa583c668a570bcdca51d260fa4c972f6a477a994a4219285a3bc95ada37e26e0a2bcd0bba2856c09a1f93924a0d911b6a0580e3a9f9d36f59f7083209f665d639eb0b8559ea809f79e80c2f39e7fde839e6b37349e5286c59ddc40279d99e6009d7dd3be9d74f3089c2db8489b2729919af4a61499e605dd
  | 8, 10 => 0xbef6fdbcbeaa9bedbe9151c1be46a967be3cff8dbe28080dbd29a123bccc0212bcb47917bca76cc7bc96a868bc493651bc358b80bbec2fc5bbe65413bba1d803bb73ec4ebaf6b536bac7e909ba6412eaba5dd02cba193071ba1050b3ba0d321fb9797ea2b95c4acbb94a71c2b917cd8fb91526ddb8e99161b8d96746b7bcff6cb77b7096b6ec6992b6e1f9a3b5f3d32ab5c96880b574d8fab521d7e2b3a73663b36f1e86b359fd8cb2f97e81b21132e4b1b9b89cb1835a13b0ba412eb02a5e0aafe6373aafdf0f0dafb0dd90af1e1cf4ae97cbcaae42d19aae320383ae0204a9adeac070adb40031ad59fbe6ad0ecbffacf5c393ac905a35ac6a2aeaac36fad4
  | 8, 11 => 0xcee4c0d7cdfdc547cd8669b3cd75390ecd221a8ccd1d64afcd087d4bccf611f9ccb1442eccaea0ebcb9ed109cb82b72ccb56f0a8cb4cccc0cb22ca65caea6e3dcaada87dca5fb61aca247a61c93813c2c8fe0049c8abfc00c89dcc01c88e04d1c8056c20c7d6cdfec7ca2bc0c7b2b977c78ef939c77f12c8c74fc98cc749d4ecc701aeafc6fce2b0c6961c3bc5d12534c5bd75a7c5abd254c57e8c6bc57678aac51ebd74c4fea445c401c7bcc3c94e1ec397ce49c3951c46c35c2706c32161ebc31a71ffc30c1d85c25b793ec24ca125c24a4dcbc2054b3fc1c961a3c1a17268c1905420c188a4c0c13ca045c1162fb5c0b1d38bbffa6377bf932072bf604b5f
  | 8, 12 => 0xe4f1973be4c3df4fe48b24f7e39c45fae37423f2e2b31bb3e2699555e1daa23be1b418c1e1424fc0e0d994a5e052c65fe02ff8c6dfdc66f4df39d17bdde4342cdcda0277dcae7700dc11c6f9dbed03a1db22e5a3dab1a916daaf06cdda79ad23da3e4308da3bba91d9ce1a0cd980a4dad96314cbd8a178c2d8a058a1d886ad6cd866e599d85ec19bd85153c2d744e4e4d7202886d702bf77d6cc961cd64c5e49d6324223d6069045d5a17579d5785759d56e1b5dd4a43cbbd4950c5cd4029aa7d3917163d33a43c5d3261dd9d300a4b9d2ffd68cd2ef3c3dd2e7ae7fd2cc32a8d18f0176d170931fd12c9509d0a58c92cfe6bf07cfd519a2cf2bfc21cf0f4546
  | 8, 13 => 0xf65cc7a3f65a6128f5cfbdb3f589f083f50052a3f4eb2b32f4ea3e47f4e5aef1f4d53b27f4a87c20f4985f28f3481209f2d2750bf29f9c74f29d48ebf16dda4df110d2ecf0fd7c3cf0ec9208f0cb414af0ca0198f0c94cbff0c1a738f031a44befced22eefac982cefa70086efa22a00ef83ac5cef7f5168ee9ef714ee43f5cfee287bffeda38237ed4cb68ced407379ed235708ecd2ff23ec4d3744ec49cb77ec02065ceb9a0147eb693e5beb2abf7be9ece1f0e9c11186e9b0e5b2e98d012ee955a311e945017fe90c618ae905cf20e8083267e7f270b6e7b46f4be7919837e6dd75bfe646e807e5e6e061e5ca1755e5b9d19ce5b3348ae591dc4ae548998e
  | 8, 14 => 0xff86af3aff4ee851ff42f187ff1600c5fe2600bafe02d276fdcbb131fdae81a5fcfd74c7fc481500fbd7cab9fb7f6cb6faea3f8cfa8ae9a3fa551912fa46cffdfa3b72c5fa15893bf9f4cbb4f9305a69f9073b8ff83aaf27f8213c27f81e769cf7e6f7f4f7e43a7df7cc7253f79aa205f72e8184f6b1a46c
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4d292fa8ecd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35e7a48b85c4f4d0e5c19f364586cdc5d475dbbe83f2081f13dd5d1c1343d60ba19d9378515d5932113753dcd0542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x308849018001215080c00000000021e611093030010809101a1040038c0c000000820c00000101016a90820181800000000231ac22126060026041204e2212071818005521080c000000000e00054552036c908201818000e15080c000a908406002100e203001082010180000000008000000000c0000000005000aa0810085584424c0d08c00aa60600000401020012820900a6055040c04aa420806060000000000
  | 1 => 0xb108201818005510080c002aa0040600154162030002c42101800c115080f08ca2126060030484203000aa0510185984424c0c002a8044060042484203002122a101e1584424c0d82c221260795210403036490820181f10d9054c0c00a400a402c961109303003002a9018000001840400420aa40600000000098c9aa6a181f1181354c0c00000000091c604d530300000200830000000000c004c0aa4060052041201
  | 2 => 0x608808011905480c00c09aa406000000a10400000420808000604880c006a8804060042494203000b00a9018018132080c0000010202000000a1030018284901800d540080c000001c20800354d420300232051018001935080c000001c20600464842030032a2010180000018410000008220200000c110400034849018000003840400c2182406000540e203003288490180000028404000301c4060000040105
  | 3 => 0x2c609018019542480c002001c40600324062030003460901800c105880c00c41aa406004000e2030002a429018000010040c000000c206004540a2030010a071018001901880c0060928406000008410300000420820001602880c000002420200264d42030002a091018001600880c000b2124060000055103000000b0818001603880c008482c40600000161040001c09101800000344040060814406002600e203
  | 4 => 0x12a091018018131080c0064824406003548420300004051018001610080c000b20040600164d42030010a091018001535480c006a81c40600055092030002c409018001645480c006a80c406004240e2030002a4a9018019540080c000a992406004240620300000090818009503880c00200144060030481203000340a901800c145480c006481c4060005406203002000510180000104410000000a2020025406203
  | 5 => 0x322a1018000a04880c004081c406004540e2030002c2a9018009525080c008a80c40600064942030032807101800d910080c00608aa40600058062030001c4a101800c103880c004c82a406000541620300192641018019530480c006080c406000600e2030031a849018000a03880c002a8a84060042455203002326a101800d504880c000101c40600600162030000c05101800d905480c000100c406000540a203
  | 6 => 0x12a01101800c900880c008492a40600424c92030000064081800c921080c000020a2060042485203000aa071018005501880c000b02a40600000021010010a421018005905480c006082a406000010d10300312609018019401880c00000a820600610812030002c091018010902880c00001a82060016002203000244a101800d940080c006082440600100062030018a621018010001880c004082a4060005515203
  | 7 => 0x8a8818000025440c00002002060000085103000000a8818000040441000001aa20600000c110300000090820000042440c004a88040600324402030012a80101800c940080c000b1aa40600304d52030018a421018018542480c000b12a40600058c9203001300a901800d502880c006092a40600304c9203001aa011018005504880c000b10a40600424d52030012a05101800c121480c000018a206003240a203
  | 8 => 0x828820000010440c0000102206000009410300000648818000000840c00001882060000109104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x140004020000800000000004018080001000000000
  | 6, 0 => 0x5044200307824060e06800180905000160005010060a0000006000002400000401c0c00
  | 6, 1 => 0x100003e110f07410000e00c221b0386806190001c0014000602e160a8500806098200812
  | 6, 2 => 0x18a022110d80000031381008030a0000026000940000018440008120500023110001421
  | 6, 3 => 0xa0102c04020ac06080880008040180040070500c1420000a80000000480629018281003
  | 6, 4 => 0x500030140a000101d1789c000017000000805000402d000200603020b00611040004e04
  | 6, 5 => 0x746e141b0006a1d1a0cc1403018c814030184408261880c4c200180c0e0318080061d
  | 6, 6 => 0x130506c11000002c00018c400111e07c06001d8903a201d0e4060804874700a
  | 6, 7 => 0x188044000505014000002810001300c0608128745000200207e041f0f87a0300028100b
  | 6, 8 => 0x100003038000013
  | 7, 0 => 0xe91c96001104406081c0008a4a141240042041208e42041188a1d050a0880a218208441
  | 7, 1 => 0x4020a8002714ca40a05144880a21088a01627924544e0582896000f874144d04130140b
  | 7, 2 => 0x50443a5d0e894145c2891814552b00000091d96c92252d05822532416410580b15cac55
  | 7, 3 => 0x330a0c26532020a2223218c4408040a0004908828146205084c2423017c504915020bc11
  | 7, 4 => 0x1800306d0e844506d3517c921d2d1b4d80a04000d61635118d200089204408340a00067
  | 7, 5 => 0x50a0da712f82014500e98c8c0838044ae5a379b8de0005000100014044446f0515cb66e
  | 7, 6 => 0x1518cee5f051908476140a0ea5c2880022720507cb60431800500a379d01073391ac3a1d
  | 7, 7 => 0x2110822091520482803f888fc7d0002814113e1ecb611150004a7a1297cf2780e820906b
  | 7, 8 => 0x449c000880421d0c0a140204a210180084110517c1485421b48c832487c1416001182c82
  | 7, 9 => 0x51084a542a23d1c1d1297c101d318951a0a0e96c3a8c08801161623088005f08a28142b
  | 7, 10 => 0xe918106d1102c2c000ea50c80014208440a0ea4d2409488581090230741449150502c00
  | 7, 11 => 0x3682892974b0001211050510e7224820920a368742c080f828aa1124a1cbe950b1545028
  | 7, 12 => 0xa0141d1107d365c2d845329a0409484420e80022004c124229905074000a141d49098
  | 7, 13 => 0xf828009e20274149c059709622000009200238a0b4000f8a006002297d34420a0743a0a
  | 7, 14 => 0x20908188c250009425088944a080e9583a0a0f96ca62804828001d4f0449e1d4f945284e
  | 7, 15 => 0x48020a2a23c800a22a50908142a06984d840140284aa1041bd18000480054a0140000082
  | 7, 16 => 0x369914e44231092800531a8c80021294925b52075204824020006d210a00011519345469
  | 7, 17 => 0x202a8840856190be250eaacc8351417c3a222b9b854aa53828be464a0015200232955022
  | 7, 18 => 0xe8743a0004020005f2eab800ad3902444a0231c050111b888104a56028141d22a804400
  | 7, 19 => 0x591b414b3368a0147f591e490283696c3ab1582095e2202028a20a2e944da25568a04400
  | 7, 20 => 0x5b92450b60ea0cda160e820921b0ead118b52496cb68205000921d3687406b405074de0a
  | 7, 21 => 0xb0a0144a3900094ba5198c145100000ccb9002e0005f0e97cf21f289996c89002857021
  | 7, 22 => 0x14400675faf8122a05020e41d2496d7a5c1102000bc0019010000e9c810255809422bb
  | 7, 23 => 0x5800b85261828b2496121cbe280e844e40a12afd7c5224b045434153002c1d0e8001446
  | 7, 24 => 0x108f02226875881d020013042230288c4b00208ea08619655a006131022000e9b44a46
  | 7, 25 => 0x88f4fac7050a15e112a888104663088501d6287c14784d108fa280e87490001417d3208
  | 7, 26 => 0x88000011089900016150753c1614320c8220e908145b1f328120064b2092c60890968c5
  | 7, 27 => 0x546d298a1424a21060da2a0eb31740a66974148c36b3196250505814cb12844ce28
  | 7, 28 => 0x248294e5c052501428043094a1128888941d05118441114029461d5220920082d8603a1d
  | 7, 29 => 0x681b45042240a8002850020221d678883a9056144145f34aa8141d1407540c4670008c11
  | 7, 30 => 0x48748c6d1400152045500054112e8015a0011094280a151b43a25000a04a49420a010a5
  | 7, 31 => 0x17c0000238948c110004454b200351a6492e118bed268a38241d002bc88250482854ac
  | 7, 32 => 0x512116c0a0411822410502174460b0743a250e87414a52f8003a4600109684100350100a
  | 7, 33 => 0x220740000089084a0904129580a04000cc841107414b20517cbe1d6b0217c220eb55700a
  | 7, 34 => 0x24af884250e99820280008814280b17cb6d928b6012082491050d7248882c6d45800e4b0
  | 7, 35 => 0x462f9861d08b084a0a69844146401b14101605028500a14368501d000a010031280090bf
  | 7, 36 => 0x65b74d611248503a5b2d828f0096e001040a2d821b618050001449000282c6d2d86000c4
  | 7, 37 => 0x39001c4226438414e02d1b082280e9b4940a3807484df0c318141d6287444de5c1f41064
  | 7, 38 => 0xe874900015001960804108da6300000947d00028541f112102211211e0b46f360a1c6c5
  | 7, 39 => 0x12858002273074a2e51111810091116d5acd35b9010cc00140005b0e98c542800074000a
  | 7, 40 => 0x3d8a1d4d4748848e782f8884a280e9903a2874350441d24000a85f3211800e7211ac00cb
  | 7, 41 => 0x480a1d85336874002a32028da220897c104208874147b5a029d61105074007d460283a0a
  | 7, 42 => 0xe97c924678044541624bbcde0004a39dc460ea50c8001296d0482368a03aed38044002a
  | 7, 43 => 0x504508160ea90501d14044da5f12801a62a050003a5f249a4b41d0f92492080023810a9
  | 7, 44 => 0x220a8148441050140a7907428001407c22a508828281d088a0821f2d97c060a788212049
  | 7, 45 => 0x671126c225b7a894501155088b80a7a1708cf3
  | 8, 0 => 0x5074d07526950920a113e43a253a9d44a490ebe1b6f90e8949af87b88844750e87400f6
  | 8, 1 => 0x11135fa820ebedf6756d935ecfc338004af77b119b62514134ce4d7e3ec14680ebe83a25
  | 8, 2 => 0x7b1342c111290850110e8a1fe647c1d43a1d7f3f414252a0a0ec11128744a767d8743a25
  | 8, 3 => 0x7e3d8ec547e8203af87d02822fd00404e0677dbe9930205045f1010ec00505f040a084fb
  | 8, 4 => 0x140283a251299df6700e824de5436874128b81920eaf80409450253ac0c1502089d8225c
  | 8, 5 => 0x36828222512bec3b0436be0010314045160a0ebe516000ebee084d143ec44700522d161d
  | 8, 6 => 0x3a93414220e924a825458884a2232150442233874cef97c0742c4d113d8101d05075ecd9
  | 8, 7 => 0xb074221d000a0501d110744a0a08bd83b0505094a825410203a090419d042882c142282
  | 8, 8 => 0xe84422e17e821f21d1292a0049001a1c20a0ec0c44fb0507422280e8745025050949a25
  | 8, 9 => 0xa03a0004075f64a0e8a03a0a269d84adb129709afc7e888505c831a0ea42141d8eb00
  | 8, 10 => 0x40283a4212894ea25249c01008240944a1d801083a5126c0814fa12844501d7d950504d
  | 8, 11 => 0xe8203a1d04408000832089f6cd1288815027b19000cd7d0003a6d268883af68087516d0
  | 8, 12 => 0x5029f70436a2c4a1d150748408000289afb141c0502a0e874a8280540ca81d34074ea22
  | 8, 13 => 0x8be03a002fbf8440a252083a253a845a01d7b3e08c28458a0000a1116c5028128743a8b
  | 8, 14 => 0x418441d24095f667000943a1d14144ea1114150441d26bd83a640e8203ad97b8204ad0
  | 8, 15 => 0x12bd83afd0402844227d8003a6d1409410000ec00a24d830743b0541089161d338944a0a
  | 8, 16 => 0xe8004a0012c083a251100000280e88a01040e87516f633b845028088284ae133924b8ff
  | 8, 17 => 0xea2c141d048443a250007410252a0943a1d3b0004a5c7e9d8a8008104400670e801fa28
  | 8, 18 => 0x66919ec287f9d44a4a141c1fe112502854254582814250e84414f8051903a1d1284484f7
  | 8, 19 => 0x8115204f604094141d050a090510e889ecf6128a04a1d3217ccf023b074a20a0e99ceacd
  | 8, 20 => 0x4075f6752f8743a1d230203a5408874da002a124a81d048960400000a84a0a0e9d60a48
  | 8, 21 => 0x7c0883a752a08800f800075f01d3b0a0ea00040001000811a04afd0009414d0043e04af6
  | 8, 22 => 0x7b028440a0e99c3a677d8949a0a0e875f075830a0502815044ce4d140945011140284a25
  | 8, 23 => 0xe875fc671107604227d0283a1d14409f00a3397c50110ebd84af72319c1425153ec3a28
  | 8, 24 => 0x7c095fa1d05324ec1d0ebe04a0a7bbf414670e802081d140445025000a04a287f074a825
  | 8, 25 => 0x33920000a08a2ca302040003a8b04075ec283b129f0fb2e3f4ec763a80044006488800fd
  | 8, 26 => 0x7b028a22526be1b28b268004a826c9d450087e41ca8760e829fe4a7e9d44a0a2a0003a11
  | 8, 27 => 0x128204a46128589a1d111501425813e04afe114044a2812c084af61507490fa26bec0011
  | 8, 28 => 0x1f625040284ac9129703a0a0e99c5025140743a253b0203a280e875165f7e8760054
  | 9, 0 => 0x25128744425110743a221109444221108844221108844220e89444250e888441d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 1 => checkCutEntry dom_93 roots_93 7 s ws hint
  | 2 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 5 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 6 => checkCutEntry dom_92 roots_92 5 s ws hint
  | 7 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 8 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 9 => checkCutEntry dom_111 roots_111 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 181 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 181 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7_768 : ∀ i, 768 ≤ i → i < 779 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 768 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 779 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))))))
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
private theorem z8_432 : ∀ i, 432 ≤ i → i < 445 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 432 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 445 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 38 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 38 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938435147622384747522555904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101266__k11_aux

theorem PEqualNP.Outside.V_meta_101266__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938435147622384747522555904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938435147622384747522555904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101266__k11_aux.upper, PEqualNP.Outside.V_meta_101266__k11_aux.lower⟩
