import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113738__k11_aux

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

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffaaaa000000008888000000000000ffffaaaa000000008888000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffafa000000008888000000000000fffffafa000000008888000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffaaaa880000008888000088000000ffffaaaa880000008888000088000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffff0f0f000f000c0000000c0000000fffff0f0f000f000c0000000c0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffafaf800f000c8880000c8000000fffffafaf800f000c8880000c8000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_115
def pairsG : List (Nat × Nat) := [(19, 51), (33, 97), (35, 51), (35, 99), (48, 112), (49, 51), (49, 113), (50, 51), (50, 114), (65, 97), (67, 99), (80, 112), (81, 113), (82, 114), (83, 115), (96, 97), (96, 112), (98, 99), (98, 114)]
def r1sG : List Nat := [19, 33, 35, 35, 48, 49, 49, 50, 50, 65, 67, 80, 81, 82, 83, 96, 96, 98, 98]
def r2sG : List Nat := [51, 97, 51, 99, 112, 51, 113, 51, 114, 97, 99, 112, 113, 114, 115, 97, 112, 99, 114]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [107903305609313, 107963183489392]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000f00000000f0000000f0000000f0000000f0000c000c000c000c000c000c000c000ca000a000a000a000a000a000a000af000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x781fe0f3e3996342b37ffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffaf3eb996b56b77fff5a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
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

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f0, 96, 100)] (by decide +kernel) (by decide +kernel) low_115

namespace S_123
def pairsG : List (Nat × Nat) := [(11, 27), (19, 27), (19, 51), (25, 27), (26, 27), (33, 97), (35, 51), (35, 99), (41, 105), (43, 59), (43, 107), (48, 112), (49, 51), (49, 113), (50, 51), (50, 114), (56, 120), (57, 59), (57, 121), (58, 59), (58, 122), (65, 97), (67, 99), (73, 105), (75, 91), (75, 107), (80, 112), (81, 113), (82, 114), (83, 91), (83, 115), (88, 120), (89, 91), (89, 121), (90, 91), (90, 122), (96, 97), (96, 112), (98, 99), (98, 114), (104, 105), (104, 120), (106, 107), (106, 122)]
def r1sG : List Nat := [11, 19, 19, 25, 26, 33, 35, 35, 41, 43, 43, 48, 49, 49, 50, 50, 56, 57, 57, 58, 58, 65, 67, 73, 75, 75, 80, 81, 82, 83, 83, 88, 89, 89, 90, 90, 96, 96, 98, 98, 104, 104, 106, 106]
def r2sG : List Nat := [27, 27, 51, 27, 27, 97, 51, 99, 105, 59, 107, 112, 51, 113, 51, 114, 120, 59, 121, 59, 122, 97, 99, 105, 91, 107, 112, 113, 114, 91, 115, 120, 91, 121, 91, 122, 97, 112, 99, 114, 105, 120, 107, 122]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [116733892587617, 116793768894832, 91505773207859, 63958143754523, 107903444327265]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 2
  | 5 => 3
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xca2b24995f0fb3f9
  | 5, 0 => 0xc62416395b08a599561ad431
  | 6, 0 => 0xd717d1f47dacd9be569c0c2d530637b95213c5d12020335520193f98
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0000000000000000f0f0f0f0f000f000f0f0f0f0f000f00f0f00000f0f00000f0f00000f0f0000c0c0c0c0c000c000c0c0c0c0c000c00f0f00000f0000000f0f00000f000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f000000000000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f505050505050505050505050505050500000000f0f0f0f000000000f0f0f0f80808080808080808080808080808083030303030303030303030303030303f000f000f000f000f000f000f000f00f0f0f0f000000000f0f0f0f00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x5410432104
  | 5, 0, 0 => 0x854175832175652105
  | 6, 0, 0 => 0xe8592168592d765921c768591b7668521768591a768592106
  | 7, 0, 0 => 0x8592176
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffe00000fff839ffff900ffc1ff81eccc0318c6d100f801ff818ccc7358c6d70036be637efff000000000
  | 0, 1 => 0x1fffffffc9419c81000fffe0001f000634006c73338ca73928f0f839f0719ff0001fffe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff5ada0fffffffffffaaffd1ffa5fccd735ad6dfaaffd1ffa5fccd735ad6df5576bee77ffffadef5ada0
  | 0, 1 => 0xa525faa8941188000052100001b445634a56df3328ca52920f0fa39f071bffadeffffe4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc4577be360d528e84f0f0f5c41e4e9c0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 76), (14, 30), (14, 78), (22, 30), (26, 30), (28, 30), (28, 92), (36, 100), (38, 102), (44, 108), (46, 62), (46, 110), (48, 112), (50, 114), (52, 116), (54, 62), (54, 118), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (68, 76), (68, 100), (70, 78), (70, 102), (72, 76), (74, 78), (80, 112), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (96, 100), (96, 112), (98, 102), (98, 114), (104, 108), (104, 120), (106, 110), (106, 122)]
def r1sG : List Nat := [12, 14, 14, 22, 26, 28, 28, 36, 38, 44, 46, 46, 48, 50, 52, 54, 54, 56, 58, 58, 60, 60, 68, 68, 70, 70, 72, 74, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 96, 96, 98, 98, 104, 104, 106, 106]
def r2sG : List Nat := [76, 30, 78, 30, 30, 30, 92, 100, 102, 108, 62, 110, 112, 114, 116, 62, 118, 120, 62, 122, 62, 124, 76, 100, 78, 102, 76, 78, 112, 114, 92, 116, 94, 118, 92, 120, 94, 122, 100, 112, 102, 114, 108, 120, 110, 122]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [116919117040740, 77164290404428, 116806704319600, 92617587433036, 116918613724260, 63971028651038]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 6
  | 6 => 14
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbfe59930b73daa5d9297435849c4416c3d93e87128952cea
  | 6, 0 => 0xfb022fcef5aa3706ef1d8f74d37497c9d208be0ac9dcc0d183f0f7ea7d93125077c76deb5cca1e8f4900c2cb4121a4993134806914e06d24
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a155555554000000000000000000000002aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000a000a000a000a000a000a000a000a00111111111111111111111111111111112aaaaaaaaaaaaaaa800000000000000050505050505050500000000000000000
  | 0, 1 => 0xaaaaaaaa00000000aaaaaaaa00000000000000015555555555555556aaaaaaaaaaaaaaaa22222222222222244440000444400004444000044440000a0a0a0a0a0a0a0a0808080808080808155540001555400011110000111100002a802a802a802a80220022002200220055005500550055005500550055005500
  | 0, 2 => 0x2a802a802a802a802a802a802a802a8000555500005555000055550000555522222222222222222222222222222223010101010101010101010101010101002828282828282828282828282828282c4004400440044004400440044004400
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x148858540541d41501487485488388c0621c620998a4188206
  | 6, 0, 0 => 0x521c550b00a438c416015071502c029107985805220f20b00a440a216014883c02c5220e2081c0441c4f0b0088388266038a441c4c029107685805220ec0b00a441c416
  | 7, 0, 0 => 0xa441c416
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 39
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
  | 0, 0 => 0xf0fc73fbffc000000000ff0000fffe0003ff03ff078000000c0399f3332b0dad1effffff000000003c3c00000
  | 0, 1 => 0xffff0001fc000003fffffffffff36b478033200da018000f0f06343803ff00da018f0f03030305bc3c0c3e0e77
  | 0, 2 => 0xf0fcf07c623fc00fc00f87333353c94b8400303018d0efff0f038c043030080c0c16
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x555f3fd73ffffeab2ab7b80ffaacafffe02abff03ff47a505535d239ff3332b1dad3effffffadef15557cfe14bc5
  | 0, 1 => 0x55350001fc0000014843afffffffffffe233201da43a555f3fd73ffeabff03ff47af0f535fa39ffc3d4d7e8e7f
  | 0, 2 => 0xf0aca05c6015400fc00b85333353894b051130b158d3eaaa0c028c003031091c8c3e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 14 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 0 = true)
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
def pairsG : List (Nat × Nat) := [(11, 27), (12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (19, 27), (19, 51), (22, 30), (23, 31), (23, 55), (25, 27), (26, 27), (26, 30), (28, 30), (28, 92), (29, 31), (29, 93), (33, 97), (35, 51), (35, 99), (36, 100), (37, 101), (38, 102), (39, 55), (39, 103), (41, 105), (43, 59), (43, 107), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 51), (49, 113), (50, 51), (50, 114), (52, 116), (53, 55), (53, 117), (54, 55), (54, 62), (54, 118), (56, 120), (57, 59), (57, 121), (58, 59), (58, 62), (58, 122), (60, 62), (60, 124), (61, 63), (61, 125), (65, 97), (67, 99), (68, 76), (68, 100), (69, 77), (69, 101), (70, 78), (70, 102), (71, 79), (71, 103), (72, 76), (73, 77), (73, 105), (74, 78), (75, 79), (75, 91), (75, 107), (80, 112), (81, 113), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (90, 91), (90, 94), (90, 122), (96, 97), (96, 100), (96, 112), (98, 99), (98, 102), (98, 114), (104, 105), (104, 108), (104, 120), (106, 107), (106, 110), (106, 122)]
def r1sG : List Nat := [11, 12, 13, 14, 14, 15, 15, 19, 19, 22, 23, 23, 25, 26, 26, 28, 28, 29, 29, 33, 35, 35, 36, 37, 38, 39, 39, 41, 43, 43, 44, 45, 46, 46, 47, 47, 48, 49, 49, 50, 50, 52, 53, 53, 54, 54, 54, 56, 57, 57, 58, 58, 58, 60, 60, 61, 61, 65, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 73, 73, 74, 75, 75, 75, 80, 81, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 89, 90, 90, 90, 96, 96, 96, 98, 98, 98, 104, 104, 104, 106, 106, 106]
def r2sG : List Nat := [27, 76, 77, 30, 78, 31, 79, 27, 51, 30, 31, 55, 27, 27, 30, 30, 92, 31, 93, 97, 51, 99, 100, 101, 102, 55, 103, 105, 59, 107, 108, 109, 62, 110, 63, 111, 112, 51, 113, 51, 114, 116, 55, 117, 55, 62, 118, 120, 59, 121, 59, 62, 122, 62, 124, 63, 125, 97, 99, 76, 100, 77, 101, 78, 102, 79, 103, 76, 77, 105, 78, 79, 91, 107, 112, 113, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 92, 120, 91, 93, 121, 91, 94, 122, 97, 100, 112, 99, 102, 114, 105, 108, 120, 107, 110, 122]
def mpG : Nat := 0x7ffffffffffffffffffffffffff
def pool6G : List Nat := [63871367978523, 116871866839137, 95860283040844, 64035162377246, 116811015867504, 116923159366756, 95920999588147, 107920552584289, 59577277112627, 63975323618334, 114715797451361, 116923395230820, 99330618700571, 93721394028108, 116780951101810]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 45
  | 7 => 765
  | 8 => 684
  | 9 => 45
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xf9c2745bf5d78a13e704dad0e0a272b6df4548b4d556020fccbdd4a7ca742fc3c96ffdf8c405e489c067cfb8b96108cfb7be1b69b1c02771ad74c293a8301ef99f506f6f9e64a4ce9641710f8ef5894b8cdb9e19890e09fe87ec5fb4807bd5f57a976e46789afcba76e082727009635a6a15a31a64cb2d766425a819594311d43701c3712db2f07e2ce4ebc92c5aabf92a6dbd5c26bd758717f6bf5a17dea81e0f1afab80863b3ff0820230a0683e30403eb20ac
  | 7, 0 => 0x19edad7f17f3691517bf34b417219a4d16d9da46166030cc165ad6cc160187df15c963171455064213db80c413cca60e137d159a13093ac91217d218120d0f3e11e9a0af119b4df50fc21ad20f7b6c2c0e150fb00d45ccf60cff68d80ce1d5850ca660d80c52c6710c451f2e0bfe21200beef12f0bb16cc90b54e87e0b4e86960a91bd830a61ec200a5779500a35e04f098f4acd08ff05a508b20ca80891d3ec087b71f007dca6b8079798d6072f7f9a0703f3cf06e6a5af0693111505f64e7405adbcb605936841056de29305566afd052a474c04d04f7504c9cdcd037b89870313334202f6ee5302dd72760285c8da01adefc001701e9d014b17eb00d1b712
  | 7, 1 => 0x2ea2529b2e36f3962dc2dfc42d920e5c2ce4ebc92cc663a72beec9102b895bc02abb391d2aaf75172aa3ee312a6230c02a23f4e029ffda8d29e34875293cc1c128e7344628b34ca628a985ec2899f5ac288550a627b71d74279ef905278b7ca52763609f2757fe68274327e32604191425970400259602d124a7126b249ed59224115f1d23daaaca23d66c01237c273322ee6797227764612271615e21d7fe3c216f511920d44a15200418631f39f1401ec9a6f71ebb6f221d3c2d0e1d1043301cf51ab41cd1546f1caf01861c9b82401c8e841f1c71e4881c5e9a9f1c1b4f211bbca6341b5a390f1aefe2661ae187861abab8251a8af6b41a565cc81a35a33b
  | 7, 2 => 0x428bfec1421a610e41e127b14128b85840cb0ceb4080d437406ff8b6406732c93fa462ac3f0028873ed3e4373ea0d5ee3e43a00d3e06d4c33e02b9c43df1af803d6d90453d459d153cabcc2d3c58ab683c26095c3b8dcaae3b30234f3af7f12a3a7ddcbe3a6dfa2b3a12801f3976a0a9395d73d23878e26b382d9bbf37e6fc043734ec33364a855435d2ac59352a871635001e8d34fe19b3347ab70e3315346132f7c6e732bdc416328181fc327dfa05327d376f3233e70f31e78888318be44e3144371030f8a76830cdbf4d30c1874830be633530b353c1305d900f3037f13330166e862fefff922fce003c2fa0901b2f9746aa2f3605002f323f7e2efc0c8a
  | 7, 3 => 0x5aa9b1995a9addfb5a5679105a3f1ea55a25d2055a04736659c7dc1a598bd127580d95105756bf36572a366257105f8756cf2e8f56b5173b55e8acb955cf124054c5c3a154b6764c5465cdfe5462dc165428944e53b74a9a5347aaef529265b75127d968510e3f3a508cb8124fd24aa64f794c924edfaee24d9b1f0e4d974eeb4d5727714cafc42b4c37c6724be2eb4c4bd606374b526d134b2f01524ac5b9a74a128cd649dd75b7496638ed494dc8ea493c1125491384b748e36a4a48a6f855484b38dc48471d16483e998a47f4ffc147ec7866472c79c2472ba3424654d3a64634331745e9d92945553f88446036eb4434ab2043c1420743c02be14361a93f
  | 7, 4 => 0x70607915703d20ac7001187e6fbcbc376ed9ebf36e93a4626e6c0d696e295eb96e144d456dd475796d25bd346cf2899a6bfb4b7e6b7f01cc6b5c883c6af397156acca3e36ac05b686a9942516a91573a6a5d6d8d6a40c5b76a1c891469d17f0b69944ca76989a0f6694333bd6884795d687ffb5a6810395f6770f19466fc8cd366b227d9667c5d7c66028f3c65f834e665e403f765a3f96a64e7d4c564cfb0566452ba5e6401096263e67dd563d7187c61c4ca09610723526105ed1760927ba86078bfb15feaad155fbf91bb5ea905645e60fb0d5e0501665ddd22a35dbf7c615da43b845d8b50955d85382e5d2251fb5c6f7e7f5c5f392f5bf9ce315bc1c96e
  | 7, 5 => 0x842ce84784219e82841b593183c1538f83b5fb2483af9dc383134f6282a18ab2829bc4ac82649a20818574418159c9f080b0623380980f6f80761e008056f2547f9565377f570ff07f34ac6f7f20a91b7f16c98d7f08ced77ebd748f7e1cc0b37d9d1b4f7d475ee27c674eb07c4a36d27c35fc257c049b887b7562417b6994847b4e07a07b35e3317aa4048c7a7d51517a511a137a180f4e79f6d08479945916796f7775795538f877919002776d562d7756b3d07746b30e76f2570576497d33763e5acb75b65fd375a999bc75517b82754b767574ffc07c74bbd4ba73ed845973dba24373b93c3b72d6cc9f72bce2ca71b922287186a60770ff8aad708c04e0
  | 7, 6 => 0x9886f9ef97ed2807979656a296ec295d965daa899537d78c9464037593c53f1393b4f3169334d6a192cbdb9a926ace639267466c920fd1ec913362cd9113a2ba9110daea90fb7e4b90f0952e90a7af9c9066cae39021a2cd901edd428f9cdb348f9568fc8f212ce38ef38f198e8f31768e4e528d8e24fbd48e0bc07a8de4625f8d581d288d4c72af8d44168d8d32f1478d31ab898d1a424e8cafb00e8c5bedf68c3351a28c0fcc978ba885288b4773958b41456d8a98c17e8a89fb078a4cadd089e1cbbf896d434e8951777289260e28880cee8687ef607b875bae16872c744a8676cf718645f2558550838c84a2a9738496e31e848f9194847892e484554d61
  | 7, 7 => 0xac9d4b7eac65e7a8ac5bd2c7ac16f3faac013418aa7b3ef3aa5056b2aa1d5a1ca9e134e3a9c19100a92d13a9a84c7657a830697da6d67604a6c37a86a6834da0a4cde5cda4b7ded9a49337c9a401d783a39daa41a378b4b9a3120dc9a2d4b0bba2d128c4a2754b28a1d567b1a1d49452a1c4a359a1bba7cca17419bfa12ecd69a0d8e4b1a0c97d86a0b459529f9ed0dc9f73db939f22ad409ef5815a9e0b91d79dede79d9dbd96649d99405d9d94ea5e9d56dcac9d1992669cb6c4159b8fb2109b0e5f319b02a3d69ab5ef7f9a8db0ae9a5746929a552cae9a53094c9a1ae87b99a96ef699a7df6a999572f6998ff080993a630598dcbe0e98cd057098b731ef
  | 7, 8 => 0xc251f13ec22a08b0c18604b2c1275bc5c11c134cc0b3447cc07bc80fc047c27ebf9f4a40bf96f89dbf7ad17dbf6b8354be1d5fd7bda6d551bd482c64bce877c6bc8f5deebbe2090bbbc864ccbb1884c3bb144307bb0557aabace1b3bba286b0cb966b376b94cd0e8b89a4bd5b88774feb846c6edb7f81430b7ae08a2b754e947b739b4d9b5c738d6b58c3376b55bb435b5582c3eb552ebcbb530286ab4b41887b496c0a5b45d2689b4098ec8b398956eb2ef97ceb2df2d80b2754e97b1935d20b17be717b11e3baab11c225ab0b93c27aff6235bafa095e0af9c5338af750a15af5c0aa0ae46bcf3ae1cc239adc0bf04ada54cd5ad89a750ad5428b2acbd1471
  | 7, 9 => 0xd63069a2d5e7c505d582a74bd5723b89d5411c2fd4fca1f7d4c61c2dd4a5e91dd46da0e1d43ee6d4d40d082cd3e17c61d39c51fed30e7a80d3073163d2c617f7d28a48fcd275bea4d240b5b8d202a09cd1f036bad1d9204fd130158dd12462ecd0f9b3c2d0e5aa67d02833bad0100f4bcfcce651cfc44362cf007eb0cefcf6b9ce860bb7ce4da72fce143b7dcd886acdcd3d5fe9cc478247cc057ca9cb214f4fca468591c9dbe0cfc945605bc89102e4c871f6cbc861f688c7846e85c77d6521c72e71cbc6e5d93ac6e1bd74c67ed741c61e73d1c5bbbe75c56630fac537b917c5321e52c53154c8c526a1a9c3e25d53c3a53f24c3376a2fc3246cf4c313fc70
  | 7, 10 => 0xe9d2a346e977ecd2e96eb876e8f75c4ae7e1bd1ee7d97a98e7d186bee772088ce74bdd42e744fa7de74256dbe668c321e5fd3d0de5eb0704e5d3c32de592816be485ba91e43e99c8e3d9d697e36cade1e2dd48abe289d223e2269ec9e16d110ee13de105e0f8803fe0e9f8b1e0a2eb0ae062fcdbe02ea024e01c9ac7df7e4a35deea97d0de8b973fde5a3219de471fb8de13fccddde397fcdda7b50cdd4a099fdd455094dd1950dedd0b76a4dcd3cf97dc3351e5dbef145fdbbbd8b2db2d59dedae8fa02d9ec8cf9d9bf5e17d969bdaed9682ba7d7eff94dd7b888aed74fbb92d74b9fccd7244ef1d71006a7d6ecf6dfd68a34d2d682427ad64c5e49d633f60a
  | 7, 11 => 0xffcfb59fff3a73d5ff3887e2fd9c6aa0fd90dc53fc792c06fc5978d2fc1a024efc09642efbb19da8fb9fd784faa06856fa6d2ca9fa0434e2f9deadd5f9b12052f9573119f926833ff870220ef8633169f85763bff7bb82e7f7aedcd5f7a652a3f72cb833f6be1b59f6b5523af64e45d9f5aa601df590d538f54c801ef53ae9b1f494a606f48dc47df47c8197f47904aaf417d57ff3a93316f29d48ebf2536c16f2366f09f180fe26f0e6f45bf0b3f493f024e4b7eec41471edc84c15edb4ffc6edb1d2a7eda63b9ded853575ed784389ec1a5c24ebcdba36eba62559eb50b2f4eb1ba777eb0c1bf8eab87239ea5ac554e9d6bf0c
  | 8, 0 => 0x13d5d67113b9b29913a6229013741cbf13172ba712d340b412afea60127e08431247a9f0120d0f3e12034bf411f56dd811aa665d11a74fbc1147512f1134d98b10cf47f7100673930fd78a7a0f3fa5900ebc67fb0dcb36fc0dadfa5a0ce1d5850c96cc030c5d09e50c3965cf0c0d30c80bfe0a830b907baf0b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d609b19a3509362f25090539cd089092cb0833f08107d6e69c074f616d072f7f9a0703f3cf0630f1ee04d92638039fa6b50335e21d030b9f2e02c61e3b029f3d0302364b0c021425eb0207384501dbcf0801701e9d01203cb5011ae94c0028e6e6
  | 8, 1 => 0x2a92cbe42a4383fa2a23fcd82a134ad929cf964b299e18fb292cd5a028e43b1e28d33cda28c93b4a28b34ca627b71d74279ef905277001772651bd62264ef7d72629e4ba2603f20d2591e64625050bbd24bbdf5924adcced24582c8423d66c0123d4433c2337f35b22643afd224ab55921b11340211ed87820e76f1520d53b2f20d44a15209f67772073dbac1f6c42e51f598dcd1e7a9e281d6cc1251cf51ab41bfa5e071b7a5e6c1b5611741afe2ed51ac0a6871a8a871e1a69146e1a64ce4919d9378519cec22119adf713191da05119056fde18f6971718d249fc179e92531795e89716fa6d0e168f19c115c9f8f415ac49911526407d14e4c63813e03d40
  | 8, 2 => 0x404bf1993f4c73e93f3c68383f2081f13ed3e4373eb9d19d3ea9d6383e8e344a3e70b6583d4653de3bef7fd43b860e3b3b833cf43b6409d33ac240543ab90383394fb8b43918c5e238b598033878e26b379bce5137933a5537839df33758d8c13740a3f836c21e2336b8da2f3665029135d682b2351f28e73517af453415ef49340a2dc333fa8a6f33c660013380ffa7326090e2321af5983209bee431e4c1ee31a90883316461b030f8a76830ef0df930be63352f407caf2f1c316e2efd20052efa42272ee480802ecb0af82e8161812de250752dc2dfc42d8fa4172d85324f2d0125432c54b4db2c15bd4a2c07c3d52b7606152b61d0852b1fd4852adb030f
  | 8, 3 => 0x5a659f515a3189ca58afec955843cc145759a0dd5709eed657071c3856cab36256bc14ea55802c59555817c954faa4b653af9a6d536d36bc52f4ce4052c743405288adbf5259d3f651e8ca4851b693ab4fd860234fb656414f3dc68f4f23b3f54ef8d9b44ea4dd984d1f0d0a4c197ce34beff0934b7de22049e3d24e4982a83a493fdda948c49ed048812873485d335648262bfc47aa8650479eb2bf4747e7a84732c7a14729fcca46a00c7e467d24f346710d20465f8381460f7327454ab35b451c491b44a1f9124464ac9d4328eb01431145a44273a13c426ce242422334834210a9cf41bedf3841a5e610416b83fa41579f7d4129e34b4127055140bb7374
  | 8, 4 => 0x6def1a866ddf9bf86ddf391b6db13d6a6d7021b16ccba2d86c7230226c3fb0cc6c2af9786c21c35c6be756ea6ba28d866b6945db6aad1ab56a9ca6ba6a08f33d69a020e96990f2506905f1de68cac95767c3833566a00faf66963696668492776633c4bb65a3f96a65386bc564551b286388f31c62e4a824629d57ab6256236e623d59bb61ea5a3f61c4ca0961aab76f619d587e61437d3a610435b360de9ed75ffebdc45fe8db155f9c88fb5ed814615ec4e5225e9179445e76f40d5e6fdd7c5e46c38d5e10b92b5df314645dd1ec855d85382e5d2251fb5d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c5f392f5c09abb45bc117205b104e755a85d80d
  | 8, 5 => 0x81544ac580f8674380bf2f2980761e00805cdfa18059a2527fdacc907f4e6f717eb1fcf27e439ce07e29b6107dbe67387cacc4a47c5139427c35fc257bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b4f81ea7b34b1e67b0410d47a915ed17a7d51517a72d5957a5260d57a4a86af79eed83c79eac4a478bbf1df789c2ad678684b4e781bbe887761408c771805597703944876f5200b769239d87656ba3b75ae762f75a33844757993917546e97a74b531aa744b2fc67433b9e773f5bfea73f2d57473ed845973d65445739aba4d72f0848b716e180b712eded371246430709f29e0709007b36fefbffa6efb5b9c6ecbe70b6e9f6f31
  | 8, 6 => 0x9953801d98a02c339856c76d977531cc976cea5a973ed5bb971b78fa96bfd52d95a5e402943c37c09403e07a93ef512a93ed392e93b4f316936e5d7d92e0a5cc92b76c1d924c0e4492271bc392251e76916cbbed913ca0a890f3b9b090a7af9c904481bd9016997d8fd5b8278f7e85b78ed83cbc8ebfc4d98dbb17a38d8d8c8c8d7050208cf9d90f8cf5db518ca08ee28bfe1f158bf9ac1f8b44b64e8b313f378af104c38abc432d8a59084f8a4cadd08a31c075891d8b7389162207887fc3178836d176878f7c00878bfb77873abcfc873a7812869920c38679d8ee863e8dca85ac8cf984a4eb0984554d6183f51b858379858d8335bccb82912c5381825f16
  | 8, 7 => 0xb777c4cfb7687b7fb6e81122b54ee1f2b3a73663b398956eb36f1e86b3294770b2eae545b2b08fa7b270e6dfb1c7f7b8b1b9b89cb1935d20b1835a13b0e519a9b074c118afe6373aafb0ccd5ac857047ac0707d9abb93d63aba938e9aba72f48ab5143c1aaf8f363aaab0016aa8f5ebaaa83b7faaa179779a9167427a8adeb37a87d0737a7b45779a7451c10a7325707a69ea38aa6132c8fa5979a20a3bc95ada390573ea2dc573ea2856c09a22ad984a1f93924a1227608a0cdf1f5a0580e3aa01ea3699fdffdca9fb759849f7083209d99e6009d88b8ae9d74f3089d5b548d9d4346a79c702a6a9c2db8489b2729919a1ae87b99f3538199e605dd99563c29
  | 8, 8 => 0xd3803890d3261dd9d303e22ad2e7ae7fd2cc32a8d220727dd2093797d170931fd134612bcf7e006acf1e1ca8cee4c0d7cdfdc547cdd866edcd94c6eecd75390ecd3d5fe9cd087d4bcbf8a2e1cb9ed109cb0bf4d2caada87dcaa8a944ca6f605dca247a61c93813c2c8056c20c7b2b977c74fc98cc749d4ecc665ab70c5abd254c57e8c6bc56e85b2c4fea445c4c3a943c397ce49c35c2706c31a71ffc2f82f95c267a10bc25b793ec24a4dcbc23db30dc2054b3fc1c7c6d9c0b1d38bc01f313fbe91cc00be9151c1be3cff8dbdadf2e6bd0b56b6bcfc50b1bceb6dddbca76cc7bc61b383ba7e2584ba5dd02cb917cd8fb8a6039ab87c35b6b7f3667ab7bcff6c
  | 8, 9 => 0xeb6e52dfeb693e5beada512aea5ac554e9b0e5b2e955a311e857eb01e7b46f4be7a23e5ee7919837e7484ecae6c9add1e6b6c017e682d354e646e807e60659a2e5e6e061e548998ee5439b84e4ee52bee43e99c8e3e7eb29e3db6be9e2699555e1693461dffc3c88dff6d8e6dfdf8bdfdf7e4a35df632782df333469df3041e7deea97d0ded08536dec9a6b6de2301cdddcd7784dd4e61d9dd2676c2db9cc1d4db22e5a3db1011a3da67937ed9d7a6ccd980a4dad92f797bd909a4cbd8bf007fd76b586dd7575791d74a8cf3d744e4e4d7244ef1d64c5e49d5a17579d57b2f68d56e1b5dd54d50f2d513ef94d4e71ac7d4950c5cd46d5c29d4289873d4029aa7
  | 8, 10 => 0xff59cf87ff4ee851fea82cddfe1aa226fe02d276fdae81a5fd6c77f0fcfd74c7fbd7cab9fbb7c077faea3f8cfad91c3efa8ae9a3fa3b72c5fa0434e2f9cf5244f98822def889789af8213c27f7e6f7f4f7705476f5d284e5f54c801ef50052a3f4ea3e47f4a87c20f3481209f2d80fa1f2b86089f29d48ebf2355aabf1585dc2f1551f9cf0ca0198f0c94cbff09436ceefbf048eef463ff4ee43f5cfed4cb68ced407379ec49cb77ec02065ceb9a0147
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eaa83b7faaa179779a11191f490a7af9c904481bd85e9baae7be7163e6aa6156163e0daa35c4f4d0e4d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000cccc0000cccc0000cccc0000aaaaaaaa888888888888888888888888ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xccccccccccccccccccccccccccccccccaaaaaaaa88888888aaaaaaaa88888888cccc0000cccc0000cccc0000cccc0000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa33333333cccccccc33333333ccccccccfc00fc00fc00fc00fc00fc00fc00fc00ffff0000ffff0000cccc0000cccc0000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xffff0000ffff00000000ffff0000ffff3333cccc3333cccc3333cccc3333ccccffffffff00000000cccccccc00000000ff00ff00ff00ff00cc00cc00cc00cc00cccccccccccccccc0000000000000000ffff0000fcfc0000cccc0000cccc0000fffffafafffffafa0000000000000000ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 3 => 0xffffffffff00ff0000000000000000000000ffffffff00000000ffffffff000055555555555555555555555555555555bbbbaaaabbbbaaaabbbbaaaabbbbaaaaf0f0f0f0f0f0f0f0f0f00000f0f00000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffff0000ffff0000000000000000000000000000ffffffffffffffff00000000
  | 0, 4 => 0xffff00000000ffffffff00000000ffffffffffff00000000ffff000000000000ff00ff00ff00ff00ff000000ff000000fffffafa00000000fffffafa0000000000ff00ff00ff00ff00ff00ff00ff00ffcccc3333cccc3333cccc3333cccc3333ff00ff0000000000ff00ff0000000000cccccccccc00cc00cccccccccc00cc00
  | 0, 5 => 0xffff000000000000ffff000000000000ffffffffcccc0000cccc0000cccc0000ffff0000cccc0000ffff0000cccc0000ffffffffffffffffffffffff00000000ffffffff0000000000000000000000000000ffff3333ffff3333ffff3333ffff0000000000000000ffffffffffffffffcdcd0000cdcd0000cdcd0000cdcd0000
  | 0, 6 => 0xfffffffff0f0f0f00000000000000000ffffffffff00ff00ff00ff00ff00ff003333ffff3333ffff3333ffff3333ffffcccccccc33333333cccccccc333333333333333333333333ccccccccccccccccff00ff00ff00ff0000ff00ff00ff00fffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333
  | 0, 7 => 0x33333333333333333333333333333333fffff0f0fffff0f0fffff0f0fffff0f000000000ffffffff00000000ffffffff0000ffff0000ffffffff0000ffff0000ff0000ffff0000ffff0000ffff0000ffffff0000ff000000ffff0000ff000000ffffffff0000000000000000ffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 8 => 0xffff0000ffff0000ffff0000ffffcc00cc00cc00cc00cc00cc00cc00cc00aaaaaaaaaaaaaaaa8888888888888888f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0cccc8888cccc8888cccc8888cccc8888cccccccccccc8888cccccccccccc8888cccccccccccccccccccccc00cccccc00ff00f000ff00f000ff00f000ff00f000
  | 0, 9 => 0xffffcc00ffffcc00ffffcc00ffffcc00ffffffffccccccccccccccccccccccccffffffff00000000ffffffff0000ffffaaaaaaaaaa00aa00aaaaaaaaaa00aa00ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8cccccc00cccccc00cccccc00cccccc00ffffffffff00ff00ffaaffaaff00ff00ccccffffccccffffccccffffccccffff
  | 0, 10 => 0xffffffffffff0000ffffffffffff00008888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaa0000aaaaaaaaaaaa000033333333333300003333333333330000ffffffffffffffffffff0000ffff0000ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ccccffccccccffccccccffccccccffcc
  | 0, 11 => 0x33330000333300003333000033330000cc00cc00ff00ff00cc00cc00ff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffffffffffccccccccccccccccffffeeeeffffeeeeffffeeeeffffeeeecc888888cc888888cc888888cc888888ffff0000ffff0000ffffffffffffffff0000ffff0000cccc0000ffff0000cccc
  | 0, 12 => 0xffff0000f0f00000ffff0000f0f00000fffffffffffff0f00000000000000000cccc0000cc000000cccc0000cc000000ffffffff00000000ffffffff55555555ff00ff0fff00ff0fff00ff0fff00ff0fcccccccccccccccccccc8888cccc88880000cccc0000cccc0000cccc0000ccccf0f0f0f0f0f0f0f0f000f000f000f000
  | 0, 13 => 0xffffffff00000000ffffff00000000000000ffff00ffffff0000ffff00ffffffffff0000fafa0000ffff0000fafa00000000000000000000fffffffff0f0f0f00000ffff0000ffffffffffffffffffff33333333333333333333ffff3333ffffffff0000ffff00ffffff0000ffff00ff00000000ffffffffffffffffffffffff
  | 0, 14 => 0xffff0000ff000000ffff0000ff00cccccccccccc0000cccccccccccc000000000000ffffffff00000000cccccccccccccccccccccccccccc0000cccc0000ffffffff00000000cccc000000000000ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000ffccffccffccffccffccffccffccffcc
  | 0, 15 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0f000f000ff00ff00f000f000ff00ff00fffff0f0fffff0f00000000000000000f0f0f0f0f000f000f0f0f0f0f000f0000f0f0f0f0f0f0f0f0f0f00000f0f000033333030333330303333303033333030ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffccccffffccccffffccccffffcccc
  | 1, 0 => 0xffffffffffffffffcccc0000cccc0000cccc0000cccc00000000000000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0000000000000000000ff00ff00ff00ffffff0000ffffffffffff0000fffffffffffffffffafafafa0000000000000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccccccc0ccccccc0ccccccc0ccccccc0
  | 1, 1 => 0xccccccccccccccccccccffffccccffffffffffffffffffffcccccccc000000000000ffff0000ffff0000000000000000aaaaaaaaaaaaaaaa88880000888800005555555555005500555555555500550000000000ffffffff0000ffffffffffffc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffffff333333333333333333333333
  | 1, 2 => 0xffffffff00000000ffff00003333333333ff33ff3333333333ff33ffccccccccccccccccc8c8c8c8c8c8c8c8ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffffffffcc00cc00ffffffffcc00cc0000ff00f000ff00f000ff00f000ff00f000000000ffffffff55555555ffffffff
  | 1, 3 => 0xcccccfcfcccccfcfcccccfcfcccccfcffa00fa00fa00fa00fa00fa00fa00fa00fc00f000fc00f000fc00f000fc00f00000000000ffff000000000000ffff0000ffffffff00000000aaaaaaaa00000000ccccccccccccc0c0ccccccccccccc0c0ff000000ff00ff00ff000000ff00ff00ffff0000ffaa0000ffff0000ffaa0000
  | 1, 4 => 0xffff0000ffff0000fcfc0000fcfc0000ccffccffccffccffccccccccccccccccffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccffffffffffffaaffaa0000000000000000ffff0000fff00000ffff0000fff00000ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 1, 5 => 0xccccffffccccccccccccffffcccccccc3333333333333333ffffffffffffffff0000000000ff00ffffffffffffffffffcccccccccccccccccc88cc88cc88cc880000000000ff00ff00ff00ff00ff00ff00003333000033330000333300003333ccccffffccccffffccccccccccccccccffccffccff00ff00ffccffccff00ff00
  | 1, 6 => 0xfafafafafafafafafafafafafafafafacc00cc00cc00cc00ccccccccccccccccaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc00003333330033333300333333003333330000fc00fc00fc00fc00fc00fc00fc00fccc880000cc880000cc880000cc8800000000ffff0000ffff3333ffff3333ffff
  | 1, 7 => 0xffffffff00000000ffccffcc00000000f0f0f0f0f000f000f000f000f000f000cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd333333333333ffff333333333333ffff00000000000000003333333333333333ff33ff33ff33ff33ff33ff33ff33ff333300330033003300330033003300330000000000ffffffff00000000aaaaaaaa
  | 1, 8 => 0xff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00cccc0000cccccccccccc0000ccccccccffffaaaaffffaaaaffffaaaaffffaaaaffff0000eeee0000ffff0000eeee0000cccccccccccccc00cccccccccccccc0055555555555555554444444444444444ffff3333ffff3333ffff3333ffff3333
  | 1, 9 => 0xaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffcc88cc88cc88cc88cc88cc88cc88cc88cccc0000cccc0000cccccccccccccccc000000000000000000000000ffffffffcccccc00cccc0000cccccc00cccc0000ffff0000ffff0000ffff0000ff000000ff33ff33ff00ff00ff33ff33ff00ff00
  | 1, 10 => 0x55555555555500005555555555550000ffffccccccccccccffffcccccccccccc8888888888888888ccccccccccccccccffffccccffffcccccccccccccccccccc0000ffff3333ffff0000ffff3333ffff0f0f0f0f0f0f0f0f0f000f000f000f0000fa00fa00fa00fa00fa00fa00fa00faffffffffffffffffffff000000000000
  | 1, 11 => 0xffffffff33333333ffffffff3333333333333333000000003333333300000000f0f0f0f0f0fff0fff0f0f0f0f0fff0ff33332222333322223333222233332222ffffffffffffffff0000000000ff00ffffaaffaa00000000ffaaffaa0000000033333333333333333333000033330000ffffffff00000000ffffaaaa00000000
  | 1, 12 => 0xcccccc00cc00cc00cccccc00cc00cc000000000000000000ffff0000ffff000000000f0f00000f0f00000f0f00000f0fcccccccccccc0000cccc0000cccc0000ffccffccff00ff00ff00ff00ff00ff00cccccccccccccccccccccccccc00cc00ff00ff00ff00ff00ff33ff33ff33ff33ffff0000ffff3333ffff0000ffff3333
  | 1, 13 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffffffffffffffaaaaaaaaaaaaaaaafafafafafafafafa0000000000000000ffffffffffff0000ffff0000ffff0000ffffccccffffcccc000000000000000033223322332233223322332233223322f0fff0f0f0fff0f0f0fff0f0f0fff0f0ccccc8c8ccccc8c8ccccc8c8ccccc8c8
  | 1, 14 => 0xffffaaaaffffaaaa0000000000000000ffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00ffff0000ffff0000f0f00000f0f00000fffffffffcfcfcfcccccccccccccccccffff0000ffff0000ff000000ff00000037373737373737373737373737373737f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3
  | 1, 15 => 0xffff0000ffff0000eeee0000eeee0000ffff0000fcfc0000ffff0000fcfc0000ffff0000ffff0000ffff3333ffff3333ffffccccffffccccffff0000ffff0000ffffffffcccc0000ffffffffcccc0000cccccc00cccccc00cccc0000cccc0000ffffffff00000000ff00ff0000000000ff00ffffff00ff00ff00ffffff00ff00
  | 2, 0 => 0xfffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000f0f0f0f0f0f0f0f0c0c00000c0c00000cccc000000000000cccc00000000000033337777333377773333777733337777fffffffff0f0f0f0fffffffff0f0f0f0fafafafa00000000fafafafa00000000ffffffffffffffff000000000f0f0f0f
  | 2, 1 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f00000000032323232323232323232323232323232cccccc88cccccc88cccccc88cccccc883377337733773377337733773377337700330033003300330033003300330033aaaaffffaaaaffffaaaaffffaaaaffff33333333330033003333333333003300
  | 2, 2 => 0xff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ccccccccc8c8c8c8ccccccccc8c8c8c800000000ccccccccccccccccccccccccccccccccccc0ccc0ccccccccccc0ccc0ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cc000000ffff0000cc000000
  | 2, 3 => 0xff00ff00ff00ff00ff00ffffff00ffffcccccccccc88cc88cccccccccc88cc88f0f0fffff0f0fffff0f0fffff0f0fffffffffcfcfffffcfcfffffcfcfffffcfcffffaaaa00000000ffffaaaa00000000ffffffff00000000eeeeeeee00000000ccccddddccccddddccccddddccccddddcccccccccc000000cccccccccc000000
  | 2, 4 => 0xffffffffffff0000ffffffffffffccccccccccccccccccccc0c0ccccc0c0ffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000ffffffff00000000ffffcccc00000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 2, 5 => 0xffffcccc00000000ffffcccc00000000ccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000fcfcfcfcfcfcfcfc0000000000000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffff
  | 2, 6 => 0xff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffccff00ffccff00ffccff00ffccff00ffff0000ffcc0000ffff0000ffcc0000fffffffffcfcfcfc0000000000000000ffffffff00000000ffffffffff00ff00ffff0000ffff0000ffcc0000ffcc0000ffffffffffccffcc0000000000000000
  | 2, 7 => 0xffff0000aaaa0000ffff0000aaaa0000cc000000cc000000cc000000cc000000f000f0f0f000f0f0f000f0f0f000f0f0ccddccddccddccddccddccddccddccddffffffffffffff000000000000000000fffffafafffffafafffffafafffffafa55555555444444445555555544444444ffffffffcccccccc0000000000000000
  | 2, 8 => 0xaaaaaaaa88880000aaaaaaaa88880000f0f0f0f0f0f0f0f0f0f0fffff0f0ffffff00ff00ff00ff00cc000000cc0000000000555500005555000055550000555533333f3f33333f3f33333f3f33333f3f00ff00ff00ff00ff00cc00cc00cc00ccfffff0f000000000fffff0f000000000ffffffffff000000ffffffffff000000
  | 2, 9 => 0xcccccccccccccccccccccccccccc000000000000333333333333333333333333333333ff333333ff333333ff333333ff00000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00ff00000000333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc
  | 2, 10 => 0xffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00000000000f0f0f0fffffffffffffffffc8c80000c8c80000c8c80000c8c800000000ffff0000ffff0000cccc0000ccccffffffff00000000ffffffff33333333ffff0000ffff0000fafa0000fafa00000000000000000000ffffffffff00ff00
  | 2, 11 => 0xff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00ffffffffffffffff33333333333333333333333333333333000000000000000033333333ffffffff33333333ffffffffffffccccffff0000ffffccccffff0000ffff0000000000000000000000000000ff03ff03ff03ff03ff03ff03ff03ff03
  | 2, 12 => 0xffff0000ffff0000aaaa0000aaaa0000ffffffffffffffff0000ffff0000ffffffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff55555555555555555555000055550000aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffff00ff00ff00ffffff00ff00ff00
  | 2, 13 => 0xffffffffaaaaaaaaffffffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee0000000000ff00ff0000000000ff00ff00000000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaff05ff05ff05ff05ff05ff05ff05ff05
  | 2, 14 => 0xf0f0f0f000000000f0f0f0f00000000000000005555555555555555ffaaffaaffaaffaaffaaffaaffaaffaaffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffc
  | 2, 15 => 0xfcfc0000fcfc0000fcfc0000fcfc0000f0f0f0f0f0f0f0f0ffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffffaaffaaffaaffaa000000000000000000000000555555550000000055555555ffffffffffff00000000000000000000ccccccccc0c0c0c0ccccccccc0c0c0c0ffccffccffccffcc0000000000000000
  | 3, 0 => 0xffaa0000ffaa0000ffaa0000ffaa0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff00000000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000
  | 3, 1 => 0xfff0fff0fff0fff0fff0fff0fff0fff000ff00ff00ff00ff0000000000000000fffffffffffffffff0f0f0f0f0f0f0f0ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffee00000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0aaaaaaaaaaaaaaaaffffffffffffffff
  | 3, 2 => 0x5050505050505050505050505050505fefefefefefefefefefefefefefefefeeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0eeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0
  | 3, 3 => 0xffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaa03030303030303030303030303030303ffffffffffffffffff000000ff000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 3, 4 => 0xffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaaeeeeeeeeeeeeeeee0000000000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaa00ff000000ff000000ff000000ff0000ffffffff00000000f0f0f0f000000000
  | 3, 5 => 0xffffffffffffffffffffffffaaaaaaaa00cc00cc00cc00cc00cc00cc00cc00ccffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00fffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc0000000000550055005500550055005500550055fafa0000fafa0000fafa0000fafa0000
  | 3, 6 => 0xfffffff0fffffff0fffffff0fffffff0ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000fcfcfcfc00000000fcfcfcfc00000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 3, 7 => 0xcccccccccccccccccccccccc00000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f011111111111111111111111111111111f0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffcc00cc00cc00cc00f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3
  | 3, 8 => 0xffccffccccccccccffccffcccccccccccccccccc000000000000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaacccccccccccccccc8888888888888888ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0
  | 3, 9 => 0xffffffffffffffffffffffffcccccccccccccccccccccccccc00cc00cc00cc00ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffcc0000ffcc0000ffcc0000ffcc0000fffafffafffafffafffafffafffafffacccccccc88888888cccccccc88888888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2820060d0e00180a080d83c341960c01010030780580a080183c021760282006010b00180a080181c020060200c2a140084d80a08018480200602820060d00845808100183c020060282006090700180a0801834180060202006010580180a0a01824020060282006070300180a040180802006
  | 6, 0, 1 => 0x28101003008c185e08018b80200616820061500801858080181c022b602820060115001852050400c0e0160282006280080184e080183c0200613094060f008658480801834020060280c0e0111801810030a81c02006028200622008018082101880021f60400c1e010f00180a080181c3a006
  | 6, 0, 2 => 0x1003038047a006028f010030780580a3b0183c020061d084060f0087d808080183c02396028200e011c00180a080184802376028d806070080180a08018706a0060202006340080180a040400c6601602810060f008c980a081883402006
  | 7, 0, 0 => 0x281010032580400e050202094011c001c0a042480c1e0100382006480091c7a0070200c1e150088c00e051d0201e011c001c0a040400c8c450038a40a040403c880171601010030680456e050202086011c001c0a040400c8401003814080801904020070281080030680400e05020d8060f00801c080801854023f0038a40a3e0400c1a017
  | 7, 0, 1 => 0x2b8bc10030795400e050400c1e5623801c08080183caa3d00381410011f8e08e0070281010030095000e0529820060f0d065c0a080190c0247003814a403078048e517028f880030680400e050400ca00123801c0a4f0400c1a010038140803008fc460070281010032700400e4d02020060f00801c08080183c983d003810100d008e07a007
  | 7, 0, 2 => 0x2e8101003078046ee050400c1e0922801c0a040400c0e01003814080a01970020070283c02381191c00e052d820060d00801c0a040400cb4010038145e08018340200702810060d0a00400e05020d8060f00945c0a530400c1a010cb8141403078048e0072c81410030680400e080183402471e801c0a080183c02580038141003250048e007
  | 7, 0, 3 => 0x2e81042031000400e050218c060f00801c0a040400cb84509b8104c0801834020070281010033100400e040403c3a381e801c0a080192002610038140808078387000702820c00f0091c00e0502020061d2f801c08260400c1e1a003814101b078048e0071601010030787456e040183cbc011e801c0a042000c1e1d0038141003078048e007
  | 7, 0, 4 => 0x148140808018047ee6b02820060d00801c0a530400c1e1d0cb814080801804d4007029a410030780400e6816010100307805c0a2d0403c0238003820060f0e91c7a00702820060f0711c00e0533820060d00801c52040400c1e1500b81408080183c3800702020060f228f400e0502020060f00999c0a3a0400cca0100399008080183c02007
  | 7, 0, 5 => 0x2020060f009d400e29028201e011c11dc0a040400ce8010038101003069cc02007390101071008e000e053800c8c0123801c0a040400c40010fb8140808019940200702810060d0e88c00e2902810060f0088dcde040400c1e010038140808019701c00702820060f009b800e0536820060f00801cd80502020060f00b8140803078503a007
  | 7, 0, 6 => 0x2020023f1c0f400e050400c1a0100065ce408019c402470038140808019e43a00702020060f2600056e053c020060d00801c0a080183c12010038104c080183c3a007020200643008f400e050400c1e013b801c08520183c023d28b8b00808018047e2b7028b410032e00400e0502020367400801c0a04041d802380038140840018047e007
  | 7, 0, 7 => 0x400c023f238f400e05020d8060d00801c0a040400cb80109b810060f0a850020070001410030380400c040780470231e801c0a04041f01a01003814080807804f60070281006012f88c00e040500c1e011e801c0a3e0400ce80100381410033b0048e007028101003009e800e040400c94011e801c58040183c022315b8e81003078047a007
  | 7, 0, 8 => 0x28106c03078043ee5717820060f00801c0a0801920ac470038140803078050851702020060f008f400e0541820060d00801c0a040400c1e01413814108101824020070281010034000400e053f820060d00801c0a040400c401d003810067e078047a007028100614008fc00e052982006011f865c0a080183402003eb81408083e03c021f7
  | 7, 0, 9 => 0x148140808018343ae0502020060f45801c0a040403c3438003810100307805140070281006890088c00e0502020060144001c08083003c023d003814a6030780446197028101003068046ee050202090011c001c060f0088c8e3d003810101b078047a0070281010030e8d400e051d020060f26001c0a040400d0e0143381410850183402007
  | 7, 0, 10 => 0x4a24c060f008f400e9202020067100801c0a040183c029100381408083e03c3a00702810100f008e03ee050400c1e1a23801c08080183c0290003814080801a3c0200702820060d0097c00e040400c1e0e1e801c08260400c023f003810100307a38022b72e884060f0091c00e050400c900123801c0a0801834020046b81408080183518007
  | 7, 0, 11 => 0x14810100f008e07ae044c80c1e011e801c0a080183c02470fb810e003230047a00716820060f008f400e290281010030097dc0a980400c1e010038101003078052e00702810100300a5800e050200cf20111801c0a0801834024700381408360183c3a0071481408400183c02e0502020069500801c48040400c1e010038104c030780446007
  | 7, 0, 12 => 0x28201e440091c00e290400c1e01238f5c0aa10400c1e01003814100307a1c0219702820060d5000400e0502020069f00801c0a044f00c1a0100381410030781c020070281006200088c00e0502274060d00801d06080183c029c00381408030e8fc460070281010032707400e040400c1a014d801c0a040400d340100381408080183c3a377
  | 7, 0, 13 => 0x281010033a06800e050400c1a0155001c0a0801aa4024700381408a80191802007028214e030780400e050200d4c0111801c74080183c020015b8a40a040400d12017028bc10030687400ea50400c1e0152001c0a040400d460100395c5e08019d8020071481408030785002e040400cec011e801c0a04018046a2300381408080183c02a27
  | 7, 0, 14 => 0x148140808019e402e040400c9c1500801c0a08018241a010038140808018056600702810060f00ac800e2902098100307805c0a040400d620100381410030780560007028106c03008fc00e050202006af00801d5c0502020065c00bab40a040400c1e0170281010035600400e0502020f8011f801c52050200c1a0111b81408030780556007
  | 7, 0, 15 => 0x2811740300ae400e050200c9c0111801c0a041280c1a010038101003078687a007148140808018747ee040403c2a011c001c0a040183c02231bb81010030780570007020216e0307a6c00e050202006b600801c080801920023d00381408250183c3400702810100307ad400e055a020060f00801c0a040400c023f1bb8140808019d8aa007
  | 7, 1, 0 => 0x28bc060d0088c00e05020d97c0f00801c10030785402470038a40a040400c023570281010b7078046ee2902810060f0e88dc0a0807824880100395c5e0801834020070281010035e80400e050202006015e001c080801834023d003814080801928020070281080033c80400e051d020060f00801c520502020062000b81408080180576137
  | 7, 1, 1 => 0x202006014d8fc00e0502020060d26001c0a040400c1ec100394c4c080183c0219702820060d0e80032e050183c022323801c0a780400c1a1d0038141003078243a0071f020060d008f400e0502020b8440084dc0ac00400c025f0038117e080183c020070282006011f91c00e050202006740e801cba041080c1e4c0038101003078047a1f7
  | 7, 1, 2 => 0x1481408360183c02e0502094060f0e801c0a040400c383f003810060f00a6c4600702b1c060f00b1800e0502020060d2a801c0a044f00c023f003815289301928020070202006c5008f400e0502020060f2607dc0ac40183402230038a40a04041f01e0170202006152300400e0561820060f00801c0a040400d8401003810100f220047a007
  | 7, 1, 3 => 0x1481408080193802e05020201e0169001c0a040183c02d10039c80a0801824020070234010030780456e0502020060f67801c0a040400d9c0100395c5e080183c3a0070281010b701b3400e0502020620f00801c0a040400d9801003810100307805962b70281010036500400e0564820060f00801c0a046400c1e010038140808019703a137
  | 7, 1, 4 => 0x148145e080183402ed802020060f00801c0a08019203a47003820060f0a824020072c8a40a080183402e0502020060f6b801c0a0801a1c1a010cb8145a080183c02007160106c030780456e056b020060d00801c0a040400daa0100381410036a034020070281010034380426e051782006011a801c0a080183c02d30038a40a04018047e237
  | 7, 1, 5 => 0x29e0060d0088c00e050183c120111801c0a040400c1a450039c80808019c40200702b101003008d400e5d0281006cd00801dbe040400c02de00381408086e83c020071601010032700456e050202006016e001c0a040400c1e016db81408033a00446007028200609008fc00e5d02368060f00801c0a040400c02d900381408080687470007
  | 7, 1, 6 => 0x281010012f8e000e0502148060f0087dc0a040400dc80100381408e30183c020070281010037100400e2902b10100306805c58040403c023815b81408e10183c02007028b410030783800e050209406011f801c0ae00400c1e01003814060d0088c001970281010033b00400e050400c1a1d23801c0808019702a0109b8a40a080183c02477
  | 7, 1, 7 => 0x3901010033883800e0502021d20f00801c0a040403c88450038a40a044f00c1e0170281010037400400e5d1d084060f00801c0a400183c0247003814080801920ac0070281010037380400e5902b98100307805c0a080183402e500381408032e004461372b8bc1003008fc00e050200d9a0111801c0808018047e3d0038a408080183c029b7
  | 7, 1, 8 => 0x2810100300bc400e0502020064c1f801c0a04043c01e01003814740801834020070281010ef0780400e05298201e011c065c100f008e08e3d0038140852018340251702810100307bb9daeec17820060f00801c0a0801804be4700381410030680400eb702810100300ba800e571780c1e0111801c58080183c024715b810060f0088c7a007
  | 7, 1, 9 => 0x282006011a80032e050200c1e4c11801c0af60400c1e010038a40a040400ce80170281010032a8fc00e05020201e017a801c0a04068047023003814f008018046a007028e81003078043ee0501920022323801c0a0801bd01a01003814080801bcc0237702821e4030680400e0502028060d00801ce42d0400ce20100381408080192002007
  | 7, 1, 10 => 0x2810060f2a88c00e2902820060f04805c0afd0400c1e010038140808018340200702bf010030680400efb17820060f00801df6040400ce201003814080801be8020070282006890091c00e0502020360f0d001cba047c80c1e01003815f003078048e00702820060d00801eee0502020061c2f801c0a0307850024700381408083e08002007
  | 7, 1, 11 => 0x13020060f0091c00e0502278068900801c0a042900c1e1d28b8a40a041280c1e01714814080801b3402f0202022020f00801c0a04041801a0100381408080183c03007028101003078043ee050400dfe0f00801c08260403c0238003814060d0088c8e00702810101b0680400e2902820060d00865c0afe0400c1e010038a40a780400c1a017
  | 7, 1, 12 => 0x28101020008e000e0502028060f0e801c0808018343a3d003814080801806100070281010030683800e292b8bc100307805c0a040400c941d0038a408080183c023d7028101003078060ef0602020060f008adc0a08019e4024700381474080183c3a00702810101d1f8e000e05020201b0500801df6040400e080100381408080180606007
  | 7, 1, 13 => 0x281010038600400e050400c400123801c0a2d0400c1a01003814080801806160070294c10033a00432e050400c02352f801c0a08018747e47003814080801aa40200702810064600c2800e050202002351c001c0a080183612010038140808019147e00702a5126030680400e050203c3a3811801c0a040400d8a010038101003078548a007
  | 7, 1, 14 => 0x281010600787400e0588020060f00801c0a041b00c9c0100381010030097c7a0070280c1e090a00400e050400c023523801c520502020060f263814060f0e88c8e00702810101b0787400e2902810100d008e1c52050400c900123b8140808078061e00702100060f008f400f0e02020060f00801c0a040183c8a230038140808018061a007
  | 7, 1, 15 => 0x2a4c060f00c5c00e040400c1e018b455ca6080183c023d0cb8147408018047e0070281010038a00400e0502020071300801c08260400ce8010038140852018047e517028106c0f008e000e050200cb8140084dc0a531280c1e010cb814080801c4802007148141003068048ee2902810100307955c0a080183402a400381622080183402007
  | 7, 2, 0 => 0x2810e0032307400e0516820060f0e801c080306804463d00381408032500446007028e8060f0088c00e05020047e3811801c0a360183c0247003814080827004700070281010038c80400e040400d12011e801c0a040190c022300381528930183c3a0070281010038c00400e050202806011f801c0a083e03c0247003810060f0a0047a007
  | 7, 2, 1 => 0x1481408080183c8ae0502020071e00801c0a088e80c1a0100381406011f88c8e00702810101b008fc00e05178201a011c001c0a080193802470039740a043003c0200702c7010030680400e050400c1e01238ddc08261280c1e010038140808018047e00702c6c10030680400e2902810100f0e8e1c080801c681e0100381010030785402007
  | 7, 2, 2 => 0x28112603078043ee050400ce80100065e46040400c1e0100381644080183402007028119003008fc00e5d02084060f0087de420502480060f00b814080801834340070281010033b07400e050247c060f00801c52050400c1e1d23b81092030780536007020200679008f400e5d02084060d00801ce4040400ce21d0038140808300047e007
  | 7, 2, 3 => 0x2820060d00c9c00e040400c02351e801c080307874463d003814080307838460070281010039300400e290281010035b005c0a040400c1a010fb8152893018047e007020224a030780400e0492020060f00801c080801880023d003810100f00a6c7000702b10100d008e000e040400c3a3f1e801c0a040400c1c3f003bec5e080183402007
  | 7, 2, 4 => 0x14814080a0183c02e05020201a4400801c52040400c1a011eb8a40a040400c9401702020072e00cb400e29028e8100307805c520502020023f1c381408080183e580070202256030780400e0502020060f06001c10030780536470038a40a040400c86017028b41003008fc00e0502020065c00ca9c0a040400c1f2900381010030780650007
  | 7, 2, 5 => 0x2cc410030780400e041b00c1e011e801ce404019c4022300381408080183c033071481408080183c02e0502020e8011c001c08083e03c023d0038a40a08018047e47702cbc10030680400e050200c1e1422801c52050203c023811b8153c03078048e0070281010031013000e5d02084060f0e801c0a2d0183c02230038140808019203a007
  | 7, 2, 6 => 0x281010032e00670e050200c1e019b801c0a040400e6c0100381410033a0048e007028126a032300400e059a020060f00801c0a040400c1e0199b814100d008e0001971481408083003c02e0502020060f0e87dc0a78040340238003814100f04804700070281006760088c00e2999010100307805c52050183c022323b8a40a040406c1e017
  | 7, 2, 7 => 0xa00bc10030780400e059f820060d00801c080801938e20100381408086680470007028126a039f00400e0502020f80f26001c0a089e83c02470038147c08018343a0070281010039e00400e0502020060f00cedc0803008fc463d0038101003270047a00735814a6080183c02e040400c1e011e8ddc0b3a0400c1a0100381408080183e72007
  | 7, 2, 8 => 0x2e8104203008fc00e2902a51260307805c5e0801834023d00395c5e08078047000702820060d00d1000e05020200601a1801c0a047483c02230038140808079103a007148101003078747ae050202006012f801c0a040183c03420038a40a040400c1e0e702d0410030680400e2902810100366005c58040400c1e0115b81408082e00470137
  | 7, 2, 9 => 0x400c1e01238f400e050400c124600801c0808018541a01003814080307918021f702810100306d1c00e050200c900111801c5205021c0064600b8a40a2d0400c1e0170281011460780400e0502020061a1f801c0a04018368a0100381408080183c0211714814080801b5402e050400cb8012384dc0a250183c02470038141003668048e007
  | 7, 2, 10 => 0x2084060f00d2c00e050200c1a0111801c527202020067100b8140808018047e1f70282006070080056ec40400c1a011e801c0a040403c9838003810100310004002b70294c101b0780432e050200c1e1a11801c0a082400470470038140808019380c00702811f0030780400e040400ce201a5001e920502020074800b814a6080183c02197
  | 7, 2, 11 => 0x148101003008fc7ae050400c9c0700801c0a0801824020009b814080801bcc0200702820060f2611c00e05020200601a7001c08080785488010038140808018069a00702810060f0088c3ee0504034023823801c089e0183c023d00395c1003078064e0070294c100307804fae05020201e551c001c0a080183c034c0cb8a40a040400cec017
  | 7, 2, 12 => 0x2020060f0a87400e0502020075400801c0a080183c03530038a4080307804463d70282006480680400e0502094067400801ea4040400c1e010038104c080d83c0200702822a2030780400e050400c1e5523801ea00502020060f00b81474080188002007028f8060d0088c00e0502020074f00801c08260400c1e010038140808220047e007
  | 7, 2, 13 => 0x400c1a011e80032e050202006011a801c0b5a0400c1a010039e01003068047a0071497408210183c02e080183c12011e801c0a08018340200acb81409580183c020071481408080192002e0502020062000801c0a040400eae0100381409560183c0200702820065c0480426f5502810100307805c0808019d0023d0038145a08019c402007
  | 7, 2, 14 => 0x1481408080183402e040400d9a011e801ce4040400c2a0100381408080183ec200702d8126030780400e0517820067600801c0a040400c5c01003812be0307806bc0070281010035300400e050403c3a3823801c0a3a041f01e01003814080801806bb5c71481408080183c34e040400c1e7300801c0a040403c8a380039c8080801806b6007
  | 7, 2, 15 => 0x1409680183c020070282006af0091c00e050400c1a01b3801c0a080183c036646ba0c1003068047a007b2d9008080183c02e2f0400c1e01b1801c0a3e0400c02350038141003079148e00717820060d0080056e0502020060fb1001c080801970023d09b8104a03078047a007
  | 8, 0, 0 => 0xa040400c9c01003800000502020060f008ddc000502020060f3c804010002e8101003078047a0080001408080183c0200b540000a04b4820060f008020000502020060f00aa8010003901408080183c3a0080001408080183e08010040000a0429020060d008020000502020072e078040100002820060f848048e008000000a041b00c1e010038000a040400c1e018b002000040400c1e46008f401000028105e080183c3a008
  | 8, 0, 1 => 0x14f0040400c1a010040000a040400c1e090080200005042dc060f0091c010000294c08080183c0200800000520502020060f0eb8000a040400c1e1d1f8020000502020076e078040100002020060f0088c7a00800014080801db41e010040000a040400c1e01b60020000502021f2030780401000028101003078065a0080001408ba0400c023f004001f60502020060d008020000502020060fb580401000000140803008fc46007
  | 8, 0, 2 => 0x1408080183c034c00400008700400c1e011e80200172028101003078040100002810100307d20020080001408080183c02350040000a040400ee2011f8020000502020060f4700401000000145e080183402007001740a040400c1e4c0040000a04b8020060f008020000529810101b07804010000281010030788002008000101003078047a0009c0000a040400c1a0100066000050400c1e0123a9001000b78101003078047a008
  | 8, 0, 3 => 0x15c082f0400c1e010040000a040400c1e01bb00200005020216e0307bb8010001481408080183c1a0180001409750403c02380040000a045ba78060f0080200005020bc1003008fc0100002810a4080183c3a0080281010b70183c020015c80000050400c1e0123801c0005ba0101003078040100002810100300d747e008000140803b883c02230040000a04045cc060f00802000051f14c10030780401000a481408080183c02008
  | 8, 0, 4 => 0x1408080183c020015c0000a088e80c1e01238020000502020060f00dec0100002810100307806cc008001c80a040183c02230040000a040400cb80f2280200005ba820060f0091c0100002810100307804017a80001408080183ef20100400000040400c1e014d801c0005020bc060f0088c010000281010030780401788000000ac40400c1a01003800e4050202006011f8020000502020060f00ddc01000148b00a040400c1e018
  | 8, 0, 5 => 0x52050200c1e0111b8000a040183c023f118020000502020064e078040100002810100307df4020080001588040183c0223004002040502020060d008020000502148060f00800a3000000a40a040400c023f70001408080183c3a000cc0000ac40202006011f802000050202006480091c01000029e008080183c3a0080001408a80400c1e010040000a040400c1e01005f20003e02020060f008f40100000014089e0183c02007
  | 8, 0, 6 => 0x14080307bb802230040005205b20101003078060005d02020060f008005700002810a408018047e0080001408080183c022b28c0000a040400c1a011e8020005702810100f008e001000000140808019d0020070001528040400c94010040000ac00202006011f8020005d02810a4030780401000028101003770047e008000140808018340247004002800502020060f008020000502020060f00b7801000bf01408080183c02008
  | 8, 0, 7 => 0x1528040400c1e010040000a040400f020f008020018002810100307804010002b8141003078048e00800015ac040400c1e010040000ac70400c1e012380200004042dc060f008f40100002810a403078044600800014080801b501e010040000a04045fc060f008020000002820060d0080032e0000014f0080183402007000000a080183c12010038005205020200771078060000517820060f06804010000281010033883402008
  | 8, 0, 8 => 0x140808019701e01004002040502020060f0e802000293901408080183c03000028101003008fc00198005940a040400c1e01004000000502020065c0084dc0000028104a030780400e00029e00808018047e008000000a040400d9a010038005205020bc1003078060000502020060d008010d0000281308080183c020080001706040400c1e01004000b229028101003078060000502020060f00d280100002e0808080183c02008
  | 8, 0, 9 => 0x620520502020060f00c0000a5302020060f0d00200005025d4100366804010001481408e60400c1e0180001408030780446000cc0000a040400c1e1d23802000050202042030680401000028130e080183c0200800014080801e181e010040000a780200c1e0111802000002b8bc10030780400e00c281408080183c020080000008080183c023d003800ba051d020060f008020000562020060f068040100002810100306c1002008
  | 8, 0, 10 => 0x101003078047a9c0040000005020201a011c001c002902810100f008e001000000141003240048e0070001408080183c02e50040000a0404204065c0080200004ba820060f008f401000028101003078071400800014a6040400c1a01004000ba0502020060f008020000502020060f38874010001481408080183c023f8000140808c480c1e010040005205620101003078060000502020060f0e8f401000028210203078048e008
  | 8, 0, 11 => 0x140808018047e5f0040000a040424c060d0080200005020e8100307804010000281010030780400138000000a080183402470038000a04c7820060d008020002902810a4080183c0300002810100307804018e8000a40a080183c02470040000a040400c1e74008020002902810100307bb80300002810118d01834020080001408080183402350040000b8c02020060f00802000050262c100307804010000281010030780400eb8
  | 8, 0, 12 => 0x140808c980c1e010040000a040400c023f238020000502020060f00801ef00002810e0080183c020080001408d00400c1e010040000a0404084060f0e80200005020200792078040100002820060f0680400198006440a040400c1e010040000a040400de80f00802000720281010033880401000810140808018047e0080001408087900c1e010040000a040400c1e0165802000053c020060f0680401000c801408080183c02008
  | 8, 0, 13 => 0x140808019c4023f004000ae040400c1e011e802000050200c1e011191c010009081408080183c02008000a40a040400c1e010cc0000a5302020060f0e802000050202006011f8f40100002810100307806c6008000140808019701e0109c00052053c0101003078060000502020060d008005700002bf008080183c020080001408080183d9a010040000a040400c1f95008020000502023280307804010008101408030780446008
  | 8, 0, 14 => 0x140808078340238004000ba0502084060f00802000050400c900f0091c0100002810119a0183c02008006640a040400c1e010040000a040424c060f0e8020000002820060f0e91c00e00028131e080183c3a008006600a040400c1e010040000a040400c1e01cb802000050200c1e710088c010000281011960183c02008000140808c680c1e1d0040000a040183c02231e802001020281010b707804010000001408080787470007
  | 8, 0, 15 => 0xa042900c1e0128b8000a530202006011f8020002c02820060f0091c0100002820060f068048e0080001528040400c1a010040000a040400c1e1d000ae0000502020076b008fc01000028105a080183c020080001408080183c02000fc000ae0502020060f2a802000050202336030780401000028101021018047e0080001408080183e12010040000a940224c060f008020002c02810100f008e001000020210203078047a008
  | 8, 1, 0 => 0xa40a040400c1e0123c0000a530200c1e01118020000502020060f00e700100000014080a0183c0200700000080801834023d003800000502020064a00801c002902020060f008f40100002810100307805760080001408080183c02a40040000a040183c0223b60020000588810100307804010000001474080183c02007000000a04040047e380038000a040400cb80d00802000298101408080183c030000001408080190c02007
  | 8, 1, 1 => 0x1408084980c023f0040015c0502020060f00802000000282006011f91c00e00028131e08018047e00800014080801e801e01004000520502020060f008f60000502020060d2300401000cf81408080183c02008001a00a040400c1e0100400000050203c023811801c005d0281126030780401000028133c080183c02008006740a040400c1e010040000a040400c1a010014600005020231a03008fc01000028101003c303402008
  | 8, 1, 2 => 0x141003078048ec60040000a040400c023f000ae000058d8101003078040100002810100307807420080001528040400c1e1d0040000a040400c1e018b8020005d028101003078043f0000281011710780470008000101003078047a008ac00000050183c022323801c000502020b80f220040100002810100306cf802008001740a040400c1a01004000520502020060f38806000050202312030680401000028131a030780446008
  | 8, 1, 3 => 0x8080183c3a3d003800e405020201e011c0020010602810100307804010000281010030780401a3800014080307804460015c0000a040400c1e01850020000502020060f00a7001000028200771078048e008000140808019701e1d0040000a04d1020060f008020000502020060d008002700002810111d0183c0200800014082f0403c02380040000b1c02020060f008020016f02810100306804010000281010030680446008
  | 8, 1, 4 => 0x1588040403c02380040000a040400c1e43008020005d0281010030787401000000145a080183c02007000a40a5302020060f00c000e4050400c1e01238020000502020060f4380401000028101003079183a0080001409220400c1e010040000a2f0400c1e0123802000050202006011fb78010000001528930183c020070001408700400c1a010040000a040400c1e1d001460000502022020307804010001481408081080c1e018
  | 8, 1, 5 => 0x1408080183c2a01004000520502020060fa40060000502020060f00c9c01000148140808c680c1e018000b008080183c023d004000e40502020065c00802001a6028101003078040100002020060f068047a0080001408080183c94010040000a040400c1e0100696000001481408080780470e000281348080183c02008000140808078047e380040000a040400c1e01005720000502020060f00d6c010000001408700191802007
  | 8, 1, 6 => 0x15c0a040400c1e010040005205020212603078060000502020060f00ea4010000281011a80183c020080001408c70400c1e01004000002902820060f0091dc0029028131e080183c0300002820060f008fc8e00800014080807bb80238004002922902810100307806000003901010033880400e000281010030787446008000147c040400c1a010040000a940202006011f8020000562020060f0091c01000d381408080183c02008
  | 8, 1, 7 => 0x1740a040183c8c010040000a080183c024730802000050400c1eee0091c01000000101003008fc7a007000165e040400c1e010040000a0438020060f0e8020000502204140307804010000257c1003078047a00800014080801970023f0040000a04046ac060f00802000054a010060f0088c0100002810a40807804700080001010032e03c2a010040000a040400c1e1d0004e000000281010033b00400e000281354080183c02008
  | 8, 1, 8 => 0x2480a040400c1e010040035e0502020060f008020000502020060f00eb80100002810100f008e0001980001408360400c1e010040000bad02020060f008020005d028101003008fc01000029e00808078047000800010100307bb8029b0040000a04d6020060f00802000000200c1e01118f400e00028101003230047e00800014a4080183c0247004000520502020060f008ae000050200cb80f0088c01000028101003008fc00518
  | 8, 1, 9 => 0x140808d880c1e010040000a040400c023f11802000050400c1e01238003300002d0408080183c0200800014093f0400c1e010040000a780400c1e0123802000050202007b007804010000017408210183c02007000101003b883c023d0040000a3e02020060f0e8020005d02810060f0088c010000001408080192002007005f8520502020060f00c0000b3a02020060f0080200005020216e0306804010001481408089000c1e018
  | 8, 1, 10 => 0x14080307804460009c000e4040400c1e011e8020000502020060f00801db00002810060f0088c018e8005bc0a040183c02230040000bb202020060f008020005302098100307804010000001408080183402007000a40a040400c1e010040000a040400c1e01a58020000417820060f008f4010000281010030780688008000140808018047e0009c0000a2f0424c060f0080200005021c0060f2300401000b78140808018047e008
  | 8, 1, 11 => 0xb008080183c020015c00188040400c1e011e802000290281010032e03c03000000147c0801834020070001409750400c1a01004002ca2902810100307806001b4028101003078040100002810e00307804460080001408080183cec01004000ae050202006760080200102028101003078046f0001481528040400c1e018001c808080183ce201004000000502020060f0087dc00050202007b3078040100002810e008018047e008
  | 8, 1, 12 => 0xa4ba0502020060f00c00204050400c1e012380200005020200687068040100002020060f770047a008000a40a040400c1e4600c001be0502020060f008020002c028101003078045700002810100f008e08e008000147c040400c023f0040000a080183c0247002360000502020060fdb004010001481408080183c025180000052040400c1e011eb8000a04da820060f00802000040400c1e011f8f4010000281010030780401158
  | 8, 1, 13 => 0xa40a040400c1e0109c0000a080183ce2012380200004046e8060f008f40100014dbc0a040400c1e018000a40a040400c1e0111c0000a080183c02471e8020000502020060fdc804010000281010032403c02008000140808dc00c1e010040000bb702020060f008020000529820060f0080033000021481003078047a008000140808079c402380040000a3e0200c1e011180200005024d41003078040100002810100f008e07a008
  | 8, 1, 14 => 0x140808019c48c010040000a045b80c1e01118020000502020060f00eec010001481408700400c1e0180001408085b80c023f0040000a04ba8216e03078020000502020060f00a100100002020060f008f40019800016b4040400c1e010040000a04019701e14008020007802020060f008f4010000281010030780401598000b00a040400c1e010040000a040400c1e0d00802000a502820060f0091c010002b81408080183402008
  | 8, 1, 15 => 0xa040183c02230038000a041b00c1e01000ae00029028f808080183c0300002810100307806ce0080020c08080183c023d00400000050202006011f801c000504084060f0091c0100002d8008080183c0200800014a6040403c02380040000a0404204060d00802000050257c10030780401000020bc100307804002b800484520502020060f00c00000040400c1e1500801c00050209810030780401000028f810030783402008
  | 8, 2, 0 => 0x147c042000c1e0100400204040400c1e011e80200005025d4060f0088c010000293c08080183c02008000a40a040400c1a010040000a040400c9c01000ae0000504634060f0091c0100002d9008080183c020080001408030780447a100400000050403c023823801c0005025d41003008fc010002b81408080183c3a00800014a6080183c02470040000a045d020060f0080200005de010100307804010002e81409750183c02008
  | 8, 2, 1 => 0x1740a040400c4001004000e40502020060f00802000050202006011f802b9000de81408080183c02008000101003078047b5e0040000a5b02020060f00802000050202102030787401000028105e080183c020080001588040400c86010040000a5302020060f0086600005020201e011c0005700002810100307806ba008001640a040400c1e0100400008080183c02471e802000050424c060f0091c0100002e3c1003078048e008
  | 8, 2, 2 => 0x520502020060f00b8000a040400c1e011f8020000502020060f00f08010002b8140808018047e0080001408080183f8201004003100502020060f008020000502700100307804010000294c0808019d0020080001408e60400c1e010040000a040400c1e01000de000050400c1e01238005700002810100307efc02008000177c040400c1e010040000a080183c036623802000040400c1e71008f4010001481408085b80c1e018
  | 8, 2, 3 => 0x1580040400c1e010040000a040400c1fc300802000054a010100f008e0010003581408080183c020080001408080183c026100400008081080c1e011e8020005d02810107c078040100002810ce080183c0200800015d8040400c1e01004000ae050200c1e011180200072028101003078380100002020072e078047a008000101003078062c3d004000000502020060d0e801c0005024d4100306804010001481408080183c3a008
  | 8, 2, 4 => 0x1408082e03c0238004000a6040400c1e011e8020002c0281010030680401000e281408080183c02008000000a040400c025f003800002c02020060f008adc0005020210203008fc01000390145a080183c02008000101003078047b2d0040000a0429020060f00802000051f01010033c804010000001408400183c020070001408080183c02009540000a0404710060f0080200005298104a0307804010001481409750400c1e018
  | 8, 2, 5 => 0x1003078048e3d003800098f0400c1e011e8020000502020060f0080033000028101003078053600800014f0040400c1e010040000a040400c1e010071a000050400cb80f0091c01000020231a03078047a0080001408030780447ae004001f60502020060f008020000502023740307804010000281010b701a24020080001408810183c022300400000040403c02381e801c0005021481060078040100002a501003078048e008
  | 8, 2, 6 => 0x140808019708c010040000a040400c1e01001f6000292b81408080183c030002e8141003078048e008000000a040183402230038000a040400c1e01004e20002902810060f0088c0100002820060f230048e008000000a040400d120100380052050202006011f802000050400c1e0123800a30000001408030785002007000000a530400c1e010cb80008084980c1e011e8020005d02810100f008e001000028138e080183c02008
  | 8, 2, 7 => 0x141003078044647004000000502020067900801c00050202007710680401000000104c080183c020070001409ca0400c1e010040000a04e4820060f00802000040400c1e7100800570001601408080183c3a0080001408084280c1e010040000a040403c02380004e0000502020060f068740100002a0c08080183c02008000101003078047a0015c0000a040400c1fc8008020016f02810100f008e001000029fc08080183c02008
  | 8, 2, 8 => 0x1410032e03c1201004000000502020062000801c0072028101003068040100002811b4080183c0200800014e0080183c02470040000a040400cb8010004e000000281010030e8fc00e0002810100307804be00800014082f0400c1a010040005205020210203078060000502020060f008011b00002820060f0091c001380037c0a040400c023f00400008080183efa011e8020016f02820060f0091c0100002810e0080780470008
  | 8, 2, 9 => 0x1408080183f9a0100400058050202006011f802000001481408080183402e00028101003068047e0080001408080183ce2010040000ac402020060d0080200057028bc10030780401000028101003078047a0080025008080183c023d0040000bcc02020060f0080200000028101003008d400e00028101003008fd720080001408080183c024700400000050200c1e1d11801c0005020237003008fc01000e581408080183c02008
  | 8, 2, 10 => 0x14080801835dc010040000a040400c1e010021a000040400c1e011e800a300016014080307804460080001408080183d40010040000a040183c1a01118020005d8101010030780401000e701408080183c020080001010032e03c023d0040000a3e0400c1e0123802000a5028101003078040100002810100307a2402008
  | 9, 0, 0 => 0xb781408080183c0200802810100307804460082e81408080183c0200802810100307918020080281010030780400518000101003078047a0070281010032e03c0200802a5008080183c0200802810100307804002b80281010930183c02008000141003078048e007028131e080183c0200802810118d0183c0200800014080807804700070294c08080183c020080281010210183c02008
  | 9, 0, 1 => 0x28101003b883c020080001408030780446007000140808018047e0071601408080183c0200802810100307834020080001408080183c3a00700014080801834020071481408080183c020080281010810183c020082b81408080183c0200802812ea080183c020080001408080183c020070281010b70183c02008028f808080183c0200802810e0080183c020080281010030780400138
  | 9, 0, 2 => 0x28101003079c402008028101003078047a008028101003078048e0088101408080183c020080281010030780400198029e008080183c0200802810a4080183c0200802810100307bb802008000a40a040400c1e017028101003078047e00802b1008080183c020083901408080183c02008028105e080183c02008
  | 10, 0, 0 => 0x1408080183c02007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 58
  | 7 => 67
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
  | 0, 0 => 0xe0f0e0000038e3000000df0000001818e1810000030d8c03787ffc000000000fffffffffc00000007ffffc0001fffff00007ff8000000ff000ff3c0fc1f8f8f1cfdc0fc01e3f01e87039fcc32181e400073335db33c186365f5f0ef2ffffffffffffe00000000000000
  | 0, 1 => 0xe38e0f0e78f0838e31e6e60dff200001818e18160c31b2fae0378400383c3800000e38c0000037c00000e666bb667830c6cbebe1de51c7e0f0e78f0bc71ce19190dff3c01c0000f0007f0003fc01f81fc003ffffe00000e38c0000037c07e07f8003f801ff800ff807f07f
  | 0, 2 => 0xfffff8000000001ffff000ffc703e1e3f1e178e39fcdcde41e7ffc0000000000e38c79b9800007e07f8003f8001c000f30006079e38e0f0e78f0800000000000000001c1ffc0000071c6000001be00003fffffdbff000000000000007e0007ffc07ffff800ff8000f80
  | 0, 3 => 0xfffff0007f00000000000000001ffffffff0000000003ffffffe03fff8ccca24cc3e79c9a0a0f10d0000fe7efb667e38e7cbebf9de500000ff000ff3c0fc00000f1c000003999aed99e0c318000187600003ffffe0000000000000000000007ffffffffffffffffff80000
  | 0, 4 => 0x7ffffffffe0000000ffffe0000000007ffffc000000003f03fc001fc00ffc0000003f8000000000000001fffffffff8000003f00fff80ffc00ffe00ff01f0038fc1e1c0e1e871c6032321be1bf00000000000ffc007fc00000071c700003c0001c718f37306079
  | 0, 5 => 0x3ffffe000000001fffc1e1c0000071c6000001be0000383c380000fffff8000037c07fffffffffffffffffffff80000fff000000000000000000000001ffe3e1e3fffff8e39fffffe41fc000000000000ffffffffffffff80071f87400001cf19000006f80
  | 0, 6 => 0xfff00ff000ff000000000000001ffffe000fe007fe003fe01fc1ffffc7c3c7fffff1c73fffffc83ff1c0f878c387a1c718f373790061c71f0f1870f438e31e6e60dff3f81fe000fe00001ffc01fe03e0000003fc003fcf03f07e3e3c73f71c707873c785e38e70c8cf9006
  | 0, 7 => 0x1c71f0f1870f7c71ce1919f200c001fffff01fe7ffffff1f1ffff8003fffffffff0000000003fffffff800003fffffffff00007ff8003fff00000fffff00000fffe000001fe00000007ffffc0001fc003ffc0000000000000000003fffffffff807ff8061f81f038387181
  | 0, 8 => 0xfff000007fffc00001ffff000ffc01c0000f000070003cc00181e400073335db330000061b1806f0800007f8007f800700f07000e78000e0f0e70c0838e3186c60dfc3c71c1e1ce181071c63cdcc1bf878e383c39e3c20e38c7980037fc8007f80000001ff800fc007f07e
  | 0, 9 => 0xe00ffffff8003fffffe600ffff3fffc1e1cf1e1071c63cdcc1bfe7ffc000000000fffffffffc003f8000e0003b001830c6cbebe1065e00e0f0c78f0838e01e6e60dff3c01c1e1cf000071c63cc001bfe7ffffc001fc00ffc637ff5ff83fffff07873fffe1c718ffff86fff
  | 0, 10 => 0xffffffff80003ffffffffffff0000001818ed998000032fae03794000733340000c186365f5f0ec00e38f878c0001e38e70c8cf9000fffffffffffffffffe0000fff01ffffffffffffffe003fe01fc1fff03fc001fc00000000000000007fc707873ff841c718fff306fff
  | 0, 11 => 0x1f0f180003c71ce0000f2001c01fe000fe00070003cc01fc1ffffffc001fc00fffffffffff83fffffffffffffe1c718f37306ff9e38ffffffefcfffffff7f7ffffa001c1818e1810700030d8c1b784003ffffe0000fffffffffffffffff800003c78400000ffff80079
  | 0, 12 => 0xff000003ffffe0000f1c01ffffffff01fe0000000000000000038000000000e38c0000030007ff8000000001fffffffff9e21afffff0007f00fff001ff07fe0ffc71c1e1cf1e1071c630d8c1bf878e000001e3c20000079b98003c800007f8007f9e0000fc007807e
  | 0, 13 => 0xfff0000000003fffffff0000001ffe01fffffff800003fffe03ffc00073ff40000fffff80003cfc00000000000001ffffffffff8e7efff000007fffffffffffffffffe38e3e1e30e1ef8e39fffffe41fc003ffffe03fffffff80003ffc00007fffffffffffffffffffffff
  | 0, 14 => 0xfff000007f00000001ffff000ffc71c1e1c0000071c63cdcc1be00003fffffffff000000000037fcf1c707873c7841c718000006f80fff000000000038e30000000001fffc1e1cf1e17ffffffffe1bfe78e00000000000e38c79b9800007fc7ff873ff85fff18fff37ffff
  | 0, 15 => 0xff000ff3ffffff8f8f1cfc001fe000fe00780003f001fc1fc003ffffe03fc000000000000000000000000001e07e0fc7c7807efffff00fff00c3f03e00000e3000003e1e3001e78e39c3031e401800383c3803c00e38c7838037fc71c7fffffc785ffffff3737fff9
  | 1, 0 => 0xffffffffffffc38e3000000df00001c1e1c0000000000000000000003ffffe03fcf03f07e3e3c73f0000000000000007ff007f80f80000ffffffffffffffe0000fffffffe39ffaedff8000000000000038e383ff9e3fefe3fc7fbfbf7fff00707873c7801c718f37006ff9
  | 1, 1 => 0xe38e0f0e78f0838e31ffff0dfffffffffffffff871c63cdcc00003ffc00001ffff000000000000000000e666bb66600000000000d80fffe300009000f9e7268283c034001fffffffff800003ffffffffc00003c31c3c20038079b9807fcfff8f878c387be38e70c8cf9006
  | 1, 2 => 0xfffffffffc000000000fff0038e3ffff0ffff8e39c3233e7e1b8e383c39e3c20038079b9807fcfe07ffffff801fffffff807ffff000ff00000003ff0000000fe001fffc0000f0007ffffffffe181e400003ffe03fc003ff803e007c00007ffffffffe7cf3934147ffff
  | 1, 3 => 0xfffe0f0e7ff0c38e31e7e70dff200038000ec0078c003fe01e41fc003800000000fe0007e003f03f0007ffffc00000000000007ff80fff00000000030618d97d700001c71c1e1c01e0071c63cdcc1bfe0003fc001fc00ffc0000003f83f8007fe6680001fffff00007fd80
  | 1, 4 => 0xfffff80003f8ff00000fdf01c7fc1ffff1ff871c63cdcc1bfe7ffc00001fffffffffffffc003ffff800000000000000ffff80000e38e0ffff8ffc38e31e6e60dff3fffff99aff99800000000000000003fffc00000fffff80003ff000007fffffb667830c6cbebe1de5
  | 1, 5 => 0xfffe0f0e78f0838e31ffff0dff238e3e1e30e1effffffffffffffc00003ffe03fffffffffffffffff1c707873c7841c000f36306df900000fff80ffc00ffe00ff01f0038e000000e1e80000032320001bfff83c39ffff0e38c79b9837fcffc7f8003f801fff18fff37f07f
  | 1, 6 => 0x1cffd76fffc6fcdfffff3fffc01c0000f000071c63cdcc1bfe40007f3f7df3fc186365f5fcef38007ffffc0001fffff000006f801c01f0f187003c71ce1900f200c07001ffc01ff001fe001fc03e000038303000000e0000000036c07ff800003ffffe38e7fffff907f
  | 1, 7 => 0xfff0000000003ffe31ffe600000000000000000780003f001e01fbfff8fc3be7c20e78cf9b9837fc8e38f878fffffe38e70c8cf907f0000000000003c71ce1919f200df8ffe1e3fe1effe39ffe33fc1fc7007c0001c00f1c0006403c8030007ffffffffe00000000061de5
  | 1, 8 => 0xfffff0007ffffff001fffffe0fff8000000fe00000003fe00001fc00383c39e3c20e38c0000037fc8007fffffb667fffffcbebfffe5000fcfcf00003ffffe0000cff01c71c1e1cf000071c63cdcc1bfe7fff8ccca24cc0e38c18080310c0e3fffffc387bfffff0c8cfff86
  | 1, 9 => 0x1cccd76ccf0618dffffc3bffc7fc1e1cf1ff871c63cdfe1bfe780383031e3020e00079b1836fc80070787000001c718f37306ff90000000000000000000000fffffc01c1e1c0000071c63cc001be00003ffffe0000fffff80003f8007e3ff8003f801ff8e7ff8cff07f
  | 1, 10 => 0xfffe333280000f9e7268283c401c71c1e1cf1e17fffffcdcc1bfe400003031c3020e38c79b9837fcf1c7fffffc7841c718f37306ff9fff1f0f1ffffc00001fffff20ffffffe01ffe0187e0000e001c00400003ff403ff003f3003fc07c07fffffffffffffffff000000000
  | 1, 11 => 0xfff1f0f1870f7ffffffffff200c38e00000000078e39c32320000000003ffe03fff03f07e3e3c7ff0000f878c3063e38e70888f9004ffffffffffffc00000000001f01f800000000007fe31bffae0000071c7c3c61c3df1c7380003c8007ff8000000001fffffcbeb80000
  | 1, 12 => 0xe00e00007800038e31e6000c0f20000000000007ffffc0001ffe03ffc00001fc030000001c1c0000f1c70787000001c718000006f80ff8ff0007f003ff001ff00fe0ffc71c1e1cf1e1071c63cdcc181e7f03fc001fc00ffc73ffc67f83f8007ffffc387bfffff00007ff86
  | 1, 13 => 0xff000ff3c0ffff8fff1ffdffffffffffffe0c31b2faf8779400073ff5dbff000000000000007fffffffc0001fffff00007ff80e38ffffff8f08000000000000003803e1820e18f8e3183223e401800003ffe03fcf03fffe3e3c7ff00070787387841c718f37306ff9
  | 1, 14 => 0xffffff6ccc00000000000000001fffff00007fe3180001ff603ffffc001fc000fc0f81c1c38008007ffffc0001e07e0000078e00fffe0ffe78ff838e31e6e60dff2001fffff00007fe0000001fc003ffffc3ce3c3dffc7f86467f803000007f8007f9e3fe7fcfcf9e7e
  | 1, 15 => 0xfffff800033efbc0000cff00001c1ffc00007ffffc0001fbe00003ffffe0000fffff86467ffc371c7fffffc785fffff00007ff80fffe0f0e00003fffffffff0df01c01c1e1cf000071c6000001be03ffc000000000ffc007fc0000007ffff8003f801ff800ffffff07f
  | 2, 0 => 0xfffffff07fff000000000000001ffffe000fe007ffffffffe0000000003fc003fc0038000000070000000000000001c718000000000fff1f0f18f3f7c71ce7939f203dffe01fe001fe7fffffffffe39f8000000000000f1bf37fffc00007fffffffffffe00000000007181
  | 2, 1 => 0xfffff00fff00c3803006060c303ffe0000000007ffffff1f000000000703c4183df187306467c803700707873c6041c718f36306ff91ff1f3f3873f7c7ffe1939f240c00e001e3001e80039c003200003ffc73335ffffc18637ffff0eff8e38f80003801e38e70c8cf9006
  | 2, 2 => 0x3f0000000ffc0000000ff00001ffffffffffff8000000001ffffc003fffffffff0000000000000071c00786387841c718f37300ff9000e0f0e78f0838e31e6e60dff3c71c1e00f1e0071c63cdcc1b9e400073335db33fffffe5f5f0ef28007000000001fffff000006000
  | 2, 3 => 0xfc0ff0007f003ff001fffffe0ffc71c1818f181071c63cdcc1b7e7ffc03fc1fffff03f07ffffc73ff1c7fffffc7fdfffffff7f7ffff0000000000003fffff97d700001ffe00000000067df7befee00003fff83c39e7ce0e38c7bbb837fdf1c70000000001c718f37306000
  | 2, 4 => 0xffffffffffffc00001fffffffffc71c1e1cf1e1071c63c1c01bfe3ffc000000000f1bf37fffc00007ff8000000001ff8c6ffeb80000fff0000000003fffffe6e600000001fffff00007ffffc000000003f03fc001fc00ffffffffffffff8000000000001ff800ff807f07f
  | 2, 5 => 0xe380000000003fffffe6e600001c71fffffffff871c63cdcdffffc00383c39e3c2000000000037fc8000e666bffff830c6cbebe1dfffff0000000003f8ff1fefe00001c71c1ffcf1ff00000000000000000073335db33f1c73e7f7fcef38007fffffffffe38e70c8cfffff
  | 2, 6 => 0x3f00fff80ffc00ffe000001f01c71c1e1cffff871c63cdcc1bffff03ffc39fc00fff8c7fc03ffff8007ff8700001fffff00007ff80fffe0ffe78ff800000000000001ffe0000000007ffffffffffc1fc003ffffe0000fff8c00003ffc07fffff873ff8400000000000000
  | 2, 7 => 0x1cccd00003ffffe0000c3b00001c000000000700000000180000000000003fcf00007e3e3c03f71ff079f7c79c1c739f37706ff9ffffffffff00000000000000000001fffffedffffffffffffffffffff80c0820c03e79c9a0a0310c7fff07873c78400000000000000
  | 2, 8 => 0xc0c000030618d97d701b0000001fe001fe781f83ffffe39fff03fc001fc000e0000000030007ff80000049980000034140001afff1f0f1ff0ffc71ce1f1ff200e07e01fff01ff801c6001cc03e00000000000000ffffffe3e000007ffff80000001fffffffffff000
  | 2, 9 => 0xe38e0f0e78f0838e31e6e60df000003e1e30e1ef8e39c3233e40187fc7c3c61ffff1c73867ffc803000000000000000000ffff8007f00000fff80ffc00000000001f000003e1e30e1e8000000001e401b8e383c39e3c2ffffffffffffff80000000000001c718f37306ff9
  | 2, 10 => 0xe38e0f0e78f0838e31e6e60dff3f81fe000fe007fe003fe01fc1fc003fc03ffc03ffffffffffffff800007860000000700000000f80fff000007fffc00001e6e6000f3ffe0000000007fffffffffe4018003ffffe0000f1bf300003cfc00000000000001fffffffffff07f
  | 2, 11 => 0xfc0ffffffffffff001ff00ffffe001fe000fe000000000001fc1fffffffffffffff1c7386467c8030e38f878c387a000000000000001c7ffffffffffc71ce1919fffffc71fffff00007fffffcdcdffe00000000000000000000000000007e3ff800ff803ff807ff80ff07f
  | 2, 12 => 0xfffff800030618c0000c3b01ffffffffffff800003fffe001ffffc000000000ffffffffffffff8000000000001fffffffff80000000000007fffc000000000000fffffc666512661f3ce400007880000073fffdbffc186365f5f0ff2fe07f8003f801fffffff807f07f
  | 2, 13 => 0xfff1cccd76ccffffffffffc3bcbc703999aed99e7df7befef877978e0000000000cfbef7dfdc000001f8000000000007ff007f800001c71fcfdf7cffc71cf9fdff3bcfffe3999aed99800000000000000003ff335db33ffc6365f5ffef2fffff8017f801ff819ff807f07f
  | 2, 14 => 0xff00fff00c0000000000e3020000000000001f3ce4d0507886bf03ff335ff33ffc637ff5ffeffffc7fffffff85ffffffff37ffffe38e0ffe78ffbc0fc1f8f8f1cfdffff9f9efdf9ffffffffff9fff78e3f3f3dfbf3cfbef7dfdf3ffeffc7ffff3fffdffff8ffff7ffff
  | 2, 15 => 0xe0ffe00003f8ff00000fdf0000001fe001fe7fffffffffffffc003fffffffffc186365f5ffffffe07fe66bfe6600000000000000000e3332893300000000003c435ffffffff00000000000000000038e003c0003c00e38c79b98073c7fc7ff873ff8400000000000000
  | 3, 0 => 0xffccd00003ff18c0000ffb00001f9f9eed99e7df7b2faf9ff97fff83c39e3c2fffffffffc000071c7ff873c785fff18f3737fff9fc0fffffffccffffffffd7fffffffffffffffffffffff2faffff97ffffffffffffcfbef7dfdf3ffeffffffffc0001fffffffff80000
  | 3, 1 => 0xfc0ffff07fff3fffc1fff8ffcfe07e01fff01ff800000000000003fffffffffffff03f07e3e3c73f7e07ffffc0001fffffff807ff80ff8fffcf7ffcffffbdfff7ffffe00000000000007e07c0e0e1c60400383ff803fcfe3fc7e3e3f7ff0000e666bb667ffffffffffffff
  | 3, 2 => 0xfffe3002890003903200000c001c71f9ffefdffffdffbfffffffff8e3f3f3dfbf3c186365f5f0ef2fffffffffffffe37e6fffff9ffffff00ff000ff3c0fc1f8f8f1cfc001f9f9e000067df7800019fe03fffffc39ffc2fffffffffffffffffffff83fff9fffffffffffe7f
  | 3, 3 => 0xfffffffff8f0bfffffffffffff3f81ffffffe007fe003fe01fc1ffffffffffdb33fffffffffffff28e38f800c380203807008081000fffffffffffffff0000000fe001ffffffffffffffe003fe0000003ffffffffffffffffffffffc73f7fffffffffffffffffffffff07f
  | 3, 4 => 0xfffffccd7fccffffffffffffbffffe39ffaedffffffffffffe7ffff03ffffffc00000000000000007ffffffffffffff8c6ffebffdffe38fcfcf7efcc00000000000001f803999aed99ffe31bffaf8779400003ffe0000003ff8000007c07ff8000000001e07e0fc7c00000
  | 3, 5 => 0xffffffffffffffffffffffc3bca07001e1c01e1001c6001cc03e03ffffffffffffffffff9b9bfffcffc7ff873ff85ff800ff807f07fffffffffffffff8ff1fefefdfffff00000000007ffc63ffcc000000fc00cca00cc0039c800a001000000e7fe80001e37e6000079f80
  | 3, 6 => 0xfc0fffffffff3ffffffff8fffffc71c1e1cf1e1001c03c1c0039e3fffffffffffffff8c7ff9bffffffffffffff801ffffffffffffffff8fff0e7ff0838e31e6e60dff3f81ffffffe007ffffc0001ffe038e0000000000fe3fc7fbf800007007e666bf6679f0c6fbebe7dfd
  | 3, 7 => 0xe38e0f0e78f0838e31e6e600001f800000000007ffffffe0000003ffffffffffffffffffffffffc07ffffffffffffffffffc7c7fffe1c70303081030c1042080830004001ffffffffff81f83f1f1fffffffffffffffff0e00079800303c8e38fff8c3ffbe3fe7fcfcf9e7e
  | 3, 8 => 0xff8e0f0e78f0bffe31ffe60dff3c70000000000000000000000003fff83ff9e3fefffffffffff7fff1c007f8007f9fc7f8ff7f78e7efc0ffccd7fccf0618d97d7c3bcbc71c1e1cf1e10000030d8c03787ffc73335db33c186365f5f0ef2ffffffffffffffffe0fffc7fe7f
  | 3, 9 => 0x1fffffffffffffffffffffe1bfe78e383c39e3c20e00079800303cffffffffffffffffffff807ffffffffffff80ff3fffffffffffffc001ffe1c00007ffc600001ffe03f03ffff5ffffffff37fffffffff1c00606386041c718f37300de1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x924f6fafa0003ffffea2425ff524926991ae991e1c73b2fae8f787ffe4aaaf12abfffffffffc04804927ffffd0001fffff51217ffa949249ff01bff3d0fc1f8f8f9cfdc0fc8b4bf0b4af4a97cc32bdbe4924f3335db33c38e765f5f1ef2fffffffffffff52cb5aeded0056
  | 0, 1 => 0xe38e4f0e78f097aeb5e6e65fff24926991ae991e1c73b2fae8f78608393c3880005ebad289097fd4db6df777fb667d7dffcbebe3de51c7765a5bc5a68514a19195edf3d01daaa8f6aa7f4803fc01fdbfe493ffffe8000fffffa890bffd4fe07faaa3faa9ffa00ff807f6ff
  | 0, 2 => 0x924fffffa0002a596a0000a0000e38361e3b1e150a296894940143ffe4aaaf12abfffffffffc04807e07faaa3faa9ffa00ff807f6ffe38e4f0e78f082082144a4000a1249fffff40007ffffd4485ffea7ffffffffffffa965ad76f6802b7e04900022001ffa00ff8000000
  | 0, 3 => 0xffffffffffffea596b5dbda00acdb6daaa8c955800002bb7bfdaa76db0ccca24cc3c7189a0a0e10d1a69fe7efb667c79efcbebf3de549249ff01bff3d0fc1f8f8f9cfc4927999aed99e1c73b2faf8f796493ffffe8000a965a80002800000036aaa1daa8ad34a512150956
  | 0, 4 => 0x92492aab9b553ffffea242012adfff255578955fffffffffe02403f03fd551fd54ffd007fc03fb7ffffc9555e2557fffffffff8090003f00aab80aac00bfe00ff012011c7c9e1c4e1eaf5d6976b6bfebff02480011000ffd007fc00000071c727873c784bd75af3732fff9
  | 0, 5 => 0x92492aab80003ffffea24201201fffedf5fc955fffffffffebfea6493dbebe8000fffffa89097fd4ffffffffffffffffffffffd0956fff92aabc4aaea596b5dbd00000db6120a0bfff800002bb7b40158000000000000569a5289097fd4c927378750000bdf5b51212ffa9
  | 0, 6 => 0xfffdbffbdfffea596b5dbda00adfffffffffffffffad7ff7bfdbfdf7c6c3c77fffa1452d76f6802b71c44d2d21d2cbd75af373509061c71b0f1870f7df7debb5bfff5ff81feaa8feaa54a52aba854255b6db6ffee6ffcfd7fafe3e3e73f71c727873c78410410a25200050
  | 0, 7 => 0x1c71b0f1870f68514a1919a000db6dfffff77fe7ffffff5f5ffffc001b5550ed540000000003fb7fb6d800002fffead34affffaffff91bff55420aafff400a2bdfed53249fffff40007ffffd4485ffea7ffe4aaaf12aba965ad76f57b54db6db007f20061781f038383181
  | 0, 8 => 0x6db000005fffc000015dbd000adc01c8a08f0a02f4803cc00bdbe4924f3335db33c38e765f5f1ef2a4924ff80dff9e87e0fc7c7ce7ea28e4f0e70c097aeb5a6c65ffd3c71c9e1ce1c12f5d6bcdccbffa78e393c39e3c25ebad79b997ffcec07faaa1daa9ffa00fd007f6ff
  | 0, 9 => 0xf24ffffff8503fffffe642ffff3fffedf5ff9f5fffffffffebffe7ffe4aaaf12abfffffffffc04801249e666bb667871cecbebe3de5e18e4f0c78f097ae95e6e65fff3c41c9e1cf0a02f5d6bcc84bffe7fffffffffffffffffffffffffff7df27873fffebd75affffaffff
  | 0, 10 => 0xffffffffe4aafffffffffffff5249249818ed99a1452b2fae8f794924f33359223c38e765f5f1ed08e38d878c2053428a50c8cd0000ffffffffffffffffffffffffffffffffffffffffffad7ff7bfdbfff03fd551fd54a940057402802b77c727873ffacbd75afff32ffff
  | 0, 11 => 0x1041b0f1800028514a0000a0001c01daaa8f6aa2f4803cc01fdbffffffffffffffffffffffffffffffffffffffffffffffffffffffff7dffffffefcfffffff7f7ffffb411c9a18e1812f4d2b4d8cbffa6493ffffe8000fffffa890bffd4b6d800002e7d600000aede80050
  | 0, 12 => 0x924dbffb80003ffffea242f9e51ffffffffffffd4b2d6bb7b4015a08393c3880005ebad289097fd4fffc9555e2557fffffffff8cb08fc9ff5547f55fff401ff05fedffc71c9e1cf1e12f5d6bcdccbffe58600000163c20000051290002824924ff80dff9e86a0fc5c7c67e
  | 0, 13 => 0xfff92aabc4aaffffffffff01200db600000bfff800002bb7a0015a493ffffe8000fffffa890bffd48000000000000ad34a51212cf286db000005fffd5a695ffff5fffe38e361e30e1ed0a29432334001a493ffffe8000fffffa890bffd480036aaa1daa8ad34a51217ffff
  | 0, 14 => 0x6db000005fffc000015dbd000adc71c9e1cc1412f5d6bcdccbfea4001b5550ed540000000003fb7ff1c727873c784bd75af3732fff9fff92aabc4aaffffffffff01201fffedf5ff9f5fffffffffebffe78e20282902825ebad79b9804807fc7ffaf3ffadfff5afff37ffff
  | 0, 15 => 0xdb6dbffb9bff3ffffffafaf9efc900daaa876aa7a0803f001fdbff6dbffffeeffca965ad62e2802b24924ff80dff9e87e0fc7c7ce7eb6db600fe400c2f03e07070630230c361e3061e50a29430314001b0c393c38e3c05ebad78b897ffcf9e7fffffc785ffffff3737fff9
  | 1, 0 => 0xfffffffffffffffffffffffffff041c9e1c40000410400000000036dbffffeeffcfd7fafe3e3e73f00000000000000014a002100900924fffffbb553ffffea242fffffffffffffffffd4b2d6bb7b4015baebb7ff9effefebfd7fbfbfffff18727873c780bd75af3712fff9
  | 1, 1 => 0xe38e4f0e78f097aeb5e6e65fff3ffffffffffffffffffffff42559b6c000017fff00000576f4002b1249e666bb667871cecbebe3de5db6c333289330f1c62682838434000daaa876aa0000000001fdbfd86193c31e3c256ba579b997ffcfffcdd7de3d7f52cb5aeded0006
  | 1, 2 => 0x6d5543b550000000000fedfe38e361e30e1ed0a29432334001b8e393c39e3c25ebad79b997ffcff27ffffffaa9fffffffa17ffff900ff55420003ff400a200fed53fffedf5ff9f5fffffffffebffe40d802aae02a8002ff803e8048000036aaa1daa82820010007f6ff
  | 1, 3 => 0xe79e4f0e7cf0d7aeb5e7e75fff2d80faaa8feaa7bc803fe01fdbff203b5550ed54fe9007e803fb7f80036aaa100000000000007f6a9fff92aabc4aafafbffdfff01201c71c9e1cf1e12f5d6bcdccbffe6403fd550ed54ffd0028803fb7fc927ffffd0001fffff51217ffa9
  | 1, 4 => 0x924fffffa0003ffffea242fff53c7fc9f5ff1f5af5fffcdfebffe7ffe4aaaf7ffffffffffffc04ab36d800002255600000aede80000e38e4f0e78f097aeb5e6e65fff3ffffffffffffd4b2d6bb7b4015a493ffffe8000fffffa890bffd4db6ffffffb667d7dffcbebf3de5
  | 1, 5 => 0xefbe4f0e7cfad7aeb5ffff5fff238e361e30e1efbefbd76b7ffebc000000000000569a5289097fd4f1c727873c784bd75af3732fff9000000000000000294004201200186000000e1e80000032320001bbef93c39ffff5ebad7fffd7fffffc7ffaf3ffadfff5afff37ffff
  | 1, 6 => 0x6db7dffd7ffffdefddfffffffffc01c8a08f0a02f4d2bcc84bffe4924f7375df37c38e765f5f9ef3c927ffffd0001fffff51217ffa91c41b0f1870528514a1900a000c0740155401550017e801fc024020039343080005e9a5289097fd4b6d800002fffe00000aede80056
  | 1, 7 => 0xfff92aabc4aaffffffffff0120092493fe037fe7a1a83f171f19fbcf39bc3be3c25efadf9b997ffc8e38d878cfafb428a50c8cd0056000000000000000000000000001f8ffebebfebeffea97fe33fdbfc7006c1401c14a140006402800300036aaa1daa8000000000734f7
  | 1, 8 => 0xfdbff5547ffffff401ffbdfedfed8000000beaa000002ba000015a08393c38e1405ebad289097ffcdb6ffffffb667fffffdbebfffed924fefefa0003ffffea242dff53c71c9e1cf1e12f5d6bcdccbffe76db0ccca24cc3c7189a0a0e10d4f3fffffd387bfffff5dadfffaf
  | 1, 9 => 0x2493cccd76ccf0e39d97d7c7bcbc77c9e1cf1f5af5d6bcdfebffe782393431e3425e9a579b197ffcc107278710000bd75a51212ffa900000000000000000000005ed53c41c9e1cc0002f5d6bcc84bfea6493ffffe8000fffffa890bffd4fe3ffafaffafbffaa5ff8cff6ff
  | 1, 10 => 0xdb6c333280220f1c62682838411e79edf5ff1e17fffffcdccbffe482093031c302569a569b197ff4f9e7fffffc785ffffff3737fff96db090505fffc000015dbda00ad6db6c01fc80185e0540e0a0c20406c02aa402ab002f7003fc04807fffffffffffffffffffffd0956
  | 1, 11 => 0xfff9bafbc7afffffffffffa120c38e241430814d0a29432320000124927fc06ffcf43f07e3e3e73f0a28d878c3063428a50888d0004ffffffffffffea596b5dbda00adf93251128911ffef3bffae0240071c6c3c61c3da14528646680037ffc9555e2557fffffffff80900
  | 1, 12 => 0xe20e4f0e785017aeb5e6425fff20000000000002b4d294484bfea49240000110030000001414000071c7278730504bd75af3732ffa9ff8fff5e7ff5bffc21ffa4fedffc71c9e1cf1e12f5d6bcdccbffe7f03fd551fd54ffd007fc03fb7fc927ffffd1829fffff51217ffaf
  | 1, 13 => 0x49249ff01bff3d0fd5f8faf9efdfffffffffffff5f7ffbfffcf7ddb6df7ff5ffffa1252576f6802b7ffffffff2557ffffffffffffa9f3cffffff8f0aa596b44a4a00a0382361a20e1ad0a2103223400192d927fee6ffcf43fffe3ebe7bf71c727873c784bd75af3732fff9
  | 1, 14 => 0xb6dffffff6ccea596b1595a0089249fffff40007ffffd4485ffea6db6d803f90030bc0f81c1c18c0c927ffffd0001faff550207ce28fffffffffffffffffffffffffff249fffff40007ffad54401fdaa679e6c3ce1c3da945a86466800324924ff80dff9e87e0fc7c7ce7e
  | 1, 15 => 0x924fffffa0003ffffea242fff53249fffff40007ffffd4485ffea6493ffffe8000fffffa890bffd4f9e7fffffc785ffffff3737fff9ffff6fafe4aaffffffffff5ff53c41c9e1cf0a02f5d6bcc84bffe7ffe4aaaf12abfff5affef400007edffaaa3ffffffa00ffdeff6ff
  | 2, 0 => 0xffffffffffffea596b5dbda00adffffffffffffffffffffff4255924927fc06ffcf43f07e3e3e73f4104050500000bd75a5121009005d71b0f18f3f68514a5939a002dfffb7ff7bffffffffffffff3df9b6c42aa512abf7bf77fffc04807ffffffffffff52cb5aeded30d7
  | 2, 1 => 0xb6db600fe400c2f03e070706303fff255578955fffffffffe0240030c643c41c3da1052064668003714727873c684bd75af3632fff91f71b2f3872f68596a1939a000c00e001430014800294003200001b6cf3335ffffc38e777fff1efb8e38d878c387b428a50c8cd0006
  | 2, 2 => 0x1b0000000aac0000000bd00001ffffffffffffd4b2d6bb7bfdbfc001b5550ed540000000002802b71c727873c784bd75af3732fff900064504385015a694a2425fff3c71c9e1cf1e12f5d6bcdccbffe6db6fbbbfdb33fffffedf5f1ef2c927b7d7d0001fffff51212ffa9
  | 2, 3 => 0xfc0ff5547f553ff401ff00fedffc71c9e1cf1e12f5d6bcdccbffe5b6d27fc17ffff43f07f7f7e73f7df7fffffdffdfffffff7f7ffffb6d92aabc488ffffffb7d701201fff255578955fffffffffe02403aeb93c39e7ce5ebad7bbb97ffdf1c7278730504bd75af3732ffa9
  | 2, 4 => 0x6db6d5547fffc000015dbdfedffc71c9e1cf1e12f5d6bcdccbffe7ffe4aaaf12abfffffffffc04807ffc9555e2557fffffffff80900fff92aabc4aaffffffffff01201249fffff40007ffffd448542403f03fd551fd54ffda57fd0bffff8000000000000ad20051002f6a9
  | 2, 5 => 0xf3c92aabc0a0bfffffe6e601201c71dbebcf7eb2f5d6bcdcdffffc00191410e14000000000017b7c9249e666bfeef871cecbebe3df7fff92aabc4aaffffffffff01201d75dbffcf7ff5412c2b97940158924f3335db33c38e765f5f1ef280036aaa1daa80000000007f6ff
  | 2, 6 => 0x3f00aab80aac00bfe00ff01201c71c9e1cf7eb2f5d6bcdccbfffff83ffd79fd54fffad7fd0bffffc927ffffd0001fffff51217ffa9ffffffffffffea596b5dbda00adfff255578955fffffffffebfea6493ffffe8000fffffa890bffd4fffffffffffff52cb5aeded0056
  | 2, 7 => 0x924beeefa0003ffffea242c7b43001c8a0840002f48014400bdaa5249255406ffcf41007e2e3e33f71f727977c794bd77bf3772fff9ffffffffffffea596b5dbda00adfffffffffffffffffffffffffff6db08c8a20c83c7189a0a0610c7fffb7d7fe7d752cb5aede80050
  | 2, 8 => 0x24934c8d6488f0e39d97d747b4292493fe037fe7a1f83f1f1f39fbf03fd551fd54ffd007fc03fb7fa490000004998000002414000123cf1b0f1c70fe8514a1d1da000c07e0155701558017fc01fe024036da4aaae02a8ffffffebe804807ffffffff2557ffffffffffffa9
  | 2, 9 => 0xe38e4f0e78f097aeb5e6e65fff2000120a0060a00000000014001877c6c3c61ebfa1452866f68003000000000000000000000000000000000000000000000000000000000120a0060a00000000014001b8e393c39e3c25ebad79b997ffc8000000000000ad34a51212ffa9
  | 2, 10 => 0xf3cf6faff8f0bfffffe6e65fff3fc9ffffffeaa7ffad7fe01fdbfc000900108000569a5289097fd48003278610000ad74a51212ffa96db000005fffc000015dbd000adfff255578955fffffffffe02402493ffffe8000fffffa890bffd48000000000000ad34a51212ffa9
  | 2, 11 => 0xfc0ff5547f553ff401ff00fedfe000daaa876aa0000000001fdbffffffffffffffa965ad76f6802b0e38d878c387b428a50c8cd00061c77f5f5bf5f68514a1919fedffe79fffffc1417fffffcdcdffea64924aaae0000a965a8000000007e2ffaaaffaabffa05ff80ff6ff
  | 2, 12 => 0x924fffffa0003afbfe8242e7b43ffffffffffffd4b2d6bb7b4015bffe4aaaf12abfffffffffd7fd48000000000000ad34a512100900000000001b550000000000000adb6d8666512661e38c4d05070868924f3335db33c38e765f5f1ef2ff27ffffffaa9fffffffa17ffff
  | 2, 13 => 0xfffbeeeff6eeffffffffffc7bcbcf379d9eedd9efdf7befef8f7979e642a2d12a3dfbef7dfdc048001f80555c0556005ff007f809003cf3fcfdf7cff8f3df9fdfe7bcffff7dddfedddd4b2d6bb7b00112d27ff775db33ffde76df5ffff6ff27faab7faa9ffa11ff807f6ff
  | 2, 14 => 0x2400420000000000000061020000000000000a0800400030823f27ff775ff77ffde77ff5fffffffe7fffffffadffffffff37ffffebaedffe7bffbf0fe1fcfcf9cfdffffdfdffdfdffffffffffbfff79e7f3f3dfbf3dfbef7dfdf7ffeffd7ffff3fffdffffaffff7ffff
  | 2, 15 => 0x820edffe20003faff4a242fff5292493fe037fe7b5fabf5f5ffffc925f7775ff77c38e765f5ffffffe4ffeeebfeef52884aecad0056000411100911000000000038435ffffffffc955d4b2d6bb7b400038e303c2963c25ebad79b9967bc7fc7ffaf3ffad52c10aed250056
  | 3, 0 => 0x900ffddd20003ff79ca242fff534d3f9f9eed99efdf7b6fafbffb7fffdbebff3ebfffffffffc04a879c7ffaf3c785fff5af3737fff9fedfffffffddffffffffd7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2557fffffffffd0900
  | 3, 1 => 0xfd2ffff47fff3fffc1fff8ffdfe07e0155701558012d4017a00003fffffffffffffd7faff7f7e73f7f27fffff2001fffffffa17ffa9ff9fffdf7ffdffffbdfff7ffffe00000000000001402804040c6072cbb7ff8effcfebfd7ebebffff9249e666bb667af3cedbebeffed
  | 3, 2 => 0x924820028000021022000000001df7fbffeffffffdffbfffffffff9e7f3f3dfbf3cbaef75fdf1efaffffffffffffffffffffffffffffffdbffbdfffff5febfdfdf9cfd041f9f9e40006fdf794485bfea7fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 3 => 0xfffffffffcfaffffffffffffff3fc9ffffffeaa7ffad7fe01fdbffffffffffdbbbfffffffffffff68a289000c200202805008080000fffffffffffffffd6bffbdfedfffffffffffffffffad7ff7b4015bffffffffffffffffffffffe7bf7ffffffffffffffffffffffffff
  | 3, 4 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff93ffffffd54a965ad7402802b7ffffffffffffffffffffffffffe79fcfcf7efce2492955b5800a9f937d99aed99ffef3bffaf8f79409002aae0000002ff8010804807ffc9555e2557faff5fefe80800
  | 3, 5 => 0xffffffffffffffffffffffe7bee07001414014100156801cc02403ffffffffffffffffffffffffffffc7ffaf3ffadffe10ffd27f6fffffffffffffffffffffffffffffff12541489417ffd6bffcc024000d80088a008800218800a000000003effe90001ef7ee51217ffa9
  | 3, 6 => 0xff6fffffffff3ffffffffafffffc71c9e1cf1e12e1d43c9c8b39e3fffffffffffffffffffffffffffffffffffffffffffffffffffffff8fff5e7ff5bffeb5ffe6ffffffc9ffffffeaa7ffffffe85fffffaea02aa902aafebfd7fbf80480724fe6e6bf6e7bf3cefbebefffd
  | 3, 7 => 0xe38e4f0e78f097aeb5e6e6012a1fc92555788007ffffffe8402403fffffffffffffffffffffffffffffffffffffffffffffffffffff186030308103081042080820004924dbfe877fe7a1f83f1f1ffbfffffffffffffffff5affef7fb7faebadff8cfffbeafe5fcfcfce7e
  | 3, 8 => 0xff8f6f0e7cf0bffeb5ffe65fff3c71014148141041042894800003fffffffffffffffffffffffffff5d64ffd2dffdfd7faff7f7cf7efc9ffddd7fddfaf39ddfd7e7befc71c9e1cf1e125556b8dcc8f7c7ffefbbbfdbbbebefff7fff1ef2fffffffffffffffff5fffeffeff
  | 3, 9 => 0x1fffffffffffffffffffffffffff8e393c39e3c25eb0879a917b7cffffffffffffffffffffffffffffffffffffffffffffffffffffff241ffebc40007ffd694485ffea7f6fffff5ffffffff77fffffffff1c5270738704bd75af37323de1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 107 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 107 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 463 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 463 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 463 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 463 then wireAt i else 0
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
  | 7 => 273
  | 8 => 352
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 7, 0 => 0x30e893b32f4f3ae72f2ce4cc2df7d7e62d8fa4172d0125432cb9b1a42c5edd722ba14e5f2b6264c42aafe87f2a9d141728025eef26bde4b62699e792267858ab265d7657254d36b0231151c220e552502086e9f02014f6c61e99ebb21cbc460c1bf5e1041bdec9bd1ae8699019f69888193520121931313f1923043019011df918c949bb16fa6d0e161db57d15e7beba15ac49911581e15913f7d32513a9910b12c1dfd312373fbc12344f22122445001090d4931019c3b40c51f0e90c3bfefa0b20270b0a6e173a098bc15f0975d7d209380fd4074862a906702c4b064302cb0630f1ee04c274a204bc783903ccfee402d6b59701c0a2e700e3454100ddacaa
  | 7, 1 => 0x6bdbbe3f6a31dc9469cebe9e679e9220679d2e7c6769073665a07173655ad61764e4a61b643c4cfc63e0daa362ccf2c462c307895fe8db155fd8f5d75fbe7b1f5f57bf115e21f32a5dfc1d035d414e7f5d2738d75ca815a85c35b7855c09abb45b5bdba75a85d80d5a659f515795859a577cac4655e5f96d5476faa3542b245f53e2c52952dd00e252bede434f3dc68f4deb8f024ddd2f934a1e2fb049ba20b948eba98648d1af4746dca769462bb23742158be141c2214a4062af313fe648123f88b4cc3da1925e3d7fd1de3d79f0be3d46296d3c5bc0a83c1464d73bdd40a639b588833918c5e237a12713348bc674347febe2341521d833a2557d3171993f
  | 7, 2 => 0xb07fffe4b044a1abb03607c1aff01394aea20834ad633c7fac52b293ab78021aaafa63baa89574a1a5b70c88a2b7fc6fa1631757a13bc272a11191f49ee8402f9dbfc3e49d8adec59c542b6c9a9a9c9d9a9081629a3a2cdd9a1f044197b68f5e977531cc93da54a190faa9728ff1716e8e112fb38da15e9c8d6196138b313f378a6c67b389da4aa789a815928850a22587e640478698f625868e905285325e86846c584a83b3d1098395fa1282af60f1809a22397fd841517f7740317e36f1407e0913087d58310d7b35cfc17abdbb3279a807f875ae762f753cd87c744b2fc67340ec507318b350709007b36def1a866d9071996cf2dada6c6df3a36c15e915
  | 7, 3 => 0xee587d50edb5ee6deb693e5beb5b6847ea86bbdde97b99cce973ebefe8d49d57e7889a4fe69c1567e5cf861ae53031e4e4cb9d88e37f4679e2e25028e123dac1dfdf8bdfdfc005fcddf25f6fdc9f5b07db57c61adb126aabda706628da208f12d9c529f5d92f797bd8c02ba6d739dc77d72631afd600ba5dd4a27a0dcf1008b0cdd866edcd679067c992ca3bc639282cc5d24de4c490a242c45af3f8c2d5e48fc25b691bc205001dc1816788c16ce0f6c1609695c07bc497bdb1acdebd816734bbacd4a2bb3418a8bade83e6bab069ccba7e2584b9375b9fb7a1f54db78e6097b777c4cfb7599c14b678c9cab5f12616b5cf45d4b5a4d64fb2de4f3db14d27d4
  | 7, 4 => 0xffd52eb8ff27f417feff169ffcef2995fbb3eaeffa0eb0fff6819ca5f4a87c20f3e928d1f264f621f0efa983f0c94cbff0af8180f09c7637eefdf988eee682d4ee5c41c7
  | 8, 0 => 0x353ad8eb34f24128343d60ba32f7a62631caa44b315793512eaf12402e5ad0f42e4d59812dbc729b2b6edaf12a709c1529c14690298a64c92946da2728775138281f5435254a64ef24ebbc022406283b23c8f7f122a83ace227957f71f233dd11dedaf2f1d29cf891cca14431c4f9d401b23c1681aea0a4d194af0fa17beeb92165c071915ecdf7b15d59321143b447a13753dcd12859ef011f2fca41133706110fb98ac0fc3b1df0f0eb80d0ebf39420e0815b50dd52f760c773f860c51f0e909d68ccf08f35af207db97c807c4f17b069910f8068a022605dedabf0542e9eb053879fc04c063540449746d03b7b65302aad2c500e34df100ddf2a300274461
  | 8, 1 => 0x60e283725faa0f485f0070025dfdfb1f5d9313835c83f2055c4f4d0e5b75e7395b642e405abc8ed05ab1743c5aa50f2358d9d417586cdc5d57897d1856f6dacc55ca6f1f547a381d53a138d552d9dbb35169f3c25146eedb4f47666b4f402cf04ddd2f934d8b8bdc4d654bd94c976bcf4b8bd0864b68370a48729a87475dbbe84719203d462e36a1455186bb4518904744fac76444bce07c43007ac4429c681a41063c8740fbaa51404f1c0b403c12c63ff68f7c3ef803273e95daab3dd5d1c13d79f0be3d5b38783d421e443cecc7523c82caf53c5a87423a5d6d8d39b588833958a0f3392c4c5d38e13390378e462f375cae6736703f89360b263135758c3a
  | 8, 2 => 0x847d64f584515c628245fc6c81a96b4a7fd0a08c7f3218677e66cd0b7df89e587d7af2fe7cd1c3137c5cd0ed7bc5fc4b7b9511f57b560a617b0689127a73dcc5796de2c779413ee2781b5a2d775fe21d76104223758352767506df3b7432ac4a742490e173c806ee723112c271df654070c409cc6ffb47d66ff842d26fe334a96dc9ac696d9071996ce1db266be59fe46bdfc9916aa615616a64da1869dfb6346992b6f7698745fb696c7d4d687be4eb686b79bd67fd978d679d2e7c670c27f96673a3f3661c891c65a9e55465a07173658d4dec6589e6d0657e3cb1653f8376650d0185649c97a1640b0b2163e0daa36379968f632cf898615fcb71611f4c95
  | 8, 3 => 0xba6412eab94a71c2b91526ddb8d96746b7304f88b6b87180b5f3d32ab359fd8cb2f317fab1c03c6db12b8a76b0ba412eaec60e88ae13f666adeac070adb40031ad2b887fac905a35ac03c689ab8343f3a9dcb0daa85be6eea854886da8249728a7d6ccb2a787170ba6c36e48a54897d8a31aba40a11191f4a02f27be9f665d639e7fde839e6b37349e2ebeaa9d7dd3be9af4a6149a6fb1559a24df759a1f04419980045f980b9786971576b396d0746a96598bf095f6170295cf9faa9575775e9222e77090bdf7528e6174548d6196138c564a1f8bd5dd3d8a80765f890870db87d44ae686df1b5f86ca8c4985e9baae85618e778533b15685096e75848e7339
  | 8, 4 => 0xe5b3348ae4f1973be48b24f7e42de242e39c45fae2b31bb3e1daa23be1b418c1e052c65fe02ff8c6dfdc66f4dfb9ecf3df752a01dcdb46dbdcae7700da3e4308da3bba91d9ce1a0cd9572f2ed8a178c2d8a058a1d85ec19bd70629ebd6d9413cd3360f72d2ef6187d2ef3c3dd292fa8ed12c9509d0a58c92d0a04b2ccfe18f39cf2bfc21ce88a557ccaea0ebcbc2a3a1cb4cccc0cad798a1cacc134fc88e04d1c78ef939c6961c3bc401c7bcc3c94e1ec28895cfc2838668c1c961a3c1c2c016c1a17268bf932072bf203be4bf043721bee9bc69beaa9bedbe46a967be137c31bd29a123bca839f7bc493651bbec2fc5bbe65413bb73ec4ebaf6b536bac7e909
  | 8, 5 => 0xff42f187ff27f417fdf36a02fdcbb131fc481500fbb07c3ffb8c9ad2fb7f6cb6fb443382fa15893bf9305a69f6ba45b7f6b1a46cf65a6128f5fca222f589f083f4d53b27f4063ffcf3f7ad9df3b5d1abf2d2750bf2721ab8f1b3c92ff110d2ecf0cb414aef56e089eb937f53ea52f08fe9c11186e98d012ee90c618ae5b9d19c
  | 9, 0 => 0xfbb07c3fb2f317faac905a35a31aba409222e7707b9511f56992b6f7586cdc5d475dbbe82eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2a2038c4248000001080000c81006c02a402002104040002080611092000001c2020004840000050808001610000080202002004000003080801141014c02a402000084040007080000c41000002c2020020040400000000001210100108200004504000005080000c01010000000600000008000308000000001
  | 1 => 0x109100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 7, 0 => 0x2500c210f30e00d00930624400b2892000471850040c2040
  | 7, 1 => 0x58338e08a00208b0950ce2435113400944c3352082449083
  | 7, 2 => 0x840d70800832cb6421132cc10800008404200c6045c10c2
  | 7, 3 => 0x24a0892442493500000852443431db00200154409a396090
  | 7, 4 => 0x1900344255724258e09244959c25a09408200d088002249
  | 7, 5 => 0x4c244418421074a2c979d0000842c830024430c595097002
  | 7, 6 => 0x11425d24255224c00914e3010034003431420805d7302200
  | 7, 7 => 0x833005da30918224244c25709630508008b516042503209
  | 7, 8 => 0x824200970955d50039508925d
  | 8, 0 => 0x2540160022420805c92402c92402405d5242009249380445
  | 8, 1 => 0x90800822490000885c024c00801108924224300b24008d
  | 8, 2 => 0x2432402402440095c4240240009083240240083742016500
  | 8, 3 => 0x1d20200600c44d08208070901500225714c00908d441209
  | 8, 4 => 0x24008974040a24954024925500208938308051f24000e097
  | 8, 5 => 0x14220b04024b0a0003009587242140089309044003209
  | 8, 6 => 0xc901614224901404030200200e0000140c908900908425d
  | 8, 7 => 0x2410892492420002540090c30095423442ce009742000089
  | 8, 8 => 0x5422403800162405c92402c95c20091004401402424420c2
  | 8, 9 => 0xcb24008838220208400d0d10c030014900000050024d244
  | 8, 10 => 0x8930104958b00208254224d000000380240256080742095
  | 9, 0 => 0x9009000009009249000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 3 => checkCutEntry dom_115 roots_115 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 45 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 45 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_752 : ∀ i, 752 ≤ i → i < 765 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 752 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 765 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split z7_720 (range_split z7_736 z7_752))))))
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
private theorem z8_672 : ∀ i, 672 ≤ i → i < 684 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 672 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 684 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320))))) (range_split (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400))) (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496)))) (range_split (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576))) (range_split (range_split z8_592 (range_split z8_608 z8_624)) (range_split z8_640 (range_split z8_656 z8_672))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 45 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 45 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282265110274885937535727300618747904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113738__k11_aux

theorem PEqualNP.Outside.V_meta_113738__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282265110274885937535727300618747904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282265110274885937535727300618747904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113738__k11_aux.upper, PEqualNP.Outside.V_meta_113738__k11_aux.lower⟩
