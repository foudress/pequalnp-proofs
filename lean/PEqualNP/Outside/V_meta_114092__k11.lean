import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_114092__k11_aux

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
def goal_120 : Nat := 0xffffff00ff0000000000000000000000ffffff00ff0000000000000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xf8f8f8f8808080800000000000000000f8f8f8f8808080800000000000000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffff0f0c0c000000000000000000000fffff0f0c0c000000000000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffff0ff0000000000000000000000fffffff0ff0000000000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfff8fff8808080800000000000000000fff8fff8808080800000000000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffff8f8c0c080800000000000000000fffff8f8c0c080800000000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffff88ff0000000000000000000000ffffff88ff0000000000000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffff0ffc000000000000000000000fffffff0ffc000000000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffff8ffc080800000000000000000fffffff8ffc080800000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 88), (40, 104), (48, 112), (56, 120), (72, 88), (72, 104), (80, 88), (80, 112), (96, 104), (96, 112)]
def r1sG : List Nat := [24, 40, 48, 56, 72, 72, 80, 80, 96, 96]
def r2sG : List Nat := [88, 104, 112, 120, 88, 104, 88, 112, 104, 112]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [88271785846872]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808000000000808080800000004040000040400000404000004040002000200020002000200020002000201010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc38cd0eff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xebadd5efff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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

namespace S_103
def pairsG : List (Nat × Nat) := [(7, 71), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (67, 71), (67, 99), (68, 100), (69, 71), (69, 101), (70, 71), (70, 102), (96, 100), (97, 99), (97, 101), (98, 99), (98, 102)]
def r1sG : List Nat := [7, 35, 36, 37, 38, 39, 67, 67, 68, 69, 69, 70, 70, 96, 97, 97, 98, 98]
def r2sG : List Nat := [71, 99, 100, 101, 102, 103, 71, 99, 100, 71, 101, 71, 102, 100, 99, 101, 99, 102]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [106950111217508]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2dfee5e
  | 5, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc000000cc000000ccaa000000aa000000aa000000aaff00000000000000ff00000000f0000000f0000000f0000000f088000000880000008800000088ff000000ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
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
  | 0, 0 => 0xc63ccc6ebf80f81f3d0038fffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6bcdceebfd6fabf7d52b8fffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

namespace S_118
def pairsG : List (Nat × Nat) := [(22, 86), (36, 100), (38, 102), (48, 112), (50, 114), (52, 116), (54, 118), (68, 100), (70, 86), (70, 102), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116), (96, 100), (96, 112), (98, 102), (98, 114)]
def r1sG : List Nat := [22, 36, 38, 48, 50, 52, 54, 68, 70, 70, 80, 82, 82, 84, 84, 96, 96, 98, 98]
def r2sG : List Nat := [86, 100, 102, 112, 114, 116, 118, 100, 86, 102, 112, 86, 114, 86, 116, 100, 112, 102, 114]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [108054168629348, 108105506907248]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055005500000000aa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7807e0f8f218f9f0daafff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d6feafaf2baf9f1daafffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
    [(0x10101010101010101010101010101010, 96, 100)] (by decide +kernel) (by decide +kernel) low_120

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff00, 96, 104)] (by decide +kernel) (by decide +kernel) low_103

namespace S_119
def pairsG : List (Nat × Nat) := [(7, 71), (22, 86), (23, 87), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 118), (55, 119), (67, 71), (67, 99), (68, 100), (69, 71), (69, 101), (70, 71), (70, 86), (70, 102), (80, 112), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 116), (85, 87), (85, 117), (96, 100), (96, 112), (97, 99), (97, 101), (97, 113), (98, 99), (98, 102), (98, 114)]
def r1sG : List Nat := [7, 22, 23, 35, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55, 67, 67, 68, 69, 69, 70, 70, 70, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85, 96, 96, 97, 97, 97, 98, 98, 98]
def r2sG : List Nat := [71, 86, 87, 99, 100, 101, 102, 103, 112, 113, 114, 115, 116, 117, 118, 119, 71, 99, 100, 71, 101, 71, 86, 102, 112, 113, 86, 114, 87, 115, 86, 116, 87, 117, 100, 112, 99, 101, 113, 99, 102, 114]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [107019097305188, 77332520071254, 108054186248036, 107010290246768, 107010540921955]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 2
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xde97da831c7a4500
  | 6, 0 => 0xfee325e5f4c54830eda32f29d3ddc970b6e2ddb369251b484c026c32
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff0000000000000000f000f000f000f000f000f000f000f0cc00cc00cc00cc0000000000000000ff000000ff000000ff000000ff0000cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff000000000000000000000000f000f000f000f00000000000000000
  | 0, 1 => 0xf000f000f000f000f000f000f000f00000000ff00ff0000000000ff00ff0000000000000000ff00ff00ff00ffff00ff0000000000ff00ff00000000330033003300330033003300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x462155432105
  | 6, 0, 0 => 0x9432c7694327064632b76a946326946275646327169462876
  | 7, 0, 0 => 0x9463276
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
  | 0, 0 => 0xffffffc000003c0fcf0f7e00f38c000003ff00ff06e00f38f333c73321baaadff00000000003c0fc0000
  | 0, 1 => 0x3fc3f030f0800ffffc001c000000ffffff00003ffe07fc31c3330
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffd27d4fdf0f7e45f3af333e4bff40ff06e45f3af333cf3323baaadffaae5bffe127d4fdf0f7
  | 0, 1 => 0x2d82b020f0800551a4001c0000000000ffaae5bffe06e83143330
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf9aa1052e1bfe3c066c2c4d164980b295b711ee31c990bba14650098
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x4c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_103 roots_103 6 s ws hint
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 98, 99), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 97, 99)] (by decide +kernel) (by decide +kernel) low_120

namespace S_126
def pairsG : List (Nat × Nat) := [(22, 86), (24, 88), (26, 90), (28, 92), (30, 94), (36, 100), (38, 102), (40, 104), (42, 106), (44, 108), (46, 110), (48, 112), (50, 114), (52, 116), (54, 118), (56, 120), (58, 122), (60, 124), (62, 126), (68, 100), (70, 86), (70, 102), (72, 88), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116), (96, 100), (96, 104), (96, 112), (98, 102), (98, 106), (98, 114)]
def r1sG : List Nat := [22, 24, 26, 28, 30, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 68, 70, 70, 72, 72, 74, 74, 76, 76, 78, 78, 80, 80, 82, 82, 82, 84, 84, 84, 96, 96, 96, 98, 98, 98]
def r2sG : List Nat := [86, 88, 90, 92, 94, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 100, 86, 102, 88, 104, 90, 106, 92, 108, 94, 110, 88, 112, 86, 90, 114, 86, 92, 116, 100, 104, 112, 102, 106, 114]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [108105642039408, 108114298171492, 92687045913176, 108088562833512, 90496612459606]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x19862d16
  | 6, 0 => 0xef1d8f74ade52d5477c76deb5cca1e8f4d54fdfa4900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab55555554000000015555555400000002aaa80002aaa80002aaa80002aaa800055005500550055005500550055005500a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a111111111111111111111111111111112aaaaaaa80000000000000000000000055550000555500000000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa0000aaab5555555511111111555555551111111000000002aaaaaaa800000002aaaaaaad5555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x6432b86a6543865432986543281664328067654326
  | 7, 0, 0 => 0x6543286
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fffffc00007ffe003fc007f81f0003fc7879e0383c3e6679e0733355555fc00000000003fc0000000
  | 0, 1 => 0xfc03ff807e0fc73337fff503ffff8001fffffff80000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe4aaafffe093fd557f81f4927fc7879e2793c3e6679e0f33355555fe4aaafffe093fd557f81f
  | 0, 1 => 0x6c02aa807e0fefbbbffff501b5550001ffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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
  | 6 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfe916982
  | 6, 0 => 0xfb022fced37497c9d208be0ac9dcc0d1a2731a4e8afe4f4e47cb63083e6da2db3960d27e3134806914e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x2518a5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
def pairsG : List (Nat × Nat) := [(7, 71), (15, 79), (22, 86), (23, 87), (24, 88), (25, 89), (26, 90), (27, 91), (28, 92), (29, 93), (30, 94), (31, 95), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (40, 104), (41, 105), (42, 106), (43, 107), (44, 108), (45, 109), (46, 110), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 118), (55, 119), (56, 120), (57, 121), (58, 122), (59, 123), (60, 124), (61, 125), (62, 126), (63, 127), (67, 71), (67, 99), (68, 100), (69, 71), (69, 101), (70, 71), (70, 86), (70, 102), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (78, 79), (78, 94), (78, 110), (80, 88), (80, 112), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (96, 100), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113), (98, 99), (98, 102), (98, 106), (98, 114)]
def r1sG : List Nat := [7, 15, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 67, 68, 69, 69, 70, 70, 70, 72, 72, 73, 73, 74, 74, 75, 75, 75, 76, 76, 77, 77, 77, 78, 78, 78, 80, 80, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85, 96, 96, 96, 97, 97, 97, 97, 98, 98, 98, 98]
def r2sG : List Nat := [71, 79, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 71, 99, 100, 71, 101, 71, 86, 102, 88, 104, 89, 105, 90, 106, 79, 91, 107, 92, 108, 79, 93, 109, 79, 94, 110, 88, 112, 89, 113, 86, 90, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117, 100, 104, 112, 99, 101, 105, 113, 99, 102, 106, 114]
def mpG : Nat := 0x1fffffffffffffffffffffff
def pool6G : List Nat := [106976150313064, 86085680194631, 93794792331350, 107018998536304, 108075575371875, 93816604550215, 92687029070168, 107010540925027, 106984773015656, 108088411768676, 107010374981744, 91583239186520, 107019014399088, 107019098288228, 91583222409304, 93794758776918, 91583221883992, 105880798578532, 106984603347045, 106950244132964]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 14
  | 6 => 291
  | 7 => 1719
  | 8 => 852
  | 9 => 52
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf9cab044d9833317d4e7d1e1cc724405caa15282a25ad11e7c86172e6f77aa8d6c48d8d06b8fa5a435df7f80254325721ba378cd07facedd
  | 6, 0 => 0x3701c37135757cee34f2d1b2331658bc31a44da0318a8c01314fa3842faa63ac2e861d9b2d6230002c5aabf92a05f2d129a47855297b57b92974b4cc293d0a2a26b594be24df83f224d2b392232f8d6f2253f9b3222ae81c21b7d7221f8dc9211f2fcbcc1f293ee01ec74b2e1e71cf371e457b8b1e344ad11e0f05271a5272321968706918792c7c1596114a15375ec514ffec7a140c3e86123f87e111cc76e711bb65ea11775a6b1145bd3b1117e7910f984c700f5ff3fd0dfdc9e40d23991b0d1ef11c0c8712ea0c68f2af0c4eb5bb0c4eb0900b6ff06f0889c34e0813b34005694b7a04bbeb14047c4d1002ecfe0c01e21a6a01dc8ce200f178b600d2d8d6
  | 6, 1 => 0x738520e9721714f371fa85f271882c83700816366fef3e6e6fa5f1886f8ae2076f1c74b16dfb31fe6b391228680da6f066fe3d1e66e8ac0666e75a0e66c037386613bcfc658e7da96288e873622bb4b861431ec96021796a601dfd165d2f253f5c34ead859cf9bcf594311d45644200f55e796e654a6831d5135d96c50dda58d50bd70df507c2b1150202b604ef850754cc34d594c8e24dc4bcf75de4ab86ccc4ab079c74a219f004a1f2f2b486797c7480f9dc247c4e531454981f343d07c1443af043e439c3e184209c6dc414bd3604067eae440268a623fc6ff553daf0f993d1bc7993cc953333bcbb83a3a6b6c0d3a37923637e1ea7f373371703716e1e3
  | 6, 2 => 0xaf7705edae397018ac3c8ddbac174924ab90a10eaa580bb7a94180b4a847f885a831883ea7eeed23a75897c8a6fc1a61a6036eb7a492aff4a394177ca0a99db69f328e169ed8ac339e2b63309c5a85719a732f579a0b5c02999078c6997ad26a99259f9c968b2a6e93bb141d93987e8f91fa55c791f5f3b391d1c9579138003790ca55528f881c218d2891048cf978fa8cf41ef88cdb9e198c31bb008c270bcb87ce547d87a5bc798561a9c5850085268361ea6c814698cd813bd05b812efffb8126580f80b7ac927ff6089d7f54d1e87d1bd2cb7bea158a7b83a5337aa1c7f47a6d1b7e79678490789afcba7880efc67795239b7498eadd74474295741a191f
  | 6, 3 => 0xe3a6d338e3770be9e1bdf62ee0bf7b30e0530d16e01b3accdfbe36d5df4548b4deb151d5dda2e536dce04bcfdc32288edc1de7d7dbd7c590dac660e8da19c5fad9be76c0d9979490d9649b7cd8901d1fd81fdc06d6c967e7d57b893ed5480137d4f3571bd4ecb1fdd34e1743d25dc81ed12d4ba0d02bafa9ce0209f5cd9b62cbcd82e09fcd77f19fcc4b8ad7cb78c11aca66455bca594855c85f4d03c639a8ebc609ebbfc5299855c4f72b7ec405e489c39f0062c11ed75ac11182b6bfe084e4bfd9aa54beb40c8ebc6288e4bab34785b8d20883b8278669b798594bb742ad9fb6ca3547b58431c9b50012d4b4f82930b407da94b2536edab1c02771b06b4fc2
  | 6, 4 => 0xff3a5160ff0c239efef78ec2fcbf25b1fb56db0dfb524c77f9c7d885f88cdbcff87b6af0f80d8dd6f76dc8cff490ecd5f3c2d767f2d7fa7ff2a337e0f23d5789f21e6accf0e6f879f0dd1021f0acb0bbf01dc986efdad27eedc2e2c2eb6898c8eb4583c6eb172099ead6ecdde984dd6de966ff41e8dffbfae7fc2b50e7aaaf5ae7474499e5913ff3e3a740f4
  | 7, 0 => 0x9acd69f09928d3a0908571508ff05a508b20ca8089e00ac089a90f10898c72f087b95a00877477e07f0224907dbd09907b3f6a50797afc70752c67507196ca106eb86ba06e6a5af069ee059067fba65061fa53005fab79005dba75105d95f5205d54973059c0ea30586fd35052a474c04f7dfb104c274a204b9e5b404b838b30464f8ec045ad592044817e3042c983f0402e11603d1490503ac647f039fdf87037b898703688d6503652a72034602490337215b02f4c54a02ebf61a02cb65c602a5da07029d95b7023627df0232ae4b02222637021f215801db182601d9bbc60154bd7f01520e14014b17eb010daddf00dcd76100bd337000438601002483ea
  | 7, 1 => 0x12f0f52612e3be4f12b0971f12a6342412a578e81288ee5b124b489e124a94ac12373fbc1203245a11e6694a11dcad8f11a7f589119b4df51153214a11113fdd110d86001100ace410fe772e10e9707210e0ad5910c2f5051094c656109319551092fa65106f59aa10315fad0ffd77280fa78e8c0fa412380f9d2b490f5e5ebb0f4dab8f0f3775340f2ad1fc0ee0f71e0e9ae28d0e18e35e0e150fb00de000ba0dba13390d95e8dd0d65691d0d46f84d0cfb183d0cb97af80c902a490c8712ea0c5d80320bf9b96f0bc4e2d70bbafffa0b66c6c60b4468b70b37ca880b0c56a20ab1d04f0a5460ed0a3ba75e0a35e04f0a1830860a16031a0a03363809ff173d
  | 7, 2 => 0x1bbca6341aefe2661ac96d751abf274a1abab8251a8af6b41a6b8b5c1a4d179d1a35a33b19bff79919832d151910df2a190d62d61901ba8618a26eed1881bb0a1874ded0184dc4d11835b12f182d10ee1823ad11180d0108179f56e017403a4b172e6aad170ddaac1706d02816aed34e169983571686e597166ec12816672ff0166030cc1641208d162c3c55162b3f271626f008161db57d15eb2b8c15e1007b15cf7b8815c9631715622a0e1557faf4153fddbe152e33751524509814e9bf2214e5f05114ba8064149703f3149189b614806237147ae8ee1462840b13db80c413cca60e138e48961385109f137d159a13525e14134d365e13208772130d36ff
  | 7, 3 => 0x2604191425f6fac725c49196259806bc256d331d251ff9a02514ff3e24f06dd12490f636246cacb82457c973242877e824115f1d23daaaca23cd57b723ad2b28239e6b4b237f6d08232faa2622cbbd5722296db42220601b21e5623521b89a8621809b14214ee9ae2119934a20d7c66920c57e8d20b3d18120b16fa020ae5540204a2fe52042ab81200418631fee36bd1fd811c61fcdfbc71fb2c0db1e777df81e6bce7c1e5688dc1e502afe1e374ddd1df8bd821db97ebd1d2196c81d18c2e81d172a851cf51ab41ceaccc41cd19f961caf01861c92a7e71c71e4881c60ea6b1c5f6c3a1c58d3871c2eb61e1c1b4f211c0c404f1bfc3ee21bf5e1041be5404a
  | 7, 4 => 0x2ea2529b2e6adfe22e3d73472e2d98992e19ffef2dfeff862de8c92b2dd03e132dcef4e22d920e5c2d8cad8e2d66fa502d3b36c72cc663a72c4f9a012c0bc31d2bf013192bef5f272bbf38c12bba257a2ba56a5f2b895bc02b6bd6b12b57f9062b03cfe62ae9ebb22adb17f52acc7b582a23497e29e3487529dbb78d29d1ce7f29ce02d52988a494296451fd2931c02929118cb728e7344628c747de28b48a2f28a985ec28911fea28897b272871f9f62823bbeb280700db28064ce927ecf72127daf619278b7ca52773b8db2763609f27478c6927240e7a2718bc64270a080326e3691a26c41248267a268c2665a623265d7657263cde682634f4c42608a2b8
  | 7, 5 => 0x3852705d381e1c9037e525f137b76ed937a11a72377e35a03754699f374a3a853730aaf536c2c61036ae2358367e9fd236630e693652973f3633f712361da6be35d09aec35a094a83589b404357a787a35775030352a87163524f82635001e8d34f5a8ff34dbcbf634a2d6b03497b879347ab70e343c79b933444f0032dbb00332bf066232b0d2f1328705e7328558e6328181fc328060c9327dfa05327a358732348153322bb6ad322aa14b322685853212c75c31d1db69318250eb311d507830fd7c3030fc9c9530ea050630e893b330e1c60f30be6335308d1bf3300855542fbed9f72fa77c282f9746aa2f4f3ae72f3605002edfd7012ec8403a2ec3067e
  | 7, 6 => 0x428bfec14286ca784266915441c1df4a41929f43417fc09441473f4b40bdba3d40bd809d406d017d406732c93fe461e13fc23a413f939def3f66c3a93f61959f3ec3df273e9267dd3e7ea2cb3e5784fc3e5329fc3e47ef593e0d8eb23e0109173dfe7fe03df1af803dda1b743d96ae563d8a41553d3c642d3d3953f53cc832203cc7fb223cc6851f3cacf7b63c766e513c763adf3c4500a13c1480e13bce382f3bbfd1513baa8bb13b8dcaae3b8a2cb03b362aae3b3596cf3b30234f3af7f12a3aad92d93a73fa9b3a6dfa2b3a1f507f3a15bdcf3a12801f39f0b0df39ab11f439a480be3976a0a9395041b73904278738fba28e38e8bcf238b4604b38a112df
  | 7, 7 => 0x4b5bdbda4b56918e4afb42544ae0b0634ad973d74ac5b9a74abd17144ab9876f4aa6c9c04aa582d64aa167104a94580e4a77870c49c38200499efa2a49920400498c6bec495ca79a4955a030494a500e493db084493c11254937278048fc479448ce6b2848a5566748a0f85a48977e174884a17c484b38dc48471d16483fac19480faa5d47ea3dfe47c2e0ae47bc7a9a479248a7472b46ac4723f6944723bd6147025da046d50fe246cafe8146b854d2468335c7464e6ea4464570ed46250cd245cebaee4598f8e745553f884552fee7454df6fc44f1bd3d449b8f3e44607cb8446036eb445e0ad84426981f43dd4b39434e2aa44341293f42e5da0542bac3de
  | 7, 8 => 0x54e40c8854a6128b5473c18d547039965455a115545125c35418c5165410e65d54101a5e53fe502253da855c53c41afa53b74a9a53b5266e538636f9532bc6d552eedc2652e892b352dad34452b0a2c652ab4345528d876d5270df81526598325235187251bceae651b11988515f63465156c23f513cafa5510d252c50cf77df5094922c507acdc3502fb2d850216f3b4ff13f174fdb08bc4fce385c4fbafee44f9b58fd4f56601e4eddeff44ed921a54ec9c2a14eb8a3384ea4752f4e8b8b504e5062214e08ec434dd8066a4db178524daf738d4d9065bf4d745a754d4a38974cdeec904cd089404cafc42b4caa79dd4c83a5fa4ba432784b9ba3ea4b5d828f
  | 7, 9 => 0x5e087dba5e0547335e0501665dfd2e695ddd22a35ddd122b5dce0d965d8215b45d448e255d3864b65cd237385ca43d9c5c9fd26a5c7f55d75c6f06355c6039bc5c4483305bff5dc45beaa7ec5bd7019d5bc1c96e5bb8ca865b71ce475b2f385c5b1e81915aba0e3c5aa5e8765a9e76eb5a49cccf5a3f1ea55a25d2055a1c34f55a1bef285a04736659fde2ca59e6eac659aaf6c459990376598bd127597b931c596704bc595a8fb559571cb4593190ac5922ea8658fc3f3e5821f3d6580195ae57d5f0835744d1d6571ac8f056cf2e8f56ce0b8756b389355676f0ec566cf69f55e5f96d55c1e82855ab7c245584b287557df27e55732a0c5542dcad54ef0643
  | 7, 10 => 0x6900398868f7369c68c74f7368aa9463685aea506821de0668174c6367dfa94067cd33ea678cc44f67828600670e1cb866fc8cd366f00f7066e9484066b9bbb666b227d966a7d9e96681a9d266504a69662d4d646609230866028f3c65f834e665a24d6f6548fcf3653a98bc652db7966526cf0a65148ae76501af0364cfb05664c9200f647e3e52641f140363fa580763d7187c630f3999630a18df6289c89c6287fa8d6236c44d622ef63a6219dbb561c4ca0961b2090b615feab56134f11b612b78a9612176f460c1455560b4ef9f6080f32d606914b1600897565fe289355fbf91bb5f57bf115f19dd415efdb0f25ef2d4775ec9502f5ea340ce5e84028c
  | 7, 11 => 0x708c04e0707fc9aa707dcae1705d82bc703d20ac702ed858702d52ec700816367005c00d6fe18a426fb99b076f9c2aad6f669a066f4287fe6f0d31046edb41df6ed9ebf36ed12c216e94f23d6e93a4626e57fb536e43f5286e42b5b36e295eb96e0351376de78ef06ddd217a6dd665b26db22c1b6d5cf94d6d069cc06cf2899a6ce793366caf56a56ca2f2a26c93a6a16c895a616c30ddd46bf5dc346be08eaa6b93c19d6b9178b06b7eab7d6b7c236d6b4c735a6b34f9f16b12ba756b04a4196b03f0276ac6aa1c6abfb9166a9942516a91573a6a8fa54c6a395ca76a3944746a24b61069e49a5869e10c5869b5203f694a596a6937a9b769201678691d863d
  | 7, 12 => 0x79dacc4079bc33b47974d16b795538f879507ed47929a61479269ed078fa934d78d5104f78cfeaa478c5d11c78af36c1789757187887574278804a3378756459786ac26e77f5cd5477d838fe77808246776d562d7756b3d077353d2376f2570576df0f2476beb58676a18abe7664c19b76382ba3761b0032760bd12475e24ff775d3217675b65fd375ae762f755e06ef75517b8274fa376274c34c0c746eb0957468dbe873a2ad457372886073631c91731958767318b350730c334173087bac72cc7d5d729fed6872226be5721be5d972045d5271ee1d667199e6aa718d988e71809d01713b16857116ec2970e66c6970da39ce70bf0e7c709b34bc708f8134
  | 7, 13 => 0x8266625e82649a2082483f678211b84281fef43381e0c7fa81aa4a1781a629c48159c9f0813c9f3180b06233809cbf918096d1e38094519480761e00806bd0108059dc058056f254803f58177ffa9d427f87c46d7f6643967f0d5c5f7ebd748f7ea82eef7e8f65687e781aa07e4275977e1cc0b37e0913087ddce77d7dd76e347dc3de7e7dbea5f77da3ab0a7d78da657d475ee27d2177ed7d1f84c27d16a8c67caee35a7c8e66227c6de0167c4de4f57c315e367bf5e21c7bd92a577bd4fcb57ba719f27b7562417b7453dc7b6994847b4e4f277b2246947b205a2c7af0fce87ae2c92f7ad043247a9ebdb07a9af9cf7a939a467a45d0be79f3d53f79f31e18
  | 7, 14 => 0x8df27ec08dde53a18dc931fe8db185918d8aaee08d5841f38d32f1478d2891048d2739828d126c0d8d0962348cd53edd8cb45ef78cb4192a8c0003358bd500f68b34b7658a99bfb08a4515948a344baf89d827e989b5f8108977fe138973e9a48951777288eecc6488dc4f8288d4e9c98850a225883f3445880cee8687ef607b87cb400587c172648799327c875bae168746381b87243b5d86d2dcde868ac88b86815118864f6fe98647bd1d8645f25585c8c0fd85b558cd85ad787d85a16367858b455484b54a5f84a2c00d84a2a973847892e48466bb7884634d448462995283ae5f9e836fb2f68327345182f8a7a782b425ff827332be82729e0282688dbc
  | 7, 15 => 0x966c1a7096673857965f42d89631d63d96319dc4957fab219575994b94b35c5a9441725a94110405940e256a93fd66db93e5cbe993c3a2ab939971f6938c263b937a1b1d936ef88f932d561693092bba9303171f92d8abfa92d2610392cbdb9a92addc809254013c91fdc2eb91fa55c791f0baef91efb2f691e6006d91d10b0191bb27d091a2186d91a1805b919a97cf91945fd99162d22f9151415f913fc5b29113a2ba910f41c690fc68cc90fb7e4b90faa97290f0952e90a411af9099e295902e9d638fd08eb88fae9acb8f9568fc8f7be49c8f7116658f7062738f4736618f0d1f5a8eef412e8edc8e0a8ebddac68e999fa78e7b99f28e6aeefe8e4d7ea4
  | 7, 16 => 0x9f73db939f4f3b7b9f3b1ca49f2dd7079ef5815a9ef1634f9ee672889ebae6bd9e90a2069e80a5b39e5a14da9e522e459e3c8ef89e1e2fe69e0e98239de821ad9d6834e89d19d8339d1992669d1299bd9cda10aa9ca0039b9c96a6b49c1b8ba89c1267809c115c8e9bab27c59b8fb2109b5f65ce9b42be659aff38ec9ae143e99aa176529a79d5be9a74c3bf9a71029c9a5d01ff9a552cae9a3f7dfe9a2abe629a1ae87b99ffa31e99f2fabf99d39a8b99a96ef69998b0969969f8b99964da9a9907b8ee98f6b6c898d629059893ca4f9886f9ef987b95bc9857012c983c5c47981f8bc4981c1dba98138737975d36c2974c7aef9709c67596ec295d96bb7341
  | 7, 17 => 0xab6a3da4ab5dfb1eab392a54ab1e6490ab00c198aa85986baa5056b2a9efc862a9e43a3ca9cc75e1a9c19100a9b0b1b9a97f5ae8a966df96a94deda7a940e727a92ab0cca92903cba881cff4a84fa4dfa84b7043a816a15ca7bb624ba793a2f8a76b286fa7501816a7466edca73cfccca736a0baa736751fa5f12649a5ecd2b1a500c3e0a45d8df3a4291be7a40ceea2a3f671d0a3ea7307a38b0130a32a8da4a31ddd0da31db9b4a317f3aca314a13ba2feb719a2d4f688a2d4b0bba2a54840a279b444a2685d91a25e0fa1a1d88848a1d49452a1bba7cca1af4b50a1588327a14e09a6a0f7dba7a0ba5741a0a291f7a082e488a03607f49ffe549f9ffb5299
  | 7, 18 => 0xb3d7dd0cb37d6ce8b363f10bb34380f0b32dd002b30c7f63b3089873b2df2d80b2b73e45b2754e97b25f9167b24ac5edb1da3ee7b1d6f7a8b1935d20b184c04bb16355f6b162a204b117a580b0fcf396b0ad722cb05d2e8fb0554188b03fbe35b0040d53afdf39f1afa095e0af7c2f46af6debc9af5c0aa0af36190aaf2f93d3af24759caf060a18aed92be9aeac7f4fae996afaae46bcf3ae322b3fae1cc239adf88a58adf81484adbfe1a6ad686d26ad13c30aad121609acbd1471ac8bff41ac65e7a8ac5bd2c7ac564c50ac523555ac3e8436ac375525ac2c6002ac2a84c5ac2a7b54ac1afb15ac05a4c8abc3169aaba837a1aba36734aba17a17ab90ada9
  | 7, 19 => 0xbd9e58f2bd67066dbd26e0acbd0920ddbcf1787dbce80808bcd86f7ebcbe8b6abcb499b3bc0d280cbbf1e2afbbed455bbbe8989fbbe2090bbbc864ccbbc5da1cbbc3745abb30c93fbacbf2a2ba80ea6eba7e2584ba50a5e2ba0ae387b951b987b9509c4ab94cd0e8b948e646b9388b3db9375b9fb8ec665fb8e36373b8dfe71fb8d20883b8d0c4b4b8a17599b89a4bd5b88eb957b88b3d03b84bc6d0b82415ceb81bab46b7b5fe2fb7ad1ebbb7a1f54db739b4d9b6d0dfbbb6a0808bb678815eb6783b91b6717681b60e8ab9b5f54fdfb5e91c9cb55bb435b500b7beb4f6d4e1b4b86120b4b13997b4ac0da2b4a22ac5b48a66c7b44640cdb4098ec8b4011ceb
  | 7, 20 => 0xc61e73d1c5fd51b4c5e34eb1c5ce7ccec56bbaf4c56630fac55a2346c5464492c53386e3c5321e52c526a1a9c51ee278c515e0e9c506e0ccc4ce538dc4a27a40c47e3942c47709d4c4552337c3fafc31c3ede37cc3ec82f8c3e25d53c3cac7d9c3a65215c38904b7c363cf3dc3418c63c3246cf4c313fc70c304c84fc2ac96d2c2aac395c29cc184c292d9e1c248e519c216f783c1fa3c73c1864a7fc18604b2c17e92afc1609695c15d3254c14a74a5c1417b0cc1322c55c10ff2eac1031900c0c99b53c0ad224fc057b4e0c049af93bfd37632bf9ff279bf9f4a40bf96f89dbf6b8354bf55ebf3bf16cc31be3316a8bdcde662bdc78934bdbc371ebda6d551
  | 7, 21 => 0xd038fc84d01640fcd0100f4bcfeac9e9cf8e34becf407144cf03fb04cf007eb0cefcf6b9cec838b8ceaf5402ce85770ace7c4248ce4e1258ce143b7dcdf7e459cdc71827cdb60cafcd8e717ccd886acdcd82ed3acd7b9949cd71b66ccd679067cd3d5fe9cd368637cd2dcdf1ccb0237dcc9c318dcc88d239cc669e25cc620c76cc3dd6abcc2d2ebecc15e770cb82671bcb214f4fcb176c72cb03894ccadd409ecabc6ffbca67c5dfca66c02bca4884d2c9cd72f1c992870bc945605bc8ee95c2c8ca003fc8c84686c8b64216c8af9a56c8958e33c8851d53c8673e74c84f59bdc83e3575c7d6f5bac780eba3c76058dbc7383d11c6f30371c694e9fcc675d919
  | 7, 22 => 0xdb60e298daa84752da1b93c2d9e84218d9c529f5d9baf25ad99397fcd969bdaed92f797bd8ca2c7fd8c31f4cd8b3a6c1d8444f58d83a5d53d8233b4ed800ca4ad7e9df34d7b762f6d7a57b10d76134f7d74b9fccd72c8f8dd72631afd723b091d71006a7d6ecf6dfd66a4724d654ba97d64c5e49d63718a9d6193a7dd606e056d600ba5dd5d00441d582a74bd544ecead528d267d5221d85d511be73d4ac1b9bd4820b5bd460756dd45cea96d43d057ed42dbc0fd40d082cd3dcceafd3c7b23dd3bef083d3628d8ed3437d4fd2c617f7d275bea4d22da76ad202a09cd1ccf4d1d168923cd15e44fed15ac8aad0f9b3c2d0af28cfd0563805d04e8caed045cd86
  | 7, 23 => 0xe441dd62e3d9d697e3c0d0a5e3aa4360e3788a10e3784443e35b2566e3540c96e3375186e2f55891e2a785dae2a40986e29433f2e293de15e23e7474e23a58aee22c6feae2225662e200fd49e1dce7c6e18e4544e169774de15be786e144e1cae13de105e1233439e106372ce0f59938e0dd078ce0a04c60e0860f6ce03b946ae02fe6a6e02ea024e01c9ac7dfc005fcdf9914e2df48d121df281c36df0f2d53deea97d0deda4799debaf748deb3187cde514670de50faa1de495e59de096a95dddeab97dd7ee344dd7acd79dd6ea5dadd455094dd3d3700dcc11cffdc75ddbcdc68b887dc198727dc185a64dbef145fdbc2dacedbc12dcddbb49797db620d20
  | 7, 24 => 0xedb5ee6dedb54efbedb4ffc6edb1d2a7ed853575ed784389ecf5c8ddecdbce4beccc383cecb0f16cec7cfe26ec6d1331ec28540aec26a709ec1a5c24ec1a55b1eb4dbf57eb49fdd7eb477ce2eb12ade9eb0a8804eac73b67eac536a7eabc3fd0eab89a10ea87cdc4ea7e5a58ea5ac554ea4dbb54ea2c7e8aea0dd1fae9f35729e9d2a346e9cd6afbe9c8c069e9b7be9ee984dd6de96eb876e95de944e8e546cfe88de3d0e8439837e83f33b2e7ffb40ee7ed8c62e7d186bee7cb4202e7bf7392e73c13c8e73a54c7e716cb7ce694b9d1e676e192e63a5bb8e603d098e5e99108e5e8cc9de5d3c32de5abbc3ae5aa2dc2e5661d35e5272d10e4d0d922e48b1455
  | 7, 25 => 0xf7fd7f57f7f624edf7f4781ff7c4f1aef7aedcd5f7ae3510f79fce03f766e720f6cd4f05f6c177d0f6be1b59f6b5523af6a6a6fdf698a31df665e77af66241cdf6598d22f6316362f5ff47bdf5f49226f5ef30d3f5e99d22f554cd1ff53c2b1cf523895df51b9b1bf4f61812f4b52652f494a606f4809262f47c8197f469caf3f41548bef3ff4328f3f11e62f3e29ea7f3c522d2f38df48bf35ad1cdf342bbfbf2cf0fadf2c866d9f2917517f28e22a6f27cd53cf270447af264f621f26323a3f1ee5b8bf1e3725ff1e1c55ef180fe26f0f5b7c2f0b3f493f008d9a9effe0a6fef5f6388ef48a8e2ef2ead6cef189e53eec41471ee5ea42fee0badebedbf1e98
  | 7, 26 => 0xffe836c7ffc39132ffa8cb86ff8e5b83ff68985bff2f7691ff0e5f39fec558c0fe8323fafe70aea4fe499c0dfe204b9ffe0a99f5fdc0814afdac0e7dfd631356fd5aec58fcffefe1fcead502fc792c06fc6db308fc5978d2fc2ab10dfc16a82bfc09642efbde1376fb9fd784fb76441dfb44f4a7fb21b90cfaecee6ffaa82b37faa106b5faa06856fa9dd2c1fa6d2ca9fa4ff806fa3c768dfa368ee9f9dc1ec5f9b2cd53f97bbcf7f94afaa9f93ddf5df92d13fef92c632df928661ef916dda3f915f022f90b2011f900f0f7f8d869e2f8cce7b9f8b68fc1f8534844
  | 8, 0 => 0x13741cbf136e7e0313525e1413172ba712afea60127e084312125046120d0f3e12034bf411aa665d1173bdde1149201a1134d98b10cf47f7105fae6e100673930ff72b020fd78a7a0f5b4b4d0f4b63b70f43a3cf0ebf39420dadfa5a0d8df5e50cd5cba30c5d09e50c51f0e90c3965cf0bfe0a830b8bc3500b66c6c60b0c56a20b0609310ab35a530a7b81a90a79ceff0a6e173a0a4627ff0a2c156509c00ece09ba04ca098434f4090539cd084ce464072f7f9a06f85203068504fc0632ec6404f8aa72048b09aa039fa6b50337215b0335e21d02c61e3b02b2e7c002b1b26b029f3d0302073845019e540101203cb500dcd76100c2c4c70028e6e600274461
  | 8, 1 => 0x25b09a142592bbe82591e64625050bbd247c3e7f24582c84242898c823d66c0122cbe4a5224ab55922406769213adaef20e76f1520d7c66920d53b2f20d44a15209f67772073dbac1f6c42e51f598dcd1f1de2f31df557b81de9b2d51dca0a4a1d29cf891cf51ab41ceb37d71bfa5e071b7a5e6c1b2c93f61afe2ed51ac0a6871ab26ac11a69146e1a19358c19d9378519adf713198c707319629407190c087619056fde18f6971718d249fc188416221849a47e17beeb92179e925316fa6d0e15ecdf7b15c9f8f4155cd01c1527ed7e1526407d14e4c6381480623714675938143b447a13f2b34813e213d413e03d4013b9b29913b6b7da139e092c1398ef50
  | 8, 2 => 0x36703f893670394336650291362d840b360b2631351f28e73517af4534f241283415ef49340a2dc333fa8a6f33ec113e3380ffa732b0d2f1321af59831f8b324316461b0313616a930f8a76830ef0df930e2f8b830be63352efb36e42efa42272ee480802ecb0af82e8161812df04a142de250752dc2dfc42d9c2f0a2d85324f2d5eedfb2ca599e42c75d4d22c6d94d32c54b4db2bef5f272b7606152b61d0852b1fd4852ae1f8ba2adb030f2a4383fa2a23fcd82a134ad929cf964b292cd5a028f77bf628d33cda286ba29d285ea28a28501ec7283e128927fb74ab27b71d74279ef9052770017727335ae82629e4ba2617efd52603f20d25ece7b725eb3ab6
  | 8, 3 => 0x48262bfc47aa8650479eb2bf4747e7a84729fcca46a7880d467d24f34674aa7a460f732745d30e8d45c7f05645c4a49d4553225e454ab35b451cc42c451c491b44a1f912449bf73f4464ac9d443d19be440be7e043cfec7243b73dc443b590c34340ea8c431145a4428f5504423aaae84210a9cf41dca50e41a7931141a5e610416b83fa4129e34b4123d2d440cb005240bb7374404bf199400668274005044c3fb6052e3f6bf1183ea9d6383e70b6583db6d5af3ceb48163c5b53ff3bef7fd43b6203c23b20111c3ac240543ac0c3fa3ab9038339d3396239c157c739a40a0839a231d3394fb8b4391d2efe38b5980338066d96379bce5137839df33758d8c1
  | 8, 4 => 0x5d7a22bc5d5a6afc5d2578a05d220a4f5d16d8ca5cf92bd15cd9d4965c99a7b05c86c96b5c2d31435c09abb45bd7019d5b5f44915b104e755b0a368f5abc8ed05aaf22835a85d80d5a5db14f5a3189ca5a2c7f7159ae26245975dd8458afec9558627f1a57b36da457273c375709eed656dea97556bc14ea561f193b5471611c52f4ce4052c7434052b0a2c652993f32528778155214412e4ff417044fd860234f8361d94f47666b4f3dc68f4f2eb7bd4f23b3f54ef8d9b44ee79c974ece85e74d8b8bdc4d1f0d0a4c976bcf4beff0934ba432784b7de2204b4f885c4b1f15314ae9bb874a3e124249d14abc4982a83a48c49ed04884a17c487a7262485d3356
  | 8, 5 => 0x739aba4d72f0848b709f29e06ffb47d66fed42076e99fac66def1a866ddf9bf86dd00a476dc9ac696d7021b16d58edfc6d0443e06ccba2d86c53776b6c3fb0cc6c2af9786b70b38d6b6945db6ab6de616aad1ab56a9e97986990f250698745fb6905f1de67fe436467c38335679d2e7c66b9bbb66633c4bb65a3f96a65a071736548fcf365386bc565141a55650d018564f452d7648b31c7641f1403640b0b2163ce40ab62e4a82462e151656256236e61f8a7b861c4ca0961aab76f619d587e615feab561437d3a612176f46119ebcc610b409960de9ed75ffebdc45fe8db155fbbd8765f09e6af5ee1b02f5ec4e5225e7a70745e76f40d5e46c38d5e10b92b
  | 8, 6 => 0x80f8674380bf2f298096d1e380761e00805cdfa18059a2527faddb687f4e6f717f4caa8d7f1449e07ee8f9c37eb1fcf27e439ce07e29734e7dc3de7e7dbe67387d8efbe07caee35a7cacc4a47bf5a68f7be7163e7b6994847b4f81ea7b34b1e67b0410d47ae5581c7a915ed17a7d51517a4dbe1a7a4a86af79f7875079eed83c79eac4a479dacc40796de2c77947844078ddd36878bbf1df789c2ad6781bbe8877a9b5ef7780824677666fac7761408c7719b25a7703944876f5200b768099a4760a403575f5044775d9148e75ae762f75a3384475846a727546e97a74b982d17433b9e77432ac4a74202eff73f2d57473effae773e2a59b73d6544573c806ee
  | 8, 7 => 0x93ef512a93bc194993a36a9b931d62d092e0a5cc92b76c1d925f47ca924c0e449193bfe8916cbbed90f3b9b0904481bd9016997d90063eec8ff294fe8fe15a178fd5b8278f9deae28f7e85b78f7d2c1b8f0d1f5a8e53f6198e51afca8d9263128d8d8c8c8d3fc2168d0962348ca131358ca08ee28bf9ac1f8bf8ef468bd5dd3d8b46ae338b240d1c8af104c38abc432d8a31c07589bf6639896abc1d891d8b73890870db887d9a7e879fc4ff878f7c00873ff224873e4523873abcfc873a7812869920c38679d8ee863e8dca85f541f485d3cf8785ac8cf984c7ef0684a4eb0984554d618379858d8335bccb8319792382bdd06b82b4986e82912c5381ae02be
  | 8, 8 => 0xa7451c10a7325707a6cad64ca6762c30a6478cf2a6132c8fa53e5d47a4df6420a4bc5e18a46ebd41a45d8df3a4396397a408e3d7a3a5a005a34944c9a32a8da4a2dc573ea2bcd0bba2856c09a2685d91a23a47c4a230c1eda22ad984a1227608a0996627a0580e3aa01ea3699fdffdca9fabd1cf9f9d36f59f7083209e7fde839e57715f9d7dd3be9d74f3089d5b548d9d4346a79c702a6a9c35912b9b6022589af4a6149ad012f99ac5a49b9a74c3bf9a24df759a1f04419a1ae87b99f3538199e605dd995f26dd99563c299953801d98e75f9c98d6290598a02c339856c76d973ed5bb971d1063971b78fa9631d63d960e6f8095aafc0f946db52f9462b9ff
  | 8, 9 => 0xbc0d280cbbd8456ebb314856bb004d94ba926bc4ba7e2584ba6412eaba5dd02cba193071b9dbbcf5b9b6b765b917cd8fb8c3dad5b8a6039ab82415ceb7f3667ab7304f88b6e81122b6b9fdb8b6ad522db43e4dd5b3a73663b398956eb38388a0b3491b5db2fefee4b2eae545b288bb04b270e6dfb1e4d48fb1c7f7b8b1b9b89cb1b2272ab1935d20b1902a73b1835a13b12b8a76b0ba412eafe6373aafb0dd90ae42d19aacfa78fdace34454ac857047ac72f642ac6a2aeaac36fad4abd1ae2faba938e9aba72f48ab5143c1ab18fe74aaf8f363aaab0016aa83b7faaa0ea173a9fe99aea9dcb0daa9c4022ca9a9ef92a89c5e09a87d0737a86d7689a7b45779
  | 8, 10 => 0xce21b05ace092ae1ce077de0cdfdc547cd996ed9cd8669b3cd75390ecd3d5fe9cc9d3fa7cc498e70cc1e29fccb9ed109cb0bf4d2caada87dcaa8a944ca6f605dca5fb61ac95ae30ec9544dabc93813c2c8ca003fc88e04d1c8755623c8056c20c78ef939c705df31c6b13515c665ab70c5abd254c57678aac56e85b2c4fea445c4c3a943c473b8cdc41d1915c4068671c35c2706c2938dd3c292d9e1c2797b39c267a10bc24a4dcbc249bed2c22f99e2c2054b3fc1c7c6d9c18d666cc188a4c0c16ff612c162c2b1c1162fb5c0ded9e4c01f313fc004294ebf45b7d7be9151c1bdbc371ebda79e73bd678d02bd29a123bceb6dddbcd86f7ebca76cc7bc9a7581
  | 8, 11 => 0xe3e7eb29e3db6be9e3ba066ae1693461e15a8946e144e1cae11b01c6e0839152dffc3c88dfdbee33df80c0bcdf7e4a35df6958f2df333469df281c36deea97d0ded08536deb32517de2301cdddcd7784dd2676c2dc73032bdbfc84aadba8f6f6db9cc1d4db6181a4db34880bdb1011a3dadfddefda67937ed980a4dad92f797bd909a4cbd863f1f0d8233b4ed76b586dd7575791d744e4e4d72c1efbd702bf77d64c5e49d63718a9d6069045d5e16ecbd56e1b5dd4f48d21d4289873d4029aa7d3dcceafd3c2bc15d303e22ad2ef3c3dd271b2e9d22da76ad134612bd08ef8b3d0198869d01640fccfe6e6c3cf7e006acf1e1ca8cee4c0d7cecdbb2dce791111
  | 8, 12 => 0xf7c4f1aef7705476f5fca222f5d284e5f5b7f4c5f589f083f4eb2b32f4e5aef1f4afca68f4a8c1edf4a87c20f45aea18f43ab31cf425906ef3af6996f2d80fa1f2becd6af2b86089f2a3282df28e22a6f2301733f1b3c92ff16dda4df1551f9cf0ca0198f0c94cbff02010b5f00a7f76efa70086ef8f5aa1ef56e089ef463ff4eef680fbee5c5056ee43f5cfed4cb68ced235708ec628b55ec49cb77ec02065ceb9a0147eabc3fd0ea804462ea6795b4ea5ac554e9f35729e9ece1f0e955a311e9310227e857eb01e7b46f4be7a23e5ee7489cb8e6c9add1e6b6c017e646e807e60659a2e59728e6e56d3d5be548998ee5439b84e5427ecae4fa4eb6e4ee52be
  | 8, 13 => 0xffa59132ff8781e4fe2600bafe1aa226fe120a71fe02d276fd8f0165fcfd74c7fbec77adfbd7cab9fbb805a1fbb7c077fba678c4fb21b90cfa3b72c5f9499722f891dd94f8213c27f7e6f7f4f7e43a7d
  | 9, 0 => 0xfbec77adfbb07c3ffb97cd91f98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c2f82f95be137c31b777c4cfb398956eac905a35ac004ad6aa83b7faaa179779a11191f4904481bd85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e5c19f36452b0a2c64d8b8bdc475dbbe84328eb013f2081f13dd5d1c136c21e2330be63352efa42272a92cbe425b09a14227957f719d9378514675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff000000000000000000cccc8888cccc88880000000000000000ff00ff00ff00ff00ff00ff00ff00ff00cccc8888cccc88888888888888888888ffffffff000000000000000000000000ffff0000ffff00000000000000000000f0f0f0f0f0f0f0f00000000000000000
  | 0, 1 => 0xffffffffffff00000000000000000000cccccccccccccccc0000000000000000ffffffffffff0000ffffffffffff0000ffffffffc0c0c0c0ffffffffc0c0c0c0fffff0f0fffff0f0fffff0f0fffff0f088888888888888888888888888888888ffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xffff8888ffff8888ffff8888ffff8888ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0cccc8888cccc8888cccc8888cccc8888cccc8888cccc8888cccc0000cccc0000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaa0000000000000000ffffff00ff00ff00ffffff00ff00ff00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 3 => 0xcccc8888cccc8888ccccccccccccccccffff000000000000ffff000000000000ff00ff00ff00ff00ffffffffffffffffffffaaaaffffaaaa0000000000000000ffc0ffc0ffc0ffc00000000000000000cccc0000cccc0000cccc0000cccc0000ffff8888ffff88880000000000000000ffffffff00000000ffffffff00000000
  | 0, 4 => 0xffffffffffffaaaa00000000000000003333333333333333333333333333333300000000ffffffff00000000ffffffffc8c88888c8c88888c8c88888c8c88888ffff0000ffff0000ffff000000000000cccccccccccccccccccccccc00000000ffff0000ffff0000ffffffffffffffff0000000000000000ffffffffffffffff
  | 0, 5 => 0xffffffff00000000ffffffffffffffffffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000003f003f003f003f003f003f003f003fff00ff00ff00aa00ff00ff00ff00aa0000ff00ff00ff00ff00ff00ff00ff00ff3333333333333333ffffffffffffffffffffaaaa00000000ffffaaaa00000000
  | 0, 6 => 0xffffffffffffffffffffffff00000000ffff0000ffff0000cccc0000cccc00000000ffff0000ffffffffffffffffffffff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f000000000ffff0000ffff0000aaaa0000aaaa000000000000ffffffff0000000000000000ffff8888cccc8888ffff8888cccc8888
  | 0, 7 => 0xffff0000ffff0000ffff0000ffffcccccccc00000000cccccccc00000000ffffffffcccccccc0000000000000000f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000ffffffffff00ff00ffffffffff00ff00fffffff0ffff0000fffffff0ffff00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 8 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0ffffffffffffffff55555555555555555555555555555555ffffffff00000000ffff000000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00cc008800cc008800
  | 0, 9 => 0xffffaaaaffffaaaaffffaaaaffffaaaacccc8888cccc8888ffffffffffffffffffff0000ffff0000f0f00000f0f00000ffff0000ffff00000000ffff0000ffff00000000ffffffffffffffffffffffffcccc8888cccc8888ffffaaaaffffaaaaffffffff00000000cccccccc0000000033337777333377773333777733337777
  | 0, 10 => 0xffff0000ffcc0000ffff0000ffcc0000f0f00000f0f00000f0f00000f0f00000fffff0f0fffff0f00000000000000000ffffffffffccffcc00000000000000000000ffff0000ffff0000000000000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c088888888cccc888888888888cccc8888
  | 0, 11 => 0xcccc3333cccc3333cccc3333cccc3333ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffcccc0000ffffffffcccc0000000000000000ffff000000000000ffff0f0f0f0f0f0f0f0f000000000000000000000000ffffffffffffffff00000000ffffffff00000000aaaaaaaa00000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 0, 12 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0000077770000777700007777000077770f0f0f0f0f0f0f0ffffffffffffffffff0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff88888888888888880000000000000000ffffffff00000000ff00ff0000000000cccccccccccccccccccc0000cccc0000
  | 0, 13 => 0xffffffffffff0000ffff0000ffff0000ffffff00ff00ff00ff00ff00ff00ff00ffffffff00000000ffffaaaa00000000cccccccccccccccc3333333333333333ffffccccffffcccc0000000000000000ff00ff00ff00ff00ff00aa00ff00aa000000555500005555ffffffffffffffffffffaaaaffffaaaaffff0000ffff0000
  | 0, 14 => 0xffffffff00000000cccc888800000000ffffaaaaffffaaaaffffaaaa00000000ffffffff0000000000000000ffffffff33337777333377777777777777777777f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fcccccccc33333333cccccccc333333338888888888888888ffffffffffffffffffccffccffccffcc0000000000000000
  | 0, 15 => 0xffff0000ffff0000ffff5555ffff55550000aaaa0000aaaa0000aaaa0000aaaaffc0ffc0ffc0ffc0c0c0c0c0c0c0c0c000ff00ff00ff00ff0000000000000000ff00ff00ff00ff00aa00aa00aa00aa00fffffff0ff00ff00fffffff0ff00ff0033337777333377770000000000000000ffff0000cccc0000ffff0000cccc0000
  | 1, 0 => 0xffccffccffccffccff00ff00ff00ff00ffffeeeeffffeeeeffffeeeeffffeeeecccccccccccccccc8888888888888888aaaaaaaaaaaaaaaaffffffffffffffffffff8888ffff88888888888888888888fffffffff0f00000fffffffff0f00000ffffffffccccccccffffffffccccccccffffcccc00000000ffffcccc00000000
  | 1, 1 => 0xfffffffffffffffff0f0f0f0f0f0f0f0ff00ff00ff000000ff00ff00ff00000033333333333333330000000000000000ffffffffaaaaaaaaffffffffaaaaaaaac8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffaaaacccc8888ffffaaaacccc88880f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 1, 2 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0ffff0000ffff0000ff000000ff000000ffffffff00000000ffffffff0000ffff44444444444444444444444444444444fafaaaaafafaaaaafafaaaaafafaaaaa33333333333333332222222222222222fffffffff0f0f0f0fffffffff0f0f0f0aaaaaaaa88888888aaaaaaaa88888888
  | 1, 3 => 0xccccccccccccccccffffffffcccccccc8888888888888888aaaaaaaaaaaaaaaaccccccccccccccccffffffffffffffffbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbffffffffffffffffffff0000ffff0000aaaaaaaaafafafafaaaaaaaaafafafafffffccccccccccccffffccccccccccccfffffafaaaaaaaaafffffafaaaaaaaaa
  | 1, 4 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ff00ff00ff00ff00ffccffccffccffccfff0fff0fff0fff0fff0fff0fff0fff0ccccccccc0c0c0c0ccccccccc0c0c0c0ccccccccccccccccccccccccffffffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffccccccccffffffff00000000
  | 1, 5 => 0xffffffffffffffffff00ff00ff00ff0000ff00ff00ff00ff00aa00aa00aa00aaffff0000ffff0000ffffffffffff0000fcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8888888888888888ffff888888888888ffff888888888888
  | 1, 6 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa0055555555555555550000000000000000fafafafaaaaaaaaafafafafaaaaaaaaaffffccccffffccccffffccccffffcccca8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f000f000f000f000aa88aa88aa88aa88aa88aa88aa88aa88
  | 1, 7 => 0xaaaa8888aaaa8888aaaa8888aaaa8888ffffffffffffffffccccccccccccccccff00ff00ff00ff00ff000000ff000000ccccccccccccccccc0c0c0c0c0c0c0c0fffffffffffff0f00000000000000000ffffffff00000000ffffffff55555555ffffffffcccc8888ffffffffcccc8888aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 1, 8 => 0xffffffff00000000ccccccccccccddddccccddddccccddddccccddddbbbbbbbbbbbbbbbb0000000000000000ffffaaaaaaaaaaaa000000000000000000005555000055550000555500005555ffffffff00000000ffffff0000000000fff0fff0ff00ff00fff0fff0ff00ff00aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0
  | 1, 9 => 0xffccaa88ffccaa88ffccaa88ffccaa8833332222333322223333222233332222ffccffccffccffccffccffccffccffcc55554444555544445555444455554444ffffaaaaffffaaaaffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaa
  | 1, 10 => 0xffffffff0000ffffffffffffccccc8c8ccccc8c8ccccc8c8ccccc8c8fffff0f0ffff0000fffff0f0ffff0000ccccccccccccccccffffccccffffcccc3333333333333333303030303030303055555555505050505555555550505050aaaaaaaa8888888888888888888888880f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 1, 11 => 0xffffffffffffffffcccccccc00000000ff00ff00ff00ff00fff0fff0fff0fff055555555555555555500550055005500fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000fffff0f0ffff0000f0f0f0f000000000fffffafafffffafafffffafafffffafaf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 1, 12 => 0xffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffff8888888888888888cccccccccccccccc0000555500005555555555555555555500000000ffffffff55555555ffffffffccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
  | 1, 13 => 0xfffffcfcfffffcfcfffffcfcfffffcfceeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffffffffffcccc8888cccc8888fffffcfcccccccccfffffcfcccccccccffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa
  | 1, 14 => 0xff00ff00ff00ff00ffffff00ffffff00aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee00000000cccccccc00000000cccccccc00000f0f0f0f0f0f00000f0f0f0f0f0fcccccc88cccccc88cccccc88cccccc88ff00ff00ff00ff00ff55ff55ff55ff5500003333000033330000333300003333cccccccccccccccccc00cc00cc00cc00
  | 1, 15 => 0xffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfcccc0000ffff0000ffff0000aaaa0000aaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbaaaa8888aaaa88888888888888888888ccccccccc0c0c0c0c0c0c0c0c0c0c0c0ffffffffff00ff000000000000000000
  | 2, 0 => 0xffffffff00000000ffccffcc00000000ffff0000ffff0000ffffccccffffccccffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0fcfcfcfcccccccccccccccccccccccccfffff0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000003333333333333333fffff0f0f0f0f0f0ffff000000000000
  | 2, 1 => 0xffffffffffffffffffffaaaaffffaaaaf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffff8888ffff8888ffff0000ffff0000f0f0f0f0f0f0f0f0fffffffff0f0f0f0ffff4444ffff4444ffff4444ffff444455555555555555554444444444444444ffffcccccccccccc000000000000000000000f0f0000ffff00000f0f0000ffff
  | 2, 2 => 0xffffffffcccccccccccccccc00000000ccccccccbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa0000aaaa0000aaaa0000000000000000fff0fff0ff00ff00f0f0f0f000000000ccccccccccccccccccffccffccffccffffffffaaffffffaaffffffaaffffffaabbbbaaaabbbbaaaabbbbaaaabbbbaaaa
  | 2, 3 => 0xffffaaaaaaaaaaaaffff0000000000000f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff0033330000333300003333000033330000ffffffffffffffffffff000000000000ffff0000ffff0000fffff0f0fffff0f0aaaaaaaaaaaaaaaaaaaaffffaaaaffffffff0000000000000000000000000000
  | 2, 4 => 0x33333333333333333300330033003300ffffccccffff0000ffffccccffff000000003333333333330000333333333333fffafffaaaaaaaaafffafffaaaaaaaaa3333333333333333333300003333000088888888cccccccc88888888cccccccc00000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0
  | 2, 5 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c00000000ffffffff0f0f0f0ffffffffffff0fff0ff00ff00ff00ff00ff00ff000000000000000000ffff0000ffff0000fff0fff0ff00ff000000000000000000ff00ff00ff00ff00ff33ff33ff33ff33ffffffff00000000ffffffffffff0000ff00ff00ff00ff00ffffffffff00ff00
  | 2, 6 => 0xffffffffccccccccccccccccccccccccfffff0f0f0f0f0f00000000000000000ffff5555ffff5555ffff0000ffff0000f0f0f0f0f0f0f0f0fffff0f0fffff0f0ffff0000ffff0000ffff0f0fffff0f0ff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 2, 7 => 0xfff0fff000000000fff0fff000000000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffaaaaffffaaaaff00aa00ff00aa00ffff0000ffff0000ffff0000ffffffff00005555000055550000000000000000000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333aaaaaaaaaaaaaaaafafafafafafafafa
  | 2, 8 => 0xf000f00ff00ff000f000f00ff00ff00000000ffffffff00000000f0f0f0f0fffffafaffffaaaafffffafaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaffffffffffffaaaaffffffffffffaaaaff00ff00ff00ff0000000000ff00ff0000000000ffffffff00000000ff00ff00fffffffffff0fff00000000000000000
  | 2, 9 => 0xffff0000ffff0000f0f00000f0f0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffaaffaaffaaffaaffaaffaaffaaffaa00000000333333330000000033333333ffffccccccccccccffff000000000000cccccccccfcfcfcfcccccccccfcfcfcf0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f000000000
  | 2, 10 => 0xcccccccccccc8888cccccccccccc8888fffff0f000000000fffff0f000000000ffffffff00000000eeeeeeee00000000ccccccccccccccccddddddddddddddddfffff0f0ffff000000000000000000005544554455445544554455445544554455555555555555555050505050505050ffffffffffffffff00000000ffffffff
  | 2, 11 => 0xff00ff00ff00ff00ff00ffffff00ffffcccccccc000000000000000000000000fffcfffcccccccccfffcfffcccccccccffffffff00000000ffffffff00ff00ffaaaa888888888888aaaa888888888888ffffffff00000000ffffffffcccccccccccccccccccccccccfcfcfcfcfcfcfcfffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 2, 12 => 0xff00ff00ff00ff00ff00ff00ffffffff88888888aaaaaaaa88888888aaaaaaaaffffffffffccffccffffffffffccffccffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000f0f0f0f0f0f0f0f000000000f0f0f0f0ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffffff00000000ffffcccc00000000
  | 2, 13 => 0xccccccccffffffffccccccccffffffffffffffff00000000fff0fff000000000ffffffff00000000fcfcfcfc0000000000005555555555550000555555555555ffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333fffffffff0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0
  | 2, 14 => 0xffffffff00000000ffffffff0f0f0f0fffffffff00000000c0c0c0c000000000ffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000fff0fff0fff0fff00000000000000000cccccccccccccccccccc8888cccc8888
  | 2, 15 => 0xf0f0f0f0f0f0f0fffffffff00000000f0f0000000000000ffffffffaaaaaaaa000000000000000000ff00ff00ff00ff00cc00cc00cc00cc00005555000055550000ffff0000ffff5555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000aabbaabbaabbaabbaabbaabbaabbaabb
  | 3, 0 => 0xffffcccccccccccccccccccccccccccc0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff3333333333333333333333330000000000ff00ff00ff000000ff00ff00ff0000
  | 3, 1 => 0xfffcfffcfffcfffcfffcfffcfffcfffcfafafafaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcffff0000ffff000000000000ffff000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffffff00ffffff00ffffff00ffffff00ffccff88ffccff88ffccff88ffccff88
  | 3, 2 => 0xfffff0f0ffff0000ffff0000ffff0000aaaaaaaaaaaaaaaa00000000aaaaaaaa0000ffff0000ffff0000cccc0000ccccffffffff00000000ffffffff33333333ffffffffffffcccc00000000000000000000ffff0000ffff0000ffff000000000033003300330033003300330033003300ff00ff00ff00ff00ff00ff00000000
  | 3, 3 => 0xffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb55555555555555555555000055550000ff00ff00ff000000ff000000ff00000033333333303030303333333330303030ffffffff00000000cccc000000000000fffffffffffffffff0f0f0f00000000000000000ffffffff00ff00ffffffffff
  | 3, 4 => 0xffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee0000ffff000000000000ffff00000000fafafafafafafafafafafafafafafafaffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee00ff00ff00ff00ff00f000f000f000f0ffccffcc00000000ffccffcc00000000
  | 3, 5 => 0xffffffffffffffffc0c0c0c0c0c0c0c033333333000000003333333300000000aaaaaaaaffffffffaaaaaaaaffffffff0f0f0f0f000000000f0f0f0f00000000000f000f000f000f000f000f000f000fffccffccff00ff00ffccffccff00ff000000000055555555000000005555555500000000000000005555555555555555
  | 3, 6 => 0xf0f00000f0f00000f0f00000f0f0fffffffffffffffffafafafafafafafafffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffeeffeeffeeffeeffeeffeeffeeffeeffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000ffffccccffffcccccccccccccccccccc
  | 3, 7 => 0xffffffffffffffffffaaffaaffaaffaa0f0f00000f0f00000f0f00000f0f0000ffffffffffffffffcccc0000cccc0000fffff0f0fffff0f0ffff0000ffff0000ffffffffffffccccffffffffffffccccfffffffff0f0f0f0ffffffff00000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 3, 8 => 0xcccc0000cccc0000cccc0000ccccfffff0f0fffff0f0f0f0f0f0f0f0f0f0ff00ff00ffffffffff00ff00fffffffffffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffff00ff00ff00ff00ff00ff00
  | 3, 9 => 0xfffffffffffffffffffff0f0fffff0f0000000000000000000ff00ff00ff00fffffffff0fffffff0fffffff0fffffff0ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00ffffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffcccc
  | 3, 10 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffafffafffafffafffafffafffafffafffffffffcfcfcfcfffffffffcfcfcfcfffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x200e0a0106d40011098401e005068302e0403825800040a80802005000100e1a01065400180585c2c095000202a0203001400040385004015000440e1307849400040380802055000440e100783941a0c0581014096000200e0203015400040180802005
  | 6, 0, 0 => 0x60102b0385412c0010060100403855800080384c54020e300052040384004016000a010040384c4ec000b8100e1a12825800080201c4c020e300008070a894120160002008071202404c0010034220709841800230201c441001300042200c0100e1f60007808070983c24c000e86010070a825800080384c041c0330001a110984012006
  | 6, 0, 1 => 0xe872070984012c00040102a381282580037040100e1501300008071b040040e60008030080201c28c001a8100e1301049800081984c200203300010341984c200260006008070a8c812c00040100e15048c58001818020080704b0004018040100e056000202c070509412c001788010040385580008170b4261000300030080382858096
  | 6, 0, 2 => 0x100e45010041cc000204c140200801800440204c200100300046040384c860260002008420502404c000401c441001019800081a01c4410013000460409840040060006008031c02402c000c0200e1520825800180401c2a4004b00042180201c2a0960002008130107000c000201c2a3f1282580008038f8203d033000083c0984076016
  | 6, 0, 3 => 0x6008070984098c000404c040600049800180401c902a04b0001a110384c140960001c2002008181cc00040580e0a0480980008038280406073000960403840020e600080304a040100ec000b8100e1a048098000803924821007300008070a824040160002088040385412c000c0200e4804819800042384c200200b0008c200c02008156
  | 6, 0, 4 => 0x6008070a02402c000201c06250480580008080e00406073000300828828120660002008072809412c000201c2a3f04809800180201c120102b0009e0409808020060001c202a010041cc00040d0261001001800180b8202c0704b00010040a8e0120260013830080201c12c00020b89a1308001800180201c143d00b000220709840120f6
  | 6, 0, 5 => 0x6010150481800c0004110080709871800182b8100e0a04b000081001004000e6000601051050a812c000215826100115580018040100e0a2a30004018040100e4860006008070a824a6c0004010a413080258004f0401c0406073000080724840020e60008030080201c06c00038407e0203039800210c0100e130e30001a110984070096
  | 6, 0, 6 => 0x12c08070980424c000201c060901005800200c0200851053000083309840040160002008131c00838c000c02008150496d800200c0200e151530001a1103840120e60006010151502400c000c0100e141f8258005a040100e13083000100403854b20960006008071f8240ac001006010070a819800040384cb00200b00008070980838016
  | 6, 0, 7 => 0x1c262a0100424c000201c441001005800200c020081500300030040384c385360002008070a89412c000204cbc020080180004038980401093000ba180b8100e0960007808130803c00c000201c7c101e8058001d1006010070ab0000e13010040c126000100e131f80838c000c0100e151b025818180b820080704b800220709840b8096
  | 6, 0, 8 => 0x2008610385412c00040100e1301065800200c0200807123000880403980200160002008070996438c00118100e1001039800080384c20020db000100403808380e60002026450101800c000c0100e4804805800180201cbe1004b0001004038504a0960006010130e01800c00040100e2504815800180401c5a1504b0000807248d8200e6
  | 6, 0, 9 => 0x100e132180802c000c0100e481f8258000409840040100300030043204c200960002020260101800c00318100e130802580008038080c0e313000300b04058140960008440180201c2ac001006010040387d80004098080200093000102e098400c0060012c10130801800c001a81026100100180004038280401073000880403840020e6
  | 6, 0, 10 => 0x6010151c0a812c000c0100e1a04865800180201c9a1504b000300403868cc0960002008070a02404c00278100e0200839800210c0100e1f04b000ca080984004066000206807080081cc00040100e0901015800180405470090330001a110384c121260002008070a82404c000204070020083980008038080c0e09300030042882812016
  | 6, 0, 11 => 0x2008070a80838c00040100e481282580018041a80e1504b0004018040580e0a60002008070189412c0034820080709809800680201c260200b000301000818000e6068602e040399c12e00100602e04038698001802144143f04b034180b0204c20097000bc10040385412c001006008070a8058004e10060100403b00030040a82402006
  | 6, 0, 12 => 0x20080705008e0c0d06020080705025c00290401c200203300040180201c2a3f60002008070980838c000401c2a2504819800440201c2601093030300b04010140970006008151f82400c00379b80e13080258006d040100e1504b0004018040102a386000200807010700ac00118100e130104980018040100e1036300008070d040046b6
  | 6, 0, 13 => 0x2008070182404c000401c821001039800040397804010730003c04038401e0e6000207813080ec0cc000204c8a020080180004098e00401093000102d09840040060002008510509412c000c12810040382580018040100e1513b0001004039c820096000200e151509412c00220108e1308005800710c02008070730008c18040102a096
  | 6, 0, 14 => 0x2008071705412c000c02c2e043382580020040100e1512b0001a110384c8a0960012c10040385412c000401c8a020303980008020544a090030002610010040c00600020260a0101800c00020b82610008018004b0204c20010030003004039d01201600060100409840e6c00040100e4804809800180401c14090db00030230201c2a096
  | 6, 0, 15 => 0x2008070a9dc12c00040100e24128258000403808020e09300026101500802006001d810040384c04c00100600807018058004b0401c200607300010040384c207560006026010300024c001a8100e10010398000408098040100300030040182402006000100e0200838c4c0036820080709871800180b01c140900b00010070a82404066
  | 6, 1, 0 => 0x44de070984012c0002134261001001800180401c120602b0009e08098080c0060004c203f0101800c000c05cf004038258000d0881c202604b00030081a01c2a096000100e10010041cc0032810261001005800440201c265800b00010042882812026000100e600800802c000c0200e0a1e8198000803854540901300030040a8e012016
  | 6, 1, 1 => 0x6010073e82812c001002008070a809800180401c540902b00030040a8e07e0960686016043382812e000401c921003039800180401c2a093e300010040a824040060008c08330984004c000c0200e1404819800180401c2a7b04b0001a7a0384c20096000602e080214412c000c0200807049e5800180b01c143f04b0001004039242a096
  | 6, 1, 2 => 0xc0200e141502580008080080c0007300096080201c261c6
  | 7, 0, 0 => 0x610c080201c2a0970006026101c0fc12067000601007081ed0a0970012c40080201c261070021010040384c120270006010040384d06097000200e2d098404a097000601007110405409700208300b0204c200970020500080201c20097000200807248404c09700060fe040384c20097000100e13080fc12027000dc46040384c20027000202610048080c0070006008131c0fcfc097
  | 7, 0, 1 => 0x601013080080c00700060108e0984070097000601004080e0128d700080100709840040670023030080201d16097000801004038b82610700020086103840120e700060080709824245370008030080204d141070006112080201c260970006010040984110097000601007081ec4c0970013c10040384c12027000100e1308008020e70006010870201c140970002008070980802127
  | 7, 0, 2 => 0x60089609840700970025410040384c2009700020080709a504a0970002008930384c4a0970006010070821454097000100e132289412017000600e10048040c0e7000601004038412409700244083c098401201700060080709a4012017000601007050240c0e7000200e132484054097000609e08098e01206700060108f098405400700060100709854120670020430080201c2a097
  | 7, 0, 3 => 0x601013048180012700274401804010203870008030080201d382670006136040384cb00170006008070a8407e09700000300802054120060006010040384d340970006132080201c1212700060100708098127c700060100403978120e70006130080201c260970002008101302404007000803008020cc26107000612e0802040120e700060084d0984070097000200807048081c627
  | 7, 0, 4 => 0x609e080201c128d70006010a50229020097000801004038404c027000202610150240400700060080709840125370012c10040384c2031700060100403a8c20097000609e080201c2a0970006144080204c120070008440180201c200e70006008072684d42097000600810130e07e0970028030080201c126270027c30080201c20097000600807080fc128d7002744018040100e9e7
  | 7, 0, 5 => 0x27440180201c203f7000600813050fc12007000bc100409840700970006150080201c260970008030a2040100e1370008030080204c20a770006026101c0a87e0970006016080b04c2009700080300409840700170008030080384c0c1270008030080204c14387000bc40080201c264570008030085301c26107000200807048081c127000609e080209870097000004018040100e156
  | 7, 0, 6 => 0x600807228fc120e70006010340984012007000601007050a8120e70001c261012824020670006008072f00c12017000dc10041984c20027000200e130509412067002041004038284a0970027508200c02008077000609e08098e05409700060100709854540970027430080201c200e700020081308024045b70008010070984054027000609e080201c120570002008070991412317
  | 7, 0, 7 => 0x60085109840120170008030080201c267e70002008ac038404a09700020080730040120270025c1004098404a0970020408071f04012017000609e04038987e097000743008038404c0970006008ab338407e0970006008073382812017000609e04098240200700060100403855540970027440182782008077000600807098d952097000600e1015024020e70002008070984004557
  | 7, 0, 8 => 0xbc0807098407e0970021040180201c260170006010af0201c2a097000609e08022acce09700020080708024040e7001193a18040102009700194100409840120270002088040384cb0097000600847098407e097000601007098415c097000200807099784a097000dc10040384c8a0270021030080201c26097000600813080c94e0970008030040384c143f7000815a180201c26107
  | 7, 0, 9 => 0x200813228e04a0970006010101c0240c0e706860100403a9020098000bd08080201c26097000609e080211c2609700060101320a282009700060080709acc12017000601004098416409700080304f0201c260170006008b1098407e0970008440040384c20257000a41004038404a0970020430080201d600970008030080201c4c12700060101315024001270008030081a01c26107
  | 7, 0, 10 => 0x8030080201c26b870011830080204c14097000bc40080384c20067000200807050984a097000609e08022c42609700060080709adc120170008030080201c44107000bc9e080201c260970002008070d028120270002008070982404b6700020081324840120070002008b50384c4a0970000030080201c48096002d008070d04012027000100e131b04012027000601004038401e0e7
  | 7, 0, 11 => 0x60080709a407e0970008010040384c921070006008075e040120170007440080384c2002700020080709aa44a0970006010040384c20bb70686016040384c14098000200e13080240c317002e810040384c20097002e430080201c2a0970006008071f9f8120e700060100409824245b70008030080384c54127000601013081ec120070011830040984012017000100e101309412017
  | 7, 0, 12 => 0x6168080201c2a0970008030080201c202670008030080384c207b700020080709a704a0970006136040384c8a0170002008075f040040e70012c6e080201c261070001c26101509412017000217a0709840120270008430040384c8a0970004410070984012027000100e13228fc4a097000200e13050a84a097000600e101f8240c0e700244083c098407e0970008030080201c20857
  | 7, 0, 13 => 0x60089603840120e700060100709b0c120670030810040384c200970000008070980802126000600807098d812127000bc40080201c2026700021820709840120270024430086084c20097000dc10070984004067000609e08038240c0e7002449e08020f02609700060101308024007c7000dc10340384c2002700060108e03840120e700020080709b00120270020430080201d7e097
  | 7, 0, 14 => 0x60100403b19860970006010040389812c5700060081004804000e70006010040384c12c47000600807080c84c0970008030080384c207c700020080708098123170006010101c0a8120e700080100409840040070002026101c09412067000600807080c90a09700060100409840125b700060085609840125570013c10040384c041c700060080726840120e7000dc10040388820027
  | 7, 0, 15 => 0xdc1004038404c0270008030080201c26157000200e13080a8123170006022080384c121270006008070996012017002104018040102638700060080709824380170006168080b01c20097000100e131f9f84a0970032430080201c2609700060100409b20700970007440180401c26127000200807098418e09700080300409840703f7000200e2d0984012027000bc40080384c202a7
  | 7, 1, 0 => 0x60100403899860970002088040384c8a097000600e10150fc120e70002008070a8404a0970008430070984012067001184018040102645700080300403840020e70001c26101f894120670006010cd02028120070008030080201c140e70006010040384d980970032c42200c0100e13700118300802328261070013cda080201c2609700080304f04010263870006046040384c14097
  | 7, 1, 1 => 0x609e08038a8120e700060100745840120670013c10070989412067000343c040384c12127000600851098407e097000200810130e04a097000211c07098404a09700020080708094128d70020408071f0407e09700020080709a5012027000bc100403840120e70002008930384c12027000600807338287e097000609e04098fc120070007430080984012007000100e132282404017
  | 7, 1, 2 => 0x80304f0201c263f70007440180401c26107000100e4d098404a097000601007098a986097001c44018040100e13700060100409841a0097000609e080214426097000112c07098404a097002049e080201c7c0970008030080204c001270021040180201c263f7000803008668100e0a70006010cf0201c26097000dc10070984054027000609e080201d9c0970003430170201c26097
  | 7, 1, 3 => 0x100e10130fc4a0970006008072f09812017000102610128240200700060080709adc7e0970006008070800c120170027440080201c2025700020081305094120070008030080b01c261070006010040384da4097000200e13249042009700060d0080384c12067000100e130800802007000d430040384c8a0970002026101c0a84a09700020080709b441202700060080709acc7e097
  | 7, 1, 4 => 0x24430080201c2a0970013c1004038984a0970006008075e0407e0970002008ab338404a0970012c08070984012017000200807098404a0970012c10040384c14097001190818040102609700020080722894120e700060100403841a6097000601007208404c0970006010bd2384c20097000613604038404c017000843004038404c097000bc3a200401c26107001183004098407e097
  | 7, 1, 5 => 0x84300709840540970008030080204c20007000200e13050240406700204100403828120270001c2610150fc4a097000100e2e0984012017000200847098404a097000208807098401206700061aa4f0201c260970002008071704c140970006008134504012017000800807098404a0170011840180404c200670008010040384c142570008030d4040100e10700118304f0401026097
  | 7, 1, 6 => 0x6008076d04c2009700061b2080236026097000bc40080204c20007000601004098e0121c7000200807099781202700020080709841ae09700060d0080201c4c09700060100745840540970027430080201c8a0970013c1007098a84a0970002008ac03840120270025c100409840120270002008b1098404a097000609e080201dac097000609e080201d780970001c26100480802067
  | 7, 1, 7 => 0x200813228e0120270008030086f01c26107000600813080c8120070006008074e09812017000200813080240031700080300802040700e70008440040384c20027000a410040384012027000601004038544a09700060460409840700970006010040384dba0970008030080201c26b0700060083309840120170008030080201c26437000609e080201c262770002008dc0984012db7
  | 7, 1, 8 => 0x200e10128240c0e7000100e10130240401700020080709a404a09700020080705098120270002008610384c12127000208804038404c097000803008023840e1070011840180401020267000601004700404c09700020080709b7c200270006008101f824000e700060d0080384c540970606016080204c2009800060100722898120670006010040384d541c70002008b50384c12027
  | 7, 1, 9 => 0x6008130829c12017002043017040100e09700020080709aa4120270006010040384dc809700010c2960384c20097000600e13048040c127000600813050e0120170008030040384c20327000dc10040984004007000609e0802024000e7000600807099607e0970008010040384c203170000030040385412016000600807098fc121c700020080709841c609700060100403b8820097
  | 7, 1, 10 => 0x20080709a70120270000030170201c34096002104018040100e0e70008030080201c26bf70001c261015024040170008030080201c26e57000100e13228fc12027000612e080204c12127000200e13050a8120270002088070984054097000843a180384c2009700060100409b0c120070011840180404c202a7000001013080080c006000803004038407e0e7000602e080384c12067
  | 7, 1, 11 => 0x801004098407025700060100403ba04c09700118300802040120e70032c30080201c2609700020080709840047070008030080201c26c370012c100409840700970008440180201c261270006010cd02144200970683010040384c2009800020080709841ce0970027430080384012067000d43004038404c09700080304f040100e0e70006010e60384c20097000dc10040384c86027
  | 7, 1, 12 => 0x2008071704d420970002008615884c20097003ac080709841d4097000601013208401200700020083c09840123b700061360409840020070008430040984012007000602e080201c4c09700060100722898540970001026101f894120070006008132f0240200700060080713024021270006010040384dd20970002026101c0240406700020082e09840700970000030080b01c14096
  | 7, 1, 13 => 0x8030040384cbc01700060100403a70128d7000200851098404a097000600e13150240212700060160802290200970002008077704c4a09700060080709ae01201700060100403bb42a0970012c0807098407e097000200807338284a09700061d8080201c200970013c10040989412007000100e131f9f81202700060080711040120170006010075204012067000200e1015094120e7
  | 7, 1, 14 => 0x21040080201c262570012c9e080201c260970002008070a840120270002008070992414097000609e080201c900970008030080384c8210700060088f09840020070001c26101f8240406700061de080219c20097000748c200c02026107000100e2e098407e09700060080709914125370008440180201c26107000600813450407e097000800807098407e257000602e080384c54097
  | 7, 1, 15 => 0x274300803840540970013c100709824040670013c1004038b82609700060d0080204c12007000200810130e0120270008030080201d1610700020080709acc4a097000211c07098401202700020080708024048d7000609e080204d14097000809e080201c2625700060080708214120170008030080201de01070006136080201c2a097000100e1324840120170006010a56699c20097
  | 7, 2, 0 => 0x60100709840760670006010044781c2a0970006008074e0987e097000100e4d09840120270006144080204c700970006132080201c8a097001181004098404a097000112c07098401202700020080709adc4a0970006010040384c1e1270006008070d041e20970006010131c0240c127000600833098407e09700060080708098120170000030080205470096000bc42200201c26107
  | 7, 2, 1 => 0x100e10130fc1202700060100709828127c7000102610048080200700060460403840120e70027440080201c200270002008130502404007000208804098401200700060100709840121b70002008075e0404a0970006010f20384c20097000609e08020cc2609700060100403824380e7000803068040100e1370002026101c0a812027000601013228240c007003540807098404a097
  | 7, 2, 2 => 0x13c100403898120270006008130829c7e0970002008ab3384012027000200807098401202700060100409841e80970008030080384c8a0670006010040384ccc097000600e131f8240c127000600813050e07e097000601007520405409700020080722824040e7000609e080201de6097000003004038547e0960006010a50201c2a097000600807099f812537000600e1308024027c7
  | 7, 2, 3 => 0x609e04098e01201700060080709854120170001c2610150fc1202700020084709840120270008030f70401c26107000600813080080200700080080709840040170008030080201dec13700060100403824248d7000601034098407009700060100716af0200970008010040384c140270008010440201c2610700020080705095ea097000600e13080240c537000609e080385412067
  | 7, 2, 4 => 0x200813081654e09700060080709841f80970006008072684c121270006010040384df60970013c1007098a8120270006008960384c12127000753a180401c200970002008b109840120270002c0856098404a09700060080709be8120170002008077c8401202700060100403841f00e7000d43004098401200700060080705024020e7000609e080204d4e0970006010040384c12197
  | 7, 2, 5 => 0x601013228a8120070002008132484070097000600807130fc1212700020080709894121c7000bc10040384c20027000600813048040012700020080709841fe097000619a040382812017000d440180201c26107002744018040100e1270017430080201c140970008030fe040100e13700060100403854120270006010047e840700970006010131c0a81212700020081012824000e7
  | 7, 2, 6 => 0x20080717040120e7000601013081ec70097000801004038404a0e700060100403840128d700060100403842020e70006011000204c200970021030080384c120670008c0807098404a097000600807080981253700204300802144140970012c100403840120e700074300709840120170007430080384c14097000200807099604a0970008030080201c8a267000602e080204c12007
  | 7, 2, 7 => 0x60100409914125b7000803017040100e1370008030080384c8a2a70002008610384d6e0970006008131b22820097000600e13150fc121270006010870201c126270008030040384c0212700060080709ae07e097002743008020401200700020080781840120270002009020984012027000200e10048080c0e7000602c070984012017000600807110407e09700020080709a4012027
  | 7, 2, 8 => 0x601010130240c007002744018040100e107000601007080080c0e7000600807082147e097000100e130509412017000601007048181c627000620a4f0201c26097000609e080201d8c097000100e13248407e09700060088f098407e007000200e130816412067000600e13080a812537000bc10040384c12127000609e080201c44097000609e0803854540970006208080201c26097
  | 7, 2, 9 => 0x60080709842100970008010040984070027000609e080201c4c097000bd3a20040100e107000220e040384c20097000609e080201d0a0970021030080201c4c0970008031060201c261070003430110384c200970006008965884c2009700060100403828123d70013c10040384c92097000600807080987e097000609e080223c260070006008130802402007000601013080e0127c7
  | 7, 2, 10 => 0x200807081644c097000200e1308164f609700020080709840046b70001026101f824040070006008101c024020e7000601007048181c1270006010040384e140970026c88040384c20017000200807081650a0970008030040384c20017000848c200c0102610700060080709ac0120170006010040384013097000803008038404c0670006008070990c12017000600807098d88a097
  | 7, 2, 11 => 0x601007098407a067000601013080240c5b700020080733828120270013c10040982404007000621a080201c120e7000bc40040384c20017000200e1015024040e70008218180401026107000bc40080201c260a70006216080201c260970008030080201d481070006144080201c120e7000200813450404a097000600e13080fc127c70021030080384c54097000bc10040384c20097
  | 7, 2, 12 => 0x7430080984070097000600807098547e0970006222080201c2a09700060100403c404c097000200e1308164540970006022080384c8a097000800807098407e027000100e130802402317000621e080201c2a09700020080709828123170006010cd02028700970002008510984012027000609e080384c127c70006010048704c200970007440180401c264570002008077704c12027
  | 7, 2, 13 => 0x200807080962c09700020080709acc12027000601010130a812007000809e080201c260270002008074e0984a0970006010040384e2a0970006010073004012067000601007150241c627000600807050fc120e7000200e2e1684c200970021040080201c2602700060080709824a71470006010078984c20097000200833098404a09700060100403c4820097000609e04098e07e097
  | 7, 2, 14 => 0x2236040384c2002700020080709adc1202700080311a0201c261070006010040384e32097000dc0807098400401700060100403af82a097000609e0403824020e7000343c040384c8a097000dc10040384c140270008030080204c70127001bc080709840131870003030080201c14097001943008098401206700060103403840120e700060080709afc12017000200807098422e027
  | 7, 2, 15 => 0x803008038404c2a7000609e0802054120070035408070984012027000601007098240cb67000601004098423c09700060080709b0c1201700020080709840041c7000001004038544a09600020081308008020070008030080204c8a0070006008131f82400127000619a04038287e09700118100409840120270024430d50204c20097000600807098423a0970006010040382a38097
  | 7, 3, 0 => 0x624007098407e097000602c07098407e097000600807098fc131470028810040384c4a0970007508180401c2609700060111f0201c260970002008130829c4a0970002008075e04012027000601007150241c1270001026101c09412017000200e13128240c127000200813050e04a0970006008130802400537000743007098407e0970006136080201c261c700060100408098125b7
  | 7, 3, 1 => 0x6132080204012007001b410040384c200970008030080204c20387000601007081ec120e7000100e13248d820097000609e080b01c260970008030040384c20537000601013080a8125b700080304f040100e1570008030040384c7e127000813e18040100e10700020080724840120e700074304f0401c260970006008560984242097000853a180201c20097000602e080201cce097
  | 7, 3, 2 => 0x206807098404a0970006010040389812b670002c08560984012027000600813080fc1200700060100730040540970006008071b0404c0970006136040384c1401700060100403842460970008430040384c140970000030040380c12016000100e13050fc4a097000200807099f84a097000200807084884a0970008030080201c269e7000e830080201c2a0970006010075f0400c0e7
  | 7, 3, 3 => 0x609e080204c12007000803099040100e1070006008074584012017000601004038419c0970013c0807098941201700194300809840540970006008077804012017000624c4f0201c2609700060100403978060970011830080204c121270021030080204c1200700020080713094121270008030080201c26a17000bc40080204c20387000601004038424a0970006011240201c26097
  | 7, 3, 4 => 0x7440180401c202670002008075f124200e7004a030080384c200970008030040384c203f700060080709ac07e0970006008070990c7e097000200807110404a0970003430970204c20097000600813080c870097000803008098400c007000200813080e0123170006008960384d6e097000601007080241c7c70686016040999c2009800020081004808000e7000601004038424e097
  | 7, 3, 5 => 0x80304f040100e13700060080726af0200970008252080201c2610700060d0040384c120170006010bd038404c0970008c080709840120270023030080201c2a097000602208038404c097002104018040100e137000200e13150941212700020081308164120070006008101c0fc120e7000200807099601202700020080709ae04a09700020080709824041c7000601007098a812b67
  | 7, 3, 6 => 0x100e13080fc123170008010040384c2059700060100709840132b70006010040384c041c7000bd0820040100e137000200807082144a0970002008610384c8a097000dc10040984070027000609e08020e0120e7001a430080201c26097000601007099f420097000bc40040384c203f700060112a0384c2009700020088f098404a00700080100403840040e7001193a200c02008107
  | 7, 3, 7 => 0x1100807098401201700084312c0201c2610700060108f1684c200070002088040384c140970011840180204c2001700060100709a501206700118401804010260a70008030080201c1c6270006010075f040540e7000600e132282402067000343c04038404c097000bc404f040100e1370011830080204c20097000601004098e186097000200807080984a097000200e13081ec4a097
  | 7, 3, 8 => 0x100e130816464097000601007168404c09700060f4080384c200970006008070d040126b7000dc0807098407e027000225a070984012027000609e04038fc120e700074300803840120e700060100403854121c7000bc8c080204c2009700060080709afc7e097000612e080204c8a0970013c10040384c12317000100e1305024040170006010cd0201c2a097000803008020404c007
  | 7, 3, 9 => 0x6010a50219c14097000d430040384c1409700084300409840700970001026101c0fc4a0970008030080201c1c1270006008132f0e012017000dc9e080201c260270006046040384c12127000601004098425e097000600807098fd860970008030080984054007001bc3c040384c20097000200807098425c0970008440180201c264570006010040384c20277000200e1308094127c7
  | 7, 3, 10 => 0x626a080201c26097000100e1012824020e700020080705094120e70008030080204c205b700080313404010261070013c1004098e04a097000200807098544a0970006266040384c200970006010049904c2009700020081345040120270006262040384c200970006008072289812017000601013208407009700060100403824380570006010049804c200970006136040984070017
  | 7, 3, 11 => 0x6010ac038401206700060d0080204c70097000819218040100e1370006010040982400b670002008079b8281202700060100709a50540970008030080201cc0107000000813080080200600020083309840120270006008131b040120070006010040384c121c70006016080201c2a097000602e040384c12017000600e13228a81201700060100409840133670020430080382812067
  | 7, 3, 12 => 0x6008070980c12017002743004038401201700084304f0201c26097000600807458407e0970027430080201c140970013c0807098fc4a097000741007098404a097000600807780407e0970008030080201c200e700194401804010261070006010070984058097000803008024e00e1370008508180201c260970002008074e098120270002008131282400127000219a04038284a097
  | 7, 3, 13 => 0x8030080201c340a7000601013228e012067000609e080201de00970008030080201c26b67000200861038404c0970007440180404c20007000202c07098404a0970006010040384c133b70008030b40201c341070012c10040384c12127000621e080201c261c70008030040384c6c10700020083c09842740970006272040384c200970008440180384c20067000a430080384012067
  | 7, 3, 14 => 0x6072040384c2009700060100705098120670001026101c02404017000200e13048080c1270006010bd0984012007000200813050e012027000602208098401200700020880409840700970002008071704c121270008010040384c4a1270686010040399c1409800000100403854120260006010b50384c12067000609e080201d16097000bc40080201c200e70006278040384c20097
  | 7, 3, 15 => 0x343c04098401200700244113f0204c20097000601004039784c09700020081308094120070006008075204012017000612e08020404c097000100e2e2684c200970006010049f04c20097000600807080c8120e700060100403828127070028810040384c12027000200807080241c3170006010049e81c26097000600e10130240206700060d0040384c7e0970002008130829c12027
  | 7, 4, 0 => 0x60100403914128d70002008071f040123d70012c10040384c20097000100e13050fc12027001100807098407e097000d430040984070097000200807099f8120270008440180201c202670011840180204c203f7000dc100403840040e700060100709a7012067000600e13228fc1206700204300803828540970008430040384c200170008030085e81c261070008030110401c26107
  | 7, 4, 1 => 0x200807130240412700118401827820081370002008071704c2009700060102d09840120070002068070984012027000801a1e0201c261070008030086081c2610700060080709a0c120170008010040384c2025700020080709ac04a09700060100403b0c120e70002008070990c4a0970006010040384c21407000001007080080c0e60006010ac03840540970011908200c02008137
  | 7, 4, 2 => 0x6010b50384c54097000602e080204c70097000601013228e0540970002008071104012027000200e13080968409700020080709842820970006008131c024021270008440180384c202a70006008072684c8a097000a4300803840540970006008960384c8a0970002008070992552097000001a110384c200960013c080709824040170002008101c094120e70013c10440201c26097
  | 7, 4, 3 => 0x6136040398020017000100e13080c84a097000600e10130a812017000200807098428c097000600807228987e097000628a080201c26097000601007050985409700060100403cdc140970006008132282402007000200e131502404127000803008038b426107002744018040100e457000600807098407601700020080709d104a0970050c30080201c2a09700020080709ae012027
  | 7, 4, 4 => 0x8030040384c8a0170002008070809812027000200e13081ec1202700020080709afc4a09700060100409842920970052010040384c2009700060100720840120e7000200807082141202700061360403840020e700084300403840120e7000100e101f894120e70027430080201d3c0970006008072f024020e70027430080204070097000601007098428e09700020088f0984004007
  | 7, 4, 5 => 0x20080709b0c4a097000600813080e012017000601010130e0120670002008132104012027000601007080240c8d7000bc10040384c8a09700060100709a70540970000030080201c2a0960008030080201c269470006008070982812537000609e0403854120170013c100403894120e70008030080224c0e137000602e040384c7e097000600e13228a87e0970006010070a84012067
  | 7, 4, 6 => 0x601013050240c007002043008020281200700060114b0201c200970006050080201c2a09700274304f040100e0970006132080201c140970000030080201c12056000200e1308024047c7000600807130fcfc097000200861098401200700060080709a841201700060d0080201c120e7000843a200c01c26107002750818040100e097002743004038407e09700060100403d2820097
  | 7, 4, 7 => 0x20080709854120270021030040384c120170008010043081c261070032c4018040100e137000601007228240c0e7000609e080253826097000208804039802009700060114d0201c2a097000600e10130fc1206700020080709924121270006010075f104200e7002b430040384c20097000602610048040c0070006010040382a980970001026101c0fc120270027440180401c20067
  | 7, 4, 8 => 0x20080709842a03170026c0807098404a017000600807098429e097000600807520407e097000609e08038981206700020080705024040e700060088f2684c2000700020880403840120e70006010ab33840120670006010040997812007000840807098404a09700118401804010200e70013c1004098e0120270000030080201c2809600060108e038404c097000100e132f09412017
  | 7, 4, 9 => 0x8030970401026107000100e130816412017000bc10070984012067000609e080201d48097000600807268404c097000200807458404a097000600896038404c0970006010070a84054097000200807780404a0970008440180204c20007000601047098401206700080300709840020670008030080384c14067000810218040100e0a7000200e13208404a097000100e1004808020e7
  | 7, 4, 10 => 0x13c0807098fc120270007410070984012027000600810130240200700060100709824247c700060080708008020e70002008130480800127000600807048041c627000219a0403828120270008030080201c265e70006010040384ea4097000601010130e0540970006010040384ea2097000601007080a8128d700060100403b18200970028030080201c14097000803008022b00e107
  | 7, 4, 11 => 0x600813080e012537000609e080205470097000609e080201eae097000202c070984012027000803008022d40e13700246ac080204c20097000200e13080080c0e70008030080204c8a3870006008131c0fc12127000200807aa84c2009700060100403d5020097001a010040384c4a097000d4300403840120e7000a44018040100e10700020080709924200970006008070984013537
  | 7, 4, 12 => 0x601007228a8120e7000bc1004038404c097000200e132289412067000600807048041c12700244103c0984012067000600e10130a87e097000803004038404c01700060261015024020070027440180401c202a7000600813228fc120070008030080201c14267000601013050a81200700060ec080201c260970008010040384c041270002088bd0384c2009700020080709d6012027
  | 7, 4, 13 => 0x10040384c041c6000613208020407009700060115d0201c200970008030040384c8a3f700060100409828125b70008030080384c142a70057010040384c2009700020081308024040070006132080201eb6097000609e08038985409700082b4080201c261070006010ab33840540970008030080201c26a970011840080204c2025700060100403d6420097000602e080201c120e7
  | 7, 4, 14 => 0x21030080204c700970003430080201c2a0970007430080384c12127000602e08668100e097000600813080e07e097000bc10070984054097000601004098401e007000200807172f0200970008030080201c269c700060115f0384c200970002008079b840135e7000609e04038547e0970006010470984054097000600807098407a01700060081308024025b70008030070984054017
  | 7, 4, 15 => 0x1943004098401201700060080709a847e0970006008131f9f8120070032c42180201c260970002008101c024040e7000d40807098404a097000609e080204c70097000628ad50201c2609700060100403d84260970008010040384c2002700020080709ac012027000609e040384c1253700060100403c544c09700060080730040120170058010040384c200970002008070990c12027
  | 7, 5, 0 => 0x6011670384c2009700020080709d984a0970059430080201c140970006008070982402b67000753a200c0200e1070006026101f8240c0070002009640384c2009700022c6040384c200970002008130816470097000600807098d81409700020086103bc02009700020081308096c409700080300809840700670011830080204c8a09700060080708024020e7000200807228984a097
  | 7, 5, 1 => 0x609e08025a0260970020410071f040120670007430080384c20097001c430080201c260970006010073382812067000609e08098240c0070005c10040384c4a097000200e13228a84a0970021030040384c7e09700244103c098405409700060108e098401200700060100408024008d7000100e13080c8120270002008dc1e04c200970008030040384c7e7e7000100e131282402127
  | 7, 5, 2 => 0x6010040384ed80970023050080201c2609700060084d09840120070007440180384c2001700060089609840120070006010040384ed60970008030080201c2a10700020080709afc120270007440180401c260a7000803007098407e0670006016080219c140970011830080204c200070006010040384ed409700020080709842d20970006010510984012067000100e101f824040e7
  | 7, 5, 3 => 0x200807b7841ea0970020430080201d6609700080304f0401c260670006008075f040020e7000bc3a080384c20097000803008020404c38700022dc040384c200970008030084701c261070008030080201c208d700020096d0384c20097000100e13081647e09700020080709840043170006022080384c140970013c100403824040e70021040180401c26067002741004038404a097
  | 7, 5, 4 => 0x100e1308094120170006046041984c200970011830080984012067000343c040384c14097000200e1013094120670006010160201c1409700061b2080201c2a097000bc40080201c2612700080300403934261070008030044b01c261070013c10040384cb2097000609e080201ee0097000600810130fc1200700020080709b0c1202700274401804010200070006008071f8241c627
  | 7, 5, 5 => 0x8030080201c8a0e7000bc100409840120070006008071f8241c1270006046040384c8a097000803004038404c3f7000602610150fc12007000200807520404a0970006010075e0401206700080300409840020070008030080204c140070002008070982424317000200807098400571700061aa070984012067000609e08020981200700080300809840702a70006182070984012017
  | 7, 5, 6 => 0x20080709dd82009700082ea080201c2610700060100733828540970006010040384c20547000100e132f0240401700080304f040100e267000609e08098a812007000803008022acce1070008030080201c26107000600807080241c537000601004ba04c2009700078080709840120f70006011730384c200970006010040384ee4097002104018040100e26700020080708008020e7
  | 7, 5, 7 => 0x2008074584012027000bc40080201c261070006008131b0407009700020080778040120270008030080201c2a097005dc10040384c20097000600813080fc125b700080300709840543f70008030080211c261070006010040385586097000200e132084012027000dc10040384c0412700060105109840540970026c080709840040170020410071f040540970008408070984012027
  | 7, 5, 8 => 0x1943004098407e097000200813228941200700060101004818000e70006010040384ef409700060100709842f20970002008070984012317000600807300407e09700060080709a50120170002008131c09412127000609e080204c125b700080304f0401c262a7000803008022c426107000601004098e012b670006010040384ef0097001183008020404c0970021040180401c262a7
  | 7, 5, 9 => 0x6010bd098407009700060220809840700970002008079b8f82009700061aa07098405409700060100709824380670021030080201c120e70006010780201c140970006010040384ef609700060080709b90120170007440180404c20387000609e080201cc0097001a010040384c120270011830080984054097000200e10130a84a097000600807080fc120e70006010040384c12c57
  | 7, 5, 10 => 0x13c1004038544a0970006136040384c021270002008071704c8a0970008430040384c121270008010040384c8a257000803008038400c0e7000812208020f026107000100e131f8941212700060100709842f80970008030080201c26907000600807098fc12b670006010075e04054097000dc10040384c20027000609e080201c120e700194304f04010260970012c10040384c8a097
  | 7, 5, 11 => 0x7508200c0200e13700060100709843000970007440180384c203f700010c207098401201700060100409842fe007000200807bf04c200970002008610384c14097000343c040984070097000200813080e04a09700020080708164120e70011840080204c200270006046040388820097000100e13080941253700060080709842fa0170006010040384d86097000200e132282404067
  | 7, 5, 12 => 0x6008ac0384012017000612e080204c14097000200e13080080c00700060102d0984070097000601004c104c20097002641004038404a09700060100403898121c7000744018278200e137000853a200c0100e107000601004038430209700020080709a844a0970006008075f0407e0e7000600e130502402067002043004038281201700060089603bc0200970006168080214420097
  | 7, 5, 13 => 0x21010040384c4a0970002008071f042980970027430080201f0c10700020098509843080970002008072289812027000748c180404c200970008430040384c20097000618207098407e097000100e13080fc4a097000d40807098401202700060101015024000e70000030080201c06096000202610128240c0070006010040384f06097000609e080201d7c0e7000604604038404c097
  | 7, 5, 14 => 0x118401804010261270021040180401026007000bc42040384c200970006008b50384c12017000600813228e012017000609e086081c260970000030080201c900960013c10040384c4a0970006136042384c20017000200807c38401202700020dc0709840120270012c10070984012067000803004098407e007000601007098a8121c7000a4300403840120170008440180201c260a7
  | 7, 5, 15 => 0x80300802144261070008102080201c7c1070006011880201c2a0970008030080201ddc1370005c10040384c12027000200e13228a81202700060080705098120170008030080201cce0a700080304f0401026007000100e130480802127000601004080241c5b700080300803840540e7000200e2e09840120670002088040384c121270006010134504012067000801007098404a067
  | 7, 6, 0 => 0x8030080201c26b37000600e13050a812017000600807098080212700274100403840120270006010330984012067000100e1308097180970006010341984c20097000200810130941200700060080709aa41201700060080709843160170006010040384f140970003475890384c200970050c50080201c26097000200807128241c6270008250180401c2610700060d0080201c28097
  | 7, 6, 1 => 0x801004038404c257000dc30080201c2a09700020261015094120070006010a56681c1409700000080708008020e60006008071b040120e70008030080201c26b7700020080709e38120270012c1004038404c097000d430040384c12127000803008026342610700060080709a701201700060080709a507e09700020081324a28200970006010074e0981206700020088f1704c20007
  | 7, 6, 2 => 0x602e080201c2a097000003008038541206600060080709843240970006010040382b220970008030d50201c26107000200807128241c12700060100403ba0128d7000100e1308024040170006010070984320097000200e10130240406700060118f0219c200970002088040384c200970002008610984070097000200807170404c097000601004038241cb670011840180401026107
  | 7, 6, 3 => 0x601013450405409700020081308094125b7000600807098432a09700080100709840542570006010bd03980200970065010040384c2009700020080752040120270006010130829c12067000bc8c2004010261070006010040384c219370006026101c024020670012c10070984054097000601013050e01206700204300802028700970002088042384c200970008030080201d78107
  | 7, 6, 4 => 0x6010330984054097000600e13050fc12067002043004038287e0970006008075f0d8200e70008440180204c20387000200807300404a09700010c207098407e0970027430080201c121270006010bd03840120e70065c0807098401202700060220803840120e70006010040997870097000200807099248a097000200807098972c097000200e2e09840540970007440180401c200e7
  | 7, 6, 5 => 0x600810130e0120170006008ac038407e097000601007130240c12700060080708024028d7000604604098401200700060100403828128d70002008131c024041270006010074e098540970006010040384dd0097000343c0403840120e70006008070a8401201700020080708094120e70006010040982438007001941004098404a09700080300b02158261070013c10043081c26097
  | 7, 6, 6 => 0x609e08022b00e0970006008960384c14097000200e10130a81202700060100709914127c70006010340388820097000e8113f0384c2009700020081322824040070002008070d0284a097000200807cc84c200270002008070989412b670006144080201c4c0970002008070984330097002d008070d0404a09700080300802040000e7000100e131b0404a097000601013081ed4e097
  | 7, 6, 7 => 0x6008b50384c7e0970008508200c0100e1370006026101c0a8120170027430080201c20097000600813228e07e0970008030230201c26107000601013050e0540970006046040384c8609700060100716840120e700000300803854540960008030080201c2658700020080709e6820097000a43004038407e0970006008072684c140970008030080201c261c70006010071104012067
  | 7, 6, 8 => 0x13c10040385412027000200e132484012067000600807050987e09700060108f098400c0070008010040384c8a0270027440180201c20017000003008021441409600060100409841f00070006008130502402007000100e131f82404127000844018278100e137000a4304f040100e097002744018040100e0a70007440080384c2025700060100403843360970006010130829c54097
  | 7, 6, 9 => 0x6008ab338401201700060080709aa47e097000848c180204c200970006010040384f3a0970006016170201c26097000601034038404c097000200813080e01202700060080722824020e7000601007082141206700036ac040384c200970002008075f0404a0e7000bd3a080201c20097000217a07098404a0970002338070984012027000441007098404a097000100e130802404537
  | 7, 6, 10 => 0xbc080709840120170043030080204c20097000bc10040384c140970012c1004098401200700060080709a707e09700020080709a8412027000218207098404a09700060084709840120170606010a50204c20098000600e13050a87e0970008030040384c140170020411a00201c20097000bf3e080201c261070006010040384f3c09700078080709840b8097000609e040389812017
  | 7, 6, 11 => 0x20082e09840120070007430080384c8a0970006008b10984012017000801004098404a007000601007130a81212700264100403840120270006010070984342097
  | 8, 0, 0 => 0x6010cd0201c2009074000001804010263804849c003a040100e1308094130000013c10040384c120270006010040384c2009bec00030080201c261078826000184d820080709824250000c534080709840120180020430080201c264504c00030080201ede1308026000180201c261004804010000c020080709842a0098000000807098407e0901380010a50201c26100480a0001804078080709914130000c0200e13080e054098
  | 8, 0, 1 => 0x600807098407fa504c00118080201c26101282600018026900e13080fc130000c26c10040384c20098000004018040100e1322b80000180201c263f04849c001804294080709824250000c0111e072684c2009806a4430080201c261004c8003008528102667080260001804010c20709840130000c68c100403840120e8000003008038404c2a04b80030080223c0e130484a000000c02008132282400e000c0200fa20984012068
  | 8, 0, 2 => 0xdc30080204c20090040034c18040100e130802600018058200807080241d000a18609e080201c260980002008079b84c200901400030080223c0e130802600018040100e136f840130004086010070984012068000609e08026900e1304c0003008c78100e1308026000000c0200813080e012e000c26c10042384c20098000200807098404a0907400042200c0100e1308026000000c0100e1308024a6e00000609e080201c2a097
  | 8, 0, 3 => 0x8030080201c261a08400030080204d541053826000004206010040384c12e000c0229a04098407009800060101e0201c202604c0003008578100e132282600018040100e130480825000000600807098407e097000634e080201c261004c000300803e88261015026000000c02026100481800e00040100e5609840120280027430080201c261004c00030080201c2610c5826000000c26410040384012e00043340807098404a098
  | 8, 0, 4 => 0x8030080201c26101c400030080201c2610049c200000100601007098400ce000c0200e1308098120680020430080201c202604c00030080201c26109d02600000040100e10048081ce00000609e080201c260970002008071e04c202504c0001a180201c26100480600018278200e13080240d000100dc30080201c261080006010040384c21a804c03430080201c2667080264000d0c020080709828130001b86010040384c86098
  | 8, 0, 5 => 0x60100709aa8200903400016080201c2610128260001827820080709824010000c020080709840120280006010040384c21a904c000304f1402008070982600189040100e13080240500000060100408098120070020430080384c202a04c00030080201d7c135482600018a68100e13080fc130000c13c100403b60260980000030080201c120e31380030040384c203f0480200018040100e13080241f00000020080709840b2097
  | 8, 0, 6 => 0x601007098404c2a04c00030080201e6e130802600018040100e13d6840130000c13c100709840540980006010040384c21ac04c00030045581c261004806000000c02008070483824e00040100ebe09840120280006010040384c21ab04c00000200c020080708099c00000c02026101502400e000c02008070991412018000609e080201c202604c000304f04534080709826000185a020080709914130000c02354040384c20098
  | 8, 0, 7 => 0x30080201c200907380000650c020081308025c003a040100e1308024050000c0215e04038404c098000609e080201c261504c0001a180401026101c0260009d100601004038401300000060100403980200970006312080201c260909400030080201d541013026000180401c26aa081ec130000c0200807550410a0980006010040384c21ae04c00000180401026100496dc00460c020080709840130000008030080384c202a7
  | 8, 0, 8 => 0x10040384c4a0909380030080201f60130802600018040780813080240100000060100403868140970008030040384c200900c0000018040100e1304ad9c00200c0200807098281300000061680403868200970000030040384c6c1004b8004018040100fa20984200018040100ebe09824250000c0200e1355040540980006010040384f5e1004c0004018cf820080709842000185a0200e13080240d0004086168080201c20098
  | 8, 0, 9 => 0x30110401c261004b80118080201c26100480a00018045340807080241d000068609e080201c260980008030080f0100e13084000001d10060100709841c001888820080709840130001088030080201c261080006010040384c214c04c0010218040102610048020001887820080709840130000c0200807d904c20098006c430080201c261004c0001a180201c26101f826000184c82008070984013000040134807098404a098
  | 8, 0, 10 => 0x6168080384c202a04c000304f04010261004802000000687808070984012e005006010040384c200980000030086081c261004b80000080201c261012825c003a0c020080709824250000c02008075f04c200980024430080201c264504c00040810c02008070984200018040100e101302403000040100e1308024040e8000bc30080201c261004c0000018040100ebe08039c0018040111e075e040130000c2d01004038404c098
  | 8, 0, 11 => 0x200807098404a09004000304f04011560709826000200c0200807098404d000040100e3c09840120280008030080201d941308400040182782008070984200018040100e1322894130004886010041e04c200980006008ab0384c203f04c00108200c020080709842000184d8200807099601300004011b8070984012028000803008960100e1308400000200c020081308001c0018040100e13228fc130000433408070984012028
  | 8, 0, 12 => 0x6010cd0201c260909400122180582008130802600018046cc080709840130000c0215e0409840120080006010040384c200935c00122180401c26100481a000000c020080709a5012e000c3649e080201c260980000030080224c0e1304b80010040384c202575026000000c0100e132282402e00100601004098407009800060100409aa8200900400030080201c26109082600008a68100e1308094130000c020080709842fe098
  | 8, 0, 13 => 0x24430080201c202604c00030080201c26108b826000180201c26aa080c813000100609e080201c26098006d430080201c261004c00030080201c20268e026000180401c2610128240d0000c13c10040384d86098002104018040100e1304c0003008da0100e1308026000200c0215e040384c21000100600807098407e0980003430080201c20090740012218040100e135c0260000b040100e1308024050001006010040384d54108
  | 8, 0, 14 => 0x601004038404c3f04c00030040384c20380480600018040100e1308024390000c0200813080240200800000300709840120103380030080384cce100481a000000c0200e13050240ce000020430080201c140970006168080204c200900400030088d8100e1308026000370c0100e1308024030001b86010040384c140980059430080201c261004c0000008021840e1308025c00180401c263e080240d000408601004038f820098
  | 8, 0, 15 => 0x8030080201c261000c000309b040100e132282600018040100e1013094130000c020080709840b80980008030b4040100e130840000018040100e132f025c0018d1820080709840130000c0210e0403840120e8000601004db01c261004c000001804011580708025c00000c25c10040984012e000c02c10040384c1212800020088f038b8261004c00122180401c2610150260001805820081333840130000c02008dc0384c20098
  | 8, 1, 0 => 0x6016080201c261004c00030080384c7c1015026000180201c26101fedc130000c020088f0384c8a098000003004038404c0900b80030080384c202a12826000000c02008070509812e0004013480709840120280000010040384c120209380030080b0100e1308026000000c02008b50384c12e0000060100409914700970003410040384c202504c000002110060080709841c00001486010040384012e000e86010040384c20098
  | 8, 1, 1 => 0xdc30080204c203804c00010045581c26101282600000040100e130802404e000c26c100709840120680006010af0201de01004c0004018040100e100483a000000c020080709a7012e00dc86010040384c2009800000300709840540900b80030080384cce1015026000000c0100e13228fc12e0000060100709828540970006010a50201c264504c0037018040100e1308026000185a020080709afc130002582008070984012028
  | 8, 1, 2 => 0x60101e0201c260a04c0000018040100e1508025c00180401026101f824010000c26c1004038404c098000003007098407e0903380374180401026100480200008a68100e1308024050001b8600807098407e09800020080709840120200400000180201c263f3f025c00910c020081308024010000c0200807099141202800060108f0384c200903400030080201c261004be2000180201f44130802403000000601013080e012067
  | 8, 1, 3 => 0x20430040384c200900c00030080204c202504802000810c02008070982813000100200807098404a098000609e080201c263804c00030080201c26108082600018040100e1308694130000c28810040384c2009800000304f0401c260903380030b4040100e6708026000000c0200810130e012e0000060100403840128d700060160852810261004c00040910c020080709842000370c13c10040384c130000c0100e13080e07e098
  | 8, 1, 4 => 0x30040984012010038004018040100e1308096000004e88030080201c20e000c6f0100409840120080000030080204c14090038037618040100e13080260004b0c02008070984013000000601013080e0540970003431890201c261004c0007418042940e1308026000000c0100e4d0984012e00a186010040384c200980000030044b01c261004b80030080223c0e1013026000200c0200807098407f0000c26c10070984054098
  | 8, 1, 5 => 0x40180201c261000b8003008022f8268a08026000180201c261013024030001006010040384cce108000004018040100e1305380030d5040100e1308026000000c13c10040389812e000006010045599c20097000609e040384c200900c0004018040100e131f042000000c0200807228241ce000c0211e07098405409800060100709840120203400000180201c20261f825c001804294080708098130000c02008071704c20098
  | 8, 1, 6 => 0x60100403af8264504c000300852b340e130802600018040780813080e013000068200807098401202800061de080201c261004c00030040384d54100480600018040100e1013024050000c0200813080e0125b80006050080201c261004c0000018278200e1315025c0018c4820080709914130000006010045884c20097000005e080201c261004b80010040384c2025048c6000000c01c2610150fc12e000006010042384c20097
  | 8, 1, 7 => 0x20430040384c203f04c00030080201c27bd0802600018040100e10136b8130000c0227e040384c200980006136080204c2009004000304f040100fa20982600000040100e132289412e004086010040984070098000003008038401206073800009104010781308025c00180401c261015024050000c2bc080709840120180006010af0201c260a04c00030080201c2610c8826000370c0200807080241d0000c0100fa2098407e098
  | 8, 1, 8 => 0x2380040384c2009014001021827820080709826000185a0100e1308024030000008030080204c203870006011bf0201c261004c00030b4040100e130502600018040100e13080251b0000401156070984012028000609e080204c203804c00030080223c2610048020000d0c020080709824250001d06010040384c8a0980003430084701c261004c000308627820080709826000200c26c10040384c210000c0200813080e37c098
  | 8, 1, 9 => 0x70830080201c261004c000001827820081304801c00080201c26101c09413000000601007080a8120e7000001007098404a0903380030080201c264908026000200c020080709e18210001006010044781c26108000e831890401c261004c00000180204c203f04801c001804294081308024010001b8200807098404a0980006010075f04c20090340038218040100e1308026000080201c261a08094130000c02008070982812018
  | 8, 1, 10 => 0x609e080201c262604c00000841006010040384dc00080201d7c1324840130000c02340040384c200980003430080201c261004c00000200c0100e13080fdc00200c0214a040384c210000c0100e13080987e09800060100409aa8203804c000001804010a21308025c009d1006010040384c21000002041004038f8200970000030080201ddc1304b8003189040100e1013026000000c02008073382812e000c13c0807098407e098
  | 8, 1, 11 => 0x600807098407fc704c00030040384d54101f826000002306010040984012e00000200807080984a0970006100080201c261004c0003008668100e132282600018027180e130802403000047140807098404a09800060100409840120200400040080201c26100480a0008c0c02009a40384c130000c02008075f0404c098000601004e201c261004c00030080201f86130802600000100609e080201c26e000c0215e040984070098
  | 8, 1, 12 => 0x6390080201c261004c0007418040100e1013026000185a0200813080e0130004606010070984012068000609e08578100e1304c00010040384d54102c82600018040780807080241d0000c0210e040384c2009800000100709840542504b80030af0201c26101f826000200c020080709840050000c13c10040384d540980000030080201d781004b8001a18058100e1308026000180401d7c13080a81300000061aa040384c20097
  | 8, 1, 13 => 0x2043008668100e1004c000001804010200900039c00080201f441308094130000c02c10040384c8a098001184018040100e1308400122180201c261004806000910c020080709828130000c36410040384c2009800000300b02158261004b8004018040100e130484a0000d1d02008070984013000e486010040384c200980006010070984012060740010218040100e100483a000180401026101c024030000c02380040384c20098
  | 8, 1, 14 => 0x203c040384c202504c00030080201c260a1282600018040100e130830c130000c0200e3c0984012068000004018040100e1007380030b427820080709826000000c08c08070984012e000c13c100403840120e80023030080201c202604c001181804534080709826000000c02008070982438e000c0200807098287e09800062ac080201c261004c00030b40201c26101f826000910c020080752040130001006010040395826108
  | 8, 1, 15 => 0x803189040100e1308400030040384cce1004806000000c0100e130502402e001788010040384c200980006010cd0201c202604c00030080384c202a0483a000188282008070984013000408200807098404a098000600807098f8200900c00118180401c2610150260009b04110080709840130001006010040384c200980006010040384c21ca04c000318904010261004802000180201c261012824030000002008070991412027
  | 8, 2, 0 => 0x200807098404c2504c00010040384c20090146200018040100e1308024630001b82008070984012028000200807098682009014000004b040100e1308025c004f040100e13080941300010060100403af826108000bc4018040100e130840003008578100e100483a001cb0c02008070984013000000200813080941200700060080709978200900c000300b0401c26100481a00018040117c1308024010000c020080755040120e8
  | 8, 2, 1 => 0x3008020cc261004b80010040384c2025c2026000370c020080709840050000c0200813080e07e0980006016080201c202604c00030040384c203f0494e0003a0c02008130802401000040100e13080e0120280006010071e04c202a04c00000080384c200901019c00820c020080709840130000002008071704c200970024430080204c203804c000001804010268a08025c0000100200807098404ae000c02398040384c20098
  | 8, 2, 2 => 0x639a080201c261004c0006e18040100e130484a000184d8100e130802403000000200807080981202700244304f040100e1304c000309b040100e130502600008578100e1308094130000c02c1007098405409800060100403840120107400030080204c203812826000201d06010040384c21000488600807098407e0980000030080201d382604b80030b4040100e100483a000080201c26aa08094130000c02008070984013718
  | 8, 2, 3 => 0x2009850384c202504c000408c0c020080709842000180223c0e1308024030000c020088f0384c1409800000100709840540901380030040384c203f12826000000c28810040384c12e000c023680409840120080000030080204c20a704b8003008d201c26100481a000000c01026101c02402e00000601007098240c1270000030080204c143804b80030b4043340807080260008c0c020081308024010000000030080201c2a096
  | 8, 2, 4 => 0x6010040384c21ce04c00010040384c202504806000189302008070984013000040100e130802404db80006010075f04c821004c00168080201c261012826000370c020080709840130000c13c10040384c7c098000614a040384c200900c00030040384cce101f826000000c0100e13050fc12e000c0214a040384c140980006010cd0204c20090040004018040100e130803a0001827820080709894130000c0100e131f0407e098
  | 8, 2, 5 => 0x60100709840120600400000080201c264908025c0018040100e1305024050000c02088040384c200980000030080223c26100038004018040100e3c0984200018046900e13080a813000000601007098a8121270000030080201c441004b8008c200c020081308026000080201f441308024050001006010cd0201c2610800000304f0201c260900b8003008668100e1358026000182782008070999c130000006010040389812127
  | 8, 2, 6 => 0x6010044784c203804c00040180582008070984200018040100e101f8241d0000c02182040384c200980020410040384c2009014001d6080201c261012826000000c02008070809812e0048860100403840120e8000215e043081c261004c000300b04010261004802000184d8200813080e013000000601004038410a0970006011c50201c261004c00030040384c200901006000080f0100e1308024050000e88030080201c26108
  | 8, 2, 7 => 0x40080201c261001380010040384c20260480a0001804078080709824250000c13d36080201c260980013c10040384c200901400000180204c20381f825c0018042940813080e0130000c0229a04038404c0980006010044781c26a104c00010040384fa0100480a00018040100e10128241d0000686010040384c8a0980000030080384c20093e3800309b0201c26101f826000000401026100480800e000c73c10040384c20098
  | 8, 2, 8 => 0x3008668100e0a04b80010040384d54100480a00018040100e1308024b70000c0100fb00984012018000614a040384c203f04c000de080201c26100480a0001827820088f0384c13000488200807098404a0980000030040384012010738010218040100e130484a000000c0200807050241ce000c0200e13080a81200800060088f0384c203f04c00000182782008131c025c0018cf820080709840130000006010040384c2a097
  | 8, 2, 9 => 0x74430080201c261004c0000018040580e1308025c0008578100e1308024050000686010070984012068000610c080201c261004c0000018278100e131f825c00000e86010070984012e000c13c10a50201c26098000609e080201c2a1004c00030080204c20380480a00018c482008070982813000d8860080709840120180008430080201c261004c00010040384c203f12826000000c02008130480024e000c0219a040399c20098
  | 8, 2, 10 => 0x609e080201c260901400030080201f321308026000000c02008130802400e000c020080709840123b8000000807098404a0900b80010040384cce101282600000040100e130509412e000c0100e13080fc120280006010040984071ac04c000300403af826100480600018040100ebe0982813000040100e131f0404a098000803008026900e1308400000200c020080709849c00810c020080709840130000c020080708098128d8
  | 8, 2, 11 => 0x300802040700907380030085581c26100481a000810c02008ab0384013000040100e13085404a09800020080709840120200c0003008578100e130484a000200c020080709914130000008030080201c26107002d010040384c2009014000309b040100e100483a000080201c26100480abd000068601004038404c0980006010040384fa01004c0010818040100e13080260001804748080709840130000c26c10040398020098
  | 8, 2, 12 => 0x3004038407e090738003008528100e100483a00018c48200813080e0130001006010040384c200080000030040384c203204b80000080201c2610048c5c001837820080709840130000c020088f03840120e800060114d0204c2009004000002f10020080709841c0018578112c07098401300006860100709840540980020430080201c269004c000100403dbc2610128260003a0c0100e1308024030001d06010040384c14098
  | 8, 2, 13 => 0x6010af022c4261004c00040180401c26100481a000000c020080709b0c12e000c02008be09840700980026c10040384c202504c003a618040100e1308026000180201c2610048041d0000c02008070982402128000006e080201c2610013800001827820080704839c00185a020080709824250004606008070984012018000200807098404af504c0006e18118100e1308026000184d8217a07098401300010060114d0201c26108
  | 8, 2, 14 => 0x214a040384c202504c00000180201c265e04805c0018040100e1308164130000c2d010040384c200980006008075f04c203f04c001021804010a21308026000188893c10040384c130000c020080708024040e800020088f0384c202504c000310f2782008070982600018668100e1308024030002e86010040384c200980006010cd0201c260a04c0003008026140e130802600018042ac0e13080a813000000200813080e04a097
  | 8, 2, 15 => 0x6010040384c20091ec00040180401c261015026000080201c26101f8240500000060100403a2c200970003430080204c2009004000004f040100e1312825c00000c02008077804012e0048820080709840120280008030080201c202604c00030084781c5a1308026000182782008075f04c130000006136040384c200170006008071e04c200900c00074180401026101c026000001086008070984012e00000100e13080fc4a097
  | 8, 3, 0 => 0x30080384c8a0903380010040384c7c100480a000370c020080709914130000c02009c60384c20098000e8304f040100e1304c00030eb040100e1308026000080201c261012824050004606010040984070098000612e080201c261004c000300b0201c261004806000000c1a010040384c12e000c02008070984012558000801a18040100e13084000300b040100e1305026000370c020083309840130001d0600807098407e098
  | 8, 3, 1 => 0x7440180401c261004c00118182782008070982600018040100e1308024a70000c0100e13080fc120e80006010040384c7e090940003189040100e100483a000080201c27ad0809413000460600807098407e0980006010cd0204c203804c00000040384c200901005c00080201c2667080240500000020080709828120270000010440201c261004b800004610060100409841c00910c020080709824250000c023a8040384c20098
  | 8, 3, 2 => 0x28030080201c2009074000300403af8263608026000370c0200e13080240d00000020080708094120e7000dc30081a01c261004c0012218040100e130802600018042bc080709adc130000c3340807098407e09800060100403af820090740000018040100e4513025c0018040100e131282425000000d430040384c20097000609e080201c26090740001818040100e1308026000080201cac1308094130001006010045581c26108
  | 8, 3, 3 => 0x13a18040100e1004b80312080201c26101282600018058200813080e0130000c75810040384c200980008030080204c20090040003004038f026101f8260001827820080709824390001b8601004038882009800060100709840700903400000180b820080709825c00000c0200e13228a812e000c01348070984012018006e830080201c261004c00000180201c260900849c0018278219a040384c13000ea86010040384c20098
  | 8, 3, 4 => 0x60164f040100e1304c00030080201c265e08026000080223c0e130802405000eb86010040384c200980000030040384c200900b800100403af8261012826000000c0200e10130240ce000c02c0807098407e0980006378080201c261004c00000080204c203804809c00370c020080708098130004d82008070984012028000e830080201c20090740001a180f0100e130802600018040100e1308094130000c13c1004038f026098
  | 8, 3, 5 => 0x23030080201c2009074001221804294081308026000000c02008075204012e001b86010070984054098
  | 9, 0, 0 => 0xc0219a040384c200980c020080709840120e84606010040384c200981d06010040384c20098000200807098404a0970c02008075f04c200980c62410040384c2009800060100403840120e70c02008072b04c200980c02008070984012028000609e080201c26097000600807098407e0970c0214a040384c200980c020088f0384c2009800060100409840700970c26c10040384c20098
  | 9, 0, 1 => 0xc0200807098407009800060100709840120671b86010040384c200980c020080709868200980006010040384c8a0971006010040384c200980c02008ab0384c200980686010040384c200980c0229a040384c200980c020080709840120080006010040384c200970c02009a40384c200980006010040384c1212700020080709840120270c02c10040384c200980c02008071e04c20098
  | 9, 0, 2 => 0xc0200807098404a0980c0200807098407e0984886010040384c200980c020080709840120180c2d010040384c200980c0215e040384c200980c020080709aa8200980008030080201c261070c0200807098404c0980c13c10040384c2009800060100409840120074086010040384c200980c0203c040384c200980c0200807d104c200980006010070984054097000601004038404c097
  | 9, 0, 3 => 0x60080709840120170c02008070999c200980006010040384c140970c0200807098f820098
  | 10, 0, 0 => 0x6010040384c20097
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 58
  | 6 => 67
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
  | 0, 0 => 0x1f801fe00fcf0f0f0f7878000000ffff80000000000000001f8007000c00000000000000003fffe01fe01fe0ff200007e001c0038888888c45fff000000000000000000000007fff80000000000000000003f003fc01f80000000000
  | 0, 1 => 0xffffffe000000000000000078003f0e0f87180000000003ffffff8000003fffffffff9ffc00038001c1fffffffc0f001fffffe00fcfffff0f7ff800038000e001c444444622fffffffffffffc0000000000003fffc000001fffe000ffc
  | 0, 2 => 0x1fffe01c003ffff888fff8000000fffff07fe07fe3ffc0001f8007000f333222399e0000fc00380079998000cccf0007e1c1f0e3ccccccce67878e38c1ce60d800000000000000007fffc03fffffc1fe41e38e307398375555555aab
  | 0, 3 => 0x7e001c003ccccccce6780000000000007fff80000000000007fffc03fffffffffe1e3fffc73983600000000000000001ffffe0000000000000003f000000066660003330007fff807000c0000000001ffc0000000001fffffff000
  | 0, 4 => 0xffffffe39cc1b000000000007ffc0f1f078e19999998cc0007fffffffffc0000001ffe0000e000380079191111c8f001fffe000000ffff00000078003f0e0f871e6666664000007fff8000003fffffffffe0000000000001ffffffffff
  | 0, 5 => 0xffe0000000000fffffffffffff0000000000787878780000000007fffc03c003c01e05ffffffc00003e007e007000000000039cc00ff00ff07f97ffffff00007f807f807c0343ffe078f83c73fffffffffe1e00000000001ffff555000
  | 0, 6 => 0xffffffffffffffffffff800000ffff00000066660003333ff80007fffffffffffffffe0000003fffe01fe01fe0000001f801fe00fcf0f0f0f000000ffff00000055550002aa0007fffffffffc00000000000000fc0038007ffff111ccf
  | 0, 7 => 0xffe0001ffffff0000fff801f80000000000066666664003ff81f8707c38c00000000000000000000001e1e1e1e000ffff801fe00fc00000000007ff0000ffff807ffffffffc8007fff8000003ffffffdff9ffc0ffc03fe061e1e1e10f0
  | 0, 8 => 0x1f801fe00fcf0f0000786000fc00ff007e7ffffffffffc38e39f18cf915555554aa9ffc0000000001fffe0000000f1c71839cc1baaaaaaa8000000000e000706060606303c0000007fffc0330033019840000003fffe019801100cc2
  | 0, 9 => 0xf1fffe39cc1bffffaaafff80003f000e001ffffffffffc007fff8000003c3c0001e18003fffc0000000001fff003001ffffffffffffffffffff80003f000e001ffffd557fffff800000000033333332001ffff03ffc7ff86666eee330
  | 0, 10 => 0x7e0000000ffff0007fe000fc0000000078780003c30007fffff803f00000000001ffc0fc3ffffc60000000000ffe0001ffffff000000000000003ff00ff81f87878783c00000007000383c3c3c3d81e0000fc00380071111111ccf
  | 0, 11 => 0xfe07e03e0f1ccccc333666078ffff1ce60dd5555556aafff81f80000003fffffff9980000003fffffe0000000003ffe07fe01ff030000000000000fffffffffffffffffc003ff80000000002aaaaaaa0001e38e307398375554000aa8
  | 0, 12 => 0x1c000e0c0c0c0c607fff0000ff1ffe00003bb8003ff81ff807fc0fffffffffffffff00003fe07e1e01e1f0c0000001ffffffffff000001800038000e00180000000003ff80000000003fc03fc0001e000fc383e1c79998000ccc
  | 0, 13 => 0xffffffe000000ffff0007fe0000000ffff807f807f83fcbff80000000003fffeaaa001e000fc383e1c66666666330f01ffffc1f0e300000000000000000ffff807f805503fcbc38000718cf93fffffffffe1e3fffc739837fffe000ffc
  | 0, 14 => 0xffe0000000000cccc888800078ffff1ce60dffffd554003ff800000000000000001fffffff03ffc7ff8eeeeeee774001f801fe00fc0f0f0f0878780fc0f1f078e66666664cc00001c0007000fffffffffffe000fc3ffffc60000000000
  | 0, 15 => 0x1fffe000000ffff5557fe07800001ce60d8000555400c0000007ffff83030303181fffffffc0001fe00000000000000001ffff00aa00aa05510000000ffff807ffffffbfcbfffe07ff8fff000000000000000fc0000001fffe000ccc
  | 1, 0 => 0xf0007e1ffffe3ff00ff07f97f8fffffcfe7dfffff777fffc001f8707c38e22222231161e38e30739837ffffffffff001fffe01c0038888888c45ffffc000000007fffffffc33ff81f8707c38ffffffff99fe000000000001ffff999000
  | 1, 1 => 0xffffffffffffff0f0f0f78780000000000007f807f83fc03ffe078f83c700000000001fff8e30739837fffffffaab0000701c1c0e3c8c8c8ce47800fc00ff007e6060606303c3c01f8007000ffffeaab99fffc0ffc03fe0614141410a0
  | 1, 2 => 0x1f801fe00fcfffff0f787800ffff0000007f800003fc3ff80000000003ffffffe007e0001c38061c088888884440f1ff1839cc1bfafaaaafd787ffc0f1f078e11111110883fffe007f803f3fffffffe1e1e00e00038007555555588b
  | 1, 3 => 0xf0007e1c1f0e3fffffffe67800038000e001d5555556aafc001f8707c38ffffffffffe1fffe3c7f9e3f7777777bbbfffffffffffffffff0007fe078e3ff1cff8dd5555556befc001f8707c38fffff33399e1e38e30739837fffff5faab
  | 1, 4 => 0x1f801fe00fca0a0a0a5058000000ffff807fe67fe7ffc007e007fffff3ffc3ffdfffe0000038001c19999999c0ff0007e1c1f0e3cccccccfff878e38c1ce60dffffd556aac3c71c60e7306e8282829417ffc0fc383e1c7fffffff000
  | 1, 5 => 0xfffffffffffffff00ff07f97ffffff00007f80550054024007fff8000003fffffffff9e000fc383e1c7f9f9f9fccff01ffe1fff0fffcfcfcffe7fffffffffffffd5555556aac3c71c60e7306e22222231160000e00038007ffff11188b
  | 1, 6 => 0xf1c71839cc1baa00aa05517871c73e319f2000000000003c71c60e7306febebebf557e03ffff83e1c7ffff999fff001c70039c01ba8a8a8ad45fff03ff00ff8187878784000007e007f803f3c003c01e040000e007398075511551aab
  | 1, 7 => 0x1c71801c003aaaa888d55fffffffffffffe666666733c0000007fffc03fc00001fe1e000fc383e1c78181818c0fffffffffe00fc00000000007ff00000000007ffffffd553ff81f8007000ffffffff99e1e380007000315555555a0b
  | 1, 8 => 0x1ffffffffff0000000667f8703f0e3f9f3e6666eef33c3fffc78ff3c7c00000000001e38e307398360000000000f0e0001c633e400005550007ff00000000007fffff800000000007fffc03ffc3ffdfe41e380007000314141414a0b
  | 1, 9 => 0x7e039cc03ffccaa8fff878fc0f1c060c19999110cc3c001f87ffff8fff33ff3fffe0071cf8061c0aaaa8885540f1fffe39cc1bffffffffff80000000000007878787bc3c3c71c60e7306ffffffff5561e38ffc7398375f5f555afb
  | 1, 10 => 0x1ffffffffff0000ffffff80003f0e0e071e666646733c007fff8000003ffffc3dff9e000fc383e1c7ffff999fff0fff81e3e0f1c30303031807871c00e300722aaaaaa94103c01c0007000e2222223117ffc0ffc03fe061e1e0000f0
  | 1, 11 => 0xfffffffffffffccccccc8000000000ffff807ff87ffbfffc38e39f18cf915401540aa1ffff003fc01f9e1e1e1ef0f00000000000000000000000000ffff000000787878780003c7ffffff33ffffffebfffe003f000700031e1e1414f0f
  | 1, 12 => 0x1ffffffffff00000007fe0000000ffffffff807f83fcc0001c0007000f333333399fe1c00038c67c8aaaaaaa554001ffffffffff55555557fff8003f0e0f871e6667fff33fc001f8707c38ff3f3f3ff9e003f03ffc01f9e7e7e1ef3f
  | 1, 13 => 0xf01fffffff0fffffffcffff878e3fc1ce60df7775557bbffffffffffffff333222399fe000fc383e1c7fffff9fccf001ffffffffffffff0007ff800ffff00000000000003ff03c71c60e7306eabfeabf55e1fffe3c7f9e3f5555555aab
  | 1, 14 => 0x1ffff00ffffff07ff078e38c1ce60df7777777bbc0001f8707c38c000000199fffc0ffc03fe0600001e10f000007e1c1f003cccccc8e678000000ffff807faaffabfd83f80000f83c700000ccc001e000fc383e1c79801980cc2
  | 1, 15 => 0x1ffffffffff0000000555878e38c1ce60dffffd557fffc001fff07c38f3f3f3339ffffc0003fffffe00015550030f1ff1e3fcf1faaaaaaaddd800e38c00e001c444444622fc000007000383030303181fffc0003fffe000000000000
  | 2, 0 => 0xffe0000000000ffccffc800000ffff0000007fffe667ffc007ffff000383ffff031ffe1e3f000700031ffff555f0ff0007e1c1f0e3ccccccce67800fc00ff007e7878787bc3c0000000000000ccccccc660003f003fc01f9fffe000000
  | 2, 1 => 0xfffffffffffffffffaaafff800fc0fff07fe7878787bcfc007fff807000ffffc001ff8003f003fc01f9ffffffff0ff01ffffc030e0ffff4447fe7871c73e319f222222221113c001f8707c38c0000000001ffc0003fffffe00001e1003
  | 2, 2 => 0x7fff8003f0e0f8718000000333c3ff1c60e7306eeeeeeef5561e0000073983600000000000000001ffff00f0f0f0f00078003f0e0f871e67fe67f33c3c7fffffffc6ffffffebffe1e3fe3c7398377777555bbb
  | 2, 3 => 0xf1c71839cc1bffff0000007ff03ff00ff81878007803c3ff80007fffffc0003fc0004003f03c0000006666000330fffffffffffffffff000000000ffff0000007ffff87bffc3c71c60e7306eaaabfff55600000000000000000000000
  | 2, 4 => 0xfff81e3e0f1c3300330198780ffff0000007fffe667ff03ffe078f83c700000ccc6601e38e30739837fff5fffaab0fff81e3e0f1c333300019800003f0e0f871c444444733fff8000007fc0c00003c20000000003fffff9fe01ffeff3
  | 2, 5 => 0xffe07e001f0030f0f0f0860000ffffffffff87878787ffc0000007fffc03fc03fc1fe40000000000001fffe000ffc0000001ffff0000000000000000000ffff807f99ff9bfcbff80000000003fffffffff80000003fffe01fffffffff2
  | 2, 6 => 0xffe07e1c1f0e3ccccccce67800fc00ff007e00000000003c3fffff18cf93fffc001ff8003f003fc01f9ffffe1efff001fffe000000ffff0f0ffe000fc00ff007e79f9f9fbcfc007fff8000003fffc03fffa003f003fc01f9e1ffe1ff0f
  | 2, 7 => 0xfff0fff000000fc00ff007e7afafafbd7c3c7fff8e7306ffc02a81fe4003fffc000001fffe000ffff0e0001c633e4000000000000003ff00ff81800000003c0007fff8000003fffcccdff81e38e30739837f5f5f5ffaf
  | 2, 8 => 0xffffffe0000ff000f000806800ffffffffff80000003c3c3c7fff8e7306fffffebfffe1e3fffc7398375555555fffffffffe39cc1bffffffffff8000000ffff8000000003fc8007fffffffffc0000001fe5ffff003fffff80000000000
  | 2, 9 => 0xffe0001ffffff0000f0f001800fc001c000c7878787bc3c3c71c67fffc6ffeabfebff6003f03c7c1e380000000330f0007e1c1f0e3ffff00000078003ffe0fff1e66666673ffff81ff807fc0c3030302181ffc0000000001ffffe1e000
  | 2, 10 => 0xf0007e001c003ccccccce6780000000000007ffff878003ff80000000003bbbbbba001e000fc383e1c7bbbbbbbddf001fffe00000000000000007800070e319f02aa22aa1553c38e39f18cf914141414a09ffffffffffffe0000000fff
  | 2, 11 => 0x1ffff00ff00fffff9f80000000000000000000003c001f8707c38ffff3fff99fffc0000000001fffffff00d000070001c003aaaa888c45fff00000000007fffffff33fc001f8707c38f3f3f3f39fe1e38e307398375555555aab
  | 2, 12 => 0x1ffff00ff00ff07ff800e38c1ce60dc4444446aafff81f87ffff8fffffffffffffc0000000001f5f5f5f000ffe0000000000ffaaffa800000fc00ff007e00000003c3c3c7fff8e7306fc3c2829e1fffc0000000001ffff999000
  | 2, 13 => 0xf01ffffffffffcccccccffffff00000000007ff87ff8003ff80000000003f3f3f3e001e1c71cf8c67c80000aaa5540f1fffe39cc1bcccc888e67878e38c1ce60ddddddddeeec007fffffffffcccccccdffe003f003fc01f9e1e1414f0f
  | 2, 14 => 0xffe0000000000fffffff8787ff000000000060606060003ff80000000003fffffffe1e003f003fc01f9e1e1e1efff0000001ffff00ff0fff0ff97871c73e319f22aaaaaa8000007e007fffff00000000001e000fc383e1c79999111ccf
  | 2, 15 => 0xf0f0f08787ff000000000078780000003fff1c60e7306c0000000001ffffffc0001fe019801900df0e0001c633e40000fff801f870070e018702aaaaaa9113ffffff80003fc03fc0000181fffe3c73983f5577557aab
  | 3, 0 => 0xf0007e1c1f0e3ccccccce6780000000000006666666733c007ffffffffffc3c3c3dffe003f003fc01f80000000f0f0f1c71839cc1baaaaaaafff800fc00ff007e78787fffc3c3ffe078f83c70ccccccc001ffffffc00000001fe01f00c
  | 3, 1 => 0xf01ffe1fffffffffcffffff878e38c1ce60dd5555556aac007e007f803f3f3f3f3ff9e003fffc0000000000000ffc00000000000000000fff801878e38c1ce60dd7d7d7d6bec007fffffffc03fffffc1ffc0000fc3fffe07ff99ff1fff
  | 3, 2 => 0x1fffe000000ffff0007fe078e38c1ce60d80000002aafff80007fffffc0003332007ffc0000000001fffffff330fffffffc1f0e300000000007ff0000ffffff80007ffc0003ffe07800007000cc00c001ffffffc0001fe01fe01f000
  | 3, 3 => 0xfffffff80007fe38c1fe78fd5555ddeaafc38e39f18cf915554000aa80000000000001fe00000ff00fff8003e001c33333331807ff000000000066660000003fffffffffffffc3c3c3c000003fffffffffe01fe01ffff
  | 3, 4 => 0xf01ffffffffe3ffffffcffffffe3fcfcfe7dffffffffbbfff800000000000003ffe0001e3fe33ff99fff5f5f5ffaff01ffffc1f0e3ffff0007fe7f8e3fcfcfe7df7777777bbfffffff80003fc03c003c01be000000000001ff99ff9000
  | 3, 5 => 0xfffffffffffffc0c0c0c60787f0000000000199999980003c7fffffffffeaaaaaabfffffc00000000001e1e1e1000ffe07fe000003000f0008007800000ffff807fe67fe7fc8000e39f18cf900000000aa80000000000000aaaaaaa554
  | 3, 6 => 0x1fe00fc0000f0f001ffffffffffffffd7d7d7febffffe007fffff3fffffffffe003f003fffff9fe01fe0ff2ff1c7f9fffffbffeeffefffffffffffffffff7777777bbfffffff8000003ffffffe001e03ffff83e1c79999999ccf
  | 3, 7 => 0xfffffffffffffffaaffaffd80003ff000000078780003c3fffffffffffff3330001998003fffffc01f9fffe000ffcfffffffc1f0e3ffffffffffffffc00ff007e7ffffffc003ffffffffffffffffffffe1fffffffffffffffffffffff2
  | 3, 8 => 0xf000001c1f0e30000ccc801800ffffff007e7878787bc3c007fffffffffffc03fc1fffffffffffffffff9f9f9ffcfffffffffffffff0f00007867ffe38cffff8dfffffffffefffffc67ff33ffffffffff5fffc0003fffe01fe01fe0ff2
  | 3, 9 => 0xffffffffffffffffff0f7ff8000000000000007f807c034007fffffffff3ffffffdffffffffffffffffff99ff9ffffffffffffff00ffffffffff000ffff00007f80000000037ffffffffffffffffffff557fffffffffffffffff999fff
  | 3, 10 => 0xffffffffffffffffffffe67fffffffffffffffffff83ffbffffffff803f3fffffffffe1e3fe33fffffffff5fffffffffffe1fff0ffffffffffe7ffffffffffffffff87ffbfffffffffffffffffffffffff9fff8e307398375555555aab
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x223f921fe40fdf0f0f0f787a224925ffff807f807f83fca4413f832741af333222399e8892497fffe01fe01fe0ff29104fe0c9d06bcccc888e67fff924a92954b7ffffffc002227fffa4a5503fffc001ff8447f243fc81fbe1e1e1ef0f
  | 0, 1 => 0xfffffffb7bfd6fffffffffe78827f0e4f875e666666733fffffffedeff5bfffffffff9ffedb6bdad5fffffffffc0faabfffffed5fdfffff0f7ff888238024e015c444444622ffffffffffffffffffffffff113fffd252a81fffe000ffc
  | 0, 2 => 0x999fffedbd56bffff888fffb226db5fffff4ffe07fe3ffe4413f832741af333222399f2209fc193a0d79999111ccff104fe1c9f0ebccccccce678f8e38c3ce61dd5555556aaf336db7ffffc03fffffc1fe43e38e30f398775555555aab
  | 0, 3 => 0x9104fe0c9d06bcccc888e67c44924a0000007fff8000001112492ffffc03fc03fc1fe53f3fffdf7baf7ffff555fff644db6bffffe9ffc0ffc7ffc0027f040482066660003332667fffb6f55affffe223fffffe492a4a552dfffffff000
  | 0, 4 => 0xfffffffffffffffffffffff877d80f1b078a19999998cc00036dab6b55a40000001ffe2209e419380d79191111c8f889fffe929540ffff0007fe78827f0e4f875e666666733e227fffa4a5503fffc001ff800000000000000000000000
  | 0, 5 => 0xfff2495252a96fffffff8007ff924a92954b7ffffffc001112492ffffc03fc03fc1fe5376492800002c007e007000444924bffff00ff00ff07f95ddb6da00007f807f807c0343bec078d83c50ccccccc6613f24928421025ffff555000
  | 0, 6 => 0xfffffffffffffffffffffffc44ffff494aa07fff8003ff1dd80005b5aafc0003ffe0068892497fffe01fe01fe0ff2223f921fe40fdf0f0f0f787c44ffff494aa07fff8003ff00036dab6b55a40000001fff332dfe993a0d7ffff111ccf
  | 0, 7 => 0x77600016d6abf0000fff801f88024080904166666664003ffdbfd7b7ebfffffffff99e4464002480129e1e1e1e000ffffdb5ff6affffffffff87fffdb6fffffcb7ffffffffcbbbffffedeff53ffffffdff9bb80dbc037e041e1e1e10f0
  | 0, 8 => 0x223f921fe40fdf0f0f0f787911fc90ff207ef878787bc3f838e39e18cf115555554aa9ffe492a4a552dfffffff0001f1c71879cc3baaaaaaad55911b490f6207ef878787b03d112492ffffc03fc03fc1fe48892497fffe01fe01fe0ff2
  | 0, 9 => 0x9f9fffefbdd7bffffaaafffc8827f064e835e666444733e227fffa4a5503fffc001ff9113fffd252a81fffe000ffc000db6adad56900000007ffc8827f064e835e666444733fffc925494aa5bffffffe000ddf603e6c5f286666eee330
  | 0, 10 => 0x889fffe929540ffff0007fe000fc9049002078780003c32aaffffffb57f7ffffc3dffffffffffffffffffffffffff77600016d6abf0000fff8019119125924aca787878783c088da487b103f7c3c3c3d81e2209ec193a0d71111111ccf
  | 0, 11 => 0x8664fe0a49a54cccc3336664fcffff7deebdffffd557fffffdbfd696eb5bfffffff99800000009080520000000003ddc06de01bf020f0f0f08780006db56d6ab480000003fffffc925494aa5bffffffe0003e38e30f398775555555aab
  | 0, 12 => 0x2004921c840e9c0c0c0c607b33000092154a00003bb80037701b7806fc083c3c3c21e0aabf241265485e1e01e1f0c8892494484029ffff000001888238024e015c444444622fffc925494aa5bffffffe001e209fc393e1d79999999ccf
  | 0, 13 => 0xfffffffb7bfd6fffffffffe666db6fffff807fffff83fcbffc925494aa5bffffffe001e209fc393e1d79999999ccff99ffffdbf5ebffffcccfffa224925ffff807f807f83fc98180004108a1000015540013f3fffdf7baf7ffff555fff
  | 0, 14 => 0xfff2495252a96fffffff8004fcffff7deebdffffd557fffffc925494aa5bffffffe000ddf603e6c5f286666eee330223f921fe40fdf0f0f0f787f884a458992c166666664cc04411c012700ae2222223117ea9bfd7ffffd7ff99ff9fff
  | 0, 15 => 0x889fffe929540ffff0007fe0b8000034a41d8000555400d9136dafffffa7ff03ff1fff776db680001fe01fe01f00d444924bffff00ff00ff07f9777db6fffffca7ffffffbfc9bbec07cd8be50cccdddc661112dfe9012081fffe000ccc
  | 1, 0 => 0xf54dfebffffebffccffcfffffcfffffdfefdfffff777fffc413f8727c3af333333399e3e38e30f398775555555aab999fffedbd56bffff888fffffffedadb956b7fffffffc33ffdbfd7b7ebfffffffff99ff32492a024105ffff999000
  | 1, 1 => 0xfffffffffffffffffffffffa224925dbdf807f807f83fc03bec078d83c50ccccccc661fffcf3afbdd7ffffffffaab3104f21c9c0ebc8c8c8ce47911fc90ff207ef878787bc3e7e5bfd3a761effffeaab99fbb80dbc037e041e1e1e10f0
  | 1, 2 => 0xaabfdb5fe40fdfffff0f787c44ffff494aa07fff8003ff3ffc925494aa5bffffffe001c0011c300618088888884441f1ff38fbcc7bfafaaaafd7877d80f1b078a19999998cc3ffff6d7fdabfffffffffe1e3e28e20d39077555555588b
  | 1, 3 => 0xf104fe1c9f0ebccccccce67888238024e015c444444622fc413f8727c3af333333399e3ffee3cff9e7f7777777bbbfffffffffffffffffffffff8f8e3ad3cee9dd5555556befe65bfd727c3afffff33399f7f7cf3afb997ffffff5faab
  | 1, 4 => 0x223f921fe40fdf0f0f0f787a224925ffff807f807f83fc999fedaffffff7ffc3ffdfffe209b4392c1d79999999c0ff104fe1c9f0ebccccccce67cfcf3ce3ce61dffffd556aac7c71c61e730eeaaaaaab557ffedfebdbf5fffffffffccf
  | 1, 5 => 0xfffffffffffffffffffffffdddb6da00007f807f807c036227fffa4a5503fffc001ff9e66dfc3dbe1fff9f9f9fccff33ffe1fff0fffcfcfcffe7fffffffffffffffffffffffc7c71c61e730eeaaaaaab557332cf28938057ffff11188b
  | 1, 6 => 0x1f1c71879cc3baaaaaaad55f071c73c319e22aaaaaa9550fcf9c65f732ffebebebf557f33ffffb7ebd7ffff999fff131c70079c03ba8a8a8ad45eee036f00df81078787843c088fe487f903f7c3c3c3de1e2a18e10f398575511551aab
  | 1, 7 => 0x191c71859c42baaaa888d55fffffffffffffffffffffffd112492ffffc03fc03fc1fe5e209fc393e1d79999999ccfffffffffffffffffffffffffff924a92954b7ffffffc003ffdbfd7b7ebfffffffff99e3e38a20f290775555555a0b
  | 1, 8 => 0xdb6adad56900000007fff8b27f0e6f977e6666eef33c7ffdc79ff3cfeeeeeeef7773f3cf38f39877ffff555aab606000104228400005550007ff924a92954b7ffffffc00199ec92ffffe53ffc3ffdfe43e38a20f290775555555a0b
  | 1, 9 => 0x950dfeafbdd6bffccaa8fff874d80f19068819999110cc3d537fafffffafff33ff3fffc1071cf046380aaaa8885549f9fffefbdd7bffffaaafff8000000000000000000000007c71c61e730eeaaaaaab5573f38fbcf3ba775f5f555afb
  | 1, 10 => 0xdb6adad56900000007ffd8827f0e4e875e666646733eaaffffeda5753ffffc3dff9e209fc393e1d79999999ccf0efb01e360f1433333331987071c52c311622aaaaaa94107c51c41a720eeaaaaaab117bb80dbc037e041e1e1e10f0
  | 1, 11 => 0xfffffffffffffffffffffffa224925ffff807f807f83fcb838e39e18cf115555554aa9ffffb6bfed5ffffffffff0f2232001240094f0f0f0f000555ffffdb4aea7ffff87bff2fefffffff77ffffffebfffe043f241f480f3e1e1414f0f
  | 1, 12 => 0xdb6adad56900000007ffa224925ffff94ff807f83fcc4411c012700ae2222223116c0c00020845080000aaa000000db6adad56900000007fff8827f0e4f875e666666733fc413f8727c3af333333399e557f27ffc8bfbe7e7e1ef3f
  | 1, 13 => 0xfbbfffffff5fffffffcffffcf8e7fc7cee3df7775557bbfffffffffffffffffffffffff76dfebdbe1fffffff9fccf889fffedad569ffff0007ff8006db5494aa000000003ff07c71c61e730eeaaaaaab5563ffee3cff9e7f7777777bbb
  | 1, 14 => 0x444924bffff00ff00ff07f90f8e38c3ce61dd5555556aac0012d832341a4000000199eaa80494037e0400001e10f0d104fe1c9f06bcccccc8e67a224925ffff807f807f83fc819800009028500000ccc001e209fc393e1d79999999ccf
  | 1, 15 => 0xdb6adad56900000007ff8f8e38c3ce61dd5555556aafe613fff27d7af3f3f3339feeec0002dad57e0001fff0031f1d71a7bcd3baaaaaaaddd8c8e38c2ce215d5554446aafc4136872583af333333381ffff6dbfffff2dfffffffff2
  | 2, 0 => 0xfff2495252a96fffffff800444ffff494aa07fff8003ff2a27ffff6b57a7ffff031fff3f3fb69f690f7ffff555f0ff336fe1edf0fffcfcfcfe67d55fedaff207efffff87bc3c00000000000000000000001557fb6bfc81fbffffe1ef0f
  | 2, 1 => 0xfffffffffffffffffffffff911fc95ff22fef878787bcfe667fffb6f55affffe223ffe447f243fc81fbe1e1e1ef0fe89ffff92b5c0ffff4447fe7071c73c319e22aaaaaa9553e65bfd727c3afffff33399eaa8000092d45600001e1003
  | 2, 2 => 0x78827f0e4f875e666666733c7ff9c71f738feeeeeeef5562e00000d290760001555003667b24bffff94fff0fff7f978827f0e4f875e666666733f7f7fffffffdeffffffebffe3f3ee3cf79a777777555bbb
  | 2, 3 => 0x9f9e79c79cc3bffffaaad55eee036f00df81078787843c1dd80005b5aafc0003ffe006113603c240a006666000330fffffffffffffffffffffffc44ffff494aa07fff8003ff07c71c61e730eeaaaaaab5571124928000001fffe000000
  | 2, 4 => 0xefb01e360f1433333331987ccffffc9dae17fffe667ff019a4028d83c500000ccc660fefce32fbdd7ffff5fffaab0efb01e360f14333333319808827b064e835c444444733d550000004a80800003c2000ccd2497ffff7bfe01ffeff3
  | 2, 5 => 0xddc06d401ba020f0f0f08600006db56d6ab480000003ffd99ec92ffffe53ffc3ffdfe400000000000000000000000667b24bffff94fff0fff7f92224925ffff807f807f83fcbffc925494aa5bffffffe0008892497fffe01fe01fe0ff2
  | 2, 6 => 0xfff6ff5edfafffffffffe67d55fedaff207efffff87bc3fa3ffffe5adf13fffd555ff8447f243fc81fbe1e1e1ef0f889fffe929540ffff0007fe111fc90ff207ef878787bc3e227fffa4a5503fffc001ff8447f243fc81fbe1e1e1ef0f
  | 2, 7 => 0x6672001252a94fff0fff000111fc90ff207ef878787bc3e7e7fffbef75effffeaabfff113fffd252a81fffe000ffc606000104228400005550000000125004a80000000003c2227fffa4a5503fffc001ff83e38e30f398775555555aab
  | 2, 8 => 0x9984db400006b000f0008068006db56d6ab480000003ffefefffffff77ffffffebfffe3e3bef5f7baf75555555ffffffffffffffffffffffffffa224925ffff807f807f83fc80036dab6b55a40000001ffffffffffffffffffffffffff
  | 2, 9 => 0x77600016d6abf0000fff801911fc90ff207ef878787bc3d7d75d6ffffceffeabfebff60012014240a000000000330f996ff5c9f0ebffffccce67f8827f5e4faf5e66666673ff7701b7806fc083c3c3c21e1ffe492a4a552dfffffff000
  | 2, 10 => 0xf104fe1c9f0ebccccccce67d55924a92004a7ffff878003ffc925494aa5bffffffe001e209fc393e1d79999999ccfaabffffb695d4fffff0f7fe7020c71c319e02aa22aa1553838e39e18cf115555554aa9fffffffffffffffffffffff
  | 2, 11 => 0x444924bffff00ff00ff07f9788024080904166666664003dddbf87b7ebfffff3fff99fffe492a4a552dfffffff000191471049c02baaaa888c45fff924a92954b7ffffffc003c413f8727c3af333333399f3f3cf38f39877ffff555aab
  | 2, 12 => 0x444924bffff00ff00ff07f908863842ce215c4444446aaffffffffffffffffffffffffffe492a4a552dfffffff000fff2495252a96fffffff800111fc90ff207ef878787bc3e7e7fffbef75effffeaabfffffe492a4a552dfffffff000
  | 2, 13 => 0xf10dfebdbf5ebcccccccffffff924a92954b7ffffffc003ffc925494aa5bffffffe000c0c30c70c67880000aaa5549f9fffefbdd7bffffaaafff8f8e38c3ce61dd5555556aac0036dab6b55a40000001ffe447f243fc81fbe1e1e1ef0f
  | 2, 14 => 0xfff2495252a96fffffff8007ff924a92954b7ffffffc003ffc925494aa5bffffffe000447f243fc81fbe1e1e1ef0f444924bffff00ff00ff07f97071c73c319e22aaaaaa955199fedaffffff7ffc3ffdfffe209fc393e1d79999999ccf
  | 2, 15 => 0x7ff924a92954b7ffffffc003fff9e75f7bafffffffff557776db680001fe01fe01f00d606000104228400005550007071472c219622aaaaaa9112eedb6d00003fc03fc03e01a3f7ce38f3987f5577557aab
  | 3, 0 => 0xf996ff5c9f0ebffffccce6780000000000000000000000088fedaffb57f7c3c3c3dffe001b241b480d20000000f0f1f1c71879cc3baaaaaaad55911fc90ff207ef878787bc3c3bec078d83c50ccccccc661776db680001ac01fe01f00c
  | 3, 1 => 0xf77ffebfffffffffcffffff9f9f38cbee65ffd7d7d7eaac88fe487f903f7c3c3c3de1f113fffd252a81fffe000ffc000000000000000000000000f8e38c3ce61dd5555556aaf337fffffffd03fffffc1ffdaa9bfd7fffed7ff99ff1fff
  | 3, 2 => 0xaabffffb695d4fffff0f7fe0f8e38c3ce61dd5555556aaddd80005b5aafc0003ffe007ffe492a4a552dfffffff000fffffffffffffffffffffffbbb0000b6b55f80007ffc00c2ac805000005000cc00c001776db680001fe01fe01f00d
  | 3, 3 => 0xfbe38c3ee71fd5555ddeaaf838e39e18cf115555554aa888924976f7e01fe01fe0ff00efb014360a1433333331807ff924a92954b7ffffffc003ffffffffffffffffffffffe001b6d5b5aad20000000fff
  | 3, 4 => 0xfddffffffffebffffffcfffffff7fefeff7fffffffffbbddd8000494aa580003ffe0007e7fe73ff99fff5f5f5ffaff99ffffdbf5ebffffcccfffff8e7fcfcfe7df7777777bbeeedb6d00003fc03fc03e01bea809024a5505ff99ff9000
  | 3, 5 => 0xfffffffffffffffffffffff877900a12050a199999980007c77debef75eeaaaaaabfffbb809280254041e1e1e10009980494000002000f0008007aa4b65ffffc17fe67fe7fc8000618a0845000000000aa800000000000000000000000
  | 3, 6 => 0x22200016c40bd0000f0f001ffffffffffffffffffffffffffffffffffffffffffffffeccff6d7fffffbffe1ffefffff5dffbfffffbffeeffefffffffffffffffffffffffffffffffffedeff5bfffffffff9f33ffffb7ebd7ffff999fff
  | 3, 7 => 0xfffffffffffffffffffffffc44036f004a80078780003c3fffffffffffffffffffffff557fffffdabfbffffe1effffffffffffffffffffffffffffffedaffb57fffffffffc3fffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 8 => 0x71000014960ab0000ccc801d55ffffff6afefffff87bffd1136daffffda7fc03fc1fffffffffffffffffffffffffffffffffffffffffffffffffffffbefffffdffffffffffefffffef7ffbbffffffffff5ffff6dbfffff2dfffffffff2
  | 3, 9 => 0xfffffffffffffffffffffff800000000000000000000003bbffffffffff7ffffffdfffffffffffffffffffffffffffffffffffffd6ffffffffff000249000003480000000037ffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 10 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefeffef7fffffffff5ffffffffffff5fffaffffffffffe7ffffffffffffffffffffffffffffffffffffffffffffffffffcf3afbdd7ffffffffaab
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 93 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 93 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 472 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 472 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 472 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 472 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 152
  | 7 => 1154
  | 8 => 716
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x6adcbd4f6a306d83696fbb01653db47864dc6ee961295b395eb8f38a5a553e34553edd285503184854147d7a540e7aa9516df8015156c23f502c78914d9787324d43f0c24c08c7484b9ba3ea46cf5a8e45ac21a7442f1a9044268b8443aba2c942bac3de3e9267dd3d3c642d3b362aae3a5adc013a522b143a3f749b3948ccd738a9b07d371892c73384319032e9f5aa324a02a82f5432772c8ffb792c6866752ae9b5832a20b46629a65c5c26d288af1fee36bd1ec7fd361e4937331c1df6031aceb7721a4e2866177d54ab16998357152eb91712f8242c1116da3c0fca9b900e9ea3b00d2ed55309d4778d089e00ac07bdc7b903bd6bce03bbb033003db5a3
  | 6, 1 => 0xcab14746ca7af238ca559fb2c85223dcc5cc076ac4c5b7f2c0f7b5bfbf0a999dbede25b9be72d214bc71dbe5babd3c41ba817180ba2f0b1db800ac7cb7fd9606b3bc8c34aea52061ad135f6aaba36734a9f3d39ba82e36e6a7bb624ba6e6e17da6a272ada4edac6ba4ea2474a405dae5a337385fa32a8da4a1401820a0a5a9f99dc423759d9cdb5a9ba8ec309b5f65ce9b33724d99af52529998b096997632729953f69c93c9b8b5922952098ecd14da8cfb736f8cdf4d1789ccfdcc88c4b2de88ad703487242ec286b1d81083cdd54c83559ae17e2bb6167c0cf65f7bb4bf897b74241e76beb58672b4e408716ab57d70425a69702cabb96f0df9ae6cd95718
  | 6, 2 => 0xf92c632df6e41923f6c177d0f67371f9f6022481f0753d77eecbcbc2eb49fdd7eb2bda24e9ec48ece7037e23e4380105e4061119e15be786e0ed13e1deb3187cde753016dda12460db8544fed968b742d2904fdad28f9552d28a5f3ccab6b028
  | 7, 0 => 0xf00ef090efaac110eb4685e0e657e930d69f8b30cebf57e0ce706bd0ce5b7c40cbe7aec0c7697f70c703de10c56ccd00c52304c0c51f0e90c18f2de0c0222b40ba10a2d0b9cd77b0b802fe30b5267ab0b4507a70b20270b0aec1de60ab2fe060a6e173a0a4627ff0a15f3e7098f66450988679109380fd408d256430891d3ec0846faa1080ed280076ca8b5072f7f9a068504fc06702c4b05f4b6be05adbcb605809f57057547160553aae6052e909a051f44d70508f76c04bc783904a619a8048b09aa04597f0c039d8bc802f6ee5302dd727602d6b59702bc342702af43b60285c8da028307800241e29601a4701e00e3454100ddacaa005fcfe30009e06e
  | 7, 1 => 0x1d1043301ceb37d71cd9d5571cbc460c1cadccc41c9b82401c520d8e1c355ec21c0f84c21bd03fd31bcfc3bf1a91231c1a74c3591964f5ac195e111b195cd326193520121931313f190c087619011df9188fd68d1849a47e1815c0da17fc2e0c17bf34b4175808f016fa6d0e16d9da46165ad6cc162a77ff160187df15a1906c157da31b156458fb155cd01c1515822c1506e03e14a27132148bcc9214675938142b739813f42cec13ecef1313b644a212dfbd1b129c4b0a1297dbf812595b241234443f1224450012210860120d0f3e11ed677b11c3d6751173bdde1145213710cb24df105fae6e101631ce0facef040fa26a3a0f682ec40f3ad1d20f3385cf
  | 7, 2 => 0x279ef905279dba68277030e4276fbca3274327e326d2954a26bde4b62690bff9260f2fa526089d1525fbf88525c8bcd825b09a14259602d12592bbe824e08d7224d1ae5b24b2ba8123f4142323d66c0123576d9f233cdc41231f235d231151c222ee679722e8322522db000a22bed46022a7adbb2277646122689d96221f1fc4220de8892203a0be21df9ded21c76e4921811b9d216f96e62129bf4320e5525020d44a1520cdd00120bf63c920b3af6f2095c482208cfc252086e9f0205bea2e2014f6c61ff036351f630a0b1f259a1e1f14fd061e9c7e4d1e99ebb21e4bb9171e21ba521e1359b71de9b2d51dd37b561dcbd4a91d79596f1d63285b1d1a6fe9
  | 7, 3 => 0x37235dc336c340c7360e644d35d2ac59357581233550415f34fd8f9434b1ebf2347febe2343e2e1c3433f14833a2557d338ca33333689a1a33153461330fd5ca32958d943293c93d3269850132607e9c325fc724324a0f4331d5f72f30fdb59830f8a76830e2f8b830c1874830096b342ffe65202f996bda2f60310a2f3b37e52f2ce4cc2e8bd2fe2e51cea52e17c79a2dc2dfc42d8fa4172d5eedfb2d3c4e342d36a8552c6000622c5b01772b7aa7222b6264c42b2ee6b12b2a4f652ae907422a9d14172a1f190429e72bd5296ceded29689b07293a71f9291c117929018c1128f77bf62891e9e22879f2b52874310828727a44283e128927eb5c7527b71d74
  | 7, 4 => 0x46ec3db946dca76946a7880d468e74ce45f9c48845d30e8d45c7f0564549ad3044e89d09449cab7f448c9cec440be7e043c02be143b590c343a169a24398d6e6437dc22f4345535f43442cca4238d4a841e1cfe041dca50e41d1236f419026f0416478b34128b858411cef8640b9507d40b38b234062af313fbe81843ed82e5f3ea6761b3e2400eb3e2281c93e0c274e3e06d4c33da714b23da1925e3d7fd1de3d6d90453d49fa513cb5178d3c799cf33c7351063c1d7d8b3c1464d73bb7bdcc3b8770e43b56b80b3b137ccc3afa2f403acbca7e3a6e72be39c157c739a231d3398eef70395d73d2393e2975391d2efe38d1d5df386169bc3829efa937ffac03
  | 7, 5 => 0x548765b65471611c5443542b5442c475542b245f5422d80d53ba1c82536a91e2535ab975532dee8452bef0ce529eb812529265b751f84f4f51cf51f151b27c0b51231ff2508cb8124ff417044fe461ae4fdc9dd44fbbe0534f8361d94f794c924f73a01a4f3dc68f4f3155844f29e0d14f10b6a24ec40e8a4e6f646e4e04f6154deb8f024ddd2f934d5727714d3e1ed84d00fea84cc975b84c999c884c76b6584bd606374bb054c54b99e4884b81d44b4b49022a4ae9bb874ad8304c4a3fadf249fd1e3349dd75b749d14abc4982a83a495d7fa1494aa0a14935677448eba98648e27d6448d1af4748a074f0487a7262485aadf0483e998a481ce81547f4ffc1
  | 7, 6 => 0x62d1bbfe62ccf2c462c3733961c30af861ba7c19610b409961072352602730d05fe8db155fd6473d5fc444005f93d1ef5f5fcfd65f16acb45ef28c9d5ee1b02f5ec9c80b5e43904c5e21f32a5dd98a345dce8e755da366f15d2738d75cd78c065ca815a85c86c96b5c8581a55c5f2fc45c4423e25c2aabbb5c19f3645c13b8715c09abb45beec3b25be9bf4c5b5bdba75af9d14a5a9e3d925a2c7f7159f643b959d4d8c159b96e7759a76ea15973576b5969f0b45886daca587f1ea1584ff6c558024fba57b36da457896fd0577cac4657725e56575a5a2e575a420557105f8756b5173b56b3e7e056a5ccac566cd1dc563cbfc7553fd7bd551f462254ff3522
  | 7, 7 => 0x70509656703f3eb46fea94986fd68da76fbe69386f11c6f56e13b0096df8c5416def1a866dd00a476dc9ac696d9071996d3864836cf2dada6ce4cf136c8448876c15e9156bc734426ba53ddb6ba0e55a6b91a0936b7f01cc6b606f4e6b56f87a6af397156ac05b686a7398016a28a5d769dc7ee56971b3f868c920746889e07367fe436467f7f0c367a26e0d679e9220679d2e7c6769073667506bad673ef01566dbb401668c1d89664e8db96602c52a65d8a34865cabc4065a550f965a3f96a65a07173650b8bc764f452d764e7d4c564e4a61b643c4cfc6414c6136401096263f6989a63e67dd563e0daa363abe7b7639973c2638280e9631af7e962e15165
  | 7, 8 => 0x8141899c80a4b7f0809d161e809ab3837f7740317f16c98d7f03fa247e6a34f27e5bbcb07e3c94d77e36f1407e09bf007dbd17867d95f3627d6c15fc7cfa965e7cee6e4c7c8bd1457bf58cb67b87862a7b694c667b4e07a07b35e3317b2f45fd7b1716597af6e92c7ae5581c7a7d51517a4dbe1a79f6d08479e71b7f79a807f879478440793f3b0e7920274f7918179b78ddd36878d1f4b4788830f178273e6277fcaf7477eb28e977967ecd7780c70b768628ac7655c9c1759330d27567283f754a76b374ae44da740f8717738713bb731e70dd72fb49e772bce2ca72b66a1272562a0c722e46e571ca9ab871b922287114574c70f2bb8470e818fb707e12bd
  | 7, 9 => 0x8da4a5348da15e9c8d6196138d44168d8d391bff8d2a907c8d03730c8cd57b3f8c6299ca8c5bedf68b96d4848b240d1c8a6c67b38a11c34589fc154189e1cbbf89da4aa789a81592898c180c897912928959ec9e8949df098923c462890870db88ba203f87e64047876543ae86d79ddc86a76ee986a6bff6868e9052865fd6458643783e85ab29b385966c7e85820d04857a9b8085325e8684ca4f3284c8a2318494ef12848f91948479f775846045eb84554d61842ce847841b5931841b1ca483bdb7d783b5fb248395fa12837e504a836a57f8835d25dd8340ba06832031498303c5de82fb099982f8317e82c7909582bdd06b81f6aa9281c1a20681ae02be
  | 7, 10 => 0x9d94ea5e9d693aad9d46d0fb9cf576d99c6c5b109c663a479c542b6c9b99000f9b69b2ca9ad328379ad012f99a9a9c9d9a8f70539a3e72399a1f04419a03611b99890587996acc79995eda82993a6305991a769d98ede31198d5e95c98d1428798b731ef988348d297b68f5e97acbdb1979656a297457b0a96d95f6596cabf2796908a20967128a096566bc0960e62e595fc9fc695dcf3a895738f3a93a36a9b937bc7e4933652cc9334d6a1928f374992581d02921add9c9181ceca9066cae390660a749041c92b9004c8ca8ff1716e8fe15a178f212ce38ef1d9fd8ec6f8408ec5d16a8eb422b48e51afca8e1e958b8e13ba918e0bc07a8de760898dd21592
  | 7, 11 => 0xabd1ae2fab8d39dcab4a57d0ab468195ab2b35feaafa63baaac1d3c5aa1d5a1caa10cf39a9c4022ca9873909a964a337a95aa311a92d13a9a8dc69f8a86b4b78a84c7657a7776998a76d6ab2a7474a8ea7012062a6a4e888a699e0a7a6971700a67bea5ba6478cf2a6319fd8a616e4bfa6076445a5efcd55a5b70c88a58839a3a53e5d47a5112a3ca4cde5cda49e2640a48c7509a454e127a408e3d7a3c6529da3b624f0a39daa41a30438a1a2d128c4a21e5207a20951b7a17419bfa144e972a13bc272a11191f4a0d8e4b1a090fe0ba00a0aa49fd2ddd79fd08e859fabd1cf9f34cacf9f15a4db9ee8402f9e9955409e97a83f9e57715f9dede79d9dbfc3e4
  | 7, 12 => 0xbb8d5eefbb3418a8bb33d263bb0a98bebadec4f6bade83e6bace1b3bba28122bb9094b65b9012b50b8e379ffb8d96d0bb8c3dad5b822591eb8160f6db7d04792b7ae08a2b7abe818b78e6097b777c4cfb76678ceb7599c14b754e947b643162fb5f12616b5c72fceb5afe1ccb5678a0cb5582c3eb53d267fb5386053b4c678f3b398956eb350a29bb2de4f3db2b65ccfb2789a5bb2547671b253f4acb2115aa0b187e428b17be717b12b8a76b0c2fb64b087ad96b0645f7ab044a1abb03607c1affadb47afbc9eafaf9e39efaf44bdc4af18598aaef18a41aeb15ffcae42d19aadede56aadc0bf04ad3ce00bac72f642ac52b293ac0402d6ac013418ac004ad6
  | 7, 13 => 0xc6ccbd27c65ac91bc639282cc5fefeb5c5e5c489c5c05a0ac59b4121c579d2b2c57678aac56a8b05c56497b8c5469705c537b708c5336dafc5134f11c4e97dd7c49de94bc473b8cdc45af3f8c412c2bac3f6374ac3ecfce1c3487105c306bda2c2938dd3c26d2e4dc244f79fc1ef4465c18d666cc16ff612c16ce0f6c12b4a28c1275bc5c11c134cc0f31e4bc0e62d03c0babac4c07bc497c0705731c06a3f94c047c27ec03691f8bffdfc29bff94b15bfee87bcbfd91259bfd66a53bfc0ef26bf6e1062bf42b562bedeba0fbe8be309bdb64b1ebd816734bd49aed6bd482c64bd35ff49bd343ab3bcec123fbcacd18ebc9a7581bc193fb4bbed5815bba24389
  | 7, 14 => 0xd53a5323d4faffb6d4eb6a13d4d99eccd4d7b492d4b67c09d4a27a0dd46a395dd466244cd3f0c7d1d39c51fed3407cefd303e4a1d2d12ce0d271b2e9d1d9204fd1adceddd17678aed16c9a71d165bd89d127e10ed10a9143d0cfb8d0d06cba6bd02fd559d02b0a51d02833bad008803ecffe75a4cffc8818cfb91ec9cf1008b0ce860bb7ce44f224ce21b05acde4a846cdd53e1bcdb5eb8acd7581b5cd092c9eccf611f9ccb48282cc478247cb1b72d4cb09da04cb034330caaacbaaca9d12e7ca3cff01ca0578e5c9dbe0cfc9c41893c994b0ecc9544dabc952a32ec90df1b9c899eba6c8844109c8755623c861f688c854c46dc7f433a2c75404f1c70369cd
  | 7, 15 => 0xe182da1be17f25fde13c0a65e123dac1e11b01c6e0f8803fe05786c3e0316550e0277a65dff0c459dfdf8bdfdfc13122df7e4a35df6afa58df358e02dedfcd84deb32517de6f68a2de1622acdde56c90ddd38d60dda7b50cdd8c6fafdd777b33dd1950dedc9f5b07dbbbd8b2dba99926db8b2296db89aee9db8828b0db80ec10db57c61adb234179db126aabdae8fa02da8a657ada7d8061da208f12d9ec8cf9d9bea2ced9b7986dd9a24d22d9541a87d9540efed8c49050d8c02ba6d8780aded83d9c09d833a1aad825779ad818a4a0d79fc674d74fbb92d7498126d7377236d68ad725d6724d8dd6711ffdd6377cd4d633f60ad6037abbd5fe0f03d5810646
  | 7, 16 => 0xf2713c5bf2426102f23ccafbf21c923ff1710cb0f170cccdf1558e16f10f8f43f0efa983f0eb88a8f0c94cbff0a4b23ff00a7f76efb97255eefdf988ee9f484bee858217ee5c41c7ee4424d3ee0f2c2aed5dcd7aebda0d36ebcdba36eb7388ebeb5b6847ead7139aeab87239ea86bbddea6795b4e9d6bf0ce96612c8e9614a7ae8bdf12de8b96856e83190e8e8314373e7ce666ee7627b59e72175c6e668c321e619fd63e604c103e5fdd998e5ba54d6e59e1bbbe5840e29e574d706e56d3d5be53c10bfe53031e4e51bf545e4d7559fe485ba91e43165f4e329c42fe2e25028e2bad37ce2b526d2e2a5312be2646d41e2326e0de2134819e1ed1569e1e899f6
  | 7, 17 => 0xffd52eb8ffa51c9effa0ef7eff8e117aff54216afeeafb53fed01455fe7a9e70fe2600bafd9c6aa0fd5d2f32fd576461fd3b8b21fcef2995fbec77adfbb805a1fbb3eaeffb97cd91fb911738fb7b65c8fb71f144fb48ea22facbcf63fa76bac0fa32d941fa160e47f9ff19d6f9b970c1f9b23920f93ef3d4f90d0fe3f905cab7f8d54773f882ce78f8652d4af85763bff8230059f7454094f737c9bdf72cb833f71cb87af694b99ef6819ca5f65f197bf64e6eebf64e45d9f5aa601df4df953bf4d944e9f4d3bca8f4a8c1edf4926675f48dc47df47418e3f425906ef3f55c56f3f424f1f3e928d1f3cf99bdf3c09ea2f3a0b23af3643e79f2d5091bf2b2b829
  | 7, 18 => 0xffed5e5cffdf9f6a
  | 8, 0 => 0x13753dcd12859ef01203cd3d11f56dd811f2fca411a74fbc1133706110fb98ac0fccaf800fc3b1df0f8b0a810f3fa5900f3ad1d20f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0d82bce40c773f860c0d30c80bb540450b179fc80abeb7b10a944c7d0a7c280e0a39349c0a332f510a1fa6d609d68ccf09b19a35092d7b5908f35af2089092cb088e2d480833f081082f42f207db97c807c4f17b07b290a5074f616d069910f8068a0226060e483705dedabf0542e9eb053879fc04d9263804c0635404a55b440455b2390449746d03b7b653034fb32f02aad2c5025d084f024505f002364b0c01dbcf08015567130149a9e5012c9525011ae94c00ddf2a3
  | 8, 1 => 0x2e4d59812dbc729b2d8fa4172d8692982d4e2c012c76797b2c1b908a2c11e6672b6edaf12b6276682b44983c2aa02e0c2a92cbe42a709c152a2e847a2a03bd0c29c1469029bd37e2299e18fb298a64c9294fefd22946da2728e43b1e28c93b4a281f543527fbd72726e916e926e82b01254a64ef24ebbc022406283b23ba19b02386ef392337f35b230d28dd22a83ace227957f721bca959209a6c6e1f233dd11e1f0c7f1dedaf2f1da0ad9c1d7eda631d6cc1251cca14431c4f9d401b5837d81b458e0c1b23c1681ab270b81a8a871e1a3c9bce19cec221191da05118668b021795e89716bebe4f168f19c1165c071915d59321145fd9fd13d5d67113a0aeff
  | 8, 2 => 0x426ce2424223348341ce8a6741bedf3841579f7d4127055141063c8740fbaa51404f1c0b3ff68f7c3f96d4a93f3c68383f2081f13ef803273eeef4383e95daab3dd5d1c13dd234a33d64d1663d5b38783d4653de3d421e443d09ae7a3cecc7523caadeff3c82caf53c5a87423c1a0eb13b7a38d33b26574a3acd677c3a93fdb63a909cad3a5d6d8d3958a0f338e13390378e462f375cae6737599ab236c21e2336b8da2f36749073360eea8235d682b2357b370535758c3a353ad8eb34fd8f94343d60ba330fd5ca32f7a626327bf053326090e2322fe9df31e4c1ee31cd2cc231caa44b31b98c5b31a90883315793513152d1b92eaf12402eada9342e5ad0f4
  | 8, 3 => 0x5ccd19515c4f4d0e5c435a695c19f3645be9bf4c5b94ae005b642e405b03cc9f5ab1743c5a9e160e5a659f515a126cd7586cdc5d5843cc14574bad0e57071c3856f6dacc56cab3625679e50d563eb45255ca6f1f54faa4b6548865cf547a381d53f2a6e153af9a6d53a138d5536d36bc52d9dbb35288adbf5259d3f651e8ca485169f3c25146eedb4fb656414ea4dd984ddd2f934d654bd94c197ce34b8bd0864b68370a4afeb504493fdda94881287348729a8747b97a1f475dbbe8473ca4804732c7a14719203d46710d20465f8381455186bb4518904744fac76444bce07c44474d2343baff444328eb014319324343007ac442a96605429afbc44273a13c
  | 8, 4 => 0x70c409cc709007b36ff842d26fe334a96fdeeb236f7703606efb5b9c6ecbe70b6e9f6f316e6019a66dbc6b376db13d6a6d9071996ce1db266c7230226c6fb5386be756ea6be59fe46bdfc9916ba28d866af34b896ab65cf36aa615616a98c82a6a64da186a49ed7c69a020e96992b6f7687be4eb686b79bd6820446d67fd978d670c27f966a00faf668492776673a3f365a9e554658d4dec6589e6d0653f8376652ae40364fe0ced64ea79b164bf703963e0daa36379968f632cf89862df2e22628e8b8f623d59bb61ea5a3f61cbcfb8615fcb716123ef47611f4c9560e2837260b4fdac5faa0f485f42f66a5f0070025efb95e65ed814615df314645d931383
  | 8, 5 => 0x8b485b348b313f378b1feaf78a80765f8a59084f88d6de54887fc31787eccaff86ca8c4985e9baae848e7339847d64f584515c6283f51b8581a96b4a81825f168162dfe380f2af93800163fe7fe33ba27fd0a08c7f3218677ee18e567e66cd0b7e29b6107e22d36f7df89e587ddf8e827d7af2fe7cd1c3137c5139427be224367be06ce07ba151157b9511f57b71e4607b4906297b0689127a73dcc57a72d59578e8b0d578cb407b78684b4e77f911f877e7dc9d775fe21d769239d87656ba3b76104223757c98e9757993917506df3b74c2d76b74b531aa744b2fc673f5bfea738e4b24737eae2a72b23c17723112c271d9b716716e180b712eded371246430
  | 8, 6 => 0xa4219285a3bc95ada390573ea31aba40a2b5914ca250b03aa1f93924a1c2e01da11191f4a0cdf1f5a08c4c90a02f27be9ff6a0259fe86e8d9f665d639f1e214a9ea809f79e6b37349e2ebeaa9ddc40279d99e6009d88b8ae9d4e86f59cf9dcd99c2db8489be8037b9b2729919a6fb1559a2e810c99b0d3c29980045f988a940b980b9786975a855b973e1753971576b396d0746a96bfd52d9676bde995cf9faa95a5e4029501a0859422854893ed392e93676f2d92e93b1e92271bc392251e769222e77091ea8263913f15cc90bdf7528f50254b8ed83cbc8e6174548dbb17a38d7050208d6196138cf9d90f8cf5db518c7642ed8c564a1f8bfe1f158bbd1c56
  | 8, 7 => 0xbb73ec4ebb57e24fbaf6b536bac7e909ba84f501ba304ae5b94a71c2b91bb9acb91526ddb8d96746b893fc46b87c35b6b873dd03b777c4cfb6b87180b64c94f2b5fea94eb5f3d32ab5c96880b54ee1f2b3f98d29b38e477eb36f1e86b359fd8cb3294770b2f317fab2c58594b1c03c6dafb0ccd5af18598aaec60e88ae13f666ade1302badb40031ad2b887facd12ef0ac905a35ac0707d9ac03c689ac004ad6ab8d39dcab8343f3ab80dad7aa913bfaaa8f5ebaaa3c91deaa179779a9873909a9167427a873edcca854886da8249728a7d6ccb2a787170ba6c36e48a69ea38aa641cd3da61d6b52a58c2264a570bcdca54897d8a4df4548a4c972f6a493f4f9
  | 8, 8 => 0xcfa4eee7cf2bfc21ceac2f17cd221a8ccd087d4bccf611f9ccaea0ebcc48fdc4cbf8a2e1cbf453a8cbc2a3a1cb56f0a8cb4cccc0caea6e3dcacc134fca247a61c9d64155c9819739c7b2b977c74fc98cc749d4ecc712a95cc6baaf4ac6961c3bc666052ec65c11b6c5d12534c541960cc401c7bcc3fbbc62c3c94e1ec3b48228c397ce49c37a77fbc31a71ffc30c1d85c2f82f95c29e68eec28895cfc2838668c25b793ec23db30dc1c961a3c1c2c016c1a17268c1905420c11ea7c2c0b1d38bc0847af0bffa6377bf932072bf203be4bf043721beaa9bedbe46a967be3cff8dbe137c31bde04f65bda2c2a9bd803bb0bd343ab3bc61b383bc493651bbe65413
  | 8, 9 => 0xe2a438f4e2699555e25122e0e1daa23be1b418c1e18cd7c5e10884fde052c65fe02ff8c6dff6d8e6dfdf8bdfdfdc66f4dfb9ecf3df752a01df632782df3590d5df14aed6dec9a6b6dd4e61d9dcdb46dbdccf8335dcae7700db8dcdb0db22e5a3db194a79da4257a3da3e4308da3bba91d9d7a6ccd9ce1a0cd95c10dbd8bf007fd8a058a1d85ec19bd833a1aad7a55292d7202886d70629ebd6d9413cd6d774dfd5a17579d58cc4afd54dbb4ed54d50f2d544fd3ed4faffb6d4f91132d4950c5cd46d5c29d4555e61d3803890d3770f2dd3360f72d2ffd68cd2ef6187d2e7ae7fd2cc32a8d292fa8ed220727dd20732cdd170931fd12c9509d0a58c92d0a04b2c
  | 8, 10 => 0xfb7f6cb6fb443382fb12882dfb10db2cfaea3f8cfad91c3efa8ae9a3fa15893bf9cf5244f98822def9305a69f83aaf27f7965a78f6e3b16bf6ba45b7f6b1a46cf65a6128f60d202bf60a30a3f50052a3f4ea3e47f4d53b27f412b20ef4063ffcf3f7ad9df3e99500f3b5d1abf39a63bcf3481209f2d2750bf2721ab8f23707acf1c13b9ff1585dc2f110d2ecf0fd7c3cf0cb414af09436cef07ed1b1f0787967efced22eee9ef714edc89cd9ed407379eb6e52dfeb5d2db6eb3a2a73ea52f08fe9c11186e9b0e5b2e98d012ee90c618ae79942e3e7919837e7484ecae682d354e5b9d19ce5b3348ae4f1973be4c3df4fe48b24f7e4491768e39c45fae2b31bb3
  | 8, 11 => 0xff4ee851ff1600c5ff11ddb5fea82cddfdcbb131fdae81a5fd7c02acfc481500fbb07c3ffba4bd59fb97cd91fb8c9ad2
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d3d421e44343d60ba31caa44b2eaf124015d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc202002504080007081000061020000000e000284040040881000000026a2284054845080628a4100800000010008020e000000193220101000041078a0a84020001040e888a100c5144201001802040010041b0880901000000038a128402000104180020081e10c12018a1a840400000010000000280000000
  | 1 => 0x1b220100800851020028020200520404000a080801011020022820200510404000908080040102000a8202000504080001080800161010012820200028408006a0810011410200004204003504040060880800161020002420400038404002008080054102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x410081460470010050c60411431010c0001000080041040
  | 6, 1 => 0x28e1c100038400d00900a00728a00004c00004b1ca001240
  | 6, 2 => 0x3913923843ce04114e00a00f04015138540000a3c31801ce
  | 6, 3 => 0x5441463c60101400432005080060013d304004e000281281
  | 6, 4 => 0x4c31571000454d3003001041500580040000
  | 7, 0 => 0x84001f81f74101b78000161d71b04005a042059181018048
  | 7, 1 => 0x4806c06e749260122605b96101850005894891d2218e36e2
  | 7, 2 => 0x2db0284201804104048051205b612041ac0a92481a52628
  | 7, 3 => 0xab05a04166f0520480406d271b01a4ae480041a0148800a
  | 7, 4 => 0xaa2860a218b180126c2501b013de158c01006b98008482
  | 7, 5 => 0x48801bc489e46080420406c19416c18e64920210008224c8
  | 7, 6 => 0x9d8601054481080028900a12a9b6c06f20088c249b0187d2
  | 7, 7 => 0x6c10006c853275819a50221802e001bc800149bb01200041
  | 7, 8 => 0x51220006b8d8c520208010250410416c061b4a2529073212
  | 7, 9 => 0xbc048005b4a881812607420802b098bb306c031bdb064512
  | 7, 10 => 0x518048bc205849420152802e2126dc052ce4024801492012
  | 7, 11 => 0x1a6c0a026d20522f5480101a0105e51b9814dd041066852
  | 7, 12 => 0x52a01289484849285423005d02779b08248006e0292e6
  | 7, 13 => 0x98006220040680628cc10526c1d8004161b525001041608
  | 7, 14 => 0x94551bacb4a50407400147226c09018a820020160101bcee
  | 7, 15 => 0x6e68482290048ef6d88146f56db6c001274104206938bd58
  | 7, 16 => 0xbdbc08c41bdb4880a9de9000000044000481482041101045
  | 7, 17 => 0x1a480701b812126c100100148415404821e7816c1481014
  | 7, 18 => 0x419d851d7b4008798c41001001c5bd402c10014a705b21b
  | 7, 19 => 0x2dd6122002989d26c0623cc101800100005b95c50102aaa2
  | 7, 20 => 0x6c1081ce948049b03000122a4aaa000480404b44c8200
  | 7, 21 => 0x584a09289006c2ce36086ef000200094b810602d8b5b041
  | 7, 22 => 0x4b10016db702008a4081b0ae058052048a4101b61ed1b7d4
  | 7, 23 => 0x9d421bcc0b9fa9d6000480120584802019800739d4914933
  | 7, 24 => 0x408c021806606d6c024151c63611b635a0102d4928e8054
  | 7, 25 => 0x760702e8b186407a951800104051449803376f08001b494
  | 7, 26 => 0x81112027e4a7d8e0006b91b0530126000014d8081053800
  | 7, 27 => 0x4800020542019126c20000486dba9861848748849a8196c1
  | 7, 28 => 0x4a8008501b08602029529a40001081b9b6c001b8ed012073
  | 7, 29 => 0x580705298d2a41494012a524822c020103529400061405b
  | 7, 30 => 0x51461f4d492cae9c016d4001494482c800c129b22002b202
  | 7, 31 => 0x61275dbc208150050049349b49b2124ac85204823349801c
  | 7, 32 => 0x800004806d248105b0480186d4700c6b21b51b48b01b808
  | 7, 33 => 0x99b2e14816d26009eb4ae6d4a406c020048161d05da00a4a
  | 7, 34 => 0x22b0310400810286c148006e052608b00a484ad600080000
  | 7, 35 => 0x8d851201c06e05204005849f6d805b018052b916c16c149b
  | 7, 36 => 0x8e4
  | 8, 0 => 0x60180105b61405da986d460102849b6c09d8a124b3000c5c
  | 8, 1 => 0x6146c15005146d800161d49b6016e4040235492041c5b040
  | 8, 2 => 0x1cdb6dbcd401b03351891b51b002b924a005821b61b4a9
  | 8, 3 => 0x6185186f56335006d8523a757414986db5126142358d8701
  | 8, 4 => 0x49b501518054058600d58614518600225498501054c14600
  | 8, 5 => 0x49205248161b7540120586db61bb9b0542016146146e951c
  | 8, 6 => 0x6ddb4061401c0690488c06e80400416d86d80185185184ad
  | 8, 7 => 0x5186d851e712512514612a0151261b61f62ab92614500512
  | 8, 8 => 0xa880185275186d8b816189d861f04051b758600023008018
  | 8, 9 => 0x6148db612b40b00601614480052b524ab608a1889b61b61b
  | 8, 10 => 0x9261281852d8194ab05404821b014b81501512500a6d492
  | 8, 11 => 0x514512512b1b60001861f51fbe86018e451f50061806406c
  | 8, 12 => 0xb12ac0614618058ac10580146280674816140187d2498498
  | 8, 13 => 0x6d2058ac1028608794e006c105b600b019a1060b1406b61b
  | 8, 14 => 0xa5a61b6c0a94514a664a14984ab92761b02c014612512000
  | 8, 15 => 0x5016944800015146016d451851b95261489421851805861b
  | 8, 16 => 0xc660254886d848190075206249b5186d87146207816146dc
  | 8, 17 => 0xbaacd80586e60616129db6129a10484af9988586c17586de
  | 8, 18 => 0x51b52e698601018994b9884002f040612612058c5849b49b
  | 8, 19 => 0x6229675188235225142d8c6501206261a51421e71a018508
  | 8, 20 => 0x426006d2be96c8941880798012514600041a9a925680523
  | 8, 21 => 0x9187b448105404151b80852a52f51f498cd860162f067608
  | 8, 22 => 0x49bbf1008d406d8631
  | 9, 0 => 0x18618618514514618514
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 4 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 5 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 6 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 7 => checkCutEntry dom_123 roots_123 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
private theorem z6_288 : ∀ i, 288 ≤ i → i < 291 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 291 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288)))))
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
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1719 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 1712 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1719 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)))) (range_split (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736))) (range_split (range_split z7_752 (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848)))))) (range_split (range_split (range_split (range_split (range_split z7_864 (range_split z7_880 z7_896)) (range_split z7_912 (range_split z7_928 z7_944))) (range_split (range_split z7_960 (range_split z7_976 z7_992)) (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056)))) (range_split (range_split (range_split z7_1072 (range_split z7_1088 z7_1104)) (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 (range_split z7_1200 z7_1216)) (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 z7_1280))))) (range_split (range_split (range_split (range_split z7_1296 (range_split z7_1312 z7_1328)) (range_split z7_1344 (range_split z7_1360 z7_1376))) (range_split (range_split z7_1392 (range_split z7_1408 z7_1424)) (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488)))) (range_split (range_split (range_split z7_1504 (range_split z7_1520 z7_1536)) (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 z7_1600))) (range_split (range_split z7_1616 (range_split z7_1632 z7_1648)) (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 z7_1712)))))))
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
private theorem z8_848 : ∀ i, 848 ≤ i → i < 852 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 848 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 852 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416))))) (range_split (range_split (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624)))) (range_split (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split (range_split z8_688 z8_704) (range_split z8_720 z8_736))) (range_split (range_split z8_752 (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 52 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 52 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366366264561435161956759189323776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_114092__k11_aux

theorem PEqualNP.Outside.V_meta_114092__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366264561435161956759189323776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366264561435161956759189323776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_114092__k11_aux.upper, PEqualNP.Outside.V_meta_114092__k11_aux.lower⟩
