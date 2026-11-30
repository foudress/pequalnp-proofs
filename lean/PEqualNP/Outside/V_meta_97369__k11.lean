import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97369__k11_aux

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

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x1f1f7f7f7f7f7f7f1f1f7f7f7f7f7f7f1f1f7f7f7f7f7f7f1f1f7f7f7f7f7f7f
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x111f7f7f557f7f7f111f7f7f557f7f7f111f7f7f557f7f7f111f7f7f557f7f7f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x557f777f557f777f557f7f7f557f7f7f557f777f557f777f557f7f7f557f7f7f
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x333f333f777f777f7f7f7f7f7f7f7f7f333f333f777f777f7f7f7f7f7f7f7f7f
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x1f1f3f3f7f7f7f7f1f1f7f7f7f7f7f7f1f1f3f3f7f7f7f7f1f1f7f7f7f7f7f7f
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0x11ff33ff55ff77ff11ffffff55ffffff11ff33ff55ff77ff11ffffff55ffffff
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x111f333f557f777f111f7f7f557f7f7f111f333f557f777f111f7f7f557f7f7f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_55
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (23, 19), (23, 21), (53, 21), (23, 22), (54, 22), (39, 35), (39, 37), (53, 37), (39, 38), (54, 38), (53, 49), (54, 50), (55, 51), (53, 52), (54, 52)]
def r1sG : List Nat := [7, 7, 7, 23, 23, 53, 23, 54, 39, 39, 53, 39, 54, 53, 54, 55, 53, 54]
def r2sG : List Nat := [3, 5, 6, 19, 21, 21, 22, 22, 35, 37, 37, 38, 38, 49, 50, 51, 52, 52]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [60710285673219]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 2
  | 4 => 8
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdcc5bfe010e3a9ac
  | 4, 0 => 0xe575418f9e30426f9d33653c3a27dec31abda9cc0f7eddd508e2f8b20609f4f7
  | 5, 0 => 0xa5e2e6eb9d33653c8c2a344e236d2b7b2352f7d6199d117211927a610eb976a6
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33003300330033f000f000f000f0aa00aa00aa00aaff000000000000c000c000c000c0f0000000000000cc00cc00cc00cca000a000a000a0
  | 0, 1 => 0xff000000ffff000000ff00000000ff00ff00ff0f000f000f000fff00ff00000000f0000000f00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x43032103
  | 4, 0, 0 => 0x9c304615b44615462154415a4983544657446354
  | 5, 0, 0 => 0x9c6155046154c461559c15a59615d59681559c65759c6355
  | 6, 0, 0 => 0x9c6155
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x49083ffff6bdfff4a0b6f7ff4a0b6f7daf7f
  | 0, 1 => 0x2c1ff4f802d7c0000ffe83f4f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc98cb1ef629cefe000063130000367340632
  | 0, 1 => 0x7c1fe0f807ffce109ffc0300f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S_55.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (25, 9), (15, 11), (27, 11), (15, 13), (29, 13), (15, 14), (25, 17), (23, 19), (27, 19), (23, 21), (29, 21), (53, 21), (23, 22), (54, 22), (25, 24), (27, 26), (58, 26), (29, 28), (31, 30), (62, 30), (39, 35), (39, 37), (53, 37), (39, 38), (54, 38), (57, 41), (58, 42), (47, 43), (59, 43), (47, 45), (61, 45), (47, 46), (62, 46), (53, 49), (57, 49), (54, 50), (58, 50), (55, 51), (59, 51), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60)]
def r1sG : List Nat := [7, 7, 7, 25, 15, 27, 15, 29, 15, 25, 23, 27, 23, 29, 53, 23, 54, 25, 27, 58, 29, 31, 62, 39, 39, 53, 39, 54, 57, 58, 47, 59, 47, 61, 47, 62, 53, 57, 54, 58, 55, 59, 53, 54, 57, 58, 61, 62]
def r2sG : List Nat := [3, 5, 6, 9, 11, 11, 13, 13, 14, 17, 19, 19, 21, 21, 21, 22, 22, 24, 26, 26, 28, 30, 30, 35, 37, 37, 38, 38, 41, 42, 43, 43, 45, 45, 46, 46, 49, 49, 50, 50, 51, 51, 52, 52, 56, 56, 60, 60]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 7
  | 6 => 52
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb1c3f0bfaebbf6c48ced1e497b199e73354550b7062bd3ea036c1df3
  | 6, 0 => 0xfdf4a2a0fcf71076f80fa0d3ecdb2a90ebed4b1ae6527f1ccfa211b3cc3c097fc2d474bfc060a091bfa4fd38bd15572db9653685b4f847cbacd99b96a8fc3611a59a5c9e9552255f902d5b0c8c0b847c8a7a9a9d84fccbd17b901b0979200ff0764d3db561d2dd3a5d3edab75931249a58bcfd2351b439c44e240b843d7b1e3a3c394efb3bcc4b8e34bd92e32b3aadc32ac299d121f40ce01f601c511e586d1a1ae554351acafc52178028051658ec56128657040feca8e60eccb7400e49fc2e07793dee073b438306e4120e00f8abef
  | 7, 0 => 0xfe971ab2f9554771f92dd199ee12c54de5f2c308d43a869fc43bc065c09075edc02871debc1d1430ba47a138b749d50ab03b1c5fa0e187959437159c8ff96af68f8b65ae62a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce7358f846f242a74e0196926bf19570811167ebc1d
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0cccc8888cccc8888aaaa0000aaaa0000ffff0000ffff0000ff00ff00ff00ff00fcfcfcfc00000000c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaa
  | 0, 1 => 0xcccccccc00000000fff00000ff000000cccccccccccccccccccc0000cccc0000aaaa8888aaaa8888f0f0f0f000000000ccccccccc0c0c0c0ffffffff00000000
  | 0, 2 => 0xffffffff0000ffffffff0000000000000000ffff0000ffffffffffff88888888ffffcccc00000000eeee0000eeee00008888888888888888f0f0f0f0c0c0c0c0
  | 0, 3 => 0xccccc0c0ccccc0c0fffff0f0fffff0f0f0f00000f0f00000eeeeeeee00000000ff00ffffff00fffff0f0a0a0f0f0a0a0eeeeeeeeeeeeeeee3333333333333333
  | 0, 4 => 0xa0a0a0a0a0a0a0a0cccccccc88888888ffffaaaaffffaaaa00000000ffffffffffc0ffc0ffc0ffc0ffff0000aaaa0000f0f0f0f0a0a0a0a00f0f0f0f0f0f0f0f
  | 0, 5 => 0xfffffffff0f0f0f0ffffffffffff0000aaaaa0a0aaaaa0a0ffffffffccccccccffffaaaa000000005555555555555555f0f0c0c0f0f0c0c0fafafafafafafafa
  | 0, 6 => 0xe0e0e0e0e0e0e0e0ffffffffaaaaaaaaaaaaaaaa00000000fff0fff0ff00ff00fffff0f000000000fcfcfcfcfcfcfcfc00000000ffff0000ffffccccffffcccc
  | 0, 7 => 0xffffffffffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x80c7491510340f014838734052031cc2d440ca24052031c615440c20405
  | 6, 0, 0 => 0x2048c734062040c062062220c734062040e1340620334081562040c77c0621e0dd34061031dc34062046c734062040da34062040c765161160c701865c40c734065831cd01565040c734064c40c73406
  | 6, 0, 1 => 0xac40c734062031cda9562040d034062040e934062040e836762040c724062031d2340621b1cd015610334082462040c798065c31cd01562250c7345610308734061031c062460c734056461160cd0206
  | 6, 0, 2 => 0x2040f73406d840c73756204d073406cc40c734061031cdaa462040f204061031cd03162300c73006bc40ca34065831cd0056b960c734062040cdaa062040c736d61160c736a6b040c73c062040c7a986
  | 6, 0, 3 => 0x2031c061562040c734b61031cd03862040c71806
  | 7, 0, 0 => 0x2040c774d01c8103a0734072040c734061ec2040c734072040c7340d5c81031cd02472040c734101c81031cd01172301031cd01c02040c736a62040c734081f62040c734072251031cd01c81031cd02a72045831cd01c81031cd0157
  | 7, 0, 1 => 0x81031ca34072040c734c01c8103c8734070040c734091af2040c7340700810334081881031cd00570045831cd01887840c73407b881031cd01c81031d934070081031c061802031cd01562040c734f01c81031cd0277
  | 8, 0, 0 => 0x2040c73406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcd5f4ff1f5d7abcdeded9d7757329236fea8fffaba7ffea8f2aff07e2bf8efdfefc94000894d4de195575737d7b6ffff
  | 0, 1 => 0xabcdedc90000fffaba7f6aa8abcdeded9d77abc8a86d9c205737d7b6ffffcd5f4fc14000abcdede99557ffffffc94000
  | 0, 2 => 0xffffffc94157fffaba494000000545800157ffffffeddd77ffffffc94000fffaba7ffea80305c5a49d77cd5f4fe1d557
  | 0, 3 => 0xabcdeded9d77ffffffffffffcd5a0a71f480ffffffc94000f2aff5fe2bffcd5f4ff1f5d7ffffffffffff543212126288
  | 0, 4 => 0x451747b0f5d7abcdeded9d77ffffffffffff00000036bffffbeffdffbffffffaba7ffea8cd5f4ff1f5d732a0b00e0a28
  | 0, 5 => 0xfffffff9f5d7fffffffffea85737d7b6ffffffffffeddd77ffffffc94000a8c828490000cd5f4ff1f5d7df7fdff7ffff
  | 0, 6 => 0xcd5f4ff1f5d7ffffffffffff5737d7804000ffffffff6bf8ffffffc94000efdfeffdfdf700000036bea8ffffffffffff
  | 0, 7 => 0x545b6bfff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc0f0f71f1c603c0c0ed8c31033000007e00fff0007ffe00f00ff07e01f8cfcfef800000000c0c6181040333d3807efb
  | 0, 1 => 0x3ccec800000fc00007e000003cceced8d3503c0006d8c000330c0807e31cc0f0f00000003ccece18104ffffff800000
  | 0, 2 => 0xffffff8001fffff000000000000fff8001ffffffff800c31fffcec80000003f0006dfe000300c0800c31cc0f0f618104
  | 0, 3 => 0x3cc0c6d8d04ffff0f7fffc6cc000071f00003ffff800000f00ffffe01ffcc030371f0c203ffffedfffffc33131272ca
  | 0, 4 => 0x3030070c203ccec800c31fff3d3fffefb0000007ffffff00ffc7f81fcfff000007e00cc0f0f0070c233f0f08e0e39
  | 0, 5 => 0xfffffff1f1c6fffffffffe00033303007ec2ffffffed8d35fff3d3800000fccc2c7f8104cc0c0c71f104cf3fdff1ffff
  | 0, 6 => 0xf0f61f1c6ffffff807efb0333d3800000fc0fff7e01f8ffff0f000000cfcfeffdfdf70000007ffe00fffcecffff35
  | 0, 7 => 0xfffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 57 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 57 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 57 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 57 then wireAt i else 0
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
  | 5 => 5
  | 6 => 23
  | 7 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd35eb637b7c8e1ae9ad83019849dd4be21e0594a
  | 6, 0 => 0xe4e004dee2a22ed1e0e498f6cad7f953c70c5a48b3624996aa1ba8b3a5e53bfca30cf0087a98c06569904ec960c081b74d1ea9d84d16710548bfad1f43cfd02243a4ce573cc117773123d1e430bf5dbd2039fdd71c879ee108610d06
  | 7, 0 => 0xf61649e1eab44034c708d5a6c68acfd0c0a94172b40748eeb158ad0fa42346308302b3d677cbd18269904ec95c6222723ba4536017a485a0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4310d200052184010c0188002c861000090c200
  | 6, 0 => 0x121000000420000028400008608000006100002182000003840000090800000000000014200004304000086080000000000000c20000000000000708000002100000000000000000000640800010c100
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 52 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 52 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 9 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (25, 9), (15, 11), (27, 11), (75, 11), (15, 13), (29, 13), (15, 14), (25, 17), (23, 19), (27, 19), (23, 21), (29, 21), (23, 22), (25, 24), (27, 26), (29, 28), (31, 30), (71, 67), (75, 67), (71, 69), (71, 70), (75, 73), (89, 73), (75, 74), (79, 77), (93, 77), (79, 78), (89, 81), (87, 83), (91, 83), (87, 85), (93, 85), (87, 86), (89, 88), (91, 90), (93, 92), (95, 94)]
def r1sG : List Nat := [7, 7, 7, 25, 15, 27, 75, 15, 29, 15, 25, 23, 27, 23, 29, 23, 25, 27, 29, 31, 71, 75, 71, 71, 75, 89, 75, 79, 93, 79, 89, 87, 91, 87, 93, 87, 89, 91, 93, 95]
def r2sG : List Nat := [3, 5, 6, 9, 11, 11, 11, 13, 13, 14, 17, 19, 19, 21, 21, 22, 24, 26, 28, 30, 67, 67, 69, 70, 73, 73, 74, 77, 77, 78, 81, 83, 83, 85, 85, 86, 88, 90, 92, 94]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [104863220564739]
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
  | 0, 0 => 0xffd20ffd28f57f2f57f8ceb8dceb97abadfabaf7fffffffffffffff00040
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffc00f03f0f03f8ce38cce386a9a4ba9a7507db707dfbfffff00000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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

namespace S_111
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (15, 11), (75, 11), (15, 13), (15, 14), (39, 35), (39, 37), (39, 38), (102, 38), (106, 42), (47, 43), (107, 43), (47, 45), (47, 46), (110, 46), (71, 67), (75, 67), (71, 69), (71, 70), (102, 70), (75, 73), (75, 74), (106, 74), (79, 77), (79, 78), (110, 78), (102, 98), (106, 98), (103, 99), (107, 99), (102, 100), (103, 101), (106, 104), (107, 105), (110, 108), (111, 109)]
def r1sG : List Nat := [7, 7, 7, 15, 75, 15, 15, 39, 39, 39, 102, 106, 47, 107, 47, 47, 110, 71, 75, 71, 71, 102, 75, 75, 106, 79, 79, 110, 102, 106, 103, 107, 102, 103, 106, 107, 110, 111]
def r2sG : List Nat := [3, 5, 6, 11, 11, 13, 14, 35, 37, 38, 38, 42, 43, 43, 45, 46, 46, 67, 67, 69, 70, 70, 73, 74, 74, 77, 78, 78, 98, 98, 99, 99, 100, 101, 104, 105, 108, 109]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [122524394521347]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe487fe03cafc5f878cd78ef5fbffffffffffab1b7bcffffffff2c10
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc007fe03c0fc1f878cc38e71d980fdb7beddab0939c6efffffe0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (23, 19), (23, 21), (53, 21), (23, 22), (54, 22), (39, 35), (39, 37), (53, 37), (39, 38), (54, 38), (102, 38), (53, 49), (54, 50), (55, 51), (53, 52), (54, 52), (71, 67), (71, 69), (71, 70), (102, 70), (87, 83), (87, 85), (117, 85), (87, 86), (118, 86), (102, 98), (103, 99), (102, 100), (103, 101), (117, 101), (117, 113), (118, 114), (119, 115), (117, 116), (118, 116)]
def r1sG : List Nat := [7, 7, 7, 23, 23, 53, 23, 54, 39, 39, 53, 39, 54, 102, 53, 54, 55, 53, 54, 71, 71, 71, 102, 87, 87, 117, 87, 118, 102, 103, 102, 103, 117, 117, 118, 119, 117, 118]
def r2sG : List Nat := [3, 5, 6, 19, 21, 21, 22, 22, 35, 37, 37, 38, 38, 38, 49, 50, 51, 52, 52, 67, 69, 70, 70, 83, 85, 85, 86, 86, 98, 99, 100, 101, 101, 113, 114, 115, 116, 116]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [131354981499651]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 12
  | 5 => 82
  | 6 => 160
  | 7 => 37
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcfafffafba1f1279b3eaec95a65c57eaa07e48c79c22a2d99a28e1059254eca7911a330840816af23f46b1530b87bfc1
  | 5, 0 => 0xcbb6a998c62c65dbc2a55d04c1f2fe81c14b3f6bc04a8d6abe264402b567f402b29d4da1b26a80abaf11f8baae0fd387ad8c89d9aa0fbe0da7aa75b9a62deb679bc62963953542d493caa1058d75a5518c59f2fd841f15df800116497e97634b7b9479227930634478c3686472359f107068639f665716d6627812bc617421265da726ac5b9248b55a2b823a541cb8e24a4a2a2049f3dfdd4709ebd64535223d41e213923b5f97873a7bef3038a971df37dfaf7f34d25ae431b323013135dcd5310898682c5293102b17d97122727c7820211a011f9a846d1e9f51b91c470c4e1a2038b70e9742560d3e40490c72f8ee06e22e2c02c65c4c00748946005f6eb3
  | 5, 1 => 0xfa470d95f7d0f524f55e1cc3f49d7949f21024faee50356be96f9a06e59e22bae44c488fe1f178f5dfe986a2dfcd2f8dde81fa7bde6a701ed9eb571cd8d8662fd48ea748cc0b4a5d
  | 6, 0 => 0x6fd28a476cb808ea6a47042f6a256b2e68a04e1868190a0765b4500161d289fa610db49b602a0c44601281e7600abbb55fce0b355e15f5e75b9368e55a8077f859ad93a654e35e6552e8e531516b562c4e7510c549d7b28a486d9cea4820998c47f3807d4558998844752c35444d6ecd41f29f333fce55cb3f54c3c73c8a51813bfdc31d3a6ad51334455f6a2c7660ee2bb7cfd629e84bbd299a60842355841520ca0b611ff52aa91d7f12381b88201e1a4b965d1a378e12189509b4178a9df5176fd6f3164fe45614ed581e12eb756812c10ecd0f1db71a0e0204c60a83aab50a7d68430a5ed106075512f804404a9a04188d3201bdbd9801ab7eac0011eca8
  | 6, 1 => 0xdf952a18de988989dd49ed18dd3a5a7edb161116dad63fadda2b37cdd7b22933d5958215d2e2d68ad20785f6cdbf7322cd5892cdcb219187cb057a63c88860fec6ff8b21c4d016acc1bac198c1744677bf6278eabdcc7eafbd07a950bae35fe8b84ea156b73a2bf3b726baddb0d572e2b0c8b615b0b3e14baf903807a7844403a6ccd9f3a36351ada1429636a117f86a9e8b45489e63a7ee9d85a954961680b3947cf823927ee5909042e3908efd2d488bcc56b985ea7e4885c3903d84eb1540835543c083073a85814065c97fd99f4e7f9bc9237e49eef87ceb13397bef1f5e7b7a118479e044d479cad5f677be8cf176458b127361db947326532f6ff84734
  | 6, 2 => 0xff997430fde7ba54fcb86c3dfb71c78ffa5d9ca3fa3cc45cf8ebe836f87c4b27f839533bf610c9ebf5c83343f4c3f92df3ddb0d9f3c517bbf234e078f08528e8edbd8510eb82ee3beb787581e91da5e7e7ff289fe7adb4d4e7a11b95e6f95c7fe69571d9e6770237e5f8aa7ee422cd46e359b070e0e72aede0bba9aae09529c6
  | 7, 0 => 0xfee325e5fdf919b2f8ad5c21f8739231eda32f29e37a9bc3e1bfe3c0dcd4d7f1c5580fd0c18d3292b81bd132b16773e6ab989b5c92f883ab85e85c638381e5778074a8a07fb503087ec2570e7acb145479675eb66fad8d066c19aef86ad3d4086981f9dd6502e0db64980b2963548af5623d3b8f6018f2274c026c3246782875292c55cc200bb9b714543f840c0f5fe5064346da
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa008800aa008800aa008800aa0088ff00ff0000000000ff00ff00000000f000c000f000c000f000c000f000c0cc00cc00cc00cc00cc000000cc0000f0000000f0000000f0000000f00000ff00ff0000000000f0000000000000c000c000c000c000c000c000c000c0aa00aa00aa00aa00aa00aa00aa00aa
  | 0, 1 => 0xff00cc0000000000ff008800000000ff000000ff000000ff000000ff0000a000a000a000a000a000a000a000a0ff00cc0000000000ff000000000000f000c000f000c000f0008000f00080ff00ff0000000000ff000000000000cc00cc00cc00cc00cc00cc00cc00ccf000f000f000f000f000f000f000f0
  | 0, 2 => 0xee00ee0000000000ee00ee00000000880088008800880088008800880088f000f000a000a000f000f000a000a0aa00aa0000000000aa00aa0000000000000000ff00ff000000ff00ff00ffcc000000cc000000cc000000cc0000ff00ff00ff00ff0000000000000000f000f00000000000f0000000000000
  | 0, 3 => 0xf000f00000000000f000f000000000ff00ff00ff00ff00aa00aa00aa00aa0000ff000000ff000000ff000000ffcc00cc0000000000cc00cc00000000aa00aa0088008800aa00aa00880088ff00000000000000ff000000000000cc00cc0088008800cc00cc00880088f000f000f000f000a000a000a000a0
  | 0, 4 => 0xff00cc00ff00cc00ff008800ff00880f000f00ff00ff000f000f00ff00fff000f000f000f000f000a000f000a0fa00fa0000000000fa00fa00000000f000f000c000c000f000f000c000c0ff00ff00ff00ff00ff000000ff0000f000000000000000f0000000000000cc00c000cc00c000cc00c000cc00c0
  | 0, 5 => 0x3f003f003f003f003f003f003f003f0f00ff000f00ff000f00ff000f00ffaa00aa00a000a000aa00aa00a000a0550055005500550055005500550055fc000000fc000000fc000000fc0000ff00ff00ff00ff00a000a000a000a0cc00cc00cc00cc00cc008800cc0088ff00ff00ff00ff00f0000000f00000
  | 0, 6 => 0xff00cc00ff00cc00ff00cc00ff00cc5f005f005f005f005f005f005f005fcc00cc00c000c000cc00cc00c000c0ff00ff0000000000ff00aa00000000f000f000f000f000f0000000f000000f000f000f000f000f000f000f000fff00ff0000000000aa00aa00000000aa000000aa000000aa000000aa0000
  | 0, 7 => 0xfc00fc0000000000fc00fc00000000e000e000e000e000e000e000e000e0ff00cc0000000000ff00cc00000000a800a800a800a800a800a800a800a8c800c800c800c800c800c800c800c8f000f00080008000f000f00080008033003300330033003300330033003300000000ff00ff0000000000ff00ff
  | 0, 8 => 0xff00ff00aa00aa00ff00ff00aa00aaaa00a000aa00a000aa00a000aa00a0ff00ff00ff00ff0000000000ff00ffcf00cf00cf00cf00cf00cf00cf00cfcc00cc00cc00cc0088008800880088ff00ff00ff00ff00cc000000cc0000300030003000300030003000300030500050005000500050005000500050
  | 0, 9 => 0xff00ff00cc00cc00ff00ff00cc00cc0000f0000000f0000000f0000000f0ff00ff00ff00ff0088008800880088af00af00af00af00af00af00af00afff00ff00ff00ff00aa00aa00000000ff00ff0088008800ff00ff00880088ff000000ff00ff00ff000000ff00ffff00ff00ff00ff000f000f000f000f
  | 0, 10 => 0xfa000000fa000000fa000000fa0000ff00f000ff00f000ff00f000ff00f00000ff00000000000000ff00000000ff00f00000000000ff00f000000000ff000f00ff000f00ff000f00ff000fff00ff00ff00ff0033003300330033ff00ff000f000f00ff00ff000f000f00000000f000f00000000000f000f0
  | 0, 11 => 0xff00ff00ff000000ff00ff00ff00000000ff00ff00ff000000ff00ff00ffff000000aa000000ff000000aa0000fa00fa00fa00fa00fa00fa00fa00fafc00fc00fc00fc00fc00fc00fc00fcff00ff00ff00ff00aa000000aa0000ff008800ff008800ff008800ff0088ff00ff00f000f000ff00ff00f000f0
  | 0, 12 => 0xee000000ee000000ee000000ee000000000000000000000000ff000000ffee00ee00ee00ee00ee00ee00ee00eeff00aa00ff00aa00ff00aa00ff00aaff000000f0000000ff000000f00000000000000000000055005500550055ff00ff00ff00ff00ff000000000000ff000000cc000000ff000000cc0000
  | 0, 13 => 0xff00ff00ff00ff00ff00aa00ff00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1c400804140c08041c4048d41e2048041c2808d4182048040c2c480414204874141448040c2020740c14200406080804
  | 5, 0, 0 => 0x1c8ce0022a19108121d43220a240286420401150c0d00022a38f893c3543011a748a8e1070d9150c0c08d22a1870100614d0832008a86062401851c20b9622a38a892845470812009a860a480115
  | 5, 0, 1 => 0x1c0402622a38f815845432b02008a86440c08050c380aa1aa1870852014328060402864e2048051c246a622a38f813c0143221c046a861c9448051c2010900a18d011a45472412348a8806084805
  | 5, 0, 2 => 0xc3998100a181813c0143371010028e3e25b1151c7da8022ad07081201430e66246a8e142403250c3809e1aa6840900c545081201828e3e0179150c0402e22a38f895a454d1512008a8e14204ac5
  | 5, 0, 3 => 0x1c2840072a3850812354f891a748a9f42040115060403822a38f811a454f8312348a86060561151c7c48030a1870d5e45430e76348a8e742401151c20c9422a38f8d724547011ae08a9f42246915
  | 5, 0, 4 => 0x1c2080900a68f810045430e7c588a8e3e2550d50c380b622adc508120145081200ea8e142008057a8840900a284031201510e3e246a9f0200e9153e0c08022a68f891a45430e02f08a8606017915
  | 5, 0, 5 => 0x110e3e04028e7e040115
  | 6, 0, 0 => 0xc384440045830e0a2401160c38409010d831a120191160c8840900c1830e1025b1160c384350045830e102610060c3840900c5830e10020916443840900e1871f12040116107c4803a4587083e04011634204807045830e10260116
  | 6, 0, 1 => 0xc38409012d8006060401150c384090061a50e102401160c3840d72458349102401160c384090121a38e1024a11600187011a45510e107c48061cfc4090045830e102631163420f890045830e102404560c8870900c9830e10243916
  | 6, 0, 2 => 0xc3849e00c98337104801160c204809c45830e102404d60c384099845830800e4e9161c2049e00e18308422401160c38420004583080601c9160c384811a4583081234e9160c384011a458308062469160c381810045830e1024f2c6
  | 6, 0, 3 => 0xa23848064458308500c48061c20480a045830e3e2469161c204ac7045830e7c2401160c8870800e5871f120069161c20f893c0183221c2048d60c200803a45831a1001c9169e3841c00458303120401160c201810045831a10246916
  | 6, 0, 4 => 0x1c204804c45a39a102401161c20f895845832b102401160cdd10812018322102401d61c20b89004583221c2008060d4c4806445830e12b191160c884031201830e100293960c684010045830e10a048061c904090045830e102550d6
  | 6, 0, 5 => 0xc3841e00e58357102401160c384093c35870812022b860c384190045871f120191160d5818900458308120171160c88d081201830e102405260c3840900a983081202a9160c385081201830e3e0401161c240327045aa0e10240116
  | 6, 0, 6 => 0xc3842c7245800e3e2469150c3848090c9830e10cc48060c2049e0075830e020069160c384013c0183080624f0060c384090801830eb82469160c3ad810045830e102405a6922048070458359102401160c3a2006445ac0e3e240116
  | 6, 0, 7 => 0xc204ac3a45830e123591160c391890045830e100561160c201895845910e142048060d804090045a88e102401160c684093c01870800e5c116be68409004583081202f1161c2048d70459e8e102401160d744090045830e1024d916
  | 6, 0, 8 => 0xd90409604587083e01c916102401d704587080201c1160c384095a45836310240116107d089004584031201c1160c384cc6445800e142048051c20f891a45830e00e591160d4c4090045830e102406260c3b0881201800e3e040115
  | 6, 0, 9 => 0x107c189004583681c2048060c240323a4583221c204ac60c380806445830e1025e1160c233890045830e102406660c0c4806445830e1194b1160c6840958458361342048060c384005e45830e2a240116342049c0045830e10ec0116
  | 7, 0, 0 => 0xc3840900e48b861c232890045c3371c2048022e187081200e9170c3840312008b800c204803a45af861c2048022e0030e10040116001840312008b000c38400724580061c2048d22d6030e102401170c3840900c88bc70c384090045e7861c2048022e007083e240116
  | 7, 0, 1 => 0xc3840900348b800c384095845830eb62048022e1ab0e102401170018708127803061c204802845c30e102401622e187083e2401170c3840900e08b861c204810045c30e1024e0022e003221c2048060c38d0812008b861c204805845c006342048022c1870812480117
  | 7, 0, 2 => 0x30e120191160c3840900c08b861d704090045c3641c2048022e007081201c116
  | 8, 0, 0 => 0x30e10240116
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6e9eed3dffffa47ffa0fffffffffecfdfdb0d8fc3e1f53e3ffa47f4a0b3f7f6ef7dba7bb4f7f
  | 0, 1 => 0xffe91ffe83f0f87d4f86e9eed3dffffa47f4a0ffffffffffffa47f4a0b3f7f6ef7ffffffffff
  | 0, 2 => 0xffe91ffe808a5b90b5ffffffffffdba2034f200016e02d7ec0d8590d8ffffe08003ffa47f4a0
  | 0, 3 => 0xffe91ffe83ffffb6f7f03c1e0ac1ecf845bb806e9eed3dfff0a07d4a0b3f7f6ef7fffffb6f7f
  | 0, 4 => 0xfffffffffc005b8005fffffffffffffa47ffa0ffffffffffffffff4f8fc281f5282cfdfdbbdf
  | 0, 5 => 0x4c080910800f0782b076e9eed3dfe45844b080fc3e1f53e3ffffb6f7fb3f7f6ef7fffffff4f8
  | 0, 6 => 0xfffffffffe45844b080b3f7f6ef7fffa47ffa0ffffffd3e0000000000ffe90dbc81b07834478
  | 0, 7 => 0xffe91ffe83fffffffffffe91ffe81ba7bb4f7fb3f7f6ef7ffffffffff4c08091080005b8005f
  | 0, 8 => 0xfffffffffdba7bb4f7fffffe0817ecfdfdbbdfb3f7e4ad7fffffdb0d84c0809108245844b080
  | 0, 9 => 0xfffffffffc0f0782b07ffffe4ad7dba7bb4f7fffffedbc83ffffffffffc3eff53ffffff82000
  | 0, 10 => 0xfc3e1f53e3fffffffff03c100ac03ffa47ffa0fc3e1f53e3ffffa6420ffe91ffe80005b8005f
  | 0, 11 => 0xffff1fffe00f5f82b5ffc3e1f53e3fffffffffffffffffffffffb6478febeff7ffffffffffff
  | 0, 12 => 0xfc3e1f53e0000000b07fffffffffffafbfdffffc3e1f53e0000049080ffffffd283f0f87d4f8
  | 0, 13 => 0x3fffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x288e2504e7ff007ff00c03d98e3d0c3ce980c8c03c1803c3ff0060000003180e310ba399473b
  | 0, 1 => 0xf8c01f0403e0f87c0f8060c4018cbe3007c000c03d9803c3ff007c00030f3a6e7371cf763ef6
  | 0, 2 => 0x3ec007fc00820890109c70c58f8c8ba0014700003fe0fffcc0c8180c8ffffe000031c0060000
  | 0, 3 => 0xc70018f803ffff9473b07c1e0fc1cc3001b9002e82251c27e0007c00030c226e4271cf700632
  | 0, 4 => 0xf8ffbf07e4e3ff9c1ffc73dd81bcbbe0077f00c73198fb13fffffc0f8c000180000c0ce1b8cc
  | 0, 5 => 0xffce7f1cecff0f9ff0f2e8c451ccb45c66b8c4f03e1e03e3ffff8063230f3a60727ffffe00f0
  | 0, 6 => 0xf8ffbfe7f7e7ceff9cd30f186e713ff007c700c73dd803c0e3089c109ffc0051c00a03814038
  | 0, 7 => 0xf7c01efc0018f703ef6f8c01fe4009a399073b20b3a4e7371c0063e00cf0c5918c800ff800ff
  | 0, 8 => 0xffce7ffcecb8391463affffe003fce3ce9f9cd30f3a40427ffff980c8c70c5818cb04c6638c4
  | 0, 9 => 0xfff3bfff341c0703e06ffffe40424fb399c73bffffe51c03ff08fff09f83fff03ffffff9c109
  | 0, 10 => 0xe83e1d03e3fcff7fefe07c000fc03fc007fe00f8fe3f07e7ffffe4632ffc23ffc2400f7000f6
  | 0, 11 => 0xfffe1fffe01fff83ffff80e1f00e3befff7ffff7fffeffffffff94038f8be3f07e7fff77fff6
  | 0, 12 => 0x383e0703e0000003f073effe7fffffaf9fc7fbf83c1f03c000006b8c4ffffff0003e0c87c0c8
  | 0, 13 => 0x3fffffc7fb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 105 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 105 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 105 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 105 then wireAt i else 0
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
  | 4 => 4
  | 5 => 37
  | 6 => 62
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9823aa837c5e97695c8757b44a277948
  | 5, 0 => 0xfc461207fb9bac53fb97570dfa7f51baf5746ff2f547c8ebf3237f83f07c425fedd45cb3e6770237dfd69939d388b522cfb5e469bdd1c797b9e7eb70b512e750ad9f7b18a785d9b29dfa87e2994dd43691da67fe8de5100087bfb885823574c879b309d56fd5965c5dedf6bb50a92bc14db02e65493ddb733aa0723831eb1b4b298b8fb61d7d30130feac6040ee8929d07752665
  | 6, 0 => 0xfdb5eb38fb5b1b9ef936d236f3dbff14f3cb0296f1a048eee7e618f3e5204c41df960884dac10464da8ae072d360e36fd34d982cd1b30fc8cf58402ecd33f6c6cbed7737c466781dc220ecb3baad807bb91d70d1b63da14ab3932d14aeca3512a769ffd8a76764aca2801124a1dbf5849f6126e9980105f48d9317068ce45c0c8b6620fa86c10f3881c9475e7d2d6acb7addc3cf78dee025735e4b796bfe2a8466c2c4d15abe33c855e37f74515df6324f48d1de4edae85f47d565a6437697bb3e53fa0f3915c8b336baf9193496afb131a25c7b2f478ce12d2343792149c967208029bc1af5e5ff190cbd8413e8f463138279c70861fe9d
  | 7, 0 => 0xffe0a4e0fe93ff06da8dfe87d3ddc970b99b7f08ae8b23179c3a8c3987baa2dc7364ddb366c2c4d15fbc4a4a5b2202473b40825b33cd162315eddc020e7a6fca
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x421a884180200d4420c0218401086011832084300
  | 5, 0 => 0x10042100000c82008000084218400002008420000000860800010820080000641084000042084200001a884100000842008000084108400004208420000190421000010c2108000084100400004208020000100421000010c018800004021840000211082000029086100001082008000000000000004208420000202861000000a4308000084100400003208420000004861000008021080000641084000032084200
  | 5, 1 => 0x4350c2000021042100001044308000000218200000590c200
  | 6, 0 => 0x121000000000000000004304000000004200000000000000000840800000002840000000000000000012100000000000000000210400000021820000000021000000086080000000000000000000000000000e100000004208000000320400000001c2000000084100000006408000000420400000000c200000008010000000030800000043040000001002000000000000
  | 6, 1 => 0x1c20000000841000000064080000000084000000000000000000e100000008608000000018400000010020000001081000000000000000000284000000210200000000e10000000420800000032040000000142000000000000000000908000000048400000000c2000000002100000004008000000008400000021820000000000000000086080000000000000000210200000000a100
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 82 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 82 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 160 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 37 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 37 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 9 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 9 := S_119.noCircuit

def isoMv_123 : List (Nat × Nat) := [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]
theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_iso isoMv_123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (25, 9), (15, 11), (27, 11), (75, 11), (15, 13), (29, 13), (15, 14), (25, 17), (23, 19), (27, 19), (23, 21), (29, 21), (53, 21), (23, 22), (54, 22), (25, 24), (27, 26), (58, 26), (29, 28), (31, 30), (62, 30), (39, 35), (39, 37), (53, 37), (39, 38), (54, 38), (102, 38), (57, 41), (58, 42), (106, 42), (47, 43), (59, 43), (107, 43), (47, 45), (61, 45), (47, 46), (62, 46), (110, 46), (53, 49), (57, 49), (54, 50), (58, 50), (55, 51), (59, 51), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60), (71, 67), (75, 67), (71, 69), (71, 70), (102, 70), (75, 73), (89, 73), (75, 74), (106, 74), (79, 77), (93, 77), (79, 78), (110, 78), (89, 81), (87, 83), (91, 83), (87, 85), (93, 85), (117, 85), (87, 86), (118, 86), (89, 88), (91, 90), (122, 90), (93, 92), (95, 94), (126, 94), (102, 98), (106, 98), (103, 99), (107, 99), (102, 100), (103, 101), (117, 101), (106, 104), (107, 105), (121, 105), (110, 108), (111, 109), (125, 109), (117, 113), (121, 113), (118, 114), (122, 114), (119, 115), (123, 115), (117, 116), (118, 116), (121, 120), (122, 120), (125, 124), (126, 124)]
def r1sG : List Nat := [7, 7, 7, 25, 15, 27, 75, 15, 29, 15, 25, 23, 27, 23, 29, 53, 23, 54, 25, 27, 58, 29, 31, 62, 39, 39, 53, 39, 54, 102, 57, 58, 106, 47, 59, 107, 47, 61, 47, 62, 110, 53, 57, 54, 58, 55, 59, 53, 54, 57, 58, 61, 62, 71, 75, 71, 71, 102, 75, 89, 75, 106, 79, 93, 79, 110, 89, 87, 91, 87, 93, 117, 87, 118, 89, 91, 122, 93, 95, 126, 102, 106, 103, 107, 102, 103, 117, 106, 107, 121, 110, 111, 125, 117, 121, 118, 122, 119, 123, 117, 118, 121, 122, 125, 126]
def r2sG : List Nat := [3, 5, 6, 9, 11, 11, 11, 13, 13, 14, 17, 19, 19, 21, 21, 21, 22, 22, 24, 26, 26, 28, 30, 30, 35, 37, 37, 38, 38, 38, 41, 42, 42, 43, 43, 43, 45, 45, 46, 46, 46, 49, 49, 50, 50, 51, 51, 52, 52, 56, 56, 60, 60, 67, 67, 69, 70, 70, 73, 73, 74, 74, 77, 77, 78, 78, 81, 83, 83, 85, 85, 85, 86, 86, 88, 90, 90, 92, 94, 94, 98, 98, 99, 99, 100, 101, 101, 104, 105, 105, 108, 109, 109, 113, 113, 114, 114, 115, 115, 116, 116, 120, 120, 124, 124]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [104863220564739]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 9
  | 6 => 61
  | 7 => 360
  | 8 => 321
  | 9 => 31
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xef0c4037e7d15676bbe9c8c99d7120b2977d567d75862ae86e9aba6f445fb0760d953716
  | 6, 0 => 0xffd48848ff34e7c4fed3f6a6f4389a14f0a3ce44ef0c4037ed8d64f5dc051c2dd5afa335d3004921d2ec74cdd1e96f40cbfe783ac9ba9aacc6154cd7c4bc4097c405e489c001035dbe74452dbc7ee91db8996e8fadf4fb33ac70884bab83590aa86e2bcba6678aa0a28d2bc7a04fce4b95a534938cf978fa8cdb9e198c2e1736848edc297f58410c7e58a2b67e20b97b7d5373e2789afcba766aba21743815e568f8dd185e0cd01e5c298de6585277ff553e1d6d54e2edaf4d3228444a219f003e2658c1350f6f562c0753bf2b0313742743a927263fbba125675e001f2a15a11ceed4311cd75ebc1667aee4087c281401aae7c3
  | 7, 0 => 0x29118cb728e7344628a985ec287b3a16286b66a526bde4b6267a268c261ad7fe258e4f99254d36b024b2ba8123f9055122ee679722b04850211147761fec59ca1fc5d5bb1da452a71d9e8e0a1d59316e1c5b8e121c463f541c1b4f211bf5e1041bcbd4961bb2d2541b02b2151aa5aeb51935201218f7261518bc599e17c4581e168978ae166030cc15ff762c150a31071474cb40142b739813a9910b12d2d9e1125300e01246b2cf12373fbc11a581a2114e9fe20de70c250b1d4f2d0af3449f0ada0c450a43a2c80a35e04f09380fd408ec05ad082fa9590800c97f0796f16d060a6a3f037ac1ba037872b202dd7276025d319401a4701e00ddacaa00b91cbb
  | 7, 1 => 0x5948325b5923a626585a78fd55e5f96d557fc666548979ee54357bce519206525180ed0e515b7ef1510572814f9c40164f475a144d29f60b4cafc42b4c4074054ba1a81c4b738f9b49640b9848404e5647c2e0ae47b34a91479cdda9478ebddc471cba9c470b1f8f46f8d08f465ec54c4640145345569c9143af5b174211d0224100951840c821be40383abf3f9b7e3c3e37de0c3da1925e3d2edc593c67488a3c1464d73b8650ad38548d8338095fd83675ac15347febe234169700341521d833d58b4232cf991732a63d7230e893b33096061d3056d5992ea2529b2e93880f2e39d5ce2df7d7e62d147ac22c6d3bcb2bb7946e2a994cca2a4e6ff52a494870
  | 7, 2 => 0x853763cd85325e868505c93884f5290b8387904d8327345182af60f181f99a1681d7a2ad80b06233809ab383805cd3f87fb9bcc77f7740317d6d98b07d6c15fc7d0a8db37cc6eb497c18cc777b662f577b3f20127a31278c79f6d084782b5af0765dae2275fe789e758401bd7544289b7473effc7318b3507304484972cc7d5d72b06053729fed6870ace6516eb8d1a76e295eb96e13b0096df6438069d59c896937a9b768e44eaa677801c767607f7d66f34cfd660b6b3d65fba40a6546fc196501abaa64fc05b464e7d4c5643dc7a96407f08863e67dd563d279b561a56128619726f160504ce85e772aa45e0f23d95b6f40065b026d0f5a0651d159b50b98
  | 7, 3 => 0xb0a4bdffafe18784af476e04ad62c5d4acb8afd5ac05e740ac013418ab5fa395aafa63baaa24d6b7a9d98de9a8b96270a815e587a8058b55a7a7a77fa6c8dad4a592a6daa4e76e44a4ade5d4a458f83ba3341c68a257c8cfa1e8076da1d88848a13bc272a0aa04589ffe549f9f5a37549ef5815a9e77ac619e0ff80c9d7fe0ee9cdea3709cc61d6a9cc06a8a9b71092a99f07409993a630598d1428797acbdb193abcbd19313eb499240c04192165aca9181ceca91549cab9151415f90faa9729058e3418edc8e0a8db1ba7b8d0aed9e8c1f03558b85b24d8b7973b78af8dd74887a3a6288367220881f9cfd87ffda0c875bae1686f3314986815118854d7a54
  | 7, 4 => 0xe4d793fbe4cb9d88e16b748fe16874dae123dac1e1001510e02ea024df0f2d53ddf0bf48dcd42ee6db6756b3db3d6d18dabbe70ed9fa87a1d969bdaed8c02ba6d7c3d499d7bd41c1d6e6c563d6d07c34d69e9c4fd69be29ed5afa335d4faffb6d45b1f47d44210d4d2218c4dd02833bad00e1af0cfc1de9bceb9b6ddcd12eb77ccab5ddbcc6abd50cc1419cbca9d12e7c9f6ecd5c671ebdfc639282cc4198dc8c2dfd697c27c6a58c1d4f210c07bc497bf9a88d3bf8c0a66bf07bd26bdd8f3b1bda6d551bd816734bd3adb21bcc14c03bc0272abba97fc73b94fde4eb88cd23eb8160f6db7df36a2b7ae08a2b76fe95bb33107d2b2de4f3db2a1db38b274dfec
  | 7, 5 => 0xffd52eb8ffa11d82ff7ee44bff797c13fd1a809ffd0b11e2fc6db308fc5978d2fa6baccef9e9b0ecf8d8aad7f89eebc9f85308cbf7deb805f7aedcd5f75f624af746a627f6abdb76f6650233f6393c69f5b61788f50fedf3f494a606f387188af383f695f2ec0243f25253aef0cdf12ff0b53a11eef3e85ced4b5bdbed1a1a08eb1c1147eafa1bbcea86bbddea787837e96737fde84e4ac1e6f19e3ce651a75d
  | 8, 0 => 0x31cd2cc231a90883311d5e6430f8a76830e2f8b82f2a78582ee480802e5ad0f42e4d59812dbc729b2d85324f2b1fd4852aef8e702a709c152a134ad929cf964b29c1469029bd37e2292cd5a0284eb304281f543527b71d74254a64ef24ebbc0224582c842406283b2337f35b2167a44920d826661e3e88b51c429a3b1b7a5e6c1afe2ed51a69146e19adf7131795e8971526407d14e4c638145035bd137f559c12afea600fd78a7a0f0eb80d0e6cd5970dcb36fc0d3268a60b0609310ab35a530a7b81a90a39349c0a332f5108f35af2089092cb074f616d06f173f9069910f804d9263804c0635402c61e3b02aad2c5029f3d03012c952500ddf2a30028e6e6
  | 8, 1 => 0x640b0b2163794d0761c4ca09611f4c9560e2837260de9ed75faa0f485f8fb3395f78e8c65f42f66a5f26e47d5f0070025ec4e5225df314645d9313835c99a7b05c09abb45b642e405abc8ed05a2a1e4757071c3855ca6f1f52c743405288adbf4f3dc68f4eee4c044ee79c974ea4dd984dc826234c976bcf4c197ce34b8bd0864b68370a4999d4f84982a83a493fdda948c49ed0479eb2bf4747e7a84719203d44a1f91242890576416b83fa4127055141063c87404f1c0b404bf1993fe11f963d6e44253c5a87423bfeaee53ad1ad2e394fb8b438e13390379bce5136b8da2f35d682b2357fa902353ad8eb3517af453415ef493320e7c332f7a626321af598
  | 8, 2 => 0x95152c9b93ed392e925f47ca924c0e4490bdf75290222cbd8f7e85b78e6174548d8d8c8c8d7d2b808c564a1f8bf9ac1f8af104c38abc432d891d8b73890870db86ca8c49863e8dca8552cf1784a3647c848e733984833e2e8315e72a8269d18280f8674380761e00800a23d07fd0a08c7f07cb617d7af2fe7b34b1e67b0689127ae5581c7a7d51517a3f320a79eed83c796de2c77703944876f5200b75b4b9f875799391748f851c7433b9e773f5bfea73c806ee739aba4d723112c270c409cc709f29e06ff842d26def1a866ddf9bf86dc9ac696c6fb5386c3fb0cc6b6945db6aad1ab56a2af34b69982383697b8d36685e33e1668492776673a3f3648b31c7
  | 8, 3 => 0xcd12eb77cb9ed109cb4cccc0c88e04d1c78ef939c647bb61c473b8cdc3cac511c35c2706c31a71ffc2838668c1c7c6d9c15f4a0cbeaa9bedbe9151c1be33af47bb22517aba7e2584b9c254c7b9344ae2b917cd8fb8c5c946b7df36a2b1c03c6db09a4fd3afe962b7afb0ccd5af547629aedf1bd4ac0707d9ac040c56ab5143c1aaab0016a9dcb0daa920f00ca900583aa8557bcba850758ba8249728a7b45779a707e295a6132c8fa3cf5dbfa390573ea1f93924a1a54eb9a0580e3a9fdffdca9ea809f79d88b8ae9d7dd3be9d5b548d9d4346a79cbba7049b8539029ac5a49b9a24df7599e605dd9980045f98a02c33972a67f6971576b39684ea8295a5e402
  | 8, 4 => 0xfdcbb131fc959272fc566e63fc481500fbb7c077fb443382fad91c3ef9cf5244f5fca222f59ee1c6f589f083f4d53b27f4611a7ff4062968f3f7ad9df3b5d1abf3481209f2d80fa1f2d2750bf2721ab8f11ca230f0fd7c3cf0c94cbff08bbb4af023cf4befe3c371ef8f5aa1ef56e089ed407379ec02065cea52f08fe9c11186e970ad47e8509b6ce815afe5e7484ecae682d354e646e807e60659a2e1daa23be04b7191df424ec7deea97d0de821b03dd19f566dc73032bdb78ca7cdb1011a3da3e4308d92f797bd83ae811d744e4e4d70629ebd6d9413cd5c491f4d5a17579d56e1b5dd5459bb7d4faffb6d46d5c29d3803890d2cc32a8cf539ec1cdec97dc
  | 8, 5 => 0xff369139
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fddcd7784cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b398956eb2f317faac905a35aa179779a31aba40a11191f49222e77085e9baae7be7163e7b9511f55c4f4d0e586cdc5d4d8b8bdc4772ad2b475dbbe83dd5d1c130be6335227957f7120d0f3e0c51f0e9
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55557777555577775555777755557777ffffcccc00000000ffffcccc00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cccccccccccccccccccc0000cccc0000aaaa8888aaaa8888aaaa8888aaaa8888
  | 0, 1 => 0xffff0000ffff0000ffff0000ffff0000aaaaaaaaaaaaaaaaaaaa8888aaaa888833333333333333333333ffff3333ffff00000000ffffffff00000000ffffffffeeeecccceeeecccceeee0000eeee0000888888888888888888888888888888880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff00000000ffff000000000000
  | 0, 2 => 0x33333333333333333333333333333333f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0cccccccc88888888cccccccc88888888ffffffffffffffff000000000000000000003333000033330000333300003333ffffccccffffccccffffccccffffccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacccccccccccccccccccccccccccccccc
  | 0, 3 => 0xaaaa0000aaaa0000aaaa0000aaaa0000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffffffffffcccc0000cccc000055555555555555555555555555555555a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5eeeecccceeeecccceeeecccceeeeccccaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffffffffffffffffffff0000ffff0000
  | 0, 4 => 0xcccccccccccccccccccc8888cccc8888aaaaaaaaaaaaaaaaaaaa0000aaaa0000cccc3333cccc3333cccc3333cccc3333fff0fff0ff00ff00fff00000ff000000cccc0000cccc0000cccc0000cccc0000aaaaaaaa55555555aaaaaaaa55555555fcfcfcfcfcfcfcfcfcfc0000fcfc0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 5 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffff0000aaaa0000ffff0000aaaa0000aaaaaaaa00000000aaaaaaaa00000000ffc0ffc0ffc0ffc0ffc00000ffc00000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffccccccccccccccccccccc0c0ccccc0c0
  | 0, 6 => 0xeeeeeeeeeeeeeeeeeeee0000eeee0000ffff8888ffff8888ffff8888ffff8888cccccccc33333333cccccccc333333339999999999999999999999999999999966666666666666666666666666666666eeeeeeee00000000eeeeeeee00000000eeee0000eeee0000eeee0000eeee0000ffffccccffffccccffff8080ffff8080
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000cccccccccccccccccccc8080cccc8080aaaa5555aaaa5555aaaa5555aaaa5555ffffffff88888888ffff00008888000000000000000000000000ffff0000fffff0f0f0f080808080f0f0f0f080808080fff0fff0ff00ff00fff0fff0ff00ff00f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0
  | 0, 8 => 0xffffffff88888888ffffffff88888888dddddddddddddddddddddddddddddddd44444444444444444444444444444444fcfcfcfc00000000fcfcfcfc00000000cccccccccccc8888cccccccccccc8888ffffffffffffffffaaaa0000aaaa0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0aaaaaaaaaaaa8888aaaaaaaaaaaa8888
  | 0, 9 => 0xcccccccccccccccc8080808080808080ffffffff0a0a0a0affffffff0a0a0a0afcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffffffffff0f0f00000f0f0000fffffffffffffffff0f00000f0f000000000ffff0000ffff0000ffff0000ffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 0, 10 => 0xcccc8888cccc8888cccc8888cccc888800000000ffffffff0000ffffffffffffe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0fafafafafafafafafafafafafafafafaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffffccccccccffff0000cccc0000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222
  | 0, 11 => 0xffffffffffffffffffff3333ffff3333ffff555500000000ffff555500000000ffffffffffffffff3030303030303030ffffffffaaaaaaaaffffffffaaaaaaaafffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ffffffffffffffff3333333333333333ffffaaaaffffaaaaffffaaaaffffaaaa
  | 0, 12 => 0xccccccccddddddddccccccccddddddddffffffffffffffffffff0000000000005555444455554444555544445555444400000000fcfcfcfc00000000fcfcfcfc0505050505050505050505050505050500000000ffffffff00000000ffff0000ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000
  | 0, 13 => 0x5555000055550000555500005555f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030ffffffffffffffff1111111111111111ffffffff11111111ffffffff1111111111111111111111111111111111111111ffff5555ffff5555ffff5555ffff555555550000555500005555000055550000
  | 0, 14 => 0xffffcccc00000000ffffccccffff1111ffff1111ffff1111ffff1111ffffffffffffffffffffa0a0ffffa0a0ffffffffffffffff333300003333000033330000333300003333000033330000f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f10f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c03030303030303030303030303030303
  | 0, 15 => 0xcccccccccccccccccccc000000000000ffffffff55555555ffffffff5555555555555555000000005555555500000000ffffffff00000000ffffaaaa0000000000000000000000003333ffff3333fffffffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000cccccccccccccccc8888000088880000
  | 1, 0 => 0xffffffffffffffff00000000ffff0000ffff000000000000ffff00000000000000000000000000000000cccc0000ccccffff3333ffff3333ffff3333ffff3333ffffffff03030303ffffffff030303030000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffffaaaaa0a0aaaaa0a0
  | 1, 1 => 0xfffffffffffffffffffff0f0fffff0f0ffffffff33333333ffffffff333333333333333300000000333333330000000000000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0ffffffffffff0000ffffffffffff0000f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ff11ff11ff11ff11ff11ff11ff11ff11
  | 1, 2 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffff00000000fffff0f000000000ff00ff00ff55ff55ff00ff00ff55ff55ffffffffffffffffffffccccffffcccc0000ffff0000aaaa0000ffff0000aaaaffffffffffffffff3333333300000000aaaaaaaa88888888aaaaaaaa8888888877777777777777777777777777777777
  | 1, 3 => 0xffffffffffffffff0000000033333333ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0f003f003f003f003f003f003f003f003fffffffffffffffff2222222222222222eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffffffffffffffffffffffffffff000000000000000000000000ffffffffffff
  | 1, 4 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a33333333777777773333333377777777f5f5f5f500000000f5f5f5f500000000000f000f00ff00ff000f000f00ff00ffffffffff00000000ffffcccc00000000ff00ff00ff00ff00ff00ffffff00ffffaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8ccccccccc0c0c0c0ccccccccc0c0c0c0
  | 1, 5 => 0xffffffffffffffff00000000f0f0f0f0fff00000ff000000fff00000ff00000000000000555555550000000055555555ffffccccffff0000ffffccccffff0000ccccccccc8c8c8c8ccccccccc8c8c8c8ffffffff0000aaaaffffffff0000aaaaccccccccccccccccc0c00000c0c000000000eeee0000eeee0000eeee0000eeee
  | 1, 6 => 0x33333333222222223333333322222222ffffffffffffffff5555000055550000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050ff00ff33ff00ff33ff00ff33ff00ff330e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e00000000777777770000000077777777ffffffffaaaaaaaaffff0000aaaa0000
  | 1, 7 => 0xffffffff00000000ffffffff0000ffff00000000eeeeeeee00000000eeeeeeeeffffffff00003333ffffffff00003333ffff0000ffff5555ffff0000ffff555500000000333333330000000033333333ff50ff50ff50ff50ff50ff50ff50ff50ffffffffffffffff000000005555555500000000000000005555ffff5555ffff
  | 1, 8 => 0xf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000fffff0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffffffffffffff0000333300003333f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f500000000000000000f0fffff0f0fffffffffffffffffffff0303030303030303
  | 1, 9 => 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeee0000ffff000000000000ffff0000000000000000cccccccc00000000ccccccccccccc0c0ccccc0c0ccccc0c0ccccc0c0fafafafaaaaaaaaafafafafaaaaaaaaa00000000000000005f5f5f5f5f5f5f5f
  | 1, 10 => 0xffff000000000000ffff0000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa00000000aaaaaaaa00000000aaaaaaaaffffccccccccccccffffcccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
  | 1, 11 => 0xfffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa0000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefe0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 1, 12 => 0xfffffafafffffafafffffafafffffafafafaf0f0fafaf0f0fafaf0f0fafaf0f00000cccc0000cccc0000cccc0000ccccfffffffffafafafafffffffffafafafa0f0f00000f0f00000f0f00000f0f0000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfcaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 1, 13 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ececececececececececececececececeeeeeeeecccccccceeeeeeeeccccccccffffa0a0ffffa0a0ffffa0a0ffffa0a000000000f0f0f0f000000000f0f0f0f0fffffffff0f00000fffffffff0f00000cccccccccccc0000cccccccccccc0000ffffaaaaffff0000ffffaaaaffff0000
  | 1, 14 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffa0a0a0a0ffffffffa0a0a0a0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f00f0f0f0f000000000f0f0f0f00000000ffffeeeeffffeeeeffffeeeeffffeeee
  | 1, 15 => 0xffffffffaaaa0000ffffffffaaaa0000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8aaaaaaaaaaaa0000aaaaaaaaaaaa0000fffffffffffff0f0fffffffffffff0f0fafaaaaafafaaaaafafaaaaafafaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4030501005040305000d5030501000c50403050b0a50403010009508030501005040305010750603050100504030201005
  | 6, 0, 0 => 0x40305011f0a612060305011160f031e1011146040305101d00604120305011c6040f03101b14606180305100060403051a011160f0803051019604180305001760403050b101160f03161511146040305011113604120302011160403051001006040f0305010e6
  | 6, 0, 1 => 0x4032a10111462903051011146041803051a0a60f08030528116040f03020111612080305011160418031000096040f0305272660403052511146040f240510116060305230014604120305010060f030510221461808030510006040f0321201160418030510076
  | 6, 0, 2 => 0x40f0305370a6043603050111612030501110c60f03053511146040f030534146040f030533146030532310a1460430030510116040f032f11146042e0305011162d0305152c146040f2b0510116040305011100618030510000c604120301110960418030501006
  | 6, 0, 3 => 0x40f033f28116040f03053e116040305103d146041803021000604120305110d600040305010050f3c03051011604030510003b604180305100060f033a15111460f39051511146040f030501006040f033801116
  | 7, 0, 0 => 0x40f03054a11177040f0305151c1470403111709491470f0305480a0c147060f030511171470f0803051011267040331101109147470f03051117147040f030546451470418030510111370f034405101c147040f030543111470f03051011420c7040f4105101c147040f030510401470f0803051001117
  | 7, 0, 1 => 0x4180f0354105370f03101c090c1470f0344051117147040f5203051011704180f390510117040f41051117147040f03055150147040f030510114f7042d030515111474e0f0310110914704034d20114914704034c101149147041203051001117041803051a10117180f080305101c7040f031011094b7
  | 7, 0, 2 => 0x45f0f030511177180f080305111770f030515112c1475e0f0305101c147040f030511175d75c2d0305102c1470305101c490c1475b035a1011491470f03051159170c70412180305101c70f030548320a1470f030510113b0c7045803101f0914704030510571f147180f03051011567040355101149147
  | 7, 0, 3 => 0x403161011491470f031117090c147610305601149147040f660310110970403051001114975c0f03052c17147040f03051065147180f030532101170f0305101164147040f03105363147040f03050017147180f03051011627610f03601109147040f03100111097470f0305151114704180f0305480a7
  | 7, 0, 4 => 0x12061803051011704180305101c497040f030510116c70f034d20110c1470403021011491470f034c10110c14703051117490c1476b0f03051011147041218030511177040f03050a6a14704180f03101c09703053110110c147046903051068147040f03056711147060f030510001471808030510111f7
  | 7, 0, 5 => 0x41803051117737040f037210111475c0f0305152c14704180f031117097030532311011147580305101f0c147040f03101171147040f0305101c597040f0320117014704180305101f0a704030510230014704030548310a1470f035510110c147040305101f6f147470f03056011147040f036e116d147
  | 7, 0, 6 => 0x47603051011147040f030537101170f03161060111470f03325510111470f031610110c14704750f03051011704180f034d20117040f030511177470f03051001110c704180f034c1011704120305101d11704180f0305101970412030223111470418030511174975c0f39051011147040f0348550a147
  | 7, 0, 7 => 0x7c180f030510117040f030510117b7040f03101d110977a037910110c147040f03051011787040f030510071470f0305101177147042d03101109147180f0305101c0c75b180f035a1011704360305101f1470412180305100070f030210110c14704180f03551011704030523111314704180310111f097
  | 7, 0, 8 => 0xf860305151114712180803051011704120305231c147040f03051011857180f030511170c7048403051173147830f03051011147060f03101109147041803051011827470f0310110914704180f03161011761180f030560117040f030510811c7040f03051011807040f0305107f1177e0f0305107d147
  | 7, 0, 9 => 0x40f030510421c704410510114914718030510111f0c70f03441011091478a860305101c147040f3905101c147040f030511811774e0f03051011147040f03891011147040f88051011147610f030515111470603051011491470f030510110c87747030510114914704180f030210117040331551011147
  | 7, 0, 10 => 0x1206030523111470f0305101d110c71808030510114978f0f08030510117040305151149147040f032105101178e0f0305118d1470f030532110a147180f080310110972d030510110c147040f0315110914704691803051011703440510114914704037910118c147040f030510110d7048b05101149147
  | 7, 0, 11 => 0x40f030511421775c0305102c49147040f95051011147470f033a101114704940f030501117040305100049147040f03545317147040305101193147040f030511179278a8603051117147040f390511171475c0f030510911470f030532101c1475c0f03102c09147040f03054890147040f03100009147
  | 7, 0, 12 => 0x470f0305480a147040f0510119c1475c0f03161011147041803051011007040f03051c59177040f030510119b7040f03051a0a147040f0305101c3b7040f03059a0a147990f08030510117040f030510119870f03054a10110c703101109490c147041218031011097040f0310119714796180f030510117
  | 7, 0, 13 => 0x4180fa2051011706180f03051011704030531101c14747180f0305101170f030515110c147040f031c1709147041203052300147040f030510a11470f035a10a011147042e180305101170f0305321117147040f030510119f7610f03166011147049e0f0305102670f410510110c1470f035a10119d147
  | 7, 0, 14 => 0x40f030510a91170403051011a814704180f030528117040f031011a7147040fa20510113b7040f030511a61470f03a505101c1470f030510000c147040f034d201c147040f034c101c147040f051011a4147a3180f0305101170403051c1749147041218030501117041803101109497040f030511173b7
  | 7, 0, 15 => 0x4180f030515117040f030501110a704030531111714704030510115949704361803051011704ac18030510117040f0305ab111471218030510110c75b0f035a101c14704030510111f3b7180f03440510117042d034c1011147aa030510114914704180f410510117040f03101159097040f0355101c147
  | 7, 1, 0 => 0xf03051c170c1475b0f035a1117147040f660305101c7180f031011090c70439ae0510111475c180f0305102c7040f0355111714704180f030510007040f0316101c147470f03051011147610f0305601c147040f030510011c7040f034c11171470f0305102cad14704180f0338101170469180305101c7
  | 7, 1, 1 => 0x40f034c15111470403051011814970f03051011590c7040f03161117147040f030501111770f034d442011147047a0379101c147040fb3051011147040f031011b21471803051011490c70f03051011b1147045803051f17147040f0302101c147040fb00305101170f030510110caf70f0344102011147
  | 7, 1, 2 => 0x40f03051011b87060f03021011147040f030511b7147040f0305101cb675c0f034c102c1470403051001111f7000418030510006040f0305100014704180f03051c1770f08030510113b7040f03021117147041203231109147045f0f030510117040f66030511177040f03b510b4147040f03051511147
  | 7, 1, 3 => 0x412030510113b7040f03480a09147bd0f0305101114704bc0305101114704035410534914704180305101f1c70f03056011bb147043905101149147040f03101142097040fba05101c147040f03051011b97040f030511179b704120f0305011170f03056011911478a8603101109147047a03791117147
  | 7, 1, 4 => 0x40f03021000147040f03051011c37040f03c21011147bf0f030510113b7030532101149147040f03051011c17040f03051011c07040f0305101d1c70f03051011810c70f0332101109147040305480a49147bf180f0305101170f03055a151114704180f0305100e70f03051011be147042d0305101c147
  | 7, 1, 5 => 0x4180f030527117aa0f03051011147042d03051117147040f03050120117040f03054a101c70004120305011160403101c0949147040f0311591709704030531100a147048f0f033f10117060f0305101c147040f031011093b704180f03c410117470f0305101c14712030523110c14704180305111f177
  | 7, 1, 6 => 0xf035410530c147040f03051d11177040f03051011c87040f03c71011147040305115917497041218030210117040f030510c61478603051011c5147
  | 8, 0, 0 => 0x4035405101149148040f0305101c17148040f03059a101114804580f0305101c148040f03051011cb148040f0305105111148470f030510110a14804030510111c49148040f030510ca11148040f0354101109148040f0305101113148040f0305110a1714861040f0305101c148040f03c9051011148040f0310111c09148040f860305101c148
  | 8, 0, 1 => 0x4120f0305101c1487a0f030510110c148040f03051011ad148040f030510a01114861040f03051117148040f030510119d14800180f030510110c7040f03ce051011148040f8603051117148cd040f0305101114804030510114982148049e180f030510118040f0305481117148040f03051a1011148040305101149cc1485c0f030510110c148
  | 8, 0, 2 => 0x4030510112c49148040f0305d010111480f03540510110c14804180f030510112680458030510111f148000412030523111470f030510111c0c148040f03051011911488a040f03101109148040f0310112c0914804840f030511171485c04180f03051011804180f0305100111800040f03051011817040f03cf05101114804580f03051117148
  | 8, 0, 3 => 0x40f03051011d4148040f0305d31011148047a180f030510118008a860305101114700040f39051011147040f030560110a1485b040f0305101c148040f034d101109148040f0305101c45148040f03b505101c14804120f03051117148040f03051011bb14804180f03055a101180f030510110cd21488a04030510114914804d10f03051011148
  | 8, 0, 4 => 0x5c040f034c101114800040f0305480a14704180f030510111c8040f0305101f0a1480f030510110cd7148040f030510201c148040f030510118c148040f030510601c148040f03d605101114800040f03051011427040f03051011d5148040f0305101c0c14804034d0510114914812060f0305101114800040f03541053147040f0305101c49148
  | 8, 0, 5 => 0x40f0305201117148040f030546101114800040f03101c09147040f03056011171488a0f030510110c148040f030511170c148040f03051011c5148040f03101109d8148040f0305111749148000f03053210111475b040f0305111714804120305102311148040f030510115014804030510115349148040f030511177314804180f03540510118
  | 8, 0, 6 => 0x40f03111709147040f0310110a09148040305101109491485c0f03055a1011148040f0305511117148040f030548100a1480f034d0510110c148040f031023110914800040305101c4914700040f0305115917704120f03051000148040f030510116314800040f030510113b7040305101149da148040f03d9051011148040f0310111f09148
  | 8, 0, 7 => 0x40f034d201114700040f034c10111470004030511174914704030510110a49148040f0305101182148de040f03051011148040f030579101c148000403053110111478a04180f030510118040f03dd05101114804180f030510112c80f03051011530c148dc040f03051011148040f0305101170148040f03051011d214804db0f03051011148
  | 8, 0, 8 => 0x40f030511178d1480f030510111f0c148000f0305101c0c14761040f03101109148005b0f035a1011147040f03e205101114804030548101149148040f860310110914804e10f030510111480494180f03051011800040f0355101114704180f034d0510118040f0305101159178040f0348101109148040f03051011e014804df0f03051011148
  | 8, 0, 9 => 0x40f0316101114700610f0305601114700040f03051001117045803051011491480f03051011090c148e4040f030510111480f03051023110c14804180f03051011538040f031011170914804690f0305101114804580f03101109148040f0305105711148040f03101109e314861040305101149148040f03057911171480004580305101f147
  | 8, 0, 10 => 0x40f030546101c14804120f031011091487e040f030510111480004180f0305101c7040f03055a101c148040f03e60510111485c042d0305101114800040f03021011147040305101149e5148000f030511170c14700040f660305101170f030510110a0c14847040f03051011148040f034d102011148040305101117491485c040f0305101c148
  | 8, 0, 11 => 0x4180f08030510118610f0305106011148042e0f03051011148610f030510110c148040f030511175014804180f03051011098040f030510116f1485c0f030510112c1485c040f0305111714804e80f03051011148040f0305101100148041203051011491480f03054810110c148047a0f0305101c14804e70f0305101114800047a03791011147
  | 8, 0, 12 => 0x40f03051011d81488e040f030510111480f030510110ceb148040f0310110949148047a0f030511171480f030548321011148048f180f030510118ea040f030510111485b040f031011091480f03051011170c148040f035405101c148580f030510110c1480004180f030511177040f03055a111714804180f030510110a8040f030510e911148
  | 8, 0, 13 => 0x120f030510110c1480403051020114914800042d030510111476104180f0305101189904180f03051011804ec0f03051011148040f0305111c17148040305106011491485c040f030515111480403051011490c148000418030510111f7040f036e051011148040f031060110914804180f03054810118040f031011090c1485b040305101149148
  | 8, 0, 14 => 0x40f03054a10117000403101109491470403054831101114800060f030510111478a040f0305101c148040f0305102c1c14800470f0305101114704690f0305101c14804180f0305101117800040f0305101d117040f030510116a1480458180f030510118040f0305ed1011148040f035405111714804360f0305101114804ac0f03051011148
  | 8, 0, 15 => 0x40f030515111478a040f03051117148040f0305112c171480f03051020110c148040f03101109f1148000f034405101114700040f41051011147040f034855101114804f00f03051011148040f034d05101c1487e040f0305101c1480f03051011490c1480412180f030510118040f03051011ef1485b0f030510110c148040f0305ee1011148
  | 8, 1, 0 => 0x40f03101109d4148000f031011090c147615c0f03051011148f3040f03051011148005c0f0305102c147040f0305101cb41485c0f8603051011148040f034d0511171480f030510110ccb1485b04180f03051011800040f03051000147040f03f205101114804840f03051011148040f03051011e5148040f030510531c14800180f08030510117
  | 8, 1, 1 => 0x4180f03053f101180f034d44051011148f6040f03051011148040f030510231c148040f03051015111485c040f0310110914804f50f03051011148040f0305115317148040f0305101f1c14804180f030510201180003051011490c1470004121803051011704180f0305106011861040f0316101114804180f030510110c8f4040f03051011148
  | 8, 1, 2 => 0x40f036e051117148f9040f03051011148040f0305111f17148040f0305101c68148040f0305101145148040f03f805101114800040f03051c17147040f03b5051011148040f0305100a1c1480004180f031011097f7040f030510111480f03057910110c1488e040f030511171485c040305101149148040f0354101153148040f0305101c09148
  | 8, 1, 3 => 0x40f030511176d148fc040f0305101114804120f03021011148040f0305111709148047a0305101149148040f030548101c148040f030510fb11148040f0305231117148047a0f03101109148000418030510114970403055a101149148040f03051011fa14804180f030510113b8040f0305101190148040f0305101c7d148040f030548110a148
  | 8, 1, 4 => 0x40f03051011597
  | 9, 0, 0 => 0x40f030510111f14800040f0305101c147040f0305101153148040f034d0510111488a040f03051011148040f030510112c148040f0354051011148040f030510111c148047a0f030510111480004180f030510117040f03055a10111485c040f03051011148000f030510110c147040f03057910111480004030510114914700040f03101109147
  | 9, 0, 1 => 0x40f0305102011148040f0305106011148040f030510110c148040f03051011491485b040f0305101114804120f03051011148040f030510111714804580f0305101114861040f03051011148040f8603051011148040f030548101114800040f03051117147040f030510110a148040f0305101109148040f0305102311148
  | 10, 0, 0 => 0x40f03051011147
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
  | 0, 0 => 0xa8c249c901110a8cc0d84900007fffffe4a08887ffffffe4a00033578ebc7d7877357e47fc7d72fffffff9282221fffffff928000f2afc57e2bfe2f2affe07e2bfc66af1d78faf0ee6afc8ff8fae5eaf1b7fb676efeaf31b61b670c0ae7b6c6dfdddeae67e4f6dffff
  | 0, 1 => 0xfff9207ffe440fff526a7ffe942b9edb1b7f777ab99f93db7fffd50e480498910150ce49e498f3e0000006d7ddde00000006d7fffffffffffffffffffd6fa7ffeb401824b124e5578181782d24ebdcca87143828788ca81b803828d1ffffff9282221fffadf4928000
  | 0, 2 => 0x5439201262440543102212628466af1d70ead0ee6afc8ff0eaa5eaf1b7fb676efeaf3bf77b675efffffffffffffe0010920000040000000000000000000000000007fffffffffffffffffffffffffd5cf6d8dbfbbbd5ccfc9edbffff578dbfdb3b77f579dfbbdb3af7
  | 0, 3 => 0x57392036fe440573122236fe9466af1d63a587966afc8fe3a51a3ffffffffffffeaf31b61b670c1518493920222151981b0920000659c7338f4f0d65939c7b8f5cbffffffffffffffffffffffffffd5cf6d8dbfbbbd5ccfc9edbffffffffffffffffffffadf4fffd68
  | 0, 4 => 0xabc6dfed9dbbfabcefdded9d7bab9edb1b7f777ab98b111b7f5a2af0001b670002af10921b67041fffffffed7fe5fffadf4fed568abc0006d9c000abc42486d9c102b9edb00200002b99f93c020003bf7bfff7f7effbf75b69f7f2c1128c35c32b43b129d23bc32a97
  | 0, 5 => 0x99671ae397a5d996e93de3974fffff9d7ffff2effffdbfffffeffffe481fff9103ffd49a9fffa50ae7b6c0080000ae67e4f008000fbefdfffbfffffbed6f87fbeb466ac72b8fa2d166aaa4538fa503ffe4812502abfffd49a92505af578dbfdb3b77f579dfbbdb3af7
  | 0, 6 => 0xffffffffffffffffd6fa7ffeb47ffedb3fff777fffbfb7ffffffeaf1b7f6c8d542af3bf776c8a1006092c493955e0605e0b493af7fcfb69db63550fcfd0fa5b62847fffffe4a08887ffffffe4a0003ffe481fff9103ffd49a9fffa51ffffffffffffffffffffffffff
  | 0, 7 => 0xcd5e3af1f5e1dcd5d01a71f48055e36ff6ceddfd5e77eef6cebdd5ceda6dbfd5415ce4ac8dbfa51ffffffdbbb77ffffadf4dbb8600000000000000000290580014be6af1d70ead0ee6afc8ff0eaa5ffffffffdaffcbffffffffdaff19abc75e3ebc3b9abf23fe3eb97
  | 0, 8 => 0xffffffedddbbffffffffeddd7bd5e36ff6ceddfd5e77eef6cebdea309272404442a330361240001dfbdff9282221dfbffbf928000abc6dfed9dbbfabcefdded9d7bfffffffffffffab9cb591b7f5a3efbf7ffefffffefbfff7fefffeae7b6c6dfdddeae67e4f6dffff
  | 0, 9 => 0xabc6dfed9dbbf010ad95a0956bffffffe7a58f97ffffffe7a51a3bf7bfff7f7effbf7ff7ff7f7ef9abc75e3ebc3b9abf23fe3eb97fffffffffffff32a86f00e0a347ffffffffffffe6aea4d38fa500001b7e0006efc002b6560005afffffffffffffffffffffffffff
  | 0, 10 => 0xabc4966d9caafabc6f4ded9d7b8000001b5f7778001482db5ffff3578ebc7d7877357e47fc7d72fbeff7defffdffbeffe7fefffff451c3230f4e0d4513907b0f5cbfffffff6eeddffffeb7d36ee1815cf6d8dbfbbbd5ccfc9edbfffea8724024c4880a86204424c508
  | 0, 11 => 0xffffffffffffffffd6fa7ffeb47ffdb4e4a08887ffe97d24a0003ffffffffffffd1065248418281fffffffffffffffffffffffffffffffff9f5f1dffffffff9f5cbe6af1d60a080866afc8fe0a0003ffffffffffffd50e52c8498a91fffb6cfffdddfffefedfffffff
  | 0, 12 => 0xabc6dfed9dbbfabcefdded9d7bffffffffffffffffeb7d24a0102a309272404442a3303612400000000006979d5e0000000697bf7208041080010020800c00800000000001b5f77780000001b5f5a3ffffffb776efffffffffb775ef578dbf9202221579dfbb920000
  | 0, 13 => 0x249800111000080900000006ebf9d79fbf2eeebfc9ff9fbe7d10608041810011044008418201ffffffffffffe0010920000040ffffffc941110fffffffc94000000000000000000000000000003ffeda7fffd543fff4be9fffa5151800092000015188090920000
  | 0, 14 => 0x36beeef000000036bffffffc903fff2207ffa9353fff4a3ffffffffffffffffffffffffffffffffffffffea87296424c5485439201262440543102212628466af1d78faf0ee6afc8ff8fae5cca87143828788ca81b803828d020420004040802040040040408
  | 0, 15 => 0xabc6dfed9dbbfabcc6d84900207fffffe4a08887ffffffe4a0002a309272404442a330361240001ffffff9282221fffffff928000000000000000054339279263cfffff9d7ffff2effffdbfffffeff356081c7d10033554029c7d201578dbfdb3b77e0610d20493860
  | 1, 0 => 0xfffffffffffff000849036beb47ffc9024a00007ffa93524a00000000000000000000a41600052ffff240fffc881ffea4d4fffd28ffffffcb43150fffffffcb420400024b00005578001682c000b5fffffffffffffd146f65ec3d7afffffffffffffeae77f6f6dffff
  | 1, 1 => 0xffffffffffffffffffffffffffffffffedb1aa87ffffffedb142150e480010000150c408801000000018a00003440000900000040f2afdffe2bffff2afff5fe2bffffffffffffaa87ffffffffff4a33578ebcfdf977357e47fcfdf3fe55f8afc57fc5e55ffc0fc57f8
  | 1, 2 => 0x32a1c50c081a232a06e00c08307fffffe4a08887ffffffe4a0003cabf15f8aff8bcabff81f8aff1ffffffffffffffffffffffffff0006df8001bbf000ad9580016bfffffffffffffaa1ca5900201015cf6d89372abd5ccfc9e9375eff9f6d3b6c6aa1f9fa1f4b6c508
  | 1, 3 => 0xfffffffffffff00084901222a47fffffffffffffffffffffffffc000000182838800000001828d008204000800000820004008000fffffffffffff54394b21262a47fffffffffffffffffffffffffffffffffffffffffffffffffad00000000000000000520b6d7fbf
  | 1, 4 => 0x32a1c50e0a1e232a06e00e0a342a1c9009312202a188110931423b779ef2504443b77e77f250000000000012801a0000000012807ffffffc941110fffffffc940007957e2bf15ff17957ff2ff15ffd5cf6d8dbfbbbd5ccfc9edbffff578dbfd32b63b579dfbbd32a97
  | 1, 5 => 0xfffffffffffff000849030b5ebfffc903fb52207ffa9353fb54a000000000000000000000000001fffffffffeaa1ffffffffffd28abc6dfed9dbbfabcefdded9d7bffffffe4a0ddffffffffe4a0b5eaf1b7fb676efe2531261865080000dbf000377e0015b2b0002d7
  | 1, 6 => 0x543920126244054310221262847ffffffffffffd46626c2480103b779efe7d7c77b77e77fe7d72f10841182020211098030820000f2afc57e2bfe2f2affe07e2bfc1950e287050f1195037007051a000000048891000000000488a11ffffffffffffffffadf4fffd68
  | 1, 7 => 0xffffffc941110fffffffc9414b8000001b5f77780000001b5ffffffffff2504443fffffff250001fff240fffc881ffea4d4fffd28000000122244000000001222847d77e6ff95ff97d77ffc3f95fe3ffffffffffffc00212400000800000000000001518d29b920297
  | 1, 8 => 0xcd5e3af1f5e1dcd5f91ff1f5cbab9edb1b7f777ab99f93db7fffc0000000002abc00000000005af9abc75e3ebc3b9abf23fe3eb97fffffffffffff000849000002066af1d78faf0ee6afc8ff8fae5c0000000000000ca8ad96382d7fffffffffffffe2050960040448
  | 1, 9 => 0xcf5ebef5fdebfcf5ff1ff5fdfbefbfdf78faf0eefbff9ff8fae5ffffffffffffffffffffffffffe000dbf00022200015b2b000000000000249caaf0000000249d7bd5e30d76ced0ed5e75aef6ceadf7dfefbdfffbff7dffcffdffffe000000000000175c84d09e1428
  | 1, 10 => 0x36be440000000036be9477ef1d7efef0ef7efdaffefeedd1c72d8d3f3abd1c4fc1ed3f7ee2443080c141c42440c400c1468fffdb67ffeeeffff7f6fffffff8000001b5f77780000001b5ffffffffffb776efffffffffb775efbeff7defffdffbeffe7fefffff
  | 1, 11 => 0xffff3affff450ffffb7ffffe947ffffffffffffffffffffffffffbf7bffb776effbf7ff7fb775effffffffffffffffffffffffffffffdb67ffeeeffff7f6fffffff80030d4000d0e800548ac000a5ffffffffffffffffffffffffffe45018a18103444500d80181060
  | 1, 12 => 0xffffbeffffefffffff7fffffffefbf9d7bfff2eefbfd9ffbffefc001b7e0006efc002b6560005afffffffffffffffffffffffffff32a1000e0a04032a02600e0a1477ef7ffefefdff7effeffefefdffffffffffffffffffffffffffeae7b6c61e9c1aae67e4f61eb97
  | 1, 13 => 0x573d3236fee4d5733b27b6ffdff7ef7ffefefdff7effeffefefdfffffffb776efffffffffb775effffa64fffdc9bffef6dfffffbf00000030b4e0d000000030b5cbfffffffcfaa887fffffffcfa402af1b7fb674442af3bf77b67041fffb6cfffc881ffefedffffd28
  | 1, 14 => 0xffffffe9d5b1dfffffffe9d54bfffffffcfaf8effffffffcfae5ffffcebe7d7877fffedffe7d72fffffffdbba221fffffffdbb820fffffffdfdfbfffffffffdfdfbf7ef7ffcfaf8ef7effeffcfae5cca87142000400ca81b80200001ffffffffffffffffffffffffff
  | 1, 15 => 0x1fffffffffeaa1ffffffffffd288b469ee59dabf8b4ef1de59d7bab9edb1b7f2202b99f93db7f4a3ffffffffffd77fffffffffff7fbefb6ceffdddfbeefe5fefffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfccff9ff81ffcfccf8ff7f81c77ff803c0000007fff3ee40000033038e1c7c7873303e07dc7c70dffffff0000001fffffff000000f00fc07e01fe0f00ffe07e01fc66000038f8c0c660700e38f88100f001fb63666c0f00001b6300006600c00fc0060660e0100fc71
  | 0, 1 => 0xfff0007ffe000fff00007ffe00019edb003f3338198380403f1c7f0ffe049c9993f0ffffe49cffe000000ffffffe0000000ffffff03f007edff99b03f00006dfe000180030006001818038040061c4cfc71e383878ccfc1f823838f3ffffff0000001ffe0000000000
  | 0, 2 => 0xfc3ff81272664fc318231272c566071c30c0c0c6607c0fb0c08100f001e003000c0f39f720030e3ffffffffffffe0000000000000000ff8000066400018230000c57ff803ffffccdffff3ee7fff9d40cf6d801f999c0cc7c8e01fbf607800fdb1b336079cfb9db1a75
  | 0, 3 => 0x33000007e0000330000007e0066071c07070f1e607c0f87071e7ffffffffffffc0f00001b63001f98493ff03331f99c1b8ff020430cc718e7078430c18c30e70c101f803f6ffccd81ff3ee76ff9d40cf6d801f999c0cc600c01fb05fffffffffffffffe0000fffc00
  | 0, 4 => 0x3c007ed8d99b03c0700ed8c38819edb003f3338198000003f0000f3fe1b6319900f0608db63315f81ff0fc03fc1f800000fc000003c0006d8c00003c00006d8c00019edb3fc0ccc0198f91ffc08133f38fff7f7e7f3f00001f7f000000000c303030001c038c30204
  | 0, 5 => 0x3031c06383878303e03c6383067ff8003fffc0c7fff00e3fff813ffc00001f8003ffc000001f800067b6c00000000663e47000000f00fc07f81ff8f0000007f80006600e3f8f80f1e6003f078f81e7ffc0000007fffffc00000007fe07800fdb1b336079c038db1a04
  | 0, 6 => 0x3fdb7edfffff03f00006dfe007ff8033fff001fff83807fff1c40f001e49c99900f39f7249cb15fe049c2418007fe00e0124187100fdb1edf3ffc00ff8ff6df3c701fedbc00000001fffffc0000000fc001b7f80000fc0001b7f801ffe00fffff337ffe0000fffc00
  | 0, 7 => 0xcc0e3871f1e1ccc0000071f00001e003f6c6ccd81e000036c60000cc92601fe6600cf837001fc09ffffff0018007ffe00000018000000000000000000ffff8001ffe6071c00000006607c0f8000003f03fe1f807f83f03fffdf807f1981c70e3e3c39981c038e3e204
  | 0, 8 => 0xffffff800c003fffffff800c38ffe127ffc6ccdffe73ee7fc69d4030007b6066600338371b604099f9c7f00000019f9ffbf00000003c007ed8c00303ce7dced8c38fffffffffffff8198000003f003c03f01fe07fe3c03fff1fe07f8067b6c00fc0060663e4700fc71
  | 0, 9 => 0x3c007ed8d99b00000000000007fffffc007031fffffffc0071e73f38fff7f7e7f3f3ff7ff7f7ef981c7000e0c09981f03e00e182fffffffffffff33f00000e0e007ffffffffffffe60000038f8000003ffe0007ffc003fffe0007fe07fb6fdbffffe07fffffdbffff
  | 0, 10 => 0x3c0066d8c00303c0700ed8c388000003ffffff8007fffffffffc0030c187c7870003e07d87c70d9e7f7ce3ffcff9e7fe7fe3ffff000c30007060400018030070c17ffffff6c6ccdfff800036c6003fcfff849f999ffcc7c8e49fbf6007b6000e4cc8006304600e58a
  | 0, 11 => 0xffffffffffffffff18237ffec57ff924c0000007fff06e0000003fffffffffffff300600c41c305ffffff00fcccffffffff00fdfbfffffff1f1e1cffffffff1f1c366071c00000006607c0f8000003ffffffffffffff0c608c49cb15fffb6cfffcccfffe3e47fffdfb
  | 0, 12 => 0x3c007ff8d99b03ce7dcff8d3affffffffffffffff80000000003f30007fe06663f338371fe0408000000fbfbf3e0000000fbfbf730c0418e0018030c00c00e00000000003ffffff80000003fff003ffffffb63666ffffffffb634ea07800f0000000079cfb9000000
  | 0, 13 => 0x2498001998000e0dc0001027e1ffc39f9f3e7e1fc1fb9f9e3b3038e041c1813300600c41c305ffffffffffffff800000240000ffffff9200000fffffff9200007e012409000007e000000900003ffc927fffe663fff8371fffc09f98000ff00001f980000ff0000
  | 0, 14 => 0x7fff99b00000007fff3afff9243fff0007ff80003fff003fffffffffffffffc600dfffb05ffffffffffffff86000024e400fc30001272000fc300001272007e073c39f8f0e7e07c0fb9f8e18cfc01e383860ccfc1f023838e260638004040c06060040040408
  | 0, 15 => 0x3c007ed8d99b03c00000000007fffffffc0ccc7ffffffffc0813f309260000003f338370000001ffffff0000001ffe3e470000000000000000000fc3ffff9273ffffff1c3ffff0e7fffc0fbfffe1b300001c7c00033000001c7c00007800fdb1b3360600000001800
  | 1, 0 => 0xfffffffffffff00000007ffe007ff80000000007ff8000000000000000000000000039f720004ebfffff0fffccc9ffe3046fffd8affffff8202060fffffff8202040006db00003338000f91c0007efffffffffffffc000600c01c305ffffffffffffe066300600fd82
  | 1, 1 => 0xfffffffffffffffff81f7fffc37fffffc9393327ffffffc93962bf0ffe00000003f0c608c00000000038f00003c60000fc1000079f00ff87e01ffcf00ffff7e01ff7fffffffff0007ffffffffff0033038e1cfcf9f3303e07dcfcf1df81f90fc03fc1f81ffc0fc03f8
  | 1, 2 => 0x33f1c78c0c18333f07e08c0c38ffffffc0000007fffc0f8000003c03f01fe07fe3c03ff81fe07f9ffffffffffffffffcfb9fffe75000fff8000667000ffff8000fdffffffffffffffe18c1180000000cf6d8003000c0cc7c8e0030e3f9fff3ffe7ff9f9ff1feffe78e
  | 1, 3 => 0xfffffffffffff00000001272c57fffffffffffffff8f91ffff7ec000000383878c00000003838f21fe07f00fc00e1fe000700fc03fffffffffffff00318230072c501fedbc03f33381fffffc03f7effffffffffffffffffffffff8000000000000000001ffffffffff
  | 1, 4 => 0x33f1c7800e06333f07e0800e3cfe1ffc3ff9ffe7e18c11bff9e3bf339e60000003f33e37c00000007e00f03fc03e07e000103fc07ffffff8000000fffe7dc8000007807e03f00ff07807fffff00ffc0cf0d801f981c0cc7c0e01fbe607800fc303030079cfb9c30204
  | 1, 5 => 0xfffffffffffff000000071f1c37e00003f000007e000003f00000000001fe066600000001fe0409ffe00ffffc001fffcfb9fffc0003c007e18d81b03ce7dce18d3affffffc000333fffffffc0007ec0f001fb63666c0000001860000001b6f0003ffe001ffff0003ff
  | 1, 6 => 0xfc3ff80072664fc318230072c57fffffffffffffe600003fc0003f339e7ffc7e73f33e37dffc70d980410e303031981c038e30204f00ff87e01fe4f00ffe37e01fd01f8c3c6070f181f83f046071e4000001ffcfff00000001ffcf1dffffff00fcccfffe000000fc00
  | 1, 7 => 0xffffff8000000fffffff8001ff80000036fffff800000036ffffffffffe0001993ffffffe000315ffe000ffff331ffe0000fffe04000000127266400000001272c57e07e43fc0ffc7e07ffe3fc0ff3ffffffffffffc0000001fe04080000000000001f99ffffff03ff
  | 1, 8 => 0xcc0ff871f1e7ccc0f83f71f1c7019fff003f3338198f91c03f7ec0000000007ffc00000000007ff981c70e3e3c399803006e3e182fffffffffffff00018230000c566071c3ff8fce6607c0fbff8e180000000000000cfffffe383fffffffffffffffe6060040040408
  | 1, 9 => 0xcf0e3e71fde1fcf0ff1ff1fdfbe79fdf38f8f0e679ff9ff8f8e1bffffffb7ffffffffffffb7fffe001fff0000000001ffff0000000000006d8d99b00000006d8d3a81e00036c6c0c01e700e36c68133cfef801f999f3cffcfe01fbf60000000000001fffcff9ff1e7d
  | 1, 10 => 0x7ffe00000000007ffe0067e71c3efef0e67e7c0fbefee180c30d801f181c0c07c0e01f3e606630c001c0c60660e41001c7903fdb66dfe66703f1f23edfefd800000003f3338000000003f7efffc01fb63666ffff9f73b634ea067b6cc3ffcfe067fe7fc3ffff
  | 1, 11 => 0xfffe387ffe000ffff81f7ffe007fffffffffccdfffffffffff9d73f38ffb63666f3f3ff7fb634ebfffffffffcccfffffffffffdfbfffdb6007e667fff1f23807efd80071c0000f0e0007c0f8000e1b3ffefff7fffff3fffffff7fffe07800f18183060780f81181871
  | 1, 12 => 0xffffbe7fffe7ffffff3fffffffe79f1c38fff0e679fc0fb8ffe1800001e000666c0039f720004ebffffffe3ffcfffffffffe3ffff33f0000e0e00033f00000e0e0067e003fefeccde7e73ee7efe9d7fff8ffffffe7ffffff7fffffee067b6c00e0c080663e4700e182
  | 1, 13 => 0x33c30007e6040331803007ec101e61bf6fefcf81e7feff6fefdc0ff6dfb63666c0ffffffb634ebfff860fffcc09ffe3006fffd8200000071f1e1c000000071f1c37ffffff8f80007fffffff8f80000f001fb6300000f39f73b63001fffb6cfffc001ffe3e47fffc00
  | 1, 14 => 0xffffffe181818fffffffe181027fffffc0383027ffffffc03860bfff8e1c7c7873fffe07dc7c70dffffffdb18001fffffffdb1800fffffffdfdf9fffffffffdfdfbe7e71ff8f8f0e67e7feff8f8e18cfc71e0000000cfc1f82000001fffb6fffffffffffffffffffff
  | 1, 15 => 0x1ffffff00fc001fffffff00fc00030006618d81b030e71ce18d3a819edb003f0000198f91c03f003ffffffffff873fffffffffff0d9e7b6ce3fcccf9e63e47e3fdfb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 253 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 253 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 253 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 253 then wireAt i else 0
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
  | 5 => 5
  | 6 => 47
  | 7 => 404
  | 8 => 501
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfe916688b8bb09abac0038547f3f62fe42a32a63
  | 6, 0 => 0xf7deb805f60f43c4f5ec4455f19eeec4f0508ee1ecf4126de534c986ddc98b67dbd89dc3c96e14b2c18d8179bf21caf5bca1914ea4f373c7a098d4169f5e6ca99f2ea18f9eca8ef79973833a92a39b529274696e8811dacc880550547c5e07737b0129746d765ca85f93c5ed52161bb94d5f1d884b75a2314909ea5c4857b036482ca93540ba27bf3bd22eb63884a7e0371d2b2032b5acb22e33244529468d612712bec7249fff3d1d8181e618cbeca017bfc3b211b2f9290763de56
  | 7, 0 => 0x2e36586b2dd03e132cc663a72c6d3d172c5edd722c12416a2b4d2cc72a9d141729689b072920c3612891e9e22874310825de164a244f18fe23f4142323daaaca239816802311530a231151c22290d0282192358f21838208213bbbe820a9d5a32022f7f51ebb6f221c885ade1bd7173a1a8570f719dea58d19a3723618c6294d1776ef971720c0661699bfe7165e8634165ad6cc148a79f01451c20912a98643127d7552120d0f3e11b81b061155d4ae1004adcd0eb93ba60eb4685e0e150fb00d0c48db0ccb350e0c86825f0c51f0e90c46134b0b90d24c0b7620ce0b48effc0afc95d40901d23906840e810418bc7803a1c3d503804ce3019b0ddb006590fa
  | 7, 1 => 0x571c0e9656f7d37c56a36a7354930cbc5455dc545443542b531b31dc52cd7b6552775c4e5084ad6250833f634eee4c044ebea1d94e868bff4e522df04d2550e94d21f0954ce7ac624c7b214e4c3883bc4b302ba04a9105ab49dd75b74935cbf249312ce2491b7e3248471d164772ad2b4731c87246d6bdf945553f88448f6a41446036eb43edfb7e437aad9d432185c1428bfec1428905764262d82b40f555e24062af31404389863fefa2ee3fc732ad3ef440913e5784fc3dab0aa53d6446dd3b8824803acbca7e383f350d37e546ce377d4003373c43c5366f70bd347c9b2f328181fc321b92e73219052f3182aaaf30f6cd0c30be6335305d900f2fa440a7
  | 7, 2 => 0x83d55b4e8376031f8323c8358269d18281da1edc81d0a8fd7d91a5347d5f779a7c55f4947c43909b7c19601d7bb1d2817b92d5907b4e07a07af48ec67ae5581c7a3f320a79fe4d5179fd4f8378273e6277c838b37787a42876ccc66975d4d12c748a805b7442312e73f4cb4673bfa588731114af72be5d8771d572e1709884206d7e27336ce4cf136c9a43636ba53ddb69982383694e8615686d8b4c6810395f67e71fe967764c0964b7501c642b931f63ede77363e0daa3639367c063794d076261d50e61c56d4a61bb2db46145a553613ae8b160d9316a6062d4eb601628c45f8fb3395efaf1d35e1597525e1180a65ac18af05a25d20558d65031586e969a
  | 7, 3 => 0xa872fa8ea85aec82a830e477a658f42ca6469128a5b70c88a471392ca454e127a3cf5dbfa363877ba2d4b0bba2853630a20951b7a15f104fa140f655a11191f4a098d4169d68ba619d65f69e9d1992669c54ffba9c542b6c9bf03e879b20331f9aa256fc9a9a9c9d9a552cae9a3f7dfe98b6c50998aea37a97ad9c0c979b6150963ad88e961fefa295f34f3595cf48e893b6f3a1939dfe35931ddd9692b5d6cb91eef7d39113a2ba8ff1716e8fe67b148e112fb38df3f5888cb2c2948c5bedf68abfe65b89c1a697895246698916932e88fc8f4688db1f0e8750769e868e90528627a000860231e385ad787d856ed5b2848f91948415ca21840fbd9f84068842
  | 7, 4 => 0xce143b7dcddc2cc9cdd61c36cdd53e1bcd679067cd0551eeccd5d24dcbd11ae8cb214f4fc952a32ec951df9bc90f67b6c8ec387fc8b97133c7699c7ac6af9efbc647bb61c61e73d1c56630fac49de94bc45af3f8c31dbbbfc2b9eebec18604b2c1609695c1597586c10650aabfba1f23bf4dab3abf2e94b3bf274484bee998a2bee69c39be31eb63bd2f0dafbc1a0e58bb8f9513ba89de1aba3d9ccfb9ff00ceb9928ce5b9344ae2b89a4bd5b82b01b3b7a1f54db73af671b7103733b678c9cab65761bdb55bb435b4e29900b40f1e9bb398956eb3540f91b3269d65b2df2d80b1a7239cb096b845b0616476afa095e0ac484c9dabe58abca960d11da920f00c
  | 7, 5 => 0xeef8994eeed4f82aee5af4e4ee074154ee05c89bedbe51e7ed555438ed338530ecb0f16cebc656c8eac15222e9d2a346e8cc06c2e89fd68fe825346ae7dad2e7e7c71a9ae69c1567e668c321e54b70f1e4802607e441dd62e3d9d697e3abdd9de14cbadce13cfe9de049e7b2e0287a1de0277a65dfc005fcdedfcd84dede61eade8040dbde6b731ade12c691ddfeff31dcac3e47dc9f5b07dc66d464da208f12d9690896d9540efed8cb9a38d83a4ea8d81d807cd7d4ee3dd74b9fccd7444a92d72631afd6aa6eaed600bbaed4c4beb8d40d082cd3adea41d3a10dfcd2f4a8c9d2ce584ed2b6aafed16cd05cd130158dd0ecd712d017bc1ccf0cfdf0ce7c4248
  | 7, 6 => 0xff61ac34ff369139fefe296bfe3e28e3fdc0814afcb7da38fbf45abefbac7233fa61d661f9ff19d6f81a5c8df76647ebf7231d4af5aa601df2801299f264f621f167fef5f148da4df1026cf4ef3eaf65
  | 8, 0 => 0x18d249fc17cf334217beeb92179e9253168f19c1166637bb165c071915ecdf7b15dc6f64145fd9fd143b447a13e901b913d5d67113741cbf13172ba7127e08431240e4c81203cd3d12034bf411f56dd811c0a85811aa665d118dea88113370611121769f101f7d6e100673930fccaf800fc3b1df0ebc67fb0e249e6c0e0815b50dd52f760dadfa5a0d82bce40d22c3c10c773f860c5d09e50bfe0a830a944c7d0a6e173a0a1fa6d609ec4ea909d68ccf09b19a35098434f40833f081072f7f9a068a02260674480d060b2a7f0540d19f04dcbd240449746d03b7b653039fa6b50335e21d02364b0c0207384501dbcf0801203cb5011ae94c00e490f200274461
  | 8, 1 => 0x40bb7374402ec0493ff68f7c3eeef4383e70b6583c1a0eb13b7a38d33ac240543ab903833ab1dd713a93fdb638b59803378e462f37839df33674907336703f893665029135c8138a351f28e734f241283396ca93316461b02ecb0af82e8161812c54b4db2b7606152b3cd3fb2adb030f2a4594b82a4383fa299e18fb2946da2728c93b4a2770017726babd892617efd525050bbd248a766322a83ace224ab5592197367120e76f1520e0c95520d3f0cc209f67771f6c42e51f598dcd1f54e0291f1de2f31dedaf2f1cf51ab41cca14431c4f9d401bfa5e071b5837d81b23c1681aea0a4d1ac0a6871a53f0ab1a23b7671a0a904719cec221191da05119056fde
  | 8, 2 => 0x63edca6b63e0daa3632cf89862e4a82462c0d36d623d59bb61aab76f615fcb7161437d3a5fe8db155f9641625e76f40d5e46c38d5d220a4f5cd9d4965c435a695b5f44915b104e755ab1743c5a3189ca58afec95586cdc5d5843cc145709eed656cab362560e573b55eec6f454faa4b653af9a6d53a138d553064a7252f4ce4051e8ca485146eedb50a5f51e4fd860234fb656414f47666b4f23b3f54e37e7e94d654bd94d1f0d0a4c8095824beff0934b7de2204a3e12424a13c571498e808248f6e8af4881287348729a8747aa86504729fcca460f7327454ab35b451890474464ac9d431145a44273a13c426ce2424210a9cf41a5e61040fbaa5140c7e707
  | 8, 3 => 0x81825f1680bf2f29805cdfa18059a2527f4e6f717eb1fcf27e66cd0b7e439ce07e29734e7df89e587dbe67387c5139427ba151157b71e4607b6994847b0410d47a73dcc57a72d5957a4a86af79eac4a479bacece78684b4e77b1e1af7761408c7610422375ae762f757c98e97546e97a7506df3b74b9889f74b531aa7487d28873f2d574736600f472f0848b716e180b7124643070a561d76ffad12e6fe334a96fdeeb236efb5b9c6ecbe70b6db13d6a6c7230226c2af9786be59fe46bdfc9916ba28d8669a020e96990f250698745fb6905f1de687be4eb686b79bd67fd978d67c3833566d67f936633c4bb65c4115665a3f96a658d4dec650d018564fe0ced
  | 8, 4 => 0xaa5b6ceaa9167427a7d6ccb2a787170ba7451c10a7325707a6c36e48a68a021da5b90342a54897d8a4219285a3bc95ada2dc573ea22ad984a1893cd7a1227608a0cdf1f5a02f27be9ff6a0259f7083209e6b37349e2ebeaa9e2240289c702a6a9b0997579af4a6149a6fb1559a1ae87b99a889eb99563c29988a940b971b78fa96ebd01495cf9faa95beaa36941f9bb893cd976f92e93b1e92e0a5cc92271bc39176e311916cbbed8fd5b8278ed83cbc8ebfc4d98da96a018d7050208cf9d90f8cf5db518cbc55858ca08ee28bfe1f158bd5dd3d89b41fc0878f7c00873abcfc86ac8cc8869920c38679d8ee84554d6183f51b858379858d826e746481a96b4a
  | 8, 5 => 0xc8056c20c749d4ecc665ab70c5abd254c4fea445c4c8dfafc4c3a943c401c7bcc3c94e1ec397ce49c28895cfc2501cf3c24a4dcbc23db30dc1c961a3c1a17268c1162fb5c0b1d38bc01f313fbffa6377be46a967bceb6dddbc493651bc46379fbbe65413bb73ec4ebb533fbabaf6b536ba6412eaba5dd02cb94a71c2b94a176eb8d96746b8a6039ab87c35b6b873dd03b7f3667ab7304f88b6e81122b6c6f64cb6ad522db5f3d32ab5416367b3a73663b36f1e86b3294770b2eae545b29d1a79b2840b19b270e6dfb1c7f7b8b0ba412eafe6373aaec60e88ae13f666adb40031ad2b887fac905a35ac03c689aba72f48ab8343f3ab623f55aaaa1b96aa8f5eba
  | 8, 6 => 0xe4ee52bee48b24f7e3fb291be3e7eb29e39c45fae2b31bb3e2699555e1b418c1e145aa89e052c65fdffc3c88dff6d8e6df995cf2df632782df333469df2178c2ded08536dda70b2cdd4e61d9dd2676c2dcdb46dbdcae7700db9cc1d4db9571fcdb30b50fdb1f1e4fda67937eda3bba91d9ce1a0cd980a4dad9690896d964576dd8bf007fd8a178c2d87c10cfd85ec19bd76b586dd7575791d7202886d64c01abd5615f69d4950c5cd3360f72d303e22ad2ef6187d220727dd170931fd12c9509d0a58c92d0a04b2ccf7e006acf2bfc21cee4c0d7cdfdc547cd75390ecd087d4bcbd11ae8cb56f0a8cb2b9d74caea6e3dcad798a1c95ae30ec93813c2c9317ce4
  | 8, 7 => 0xff4ee851ff1600c5fea82cddfdae81a5fcfd74c7fbd7cab9fb8c9ad2fb7f6cb6faea3f8cfa3b72c5f96765a9f9305a69f886cad6f8213c27f7e6f7f4f7705476f6ba45b7f6b1a46cf6201f8df6177178f605fcfef584cf2cf50052a3f4ea3e47f4a87c20f19e7e90f1551f9cf0cb414af09436ceefced22eef463ff4ef3c85c6ee9ef714ee43f5cfee40ed3bed529dd5ed4cb68cec49cb77eb9a0147eb6e52dfe98519f3e955a311e8d4bc73e7b46f4be7919837e6c9add1e6b6c017e5b9d19ce5b3348ae548998ee5439b84e54102c5e4f1973b
  | 9, 0 => 0xdec9a6b6d54d50f2d292fa8ecd3d5fe9b777c4cfaa83b7fa904481bd7c19601d6aa615616992b6f763e0daa34328eb013f2081f13d421e4436c21e23343d60ba31caa44b2efa42272eaf12402a92cbe419d9378515d5932113753dcd12859ef011f2fca40ebf39420a79ceff0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x800c5610d5400800c5610d5400820c5610d5400480d5600c5400810d5600c5400
  | 6, 0 => 0xd5600c53000000e460d530000118464d53000011c3540a30000188354c5300001c4525483010011c354c5300001c8405003000011c604d530000189460d53000000005905201000402604130000084560853010011c354c0300000c5610d530000000029052010011c36548301001446214530100118018d53000001e460d53000004046041300001046010530100180411053010011c35402300000d5600c530000000541052010004046041301001c4604d5300001c8604d530000100611013010000060105201000c5610d5300
  | 6, 1 => 0x4150420100040460413010000056105201001c4405003000000001905201001446214530100180354c5300000000090420100188310c530000118354c5300000c5610d530000000621052010015c2148430100000405082000000000000001
  | 7, 0 => 0x68d520000000000000040000004802201000006114920100000000000020000000000002000000000000400000000000040000064141201000000280e20000000214842010000000000001000003654820100000654c82000000000000003000000280e200000005041620100000460c520000000620d5200000000280e200000000000000200000405082000000046440200000000000000200000000000010000001802201000000015010100000614d5200000006110920100000654c420000000000000020000000000003
  | 7, 1 => 0x200000364842010000002812200000004040220000000000000000000065480200000000184120000000405002000000000000003000000181220100000600c5200000000000000300000414122010000000000002000000000000300000028122010000000000002000000000000400000000000020000056105201000003140e20000000460d52000000056440201000006110120000000029052010000000000002000000000000100000028c52000000000105101000004608520000000000000030000000841200
  | 7, 2 => 0x180220000000610d5200000003540a20000000000000020000002816201000000000000400000000000020000000000001000005054020100000048c52000000041105201000006214120100000019012000000060105201000000000000400000000000030000041105201000000000000300000000000010000062145201000005154420100000310c5200000006114120100000631012000000003812200000000000000300000354c520000000604d52000000000000003000000381220000000000000010000056085201
  | 7, 3 => 0x200000354c5200000000000000200000100412010000000000002000000000000300000028412010000065406200000000000000300000604d52000000000000004000006540620000000214022010000016402201000003540220000000000000010000000000002000000000000400000000000030000000000001000002008120100000000000030000000000002000003540e20000000541512010000036548201000000481620100000000000010000000000001000000000000300000000000040000005905201
  | 7, 4 => 0x354c02000000000000003000000000000200000000000030000000000003000000000000200000048022010000000000002000003541220000000048022010000000000004000000000000300000000000040000000000000000000000000300000000000030000040500200000000000000100000028022010000001885201000000000000100000018d52000000000000004000000000000100000000000020000056440201000000000000200000514022010000056041201000000180220100000048412010000061101200
  | 7, 5 => 0x300000000000010000010041201000000000000300000028122010000026041201000000000000200000504022010000000000002000002148420100000000000010000062141201000000000000000000310c52000000001812201000000000000300000001041010000000104101000000181220100000000000030000046041201000000584120100000460d520000000001081000000000000001000000180a201000005608520100000000000020000036484201000006110120100000654802000000001945201
  | 7, 6 => 0x62105201000004604120000000160122010000000000004000000000000100000000000020000062145201000005154420100000620c5200000004110520100000100412000000001941201000000000000000000000000030000000000002000000000000200000000000040000003841200000005604120100000654c020000000405002010000000000000000000000000000000200812000000005802201000005254820100000000000010000064141201000004310d200000000000000400000000841000000002841200
  | 7, 7 => 0x4841200000000000000300000354c5200000004604120100000048162010000010041201000000000000200000000000030000000100101000000000000400000038022000000065406200000000000000300000068d5200000004210920100000018022000000000000001000004040e2000000000000004000000280220000000000000030000020081201000000000610100000624d5200000006210520100000000000040000054151201000003654820100000601052010000001816201000004040a20000000460d5200
  | 7, 8 => 0x3000000000000400000260412000000040412200000000000000100000000000040000046041200000002140a201000003540a2000000000000004000000480220100000460d520000000214842000000000000003000006210120000000000000020000061141201000000180e200000004140220100000100412000000001802200000005054020100000360412000000002802201000000000000200000314022000000026041201000000180a2000000000000000000005604120100000611412010000000000002
  | 7, 9 => 0x41504200000000000000300000610d52000000000000000000002148420100000561052010000062141201000000000610100000018122010000000000003000005140a2010000000012101000004604120100000460c52000000001905201000000000000300000000000040000000000004000000180a201000000000000300000304c020000000018c5200000000000000100000048022000000042508200000006414120100000000061010000021412201000003540e2000000000000002000003544120000000464d5200
  | 7, 10 => 0x56085201000002141620100000000000040000035412200000003648420100000320c920000000000000020000040500201000000001210100000000000030000061101200000003540220000000541412010000000000003000000580220100000360412000000052548201000000000000200000620c5200000000000000300000018122000000002812201000006550c200000002604120100000355012000000002812201000005610520100000000000010000000000002000005644020100000514122010000062105200
  | 7, 11 => 0x10000062101200000005041220100000354c520000000000000040000051416201000000000000300000601052010000000000001000006210520100000018d520000000018162010000060105201000005040a20100000000000030000000841201000000000000100000000000000000000000002000006114120100000600c520000000621452010000051544201000000000000200000260412000000000000003000000000000300000000000040000000000000000000000000400000000000030000000000004
  | 7, 12 => 0x4000006540620000000000000010000000000001000000000000400000631012000000000012101000000000000100000018412010000000000003000000581220100000354c020000000048162010000000000004000000000000200000421092010000002816201000000000000200000460d52000000050540201
  | 8, 0 => 0x1000000014410100000000000030000000012101000000010010100000000851000000000016101000000000000200000000021010000000012100000000014910100000000000030000000000004000000008410000000000061000000000006100000000004010000000000000020000000000002000000010410000000000411010000000000003000000000000300000000121000000000000001000000000000200000000000040000000000002000000001610100000000121000000000000000000000000a100
  | 8, 1 => 0xe10000000000d510000000000121010000000000001000000010c10000000000000030000000000003000000000a101000000000000400000000000030000000000004000000008410100000000000020000000104101000000000a100000000000210000000000d5100000000000a10100000000c51000000000006101000000014410100000000411000000000000001000000000000000000000d51000000000016101000000001210000000000000030000000002101000000000000200000000d51000000000000003
  | 8, 2 => 0x2000000004110100000000d510000000000841010000000006100000000000a1010000000000003000000000610100000001081000000000000004000000000000100000000d51000000000006100000000000000400000000c11000000000000002000000000000400000000000030000000006101000000000210100000000401010000000002101000000000a10000000000000030000000000000000000010410000000000d510000000001411010000000000003000000000000200000000121010000000105100
  | 8, 3 => 0x1091000000000000001000000000000000000000000030000000012101000000000000000000000000030000000041100000000000000100000001081010000000000003000000000a10100000000000000000000012100000000000000100000000161010000000006101000000004110000000001011010000000000004000000008510100000000c510000000001451010000000006101000000015010100000000c11000000000000001000000010110100000000121010000000041101000000000e1000000000000003
  | 8, 4 => 0x200000000000020000000002101000000014910100000000021000000000084100000000000210000000000d5100000000000000000000001041000000000000003000000000210100000000121000000000084100000000000000400000001011000000000016101000000000e10000000000000040000000002101000000010510100000000811010000000109100000000000000200000000000010000000150101000000000210000000000000020000000105100000000000000400000000000030000000002101
  | 8, 5 => 0x4010000000000000000000000006101000000014410100000000000040000000006100000000000610000000000000000000000016101000000000a10000000001481010000000006101000000001210100000000161010000000000004000000000000300000000c910000000001491010000000000000000000000610100000000121010000000002100000000000000200000000021010000000000002000000014110100000000000020000000006100000000000000200000000000020000000002100000000000a101
  | 8, 6 => 0x21000000000000000000000010410100000000021000000000000002000000000210100000000021000000000000003000000000000300000000021000000000000004000000000000100000000000020000000002101000000000000200000000021000000000000002000000000e1000000000006101000000000a10100000000000040000000000001000000000000300000000000030000000002100000000010010100000000161010000000109101000000000e100000000000610000000000841010000000000003
  | 8, 7 => 0x6100000000001210100000000000040000000002100000000001210000000000061010000000006100000000008510100000001081010000000002101000000000a10000000000021010000000000002000000000e1000000000012101000000000a1010000000000000000000000210000000000061000000000101100000000000000300000000000020000000000001000000001610100000000c8100000000000a101000000000000300000000000010000000000000000000000000200000000000040000000081101
  | 8, 8 => 0xd510000000000000040000000000000000000015110100000001401010000000000003000000000610000000000000010000000000004000000010110000000000000040000000006101000000010c1000000000000002000000000000400000000061000000000012101000000008010000000000000040000000000002000000010810100000000000030000000141101000000000a10100000000000020000000105101000000000610000000000121000000000006100000000000e10000000001451010000000000000
  | 8, 9 => 0x8010100000000000020000000002100000000000a1010000000000004000000014110100000000021010000000000002000000014010100000000000000000000000003000000000000200000000c91000000000012100000000010510100000000c910000000000c4100000000000000000000000801000000000016101000000000000300000000000040000000085101000000001210100000000d5100000000010810000000000000000000000016101000000000000300000000000010000000000003000000010d100
  | 8, 10 => 0x12101000000000610000000000000030000000109101000000000a101000000010910100000000000040000000108100000000000000300000000000020000000000004000000000e100000000010c100000000000a10100000000841000000000100100000000001210000000001501010000000148101000000008110000000000000020000000000003000000000a1000000000002100000000000a100000000000210000000000161010000000000000000000004010100000000000010000000000001
  | 8, 11 => 0x121010000000012101000000000000400000000811010000000006101000000000a1010000000151101000000000e100000000000a100000000001210000000000000030000000104101000000000a1010000000006101000000000210100000000121010000000000001000000000e100000000000e1000000000000003000000000a100000000001210100000000000010000000012101000000000a10100000000000000000000100101000000000a100000000000a100000000000610000000000061010000000002101
  | 8, 12 => 0xe100000000000000000000000000020000000000001000000000a1010000000016101000000000a1000000000041101000000000000300000000000010000000000003000000000a100000000000210000000000121000000000000002000000000000300000000000020000000000003000000010d1000000000100100000000000000400000000161010000000002101000000000610000000000061010000000000002000000004010100000000000030000000000000000000014810100000000000010000000101100
  | 8, 13 => 0xe100000000000a1000000000101101000000000000100000000000000000000012100000000000e1000000000000000000000008010100000000161010000000006101000000000e10000000000000010000000012100000000000a10000000000000020000000012100000000014510100000000000010000000012101000000000e100000000000a10000000000161010000000000000000000015010100000000c01000000000000004000000000a10000000000000010000000085100000000001210100000000d5100
  | 8, 14 => 0xd51000000000006100000000000e10000000000021000000000105101000000000e1000000000000001000000000000200000000000030000000085101000000000000000000000c8100000000000000100000000c810000000000c510000000000121010000000000004000000000a100000000000e1000000000080100000000008110000000000d51000000000002101000000000a101000000000000400000000161010000000080100000000000a1000000000000001000000015110100000000061010000000140101
  | 8, 15 => 0x1000000000a101000000001210000000000c410000000001451010000000016101000000001210000000000801010000000000002000000000610100000000d510000000000000000000000100101000000000000400000000121000000000012100000000000000000000000c0100000000000000200000000d51000000000105101
  | 9, 0 => 0x1000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000100000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000100000000000010000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 1 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 4 => checkCutEntry dom_95 roots_95 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 61 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 61 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
private theorem z7_352 : ∀ i, 352 ≤ i → i < 360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 352 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 360 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352)))))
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
private theorem z8_320 : ∀ i, 320 ≤ i → i < 321 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 320 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 321 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 31 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 31 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (22758876551682497849181247717538496383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_97369__k11_aux

theorem PEqualNP.Outside.V_meta_97369__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22758876551682497849181247717538496383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22758876551682497849181247717538496383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97369__k11_aux.upper, PEqualNP.Outside.V_meta_97369__k11_aux.lower⟩
