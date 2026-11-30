import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_114211__k12_aux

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

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xffffc0c0c0c00000ffffc0c0c0c00000ffffc0c0c0c00000ffffc0c0c0c00000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_106 : Nat := 0x505000005050000050500000505
def goal_106 : Nat := 0xffccffccff00ff00ff00ff0000000000ffccffccff00ff00ff00ff0000000000
def roots_106 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffff00ff00ff00ffffff00ff000000ffffff00ff00ff00ffffff00ff000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_99 : Nat := 0xf0000000f0000000f0000000f
def goal_99 : Nat := 0xeeeeeeeeaaaaaaaa8888888800000000eeeeeeeeaaaaaaaa8888888800000000
def roots_99 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_102 : Nat := 0x55000000550000005500000055
def goal_102 : Nat := 0xfcfcfcfcf0f0f0f0c0c0c0c000000000fcfcfcfcf0f0f0f0c0c0c0c000000000
def roots_102 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xffffc8c8c0c00000ffffc8c8c0c00000ffffc8c8c0c00000ffffc8c8c0c00000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffffff88ff000000ffffff88ff000000ffffff88ff000000ffffff88ff000000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffffffc0ffc00000ffffffc0ffc00000ffffffc0ffc00000ffffffc0ffc00000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xfefefefefafafafac8c8c8c800000000fefefefefafafafac8c8c8c800000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffeeffeeffaaffaaff88ff8800000000ffeeffeeffaaffaaff88ff8800000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffeeeeaaaaaaaaffff888800000000ffffeeeeaaaaaaaaffff888800000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffcfcf0f0f0f0ffffc0c0c0c00000fffffcfcf0f0f0f0ffffc0c0c0c00000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffaaffaaffaaffffff00ff000000ffffffaaffaaffaaffffff00ff000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffccff00ff00ffffff00ff000000ffffffccff00ff00ffffff00ff000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfffcfffcfff0fff0ffc0ffc000000000fffcfffcfff0fff0ffc0ffc000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffff0fff0fff0ffffff00ff000000fffffff0fff0fff0ffffff00ff000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffffc8ffc00000ffffffc8ffc00000ffffffc8ffc00000ffffffc8ffc00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfffafffafffafffaffc00000ffc00000fffafffafffafffaffc00000ffc00000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfffefffefffafffaffc8ffc800000000fffefffefffafffaffc8ffc800000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffefefafafafaffffc8c8c0c00000fffffefefafafafaffffc8c8c0c00000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffeeffaaffaaffffff88ff000000ffffffeeffaaffaaffffff88ff000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffafffafffaffffff00ff000000fffffffafffafffaffffff00ff000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffcfff0fff0ffffffc0ffc00000fffffffcfff0fff0ffffffc0ffc00000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffefffafffaffffffc8ffc00000fffffffefffafffaffffffc8ffc00000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_56
def pairsG : List (Nat × Nat) := [(8, 24), (8, 40), (16, 24), (16, 48), (32, 40), (32, 48)]
def r1sG : List Nat := [8, 8, 16, 16, 32, 32]
def r2sG : List Nat := [24, 40, 24, 48, 40, 48]
def mpG : Nat := 0x3f
def pool6G : List Nat := [17627085809688]
def xsM : List Nat := roots_56.map (· &&& dom_56)
def goalM : Nat := goal_56 &&& dom_56
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6b68f5ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4040404000000020200000202000100010001000100
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 57 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30303
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ab57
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_56 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_56 == dom_56) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_56 goalM u ys) : RunD dom_56 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_56 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_56 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_56 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_56 roots_56 goal_56 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_56 goal_56 := by
    have h0 : isConstB dom_56 goal_56 = false := by decide +kernel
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

end S_56

theorem low_56 : Lower dom_56 roots_56 goal_56 4 := S_56.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(6, 22), (6, 38), (16, 48), (18, 22), (18, 50), (20, 22), (20, 52), (32, 48), (34, 38), (34, 50), (36, 38), (36, 52)]
def r1sG : List Nat := [6, 6, 16, 18, 18, 20, 20, 32, 34, 34, 36, 36]
def r2sG : List Nat := [22, 38, 48, 22, 50, 22, 52, 48, 38, 50, 38, 52]
def mpG : Nat := 0xfff
def pool6G : List Nat := [37460807915056]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfd56c442
  | 4, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x500050005000508800880088008954015400000002a8000002a800040004000400040
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331bf8007c003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bfd6afd52b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 5 := S_54.noCircuit

namespace S_106
def pairsG : List (Nat × Nat) := [(8, 40), (8, 72), (10, 42), (10, 74), (32, 40), (34, 42), (34, 98), (64, 72), (66, 74), (66, 98), (96, 98), (96, 104)]
def r1sG : List Nat := [8, 8, 10, 10, 32, 34, 34, 64, 66, 66, 96, 96]
def r2sG : List Nat := [40, 72, 42, 74, 40, 42, 98, 72, 74, 98, 98, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [37427458754600, 72611293964360]
def xsM : List Nat := roots_106.map (· &&& dom_106)
def goalM : Nat := goal_106 &&& dom_106
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x52bf0afa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000000000000a0a0000000140000001400000014000000140202000002020000020200000202505000005050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 107 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7000f36cf80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe759bf76cfca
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_106 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_106 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_106 == dom_106) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_106 goalM u ys) : RunD dom_106 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_106 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_106 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_106 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_106 roots_106 goal_106 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_106 goal_106 := by
    have h0 : isConstB dom_106 goal_106 = false := by decide +kernel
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

end S_106

theorem low_106 : Lower dom_106 roots_106 goal_106 5 := S_106.noCircuit

theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010000000000000000, 8, 72)] (by decide +kernel) (by decide +kernel) low_56

def isoMv_99 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_99 : Lower dom_99 roots_99 goal_99 5 :=
  lower_iso isoMv_99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54

def isoMv_102 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_102 : Lower dom_102 roots_102 goal_102 5 :=
  lower_iso isoMv_102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54

namespace S_55
def pairsG : List (Nat × Nat) := [(3, 35), (6, 22), (6, 38), (7, 23), (7, 39), (16, 48), (17, 49), (18, 22), (18, 50), (19, 23), (19, 51), (20, 22), (20, 52), (21, 23), (21, 53), (32, 48), (33, 35), (33, 49), (34, 35), (34, 38), (34, 50), (36, 38), (36, 52), (37, 39), (37, 53)]
def r1sG : List Nat := [3, 6, 6, 7, 7, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 32, 33, 33, 34, 34, 34, 36, 36, 37, 37]
def r2sG : List Nat := [35, 22, 38, 23, 39, 48, 49, 22, 50, 23, 51, 22, 52, 23, 53, 48, 35, 49, 35, 38, 50, 38, 52, 39, 53]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [40772244280880, 20921358626838, 40763888381987, 37413781181990, 23120432017430, 37460823712560]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf85d582b
  | 5, 0 => 0xb36517d097e340d827b801ee236d2b7b2352f7d611927a6101e8f02a
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa33003300330033ff00aa00ff00aacc00cc00cc00ccff00ff00000000ff000000ff0000f000f000f000f0c800c800c800c8
  | 0, 1 => 0xc000c000c000c0fa00fa00fa00fa00000000ff00ff0f000f000f000f0000ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x324c7532b1452147a5324795314785321765352145
  | 6, 0, 0 => 0x321475
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xc1b32cf8fe18306fff21c079fffc000001ff83c0f03c00061f
  | 0, 1 => 0x1ef1bf2f801fffc3f0fc3ff801f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc3b32cd0b4183affff6bd2f9fffeabad4bffabd0f53cad2e9f
  | 0, 1 => 0xa82a9ef7bf6f800aa282f0ac2ad0015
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
  | 4, 0 => 0x65b02edf
  | 5, 0 => 0xfc6186b5a5e2e6eb6fce627c40820797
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
  | 0 => checkCutEntry dom_54 roots_54 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 34, 35), (0xc0c0c0c0c0c0c0c, 33, 35)] (by decide +kernel) (by decide +kernel) low_56

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 20, 22), (0x5050505050505050, 18, 22)] (by decide +kernel) (by decide +kernel) low_56

theorem low_103 : Lower dom_103 roots_103 goal_103 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa000000aa000000aa, 34, 35)] (by decide +kernel) (by decide +kernel) low_102

namespace S_107
def pairsG : List (Nat × Nat) := [(1, 65), (3, 35), (3, 67), (8, 40), (8, 72), (9, 41), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (32, 40), (33, 35), (33, 41), (33, 97), (34, 35), (34, 42), (34, 98), (64, 65), (64, 72), (66, 67), (66, 74), (66, 98), (96, 97), (96, 98), (96, 104)]
def r1sG : List Nat := [1, 3, 3, 8, 8, 9, 9, 10, 10, 11, 11, 32, 33, 33, 33, 34, 34, 34, 64, 64, 66, 66, 66, 96, 96, 96]
def r2sG : List Nat := [65, 35, 67, 40, 72, 41, 73, 42, 74, 43, 75, 40, 35, 41, 97, 35, 42, 98, 65, 72, 67, 74, 98, 97, 98, 104]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [72710078210881, 36323652160040, 72615569991752, 105601474644008, 72713985140834]
def xsM : List Nat := roots_107.map (· &&& dom_107)
def goalM : Nat := goal_107 &&& dom_107
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe7f7a6c3a3e64ccd77cd6a4b717669b4
  | 6, 0 => 0xd9cde658
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0000000000000c0c00000000f0f0000000000000f0f00000000303000003030000030300000303f0000000f0000000f0000000f00c0c00000c0c00000c0c00000c0ca0a00000a0a00000a0a00000a0a00000000f0f0000000000000f0ff0f00000f0f0000000000000000
  | 0, 1 => 0xf0f00000f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x864325647205642505432105
  | 6, 0, 0 => 0x643205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 108 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe000383f800e31e1e40007f81ce1e180076671f01ffffc0000
  | 0, 1 => 0x3ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x50e4a0bc3faaaa31a1e6292ff85ce5e1894f6670f01557fe4555
  | 0, 1 => 0x1baaa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe55dcbbddac6d604d9cde658717908796771ae1b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_99 roots_99 5 s ws hint
  | 1 => checkCutEntry dom_106 roots_106 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_107 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_99 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_107 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_107 goalM u ys) : RunD dom_107 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_107 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_107 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_107 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_107 roots_107 goal_107 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_107 goal_107 := by
    have h0 : isConstB dom_107 goal_107 = false := by decide +kernel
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

end S_107

theorem low_107 : Lower dom_107 roots_107 goal_107 7 := S_107.noCircuit

theorem low_115 : Lower dom_115 roots_115 goal_115 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f0000000f0000000f0000, 32, 48)] (by decide +kernel) (by decide +kernel) low_99

namespace S_118
def pairsG : List (Nat × Nat) := [(4, 68), (6, 22), (6, 38), (6, 70), (16, 48), (18, 22), (18, 50), (20, 22), (20, 52), (20, 84), (32, 48), (34, 38), (34, 50), (34, 98), (36, 38), (36, 52), (36, 100), (64, 68), (66, 70), (66, 98), (80, 84), (80, 112), (82, 86), (82, 114), (96, 98), (96, 100), (96, 112)]
def r1sG : List Nat := [4, 6, 6, 6, 16, 18, 18, 20, 20, 20, 32, 34, 34, 34, 36, 36, 36, 64, 66, 66, 80, 80, 82, 82, 96, 96, 96]
def r2sG : List Nat := [68, 22, 38, 70, 48, 22, 50, 22, 52, 84, 48, 38, 50, 98, 38, 52, 100, 68, 70, 98, 84, 112, 86, 114, 98, 100, 112]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [6950872166422, 39608525402150, 6949833942596, 22344036926486, 37735685822000, 37410542333990, 22016608841750]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 4 => 1
  | 5 => 14
  | 6 => 14
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3f28738e
  | 5, 0 => 0xd7cad21bd0fe00f9cc5b1e6cb9fcff249e6d7b158bc3d1d67047fc9b5004e8774d79e0f6482854244394d4b13d4815622705ecd71d05013e
  | 6, 0 => 0xfc2511d6d7cad21bb94b60e2a2c26e8c8bc3d1d65adc7b0f54206ff24cf34deb33767b112ad4cd58242f4cf21e4e38d41e4b3b3c083fb1d3
  | 7, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a0008000800080008044004400440044004400440044004428002800280028002800280028002d50055005500550000000000000000aa00aa0000000000aa00aa0000000154000001540000015400000154000200020002000200020002000200020540054005400540000000000000000
  | 0, 1 => 0xaa00aa00aa00ab540154014001400154015401400142800280000000000280028000000005500550044004400550055004400448800880000000000880088000000014001400140014001400140014001400002a8000002a8000002a8000002ac40044004400440044004400440044
  | 0, 2 => 0x1540154015401540154000001540002a802a802a802a802a802a80000000550055005500550050005000500050aa00aa00aa00aa008800880088008910011001100110010001000100010220022002000200022002200200020000000005500550000000000550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0xc4a31140241604500c4a91146252c24600c4a89140252204503c6a42540f18905500d0549140e1350450304a59140351924500c48391403118a45
  | 6, 0, 0 => 0x70c4a411803128c451d84a41180312904500948811462520c46a8c4a4118625216461894d41198312904618a8a411862520a4618953411803521245
  | 7, 0, 0 => 0x3129045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1dccf1e47ff1e387fe0000e03f8003c00fc00000070cc0000
  | 0, 1 => 0x3ffffc07fe3c00e0007cdfc6e00070000070e3f87fe078cc386e
  | 0, 2 => 0x1ff80fc3fffe007ffc38fffc70dc3300038001c070fe03ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4ae955f8ce1c46d41a287ff2209f53faa93c25fc82224573df2209
  | 0, 1 => 0x1bbedffffffd00e4827edfdfe310f08895f2ebd87b4069cc78ee
  | 0, 2 => 0x1ffedfefffffaefffebafffef5de731a2b8e63c7705602ab
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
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
  | 4 => 2
  | 5 => 8
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9fc3bbc409eb84af
  | 5, 0 => 0xa2c26e8c9e23f79f5c89bbc9360024cc0c38fc2108705d7a083fb1d30130d314
  | 6, 0 => 0xf6763839609f409443b2042d3fe01f482100c4d4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18010040101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4
  | 5, 0 => 0xffee
  | 6, 0 => 0x3fb
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_102 roots_102 5 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 8 := by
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

theorem low_118 : Lower dom_118 roots_118 goal_118 8 := S_118.noCircuit

namespace S_121
def pairsG : List (Nat × Nat) := [(1, 65), (8, 24), (8, 40), (8, 72), (9, 25), (9, 41), (9, 73), (16, 24), (16, 48), (17, 25), (17, 49), (17, 81), (32, 40), (32, 48), (33, 41), (33, 49), (33, 97), (64, 65), (64, 72), (80, 81), (80, 88), (80, 112), (96, 97), (96, 104), (96, 112)]
def r1sG : List Nat := [1, 8, 8, 8, 9, 9, 9, 16, 16, 17, 17, 17, 32, 32, 33, 33, 33, 64, 64, 80, 80, 80, 96, 96, 96]
def r2sG : List Nat := [65, 24, 40, 72, 25, 41, 73, 24, 48, 25, 49, 81, 40, 48, 41, 49, 97, 65, 72, 81, 88, 112, 97, 104, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [18730909181976, 87999874406472, 36323885330472, 9140247275800, 88001198696472, 105592328890440]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x805f60747aa9aa2145c27d02
  | 6, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc080c080c080c080c080c080c080c0b03030300000000030303030000000000c000c000c000c000c000c000c000f030000030300000303000003030000c000c000c000c000c000c000c000c0202020202020202020202020202020200000000c0c0c0c000000000c0c0c0f030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1a76174542c6885
  | 6, 0, 0 => 0x68d05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe73ff07c003ffff02380f8000003f00739c47c1ffffe0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6fef7ff87d492d75a0338af924a297f12f39c43c15b7ff0849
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
  | 4, 0 => 0x7e36faba
  | 5, 0 => 0xd5ba44c877281e436966c9c10d96fa97
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xb
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 7 := by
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

theorem low_121 : Lower dom_121 roots_121 goal_121 7 := S_121.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(8, 24), (8, 40), (8, 72), (10, 26), (10, 42), (10, 74), (16, 24), (16, 48), (18, 26), (18, 50), (32, 40), (32, 48), (34, 42), (34, 50), (34, 98), (64, 72), (66, 74), (66, 98), (80, 88), (80, 112), (82, 90), (82, 114), (96, 98), (96, 104), (96, 112)]
def r1sG : List Nat := [8, 8, 8, 10, 10, 10, 16, 16, 18, 18, 32, 32, 34, 34, 34, 64, 66, 66, 80, 80, 82, 82, 96, 96, 96]
def r2sG : List Nat := [24, 40, 72, 26, 42, 74, 24, 48, 26, 50, 40, 48, 42, 50, 98, 72, 74, 98, 88, 112, 90, 114, 98, 104, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [19834732554264, 37735755163746, 11348918939672, 105596642797640, 9140264118808, 37427723900968]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x95745bd464925a5d24ac2c94
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000a0a0a0b41014101410141014101410141014128002800280028002800280028002805050505000000000505050500000000a0a00000a0a00000a0a00000a0a00010101010101010101010101010101010028002800280028002800280028002d050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xeae163d42c6885
  | 6, 0, 0 => 0x47505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fc1ff8cdccfc00007fc07c001e01e00cdcce3ffff81ff8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xac0b6bdfddfd2b2affea7e929e15e49cdcce2d4d501ffc024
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
  | 5 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x683be5b2
  | 5, 0 => 0xfdd9de2fe7880a5ac2a576ec94313c4089219d187b72b67053eefe4331759021
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x64a5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_106 roots_106 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 7 := by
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

theorem low_122 : Lower dom_122 roots_122 goal_122 7 := S_122.noCircuit

def isoMv_110 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_110 : Lower dom_110 roots_110 goal_110 7 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107

def isoMv_124 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_124 : Lower dom_124 roots_124 goal_124 7 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121

theorem low_63 : Lower dom_63 roots_63 goal_63 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 16, 24)] (by decide +kernel) (by decide +kernel) low_55

namespace S_95
def pairsG : List (Nat × Nat) := [(1, 65), (3, 67), (4, 68), (5, 69), (6, 22), (6, 70), (7, 23), (7, 71), (8, 24), (8, 72), (9, 25), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (16, 24), (17, 25), (17, 81), (18, 22), (18, 26), (19, 23), (19, 27), (19, 83), (20, 22), (20, 28), (20, 84), (21, 23), (21, 29), (21, 85), (64, 65), (64, 68), (64, 72), (66, 67), (66, 70), (66, 74), (80, 81), (80, 84), (80, 88), (82, 83), (82, 86), (82, 90)]
def r1sG : List Nat := [1, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 64, 64, 64, 66, 66, 66, 80, 80, 80, 82, 82, 82]
def r2sG : List Nat := [65, 67, 68, 69, 22, 70, 23, 71, 24, 72, 25, 73, 26, 74, 27, 75, 28, 76, 29, 77, 30, 78, 31, 79, 24, 25, 81, 22, 26, 23, 27, 83, 22, 28, 84, 23, 29, 85, 65, 68, 72, 67, 70, 74, 81, 84, 88, 83, 86, 90]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [90224698212676, 90224734771272, 90250468016452]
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
  | 0, 0 => 0xfc0fffc000000000000ffff00000fc03fc03f38e00f8f0f0f2000e39b33332fffc000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0fffd555542491253ffff00492fca3fc03f38e09f8f0f0f2249e39b33332fffe484aaaaaf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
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

theorem low_111 : Lower dom_111 roots_111 goal_111 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000aaaa0000aaaa, 34, 35)] (by decide +kernel) (by decide +kernel) low_110

namespace S_119
def pairsG : List (Nat × Nat) := [(1, 65), (3, 35), (3, 67), (4, 68), (5, 69), (6, 22), (6, 38), (6, 70), (7, 23), (7, 39), (7, 71), (16, 48), (17, 49), (17, 81), (18, 22), (18, 50), (19, 23), (19, 51), (19, 83), (20, 22), (20, 52), (20, 84), (21, 23), (21, 53), (21, 85), (32, 48), (33, 35), (33, 49), (33, 97), (34, 35), (34, 38), (34, 50), (34, 98), (36, 38), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (64, 65), (64, 68), (66, 67), (66, 70), (66, 98), (80, 81), (80, 84), (80, 112), (82, 83), (82, 86), (82, 114), (96, 97), (96, 98), (96, 100), (96, 112)]
def r1sG : List Nat := [1, 3, 3, 4, 5, 6, 6, 6, 7, 7, 7, 16, 17, 17, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 32, 33, 33, 33, 34, 34, 34, 34, 36, 36, 36, 37, 37, 37, 64, 64, 66, 66, 66, 80, 80, 80, 82, 82, 82, 96, 96, 96, 96]
def r2sG : List Nat := [65, 35, 67, 68, 69, 22, 38, 70, 23, 39, 71, 48, 49, 81, 22, 50, 23, 51, 83, 22, 52, 84, 23, 53, 85, 48, 35, 49, 97, 35, 38, 50, 98, 38, 52, 100, 39, 53, 101, 65, 68, 67, 70, 98, 81, 84, 112, 83, 86, 114, 97, 98, 100, 112]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [90242134713153, 40772244280880, 37543926186275, 90250468016452, 20921358626838, 105699768222050, 37735702665008, 40763888381987, 90191633330198, 23121426001942, 37414840119331, 90190595106372, 88051701392193, 37735702413666, 36365608031792, 40763654542896]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 35
  | 6 => 205
  | 7 => 237
  | 8 => 26
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf6d7d15ae1c194f6e124d5ecdf96db4ed7e02e76d45b74b9cec5b82bcb62c7eec60a4431b5201129a50e77fca444771ea3270c99a0acec659b04e7bc8d2c679482a226cc757fbb9b707da8f56e51a92668a1ff4e62d1f48262ac84f94edc9995463ead17424daf5c4138118f2a2425f2288849a324ebaa1a22d2071f224c208320fac18a123944410eaec7f0
  | 6, 0 => 0x47463c6c45b0f379451b6604441d6c59440dbccb43491f8b43216223422bb5b940b9da6d3ffddb293f228a953ee793f43ebfd68c3e7c65ad3e0725353cc07a573c5acbda3c3e0b353b3f963f3aef37c039d8156a383c962632d3d1d12de9e31d2ce42da62b015ce92aa40a9a2a8bc32c26a6d5ab24e1c55b24b6e901246613ac2441bf7c22ae3a8e229566212263a4032209b75121cec56b217a30861e02186c1baad2d219d92e38196413de1908afa6149f48a21399970c126c661b104b671f0febccd80f5000fe0e0204c60d8c76e70d0744500ce16ff20c7b80470bd74b1e0af7697a0aa0adf3094f745a056cb5ca02ea28c8022c6d900136a48700ea7a33
  | 6, 1 => 0x979357b294e26f1e9283a98691bceb4d9058efde8eecf4c98cc3eb648aca5a0589df46a989172545876bcd88866e1e9885fe4462850612b483cc50548398d69582c550b57e77cbea7dd6d5ff7b1d09657aabb43f79d6ec03799412f47832395f77f0825877e4e5687489770e7050e7c46ed8731f6e8e1f2c6e77faac6daf3e076b03379e6a3c53396a06ea9b69f086a369d370dc692d3375679c14026438aa5c6411ec786341f29b610ba22560e64e865f7659325e6a00f95da3518d5ca4cb0e5a867066594f79645897d17c58937a20566495c254c8b97354b62f3752bbec65519503f1513dd1e5512c19ea508517204fa657ca4ec383f84cc30bc748d0729d
  | 6, 2 => 0xe25a9d64e22b8d5de1f8139ee1c194f6e08856ebe0609983dbc3c8bddb78d861d9436febd90af148d8dc3cb8d8c81365d41824b6d33f379fd3367e31d12cfecad0b81ce2cced5c35cce90fd4cc2c8623cb219187ca5ebb05c8f6d7dfc8adb250c7cafa8cc6c2f132c69b33cac5fb510bc5491944c547f556c1fe6304c1b372a8c0ad040bc009b589bfa2db63bf6adf2ebf5134aebf357cd6bdd5963bbb6d4504ba96e049b9da4b22b96cd764b9422b1bb7a30f55b7472d57b6f2b729b5311be4b365199bb267206ab06138e8ae0594d3a751ab32a68bf909a62265daa5dd75aaa4efb044a4735cb5a42b25f1a15d65c6a06ff62ca04ef4179f05537f999ed348
  | 6, 3 => 0xff9eae25fdc86aabfb5a0be3fac12c54fa7fce9bf7ee6c49f58a9b45f4616d6ef3191b19f2de94dcf1a108e0ea713594e68d18f4
  | 7, 0 => 0x4e4a27214e0f353b4db40bfd4cd998854c387a284a42883c49efdc9049d7b28a48943256480baa0647eb42a2454c1bcb45491f7644fbf1ab40ea90344061a9a8402238ad3d6536cd3c2c3ca83a3271b73947b42038c2710b389eb031336b1f07327905b43273146f31ad259a2ed23a712d2aea032b18e4bf2aa7e5e528a74f8c27019c24248c5c7120f6098b20a1dd3e1fdb03f01f7219181e1479ce1ba2468b18fe605718b39ffb169bafda1349993b0e9b0d340e6bfd2d0e0204c60d63cbb30cc8c6bb0b853ec70b103a8b0a624fcf09e4a63d095f2c0509186dbe07cdee1a06956d60054b611805235fb702f4351c00f783e7005894860047c90e0013884a
  | 7, 1 => 0x81572bcf7fe9432a7f77d2e17efc5c357ca2c6de7c78e71c7bc55211792a6484788e7f39786a097978382b0c775cda787700a65876148fa474f5390573da1a36727b5e8871af608e713a240b7076e6096f2a51ca6d82d35e6d2c3f376cfa4a3d6ca80bac6bfe2a846b2803c468c18cd868a91a60684d01b567d1469b66990cf96679b06064f4aa696495b10863b542496390cb3c6129d14d60f10ad15fce0b355fbbf80a5ea706175d9190a25c8a50b55b7a330c5abe33c85a4922ca59a7ec9359802f2b5951a0b458f7489f58d04a1c58a48514583caef75741ccb954e35e6554a46e4c54986e09526be69851e7b30d50b4b16550137b69500a26494ec1a13e
  | 7, 2 => 0xd44c9dbcd329a4ced2e2d68ad21de57ad20785f6d1bcfbf3d1b30fc8d06f8f94d06b95c1cf32a0becb219187ca119da5c8c5ed72c6cb2032c3d3c782c2d466bac2147f52c14cb6e0bb690351bad8bdc6b91d70d1b726baddb62eca5ab5b2a4c9b57a6182b4cd5e92b45f2be7b2f3432db2233c96b00cc024acac4225aa97b731aa1745cfa7844403a6ec240fa6c1234ba42fc0f9a01865279fdecaaf9fc66b539d85a954967cc30996475a6b93e71bfc92fbfafd92efca3d9283a98691f0a4e391bc625490d842bd90cdca0390791a2c8f156faa8d26be568d16c1828b4bf21088d5a877886f96a687e0a7ad85c3903d858fe93483792c0982ee0ddf8283dc1f
  | 7, 3 => 0xfd6d6e9afcebe5fcfcb86c3dfb74ec09fa45480bf99e83bdf7dcab5ef71ecf2cf68df75ef4e4e7b9f3cb49e7f342635bf3036102f1b43e60f14f0746f09cea16f0626435ecec2e1cecd007a7ec754e48ebe34b33eb787581ea34f54dea12bcc9e7d17529e7adb4d4e69cb4a2e6826355e531045ce422cd46e28b532be2026c9fe0bba9aadcc891a5dad1dbb1daaa1e49da2b37cdd9258256d91336afd895eedad7eed8a7d736b31bd70a55f0d69cfe7cd525f279
  | 8, 0 => 0xfee325e5eda32f29dcd4d7f1d3ddc970c5580fd0ab989b5c92f883ab87baa2dc85e85c638381e5777fb5030879675eb67364ddb36fad8d066ad3d4086981f9dd6502e0db64980b2963548af55fbc4a4a5baae8d35b2202474c026c32292c55cc200bb9b70c0f5fe5
  | 9, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f0aa00aa00aa00aa00aa00aa00aa00aa33003300ff00ff0033003300ff00ffff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000fa00fa00fa00fa00fa00fa00fa00facc00cc00cc00cc00cc00cc00c000c0ff00ff00ff00ff0000000000000000
  | 0, 1 => 0xcc00cc00cc00cc00cc00cc00cc00ccff00ff00c000c000ff00ff00c000c0cc00cc0000000000cc00cc000000000000000000000000ff00ff00ff00ffcc000000cc000000cc000000cc0000ff00cc0000000000ff00cc00000000ff00ff00ff00ff00cc000000cc0000ff000000cc000000ff000000cc0000
  | 0, 2 => 0xcc00cc00cc000000cc00cc00cc0000f000f0000f000f00f000f0000f000fcc00cc00c000c000cc00cc00c000c0ff0000000000ff00ff0000000000ff00000000ff00ff0000000000ff00ffff000000ff000000cc000000cc0000330033003f003f00330033003f003fff000000f0000000ff000000f00000
  | 0, 3 => 0x330033003300330033003300330033cc00cc00c0000000cc00cc00c00000c800c800c800c800c800c800c800c8fe00fe00fe00fe0000000000000000ff00ff00f000f000ff00ff00f000f0fa00fa00fa00fa00fa00fa0000000000003300ff00ff0000003300ff00ffff00000000000000ff000000000000
  | 0, 4 => 0x330033003300ff00330033003300ffc300c300c300c300c300c300c300c3cc00cc00cc00cc00cc000000cc00000f000f000f000f000f000f000f000fcc003300cc003300cc003300cc0033050005000500050005000500050005f000f000f000f000c000c000c000c0cc00cc0033003300cc00cc00330033
  | 0, 5 => 0xaa00aa00aa00aa00bb00bb00bb00bbff00f000ff00f000ff00f000ff00f0f0000000f0000000f0000000f00000fa00fa0000000000fa00fa00000000f300f300f300f300f300f300f300f333003300cc00cc0033003300cc00cc0000ff003300ff000000ff003300ff0000ff000000ff000000ff000000ff
  | 0, 6 => 0xcc00cc00cc00c000cc00cc00cc00c0ff00ff0000003300ff00ff000000330c000c000c000c000c000c000c000cff00aa00aa00aa00ff00aa00aa00aa0000ff000000f0000000ff000000f0fc00fc00f000f000fc00fc00f000f0fa00aa00fa00aa00fa00aa00fa00aa00000000ff00cc0000000000ff00cc
  | 0, 7 => 0xff00cc00ff000000ff00cc00ff0000ff00ff00f0000000ff00ff00f00000ff00ff00ff00ff00f0000000f00000ea00ea00ea00ea00ea00ea00ea00eaff00cc00cc00cc00ff00cc00cc00ccff00ff00ff00ff00c000c000c000c0f000f00000000000f000f000000000c000c000c000c000c000c000c000c0
  | 0, 8 => 0xf000f000f000f000c000c000c000cff00ff0000000000ff00cc00000000cc00cc00ff00ff00cc00cc00ff00ff00000000cc00cc0000000000cc00ccff00f000f000f000ff00f000f000f000000000000000000f000f000f000f0000ff000000cc000000ff000000ccfc00fc00fc00fc00fc00fc00fc00fc
  | 0, 9 => 0xff00fc0000000000ff00fc00000000cc00cc00cf00cf00cc00cc00cf00cffa00fa00aa00aa00fa00fa00aa00aaff00ff00cc00cc00ff00ff00cc00ccff00ff00ff00ff00ff000000ff0000000000000f000f00000000000f000fff00ff00ff00ff00f000f000f000f0ff00ff00ff000000ff00ff00ff0000
  | 0, 10 => 0xfe00fe00fe00fe00fe00fe00fe00feff00cc00ff00cc00ff00cc00ff00cc00000000f000f00000000000f000f0cc00cc00cc00cc00c800c800c800c8ff00ff00ff00ff00ff000000000000ff00ff00ff00ff00ff00ff00000000ff000000ff003300ff000000ff0033cc00cc00cc00cc00cc00cc00cc0000
  | 0, 11 => 0xfa00fa00fa00fa00c800c800c800c8cc00cc00c800c800cc00cc00c800c8050005005500550005000500550055ba00ba00ba00ba00ba00ba00ba00baaa00aa00aa00aa00aa00aa00ff00ffff003300ff003300ff003300ff0033330000003300000033000000330000330033003000300033003300300030
  | 0, 12 => 0x330033000000000033003300000000000000000000ff00ff00ffff00ff00ff00ff00cc00cc00cc00ccff000000ff00ff00ff000000ff00ff00000000ff00000000000000ff0000ff00ff00fa00fa00ff00ff00fa00fa150015001500150015001500150015ff00ff00fa00fa0000000000000000
  | 0, 13 => 0x33003300330000003300330033ff00ff0033003300ff00ff00330033330033000000000033003300000000330033003300000033003300330000000033000000330000003300000033ff000000ff000f00ff000000ff000fcc00cc00cc00ff00cc00cc00cc00ff030003000300030003000300030003
  | 0, 14 => 0xcc00cc00cc00cc00c000c000c000c0ff00ff0000000000ff000000000000000000000000ff00000000000000fff000f000f000f000f300f300f300f3aa00aa00fa00fa00aa00aa00fa00faff00ff00ff00ff00ff00ff00f000f0300030003000300030003000300030ff00330033003300ff003300330033
  | 0, 15 => 0xff00fc00ff00fc00ff00fc00ff00fcff00ff00ff00ff00cc00cc00000000ff00ff0000000000f000f000000000fc00fc00cc00cc00fc00fc00cc00cc0f000f00000000000f000f00000000000000000000000000000000ff00fff000f000ff00ff00f000f000ff00ffff00ff00cc000000ff00ff00cc0000
  | 1, 0 => 0xff00ff00ff00cc00ff00ff00ff00ccff00ff00ff00ff0000000000ff00ffff00ff00ff00ff00fa00fa00fa00fa0000cc000000cc000000cc000000ccff00ff00ff00ff00ff00f000ff00f0ff00ff00ff00ff0033003300330033ff00ff00ff00ff00ff00cc00ff00ccff00ff00fc00fc00ff00ff00fc00fc
  | 1, 1 => 0xff00ff00ff00f000ff00ff00ff00f0ff00ff00ff00ff00f000f000000000fc00fc0000000000fc00fc00000000ff00ff0000000000cc00cc00000000ff00ff00ff00ff00ff00ff00ff00000000ff00000000000000ff00000000ff00ff00ff00ff00ff00ff00cc00ccff00fa00ff00fa00ff00fa00ff00fa
  | 1, 2 => 0xff00ff00ff00ff00fc00fc00fc00fccc00cc00cc00cc00cc00cc00000000000000000000000033003300330033fc00cc00fc00cc00fc00cc00fc00cc00000000000000000000ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc1807170650302151300503160f06005041002150050c04030215514070f0600510020f130050a071206005040302110050c0410020f50e03020d0050802070d0050c0a070b0650a0709060050807060500504030201005
  | 5, 0, 1 => 0x402152800518070627005040326060050a07250600504031522005080d06240050407230600504100f220050a032106005030720060050410021f0050c08070d0650403021e0050403071d1c51b031a0f005070b0619005
  | 5, 0, 2 => 0x307062a00504030215005070d0629005
  | 6, 0, 0 => 0x403020f35006003403070f130060004030715060060004070f063300600040332020f006000c040331070f60003070f0630006000407150628006000403070f2f006000c042e2d0f066001b03022c0f006000403020f15006000403020715006040302070d1d007000018071706005000403022b1f006
  | 6, 0, 1 => 0xc0403403806600043f070b06006000c043b03070660004032d0f22006003e0403020f006000403023d0f006000c0403073c0f6000403022d1f006000403022b0f006003b0a030706006000307170613006000403020f3a006000c1b03390f066000403323806006000403073706006003603070f06006
  | 6, 0, 2 => 0x3b030706130060003074506440060003073c0f1300600040307010600600044303061f006000c0a03070f066000308070d06006000008070d06005003b03070d06006000403020f42006000403170624006000403071f22006000331070f130060018070f17060060004070f0641006002e2d0f0613006
  | 6, 0, 3 => 0xc0408070f066000c04034d070f6000403490f22006004c030706050060004434b0f060060004030f38220060004070f22280060003390f064a00600040302491f006000c0307061f136000c4818070f06600040302381f006000402071f280060004030f0647006000340380613006004603070f06006
  | 6, 0, 4 => 0x40a070b06006000402490f28006004f03070f06006000c070f0628136000403070611006000c0410070f066004c0302070d006000403020d380060008070f0d06006000c0403061f246000e03070d06006000403074e06006000c0302070f136001b03391506006004c0a03070600600040321061f006
  | 6, 0, 5 => 0x3061f24130060003020f1355006000c1b0403020f6000403020754006000c040f0624286000403070627006000353070f06136001b5203020f006000451070f06006000a030f06240060008070f0613006000c0403020f24600034d070f13006000403075006006004c070d06280060004030d2106006
  | 6, 0, 6 => 0x42e2d061f006000403070f5d006001b0410020f006000c040307150660003020f2413006001b04034d0f0060004031a070f006000403075c1f006000403070f5b0060004344b070f00600045a07065900600040307065800600040357071d0060010070f061300600045607250600600043403071f006
  | 6, 0, 7 => 0x403020f4a006000307150613006000403071706006000403070f61006000407170628006000410071506006001b0339061f00600040302070f1c600040302070f606000403070f5f0060004030207170060003070f061900600040302075e00600040331071f006001b03020f13006000f06242813006
  | 6, 0, 8 => 0x403380668006000c0403070f226000a0307061f006000c040302071f6003f18070f06006000418071706006000403150624006000c0403022d0f600043b4b07060060003070d0667006001b04030215006000403070f06666000a030765060060064070f06630060062032c070f006000403073c1f006
  | 6, 0, 9 => 0x456070906006000a0302070f0060003022d0f1300600040807061f00600040307066c0060004070b066b0060004034d071f00600000410020f005000a4b070f0600600046a070f06006000403071e0600600560a070b0600600040307690600600481807061f006000c0407061f28600000a070b06005
  | 6, 0, 10 => 0x7061f281300600041007061f006000c4c03070d0660003070f2213006000a03070f060060004032b0671006000a070f0628006000470030706006000302071f13006000c0403020f386000c0402070f2860004035307061f600040307066f006006e0307066d006000c0456070b066000c0443030f066
  | 6, 0, 11 => 0x302490f13006001b0403021f0060004061f24280060000040302150050003020f38130060002070f28130060056070b06130060043030f0613006000403740f06006000403021f24006000a070f0b060060003070f731300600720403020f006000408070d06006004c08070d06006000e0403020f006
  | 6, 0, 12 => 0xc040307170660048180717060060003790f0655006001b04020f28006007803070d06006004c030d0624006000c043403070f6000403020f7700600520376070f066000c030f06241360018070f067500600030f210613006001b04030f22006
  | 7, 0, 0 => 0x3070f3806130075204030f0624007040307450f0600703070f0d06130074c04070f062800703070f061363007040302070f1d00704030f061f240070318070f0613007040307061f240074c0403070d060070456030f06240074c040302070f007720403070f0600703070f0b06130070c0403070f06137
  | 7, 0, 1 => 0x1b04070f062800762040302070f00704030f06247b0070403070f77060070403490f06240076e040307061f0071b040302070f00704030f0d0624007040379070f060070c040307390f0670403070f067a007040307061f710070349070f06130071b040307061f0070004030715060060403022c070f007
  | 7, 0, 2 => 0x45603076506007047f03070f060070403070f06350076e0403070f06007040332070f06007000403022d0f006043f03070f060070403070f7e060070307390f06130070c042e03070f0670403070f1506007046403070f0600704032b07061f00704030f0624130070403077d0f0600704037c070f06007
  | 7, 0, 3 => 0x3e0403070f060070403073d0f06007048103070f060071b0403390f060072e03070f06130070403072d061f0070c040340070f067000407061f2800648040307061f007800403070f0600704032b070f06007000403070f220060403070f3a0600704030765061f00700040302071f006044b0307061f007
  | 7, 0, 4 => 0x402070f28006048303070f06007044b070f0628007040307650d0600752040307061f00748040302070f0070403070f0642007000456070b0600604030207650f007000443030f0600604030706821f007045a0307061f0070403070f066700704560307061f007044b0302070f007040307061f28007
  | 7, 0, 5 => 0x40376070f0600704031807061f007040302070f1f0070340070f06130070004030f21060064804070f06280070403070f0644007004c03070d0600604560302070f0070403070b061f0070407650f06280070403650f210600700040302490f006000c03070f0613604564b070f06007000403020f38006
  | 7, 0, 6 => 0x403070d0b0600704070f0628840075204070f0628007040a03070f06007044b18070f0600704070f061f280070403070f068200704034907061f007045a03070f06007000c04030f0624604030738061f0070403070d061f0070456070f062800752040302070f0070403070f06050071b042e030f06007
  | 7, 0, 7 => 0x4070f0d0628007870403070f060074c0408070f060070403070d380600704030249070f007040307061f5900703070f0686130070c4c0403070f0670456070f0b06007040302070f0d007040307061f13007480418070f0600704035702070f00704038502070f0070403400f06240070403070f0684007
  | 7, 0, 8 => 0x4070f06288a00704030739061f00704070f0628130071b5203070f060074804030717060070c0403070f0624752044b03070f067890403070f060070403070f067b00700043403070f006040302070f1300700030f0624130060449070f06280074c03070f0d060070403070f067500704880302070f007
  | 7, 0, 9 => 0x1b0410070f06007001b03390f0600603070f062413007780403070f060074c04030f0624007040307061f6d0070379070f061300700040331070f00600042e2d0f0600603070f0613550070c1b0403070f0670403070f068a0070403070f25060074c03070f06130070004030717060060307450f0613007
  | 7, 0, 10 => 0x4034007061f0071b04030f0624007040353070f060070403070f066d007000c040307061f60004034038060060403070f17060076403070f061300700043b030706006042e4b070f06007000403073c0f0060403070f8c060070403400765060071b03070f06130078b0403070f06007042e0307061f007
  | 7, 0, 11 => 0x4030f0624350070403070f0690007000307061f130060c0403072d0f067004818070f0600604034002070f007000c04070f062860c480403070f0671b0403071506007560a03070f06007000a03070f060068f0403070f06007000c040302070f60403078e0f060070403070f064a00704038d070f06007
  | 7, 0, 12 => 0x403061f24006000302070f130064b03070f061300700040353070f0660c0403070f061f70403400f38060070440070f0628007000408070f06006043b03070f060070403070f06680070004034d070f0060c045603070f067040302070f22007040391070f060070c0403070f062870403070f066b007
  | 7, 0, 13 => 0x5603070f06130074c040307061f0070c0403070f0d06703070f0628130070403070f93060070c040318070f0674c045603070600703072d0f061300700070f0628130064803070f06130070403070f069200703070f061344007000410070f060060307650f06130070c0403070f0b0670403070f0906007
  | 7, 0, 14 => 0xe0403070f06007001b0403020f00600040f0624280064804030f06240075203070f0613007040394070f060070403650f06240070318070f0d0600703070f061f130070403070f0686007000403020f24006044b030f06240070c0403070f38067
  | 8, 0, 0 => 0x40318070f060070403070f0b06007520403070f060070403070f061f007045603070f060070403070f06280070403072d0f060070004070f0628006480403070f06007040307650f0600700040302070f006044b03070f0600700040307061f0061b0403070f060070403070f06240074c0403070f06007
  | 8, 0, 1 => 0x4030f06240060003070f0613006040340070f06007000c0403070f066042e03070f06007040307390f060070403070f0613007040349070f060070403070f38060070403070f0d06007
  | 9, 0, 0 => 0x403070f06006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 60
  | 7 => 60
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f807e01fe0000701dc73717fffff87fffffffc007ffe0000000fc00007ffe0000007e1dff37ff0e380780001f83fff8000000000
  | 0, 1 => 0xe3807801f1f9bc007ffe0007e0000007800000000007fffffffff0e0000001f000000001e0000000fffe00001f0000380000007c000
  | 0, 2 => 0xe0007801f00003fffe0007f80700000780001f8000f80000007ff0ffe0007fffffc3f0000007c000fffff87fffe07c0000001f80000
  | 0, 3 => 0xf1c7f87fe0e06400001e0000000000000001c1f9838e0000000000f001ffffe01fe00007e1c000000fffff87ffffffc0000000000000
  | 0, 4 => 0xf1fff87fe0ffffc71801e003fe10e3800001f0003fff81fe07f807fe07f8781f0067fff81e200c80000000000001f8007181e1f83819
  | 0, 5 => 0x1f87ffcfc7c3f07e01fffff800000007e000000007e1c000000f1c7f87fe0ffe7f8e7e1e07c7e6f1ffffffe0ffffc0ffffe0007ff
  | 0, 6 => 0xe0007801f1f83c01fffe0000190e3807801f0018000701dc73717f001fff8001fe00007fe1f807f80001c077fcdc5c3fe0001ffffe6
  | 0, 7 => 0xfc00787ffe003c007ffff80000fffe0007e00000000701dc737f70e3807801f1f9bfff80000007e00001f80000000000000000007e0
  | 0, 8 => 0xfffe07801f001bc0001e00000000ffe0787fffffc38e000007c7e60001f807e01fe000001fe07f807f039fff8001f9838e7fe1ffc7fe
  | 0, 9 => 0x1ff800000003ff81e007ffe70001f8771cdc5ff8e7ffe07c7e6fffe0007ffe0003ff800007f807fffff807e01fe3ff07ffffff800
  | 0, 10 => 0xe39fff7ffdffc3fe01e1ffffe600000007e01fe038e00000707e6fffe0000000003ffffffe0000000fc60007ffe06438e01e007c000
  | 0, 11 => 0x1c1f9800001e00707e6fffe0788e323a00007e1dff371f0001c077ffffffff1fe1ffff81901c00007e0e003c007e1ff80018
  | 0, 12 => 0x1c60007e0e0640007ffffffffffffe07801f1f983ff8001ffffff0fc00007ffe003c007fffff37fffffe3f88e32023c000000000000
  | 0, 13 => 0xf1c7f87fe0e067c71fffff83819f001f878000003c707e1ff83800f007f8780000643ff8001fff8070e3e07801f1fffc71801e003801
  | 0, 14 => 0xe380000001f83c000000000000003e0000001ffc0007e1ff83ff90001c077fcdfffffffffff807f80001f807e00063c71fe1ff83819
  | 0, 15 => 0xff9ff87fffffbfff81e0000000f001f80000000038e7fe007c7e6f00007f80000000000001ffffff0ffff807fffffff807ffe07c000
  | 1, 0 => 0xfff9ffffffff9bfff8001fffffffffff877fcdffc00e01e00007e6fffff807ffffe3ffffe1ff83819fffe0787ffff9bf8e7fffffc7fe
  | 1, 1 => 0xffc1ffffffffe3ffffe000000000001ff80000003c0001e0000000ffffffffffe003c007ffe000000fffffff81f1f983f07e1dffffff
  | 1, 2 => 0x3fffffe1ffc7fe0e3807800000000007e1ff838190e380787ff1f980007ffe0007ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4495f907e51fe0492f03dc73717d7dfb06ff5f6f7e487ffe929a428fc0922fffe4815b7fe7dff77ff2e384f913f1f9bfffc91124249d
  | 0, 1 => 0x2e384f913f1f9bf4c7ffedbdfe228204f900a090800036eedbdb620e0002013f0482a4837ee929a42ffff2645bf96f63c0248adfd920
  | 0, 2 => 0x2e204f913f0d89092fe409422452c304f912f1f8a247a48a929c9d06de0005b596f63f000816fe120d3cfb06ed0e076360248bfbd920
  | 0, 3 => 0xd1c7b06ec0e064b0813e44bc362061849913d1f99fbfc91124249dfdb5ffffef7fe95b7fe7db636df56df2045b596f6240248a929800
  | 0, 4 => 0xd1dfb06ec0f276554925a497fe12e3806013f1692eda81be06b8075e0722413f04e6a48018200880044956905a51fe0a3993e522a25b
  | 0, 5 => 0x124bd0ff5cfc5f3f57ecbfffff804809007e504814007e7c921242d5d7f96fe5ffe75c66c1add5da470ff6dd4809b7dc0fdb740006df
  | 0, 6 => 0x2e304f913f1f8be49fffe929a5b2a2806901a001a6d2f4bfd7bf1770356dd0001b69b2d7fe5fbc7fa16cbd0f7fddcdc1b600016d65a4
  | 0, 7 => 0xafe0dfbfffed8bf687ffffbdb62ffffb447f596f4596f27dcf77f7af38dfbb7f7f9bfffdb516d67fd4001f90240090010412404947e0
  | 0, 8 => 0xbb6a06d01a801fe487ffe929a422efe4f95bf9ffc18600004d45a4cd95fb2fef7fe000000ae02980270396dd0001b19baf7fe5ffc7fe
  | 0, 9 => 0xe921ffba4a6908b9e93e44fe7e7524bf9f75cdd5ffce7ffedfdfe6ffffb66ffff6f40928000042005fffffd47f59ff7ff87ffffffb62
  | 0, 10 => 0x7efffff7ffdffebfe37efffffe604940005a516e0b8e13644f47e6ffffb66edaf277fffffffb6bedf8fc6922fffe4e4b8e13e44fc7e6
  | 0, 11 => 0x56df69d5bd9ffcb8e13e44fc7e6adb40608a322a14b3fc3df7371f124bc0f73ddcdf7f1ec9bfff93981c0902ec0e0034616c1bb01818
  | 0, 12 => 0xc600048080640001264494362ffff6fd5bf9ffe3f7a48bfffdbd06c00005b58483fffffffffffffe9a43608c22023fffc91124249d
  | 0, 13 => 0x50c72044808067e79ffffb2ba5bd101b06a4060034706c1bb03800500720400000663f2a48bfff9252e3e4f913f1ffe450801a003801
  | 0, 14 => 0x2e384d01351f93e486d9a929800001e00000012751257e4bf95ff816dfc0f7bddefffffffffffffff4085b006c00063671ec9bb2b819
  | 0, 15 => 0xeffdffbffffffbfffdbf526a6dff921fd42400901b8e7fe4dfc7e6b92006f80a6008000000049412046dff907f59ff7fc87ffedfdb62
  | 1, 0 => 0xfff9ffffffff9bfffc9116d65bdfffffdf7fddffc80e13640006c6ffffff6ffffff7fffed1bb43c9dfffffffffffffffef7fffffdffe
  | 1, 1 => 0xfff5ffffffffebfffff51b426dd6821ff924a090be485bf4028242fffffffffffffdc085b74000242ffffffffffffff7f7feffffffff
  | 1, 2 => 0x3ffffff5ffe7ff2e384f901a1b18000240a9018002eb8df97ff1f980001264000242
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 149 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 149 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 149 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 149 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 29
  | 6 => 215
  | 7 => 311
  | 8 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfbdf6295d52f91a6
  | 5, 0 => 0xfe89e480f61ec889ef0c4dbfbb6d4504b5311be4aa193fe6a8e7020c9bdb0ccd9a5b98759957059b90bcb2528170e65680ebf55d7c33c3767b2f8960542b0355534b3d1751763fdb4d517cf835a9a29f302e3ad32de9e31d2d6c7488281fd26522e3765c1adee3af1a1af9a1017001760136a487
  | 6, 0 => 0x48fdcbc548c73027466ed40c461eb07644441a6443f6b99f41cdaba03e50acaa3a8591883a6b0bc53a0ddaf638e512ec37e6cc673697b76335e6ddb6352edd50341a8fc0333a3b973223d9cc317b6f9e307780712ff7f0962f624bdf2f4d86322d39d1ab2d155ed52bae7b6d2b56856829459acc28e2d47e286f340626e4ade0262c1269251a6c0124fbe4c4249640e9228162f22129992c20ea2f0320bf22a7208ff7ba204f73f51f1076761d49dd9a1b6977971a921cf819576e0c18c4fc6018938d481882c84315741e4c0eff42640eb4290c0d80c8750b3808580a96f67108441823072f9b9f06a0bb0c063afdfa0620933b053e582404c321f300c0af2c
  | 6, 1 => 0xa03a76cc9d9bb1ab9c6c68059c17f6e29a3c5e7998ef20db973fdf80938e1a599001fe858d662a9c8b6396a888ff23b587a4d7d58644dcfe8346e12e805981e47fce15e87ec408447adb6fbc79f1752c78dc0abe77b58b2c724b98e171211ece70b64fee6fe1304e6ebfff976d4f6a996a27e70a696f063668b17e7066c2c4d16675947064980b296390cb3c62aad3c3616611945f857c045f1fec355d9af1555c0f73dd5bb8c8995baae8d359ace45859a7ec935878ef3e586fb852577d32eb5755734a56edf1e1552856bc54986e09526db46151f44ba650c70de54ddff5794d9ac2964d04a4e54ccac08e4cb02eb74c7f8cfb4c026c324c006acf49cb8267
  | 6, 2 => 0xde9f1a83de90f002de8dea2bddb06342dd6c7cdfdc95d8d6dacb2a24da2b37cdda29ae90d89c7907d8074a5bd6894fd6d66b3532d5bb52b7d5a3cdacd5835e0cd4a46897d3ddc970d38337e0d3044fddd232111ad1fd0ff0d0bbef81d0abcfdbcfe07d54cf958cf8cf135bcfcd4f3e64cbb0baf8ca172d87c89537abc8628c63c81b7c9dc7aff55fc722e95dc710bb79c6efa9f8c69c0845c4d4d179c3c1498bc3350cb3c1f036ecc1850b08c05733b8bfdd2f2ebcfd2222ba912630ba1b0a98b91de658b5f7bd88b57a6182b4fc0135b389d8abb34fa7dab234723fb1512857adb15626ac0ededfab7c5535aa628584a93272f6a8354b76a7ce0f67a5598a5b
  | 6, 3 => 0xff22c57dfee325e5f89e492ef89b9b82f7d74d5ff5ae2f90f3b457cbf1a0903ff128825ceda32f29ed03bf79eb4861ddeb46208feb1ae8fae8136cc6e7e8ef65e7adb4d4e6fb4973e35be8e1e12e5989e0ea5410e0bba9aadfa65a70
  | 7, 0 => 0x3b0fcc943847de3e37787828356b8d6f354c8125345aed4d33d6a4d63156816d3129b62e3090d91b2fa4386f2e09f1da2d0c838f2c4f2fda2b62c2a72a62c7212a4069c22a17b6c5293808ff28aa9842284b994b28380d792695ba4b257209f42536d5d1231af691200bb9b71e8278851e23f1621e08bd771de1000f1d6bc5651845e2d517d5641c1788d1ad1786905f16e2b822169628ce15bd263b15ac82ad156c7cc71527dec914f3ddb913eadfc213c64c3813c3225a135bf421122985dc1187bfca10828d5d0f9c58b10df5a29a0d8b40ac0c4fb6220ad6000405a2c166056e54610447ba2b043a100c036293cc02b7c1cb01e1997601a25af100e57b52
  | 7, 1 => 0x75986228749d270a72ae5f9b6fad8d066e6f25296e4f82b86d8aac406d1d52026b9ea1516b141e516a5b061b6a4a91dd69eef5506981f9dd68a04e18684070ad679767de6791b5b366c2c4d166ab7b95664e4ac666137aa165c860c0658e96d0658ad44c652e58d16401fe6f63039f2962d82733616e68df5e6a1ddf5dbbdf6e5d7870e45c76a1055c38606659eb04dd59cd4d1957d2d3e557d1f6e055a81a3d51e18ea051bbe01c51619f35515956595095a062503c32464edae85f4e4c53e14d0a88404b50e6464987d4fa46f9792b46d28cc846ab842b466ed40c43b8fc704168139d407be960406f2f0540552ebf3f67a3c23efc3b8a3cc8dea13b1af7c7
  | 7, 2 => 0x9edb26699e06875d9d5b78939d3564639cce465a9c681b3f9c21a01e9b34a9dc9b19da839b08d8a69b006f679a0fd29199ee594a973f37aa97393fbb96b4601a96a71b4796197ac6955ada2293fbf5c693caca7892f883ab917c1da590cdbd359093f3458eaa7cb38d9bb81d8d6fae398c9ed8f18a741f498968f9af894d077c88413b2f870c7ed48574695e85019bed84d9840a84c38e0284b95f0e83bda2bb8397e527827ec1ad821882568214be53817a339a816f4423812c6ba2806400387f8dc6797f53fc897ed387667d8a49607d077db57c979d667c894f2b7ba103e47b9afcd77ad0806579e044d4790b305e78edd714773ca50e75c7342a75c101db
  | 7, 3 => 0xdded0382ddb33992daca9991dab96939d934b397d8f1b5bfd89513fbd86344dfd84f4eafd6f174aad61f2136d5c4e459d52f0985d40e7f37d384c379d33b58dbd2a961d6d230e969d22a30c9cf762289ce785c3dce6c9fb9ccd74ee9cccef40dcc4da295c8ba4324c8acd7d5c83d06e6c76be989c6ff8b21c561b975c32d5628c2d49882bfcda5e8beae3d26ba4033d2b88a936cb770c560b5f1178ab48d1143b3aecde6afe2f2f3afdc632caf3cba3eaf074956ae8b2317ae6c16cdae4e72f8ae0e3d16ac74a098ac60696faaa34c1aa96de1b4a8a1f013a755c55ba69ad0dea42974bba3734719a26f9808a2653074a161d4dda080bf5ea06a4b039fe837d6
  | 7, 4 => 0xfe7f0466fe7280eafd2341effc69455efc1593c9fbce600afb2d8363fab221f7f9eada21f9d1b0d3f9ade7e1f993e6e5f8da2a59f87ca65af6aa5fe1f682a279f648d889f5dc4082f5c234bef4d5a77bf4647da5f3ba172bf37c2308f2fa1950f22c7303f0c74dc6f001b95bee61fca2ee094dc8ec97a388ec7dc5a4ebdd5badeb7e2df2eb778413eaaaabf5e9eca95fe9577184e8439f24e7e8e0f3e78ebad1e5d0f2f7e590e7f5e47f18cce3d3a667e371475ae338c113e30f5844e1da6333e1d11418e14fe21be07fe252dfffffcadf952a18df152681de51a9e4
  | 8, 0 => 0xfe93ff06fdf919b2f8ad5c21f8739231e37a9bc3e1bfe3c0da8dfe87b99b7f08b81bd132b16773e6ae8b23179c3a8c397ec2570e6c19aef866c2c4d115eddc0214543f840e7a6fca
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1a8409018000602880c0000024204003440620300000070810001200880c002088040600504c82030000403101800d103880c0062988406000480620300000030810008521080c000000000000000000020028064901800000284080000102204000000000100000000028000603880f1060980606000008110164280649818000000000c00a2102404d82048030300000000020000031040400409884020000084100
  | 1 => 0x628818000031040c0000190206000001210300000600818000002840c0000004206000000e10300000288818001102880c002a02240600304c020300024071018008120080c00a299040600044022030000405101800d102880c006880440600500c520300022031018001103880c000501c4060000084102002a2641018000010040c00a418a40600520c120300192641018001202880c000101c4060000006103
  | 2 => 0x102206000009110300000648818000030440c00001a2206000004110300000400818000004440c000010a2060000084103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80
  | 5, 0 => 0x50008402002418000201830e081060400284040c1020408002
  | 6, 0 => 0x223060b2a4460c224c31028345902648611203c58e1a3018b041858a
  | 6, 1 => 0xc2d01f3c4469d382c89b162030a3438c83303488b222cb902c30890
  | 6, 2 => 0x52a5425224cb8b3a9c30c4c2d2910c1920c18445a1228c4221684611
  | 6, 3 => 0x5c3058c3a6c3171a30dac5a3059322b082b227888c162c58e2219506
  | 6, 4 => 0x18188302201788187488318306021a2c61128308a0182c7110618591
  | 6, 5 => 0x6a31a904045a0c182c58b22cc88c16cc59b16a05a864c488a1634686
  | 6, 6 => 0x405282640e8c2231491160c80c5030a0b0430636
  | 7, 0 => 0x204458c40e480c762c5a8206c83a22405b8726c6b8182d00d6e408a6
  | 7, 1 => 0x20e059d70808391641f8b0c1830c2241d0b0c31f3d78e103c202c88b
  | 7, 2 => 0x224080b182e21186813397881e381619006203900b84e08410ce200b
  | 7, 3 => 0x7c447393a4463c22f1c0e74e9c10404030b2241e3c0c31c8c187488c
  | 7, 4 => 0x8d18e867030591403221072f1b8b70e030c16e8845402d00c2230811
  | 7, 5 => 0x722dc913a2c5b820805ba7e1860e7280e8d26e23a0404208c1830306
  | 7, 6 => 0x204c5910ce9d060c4083a8af1c061c80d902219d8e7e34606182c88c
  | 7, 7 => 0x72e6142782e41b1632440202c58b18f080d203084536e45900ce4611
  | 7, 8 => 0x703030c8a4064278410390c445c821264ba2681c902219d1080e8647
  | 7, 9 => 0xec58b36e9d137ae880c7241ba674e8893210c98d
  | 8, 0 => 0x8060c18306201830620183060c40310
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_99 roots_99 5 s ws hint
  | 1 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 8 s ws hint
  | 4 => checkCutEntry dom_102 roots_102 5 s ws hint
  | 5 => checkCutEntry dom_115 roots_115 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_99 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 35 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 35 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 205 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 205 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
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
private theorem z7_224 : ∀ i, 224 ≤ i → i < 237 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 224 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 237 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 26 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 26 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 10 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 10 := S_119.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(1, 65), (3, 35), (3, 67), (8, 24), (8, 40), (8, 72), (9, 25), (9, 41), (9, 73), (10, 26), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (16, 24), (16, 48), (17, 25), (17, 49), (17, 81), (18, 26), (18, 50), (19, 27), (19, 51), (19, 83), (32, 40), (32, 48), (33, 35), (33, 41), (33, 49), (33, 97), (34, 35), (34, 42), (34, 50), (34, 98), (64, 65), (64, 72), (66, 67), (66, 74), (66, 98), (80, 81), (80, 88), (80, 112), (82, 83), (82, 90), (82, 114), (96, 97), (96, 98), (96, 104), (96, 112)]
def r1sG : List Nat := [1, 3, 3, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 17, 17, 17, 18, 18, 19, 19, 19, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34, 64, 64, 66, 66, 66, 80, 80, 80, 82, 82, 82, 96, 96, 96, 96]
def r2sG : List Nat := [65, 35, 67, 24, 40, 72, 25, 41, 73, 26, 42, 74, 27, 43, 75, 24, 48, 25, 49, 81, 26, 50, 27, 51, 83, 40, 48, 35, 41, 49, 97, 35, 42, 50, 98, 65, 72, 67, 74, 98, 81, 88, 112, 83, 90, 114, 97, 98, 104, 112]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [37526746317091, 37735769512240, 90207521151048, 36331450275880, 105699701113186, 90242134713153, 20938539149336, 18730909181976, 36365675272240, 105600918825032, 37432019988515, 36357085010480, 36322859489832, 37735771940962, 105600937764936, 19834715842840, 72615588930369]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 35
  | 6 => 325
  | 7 => 318
  | 8 => 32
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfed06fc6f4f06674ee58510be0815f25df8812ced4c5cf59af524e39aad82a0a9527d0b0940aaa1f900218b08f5ce4958b24d463869efcc182a7ec277f4c358d7f265157754e6a2a72bb325a6f398c9e6bc778d0672d5a8161cfc8a96106d14c573bb50953b83b7332f0a183302550f129aff7db293cf3f1291540fc1b9b07760cd6177f09098c810864d073
  | 6, 0 => 0x2bce34102ac369bd2ab29b8e2aa4a1ed299ec57f2908bcec27585df42723699226f97f89246c7075236e7841235fa4152302ca7c2281c93220c3cc921fb046c11e4628e61e3e87d91e07a5031d6f83471d1f41391cde83ea1cb349a81c4be7b21b0915271a8a0a2f1a7da179197fa94518c9adc118379b5717d1c38317092b62164de206160c4750140d0c2b13f8ae2e1341fc1e120194a711ce4b3811c91af81015aa4e0fb6d46c0eccbee10ea1147e0e74a1110cd35ab30c65431b0c57960b0c1d78540bf811910ba3f0e70aa227f009098c8108bd19860721de3905cfc94c059fb07d05203b9f04a3491b043b845604128b5402a7ba0a021e79500160d01d
  | 6, 1 => 0x667a8b8c65fe846f638602da61856cbd617c07b8613b780b6076d0cb603460735ef0e93d5e7935af59ff11805825aa4b569a9f1c568221015635e6ee5632fc91557554a155021a4154ba0ac954837ddb537cbb2152c9db4f51d96d1751d4374e503bee9e4e7a69044e4d9c5b4d39dcbf4c9352054bbfae5e4b1cd1b94a13af1a49439e6648639839472c726f46f709a444be7538446d132143e9740a42fda09541d0df623fda7b523f69bdfb3ee4954b3c9e5de93bd605ea3b1dd9bc3a128730392392e238f700043893d84238259aae37abcd053738eb9f356d5adc348c1be432e787b232bec77032b4be78313d932330e4bd0130af32a72f993c9d2dbcfe09
  | 6, 2 => 0x911a5ae290a3e3d5907de19b907aea588fb2179a8f4e66f78f4884a88f47a8258ee4b3fc8e3bb8488e254eb78c29bfa68a8b068f8a4fb537891a9c0c884c459c87879e5c86a6187285f1ae1d85de862184b74a1d84a475d883f4a95682be830982b8b147829a3f17822bf443820ea174811af9d2806477bf8051e9d47f6d0b1f7f6b2ab47f3677dc7de673607d947d457becc1687ab97eba7a928b78796e2c4a7950b9a0789c73b477729d39772c2ad6767108b37666ac5c757e3c237572602974d6957173a80baa71fdf26c71eef6057182f45b713b76d370c9fb066fed536b6f7f5d4e6d83ce3d6d74d1d66d3ddb836c8239b76b39436e696c0edc68002709
  | 6, 3 => 0xc912c0a3c7fb0f9bc7a24b6bc78f45e2c5905883c37d4dcfc2268afcc17f4a58c0d863ecbfe583c2bedf0657be68cf84bce2e9d0b82792ccb7a2a942b78bb7e9b780d30bb5361c48b410561db320cb1bb2f444e9b283d1a6b238f8b1b08fcdd1aef935c6ae38c3d0adee7611adb6e603accf2f46aca97c47ac409495ac21417fabb54369ab526e49ab3f2f84aab22440a98482b3a945c227a93cc1d4a8c35995a7c08d75a6ca27eda3ffa715a3f0aaaea3b674f1a2bb2a26a1761a739ed84c509e69a8ae9d81d6449c1292919a01dbb299457388985e6b72982a874496e845ab95d21c3f9514730c948e9fba9488d1f2947ad9b294242d8c93096b08924a10ff
  | 6, 4 => 0xfa23bc58f95ee319f7070843f6f6d772f6ecce7af6845320f5e0021af5671ac2f51ccd03f4f69a62f28ce414f1822ca5f13e54b0eff29c53ef8461e9ef76f06def70933ded080876ecfdff7eeb8d1f9deb318f8beb2dfe07ea26060ee9b6660fe7c7b707e58700a4e5799d15e2d61c58e225a0bfe1b73dd2e199a157e142c08fe0f29692e0dc49b4e0c419b9dfbc6aa9dfb89aacdea089f0de8349fadccb0a38dcbab0f7d8a17012d850e609d6f5dea0d6f4cb2fd6065b3ad4ff43a2d4a10299d2633bdad2572626d24e1588d239cfadd2121ea4d01cc4a7cf7fb308cec96222cdbfab7eccdeb539cc178c3ecbfe0d4ccba2a078cb8018b6cb01783fcaca898c
  | 6, 5 => 0xffe8b1f8ff55e9befd1728cbfb70fba1fae112a9
  | 7, 0 => 0x2a64c9092a4cf9df2a4789132a140a4b295661182302ca7c229b70a4203167f820170cbb2013dd241f5895b51e4628e61d500fcb1cce6d5a1c0767f31ba922df1b06a7491ac3ec721a613ac9197aebee195ac5ff1905db9c18aca1a818a376aa18216d9416283dbf15fc966e15e7169a15dd0da2157f5514155ce7de140d0c2b13f04d2b126203a011d9147d1117d84d0fe501130e74a1110dfdec970de7df710d6fd83d0cdcbfac0cc883210c57960b0bc379b30b6e18e20b5cbab70a21ceb309eedb4308a56bc40869fd9506b4283b05aa185c0550de6804f9368d04c3c9810438395403691b930353fb780336bb820279124f016debbb012ff42d00d6ba39
  | 7, 1 => 0x6912358d67d51b3e6792710b6716a1866430efb863f7cd6662ce2b1d62794457625ec7065ebc9a965e97af495e5e55825e1dbdaf5dc9f9d0590d583a5886b916574e292056ce9747569c0c2d55d9716d546f86865436adcb529a7f28516e4641515430d0513237be50a43cf6509e502b4fbc899c4f6a1fac4ed43b7f4c3513eb49a2dab64724aab54585555344a7a8914463b849435caf9d422e574141e4e9c04172085a41224f00408bb97f3fdb71ed3efebc5d3ef270383cf7e42b39ef1cf9384236a837f61ac437abcd053752931137390c443733800436f5cea434fc867834ce2f28316df3dd2fbdc9b62ecc0d642eb0c5532dbcfe092c2f12372b6a8c11
  | 7, 2 => 0x9fdd052d9ed7c9d69eb4bd4e9d25f65a9add00909ab407139a3a991f9a09efa999f6b1b5985e6b72980b84319691d7889662dc61965ec548956147db942378e490e2539390df352d9060c6da9015f7a18ff8e6528edd92938e2dc6118d0ffddc8c8141ed8c6510fe8c35c4f78a34a9e8881bbd8988071dbe86e590be8638627485dcdae6849e699d83cfc13f83b2814982e80c8e81a7a2db80aa256e8050eb7a7e1df2267dcc87917c2515ef79b4b5e6794a1ce778bc221f77b8d3df76d8e6a876bb5672757260297373bd03731577ef731262b4725ec2797257cebc72274a8c71814007718028fb6fc3b5cc6f0a91e26b7494c66b7485da6aafed866a4add8f
  | 7, 3 => 0xd0b671f7d028772fcfeb68e2cf4a147bccdeb539ccd822a0ccbae2aacc576bd1cc03978ac9a79b7fc9a4c1e7c9182312c8a78814c8a1ec3fc52d7750c4df7e10c2e660fbc2e0e9d6c20e96dec14e80b3be82f696be4972d8bde62b99bdc54d63bc791d33bc72156cbc13d058bbff4f8abb7154c2b82792ccb7ce58d8b71ac66cb6970836b58b8b04b3997487b381e50cb313b80cb210808eb18285c6b0398f7db033a2b2ae88f17aae84dfb4ae38c3d0ae29c769add08d75ad4c55b8ad3b9333abca6672ab4c298ca9cbd429a911690ba8da9b51a63bc41aa4ffe906a43cfb18a43af86da33bb3f4a33532b4a2577732a1c3a9c8a09204afa08fa2eba00b38fa
  | 7, 4 => 0xff2fb71dfecbb51cfe6d1c5dfcb9aa9efc248805fbbb4960fba95028fad4fa85f99db6f8f7e95c25f7c73f88f7412531f73944c0f4fa8aadf4f69a62f43f5995f3ef82caf2e8d555f1e4de4ef1d8f3baee7f9915ee12287bed69d689eaff1a92eac16df2ea063cdae9f1b767e998044ce9937253e92a5759e8fa0659e6f3cdb2e6f22dbbe593c427e490ca19e237fda9e11cb2e0e10fcd1fe03f77f5dfe63e01df5d1db1dde34c6add61da18dc873243dc60f330dad2684edaaaf40eda43e82ad969283bd8cf2b57d88d36a0d717d1f4d650a8f9d59e4319d5939a79d3259ac6d2a7b53bd15246cfd13506d9d1241eead1202538d0bea8d4
  | 8, 0 => 0xff2fb71ddaef8eb2da6193ead717d1f4cd1a0691c8bc1351b313b80ca097e2039f9a649690717f2f7dacd9be7d4e94aa60d528e860128e28569c0c2d4e9cd50441e4e9c0418bafcc3f074be339f6e67137f61ac4344d27062a4cf9df249a578423b408a9202033551a1e1dce17019fdc11d9147d0d8d18330d6fd83d05e26ce3
  | 9, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f0000f0c0f0c0f000f000f0c0f0c0f000f00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0f000f000f0f0f0f0f000f00f0f0f000f0f00000f0f0f000f0f0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c5050505050505050505050505050505f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f000f000f000f00c0c0c0c0c000c000c0c0c0c0c000c00f0f0f0c0f000f000f0f0f0c0f000f00f0f0f0c000000000f0f0f0c00000000f0f0f0f0f0f0f0f0f0f00000f0f0000f000f000f000f000f000f000f000f00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f000000000f0f0f0f00000000
  | 0, 2 => 0x30f0f0f0f000000030f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f000f000f000f000f000f00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0a0f0a0f0a0f0a0f0a0f0a0f000f00f0f0f0f00000000000000000f0f0f0ff0c0f0c000000000f0c0f0c00000000f0f0f0a0f0f0f0a0f0f00000f0f0000
  | 0, 3 => 0xf0a0f0a0f0a0f0a0f0a0f0a000000000000000000f000f00000000000f000f0000f0f00000f0f00000f0f00000f0ff0f0c0c0f0f0c0c0f0f0c0c00000000f0f0c0c000000000f0f0c0c00000000f0f0f0f0f0f0f0f0f000f0000000000f000f00000f000f0f000f00000f000f0000000000000000f0f0f0f0f0f0f0f
  | 0, 4 => 0x30003000f000f00030003000f000f0050005000500050005000500050005f0f00000f0c00000f0f00000f0c0000c0c0c0c000000000c0c0c0c000000003030303030303030303030303030303f000f000f000f00000f000f000f000ff0f0f0f0f0a0f0a0f0f0f0f00000000f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a
  | 0, 5 => 0xf0f0f0f000000000f0f000000000000a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0000303000003030000030300000303003000300030003000300030003000300f000f000f000f000f000f000f000f00000000f0f0f0f000000000f0f0f0ff0c0f0c0f0c0f0c0f0c0f0c0f000f00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
  | 0, 6 => 0xc0c0c0c0c0c0c0c0c0c0c0c0f0f0f0ff0f0c0c0f0f00000f0f0c0c0f0f0000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0000f0f00000f0000000f0f00000f00c0c0c0c0c0c0c0c0c080c080c080c08f0c0f0c0a080a080f0c0f0c0a080a08f0e0f0e0f0e0f0e000000000000000000000000000000000000f0f00000f0f
  | 0, 7 => 0xf0f0c0c0f0f0f0f0f0f0c0c0f0f0f0fc0c0c0c0f0c0f0c0c0c0c0c0f0c0f0ca0a0a0a0a0a0a0a0f0a0f0a0f0a0f0ac0c0c0c0c0c00000c0c0c0c0c0c0000f000f00000000000f000f000000000000a000a000a000a000a000a000a000ac0c0c0c0f0f0f0f0c0c0c0c0f0f0f0fc0c0c0c0c0c0c0c0f0c0f0c0f0c0f0c
  | 0, 8 => 0x300030f0f0f0f000300030f0f0f0f3030303030003000303030303000300f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cc0c0c0c0c0c0c0c0808080808080808f0f00000f0000000f0f00000f000000f0f00000f0f0f0f0f0f00000f0f0000f0f0f0f000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c00000000
  | 0, 9 => 0xf0c0f0c0f0c0f0c0f0c0f0c000000003030303000000000303030300000000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0cf0f03030f0f00000f0f03030f0f0000f0a0f0a0f0a0f0a000000000000000000003030f0f0f0f000003030f0f0f0ff0f0f0c0f0f00000f0f0f0c0f0f0000c0c0c0c0c0f0c0f0c0c0c0c0c0f0c0f
  | 0, 10 => 0xf0f0c0c0a0a08080f0f0c0c0a0a080800c000c000c000c000c000c000c000ca0a0a0a0a0a0a0a0808080808080808000000000000000000f000f000f000ff0f0f0c0f0f0f000f0f0f0c0f0f0f00f0c0f0c0f0f0f0f0f0c0f0c0f0f0f0fa0a0a0a0f0a0f0a0a0a0a0a0f0a0f0a0000000000000000f000f000f000f00
  | 0, 11 => 0x50005050505050005000505050505f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af0a0f0a000000000f0a0f0a00000000f0c0f0c0c0c0c0c0f0c0f0c0c0c0c0cf0f0f0f000000000f000f0000000000f0f0f0f0f0f00000f0f0f0f0f0f0000f0f0f000f0f0f000f0f0f000f0f0f00c0c0c0c080808080c0c0c0c08080808
  | 0, 12 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0af0f0c0c0f000c000f0f0c0c0f000c00f000f030f000f030f000f030f000f03f0f0c0c0f0f0c0c0000000000000000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0ac0c0c0c0f0f0f0f0c0c0c0c0c0c0c0cf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0ca0a0a0a0a0a0a0a0a0a0a0a00000000
  | 0, 13 => 0x3030303030300000303030303030000f0f0f000f0f0f000f0f00000f0f0000000000000000000000000000f0f0f0f0030003030303030003000303030303f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0cc0c0c0c0d0d0d0d0c0c0c0c0d0d0d0df0c0f0c0f0c00000f0c0f0c0f0c0000f000f000f000f000000000000000000
  | 0, 14 => 0x3000000030000000300000003000000000000000000f000f0f0f0f0ff0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c000030300000f0f0000030300000f0ff030f030f000f000f030f030f000f00f0e0f0e0f0e0f0e0c0c0c0c0c0c0c0cf0f00000f0f000f0f0f00000f0f000fa0a0a0a0a0a0a0a0a080a080a080a08
  | 0, 15 => 0xf0f0f0c0f0f0f0c0f0f00000f0f000050505050505050505050505000000000030003000000000003000300000000c0c0c0c0c080c080c0c0c0c0c080c080000303000000000000030300000000f000f000f0f0f0f0f000f000f0f0f0f00000000f000f00000000000f000f00f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a
  | 1, 0 => 0x3030303030303030303030300000000f0f0f0f0f0a0f0a000000000000000030303030202020203030303020202020000000000f000f000000000f0f0f0ff0c0f0c0f0c0f0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f000000000f0f0f0f00000000f0f0f0f0000000000000000c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f
  | 1, 1 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0aa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0ff0f0f0f0f0f0f000f0f0f0f0f0f0f00f0f00030f0f00030f0f00030f0f0003f0f0f0f0f0f00000f0f00000f0f0000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0cf0c0f0c0f0c0f0c0000000000000000f000f000f0f0f0f000000000f0f0f0f
  | 1, 2 => 0xf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0000000000000000f0f0f0f00000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef0e0f0e0f0e0f0e0f0e0f0e0f0e0f0ef0f0f0f0f000f000f0f0f0f00000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0000000030303030000000003030303f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a
  | 1, 3 => 0xf000f000f000f0000000000000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0ef0f0f0f0f0f0f0f0f0f0f0f0f000f00f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0af0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0000000050505050000000005050505f0f0f0f0f0f0f0f0f0f0f0f0f0f000000f000f00000000000f000f00000000
  | 1, 4 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0cf0f00000f0f0f0f0f0f00000f0f0f0ff0f0f0f0f0f0f0f0f0f0f000f0f0f00000000000000f0f0000000000000f0ff0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x161b0b0a0950807061a0950719020900518040302095070a09170051607141509508071413005070a0209125040711050050810050f0250c070a0100504030e09005080d07050050c0b0a090050807060500504030201005
  | 5, 0, 1 => 0x80705270050807062600525110a090050403240900504030923005080702092252107050f025160705150250807062000508071f0f02508030609005180c070a095180807060550302091e0050806051d005081c0b0a095
  | 5, 0, 2 => 0x706052a0050807290500508280b050f5
  | 6, 0, 0 => 0x81b07050a0060807140a093161828070a092a6080a0e091d006000807060500508280a093000618080a24091d616072f0a0209608070a022e0061808070a092d6080a092c1d006070a02262a006080711092b00618080a09231d607050f022a006160807050f026
  | 6, 0, 1 => 0x1808280b0a096081b07092b006070a39092a00608071f0a02006180807380a09608070a370900607140a012a0060836350a09006080a0209340060807050a330060705022b2a0061808070a092c608070a02260060807320a09006000c070a090050807050f02006
  | 6, 0, 2 => 0x8070a3909006080a40091d006080701232b00608071415090063f070a092a0062107050a02006080d070a090060807242b3a006070a3e092a0061808073d0a0261808050a021d60807050a3c00607110a092a006073b02091e0060807232b3a006080b07050f026
  | 6, 0, 3 => 0x1808030a020961b070a092a006083607092b0064507110a09006080a09441d006430a02092a006083f070a09006420a02092a0060807060a01006180802092b1d608073c092b006160a02091d4160807110a09006080724012b006083607050a0060807063b09006
  | 6, 0, 4 => 0x180a02091d2a608070a094a0060849070a09006070a3c092a0060702092b2a006070a24012a006081b0b0a09006180807200a02608070a4809006070a01232a006180828070a0160407110a09006070a39012a00608070a094700608070a094600607050a022a006
  | 6, 0, 5 => 0x7520a092a00604073b24090060c070a0209006070a02512a0060807050a02316180807055002604073b092300608074f0a090060807050a4e0060807110a0100636070a092a00618084d070a096451b070a09006084c070a0900608070a39010060807050f024b6
  | 6, 0, 6 => 0x1607140a094160807050a580060857070a090060702012b2a0060807520a09006180807092b5660807140a55006081b070a0100608070502540060853070a0900607022b3a2a0060828070a2600618080714050a60807094e2b006082807050f00608360b0a09006
  | 6, 0, 7 => 0x836070a010060807050a2d00608050a231d00608070a025f0065e075d0a02006140a091d2a006070a094e2a00618080a02011d6080758092b00608070a1a2409608070a1a09236075c0a092a00616070a5b0209618080714092b608070515020065a04590209006
  | 6, 0, 8 => 0x8030a0923006070a58092a006180807050a2460824092b1d006070a62092a0066107110a0900608430a0e090060807092b2d0060807050a2c006180807050a2360809232b1d006070a023a2a0062807050a2a0061807140a092a60807140a6000608050a241d006
  | 6, 0, 9 => 0x807650a0900608075c0a0100608280b0a096460807200a2300618080724092b6080a02261d0060807630a024b60807092b2c00608030a240900608050f021d00618080709232b608280b050a0062807092b2a00608060a091d0060807050a0e006180807140a096
  | 6, 0, 10 => 0x8070a014e0060a24091d2a0060c28070a090060807690a090061808070a02266070a092d2a006070f02092a68667075d0a020060866070a09006180807050f0260a09231d2a0060807200a2400608280b092b006180807060a0960a39091d2a00608070e092b006
  | 6, 0, 11 => 0x1607150a0209618070a24092a6086b070a09646070a1a02092a608070a6a09006080b0a092d00618080705022b608110a091d0060859360a090061607050a02416070a092c2a00618070a09232a6080a39091d00618070a39092a60807050a4000608140a011d006
  | 6, 0, 12 => 0x80709442b006082807012b006070a02096d416050a021d2a006180807110a09608070a092c006160702092b41608070a096c006280b0a092a0061608280b0a096080702552b0061808070a390960807050a44006070a0e092a006080740092b006180807140a016
  | 6, 0, 13 => 0x8070a012d006030a02092a00618081b070a096080714050f0061808430a02096070a02552a006080a01231d00608710a0209006070a40092a00604080302090061807050a022a602092b1d2a0060807140a7000608070a096f00604073b02010066e0a02092a006
  | 6, 0, 14 => 0x8070a020976608070a012c00607200a022a006070a09442a006751b070a090060810050a0200628070a012a00608070a09740064d0c070a09006180807050a026180702092b2a6080a24011d0060807140a260060807730a090060807050a72006080702602b006
  | 6, 0, 15 => 0x84d0b0a0900608070a097d006080c070a0900604080714050060807050a7c00608070a097b00604073b0e09006077a020979006070a02602a006180836070a096070a02782a0064d070a092a00608280b0a0100618080702092b608070a097700608070a1a02016
  | 6, 1, 0 => 0x8030a020100608070a800900607092b562a00608070a242600608070209546860807050f24006081c070a09006180807022b3a608070a232600618070a02092a60714050a2a006161b070a090060807050f23006087f140a090060802012b1d00608070a027e006
  | 6, 1, 1 => 0x1808070a094e60807050a0286608070a0985006070a0209840060a02011d2a00608590706090060807060f09006080705242b006070a83092a0061808075c0a096080705232b0060807060509006080a094e1d0060714092b2a00618080702012b6070a020982816
  | 6, 1, 2 => 0x8280b0f0a09607050a232a00618082807050a60004030209005080706092b00607050a392a006080a58091d00618070a02012a6070a0209880060c07140a09006084d070a0100608070f022600608070a09870061808140a091d608070a0927006080706050a006
  | 6, 1, 3 => 0x80711050a0060807012b5600608430a24090060709232b2a00618082807092b6088c070a090061628070a094160807050a390060739092b2a00607140a092a00608430a092300607050a242a006070a09562a00608288b0a090060807022b2600608078a0a09896
  | 6, 1, 4 => 0x7060a092a006080739092b006080714012b0060724092b2a0061804073b02096
  | 7, 0, 0 => 0x8075d0a0209007610807140a090070828070a092d007180835070a0209700080724092b0065e08070a24090078d08070a020900745080702092b0071608070a4009007084d070a020900759070a02092a007070f0a02092a0071608070f0a02097040807050a0200700080709232b0065e08070a0923007
  | 7, 0, 1 => 0x9008070a020900708070a3b240900708070a02092a007080714050a02007070a02092b2a0070008070a022600608590b0a020900708070a3b092300708070f0a0209007080a028f091d007070a02092a00687000807050f02006070a028e092a007180807050a0200704080702092b007000807060a09006
  | 7, 0, 2 => 0x8071402092b0070807630a020900700070a24092a00645070a02092a0079308070a020900700080705022b0065e0807050a02007088b070a0209007080b070f0a020970807050a920200708070a028e0900700070a09232a00600180828070a09608070a02099100718080702092b00700070a39092a006
  | 7, 0, 3 => 0x859070a02010070408070a020900708070f0a020100718070a02092a007181608070a02097000807110a090065e080702092b0075a08590a020900708079202092b00704070a02092a00716080a02091d0070008070a39090061608070a026000708070a5b0209007000807140a010060807140a0900417
  | 7, 0, 4 => 0x896070a0209007000807050a02006000702092b2a0065e070a02092a00708078a0a02090070807050a950200708070a02012b00700081b070a09006070a9202092a00708070a02093000707140a02092a007083507140a0900708070a02012a0070007050a022a006086b28070a09007080794140a09007
  | 7, 0, 5 => 0x836070a090060408070a02010071808070a5002097082807050a09007070a3b02092a0070018080a02091d6084d28070a0900700080702092b0060008070a240100608079502092b0074508070a02010070408073b020900718080b070a020970807140a8f090070008070a0123006670807050a02007
  | 7, 0, 6 => 0x807150a02090070807140a020100700070a02092a006070a9502092a0070807050a02004170835070a24090070897070a0209007160807140a0900708070a020954007185a08070a02097180828070a020970828070a092a0070835070a09230070807140a0900897070a3902092a0070828070f0a09007
  | 7, 0, 7 => 0x40828070a090070408070a0e09007083507050a02007080b07140a09007080794050a02007080702092b980076708070a0209007450828070a090070008075c0a0900600080702012b0065e08070a5809007080702092b004170093070a02090060807110a020900708070a390209007000807022b3a006
  | 7, 0, 8 => 0x82807050a00600180807140a09600070a02012a006070a02092a00417180828070a090071608070a09230071608070a020941708050a02091d00708350702092b0070807140a092c007081b070a02090079908070a02090070008140a091d00608070a3b02010070008070a094e0066108070a0209007
  | 7, 0, 9 => 0x70a0209822a0070004073b0209006180859070a020971808070f0a0209708070a0209980070807028f092b00700082807092b0065e0828070a09007080a02091d2a0070828070a9209007180807050a02097080f0a02091d0075a0807140a09007082807140a090070807050a028f0071608070a2409007
  | 7, 0, 10 => 0x8350b0a020900700080a24091d0061808070a02092b708070a02098200745080a02091d0070008070a092d0060008070f02096860807940a0209007080b070a240900700080a09231d0060807200a0209007160807050a020071808070a02092a7080b070a092300708070a02099a00735070a02092a007
  | 7, 0, 11 => 0x80b07050a020070828070a95090075a08070a240900708075c0a0209007001808070a240960008070a1a020965a08070a09230077508070a0209007184508070a020970008070a092c00608070a02096d00704080a02091d007001808070a09236070a028f092a0070028070a092a00616080702092b007
  | 7, 0, 12 => 0x807140f0a09007080a9202091d007080b0702092b00700086e0a020900616070a02092a00708140a02091d0079d08070a0209007080714050a090070008050a021d0065e0835070a020079c08070a0209007089b070a0209007084d07140a0900718080a02091d007180408070a020970008280b0a09006
  | 7, 0, 13 => 0x70a02092a790070008030a0209006070a02092a008170807050a02260071608070a02090075a0807050a02007082807050a02007180807140a020970807140a092a00708281b070a09007180896070a0209700180807050a026000802092b1d0065e080a02091d007080702092b009f79e08070a0209007
  | 7, 0, 14 => 0x807050a02004b7000a02091d2a006450807140a090070416070a02090070b070a02092a007000807200a0200608070a02091e00716080b070a020975a08070a3c09007000828070a010060828070a09004175a080702092b00708280702092b0070018080702092b6185e08070a020970016070a0209416
  | 7, 0, 15 => 0x5a070a02092a00728070a02092a0071608070a020100708070a39092a0070018070a02092a60859070a092300708070f0a0923007080a9502091d00708072f0a02090070807050a240900708070a02092d0070008070a0278006040807140a0900700084d070a090060807050a09230071808070a3b02097
  | 7, 1, 0 => 0x828070a09006470807050f020900708070a09232b007750828070a090075e16070a0209007001808070a0209600080714050a00608070a24092a00708078a140a0900708070a02092c007180807140a090070859070a240900708070f0a240900708070a09232a00708070a0209a100708a007050a02007
  | 7, 1, 1 => 0x807050a022a0070008070a830900608070502092b007080b070a02010070807050f0a0200708a2070a0209007089b28070a090070807055d0a0200700080714092b0065e0807140a090070828070a8f0900708070a24092b0070807140a9209007000807092b5600608070a02092600708280b0a0209007
  | 7, 1, 2 => 0x7140a092a00608a3070a0209007001808070a02016080702092b2a007080763050a02007160828070a0900708070f02092b0070408070a2409007086b070a0209007a408070a0209007077a0a02092a007a3070a02092a00700080a02011d0060408070a0923007080a02091d004175a04070a0209007
  | 7, 1, 3 => 0x807140a090060408590702090070807140a95090070408430a0209007080714110a09007000807050a2400607050a02092a007450807050a0200708a0070a020900708070a1a02090075a08070a0201007000807050a230060828070a020100708077a0a0209007
  | 8, 0, 0 => 0x80702092b0065e08070a020900708070a9202090070807140a0209007000807050a020061808070a02090070408070a02090070008070a24090064508070a02090070008070a092300608070a02092b00708070a02090068708070a02092a0070859070a020900708070f0a02090070807050a0209007
  | 8, 0, 1 => 0x807140a090065a08070a02090070828070a0209007001808070a0209600080a02091d006080b070a02090071608070a020900708070a028f09007000828070a090060835070a02090070008070a020100608070a0209004170008070a020900608070a95020900700070a02092a00608070a3b0209007
  | 9, 0, 0 => 0x8070a0209006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0007fe0000000780007ff800001e739ffffc007fe007ff80fc0007fe000038e781f07e06ffffe18c638e3fff800000000
  | 0, 1 => 0xfffe00001ffe0000780007e000001e0001ffe0000780000000fffe007fe0000000000007ff800001e739c71fc007fe000000
  | 0, 2 => 0xfffe1fffffffffffffe000000f00000001ffe038e781f07ffe00001e001ffe3c00001ffffff0001e000000003f0001ff8000
  | 0, 3 => 0x1e00000003ff801ff8007f03fff801fffc3fe7800000000001e00000003fff8000000000ffe007fe001c0007ffffffff
  | 0, 4 => 0xfffe1fffe001fffff863180000e00007c00000000780000000f1c61f83e07e40007ffff8007f001ff8000000000079ce71c7
  | 0, 5 => 0xf000000000000000079fffffff0061f80007e7c7187e0f8001ffffffffe001c3ff801ffffff0e39e0001ffe03fe781fffe06
  | 0, 6 => 0xe39e07fffffc3f0781ff80000fc01e7ffc71fc007fe007ff80e3800701f818000781c071c60e380000000000007fe007fff
  | 0, 7 => 0xfffe07fffffc38e781f07ffe00001e739fffc380781f000000000000000000000079ce00070fffe07fffffc38e781f07ffe
  | 0, 8 => 0xfffe1ffffffffc0007e0001f8fe39fffc1f81838e001c0700600000000000003ff801ff8000f00000000000038e780000000
  | 0, 9 => 0xe39e00000003c0007e0000000ff9e07fffffbff007fff80000000000000003fff87fffffff0fc1e07fe00003fff81fffe07
  | 0, 10 => 0x1e0739c01838e781f00006000000701c0180007ffff80070fc1e07ffffe03fff81ffffff00001e739fffc000000007ff8
  | 0, 11 => 0xffffe18c638e3c007ffce71c700001e000000038e781f07e06f000000000003ff07ffff80000fc0007ffffe0000781c07006
  | 0, 12 => 0xf001fff39fffc000780007e00f0061f801ffe43fe000000000fffe1e739fffc3fff81f07e06fe39fffc1fff8000078000000
  | 0, 13 => 0xf1c01f83e00003f0001ff80000000007ffffffc7187e0f81f9ffffe07fff8183fff81f1fe3e0e01e07c00000000000000000
  | 0, 14 => 0xf0061f80000040007fffffffffff9ffffff81bc0f87e007ffff0001f801ffe038e781f07e060ffe007fe001c000001c071c6
  | 0, 15 => 0xff8007fe0003ffff86000000f0001f8000000000781c07e06f0001f80000003ff801ffffff000000001ffe0000079ce71c7
  | 1, 0 => 0xf1c61f8000003c00000000000f0001f83807043ff801ffffff0e39e07c1f81bfff801ffffff0ffe00000000038ff81f07fff
  | 1, 1 => 0xfffe1e739c71c3ff879ffffffffc1fffffffe3ff187fff8001ffc0007fe0003ffff81f07ffe0e380000000003ff801ffffff
  | 1, 2 => 0xfffe1e7ffc71c0007fe0000000e39fe7f9ff1c38e7f9fe7ffff001ff8000003ffff81f07e0601c60003e07e7ff07fffff1c7
  | 1, 3 => 0xfffe000000003f8e7fffe7fc7ffffff801ffe3ffffffce71c70ff9fe7ffff1c3ff800318e38ffffffffe0003c007fe000000
  | 1, 4 => 0x3fffffff07e060ffe007fffffffff801fffff8003e00001fffc3f0079ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8fc0897fe4921b2d79af2fffa56de7ef7bfffff6d7fef7fffacfc0cdffedb60b8e789f07e06edb5c18c638e3fffc41084925
  | 0, 1 => 0xffff54d6bfff4b0c788f07e02edb5efbdfffeba487bea52492ffff997ff6db512511252fff8124a3e739c71fe487fea52492
  | 0, 2 => 0x16de1056b6db7ffffffad6db7fdb55494bffe1baf79bf2fffe56de7ef7bffffe484405292486821e6a80924b7f7a65ffdb6d
  | 0, 3 => 0x56de7ee31b6dc092801080005703f76801b6debfe7adad6c06a921eb294900bfffd53086db5424a44c2092540003bef7b6da
  | 0, 4 => 0x934a194340016a486042100008f80897de4920a08788a02402d1c61d83e07e51252aca54922ffffffeb5b6dd4929fbce75d7
  | 0, 5 => 0xf9219929400004928f9def3cf50061480006c64508640d0001bb6bbb6b4001c1b78015adb6d6ebde6fcbfffabfe7adfffe4e
  | 0, 6 => 0x2e39e27cbf93abf87adffb64a9fcabf7ffcf3dc0d5da006db22e3962741f819a8a79be275d67eff10421249400019a002492
  | 0, 7 => 0xafffeb7fffdbcbaf789f2ff6e124a7ef7bdf7cb88789f0360240004480092404928e98c00072effe27ebfdbcb8e79bf2fede
  | 0, 8 => 0x97de1957f6db74610760781f8ff39fffd5fa58b8e489c078068d80893de49223f7a25ffdb6df921100000000b8e789a06c06
  | 0, 9 => 0x6ebde6e81b6db440076050090effdefffffffb7f0277ff92d856de1042124955b78535adbfdefe1efffedb68b9ef89f87e07
  | 0, 10 => 0xab69eb7bdd118a8a689a00006124a32721c41c0002aca50002eff5effffffe9bbff9bfaffff16de3e77befbc00011252b6d8
  | 0, 11 => 0xadb5810c628a3edafffef75d750007ea109249b8e79bf07e96f921548009243ff87ffffb6dacfd4cdfffffe0a8a789e07406
  | 0, 12 => 0xffffffffffffeb6c7acf7fe4a54965494bffe6bfe401084804ffff7ef7bfffcbbff89f87f27ffbdfffdffff84928f98c6187
  | 0, 13 => 0xd1c01d83e03633f5225ffdb6800000014a49224718640f8169fffffb7fffdbcbaf789f0fe2e6ea1e6fcadb69125000004920
  | 0, 14 => 0x10021000000040002acf7924afff9ffffffb794078520049b5d5945d95fffe1fbffc9f87f278fca897fe49344928d9ca71c7
  | 0, 15 => 0xeffd897ff6db3b6d706210c309100190140000b8e789f07e0650001480002411b79135afffd04940014b6da15b78f9ce79e7
  | 1, 0 => 0xd1c61d83406c7fffc41084925d1421d83c07440928015a924d6ebde27c1fc9bfffc415adb6d06de004212494b8ff89f07f27
  | 1, 1 => 0xffff3e739e79c5b78f9defbeffff5fffffffea7f0a65ff9249ffe1997fe4923ffffdbfaffff6ebd0040124911b78015adb6d
  | 1, 2 => 0xffffbf7ffefbc0003bea524923e7bfe7f9ff1dfbfffbfefffffdb5ffa95b6cbffffc9f87f2700c60002a05a7ffaffffff7df
  | 1, 3 => 0xbb6b104200017fdefffff7fd7fffffffffffffffffffef7df7bffbff7ffff3c125000108a28ffffffffffffee486eca50002
  | 1, 4 => 0x3fffffffd7fb78fde897ff6db7ffff77fffffd001e0000124977f7bffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 165 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 165 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 165 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 165 then wireAt i else 0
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
  | 4 => 1
  | 5 => 25
  | 6 => 440
  | 7 => 453
  | 8 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x391a30b9
  | 5, 0 => 0xed7503f3eb8d1f9de38634f7d1d7babfd08425aacae6524cc3cafe84bd99cae5b7978960ad123ba7986481968e9a74ac7d9ba46d7b8deb7778aa20c47704b966740f28906ddfe8a36d1d57e96bbcc30b528b184f3d73daa53a3272eb1d2886dc0c65431b
  | 6, 0 => 0x2522201a249a578422f8f7d221e2ec4b2191cf7421571e2b202033551fc3bc8b1fa0b80a1f5412171f3aa7991e077b601d68c81c1c3601ef1c0767f31bf6e47d1a613ac91933cd551905db9c18dd53ee184f224117cd8ca5172fd9a81627f16315e7169a15dd0da2151f7c2f149ff35314519a7f144c6adb1368e6a612c7aebf0dcfc1420d4befcd0c23b7750ab2f5770a80aa0c0a62cb830a21ceb309d6bc5509bb57d8083f47b407dd5ec007d5e89d07c094e40795ea710748820e07095dab06f8e4bc06b4168d05aa185c055be6bc055bdc8c04e7488d03cb7e88035d20d101a6258401a2faf80180e95e012ff42d01071bb50082dea9006681090058a58e
  | 6, 1 => 0x48d21d3f48cc0fec476bf74045fa7632444b082b436e87de435caf9d43059c50429586a241e4e9c0415429b33f5acc1e3f2d7e873f2137b23e47f4553e32ad213de099023ccf0bb33c7843c83c04834f3ba221693b3c26da3a3cdaea39d2fbf439cdd026399b77f3397fb8e2390e95483895e29037f61ac437de540a3790973a37565e50371bc35036c202ab355d00bb353eaf8b3522e1e434fc867834e6c9e83443de2533d5f4b83341d9a732c4b82532988f35328974cc3243cee631c486e1317eeb37311ac2d02f05b0f82e12bd332dd847892db484a52cf6d5792c8854462afd196c2a8e5081298afee72929769528b6f315283c533c273b52be26ca6ecb
  | 6, 2 => 0x6b537dc56ac9a0146aafed86685c737867c25c6767872a446772b147674bc2ac66cf1f3165670bb2654eb7ed64f53ce664bed88162f1955462a201bf6293376d628143c8626f3a10625ec706622168a761c4339c61957e86611210ed60d528e85fedf8155f36683f5ebc9a965e27dd905e1dbdaf5db0ed295d3676be5cec25a65cc205ea5ca4010d5bbf5b795b9286915b6882f05886b9165878ed5d58032f9c57cb174a570b1a5c569c0c2d55d5e39d55b2803054d30c8d53e619395399fa2153890b6d5338ab5b530335a252e9cf8e51f2f4ad512f66355048e80a50198a7d4f3e79534f00d2814d78d07e4c84559e4accaadb49e7af3149a2dab64913dfcb
  | 6, 3 => 0x9511559994a3b668943e0100934730a492b5aedb9274dee1923e7a7c91f90ba08ef312f68ed6af438e2dc6118df630e78cdd51ae8cac7ce08b765ad88b6051ec8a5c8b148a2129e38a04e44588632d7f862807bb854ab945849e699d829aa4718221eb4b8127353180aa256e80325ae77f89baee7dacd9be7bc3c7eb7ba323db7af56e857adff5087a716e737a1e2e1f79fa9d1f79ced3db78abd57578624dd2784033c67776f83e76bb56727665d0d9754dc1d873d43284739607057373bd037207155571d4f8ef71ba1a777049a8fe6f97aa356f06bc746eeeab586eb1f70c6e02f6436d9d835c6d7ed7ed6cd697a76cd6168e6c7012c46c2fc44a6b7494c6
  | 6, 4 => 0xb76069d1b75a4d25b71ac66cb67cbb63b6748041b5e7b85fb58b8b04b4698782b45e9366b444b889b3a8241fb33a8d37b1f9aa30b1dddb70b154ba8eb09efd09ae4bcb92ae29c769ad8317f2ab0576e7aa27e3eaaa1b47c1a9b1ad17a911690ba9076131a8eecfbaa83802c2a453bdcfa43af86da2a32ab8a27ed801a2736d14a18ae399a1416421a10dc442a057dbef9fc2de1b9f9a64969f5933b09f0d008d9e5d4a479e42a45b9d799e599ce2f95d9cd92fd89c93a0139c72aa449c3c45df9be7da9c9b0065f79add00909ab4071399d45a4f98810c9e9851fe7a9751c6de974bf4c4972410cb969b4bdc9662dc61965d4547963a03e9961a82e6956147db
  | 6, 5 => 0xdf42654adedcc2c7ddd23c3bdc873243da83d142d97942c1d954cbb9d8f4b324d85f6bf0d7afca9ad717d1f4d66a0634d650a8f9d5c315fed46066bbd3f27742d3b7e933d36727d8d3659555d30f78ebd3033caed1ab2bfcd19c67dcd134b582cf80acaccf1679eecef6e7c1ced15b06cea3a4afce5e5e47ce2a6a15cdd7b940cdd53615cd1a0691ccf301bfcb1180a7ca629b58c9182312c8a1ec3fc8038e8ac7e7f7d9c701fa7ac5e919e1c4cb96bfc48a8f6dc4542b08c44cc58bc3c653abc363a54bc2e0e9d6c2017b38bf0c41ebbe7d47c8be723166be62946fbe58567ebe51e912be4972d8be14bf8ebbb483f9bb34fb1dbae24cedb8a16075b7b4b166
  | 6, 6 => 0xff2fb71dfe1bd145fd50be05fd0eae86fcae8785fc784be4fc5ffae6fbe0be6dfbbb4960fb77716bfb22703cfa72a3bafa294a6cfa20467cf876c34ef7a52f95f745300cf7412531f7184cb9f6e1474bf670c03bf5835670f4ce0e6af423d171f3ef82caf3d9e3f2f3290199f2441a90f21f3721f21d5fb3f14a353ff0e34746f0c56ec5f09c2883f08aff3bf040754aee6f66a7edb9a14aecef0317ece82b97eaf3ee82e9f52fd4e9e8a09be9becb6fe6f3cdb2e6d4c7dfe60c9330e57b0ba5e544a740e3f629b0e3bc8979e300341be2656134e21b56f5e212b38de03f77f5
  | 7, 0 => 0x2630013825f99cd325bdc6e025ad09a3249a578423d7bcc423b408a92335010222ba1db9227ca276224e2fc921bafd06202033551ff75add1f5d98951ec8bef21ebbc7fe1ea365cb1d0f26af1d01a1091b1cd72c1a1e1dce1a00f79619b4ca601937359f19181ea5174e619717019fdc16da8b0f15d3a0ab159fdd6e14501b7e144a34a313a4c8d912e3eec312d358fd11d81367112e083010f5e00110877f100f5e5a790ea25c1e0e31fe6c0d8d18330d31ac0c0c79c2e70bdf423f0bb10e720ae4364a08f51fc708d58d9a08ae2ca30858044207814eff07554f160652e92805e26ce304101019037d81cf02cc7a7f028facb101e4172800c7368e0060a4f1
  | 7, 1 => 0x4c5253e14be729fa4b992bdd4b4ce62b4b27b88f49fe200c48e6955d486f17d8482f38a64819b5bd47346c5b46b577e646a67193465ab11546025d4e45634a5d454f66e144beabab44af196a441ecddf440e06324293be18427b9ebf4260b939425eb769418bafcc41600f224113c34640a952d6407147b03f93e2033f074be33ed2bc743c999f173bf723813aeb3e263acd987f3ab14e073a7deab83a0d165439f6e67138de045d368278b4363ea0bf3500f0fa34901c96344d270633d950b23341d9a73208548531d42deb30bfed242fd3f9992fac95dc2cf6ead22ca8ecb52c3c2ef52c27f5422aa341192a56ffdb287b75b5279b11302748436a26730b35
  | 7, 2 => 0x74ba5f8973b1a1cd737d85327355584472ecf2cc70b78692709969996ffe11716edd27e56ec29a046e9734406e51e6666e28f4d16d8a14846cc6fe936c3d62636bf57e186b99920d67035e4966eaa19d6666fa1f660d7f1864ee58e964c22747645d109f63e3779e62b2378362b20a186237e4036158986e60d528e860128e285fe2ec705f6186d85f3ddfff5eb59f145e6360a25d22ec495cd79dab5bdfbe5b5bdefcb95b75927c5b6882f05ae762a959cb9d27597afee258e3597c58bc97eb57ce43855769c97256e4c72a55c6db8a557abcb155286a1d52439cf95167cd6c5124d7dc50ae45ee502673224eabdec14e9cd5044db83a234db619184cccdad3
  | 7, 3 => 0x97047531943e0100938d2113935b83fa9257933692319efa91b101dd90717f2f8f89111b8f7fbbff8f28ea918f084f948ea719558e89078f8e0218ce8dcd670d8db77acb8d6210b28d4448e88c5542048b6051ec8a8805ea8a5e678b89ecafdc887bb32f87ff24d787db1dd5876d70e28662fb7784574ada841349d283944a5283467d85831f807982e0e51181e3825081d68e23816b31018048d796802ffdab7f449a067f0203f57e6092157e4a996a7de128657dacd9be7da070c97d4e94aa7d25e6bd7cea3efe7c3937ae7b422a8c7ae7160d7a82c5b979d1f5dc78d2520278344e507826c03477bf137f777912767776f83e77160731760fbadb7559db8a
  | 7, 4 => 0xbad819c4baa9e5f7ba756dd7b96860c7b8e5c5a5b8be47cbb8a857b9b878ac03b7de0986b7d64162b7a3ed4db6fb7880b6e696feb55c2e11b549f4efb4c06651b37edee2b1f9aa30b1e803c9b10f9177b04fbf60b03219afaf7c3136adf49517ad493005ad061b83acf257f6ac65f51fac111ef4abe7a668aad2c5a2a99fd440a816d6f7a5bc7f85a58d623aa56c0001a54f0acfa4e3d39aa3533720a3443e13a2b93b3ba18ae399a09a3470a097e203a03ea55d9fb105449f9a64969f909f199edcd3239e5d4a479e26c2869d8aec769d79396c9d2044a69c90aff19be5b8609b9d1d5a9ab7efac9a5356d49a26458099ac9e5798fdd2c6981a8fbf97ea1b9d
  | 7, 5 => 0xdac6ce78da6193eada3681c8d94fd760d924799bd9050904d867a489d6553734d64caa49d5a42fe4d4e50f83d4c2746ed4247024d2eaaacbd25ade2cd230a453d1b83b88d12a0bb5d02ebc20cf42ac47cf36baddceeffb72ce6c705ece5802ebcdc2e1becd99213dcd28a3efcd1a0691cce7e4cbccde6d14cc92a2bbcc3c94e0cba66481cb1180a7ca018d11c900e7ccc8bc1351c8901368c81a3cacc72c4052c61f4c9cc5a2d19fc4dd5b2fc498b4f3c43353a3c3f8c224c31ee260c1dbd4e9c19369e0c0d024f1bf90d5a9bf8a7398bf1e7a2ebf0e1344be56f6adbdd29142bdb330c0bd6f92d9bd59e7d6bc3a921ebbfa8f1fbbe62fe1bb920fedbae1b2ad
  | 7, 6 => 0xfcb65cd8fb77716bfa1244b6f95820c1f941f0def8c72963f87ff0f8f8554b32f821172af81255a2f81160b4f7aafa6df785d0d7f7476b78f68b80a2f5f9d2caf59f4918f5995c87f41c5357f3e5eef2f3db2703f3983173f3913db6f1d3e984f184d398f13f0faaf11f3858f098d230ee9cd90bee22d52dee2291b8ed813fdaed484213ecf76339ecc0d984ebceac3cebc56f1febb793a4eb631b23eb0d7206eac77145eabab195eab2558fe9f3ba12e8e0e979e7793745e6934dd7e567c43ee4ae0a0fe39f6d89e388f41be369d59be2ff1316e2f3d800e1f8dbbee136a523e049d22adf679b93de55dac7dd4895a6dcf592e0db55eb9fdb34632ddaef8eb2
  | 7, 7 => 0xfe693546fe525650fdd244f0fdbc150dfd1ca0f1
  | 8, 0 => 0xe388f41bce6c705ec8901368acf257f69c90aff18dcd670d8048d7965f6186d85ae762a94b992bdd3a0d165434901c9631d42deb2748436a01e41728
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4208002144080001081000811020001c2080010441000000040000e10600024204000284180009082000000060000c2080000001000208830000e1020002420c0031040800030830000a102000142080000001c004088200000001a808240c00000016a020902350852020000000000000008000000180084100
  | 1 => 0x102429012049120400122208000184080001083000c0104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x2001c31000441810841440000c3043080040
  | 6, 0 => 0x58d2015435062810c20910d30ca3520c305140f38d30b289
  | 6, 1 => 0x51420108150670a45805969b60a21a64f0506175c10c8502
  | 6, 2 => 0x18364320839e71008269128228f5082d448804320d741582
  | 6, 3 => 0x3432174885e00c804a20a80c61d3543592917d42085120d3
  | 6, 4 => 0x5882135136200c34120832147c30d005850649804308e521
  | 6, 5 => 0x6d250150020221320924a3814522140d84926994e2202282
  | 6, 6 => 0x4105b7484488527014de8db08805b51248848a50148d0de
  | 6, 7 => 0x21048a20b2d191920a0482146486c120320d5d830885221e
  | 6, 8 => 0x50e3880d421250628322255535a3c84962180c120f497490
  | 6, 9 => 0x21b28008e21c59420152369850c2012160c85c88487133d4
  | 6, 10 => 0x820d20c878808804369a5080d008320884c78821d652041
  | 6, 11 => 0x88218d20320f2612882062812835d024f0c21255990d2208
  | 6, 12 => 0x54e20609b44354b4945013080a00e020109f7c339c0ca208
  | 6, 13 => 0x5080834c850d45488309d216291708208781
  | 7, 0 => 0x20230f79c0c381204225209c7dc5944c20824950542140a1
  | 7, 1 => 0x49220851451549250150251285a6c33084822d434805a30a
  | 7, 2 => 0x5c135404b08250c45408228109108840821351a210490493
  | 7, 3 => 0x8849a2925125140860922122825428185085126c150d7d4
  | 7, 4 => 0x542064822140425143ca0e009274351849d05821d201494
  | 7, 5 => 0x510820a00824ca48a58a69f29451e209494054094493492
  | 7, 6 => 0xca51409248221251451234a51284a21208248f8524826c3
  | 7, 7 => 0x522dc62005209204a2024d27c328e5012542128820d249b
  | 7, 8 => 0x5c24885112126d421251c09209451550850a502481512516
  | 7, 9 => 0x5110a140f5082d48c220804849450a5d94c34944942035cc
  | 7, 10 => 0x5922c208221649a08d6d509548848848940a51250249b283
  | 7, 11 => 0x5421851178104f29249e0885cf78808848850264228824a
  | 7, 12 => 0x2085082892a048a09a4947dd0c850350d49250a242514082
  | 7, 13 => 0x942e251f28e50121820a54150e4928812942888820d4214
  | 7, 14 => 0x1250e501
  | 8, 0 => 0x14482494492514482082494
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_99 roots_99 5 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 2 => checkCutEntry dom_107 roots_107 7 s ws hint
  | 3 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 4 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 5 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 6 => checkCutEntry dom_121 roots_121 7 s ws hint
  | 7 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 8 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_99 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_32 : ∀ i, 32 ≤ i → i < 35 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 35 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_320 : ∀ i, 320 ≤ i → i < 325 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 320 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 325 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320)))))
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
private theorem z7_304 : ∀ i, 304 ≤ i → i < 318 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 304 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 318 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 10 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 10 := S_123.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 64, 65)] (by decide +kernel) (by decide +kernel) low_124

namespace S_126
def pairsG : List (Nat × Nat) := [(4, 68), (6, 22), (6, 38), (6, 70), (8, 24), (8, 40), (8, 72), (10, 26), (10, 42), (10, 74), (12, 28), (12, 44), (12, 76), (14, 30), (14, 46), (14, 78), (16, 24), (16, 48), (18, 22), (18, 26), (18, 50), (20, 22), (20, 28), (20, 52), (20, 84), (32, 40), (32, 48), (34, 38), (34, 42), (34, 50), (34, 98), (36, 38), (36, 44), (36, 52), (36, 100), (64, 68), (64, 72), (66, 70), (66, 74), (66, 98), (80, 84), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (96, 98), (96, 100), (96, 104), (96, 112)]
def r1sG : List Nat := [4, 6, 6, 6, 8, 8, 8, 10, 10, 10, 12, 12, 12, 14, 14, 14, 16, 16, 18, 18, 18, 20, 20, 20, 20, 32, 32, 34, 34, 34, 34, 36, 36, 36, 36, 64, 64, 66, 66, 66, 80, 80, 80, 82, 82, 82, 96, 96, 96, 96]
def r2sG : List Nat := [68, 22, 38, 70, 24, 40, 72, 26, 42, 74, 28, 44, 76, 30, 46, 78, 24, 48, 22, 26, 50, 22, 28, 52, 84, 40, 48, 38, 42, 50, 98, 38, 44, 52, 100, 68, 72, 70, 74, 98, 84, 88, 112, 86, 90, 114, 98, 100, 104, 112]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [39642886838312, 72628473833028, 22344036926486, 19834732554264, 90220423026760, 37735922675810, 105614624692264, 22050969233432, 22042345875992, 37427723900968, 37469532198960, 105613854255176, 90220659877960, 39635337222696]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 2
  | 6 => 27
  | 7 => 92
  | 8 => 18
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbd4e6adf1b9d3ab1
  | 6, 0 => 0xfa2f605ceba90e73eb57ec3de1d20fc0df0011fedb52008fd83a38c8c9288639b846f939b00861848ca34a0e8bc45b038624e5e2795e54e275709bcf718581e56a7bee3762ae0dc660e4173f5016d0e9450142203d17772237b7ba7b1098bae00700e3e803f96b970117e3df
  | 7, 0 => 0xa8b67a7ca89a8e76a7806d0fa6cd1ff1a4eaabe4a419e321a1bf3121a13169269ef6676a9e07f5a89beec80b981b0a1597caafea935478609256f11391512f158dfbad718df1268f8c8ec1fc89ed5c888941b4398870eb767fa9dd417abe0cf779efcf5c78007b5c77c3e23270b157ab7066f41c6f414a88690404ca6346f8226162ab4d54bdfc71548e0b2553faf9e85204903b43d157234389383b40419e2d3e4a685f3af0d4fa365b9890355814d831446ced2cc3c1982c68313727d9c3a627a045e1245dc335233de51b228edf131ed68e9818f7081b155e173112973aff117af30d0f20d17309f82c620845741e0794ed700463a45a0137bf310114de3f
  | 7, 1 => 0xfecddf3bfdfd1678f910d293f377d9c8f2142e80f1bc043df1578a7ef0e2ae38f01d488ee9e002d0e50303b5d8f9b3e0ca4a2773ca2b3024c6e1b535c2f5591dc176c26ebb163aebba95a499b7750becb3d6b0d5b1c59d02ae89edfeadb1ba19ad2d25c6abe7c392ab05adefaa5a5661
  | 8, 0 => 0xef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a389629d1cc8ed5037677c76deb63fab46e4900c2cb45cf79b544996c483b20f4e134e3af2317d70c30
  | 9, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaa0aaa0aaa0aaa0aa80aa80aa80aa8000000001555555540000000155555556aaaaaaaaaaaaaaa800000000000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555000000000000000055555555
  | 0, 1 => 0xaaaaaaaaaaaaaaaa888888888888888844444444404040404444444440404040888888888888888888888888888888885050505050505050505050505050505aaaaaaaa00000000aaaaaaaa00000001111111110101010111111111010101000002aaa80002aaa80002aaa80002aaad5550000555555555555000055550000
  | 0, 2 => 0x22222222222200002222222222220001111111111111111101010101010101000000000000000002aaaaaaaaaaaaaaad5555555444444445555555544444444aaaa888800000000aaaa88880000000111111111111155551111111111115556aaaa2222aaaa2222aaaa2222aaaa22255555555555555555555000055550000
  | 0, 3 => 0xaaaaaaaaaaaaaaaaaaaaaaaa0000000155555554000000015554000000000002aaaaaaaaaaaaaaa800000002aaaaaaa80000000555555550000000000000000a0a0a0a0a0a0a0a0808080808080808111111111111000011111111111100000000000000000000000000002aaaaaaad5555555000000000000000000000000
  | 0, 4 => 0xaaaaaaaaaaaaaaaaaaaa8888aaaa888955540001555555555554000155555556a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a55555555555500005555555555550000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a00000000000000001555555540000000222222222aaaaaaaa22222222222222244444444454545454444444445454545
  | 0, 5 => 0xaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a155555555555555554141414141414142aaaaaaaaaaaa2222aaaaaaaaaaaa22255555555555555555555555550505050aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a11111111155555555111111115555555682828282aaaaaaaa82828282aaaaaaa80000000050505050000000005050505
  | 0, 6 => 0xaaaa000000000000aaaa00000000444444440000000044444446aaaaa2a2aaaaa2a2aaaaa2a2aaaaa2a55555555545454545555555554545454aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000000000015554000155540000888800008888000088880000888d5555555555555555555555544444444
  | 0, 7 => 0x2aaaaaaaaaaa80002aaa80002aaa800055555555555550505555555555555050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10704615440c20405
  | 6, 0, 0 => 0x10309a1856543081246610308165862c40c25c562c309624565440c234662c334c24565440c1306651310308562c40c248562d140308f62c40c238560c234918560c130918562c308a24562030811856
  | 6, 0, 1 => 0x10309618561030a1185610334c185654b0c234962c40c280567c3081258654b0c130967c4783081610308175c610305b185610308a1856
  | 7, 0, 0 => 0x5440c204615e610308118570152c3081258b4040c234572c394204915cb4040c1305750b0c204915c40c204615875642c40c205df2c308124572d310308115df2d010308170152c40c2358b8c40c234572e210308115c07c40c20586
  | 7, 0, 1 => 0xb0b10308115eb2c40c234572c40c2a8115df2c40c20587003081246158b4440c130572e340308115e410308118572c40e908115cb103081a0570040c234615952e2103081710308f04615c010304c18562e710308115d42d11030857
  | 7, 0, 2 => 0x2c40c205d15cbbc40c204572d140308115cb0c204915872c40c234615c02c40cd30562c40c130615c40ee081185754b8c40c205ed2c40c204572c478308115c40c204615c7acb0c204915d550b103081755f2c40c205eb7c40c20457
  | 7, 0, 3 => 0x8c40c204615cb0c23c1245710394204615cb103081c4572c308124615c02c304c24562d010308f05c40e9081185754b0c204915d4103081185790b10308d15d52d010308177c40c204615f02c40c2045790b10304c15eb2e31030457
  | 7, 0, 4 => 0x56b2c40c205cb103081dc574040c204615d52d110308172e610308115cb4440c23c572c40c207615c40c2a8118572f510308115f42c40c20457ccb10308115c02c308d24562c40c205915c05440c20466acb10308a15cb103081c857
  | 7, 0, 5 => 0x54b10308119c054b10304c6ac40c204615df2c40c234572c3b8204915d1103081185790b10309a15c40c205d185750b10304c15df2c40c130572f910308115f82c40c20457
  | 8, 0, 0 => 0xb10308d158b10308f04572c40c204615c02c40c1305654b10308115cb1030811587acb10308115cb4440c204570040c2046158b4040c204570152c40c2058b8c40c204572c40e508115d42c40c204577cb10308115cb103b820457
  | 8, 0, 1 => 0xb0c204915a42c40c20457
  | 9, 0, 0 => 0x2c40c20456
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 46
  | 9 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fff83ff801fffffffffe0000000003f0001ff0000000000003ffc0000781e0fc0f0e381e0738e3bc00001ffffff
  | 0, 1 => 0xfffe1e0738e3bc00787e01c01f1c7e1f8c71c7fff87e1f03f0f001ff800000000007800e00ef03fff803fffc3ff801ff0000
  | 0, 2 => 0xf1c1e1f8c000038e00000e00e0001ffffffffff8e7fe1ce38e00001e000000038f8781cffff0ff81e7ff8e3bfff801ff0000
  | 0, 3 => 0xffffff8000003c00000000000fffe007fffffc3ff80000000000000000380383800781c00000000007ffffffc00000000000
  | 0, 4 => 0xfffe1e7ff8e383ff801ffffff0e39fe7f3fe3fff07ffff00000fc1e07fff03c0007fe0000000ffe1e0738e383ff8781fe3fe
  | 0, 5 => 0xffffe07fff03fffff81e0fc0ffff9fffff8e3bffffffe0fc0ff001fff83f03c3ff879ffffff0fffe07fffffc3ff8001f03f0
  | 0, 6 => 0x3e00003fffc071801e31c710ff9fe7fffe3ff8e7fffcff8fffffffffc00000007fe00fffff007e180071c7fffffe1ce38e
  | 0, 7 => 0xffc0007fc0003ff07fffffc0f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x66df66db7fffc1b78016db6dbffff1040249263f0225ff2492449444927ffc0892f89e4fc0f1e383e0f38e3be484406d2492
  | 0, 1 => 0xffff3e4f3cf3f850f07c21c21e1c7c1f0c71c776d0761b03f0f921ffa49249068a0f834e10e703f768036db63f7a25ffb6db
  | 0, 2 => 0xe1c1c1f0c30c078e0c824e20e0000efbfdb6dbfce7febeebae9920bf249041078f8f83cf3cf9ff8bf7ff9e7bfffe65ffb6db
  | 0, 3 => 0xffffffe4b6db7e48664920000ffff105b6db6c1b7801009249224b22493c03c7880f83c61860000001b4924be48440000000
  | 0, 4 => 0xffffbf7ffdf7e3f7a25ffb6db3e7bfe7f3fe3fff87ffff6db6afcbeb7fff27c0003be9249241efe3e4f3cf3c7af0f83de3de
  | 0, 5 => 0xfffffb7fffb7fffffc9e4fe4ffff9fffffbefbfffffff6ff6ffb6bfffdbf4bc7bf8f97df7df26dfe27b7fb7c1250000902d0
  | 0, 6 => 0x1e000024924031801411451bffbff7fffe7ffdeffffeffafffffffffffffc00019a0049246007408006187ffffffbefbef
  | 0, 7 => 0xffe1997fc924bffaffffffdbf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 58 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 58 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 58 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 58 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | 6 => 115
  | 7 => 341
  | 8 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbbdb6bb9797001145ef97ddf09b43274
  | 6, 0 => 0x839dc3bc805a77637b91c5f277c76deb7732c06974b56672741af8a271c0aa726e92ae206e8a02336de46d6d6ceb20ef6b548a8d6b1d8f7a671664e864d13ed85fe8ce475e44b1345ddc9eee5d66dc2f5cfdafe35b19a8c059c89ae159c1fddb592b7d4e4f17640c4ccb1ad24900c2cb483a4f9c44982bbc4334d93e431e97c841bde4843e29456d39da2f82382652e536be057331f0808c313240af3122232730be81012ee10ead2aa213f629d6956927f0bd0d275e830d25ff5e982205a5bc208325b81f77e8301d1b42351c7d5b3a1a37c54b1973a47c17db36e514e06d2413f4a3541361871f12e584420ec4e1a4095fa7c5090455da0726689d050d18b6
  | 6, 1 => 0xf76ec4ddf44ef174ef1d8f74ee93c946edb6b01aea419174e736a0e9e41ed922df4aed9adf34ef5eddd9ade9db10db95da3daabad9dd1794d73eefd0d5b316a2d574f949d37497c9ca1e28e5c9dcc0d1c8227265c6aa87d2c3a137debfa908e4bf907125bcaf8ebebc91411dba74b951b74a0f86b61131ecb2f6880cb2f5a52ab0b08befac4a3075a946a215a8fa9763a6373036a3e7797aa2f1ce8ba2e1a3c29f2a828b9ad3dc9b995bc74598059602966a468a93d37cc3935ac6809209863c8de8e39e8a3ba5cb84dd2c7a
  | 7, 0 => 0x33c4c5c032c97cc8314a0710311f799e2fff5b602f2285752bf13c5f2abb2ef22a5c44e629d2ccb629bc494728dd5a3c264e529725ce1c6225aae48e248427222324558d21f19976215748bd2142b78b20b6c2f520b37279203af5be200c9c051d3d21e41d255e2c1b0571cd1a88367118d2a06418aac52b1859c27e1852fa801728375315acb30314e06d24143976d712c0e350123974e01021eb090ecb19330dca56e40c47b3f60c4005c009ec042b09c265dc0907577608f8bf850781c491071d21b106e7d31d069e5fbf05e3d82c04f2e5a004d12f0d032d96ed02835bf0027dc1cd0216094901f0010901c528e901c1bd2e019c8785018c630501407028
  | 7, 1 => 0x6156731161172d576100550860b05f565e70e4da5e5558a65de930955d9d2ae75d49b1635d398ce35d33b3275c0da6605bf019505bd7b8c25ba85c405afcd4aa5a127f7659cb3a3559c88df75935d57358a9a9fa57d034a0540553ef53b1da6b53a1b5eb53787f9052cdd72251b0da7850f4d74b5081da9d4e7274734d692e1b4d2160bd4c7350274c5a6c824bfd545c4bf761d74b2625794acd833e4ac202144a7dafd04a1c7718499a879c49224acd46ea03a5457bc461454d151e447b4e504353bff2416441e74139701340cb6bbe407e18383ffaa2fb3f9ec7c03e37d6be3dcc00253c6834f63c273cf53aed81a63ad727443981a7e737dcc7a336f75858
  | 7, 2 => 0x8cf196cb8bea5e268a6f07608935535e88044e2f85f82a9184b86406839627498359bfd3834d6fbf8329b9df82e910058133e82b7d8f16eb7ccd608e7c947bb97c4b94767b416ea17b2117a27a0f381a79b598c77946229278e2848e78b9c1ef7829dace767c59ef752075a774f6c62074da41bc74ab5cc8749e6ddf7413c03e736c9ba3728df882726ac53d72174bb970daa3bd6f5caf6c6e4464dd6e26a1ff6d735e8e6caa68ac6c928d0f6c35a5216bf9df746bc28894691225c66907988e6800646467ed2f9e656f8fba653fcf45653b719e64eceb3f64cb427864ae2a9864ac8de563fd964463d7ceae63cf378262dbf2dc628b70e06268720861e81883
  | 7, 3 => 0xc194e057c0eb7501c00ab3cdbfb70783bf1ea4f5beae75cfbe389abebdc06d85bbed5bdfbab74e72b9965a73b8f16927b862392db797bfb6b6f810d4b6213bcdb61921c9b4e41767b47f2ed0b3a874afb1b367f7b13ed70bb0cf4c3eaffe837baffb2956ae67cb16adf18a16ab2916bbab01914daadb07c4a93fe5bba855a7caa61d5513a5a5dcd8a36518ffa285c887a180fb5fa154a3a29f5ef7b89dceacd39cac26529c6f45449ae903249a3efea1977dc47897485f9596e8fc5295d9faae95d1fce294d0b4fd9364db3e9295e2a2928fe491928a982891b0bc1591a29dfc9111c02f902dfc078fc700288fa76e7e8ec3cc988df4ee5a8d87ea258cf730ee
  | 7, 4 => 0xee8bb2c4ee467ad1ede55015ed7520efebf2c17beb742a06eb69e1c7e7045584e61c313ee5534ed5e4ab3588e3d08fdfe3b7f0e2e2581fd4e1dc530ee07a1317e0379701df5cf050df59dcfade739157de37b252dd795aa0dcb8c313dc23e09edafbbabcda77164fda189698d9e19269d93d6fefd71c52ead6dc58cdd66b36d5d60fd588d53f521ed3d7c4ecd32955e9d2df40cfd2d5dc65d2c5b7e5d01751cacfbbc62acf916973cf097fc5ce25a2d8cd366a88cd201a81ccd35fddcbfa0de6caad8994c98a6392c7c05d65c6e35962c688fd4fc6446f98c6291324c60e059fc4fce27dc4b9451ac397601dc37c6010c3244c6ac2ec6b33c23d42a8c22b865e
  | 7, 5 => 0xffa47019ff1242ddfdf8cedafd01cd80fc4a5fa1facbcd62f9b51f86f995bff5f91d3824f7eaa1ddf63bef3ff57a6be5f50bcaa8f4ebf3e6f4d4b0bff43abf4bf2c8f493f2909d9df277392bf1ed4745f0744a7c
  | 8, 0 => 0xffa47019fb022fcece630649be7047f6a95904f9a6db65159f0900429eb586be9ea5623e91edaff88afe4f4e8a8e20287d931250743552236b3ea211635d6ed160b05f565f448597407e18383e6da2db2faee1db2ebb9d352cdfff6127880699183a16db14e06d24112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x300408001210500300414001210102028810000210200018408001210200028414000000602018810000a1010a038810000210512008810000e101d1340810000e10512038810000e10206028810480620400000010180e20400008404480a2040203881000000050000000c0000000000000080000001
  | 1 => 0x24441400911040004441000511040004841000851040010441000021040030441000d01040034441000061040031441000c910400204410000a104000384100000007
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x81000
  | 6, 0 => 0x48109348e0510d03c738210d08c0c52ca0490c1207185103
  | 6, 1 => 0x31b4d33da29454f00411960214159759500101418d200010
  | 6, 2 => 0x21300058b41651e58038179771454c2100c67446c435c2c4
  | 6, 3 => 0x14130d160f29a06039125b64d15f
  | 7, 0 => 0x472640842410e58548415018a45808c401e58086200c843
  | 7, 1 => 0x7aa381aadb2b0ea00086810026a4290629818e89c00e2983
  | 7, 2 => 0x103b405849c4c30252662b6f9ee0618a6001044494b54044
  | 7, 3 => 0xbf0b6a9e686a6aa049026b40b1e0001d79999a4589c5a880
  | 7, 4 => 0x1edc015ac5ab0090c202704012aa988ae5e9589adc70e941
  | 7, 5 => 0x2d861a415a25961048040c494484c5a28961093a3026621
  | 7, 6 => 0xaa03105a1b44101016b40001a1c7102440d002d84192ec12
  | 7, 7 => 0x100b65b5e4a2b2ba848c1001003bc37a98660441009ed02d
  | 7, 8 => 0x12206d118b660211219831008440095a19980ed424101590
  | 7, 9 => 0x6d84e5aa880aa61c31c998e0000c126d017b64c17a21256
  | 7, 10 => 0x266aea83100103bc365c50c856722a80
  | 8, 0 => 0x4244009249049049104249240001240009249249
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 2 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 4 => checkCutEntry dom_118 roots_118 8 s ws hint
  | 5 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 6 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 7 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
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
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 27 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 27 → Z 6 i = true := (range_split z6_0 z6_16)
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
private theorem z7_80 : ∀ i, 80 ≤ i → i < 92 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 80 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 92 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 18 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 18 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 10 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 10 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(1, 65), (3, 35), (3, 67), (4, 68), (5, 69), (6, 22), (6, 38), (6, 70), (7, 23), (7, 39), (7, 71), (8, 24), (8, 40), (8, 72), (9, 25), (9, 41), (9, 73), (10, 26), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 24), (16, 48), (17, 25), (17, 49), (17, 81), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (19, 83), (20, 22), (20, 28), (20, 52), (20, 84), (21, 23), (21, 29), (21, 53), (21, 85), (32, 40), (32, 48), (33, 35), (33, 41), (33, 49), (33, 97), (34, 35), (34, 38), (34, 42), (34, 50), (34, 98), (36, 38), (36, 44), (36, 52), (36, 100), (37, 39), (37, 45), (37, 53), (37, 101), (64, 65), (64, 68), (64, 72), (66, 67), (66, 70), (66, 74), (66, 98), (80, 81), (80, 84), (80, 88), (80, 112), (82, 83), (82, 86), (82, 90), (82, 114), (96, 97), (96, 98), (96, 100), (96, 104), (96, 112)]
def r1sG : List Nat := [1, 3, 3, 4, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 21, 21, 21, 21, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34, 34, 36, 36, 36, 36, 37, 37, 37, 37, 64, 64, 64, 66, 66, 66, 66, 80, 80, 80, 80, 82, 82, 82, 82, 96, 96, 96, 96, 96]
def r2sG : List Nat := [65, 35, 67, 68, 69, 22, 38, 70, 23, 39, 71, 24, 40, 72, 25, 41, 73, 26, 42, 74, 27, 43, 75, 28, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 24, 48, 25, 49, 81, 22, 26, 50, 23, 27, 51, 83, 22, 28, 52, 84, 23, 29, 53, 85, 40, 48, 35, 41, 49, 97, 35, 38, 42, 50, 98, 38, 44, 52, 100, 39, 45, 53, 101, 65, 68, 72, 67, 70, 74, 98, 81, 84, 88, 112, 83, 86, 90, 114, 97, 98, 100, 104, 112]
def mpG : Nat := 0x3fffffffffffffffffffffff
def pool6G : List Nat := [90250468016452, 37543926186275, 20955718627352, 40738085870120, 90242134713153, 23172965753366, 20955718365206, 37466379726883, 40746676656168, 105699768222050, 22042396141848, 90319444124481, 90224701020232, 40763888381987, 90225991755800, 23146152471064]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 2
  | 5 => 12
  | 6 => 66
  | 7 => 266
  | 8 => 602
  | 9 => 213
  | 10 => 20
  | 11 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d7e8b2d01e6876a
  | 5, 0 => 0xc4e38f65c2dcfb5ab1f9ea01b0903dbfaa7e73629c47b89e988a022469bfc20462df43415fb296e337dfbc610e2703b0
  | 6, 0 => 0xfbbf4a31fb3c5000fb3b792efa13c817f982bdfbf638235ff4decb6ee1f78200dc9358e4d520124dd4f28eafd0648fc9d052b788d01cbc7ec0ab52bab9a326adb677f203a88834e4a530bf9b9ffe5c3298ac0fe99509dbc0937383208d717d4f86b97e3c83703fb1835e67707f1558ba7e9db00372321924689bc2e96888245465416aef5fec5c0c5f44c0995d3e2c8e59b568b2585fceba5525576a5473a5df4f3e0b7b4c5b1b354af16ef34578854c44dfa496410dd5f83f87e5e5383cc3d332eb33582efd037f2d6269cf2236fd64216bf38d215a1b4c1d110c961ba772d11632705012f2a5d809bf40e307c7291207b550d10420f33803df4c0300bf5774
  | 6, 1 => 0xfd407475fc911a55
  | 7, 0 => 0x40d26e193f8cc6313ec10ae43dc6bea33d77f9073caa7fae3c3c0f863b9d3afe3b9b83bf38e0fd29377dac0d3701c37135d7ab2c358b7df831fde45f3176f96e307d7e7c2f7af9172e4551832e08b56c2de8cbf72dd4b4542d1e09422aa31d5a2a68d92729d305ee289f5200260f193e25fa142c25e8260b25938f98241a7f57213c230020420f2a1c22b5721b1ebe351afd24b9198d4cbd18ade68617804052176f362616ec7f0616daa6c516137b991588b13d14ae9a54148b0879101ec9b50fd92ea10fa9f5770dcabbc70db8e3860bb785300b19f10d0a06962f09edfe09098f4acd084b2f9404bbeb14049cac280487087602df2ac4008bcbb8001bb506
  | 7, 1 => 0x7fc93f177f3803067f262ac57ec672d37c01fe2e7add1c0f79bc33b478f6c6df789afcba7838fb4a769f0d1c76220cda74b66ed1744aa86c742bc60972ebd01372e03aef7150a18f7042ab1e6f4f9b926f2062686ab953e76aae935a6a8bd04968cc3dd067035ce766c037386678cd5265e68ee865b5fe186398fbd3625d33b36128f497607ccff55e529d585df12b4c5b0c83ee5a921c435a77389459870d6c593b707457b72f44562f000455b0d8d654fd258f54f9369b540432d850bc7e475046a1674f1d1d7e4d4a72e54c11339d4c001e1d4ba2aeda4af4e9b949f43158498b256a48e6e8d547ad7fe74699bc4645870b9d455dd2c541c31ffa41028b93
  | 7, 2 => 0xb3b48750b36b7bbab359a379b2b14bbfb2aa4e30b27009fdb23fb558b1c02771b09415a4af7e42afaf23b226aeb1c4cead53d70cad1454c0ac0ba954ab648d92ab2e8333a9e4aa83a8e94b77a8cc9cf1a8c7d4e2a74bb35fa734995ea66ddd73a601eee7a4fd788ea4f22e05a4e1d9b4a1ee059aa147c1efa0f8fc53a07d84589f58827d9f1e3e4a9eba4d889c9f672d9beeb53e9b2088a899c6b13f99b4d8fe98e4a6d4985d2a0297fed7e196207b65950cfa5393e3ef2f93beb60692bedfa1922a5bef92060b329001f5868f3ffca28ef76b2a8e5ad4bf8d1f712c8cdb9e198c7d2f3c8c3cf7678b8246288b44de6b8b2e794887c3626b832df907806cea53
  | 7, 3 => 0xf7702c46f740f31cf73fb952f6c812f4f638e9e8f2c0ffeef287999bf106685fec95de1deb172099ea0ce779e99f3cafe762a998e724df97e6aefc53e6732e0ce3f030c5e2024325e1dccf79e072d6eedfde8090df4548b4de50faa1dd9ab7cddc40dd8fdb786b1fda70ecb9da40b172d9e91719d937b190d7d757c8d78795f1d7288228d6a71792d66cd35fd6613e3bd4d98021d4304dafd256a7e0d240b5b8cfc1de9bcd246f2dcbe47fd3c7c30ce8c50dd367c405e489c1d3a0a4c19b3d1dbdf83be0bdae3ba2bd6d9318bcb293f8bcaa4465bc8e515cbb623642baa00935b8b1dd65b80f6e47b7fd9606b7d03efeb7bb7f68b795facbb724a344b60c4971
  | 7, 4 => 0xfedc3067fced10ddfc42346efc1da273fc18c077fc138d92fadaac89fa87ac81f962e014f9128f22
  | 8, 0 => 0x1d03bba91bdd45d11b6223891b5e108d1adfdf591ac1f5f119dc352c18ded13b18aa5bb2189dec8217bd26eb14adc907148f7533147b640e145ff956145fb46d1425703a1407855c1399eb75135aad8512a578e812893309117f81a41110dcbf10e157da10cf47f710765da9103c19760feece360f6fb1d50f0ad3720e9ae28d0e65ffef0e076bdd0d297a2b0c5f27920c384eb60bc224ad0b86b4f50b4e3eea0b25606c0ae5c21d0a95dfb00a4fb06b0a23dc70098f4acd0983b5a908d4cde0089e9549085dbe6507968c15078fc78806cc08560407b6ec035ef12e03428b2302c61e3b02beadd4026100ef0236905501520e14013b14de00aa0da1005e8839
  | 8, 1 => 0x375a4a8d372f2ce93681689c366e7ae23601a23235f7e46c35ead06134fb564f34c5555e341b1e5932a1e6ea32065f48315b4f9030fda2ab30c255ef307d7e7c2fc230b62f3605002ece0d3e2ea2529b2e89143c2e202e892df66b9c2dd8a3b32dbc27692d20c9a52d2010d52cde318d2b244c1f2b1fd4852b158ab22a6230c029fa6ed129d6b46328a985ec285801d8270f125c26e8267a26c85f712604191425e3775c258d75272524f85a250f92cb24f3d7f824bbb5d324b4e1a824a7b26523a83bf42385eaf723731e1522ff32aa22cef081220288e021958668211645ad210797a420ec1bf6209599e9200be5ed1fca25501ecb5e7b1e9c7ba21db58012
  | 8, 2 => 0x5038fb2a502633174dd5efd54ce7ac624cb52f924cafc42b4ba127a34b9b40d94b8f85844b3d93f44b26bed14b238b544af238c84ae3e16d4a6f63944a0ef67449fd1e3349c59743494dc8ea491384b748c49ed048471d1648123a7847d8f6f247b517e2478270c4475f6bbe4747e7a8468eb2214682fc0846671d7845c91b5f4579b3684566f7a545553f88454129cf44dec48144cc3fc9446c96e9443322724418a4f443d2189d42686c5b4224720c41bc4b334129e34b410bf54440fdcf2c40b3dcd7407842df406118d53fce0d1d3f535f393ecaa0a33e6f05db3e0c67653da32bc63d7cb2723cc355883c41bf1d3943550a3936bcd23841461d37da0958
  | 8, 3 => 0x6e66c5696e59facb6df680d76d672a106cf2899a6c22a3816b63bd8b6ad3a1626a7e27176a7cc1fb69726d21694db2fc68fa229a6843cf0367cc18b66755c1ed675007fe6659fa0d65a7ae4f65344fff6397f80b62bdb0c76287fa8d62836c9461d36afe617ece35617dc16d6119c05260de9ed7608702c2607451185faf8eae5f9d092a5f447db95d7a29cb5d5c4e825cfac3685c547fbd5bc1c96e5b49cb1e5af313145abdc3fc59f0bc1459e7a0b159c29515597d785c595dd720593190ac592ef20658d734b158bb09fb57520b2b57028bc5551d7c9e54d01cae5467d90753917d7a5376a9555332bc7e527dd90651bef3105123d96f50d7f780507b25e4
  | 8, 4 => 0x869920c386577b1385838c2c847892e48415397f839a4ff88338ba72831b992283043484828acb0181c89df480f090b080b06233808e407e807e04957f6095c67ed5b37a7ebe636a7e82c5c37d16a8c67d10f5727c50e0867c29f9e27c0c6fa67c0960437ba631857b3eaaf57ad78f507a2bcd3d79dbb7a379cb05a479bc33b4798751167934d5257933c05978804a3378422360782ecc53780f2b17779b84bf777b15857763f1237762fbb67761408c7744311575deee1275bbacd875918c3074ae3a0a7491e00b74628e777401cb5273846786732ad8e072efddde72b6ed75722b9770721be5d971ed597d70f1000c70eb488d7057c4cb6f68f86d6f0d0914
  | 8, 5 => 0xa7c1c2cca75734e3a7559b65a7282ffda6e74b44a6826e2da369724ea347fe37a2ac3dfaa29fda50a2785a2d9fa9bb3a9e3f654b9e11e9bd9c5e4c229b5f65ce9a6a27cf9a552cae9a204a10987c599b9764224c970202f396ffa27396e1b79596bb7341968690a3957fab2194f5e26c94e2f4b294904209947c59cb946b037a942ae363936fd01f932c1b9192c9006f9286527792838cec924c0e4492141fc491f0321091dc2cd791db760891a131d5915166959113a2ba90e19e1690623ee28f47bffc8eec990a8e2871238d096de08ce2703d8cda34b68c8de0c28c6cb7898c6acdad8baebb328b9c89898a43f45b895177728907737f881f9cfd86ede7be
  | 8, 6 => 0xc2b74adcc251a4d5c20c71dbc1f1b7d1c1c8fd15c1202ea8c0e6999ec0ae9071c02738a8befb7c92becc4368bd75e0d5bd71bf60bd6bda2bbc29eaedbbda2ef5bbbd3ac5bb9a0349bb623642bb217e61baa00935ba2a3f1eb9fd6379b8865fa9b8177c6eb6bcc766b66da00ab6320f16b5f32417b5eb7f86b5a7c2bdb57a3f1fb55a43e3b46f9de2b3b0b7ecb39566f1b2212416b0fb3805b0f252d6b0c573bbb0a46ceeb09659a2b0336ce0afd64a4aaf4c7150af24759caeef92feadfe7e58acd9c51aac918f61ac6dcaeaac65e7a8ac5bd2c7ab353e7aab29a962ab026b56aa866891aa857324aa03ff54a9a876dfa894094ea867a760a7ed9a35a7deb5cf
  | 8, 7 => 0xdd18cac5dcf73f93dc40dd8fdc1d2e22dbef145fdbb166eadb7915f2db4a9635da8b82ecda8b6419da6f13f3d9fbaf26d94c0920d918dfdad8c7dcd9d81152dbd7e391c3d7c763f3d759b0a0d66bafb3d650db8ed5ceb568d46d501ad430d68fd43026a8d41b73c1d4176f51d40ff112d3757ad8d30213c0d290eebcd240b5b8d1a20461d13a867dd0149a6ccfc1de9bcfa3a6cdcf13a3b0cea01047ce24abebce0f3a6ecb30362ecb214f4fca906d7fca3b241dc9dafd59c9178ac1c9162a75c8507ad3c718fb57c6df79e8c6ad0127c69c610cc681e38ec63659dcc61e73d1c5cac6eec4c3a943c428a24fc38e0f10c3820d91c3527518c3246cf4c2d8d97c
  | 8, 8 => 0xf5b0c56cf5896f04f5741c43f5563165f52709b6f4f61812f4a9598ef494a606f36f06f3f2e17a9ff2c8c348f1e997d2f140f7a2f13fcce2f11ab34ef0900a86f0107a2eeff5a609efd21aabef5617e6ef347e6aee5299e4ee321787ed8b5b9eed51643eed2cadd3ec27e535ebe13a9eebb09d95eb9f55bceb728879ea54ec89ea46f153e9d2a346e9b964e7e9a70009e931c678e8e5381ee83b991fe7538bcde7261b4ae5d3c32de592816be4b65f18e491372ce47c1ae5e3d9d697e39a6279e24cc528e2462994e203c90fe197cedfe0bdc5d2e051a551e02ea024e019f9addf8d72f2df68df9edf1b4294de50faa1ddcd454dddacd089dd828697dd3d3700
  | 8, 9 => 0xffd72839ff311466fdcc968bfd98bd06fcfd74c7fc5978d2fc120eecfbab95d0fba8938afb5eea13faecf945faa06856fa62bae1fa3c768df9323d6df8d37c71f878557ff7fd5d17f7a6133bf701856af6f0d36bf6ad1eddf6985d20f68c400ef5ea6608f5cae75a
  | 9, 0 => 0x4129e34b405751c5404bf199402b00353f5b22933e89d54b3e70b6583e1db4ca3b8d1b9e394fb8b4366502913380ffa731df732030f8a76830ef0df92fa4cdee2ecb0af82e8161812dc2dfc42d85324f2d5eedfb2d5c597a2d32151f2c54b4db2c1fd23d2b1fd4852a23fcd82a134ad929cf964b28d33cda27b71d742603f20d25eb3ab62485daa4247054db244a9f0e22800a9a214de56120e76f152073dbac1cf51ab41526407d13e03d4013ab5aa213741cbf12afea60118e5e7910cf47f7105fae6e0fed338f0f6354fd0e5596ce0dadfa5a0c1163090bfe0a830b66869a0b0609310a311e9e099b0cec02c61e3b0207384501203cb50085bda400784d73
  | 9, 1 => 0x86b3f4e8869920c384666be080f8674380761e00805cdfa1800a23d07eb1fcf27cb2bb1c7c35fc257b6994847b66e2947b34b1e67a7d515178e4da7278bbf1df789c2ad67761408c76f5200b759d1f7e73d6544573a171a7739aba4d72f0848b72cfc40771d394d5709f29e06c077a0e6b5c9d9f6990f2506633c4bb639ff5ea62e4a82461c4ca0961437d3a610e9a9c60de9ed75f4e23435e8b1fd65e46c38d5e11e0ef5d220a4f5cf92bd15cd9d4965a3189ca5974a30358afec95581c4e6f5726bd8c5677e95651b28847511cac5648c49ed0479eb2bf4747e7a84729fcca47007dc2467d24f345c7f0564575963844a1f91243a0521e431145a441a5e610
  | 9, 2 => 0xdb1011a3dacb3bb8d7575791d64c5e49d5933683d56e1b5dd3269f42d134612bd029e595cee4c0d7cdfdc547cb9ed109c816dc4bc8056c20c665ab70c4fea445c4c3a943c3005f78c289f395c26c49e6c1c7c6d9c003a5cbbca76cc7b8a6039ab8585e71b7d1bc2ab7683c53b4a5a064b3a73663b1835a13adac1f9daba72f48ab5143c1ab31a285aae29b29aaab0016a8e6df08a84abd58a7b45779a6132c8fa53e5d47a1893cd7a021173a9e7fec509e37d6e39d74f3089c96b01c9c702a6a9a1ae87b99e605dd9856c76d943c37c093c5d466924c0e449087ed368fd5b8278f76f72b8e158a828e1197198cad7f948bf9ac1f8a91868288f05b9887ccc0a2
  | 9, 3 => 0xfcfd74c7fbd7cab9fa497c82fa3b72c5f8213c27f5d3b31ff1d22cccf0ba74d0ef5bd6afed4cb68ce6c9add1e6b6c017e5439b84e50eb8e6e3df483adffc3c88df7e4a35deea97d0dd74c14ddd2676c2dcc9e4de
  | 10, 0 => 0xf98822def7e6f7f4f4ea3e47dec9a6b6ddcd7784cd3d5fe9cd087d4bc56e85b2c2f82f95b398956eaa83b7faaa179779904481bd7be7163e3f2081f130be63352efa422719d93785120d0f3e0a79ceff
  | 11, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffff0000ffffffffffff0000ffffffccffccff00ffffffccffccff00000000330033ffff000000330033ffffffffffffffffffff00000000000000000000000000000000fffffffffffffffffffffff0fff0fff0fffffff0fff0fff0ffffffccffcc0000ffffffccffcc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffff000000000000ffffffffffccffff0000ffffffccffff0000cccccccccccccccccccccccccccccccc00000033003300330000003300330033ffffffccffccffccffffffccffccffccffffffff00000000ffffffff00000000ffffff00ff00ff00ffffff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 2 => 0xccccccccccccffffccccccccccccffffffffffaaffaaffaaffffffaaffaaffaa33333333333333333333333333333333000000ff00ff00ff000000ff00ff00ffff00ff00ff00ff00ff00ff00ff00ff00ffff0000ffff00000000ffff0000ffff00000000ffffffff00000000ffffffffffffffffffffffffffffff00ff00ff00
  | 0, 3 => 0xffffffccff00ff00ffffff00ff00ff00ffffffff0000000000000000ffffffffffff0000ffff0000ffff0000ffff0000cccccccc33333333cccccccc33333333cccccccccccccccccccccccccccc0000cccccccccccc0000cccccccccccc0000ffffccccccccffffffffccccccccffffffff00000000ffffffff00000000ffff
  | 0, 4 => 0xffff0000ffff0000ffff0000ffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffff33ff33ff33ffffff33ff33ff33ffffffffffffffffffff0000ffff0000cccc3333cccc3333cccc3333cccc333333333333333300003333333333330000ffffffcc00000000ffffffcc00000000ffffffffffffccccffffffffffff0000
  | 0, 5 => 0xcccc0000cccc0000cccc0000cccc0000ffffffffffffffffffffffffffff0000ffffffffffff00000000000000000000ffffffffffffccccffffffffffffcccc333333333333ffff333333333333ffffffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000cccccccccccccccc3333333333333333
  | 0, 6 => 0xaaaaaaaaaaaaaaaaaaaabbbbaaaabbbb00000000000000003333333333333333ffffccccffffcccc0000000000000000ffffffff00000000ffff000000000000000000000000000000000000ffffffff00003333000033330000ffff0000ffffffffffffffffffffffffffff00000000ffffcccc00000000ffffcccc00000000
  | 0, 7 => 0xffffffffffffffffcccc0000cccc000000003333000033330000333300003333ffff000000000000ffff000000000000ffffccccccccccccffffccccccccccccffffccccffffccccffff0000ffff000000000000000000000000ffff0000fffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffff0000ffffffffffff0000ffff0000
  | 0, 8 => 0x3333333300000000333333330000000033333333ffffffff3333333333333333ffff0000ffff00000000000000000000ffff0000ffff0000ffff000000000000ffffffff000000000000000000000000ffffffffffffffffffffccccccccccccffffcccccccccccc0000000000000000ffff000000000000ffffffffffffffff
  | 0, 9 => 0xccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccf0f0f0f0f0f0f0f0f0f0f0f0f3f3f3f3aaaaaaaaaaaaaaaaffffaaaaffffaaaaffff0000cccc0000ffff0000cccc0000cccccccc00000000cccccccc00000000ffffffffccccccccffffffffccccccccffffffff33330000ffffffff33330000
  | 0, 10 => 0xfffffcfcf0f0f0f0fffff0f0f0f0f0f000003333333333330000333333333333ffff3333ffff0000ffff3333ffff000033330000333300003333000033330000ffffffffffffffffffffffffccccccccf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000ffffffff0000000000000000
  | 0, 11 => 0xffffffffccccccccffff0000cccc000000000000000000000000ffffffffffffffff0000ffff0000cccc0000cccc0000ccccffffccccffff0000ffff0000ffff0000ffff000000000000ffff0000ffff0000000033333333000000003333333300003333000033333333333333333333ffffccccffffccccffffccccffffcccc
  | 0, 12 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbccccccccffffffffccccccccccccccccccccccccffffffff0000000000000000ffffccccffffccccffffcccccccccccc33333333333333333333333333330000ffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaffff
  | 0, 13 => 0xaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbbffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ffff3333ffff33333333333333333333cccccccccccccccccccc0000cccc0000ffffffffffffffffffff000000000000ffffccccffffccccffffcccc000000000000ffffffffffff0000ffff0000ffff
  | 0, 14 => 0xcccccccccccccccccccc000000000000ffffccccccccccccffff000000000000ffffcccc00000000ffff000000000000ffffcccccccc0000ffffcccccccc000000000000ffffffff00000000cccccccc33333333000000003333333333333333f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffccccffff0000ffffccccffff0000
  | 0, 15 => 0xffffccccffffffffffff0000ffff0000ffffeeeeaaaaaaaaffffaaaaaaaaaaaaff00ff00ff00ff00ff00ff00ff00ffff00000000ffffffff00000000ffff0000ffffccccffffccccccccccccccccccccccccccccccccccccccccccccccccffffffffccccffffffffccccccccccccccccf0f0f0f0f0f0f0f0f0f0f3f3f0f0f3f3
  | 1, 0 => 0xccccffffccccccccccccffffcccccccc0000000000000000ffffffff00000000ffffffffffff0000ffffccccffff0000ffffffffffffffff3333000033330000ffff3333ffff3333ffff0000ffff0000ffffffffffffffffffffccccffffcccc0000000000000000ffff0000ffff0000ffff333333333333ffff333333333333
  | 1, 1 => 0xccccccccccccccccffffffffcccccccc33333333333333330000000000000000ffffffffffff0000ffff0000ffff00000000ffff000000000000ffff000000000000ffff0000ffff00000000000000000000000000000000ffffffffffff0000cccc0000ffff0000cccc0000ffff000000000000ffffcccc00000000ffffcccc
  | 1, 2 => 0xffffccccffffcccc0000cccc0000cccc0000cccc0000cccc000000000000ffff0000ffff0000ffffffffffffffffffff00000000ffff0000ffffffff00000000cccccccc000000000000000000000000ccccccccccccccccccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffff
  | 1, 3 => 0xccccccccccccccccffffccccffffcccccccccccccccccccccccccccc00000000ffffffffffffccccffffffffccccccccffff0000ffff0000ffffccccffffcccc33333333333333333333333300000000ffffffffffffffff3333333300000000ffffffff00000000ffffffffffff0000ffffffffcccc0000ffffffffcccc0000
  | 1, 4 => 0xccccffffccccffffccccccccccccccccffff0000ffff3333ffff0000ffff333300000000000033330000000000003333ffffffffffffffffffffcccc000000000000000000000000ffffffffccccccccffffffffffffffff0000000033333333ccccccccccccccccccccffffccccffffffffffffffffccccffffccccffffcccc
  | 1, 5 => 0xffffffffccccccccccccccccccccccccffffffff00000000ffffffffcccccccc0000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000ffff00000000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff0000ffffffff000033330000ffff000033330000ffff00000000000000000000333300003333
  | 1, 6 => 0xffffffffcccccccc000000000000000033333333333333333333000033330000ffff0000ffff0000ffffffffffff0000ffffffffffffffff0000ffff00000000cccccccccccccccc00000000ccccccccffffffffffffffffffffffffcccc0000ffffffffffffffff00000000cccccccccccc0000cccccccccccc0000cccccccc
  | 1, 7 => 0x3333333300000000ffffffff00000000000000000000000033333333ffffffffffffffffcccccccc00000000ffffffffffffffff0000333300003333ffffffff00003333ffffffff000033330000000000000000000000000000ffffffff0000ffffccccffff0000ffffcccc0000ffff0000cccc0000ffff0000cccc
  | 1, 8 => 0xffffffffffffffffffffccccffff0000ffffffffccccccccffffccccccccccccffffffff33333333ffffffff00000000ffffffffffffffff000000000000ffffffffffff0000ccccffffffff0000ccccffffffff00000000ffffffff0000ffffffffffff0000ffffffffffff00000000ffff0000ffff000000000000ffff0000
  | 1, 9 => 0xffff00000000ffffffffffffffffffffffffffffffffffffcccc000000003333ffff000000003333ffffffffffffffffffff0000cccc0000ccccffffffffccccccccffffffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x20005044030201004
  | 5, 0, 0 => 0x20b000f045020e0b0004502010d0004507020100045020b010004503010908005000201000440702000c0450307020b0050a0201000450908000504507020600045
  | 6, 0, 0 => 0x10908000451d130800151e6031d13081c0060709081b0004603071609080d60307080d00146030709081a00602090d000f046191813080004607020b0d00046070908170004607160908150460708001514046070908000c04613080d00121160702100d00046
  | 6, 0, 1 => 0x709082a002960a130800282760b0908000f0460e0b0908000461d13080d261e6020b1d0011046072509080004603070908001560a020b24000460109080d00046070109080004613082300110460b010908000460709080022046020b211d00046201f080d00046
  | 6, 0, 2 => 0x90800150f04607060908000461813081a0004607020900150462c09081a00046070908002b0460a0210240d00613080d00271e60a130800151261609080d0f046080d00140f04609081a000f0461d1308002811613081c00270460702091a00046071610080d046
  | 6, 0, 3 => 0xa021d000c0460a161024080d618130817000460a010908000460007020b00045031813080d006030a020b1d006030a1308230061813080015046090817000f0462e09080d002d6071609081a04607081a00140460309080d000f6070a020b00046030702090d006
  | 6, 0, 4 => 0x3070b09080062e09081a00046
  | 7, 0, 0 => 0xa39130d003a0470a391d132a002970a160924080d0470a24080d00140470a1308002b270473813080015110470a1d13080d370470a13080036272970a1d130800220472413080d001135700030709080d0061d3413080d003370709080d001504713080d00321104731302413080d0072c3013082f00047
  | 7, 0, 1 => 0x1d13080046110472e3413080d00457313413080d0027713080d0027334372e4413080d0043713082f003e110470a421d1308004170a130823003e047070a02090d0004716091d080d110471d080d001411047401d13080d001170a13083f003e0473d13081a000f047031d13080d261170a3c3b130800047
  | 7, 0, 2 => 0x3b13080d0011047031d13084f004e72c3d13081a000470a1d130826150470a09080d000f0470a100924080d0070a093b080d00047073d1308002b0471d1308002b110470a1d134d0d000471d1308003611297034c1d13080d1172c4b13084a00047311d13080d001e7491d13081c00047481d13080047047
  | 7, 0, 3 => 0xa09240800150470a4c1d130815047244413080d00117030a584b1308007030a3c2413080070a573b130d000470a2413080056047030a1d1308170070a551308005404753301d1308000470a13520d0027047000a13080d00126512413080d110470a130800153a4570a02091d00150472413080d0011507
  | 7, 0, 4 => 0x702090d000460709080d00042d71308170027110473d130800150f04713080d005c11047030a02091d0d00713080d005b11047091d08001511047031d13084a005a71d1308005911047030a1d13080d267033c1d1308001170a393b130d000471d13080056110470a13080d003a357074b13084a00047
  | 7, 0, 5 => 0x310a642413080070a1d13080063047030a511d1308157035813082f00117070a0b09080004713080d002762617030a0924080d0070a1d13080d600470a3924130015047310a3c2413080071d13520d00110470a585f1308000471d13080d005e1175813085d00110470a1813080d00047311d13080d26437
  | 7, 0, 6 => 0x30a3924130d0070a13080d67270471813080d000f0470a5113080d3a0470a511d13082a2973d130817000f0470349301d13080072e3d13080d002d7130866002711047301d1308005a0470009080d000f0460709082a0d000471d13082a0011657033d13080d000f703091d080d00117391d13001511047
  | 7, 0, 7 => 0xa3b6a13080d007070a1609080d047070a080d00140470709080d000f04703391d130d00117070a09081a00047030a3c1d13080070a692413080d007000a130823000460a4413080d003a70709080d000429713080d006811047310a0924080d00713084f00274e047310a5813083f007030a1d130800227
  | 7, 0, 8 => 0x2e3d13081a00047034913084a002771d13080d6711047030a0b091d080071d1308006c1104713084a00275a047310a3924130d007001813080d000460a13080d262704731641d130800437000a020b1d000461d13081c005a0470a1d13081c000475813086b0011047030a641d13080070a1308170027047
  | 7, 0, 9 => 0x73d130817000471d13081700110470a1f3b080d000471d6a130800151170a1308660027047071009080d000470a16091d08150470a1d080015140470a13081b00270472c0709080d000470313080015271170a091d08000c0476e130800156d04700070b090800046030a13081a002770a02101d0d00047
  | 7, 0, 10 => 0x1d13080d26110470a741d130800047030a4c1d130815713082a0027112971d13084f00730471d13080072110470a1d13710d000470a1d13080d001e70a0209240d000470a513b13080d0470a020b1d0d00047071813080d000470a704b130800047584b130800110473c24130800110470a1d13080d6f047
  | 7, 0, 11 => 0x709081a00046030a16091d080d7030a1d080d0014713080d003a1145703073d13081a007031d13081a00117070a09080015047000a1d1308002860a1d7613082a00749301308002704702091d0d0011047036e13080d006d7070b09080d000470a13085d003e047207513080d000472e0a09080d00047
  | 7, 0, 12 => 0x924080d0011047311d341308001575813083f00110474c1d13080d110471d13080015334371d13080d001e3373813080d00110471d13086600110470a512413081504700071609080d0460007080d0014046073d13081b000470a13080022270471d13081b00110470a421d130877007030a13082f003e7
  | 7, 0, 13 => 0x1d1308790011047073d130800220471d13080022110473924130d00110470a1d13780d00047311308001527437030a512413080d70a1d130817000470a1d6a1308001570709080d1a0004703070a09080d007030709080d00047493024130800047001d13081c00046511d130815110470a2444130800157
  | 7, 0, 14 => 0xa13080d00123a7073109080d00047030a1d1308005676e13080d007c0470a13086b003e047001d13080d001e60a1d13080d260470a2413080d001271d13087b001104703511d13080d1170a3c1308003a0470a1d13087a000470b21091d08000470a421d1308002970a1d130800155e70a13082a0027357
  | 7, 0, 15 => 0xa09080d003a0470a091d082a0029713081a0027110470a7e3b13080d0471d13082a00113570b091d0800110470a58130823000470a1d7d080d00047310a512413080d700070908001504603073d1308001570a0b092408000471d13080d26334370a25091d0800047641d13080011047030a091d0800157
  | 7, 1, 0 => 0x30a391d1300157074909080d000472e0709080d000471d1308001562617801d13080011047241308001511457073d13082a002970a16101d080d0470a4b1308003e0477f13080d0011047
  | 8, 0, 0 => 0xa091d080d0004298000a241308001527048001d13080d001104358000a1d13080d007c04800490a511d13080d048000a241308001554048006e1d130800151104800031d13080d0015118000a1d13080d003e04800070a1d13081b0004800071d3413080d00048000a822413080d00458000049301d130800047000a1d3413080015048000a13080015273e04800031d8113080d00118
  | 8, 0, 1 => 0xa511d13080d15048001d13080d001133048001d130800155411048000a861d1308001504800073d13080d0004298000a851d13080d0004800491d13084a0027048000313080d002711048000a13080d00362704800030a582413080d008000a1d130800158404800310a243d13080d008001d13080d6b001104800000a1d1308002204700000a3924130d00047000a831d13080015048
  | 8, 0, 2 => 0x1d13080d00110f0480003581d13080d001180053491d13084a00048003b1d13080d00110480000391d130d0011047000a3b7513080d00048001d13080015271104800030a13080d4a00278000a391d132a0d00048000a1d13080d003a04800070a3d13081a00048000a1d13081a0011048001d6a13080d001104800030a13080d0027118002c0a13080d00270480000030a511d13080d7
  | 8, 0, 3 => 0x36e1d13080d00118001d13080d890011048000a1d13080d0062338000a1d13080d008804800030a1d3413080d0080049301d13080d00048000a1d8113080015048000a1d13080d0032048000a1308870d0027048000a3b13080d0032048000a13080015270443800030a701d13080d0080031241d3413080d008002e0a1d130800150480013080d0027110461800073d13080d000f048
  | 8, 0, 4 => 0x1d4b13080d0011048008f0a1d13080d00048000a13080d0027048e8000a1d13080d0022048000a241d13081a0004800030a2413080d0027800070a1d130800220480049241d13084a00048000a391d130d0004298000a8d1d13080015048000a2413080d008c04800310a13080d00278b800038a0a1d13080d008000a130800154727048001d13084f001511048001d130800156211048
  | 8, 0, 5 => 0x1d13080d001194048001d13080d00361104800004913084a002704700030a13080d00273a800241d1308001511048000a13080d93002704800030a13080d92002780000311d1308001543700000a0b091d0800047003113080d00271104800310a582413080d008001d1308910d001104800310a1d13080d26048000a241d13080d00338002c0a5813082f00048000a1d1308900d00048
  | 8, 0, 6 => 0x31d13080d4a0011800000a2413080015457000a1d13084f2f000480000130800152711047000a3013080d002704800032e0a1d13080d008002c073d13080d00048000a1d13080d0095048002c1d13080d0011048000a243413080d00458000a10091d080d00048000a13082a00152704800031d13080d0027118000a1d13080d005a048000a3c1d1308000441800000a13081a0027047
  | 8, 0, 7 => 0x31d13080d0062118002e311d13080d00438000a6e1d13080015048001d13080015110443800000a13080d003204700490a584b13080004800581d130800114e0480003070a1d130800158000a8213080d0027048000a1d13080d0033438000a13082a002796048000a301d13082a0004800310a1d13081b0004800311d3413080d00048001d13080d00110450800003b13080d0011047
  | 8, 0, 8 => 0x3241d13080d00118004913080d002711048002e0a2413080d00458001d13080d3f0011048000a0b091d080d0004800031d13080d00114e8000a3c1d13080056048001d4413080d0011048000a5813082a0027048001d13080015471104800030a3c1d13080004800310a2413080d00278000a971d13080d00048000a1d6a13080d7700800031d13084f0d001180049311d13080d00438
  | 8, 0, 9 => 0x31d13080d920011800030a9c1d13080d00800006e13080d006d047000a1d130800159b048000a1d130800159a0480003990a1d13080d0080003980a1d13080d008000a583013082f00048000a302413080d00048000a13080d1a002704800070a13081a0027048001d13080d0011048e800491d13084a005a048000a1d13080d003304800490a2413080d00458002e0a3d13080d00048
  | 8, 0, 10 => 0xa1d080d001404700241d13080d00116180000073d13081a0004700001d13081a001104700071d13080d001104800000313080d00271170013080d0015271104800070a3d13080015048001d13080015115a048000a13080d00270461800530a1d13089e00048000a1d13080d000f048000a821d13086b0004800030a13082a0d00278009d0a1d13080d0004800070a1d13082a00298
  | 8, 0, 11 => 0x31581d13080d0043800030a6e1d13080d0080013080d0027961104800001d6a13080d0011700530a1d1308001504800000a13082f003e04700310a13080d0027438002e0a1d13081b00048001d13082a001511048002e1d3413080d00048000a1d13080d005e048000a1d6a13082a0d00800030a9f1d13080d00800490a1d1308003e048000a825813082f0004800000a16091d080d047
  | 8, 0, 12 => 0x310a241d13082a0d009005813080d002711048000aa41d13080d0004800a30a1d13080d0004800310a3c1d130800048000a1d13080d00a204800310a8d1d13080d008000a1d1308a10d0004800243d13080d001104800821d13080d0011048000a582413082a00048000a1d130800153e048000a1d13084f0015048000aa01d13080d00048000a1d1308001562048000a821d13082a00298
  | 8, 0, 13 => 0xa1d13081a000f048000aa61d13080d0004800530a581d1308000480003073d13080d00048000a701d13082a0004800581d13082a001104800000a1d13080036297000a1d6a13080d002980031241d13080d00118000a13080015278c04800030a1d13080d00548000a1d13080d00a504800030a091d080d00048000a7013080d0027048000a13082a4a00270480000030a4c1d13080d7
  | 8, 0, 14 => 0xa1d6a13080d005e80003530a1d13080d008000a1308a70d002704800031d13082a0d001180003310a1d13080015800073d13080d1a000480000070a09080d00047001d13080d1a0011048006e13080d002711048000a582413086b000480003070a3d13080d00800071d13081a0011048002c0a1d13080d00048000a1d130800153a04800310a641d130800048000a3413080d0027048
  | 8, 0, 15 => 0x582413080d001104800310a5813082f000480000311d3413080d00700491d4b13084a0004800001d13080d003343700030a1d13080d003e800030a1d13084f0d008000a8613080d0027048000a1d1308870d0004800030a1d13080d00628000a1d13080d00a90480013080d002711048b800000a512413080d047000a588d13080d00048000a1d13080d00a804800311d13080d0027438
  | 8, 1, 0 => 0xaaa1d13080d000480013080d4a00271104800030a13080d00278c800310a091d080d00048000a2413080d0011458000a1308001527048e8002e0a13080d0027048000a1d130800152204800030a391d130d000480000511d13080d1104700490a3c1d13080004800490a1d13087b00048002c0a4b13080d00048000a511d13082a0d0480053311d13080d00438000a702413080d00048
  | 8, 1, 1 => 0xa3c1d1308001504800530a1d13084a00048002c0a1d13081a0004800000a1d13080056047000a691d13080d0004800701d13080d0011048001d13082a4a00110480007313d13080d00048002c491d13084a0004800031d13080d0011338006e2413080d001104800311d13080d0011048001d13080d001104658000a13080d9e002704800030a861d13080015800070a1d1308002b048
  | 8, 1, 2 => 0x3ae0a1d13080d008000a13080d0027ad0480003490a1d13080015800000a091d0800150470013084f0d002711048000a13080d0027ac0480013080d0027621104800030a1d3d13080015800000a1d1308005904700070a3b13080d00048004958301d130800048000a1d130800155a04800030a1d13080d003a800ab0a1d1308001504800070a13080015270480000030a3c1d1308007
  | 8, 1, 3 => 0xa821d13080d00048001d13080d0011b3048002413080d00271104800003113080d002743700b20a1d13080d000480013080d0027114e04800030a1d81130800158001d13080d0011b1048001d13080db00011048000a3813080d0011048000a1d1308660011048000a581d1308af000480000073d13080015047001d13084f2a0011048000a511d13080d04298000a8d13080d0027048
  | 8, 1, 4 => 0x3490a581d130800800490a091d080d0004800030a1308001527048000a3d13080d003a04800038f0a1d13080d008000a1d3d13082a0029800b50a1d13080d00048000a2413080d003a45800310a391d130d00048000a13080d0027b4048000a581d1308005a04800030a1d13080d0047800000a1d13520d00047001d13080015116d04800000a1d13080d005e7000a423c1d130800048
  | 8, 1, 5 => 0xa1d13080047540480003070a13080d0027800030a3c1d13080d008000a1d6a130800150480007493d13080d000480007491d13084a0004800491d13080d0011048000a13080d002704b78000a1d13080d0056048001d1308001511048e8002e073d13080d00048002e1d13080d0011048000a241d13081b000480000030a5813082f007000a1d1308001533048000a1d13080d00b6048
  | 8, 1, 6 => 0xa821d13080d00358000003073d13080d00700073d13080d001504800071d130800151104800480a1d13080015048001d8113080d0011048000a1d130800150f04800030a581d1308001580000030a091d080d007000a091d080d001504800000a391d130015047000a6e13080d00270480013080d00271104438001d13080d9e001104800030a1d13080d005a800310a1d13080d003a8
  | 8, 1, 7 => 0xa1d13080d00ba048000a1d13084a005a04800490a391d130d0004800200a1d13080d0004800200a3b13080d00048000a1d4b13080015048000a1d13087b0011048000a581d13082a0035800031d13080d00116d800030a971d13080d00800b91d13080d0011048001d13080d00961104800381d13080d0011048008d1d13080d0011048000a13080d0027b80480000000709080d00046
  | 8, 1, 8 => 0x31d1308001511048000a1d130800158c04800030a1d6a13080d00800001d13080d006261700002413080d0011457000a551d13080d0004800530a13080d00270480003490a1d13084a00800030a1d13080d00338000a6e2413080d000480013082a0d00271104800030a1d1308001554800bb0a1d13080d0004800310a130800152704800981d13080d0011048000a5813080d003a048
  | 8, 1, 9 => 0xa582413080d00358000a1d13082a003e048000a1d13084f2a0004800311d13080d00334380003071d13080d0011800030a1d13080015118000a13080d00273e048001d13080d001104b7800030a1d13080d000f8002c0a1d13080015048000a13084f0d0027048000a1d13084f005a048000a13080d0027620480000030a391d130d007000a391d130d001504800030a1d13080015278
  | 8, 1, 10 => 0xa5813082f0011048000a1d13080d263304800003813080d0011047001d13080d0011048b800001d13086600110470013080d0027110429800530a1d13080d00b7800310a244413080d008001d13080d001173048000a13080d00274e048008a0a1d13080d00048002c301d13080d00048000a1d13080d00bc048001d130800151104618000a1d130817000f048002e0a1d13080d002d8
  | 8, 1, 11 => 0xa3b3d13080d000480013080d0027110f0480003310a13080d00278000a1d7613080d00048000a1d13082a00112980049311d13084a00048000a1d44130800150480003a30a1d13080d00800030a1d4b13080d008000a13080d00273a048000a1d13082a0027298000a581d13080036048001d13080d005411048000a13080d920027048000a1d130800156d048000a13080dbd0027048
  | 8, 1, 12 => 0xa1d13080d00bf04800311d130800151104800530a1d13082a0029800310a1d6a13080d008000a5813082f003e048000a2413080d003e04800030a1d13080d008c800001d13084f004e047000a13080d0027042d8002e0a1d13080d00048000a1d13080d00be04800030a241d130800158000a3d13080d000f04800490a130800152704800000a1d13080d6704700310a1d13081a00048
  | 8, 1, 13 => 0x30a511d13080d0480007301d13080d00048000a301d1308001504800000a1d6a130800157001d13080d003e11048000a13080d004727048000a1308af0d0027048000a1d13080d00ac04800c20a1d13080d0004800c10a13080d00270480000030a1308001527700030a588113080d00800032c0a1d13080d00800531d13080d0011048001d13080d0011c004800490a1308002796048
  | 8, 1, 14 => 0x13080d00278c1104800c50a1d13080015048001d13080d5d0011048000a243d13080015048000a821d1308001504800030a1d13080d006d8001d13080d00117c048000a1d13080d00c404800030a8613080d0027800000a3c2413080004700490a5813080027048001d1308660d001104800c30a13080d0027048000a1d4b13084a00048000a1d13082a004704800000a1d13081700047
  | 8, 1, 15 => 0x2e0a1d13081a000480003490a13080d0027800001d13087b0011047001d13080d92001104800000a13082a0027297000a581308001527048000a3c1d13082a00048000ac71d13080d00048001d13080dbd001104800030a1d4413080d008000a421d13080d0004800030a1d13080015478000a13080d00275a04800030a581d130892008000ac61d13080d00048000a1d5f13080d00048
  | 8, 2, 0 => 0xa1d13080d00ca04800000a02091d0d0004700491d130800151104800490a1d6a13080d0080003311d13080d0011800031d13080d2f0011800001d13084a005a047000a1d13080015b6048001d3d1308001511048000a13080d0027c904800c80a13080d002704800000a1d13080d2604700310a241d130800158001d13080d003a11048000a1d13080d00b404800003c1d13080011047
  | 8, 2, 1 => 0x70a1d130817000480000031d1308001511700030a301d13080d00800490a5824130800048000a1d6a13080d00158000a13080d002704358001d13080d001188048000a6e13080d000f04800cb0a1d13080d0004800000a13080d003a4570000030a1d13081a00700073d13080d00042d800030a13080d0015278001d13080d0011042d8000003491d13084a00700311d4413080d00438
  | 8, 2, 2 => 0x30a243d13080d00800030a821d13080d00800490a13084a0027048000a13080d002733048002e0a4413080d000480007311d13080d00438000a1d13080d00b8048000a3c2413080d00048001d1308af0d001104800310a1d13080015438000a1308001527048b800310a511d13080d048000a1d1308170d00048000a3c1d13080004298000a13080d6b002704800030a13080d0027968
  | 8, 2, 3 => 0x1d13087b0d0011048000a1d13080d009b048000a13080d00270f04800030a5813080d00278000a1d13080d009a04800000a511d130815047000a3b13080d002704800005813082f001104700490a701d1308000480003861d13080d001180049581d13080011048009d0a1d13087b00048000a582413080015048000a241d13080dbd00800000a0924080d0004700000a5813083f00047
  | 8, 2, 4 => 0xa551d1308001504800001d13082a001129700581d13080015110480000091d080d001104700031d3d13080d0011800030a581d13082a008000a091d082a0d00048001d13080d00115a048000a3b13080d001104800ab1d13080d0011048000713080d002711048003c1d13080d0011048000a421d6a13080d00800310a1d13080d3f0080003b50a1d13080d008000a130800152711048
  | 8, 2, 5 => 0x31301d13080d00048000a1d13080d00cc04800c81d13080d00110480003070a1d13081a00800530a1d13080d0004800003d13080d000f04700073d13082a0d00048001d13084f2f00110480003491d13080d00118001d130800151104458
  | 9, 0, 0 => 0xa3c1d130800047070a1d13080d001104900000a1d13087b00047310a1d13080d9e00049000a1d13080dbd0004849310a1d13080d00049001d13080d0011042982e310a1d13080d00049000a13080d00278c048030a581d13080d00049310a1d3d13080d00049000a1d13080d003e048000a1d13084f0d00048000a1d13080d00620480a82581d13080d000490a1d13080d00116d049
  | 9, 0, 1 => 0x490a581d130800048490a1d3d13080d00049310a581d13080d00049030a1d13080d0011049070a241d13080d00049030a1d13080d0027049000a1d13080d0047048000a1d1308af0d000480000030a1d13080015700490a1d130800150480003310a1d13080d008310a1d13080d001504900030a1d13080d2f008000a1d3d13080015048070a1d13080d4a00049000a1d13080d003a048
  | 9, 0, 2 => 0x3490a1d13080d008000a1d130800150445800000a1d13082a00297000a581d1308001504800000a091d080d000470a1d13080d0011046190a82241d13080d0004900030a1d3d13080d0080a1d3d13080d0015049000a1d13080d005a04800ab0a1d13080d0004800070a13080d0027048000a3c1d13080d00048000a1d13087b0d0004800000a5813082f0004700030a861d13080d008
  | 9, 0, 3 => 0xa1d13080d0033048490a1d13080d0004459000a1d1308001554048310a1d13080d4a00049490a581d13080d00049310a1d13080d001104900030a13080d00270480a1d13080d2f0011049310a1d13080d0027049001d13080d00116d04800030a1d13080d0015800030a1d8113080d008070a1d13080d00044390000073d13080d0004700c80a1d13080d00048070a1d13080d00042d9
  | 9, 0, 4 => 0x70a1d13080d0004299490a1d13080d00270490a821d13082a0d00049310a241d13080d0004900071d13080d0011048000a1d1308001511048000a1d13080d000f04800030a581d13080d008070a1d13082a0d00049000a3b1d13080d0004800000a391d130d00047490a1d13080d0004b79000a1d130800152704853310a1d13080d00049000a1d6a13080d0004800490a1d13084a00048
  | 9, 0, 5 => 0x30a1d13080d4a00800000a130800152704700030a1d13080d001180a1d13080d001511049002c0a1d13080d00048070a1d13080d000f04953490a1d13080d0004900030a1d13080d002780a1d13080d00152704900031d13080d0011048000a1d13080d0036048000a1d13080d008c048000a241d13080015048490a1d13080d001104900310a13080d00270480a241d3413080d00049
  | 9, 0, 6 => 0x30a1d13080d9200800311d13080d0011048001d13080d2f0011048310a1d13082a0d0004900030a241d13080d0080a241d13080d001504900490a13080d0027048000a1d13080d3f000480a1d13080d0011044590a581d13080d0011049000a1d1308001547048490a241d13080d000492e0a241d13080d00049000a1d1308001504438001d13080d00110461800000a3b13080d00047
  | 9, 0, 7 => 0xa243d13080d00048000a821d13080d000480a58241d13080d00049000a13080d00279604800001d1308001511047000a301d13080d0004800000a1d6a13080d007000a1d13082a00150480a581d13080d003e04900000a1d13081a000470000030a13080d00277490a1d13080d0004439000a13080d0015270480000491d13084a000472c070a1d13080d00049000a1d13080d9300048
  | 9, 0, 8 => 0x31d13080d00117001d13080d00151104800030a1d13082a0d00800070a1d13081a000480a581d13080d000443900491d13080d0011048490a1d13082a0d00049001d3d13080d0011048000a581d13082a0004800310a241d13080d0080a1d3d13082a0d00049490a1d13080d005a049000a5813080d00270480a1d13080d4a00270490a1d13080d002711049310a1d13080d0033049
  | 9, 0, 9 => 0xa701d13080d00048000a1d13082a4a000480a1d13080d00270443900581d13080d00110480a581d13082a0d0004903070a1d13080d00049000a13080d4a0027048000a13080d00271104800000a511d13080d047000a582413080d000480a241d13080d4a000490a241d13080d00110490a1d3d13080d000429900310a1d13080d004380a1d13080d00114e049000a13080d0027048b8
  | 9, 0, 10 => 0x2e0a1d13080d000480a1d13082a0d001104907310a1d13080d000492c490a1d13080d00049001d13080d0027110480a1d13082a0d0027049000a861d13080d00048000a2413080d0027048490a1d4b13080d00049310a1d4413080d000490a241d13080d003a0490a581d13080d0004359006e1d13080d0011048000a1d3413080d00048070a1d13080d1a00049001d13080d001104458
  | 9, 0, 11 => 0x980a1d13080d000482c0a581d13080d0004900241d13080d00110480000311d13080d004370a241d13082a0d00049001d13080d00114e0480a1d13080d001104299000a8d1d13080d000480a1d13080d002704299001d13084f0d0011048001d13080d00621104800070a1d13080015048530a1d13082a0d00049000a13080d002704438001d13080d4a0011048000a1d13080015048e8
  | 9, 0, 12 => 0x70a581d13080d0004903490a1d13080d00049310a1d13080d2f00049030a1d3d13080d00049000a13080d002704298000a6e1d13080d00048001d13080d0011044380003070a1d13080d008070a1d13080d00150490a241d13080d6b0004900030a1d1308001504800000a2413080d00457000013080d00271104707490a1d13080d00049000a13082a0d00270482e070a1d13080d00049
  | 9, 0, 13 => 0x530a1d13080d00048001d13082a0d00110480a58301d13080d0004900310a1d1308001504800070a3d13080d00048
  | 10, 0, 0 => 0xa581d13080d0004800030a1d13080d0070a1d13080d0015048490a1d13080d000480a1d3d13080d00048000a1d13080015047310a1d13080d000480a1d13080d2f00048030a1d13080d00048070a1d13080d000480a1d13080d0004298001d13080d00110470a1d13082a0d000480a1d13080d0004438000a13080d00270470a241d13080d00048
  | 10, 0, 1 => 0xa1d13080d4a000480a1d13080d00110480a1d13080d00270480a1d13080d0004458
  | 11, 0, 0 => 0xa1d13080d00047
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 76
  | 9 => 76
  | 10 => 68
  | 11 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff80fffffffffe0000000001e00003e0007f07fffff800f87ffff07ffe03ffffffffffffffc00000000000000000000000ffffffffffffffffffc00003fc007f8007fffffff80780000f8001fc000000000000003c01e7878e71c71c717
  | 0, 1 => 0x7f0000000001ffffffffc1fe0003e07ffff8000000000787800f8001fc1f81f81f9be1e1ffc1fff80f8000000190787800f8001fc1fffffff9be0003ffff80000000000000000000000000001fffffe00000003fc007f8007ff8007f8
  | 0, 2 => 0x787f00f8001fc1ffffffffc00003c01e7878e7ffffff17f8787ff07ffe03e07e07e067ffffffffffffff8000007ff000000000000001fffffe0001fe03ffff800007ffffffff07fff00001ffffffffffffffffffc0000000007fffff800
  | 0, 3 => 0x1fffffe003e000000007fffffffffffff07f8000001ffffe00000000001e1c03e07f80f81f81f8190787800f8001fc00000000001e00003e0007f00000000000787f00f8001fc1ffffffffc001fc0000000007ffffffff
  | 0, 4 => 0xf807fffffe00001ffffffffc00003c01e7ffffffffffffff8787ff07ffe03ffffffe067ffffc00007ffff800000000ff807ff07e01fc007e07e067e1e03fc1fff80f8000000000000000f8000000000000003fffe3fffffffff800000000
  | 0, 5 => 0x78000000001fc0000000003ffffffffffffff800000000fff800000000000000000003fffe3ffffffffffe07e07e6f87ffff07ffe03ffffffffffffffc03e0007f07e07e07e60787800000000000000000001e1e3fc1fff80f81f81f819
  | 0, 6 => 0xff07fe1e39c7fc7fc7c00003fc1fff80f81f81f81907ff80000000000000000003e00000000000000000000000000000001ffffffffffffffe001fffff800007fffffffffffffffffe000000000000000000003e000000000000000
  | 0, 7 => 0xfffff0000001fc0000000003e001ffc1f8000001f81f8190000000000000000000000001e1e003e0007f07e07e07e607ff800001ffffe00000000000003ffff800007ffffffff00000ff001fe001ffe001fe01fffc00007ffff800000000
  | 0, 8 => 0xf8000ff07e00000000000003ffffffc1fff80f81f81f81907f8000000000000000000001fe00000000000000000000f80000000000000000000003ffffc03e0007f07e07e07e607878000000000000000000000003ffffffffffffffffff
  | 0, 9 => 0x7fff00f81fffffffffffffc1e1e00000007f07e07e07e600000ff001fe03fffe07ffe400003c01e7fffff1c71c717078000000001fc00000000000000003e000000000000000ff878ffffe01fc1f81f81f9be1e03ffffff80f800000000
  | 0, 10 => 0xff001fe001ffe001fe3e1e1ffc1fff80f81f81f819fff80ff07fffffe00000000001e0000007f80f800000000fffffffffe01fc1f81f81f9800003fc1fff80ffff81fff900000f0079e1e39c71c71c5c1fffc000000000000000000
  | 0, 11 => 0xff8780000001fc000000000000003ffffffffffffffffff07f800000001fc0000000003fe1ffffff800007fffffffff8000ffffe00001ffffffffc01e1c00007f80f81f81f819f8007ff07ffe03e07e07e0641ffe003e07fffffe07e07e6
  | 0, 12 => 0xff07fffe3fc7fc7fc7c1fffc03e0007f07e07e07e607fff00000000000000000001ffe003e0007f07e07e07e6f8787ff07ffe03e000000003ffffc00007fffffffffffff07fff000000000000000000000003c01e7878e7ffffffff
  | 0, 13 => 0xf0079ffe3fc7fc7fc7c1fffc00007fffffffffffff07f8000001ffffe000000003ffe1ffc1fff80f81f81f819078780000001fc0000000003ffffc00000000000000000007ff800f8000000000000003fffffffff800007ffffffff
  | 0, 14 => 0x787800000000000000000001e1e00000000000000000000000000000000000000000001e00003e0007f000000000007fff0000001fc1f81f81f9be0003fc1fff80f81f81f81900000ff001fe001ffffffffc1fe0003e07ffff800000000
  | 0, 15 => 0x7fff00001ffffe00000000000003c01e7878e71c71c717000000000000001ffffffffc1fffc00007ffff80000000007ff800f8001fc1f81f81f981e1e003e0007f07ffffffff07fff00f8001fc1f81f81f9800003fc1fff8007ff81fff9
  | 1, 0 => 0xff878ffffe01fc1f81f81f9800003ffff80000000000000fff8000f81ffffe000000003ffffc00007f80f800000000fff8700001ffffe000000003ffffc03e07fffffe07e07e60000000001ffffe000000003e1e1ffc1fff80f81f81f819
  | 1, 1 => 0x7878ffffe01fc1f81f81f9be1e1c000000000000000000fff8000001ffffe000000003e0003ffff80000000000000f807f000000000000000000000003fffffffff80000000007f8000001ffffe0000000001ffe000007fffffe07e07e6
  | 1, 2 => 0xf81ffffff81f81f98001e003e0000007e07e07e60007fffffe00001fffffffffffffc00007ffff800000000f800000f80000000000000000000003e0007f07e07e07e607ff800f81ffffff81f81f981e1e003e07fffffffffffff
  | 1, 3 => 0x787800f81ffffff81f81f981e1e003e000000000000000ffff8ffffe01fc1f81f81f981fe0003e07fffffe07e07e6f8787ff07e00000000000003ffffffc1f80000000000000f8000fffffffffe000000003fe003ffff807f0000000000
  | 1, 4 => 0xff87f00f8001fc1f81f81f981fe1c00007ffff81f81f81900007000000000007e07e067ffffc03e00000000000000000000ffffe01fc1f81f81f9bffffc00007f80f81f81f81907878ffffe01fc1ffffffffffffe003e07fffffe07e07e6
  | 1, 5 => 0xff87800f8001fc1f81f81f9be0003ffff807f07e07e07e6f807f00f8000001f81f81f9be01ffffff80000000000000fff80ffffe000000000000001fe0000007ffffffffffffff807fff07e00001ffffffffc00003fc1f8000001f81f819
  | 1, 6 => 0xff8780000000000000000003e1e1c00007f80f80000000007f80fffffffffe000000003fffffffff80000000000000078780000001fc1f81f81f9bfffffffff807f0000000000fffff0000001fc1f81f81f981e1e00000007f07e07e07e6
  | 1, 7 => 0x78700001fffffffffffffc0000000007f80f81f81f819fffff00f8000000000000003ffffffc1f8000001f81f819f8007ffffe0000007e07e064000000000000007ffffffff07ff800001ffffff81f81f9be01e3ffff800007e07e07e6
  | 1, 8 => 0xfffff00f81ffffe000000003fe1e003e0007f07e07e07e6f8787ffffe00000000000003ffffc0000000007fffffffff8078ffffe00001f81f81f9be0003ffff800007fffffffff807fffffe000000000000001fe0000007ffff800000000
  | 1, 9 => 0x1fc00007fffffffffffffffffffffffffffff81f81f9801ffc00007f80fffffffffffffff00f8000001f81f81f9bfe1e3ffff80000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffc0fffffffffedb6db6d8b5f991dfefbbff7ffffffb62281bf8804110021249249277ffffe22104440849249249d00000777beeefdedb6db6d8b9dcdbfdcdffbf7ffffffff8d7e4077fbeeffdedb6db6d8822227c03e7878e71c71c717
  | 0, 1 => 0x3f00000000012492492775ff01dfeffffffb6db6db621787811f8823fc1f81f81f98a060e201044008000000019d7e7c77fbeeffdffffffff9bf1103ffffa2245249249242c662466636ccd9ffffffe0008444bfc407f8907ff8007f8
  | 0, 2 => 0x1787f11f8823fc1fc9fc9fff3bab7d9bffb7effffffff17e8787ee077dc03e07e07e064e676e66724cc980000007ff42224222124448bfffffe0021fe00cce6c440824924924203bbf00001776eb6db6db6f7fffffbb9df776fffffffc9d
  | 0, 3 => 0xd666466e36ccd9ffffffe003f11022210199b292492492087f8044425ffffe49249248050f1c47e25524aa56a56a5b1787811f8823fc1f81f81f985e10047e208ff036036036297c7f55facabfd5fc9fc9ffe110fd11092224549249249d
  | 0, 4 => 0x7807fbbbda00001b6db6db7c22227c03e79fbef3cf3cf37ee7a7ee677dcdbffffffe067fffff33197ffffdb6db6dbd6f807aa45223fc04ec4ec4e7a1e03b81df700f80d80d800d444077fbe8891492492490bfffe3ffffffffffedfedfe6
  | 0, 5 => 0x78000040023fc0480480483ffffffffffffffffffffffffffc08884111020000000003fffe3ffffffffffedfedfe6e87bfee077dc03f27f27f277ffffe67f24cff87f27f27ff1787800800010012012012105e1e19a0db3407c8dc8dc84
  | 0, 6 => 0x8889f20fbe1e39c75c75c5c00001980db300780d80d80097ff80080111021201201213f11033319222450000000000000000000666ca492492481a001eecf68000025b25b25bffffffffff99935b6db6db7e5110157eb22245240240242
  | 0, 7 => 0xfffff88c4133fe16c96c96f5a001ea8148000001b01b0198440044424889140000000025f1e157eb2aff57e07e07e697ff844c25fffff69369369000000cce680000249249242a5512ff525feb55ffe001fe21fefd11097ffffdb6db6dbd
  | 0, 8 => 0xe8400ee07688014024024003afeffb81df740fc9fc9fc9d87f8000001110200000000021fe0111096664d000000000fc4408884000000000000003fffff77fb6effd7f27f27ff97c78008000100120120121211001ddefbbbf7b6db6db62
  | 0, 9 => 0x17bff11f8977febfdbfdbffc0e0e0000008db05a05a05a421112ff101fe24bffe013fe022227d13f7bffff3cf3cf3787c0044424abfd44804804805010047e200240240240242ffc78ffffeabfd5fa5fa5f9bf1f03fffff724fa4da4da42
  | 0, 10 => 0xb5552ffd25feb55ffe001fe1a0e1ea814d500a81f81f819eff80ee477ffffe4b64b648201e0110097700f804804800ffffffffffbbff5fedfedffc8444bfc4dff897fff80dff88cc89f44fde9f3dc71c71c5e1fefc00004440849249249d
  | 0, 11 => 0xffc78ccc64abfd568168169000000cce6999b2b6db6db6287f800040133fe0480480481fe1feeef6804006db6db6df78040bbbda0000092492490800e1c00005500a81681681968007ee076cc01e07e07e0665ffe157eb7fffffe4fe4fe6
  | 0, 12 => 0x8889f60ffede3fc77c77c5c5effc47e24cff87f27f27ff17bff00801110212492492765ffe157eb6effd7e07e07e6e8787ee077dc03e07e07e067ffffe22105ddbadb6db6dbd03bbf000011102124924927422227c03e7878e71c71c717
  | 0, 13 => 0x8889f00f9e5e3bc73c73c5e1fefd11097ffffdb6db6dbd03b8000001776ea492492483bfe1fb81df740f81f81f8191787800c0023fc1681681693fffff33196664d49249249d97ff855fad99935b01b01b19eeffeeef6c44086db6db6df
  | 0, 14 => 0x1787800c00019012012012125f1e11309226454804804849444044c24889140000000025f10157eb2aff536036036203bbf00001336e16c96c96f7a1003b81db300780d80d80021112ff101fe241ffe001fe25ff0157eb7ffffb64b64b62
  | 0, 15 => 0x97fff44c25fffff6db6db6f673327d33f7a7cf71c71c71742224222124448bfffffe0000eefc00005ddbadb6db6dbd97ff811f8933fe1f81f81f985e1e047e208ff07e07e07e697fff11f8933fe1fc9fc9ffc8444bfc44ff8907ff8097f8
  | 1, 0 => 0x7f878bbfda23fc1fa5fa5f9800001ddefa2245249249242fffc0ddfedffffed92d92d8bfffff32197740fc96c96c9deff87cc465ffffe4da4da4e7fffff77fb7ffffff6ff6fff0000044424eefde492492483b1e1fb91df724f81f81f819
  | 1, 1 => 0x1787877fbeabfd5fa5fa5f9ba1e1e201044008012012019fffc0ccc65ffffe492492481e0102eef6800002492492427807f888400000124924927400001ddefbbbf7b6db6db6207b800040177fea4924924800eee000005ddbada4da4da4
  | 1, 2 => 0x557aceefded92d92d88401e046e2000006c06c06c60003f3339a00001b6db6db7fffffe22105ddbadb6db6dbdfc44099fc8009009009009080000045e208bf036036036217bf811f8977febf93f93f985e1e047e219ff2fe4fe4fe6
  | 1, 3 => 0x1787855faceffdff93f93f985e1e047e2006406c06c06c6ffff8fffffbbff5fa5fa5f9a1fe0155eb7ffffb64b64b62e8787ee0779803406c06c067fffffba1de640d49b49b49dfc440ffffeeefdedb6db6d8bff103ffffaaff5369369362
  | 1, 4 => 0x7f87f99fc823fc1fc9fc9ffe1fe1d11097ffff936936939000070000000000048048067fffff77fb6664d6d26d26df00000777beaafd4da4da4d8bffffe22105540ac96c96c9d1787833f9a23fc1fa5fa5f9bfffe377fb7fffffe4fe4fe6
  | 1, 5 => 0xffc7899fc823fc1f81f81f9bf1103ffffaabf53693693627807f99bc800001b49b49b7de01feeef6800006db6db6dffffc0fffff9993492492490a1fe0111097ffff9249249206803faa0520000126d26d27400000880480000009009000
  | 1, 6 => 0xffc788884001001201201213a1e1f30197700f81681681987f80777bfffffedb6db6d8bffffeeef6c44086db6db6df1787800800236c1681681693fffffffffeeffd7fb7fb7fffffff88841336e16c96c96f41e0e0010008ff05a05a05a4
  | 1, 7 => 0x38700001766ea4da4da4e400000000011002804804800fffff99fc911921b49b49b7fffffeaa14c440849b49b49dfc447ffffe8891496c96c96c0000000000000000000000087fb844425fffff693693691e01e2eef6800006c96c96c6
  | 1, 8 => 0xfffffddfedffffffdbfdbfffff1e377fb2aff57e07e07e6fc7c7fffff9893496c96c96fffffe22104440849249249dfc478ffffe88915b25b25b1bf1103ffffa2245249249242fc47fffffe88915b6db6db7e1fe0000005ddba924924920
  | 1, 9 => 0xfc0000199b2db6db6dbdfffffffffffffffffffffffc00efc00005500ac96c96c9dfffff99bc911021b49b49b7fff1e3ffffa26456c96c96c6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 94 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 94 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 205 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 205 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 205 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 205 then wireAt i else 0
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
  | 4 => 4
  | 5 => 16
  | 6 => 103
  | 7 => 912
  | 8 => 3382
  | 9 => 1230
  | 10 => 41
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd5bab975988a022447b9e45e2d2c781f
  | 5, 0 => 0xe7d26ef1db5c499ed7805fe0afa404fba8b2a0359b8bba538e2533f673fe5b5a701beaa96fb793004f9b3bd14f89639038c86b7036b3754c32eb33580b305709
  | 6, 0 => 0xa51d7135a3f0ee899b5f65ce9aaf56ce99c12747969e2008938836df8d7758b88a98ad9d87b65efa866eb56f866bb3c6855bbabe839b4e967cc654487814eb7374327ac27009635a6fe0050f6fa3f6b06f68ad196cf6a9e06ce4d19f6ce095996c76facf6080848d606eac4c5c259d965a313db7594311d452b3c69a50afbc6a4a8f480848cb2ac8485a800a45cf131644d57c2641eca2653c5505753ab2286239ae7ac335eceb87354cb45f32dc32e02eaf39092db2f07e2c2a489b2847d7ea210c130020e484ee205870b62024bc231c760005179cceb5136fd4de0f314d7e0ae171220a18c4340863b3ff0557119d05190c8b04749d2401369bda012a17c6
  | 6, 1 => 0xff7683a1fcd9ebf2f97a8bd4f910be08f5d78a13f52e4d57f4c7af52f2d34f73f298492bf0e53ea1eef0dec2ed190169e4e91762e0728845df72d9b7dc5fed04dc458e6ed73179f9d4f71731d4ad9e7fd1d99d3ed19d8f6cd114a680cdeec61bcc31e6e6ca0c556ac8b2fd79c804ed0fc1eaf2dec067cfb8bf93e026b9ae24bcb5cbb40bb1f2dc3ab093f7a8b0821f67ad2d015aa8be78c6a7d35f3a
  | 7, 0 => 0x1667971d16670898164dbfcc16441a471588642615639fe0155038d015497591152e9bc31528c16e1435f40d1353ddba12dc27bf12cbdc4212bfd4e3122d3dfd11eebbb71177d17f116b38e0114c2b121143ff4910d5069d105fae6e0f716d090f6354fd0f25c6c90ef9206e0edf0da00ec5dc750e36f3610e1f45970cf295ec0cf1b85a0c3477510bafd1780b536d720b2d68090af910d30acc26970a9c69e40a2d31870a1185b90a09f98a09e1add809c9de4d0874210b085206a007d96113075dc547074602d307319bd30609d745059a703604bc7839046111920432dfb4034f2b2203301fd102c9d0c702bb5fc802685ebb01a37edd01a2a6f201520e14
  | 7, 1 => 0x26e6eb2f26ac7ece26a5a96d25d79fe42587bf0c24ecfe9924bebb88247a768924425f1f23fc8e7b238564162358c8c723540cc923047a7e22c338bc223211a1222d49fa21aaa60d2141c826210a8de820f1607920481a74202129571ff09d031f945ffc1f88cbd71f76e0e51f2bcef01f09b92d1ed57a061ec7c37b1eb8397b1e505f021d8d93831d6a40a41d5f57751d5405911d023c611cf51ab41c71e4881c6e9b421b932d571b242c6d1af4fc581aa9bd6b1a8cfc1f1a8b3fa41a6dee511a21e3f61a160b0619d173c119b55dfd197194e0195949ad1931313f191fcbb018fe9a0d1882c1ff17a9e0ed17630382175f7715175b42eb16bb5720168a1df7
  | 7, 2 => 0x36478da836207dec35a7ce08353db38234fc71c033e47f1933d7d1c933cea95833c58a503343c6ec332f076a3323d07032cab21b328ae651322ddb5031e7e4cd31c55d5731a33288318652c13106ae0930f8a76830de91f430d4212c30c406673090b3432fd7c7bb2fc445462f9890792f85fe8b2f65831f2ed24b1b2e4b6a9f2e36586b2ddabe882dc2dfc42dc0c1d72d5eedfb2ce9a92a2ca727552c80f23a2c6a40722c53c6522bc0af742baacde42b5904b42b42dd612b34de9d2b0f80e52ae5cb482ac775d52a6230c02a569acc2a3594de2a04c1692942ec962932545a2921787928a4cdfc2823051f27e8684f27b71d7427b25ded27093df827035a97
  | 7, 3 => 0x482b903247ffcf2646d4007946c0021e46b46cfa469dd80c463dc46d45c7f056459d62d544e7a7dc44b44b60444ca86f4426f4b243fe965b43fb64a943f4bc7343f2646743d55ae743d07c1443abdfbc433dbb9742c642f442937fd54281a7944265361641be219b40f1fbf4404afbee3ff9fadb3fc525963f2c89873eb5b4533e82c5653e5137313e1f5df63db7522a3db6fb763db5b0d63d6ca0d43d698d723d09bdb53d0529f33c760b503bd6dc1c3bb390583b4f9e8f39b6dcb0398a30233984b900397ee0c5396aad59395ff07f393c939b39296b9738989c4e386c8df63835e97537f40e5a37d11fa73770c0c3376d2dde3709bab5367d3ea1364bd198
  | 7, 4 => 0x5d23f5df5d1a9fd55c6467045b80e4b55b5baef05b1699b45abb65175a837ce059efc66959ec8fcc59ad2cc45939768858f93b2258eda5fe585a7ece57de4d2157843478575a4b005749f0455721819f56f535ac56e73d6c561ad5cb559f7a46550fd95554e8f84054d6fdee54d0d96654cce90d547433045430fa395414f77f53cda98f5328f83d5157c2b050bbfe694ff062fe4fd630394fc548674f7aae8c4f4222b24f299ff34e3752824df7c57e4dc411c04dc349c04d6e6bae4d54256b4ce7ac624cafc42b4c30e6d14bc369274bc11ef94af3c8f84aad78424aa272cf4a50bb654a2e758b4a0a58ab497894e1491fdcc2491384b749049aac488d023e
  | 7, 5 => 0x6fb57a9d6f97252a6f6ab8b06f0c2f186e8f8a176e40a94e6e18fd7f6df680d76dae35cd6d3914ba6cf2899a6c66bc516c299f536c241a9e6bd309ec6b95833a6b7558c26b3559e66a7272f06a0678c069c78abd69bcadee6995822368e8ec0a687fd10767ed17ba6792e8116736d106671741166705496166f69f5e66ad26ac6655e1cb663c631466028f3c65e230d865da3d3d657712176565e974649970dc63f83e8b63e0daa363d34c8863d34006639ff5ea639d17996334d06563142ead63111f7b629777e66231ccb9622f5db0620f693d61c4ca0961697d2e60bfd687602d552f5f1a9ae75f06e5635e976ef75d8b50955d50aa375d2738d75d2634f9
  | 7, 6 => 0x82ccef2c82cb3214828db6858285f6d98280c83c82393cc78232627782249b82813a5ec38132663d80f3638c80ca8f9580761e008059e7cb80353947800a23d07fef9e8e7fe76ed17fb75c127edc47137e9ff5557e8ba1bc7e2d2d187e0c42f07df91aec7dee13367d3c3d4b7c8c8a077c4070187c3c42617c35fc257bf5176c7bca398c7b6994847b02c5a37ac6424f7ab1cbfe7a7d51517a510dbd79cc2115799b03407974e5c478bfda437832f4e1781376417714ca3476fc774876e89f8f76cddb4f76c11e38756e096975545cec74fc9e1d74939dbe73c3af8573926595733259837328120d723e10297233fb487190a67e70e17a0e70a2827070492d02
  | 7, 7 => 0x93c61f23936559a19341058592e64b81924c4b999243b98c9201534291760bce915bc1d491563d8790cc54ca90725e2f901edd428feb67888f19506a8e841ae88e82bd548e48cf628e4879218e44d9738e0397b18dfad4648dc2ec2d8cffcebf8c5bedf68c4aecdd8b9cb4e58b696b9b8b2561cd8b1046358aab4b8e8a8644898a6d122a8a6c67b38a60f0ec8a26acb98a1863b389e07b7c89dd18f889988c5e8983fab5895a451888fc9575889fb66a8869a6168839fe95878fec69872dd58486c210e7867e803b8668678a865402e886443c08860a520a85b95cfd85ae4d468577d467856b928784b1f3d58497d15884602aa584173d6b841468a882e6ab17
  | 7, 8 => 0xa07e968ea079da90a046ae57a008c8d59ffca2e29fca71a19fb8b1de9f5e27789f57df689ef986109ef55f019ee8329a9ee75b6f9dc6a9049d672e589d2b21629d2a2e239d05bc4c9ce4b3169cd9ab609cd4f1709caa6ee39c519cb79c19b4809bed91429bde07429b5733a79aec9d509adac50f9a81b24b9a6aba469a22a11a9a1ae87b9a0ddebe99da03c299d39a8b99ca4df599953082998bc99499090656990120cc98f280bf98f20dd198edadd298ec29b498b7b93f9897bd2b987d750c9802f3a797b10d6b975b90c796a69a7e967425519643704d96361c29960ed42695f355b295c887d8953da59694d0155294cea0d194bf2fdd93dbbd0893cdd839
  | 7, 9 => 0xb83373fcb7e90a24b731cc3fb70bf8d3b6eceb05b6b4479eb69507bab6484d6eb5b10184b44f0676b35c1311b357b0b5b339fafdb3180fd9b3139d20b2e8acd4b2e40d1bb2006113b1ea8f84b1c9948bb1a7be22b15494adb0c55eb0af58b39aaf4472abaf1acb6daf09a8d9aedd27acae05b19cacfa2359acdef3a2acc87ad8ababebaeab2bb9c3ab273828aad8789faaa560a1aa2340eba9c3245aa9448448a8d84c9da8c7ede0a880981da86f92dfa868ab28a8354eaca828e563a7a4bfeaa761bfd4a6d188aaa558eccea53e5d47a4ca8f18a4292322a3d694b8a39b228fa3224cada3117e9ca2c18935a2ad8cd3a262fe10a2444655a1d49452a1114222
  | 7, 10 => 0xca0c674ec9a1729bc935eef7c932c4ffc92e610bc9262409c8e6ecc0c89a8419c892bb0ac873c1eac81f8582c7ea3a88c77941d7c75d65dac6e7d5dbc6a3e87bc683be1dc6822ec3c5eb694fc5d78c2ac5c1e94ac5b2d005c58bbae6c550544ec482993ac40a40c5c2e489f6c231a153c2187243c20de4d7c1c38a35c1a94a35c18d6b03c0f6b3c0c0d1ad83c08973c6bed1b990be8be309be577e98be29d0c8bde11984bd8f8998bd70c9b5bd6845d9bd60712cbd1c8845bcc71728bc9618fbbc910cc6bc5c79efbc07c88bbbdb821abbdad3f5bb65664dbb359706bb055bbfbacf5bb6ba476017ba39a05dba2f8b7cb9937235b93a1794b8dffea9b8c64299
  | 7, 11 => 0xd9f1caf6d909323dd8f50804d8ee94c2d8bb67c7d8901d1fd87da169d8674751d80f7d10d7ce9b43d7a71b46d7898d52d785e3ffd71368e1d70bb82dd6fd61f1d697012ad64c5e49d607c0f0d5465bb1d4730b0ed4474c5fd41b73c1d40fabf7d3f22c86d3ec2a92d3e28339d3d841a0d3cd4ef2d39c51fed38a37b4d324df2ed31f1a50d2d34706d2b06272d226cabcd21c54ebd19a00cbd11a9c32d0f825a9d0591219d0489de7d01a5288cfa04a6fcf92bc7dcf5bde2acf1008b0ce9e7d5ace9a0425ce752f5ace548da2ce445a0bcdf44fa2cd531de0cd43031bccfc7b30ccf611f9cc88d239cc17345fcbffaff1cb735098cada015fca9e1923ca79f332
  | 7, 12 => 0xea71a325ea149644e9ed6862e9c2cd14e9bf1d03e9969ef9e98c8a18e98b5556e95e2e50e91f5b26e91f2c6ae916954de7ab21d9e7991a1de668c321e648fe04e60eb9d1e5d3c32de5a59ecee592816be565e589e54b337be4feaaa1e4e99b76e4aa8ce6e49cbd46e47ecbdae453cdbfe40ee560e406b304e39288a7e35355cae3385f5ee333ed31e226fe23e206b5cae1ef2c76e1648db8e07d930fe069d07de02ea024e0146e6ddf7e4a35deea97d0de72b878de408e85dded0c1add959750dd3d3700dd1d4bdcdce8619edc8ed035dc83db8fdc728dd0dbb68729dbb2af52db7c86e5db6854b0db57c61adaf8b9a8dacab2f5daa1de8cda53ca27da24227e
  | 7, 13 => 0xfbcfd7fdfbc5c31cfbb33137fb13e0fdfa5f839dfa5c035efa4b59aef9ddd0f3f97b6288f892ed93f83b2b0ff82952cef7d36bb7f7d0c086f7a65bfbf655a6fdf61ac0e3f5c5728af5b8733cf5aa601df592075cf558c2a8f520da71f3cc5202f3c8ecf9f3ace79cf3a77be2f3663a20f2adfcb8f2800cbaf26e3479f2536c16f1d9d371f1bedf30f1ad8f4cf1849afdf178334ff0bbfe58f0b8335cf0900a86f0850ab3efd50b66eefdf988eea17fcbee84adb0ee0258d9edec16daedc655ceedc280a3ed8dca3aed790faaed6efac9ed1726a9ec8a90adec552cedec24b356ebf2f30bebb30298ebb1172deb56da26eb10efb5eab87239eab103e8ea778d80
  | 7, 14 => 0xfffcd1d4fff2bcf3fef6320dfee459ccfee01dc6fece54b7febde4a3feb8ecadfe8e65f1fe63c33bfd22a469fcd7eb59fc755e44fc5978d2fc5304aafbd9cab3
  | 8, 0 => 0x5ccafb005932095056a4217054aeadc05362371053350d3051a443f0502053204f6e7fd04ebb02804bc7839048e98b5048e6b160470c2e7046bcec10455b2390448ded9043f72ae04394ab104285a1603ef56b703e71a2803d9eae803cc369b039662c1037b8987034fd8c7034e8dbb0349872d0326d9510311b857031126b80304ebd102ed9a7d02e8aec302e1023b02daeedb02b40b4402b2c16f02a2a010022f5b960228a1aa0207384501fcb17901f4609401ac149201872a4001717367016a40dd01552d7f01496275013ead51012102db01203cb50118611500f377db00ed4a6800e7b65500a42344009f35680099f8e80077fe400071fbf90040317b
  | 8, 1 => 0xb2e7c980b2d31230b2ba7190b0609310aed9e860ad633950ad12d7c0a7c280e0a79ceff0a59eb090a5965de0a38ea460a35e04f0a2a773b0a19d1db0a08eab109fff26309b4938009ab836e09a383c109761303094fb51d093c83100918942208eed31808e96e2508cf885a08ce20d908cd086608cc8eee08ba7b900896de45089092cb0868d31f08503fdd081e128c080ff3ef080f2b7a07d43d1807d1c76807c7bc7a07b7d6e207ab214507807e4a0778d3720753e519073e208f073af61f07242365071cab2e0715411007020bcc06e53df406da590406b7d9d3069fcbed068c2c32068a2a5e06624be70611cc470603b40105f4f4dc05f4218605d6d145
  | 8, 2 => 0xf6354fd0f3fa5900f10ed490ef3f56a0eee32610ebc67fb0eaad18e0ea51d1e0ea4db010e9cc7510e90ab6a0e836ea20e7e54890e65187c0e490c8c0e3bca8e0e2af25f0e2a78f80e2582340e048de30de3c5190ddd125c0dc057020db5cf600dadfa5a0d3f5fc90d2f9d230d2ca49d0d2a5ca90d2026450d2010290d191af30d07d5240d02254b0cf119bd0cecdc840cd8eb760cb1f90b0ca328a80ca057610c8041e10c7dd4470c79e1970c7658fa0c554d740c5452610c3d14db0c3cedc60c1578280c115d1c0c110c300c00f11c0bd58bb90bbf481e0bbd25ca0ba747bd0ba018d70b875eca0b73633d0b6c30c60b55be6a0b501e910b44f4f50b33feb9
  | 8, 3 => 0x142d99981410503314104121140ba12213ec9f1413ebe40013d619ef13bea77613b9828713b1b9fe13a793eb137d159a1364a060134f8914133d0c131339362013345914132ccecf1321082f131a24771313e1d112dfbd1b12ca17c212bc1b36129ed2ae1272f96d1247892d1244ba3712133409120d0f3e1202089611f9d1ad11f618d911dd446011bd060a11b217eb119a690e11811c6e117422fd11592d33113fc1091134d98b1131b72e1113877411060a7610dbcf4010b3d55810a1a1561099d6f0108cdb1510698e56105fae6e105f2a14104188a21040b7c6103e56f3102bf92f1029126910168eda0ff7e8d90fdaf0fa0fd6ec0a0fd07ca90f9995af
  | 8, 4 => 0x18d94f5018d2c1ba18d084c118c8163c18a933d618958e71186a7f93185a936f1845bf9c1840c8f4182293ce17d9c56c17bf34b4179e9253179cca2717707bac176f5c75176d90fd176b5fc0176a7442175f864b1755c1df1751eb401728b7d21724e92c17099f341702840917018fb716beb7f216b91e5316aad39616a819861681435f167cf011165ad6cc1656649f162ab3df16288fbb1624766d161d663b16118ac2160d6be215cf9bc515b16c0b1594ae6815863de615638d1f155eb1051556ffca15497591153abbe815153151151163541503b48e14991936148e27cb14880ee214828340147588ad1468949a14598aeb144a8554143540511431eaa4
  | 8, 5 => 0x1dd37b561da9d8221d980b6d1d67b59c1d370db21d2cf3d91d2a2f471d247aec1d12bb9a1d0d73a51cfae2601ccba3cc1cb682d21cb5e8b51caf01861cadccc41c85ccb61c831b1f1c71e4881c665bb61c569a5c1c476a8b1c431f2e1c2cf98e1c2ac7fa1c2339a51c1b4f211c0bd0931bf2ba631bdf60991bd662461bcd6c251b9dfbc21b9c564c1b848a641b81b30f1b7c610c1b619ad11b4af59f1b08c15e1afe9a501ae9f5da1ac3af9d1abab8251a9e64bd1a8678b51a7d189e1a6563481a572e131a42d46b1a07b38819fc959c19f519ec19d9378519d1c338199852cc1974f461196ace5a1931313f191da0511910402618f8eaba18f3c4fb18d9c1e6
  | 8, 6 => 0x22541fac224ee17e2238733e21faa37121f48cba21eaefb521d8bafc21d82d4821b3f5f52194af73216c33182155d906214febc02147d574212d08252129bf43211cb926210f648a210d411c20ff17a920e76f1520cfa5ff209e518020940fe120917237208d22ff2083a3152073dbac205d475d205805f720556d032027295a20258fdf1ffdbfd21ff3f60b1fe8f6961fe52adc1fd256d21fcb00151fbed61c1fbce7741faef4a91f98ec011f6636511f5b136e1f5a46621f35bb351f2afa281f2933f71efbdddb1ee572991ec8eb421ec652da1ea48de01ea42c081ea300ac1e8815161e4eb12c1e4ad60b1e399ec41e3367231e24776d1e0f69441de93073
  | 8, 7 => 0x27178c4f27145ac4270fb7a726fc9faf26f0692126db30f226c147e626b6c75826ac9f9f26a3182c26947fe926740128265eb1512656c3862647f3232631522f262cce4c2621278c261411382603f20d25eeeecb25e67fd425cd606625c6950725b64e9e2584a922255e9ba0255baff0254971402525d628252154a6251000b424d80bb224d0719424cb4b5724a7126b2459a20624565292244a7108241eec0e241c84b423fa652223e7776823e4a4ca23daaaca23ba557223a5c82c238c283d238a1d592342d54722fa32d022f9f93222f814a122ee679722e1664522d1545222ba681122b1fd1722a6f70822a46a1f229f694a2283ed73227bab03227452d5
  | 8, 8 => 0x2ac8d3692ac7cc6e2ab5e6c62a7d6ddd2a7a01f82a73ab312a51e72b2a481e262a23fcd82a1f4e492a1691352a11b47b2a0e58d129e3487529cf964b29b75d2829b1747529b0fd80298fe0be2985d4d7297db64e297bb68529781e6b2977304229697d89296719d3295b6156293bca5e29324e15293202af2931f1682922159e290cd3da290ab9d52905058928e7344628dcd32028d33cda28cdf5e728bd936c28bcd0a5288f7352287b3a162876bb4a2865ea092840a05b28326e91282dc9c7282ac0c52813e5c027edd70727e8d18527dcd5d327cfe70f27c9e81927c6cfd5279a1762278b69aa2774be59276e3e22276990982744e97d27231338271ba5bb
  | 8, 9 => 0x2e835d862e7c58322e6e2d872e68e0082e5fde8e2e5b298b2e5488252e4794612e36586b2e2ab4a32e2521922e1c45d12dfcd5272de250752dd8e0992dc00c042da1c63a2d89c0352d81fb0b2d8060a62d7aa40c2d68f9c82d6684d62d5e4d022d2775cf2cf4538f2cdc46562cdbb36c2cc5dba52cb8ac4c2c9961082c9301a62c9067172c7209cf2c6fd17b2c5afa662c3ade782c2af7f32c0d66eb2c0bed3c2c06cf112bf840092bef05de2be51b152be13e342bdcb1e72bcc5f602bca5f4f2bbfaa042bb59cf32ba26db42b9a38532b88c2372b547c9f2b4185402b2867e52b1ca9e02afdf7ae2afdd83b2afa62812aee41bd2ae8826f2adac0722ad22eca
  | 8, 10 => 0x322150203215f457320b0aeb31fedc4e31eb2f7731ea8a1731c0381631c0177c31bca0ce3189bf92316c3508316bd38c3161f166315d1d3531376cda310f3ebd31055c0f30ef0df930c7f0cd30c3a85930be633530bda6f830bd60ee30a65a32309b3741307effd73075ae333055ddb63015b17d300a812a3009ddc12ff9ab6e2ff3b3d52fd06c4d2fcabea92fc8f9082fae93b12fa0fd042f9e86fa2f9421bf2f8cf3342f8bea752f72a18f2f662cdd2f5e52d92f3b37e52f396b3b2f250b2e2f224df42f1ae24d2f0a37092efa42272ef76d1e2ee83a8a2ed9338d2ec7e2d12ebb27ca2eb95d6e2eb4b9f72eaee81d2ea6fbcf2e90878c2e8840012e83bd08
  | 8, 11 => 0x37a34f00378aa347376c2a163759f92937580f5936c6c75c36abf7b236aa83bc36a6f58f3686a0c83681b64d3681396a367da97b366502913652973f3647c0eb36339e263620b06c361db4a1360efb20360280b235dcab9935cbf99a35be146d35bbb09b35a0d6df358ad6293566acad3563b33b35596d7d3557d6803551f378351f15963519496334eaa42634ad8bd934a9520634a60d8934881a82346ac26534403df133fc7c0133e1ae5333d7aac233bef36b339fa5f4339326b43390d60c3380ffa7333b9e653332c8b33315346133126b2a33114bd33310ca4f32d11fa4328aac3c32876de632870d80328181fc327d90fd326ad67e32688e79322e5907
  | 8, 12 => 0x3c548bf23c5086743c4433c53c3a94ba3c28b7ee3c2410a13c0e74093c0186423bc6fc173bb9c1273ba3f4973b9698793b8cc6a73b8832b03b7cf7c33b6da7023b58eb043b4e9ac73b4a294c3b260daa3afaecb23ae5a5823ace79793abd248a3ab903833aa2f5b83a90e6713a891a4f3a827eba3a781eca3a6097fd3a53f2103a4e81d73a4daa433a2e2c183a286d903a1e3d1d3a0211d839fcd07239b0ebc339ae7cc639924644397ebecb3972e2ce394fb8b439447a9839346429391d395e391ac1bb3915cea53908820a38f38d3a38da85b038d0546c38c8ad0c38801618386b90ea385df5103846ce6d37f7b58d37edcefe37e80d7137e7038e37bde226
  | 8, 13 => 0x40fbc27a40e3a0b840df702640de9c7c40c8126440c7ddb340b7f89d40a16a2a4082fc15406c04f9404bf1994043284a4016ac373ff6d58c3fbd590f3f7400f13f6b54c63f61959f3f37ef963f2da9b33f2081f13f172a5d3f0e9b543efdfabf3eea2bed3edf9d383ecc601d3ec2c6ae3ea2a1243ea1bb3b3e941a603e7453573e70b6583e50f4063e2e27473e109cc93e064c023e01ecc23dfbb09a3dc9e16f3da561ca3d94ed083d7778783d4653de3d39690d3d38dac53d0dfee33d056f253d0471573d02aeab3d01398b3cfb016e3cf05f373ceaf2bb3cdcbdd63ccd488c3cc0bd3b3cb6a6e13cad4e063ca7bcba3ca736173c9ec3ad3c9a846a3c551a36
  | 8, 14 => 0x46d08fc446cc60ce46c3acde46bc151146a06c8f4693f4c8467d24f346720082465ea04a464c7f794637cc214635082245e6094e45e24c5145a5423545a106c245997a714596b8d5458a3fb04580181345771716456b0a56456529964552304c454b88ee4547ad954545d3e04541ab4e45247c674513254d44f9471a44e140b044c5652f44a1f912448cf5f24438bb464402c45e43fbd44543e9c36843d9463d43c418c443bb705843ad9ed6439fe4d1431a6047431145a442e8064842e7ed6642cb4933429df700428fca6c428bfec142571c23423364b7421b85c542196dc942124b3941c7b21c4192ba3c4154b85c4141bd05412f4292411f6543410cda67
  | 8, 15 => 0x4c8c1d694c7149444c67651c4c5b120a4c446f0d4c1931334c0fa0f94bd751a34bc7e6684bc61a9b4bb826534bb4ed494baa08594b6f7b424b44559d4b41bb0e4b3727814b27c4eb4b2125724b109e074adeb1ab4ad85b6d4ad57ee54aaff7444aa1fa574a573f254a31817c4a24fb774a1fc5cd49fa531d49e3e73d49dd75b749af4ba549a5631a49535e2c494464224935f307492ec1d448fca59148e8153448bfacc848acdeba48ab1fc248a5ecdd489be5f048818ff848671af9484f6cf2484b38dc483fcfc74836c082482d0a7c4825a201481f881c479eb2bf478b2c7c477fb4b8476ee763474f63a947280f4147237169471cd72f470433c246e2aeda
  | 8, 16 => 0x5172d6705171289a512ee4f45110f4915110ebd250e4fe5950d2a41750a4d41050945ef3508cb812508ba497508ac211508a2d0a50767cff5066a9e750570e1f50320840502c8cf050256dbf501cbbe65013455d4fee91524fe0a1b14fd0a8f74fb9e57f4f998e0b4f799ec54f6eb4e54f67ce064f62dee84f173fa54effbd3f4efd9c004ec1225c4e9d349a4e86f02a4e851e114e8442d54e5fe7a84e4ad8044e1faa4e4dffff484df3ed784dd25cf14dba8d414daf738d4dae440e4d9cb7bb4d999d9e4d9065bf4d6e87144d5e94d14d52ae7d4d4aa7234d447a964d44706f4d41f8674d3a68334d3882744d21f0954d1132854ce2920c4c940c4e4c8d2b14
  | 8, 17 => 0x559a11d355973fc65596958a557b8fcb55797a4f55726b74557150ab556b899e555e8ba2555d4ba95539d6e5551ba05d5504aabb54fdb57f54f3654254f034c754cad82554c0b15b54bfe44f54b726e154a61a48548744c154757e095472486f546d04925450dda8541ac48e5418458e541800a4540d6d0453f645aa53edb30353e3219453de94f253c3126253c25a0753a2b8cb5374cc73536a91e25357618053507f485335158d531c165c530187735300966952eb675052e3132d52d1bdce52ab43455275b1c75256f7ce5247ea9a52300e9051ee05d751eababc51e26ff951d1d4a051bc8bd951aaa2fb51a9d60351a57bbb519980ca519389d35182739b
  | 8, 18 => 0x5bb5c54e5ba0fac85b67fad85b4d38335b36ba295ae947435ac7c1565ab1a4e25a965a2a5a6ff9865a6b151e5a623cd95a33e2d95a333c745a25d2055a2491225a210f2659ff1aee59f4705959e1dc1659d761a159d363e3596b6771596ae7165953cb7f5933d2b15924ffc9590f2e0058fa710958bb935558b365cf58ad207d588449b958484d96582bf7a4582436c55812d48f57e9437157ab167d57a07b155775a37357477201573efc22572ce4f25729a9a2570f490756d465f956cab36256a93bd2569cf8bf5698578556966b445680bd08565d08675650cbc35639687f5638fb20562af3435606325455f92a4155c6e18d55ade0a855a650bd559e2271
  | 8, 19 => 0x6059b62860545adb6039384c6016cafd5ffebdc45ff310fc5fe5ed375fd40e965fc99ec35fbe2e5e5fb2dd6a5fa994fa5f94f4af5f8f45455f8cb7e05f7dc5e15f71ebc55f6e880f5f52342e5f3ab4355f2f0a2b5ef96d095ee675c95ecd45525ec672d85eab39a55e9cf35d5e7a8a6d5e7592545e7422c65e717ff45e5cd7e95e46c38d5e31c06d5e2eefee5e1826665e0842b65dff759d5dfa32965dce2bf15da492fd5da2f8f55d9b7fe45d96229f5d8b50955d7c27a85d65b5255d3a81815d2738d75d220a4f5d17eaaf5d0258915cf7dda75cd9d4965ca4974f5c6564045c5bf1865c402b015c3494e75c2efa515c184ca95c12e24b5c0e68555c04ec91
  | 8, 20 => 0x651445bd64e9201864e7d4c564a434c6649030d264689b56646632236446c4d2643345bf6428028a641f4cd5641c5e4d6401096263f9018c63f6989a63f2ff4563e67dd563e4cd5d63e0daa363d6da9b63d558a263a1fd7d639ff5ea638d913c638705156350aa1b634d1b89634a2d95633fadf06334a95e632bd78a631bf20762fa3f2962de69b962de0d1462ad283c629d5a34628cdfaf625c9a4d624852eb62442bd26219dab561ffc49461fa971761ef6b0d61ebd93c61bb06bf618703ae61863227616d61146144e48661437d3a6136955d6133e83961221f8f611719e060ff0bfa60fc2f4a60ec945660ccd9bc60a12b52609d1b7a60918447608ef8aa
  | 8, 21 => 0x6a20cf3969e664dc69dba08069b4d5096995f68b69867cec69856c2c696058866951d23e693ffe35691dbd76690d47cf690532476900a5a468d55b1c68ca457668bd2aa968ae51e268a8723d689b0a9b68928357688a04c768508bd66805427f6804b2236783a6ac67785b006777276c6776a65d6761655867564d1e6754b429674d39e76744022a6728367767171a0f670b5815670b06eb67004d9c66fe62b866fc8cd366fb455766faa83266d0dc1366a86a516683a54a666e38626646d48c6633c4bb662d5650661fac08661f9b156613c1e46612ac1d6603f42b65f1d3da65e36b2e65e0ad5e65d45fa265a49a46659223ff6589bfe16541c9296518830d
  | 8, 22 => 0x6e94ff426e87a4956e7aa9ef6e7215fd6e4b240d6e31254e6e295eb96e1fc54a6e1bffe56dbf550d6db2377f6dab7a876d8c7ffa6d6fba8b6d6c373d6d67dcdd6d5138c16d34bf896cfcbf616cfc2bfb6cd0c5446cbd865c6c98cd986c7230226c68b0dc6c5f0b096c32fc876c1a7c426c07580b6bfbc2496bf3a6846bf04e886beb55106be9d66b6bb218d26b92d0526b7c4ef46b48bfc66b38544e6b3724da6b3167026b2672db6b1685c86af8dd126af5c3046af397156ae2be4d6adb7c336acce4866aca146a6ab5e9a06aad8d4b6a9b32976a924ffc6a8fa6686a8fa54c6a8cf58b6a776e926a756aec6a6641406a6530a86a527b9a6a38dd1f6a25b55d
  | 8, 23 => 0x725ff59972562a0c7226206a720bcf6a720893e1720235fb71ed181171ea4cba71e3825271dfb15271c402e471bccdda719075c771885ba1717f57c97173ae9f716ff477712eded371296c42710c311970c1fddf70b860d970b4ca6a70b26b3470b1b6f870abe6b3709f29e0709bf810709a1e3f709575b3708cf5fa708c04e07083289770768266706ddfd07069e7a870669d06705b523370515f6a7036fccf70317fda702ee6af702b9677700c94e46ff5963e6fde32fa6fddcc016fbc5a946f9882be6f9489836f7703606f76f5af6f6d097c6f62f49b6f4e71fc6f3b60056f23fdb06f1735ef6f09530b6edaf89c6ed6c1b66ed607c66eb2578c6e985a51
  | 8, 24 => 0x7764ab05775b82947755d71d774debd177451dfb7727bc4277210dc9771a06a4770a7fa076e50cc376ba396c7680700576725f56766edb8d760e6d8d75f3fcb975df99a275d54be175b14dbe75a8fd0c759ae35e75999a21756de262755a8fc975552b0b7546e97a753210ff7531b14b75259270751195877505a6ad75021fba74b531aa74a46e9074a376cd7496258a749427a9747e59417465bd1b740fe74f740fdf99740ac5d874077d707401e79473f0d1c373ea89d273d8ad5473d806ef73cdc4377395b9e27395aad1738fb497738f0655738e7c67737c2c1c7343e3087328fdbe732826ef73179f4872fed1d672f0848b72ebc3bc72dcb33c729991b7
  | 8, 25 => 0x7b4e07a07b34b1e67b2695bc7b2246947b203d147b198b507b0f95c37af17ef87aec57e37adad5867aa3d6757a92bdda7a8ff5a77a89c4da7a833cc57a7fb75d7a62e0b67a2856e07a13ffdf79fb3ec579f6d08479a826fa79a5777179a04208799adc39798ded2d798224e2797f5ee4797d3b2e7979015b79734c1b796e40687962f8d9795c391e7955d3c67949b029793986a07938296d79340fc078e4906b78e3830c78dcb1f178d9dd1878bfda4378bbf1df789c2ad6788af7a57878963b786b3d5378684b4e7850aefc7841776c783d2d2f781fa0c7781f20647818ed417816f8337810f9f87810d7e278086cb877ae6d9177a72b7f77782a93776ce74c
  | 8, 26 => 0x800ae4bf800a23d08006d0027feb9f077fcb46aa7fc86dd77fb88c5f7f83de5a7f5d8b9a7f3354657f22958b7f11ce597ed69d617ecc7fc77ebd748f7eb86e047eb6beb17eadd1ee7ea9151a7e9fa0e87e97412e7e96b6e77e7e2c1b7e72e2957e60e2a57e5a9a9c7e3c94d77e36b6c17e34fb4d7e1574e87deb51d67ddf31a37dbae7047daa35057d9fb2b67d9a0b407d97c9c07d83b9e07d7ca8ea7d6680777d5662537d325bb77d2cd0197d0419317cf574967cef22a47ce80eb17ce552a57c9303807c712b527c6a27067c35fc257be7163e7bdddb4d7bbea5307baffad47ba3971a7ba16da97ba0766c7b80e3137b5fd13a7b542d3c7b51f31e7b5196c0
  | 8, 27 => 0x8475b24f845e804a845ab41b84246da6841d2bcd83cdaa1483c599b483c1e88e83addc44838127e98351c694832b476782fb36e382f8a7a782f0f98b82eaeffc82b90e12829990c4828492e0827f9548827a25978269c8a082649a208261f52482531c5d823d0b4d822ecf4282184bad81f0ba7681e7d87981d2b06381cc24bd81ac6d2b81aa0cfa817c4a51816e7302815f199b8159c9f081428c0f813523048125d7fa811c1c7b811b70d88113e31a810f4e1c80fb179980f8674380e752b880e0597d80cfcb4c80c43d4080a6c8c48090e31c807131078066f204806297bd805cdfa18058fe4e804ca7188041fcf580411435803d450f8037861e802f2da5
  | 8, 28 => 0x8893c8198887b432887d9cfe886d52ce885b0faa885174e088510a06884116c7883d24cc8838562b881bae09881a93ac87ef607b87ae263587a589c9879fef5a87918f8987904cf5875bae16873b58be873269d78717ec598717e9d386cf5e8e86b3f4e886b3886c868faa94868af636866fe38b8643b4c68627fa548618a5d08616dbd08602d00d85f8be2285f5562185cef2e685cbda2f85c2e0fc85c1109285bcac0c85bc002485b5211485a8d5f585978d0885897ed48571197f8559be488534f9418529b837851873d6850f7b648501cff384f1229684d6e3b284d0ef0c84cf6a1084c8d8c084bbf838848f919484866da58485f825848046ae84789ef9
  | 8, 29 => 0x8e49d6b58e4841488e3098568e089b8f8ddddc858ddd94a18ddaa6ad8db4b1ca8d906c368d8f5c1d8d5828008d4ae5b68d4708908d20024a8cfe0ea98cfcb9d18ce6a2e08c9478a18c85b5a78c77aa6a8c7642ed8c70a9048c5bedf68c3dd3f18c16898a8c04c0148bfead2c8bf3bff48ba73a9f8b7a96748b51a8588b487a818b3103868b2b48f68b290a058b00c48f8aff3bf38afa58588ad59f3b8a9bd1c48a70be4e8a6c67b38a4c4b4f8a4c21108a3c912f8a1528588a09b4da89fbecbd89d7c6d289d5a13f89d060f289c8f66f8984f55989752593894ff1de8944c883893d4d39893c463e8926bee389086a9b88c8c82b88bb3e8c88b9a90988b1dac1
  | 8, 30 => 0x9437885594275d7e940be96793ea337793e2dbc593d5edc893cd215b93a009409380821e932e6e92931dcbd693153cc492fa9e4192df5f5292d1b06a92c571b292895ae6927b35f992470a11923188a3922fc2209207a0849202e12891e202b791c8649a9193f762917302b3914a8958914a7507910fd66590df504e90d7bc7890cddce49093d3a0904481bd9039af98901edd429006d6d690039d048fe04d5c8fb5e1ee8fab7d1d8f884d1f8f661e618f508ad38f5059f48f3c62d48f3ac4178f3901d08f27d65d8f2605f98f1b3b9f8ef7e1808ee90e808ee2d3d18ecc1ff88ecb55818eafbdf28ea6ea358ea5ce448e7efafa8e6191038e528cd78e4d9576
  | 8, 31 => 0x99e605dd99d39a8b99ce394399cd64d499c31497998c297d995eda82995ad5a599563c2999458b0099385e65992393c398d3943e98a4944c9862da8d9838e33e982e8f25982a55529814ee2198105f6b980f797d97e97d6497dde6c797d7710f97be5b22978b310f9762411b975b21c6970c89ac9708a31496b1d7fd96a82fd09693ed1f96693d5f9638cb9c9634dfbe95e7154895e0a3e695d3e1ec95bdccd295ac450a95a5e40295a4a8c295794820956f9994956d906b955baf099540b6f9953cd03c9531e0ab952eb4db952df7759502d7da94e4db9d94e30cb294da2dad94d403e694c0cd7794bce9589487ad9d94800cea94749b47946cd978943c37c0
  | 8, 32 => 0x9f901aee9f59eb8f9f4728d49f3307f89ef636339ef5815a9ee68b7d9ee654749ec18d469ec06b699eb0947f9e74348b9e3532519e329cfa9e25bc5b9e0f56289e0c53d39e0a1d9b9decfc989dc308e29dbbe5829da970dc9d9f1dd19d94ea5e9d88b8ae9d8315249d72748f9d4aafe09d37af739d3643899d2f80129d1d06a49cfe4f8a9cbf309a9cab3c0a9c702a6a9c5b88fc9c4f269a9c2486ca9c110de69c054ce19be943379b777ade9b6ca8149b4643de9b44b1cc9b3a4dd69b359ceb9b32136f9b058dc99aed953b9aded1d49ada22919ad71b1b9ac0e6f69ab418979a7600129a52c1a09a4b933f9a29e3229a2970349a1dbcc59a140f1f9a0a8be7
  | 8, 33 => 0xa4b7d025a4b31deca4a00ff2a470ac6ca465cbbfa458ace2a448e0ffa4226d76a41588c9a3feb980a3f99482a3f7d026a3ca162ea3c316f7a3bc95ada3b9f2d3a3b8afc9a3675538a3647c0ca32c873ea3016fc2a2fe9f43a2f5a91ba2dd3e15a2d9d587a2d7f20ba2ac890ba28d5ed3a27efe0ba272a34ea2651db7a256a53ca240c6bca21303dba20ff075a1f1c6d9a1ba6b70a1a08513a18b95e6a17446a4a1691212a165c5cda14ae4bba11a95e6a10f323ca104443ca0fea9a6a0efbf9ba0eacb75a0e83a24a0e1ece1a0e02339a0d0ad3ba092526da06cb8a1a05dc122a01fc6f9a0155f759ffa91e49ff4e6819fccc4cf9fc537119fb7e55f9faac753
  | 8, 34 => 0xaa66a883aa637482aa62c1cdaa4c81d2aa43e31faa42d341aa3f1aa1aa2bea6baa179779a9d6b2c0a9c21ef5a9b8cf6da9aba151a99b7a1fa99152fba98ec51fa92da1c9a9021110a8dae501a8bf5e1ea8a0c740a89cc016a899a33fa8986b7ba84d47f9a847ba0ea8386962a82f500aa819dceaa7fb86dfa7f25ff1a7eea130a7b9be92a7b88efca7af7ca5a7643a70a75c8f04a74b8adca746ecbda732f699a73066faa70c4a83a6e0f86ba6c1a9a1a6aba29ea6a8e460a6a2d924a67872a1a657eb65a6514365a62a8022a6132c8fa606f6a9a5c16c6aa5bc0925a5b9ee98a59c8911a56e8b0da55672b6a53c4a2da50a9d38a4e67a52a4df4548a4c2c051
  | 8, 35 => 0xaf5cf58caf547923af4b498daf471de7aecbe586aec8413aaeb82acdae91a153ae8fcf2cae7c9fedae75158dae4c309dae43ed6bae253d11ae1965c2add229e8adcfe131adc873f6adb64ce9adb0b3e2ada9b954ad9157e0ad7b1cecad5c990dad4ace4ead2669fdad23b49aacf48485acdcf6dbacd46178acb9ef86acb0e69caca1d652ac8ee898ac8bfaa4ac6c1658ac631c26ac51627bac4f757cac46d6c1ac43c4ebac3915d5abff0154abf7e5ccab7734eaab6d2f15ab556c95ab5143c1ab48abbdab373481ab2ae426ab1bc405aaf0399baae54449aadba774aace3c6eaac80940aaa41a52aa97b1b9aa83b7faaa838a97aa784e8baa7808f2aa74499b
  | 8, 36 => 0xb40b0f5ab403ac8db3e6e544b3c8fd71b3c33672b3a73663b398956eb3771f77b364ae97b357b0b5b357a8d2b324df0db31e2667b31215fcb309e63fb2e3e234b2b23341b29c62efb2657f4cb25f8db5b24e9879b24736ceb2253fdcb21ec5f1b1ffbb22b1de153eb1ddadb9b1cf1fcdb1cbdb50b1c1bdb6b1b251e2b1a2150ab1835a13b1592e2fb130b85ab12eba5eb10c2803b1070b96b1015e51b0d70760b0cb719eb0c56445b0b8f47bb0ad6d8fb09af0f2b09a3e3db09015fdb07e60d1b0725cb0b070bec2b0627fa7b0488f2cb0415567b02d0e29b0213bdcafdad04cafd9aa39afbb2590afb81340afb6788fafada1eaaf739341af709a7caf6adaa2
  | 8, 37 => 0xb924fc76b9055b3ab8fae2a5b8f8e114b8e3c370b8df8eeeb8df8dd6b8d0c4b4b8cf3a4cb8a85ca9b89a4bd5b885999cb87eb8cbb874688eb8656937b85f63ecb8555efab84bdb71b838f713b8339fb6b808480db7d46b43b7ae08a2b787ccc1b7476866b739b4d9b736e016b73466a5b7128974b6f8a2cab6c1d11fb694cdebb67b9250b660251cb626abf2b61f10a0b5fea268b5fc4959b5f3f115b5eca930b5cce227b59db510b5946ea7b58a0c00b589de9db588102eb57b9608b561a01fb55bb435b5092363b4f02690b4e97c47b4da6766b4c4bc50b4ade24fb4ac8874b4a0d848b491f7ddb47fc6f0b47a1041b4758903b46f20c9b44ffc21b425d75c
  | 8, 38 => 0xbd492427bd4498e2bd3adb21bd37064fbd27dc7cbd0c1fb3bd069d3abcfba16abce89c96bcd7f6fdbcd74a61bcd2f4dcbca76cc7bc7cbc86bc515386bc47d9e8bc3cbe22bc23c886bc17c2a2bc134ed5bc016411bbf76b97bbe53305bbe2b443bbdcaef8bb9d50b3bb95ce50bb907953bb6fdbc2bb6b7cabbb5a4851bb454f8ebb3e0d0dbb31dc87bb2c19c9bb2100a6bae5d9d9bacd4725baa37421ba64d580ba621710ba476133ba41b39cba33da07ba1dfc0bba17610cb9cf19e1b9caaee7b9c93f8eb9b730eeb9af52d8b98ec9afb97db43cb97ae7fdb979f281b9734153b96f9a8bb966b376b95ee487b958f871b957dbb4b9405e3db934e569b933b6a0
  | 8, 39 => 0xc1650b4cc1645d5ac1596180c1580d7bc15482d7c11d4bd2c0e5cc92c0dc1efbc0b0bc69c0a38c74c081f60fc0759acbc063a17ec05a500ec0421041c02f808fc0259a9bc021a273c0091a35bff70f82bff41198bfefdc66bfe6a17abfd38457bfca259bbfc524f4bfb59833bfb48d37bfaffd9dbfaeeca8bf9aef74bf9a21d8bf75306abf610e26bf5fa4fcbf5712c8bf44036dbf349c72bf0472bbbef7b827bee009f3becb95f4bec65a93beb4e3e6be8be309be71d06fbe68519fbe5729fcbe480a2dbe32a82ebe291e94be08194abe03bf15bdf964a8bddde6f9bdd29778bda8c9dcbda78a2abda6d551bd9756c3bd8f8998bd8d96f2bd7576febd4fd6fe
  | 8, 40 => 0xc60c8dddc5f62cf6c5f427d8c5b520c9c5b1612fc589b689c56e85b2c56630fac55bb1dfc5311d1ec52e8f97c52da0f9c5056ea5c4fec4b9c4fea445c4e57bb7c47e3942c46cec75c436140cc4327d6fc4191416c3e4ac39c3c9d814c3accb9bc3a66543c3a1c0c5c340449ac32cd0e3c3252b22c3063636c304aaa2c2fb2b7ac2f82f95c2f821e4c2ecd8d5c2d59d48c2b2f523c2b00d77c2af99d9c2a83f56c27b7174c26cb8fbc2677915c25a74e0c25466ecc243e3c9c23db30dc219e298c212bd0bc20b8f45c2054b3fc1edba6fc1ed07ecc1dddb35c1c7c6d9c1c523ebc1b2c3b9c1aff33ac1a0515ac19f4f7fc1894602c17aef18c17007a3c16af08f
  | 8, 41 => 0xca9ea23bca8c0a37ca7bd1dbca7b257cca49199cca3f08b8ca247a61c9e741a6c9aa759bc9a69307c97c52c9c95b430ac958855bc94ff603c930ed72c92a6370c9259d92c9192cbcc9185dbcc8ecdb22c8e4f1f2c8c84904c8b9a362c8b0f236c89e46bcc8954909c87aa2d3c873acaac8601b88c85cf548c853e5a1c825e234c8216a68c8200619c811778cc8061b2bc7e4ba83c7df60c6c7d37953c7ca9682c7c9cc74c7c7c81ec7c71ceac7b2b977c7ac48c5c7a09b0dc79524eec76d3e71c7473d52c731a479c722cbb2c6f86536c6ef98c9c6cb30e1c6caceaac6acdad6c69fefa3c6876eb7c679bc4fc65f1060c6580b50c655b117c640e0a6c60de2fb
  | 8, 42 => 0xcf28b284cf24ef0ccf1c6127cf1a7f1dcf13d39ecf1008b0cf066a9acf062a3ccf016fcacf007eb0cef82bc2cee9d332cee4c0d7cecb9c12cebad0b4ceb9579ace94f10bce7a8efbce750853ce5c50fcce5011d0ce37ed61ce202aa6ce1bed47ce143b7dcdfdc547cdfbd251cdfb57abcdaca340cd987780cd7deb74cd5ba1b9cd4f726ccd3d5fe9cd0e207dcd0cd421cd087d4bcd066f78ccfc7b30ccc79892ccb9e917cca7ae7ccc897ddecc7d4d13cc6a262ecc52dc0bcc331502cc2c70e3cbf8eed9cbf60baccb9fec7acb99df01cb81bee8cb6ff4f3cb46df85cb4641d3cb299f2bcb073cb5caf82ab8caf5e128cae05b08cad86003cad384d9caa939c3
  | 8, 43 => 0xd3f7e257d3f3c9cdd3a10dfcd39c51fed39adee2d390eacbd38622dbd3803890d376998ad36d398fd35f3646d3314058d31f1a50d317f09dd30e83b2d2fca62fd2ed7796d2e7ae7fd2d25cfad2cc32a8d2bc6351d29761f8d2957c13d295131ed292aaccd284611fd27a56d6d26a416ad25ab6b0d25215d5d248e71ed240ac91d216028ed1d63304d16cef11d16427f6d1445320d134612bd1333acbd10f450ad0e8e029d0de31b2d0d46f69d0b0220ed0922ecfd08a1f2dd085ebc1d07c5804d076e9f4d0625798d02833bad013454acfe00e55cfd5dfbdcfcce651cfc6cff6cf9b7f8ecf904a01cf8ef6decf885b57cf7cc595cf741425cf73cf26cf4e17d1
  | 8, 44 => 0xd8dc6606d8d388a6d89cd0b0d86fb895d8503173d84855ffd83d4c9ad8377de2d81818bad801e35bd7fbcae6d7ecbca0d7b73497d7919bc4d771d50fd7590a3bd7577fcad74b9fccd74b809ed74736cbd73c213ed716bd2ed7119fafd710b7e3d6ff7175d6f277c7d6f232ddd6d153fad6a77078d633f60ad61de53dd61ae3e1d615463ed6031118d5f64895d5d98ec5d5d924d5d5d00441d5c93f75d5bf1147d5b3ea6fd59c3612d5877ebed56e1b5dd54f5fc2d52ec5bfd5117913d50c6c39d4ff12ccd4d0c244d4c5cb21d4b8318ed48f516fd47b2c72d46a395dd45e2d2fd45bd420d455c1b6d4396425d42ce9ffd40d082cd40a4befd4099ffbd409172d
  | 8, 45 => 0xdcb5130cdcad961cdc67a411dc4d09d1dc2dfdb8dc0e8510dc0e04eadbf215eddbec409fdbd70607dbd501c5dbd17dfcdbc7f721db99f08ddb8d9808db8b2296db8954dddb6f3891db639c74db57c61adb4d5117db2e107ddb2de60bdb1011a3daf92ddfdae76891dae6d95bdab2b808daa8bf8edaa5aa59da8a970dda80e976da7cbc81da7583f3da4adf14da441629da3cc55eda318c9ada300aefda1ffa8ada0851dad9e97b40d9e2ea0ad9ce0da7d9b865c1d9abd5f2d9a0e1bbd994a643d98e0520d97289bed9712c2ad969ef6fd969bdaed960243fd95b5cd9d954c818d94c4540d93fb9efd9308c2fd92a0cd6d9250c7dd9228f6bd919811ed90737aa
  | 8, 46 => 0xe244987de2439b1de236625ee2187725e2074791e1e34ce4e1c4d094e1c0cefae1b5fe99e1ad3442e1ac74aee16fcc23e14461e3e0c1e198e0bc3485e08f7743e08d0a92e07677e2e01c9ac7dffc3c88dfbfdb14dfb79842df90964bdf8e5baedf83c7ecdf4691f8df3fa87cdf36a7dbdf3623bfdf2178c2df0ac969df0819e0dee69337dee0e780dee0d486ded618d7ded2f66adec9a6b6deb9f428de88c1fdde881b0ade84d84ede497816de24d9c1de12621dde11b6f0de10f8f3de0e8b87ddffe983ddfca0e8ddcd7784ddcd319fddc3a734ddaf7a56dd8c92cbdd83526cdd7f7ad7dd777b33dd5a47d3dd4d1ea5dd192e7bdd119907dcf35125dcb8798c
  | 8, 47 => 0xe7ebeccee7dbb767e7d321ece7c35251e7c0b7c2e7a02226e79e2f19e77bed4fe729ff9ee7265491e71f2a55e6f9c9b7e6f69086e6f1044ae6e1cc9ee6d333c5e6c9add1e6c8c064e6bf9796e6ac4ab3e67e7d9fe668c321e64c042de64384f3e63b7ddde5fb28e3e5e2f870e5d41fa9e5bf6ef0e5b62f86e5afd28ee5af2b30e569ae3ce55d9ecde52b1046e4fc4d94e4f1cbeee4e50ecae4ce69a6e49c7424e44b667ce4375acce42016fee417c523e3e7eb29e3a70bf5e3a62815e39a7947e373d3dee36ca253e35a78a3e3574adde34b5d82e343e3e0e341d412e340f1eee3398fabe31e732ce30de157e2ed5fe6e2ccf78fe2ca680de29c64d9e25f1a4f
  | 8, 48 => 0xecdee35decd60ad3ecc20f46ecbe5085ecba574aecb98a9aecae4bdaec8f022dec646bc3ec62832aec60e4b2ec5b5d18ec44ca87ec00c663ebfa30d9ebf76b4febedb199ebe9c7a0ebdc1a8eebda1abfebbe2818eb825beaeb751a1deb4f3653eb39f3dceb09d2d7eb073c67eafa2f77eae81c10eadee45ceab87239eaa2fc4bea706860ea54a58cea276c20ea1bb46fea16fc56e9d6bf0ce9c0f20fe9ab0e4ce99af991e984d8d0e9584c1be94ff632e94c0e30e939391fe92f713ce92d25d2e90df6f4e90b3ae8e8e3ca58e8d7e699e8d042f5e8c77f7be8c4989ee8bd07dfe8aaf4b7e889a228e881fb12e86259d6e857e6fee8525402e80e8238e80149fa
  | 8, 49 => 0xf1c94494f1c84ed0f1769a1ff172e476f13d7a3ff135b516f126e1b1f10bdd34f0fc4a45f0f7fd06f0f32d2cf0ec0146f0dd42dcf0d7edb4f0d797c8f0ce56a5f09436cef0934123f03cde6af0157bedf0156abbf00fc905f0071496effc2559eff004d8efeb735aefd65e34efb8fdeeefa7beccef9b1310ef97b895ef8f37c6ef85c360ef73e688ef662291ef327122ef283debef27e4e9ef1d95d8eefdf988eeefd385eeee3b39eebc43bbeeb41164eeab655bee782634ee43f5cfee22f1ffee00959bededdcd9ede15b92edda213aedcff53dedc4f7a7edb2c3c1edb1d2a7edade1a8eda27274ed7cf009ed5202eaed51a0cbed358e89ed2437c2ed130f58
  | 8, 50 => 0xf67ba18df6565e55f6526097f643d2fbf6229906f5d6baebf5d2c833f5b2cf65f5aa601df5a0e71cf5853725f5831038f57f4b54f57d1ce4f5661d64f55efc3cf55c5380f53ae9b1f5202703f4ea3e47f4db1c47f4d38b34f4c894c9f4ba5e65f4a40a2ff4a33379f49d6686f4970013f48bb81cf48a78ccf4798e70f47623eff474d105f46cb4a3f469ee32f44d8a09f4322481f425891bf410df3cf3f424f1f3ead887f3dc8fb3f3a67c16f3981239f37e64e7f3745078f372087bf3653325f35e01b5f3487db6f32ff9eef32c8069f3175439f2e91517f2e03642f2d084f8f2968215f2855511f2825c92f23d26d4f22cdd5cf226f9d2f1e2944ff1e01a00
  | 8, 51 => 0xfa9bb945fa9b92dafa9860f4fa8461d7fa76bac0fa700885fa471985fa1df100fa1a7c98fa187169fa14f06bfa0a5fa7fa093a43f9faffa6f9f6c0b1f9f41b03f9e214e1f9d82418f9b92b9cf9acc583f9aa16bbf9a5fbb8f99e8801f9946ba5f98c82a4f98822def95d091ff9592828f9473e25f9365933f90e0636f8e7a68cf8daee3af8d54773f8ce2ef2f8911761f8766982f8553e54f84ee267f84c6383f83f5917f8363a77f826a49af80c4338f7e6f7f4f7bca8d4f7b88ba1f79967c6f78485d0f76c1244f7328187f72cb833f72ac1d8f7210c8cf71ec838f71e47cef6fcd6dbf6ea11d2f6e76310f6d0cfe9f6c7367af6bce008f69ecf22f68967f1
  | 8, 52 => 0xffa4205eff6dc175ff582102ff3e1974ff2c24f0ff27e135ff026948fefa3562fef87e2afee82dedfee27110fec88cb1febc9960fe8f4654fe869115fe7dc953fe74c8d6fe658d87fe41ea42fe351be3fe23a2cbfe056db2fe0494befdba94c9fda130ebfd9c6aa0fd8a3d9cfd5b5e83fd49be74fd250e4ffcfd1080fcaf72d9fc792c06fc531bd5fc3d2b12fc3a022ffc09642efbc6df05fbc04d38fbacaf50fb6f9786fb648900fb4b41a5fb3929e9fb3064dbfb206f41fb111f9dfb08fe8cfb0731f1faf2efe3faea3f8cfad1131afabfd907fabb3416
  | 9, 0 => 0xcdb76c20cb7f9e60c9e75990c7b48040c773f860c425ce80c2eb5470c0f84510ba7af270ba542880b2d4dd00ade4b3c0ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a5c79e50a39e9750a39349c0a332f510a1fa6d609eeb98e09ba04ca09a6b3ac092eec6b08ef3945089092cb085b85c80833f081075bdb93074f616d072f7f9a06b05b56069910f80681adb40642e70005dedabf05d2733205bab0a90576d511053879fc04f8aa7204b6598804a8654f0455b239044a3907040b5797039fa6b50383e8be030285c302e8416a02bdf6fc02aad2c5029f3d0302364b0c02320f3201dbcf0801db85a701b0f80c011ae94c00d286c1004d5d9c0028e6e6
  | 9, 1 => 0x19cec2211935d7e5191da0511915790f19056fde18f6971718d249fc18c9b76418a4f3601881c592184d87b417beeb92179e9253176351df173b990e16f31e52168f19c1165c071915f71aa615ecdf7b15b7fcdd14d876071480c309143b447a13d5d67113b6b7da1398ef50133f3a211277236c126580f812621fea1247a9f012409c62120a6cec12034bf41201c57111f9607711f56dd811a74fbc1147512f113f09bd113c5a301134d98b11337061102bab53100673930fd78a7a0f9b2f460f7d08080f3fa5900f0eb80d0ebc67fb0e703a800e65393f0e5087eb0e4252850e1e05440e1ba54d0ddd637a0dd52f760dcb36fc0d0bb3830d0a4b990cf079e2
  | 9, 2 => 0x281423592812935527ca2fab27acf03a27792648277001772768b492273b1ed926c574dd267cf716264ef7d7262904c125ebc9f825782acd256c840d254a64ef25050bbd2500638c24ebbc0224582c842404345a238643e12337f35b232c4b1422a83ace229d6336224ab559222e065121bccc4121a3d85e219f2acf2146ce7920d53b2f20d44a15209f6777209e72431fe0c7f31fdcceb81fa127401f8b13d91f6c42e51f233dd11ee09f861e7441cd1e68924f1e1770491e0386531d4925861d2ad1231d0757211ca7503e1c726da01c4f9d401c1abaa21bfa5e071bf02e491b9102e91b840dc81b7a5e6c1b23c1681afe2ed51ac0a6871a69146e19efd7ff
  | 9, 3 => 0x38c2027b38bbdbcc38b598033856a6863800191237ea860537933a55378ef45c378e462f37839df33720d79136dd761936dafc0136b8da2f36703f89360b263135fd664935d682b235bf7ce5351f28e73517af4534ea464934c5f95134ac1e7b3464a5e434241de43420a59d3415ef49340a2dc333ac83ab326090e2321af59831aa4f8031a9088331a69105318d6ed7316461b03157935130c34cd82f749ad82e96285a2e33970b2de250752ddbe40d2ddbcebc2d504eb02d3767d92cdfb4db2c82af0a2b7b79682b76e7e52b6edaf12b6555b52b61d0852adb030f2ad9f8932a8bda8b2a709c152a4383fa29f9383f29c14690299e18fb292cd5a028cb332a
  | 9, 4 => 0x46f51a2c46b54ddb46ae797946ab6fb446770430465f8381463cde9f45e5bcaf45af40824585a527451dae94451c491b4518904744d25e4544bce07c44542e9c43fc7b9e43d559634299077f4253599642393a3b4237a2704210a9cf41e7391541bf3ebf416b83fa4127055141063c8740f88bfc40967786404f1c0b3fd8e4e73fbedfb43ef803273ee9460a3edf9d383ea9d6383e95daab3e921bea3e74f39a3e56a3be3de0fba83d99bdd93d9880a53d48c3e73d4653de3d32d4f43d2a018d3ce4cc763ccdfadc3ca7db383bef7fd43be217903bba9d363ba34caa3b22e05c3b20fb1d3ab903833a9b4ae03a7f93923a5d6d8d38fc484438fa1ff638d28ff3
  | 9, 5 => 0x55dc0d5c55621699554859df54faa4b654f5f61854f324d154b6e61f5401933953bac46c53af9a6d5341743e53294e915320374052f4ce4052c743405288adbf5219998251e8ca485146eedb5103223250cb1e2150b08bd550361d054fd860234f3dc68f4f39edd34f1cdfd54ef8d9b44edcff114ec859be4ddd2f934dd07a924d7bc6a14d654bd94d38e2494d1f0d0a4cf43aa64c976bcf4c7f976f4c7d4ff24c439c554be5c7424b8cf7014b86e4eb4b7de2204b79a6c14b68370a49d0dfe649b3ae9c495d0464493fdda948f21333489a60354881287348729a87486d07e2485d335648262bfc481b445247f1495e47aa86504750e8494732c7a146f9354b
  | 9, 6 => 0x6176ff936169ebdc614d9ffe612961fc611f4c9560e2837260a107d46087bb9c607c14dc600ff45b5ffebdc45fe492575fc8c0f25fbbd8765f63f7835f0070025ed814615ec4e5225e8c5ad65e76f40d5e2e4b655e10b92b5d9313835d3e274e5d3c4ef45ccc07455c99a7b05c7870785c2d31435c0c4ff75c09abb45b5de9415b2f269c5b15cded5b12b95a5b104e755aec5f875adb6bd75ac7d1315abc8ed05a45f78f5a181b2459f2f1e859e3bf5459bbd97659abfaa3598c0c5659287c475913172258e90c7558bc5bc658b64397589f77d05895d9fb5843cc14582fde0a5829b97a5709eed657071c3856fe4ce656f672fe56d4b94356cab362561caa3e
  | 9, 7 => 0x6fe334a96fd30a5a6fbcfbd86f8c921b6f7703606ed6db286e9f6f316e6db0cf6e6a8c936e3421c46def1a866ddf9bf86dd68e346d7021b16d628ebe6c9c95426c7230226c3fb0cc6c2af9786bb40d5d6ba28d866ba066106b84290b6b6945db6b5baa416af4992d6aad1ab56a3978db6a14a46469a5c55e69a020e9699123f169536e43694327da691c354e68eb74dc68b014cd687be4eb683a42c966d094fa669917df6656b49665a9e55465a3f96a6591c777658d4dec65386bc5650d0185650cbb0564d81ee764ac708d64a6687d645a3edd63e0daa363d5964c639c5e32632cf8986325c53d62afc586628b0a716288b717623d59bb61ea5a3f61aab76f
  | 9, 8 => 0x7acfcb227a915ed17a741d907a4a86af7a37b46479ef32f679eed83c796de2c7792beeea78f08c7778eb9e89786d81a278684b4e781bbe887801612177fa70a877e7dc9d77e6dbea77dfc55977a9c1b977633e3076cb20bd7699485275ae762f759d19207579939175735c0b7551ef977546e97a7530fefd7502e8dc74ece81374e5cf1674c0da7074b531aa7470eef1745588a9741349ff740bd91373c163027380a7b37374bfbf731cf74a72f5aa14728c92bf725b97fd72419333723112c271d18b37719cf3e2716535897135a93b712eded3712e11c771246430710a519670c988ba70770415707317f8705be07b704ce451700d6a296ff842d26fefbffa
  | 9, 9 => 0x878f7c00875b116a873abcfc873a7812872cbe0d8679d8ee86796711863e8dca85c35f4885b9e68085629b1285573ec78538b80284d0837784a4eb098478af1884554d6184515c62840c8e978407030683f51b8583e4fb9b8379858d8378db1a8335bccb8300da2d82bd2cd382ac50fc82912c5381bb00838198f2928190ace981825f16810451b480bf2f298033a9f3802bb5fe8028538a7fd0a08c7f4e6f717f4d59737f3218677f2f86cc7efd35c97e66cd0b7e64327c7e5a618e7e439ce07e0c7f7e7dc503057d64fb7a7cf8daf97cd1c3137cb16c777c9ce0757c5139427c0d3f887be6454e7be224367bad41987b71e4607b4f81ea7b1a9f4c7ae03e11
  | 9, 10 => 0x93ba6e8c939b4d9093584f5a9354b5ac9346bebb9315886a92e0a5cc92b76c1d9157c47a90e1f93d90be5f3490bdf752904481bd903cbd4f8fc230028fb699908f7e68f48ed83cbc8e8a72468e5e09e08e32bf488e00993f8dc667328d9478be8d8e402f8d8d8c8c8d6e6b038d61daae8cf9d90f8cf5db518cdbc8b78cb9dfe38c7642ed8c723bd18c564a1f8c2076f38bf3a3308befe8d58bdf99858bd5dd3d8ba0fa9f8b4f4d1d8b46ae338b45add48af104c38ac063088a4c21108a31c0758a0f11bd89cbc85889bacef389aa20d689a80555895fa7d7892ce3b588e6eb3d88d0581688b2f42888abd623888b5770887fc31787e9704487d00183879fc4ff
  | 9, 11 => 0x9fda778c9fc89ce69f7083209f637cd09f0fb9b49f0c4dd99ecfc9539ea399339e6b37349e183a729deff6499dac62129d99e6009d88b8ae9d7dd3be9d6503629d62240a9d5b548d9d4346a79ced26b39c94d7af9c6b79419c65f4d89c5973369b8332a39b2729919af246f39aea32269ad2c7c09a6fb1559a1f044199f3538199563c299953801d9953237f9949073c98a02c33984fc932984cbd8b9821e4cf980b978697dd934797d6b4e8973ed5bb971b78fa971576b39709bc7b96dc0b25967b3d7a964c4d8f960d559695f65e1195d9731595d4c3d695cf9faa95cb0bc995a5e402959bb70b95265a0694c20398942e693393ef512a93ed392e93c248b2
  | 9, 12 => 0xaa29230baa2703f5a9e30e3aa9dcb0daa9dbb072a997de53a91c8608a9167427a8eb66f7a89baf21a87d0737a854886da8482499a82ce72ba8249728a7f8b90fa7ac2611a79a44dfa77b5b1ea7451c10a7325707a7024aefa6fd7469a6def6c5a6dab89ca69ea38aa68bbc41a67510daa669c0eca657a704a5f919f5a57b97f7a54897d8a50cc8eba4df4548a4b69610a4a1cf37a47f68c5a47ea171a466817da3bc95ada3bc08eda3a5a005a39e54dea390573ea38f0294a3554295a2fc6048a2f22a65a2c55693a28609e4a2856c09a249709ba2403ff3a22ad984a2289a96a1f93924a0cdf1f5a0ae2d00a066b876a0580e3aa01ea3699fe9c0cb9fdffdca
  | 9, 13 => 0xb9274161b91e934cb917cd8fb90d1ed2b8df237ab8be9dd4b88e0927b88bf100b87c35b6b85770afb82aea57b820a032b7f3667ab7eb502eb7c26ea2b784314fb72ebb25b6e81122b6b32e84b67f7548b63c66bbb5582d9eb39e68e9b382bb9bb3726036b36f1e86b359fd8cb3294770b2eae545b270e6dfb24d61c8b1b9b89cb1aaea36b1a8d921b148f2b8b0dcd237b0ba412eb0aebb04b08cf840b0855e90b067eec2b035944eafc973cdaf807fc0af262ccdaf21b495af1936ebaec60e88ae29fd9bae13f666addf54d6add2a1dcacb3705eaca2e0ceac857047ac7ca0cbac77cf1bac508da9ac0707d9abdbde47abb7412cab7cdb5caa8f5ebaaa2ddf2f
  | 9, 14 => 0xc77828bdc771ec86c749d4ecc6c9e3c3c5d0c19cc5abd254c576efb6c546c45ec4b79624c4a18a62c49695d0c4565a7bc401c7bcc397ce49c35c2706c2d407efc2b52f91c28895cfc25b793ec24a4dcbc24687fbc23db30dc237ef4cc21dd314c2054b3fc1cbcecbc1c961a3c1a17268c1947f05c16c4e23c14a58c9c0b1d38bc0722be1c03a141fc01f313fbfb875e4bf932072bf604b5fbe98e935be9151c1be868e8abe11b714bddcf81dbdbf2075bd501a59bd1587e2bcfa3e40bceb6dddbccd30b3bc6e877dbc493651bbb0fca2bb9c2f88bb73ec4ebb66a200bb3b46cdbb20f5dbbac266c8ba7e2584ba5dd02cba0e3229ba094e04b9fa876cb94a71c2
  | 9, 15 => 0xd4c7ca2cd46d5c29d4324ea5d4029aa7d3cdb809d3803890d37d19fcd355a870d3423e67d2ef3c3dd2e9667fd2e7ae7fd2cc32a8d2ba599fd259793ed220727dd1dbef12d173f76bd157a9bfd1483b95d12c9509d12bc040d0cbe84ad0a58c92d0a04b2cd05c516fd051f780d051e180cf7e615acf7e006acedf3565ce4b81e8ce325957cd75390ecd087d4bccf611f9ccf3707dccaea0ebcc8c9805cc69665ecc33c070cc207784cbcdf003cb510693cb4cccc0cb206206cb0bf4d2caf95395caf439b9cac83b74caada87dca247a61c9e4a8f5c9bd6a53c96d9aafc9124c53c8aa0be9c88e04d1c87dfbd2c87457efc8437e0bc7eb5986c7cb81c7c7b2b977
  | 9, 16 => 0xe2b31bb3e2699555e1daa23be1b418c1e191a92de0eefaa5e08b28c6e0829139e052c65fdff6d8e6dfdc66f4dfb16006dfae7212df632782df56bf14df2178c2ded08536de94ef80de8ea551de6e8c22dd9f0674dd5b127fdd4e61d9dd22bd04dd0c6428dd050423dcdb46dbdb9cc1d4db63d939db11189edafe6b30dadc3600dad65516daac66e7da8e8f9fda67937ed9d8a0c6d9ce1a0cd9c0e074d92f797bd8f4014fd8d0333cd8c5c4c7d8bf007fd871b4d9d8671f8cd86398a7d85ec19bd859a446d7e537bfd77fa040d76b586dd744e4e4d7381921d72f0852d6f0238dd6e75f14d67b3e93d66c388ed63be9efd619b7ccd5a17579d5958f92d548069c
  | 9, 17 => 0xef56e089ef463ff4ef115d56eeb4e51bee68f259ee4e9137ee43f5cfee142498edf6b044ede3383aedc5463eed92bf7bed58b0b2ed538c8ded407379ed32a3f2ece6f70aecba7b05ec9d5f6bec72f9aeec49cb77ec02065ceba13039eb96dffceb6e52dfeb55d4d8eb2abf7bea993629ea77234bea35bd9ce9fee090e9c1df5de9bd9797e9764001e9517716e914d6c4e90b13e1e7c3012de7b46f4be7a23e5ee7919837e77765bde7484ecae704aecbe60659a2e5b9764de58ee174e5010fa0e4f29f09e4f1973be4ee52bee4bcb49de4b8fe11e4a76f22e499b796e492b242e47b830ae46ec61de3e7eb29e3db6be9e3db12a0e3c8df3ce37f53d8e332d417
  | 9, 18 => 0xfd5618cafce40bcffcabf12afc481500fbfd5c64fbb7c077fbaf7905fb8c9ad2fb7f6cb6fb4a8a18fb14a5fdfaea3f8cfa9c1a9bf9eda84ff9cf5244f9c879c4f9ba545cf995f551f98187cef96c2465f9305a69f929d4d0f92147e3f9124805f8264abbf7e6f7f4f7705476f7114f97f6cfe251f6ba45b7f6968bb6f688217bf67dde08f5d284e5f5ac3368f589f083f581aed6f55ceb7ef518ded3f50052a3f4ea3e47f4d53b27f4d26aa8f4abbd70f4248038f3ce2ea3f3b0927ff3481209f33a7b26f333378cf2d80fa1f2d2750bf2c7170bf1f69549f1ebe716f19930d4f1551f9cf13a3c62f1153a6ff0cb414af0ca0198f0c94cbff09436cef0556a5f
  | 9, 19 => 0xffd6578fff56c83eff4ee851ff39ff32ff05d0b9fef6a1a8feac32b2fea82cddfe1aa226fe02d276fdcbb131fdb8ff45fdae81a5fd98d448
  | 10, 0 => 0xfbb07c3ff1b3c92fd54d50f2d292fa8ecbc2a3a1be137c31b777c4cfb34acaf8b2f317faac905a35a4f402a5a31aba40a11191f49222e77085e9baae7b9511f571b493586aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e23343d60ba31caa44b2eaf12402a92cbe429b90324227957f715d5932113753dcd12859ef011f2fca40ebf39420c51f0e90542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x815894350c40600000314c920400000460c52048750c0690d4068641e455144037250d430064067250d43002408874c4068c5406000000000000a8641e455144068641e4551440887504069054038250c0690d406001d54350c3030010c6110d303000000000000787504069054066250d4550c40887500069014088641e154544038050c6110d403000c9460c5304000000000000000000350812028250c6110d403000003508520500000204852028750c6110d4036550c6110d403000853508130200000000c41010000000084100
  | 1 => 0xb4341e6250c4088250c6010d4088641e05414408001814350c3037250d43055406805894350c4088750c0690d408705c56250c408625d54350c408874c0068c14088250c0690d408654c1454c0408815894350c408874c4068c54037250d43015408355c1631154088641e354d44068641e354d44080000000000004001894350c3034341e6250c4068250c6110d4068641e1545440600000000000098750c0690d403625d54350c406805894350c4060000000000001059894350c4068641e354d4403059894350c408
  | 2 => 0x1c0464d5308001d543006306001c1430123080001d0690d30800019048d430800105460c53030001603812303001d543002308000160180e3060011d0540e308000d936012303001894350c306000dd650123030010c0690d303001894350c3080005d65012303000004350c2030005504854303000160080e308000000001610400059160123060011d354d4308001d5415043060000000000008000000000000c0001e1545430600019060123080011505812308001c143006303000166250c303000c531012303001c163016306
  | 3 => 0x1600812308000166050c3030010d43015308000d5018d4303001c143012306000160180e303000060381230300000000000030000000000006000150381430800195454c03080000000012104001d843406303001813550c303001c9430153080001d0685530300115460d5306000000000000500059160123030001e455143060000000012102001853550c306000550381230600000000021020005d0690d3060000000104104001d5430123030005503854306001c56550c3060011501914303001813550c306001813550c308
  | 4 => 0x1c5430123030010d43006306000000000e107000c1300123080011d054143080001e354d4306000166110d306001c94300630600016415043060001e164d4306000000001610900000000061040001e354d4308000166010d3080000000006105000166150c3060005d0690d303001040690530600016405003080001e6150c306001853550c30300055068c5306000000000e105001c56250c308001d543006303001c1630163030005915412306001c535406306001c5430123060000000012107001000690130800059048d4306
  | 5 => 0x1c44340e303001c143012303001054100e303000c5310123060001e354d4303000000001610700115460d5303000164150430300000000c91040001e45514303001893550c3060001d0691530300195314c4306001956110d3060010c0690d30800055048543060001e6550c306001c5430153080010406905303001893550c308000150481430800195304c0308001c9430123080011503914306000d5048d4303001c56250c30600059048d430300055038543030011d354063030001601812306000166110d3030011d05412308
  | 6 => 0x1cd45514303000150080e308001c5354d4306001d84340630600115039143030011503812308001d843402308001853550c308001c543055306001c543012308001950590d303001d54600e3080001e36454303000164350c30600105460c5306001c14300630600195314c43030000000006109000166250c306001c54540630600101460c1308000d90485430300055460063060010c0690d3060000000012105001c943012306001c16550c30800016314c430600185611153060001601812303001cd4540e30800195058c5306
  | 7 => 0x10d4305530600115019143060000006815208001014000e308000160540e30800055058c5306000dd65012306000d904814308001c9430553060011500914308001c16250c3080005d65012306001c4464d5303001c9430123030000203812308001c545514306000164350c303000c4068c5303000166050c306001893550c3030019505905306001d54350c3080011d354123080011d354d4303001c4434123030019565012306000d5048d4306001c135402308001c063515308001c5454c53060009d068553030001e6550c303
  | 8 => 0x1605412308001c163115308001950590d306000d936012308001c1354d4308000dd1540e306001c0434123080001603812308001814550c3080001e3645430600000000c5104001d50600e308001d5405003080001e364143080019565012303000d9048543060001e6150c303000d5018d4306000060381230600195058c1308000d5008d43080010d430063030001d06855306001c44340e306001c5455043060001500812308001d543015308001054100e3060001e154543030011d35406306001c943006303001c04340e308
  | 9 => 0xdd1541230600000000c1104000000000e1040010d4550c3080011d650123080001e05414308000dd15454306000550180e306001894550c3080011d354d4306001d5314c4306000000000e102000c1454c03080000000012109001d543012306000c4068c5306001cd455143060001e6250c3060010c6110d306001c443412306001d543012308000c0068c13080001e164d4303001cd4540e30300016038123060000000000002000166150c3030001d069153060010c6010d308000d93601230600016454023080001e6250c308
  | 10 => 0x195059013080005d068153080001e6550c308000554100e3060011503914308000c5354553060010d430023080011d15412306001c9430023080001e064d43080011d15454306000166050c3080005501812306001d5430553060001e6050c308000dd0540e308000161540e306001854550c308001c14540230800115460d53080001e45514308000c51540e3060011d354123030000043012208001956010d308001d56150c3060000006855206001c4464d530600016314c4303000551600e30600055460c53060011d1540e306
  | 11 => 0x195650123080011500812308001954550c308001d54350c3060011d35412306001156010d308000164540e308000004550c20800101455003080005541012306000d5048d4308001c16250c306001c143055306000d5631153080011d35402308000164350c308000166250c308001c543002308000dd054123080001615412306001c145514308000dd0541430800016304c03080000006915208001d54000e308001150080e308001d56050c3080001503812308001d5304c0308000d915504306000c515412306001cd4540e306
  | 12 => 0x3641220300000058122060000043006203000003101220600000354062060000065002208000000181220300000464d520800000304c020800000354d42060000005806203000006250c2080000064016203000004540e20600000314c4203000000381220600000460d5203000000581220800000154542030000041406203000000590d2030000005806206000000010c103001cd45514308001c143015308000dd65012308001950590d308001956110d30300000630162080001d65012308000166150c308001d540012308
  | 13 => 0x3540e203000000691520600000054142080000041012206000004540e2030000006915203000000580e206000006550420300000650062060000016012203000004540620300000464d5206000004600e2060000003914208000000080e2080000036454203000006050c208000004551420800000154122060000031012203000000010c108000000580e203000001545420600000064d4208000000685520300000059052030000040012208000000585520600000058552030000043412203000000180e2030000035406203
  | 14 => 0x4340e208000006541220300000434062060000006412208000003645420600000019142060000003812208000006250c203000000581220300000454122060000060016208000000590420600000314c42060000065412208000004600e208000004350c208000004551420300000464552030000035412208000003140e206000000180e20600000058c4203000006110d2060000015412203000000690520600000464c52060000003914206000006550c2030000043402208000000601220800000415042060000064016206
  | 15 => 0x31455206000001540e203000001540e2060000004814208000003641420800000454c020800000454d5208000003040220800000365142060000004914206000003001220800000058022080000003812203000006250c20600000068c520300000164122060000016412203000004600e20300000654122060000041412203000006501220600000314062060000036514208000000181220600000069012080000000812208000006550c20600000354d4208000006010d208000000690d203000004540220800000058c5203
  | 16 => 0x36006206000004340620300000009142080000005412208000000540e208000004301220300000018d42030000004914208000000485420300000464d420300000460062060000031406203000003541220600000464c0208000000590c20800000068d52060000003914203000003540e20800000455142060000063016203000006050c2030000016012206000003641220600000155042060000015504203000006150c206000004101220300000164d42060000065012203000004350c206000006500620300000464d5203
  | 17 => 0x610162030000036412208000000590d2080000063515203000003600220800000654c420300000460552060000061016206000004600220800000405002080000036514203000003550c20800000314d52060000046006203000006150c20800000460d5206000000591520300000068d5203000006150c203000004340e206000000600e208000006110d20300000164d4203000003601220300000058d5203000000590c20300000058d520600000464c4206000004140e2060000041504203000004541220300000654c4206
  | 18 => 0x4051520800000038542060000016514203000006351520800000058c12080000036012206000003600620300000048d42030000043412208000000580e208000000381420800000464c42030000063016206000003650420600000008d4208000006500e208000001600e2060000016514206000003141220600000460c520600000059042030000046415208000003641520800000154062060000041406206000003541220300000464c52030000005915208000000590d206000004100e206000006401620800000068d5208
  | 19 => 0x45406206000004141220600000058c4206000003040e208000004140e2030000006905203000004301220600000018d420600000454d52060000004914203000004340e20300000430062060000061515206000003550c20300000414c5203000006050c206000000385420300000454d5203000000690d206000004540e2080000046455206000006550d206000006011520800000365042030000036500208000006550c2080000001914203000000010c106000003540e206000003550c206000003645520600000354d4203
  | 20 => 0x5915206000000540220800000048d42060000040402208000003140e203000004541220800000058c0208000006550520600000314d52030000043002208000000590c2060000065504206000000485420600000364552030000065500208000006500e203000004601520800000654c520600000454c1208000001600e20300000460c5203000006500e206000004000e20800000068c520600000464142080000035455206000000590520600000068c1208000004605520300000464d420800000434122060000046454203
  | 21 => 0x314552030000005500208000004541520800000058d520800000460d520800000058c520600000304d520800000654c1208000000690d208000003540220800000614d520600000304152080000005900208000004645420600000314122030000005815208000004100e2030000005901208000001540620300000464d420600000414c52060000060515208000004341520800000404c12080000045500208000006351520600000654c020800000460c12080000006514208000003041220800000650122080000036012208
  | 22 => 0x54103000000011510800000000c01080000000114106000000000610300000000d5108000000000e10300000000021080000000101108000000000e10800000000551030000000016103000000001210300000000d41060000000100108000004145520600000430552060000035415208000006550d203000004351520800000454552060000063115208000004041220800000655012080000043455206000004040e2080000040415208000004301520800000604d520800000048d4208000006550d20800000464c1208
  | 23 => 0x11510600000000d4103000000011410300000000c5106000000010d1030000000115103000000010410600000000c4103000000001410800000000d510300000000c4106000000000e1060000000105103000000001210600000000c510300000000d51060000000114108000000001610600000000d4108000000010d1080000000006106000000001210800000000161080000000054106000000010d10600000000151080000000104103000000010510600000000c11080000000055106
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 52 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80100000
  | 5, 0 => 0x40602c040240a0240602007004010180501003
  | 6, 0 => 0x9023054220842007c090781d0701b06c100681906017058090541405013048110400c03c0e0340c
  | 6, 1 => 0x6c340d02607c3306832084160c4210c02f08c2e0b42c078230ac2308c2a03c240a8290a02709825
  | 6, 2 => 0xa03e0f43c06c090982e078260ec1f08c140e839070310e0370c4360400c0603508c2308c2200c13
  | 6, 3 => 0x90841e0a82c0f829
  | 7, 0 => 0x9c57040561545414c10148511403f13c4e134481302312c4a1244811c461144410c42104231003f
  | 7, 1 => 0x1bc6e130101b46c1ac101a8691a06711c661946418c621846017c5e1745c16c5a14c4808c5016458
  | 7, 2 => 0x20c4820881200641fc271f8471987d1f07b1e85d130790b06d16c781dc761d4740fc731c8711c070
  | 7, 3 => 0x268942648f260972549611c9522c8725093248912408f2388d2307422c742288922087218852107a
  | 7, 4 => 0xb06b2acaa2a4a827c4729c51298a529094198a3288a127454250a027c542782c2744c2708b26c7f
  | 7, 5 => 0x254942f0bb284ba188b92b4b8150b72d84c2d4b4270b32c83f2c4b027c822bca52b8ad2903f1c8ac
  | 7, 6 => 0x32cca1dc941d0c9320c21f02c1e4c72c0c6314b1310112ecc3308a1304c02fcbe2acb82a4952f44c
  | 7, 7 => 0x104da130d9360d7150d62544c3547233c410fcd408cd315094218d208c2334447254d033cce334cc
  | 7, 8 => 0x38c550fc5a148d6130e2254e1138e0120df2f8940fc9d3385237851374dc36c941384711c8227443
  | 7, 9 => 0x11cec0fcba20882194ee3b447208821ccec3ac743a8473a4113a0e7164471dc5a39847394e413047
  | 7, 10 => 0x11cf23f4bb3f0663ec273e8483e44c3e0f73d8f53d0941f8f33c8f13c0503bc482e8ba0404c12073
  | 7, 11 => 0x434bf1444712c4f4303f3e0272550b3390a3c509421074190514d0440d0240427400ff3f88629823
  | 7, 12 => 0x2e518294b619c810fcbf1891709c5e2f516198091c915188511091444c5744847444a74410a43d0e
  | 7, 13 => 0x1f03f4751c22c7908c4214c474043f3c51b2082c2f8ca130541f0ba040792fc944686a2f44c46410
  | 7, 14 => 0x1d0484b52c4ad2a4a4d34a1271c08e0412649520491234890f4652127483460d3201201911f3291e
  | 7, 15 => 0xb0623853536ca2130094d04c4ccb7040513d90a0453239c9a265314c0ba040974bc7411d2e198ef
  | 7, 16 => 0x4613c2553b11c942d4272cd3a4e4471541111ce74e0592083f4dc511b8ba38048254474d85545451
  | 7, 17 => 0x194743b9442543f145322252433cb450d4234141500bc04494118e7194ee4fc590b13e4f4b91cc47
  | 7, 18 => 0x2ed03530474c94b3442c1d14a0fc121d1493bd291502c27548320b427454250b051cc62454651454
  | 7, 19 => 0xfcec0b0ed551531e9525446127410130951455005cdc1307453c9d0b1031f0111bd4e1b09553486
  | 7, 20 => 0x2e4271d0b62742c568985642c1ec542e496131091c8b631d580fc2c21c4724157444a7231565543f
  | 7, 21 => 0x5945114caf0b1255901058c505890f5856011cb757d5e1d874494be2a15d570821b852208942795b
  | 7, 22 => 0xb1085b8c43396d410705b043429295acec1dd6a13cfe29969251252e8271216843d674a5664c874
  | 7, 23 => 0x130471e910384513c8b336ccd438e05c10d530771014b52cc21f90a0b1151b56f36c3f1d02c08c10
  | 7, 24 => 0x1d1762544722c3f50c432088f5d4f1458740fc870fcaa385743b0543804c5ccd21e17208cba2d971
  | 7, 25 => 0x144a51f8a43bd7f5d57e11d7d1d1014c84c0b17c5ec4c3c8ba3397a0410150cab5e447151785dcba
  | 7, 26 => 0x36d2d2e12c11c8f49c10151831dc4709cad3bd226095b398e509c52604b41d0854985427c1060010
  | 7, 27 => 0x444a73d074209870404c2e9864f93d19982308ca11c772e810145314c051615842eca111d744b82c
  | 7, 28 => 0x444a708c234b84f1989d108cf131883e474250d3
  | 8, 0 => 0x1303f6799d6419c09d9b669990fd8e66197659956504f11d936483f6459063d8e6343f6318b62989
  | 8, 1 => 0x4c99e515b36c9b163db00b1af120ba6b9ad6b1ab6a9a90b0106a1a713da6695a468da20b1a16819f
  | 8, 2 => 0x70995705c06fdb56f9a86e5bd66c3f6f19467dad634106edba2e99e6e58a6e1ae121b76d84f6d5b4
  | 8, 3 => 0x749c9685d1741cf7382c7344f7302772dca041c90419e7203f71dc66e5c565dc470daf63827625a0
  | 8, 4 => 0x785e077d8a779dd72c9d09c3f760786c07709dbf7719376dda639d9209b7761d7759d5750481e1d3
  | 8, 5 => 0xb1d57b5de7b010041957ada27a83f76de97a04c4c9e71b882799e57902c040661e1d978dab7884c
  | 8, 6 => 0x7d410339db735f409db16a4277cc2c0b1f20b19e7c5836842c041bd13d930b02c275f07bdcb041ee
  | 8, 7 => 0x800820fdff7484c7f9eb6c5d80b1ae7f5997f1b97edfa11df97e02c0fc2c7084c7ddb0251d9769f6
  | 8, 8 => 0x82a090b20881da876082818478143f7edae7d1f37242775e040409580c477344880a017b82c1dc23
  | 8, 9 => 0x7301009dd87620184e007a212845e56f4278418a83da9838108360c040746bdf20fc947b82782db2
  | 8, 10 => 0x420f499b81e22087e1e2e8108761c0b02c13df486e1a042058661885c27642161dc2c8561409dee
  | 8, 11 => 0x1222b8a9de8a5f41222880c1009daa89dd6791e18984709d8a7fe2565c2711e24766230fe22885d7
  | 8, 12 => 0x65d9019a33121d68c8278c6308bd9c0b1928782c7620d7ecce1d1fb1222e6edef09dfd8b5d98b21b
  | 8, 13 => 0x8b5bd76e3c8ed94655998bdde7123a895ca8e44f0b18a8e1af8de368d5a8659d96742772de88d02c
  | 8, 14 => 0x6d9aa8d5c970a3f041aa74a3e861e66e5f472e371e04875d8c1ddc1275a7041ee629de250107be3d
  | 8, 15 => 0x6a1c92764709c4791a459102c0b236042436e5bd0b02790a41900106522173dd06b9c10fc821d1d8
  | 8, 16 => 0x93a4d6d9e809c2c9313292dc1795a10b24a1d1967bdaf67983826227d8826403f925c40b010921d7
  | 8, 17 => 0x6541064e55952096c1c90b1e894e366a9cf0b03f7425251651941b96c14893dd009c2c6682c25222
  | 8, 18 => 0x7fa367f65a09c665e2031e04889dd41e1d0041e39665895cba255e8041fd78a560b24a919e58a82c
  | 8, 19 => 0x74d9776e33978ce7ce5d0b1e36b5e576427971d91e1d1040277cdd304256041d72543f8125b689cb
  | 8, 20 => 0x11c77275db6842c99a652518d9919598c100b262121999861c98260250828c810835c4951e47a25f
  | 8, 21 => 0x685ad9ae668859e705eb64db08121e4ca229a847660109a5de766007f84c9a1ae0fe67685e61dc95
  | 8, 22 => 0xfe720b18b7d1a16f5cc499b0725939c447655961326b0b260666707ca6f9b9c89b5f39b1e681847
  | 8, 23 => 0x8b64d786787a4106aa028a6778a5b07cdf49102c67e76784780fe169d6749b2736460f0fe18805d0
  | 8, 24 => 0x94e7692a2611db9679e489c2c0b27b1d03f809d9339c18727a62e418e99078db99e616041ff9d5d0
  | 8, 25 => 0x1d02c1320011c2c999e609db19758d0b23675c278527f819a180c3f7267e09c3f09e7d9f02767e31
  | 8, 26 => 0x959d26ba6b6807411dd46a1fb6b8108859f9c010274946c202a09ad2e9aca066f7268078da687219
  | 8, 27 => 0x11e6f0fe32255a4a1a859e03f0403f916840b04765dae771bf7f22e7a18a6c5fb13e80795afa0e3f
  | 8, 28 => 0x6f1b170d952568909e8867a8773c277c02c6c22a09c477759e7a1ed6a89d9844820a0c6aa22041a1
  | 8, 29 => 0xa31d9041c482dba041990b2496e68b835c4680270fc106802c6f5320b02c706751d1cb9059467a8a
  | 8, 30 => 0x639b56aa8f09dfca3a1475dd0040479ec48889f37f4787459e6a5fe7984f4c895041998a1db7268d
  | 8, 31 => 0x9ca9273a3a6a9b36382c0b1aa13c9d641cb7a1c87d1b46b58ba45e5a4047250476cc3f8aa337c42c
  | 8, 32 => 0x6ea946a18d0b190665aa96640711b594670041d91e1af0fe228d5db7c0278543f6842ca4dba6a231
  | 8, 33 => 0x819efa6a440b1c46669973810a601077a04711f30b19790a7025697a582c09daf889c87ca958a82c
  | 8, 34 => 0x82e229d252821a10b1999c04793602789c40fe501b9a1a71cf7c41012210a6dcb855fb2083f6c617
  | 8, 35 => 0xb22a66c77a8199641e4959d7921e2995e0a7e9e6a82c9ddde1227d0b236a69b011e9d9d8945a26e
  | 8, 36 => 0x338107edec8128c89c270401074aa11d19e0402c4c8ba6882c959f16c6477a5e309d971e21a639ef
  | 8, 37 => 0x2099485def0fc10881aaa2dee7989d11db17d03f9c6668c1d6664747102c1d2a2256064c82c67a22
  | 8, 38 => 0x95a3d68e3762a6c7042ca8c2c7987704231040101218e6e0ba0fdd162a2d735cb90df4826327edbd
  | 8, 39 => 0xa2c108b9d709dd76aaa68b5997268a85e9c982a56be28711d089c776e6296c4107baa46a0107b595
  | 8, 40 => 0x8a622729a5a9de049a907019d0b215746128524e6fc786e18ea8c2c1e26366e9a339d71e1f31dc10
  | 8, 41 => 0x6e59e65d91631bb8b84c13dc1834956a5a28b5e80402712270635c404094795e173e2f65a412eaa8
  | 8, 42 => 0x7b1df629c06fdca6beab6b5eda01c8685bb1219d255ee276639d2aa6a078aa5c90418a51423131c0
  | 8, 43 => 0x7a204041e56a1cb8462b76c27ab0100fc27251d36329e1202c7b9b179da075c270b22f72e9711e82
  | 8, 44 => 0x7cd99944ba9b19095aac6a22c82c2c75dbd81a4769c777e1ee64daf04194a41d7714827ec3f642ad
  | 8, 45 => 0xac2640b1f20b19f742878366f131acabdb76fa95659b46f5d771990652a06599571daa7d2ae0fe0b
  | 8, 46 => 0xac5c57a09d74d9f8c8774ca1511e7095a8597410686786bdaf254951de25799d78d9956f1a9915ea
  | 8, 47 => 0x7a82c66602a0eb211e6e0b0277cc746567c961b09802c9a23178e4b9086e60df48de281d24962995
  | 8, 48 => 0x41e3a726694e3209ddd63a5d80c3f1302c11e5611df40b2b37e43f75e378020b8a42c042361ddf0
  | 8, 49 => 0x9958f7c1966a1f4645e311e72642a06a5ed7c8747722da2ab582c2764c959c59a638ba11c48ad1e6
  | 8, 50 => 0x75c106860b8b5b2ab9e604048958270fcba11e669582c0b1af8a60b82cba09e2a9e9dc73c2c62874
  | 8, 51 => 0x645b18666c09cce0b1e80b1b9896b692e7a1e0fd969e66d29e042027dde464e169c59f9d5b1ad26e
  | 8, 52 => 0x85a75040ce67a108ee2d7c84c6344c9121409c27add948a410addd089a3752256aaea1781fb2ea0c
  | 8, 53 => 0x7402c86a2671213a55b9121ab0b1af8d990834749e877ae20b75c276fe320fd680b23e699a88660a
  | 8, 54 => 0x2762765a7b87d8d8da38a22146e42c6d427276b2982298e81082e597c04f0fe807ce6613c78919c1
  | 8, 55 => 0x420d96de592dcb679f47ee24701b978e310fe0c706427c9931304709da6ac1be95a19801c96c62d
  | 8, 56 => 0x821db1de576559462827919e572ddb7f42788d9988410828488c5cf7d213799ac0fc4f82e80a16b7
  | 8, 57 => 0x641de8e18a9b5f3889aeae9c90b26b65877041f3651db641e665eb9832660b047a0e5e8fddb7a2a0
  | 8, 58 => 0x6ddd00402c1e2bb09e0011c480b1a80fe488a995a063109d900fd8d0b0106a82c7d9a163a708a1e8
  | 8, 59 => 0x666aea2e0f7120f6aa43659f30b24f0fc27041908a0baab43f65217042054caba0b02c7d09d0402c
  | 8, 60 => 0x625ba63aa2041b109e75964ba275bc040101de091d1f69a082042702568c819f46382c765952527f
  | 8, 61 => 0xaf074685e3965de63ab009e4f958106a8270fe3f639c409e3609daa0fdfb630777907820a227642c
  | 8, 62 => 0x78197254106c26c9025e5a0106f4471e2541dd94889d86c2be74e0d9de31769ba7be72af6b6a49e3
  | 8, 63 => 0x79a9a9ba9b6499e7603fa8423819917bc10041a1689e66542caf618338779998ead9c18d599789c4
  | 8, 64 => 0x73e900fc2c689cb73d946ce6e9589d6d99b09d9904299761e27fde57822f7658e09cfd985ed6c1d1
  | 8, 65 => 0x9fdb98567d4c9b1a68107002c6d58e67a06042c05159c6cc103f61a20a9e041906e6bf8aa049199d
  | 8, 66 => 0x6a5e58a9c6890940b1cb0b0276f20d1de2c6c5a472a547e58e7ee020b0827b2b38c62a67874a21d0
  | 8, 67 => 0x891db0b02c0fe666b67e09dbf6c1d4aa9cf0b1a46c1b1a85a177dfe0402c7edcb9fe717a2c113d9e
  | 8, 68 => 0x6642c0402ca6c2c7ae040426011e1db09cf11de40b07868dd90fc2c1ddd27ce6b9829311df38c5f3
  | 8, 69 => 0x9dab7d196a40275a0827d41098990959a07b41073ddc4ca366d63811e001302c756066ec9da7dd7
  | 8, 70 => 0x67e7675e3669e9676dbb7ba011d1cb09da6b0c1073e881218b9c02c0b010629da09d682e9f078dcb
  | 8, 71 => 0xa5e70121f313c27799a2865c3a666696a29af0788dda00b1aa8c42c274277993219ac41b9f39d847
  | 8, 72 => 0xfc480fda188abc835b1b1a2975dd79d5b169ded805ee276456b82ca966009c4c09cce73e1e8aac5
  | 8, 73 => 0x98e207ce847443f799b386c109926f80a0b6c2797ecba0b26092e3eb1e5209e416a98e7ce2d85410
  | 8, 74 => 0x92da1042940b02c6e68f7560373dd31d2af6c6ad686359222575d8a88e8c11e9aa7631916930b1f5
  | 8, 75 => 0x9a2079969e11dd998206a8c2c95983ac5d66c6898bdf31221d672048da0d0b2b06c1d88782c89a08
  | 8, 76 => 0x819f291a7404252959ea040108101020a6b8e603836368e19804258041e41dde37569168610a7df7
  | 8, 77 => 0x7242c999269965664687275c29841009db9a7dcb11d9e121b8955b19f69eafa596a5c178dd872c4c
  | 8, 78 => 0x13132abd8f99a2e8b5a80b202982c80b2060b195889f38ae29b184f0fdfba749579a470b2a48102c
  | 8, 79 => 0xfdcf1e1a88ede59fc940b02c999f07d1e409e9b7a09d8ca0d6be028565e6d248a042c799a87743f
  | 8, 80 => 0x5204899dce042461dc10120106423a6be0d040100b24f09c10741997666c95dc81302c7a19f9322a
  | 8, 81 => 0x42110fdffa46ba79d8a09de27c8101dc3f041c9498108c8776e634926bf0402789dc10403f9ed96
  | 8, 82 => 0x8f4940b23f67def629edad07498810986918a6279c27b86dde63a2109c820fe3a6fdac0fc470b2b1
  | 8, 83 => 0x685ac9599333a5660e228e5b112027856230427c7a19162eaf93a027944c7c5900fc4764d8e2ea83
  | 8, 84 => 0x6a98e041cc7994809c10042b47d03f81e838fc828bc788a9957ed952e9f96858a885e5b09ae6a9e8
  | 8, 85 => 0x9dd8d999bd2087768d996e5aa819f40fda16b9d969204702ab0b02c19aad8883f812480fdd96bdab
  | 8, 86 => 0x8721778c9d810271d25c9e5ee7309d11dff20a006c68c74c78666498aa8b7cc95a49e6b25c49042c
  | 8, 87 => 0xb28b7102c991c76e0107642c9f9a109ec61b9aa3382c8062b84e0074eac0422c1b82713dfbab606
  | 8, 88 => 0x8a6927a99183df274e971de56ac08272448665b06e46ea5448a309d0b04709c10815e6665e4ae9e1
  | 8, 89 => 0x1204c7661b0b2047c995041f70b1e46f42c1d1d98798e65de1a15e68b5a50b2789942c8b9a99cac0
  | 8, 90 => 0x9e609caca99a04a4a0c0b18a87c3f8bd979403f4ca1e8a9a480ab20fd8e72a4311c2c705ceac20e
  | 8, 91 => 0xb249463447251327e253766026a5de904826282c6a43fa6c781999e818107a1ae0b1fc799aea7c4c
  | 8, 92 => 0x86ebfac58a20ac2ae427836938b613254ba8158f6d9b3a882c040470428a9b82c8822909dae651ef
  | 8, 93 => 0x8a427958471e21c1325a7b04c9ba08752cb8b4947429a09df48a5bda6c826ec7886874ada6680a35
  | 8, 94 => 0x8f81091acc93a896a9900b1b973de309d958a82780a1a8243f959d96da2d9e410afdd00419e8ce36
  | 8, 95 => 0x99aa28a98a68da481474761907964a3383f6e61e0fe548c99074c2c975e409c747b21c7f526765b5
  | 8, 96 => 0x131af63256706488b6ad6f9d76a1999c0478d98e11cce952c20fe428a61f75dfd99ebe7984f11e7e
  | 8, 97 => 0x73daa649f3a747770027948270b1a9821d709df268e2264e90935e50b19811dc1a09fe78d9504027
  | 8, 98 => 0x93694041b17981009c77041db99abb8a494941cb6ba707042c6543f679d79122a66660655e8959cb
  | 8, 99 => 0xb2661711db0b2818c9cf62e7aa5e4433a3e256ac8ee709ec82255e8a4216256756566d8b6ba72dba
  | 8, 100 => 0x635d80418e09dbd6242c0420694df00b0941d010b35c58a88262e0e810108c1d367cce8983f6664c
  | 8, 101 => 0x7cd951324a0420e1325b04191a51d265df311c9d8c410a5dd9120ba0b2098b9a667c9495676042ce
  | 8, 102 => 0xaf20b251a911e0d2ea582544709df476631736b20b09d790107e61c19aaf7a1f40b04fa01ae765aa
  | 8, 103 => 0x7fe07644470b2bf2520a7d22dac6068a9ae0b02c66a4198dd37cdcf209cb2e9a5a960c042cf81077
  | 8, 104 => 0x649c07782c1dc782e9bb1dc2c09c3f6542c86e020fed076d91abc7809e6f960101e02c0b01025668
  | 8, 105 => 0x9c1093e58ace2811c277666813e07930477d69609c47ac62167410
  | 9, 0 => 0xb6c10b5ae2b8477b7ed3b8048b7edeb5c2cb7664b4edcb6edab66d8b5c106aed6b56d4b4ed2b45ab
  | 9, 1 => 0xbaae9b5ad9b9ed8042e19901009ee5ba02c0b2d6b9c10042d8b46d3b9ae50b02cb9010b56dbb8ed8
  | 9, 2 => 0x625abbbedfb7410b9aeeb6ad109c78bbad3b5ee8b7c10b5810b6eedbb2d5b8ae96ac48b62ebb7c2c
  | 9, 3 => 0xbcade0b2f5bc6e4b5addb82dfbd2f209ef3ba6f26247709eecba6f1b5ef00b2e5b7810b82de626ed
  | 9, 4 => 0xbb2d4b6eedb66d2b5edcba078beaedb7eecbaef96aee1b52dbb9ed8baef8bdef6b6077b86e3bc2f0
  | 9, 5 => 0xbb047b46fbb4ae7b92d8b96fa042e811c2c09ee8b6c2c122e5042e4042d61dee6b62da042dbbd410
  | 9, 6 => 0x6aeddb52edbbc78b56f2042fc09eebbaad7bbee1bbaeab447804027b69abbe6e8b92e5b5ad9ba2e6
  | 9, 7 => 0xb46dabb2fdb86f3b82f51e2e8ba027bc6d1bc2ecbcaf3b92e7ba2d80b2e0626d6b5ef2b9ef5bf2d6
  | 9, 8 => 0x4048b5010b5077b4edbbb02cbc827b8410bec100b2d5042e7b72d809eec0b027bdee51deebbc2e2
  | 9, 9 => 0x42e5b92ebb4ef509ef5b8410992dc122e6122d9b5847be6fdb9ef7bc6f3be6e904048042f0b5ae7
  | 9, 10 => 0xbac78bb2e3b7ef2b86d9be6f8bbad4b4ef6ba6f9b6ae0042e3b46d9ba010b5027bb447b6ad3042e8
  | 9, 11 => 0xbaafdbe6dbbcc10bac2cb46d6b8aeebcafdbc2f3ba02cb5ae09902cbf2fdb5aefb5af8bb2f91202c
  | 9, 12 => 0xbe410bb2ecb72e9992f209edebd2f4042ddb6af8bb6f8bd82c0fefd0b2f7bceedb603fb52f50b2d4
  | 9, 13 => 0xb66d10b2e6b5848b502709c4709edfba2f9b96e8bf2eabbae9b52f4122e2b92d66aedebeaddba427
  | 9, 14 => 0xb4efbbf6edbcc48b46f1ba2d91e2d9b96d8b82ecb56e9b6af0624480b2d6b62d4042d2b72db042e9
  | 9, 15 => 0x1dc2cb92d40b02cb52f0b6ee4ba2e2992fbbd6d20b2d6b92d2bcafa09e64b9ee3beae7bded4b642c
  | 9, 16 => 0xbced404047baaf1bb6ecb8810bbc106aedab72e9bc189b5ef80b2fd0b264bdad8baaf8b8ae0ba2f6
  | 9, 17 => 0xfc27bdadb0b2ecb5af0b683fbaef80b2ecbdaf8bdee9b76e0b5eeab4aecbeae9992fd09c10b5dab
  | 9, 18 => 0xb6eedb5ae6bf2d3ba2d30b2e7bbed8ba6d5bd6e0b92f6be2f6b9ee2b62f5bcef4b52dbb66ecba6f8
  | 9, 19 => 0xb7af7b4afb09edbb5efa09ef00b010bf6e7b7edeb4c48b76e2b6ef8b66f609c47bcaeab56edb9664
  | 9, 20 => 0xb2ef122f10b2efbeaecba6ddbc6fbba2d30b2ec042f8be589b4af6b902c626e7beaedb52e5b9af9
  | 9, 21 => 0xb6eeabc58909ed4b6edfbdd89baed8b9ee2b86f0b6810b7eebbd6fd992f30fed8bf2e1b6c2cb4af2
  | 9, 22 => 0x9c27bd6d3ba2f1bb810bb010ba427be6e9b9ee4bf6d90feec626fb122f1042f80fc27bf6d4042f3
  | 9, 23 => 0xb46f2ba2d7b7adbbc6dd1ded4b96e4b5010bc2dbb4af2ba5abbeaf4be9890b2d4b6ee3b7c781ded5
  | 9, 24 => 0x1e02c0b2f1bf2efb5af70b02cbbef1ba6d9042f2b7af0b7427bb989b4c2cbdef6042d5bc2d4b6ef2
  | 9, 25 => 0xba82c09ef2ba2d2b442cb8afa09ee7042e3b62e7b72f7ba2f0b9ef5b62d6b8ed4b4e64b6efcbc2fc
  | 9, 26 => 0xbf2dcb7addbb2efb7ee9b8efdbcc3fbf2f9b8848bbc770fef5bf264b5189bbadbb62f4bbed10b2d8
  | 9, 27 => 0x42f4ba810bd2eb042eeb6ef8bf2f7bbaf6b85abbbeecba6f0be2eeb9af2ba2d91e189bbad3bb2d4
  | 9, 28 => 0x9ee3bcaf21e2e3b4ef0b9efcb5ed3b7aefb96f2b82da1ddabb64786aefbbaad9bcad8b6827b5ee9
  | 9, 29 => 0xbeae30b2e0b4ee7b62d9b7010b96f7b5ad3b86d9bc0770b2dcb4810b782c09eddb9ed6b62dbbead9
  | 9, 30 => 0xb7ae7b6048b9877bf6e3b5ef3bb6f9b62e2bb6eab7ad3b9c2cb8dabbb6ee992f0beed2b4edcb6410
  | 9, 31 => 0x42f7b66e7b6010b46ebbc6ecb8c2c042e9b86d3ba2dabb2d31def4626f21ded5bd2e4b9ef9b5ad9
  | 9, 32 => 0xbd1ab042f0b8048bf2f0bb2e3b7ad9b72f2bd077b76d90b2e0b8aebb4ee609c4709ee1baae911eee
  | 9, 33 => 0xba2d9b6078bc2e4beedfba2d91e2fbb52d3b9c2cbc2f2b9010b56f4042d7b82f7bcaf0bc2d40b2db
  | 9, 34 => 0xb7ad6b76f509efbb7ad2b9ae2b76f699027bae6409ee7b66d8b5adcbeae1b4ada09ed4bd2eabeaf7
  | 9, 35 => 0xbc2ecba6f509ef409ed1bb82cb7ee0b5af9042e6b9afbbf2e8ba2d6bbefdb66dabceeab9efbb9af4
  | 9, 36 => 0xbaef4b56f2b86e409edbb5848b56e9bbaedb5ee9beefdb96d8bced1b5ae8b65abbd47709ed80b2e8
  | 9, 37 => 0xb72d5bcae9bc6f2b5af0b9ed8b702cbcaf8042e0be6debd8471e2ddbeeecb9ee8b4ee70b078b4c27
  | 9, 38 => 0xbead5042f7b6ae7ba2d3be2ebba6e6bdaf0
  | 10, 0 => 0x1dc771204812077120781207712048120771dc78120781e0781e0771e0781dc48120781dc771dc78
  | 10, 1 => 0x771dc7812048120781e048
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_99 roots_99 5 s ws hint
  | 1 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 2 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 10 s ws hint
  | 4 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 5 => checkCutEntry dom_107 roots_107 7 s ws hint
  | 6 => checkCutEntry dom_123 roots_123 10 s ws hint
  | 7 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 8 => checkCutEntry dom_126 roots_126 10 s ws hint
  | 9 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 10 => checkCutEntry dom_102 roots_102 5 s ws hint
  | 11 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 12 => checkCutEntry dom_56 roots_56 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_99 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 66 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 66 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_256 : ∀ i, 256 ≤ i → i < 266 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 256 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 266 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256)))))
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
private theorem z8_592 : ∀ i, 592 ≤ i → i < 602 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 592 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 602 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432)))) (range_split (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 64 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_64 : ∀ i, 64 ≤ i → i < 80 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_80 : ∀ i, 80 ≤ i → i < 96 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_96 : ∀ i, 96 ≤ i → i < 112 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_112 : ∀ i, 112 ≤ i → i < 128 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_128 : ∀ i, 128 ≤ i → i < 144 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_144 : ∀ i, 144 ≤ i → i < 160 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_160 : ∀ i, 160 ≤ i → i < 176 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_176 : ∀ i, 176 ≤ i → i < 192 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_192 : ∀ i, 192 ≤ i → i < 208 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_208 : ∀ i, 208 ≤ i → i < 213 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 208 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 213 → Z 9 i = true := (range_split (range_split (range_split z9_0 (range_split z9_16 z9_32)) (range_split (range_split z9_48 z9_64) (range_split z9_80 z9_96))) (range_split (range_split z9_112 (range_split z9_128 z9_144)) (range_split (range_split z9_160 z9_176) (range_split z9_192 z9_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 16 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_16 : ∀ i, 16 ≤ i → i < 20 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 4 16 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 20 → Z 10 i = true := (range_split z10_0 z10_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z11 : ∀ i, 0 ≤ i → i < 1 → Z 11 i = true := span_ok (by decide +kernel : span (Z 11) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 11) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z11 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 11) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 12 := by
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

theorem low_127 : Lower dom_127 roots_127 goal_127 12 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282366841704256227778476087575576576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [14, 10]⟩, ⟨.or, [16, 17]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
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
  show 12 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_114211__k12_aux

theorem PEqualNP.Outside.V_meta_114211__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841704256227778476087575576576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841704256227778476087575576576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_114211__k12_aux.upper, PEqualNP.Outside.V_meta_114211__k12_aux.lower⟩
