import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113947__k11_aux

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

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xff00ff00f000f000f000f00000000000ff00ff00f000f000f000f00000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffccccffff0000cccc000000000000ffffccccffff0000cccc000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffff00ffff0000ff00000000000000ffffff00ffff0000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffa0f00000000000ffa0f00000000000ffa0f00000000000ffa0f00000000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffccffccf000f000f000f00000000000ffccffccf000f000f000f00000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffccffff0000ffcc000000000000ffffffccffff0000ffcc000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffff00fffff000ff00f00000000000ffffff00fffff000ff00f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffecf00000000000ffecf00000000000ffecf00000000000ffecf00000000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffccccffff0000ecec000000000000ffffccccffff0000ecec000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffff00fffff000ffa0f00000000000ffffff00fffff000ffa0f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffccfffff000ffccf00000000000ffffffccfffff000ffccf00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffccfffff000ffecf00000000000ffffffccfffff000ffecf00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_108
def pairsG : List (Nat × Nat) := [(12, 44), (12, 76), (36, 44), (40, 44), (40, 104), (68, 76), (72, 76), (72, 104), (96, 104), (100, 108)]
def r1sG : List Nat := [12, 12, 36, 40, 40, 68, 72, 72, 96, 100]
def r2sG : List Nat := [44, 76, 44, 44, 104, 76, 76, 104, 104, 108]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [44033219513388]
def xsM : List Nat := roots_108.map (· &&& dom_108)
def goalM : Nat := goal_108 &&& dom_108
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4172534f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000000000000888800000004400000044000000440000004402020000020200000202000002021111000011110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 109 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc70db89fe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe77ff9bff2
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_108 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_108 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_108 == dom_108) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_108 goalM u ys) : RunD dom_108 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_108 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_108 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_108 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_108 roots_108 goal_108 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_108 goal_108 := by
    have h0 : isConstB dom_108 goal_108 = false := by decide +kernel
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

end S_108

theorem low_108 : Lower dom_108 roots_108 goal_108 5 := S_108.noCircuit

namespace S_114
def pairsG : List (Nat × Nat) := [(16, 80), (18, 50), (18, 82), (34, 50), (34, 98), (48, 50), (48, 112), (64, 80), (66, 82), (66, 98), (96, 98), (96, 112)]
def r1sG : List Nat := [16, 18, 18, 34, 34, 48, 48, 64, 66, 66, 96, 96]
def r2sG : List Nat := [80, 50, 82, 50, 98, 50, 112, 80, 82, 98, 98, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72645653705296]
def xsM : List Nat := roots_114.map (· &&& dom_114)
def goalM : Nat := goal_114 &&& dom_114
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xef4f3068
  | 4, 0 => 0xad9f2e14
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x500050000000000050005000000008000800080008000800080008000940000001400000014000000140002000200000000000200020000000050005000500050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 115 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7831e067018f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7a73e9ef63afd5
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_114 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_114 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_114 == dom_114) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_114 goalM u ys) : RunD dom_114 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_114 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_114 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_114 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_114 roots_114 goal_114 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_114 goal_114 := by
    have h0 : isConstB dom_114 goal_114 = false := by decide +kernel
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

end S_114

theorem low_114 : Lower dom_114 roots_114 goal_114 5 := S_114.noCircuit

def isoMv_120 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_iso isoMv_120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114

namespace S_61
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (21, 53), (24, 56), (25, 57), (28, 60), (29, 61), (36, 44), (37, 45), (37, 53), (40, 44), (40, 56), (41, 45), (41, 57), (48, 56), (49, 53), (49, 57), (52, 53), (52, 60)]
def r1sG : List Nat := [12, 13, 21, 24, 25, 28, 29, 36, 37, 37, 40, 40, 41, 41, 48, 49, 49, 52, 52]
def r2sG : List Nat := [44, 45, 53, 56, 57, 60, 61, 44, 45, 53, 44, 56, 45, 57, 56, 53, 57, 53, 60]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [45239716100140, 54052787661880]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333300000000cccc0000cccc0003300330033003300c0c0c0c0c0c0c0c2222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ff80f80f80f1ef01f39b356
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fffffd4f95f7ef4bf3bb356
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

namespace S_110
def pairsG : List (Nat × Nat) := [(12, 44), (12, 76), (14, 46), (14, 78), (34, 98), (36, 44), (38, 46), (38, 102), (40, 44), (40, 104), (42, 46), (42, 106), (66, 98), (68, 76), (70, 78), (70, 102), (72, 76), (72, 104), (74, 78), (74, 106), (96, 98), (96, 104), (100, 102), (100, 108)]
def r1sG : List Nat := [12, 12, 14, 14, 34, 36, 38, 38, 40, 40, 42, 42, 66, 68, 70, 70, 72, 72, 74, 74, 96, 96, 100, 100]
def r2sG : List Nat := [44, 76, 46, 78, 98, 44, 46, 102, 44, 104, 46, 106, 98, 76, 78, 102, 76, 104, 78, 106, 98, 104, 102, 108]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [46240866257964, 41842752244780, 81424701074508, 110132195372136, 13624815804972, 77129262574690]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x210ae1e1
  | 4, 0 => 0xff6584ca5b945955
  | 5, 0 => 0xfcbd385488f9a07379f125725b7c8c2539eefc3e05ba5ed8
  | 6, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000a0a00000a0a00000a0b5554000000000001555400000002aa200002aa200002aa200002aa25500000055000000550000005500a0a00000a0a00000a0a00000a0a155100000000000015510000000028000000280000002800000028005555000055550000000000000000
  | 0, 1 => 0xaaaa000000000000000000000000015400000154000001540000015400000002aaa8000000000002aaac444000044440000444400004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x6510424304
  | 5, 0, 0 => 0x64380b606418050638a05043890506543050648705
  | 6, 0, 0 => 0x643805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f1f10f00ff00fdfdf0f0f0fc0e0ef000fd000000ffff000
  | 0, 1 => 0xf00000f0f0f00ff00f0cdcdc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a1a10fa9ff5ffffffaf6f6fc5e5effa9ff585656ffffa9a
  | 0, 1 => 0xfa9a9050909005600a5cdcdc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf4e039d680fe88315485778c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 7 := S_110.noCircuit

theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040404040404040404, 48, 50)] (by decide +kernel) (by decide +kernel) low_120

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 44), (12, 76), (16, 80), (20, 84), (24, 56), (24, 88), (28, 60), (28, 92), (36, 44), (40, 44), (40, 56), (40, 104), (48, 56), (48, 112), (52, 60), (52, 116), (64, 80), (68, 76), (68, 84), (72, 76), (72, 88), (72, 104), (96, 104), (96, 112), (100, 108), (100, 116)]
def r1sG : List Nat := [12, 12, 16, 20, 24, 24, 28, 28, 36, 40, 40, 40, 48, 48, 52, 52, 64, 68, 68, 72, 72, 72, 96, 96, 100, 100]
def r2sG : List Nat := [44, 76, 80, 84, 56, 88, 60, 92, 44, 44, 56, 104, 56, 112, 60, 116, 80, 76, 84, 76, 88, 104, 104, 112, 108, 116]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [44101938990124, 110175178995792, 110072297181260]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x966cf63a883076ed7e6ba5aa6946ba64
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888888888888c40044004400440044004400440044022002200000000002200220000000001111111100000000111111110000000088880000888800008888000088880004040404040404040404040404040404002200220022002200220022002200231111111111111110000000000000000
  | 0, 1 => 0x111111110000000011111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x362805743625365205432105
  | 6, 0, 0 => 0x436205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fffc380ef30003803c0ff00003c3f306c1cbf1fc433ff0000
  | 0, 1 => 0x3f00ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x15d457a5ff35817d47e0ff51a57d3f30ec3cba168033ffa8ae
  | 0, 1 => 0x1f00ae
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
  | 4 => 1
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x25c0a85b
  | 5, 0 => 0xb2968124b01a8540965ff8fb119737c00db77178
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10000080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x1a5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_108 roots_108 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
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

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 48, 50)] (by decide +kernel) (by decide +kernel) low_61

namespace S_119
def pairsG : List (Nat × Nat) := [(16, 80), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (34, 50), (34, 98), (35, 51), (35, 99), (37, 53), (38, 54), (38, 102), (39, 55), (39, 103), (48, 50), (48, 112), (49, 51), (49, 53), (49, 113), (52, 53), (52, 54), (52, 116), (64, 80), (65, 81), (66, 82), (66, 98), (67, 83), (67, 99), (68, 84), (69, 85), (70, 86), (70, 102), (71, 87), (71, 103), (96, 98), (96, 112), (97, 99), (97, 113), (100, 102), (100, 116), (101, 103), (101, 117)]
def r1sG : List Nat := [16, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 34, 34, 35, 35, 37, 38, 38, 39, 39, 48, 48, 49, 49, 49, 52, 52, 52, 64, 65, 66, 66, 67, 67, 68, 69, 70, 70, 71, 71, 96, 96, 97, 97, 100, 100, 101, 101]
def r2sG : List Nat := [80, 81, 50, 82, 51, 83, 84, 53, 85, 54, 86, 55, 87, 50, 98, 51, 99, 53, 54, 102, 55, 103, 50, 112, 51, 53, 113, 53, 54, 116, 80, 81, 82, 98, 83, 99, 84, 85, 86, 102, 87, 103, 98, 112, 99, 113, 102, 116, 103, 117]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [78164770566736, 54045271482930, 111150656278581, 111219003510882, 78233218469986, 73749544514896, 77060964037456]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x34dff06c
  | 5, 0 => 0xdfe89febacc53617ac2ffefb926a99422324dafb1e6394750f445ba80a8f3c04
  | 6, 0 => 0xeda32f29d3ddc970bbac441f66920f0a64980b295fd6c4a34c026c32254f94a3
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xec00ec00ec00ec00ec00ec00ec00ecff00ff0000000000ff00ff00000000a000a000a000a000a000a000a000a0330033003300330033003300330033ff000000ff000000ff000000ff0000ec00ec0000000000ec00ec00000000cc00cc00cc00cc00cc00cc00cc00ccff00ff00ff00ff0000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aaf000f000f000f000f000f000f000f0ee00ee0000000000ee00ee00000000ff00ff00ff00ff00a000a000a000a000000000ff00ff0000000000ff00ff0000000000000000ff00ff00ff00ff0000ff000000ff000000ff000000ffcc00cc0000000000cc00cc00000000
  | 0, 2 => 0xfc00fc00fc00fc00fc00fc00fc00fcff00ff00ff00ff00f000f000f000f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x1b9a10298616014612ac0aa30c255304a90298682814c33840a6194805
  | 6, 0, 0 => 0x1b82f5819461b82f630e217818c3805e063382f4818c3721e0630dcf201806184a05
  | 7, 0, 0 => 0xc3705e06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc0fbc00fffef3fc003fffe000c0c8000c86603fc30ffc201c300000ff007fff0000003fe00000f3c00f7f8f3ffffc0000000
  | 0, 1 => 0xcccb21cce66cbc3f0383e1fc0cc0001cff8003ffffc032198000fff00007ffc00003ffffffffffff00ff80000000003de000
  | 0, 2 => 0xf0ffce0fffff3fffff83e1fc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd5fbc6dfffef3fe8a3fffea94c0c8028c86602a830ee8201c3aa5d7ff5affff568a1b7fea9455f3c45f7f8f3ffffe4a9556b
  | 0, 1 => 0xcccb23cce66cbc3f03a3e1fc0dda287dffaa53ffffeebb5deb005d7000055ac00001b56aa9455a2800a50001568a117dea14
  | 0, 2 => 0xf5ffcedfffff3fffffebf5feb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
  | 4 => 1
  | 5 => 6
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x7f804d8f
  | 5, 0 => 0xedf52348cb3df28fcb1696b96ed8093450c7b1f12bc1a23f
  | 6, 0 => 0xe1bfe3c066c2c4d14678287543da4d091b195de4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x3b
  | 6, 0 => 0x1f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 44), (12, 76), (13, 45), (13, 77), (16, 80), (17, 81), (20, 84), (21, 53), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 44), (37, 45), (37, 53), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (52, 53), (52, 60), (52, 116), (64, 80), (65, 81), (68, 76), (68, 84), (69, 77), (69, 85), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (96, 104), (96, 112), (97, 105), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117)]
def r1sG : List Nat := [12, 12, 13, 13, 16, 17, 20, 21, 21, 24, 24, 25, 25, 28, 28, 29, 29, 36, 37, 37, 40, 40, 40, 41, 41, 41, 48, 48, 49, 49, 49, 52, 52, 52, 64, 65, 68, 68, 69, 69, 72, 72, 72, 73, 73, 73, 96, 96, 97, 97, 100, 100, 101, 101]
def r2sG : List Nat := [44, 76, 45, 77, 80, 81, 84, 53, 85, 56, 88, 57, 89, 60, 92, 61, 93, 44, 45, 53, 44, 56, 104, 45, 57, 105, 56, 112, 53, 57, 113, 53, 60, 116, 80, 81, 76, 84, 77, 85, 76, 88, 104, 77, 89, 105, 104, 112, 105, 113, 108, 116, 109, 117]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [45205762362412, 54053864755256, 111175923152976, 111176054231116, 54310553005109, 45205762363448, 111176103776332, 57351523874860, 80440931930216, 111175920085072]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 12
  | 6 => 36
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xff7ce285f543824be05250b5ca1143287d999eb475a01cb757964bba5319f99e32eac2472d16a6a40ce76f4d0a8bb397
  | 6, 0 => 0xfbe9fb57f67356c6f05f58e3e863d3c4e04a872dd0bfe6c2bdc46414b5cae217b4552c65ac5baa68ab643628a58da79f9ed4e4ef9d952cbd959baac085f13fbb81c111387f8a54a57df7bdbe731587a76b67b74769a64ff85b719aa5520262f64564644d4419f04b4022414e3b42634e3312b0312b192e3424a8426a22abcf3508930b1b062260c703616de7026af8bf
  | 7, 0 => 0xf36265a2f0619e8fd61221bdce189fc0cdd223a0cccb0285ab927ca7a916c3b2a3933c6aa22344f88b6345508b1f343282fe925773bf584e7225d74b66f7d17c5588ceb13012a4f720e0c8c413fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc88cc8800000000cc88cc8800000003030303030303030303030303030303000cc00cc00cc00cc00cc00cc00cc00cf3330000333300003333000033330000cc00cc0000000000cc00cc000000000303030303000300030303030300030008888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c011001133333333001100113333333300000000cccccccc00000000cccccccc0003333000033330000333300003333cccccccc00000000cccccccc0000000302030203020302030203020302030200000000000000000cccccccccccccccf3003300330033003300330033003300
  | 0, 2 => 0xcccccccccccccccccc88cc88cc88cc8b3333300000000003333330000000000000000000000000044444444444444473003300300030003300330030003000cc88cc88cc88cc88cc88cc88cc88cc8a2222222333333332222222233333333cccccccc0000000088888888000000033333333000000003322332200000000
  | 0, 3 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc33333333333333333333333300000000cc88cc8888888888cc88cc888888888b3303330000000003330333000000000cc00cc00cc00cc00cc00cc00000000000110011001100110011001100110011cccccccccc00cc00cccccccccc00cc033333333333333332222222222222222
  | 0, 4 => 0x33333333333333333300330033003300cccccccccccccccccccc0000cccc00033333300333333003333330033333300ccccccccccccccccc0c0c0c0c0c0c0c33333030333330303333303033333030cccccccccccc0000cccccccccccc00033333333303030303333333330303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x11020601441c83c0510818e01441c828052c828c014420a34051c818c01492c420a52c42850149107206510718501440c20405
  | 6, 0, 0 => 0xb10828052c4198140624b10804f62c42183c060041c818052c45c8180658420604062c404f14062d3206300611320634062c420654062c4506040624b113206610819234062c420644062c41c81806
  | 6, 0, 1 => 0x20604c34062c44c83c0624b20604c624420604d62c8198300610819834062c46c604062c44c828062c420668062c6045300610604534062c804f30066440c604061131c8180610804f340624b1060456
  | 6, 0, 2 => 0x2c420648062c4748180611c20604062c44c61406
  | 7, 0, 0 => 0x2e410818101cb10818114070092c4206058b1088c604072e210818101c02c4206600600b106045018b108181340784b10818101c02c42013c0680b10818101cb11f206040778b10818101cb1080c6040700b11320601992c42060407
  | 7, 0, 1 => 0x2c498818101cb944206040700b20604c01801081813406
  | 8, 0, 0 => 0x2c42060406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc0001cff00003c00f3800fe1cfff03fff03807c000003fc01fff00000000fc00003c0003800fe00fcce321ce3666b3ffffc00000000
  | 0, 1 => 0xffc31ffc078c0cffff8c03ffff00fff00007ffffffffc03fe000fff000ffff80003000c0000de18f00000ffffffffc03f0003f1fe0f
  | 0, 2 => 0xfffff1cff7febc00003fff0000000000e31c9994c0000003f1e00fccff21cff7febf33ffc738dffffff0001ce300003fc00073fc0000
  | 0, 3 => 0xf0ffce0fffff3fffffffffe0000cce321cff666b3c000383fe000000fc000fc00000cc0378c020050fffc0ffffff83fffffc738d99ac
  | 0, 4 => 0x3ffffc03f1fe0ffffffff007ffc003f03fff1fffffffffe003f873fc00f3fc0fffffff000fffffffc3fc0f3ffffe1cf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdd9007dffaaa17c09f3909fe1cfaa02bb602007c2a92affd29fff05590049fdaa817c0953909fe08fcce323ce3666b3ffffe4a41557a
  | 0, 1 => 0xfd831bd8078c089bfe0801557a006ff0000555e956d5002d6000fff900ffffaaa17409d1909fe18f000006d6faaa1557f5127f7fe0f
  | 0, 2 => 0xfffffffffffffffe403fffeaa8500000410c8880556d5127f7ea0fddff67dffffebf33bfcf38dddfeff900bef322213fe403fffeaa85
  | 0, 3 => 0xf5ffcedfffff3ffffffffffffffddf327dffeeeb7d6403b7feaa8555fd449fdff83c8802608000050fffd4ffffffa3fffffefbcdddfe
  | 0, 4 => 0x3fffff6ff7ff7ffffffffda7ffebfffffffffffffffffff6b7fd7ffe9bfffdbfffffffdabfffffffd7fedf3ffffebcf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 39 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 39 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 39 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 39 then wireAt i else 0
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
  | 5 => 6
  | 6 => 54
  | 7 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbae07684b51b81f94564644d209632ac1791ba4f020dc463
  | 6, 0 => 0xfeaf2b45fa0dd59ef56a379ce269e89cdc29082cdbd7da04d7ca5fdacc8fa5d9c3e03a50c3c59946c104253fbff9652cbcc574f4bbf9d0d5b90aa342b59ad30ab598b56bb4cbf2f7a843ace6a455e3d39cc79a9796848029954d41449245cfde8dcf156789d5874f833815697d9a8d12765548d2736902b5721698876fc6b7e66f59a202663b838f5eb15bd05dfe140759add75b46e1023444bcb20b401373de3cc3300e345f24ad3178ef1d2c07dfb32a0e0a4f251607302253daa82034d4b71a3d0cf51818d50e12a98a230b3484ef04958a0f00cc62f9
  | 7, 0 => 0xfe062aa8f476c5d5f2c48082f0d71c25d19c27b9c3e03a50bdf27411bcf88b7eaed23dd2aa938d879b78a86890b8d5e99041d7e28bf79fb687b8ef6b7f48a6dc68cbee9b62c57de85d899d4950560ced4962669d459f7b623979f2f7328aca9e2b929a811a9e14f319fc30e90fb02c82
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6101021010a101811010e10100003121010000180100c41010000200000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x332010
  | 6, 0 => 0x455610b1bb01a2049870066664514401
  | 6, 1 => 0x7b0a546144949b70474a05
  | 7, 0 => 0x4441440644614444610466440404
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 2 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 36 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 36 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444444444444444444444, 48, 50)] (by decide +kernel) (by decide +kernel) low_124

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 50), (34, 98), (35, 51), (35, 99), (36, 44), (37, 45), (37, 53), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 50), (48, 56), (48, 112), (49, 51), (49, 53), (49, 57), (49, 113), (52, 53), (52, 54), (52, 60), (52, 116), (64, 80), (65, 81), (66, 82), (66, 98), (67, 83), (67, 99), (68, 76), (68, 84), (69, 77), (69, 85), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (96, 98), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117)]
def r1sG : List Nat := [12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 34, 35, 35, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 48, 49, 49, 49, 49, 52, 52, 52, 52, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 96, 96, 96, 97, 97, 97, 100, 100, 100, 101, 101, 101]
def r2sG : List Nat := [44, 76, 45, 77, 46, 78, 47, 79, 80, 81, 50, 82, 51, 83, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 50, 98, 51, 99, 44, 45, 53, 46, 54, 102, 47, 55, 103, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 50, 56, 112, 51, 53, 57, 113, 53, 54, 60, 116, 80, 81, 82, 98, 83, 99, 76, 84, 77, 85, 78, 86, 102, 79, 87, 103, 76, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 98, 104, 112, 99, 105, 113, 102, 108, 116, 103, 109, 117]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [54045274427442, 45205794218540, 81493437395792, 47447329290284, 41911488564524, 82597341646924, 78199295332428, 54198920163920, 78233352294498, 54044298193973, 46343522956588, 43015295355948, 78199130305104, 57343809310770, 54045271482930, 111185016016949, 73749544514896]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 6
  | 6 => 66
  | 7 => 442
  | 8 => 322
  | 9 => 32
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe496d418b4070a60a4dd06a970e2696c4817d76424afbf2a
  | 6, 0 => 0xf284d521ec20f931e2744099df4548b4dc57b2d2daac459cd9d60712d5d3c0afd2a45b19d29b39bed12d4ba0cd2e2838c5cdff1ab8fe81c3b3e2c558b1fe750dadb525ccabc7e91aaa2f6d9fa489050ca21491619da491449c9e5e809c9de5639c77c1fd92ea8daa91db58938d745ac98634f91b85ff46b1823eb152812cd7817ef33d4d7b3a4ed26f1a367269e54aa46947d5d365129c225e4406b45b690a445861a1a04e7d71c14b9427954a219f0040f402933fd8b61e3e2d48e835f0e4c930af2b8425da0829212762271f7bf4f11deda8091a5e9f7817740a6e158f413611b8ec19113629180ec3a4520995880a080a085804a707c30472614901c6b552
  | 6, 1 => 0xffa4e9fcf490ecd5
  | 7, 0 => 0x20a3203c2039438d200418631ed15e401e40051e1e2d3a7e1df8bd821dc56f2a1d62e04e1cfaceec1c5bf2c51bf5e1041bc4a2331af41d9e1a3cd7d119dc94341874ded0173fb097166030cc163d2d17161ca6fe15e1007b15cdc5e31596b80714e9bf22145b1fe2137d159a1311b1361248e20b12456c1d1101aadf10f7812610c2f50510b1f34d10820ec20f65f0c00ebad8e80e6fa2b50e150fb00e0908ff0e0377c80c33e2950b37ca880b2abbb60af6d4f80ab2907d0a8a9ccb09fc4ace09e815d9090bc326089a90f107b3f6a50703a8ee06da9beb0693111505bdb12c0536ccb804dec94f04cf7e760453a7160187ef9601574ffd00bd337000569969
  | 7, 1 => 0x4234e40241f4a30541dd5056415f7a8a4141bd0540293b843f61959f3f0ca2f23d536e2e3c2e3a943bcbb1963bac22e33b869eb03b2c7fc63b0d46bc3af7f12a399419c339886664380140bd377e238236c2c61036a54b323652973f364a855434ee810e34480bfe33c7430732c06a06328181fc3083e3a130706a923058dfd12f8d19062f6347442effaede2e5488252def81a22de920fd2de1a7bd2dcef4e22d054bb12cc663a72cbc75032ca18c992c5b9b5e2a994cca2a77c53e29e34875293bf0c2289969d027a4732127780b0526c7b76425c807b925b64e9e2579799f252081eb24974fb823daaaca2304fb0d223690b121f97daf21f7707221aef5ac
  | 7, 2 => 0x6a38353a6947d5d368c831296884795d6810f87c67f50e076747949566b904216566451d648545f66433b8d263d1a2f263a10d9562e40f5e6148733a610e0eaf6062af3f5ff310fc5f8e52905f7e12cc5f57bf115e46352d5e2af37d5e0501665de5ef405d89450c5c69f2f15c5e68305b2f385c5a7d058d5a7aa1765a3bcf3b59b96e7757ba3e1f56ef789f563011c7561afe2755ae46e1556ef3b354d16d1a547a41505429d84b530a146a5302960f51f3d5ae5171bdfd511534a550ffbcde50163bdf4d3320ad4c83a5fa4ba9c4c84b4d97c54afd6da54a6c5dec49dc933d49db5121496638ed48f03d5148471d16449028304458a086433ac4fe428bfec1
  | 7, 3 => 0x90864efd90243caa901b65d28fd751e68f3c0d418f156fc48d20592c8d1a424e8b25766d8a26b6388980eeec88856b3a8822531b880948ff875cc5a7875bae16847892e4834dc402820bd9fa812d36fe80564e057f70bf077ebd748f7eb5b3787e7520ea7e0913087d814a4c7d746d6d7bf5e21c7bbd82d77a5ea19079945916798cf91f798b3f53792ce10d78975718786ac26e765d3c6c74a825d472fb2d8c72e1d64372b1571271f0a60171d4fb0671bb6861716e1d20714fc056713c407e710571fe7075e59c70652fe0705a60a26f6568216f4ed3d16f41c2ea6e93a4626d7d4e1a6cf2899a6ccbae7c6cc13a4b6c7422766be8a20c6b34f9f16ab60850
  | 7, 4 => 0xb9a4f6d3b6d16685b67ec999b5d52153b5c516d5b435e15ab3b4a7e4b30ac071b2df2d80b2d23b4ab29ba3b2aff5525caf7c2f46af2ac814aeb1f0d4ae0d60c3aded6138ad5428b2acc4bd5cacadb6c1ac65e7a8abd2ddbcaa8805b3a8b2df49a7dcc229a6addebba641fffca5ecd2b1a4c2c051a36d567ea359989fa3120dc9a1bba7cca08012299fee25ea9fe3b1b99fb676039f07a1fc9e86ebbb9e4b06549d45d37e9d12b76f9c2486ca9b8654d099d39a8b996a544a98dce247983f724e97bb0c7996cecf1f96c5f82596c3850396416d5294c26a9994a1bc98944352c793ce2a8693cbe0d29346e56691d10b019162ab09910866ae90faa972908c724c
  | 7, 5 => 0xdafe273ad9c529f5d988d2ead96c8116d82b1f97d7df376bd78c4370d74b9fccd72631afd70bc4e8d61ca357d6076318d5fe0f03d4f3ebffd486754ad3fd2036d3e51f19d3dcf19fd34c6c91d25b7666d240b5b8d16d7dc2d0c708b2d0463fbbcf8fac33cf6442f3cf38cdaacf007eb0ced644e2ce6cd0a9cd3421fbcd2dcdf1ccf1fc32cc88d239cc493475cc057ca9cbe243f8cb761153cad384d9ca427d5fc94af57dc945605bc8c84686c8064942c748471ec5baed76c543d464c537b917c5186684c42598aac2deab9bc1dcdf04c18604b2c0c99b53bf83f7c1bdd6c696bcf52ed7bcb84041bc21c0afbbc40b66bba7e2a8bb3b416bbae4bf4cbaa00935
  | 7, 6 => 0xff07581cfd8d0b63fbccd141fbb616dcfb70a0bdfb3c0fc5fac6a98ffa73d564f9573119f874c9fbf7ae3510f76b5307f6fc0241f6c7e8b2f54e4889f53d71f8f4dc82a0f447d024f3a53ff6f36e7553f2a5904bf2967310f1b034b2f0a15c78efc288a1edb1d2a7ecc76e41ec9fdfe5ec953893ec25c5f2eba35667eb477ce2eab89a10ea6453e6e99c96b3e984d8d0e82947f4e7f61a17e5abbc3ae520ec7be4ae3a4ae3e02e5be36fac04e31ab5a9e20e9720e200074ae1e899f6e14ef3e7e08e32fbdfc005fcde50faa1ddbea2e1dd5f9754dd0fc000dd008727dc185a64db8b9fa6db3a502f
  | 8, 0 => 0x38b59803379bce5137839df33758d8c136703f89360b263135a63ddb3517af4534f2412834ee810e333debc032a3cb5932624d2e3229cf8a31604e142fb4642a2ee480802e5e87332d964cd22cfa0dc629ea6020292cd5a026c7b7642629e4ba2603f20d24582c8423c3d3e621fceae3216a7a5e20d44a151f6c42e51f1de2f31ec5cdd51ca7503e1a69146e19adf713182316f117d0b1b817beeb921634e8be15ecdf7b14e4c638143b447a13e03d4013b9b29913b0aa6913a622901398ef501363b45d127e084310cf47f70c96cc030adca4e30ab35a530a6e173a090539cd07e8d25007a8ecb8072b442104e2615e03adfa42039fa6b501203cb5009a68d5
  | 8, 1 => 0x689a8b936810f87c676a836c66e9ba7566a00faf6633c4bb65a3f96a648b31c763e72fb76285beb26256236e61da8d7c619d587e6176ff9361437d3a5fe8db155fcb7c025e2929975e10b92b5d2be6265d220a4f5c5e68305bbbe13e5b5f44915b104e755abc8ed059e3bf5458afec95583fe4dd582b812f5709eed65627727b561caa3e551bf51d535bbafb52f4ce40520cb6184fd860234ef8d9b44c3413564beff0934b7de2204982a83a493f1e6c48c49ed04750e8494747e7a8460f7327454ab35b451c491b4424224d41cdcf1041bf3ebf412b806d4129e34b411db98440bb73743f565a033ee651823ea9d6383e70b6583ceb48163bef7fd439fd1359
  | 8, 2 => 0x9e57715f9d7dd3be9d74f3089cf57c319a24df759a1ae87b986b230f971b78fa971b0b0c969dce769579d74f9430861d93ef512a9315886a916cbbed9117501e90ca03d590bff9e99016997d8d9f7cfb8d3fc2168ca426748ca08ee28a11f00d878f7c00873a781285a5fba68494356b84554d618379858d8338b34d8028538a7fc58d287f4e6f717dbe67387c9d6db97b6994847b4f81ea7b0410d47adff66a7a32246e79eac4a479925e63796de2c7781bbe887761408c7703944875ae762f75a3384473f2d57473d65445705be07b6f18262b6ece9a516ecdba586e2fbe2a6def1a866dc9ac696d7021b16caaddd26bc50eb06aa09af0698745fb694327da
  | 8, 3 => 0xcf7e006acdfdc547cd75390ecb510693cb10881bcb0bf4d2caa8a944c963e4c0c95ae30ec954b4f9c949d226c8056c20c78ef939c74fc98cc6160ec4c5abd254c50d2899c4c3a943c4852277c3a8c66bc24a4dcbc1d0a481c01f313fbea0b357be9151c1be47eddbbdbf2075bceb6dddbca76cc7ba7e2584ba193071b89cf869b7f3667ab78bf1b0b7304f88b6e81122b574d8fab3a73663b38bd90ab2eae545b270e6dfb1979858b1835a13b12b8a76b0ba412eaf3dcd76ada8e087aba938e9a90a9eb1a7a52599a7451c10a7325707a6132c8fa5131d6fa4dddfcfa2dc573ea22ad984a1b7ccb9a1227608a09fc588a0580e3aa01ea3699fdffdca9f708320
  | 8, 4 => 0xfeb4916afe9888c1fe1aa226fd6648a9fc53be82fc519ce6fc1715cdfba678c4fb615ed6fb28c0b0f9eda84ff7705476f6968bb6f5fca222f5d284e5f589f083f52ca743f4a87c20f43ab31cf2d80fa1f2301733f0f93e04f09d6ea6eee682d4ee5db8d9ee18f3a5ec49cb77e8975068e81538b7e7b46f4be6c9add1e6b6c017e646e807e5439b84e4fa4eb6e4ee52bee3db6be9e24d3f82e231d891e1e9a166e10fd8a6dfb16006dfae7212df333469deea97d0ded08536de2301cddba22175db9cc1d4da67937ed92f797bd7e537bfd7db7475d7575791d64c5e49d4f48d21d49761c3d4029aa7d303e22ad2353266d22a196ad2093797d134612bd051f780
  | 8, 5 => 0xff6babe3ff27f417
  | 9, 0 => 0xf7e6f7f4f1b3c92febbf6fd7dac79d07d54d50f2d292fa8ecd3d5fe9c439c78cb777c4cfb34acaf8ac905a35aa83b7faa11191f4904481bd7be7163e6aa615616992b6f75c4f4d0e4d8b8bdc475dbbe83dd5d1c136c21e2330be63352a92cbe429b903241b37b02519d93785120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330033003300330033003300330033f0a0f000f0a0f000f0a0f000f0a0f00000000000ffffffff00000000ffffffffffff0000ffff0000ffff0000ffff0000ffeeffee00000000ffeeffee00000000ffccffccffccffccffccffccffccffccf0f0f000f0f0f000f0f0f000f0f0f000ffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff0000000000000000000000000000000000000000ffffffffffffffffffccffcc00000000ffccffcc00000000ffffffff00000000ffffffff00000000f020f020f020f020f020f020f020f020
  | 0, 2 => 0xf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0aaaaaaaa00000000aaaaaaaa0000000000330033ffffffff00330033ffffffffffeeffeeffeeffeeffeeffeeffeeffeeff00ff00ff00ff00ff00ff00ff00ff00aaaaaaaaaaaaaaaaaaaaaaaa00000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000
  | 0, 3 => 0xffaaff00ffaaff00ffaaff00ffaaff00ffffffffffffffffaaaaaaaa00000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e00f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffee0000ffee00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 4 => 0xf0a0f0a0f000f000f0a0f0a0f000f000ffffffff00000000aaaaaaaa00000000ffeeffcc00000000ffeeffcc00000000aaaaaaaaaa88aa88aaaaaaaaaa88aa88f000f000f000f000f0a0f0a0f0a0f0a0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0a0f0a0f0f0f0f0f0a0f0a0f0f0f0f0ff22ff22ff22ff22ff22ff22ff22ff22
  | 0, 5 => 0xccccccccffffffffccccccccffffffffffffff00ffffff00ffffff00ffffff00ffffffffffffffffaaaaaaaaaaaaaaaa00110011ffffffff00110011ffffffffffeeffeeffccffccffeeffeeffccffccffffffff00000000ffeeffee00000000fffffffff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 0, 6 => 0xafafafafafafafafafafafafafafafaf00000000000000000055005500550055a0a0a0a0ffffffffa0a0a0a0ffffffffffecffec00000000ffecffec00000000ffffffff0000000000000000ffffffffffffffffffffffffffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 0, 7 => 0xff00ff00ff00ff00ff00ff00ff00ffaaaaaaaaafafafafaaaaaaaaafafafafffffffffffffffffaaaa0000aaaa0000ffaaffaa00000000ffaaffaa00000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffaaffaaffaaffaaffaaffaaffaaffaa00000000000000005555555555555555
  | 0, 8 => 0xaaaaaaaaffffffffaaaaaaaaffffffffffffffffffffffffff00ff00ff00ff00ffccffccffffffffffccffccffffffffffffffffffffffffffff0000ffff0000aaaa0000aaaa0000aaaa0000aaaa0000ccccccccccccccccccccccccffffffff00000000000000005f5f5f5f5f5f5f5fa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 0, 9 => 0xf0f0f0f000000000f0f0f0f000000000ffffffffaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a00f0f0f0f0f0f0f0f0f0f0f0f0000000055555555555555555555555555555555fffffffffffffffff0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0ffeeffeeffeeffeeaaaaaaaaaaaaaaaa
  | 0, 10 => 0xffeeffeeaaaaaaaaffeeffeeaaaaaaaaffffffffffffffffffaaffaa00000000ffaaffaaffffffffffaaffaaffffffffffffffff00000000ffffff0000000000000000000000000055555555ffffffffffccffccffccffccffcc0000ffcc0000ff00ff00ff00ff00ff55ff55ff55ff55fffffffff0f0f0f0fffffffff0f0f0f0
  | 0, 11 => 0xffeeffccffeeffccffeeffccffeeffcc0055005500550055005500550055005555555555505050505555555550505050ffccffccaa88aa88ffccffccaa88aa88ccccccccddddddddccccccccdddddddd00110011001100110011001100110011ffffffffffffffffffaaffaaffaaffaaffffffff00000000a0a0a0a000000000
  | 0, 12 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ccccccccccccccccccccffffccccffffffffffffaaaaaaaaffffffffaaaaaaaa55555555550055005555555555005500ff00ff00ff00ff00ffaaffaaffaaffaaff00ff00f000f000ff00ff00f000f000fffffffffffffffff0a0f0a0f0a0f0a0ffffffaaffffffaaffffffaaffffffaa
  | 0, 13 => 0x55555555555555555555555500000000ffffffff55555555ffffffffffffffccffffffcc0000000000000000ccccccccccffccffccccccccccffccff0000000000000000aaaaaaaaaaaaaaaaeeeeeeeeffffffffeeeeeeeeffffffff000000000f0f0f0f0f0f0f0f0f0f0f0faaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 0, 14 => 0xffffffffffff0000aaaaaaaaaaaa0000fffffffff0a0f0a0fffffffff0a0f0a0afafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaf55555555000000005555555500000000fffff0f0fffff0f0fffff0f0fffff0f0a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa50505050505050505050505050505050
  | 0, 15 => 0xafafafafaaaaaaaaafafafafaaaaaaaaffaaffaaff00ff00ffaaffaaff00ff00ffffffffffffffffffeeffeeffeeffeeffffffffffffffffffaaffaaff00ff00fffff0a0fffff0a0fffff0a0fffff0a0ffccffccffccffccffccffcc00000000f0f0f0f0f0f0f0f0000000000000000000220022002200220022002200220022
  | 1, 0 => 0xffffffffffffffff5555555500000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffffffffffffffffffaaaaaaaafffffffffffcfffc00000000fffcfffc00000000ffffffffa0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0f000f000f0f0f0f0f000f000ffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 1, 1 => 0xffffffffffccffccffffffffffccffccaaaa0000ffffffffaaaa0000ffffffffaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00ffffffffffffffffffccffccffccffccffccffccffccffcc0000000000000000aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0
  | 1, 2 => 0xf0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffffffffffffffffaaaaaaaaffffffffffff0000ffffffffffff0000ccccccccfcfcfcfcccccccccfcfcfcfcffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffaaffaaffffffffffaaffaaafafafaf00000000afafafaf00000000f0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 1, 3 => 0xffccffccf0c0f0c0ffccffccf0c0f0c0ffffffffffaaffaaffaaffaaffaaffaaffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00ffffffffff00ff00aaaaaaaaaa00aa000f0f0f0f0f000f000f0f0f0f0f000f00ffffffff00000000f0f0f0f000000000
  | 1, 4 => 0xffffffff00000000fffff0f00000000000ff00ff00f000f000ff00ff00f000f000330033000000000033003300000000ffffffffffffffff5050505050505050fafafafafafafafaaaaaaaaaaaaaaaaaffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa000000000000000005555555500000000fffffffff0f0f0f0aaaaaaaaa0a0a0a0
  | 1, 5 => 0xccccccccffffffffccccccccccccccccf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a055555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000000000ff000000ff000000ff000000ffcccccccccfcfcfcfcccccccccfcfcfcf
  | 1, 6 => 0xffffffffaaaa0000aaaa0000aaaa000055555555555555555555555500000000ffffffffffffffffffa0ffa0ffa0ffa0ffffffffff00ff00ff00ff00ff00ff00aaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff00ffffffff00550055000000000055005500000000
  | 1, 7 => 0xffecffecffecffecffecffecffecffecffffffffff00ff00ffaaffaaff00ff00ccccccccccccffffccccccccccccfffffffffffffffffffffafafafafafafafaffffffff00000000ffaaffaa00000000ffffff00ffffff00aaaaaa00aaaaaa00ff55ff55ff00ff00ff55ff55ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 1, 8 => 0xfffff0f0fffff0f0aaaaa0a0aaaaa0a000000000000000005555ffff5555fffff0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffcc00000000ffffffcc00000000ffffffff00000000aaaa00000000000000000000000000000f0f0f0f0f0f0f0f
  | 1, 9 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaaffffccffccffcc0000ffccffccffcc0000ff00ff00ff0fff0fff00ff00ff0fff0fffffffffffffffffffaaff00ffaaff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff000000000000000000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaafafafafafafafaf
  | 1, 10 => 0xf0f0f0f0f0f0f0f00000000000000000ffffffff000000000f0f0f0f000000000f0f0f0f0000000000000000555555550000000055555555fafafafafafafafafafafafafafafafa00000000000000000000ffff0000ffffffffffff00000000ff00ff0000000000ffffffffff00ff00ffffffffff00ff00
  | 1, 11 => 0xf0f0f0f0f0f0f0f0000000000000000fffff0f0ffff0000fffff0f0ffff0000fff0fff0fff0fff0fff0fff0fff0fff0fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00000000000000ffff000000000000fffffffffffffff0fff0fffffffffff0fff000000f0f00000f0f00000f0f00000f0f
  | 1, 12 => 0xffffffff00000000ffff000000000000000000000000000000ff00ff00ff00fffffffff0fffffff0fffffff0fffffff0ffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00fffffff0f000000000fffff0f000000000ff00ff00ffffffffff00ff00fffffffffffffffffafafafafffffffffafafafa
  | 1, 13 => 0xfffcfffcfffcfffcfffcfffcfffcfffcffffffffffff0000ffff0000ffff0000fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffff0000ffffffffffff0000ffffffff
  | 1, 14 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0ffffffffffffffffffffaaaaffffaaaaffffffccffffffccffffffccffffffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xb09040206509040a0600509040607005090408070050402060500504030201005
  | 6, 0, 0 => 0x4021f0f05006040a130f1e0060902131d1a00609130e1c1a00609040a010d006040a131b0d0060302130f1a006091902130f00604030213180060413170e050060904010d0700604130f16150060413060e050060904140201006040a130f1200611100f0e0d0c6
  | 6, 0, 1 => 0xb0913280e1a600090402060050b090413270e6040302131d006040302130f0060b040a130f166040a130f26006042502130f006040a130f240060b090402010d60b090413230e60413220e0d0060413210e050060402131d0500604130e1c050060904200f07006
  | 6, 0, 2 => 0xb090413170e609040a131d0062e0403020f0060b090413060e604030a130f0060b0413280e05609040a1f0f0060904131d07006090402012d0060403130f07006091113280e00609041f0f070060402130f2c006042b0a130f006042a02130f006090413290e006
  | 6, 0, 3 => 0x913170e1a006090413282f00613280e1a0500604130f0e0d3360b090402131d60b0904130e1c6320413280e0c6040a13310d0060b040302130f60413270e050060904130e0d3060b0904021f0f6110a130f0d0060413282f05006092e04021d0060402010d05006
  | 6, 0, 4 => 0x43402130f0061113310e0d0c6
  | 7, 0, 0 => 0x939130e181a007040f2f0d3f050070904130f0e3e0070b090413310e0d7090402130f3d007043c130f0e0500704130f0e3b0500700090413270e0060904133a0e160070439130f2f050070904130e381800709130f0e371a00709130f0d071a0070904130f0e360073211130f0e0d0c70904130f0e35007
  | 7, 0, 1 => 0x320413310e0d0c7090a130f0d1a0070904130e471800709041f460f0e0070445130f0d050070b090413010e0d7090e0d183f1a00704130f0e3d0500709440413280e007040f0e433f050070904130f420d0070904130f0e4100709040a130d180070904130f2d0700709130f0e381a0070b090402130f407
  | 7, 0, 2 => 0xb0904130f0e4d709040e2d183f00704130e4b180500709130f0e471a007041402130f050070904130e0d4c00704130f2f1605007000913280e1a0060b0904100f0e0d709042b02130f0073204130f0e4b0c7092e04020d180070904134a280e00704130f0e49050070b04130f0e40057090402130f48007
  | 7, 0, 3 => 0x40302130f0d00704130f0d07050075404130f0e0d0070b04130f2f0d0570904130f0e53007090452130f0d0073204100f0e0d0c7090451130f0e007090413280e000c7090f0e2d3f1a007093913280e1a00750134f0e0d1a0070904133a0e400070b090402130f43709044e130f0e00709040a130f2d007
  | 7, 0, 4 => 0x4130f0e38050070439130e18050070b090459130f0e70904130f0e580070904130f0e260070904130f2f4b007320439130f0e0c709045702130f0075004134f0e2d007090456130f0e0070b09130e0d181a704130f0e3705007090402130f380070b04130f0e43057092e04020f2d0070455130f0e05007
  | 7, 0, 5 => 0x9041361280e007040a130f0d0500709600413280e00739130f0e1a0500709045f02130f007090402130f470070b0904130f0e5e70904130f0e5d0070b0904130e2d187040e0d183f050070904133a0e4300709045c130f0d00704130f2f40050070904130f5b0d007090402130f5a00732040f0e0d3f0c7
  | 7, 0, 6 => 0x6504130f0e2600704130e161805007090439130f2f0072e04020f0d050070911130e0d180073204130f0e160c70b0904130f0e1270904130f0e6400704130f0e4705007000413280e050060402130f4b050070b09130f0e2d1a70f0e0d3f1a050070b090463130f0e709040302130f0070904624a0e0d007
  | 7, 0, 7 => 0x904130e0d6900709040f0e1e3f007090445130f0d00765090413280e0070b0902130f0d1a704140302130f0073204130f0e120c704130f0e680500704130f2f430500709040f2f0d3f00709130f0e671a007040f0e2d3f050070b090402130d18700090413060e006043913280e050070904130f660d007
  | 7, 0, 8 => 0x4130e4018050073204130f0e400c70913310e0d1a0070b0904130f0e7070904130f0e6f0070904130f0e6e0070b090402130f2d709041402131d007090402130f0d6d70904130f6c0d0070904130f2f160070b130f0e0d1a0570b09040f0e6b3f700090413170e00604130f6a2f050070b04130e0d18057
  | 7, 0, 9 => 0x9100f0e0d1a0070b0904130f0e1e70402130f16050070904130e751800709045913170e007090413310e2d0070904130f0e74007090455130f0e00704130f0e6b05007091102130f0d00709133a0e0d1a00709040f0e733f0070b0904130f2f0d70b04130f0e2d05709720413280e00704130f0e7105007
  | 7, 0, 10 => 0x97b0413280e0070b0402130f0d05709047a130f0d0070904130f2f4000709134a0e0d1a7970904570a130f0073204130f0e430c70b09040f0e4b3f704132f0d18050070904130f0778007090413010e2d0070904130f0e3800711130f0e0d0500704130f0e67050070904130f0e7700776090413280e007
  | 7, 0, 11 => 0x904130f0e8200700040302130f0060b0904130f0e7370b090413810e0d70904130f0e470070b0904130e3718709040f0e803f007090459130e180070904130e7f180070b09047e130f0e709047d02130f007000904021f0f006130f2f0d1a050070904100f0e2d00709047c130f0e00704130e431805007
  | 7, 0, 12 => 0xb0904130f280e70904130f2f430070904130f0d150070904130e0d8b00709048a130f0d8970904133a0e880070904130f0e870070904130f0e860070402130f400500704130f0e0d850c704130f2f2d0500704130f0e84050070959130f0e1a007048302130f0d0070413310e0d05007090402133a0d007
  | 7, 0, 13 => 0x8f040a130f0d00704130f0e8e0500709045913280e0070b0904130f0e8d704100f0e0d050070904130f6a2f0070904130f610e00700090402131d006090414130f0700709130f0e5e1a0070413010e0d0500709130e2d181a00704133a0e0d05007092e72020f0d007000904130e1c0060904130f0e8c007
  | 7, 0, 14 => 0x32130f0e0d1a0c79604130f0e260070904140a130f0070b09040f0e163f70902130d181a00795090413280e0073204130e0d180c704130f940d050070402130f430500704134a0e0d0579709040f0e933f00792090413280e00704130f0e4d050070904130e911800709040f0e263f007090413900e0d007
  | 7, 0, 15 => 0x4130e2d18050070b0904130f0e26709049b0f0e2d0070904130f0e9a0070902130f2d1a0070b0904620f0e0d70b09041f130f0e70904130e0d990070459130f0e05007092e0414020f007090402132d18007040f0e473f050070b090413280e0d7500413980e0d007090413970e0d007130e0d181a05007
  | 7, 1, 0 => 0xb09040f0e403f70904130e1e180070904130f0ea000709130f2f0d1a007130f0e2d1a0500709040f0e3d3f00709049f130f0d007092e040f0d070070b090413280e00709049e130f0e0070b0904130f0e937099d130f0e0d00704130f0e5e050070904132f0d1800704134f0e0d9c0070904130f4b07007
  | 7, 1, 1 => 0xa704130f0e0d00709040f0e0da60070904130f2f2d0070904130f0e8400709040a130f4b0070402130d18050070904130f0da50070b04130f0e470570904130f0ea400709130f0ea31a007320402130f0d0c70b0904a2130f0e704130f0e12050070b0904130e6b1870904130f0ea10070904134a0e67007
  | 7, 1, 2 => 0x402130f2d050070913810e0d1a00709130e37181a0070904130f0e8e00704130f0e0dabaa7092e0402010d0070b0904130f0e3d70b09040f0e433f70904130e73180070904020f0da90073204130f0e260070904130fa80d00702130f0d1a05007092e040a0f0d0070b09043c130f0e70b0904130f0e3b7
  | 7, 1, 3 => 0x4130f2f47050070b090402130f6b7090413810e2d00709130f280e1a00709044613170e007090402130f1e0070904130f1607007090413170e2d0070b0904130e4b187090413ae0e2d0070b09041402130f709040f0e383f0070904130f0ead00704130f0e700500704130f0eac0500732090413280e007
  | 7, 1, 4 => 0xb090439130e18704130f0eb20500709040a130f1600709130f0e801a007040f0e4b3f050070904b10f0e0d0070b0904130f0e3770b04130f0e6b0570904130f0e7f0070b0904130f0d0770904130e801800704130f0ea30500709040f0e473f00704130f0e1e050070904130f0eb000704130faf0d05007
  | 7, 1, 5 => 0x904130f0eb70070904130f0eb600704130f0e73050070413810e0d050070b09040a130f0d704130e3718050070b0939130f0e1a70904130f40070070904b5130f0e0070b09040e0d183f7091113310e0d007047e130f0e05007090402b40f0d0070b0904130f0e387090402130f730070904130f0eb3007
  | 7, 1, 6 => 0x9620f0e0d1a0070904be130f0e0070904130f0e910070904130e93180070904130fbd0d0070b0904130f0e477000b090413280e60b090402130f4b7090413bc0e670070904bb130f0e0070904130e26180070b090f0e0d3f1a70904130f0eba0070904b9130f0e00704130f0e3505007090413b80e0d007
  | 7, 1, 7 => 0x4020a130f160070904130e0dc0797090402130f8000709040a130f400070b09040f0e2d3f70904bf02130f0070b09043913280e70b04130f0e4b0570b5004134f0e0d7097204130e67007090413280e2d0070b0904130e161870911100f0e0d00709130f0e261a00704130f280e050070b092e04020f0d7
  | 7, 1, 8 => 0x904130f0ec6007130f0e471a050070904133a0e4b00732040a130f0d00709110f0e0d3f0070904130f0e1e0c704130f0e80050070413c50e0dc40070904130f0ec3007c20402130f0d00704130e4718050070904620f0e2d0070904130f0ec100704130f0e8d050070b0904130f0e6870904130f4307007
  | 7, 1, 9 => 0x904130f2f47007090402130f260070b0904130e401870904cc130f0e0070413280e0d0500709130f0e0dcb00709040f0e0dca00709040a130f430070904130e3d180070b0439130f0e057093c130f0e1a0070b0904c9130f0e70904130f0ec800700090402010d006040f0e163f050070904130f0ec7007
  | 7, 1, 10 => 0xb0911130f0e0d7091402130f1a0070b0904130f0e67704130f0e93050070904ce130f0d00750090413280e0070904cd0f0e0d007090439133a0e00704130f0e26050070b090402130f16704130f2f4b0500704620f0e0d05007090414021318007041f130f0e05007090402130f930070b040f0e0d3f057
  | 7, 1, 11 => 0x4a2130f0e050070b0904130e431870904130d180700700040a130f16006090413280e05007040f0e403f050070402130f47050070b04130f0e160570904130f0ecf00709043a0e0d3f007
  | 8, 0, 0 => 0x9720402130f0d008090446130f0e4b0080904130f0e0dd2008d00904130f0e3b008320904130f0e160086504130f0e0d05008000b0904130f0e4b7090413d10f0e0d0088f090402130f0d008000904130f280e0070b0904130f0e40008097204130f0e2d00865090402130f0d008d004130f0e0d050080904130f0e0dab00809041402130f0d008
  | 8, 0, 1 => 0x90413280e0d007000b090439130f0e77204130f0e0d050080904130f0e0dd40080b0904130f0e430080009040f0e163f00709130f0e0d1a00798092e04460f0e0d0080b0904130f0e0d1880904130f0e0d9c00804130f4f0e0d050080b320904130f0e0d80904130f0e0d38008000904130f0e80007090413d30f0e2d008320904130f0e12008
  | 8, 0, 2 => 0x500904130f0e4b0080009040f0e403f007000b0904130f0e167090459130f0e2d008000904130f0e930070413d30f0e0d05008000904130f0e2600709040f0e2d0d3f0080b09d604130f0e0d8950904130e0d180080009041f130f0e007090439130f0e2d008320904130f0e40008000b09040f0e0d3f70904130f0e470d0080904130f0e0dd5008
  | 8, 0, 3 => 0xb0904130e0d180080904130f0e0dd80080439130f0e0d050080904130f0e0dc000804130f0e0d05007980b0904130fd70e0d8090446130f0e160080904130f0e4b05008500904134f0e0d0080004130f0e4705007950904130f0e2d008090402130f0d07008320904130f0e43008000904a2130f0e007092e72130f0e0d00809045946130f0e008
  | 8, 0, 4 => 0x5009040f0e0d3f0080904133a0f0e0d008000b0904130f0e4070904020a130f0d00895090402130f0d008000904130f0e3d0070904130f0e0d8500850090439130f0e008d90904130f0e0d0080009040f0e433f007960904130f0e2d0080b090446130f0e0d80b09130f0e0d1a008500904130f0e4d0080b0904130f0e2d0d80009043c130f0e007
  | 8, 0, 5 => 0xb090402130f0d008000b0904130f0e437000904130f0d07007320904130e0d18008500904130f0e16008dc0904130f0e0d008db0904130f0e0d008090446130f0e400080904134a0f0e4b00809040f0e0d3f05008000904130e4b180070009041402130f0079504130f0e0d05008090439130f0e050080904130f0e0dda008090413bc0f0e0d008
  | 8, 0, 6 => 0x9048a02130f0d008090439134a0f0e0080944040f0e0d3f008090446130f0e430080b04130f0e0d05008000904130f0e3800700090439130e18007097204dd130e0d0080b500904130f0e0d809130f0e0d181a00809440439130f0e0083209130f0e0d1a0080904130f0e1605008097204134a0e0d0080904130f0e4b000c8000904130f0e37007
  | 8, 0, 7 => 0x500904130f0e40008000904130f0e470070000090413280e00600090402130f4b0070904130f0e0da900804130f0e0d0500aa800090f0e0d3f1a00709de04130f0e0d0080904130f0e2d180080009040a130f0d00709044a0f0e0d3f008320904130f0e2d0080904130f980e0d008000939130f0e1a0070b0904130f0e0d0580009040e0d183f007
  | 8, 0, 8 => 0x90459130f0e0d008d00904130f0e4b0080b094404130f0e0d832090402130f0d0080904134a0f0e160080009040f0e2d3f0070904130f0e40050080009043913280e0070004130f0e4b05007005004134f0e0d00709040f0e0d3f000c8000904130e1618007092e0413010e0d00800092e04020f0d0070904130e0d1800df8090439130f0e000c8
  | 8, 0, 9 => 0x904130f0e430500804e1130f0e0d05008090446130e0d180080904130f2f0d05008000b09130f0e0d1a70b0904dd130f0e0d80904130e2d0d1800809600439130f0e0080904130f0e16000c8920904130f0e0d008500904130f0e4300804130f0e0d18050080b0904134a0f0e0d83204130f0e0d05008e00904130f0e0d008000b0904130e0d187
  | 8, 0, 10 => 0x97204134f0e0d0080904130f0e40000c80904130f0e0de3008000904130f0e6700765090439130f0e008090446130f0e2d00809e204130f0e0d00800090402130f16007960904130f0e0d0080904b4130f0e0d0080904134a0f0e40008000b0904130f0e2d700040f0e0d3f050070946130f0e0d1a008000904130e4018007000439130f0e05007
  | 8, 0, 11 => 0x90413310e0d00704130f0e0d05c4008320904130f0e0d0c809720439130f0e008500904130e0d18008000b04130f0e0d057090402130f2d0d008e40904130f0e0d008d00904130f0e160080904134a0f0e430080904130f0e2d26008000904130e43180070b092e04130f0e0d8000b090402130f0d76509040f0e0d3f0080004130f0e1605007
  | 8, 0, 12 => 0x500904130f0e2d0080004130f0e40050070413c50f0e0d050080b650904130f0e0d809130f0e0d1a0500800090413010e0d007000904133a0e0d00709e504130f0e0d0080446130f0e0d050080904130f0e43000c80972040f0e0d3f00800090402130f400070904130e0d18050080bd00904130f0e0d85009130f0e0d1a00804130f0e2d0d05008
  | 8, 0, 13 => 0x9e904130f0e0d00850090402130f0d0080904134a0e0d180080b097204130f0e0d80004130f2f0d05007e804130f0e0d05008500904620f0e0d008094404130e0d180080904e1130f0e0d00800090402130f430070904e7130f0e0d008000904134a0e0d7970b0904130f4f0e0d80904130f0e2d05008d00904130f0e400080904130f0e0de6008
  | 8, 0, 14 => 0x9045939130f0e008ea0904130f0e0d008000904130f0e5e007000904130e2d180070904130e0d18000c8094404130f0e2d00809dd130f0e0d1a008d00904130f0e430085004130f0e0d0500800090459130f0e007090402130f0d0500809134a0f0e0d1a00809d604130f0e0d0080009130e0d181a0070904134a0f0e8d0080004130f0e4305007
  | 8, 0, 15 => 0x9509040f0e0d3f00804130f0e0dab050080b0904130f0e4b00895090439130f0e0080904130f0e2d380080904130f0e800d0080904ed130f0e0d0080009130f0e2d1a0070904130fec0e0d00892090439130f0e0080904dd130f0e2d00809130f0e0d1a000c80904130e0d18d500809eb04130f0e0d0080904134a0f0e2d0080b090413d30f0e0d8
  | 8, 1, 0 => 0x4134a0f0e0d05008090413c50f0e0d0080004130e0d1805007000902130f0d1a00709f00402130f0d0084404130f0e0d05008003204130f0e0d0c7320911130f0e0d008090402134a0f0d0080b090439130f0e0d8092e04130e0d180080904ef02130f0d00800090402130d18007d0090413810e0d00809ee04130f0e0d00809440402130f0d008
  | 8, 1, 1 => 0x650904130e0d180080b950904130f0e0d832090413310e0d008d009130f0e0d1a0080b09040f0e0d3f008000904130f0e7000709f104130f0e2d008092e04130f0e2d00800090402130f2d007090402130f0d000c80b090439130f0e008d00904130e0d1800800130f0e0d1a0500704dd130f0e0d050080904130f0e0d26008090402130f0d00898
  | 8, 1, 2 => 0x650904130f0e2d0080009040f0e4b3f007f30904130f0e0d008f20904130f0e0d008320904100f0e0d008000b0904130f0e6b70b0904130f0e16008000904130f0ea3007000904130f0e1e007d00904130f0e2d00804130f0e470d05008000904130f2f0d0070004130f0e2d05007320904130f0e4b00809e804130f0e0d00804130f0e0d05000c8
  | 8, 1, 3 => 0x904130f4f0e2d008000904130e37180073209040f0e0d3f008090413bc0f0e2d008500904134a0e0d0080904130f0e2d670080904130f0e470500809f504130f0e0d008953204130f0e0d0080009047e130f0e00732090439130f0e0082e04130f0e0d05008000402130f0d05007097204130e0d1800809f404130f0e0d00809130f4f0e0d1a008
  | 8, 1, 4 => 0x904130f0e7300700090413810e0d007
  | 9, 0, 0 => 0x904130f0e0d00798090413d30f0e0d008097204130f0e0d0080904130f4f0e0d008650904130f0e0d008d00904130f0e0d0080004130f0e0d05007092e04130f0e0d00800090402130f0d007000904130f0e2d0070904130f0e0d000c80009130f0e0d1a0070904dd130f0e0d0080904134a0f0e0d008000904130e0d18007094404130f0e0d008
  | 9, 0, 1 => 0x904130f0e0d05008500904130f0e0d008000904130f0e43007000904130f0e40007090446130f0e0d0080904130f0e2d0d008000b0904130f0e0d7000904130f0e160070009040f0e0d3f00700090439130f0e0070904130f0e0d18008320904130f0e0d008000904130f0e4b0070b0904130f0e0d008950904130f0e0d008090439130f0e0d008
  | 10, 0, 0 => 0x904130f0e0d007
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
  | 0, 0 => 0xfff00003c3ffe00007000000e18000000000000000000007f806603fc003ffffffc000000003ffffffffe0000000001ffc000001fffffff00e3800000000f1ffffef0000000000007fffe1e000ffffc7fffff8f3fc0000000003c00000003fc03f81fffffffffffe000000000000000000
  | 0, 1 => 0xfc0000ffc0f00001ff0ff00fe07f8007e07e1e000fc0fc7f87878f3c38e38e38cc83c71c71b3333336599ffe00000000000000000000000000000000000ffffffffffffffffff8000000000000ffffc78000000003ffc0000003ffffffffc000000001c0000006000000000c1fe00180ff
  | 0, 2 => 0xfc0000ffc0000001c60ff00cc07ff1c0000000078e38e360000000003ffffffffffff80001c3fffffffffc71ffffe7c1e3ffffdffffffbeff000fff0000001ffe000ffff0007ff1c71c7199078e38e3600000000000000000003ff8000000000000000001ffe0000003ffc000000000000
  | 0, 3 => 0xfff00000f1ffe000ffffcd97fffffffffff878e38e360000000003800003fc00000007f83fc03f01fe3ffffe39fffffffc73e01fe67f00fc0000fc00f00001ff0ff00f007fffffffffff800ffffff80000003fc00000000003c0000003fffff7c0007fffe007e1ffffc01e01fe03f00
  | 0, 4 => 0xe000000000000001c60ff000007ffff8000000078e38e36000000000000000000003c7fffe3c000000001c71c71c0601e38e38d99999830cc0000000000000001c60ff00cc07ffe07ff801ff80000ff8007f80fc03800003ff00000007183fc03f81ffc71ffe06041e3ffc0c1fffe182ff
  | 0, 5 => 0xfffffff001f81f8ffffffffff8007ff80007fffff0007ffffffffffffffffffc3c71c71b333333659838ffffffffe1c000021fffffffffe38ffffc3c0f1ffffeffffff1e7ffff8000000078fffff78000000003ffc0038c00000007183fc03301ffc00001c6000000038c1fe01980ff
  | 0, 6 => 0xe3ffffe33f0fffffc6fccffcdfe600000000007870001c98000193403803ffffffc000007183fffffffffc000000000003ffffde000000000fff0000000000000000ffffffffffffffffffffffffffff8000000003f00003ff03c00007fc0000000001f80001ff801ffffc01e01fe03f00
  | 0, 7 => 0xfff000ffffffe001fff0000fff8071c7fff19f878e38e36667fe6ff33fffffffffc3c0000003333336401c7000000001e3fff8d8000000000e38e3800000f1c71c6ccccc000667ff8007fe0780000ff87f807f03ff8e3fff8cc83c7fff1b3ffff365fe0000000001e1c71c726666664d33
  | 0, 8 => 0xe38fffffff0f1c71c6cfffffffffffffffffff800fff0007fff8003fc003ffffffc007fffe3ffffffffffffffffffffffc000001fffffff0000000000000f0000000cccccd9000007e07e1e000fc0fc7fffffffffc0000000003fffff8e7ccffccfe67c00001c6000000038c19801980cc
  | 0, 9 => 0xfc00000000f00001ff00000000007fff1c7199078fffe36666666cb338e00038c003c71c71b330033019807fffe007e1ffffc01e0000000001c71c71ccdf0e38e393333332699fffffffffff80000ff87f807f03ff800003ff00000007183fc03f81ffc71ffffe7c1e38e38d999999b2cc
  | 0, 10 => 0xe38e38e3320f1ffffefcccccd9667fffffffff878fffe3600000000038e3ffffffc3c7fff1b3fffffffffffe0000001fffffc0000000000000000000000f0e38e393fffffffff8007fffe1e0000000007ffff8f000003ffc0003c3fff8e4ffffcc9bffffe001ff81ffffffffffe01fc0ff
  | 0, 11 => 0xffffc3c0f1ffff8ffffffdf7f8e38000e66f870001c9800019340071c0007303c38e38e4ccc00c8066001c71c060003ffff1f9999830cc000fc7fcfd001f81f8ff3f3f3ef98e38000060f870000080000010403fffffffffc3c7fff1b3ffff365ffffe00000000000038c0000000000
  | 0, 12 => 0xfc0000ffc0000001c60cc00cc0660007e07e1e000fffffff87878f3fffff8e38ccbfffffffff33333659838e38e0001e1c71c726666600033000fff00000f1fffc6cffffcd97f8000000000000fff0007f800003fffffffffffc000007183fc03301ffc71fffc665ffffff8d9fffffffff
  | 0, 13 => 0x1c71ccdf0e38e3933333326998007fffffff871c71c9fffffffffc003ffff0f0000000000000000000001f81fffe003f03f1fe1e1ffff000000000000f1c71c6ccccccd96671c7ffffff878ff8ff7fffffffffc003ffc00fc3ffff803c03fc07e01c01c71c6000038e38c19999980cc
  | 0, 14 => 0xfff00000000f1c71c6ccccccd9007ff80071807ffffffffff806603ff8fffff8cfc3c71c71b3333336599c7ffffc67e1e3fff8df99999b2cc1c70000000f0e38e3930000000007e00007fe07ff000ff87fffffffff8038e38cc80000071833333365983800003981e00000720660064033
  | 0, 15 => 0xe3fe38e3320fffffc6fcccccd96671c7ff8000078fffe367fff8003fffffffffffc3c7ffffbffffff7dfffffffffffe1e3fff8d9fffe000ffe00000e300ffe001c60fffffffff8007fffe1e000ffffc78000000003f00003ff00000000000000000001c7000006041e00000c0000018200
  | 1, 0 => 0xfffffffffff0e38e39300000000071c71c7199078ffffffe66666cbfc0000000000000000003ffffffffffffffffffe1e38e38d9ffffffffffc00000000f01ffffff0000000007ff8007180000000e306600660333f000000003c00007fc3fc00001fffffc71c6641e38e38d999999b2cc
  | 1, 1 => 0xfffffffc3cffffffffffffff1e7f8007ffffff8780000007fffffffff8e38e38cc8000007183300330199fffc71fffe1e38e3fff99999b2cc000fff00000ffffe00000ff01f807fffffffff800ffffc7fffff8f3fc003ffff0f0000000000000000001c70001c6000000038c19801980cc
  | 1, 2 => 0xfff000fffff00001fffff00fe07ffffffffffffffffffffe66666cb33ffc0000003fffffffffffffffe00001f81fff8003f03f1fffe1ffcffffffffffff000001c60cc00cc0667ffffff1997ffffffffffffe6cbff8fc00000003fffff1bc000000001f80001ffffe00003fe1fe01fffff
  | 1, 3 => 0xfc00001ffff8fff00f007ffffffff199078fffe367fffe6cbfc0000000003ff8000003ffffffffe001ffe007e00000000001fe03f00000fff0000001ffe000cccc000667fffff8000078e38e3666660003300ffffc00003ffff803c03fc00001ffe0000001e00003fe0000000000
  | 1, 4 => 0xfff0000000ffe001ff00000000007ff8007fe07ff000fff80007f0003ffc0000003ff80001c0000000001ffffffffffe00000720660064033ff8e38fff20f1c71c6ccccccd9667007fff180000fffe307fffe603fc0000000003c38e38e4c000000001ffe001ff801e38e38d99801980cc
  | 1, 5 => 0xfffffff001f81f8ff0f0f1e787e00007fe0780000ff8660066033071c71c7337c00000e40cc00c8067c71c71ffe41e38e38d9ff99ff2ffffffffffff000000000fffffffff8007ffffff8000000000000000003ffc003fffc000007ffc000000000001ffff87e003f03f1fe1ffe3ff0
  | 1, 6 => 0xfff00000000f0000000cccccd9000e38e38e66f871c71c98000000003fffffffffc007fff183ffff301fffffffe0000003ffc001fffe000ffe38fffffff0f1c71c6ccccccd97ff1c7ffffff878e38e36666666cb30003ffc0000007ff8003ffffffffe38e0000001e1c000726000000000
  | 1, 7 => 0xe00fffff3c001ffffeffffffde7fffffff8000078fffe367fff8003fc003ffffffc007e07e3fc3c3c79fffffffffffffe38e3ff9ff99ff2fffff00000000f1fffc6c0000000000007ff8000078e38000666666cb3071fffc0003c3fff8e4ffffc001fff80001ff81e00003fe1fffffffff
  | 1, 8 => 0xfc0000ffc00f0001c60cccccd9660000000000787ffffff99999937fff03fffffffc00007fc3ffffffffe000001ff80000000001fe01fc0ffe38e38e3320f1c71c6cfffffffff80000000007ffffffc78000000003ffc00000003c000000000000000000000000001ffffc01e01fe03f00
  | 1, 9 => 0xe38e38ffff0f1c71c6cccccfffe60000000000000ffffc7fffff8f000003ffc00fc007ff8003fffc07ffffffffffffe1e3ffc001ffff9b2ffffffffffff001ffffff0000000007ff8007ffffff000fff800000000000000000003c7fff1b3ffff365ffc71c71c6641fffff8df99ff9bfcc
  | 1, 10 => 0xf00001ff0ff00fe07f80000000007ffffffff80000000000fc00000003ffff803c00000000000038e399a000000000666664d33ff8e38fff2ff1c71ffcffccff97f8000000000000ffffff80000003ffffc0000000007ff8000000000001fffffe0001ffffffffffffe000ff
  | 1, 11 => 0x3ffff003f0000000000000000007e000000007ff000ff87ffffffc03f03fffff03c07ffffc3fffff81ffffffffffffffffffffffe01fc0fffffffffffffffffffffffff0007f8007ffffff80000000000000003ffffffffff03ffffffffffffff81fe07fffe007e003ffc01e000000000
  | 1, 12 => 0xfff0000000ffe00000000000000000000000007ff000fff80007ffc03f03fffff03fffffffc3ffffffffffffffe0001ffffffffffffffffff000000ffff0000000000000fff807e000000007ff000ff80000000000003ffffffc007ff8003ffffffffffffc71ffe5fffffffffff99ff2ff
  | 1, 13 => 0xfc0ffffffcf01ffffffffffffe7ffff80000007ff0000007ffffffc03ffffffffffc07ffffc3fffff81ffffffffffffe00003fe00000000000000000000fffffe0000000000007fffffffffffffffffffffffffc03ffffffffffff8007fc3ffffffffe001fffffffffc000001fffffffff
  | 1, 14 => 0x3f00003ff03ff8000003ffffffe01fffffffffffffffc001ffffffffffff000ffc0fffffffff0000000007ff8007fe07fffffffffffffffffffffffffffffff1c71b3fffffff98001ffff879fffffff1ffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x92400002839a800004000000e180640124b3a02902496787f806603fc001b6dbf5c000000002aaaaad755248924952fffd24928bfffffff00efb92490287f7ffffff555554a2ab6dffffebe32bffffdffffff8f3ff600925bf03c8124b7c3fc03f81ffffffffffff112492415555556baa
  | 0, 1 => 0xfc0249ffc0f20493ff0ff00fe07f924fe07e1e109fc0fc7f87878f3c38e38e38cc87c71c71b3333336599fff24920511124924140000000000000000000776db6df5555554a2ab6dc92481432bffffdfaaaaa85157ffe49240a3ffffffffd5555528ab9004924e80a409249e1fe00180ff
  | 0, 2 => 0xfc0249ffc0d20493ef0ff00ee07ff1c41040100f8e38e362222224112491b6dbf5e6a0000102aaaabd755df7ffffefcfeffffffffffffbeff492fff2540445ffe4b0ffff0007ff1c71c71990f8e38e36666666cb324912492a5fffa492517ffffffe00925ffe4a8088bffc961fffe000ff
  | 0, 3 => 0xcb2fff67525f5ffecf4ffffcd97fffffffffffcfcf3cf37777777efbbb00927fd01c8124ffc3fc03f01fe2ffb6c317f5bf6d861e01fe67f00fc0249fd40f20493ff0ff00f407fb6ddb6dab4000b6db5d00000003fe4912492a5fffa492517ffffffe0007fb6c007e1bf6d801e01fe03f00
  | 0, 4 => 0xe80249a540520493cf0ff004407ffffc9248144fcf3cf372222224113bee49240a1fdffffffd5555528abc71c71c2603e38e38d999998b0cc4802492540520492cf0ff004407ffe0249480bf90249ff82ad52aad57a00927bf0148124f3c3fc03b81ff965ffe4e84bcbffc9e1fffe182ff
  | 0, 5 => 0x249fdbffff213f81f8ffafafbffd6db7ffb7ebffffff6fafffffffffffffffffffe7e79e79bbbbbbbf7dc208db6dfaf010000001555556baaefbffffd7c7f7fffffffffff5e7ffffc9248147ffffffffaaaaaa5157ffedb7dda36a5b6fbebfc03301ffd00493ce80a409279e1fe01980ff
  | 0, 6 => 0xe3ffbee33f1fff7dc6fccffcdfe600000000001010000808000081003801b6fbf5c481047183baabbd7dddb72492050eeffffffeaaaaa9455fff924902888924920a0000000007fffffffffffffffffffffffffffff00927ff03c8124ffc3fc03f81fff80493ff810ad24a40b54ab554aa
  | 0, 7 => 0xb6d000dabfbba001b4f0000fff8071c75d719b8f8e38e36667766ef33fffffffffe7e69a693bbbbbbf755d752490040bebfff9f8aaaa89055e38e38a1201f1c71c6ccccc448667ffdb6fff47d4b6dffd7f807f03ffaebfff9dc97d7fff3f3ffff365fe0000000000c0c30c322222220411
  | 0, 8 => 0xe38efbeff71f1c71c6ceeeeefdf77fffffffffe66fffb5d7fffd5affdb6fffffffd95ffffeffffffefffffffffffffffff6db69ffffffffaa82041042121f0820844cccccd900124fe07e1e109fc0fc7f87878f3c0000000000195a698654455442823c00411c6002408238c19801980cc
  | 0, 9 => 0xfc00009000f20493ff055005402affff9e799d6feffff7f6eeee6cb778e28a38c807c71c71b331133219807fb6c007e1bf6d801e01fe03f001c71c71ccde0e38e393333332699fffffffffffd4b6dffd7fd57fafff800927bf00481047183b803b81dddf7ffffefc3e3cf3cdddddddbaee
  | 0, 10 => 0xefbf3cf33a7f7ffffffddddddb6effffffffffefeffff7f7ffff7efffaebfffbfdd7d7fff3f3ffffbf7fffff2492051ffffffffeaaaaa94550000000000606186191111110208b6dffffebe32bdb6d87fffff8f2a924bffc950191fff96c7fffc409fffff6dbffd1ffffffffffeabfd4ff
  | 0, 11 => 0xefbfffff7e7f7fffffffffffdf7f8a28000c46d05000181800019340071c5147323838e38e4ccc44c8866db7e79e270cafffff7fbbbba34dd249fc3fcfd213f81f8ff2f2f3ef90820000040c040000000000010403ffffffffff7f7fffbfbffffbf7fffff2492051352cb3cd4880088044
  | 0, 12 => 0xfc0249ffc0920411e60ee00ee077124fe07e1e109fc9fdff87878f3d7fffcf3ccebfffffffff777776dba38e38e2891c1c71c726666620433492fff2540575ffecf4ffff4487fa495b692a0222fff2587faa8003ffffffffffff6a5b6fbebfeabbd7fff7dfffdfefffffffbfbfffffffff
  | 0, 13 => 0xc30cc560618619133333269980036db7ebb030c30c8ddddddbeeffffffffffe22492482aaaaaad754493f81fd7e427f03f1fe1e1f7ff00000000000170c30c6444444482273cffdffff9f9ff8ff7ff7f7ffff8001248005c15a49001403fc07e01c21c71c6002c38e38c19999980cc
  | 0, 14 => 0xfffdb6dabf9f9e79e6eeeeeefda27ffdb6fbb47ffffffffffaaee53ff8ffefb8cfc7e79e71bb33bb37799c77e79c6743e3cf38dd99999b2cc1c71041008e0e38e393111110208ff236dffebfff6dbffaffffffffff8018638c484810471833223345983800823981c00104720660064033
  | 0, 15 => 0xe3ff3ce33a1fff7dc6fccddcdb6675d7ffd2b02fafffe7e7fffa243ffffffffffffffffffffffffffffffffffffffffbfbfffdfdffffdfbfffa46dbefd7ffedb7df5fffffffffb6dffffebe32bffffdffffff8f3fff00927ff02000004802a802a81550400000404340000080000018200
  | 1, 0 => 0xffffffffffe8f3cf39bbbbbbb7ddf1c71c71990f8e79e7e666666cb740000000000000000000000000001ffffffffff3f3cf3cdddddddfbeefdb9249028f77ffffff555554a2afffd9679944d4b2cf356600660333f00926d503c8124ffc3fc01501fffffe79e6753f3cf3cdd99999b2cc
  | 1, 1 => 0xfffffffd7cffffffffffffff5e7fc1036db7eb8f8410422777777eeab8e38e38cc86851471a3322334599cf3c71e6743e38e3cdd99999b2cc036db600170dfb6c00500ff01f807ffffffffff6fffffdffffffdfffdb6fffff5f000492482aaaaa85155c71451c6403428a38d19801980cc
  | 1, 2 => 0xfc9249ffe8f20493ffaff00fe07fffffffffffffffffffffffffffffffff6db6afffffffffffffffffeaa493f93fff8427f03f1ff5e1f7cfaffffffffff9a9659e6aeeaaef5f77ffffffbbd7ffffffffffffeedbff8fe49200a07ffdf71bd115512889f80493ffafe40927fe1fe01febff
  | 1, 3 => 0x6dbb6dfd68657ffffbfff55f0a7ffffffffbbd6feffff7f7fffe6cbfe4912492a5fffa492517ffffffe00000924002e000000000015402b00492fff2540445ffe4b0ffff0007fffffffdab44fcf3cf3777772243b80ff6d800a037edb003c03fc02801fff2492051f52db7ff4aa00a8055
  | 1, 4 => 0xfff9249028fffffffff555554a2adb68006d545dd000da780007f500249000000026a0000100000010001ffffffffffd12596735775576bbbff8e79fff29f1c71e6ceeccef9777497fff3a02b2fffe787fffe603fc0000000001818618644444440823fff6dbffd13f3cf3cdddc89dd0ee
  | 1, 5 => 0x249fdbffff213f81f8ffafafbffd7e0124ffe0790249ff87f807f03fc71c71c7337820a28e48cc88c9267c71cf3dfe43e38e38d9dd99df2eeffffffffff88924920aaaaaab5d500036db7eb800000000555555aea892400240a0000004828000000000493fa5f87e427f03f1fe1f5e3ff0
  | 1, 6 => 0xfffd34d23a9f9a69a4ecccccd9000e38e38e66f071c71c999999934cfffffffffff7b7fffbebffffbd7ffffffff6ad199bffed75fffe000ffe38e79e7721f1c71c6ccccccd97771c77df7fb8f8e38e36777777efb924bffc9501117ff92c3fffc001fe28a0002011414000606000020400
  | 1, 7 => 0xedbfffff7c777fffffffffffde7fffffffdab46feffff7f7fffa243fc927f27f5f084fe07e3fc3c3c79f5ffffffffffff3df7ffdffddffbfffff9249028dfdfffefe55554482aedb7ffb7ebcfcf3c632777777efb975fffcd52393fff9ecffffc409fff80493ff81e40927fe1fe01fc0ff
  | 1, 8 => 0xfe46dbffd79f8c31e64eeeeefdf700000000003032cb2d88888881157f01b6fff5fc8124ffc3feabfd7fe000492df800000000015401540aae38e38e3321f1c71c6ccccccd9667ffc9248147ffffffffaaaaaa5157ffe49240a27e69a693911111200000000000000ad24800a00aa01400
  | 1, 9 => 0xe38e38ebb71f1c71c6cccccefde636dedb6c1e32bffffdffffff8f15524bffc955d117ff92c3fffc057ffffffffffffbfbfffdfdffffdfbff6dbb6db5680016db6ba00000007fdb68006d5fddd000da780007ffc0000000000015d36db3d15555120abc71c71c6643efaeb8db99bb9b6cc
  | 1, 10 => 0x720492df055005402a80000000003bb6db6faaaaaaa51540fe49000a037edb003c015402800000186198a000000000444444922ff8e79fff2ff1cf3ffcffccff97f80000000000002492580000000157ffe49240a3337ffdae95554000abffffff6ad1ffffffffffffea94ff
  | 1, 11 => 0x3fdb6003f08924800a00aa015807f22496d4bfff6dbffafffffffd57f4bfffff03d97ffffc3fffff81ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80012492a000000000000000002abffffffffa3ffffffffffffffa9fe0372480050002490014000000000
  | 1, 12 => 0xfff9249028fffb6db4f555554a0000000000001990004a280002a5003fdbfffff5ffffffffd7fffffffffffffffffffffffffffffffffffff0000004a970000000000000ab5807f200048007ff6dbffaaaaaaa515524bffdbf5d117ff92c3fffead7fffffefbfff5fffffffffffbbff6ff
  | 1, 13 => 0xfdbffffffcf77ffffffffffffe7ffffedb6d5ffffdb6da7fffffffc03fffffffffffb7ffffebfffffd7fffffffffffff52db7ff5ff55febffdb69240000fffffedf5555554a2afffffffffffffffffffffffffffffffffffffffffffffffffffffffff248db6dfafffd24928bfffffffaa
  | 1, 14 => 0x3f91b6fff5fffa496d17fffffff55fffffffffffffffffffffffffffffffb6dffe8fffffffffff55fea7fffffffffffffffffffffffffffffffffffffffffffdf7dbffffffffddffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 246 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 246 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 246 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 246 then wireAt i else 0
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
  | 5 => 9
  | 6 => 123
  | 7 => 998
  | 8 => 812
  | 9 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb71e0033aaf75a6da46a5ed85b399da95ab85f1a5998ce273824bdc22966836d20ac11d2
  | 6, 0 => 0x836cb9f781f5118a7fbfa4ee7e31f5f27ca4ac4778aad96f77612cc274167a0172fb2d8c6f07f23b6cff81af6ae98b616ac83607692da233676a836c654e72d26222274860a4aaf36083d9e059549b58594ba4a05868643e56c4359955756bf751a0e4ed4f4d01084cfe691048167638475196214579d9644458a08642076b9140b9f504404bc9ac3da0e7f23c9daea83add65343727e8d73482503134480bfe32a5100031d31b962ee7136f29429347276014ca245df2de2251a3cc215566ff207ec37d1f46b44b1b78b81e1aaa900e171477081242c2f611fdd78d10b79fd210ae16e80fe430d20c42b9380a30c9070a27e45f0998780c01afa9830104a847
  | 6, 1 => 0xff5a53a9fa20347ff47c5ba3f2c62e8ff278927eeffff00aed8720b4ebee6eabe958b461e307f2fee2e1d854db6ee088d0c708b2d09c9440cb95d9adc69217b8c5dc8637c5d1e4c3c4e6aa82c4bde190c49efcc3c1077b21c09000e4bcdebfffb950e19fb7ff0bb4b7b4bcf4b763e024b408a4c6b3e9e5c7b1cc7a63b07f6c5caf16e2a5af07eb03aec1bfaaae4bb3fbaa9c4fc7a9e24b77a52f0c9aa4272d22a3ccccf8a36e0842a1699c799da5a1ca9d381393980b42eb97ef8ab2969f313394aa36af9487fd7d94105b51934d211691ce18658ec369f28ae43a91894db0a487def62a84730e9283ffc6c9
  | 7, 0 => 0x1067e67b1058ad200f5ad0bb0eda3acc0e9bf3170e9bbe830e4427690e3a65150dffa8a60df55ab60d9376f60d69f8b30d4eb07c0ca0f5270c51f0e90c1a8ae60be626c50a74d4000a5779500a35e04f09d6dd590975d7d20915a7cb0909518d08cc92b40891d3ec087bc6d5087b508f0854b334080ed2800808a72c07f001d107a8ecb8077c039807778738076ca8b5073101d6067b72fa056c0a580538722e0531292b052e828404c274a203d71d2a03747a5c0352193f034829b802f837d302d6b59702c0323a02af43b60285c8da0218019b01efe8a701d9bbc601cc892a0173efe30150beaa0139acb000e3454100cb95c900957acb008fd607008cadbf
  | 7, 1 => 0x2115402d21146e2c20ae554020a9d5a3208cfc25205b4efb203fc9492014f6c61e40eba91e142fe71ce915e71c7cdbcc1c71e4881c1b4f211bff9afc1bcad3701b594fd71b37b0251ad7126d1abfa9ea1a8ed1bd1a8af6b41a10a4a2195f3bea1931313f191b9f8b19011df918fa936918cccf8b1885cd54181c0ca3179f56e0175e0d31175808f01749637516ff47ca16fee69616c07683165248d9163044fe160f47b9157ca56d153e33c31515ef1014c20e4a14a2713214742edb143cdd4213b0aa6913b0044513608136134c178f133996d8130fd46b12c267c912344f22120d0f3e12070eea11ded80711bc74d3118e29a21184775f10d0e74110a1038e
  | 7, 2 => 0x3283eaf03283065332607e9c3238bb093229cf8a3204fa4d31ddb2e431932a863164e7e830fdb59830c1874830be6335300dcf042fce003c2fa1bc442ee83a8a2ea2529b2e51cea52e1c74ad2d62ead42d42abed2cf1b2a32ce16d0d2c2916912be875e42bd80c312b986fc92b7c21eb2b0f830c2a9d14172a5677f529ea602029b903242992d30e28e7344628ab0abf28124cda27e6dd35274f2814274327e3272ca486268b5817267858ab265d7657263606932613b6ce26041914260300c025c10396252993fe24e315d324a7126b23dc85f72362218522fa8dcb22b4a6cf2273fc402233433e222cbc99220beaaf21fc0c0b21e02600219409bf214a7dcd
  | 7, 3 => 0x42aa2aba428814b9427d6d00425cbab8412ec884412b806d40cbc70d40bc82d540b0f8cf4088dc534062af31405f465d405830e33fe026c93fc5c2233f5b89b93f4384b93ea6761b3e9e3d9f3e4be91d3e1573a43d6d90453cf23fa03c58ab683c3132a73b9a69de3b56b80b3aafa0d53a7f4e393a4bc6ec39fd1359395d73d2390a1faa3899c02a383e24a837ccf38237c7098336e9b4de36b585e236823e55366f70bd362166ce3610934135e429ae35d2ac5935c8ed5935bce913359441ce356e6ab735544d1435179ab534ffb5ba34d458c734a6c2d23407e6ab33f4f10c33e68d3533a2557d33a1d4ea338cd1a7336bcf103347b6d533153461328d461d
  | 7, 4 => 0x5283bea7522f72ed51bceae651b27c0b518a81b5517d032a517586c750447e7d4f44c51f4f2366ae4ee0995c4edfaee24ecbfa234ebfaadc4e91e46c4e82f7614e50438c4e04f6154deb8f024d8ff10f4d74e13f4d4045134cc975b84c9e3ebe4c0b9c724b4b224f4b1ddb444b1abb974b01ae4b4af7ca634ae764b14ae07b7b4ad4bf8d4a386e6c4a2d75e249fab5e9499192fa495d7fa1493fe198491384b74910dbce48eba98648d1af47485aadf047ea749447b536f4476700174763d512470492d146b293ca46007c0b45b5c21a45a8854c459b451e459003fa4567e38b45653a6445553f88446036eb43c02be1438a343e435f33b6435eeaeb42eea78f
  | 7, 5 => 0x644c9915642f99e063e0daa36368653462fb681962e9a1cf62d1bbfe62ccf2c461109d0b6105ed1760f4b70060e056b160c7496560a491855fc444005fc3ccf35f81a1c95f80e1005f4173ee5f1c13215e849fe05e7eeda35d557ca95d448e255cb99ddb5c8581a55c6f06355c34b5515c1a795b5bf9ce315bf685265b5bdba75b3fd6e45b21f82e5b0364165ae670115ae63bb05a6f4f0a5a3f1ea55a25d2055a08ae9e59193b2858a719bf5843081a57896fd05760a78356b3e7e0564a25305627727b5613d8ca55e5f96d55d15a345566d9d9547a2e715460e1a25402e19b53fe502253d69f4a53c3432c5377a57c533f520a5339be9452f635d452bede43
  | 7, 6 => 0x73fad5ba737b8eb1737aeb057356a80d73405c567318b35073116756725cb801719afeef717cb6c07165625d713db18570f0696570dfdc7e70abd6ca708d871c708c04e07050965670426b72703e3a6a7034ea246fdf32616f620e026eb3f09e6e7d88a06e3e6d736e2fbe2a6e1286a16e0f47026d309e626d1c5fc06cf638bd6cd6c8606c951aa06c5f0b096bdbbe3f6bc734426b7f01cc6b71051d6b1de3326aeb45f06a9519376a24140c69fc764669840b4f68f7627768825ff86817592167f86621679e922067886c83678286006770f194676a836c67501ccf67429e4466c92d0466afd5556608295f65cee4de6599a71c64e4a61b64a7e10a646ba50c
  | 7, 7 => 0x84da021e84b0128484a63bd984912db7848f91948469c0f98422344c8420165c83e04d168395fa1282c4879381e18a5581c1eef58114bdd5806297bd7f7740317f6a15a97f34ac6f7f1ebabe7f16c98d7eda0b387ed72b9e7e9994d17e77af467e5bc93b7e36f1407e1641fe7d4e079d7d418acf7d0d2faf7cd451587c5e952b7c06d0a07ba30c417b9617777b5f54757b2246947b205a2c7acfe91f7a8977857a804b167a7bde1f79a21aeb79739b36795cd69f7923b56e7909d348784311967814fb1477cacf20776d562d7760210e775abe12772dadb27703b2f776faa742767f722f763e52c0760eb67b758401bd7567283f7522dad3750cc31e74f0820b
  | 7, 8 => 0x9afd2e339abf43489abc16a09a9a9c9d9a847f429a552cae9a06c13999f07409993a630598deb09c985f9923979656a29757991a9752cf4796d51fb796a2bc8f95ac9039957ad503955b04749408121693dbdd1892ce3a7a928f374991bbdcff9126458f9117501e9110daea90e33b389085ce4d9079741d8fe80ac78f978ba18f0e14ce8e9086588e42fc948de4625f8da333cb8d9f7cfb8d93fd858d906a3a8d32f1478abe55c88a9398608a6c67b38a5d4af889b4ce2489a8159289736377896c9c9e88de689b882df26787ef607b87baa353879cb8be8706894b86a577988676cf71861c2e0f8611d767860495ee85c0b9b6857d0f578561294c855f55c7
  | 7, 9 => 0xaa95e791aa5ff9dca9f41e6da9cdad30a9be5ca7a9adeff5a96e0869a954f54ba9497ebba8c8c70fa8ba78a9a84df81ca84c7657a8256803a7d15241a7899cdaa70ff54ba6f2a527a6d67604a6a46309a6971700a664adcfa6572f44a654f32ba621c07ea5fc1a78a5efcd55a5df2d46a58c3994a56db6dba55672b6a4dddfcfa4d3afe8a399d6f6a30b828fa2ff17c2a2d4b0bba2c5ab50a209c314a1ff4b3ca11191f4a0c97d869ffb34449ff4e7b19fdbda659f9a92f89f6208409f25729f9f0c4dd99ef1b5419ee8402f9e5b90519e57715f9e176ecb9d693aad9d1992669d0baa739cde526c9cd608989c9face29c89ed749c542b6c9b86401d9b0e5f31
  | 7, 10 => 0xb99d2edcb9012b50b8c5fb2db8bbdcffb89f86c5b89c9b0fb89a4bd5b82f4b4cb819a5a7b7c8b347b7abe818b78e6097b777c4cfb7223e37b71603e4b690892eb67cc0c3b63473b7b61ca8deb5c738d6b57cd63cb574d8fab55bb435b50de9bfb4ccb289b4c678f3b4beab55b3dd09e5b34acaf8b34a013ab3116145b2de4f3db2a1d77eb26ac372b1efaf07b1ea7882b1c24a7fb12eba5eb125e16cb03607c1b01a02feafc067caafa095e0af52cb6aaf497b24ae612fe8ada14042ad97e07ead977fb2acf5c393ac9d4b7eac5bd2c7ac52b293ac523555ac39bebeac2d1129ac1622fbac013418abed989dabe09f9fab739c09ab658904aafa63baaad8b033
  | 7, 11 => 0xcb214f4fcb03894ccaf987d9cad1201bcac3a190c952a32ec8f82e7bc8c49cb4c871f6cbc8677298c861f688c785e859c6db6c58c681d85ec67f23bdc5fce653c5ba0898c56630fac5001c98c470b142c465a25dc46159fdc4484cb1c439c78cc40f2df1c3cbc00ac3be417fc3aba13ac26c7280c1c6a856c1af5cdcc19d24fac1816788c1609695c11c134cc100e931c0aad342c05b82abc041c7fec03691f8bffe1095bf9f569dbf7ad17dbf4c849dbf33a383be86551cbe844f39be47eddbbde778f5bda6d551bd816734bd67066dbd62e0cbbd5007a4bd42eca0bd339cbebc62989dbb9b624dbb8dba61bb8b5491bb45ae94bb016d98babe8c3aba80a4a1
  | 7, 12 => 0xdb33a2eadb2d4183db126aabdafe5c63dac79d07da9ae5d0d9ec8cf9d9dbba11d969bdaed90dbaecd8d6f9bbd8c49050d8b3a6c1d895c88ed8726130d8196692d81694bbd7f60505d7f3419cd72c570dd6ef4466d6cf9d79d52c3a82d512fa53d4fca1f7d4a27a0dd4550fcad44bf036d43ee6d4d42cda16d411b917d40d082cd3bf3db6d3b5ed70d2f06e18d25ed2d9d234f3ead1f00881d153557bd14c61b5d0ddf4f4d0922614cfe00e55cfcce651cf4c4c6acf15ce35ceb2c227ce80a2d6ce30afc8ce2a00c4ce229952ce135fd6cd9d19fccd811539cd3d5fe9cd277a05ccf20270cc731cd4cc478247cc34ea2ccb9fec7acb82671bcb735301cb2f93d9
  | 7, 13 => 0xe8bdf12de8b96856e8975068e84f7ceae7e1bd1ee7c77049e7911db5e776c717e6e9c486e6bd7ad1e6ac7296e69c1567e603d098e5eb0704e5d574bbe5d3c32de5cf861ae5a3a3b0e592816be4b06ecde49df656e49709d2e485ba91e44858dae42b15fce3e840e8e3e5fccbe3a1e3cae2e37376e2d72b5fe2bad37ce27f78bfe26e299fe2534f7fe24d3f82e2443485e243d4c0e2269ec9e21090ece1db59c8e1875d54e157204de1366727e0f8803fe0dbc101e0cf0ae9e0560425e0183b01df2f56a6dedfcd84de83f0e0ddbba01fddae5ff1dda8da39dd5737c6dd0386cadc9f5b07dc8abbcedc44bed7dc203b73dbc2816ddb8828b0db6ae912db57c61a
  | 7, 14 => 0xf85763bff801f80bf7aedcd5f7a0f4e2f78595cbf766e720f75ce064f6d0cfe9f6be1b59f69b7680f5ef30d3f5a8419df4e2068bf4cad83af4959a9af48dc47df47d0dc4f436afb4f3e65ab9f2f19ae5f2c921e4f27f3024f264f621f25056e8f22a66b7f1ee5b8bf1e5d68df1e2f5d1f1a6c6a7f1116d86f10f8f43f0f93e04f0b3f493ef57b508ef0bdef8eee682d4eeaa9cb3ee9f484bee5db8d9ee5c41c7ee0f2c2aedc161b4ed970bf3ed828e9eed3c9defed0ec2bcecc37b31ebbf6fd7eb9112ffeb8a2c20eb7388ebeb6ffff9eb5b6847eb05faafeab87239eaa74662ea671e88ea267ae4ea0c0d75ea010cc7e9f30323e9d2a346e99bfc67e8e23e30
  | 7, 15 => 0xffd53bdaffd52eb8ffb18372ff7013abff6babe3ff3a2508fefc7330fee3b517feb05e48fe9edf05fe9888c1fe90d458fe483483fdf39789fdacc1effd11cba7fc792c06fc5fb3e8fc5978d2fbb3eaeffb9b0fd5fb7b65c8fb48ea22fb3647f0fb28c0b0faf72a31fad5b815fad5af74fa82cad5fa747ee5f9fde3c6f9f63498f90d2aacf905cab7f8aa079bf89ec72ff88a04c2f873e710
  | 8, 0 => 0x12dcf80212621fea1203cd3d12034bf411aa665d1134d98b10fb98ac100673930fd78a7a0fc3b1df0f3fa5900f3ad1d20f3808bd0f1efb710f0eb80d0e6e27760e0815b50dc84fe20d82bce40d7d6c860d35e4690ce9471e0c7be21b0c773f860c6a0e1c0c61d3620c5d09e50c0d30c80bfe0a830b0609310a7b81a90a7084620a39349c0a1fa6d609cffd82089092cb07db97c807c4f17b074f5184072f7f9a06e1b52406d864de069910f8068a02260611f02b05dedabf05576b5804d9263804c0635403c5ab7203b7b6530335e21d033360f9031a46c5030285c3029f3d03025d084f0207384501dbcf08012c9525011ae94c00ddf2a30028e6e600274461
  | 8, 1 => 0x2b7606152b61d0852adb030f2a7f57d22a709c152a4383fa2a134ad929c14690299e18fb298a64c92946da2728e43b1e28c7ba932770017726bb185825c7729b25b8ea7e258b0893254a64ef25050bbd24b741472433e4f42406283b23d66c0123771c9923511c7e224ab5592227758f20fe59dd20e98c7920d53b2f209f67772073dbac20413c611f598dcd1f3737ef1f233dd11ebe6d631e4504de1dedaf2f1d6cc1251d48f2521d29cf891cf51ab41cca14431c726da01c4f9d401bfa5e071b5837d81b2c93f61afe2ed51a8a871e19cec22119056fde18d249fc179e92531795e897168f19c1165c071914d8760713f1825713d5d67113741cbf13172ba7
  | 8, 2 => 0x407127ea404f1c0b3ff68f7c3f6bf1183f3c68383f22939f3ef803273e95daab3e26646d3d79f0be3d4653de3d421e443d4090303cecc7523c82caf53c5548163c1a0eb13b772aa23ac240543a93fdb639def1f939b588833958a0f3394fb8b4394f079338e1339038bf9366375cae6736b8da2f36a4a3bc367490733665029135758c3a351f28e7351a71ab346eef693415ef49340a2dc333fa8a6f33af252d3380ffa7331bd8e232f7a62632ebe777326090e2321af59831f62cad31e4c1ee31cd2cc2316461b03157935130f8a768307e3de22f822b562f6adf782ecb0af82e5ad0f42e4d59812e33970b2de250752dbc729b2d616a342d3767d92c54b4db
  | 8, 3 => 0x56f6dacc56bc14ea55d71e3d55b0691a55802c5955432b3054e7127f54b439e854acda40547a381d536d36bc52d9dbb352c743405288adbf5259d3f651e8ca485184b1505169f3c24fb656414f67b15a4f47666b4f3dc68f4f23b3f54eca5aec4ea4dd984d5b0f1f4d4d1ae64d1f0d0a4c976bcf4c197ce34b8bd0864b1a6c944ad6c4c94a80849f4a558d764979bcf24974c04748f213334881287348729a87485d335648262bfc47aa8650479eb2bf479b573f4729fcca4719203d46710d20462a81b7455186bb44fac76444cc331244bce07c44542e9c43ef3faf43007ac44273a13c4210a9cf41bedf38416d3a76416b83fa41579f7d40fbaa5140c24e17
  | 8, 4 => 0x6be59fe46bdfc9916bd100ab6b6945db6aef6af06ad2bbe86aad1ab56a49ed7c69f4777369a020e96990f25068f2e2c1687be4eb686b79bd67f6d03567c38335670c27f966a83bea668492776673a3f365ac0cb8659bd6d46589e6d0653f8376650d018563e0daa362fdb38362e4a82462df2e2261ef8f4561c4ca0961acaf4061aab76f616e6cfb615cecf9611f4c9560de9ed760800df6606bdc575ffebdc45faa0f485f42f66a5f0aed525f0070025efc72495ec4e5225e76f40d5e46c38d5d9313835ccd19515c09abb45c0969285b642e405ad63cb15ab1743c5a718fc25a659f515a4f1bf45a3189ca59e10fc7586cdc5d582c6ced57fb0ff156fefd65
  | 8, 5 => 0x7cc55b347c5139427c35fc257c29ac4f7be224367be06ce07ba151157b42f7367b34b1e67b0689127a915ed17a8977857a72d5957a4f05177a4a86af79fcbc397922f379789c2ad67824a81777cb5356775fe21d76f5200b769239d87656ba3b76104223757c98e975799391756a51b37506df3b7433b9e77432ac4a741e585273d8428573c806ee739aba4d72e8399172de8bd972973ea3726882b67265fc27724be98d722f1a6071ed8a3971e3484c716e180b712eded3709007b3706ee5427014b70e6ffb47d66ff842d26fe334a96fdeeb236efb5b9c6ecbe70b6ebce14c6e9f6f316deb298d6ddf9bf86ce1db266ca5b7746c7230226c3fb0cc6c2af978
  | 8, 6 => 0x8d217f1f8cac0e998bfe1f158bf8ef468bd5dd3d8b313f378af699a08af104c38aebb8cd8abc432d8a80765f8a59084f8a31c0758a2c30a9896c9c9e896c6154891d8b73890870db88f3d1a288d9bf0888d0581688895147887fc317879cb8be873abcfc86ca8c4986b12f5d869920c38679d8ee863e8dca862c0e78848e7339847427a6845f52cd84515c62841082cd83a7510f838f11738366f5eb834f78638335bccb8319792382d244e082912c538166b81281609163814eb243813494a080f8674380bf2f2980761e008065600a8059a2527fd0a08c7f3218677e64327c7e439ce07e29b6107e1a41d17e1902957df89e587d4fed507cd1c3137cc8d37b
  | 8, 7 => 0x9e937c8b9e7fde839e2ebeaa9ddc40279d9b0b2d9d99e6009d5b548d9d4346a79d1eedb49c702a6a9c2db8489c0081ff9b2729919b2579739af4a6149abe4f199a64342499f3538199eba47299e605dd99d191d89980045f99601a5b99563c299953801d98a02c33988a940b9856c76d980b9786976f1083973ed5bb971576b396d0746a96c7ac3d96207c38961097e395dafd7595a5e40295244d069510fdda94964da3948b2054943c37c092b76c1d9292db5692586433924c0e44923e8a8f92271bc392251e7692239134919acc22904481bd8fd5b8278f532f108f07ff298e8a72468e6174548e51afca8e446f9c8e2a5d028d8d8c8c8d6196138d4cfa1f
  | 8, 8 => 0xb4005fd8b36f1e86b359fd8cb30751c1b2f97e81b2716118b1c03c6db1b9b89cb1969067b0def860afe6373aaf890e33af29480eaf18598aae42d19aade478c5adb40031ada2c284ad5b52d7ad512624ad2b887facf5c393acd12ef0ac905a35ac857047ac4113c9ac0707d9ac03c689abb93d63aba72f48ab8d39dcab8343f3ab658904ab24231eaaab0016aa8f5ebaaa57ed2ba9dcb0daa9167427a8b166afa87d0737a854886da7d6ccb2a7b6a8d1a7b45779a787170ba707e295a6ca2c42a6c36e48a69ea38aa641cd3da5e1048ba595d4a4a4a1cf37a4219285a381d7eaa2856c09a1f93924a1798e48a02f27be9f796eda9f665d639ed6f20d9ea809f7
  | 8, 9 => 0xc6961c3bc665ab70c5d12534c5b466f5c57e8c6bc520b378c4724e40c401c7bcc3c94e1ec397ce49c3951c46c31a71ffc319c056c28895cfc2838668c25b793ec2054b3fc1c961a3c1c7c6d9c1b2fdc6c1a17268c1162fb5bffa6377bf203be4bf043721beaa9bedbe46a967be447e4cbe3cff8dbd29a123bcb08eaabca839f7bc99bf6dbc61b383bc493651bc1bf5eebbe65413baf6b536bac7e909bac266c8ba6412eaba5dd02cba0fad65ba0d321fb9a9397fb94a71c2b917cd8fb91526ddb8fca74cb8a6039ab89f86c5b883a0bab873dd03b6d8d75bb6b87180b6ad522db68da774b6074455b5f3d32ab54ee1f2b4e46663b4ca53c9b4bc9425b428e0a8
  | 8, 10 => 0xdbadbba2db8f2f5ddb22e5a3da3e4308da3bba91d9d02d79d9997548d980a4dad94d664ed8bf007fd8a058a1d886ad6cd85ec19bd85dc771d7cb2525d76b586dd744e4e4d7202886d70629ebd6d9413cd56e1b5dd56a2110d553ab03d395ba5ad3360f72d2ef6187d2ef3c3dd220727dd170931fd1300d07d0a04b2cd037d80ccf56029bcf3c511ccf2bfc21cee4c0d7cd6a2309cd2c68a3cd12eb77ccf7257bccf611f9ccaea0ebcbf8a2e1cb9ed109cb56f0a8cb4a5d35cb1b126ccb078035caff024acaea6e3dcacc134fcaada87dca6f605dca247a61c9eba3e0c9dc7472c9c2ec3ac9a9074bc93813c2c8d4d1d4c88e04d1c7b2b977c749d4ecc6ff1725
  | 8, 11 => 0xf1585dc2f1551f9cf110d2ecf0fa02bdf0cb414af0c94cbff0af7675f06af465f062e301efced22eef56e089ef463ff4edd61869ed4cb68cecdca221ec02065ceb9a0147eb94363ceb6e52dfea52f08fea35130de9c11186e98d012ee955a311e92179cde90c618ae8518078e7919837e7484ecae6dd75bfe6c5ad87e682d354e65117a9e642a797e605e7c2e5ca1755e5b9d19ce5b3348ae548998ee4f1973be48b24f7e42de242e2b31bb3e2699555e1b418c1e19a597ce18cd7c5e0ad28e6e079795be052c65fe02ff8c6dffc3c88dff6d8e6dfdc66f4df7e4a35df752a01df632782ddcd5c28dd4e61d9dd2676c2dcdb46dbdcae7700dc400327dbe4cf51
  | 8, 12 => 0xff26a433ff1600c5fea82cddfe2600bafdf39789fde618fefdae81a5fcfd74c7fcd07d12fc9a46a4fc481500fbfa4a8afbd7cab9fbb7c077fb8c9ad2fb7f6cb6fad91c3efa8ae9a3fa7fc083fa3b72c5f98187cef8213c27f81e769cf7e6f7f4f7a2ccccf783d16bf76ac41ff6ba45b7f6b1a46cf6775773f65a6128f6288c93f4ea3e47f4e5aef1f4d53b27f498f3c6f4985f28f4873ac1f3f7ad9df2cdd8a2f29d48ebf284aa95f2721ab8f1714c2b
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47e0183b01dec9a6b6ddcd7784cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b398956eb2f317faaa179779a31aba409222e77085e9baae7b9511f563e0daa3586cdc5d4328eb013f2081f13d421e44343d60ba31caa44b2efa42272eaf1240227957f715d5932113753dcd12859ef006b831c80542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xe21020718305918204c1b884ca0060c00000000078eb084098300016200810006a1024000006808204000004208000104400810008c10240400464082046ab08409830001602081000c4200408166108130600000000028008004881000001022000046049204000000708380188504810000000000705610813066c1024218000000104416382c900608002048420200310601020000000000400409084000000080103
  | 1 => 0x22a0510300118054818000ca2840c0000000006000000508100055150818000a82c40c000645420600014091030000021040800808104090161081306000006408207984204c1a32c210260c00620412048ab084098300115020810008c0824091c2040e3060032a4010271181254c1b884c98060c00020122048e3024a983000000000121ac210260c0041080204000b24010200080018810000401c409c420412306
  | 2 => 0x1322010300000504410006000c40c0045500206003024a90300000054410000000001000400122060000c0910300000038400000301c40c00160152060003203103001190548180000010208000000e10400230409030000a038818006002440c0041504206000000b0810000001840800000000040000016104002324090300000300410000000c200000001210000000050820000602881800001002080000000000
  | 3 => 0x2120110300000048408004080c40c000580a20600000090820011510081800001022040043406206000800910300000028418008001440c00610c9206000b28a10300115450818008081440c000580e206002024090300015048818000021020800611152060002a071030001601881800000042080005915206003008a90300000400410000b02440c000681520600034409030001501881800400144080003812206
  | 4 => 0x2c8290300015454818000b20040c00008122060020a8010300115038818000b21240c00058022060022a0310300109400818008281440c00204122060023001103001844248180040a0a40c0026500206001800510300180414818008682440c000080a206003000b10300195400818008280440c0000806206000800510300016404818008a98040c000550d206000000508000184204818002c00440c002040e206
  | 5 => 0x20a0710300015424818008c8a840c00414062060002c6010300109038818008000c40c004240620600202091030000001841000ca98040c00000411040002c6a90300105300818000c82440c0040415206002306490300115048818008498040c0065440206000004a88200015028818006a81440c000004910400202031030010510081800409aa40c0005840206000008208200016204818008488040c00264c0206
  | 6 => 0x8a08300000434418000019220c000010110600000600830000005841800000a820c0000085106000008008300000100418000001c204000000210600000408830008145481800c422a40c00354122060022a0110300016434818000a9aa40c00631152060021a05103000d9054818006a80c40c002050d2060020a091030018042481800c420a40c0042412206001300a90200015414818002000c40c0000012106
  | 7 => 0xc510200000628830000041041800000aa20c00000d5106000002088300000424418000020a20c000000e106000000308300000454418000012a20c0000015106
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x70605040300020100
  | 6, 0 => 0x161a09190a18170e1609151413120111100f06030f0e0d000c0b090a09090803
  | 6, 1 => 0x261d2524230f1c0f0922010f0f21201f0f0f1711091e031d1c16100d1b010f0f
  | 6, 2 => 0x2902172f202e091a2d15190f000e0f0d0f2c0f0a12292b2a011f032901282720
  | 6, 3 => 0x128363509153202171715211a3411300015180933322a2d31300f
  | 7, 0 => 0x414a3c0f4948174047460906451c44264342093c41403f3e3d3c3b3a39093837
  | 7, 1 => 0x5d0d09594f5c45595b5a0d59580f573b091c5655540f535251504f4e4d4c404b
  | 7, 2 => 0x5667594b3666654051510f0d4b0964635949620909466149605f5e5a0f0f594c
  | 7, 3 => 0x736b7271094051487009506f59560926626e456d6c5940360f6b430f0d6a6968
  | 7, 4 => 0x3c40570f0f5a507b37456d590f5a7217437a79787749454d090f76754b4b4374
  | 7, 5 => 0x82093c5149814a80453c48600f7f09406049513a511759097e7d40507c3b0949
  | 7, 6 => 0xf870d6e8249556386850f094540405a175149404d5a51401c4309840949830f
  | 7, 7 => 0x825a09456c4951638b4b4b400f626e46562638828a7b650f597b89885b516650
  | 7, 8 => 0x3b1c7b828f8e178d094b4b40747356404a827b66406b430f41568c3c410d2609
  | 7, 9 => 0x7209953c83833b9479930d920d666d90534026911c400946095009753b560f90
  | 7, 10 => 0x5160400f83875698090940590f82977e534a5656572b093a094a0909171c966d
  | 7, 11 => 0x6e093c3d400909494a664a9d4b53490d810f409c819b5540410f9a590999363b
  | 7, 12 => 0x490fa20f0f407e38338a427ba10959a0090f759f3c414444564040499e500f79
  | 7, 13 => 0xfa07940a54540510f492679098c444b7c0f0948a44e541a82a382095a8b0f09
  | 7, 14 => 0x5793409240ae53467eadac0fab72aa7e0983a990464109a83e4b0fa70f26a61c
  | 7, 15 => 0xd09b13383b0495a827b095f6049404a093c363c00490979790f879da0593baf
  | 7, 16 => 0x8f37b492590f6644b30f7949694f4982490949458a8b0f98595909b2417e7e02
  | 7, 17 => 0x8226407e824409b788a2b6690f3b40453640b575a41c0f0f497e83b549403d09
  | 7, 18 => 0xbb09793e83b656929cbaa0b94aac40443c59495b0f8349097c79b409404b0db8
  | 7, 19 => 0x8749be9d09508f40bd0909403c090da30f764436bc454582ac0f265317490d59
  | 7, 20 => 0x3b09a3093380b14a0f454243c15f824009c050567ebf0f09643c690f7d490f49
  | 7, 21 => 0x490f4026497e44c309b10f263782c00f824fa33cc2c04e505e260944943c157e
  | 7, 22 => 0x49093c6633a40949c549c417bbaab15a829c4c40b50f7909b9408f0f09516669
  | 7, 23 => 0x70c70d56560f8240c64b690f5617aa83886a6d0909587e580f0d0d7c0f514082
  | 7, 24 => 0x7b77c1530e40bb410f8294cb17660f40ca090f097951651c170fc909c8400941
  | 7, 25 => 0x9cd490f7709480945405126cc64404840937d494109401c0f7ec03959565937
  | 7, 26 => 0x9174946170f404e0d8209833c58403c400f0f408066543b83833942440f0f26
  | 7, 27 => 0x96cc04040090944261c482609458c440f41ce0f510f7bb14a5d44820f0f2648
  | 7, 28 => 0xd0404f594026490f6c0940830f51a24d2666cf8249aa3c40829c0d4c406546b9
  | 7, 29 => 0x7b4145705940770d4446d10f09747348334109454b0d44443b096a09b156404b
  | 7, 30 => 0x3b8c0f0f0f745d40d2825994560f980f4949492626794b19498b400f33403c17
  | 7, 31 => 0x667e40c14982
  | 8, 0 => 0xd47bd63c0f49497626d6d576490f413c0f400f590926d3d4d3c0400fc04a4009
  | 8, 1 => 0x49400fdd76da26c0dc493c49d749d5090fdb0fd3090fda4bd949d83cc04040d7
  | 8, 2 => 0xdf09834926de790f26d409da49d3da400f40d459407640593c8340d3d740da09
  | 8, 3 => 0x405940d67ee040d540494026e3dae2d726097ee126404a3c0f40e009d6595976
  | 8, 4 => 0x4944d60fe459407644da49498340db404976264026d309dae3d4405949d7d344
  | 8, 5 => 0xd7d526094040490fd7493c76e03c26d626dbd34a40492656abd40949d44949da
  | 8, 6 => 0x40407949dad3837e594440c059dae33c260f0f404940d62669e64079e540e309
  | 8, 7 => 0x2659db404040dbd6263b2676c0e326e4e10f69e3764009e00fe2db7640e74ad3
  | 8, 8 => 0xd8e026e4de49495940ea497e4940e9444926e3d7e35926492676e8d7d44979d6
  | 8, 9 => 0x40694045e040ebe00950df79490fdb403b40e349db662649da3c49da4926e449
  | 8, 10 => 0x4945e4e066d6094009496d40d44026d6da097e0f49690f2648e5e3264040e4d4
  | 8, 11 => 0xe0d43c4148094049e449da406940dd2626dae14926c03c59830fe3e0264559c0
  | 8, 12 => 0x49e049ddd3dbd3e059404076db404026e440c049d4c04bd3e926492649264b40
  | 8, 13 => 0x462640e54426e9c04040402659d34941404040090de3484945d4e8e8e6e3260f
  | 8, 14 => 0x490940dfd33ce0dbd7e5de76d340c0d45926660dda56d766d34940e4d8dc4949
  | 8, 15 => 0x495949d966da45eb26403c0f482609c046e140c0094940595956e3da48e059ea
  | 8, 16 => 0x49d6c04040e44041da4b490fe40fdcdd0f480fd6410de3d740e34026d70f0f3c
  | 8, 17 => 0x595026e0e6404959e9e0090de3493c40434949e849c00fe3da40e73b09562626
  | 8, 18 => 0x5a2659db4a43260d09d3d6dc46d94026094049490fdb260946d60f40e4d84941
  | 8, 19 => 0x49c05949e64640d50f7bead4493c4940594b5676d5590f490f494a0f2609df49
  | 8, 20 => 0xeb0f3bc0dd493cdb490f3cde400926db49454959e8400f5aeb595949c03c40db
  | 8, 21 => 0x79ec764a4340e676794026e73c2626e3e5434949c040d3c04949597b40590f49
  | 8, 22 => 0xe0d75ad93b43594b43497ee426e049dc0f7e26da502640497b493ce450e34049
  | 8, 23 => 0x9e4494040d45a26eb0f56da49e44940e3e05049ea0f26095a260de3d4d3493c
  | 8, 24 => 0xc0407b4b3c3ce0e2d340dec026d749263be026d7e4e2495a592649403c49490f
  | 8, 25 => 0xe70f7b3c404076e2d626e309
  | 9, 0 => 0x3c403c403c3c403c403c3c3c3c49493c493c493c3c263c263c26404949263c26
  | 9, 1 => 0x3c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 5 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 6 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 7 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 8 => checkCutEntry dom_63 roots_63 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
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
private theorem z7_432 : ∀ i, 432 ≤ i → i < 442 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 432 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 442 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)))))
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
private theorem z8_320 : ∀ i, 320 ≤ i → i < 322 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 320 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 322 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 32 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282362880302099696471042703669329920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113947__k11_aux

theorem PEqualNP.Outside.V_meta_113947__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880302099696471042703669329920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880302099696471042703669329920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113947__k11_aux.upper, PEqualNP.Outside.V_meta_113947__k11_aux.lower⟩
