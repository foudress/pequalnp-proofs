import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113697__k11_aux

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
def goal_121 : Nat := 0xffff0000aa000000aa00000000000000ffff0000aa000000aa00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffff0000cccc0000cc00000000000000ffff0000cccc0000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffff0000eecc0000ee00000000000000ffff0000eecc0000ee00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffff0f0aa000000aa00a00000000000fffff0f0aa000000aa00a00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffff0f0cccc0000cc00000000000000fffff0f0cccc0000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffff0f0eecc0000ee00a00000000000fffff0f0eecc0000ee00a00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_121
def pairsG : List (Nat × Nat) := [(25, 57), (25, 89), (41, 57), (48, 112), (49, 57), (49, 113), (56, 57), (56, 120), (73, 89), (80, 112), (81, 89), (81, 113), (88, 89), (88, 120), (96, 112), (97, 113), (104, 120), (105, 121)]
def r1sG : List Nat := [25, 25, 41, 48, 49, 49, 56, 56, 73, 80, 81, 81, 88, 88, 96, 97, 104, 105]
def r2sG : List Nat := [57, 89, 57, 112, 57, 113, 57, 120, 89, 112, 89, 113, 89, 120, 112, 113, 120, 121]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [89271320525168]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x49460cd3
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c000c000c000c000c02020202020202020202020202020202c0c0c0c000000000c0c0c0c000000030300000303000003030000030300008000800080008000800080008000803030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0xcc71e8d37f03f03efb8041fff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcd75e9d77fabf7ffff8555fffaa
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_122
def pairsG : List (Nat × Nat) := [(18, 82), (26, 58), (26, 90), (42, 58), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (66, 82), (74, 90), (80, 82), (80, 112), (88, 90), (88, 120), (96, 112), (98, 114), (104, 120), (106, 122)]
def r1sG : List Nat := [18, 26, 26, 42, 48, 50, 50, 56, 56, 66, 74, 80, 80, 88, 88, 96, 98, 104, 106]
def r2sG : List Nat := [82, 58, 90, 58, 112, 58, 114, 58, 120, 82, 90, 82, 112, 90, 120, 112, 114, 120, 122]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [96869635747922, 96972211638896]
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
  | 0, 0 => 0x781f80f3ef9963a8337ffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d1fafffff996ba9777fff55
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

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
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

namespace S_123
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (41, 57), (42, 58), (43, 59), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 57), (56, 58), (56, 120), (66, 82), (67, 83), (73, 89), (74, 90), (75, 91), (80, 82), (80, 112), (81, 83), (81, 89), (81, 113), (88, 89), (88, 90), (88, 120), (96, 112), (97, 113), (98, 114), (99, 115), (104, 120), (105, 121), (106, 122), (107, 123)]
def r1sG : List Nat := [18, 19, 25, 25, 26, 26, 27, 27, 41, 42, 43, 48, 49, 49, 50, 50, 51, 51, 56, 56, 56, 66, 67, 73, 74, 75, 80, 80, 81, 81, 81, 88, 88, 88, 96, 97, 98, 99, 104, 105, 106, 107]
def r2sG : List Nat := [82, 83, 57, 89, 58, 90, 59, 91, 57, 58, 59, 112, 57, 113, 58, 114, 59, 115, 57, 58, 120, 82, 83, 89, 90, 91, 82, 112, 83, 89, 113, 89, 90, 120, 112, 113, 114, 115, 120, 121, 122, 123]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [89279941923440, 61793059295802, 96869635747922, 89279944014192, 89177265361497]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 2
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x6e277c3221df8d6d
  | 6, 0 => 0xdcd7c142d717d1f4cd1a0691599af9dd569c0c2d41e4e9c00d530b18
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0000000000000000f0f0f0f000000000f0f0f0f00000000f0000000f0000000f0000000f000000f0f0000000000000f0f000000000000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f00000f0f00000000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0f00000000f0f0f0f000000000f0f0f0f00f000f000f000f000f000f000f000ff0f00000f0f00000f0f00000f0f0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x652105432105
  | 6, 0, 0 => 0x6832106c6832166321b7668521768321a7668219768432176
  | 7, 0, 0 => 0x6832176
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffff800003fc001fff0000e007003f000001ff800f0e0e701ff3300363c6f3aa1cb0cd73803fc000000
  | 0, 1 => 0x1fffffff00f801c0003ffe000ff0f1f18fe00c03fc1ff8ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffcaa2affe481fff54f0e8e755ff3fe481fff54f0e8e755ff331176bc6f3aa3cb1cd73bfffff2a8ab
  | 0, 1 => 0xd57540000000000001b7e000ab0f1718aa00fffffffffff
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
  | 6, 0 => 0xb25c8577a8c1c4c792263c097dacd9be60d528e8595bf14b20203355
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x31
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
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

namespace S_125
def pairsG : List (Nat × Nat) := [(13, 45), (25, 57), (25, 89), (29, 61), (29, 93), (36, 100), (37, 45), (37, 101), (41, 45), (41, 57), (44, 45), (44, 108), (48, 112), (49, 57), (49, 113), (52, 116), (53, 61), (53, 117), (56, 57), (56, 120), (60, 61), (60, 124), (68, 100), (69, 101), (73, 89), (76, 108), (77, 93), (77, 109), (80, 112), (81, 89), (81, 113), (84, 116), (85, 93), (85, 117), (88, 89), (88, 120), (92, 93), (92, 124), (96, 100), (96, 112), (97, 101), (97, 113), (104, 108), (104, 120), (105, 109), (105, 121)]
def r1sG : List Nat := [13, 25, 25, 29, 29, 36, 37, 37, 41, 41, 44, 44, 48, 49, 49, 52, 53, 53, 56, 56, 60, 60, 68, 69, 73, 76, 77, 77, 80, 81, 81, 84, 85, 85, 88, 88, 92, 92, 96, 96, 97, 97, 104, 104, 105, 105]
def r2sG : List Nat := [45, 57, 89, 61, 93, 100, 45, 101, 45, 57, 45, 108, 112, 57, 113, 116, 61, 117, 57, 120, 61, 124, 100, 101, 89, 108, 93, 109, 112, 89, 113, 116, 93, 117, 89, 120, 93, 124, 100, 112, 101, 113, 108, 120, 109, 121]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [93686614014320, 115815090840688, 58400102245421, 115574572657977, 84890521251172, 93583934579801]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4832db8
  | 5, 0 => 0xcfb3ffd483e6a0367bed1e395966fb2056aeaf3f07349f20
  | 6, 0 => 0xd61221bdce189fc0ab927ca771b4b8c9596020a74eda1aad328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00cc022222222222222222222222222222222cccccccc00000000cccccccc000000033333030333330303333303033333030ccccc0c000000000ccccc0c0000000033330000333300003333000033330000880088008800880088008800880088033333333333333330000000000000000
  | 0, 1 => 0x4444444444444444444444444444444513311331133113311331133113311330000cccc0000cccc0000cccc0000cccc00000003333333300000000333333330000000000000000cccccccccccccccf0303030303030303030303030303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x528c05581b05281a05952815327605542105
  | 6, 0, 0 => 0x5786b062786a0695278660528105542760652861065278d06
  | 7, 0, 0 => 0x5278606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0f03cf03c7f3036d8363dfff0000ffff8003ffefffcff000000fff38003ff03ff01ec00034000c7ffffffc00000
  | 0, 1 => 0x33f249f27080ffff2fffce0ff003f003f8403fffc0001f000000fffffc0338ef38cf9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0f4bcf4bd7f3176d9767dfffab6bffffaffffffffffffffab6bffffaeabff53ff21ec054b4549d7ffffffead8b4
  | 0, 1 => 0x33a249a26080fead2ead8a055002b00378401525000014000000549d2d5738ef38df9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc12affff2193d6c7
  | 6, 0 => 0xc3e03a5073bf584e13568186
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(18, 82), (22, 86), (26, 58), (26, 90), (30, 62), (30, 94), (36, 100), (38, 102), (42, 58), (44, 108), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (66, 82), (68, 100), (70, 86), (70, 102), (74, 90), (76, 108), (78, 94), (78, 110), (80, 82), (80, 112), (84, 86), (84, 116), (88, 90), (88, 120), (92, 94), (92, 124), (96, 100), (96, 112), (98, 102), (98, 114), (104, 108), (104, 120), (106, 110), (106, 122)]
def r1sG : List Nat := [18, 22, 26, 26, 30, 30, 36, 38, 42, 44, 46, 46, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60, 66, 68, 70, 70, 74, 76, 78, 78, 80, 80, 84, 84, 88, 88, 92, 92, 96, 96, 98, 98, 104, 104, 106, 106]
def r2sG : List Nat := [82, 86, 58, 90, 62, 94, 100, 102, 58, 108, 62, 110, 112, 58, 114, 116, 62, 118, 58, 120, 62, 124, 82, 100, 86, 102, 90, 108, 94, 110, 82, 112, 86, 116, 90, 120, 94, 124, 100, 112, 102, 114, 108, 120, 110, 122]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [101284929237074, 85959982600804, 116944684733040, 66101096763962, 29043344696402, 77198521023058]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 2
  | 5 => 6
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xae7b64b13245f94e
  | 5, 0 => 0xe387da30dafb54eea11528538f080e2567526ecd5cceb115
  | 6, 0 => 0xfb022fceef1d8f74df4eefe4d37497c9afb03a3877c76deb777b356674fd95826d2b30af4900c2cb313480691007ca6d
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a111111111111111111001100110011002aaaa828000000002aaaa8280000000055555555555555550000000000000000aaaaaaaa00000000aaaaaaaa0000000154015401540154015401540154015402222000022220000222200002222000055555050555550500000000000000000
  | 0, 1 => 0xaa000000aa000000aa000000aa000001555555555555555554015401540154000000000000000002aaaaaaaaaaaaaaad5555050555550505555505055555050aaaa0000aaaa0000aa000000aa00000155555554000000015401540000000002222222222222222222222222222222255550000555500005555000055550000
  | 0, 2 => 0x15401540154015401540154015401540002aaa80002aaa80002aaa80002aaac4004400440044004400440044004400222222222222222222222222222222235555555400000000000000000000000000000002aaaaaaa800000002aaaaaaad5005500000000005500550000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x288244188204
  | 5, 0, 0 => 0xa81248a36082451ace922a1474914681240a341cc45
  | 6, 0, 0 => 0xd074d88c0188e9a9180341d3423006811e6461a0474924e0408e9891803440e923006879d24600d0e3a48c068d023a5803408e123006c409246
  | 7, 0, 0 => 0x6811d246
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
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
  | 0, 0 => 0xcceece3bcb30037400d3c000000fffb03fffffc00000ff0000ffff03c3c3c3c0f3c0000000d80fc03ffb800000
  | 0, 1 => 0xf000f000f3ffffffc0f3c000000fffffc03ffbbffeff00ff00f000f3fc0003c0f00cc00dd0db6fc03fc03ff03f
  | 0, 2 => 0x3c3c3c3f0c3ff00ff003f0300034000d3c33ff22f24903fc00000000000ffff0000ffc00003c0f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55cceece3bcb31577576dbfffaaaaffff53fffffeadaebffaaaaffff53c3c3c3d2f3c8855555d94fffffffeadaeb
  | 0, 1 => 0xa0f050f494f3fffffffffff000000549453fffffffffffaaff55ffd4fffeaaabfffd4cc55dd5db6feabfd57ff53f
  | 0, 2 => 0x3c3c3c2d0c35500aa002b0301434152d3c33aa22a24903feaaaaadac00055550000afc28283d2f14
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc9dcc0d154c670e047cb630814e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
def pairsG : List (Nat × Nat) := [(13, 45), (15, 47), (18, 82), (19, 83), (22, 86), (23, 87), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 45), (37, 101), (38, 102), (39, 47), (39, 103), (41, 45), (41, 57), (42, 58), (43, 47), (43, 59), (44, 45), (44, 108), (46, 47), (46, 62), (46, 110), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 57), (56, 58), (56, 120), (60, 61), (60, 62), (60, 124), (66, 82), (67, 83), (68, 100), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (73, 89), (74, 90), (75, 91), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (80, 112), (81, 83), (81, 89), (81, 113), (84, 86), (84, 116), (85, 87), (85, 93), (85, 117), (88, 89), (88, 90), (88, 120), (92, 93), (92, 94), (92, 124), (96, 100), (96, 112), (97, 101), (97, 113), (98, 102), (98, 114), (99, 103), (99, 115), (104, 108), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123)]
def r1sG : List Nat := [13, 15, 18, 19, 22, 23, 25, 25, 26, 26, 27, 27, 29, 29, 30, 30, 31, 31, 36, 37, 37, 38, 39, 39, 41, 41, 42, 43, 43, 44, 44, 46, 46, 46, 48, 49, 49, 50, 50, 51, 51, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 60, 60, 60, 66, 67, 68, 69, 70, 70, 71, 71, 73, 74, 75, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 81, 84, 84, 85, 85, 85, 88, 88, 88, 92, 92, 92, 96, 96, 97, 97, 98, 98, 99, 99, 104, 104, 105, 105, 106, 106, 107, 107]
def r2sG : List Nat := [45, 47, 82, 83, 86, 87, 57, 89, 58, 90, 59, 91, 61, 93, 62, 94, 63, 95, 100, 45, 101, 102, 47, 103, 45, 57, 58, 47, 59, 45, 108, 47, 62, 110, 112, 57, 113, 58, 114, 59, 115, 116, 61, 117, 62, 118, 63, 119, 57, 58, 120, 61, 62, 124, 82, 83, 100, 101, 86, 102, 87, 103, 89, 90, 91, 108, 93, 109, 94, 110, 95, 111, 82, 112, 83, 89, 113, 86, 116, 87, 93, 117, 89, 90, 120, 93, 94, 124, 100, 112, 101, 113, 102, 114, 103, 115, 108, 120, 109, 121, 110, 122, 111, 123]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [101284929234002, 93592558064217, 66431034731833, 50918386656301, 93695237503344, 66208352784954, 30147706498361, 93919381120112, 89177416688722, 50712007234106, 117782219402553, 66105392517690, 58400102245421, 43220779749988, 101289139458649, 60607715697709, 93919381836400, 77198521023058, 101289223349337, 86995341032018, 56535430358098]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 22
  | 6 => 312
  | 7 => 1241
  | 8 => 718
  | 9 => 43
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x13d03069
  | 5, 0 => 0xf985045cdc9d29a4d325342ecdd2f49abfd446319f5321e89be3c22294a23b4893704e8b92970fb48a08fd3581497ac27386f1e0708fc2f3672c1b7064abaf5c5fd9cca348bc4ce22a7f93271742cc9a0a7b0d220567d7b9
  | 6, 0 => 0x2ece755e2d80f1d32811f439277a4f4726fcaf9e25538b82253990d72425a8f8232f8d6f231d803d23013fdf22c79ef821b7d72220e8696d20cae53f203a666320083ef41fd326a81fd2feec1fd0238b1f6c1bee1e7b082f1deae88d1dc834b31dc7fb141d4275801cf88f811cb5cd011c3ef1e41bde8e411bbe55851ba9ea411aaaa16d185fc28317f6bf5a16c7a9e71687fd0d16435856161e79d515f026b31540e34011fb253c11ec0a6410967cc3106102e70f7935cb0f4445360b751bc608cfdc8008852ff6066374790518e21504e3725f041e476f04164b0103c0273a02bd05ea029db88301c6b55201b1e6520058debb002c9a6b0018019b00105a0d
  | 6, 1 => 0x67e98423663dc9a5659c8adf6515ab0864d7ee49626a482861cd589760a975a8601128925f1ccff45c7976f65aee292a59a66a3f594311d4590573e558daa192577445cb55e6865355697bf854a06e1252385a48520065d05159d72c5083ac3750306b704fb8b65f4faa65fe4f69e5e74ce779a24c99d3e54ba564044b6725bc4a722e7149cb5e6f4986a89b48ad69c44870bf3a450eb158446c0596444a9274442f1a904320af3f42c1095d416a98c9415a1a323f72f8053d8eb2593d3e488a3cc24ab83ca60a5a3c6509683b6ab4bf39ae47dc390a9d5b3731181a3701c3713554a93e33e5e0d13387d0943351e8b93283862f32048cfe31e8bde7303a05e3
  | 6, 2 => 0x9f72e3299f565e539f2ba79f9ecd52ff9e2c85cb9dab71699cee28309c4817d69b359ee399288e5f98983c00987d05259677c573963fd0fb95f7b64692b383b491e6f97991c6628990d93f108f311d218e96161d8e7ad0c08e4ec82d8dbdfaed8dbb10a98cdb9e198cd8f7328cb02a65892f843287d7df64872972628708a4cf85066f878274c98080ef268f7f956fc57bba9b5a7bb061487a91b24a796dd0a4795e59a579086f7b78e716cb78d07b037868bec07792f3b1777ae63676d43c5375d6c3ac756cf2637529401a74f14ba273f7c7ba7369e9187103981a7009635a6fcd8deb6f9b87ce6f8ab9b76f40d46d6ce5f0106b61a50c6b2291a669843af2
  | 6, 3 => 0xd42fe973d39db9ead370884cd365c572d3498514d0cfde9bceb04e93cdff3387ccf543d1ccda7b84cbc6cd6ecb9faf04cb84419dc9d61edcc9439cb4c9161470c88835cec85caa03c82c6cddc702fd6ac69841e4c306a5f4c2c8d4d1c1d196f3c18e893ebfe6d724bfdddb97bf96df17bf469bacbf186122bd37c809bb7e31c9bb5ceb16bb2a0e00baa67301ba680d87b96108cfb8ca9218b6b9c3abb6abb9aeb68f10f6b6013254b5b07e87b4eb54acb22202f3b1454f7fb0953bfaafafe856af9b5e6cacf9e907acb41e7baaf44816aa2b05b2a75b62a4a6252e9ea59b96bca5974ffca49eefb4a3324df9a273b7faa135832da0d70069a0270da69fbc1601
  | 6, 4 => 0xffccbe32ff9c5641fed2a6f2feb7dd40fe5b2cacfe048261fd58ce12fd35f6dafb0e3eb7f9ea31a7f9d1989ff8426b12f81c5b40f5d78a13f56edcb1f490ecd5f309cd55f3094e92f24f0de1f24e4e9af16f24baf1518bbcef3fad29eda2bca7eb7cab14eafacdc8ea0c02dae9f2abe0e8f7af39e7ed5e5ce7ac0757e74f12ace704dad0e6d84c82e5f78bc6e52f2235e39a2deee3728ea7e34217c4e2badeebe22d0049df9b8bd1df4548b4ded8adcede4dd0e8de339c03dd43c0cfdc411fc4dbe3ace8db13f6fdda0a8758d957c6f8d94c1f49d705d8edd5b09462d509609d
  | 7, 0 => 0xf3d041b0f1c36880ee442100e366e6b0e18e35e0e150fb00c7a3e660c451f2e0c3a54940bda75390bb16cc90b4e86960b37ca880b2a34c60b1545f70ae101ee0a91bd830a885b390a5779500a35e04f0a15f3e7098f4acd097db02508b20ca80891d3ec0863a52907dca6b807b3f6a50706b2c40703f3cf06eb86ba06cb4f900693111505f64e7405c4722905566afd05549b7a0481a135045ad59203d63cb303652a72031333420313303702d6b59702c3a51a02a8b17402608f560230888001e7b0e201d9bbc601c8edaf01c0a2e701b30eda01adefc001a020d9019d61e4017d7fcc01701e9d00faa88400e40cbc00bd337000b9ea4b007c5079007add30
  | 7, 1 => 0x1cdae5cf1caf01861cadccc41c71e4881c1b4f211c0a2a701c035abf1baa94c31ba9ea411b6db82a1ae869901a8af6b41a82b8fc1a62c6ea19f6988819d9f442198ad6421928fa8f190ee44f19011df918ecd0c91815c0da17f3691517e3b2a7179f56e0178e88c9175808f01744aeda16f9ee2416f60d7916f4d72516a9a7d6168e6279168e1dda166a9abb166259e6166030cc15e1007b15d18ca615c9631715b587c9152fb4ee14ec88eb14e9bf2214a271321455064214415da41404834613b0aa69137d159a12dfbd1b12a578e81217d218120d0f3e11a581a2114315eb112d69cb1129b4bb1116dee610c2f505101631ce0fc21ad20f4c529b0f3ec5f5
  | 7, 2 => 0x28ea922228e7344628c747de28a5e6ce2899f5ac2856dfbd284b8a6b283e33262829122c28182ffd27cfa7ba278674e2277d11c12763609f274327e3273ffb7f26e0e4b8267858ab26668a43264017842604191425e3e7fb2571854f2557a55d253990d7252c57612501b9e9249ed5922498a11523daaaca23b3352e233bb58922bcc22e228314d122290fc921af3d4421a1d7c621939c922174f911216f51192158a4ee20d44a1520b904b820ae5540209096de208cfc25207ba2a320784d89205b4efb20525893200418631fd2feec1fb8a6361f60509a1ee5c8bd1ed3e9f51e6fda161e5362b41e4bb9171e483a121e42d59d1df8bd821da803421d992203
  | 7, 3 => 0x364a855436269e4a3582d5673580e82b34cbfdb334c7b03434c2984734b1ebf2347ab70e3416267d3407c4b833cd87bd33b233f733a2557d3352c396331534613312508032bdc416328181fc327afdbf31fa49f931c6bb5831b1172130f8a76830c1874830be633530bb44653056d5992fc5c9d62f6ef45d2f3605002ed47f692ea2529b2e3eee8a2e36f3962e30869a2e2d98992e1b1a982dd1e7c02daae1b52da94dc12d993d4d2d0bae422ce16d0d2cd3970b2cc663a72c5edd722c46766c2c05d0e92bfecb952b92157d2b57f9062ae907422abb391d2a8749b32a6230c02a5c92ff2a23f4e029ffda8d29e348752992dce729118cb729018c1128fb3b44
  | 7, 4 => 0x4365acc64357b9f7434e2aa4431c0f57428bfec1427afdc541fd432741eaaf0b41dca50e40de23d14086ee644080d43740777f6240615e6b3ff90fc23f66c3a93f61959f3f1d89ce3f0ca2f23f0028873ef440913ea0d5ee3e64f3fa3e43a00d3e14c40d3e02b9c43dbcd7213dab0aa53d6d90453d42acdb3d3fcc723ccd8c9c3cabcc2d3c7756cb3c763adf3c7613233c19e0613bf15eaf3bdd40a63bab17093af7f12a3acbdbe63a3594ac3a292a3239a780e4399419c3396d524c395d73d2390150a338a8cdb3388b48393887afd23878e26b386169bc37ffac0337e6f41937c37a0f3734ec3336c2c61036ae2358367e9fd2367e3a47365c1b033652973f
  | 7, 5 => 0x519d37f15127d968510e3f3a509bc78750703bbc503ffe964fe4f54c4f30de944f084cb34eae96104e04f6154deb8f024dd8b96b4dce60824dac8f334d9b1f0e4d974eeb4d005ddb4cdeec904ca055284c83a5fa4c37c6724c30b8a94c14f9614bbd02394b96cca04b6ff3774b4d97c54b1a37ad4af7ca634adc668a4a77870c4a7641a74a6df7934a426bc84a1e2fb049dd75b749516270494dc8ea491384b7485aadf048471d1647c2e0ae47bfe51347aa70d04776b23b4763d512474270e2472c79c246ef871d45c7f0564598f8e7458999a045553f88454b59c244f1f74244b5fb6344ae969644699e80446036eb44376a154434ab2043d7981443707ccf
  | 7, 6 => 0x5dfd2e695dbf7c615d71d1135d6865ba5d303a415d1cf2565ca815a85c6f7e7f5c6f06355c5e381e5c3b88ae5be9bf4c5b841a055b79572b5b2f385c5ae63bb05a9eb6445a9d9cf05a9addfb5a82492a5a68e39e5a659f515a25d20559b96e7759b0721d5913de8958990b0c581ea643580b66e457bbc010572a366257070c4f56ef226256be6d8f56b52cfd56b5173b56a319c956832d615612c54055eca32755ea166655cf124055beaadc55be021c5596417f556ef3b3554d3e5654ff352254ff0d6654c5c3a15497707f5476faa35462dc1654323c22541c01f053fe502253da5f2752e892b352bede4352b978cc52ab4345520065d051c92d4451c3b814
  | 7, 7 => 0x6dff6f096dd475796d42b3ee6cf2dada6cf2899a6cec92016bdc6e2e6bd4e7c86badbfa76b7f01cc6b47c2456b34f9f16b2975c86b12ba756acca3e36ab70fe66a5d6d8d6a40c5b76a4092026a09992e69d17f0b69944ca76937a9b768e6710468e44eaa68e1c6ae68c8a28a6884795d6810395f67af1d8a67938b906789532e6747949566efff2b667c5d7c666162a166472dbc65a3f96a653b971b6454b17d643aed9764350d726412c20e63f73ea163d7187c63686534627b2c3c626a48286236c44d622700646200f118615fb102610723526105ed17603d677f603392ad601628c45feaad155f722f0b5e9bfcdb5e7a70745e77ec1a5e21f32a5e050166
  | 7, 8 => 0x795538f8794c1cae79368b1578d3a80778d07b0378a679a9786f60a9786ac26e785591a87840c756776d562d775bb9297759e183770022c676f2570576e33a8b76cf6a3a768628ac76497d33763e86c57603029975d861e675b65fd375a999bc758df98c74ffc07c74f14ba274ef8f1a74c41937746f70fc743ee0ce74371f61742aaa0b73ea894e73dba24373a42ebe73a42e1673903ccd73803e2a72cd55e7728ec54f7278fd16721f949372063d9971f932857199e6aa718fe5f4713c407e710b40f270abd6ca709007b3708c04e07063380a706079157047e444703d20ac6fe36aab6fc74e8e6f0d31046ea37a076e9649436e6c0d696e295eb96e0b1d7f
  | 7, 9 => 0x85ad787d8550838c85498893851b1d078505c93884e61be584948c63848f9194847892e484554d618450e5c984219e828406884283d8973a8321d07083134f6282f8a7a782649a2082125c3081e52a588168d1ec816145a2815e45788142ead880b0623380a422e6809a22398055fccb7fea82347f9565377f6c32657f570ff07f0d5c5f7efe8b0a7eeebb767ebd748f7e0543c57dd44e6d7dd0fff87d826e6a7d7f39fa7d0d2faf7c3eca207c2253c97c049b887bb75a647b92d5907b6994847b4e4f277b2246947b205a2c7b1d5f0e7b0f8c157aa904247a9af9cf7a64ef557a2aab2279f31e18799459167982b6737978e7bc79725be4796f7775795e59a5
  | 7, 10 => 0x8fd09c778f4736618ef38f198ed7b53c8ec5cd9a8e96161d8e51afca8e112fb38dc0145e8d5add8b8d4c72af8d44168d8d32f1478d31ab898d2c73ce8d1b59d58d1a424e8cafb00e8c8f94688c4661908c1c911a8c1bf0918c0fcc978ba7fbe18b48ecfb8b41456d8b313f378ac96ee18aa6c8a88a4cadd089fc154189f3052f89e0e4fd89d827e989c1a697896d434e89260e2888eb7e1588eb1ddf88dc4f8288db1f0e88b09445886c7074884a06e788402c24880cee8688088dce87ef607b87afe7fa876f01b1875bae16872c744a8717529286e9adc286e638ab86d4761386c73be68698f625868b433b8687d54986815118861c2e0f8618141a85caad4c
  | 7, 11 => 0x9d1992669cbc98229ca0039b9c8253ef9c44ea4b9bab27c59b7673659b5a5bf79b0d9c679afabf3e9ab5ef7f9a8e5a319a5d01ff9a552cae9a53094c9a1ae87b99ffa31e99d4205d99d39a8b999572f6995eda82993a6305991a769d98aa0e7c98980c91987494a097d5e87897ad9c0c979656a2975d65059757d6ef97258909971b8fdd96a60726966ca5c8963fd0fb959d0096957fab21957ed42b95738f3a94b4569094b35c5a93f2527193ebb0c29388ad7f937bc7e49347b7de9334d6a192ec477e92a4fcfb928371ed927c3e88926ace639248a43491f6d31a91d10b0191c827d091a80fb191945fd9912a510d9110daea9098c1af9077995490145dbf
  | 7, 12 => 0xa872fa8ea86a9815a84df81ca830697da82e5aaba7e6b861a767e5cca75f0fd6a6f4aca9a6f27098a6f1801ba6d8d384a6d67604a6a2b598a6a14fc2a6935b48a68e99e8a638dc61a626a7f1a616e4bfa5efcd55a5dbc66ca5db8ccda586cc79a5560739a5034202a4d55030a49337c9a458f83ba452839da450281ba44f2b4aa401d783a3f21ffaa3d1e73ea385af78a3120dc9a2d4b0bba2754b28a1d567b1a1c4a359a1bba7cca1b8e86da16d9a7da0c3b027a0893b6aa073543ca0225cea9fb7ebb69f73db939f2837459f262db89ef5ef599ef5815a9edb3ba09eb668fa9e6d2d9b9e320b8e9e0b91d79e03b86c9dbfc3e49da4174a9d68ba619d56dcac
  | 7, 13 => 0xb6107066b5a4d64fb57b861fb55bb435b532e75fb530286ab5179399b430c5d5b41b8889b3ce7facb378ead8b30c7f63b2df2d80b29efa65b2754e97b252b8f1b2115aa0b13fee63b12d927fb11c225ab0f7444bb0c05a58b0b93c27b05ddf64afdf39f1afa095e0af9c5338af8841d1af750a15af5c0aa0af24759caf104157ae322b3fae1cc239adf88a58adc0bf04ad5428b2acc838f7acc1f48fac9d4b7eac65e7a8ac5bd2c7ac393ab1ac262f19aba64ea0aba17a17ab8d39dcab40e85fab392a54ab3111f6ab2b35feaaf7b587aae116caaac2c2adaa1d5a1caa0b4670a9e134e3a9c9db72a92d2baba8fbfb26a8e27163a8de76f8a8dc3fafa8dbced6
  | 7, 14 => 0xc5c6048cc5afee9bc5a24412c56630fac55a2346c5464492c537b917c53154c8c4d5dc71c42439fec3e25d53c3b495f9c37e4678c30144a4c24e5a2fc2346079c1e6d52bc1dcdf04c1c1d995c18604b2c1122da3c0c99b53c05b6139c047c27ec0116838bf96f89dbf44a9d3bf3f0888bf16cc31bee63690bea80c7dbda6d551bd507684bd1076abbc8c5f21bc21c0afbc1a0e58bc1030f8bbe8538dbb9b624dbb657a72bb3418a8bb1884c3bace1b3bba181eb7b9fc4fa0b966b376b93fae28b8c43766b89a4bd5b84bc6d0b846c6edb7f81430b78e6097b777c4cfb75cc096b75b6273b72dd4fdb7103733b710088cb6d3c395b6abb9aeb642f47bb626b41d
  | 7, 15 => 0xd1b12bfdd19027c3d0f9b3c2d0e5cc5ed0d19668d0c0fb7dd06dac55d0563805d017ef76cfcce651cfb91ec9cf8088dccf007eb0ce973472ce860bb7ce7f95aace7c4248ce6fb730ce4da72fcdd53e1bcdd1fc9ccdc1954ecd8b25c9cd886acdcd44df27cd3d5fe9cd2dcdf1cd224311ccfe52ceccd5d24dcc88d239cc7f974fcc6544b9cc057ca9cbd28533cbc5cfb6cb82671bcb8040fecb214f4fcb0a567aca932b89ca272c69c9e265edc9c9b956c96dabebc963a642c945605bc8c84686c8bc9a67c8a807b8c86f33eac861f688c813aa97c7d6f5bac7adb006c793c55ac78689bec77d6521c7568cb5c715877cc6e1bd74c69ba01fc685a84bc67ed741
  | 7, 16 => 0xdd191330dcd3cf97dcb3ffcbdc198727dbb49797dbb46fdbdba99926db8b9fa6db57c61adb31edb9dae8fa02daa84752da78f9f4da222d67da17b84ad9ec8cf9d98405e5d969bdaed91fd77cd8c49050d8b3a6c1d8a943e7d8540ed5d843fd29d7bdf7b7d7b888aed79fc674d77d77a0d776dbbbd74b9fccd719afd9d70c6e5bd6cee20ad682427ad64c5e49d6159a45d5fe0f03d5e7c505d4c61c2dd4ad659ed49d8724d48e1c56d43ee6d4d42cda16d40d082cd3ff9880d3e17c61d3de5524d3c8e790d3b8f5bdd3a72901d39c51fed3984e2ad365c572d34bb2d8d3498514d2c4d5b0d2b6a24ed28a48fcd27663d3d240b5b8d202a09cd1d9204fd1bdbd06
  | 7, 17 => 0xeb477ce2eb30eb46eb27efb9eaf44f31eab89a10ea4dbb54e9d2a346e989b9d4e95de944e8eb90d0e8bdf12de8b9d05fe899e03fe888135ce878a723e8555ecde83bfeede81b4a50e7e1bd1ee7d97a98e776c717e744fa7de7151fd0e6fb93abe69c1567e668c321e603d098e602ac70e5d3c32de592816be51bd518e485ba91e441dd62e3b08f7ce39a2deee3873068e36e83d1e36d6b55e32084a6e301bae3e2f8324ee2d27f00e2bad37ce2a5312be1e899f6e14ed034e119059ee0e9f8b1e08e32fbe0277a65dfdd4bbcdf7e4a35df6be908df358e02deea97d0ded807ddde50faa1de1a2cf5de096a95dde397fcdd99ddf7dd8dea65dd749ccbdd596074
  | 7, 18 => 0xf9bce6f2f9b12052f986b781f9573119f8f48485f8633169f85763bff8534844f84907b6f8489a2df81ad457f7af1987f7aedcd5f7ae3510f79e4b70f78595cbf771dbe4f766e720f5ef30d3f5a78820f59009adf54faaddf4f981c9f4b52652f49da2f7f48dc47df47e2e88f41d8411f3f424f1f3a93316f3667e36f336235ff3235a7ff3094e92f28d7bd8f2840f3ff2536c16f25253aef23ecf1cf2366f09f1ee5b8bf1707b7cf1139d74f10f8f43f0b3f493f0b138d6f0980234f052f85bf040f900f008d9a9ef1f004ceed4f82aeecbb1d5ee9f484bee587d50edb1d2a7ed4a3ecaed3a476aed0991efecb0f16cec622596ebeb8218eba62559eb7388eb
  | 7, 19 => 0xffefecafffe1cf1bff3a73d5ff3887e2ff2e87f5fee7ce0cfedb5971fe9ad478fe8e9fb3fe3e28e3fd9c6aa0fd4ed7b7fd3b8b21fd0886c5fc792c06fc72c2dbfc5978d2fc10bd4efc098cb2fb7d7ad1fb44f4a7fb0291e7fafd0f78fa6b5027fa009b7e
  | 8, 0 => 0x13d5d67113b9b29913b0aa691398ef50136e7e0313172ba712afea6012859ef0127e0843120d0f3e12034bf411aa665d1134d98b10fb98ac10cf47f7107bd7e2100673930fd78a7a0f011b9a0ee442100edacd9f0d1f0d050ca67d530c96cc030c8c6ab90c6477820c5d09e50bec28f30b907baf0b0609310ab35a530a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d609b19a350958a75709362f25090539cd08acfdab077fc41e072f7f9a0706b2c40703f3cf06eb5efe0636a78e06313f630542e9eb05133d14039fa6b50335e21d030b9f2e02c61e3b029f3d03021425eb0207384501dbcf0801701e9d015fae670151f42a01203cb500e40cbc0028e6e6
  | 8, 1 => 0x2a23fcd82a134ad929cf964b299e18fb2993b03c292cd5a028e43b1e28d33cda2835eea3277001772739bf712629e4ba2603f20d253990d7252c39f925050bbd24adcced24582c8423d4433c23c8f7f122643afd224ab559224177ba22081eaf21b11340211ed878210bef7d20d53b2f20d44a152073dbac20413c611f6c42e51f598dcd1f233dd11eb998df1e7a9e281e5362b41d6cc1251d29cf891cf51ab41bff427b1bfa5e071b7a5e6c1b5611741afe2ed51a8a871e1a69146e19d9378519cec22119adf713194af0fa191da05119056fde18d249fc188bc8eb179e925316a9a7d6168f19c115d1728715c9f8f4152eeb8e14e4c6381472a59a13e03d40
  | 8, 2 => 0x3e8e344a3e70b6583e5686343dc259163d6e44253d421e443c44578e3bef7fd43b860e3b3b6409d33b256fed3b20111c3ac240543ab903833a292a323958a0f3394fb8b4392c4c5d3918c5e238b598033878e26b3828b64037db8c59379bce5137839df33758d8c13740a3f836c21e2335c8138a351f28e73517af4534d586483415ef49340a2dc33380ffa7326090e2321af5983209bee431e4c1ee31caa44b31b11721316461b0315b8c383157935130f8a76830be63352ee480802ecb0af82ecb07db2eb4e17b2e8161812e1d54c32de250752c6412602c54b4db2c07c3d52b7606152b6edaf12b61d0852b57d14a2b1fd4852adb030f2a92cbe42a4383fa
  | 8, 3 => 0x5497707f549491a253e616ec53af9a6d536d36bc52f4ce4052d9dbb352c74340528778155259d3f651e8ca4851b693ab50bb99714fd860234fb656414f3dc68f4f23b3f54ef8d9b44eaf31d84db846f84d654bd94d625a1e4c197ce34beff0934b7de2204a1c65924982a83a48c49ed0488161e448812873485d335648262bfc4824f9f147aa8650479eb2bf4763d5124747e7a84729fcca46a00c7e462e36a1460f732745c7f056454ab35b451c491b44cc331244a1f9124464ac9d431145a44273a13c426ce2424210a9cf41dca50e41bedf38416b83fa41579f7d41533fe14129e34b40bb73743f4c73e93f3c68383f0e12cf3ed3e4373eb9d19d3ea9d638
  | 8, 4 => 0x69a020e96990f2506905f1de68cac95767c3833566a00faf668492776633c4bb661c891c65a9e55465a3f96a6589e6d0657e3cb163c0dad36388f31c63457f726256236e623d59bb61c4ca0961aab76f619d587e615fcb7161437d3a60de9ed75ffebdc45fe8db155ed814615ec4e5225ec0a0d45e9179445e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5d85382e5d220a4f5d17af7e5cf92bd15cd9d4965ccd19515c99a7b05c09abb45bf1e6dd5be9bf4c5b79572b5b5f44915b104e755b03cc9f5ab1743c5a659f515a3189ca58d9d41758afec95582b812f5759a0dd5709eed656cab36256bc14ea55c416e955802c59555817c9554b873754faa4b6
  | 8, 5 => 0x7be06ce07b71e4607b6994847b4f81ea7b36ec387b0410d47a915ed17a72d5957a5260d57a4a86af7a2aab227a11fe8b7a00961c79eed83c79eac4a478bbf1df78684b4e78668a14781bbe887761408c775fe21d7718055977039448768084537656ba3b75ae762f75a33844756a51b375091c447506df3b7433b9e773ff13d173fcdb2e73f2d57473effae773d65445739aba4d7238ba20712eded371246430709007b36ffb47d66efb5b9c6e9f6f316e99fac66def1a866ddf9bf86ddf391b6dd143dd6db13d6a6d7021b16ce1db266ccba2d86c9dac1a6c7230226c3fb0cc6c2af9786c21c35c6badbfa76ba28d866b6945db6aad1ab56a9ca6ba6a08f33d
  | 8, 6 => 0x924c0e4492251e76916cbbed913ca0a8904481bd9016997d8fd5b8278f7e85b78f36318c8e51afca8d8d8c8c8cf9d90f8cf5db518ca08ee28c9532ee8bfe1f158bf9ac1f8b411db18b313f378af104c38addefd28abc432d8a80765f8a59084f8a4cadd08a31c075891d8b7389162207887fc317878f7c008754b390874219ae873abcfc873a781286ae6631869920c38679d8ee866762fa863e8dca85618e7784554d6183eba4b28379858d8335bccb82912c5381a96b4a81825f16811449ba8108163e80bf2f29808328c38080963d80761e00805cdfa18059a252802e66107f4e6f717edf79a77e439ce07e29b6107dbe67387bf5a68f7be7163e7be22436
  | 8, 7 => 0xafb0ccd5af22ab5cae320383adeac070ade48d5aadb40031ad4d2290ac857047ac6a2aeaac590283ac0707d9aba938e9aba72f48ab8d39dcab8343f3aaab0016aa913bfaaa8f5ebaaa83b7faa9167427a8adeb37a7e690a5a7451c10a7325707a69ea38aa6132c8fa5efcd55a5bb94fba51d260fa4df4548a41dbc29a3bc95ada2dc573ea2856c09a22ad984a1b8c0b1a1227608a0580e3aa01ea3699fdffdca9f7083209e7fde839d74f3089d5b548d9d4346a79c702a6a9b2729919a6fb1559a1ae87b99f3538199563c299953801d98a02c339856c76d976cea5a975d6505973ed5bb971b78fa96bfd52d95f617029575775e943c37c093ef512a936e5d7d
  | 8, 8 => 0xc9a9074bc93813c2c9317ce4c87dfbd2c8056c20c7d6cdfec74fc98cc749d4ecc5abd254c577fa23c5535e2bc4c3a943c44cc87bc397ce49c35c2706c31a71ffc2f82f95c267a10bc25b793ec24ca125c24a4dcbc2054b3fc1c7c6d9c0b1d38bc01f313fc007f3c7bf258e37be91cc00be9151c1be3cff8dbd919daabd0b56b6bcfc50b1bceb6dddbca76cc7bc61b383bbec2fc5bb73ec4ebaf6b536bac7e909ba7e2584ba5dd02cb917cd8fb91526ddb8a6039ab7f3667ab77b7096b777c4cfb7687b7fb6e81122b54ee1f2b41962a2b4125d4eb3a73663b36f1e86b359fd8cb3491b5db3294770b2eae545b270e6dfb21132e4b1b9b89cb1835a13afe6373a
  | 8, 9 => 0xdf7e4a35df632782df333469df3041e7deea97d0ded08536dec9a6b6de635fcdde2301cdde1a2cf5dd2676c2dc73032bdb9cc1d4db9571fcda67937eda3bba91da13f789d9b0c9aad980a4dad96314cbd92f797bd909a4cbd8bf007fd866e599d76b586dd7575791d74a8cf3d744e4e4d7244ef1d64c5e49d60cd6cfd54d50f2d513ef94d4f48d21d4e71ac7d4029aa7d3e62795d382f9b6d3261dd9d303e22ad2e7ae7fd289d360d220727dd2093797d1bae1c4d170931fd134612bcfe6e6c3cfe6bf07cf7e006acf56029bcee4c0d7ce88a557ce2f4783cdfdc547cdd866edcd75390ecd3d5fe9cb9ed109cb0bf4d2caada87dcaa8a944ca6f605dca247a61
  | 8, 10 => 0xfa3b72c5fa0434e2f9305a69f889789af8213c27f7e6f7f4f7705476f6d70d67f6ba45b7f65a6128f5d284e5f52ca743f4ea3e47f4e5aef1f4a87c20f412b20ef3efffe7f2d80fa1f2806609f2301733f16dda4df1585dc2f1551f9cf0fa02bdf0c94cbfefbf048eef83ac5cef463ff4ef3c85c6ee43f5cfedc22ff3ec622596ec4d3744ec49cb77ec489f2bec02065ceb9a0147eb6e52dfea7dd9e1e9b0e5b2e98d012ee955a311e90c618ae7b46f4be7ab06f8e7a23e5ee6c9add1e6b6c017e646e807e60659a2e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee45009ede43e99c8e3e7eb29e3db6be9e1b418c1e02ff8c6dffc3c88dff6d8e6dfdc66f4
  | 8, 11 => 0xffdc5800ff59cf87ff42f187fea82cddfe27bbcafe1aa226fe02d276fd04dd5bfcfd74c7fbdf11d5fbd7cab9fbb7c077faea3f8cfab63cc8
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956ead4d2290aa83b7faa71f529ca11191f490a7af9c904481bd85e9baae7be7163e6aa6156163e0daa35e7a48b85c4f4d0e4d8b8bdc4328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272a92cbe419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f000ff000000ff00f000ff000000cccc0000cccc0000cccc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffff0f0ffff00000000000000000000fffff0f000000000fffff0f000000000ff000000ff000000ff000000ff000000eeccaa00eeccaa00eeccaa00eeccaa00ffffffffffffffff0000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff0000ffff0000cccccccccccccccccc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa00ffff000000000000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00ccccccccccccccccccccccccccccccccaaaaa0a0aaaa0000aaaaa0a0aaaa0000ffffffff00000000ffffffff00000000
  | 0, 2 => 0xfffff0f000000000fff0f0f000000000ffff0000ffff0000ff000000ff000000ff00ff00ff000000ff00ff00ff000000ffffffff00000000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffff00000000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000fffff0f000000000ff00f00000000000
  | 0, 3 => 0xffffffff000000000000000000000000ccccc0c0ccccc0c0ccccc0c0ccccc0c000ff00ff00ff00ff00ff00ff00ff00ff0000ffff0000ffff0000ffff0000ffffeeccaa00eeccaa00ee00aa00ee00aa00eecceecceecceeccee00aa00ee00aa00fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000fffff0f0ffff0000
  | 0, 4 => 0x33333333333333333333333333333333ccccccccccccc0c0ccccccccccccc0c0aaaaaaa0aa00aa00aaaaaaa0aa00aa00ffffffff00000000ffff000000000000f0f0f0f000000000f0f0f0f000000000ffff0000ffff00000000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000
  | 0, 5 => 0xcc00cc00cccccccccc00cc00ccccccccfffffff0ff00ff00ff00ff00ff00ff0055555555555555555555555555555555fffff0f0fffff0f00000000000000000fffff0f0fffff0f0fffff0f000000000ff00ff00ff00f000ff00ff00ff00f000ffffffffffffffffff00ff00ff00ff00cccccfcfcccccfcfcccccfcfcccccfcf
  | 0, 6 => 0xcccc8888cccc8888cccc8888cccc8888ff00ff00ff00ff000000000000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ff00ff0000ff00ffff00ff0000ff00ffaaaaafafaaaaafafaaaaafafaaaaafaf00000f0fffffffff00000f0fffffffff0000000000000000ffffffffffffffffaaaaaaaaaa00aa00aa00aa00aa00aa00
  | 0, 7 => 0xcccccccccccccccccccccccc00000000eeee0000eeee0000eeee0000eeee0000ffff0000ffff0000f0f00000f0f00000ffffaaaa00000000ffffaaaa00000000cccccc00cccccc00cccccc00cccccc00aaaaaaaaaaaaaaaaaaaaa0a000000000fffffff000000000fffffff000000000ff00f000ff00f000ff00f000ff00f000
  | 0, 8 => 0xffffffffffff0000fffffffffffffffff0f0ffff0000f0f0f0f000000000ff00ff0000000000ff00ff0000000000cccccc00cccccc00cc00cc00cc00cc00aa88aa88aa88aa88aa88aa88aa88aa88aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaaaaaaaaaaaaaaaaaaaaa0000000000000000ffffffff00000000ffffffff
  | 0, 9 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00cccccccccccc0000cccccccccccc0000cccc0000cccc0000cc000000cc000000aa00a000aa00a000aa00a000aa00a00000ff0fff00ff0fff00ff0fff00ff0fffffff0000ffff00000000ffff0000ffffaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffff00ffffff00ffffff00ffffff00
  | 0, 10 => 0xccccffffccccffffccccffffccccffff00ff00ff00ff00ffff00ff00ff00ff00fffffff0ff00ff00fffffff0ff00ff00ff00f00000000000ff00f00000000000ccccc8c8ccccc8c8ccccc8c8ccccc8c8ccccf0f0ccccf0f0ccccf0f0ccccf0f0fffff0f0ff00f000ff00f000ff00f000aaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 0, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0000ffff00000f0f0000fffff0f0f0f0f0f0f0f0f000f000f000f00000000000ffffffffffffffff00000000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a80000ffff0000ffff00ffffff00fffffffffffcfcccccccccccccccccccccccccff00fc00ff00fc00ff00fc00ff00fc00
  | 0, 12 => 0xfffff0f0aaaaa0a0aaaaa0a0aaaaa0a00000ffffffff00000000ffffffff000000000000ffffffff00ff00fffffffffffffffafaaaaaaaaaaaaaaaaaaaaaaaaafffff0f0ff00f000fffff0f0ff00f000ee00ee00ee00ee00ee00ee00ee00ee00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffaa00aa00aa00aa00aa00aa00
  | 0, 13 => 0xffffffffffff0000ffffffffffff0000ccccccccccccccccccccc0c0ccccc0c0cccccccccccccccccc000000cc000000ff00aa00ff00aa00ff00aa00ff00aa00ff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000ccccc0c0cccc0000ccccc0c0cccc0000f0f0f0f0f0f00000f0f0f0f0f0f00000
  | 0, 14 => 0xffff0000ffff0000ff0000000000000033330000333300003333000033330000ff00ff00ff00ff00ff00f00000000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffffffffffff00000f0f00000f0fcccc0f0fcccc0f0fcccc0f0fcccc0f0fffff00000000ffffffff00000000ffff00000f0f00000f0fffffffffffffffff
  | 0, 15 => 0xcccccccccccccccccc00cc0000000000113355ff113355ff113355ff113355ffffffffffffffffffffff0000ffff000055005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaffffffffffffffffffff000000ff00000055555050555550505555505055555050fffffafafffffafa0000000000000000
  | 1, 0 => 0xff00ff00ff00ff0000ff00ff00ff00ff0000000000000000fffff0f0fffff0f0fffff0f0fffff0f0ff00f000ff00f000ff00ff00aa00aa00ff00ff00aa00aa00ffffffffffff0000ffff0000ffff0000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0ffccffccffccffcc0000000000000000ccccccccccccccccccccc0c000000000
  | 1, 1 => 0xffff0000ffff0000ffff0000ffff00ffffffffccccccccccccccccccccccccffcc0000ffcc0000ffcc0000ffcc0000ffffffffff00ff00ff00ff00ff00ff00fffff0f0ffff0000ffff0000ffff0000ffffffff00000000fffff0f000000000fffffcfcfffffcfc0000000000000000ff00fa00aa00aa00ff00fa00aa00aa00
  | 1, 2 => 0xffffffff0000000000000000ffffffffeeeeaaaaeeccaa00eeeeaaaaeeccaa00fffffffffffff0f00000000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffffffffaaaaaaaaaaaaaaaaaaaaaaaaeecceecceecceecceeccaa00eeccaa00fffff0f0fffff0f0fff0f0f0fff0f0f0f0f0f0f000000000f000f00000000000
  | 1, 3 => 0xffffffffffffffffff00ff0000000000ccccccc0ccccccc0ccccccc0ccccccc033333030333330303333303033333030ffffffff00000000aaaaaaaa00000000ffff0000ffff0000cccc0000cccc000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffcccccccccccccccccccc0000cccc0000
  | 1, 4 => 0xf0f00000f0f00000f0f00000f0ffffffffffffffffffffff0f000000000fffff0f000000000000000000000000000ff00f000ff00f000ff00f000ff00f0ff00fa00ff00fa00ff00fa00ff00fa00aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa00000ffff0000ffffffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 1, 5 => 0x11ff11ff11ff11ff11ff11ff11ff11ffaa00aa00aa000000aa00aa00aa000000fffff0f0fffff0f0fffff0f0f0f0f0f0ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000f0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffffffffff00000000ffffffff00000f0fffffffff00000f0f
  | 1, 6 => 0x33333333333300003333333333330000ccccffccccccffccccccffccccccffcc000000000000fffffffffffffffffffffffff0f0fffff0f0f0f0f0f0f0f0f0f0ffccffccffccffccffccffccffccffcc000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0aff00ff00aa00aa00aa00aa00aa00aa00
  | 1, 7 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffffffffff000000000000ffffffffaaaaffffaaaaffffaaaaffffaaaaffff0000cccc0000cccc0000cccc0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00cc00cc00ff00ff00cc00cc0055505550555055505550555055505550ccccccccccccccccccccccccffffffff
  | 1, 8 => 0xaaffaaffaaffaaffaaaaaaaaaaaaaaaacccc00cccccc00cccccc00cccccc00cc00ffffff00ffffff00ffffff00ffffffffffffffffffffffffff000000000000ff00ffffff00ffffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f000000000000f0f00000f0f00000f0f00000f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 1, 9 => 0xfffffcfcccccccccfffffcfcccccccccf0f0f0f0f0f0f0f0fffff0f0fffff0f0000000000000000000ff00ff00ff00ffff00ff00f000f000ff00ff00f000f000ffffffff00000000ffffff0000000000fffff0f0fff0f0f0fffff0f0fff0f0f0fafafafafafafafafafafafafafafafa00000000ffffffffffffffffffffffff
  | 1, 10 => 0xaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa00aa00aa00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff000000ff00ff00ffffffffff00ff00ffffffffffffffffff00ff00ffffffffff00ff00f0f0f0f0f000f000f0f0f0f0f000f000ffffffff0000ffffffffffff0000ffffffffffffccccccccffffffffcccccccc
  | 1, 11 => 0xf0f0f0f000000000f0f0f0f00000000fffffffffffffffff0f0f0f0f0f0f0f000ff00ff00ffffff00ff00ff00fffffffe00fe00fe00fe00fe00fe00fe00fe00fffffcfcfffffcfcfffffcfcfffffcfcffaaffaaffaaffaaffaaffaaffaaffaaffff0000ffff0000fff00000fff00000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 1, 12 => 0xffff0000f0f00000ffff0000f0f0000055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500ffffffffeeeeeeeeaaaaaaaaaaaaaaaac0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0aaffaaaaaaffaaaaaaffaaaaaaffaaaafff0f0f000000000fff0f0f000000000
  | 1, 13 => 0xfffffafa00000000fffffafa000000000f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc00000000fffff0f0fffff0f0fcfcf0f0fcfcf0f000ff00ff55ff55ff00ff00ff55ff55ffccccccccccccccccccccffffccccffffffffffffaaaaaaaaffffffffaaaaaaaaf0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0
  | 1, 14 => 0xffff000000000000ffff000000000000fffff0f000000000fffff0f0ffffff0000000000ffffff000000000000ff00ffffffffff00ff00ffffffffffaaaaaaaaaaaaaaaaaaffaaffaaffaafffffff0f0fffffffffffff0f0ffffffffffccffccccccccccccccccccccccccccff00ff00ff00ffffff00ff00ff00ffff
  | 1, 15 => 0xccccffffccccffffcccccccccccccccc00000000555555555555555555555555fffffafafffffafafffffafafffffafa00000000ff00ff00ff00ff00ff00ff000000ffff000000000000ffff00000000ffff0000ffff0000ffff0000aaaa0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffff0000ffffffffffff0000ffffffff
  | 2, 0 => 0xccffccffccccccccccffccffcccccccc33333300333333003333330033333300fefef0f0fefef0f0fefef0f0fefef0f000000f0f0f0f0f0f00000f0f0f0f0f0fccccffffccccccccccccffffccccccccffff0000ffff0000ffff0000f0f00000ffffffffffccffccff00ff00ff00ff000000000000ff00ff00ff00ff00ff00ff
  | 2, 1 => 0xeeeeeeeeeeeeeeee0000000000000000ffffffffeeeeeeee0000000000000000f0f0f0f0f000f000f000f000f000f000f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0ff00ff00ff00ff00ee00ee00ee00ee00fffff0f0fffff0f0fafaf0f0fafaf0f0ffff0000ffff0000ffff0000cccc0000ffffffffffff0000ffffffff00000000
  | 2, 2 => 0xcccc0000cccccccccccc0000ccccccccf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ff11ff11ff11ff11ff11ff11ff11ff11ffff0000eeee0000ffff0000eeee0000fffffff0fffffff0fffffff0fffffff0ffffffff00000000ffccffcc00000000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaa
  | 2, 3 => 0xfffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00
  | 2, 4 => 0xcccc0000cccc0000cccc000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f00aa00aa00aa00aa00aa00aa000000000000ff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00ccccccffccccccffccccccffccccccffff00cc00ff00cc00ff00cc00ff00cc00
  | 2, 5 => 0xfffffffffffffffffffff0f0fffff0f0fff0f0f0f0f0f0f0fff0f0f0f0f0f0f033333333333333333333000033330000ffffffff00000000ffffaaaa00000000ffffffffff000000ffffffffff0000005555555555550000555555555555000000ff00ff00ff00ff00ff00fffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0
  | 2, 6 => 0xfffff0f0ccccc0c0fffff0f0ccccc0c000ff00ff0000000000ff00ff00000000aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0ff00ee00ff00ee00ff00ee00ff00ee0033333333333333333300330033003300f0f0f0f0f0fff0fff0f0f0f0f0fff0fffff0f0f0ff000000fff0f0f0ff00000033332222333322223333222233332222
  | 2, 7 => 0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000fffffafaaaaaaaaafffffafaaaaaaaaaffffffff00ff00ff00ff00ff00ff00ffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffff00ff000000000000000000
  | 2, 8 => 0xffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ff00ff00ff00ff00ffffffffffffffffff0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffffffffaaaa0000000000000000ff00ff00ff55ff55ff00ff00ff55ff55
  | 2, 9 => 0xf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffffffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f000ff00ff00aa00aa00ff00ff00aa00aaeeeeeeee00000000eeeeeeee00000000ffff0000ff000000ffff0000ff000000
  | 2, 10 => 0xffffffffffffffff00ff00ff00ff00ff00000f0f00000f0f0f0f0f0f0f0f0f0fff000000ff000000ff00ff00ff00ff00f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f50000000000000000ff00ff00ff00ff000000ffff0000ffff0000ffffffffffffffff0000ffff0000eeee0000eeee0000fffff0f0fafaf0f0fffff0f0fafaf0f0
  | 2, 11 => 0xffffff00ffffff00ff00ff00ff00ff000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affffffffcccccccceeeeeeeeccccccccffffccccffffccccffffccccffffccccff00ff00ff00ff00ff00ff00cc00cc0000000000ffffffff00000000ff00ff0000000f0f0000000000000f0f00000000aaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 2, 12 => 0xfffcf0f0fffcf0f0fffcf0f0fffcf0f0ccccddddccccddddccccddddccccdddd000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000f0f0f0f000f000f0f0f0f0f000f000f0ff00ff00ff000000ff00ff0000000000f0f0f0f0fff0fff0f0f0f0f0fff0fff0
  | 2, 13 => 0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f000ff00ff00ff00ff0000000000000000fffffffffffff0f0fffffffffffff0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000eeeeeeee00000000ff00aa00aa00aa00ff00aa00aa00aa00fff0f0f0fff0f0f0f0f0f0f0f0f0f0f055445544554455445544554455445544
  | 2, 14 => 0xffffffffff00ff00ffffffff00000000ff00000000000000ff00000000000000fffff0f0aaaaa0a0fffff0f0aaaaa0a0ff00ff00ff00ff00ff00ff00ffffffffffffffff00000000ffaaffaa00000000ff00ff00ff00ff00ffffffffffffffffffffffff00000000ffffffff00ff00ffffff0f0fffff0000ffff0f0fffff0000
  | 2, 15 => 0xff00ff00ff00aa00ff00ff00ff00aa00ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000fffff0f000000000f0f0f0f000000000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 3, 0 => 0xffff0000fffffffffffffffffffffff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffccccccccccccccccffffffffcccccccc0000000000000000ccccccccccccffffccccccccccccffffffff0000ffcc0000ffff0000ffcc0000aabbaabbaabbaabbaabbaabbaabbaabbffff0000ffff0000ffcc0000ffcc0000
  | 3, 1 => 0xff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00ff00ff00aa00aa00cccc0000cccc0000ccccccccccccccccffff0000aaaa0000ffff0000aaaa0000f000f0f0f000f0f0f000f0f0f000f0f0ffffffffffffff000000000000000000
  | 3, 2 => 0xff00ff0000000000ff00ff00ee00ee00ee00ee00ee00ee00ee00eefffaf0f0fffaf0f0fffaf0f0fffaf0f0ff00ff00ff00cc00ff00ff00ff00cc00aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f000000000f0f0f0f0f0f0f0f0aa00aaaaaa00aaaaaa00aaaaaa00aaaa33333333333333333333333300000000
  | 3, 3 => 0xffffffffffffcccc00000000000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f00000f0f00000f0f0fffff0f0fcfcf0f0fffff0f0fcfcf0f000000000333333333333333333333333ff00ff00fa00fa00ff00ff00fa00fa0000000000000000000000ffff0000ffff
  | 3, 4 => 0xffffccccccccccccccccccccccccccccf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ffffff00ff00ff00ff00ff00ff00ff00fff00000fff00000fff00000fff0000000ff55ff00ff55ff00ff55ff00ff55ffff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ffaa00aa00aaaaaaaaaa00aa00aaaaaaaa
  | 3, 5 => 0xf0f0f0f00000f0f0f0f0f0f00000f0f0ffffffff00000000cccccccc00000000aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffcccc0000cccc0000cccc000000000000ff00ff0000000000ff00ff00aaaa0000aaaa0000aaaaaaaaaaaaaaaaffffffffaaaaaaaa00000000000000000000000000000000ffffffffffff0000
  | 3, 6 => 0xffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ffffcccc00000000ffffcccc00000000000000000000ffff000000000000ffff55555500555555005555550055555500fffff0f0fffff0f0aaaaa0a0aaaaa0a0
  | 3, 7 => 0xccccccccccccccccffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffcffaaaaaaffaaaaaaffaaaaaaffaaaaaa00003333000033330000333300003333ccccccccffffffffccccccccffffffffaaaaffffaaaaffffaaaaffffaaaaffffffff0000ffff0000aaaa0000aaaa0000
  | 3, 8 => 0xf000f000f000f000f000f000f000fffaaffaaffaaffaa0000000000000000f0f0fffff0f0fffff0f0fffff0f0ffff00000000555555550000000055555555f0fff0fff0fff0fff0fff0fff0fff0ff000000000f0f0f0f000000000f0f0f0f00000000000000005555555555555555ffffffccffffffccffffffccffffffcc
  | 3, 9 => 0xff000000ff000000000000000000000000000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccffffccccffffccccccccccccccccccccf0f0f0f0f0f0f0f0ffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffffff
  | 3, 10 => 0xffffccccffffcccc0000000000000000ff00ff00ff00ff00aa00aa00aa00aa00fff0fff0f0f0f0f0fff0fff0f0f0f0f000000000000000000f0f0f0f0f0f0f0faaaaaaaaaaaaaaaaffffffffffffffffffaa0000ffaa0000ffaa0000ffaa0000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaa
  | 3, 11 => 0xffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefefffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaa0000000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0ffeeffeeffeeffeeffeeffeeffeeffee
  | 3, 12 => 0xffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa00000000000000003333333333333333ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff0000cccc0000ccffccffccffccffccffccffccffccfffffffffffffffffffffffffff0f0f0f0
  | 3, 13 => 0x550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaafff0fff000000000fff0fff00000000000330033003300330033003300330033ffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 3, 14 => 0xffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff000000005555000055550000555500005555ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000
  | 3, 15 => 0xffffeeeeffffeeeeffffeeeeffffeeeeff00ff00ff00ff00f000f000f000f000ffffff00ff00ff00ffffff00ff00ff0011111111111111111111111111111111fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff0000000000000000000000000000fff0fff0fff0fff00000000000000000ffffffffffffffffffccffccffccffcc
  | 4, 0 => 0xfffafffafffafffafffafffafffafffaff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccfffffffffcfcfcfcfffffffffcfcfcfcffaaffaaffaaffaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000ffffffffffffffffffffffffffff0000
  | 4, 1 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00ffaaffaa00000000ffaaffaa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0x2019008010014030580a03400500c0b01809001403008060340050201802c010014080581300400505c160280d00140c01c0a01404500c150180500140f0501300400500c0b0180504940302c0604400503c100280d00140303c0e0340050300b0280901140801c06014045
  | 5, 0, 1 => 0xc070180500140302c060140450201604c1b00140303c0b0040050200f04c1a00140802c06024045
  | 6, 0, 0 => 0x201802c0603400600c0f02c2801400603c1404c0d09c00600c0f02c26014006020180080a03400603c1702c0a014006020130380d0700060600c01c0a01400600c0f02c0a0940060900b08c0a0142260842004c0a0141f60301504c0a01412600c0f0780507400600c0b018050700060640f0500a0340060201604c06034006
  | 6, 0, 1 => 0x20190080603400600c0f02c3509c00603c3404c0a01400600c0f02c0a0cc0060201608c0a03400603c0b0280d0c80060c40303c0b07805600c0f02c0a01412603c1404c0a0c00060200f04c2f03400600c0f0b80a01400600c0b0282d07000600c0f02c060142c60ac0f02c0a0141f600c0f0a80a01400600c0f0a40a034006
  | 6, 0, 2 => 0xc40f050130280d600c0b0580a01400600c0f02c0a0340060200f0e0060142c60603c02c0a01400600c0f02c3b01400600c0f02c0a0e800600c0f0e01e01400600c0b0080601400600c0f0540a0140060e40f0e00a014006020190580a03400600c0f0283507400600c0f02c3701400600c0f0a40a01436603c0b028050c8006
  | 6, 0, 3 => 0x600b0280511c0060300b1180a0140060200f114130040060200f04c4403400600c0a0141d07000603c1404c0a10c00600c0f02c0a01400600c0f02c0a1080060840b04c0a1041f600c0b014270700060201604c0d09c00603c130380d10000603c2004c3f0141f600c0b0f80a01400600c0f02c0a0b42c600c0b0f40a014006
  | 6, 0, 4 => 0xc40302c0a0141c60c408058130280d60200f0e00a1302c600c0f1140a03400600c0f0e00a0d40060200f0280512c2c600c0f028050742c60200b04c0a0144a60200f0081300400603c1404c0e03400600c0f02c0a12400600c0f02c0509c2c60201802c060240060c40303c0b028356120030080a0140060200f0e00a0b42c6
  | 6, 0, 5 => 0x200f158130280561540f1500a01400600c0f02c0a02400600c0f0080a03400603c0b018050c800600c0f02c5301400600c38028050700060200b1480507000603c1404c0e01436603c0b04c3f1041f60200f0e00509c2c60200f1440a01400600c0f02c0a14000600c0f02c0a13c00600c0f02c4e0140060201604c4d034006
  | 6, 0, 6 => 0x20130280d1680060201903c0b0040060200f02c0a02404600c0f0e00a0142c60200f02c060d42c600c0f02c0601400600c0f02c590140060201604c0e03400600c0f02c1e0d40060200f02c2300400600c2102c0a01400600c0f1600a0140060300b08c0a01412600c0f02c0603400600c0f02c570140060201802c060b4006
  | 6, 0, 7 => 0x602402c0a01400600c0f02c0a19000618c0f1140a0140060200f1880a184006050130280d07000600c0f02c0a0b4006020180180507400603c4504c0a1800060200f04c0107400603c140280d17c0060300b0280517800600c0b078050700060200f1740e0340061700f02c1302805600c0f02c0a16c00603c0b0282d0c8006
  | 6, 0, 8 => 0xc40803c0b04c0160300b1a00a0141260200f02c3509c2c600c0f02c0509c0060600c02c0a03400600c0f0280d0740060200f02c0a19c00602c13028051980060600302c0601400600c0f02c3f01400600c0f02c0d09c00603c0a0141d0c800600c0f0800a01400603c0b014270c800600c0f02c1e0142c603c130280d194006
  | 6, 0, 9 => 0xc40f02c0a01432600c0f02c6e0140060200f02c0a1082c60200f04c6d034006020160280d17c0060201802c060140460200f0e01e0142c6020181b00a0140060600c02c0a0140060200f028350742c600c0f1ac0a01400600c0f0280507400600c0f02c0a0146a60c4080600b01805600c0f02c6901400600c0b02835070006
  | 6, 0, 10 => 0x3c1404c0a1d000600c0b028050702c600c0f0e00a03400600c0f02c060b40060c40303c0b02805600c0f02c0a10c00600c0f02c0a10400600c0f02c0a0147360200f02c720140061c40b04c0a0140061c00303c0b02805603c38028050c80060c40303c0b0280d60200f0e00a0146a61bc0302c0601400600c0f02c0a0d42c6
  | 6, 0, 11 => 0xc0f02c0a1ec0060201903c0e0340060207a04c0a03422600c0f02c0a1e400600c0f02c0a0147860600c02c0a02400600c0f1880a0140061c00803c380280560207704c0a0340060200f08c0e0340060201801c0601400600c0f02c051d80060200f0e00a0d42c600c0f0e00a01400600c0f1d40a01400600c0f02c0a014046
  | 6, 0, 12 => 0xc0f01c0a0140060200f02c1e0d42c600c0f02c0a20800603c1404c0a01481600c0f02c8001400600c0f02c1e0340060600c02c060140060200f04c7f03400600c0f018050740060200f02c131f800603c0b078050c800600c0f02c0e01400602038028050702c600c7d02c0a014226058130280d10000600c0f02c0a1f0006
  | 6, 0, 13 => 0xc40303c0b01805600c0f2200a0140060200b04c0107000603c141740a0340060200f04c0a0148762180303c0b0280560200f2140a03400603c1404c0a0340060600c02c0a0b400600c0f0282d07400603c0b0400a0140060200f02c0117c00600c0f02c2d09c0060501604c0a03400600c0f2100a01400600c8302c0a014006
  | 6, 0, 14 => 0xc0f0142707400600c0f02c8e01400600c8d02c0a0140060200f2140a01436600c0f1500a03400600c0f0e00601400600c0f2300a01400600c8b02c0a0140060501604c0a01436603c38028051002c62280f02c0a0142c600c0f02c0a0148960c40803c130380d603c0b028350c800600c0f1b00a0140060200f01c0a014046
  | 6, 0, 15 => 0x200f02c132480060200b028350702c600c0f0e00a0b400600c0b028050700060201604c0a0340060201902c060440061c00803c0b02835600c0b0280d0700060600c02805074006020910580a0340060c40303c0b0282d60600c02c6901400603c142400a03400602c0a0141c0c8006020130280523c0060600c02c0509c006
  | 6, 1, 0 => 0xc40303c0a0141d600c0f0e00a13000603c0b04c0a01497603c130bc0d1000060c40303c0b01427600c0f02c0a0342c60200f02c1325800600c0f0280512c00600c0f02c0a0149560600b0180510000603c0b028050c82c603c0b04c0110000600c0f2500a014006020161740a0340060200f1ac0a0142c600c0f02c0a24c006
  | 6, 1, 1 => 0xc0f02c0527400603c8404c0a27000600c0b0180500022600c0f02c1e0b400600c0b0289b0140060201902c0601412603c1302805268006020161740a0143660209904c0a0140060600c02c0a01404600c0f0e00509c00600c0f02c9801400600c0f02c0a0142c603c1404c060340060300b04c0a0441260c4180300b028056
  | 6, 1, 2 => 0xc0f02c0a1d000603c1408c0a03400600c0b15c0507000600c0f02c0a2880060200f0a413004006020a102c1302805600c0f02c060d40060840b2800a0141f600c0f0287b0740060200f0e00a0142c603c0b028351002c603c9f04c0a0341f600c0f02c9e0140060200b0180517800602019054060140060200f0e00a0342c6
  | 6, 1, 3 => 0x2980f02c0a014a560c40303c3802805600c0f02c0a04400605c0b0580a0140060200f0380d17c00600c0f028052900060840b08c0a0141f600c0f28c0a014006
  | 7, 0, 0 => 0x20ad0840b02805001c0803c130fc050740070200f04c0d09c1d001c082b013028052ac0070640f02c1e01440001c0803c3804c0601400703c0b2a80a03440001c0803c0b04c8e0340070201803c0b0282d001c0803c8c04c0a0140070201903c6b02805001c080640f028050740072a42102c130280507dc310200f02c0a014a770201903c0b028051a9ca803c0b0280529c007
  | 7, 0, 1 => 0x3c0b04c0a1d040001c0f02c060145f1000070200f02cb4028050b1c0b04c570141c1000070640f02c0a01432001c0303cb302c0a0140070200f0540a0145f001c0803c0b028052c80070200f02c0a014b1001ca903c0b04c060141f70200f02c13028b0001c0803c290280517c3670200b04c0a0141c049c0303c0b04c0a0b40070200f04c0a014af001c0803c1504c0a2b8007
  | 7, 0, 2 => 0x1bc0c02c1302811001c080640f02c6e01400703c0b04c0a04440001c0802c0509c5f0700070201504c0a0141c001c0803c0b04c052dc0070640303c0b0280d001c0802c130dc050700070202904c0a0141c0d9c0803c380280529c0070200b04cb60141c001c310200f02ca002805703c0b2a80a01440001c0803c0b04c8e0140070200b0580a0145f001cb50200f02c13028057
  | 7, 0, 3 => 0x1bc080640b01805001c080640f02c0a0d42c70640303c0b02805001c000201802c060140060c40803c0b02805185c080280517c1d0700070000803c0b04c010018081f40b04c060142270200f02c1302860001c0803c0b04c0a2e400702c130180507040001c0802c130ec050700070200f02c132e005001c0803c0b04c061f00070c40803c0b08c0a035c0803c0b04c061ec007
  | 7, 0, 4 => 0x200f02c1302893001ca903c0b04c0a0b41f71bcc00300b02805001cc003c0b028051000070200f0e0130282d001c0802c13028050700070200b2fc0a0141c001c310201903c0b0280d70206303c0b02805001c0803c0b04c0a014be70200f02c230182d001ca903c0b2800a0141f7020bd02c130f80a001c0803c0b04cbc0140070c40803cbb02c0a015c0803cba04c0a034007
  | 7, 0, 5 => 0x201903c0b02843001c080600f02c690140072a01903c0b02805001c080640f02c0a10400703c0b0282d17c40001c0803c0b028053080070201903c0b028051cdc0802c5d028050700070c40802c0a0141c305c0303c0b04c0509c0071c0080640f02c0a015c310200f080130280570200f0801302841001c0803c0b04c2d1d800703c0b2d00a01440001c080600f02c0509c007
  | 7, 0, 6 => 0x2a40f02c230280507dc0800c0f02c0601400700c0f04c0a0141d001c08120020280517c0070201903c380280d001c083100b04c0a0142270200f2501302805001c080600f028050740070c40803c0b04c3f015c310200f02c130342770200f02c130fc41001c080640f02c060b400703c2904c0a03440001c0803cbb0e00a014007020c304c0a0141c001c310201903c0b028057
  | 7, 0, 7 => 0x200f02c130280d0b1c081f40b04c0a0b42270200f02c1310427001cc82a40f02c1302805702c130282d07040001c0303c0b0e00a0140070200f2101301805001c0803c13028c70740070000f02c0a014320018310200f04c0a0341d70200f04c0a0144b001c0803c0b04c0a0149570200f04cc60141d001c0803c0b08c051d80070204804c0a014c5001c080640b028050702c7
  | 7, 0, 8 => 0x200b04c0a1241c001c0803ccc04c0a03400732c0f02c1302805001c0000c0f02c0a0340062a41903c0b0280507dc08008130280d0002270200f02c1e014a7001c0803c231880a0140070200f02c132600d001c080640f0e00a0140070200f02c130382d001c083280f02c0a0140070200f0e0130284c001ca903c2004c0a0141f700c0f02cc902805001c1903c0b02835100007
  | 7, 0, 9 => 0x207d02c2302805089c0803c450280d17c00702c230280507040001c6f0300b04c0a0141270200f02c230287c001ccf00c0f02c0a01400703c0b04c0a01440049c0803c130182d0740070200f02c230287b001c310200f04c0a0141d70200f04c0a10c1d001ca903c0b04c3f0141f70201903c0b01476001c0803c1302841074007020ce03c0b02805001c0803c130280d334007
  | 7, 0, 10 => 0x201903c0b02879001cd303c453480a0140070200b1dc1302805001c080640f02c0a0147872a40f02c130142707dc1800c0f02c0a0140070000803c0b028350b180803c2904c0a1d00070000303c0b028050018d102c23028050700070201903c6202805001c0803c3804c0509c0070200f02c57014c1001c310200b0280517c1c73400803c1318805001c0803c6802805074007
  | 7, 0, 11 => 0x20191f40b02805089c0f02c0509c5f10000703c1504c0a01440001c0803c6c04c060140070200f02c130782d001c1902c0a0141c1000070200f3581302805001c08114130280d0700070200f354130280d001c0f0a41404c0a0340070201903c0b0287c001c080640f02c0a1ec0070200f08c060141d001c0f02c130dc0510000703c2904c0a014400d9c0803cd404c0a034007
  | 7, 0, 12 => 0x36c0303c0b02805001c0303cda02c0a0140071bc0c02c130280d001c0b0581302805100007020d902c1302805001c0803c13014760740070201903c0b03805001c0802c13138050700070200b1e81302805089c0803c0b04c0527400703c0b04c3b01440001ca903c13028050741f70200303c0b0282d001c0802cd8028050700071bc0c0541302805001c310200f02c13028d77
  | 7, 0, 13 => 0x2c130142707040001c0803ce002c0a0140070200f2301301805001c0803c0b04c0a0441270200b04c0a1401c001c0803c0b04c7c09c0070200f02c131ec27001c080640f018050740070c4080600f02c0a015c0f0900b08c0a0140070200b0280537c1c001c0803c0b3780a0142c70200f04c0a014dd001c0f0280517c1d1000070200f3701302805001c0802c130284f070007
  | 7, 0, 14 => 0x200b04c570341c001c0803c0b15c0517c00704c0a0141d07040001c0803c8408c0a0140070200f04c0a1f01d001c080600f02c0a0140470200f04c0a1ec1d001c6f0300b04c0a0140070200f04c0a014cd0d9c0f02c13028051000070200f04c0a034c5001c0f02cbf028051000070200f0080a0345f001c080640f02c1e0340070207d02c1301427089c3100c0f02c13028057
  | 7, 0, 15 => 0x200f02c13028e4001c0803c0b04c0a38c0070200f0541302811001c08008130280d0700070200f02c5738805001c080640f02c0a2080070200f02caa0280d001c0803c130380507400703c0b1740a01440001c0803c0b04c060d40070200f02c230b427001c0f02caa018051000070200f02c060345f001cd303c450280517c0070200f02c13028e1001c081f41302805074227
  | 7, 1, 0 => 0xc40803c0b1a00a015c080640f2100a0140070640f02c0a014400b1c0803c0b028933a00070200b04c570141c001c0f0a41404c0a0143670201939c0b02805001c0803c230282d0740070201920c0b02805001c310200f02c130182d70202102c0a0145f001c0803c0b04c0a3980070c40803c0b04c0a10dc0303c3804c0a0140070200f02c13028e5001c310200f02c13028417
  | 7, 1, 1 => 0x200f04c0a014a4001c0803c0b3b00a01400702c140581302805001c0f02c1404c0a0340070200303c0b01427001c0803c13028053ac0070200f28c1302805001c1900c0f02c060140070200f02c133a805001c0803c0b0283529c0070201903c0b0b427001c0803c0b2a80a01400703c0c02c230280d001ce903c0b04c0a2700070200b04c060341c001cd31141302805070007
  | 7, 1, 2 => 0x2a40f02c130284107dc0803c6c08c0a01400703c0b04c0a12440001c0803c13078050740070200f2101301427001c0803c8c04c0a0b40070200f0a41302805205c310200f0e0130280570201903c0a0b41d001cef03c0b04c0a0140070200f02c0a014ee001ced03c0b04c0a0140071200204c0a01440001c310200f02c230180571bc0303c0b02805001ca600c0f02c0a014007
  | 7, 1, 3 => 0x3d40f02c2302805001c0803c130280d3d00070200f02c13028f3001cf203c0b028051000070c40f02c0a0145f101c0803c0b04cf10140070200f02cb40280d001c0803c0b2140a01400703c0b0501302805001c080648603c0b028057020180300b02805001c310200f02c130147670200f02c1301893001c083000f02c0a0340070200303c0a0141d001c0803cf004c0a014007
  | 7, 1, 4 => 0x200f02c130a005001c0f114130280d100007020c003c0b02805001c0f02c141740a0140070200b02805070a7001cf802c13028053dc0070201903c6c02805001c310200f04c6202805702029058130280d001c0803c8c08c0a01400700c0f02c0a01432001c0803c130b42707400703c0b2a80a0b440001c0803c0b04c8e0b40070640f02c0a014f6001c310201903c0b018057
  | 7, 1, 5 => 0x3f40303c0b02805001c0803c23014270740070200f02c2323805001c0803cfc04c0a0140073440b04c0a014fb001c08060bd02c0a0140071bc0c02c1313805001c0f02c1313805100007020fa02c1302805001c3102c130280507040703c0b3600a01440001c310200f02c130287c70201903c0b02805225c310200f02c130287b70200f02cb402805001c0303c0b3e40a014007
  | 7, 1, 6 => 0x200f04c0a01500001c0303c0b04c1e01400703c0b04c0a14040001c0803c1504c0a0141270200b2800a0141c001c0802c133fc050700070e40f02c1302805001c1900c0f02c0a0b400703c0b0280537c40001c0803c6c04c0509c0070200f2500a014a7001c0803c0b04c0a3f80070201903c3801805001c0f02c130284f1000070201903c8c02805001c310200f02c13038057
  | 7, 1, 7 => 0xc40303c0b02805001c0803c8c04c0509c0070200f02c1340c05001c080640f014270740070201903c0b23805001c080648d02c0a0140070200b08c0a0341c001c0803c0b04c0a0341270200f02c13018050b1c080600f01c0a0140070210202c1302805001c0803c2a04c0a0140070200f0a45d0280d001c0803d0104c0a0140070c40803c0b08c0a0b5c310200f04c060141d7
  | 7, 1, 8 => 0x200f0a4130280d0d9c310200f02c130780570200f02c1302805049cd303c13028053d00070200f02c1301506001c0f008130280d100007020bb02c0a0141c001c0803c200280517c0070c4080640f02c0a0b5c0802c0a014610700070200f3480a0141d001c0803c0b4140a0140070200f02c0a01504001c0000c0f02c0601400600c0f02c5402805001c0803c0a0141d304007
  | 7, 1, 9 => 0x200f02c2302893001c0f02caa0142710000703c0b0509002805001c084240b04c0a0140070200f02c0d09c5f001c0803c1504c0a0340070201902c0a0341c001d0803c0b04c0a0141f70000803c130380d00180803c0b04c4e0440070c40800c0f02c0a015c0803c0b0280529c2c70200f02c1341c05001c0803c0b04c0a0cc0070200f1141302874001c080a41604c0a014367
  | 7, 1, 10 => 0x200f2301302830001c0f2a80a0141d1000070200f04c8e0141d001c0803c0a0345f0740070200f02d0a02805001c0803c2904c0a0143670c40803c0b04c2d09dc0808013028050700070200f02c132d805001c0802c1604c0a0340070c40803c8404c0a015c0f02c130180d1000070209102c1602805001c0803c0b04c3b03400703c0b04c5701440001c0803c0b04c3509c007
  | 7, 1, 11 => 0x3c0b0501302850001c6f0300b04c060140070200f2440b02805001c0800c0f0e00a0140070200f02d0c01476001c080640f02c0a24c0070200f04d0b02805001c0803c3804c1e0140070200b04c3f0141c001c0802c13034270700070600f0300b02805001c0803c1504c0a0140070201903c380282d001c080640b028050700070840b04c0a01440001c0803c1302835074007
  | 7, 1, 12 => 0x200b0585d02805001c0803c0b04c0a4440070200f02c130291043dc080640f2500a0140070200f02c132602d001cd303c4504c0a1d0007020130280d0741c001c310200f02c230142770200f02c1302805439c0803c8c4340a0140070200f02c130282d0b1c1900c0f02c0509c0070200b0581302805001c0803c130187b0740070200f0a45d028050d9c310200f04c0a0b41d7
  | 7, 1, 13 => 0x200f04c0a24c1d001c0803c0b2a8060140070200f02c1301874001c310201903c0b0142770201903c0b0280d0b1c0804c0a0141d0700070c40803c6c04c0a015c080640f0280512c00703c0b0280529c40001d1300c0f02c0a0140070c40803c2302805075c080640f02c0a01495703d1202c1302805001c0803c0b04c9309c0070640303c0a0141d001c0000c0f02c0a0b4006
  | 7, 1, 14 => 0x211904c0a01518001c0803c0b04c060440070c4080640f02805075c0f02c130bc0510000702048008130ec05001c0f02c1345c051000070200f02d1602805001c0303c0b04c0a0d40070200f4541302805001c0f114130280d0001f70200f30c1302805001c310200f02cd20280570211402c1302805001c080640f0e00a13000703c0c02c6802805001c310200f02c0a014c17
  | 7, 1, 15 => 0x200f480130280d001c0803c0b47c0a0140070201903c0b26005001c0803d1e04c0a01400703c0b04c0a0151d07dc0803c0b04c4e0141272a40303c0b02805001c0f0300b08c060140070201903c0b028050b1c084700b04c0a0140070200f46c1302805001c0f02ca00280510000702048008130280d001c0803c0b04d1a0140070c40803c8c04c0a015c0f0500204c0a014007
  | 7, 2, 0 => 0x201902c0a26c05001c310200f02c13028357020480081302805001c310200f04c0509c1d70c40f02caa02805101c310200f02c132380570c40803c0b0280d17dc0803c0b028054940070200f0801302924001c0803c130280548c0070200b04c0a01522001c0f02c1404c0601400703c0b08c0a03440001c0803c0b04d210140071bc0c02c130282d001c080640f0e00509c007
  | 7, 2, 1 => 0x200f02cb401805001c0800c0f02c1e0140072a40f230130280507dc0302c13028050700070211303c3802805001c080640f02c0527400703c0b4a00a01440001c0f2ec0b02805100007020c003c0b01805001c080600b028050700070201902c0601400089c080640f02c1e0b40070200f02c13014270b1c0f02c0a014611000070202102c1349c05001c0803c0b04c0a498007
  | 7, 2, 2 => 0x200f02c131380d001c0803c2904c0a1403670200f02c060b45f001c083c80f02c0a0140070c40802c130280d071c0803c13028050742c74b00f02c1302805001c0802c1315c2d0700074ac0f1141302805001c0803c0b04c0a4a80070000303c0b0142700180803c230287b0740070640f02c0a03440001c0803c13028054a40070200f0541313805001c6f0300b08c0a014007
  | 7, 2, 3 => 0x200f02c1301530001d2f00c0f02c0a01400702c0a0141c30440001c0803c0b0e00a0142c70000303c0a0141d00180803d2e02c0a0140070200f02c4602805001c0f08013028051000070200f0e01302835001c310640303c0b0280570200f04c980141d001c0803c0b04c3b13c0070200f02caa0282d001cd103c0b08c0a0140070200f02c130152d001c0803c2904c06034007
  | 7, 2, 4 => 0x200b04c0a10c1c001c0802c130284107000703c0b04c3f01440001c080640f0287b07400703c0b04c0d09c40001c0803c0b0a00529c0070200b0581302850001c6f0640c02c0a0140070640f02c0a01440001c0803c0b04c054cc0070200f02d3202805001c080640f02c9e0140070200f02c0a034df001c0803d3102c0a0140072a40f02c132380507dc000600c02c0a014006
  | 7, 2, 5 => 0x3c0b050130282d001c084dc0f02c0a01400703c130280d07440001ca903c0b0280517c1f70200f04c0a03536001c0803c1404c0a0340070200b1a00a0141c001c080640f02c060d400703c0b27c130280507dc310200f02c1302893703c0c02c230282d001c0803cbb02c0a4d40070200b04c060b41c001c0802c2315c050700070200f4d01302805001c310200b04c0a0141c7
  | 7, 2, 6 => 0x20c003c0b0282d001d3e0213d02c130280570200b08c060141c001c080640b15c050700070200f04c7b09c1d001c084f00204c0a0140070200f02c1301805049c080840b04c0a0141f71bc0c02c1301427001d3b00c0f02c0a0140070200f04c0a0153a001c080640f02c0a2880070640303c3802805001c0803c0b0147617c00700c0f02d3902805001c0803c2904c0a015387
  | 7, 2, 7 => 0x200f02c1302805505c0802c13014760700070201903ca302805001c0f02c1408c0a0140070200f5001302805001c0803c0b04c570340070200f02cb40282d001c6f03013028050740072a40b04c0a0141c07dc0f04c0a0141d10000700c0f0300b02805001c0803c0b4fc0a0140070200f1880a0145f001c0303c0b04c0a0142c70201903c0b02874001c080e01302805070007
  | 7, 2, 8 => 0xc4080640f0e00a015cef0640f02c0a01400702c0a0145f07040001c0803c2904c060143673b41903c0b02805001c0803c13028e10740070201903c0b02811001c0803c0b0287c17c0073400303c0b02805001d430200f0a4130280570200f02c0a1ec5f001c080900b04c0a0142270200f02c0a01542001ca903c0b04c0a24c1f70201903c0a014a4001cd303c4504c0a034007
  | 7, 2, 9 => 0x200f02caa01427001c31020ce03c0b028057020131880a0141c001c0803c0b04c7409c0070214802c1301805001c0803c0b0283329c0070202102c130280d001c0851c0b04c0a0140070200f5181302805001c0803c1504c060140070201903c1e0141d001c0803c0b04c0a5140070201902c060141c001c0803c0b5100a014007020181f40b02805001c081f40b0280517c227
  | 7, 2, 10 => 0x200f02c0a0154c001c0803c060145f0740070200b04c0a1f01c001c0802c130287b07000703c0b52c0a01440001c082f40f04c620280070201315c050741c001c0803c13028055280070640f02c1402805001c0802c1604c0601400734c0f1141302805001c081200204c0a13c0073400f02c1352405001c0803c0b04c5701400703c1404c0a014000d9c0803c13028e5074007
  | 7, 2, 11 => 0x200303c0b02835001c0802c130380507000734c0f0501302805001c0803c0b04c1e0d400703c0c02c2301427001c000c40303c0b0280560202102c1302805001c0803c5804c0a0140070200f2a80a0141d001c0803c2908c0a0340070200f04c0a1d01d001c085340b04c0a0140070c40803c0b04c98015c0803c0b04c1109c0070201903c0b09805001c032f40f02c0a014007
  | 7, 2, 12 => 0x200f04c6202910001c0f03023028050740070215003c0b02805001c0802c230282d07000702013018050741c001c0803c0b53c0a0140070200f02c0a034a7001c085380b04c0a0140070200f02c130282d049c310200f3581302805703c0b0501301427001c1803c0b028051000070200f04c0a0441d001c080640f02c280140070200f0085d02805001c080600b0080a014007
  | 7, 2, 13 => 0x200f02cb401427001c0303c2902c0a0140070640303c0b07805001c0000c0f0e00a0140060e41903c0b02805001c083000f02c0509c0070200f5541302805001c0f05013028050740070c40f02c130280d101c0803c0b5500a0140070200f54c130280d001c0303c0b029100140070201903c290280d001c0802c13028055480070200f0e013028050b1c0802c135440a014007
  | 7, 2, 14 => 0x3c0b04c0a10c40001c0803c2904c0d09c00703c0b04c0a10440001c0802c1307805070007020c003c0a0141d001c0803c0b0b42717c0070200f054130282d001c080640b0282d0700070200f04c0a03557001c080640f02c060142c70200f02c2302805049c0803c840280517c0070200f0a4130282d0d9c0803c0b0280529c0070201903c2a02805001c0803c0b02805558007
  | 7, 2, 15 => 0x200f0282d17c1d001c6f0300b1a00a01400703c0b04c0a0155a001c0f02c68028051000070200f02c0a01559001c0802c1604c0a0b40070200b04c0a5601c001c0f2cc1404c0a0140070c40803c130287b075c0803cb40280507400703c0b04c060b440001c0800c0b0280507000703c2004c0a0140007dc311bc0c02c130280570200f02c130ec2d001c3103c0b04c0a014407
  | 7, 3, 0 => 0x200f02c1357405001c081f40b04c980142270200f0542302805001c035700f02c0a0140070200f02c1301849001c0802c130b4270700070201903c0b02833001c0803c6c04d390280070211904c0a0341c001c310201903c0b0780570200f02c133fc05001c080640f02c0a0141270200f56c1302805001c0803c2908c0a0143670208404c0a0141c001c081200204c06014007
  | 7, 3, 1 => 0x3c0b04c051d840001c080640f02c370140070201903c29028050d9c310200f02caa0280570c40803c0b04c0a1d1c0804c0a0b41d0700070c40803c0b0180517dc310200b04c570141c703c3804c0a01440001c8a03c0b04c0a0140070200b0582302805001c0803cb304c6201400703c0b08c0601440001c0803cbb02c0a0340070201903c0b0d427001c0303c0b02805000227
  | 7, 3, 2 => 0x201903c0b0ec05001c0820c0b04c0a0142270200f080130280d001c0803d6104c0a0140070200f2ec0b02805001c080640f0e01e0140070201902c0201805001c0f02d60028051000070201903c1502805001c0802c23014270700070215f0081302805001c0803c8c04c8e0140070200f02c0a0155e001c080640f028350740070200f1b00a0145f001c0803c0b04c0509c127
  | 7, 3, 3 => 0x3c131880a01440001c3103c0c02c230280570201902c3d02805001c310200b04c060141c70200f04c0a0141d049c080640b0580a0140070200f02c0a0145e001cc000c0f02c0a0140070200f008130284f001c0802c0a0341c3040070640f02c0601440001c0803c4504c060340070c40803c0b04c0a045c0803c0b4a00a01400700c0f02c0a014000b1c0803c8404c0a440007
  | 7, 3, 4 => 0xc40f02c1404c0a015c080640b0142707000703c4504c0a014004e1c0f02c130287b1000070200f02c130184f001c0800c0f02c0a0142c70200f0a413014270d9c081b013028050700070200f2300a0145f001c0803c0b04c1e0142c70200f04d070141d001c080640b0f80a01400702023028050741c001c080640f02c0a0b42c70200f02c130fc0d001c0803c0204c0a140007
  | 7, 3, 5 => 0x200b0581301427001c0803c130dc0507400703c0b04c0e01440001c081200204c0a0b40070200b3480a0141c001c0803c0b04c061400070000303c0b07805001808008130280559400703c0b04c0a0156458dc7d02c13028051002270201903c0b02842001c0803d62028050740070200f02c06014df001c0803c1504c0509c0070200f0801302805001c0f02c130287c100007
  | 7, 3, 6 => 0x201604c0a0141d001c0803c8c04c0a24c00703c0b08c0a0b440001c0f04c060141d1000070200f5a81302805001c310200f02cb40280570200f04c3b0141d001c0803c0b5a40a0140070200f02c1302968001c0803c0509c5f0740070208c04c0a0141c001c0803d6702c0a0140070200f02c8e0145f001c0803c0b04d660140070c4083000f02c0a015c080640a0141d070007
  | 7, 3, 7 => 0x200f0e00a014000b1c0803c130280555d6e70200b04c0a0d41c001c0804c0509c1d07000702caa0280507040001c0802c13238050700070200b0280d17c1c001d6d00c0f02c0a0140070200f008130180d001c081200208c0a0140070c40803c2904c0a035d6c00c0f02c0a0140070c40803c0b0282d17dc08120bb0080a01400703c0b04d6b02805001c1900c0f02c0a0d4007
  | 7, 3, 8 => 0x200f0a41302843001c310200b04c0a0b41c75c40f02c1302805001c0f02c130780510000734c0f1141301805001c0803c6b04c0a0140070200f04c0a0141d001c085c00f02c0a0140070640f02c0a0b440001c0802c0a0156f0700070200f2fc0a0141d001c0803c0b04c0a0146a70200f02c1323893001c0003c1404c0a03400600c0f02c0a0141c001c0803c1604c0a034007
  | 7, 3, 9 => 0x200f114230280d001c1900c0b028050700070200b028e20141c001c0803c0b0289317c00703c8404c0a01440001c0803c0b0282d37c00703c0b04c0a01432001c080640f02c0a1240070201903c0b014270b1c0803c5d028050740070202102c1301805001d720200f54c130280570c4080640f02c0a0d5c08120190080a0140070200f02c131382d001c0303c0b02805100007
  | 7, 3, 10 => 0x200f02c1312427001c0802c13028930700070201903c3802835001c0f04c0a0b41d1000070217503c0b02805001c0803d7404c0a0140070200f02c6802805049c081200204c0509c00700c0f02c130280d001c0f5cc0b04c0a0140070201903c0a0141d0b1c0803c0b52c0a01400703c0b0501303805001c080600f02c0a0340070c40802c2302805071c0f02c130b427100007
  | 7, 3, 11 => 0x200f04c0a1241d001c0803c0b04c0a0d42c70201903c0b13805001c310200f02c0509c5f703d7a02c1302805001c310200f054130280570200f02c1302979001c0803c0b04c0a5e00070c4080640b02805071c0803c0b0180529c0070c40803c0b04c37015c0f02c23014271000070201903c450280d001c081f40b2d00a0142275dc0f1141302805001c0803d7604c0a034007
  | 7, 3, 12 => 0x3c6c04c0a01440001c0000c0f02c0a0d40060200b0581313405001cd303c4504c0a0b40070200f02c13028c7001c310200b058130280570200f0546802805001c0f08c0a0141d1000070201903c0b0284f001c0803c0b04c570b40070200f0a4130380d001c0803c0b5ec0a0140070c40f02c1301805101c0303c0b1140a0140070200f27c130280d001c310200f02c130ec057
  | 7, 3, 13 => 0x200f02c13028051cdc0f02cd20280510000700c7d03c0b02805001c5500c0f02c0a0140070202102c130282d001c700200f02c130280570c40802c1301427071c0f02c0a014c11000070200f008230280d001c0803c7a04c0a0340070640f02c0509c40001c0803c4504c0d09c0070201903c0b02850001c0803cbb0080a0340070c40803c0a0145f075c080840b2800a014007
  | 7, 3, 14 => 0x200f3600a0141d001cd303c4508c0a01400703c8c04c0a01440001c0803d7f04c0a0140070200f02c1313c27001c1903c0a0141d1000070200f02c2315c05001c0803c0b04c0a0157e70640303c0b028050b1c310200f02c130280570200f02d7d02805001c080640f02c530140072a00f02c1302805001c310200f02cbf0280570200f02c130297c001c080643802805070007
  | 7, 3, 15 => 0x200f04c0a13c1d001c080840b08c0a0140070c40803c0b1740a015ca903c0b04c0a0341f70200c02c1302805049c080640f0080a0340070200b04c0a0141c0b1c0803c0b04c0a60400700c0f02cde02805001c0803c13138050740070200f02c1314027001c0803c3804c0a0340070c40804c0a0141d071c0803c0b0142737c0070218002c1302805001c0803c0b08c06034007
  | 7, 4, 0 => 0x3c0b0280d17c40001c080640f02c570140070200f57c130280d001d870207d02c130280570200f04c0a1401d001c0000c0b0280507000600c0f6180b02805001c000201604c0a0340060200b15c05070c1001c0803cbb02c060140070200f02c1361405611c0803c0a014df0740070200f02c1360c05001c0802c13260050700070218202c1302805001c0803c0b04c0d1d8007
  | 7, 4, 1 => 0x200f27c13028050d9c310200f02c1362c0572a40f02c130280507dc084bc0f02c0a0142c7020210801302805001c086280b04c060140070200b6240a0141c001c080640f02c0603400734c1903c4502805001c0803c0b0282d29c0070200f02c1302805621c0f02c130283510000703c130142707440001c0303c0b02805000a5703c0b04c8e01440001c0303c0b0080a014007
  | 7, 4, 2 => 0x2c130280d07040001c6f0300b0280517c0070200b01805070c1001c0803d8c04c0a0140070202102c130fc05001c0803c0b5800a0140070200f0801301805001c080640f02c1e0d4007020190840b02805001c0803d3f028050740070200f0a413038050d9c080640f1600a014007020ad03c0b02805001c3103c0b04c0a0b44070300b08c0a01400089c0803c0204c0d09c007
  | 7, 4, 3 => 0x200b04c0a6441c001c0803c0b04c0a0147870201903c38028050b1c0803c0b04c056400070200b0581303805001c0803c0b04c0e03400703c8c1141302805001c310200f02c130284970200f63c1302805001c0303c0b028050001f734c0f1141301427001c0803c13028056380070200f04c0a6340d001c0803c0a1ec5f0740070207d02c130280d089c310204800813028057
  | 7, 4, 4 => 0x3c0b04c0a24c40001c0803d9404c0a014007020130287b0741c001c081f40b04c0a01422703c8c0501302805001d080300b04c0a01400702c130280507040001c0803c130180d0740070200f02c1302993001c0803c0b04c0a1ec0070202102c1301427001c0803c1315c050740070200f04c0a034ab001c310200f02d920280570200f02c1302879001c3103c0b08c0a014407
  | 7, 4, 5 => 0xc40803c0b3600a015c080ac0f02c0a0140070000303c0b028050b18310640f02c0a0144070c40803c4504c0a035c0803c13028056580070200f2ec0b0282d001c080640b078050700070200b15ce20141c001c0803c0b028050c80070200f6183802805001c0802c13028051680070202104c0a0141d001c0803d9502c0a0140070201903c0b0285b001c0802c570145f070007
  | 7, 4, 6 => 0xc40803c0b0280537dc0866c0f02c0a0140070200b04c0a1d01c001c0803c0b04c056680070c40803c0b04c0a13dc0802c060145f0700070200f02c0509ca7001c0800c0f02c0a0340070200f6641302805001c6f02c130280511c0070200f080a002805001c0803c0b04c1e0340070200b04c0a01598089c310200f02c131380570f00f02c2302805001c0f114130280565c007
  | 7, 4, 7 => 0x200b04c0a0159e001c1903c38028051000070648a03c0b02805001c0803c0a0141d29c0070200f04c0a0159d001c0f02c140280517c0070c40f02c1301427101c0802c0a0b41c3040070c40803c0b04c0a141c0802c0a0141c6700070200f080130282d001c0803c4504c0a10c0070201803c0b02809001c0f02c23028053dc0070200f02c0a0d4000b1c0802caa02805070007
  | 7, 4, 8 => 0x200f464130280d001c0b050130280507000703c0b04c0a014400b1c0803c842fc0a0140070200f0802302805001c0803da204c0a0140076840f04c0a01536001c3103c13028050744070200f02c1302958001c0c02c230280507000703c0b04c0a68040001c0803c0b04c0a0159f70200303c0b02805001c4800c0f02c0a0140070200b04c0a0441c001c0803c0b04c3f0b4007
  | 7, 4, 9 => 0xc0f02c0a014000d9c000200f0e00a0142c60200f0a40a0345f001c0803c6c04c370140070200f02c1369c05001c0803c0b6980a01400700c0f02c1301805001c0803da504c0a0140070200f2800a0141d001c0803c0b08c0d09c0070201803c0b01805001c08065a402c0a01400703c0b04c9801440001c310200f008130280d70200f04c0a015a3001c0303c0b6140a014007
  | 7, 4, 10 => 0x208603c0b04c0a015c080840b04c0a1040070200f080130fc05001c0803cbb02c0509c0070200b2d00a0141c001c0803c230280d0740070201903c2002805001c0f02c13028051940070c40803c0b04c06035c3134c0f1141302805703c0b08c0a01447001c0f350130280d100007020c002c0a0141c001c310200f02c1315c0576a00803c0b04c0a015c080640f02c1e0142c7
  | 7, 4, 11 => 0x200f02c1301841001cd003c0b04dae0140070200f2ec0a0141d001c0803c0b04c0a6b400700c0f02c0a014a7001c0803c0b04dac01400703cd404c0a015ab001c0803c0a014610740070c40803c0b04c0a6a9c080a4130280d07000734c0303c0b02805001c080640f02c3f0140070200b0282d17c1c001c310202102c130280570201903c0b03427001c0803c0b04c0a441a97
  | 7, 4, 12 => 0x200f02c1302805225c0802c13028056ddb670c40803d5304c0a035c0803c0b04c0e1400070200f02c0a0145f049db56d00f02c130280576cc0f02c2302805001c0c02c13028056c80070200b01427070c1001c0803c8c04c0a0340070201903c0a0341d001c0803c2004c0509c0070200f02c13029b1001c0803c0b028056c000703c0b04c0a014f6001c0802daf02805070007
  | 7, 4, 13 => 0x8028050741c3040070200f02c0a0147329dc0802c1340c050700070200b04c06015b8001ce900c0f02c0a0140070201902c0a0d41c001c310200f5541302805700c0f02c0a0141d001c0f04c0a1ec1d100007
  | 8, 0, 0 => 0x803c0b11413028050020000207d03c0b04c0a034008000d303c0b04c0a014400020000200f02c1302805001a980000803dbc02c13028050020000200f02c13028056ec008000d00200f02c130282d0020000200f0a40b04c060140080000803c0b04dba028050020000200b04c0a6e405070008000000200f2301302805001c000212f0640f02c0a0140080000803c0b08d39028050020000200f02c1302805590008000000201903c0a0141d001c000200f0300b04c0a0b4008
  | 8, 0, 1 => 0x802cc904c0a0141c0020000207d03c0b04c0a014008000000c40803c0b04c0a0b5c0003c0b04c0a0141d1000080000803c0b04d49028050020000200f02cde04c0a0340080000803c0b04c0a015360020000200f02c1404c0a014008000d00200f02c23028050020000201903c0b4e40a014008000000200f04c0509c1d001c000000f02caa02805100007000000200f02c1323805001c000000803c0b0280d17c0070000803c0c02c23028050020003400803c0b04d39014008
  | 8, 0, 2 => 0xf2cc0b04c0a014400020006f80803c0b04c0a014008000082f40f02c23028050020000001900c0f02c0a014007000d00201903c0b028050020000200f02c0204c0a034008000000200b04c0a0341c001c0034c0803c0b04c0a1d00080000803d8602c130280d0020000201903c0c02c0a0140080000803dbd02c13028050020000201903c0b04c0a0142c80000803c0b04c060140008a0000200b04c0a0141c3ec008000e903c0b04c0a014400020000200f02c130289b014008
  | 8, 0, 3 => 0x6f03c0c02c13028050020000200f02c1302805704008000000200f02c1302893001c002a40803c0b04c0a1040080000803c0b02910014610020000200f3680b0280517c0080000803c0c02c13014270020000200f02c0204c0a0140080000803c2902c130282d0020000000802c1302805070007000087000f02c13028050020000200f04d3902805074008001bf0200f02c130280500200034c0f02c4504c0a0140080000803c0b04c0a01598002000000310200f02c23028057
  | 8, 0, 4 => 0x802dc504c0a0141c0020000200f02c13028057100080000803c0b70c13028050020000200f02c13028056dc008000d00200f04c0a0141d002000020da02c13028050700080000803c2902c23028050020000200f02c1302805000128000000c4080640f02c0a015c000200f03013028050740080000803c0b08c0a440050020000200f02c130280500081800008064bd03c0b028050020000200f02c13028057080080000803c0b04c0a0340007e0000c4a90200f02c13028058
  | 8, 0, 5 => 0x82f40f04c0a0141d0020000200f02d5304c0a014008000080640f0a40b028050020005b00803c0b04c06014008000000201903c3802805001c000200f0a413028050003680000803c0b04c0a015c7002000000310200f02c13014277000080640f02c0a440050020000200f02c130282d000228000082f40f02c13014270020000200f02c1315c05070008000085700f02c130282d0020000200f02c1302805001c680001903c0b04c0a014400020000200f02c13028050001f8
  | 8, 0, 6 => 0x803c0b04c06014400020001bc0803c0b0280517c008000081200f02c130ec050020000200f02c130280555c008000d30200f0a413028050020000200f02c134400509c008000000200f02c13028050b1c000200f02c23028050002280000803c0b04c060141c0020004ac0803c0b04c0a014008000085700f02c23028050020007240803c0b04c0a014008000000c40803c1302805075c000200f02c132380a0140080000803d8602c13028490020000200f02c13029c8014008
  | 8, 0, 7 => 0x1080200f02c13028050020001bc0802c13028050700080000872c0f02c13028050020000211902c13028050700080000803c0b04d850280d00200003c0b32413028051000080000803c2904c0a0141d0020000200f02c137280a014008000080640f02c0a0140008a0000c40803c0b04d39028058000080655c03c0b028050020000200f04c0a4400507400800031021b403c0b04c0a0160000000000c0f02c0a014006000081200f02c130280d0020000200f0a40b04c0509c008
  | 8, 0, 8 => 0x803cb30a413028050020000201903c0b028050002c80000803c0b04c0509c0008a0000200f1140204c0a014008001b50200f02c13028050020000200f02c130280d000368000310200f0300b04c0a0160000200f7440b04c0a014008000087400f02c13028050020000200f02c1302805001cf80013e0c40803c0b04c0a0160000000f02c130280d1000070000803c0b04c0a015ce002000021cd03c0b04c0a014008000081200f02c13028050020000200f02c137300a014008
  | 8, 0, 9 => 0x802cf904c0a0141c00200074c310200f02c13028058000310200f4f40b04c0a0160000200f04c0a0141d0002280000803c0b04c0a0b41c0020000200f02c4504c060140080000803dd202c13028050020000200f02c1302805000368000000200f04c0a1ec1d001c000215c03c1302805074008000d30200f02c130280d0020000200f02c2004c0a014008000001bc0c02c1302805001c000000f02c13028051000070016c0200f02c130282d0020000c4d00200f02c13028058
  | 8, 0, 10 => 0xf02c1302805100f70020000200f7540b04c0a014008000000200f02c060145f001c000c40803c0b0280517c008000000200b04c570141c001c000200f02c23028050700080000803c0b04c0a0341d0020000200f02c130280529c0080000f3680b04c0a014400020000200f02c1302805750008000081f40f02c130180500200034c0803c0b04c0a0140080000803c134e462028050020000c4082f40f02c130280580000803c0b04c0a0b440002000000080640f02c1e014007
  | 8, 0, 11 => 0x803c0b04c0a014005ba0000c40802c1302805070008000080640f02c0a0141c0020000200f2cc0b04c0a034008000e90200f02cbf028050020000200f02c13028050740080016d0201903c0b028050020000c40803c0b04c0a4400580000803c0b37813018050020000213c03c0b04c0a0140080000803c0b08c0a014400020005b0080640f02c0a0140080000803dd802c13028050020000200f02c1302805001d78000000200f02caa02805001c000200f02c1302805758008
  | 8, 0, 12 => 0x803c0b114130282d0020000200f02c130f80a014008001da0200f02c13028050020000000f02c1404c0a0140070000803c0b04c3d028050020005b00803c0b04c0509c0080000803c0b05813028050020000201903c0b028051000080000803c0b04c0a0151d0020007640803c0b04c0a0140080000803c0b00813018050020000200f5200b04c0a0140080000003c0c02c2302805001c000000802c13018050700070000803d8602c13018050020000c40803c2902c13028058
  | 8, 0, 13 => 0x80640f02c130280d0020000207d03c0b04c0a0b40080000803c0b04c0509c400020000000803c0b2d00a0140070000803c0b04c0a015b20020000c4085700f02c130280580000803c0b04c060140007e0000200f2ec0b04c0a0140080000803c0b7741302805002000000083000f02c0a0140070016c0200f04c0a0141d0020000200f02ddc04c0a014008000081200f02c130284f0020000200f02c13014270700080000803c0b04c0a0140076e0000200f3100b04c0a014008
  | 8, 0, 14 => 0x803d8602c130282d00200077c0803c0b04c0a014008000080640f02c45028050020000207d03c0b08c0a0140080000803c0b5d813028050020000200f11413028050003680000803c0b77813028050020000200f02cde04c0a0b40080000803c1302805074400020000000803c2904c0a034007000000200f02c0a0b45f001c001bc0f02c13028051000080000803c0b11423028050020000200f04c0a0141d070008001720200f02c13028050020000c40803c0b04c0a014228
  | 8, 0, 15 => 0x200f02c1302805049c000200f2ec0b0080a014008000080647d03c0b028050020000200f02c13029b9014008000081200f00813028050020002a40803c0b0280517c0080000803c137840a0141d00200003c0b3e413028051000080000803c2902c130380500200034c0803c4504c0a0140080000802c1315c0a0141c0020000200f02c9f04c0a014008000000201903c0b02835001c007800803c0b04c0a0140080000803c0b008130282d0020000000802c130282d070007
  | 8, 1, 0 => 0x80300b04c0a0140008a0000200f02c3804c0a014008000000200f0a413028050d9c000207d03c0b04c0509c0080000803c4504c0a0141d0020002a40802c1302805070008000080640f02cde028050020000204803c0b04c060140080000803c0b04c0a0b40007e0000200f7880b04c0a0140080000803c0b04c0a014004e20000200f02c0208c0a0140080006f0200f02c13028110020000200f02c7a04c0a014008000000200b08c0a0141c001c000200f02c4504c0509c008
  | 8, 1, 1 => 0x310200f02c13028050720000207d03c1302805074008001430200f02c13028050020000000f02c13018051000070003103c0b04c0a014400020000200f02c23028050001f80000803c0b04c0a015e40020000200f02c13028053ec0080000803c130280507536002000021e303c0b04c0a014008000000200f02c0509c5f001c000201903c0b0080a014008000000200f0541302805001c00000080640b02805070007000080640f6180b028050020000c56c0200f02c13028058
  | 8, 1, 2 => 0x803cde04c0a0141d0020000200f02c0204c0509c008000000200b04c0509c1c001c000200f6180b04c0509c0080000803c0b04de7028050020000200f02c131880a014008000310200f02c13028051020007980803c0b04c0a014008000c80200f02c13028050020000000803c0a0145f0740070000803d5f02c13028050020007940803c0b04c0a0140080000803cb311413028050020000200f02c1301805000368000000200b0581302805001c000200f02cde04c0509c008
  | 8, 1, 3 => 0x802c1302805071180020000200f02c13014270001f8000080f00f02c13028050020000200f02c13028052ac008000081200f02c130282d0020000200f02c13028055940080000803c0b4e40a0145f00200003c0b04c0a014400016380000803c0204c0a0141d0020000200f02c130298d0140080000002013028050741c001c000200f6181302805074008000082b00f02c1302805002000020bd03c6c04c0a014008000d30200f02c13018050020000201903c0b028050001f8
  | 8, 1, 4 => 0x81200f02c23028050020000200f02c13028050010f80000803c13028050740007e0000200f70c13028050740080000803c0b04c0a015e90020001bc0803c0b04c0a0141280000803c0b04c0a014f70020000200b04d39028050700080000803c0b04d850282d0020000200f7a00b04c0a014008000000201903c0b028050b1c000200f02dc504c0a0140080000803c0c02c0a0145f002000020db03c0b04c0a014008000e90200f02c13018050020000200f02c1301805074008
  | 8, 1, 5 => 0x3c0b08c0a01440001c0034c0803c0b04c0a0b40080006f0200f05413028050020000c4081f40f02c13028058000d00200b04c0a0141c0020000200f02c236140a0140080000803c2102c13028050020000200c02c130280507000800000020480081302805001c000200f7a80b04c0a0140080000803c0b04c0a0b4000da0000c40803c0b11413028058000082f40f02c134e40a0020000000f02c130282d100007000d00200f02c0a0145f0020005dc0803c0b04c0a014008
  | 8, 1, 6 => 0x803c0b04c0a014470020000201903c0b6140a014008000310200f02cde04c0a0160002a40f02c13028051000080000803c130280555c1d0020003400803c0b04d85014008001ed0200f02c13028050020001bc0803c0b04c0a0340080000803c0b04c0a014007b2000000310200f02c0a0145f70000803deb02c13028050020000200f02c134e40a4400080000803c0b08c0a014000da0000200f02c8404c0a014008000082f40f02c0a0145f002000020480640f02c0a014008
  | 8, 1, 7 => 0x803c0b04c0a015ef0020000200f4640b04c0a014008000000c40802c1302805071c000c40803d8602c13028058000080640f02c0a014000da0000200f02c0a4400517c008001bf0c40803c0b04c0a0160000200f02c130282d074008000080640f02c13018050020000204803c0b04c0509c008000000640f02c0a01440001c000000803c4504c0a034007000d30200f02c2302805002000020bd02c1302805070008001ee0200f02c13028050020000200f02c13029ae014008
  | 8, 1, 8 => 0x80640f02c0a014a70020000200b04c0a440050700080000803c0b3e4130280d0020000200f02c23028050740080000003c0b04c0509c40001c00021b303c0b04c0a0140080000803cb302c130282d00200034c080640f02c0a0140080000f3500b04c0a014400020000000803c0b0280537c0070000803c0b7c413028050020000204803c13028050740080000803c2902c0a0145f0020000200f7c00b04c0a0140080006f0200f02c13028050020000c40803c0b00813028058
  | 8, 1, 9 => 0x803c0b0280517c0008a0000200f2300b04c0a014008000080640f02c0a0141d002000021f203c0b04c0a014008000d30200f02c13014270020000200f2cc0b08c0a014008000085700f02c0a0145f0020000200f04c0a0141d0003680000003c130280507440001c000200f2cc0b04d39014008000080a40b04c0a0141c0020000c40803c0b04c0a0141f80000803c136140a0141d0020000200f02c6c04c0a0140080000803c0b04c0509c000da0003a40803c0b08c0a014008
  | 8, 1, 10 => 0x85700b04c0a0141c0020000000803c0b04c060340070000034c0f1141302805001c0003c0b04d3902805100008000310200f02c130280d0020000201903c0b04c0a0b40080000803da402c130280500200034c0803c1302805074008000000200f02c1315c05001c00724310200f02c13028058000083f40f02c13028050020000200f02cc904c06014008000310200f02d5304c0a0160007cc0803c0b04c0a014008000000200f008130280d001c003a4080640f02c0a014008
  | 8, 1, 11 => 0xd003c0b04c0a014400020000200f04c0a0141d0016e8000e90200f04c0a0141d002000021f503c0b04c0a014008000310200f02c13028050020000200f02c130280565c0080000f0300b04c0a014400020000200f02c13028057d00080000803c0b02805070c1002000000080840b04c0a014007000e90200f02c13014270020000200f02c13014270740080000802c13028050700008a0000200303c0b04c0a014008000080640f2cc0b028050020000200f6280b04c0a014008
  | 8, 1, 12 => 0xc40f02c1302805101c000200f7e00b04c0a0140080000803c0b04c0a0140058e0002a40f02c13028050001f8000bd03c0b04c0a014400020000c40803c0b04d850280580000803cda02c13018050020000000803c0b0280529c007001b50c40803c0b04c0a0160007dc0803c0b04c0a0140080000803cb304c0a0141d0020006840803c0b04c0a0140080000803c0b04c0a1ec050020001bc0803c0b04c4e014008000310204803c0b04c0a0160000200f02c137d80a014008
  | 8, 1, 13 => 0x844c0f02c13028050020000207d02c13028050002280000f0a40b04c0a014400020000000803c0b08c0a034007000080640f04c0a0141d0020000200f02c0a0145f1000080003134c0803c0b04c0a0160005b00802c13028050700080000f02c1302910014400020000200f02c1302805001f98000a90200f02c130280507e0000200f02c0a0145f070008000080640f02c13014270020000200b04c0a0141c001b68000310200f02c13028050da0000200f02cba04c0a014008
  | 8, 1, 14 => 0x802c0204c0a0140008a0000200f02c1302805001fa8000a90200f02c13028050020003440802c13028050700080006f0200f02c1301805002000000080640f02c0a0340070000f02caa04c0a014400020000c4e90200f02c13028058000310200f02c13028050760000200b04c0a0141c100008000000200f2ec0b02805001c000201903c0b3240a014008000a90200f02c130280d002000020c003c0c02c0a014008000080640f02c38028050020000200f02c1315c0a014008
  | 8, 1, 15 => 0x803c0b04c0a015fc0020000640303c0b04c0a014008000000200f02c1303427001c000200f02dfb04c0a0140080000803cda02c23028050020000200f02c450280517c008000000201903c0b02805001c000c40803cb302c130280580000803cb302c13028430020000000802c0a0141c3040070000803c0b32413014270020000200f02c13028053340080000f02c13028051000008a0000000803c2004c0a0140070000803c0b33013028050020005700f02c1302805100008
  | 8, 2, 0 => 0x803c8c04c0a0140007e0000c4080640f02c130280580000803c0b04c0a015b8002000020db0640f02c0a014008000080640f3680b028050020003e00f02c13028051000080000802c4504c0a0141c0020000200f02cd504c0a0140080000f0a40b0501302805002000021fd03c0b04c0a014008000081f40f02c0a0145f0020000200f3500b04c0a014008000000200f04c0a0341d001c005c8310200f02c130280580000803c2402c13028050020000200f3241302805074008
  | 8, 2, 1 => 0x803c0b04c8e0140007e0000200b3781302805070008000086d00f02c13028050020000200f04c0a0141d2ac0080000803c0b04c0a014c50020000200f02c13028054600080000803c0b0080a0145f0020000200f02c137f80a014008000000200b0280517c1c001c000200f3680b04c0509c0080006f0200f02c130282d002000020ac03c1302805074008000081f40b04c0a0141c0020000212f03c0b04c0a0140080000803c0b04c0a1ec1d0020000000803c1302805074007
  | 8, 2, 2 => 0x803c0c02c1302805002000020bd03c0b04c37014008000081f40f02c130280508a0000200f02cb4028050002280000803c0b0280517c0007e0004f80803c0b04c0a0140080000f02c1302805070400020000200b0081302805070008000086180b04c0a0141c0020003400803c0b04c0a0340080006f0200f02c23028050020000201903c3804c0a0140080016c03c0b04c0a014400020000200f36813028050740080000803c0c02c130280d0020000c40803c0b04c06014008
  | 8, 2, 3 => 0x803c0b04c0a24c0007e0000200f02c1302805002018000e90200f210130280500200803c0b00813028050001f90000802c13028050700007e000000310200f02c130280d7000083d40f02c13028050020000200b04c0a015b7070008000310200f02cc904c0a0160000000303c0b04c0a0140070006f0201903c0b028050020008000803c0b04c0a014008000000201803c0b02805001c0003c0b04c0a014406ac008000087fc0f02c13028050020000200f02cf904c0a0b4008
  | 8, 2, 4 => 0x803c2902c130280d0020001bc0803c1302805074008000080640f02cf90280500200003c0b04dba028051000080000803c0b04c0a014f40020000200f02caa028051000080000f02c1302805590400020000000803c0b04c060b4007000310200f02c130282d002000000310200f02c130280570006f0200f02c13014270020000200f02c1302893014008001d30200f02c13028050020000200f8080b04c0a014008000081f40f02c13260050020000200f4f40b04c0a014008
  | 8, 2, 5 => 0x80640f02c13078050020002a4080840b04c0a014008000000200f0e01302805001c000c40803cda02c13028058000000200f02c2301805001c000c40803c0b08c0a0140080000803c0b04c0a80c050020000204803c0b0280517c008001870200f02c1302805002000020fd0640f02c0a0140080000f02c4504c0a0144000200034c0803c0b3480a0140080000803c0b04c0a0141f08a0000200f39c0b04c0a0140080000820c0f02c13028050020000202902c1604c0a014008
  | 8, 2, 6 => 0x201903c0b01805001c000c4080640f02c0a0140080000803cf904c0a0141d0020000200f02c130280d0002280000003c0b0280517c40001c000200f0a40b1740a014008000081200b04c0a0141c0020000215c03c0b04c0a0340080000803c0b6140a0145f0020001f40f02c1302805100008000a90200f02c13018050020008100803c0b04c0a014008000000200f02c1301476001c00000a903c0b04c0a0141f7000080640303c0b028050020000200f0a40b04c0a014008
  | 8, 2, 7 => 0x207d02c1302805089c0003c0b0081302805100008000d30200f02c0a0145f0020000200f8140b04c0a0140080000002c130280507040001c0003d8602c13028051000080000803c0b04c0a0140008a0000000803c0b04c0a1f00070000803c0b04c0a0149c0020000000803c0b04c0a1ec0070000802c136140a0141c0020003400803c0b3600a0140080000f02cde04c0a014400020000000803c131880a0140070000803c0b2a813028050020000200f02c0a0145f000368
  | 8, 2, 8 => 0xe90200f02c0a0145f002000020c003c0b04c0a0140080000803c0b0280517c1d0020000200f02c13028050002c8000311bc0803c0b04c0a0160002a40803c0b2800a014008000d30200b04c0a0141c0020000000803c0b08c0a0b4007000000200f04c060141d001c000200f02c1302805001848000310200f04c0a0141d0020000200f02c1504c0a0140080000803c2902c13028050da0000c40803c0b04c0509c0080000802c1302805070000da0000200f02c1302805002068
  | 8, 2, 9 => 0x16c0200f02c130280d00200003c0b04c0a720051000080000844c1903c0b028050020003a40802c13028050700080000803cb302c0a0145f0020000200b04c0a0141d070008000000201903c0b0282d001c000200f2340b04c0a014008001a10200f04c0a0141d0020000200f81c0b04c0a0140080000803c130287b0141d0020002a40803c0b04c0a0b40080006f0200f02c68028050020000200f02cb404c0a014008000083e00f02c130280500200003c0b04c0a014400001f8
  | 8, 2, 10 => 0xa90201903c0b028050020005b40803c0b04c0a0140080000803c0b04c0a034400020002a40803c2004c0a0140080000803c2902c13028500020000200f8200b04c0a014008000082cc0b04c0a0141c0020000201903c0b04c0a0d4008000000200f02c130b427001c000200f0300b04c060140080000803c0b04c0a0341c0020000c40803c0b3e413028058000000200f2101302805001c000200f02c1302805001b68000a90200f02c23028050020000000800c0f02c0a014007
  | 8, 2, 11 => 0xa90200f02c1301427002000000310200f02c130180570000803c0b4801302805002000020bd03c0b04c060140080006f0200c02c13028050020000200f02c13028051000080004803c0b04c0a014400020000000803c0b08c0509c0070000803c0b04c0a015ab0020000204802c0204c0a014008000088240f02c13028050020003a40803c0b04c0a4400080000803c0b04c0a0141c0020002a40803c0b04c3f014008000000200f04c0a0b41d001c0003c0b11413028050001f8
  | 8, 2, 12 => 0x803c0b114130280d0020000200f02c13019100140080000803c0b04de10280500200003c0b04c0a014400003680000803c2900813028050020002a40803c13028050740080000803c0b04c0a82c05002000000080640f02c0509c0070020a0200f02c13028050020000000803c6c04c0a0140070000f02c136140a014400020000201902c1302805070008000d10200f02c13028050020000000803c2302805074007
  | 9, 0, 0 => 0x200f2cc0b04c0a0140083a40803c0b04c0a0140080200f02c130280507400834c0803c0b04c0a0140080200f02c13028050003680000f02c13028051000070200f02c136140a0140080204803c0b04c0a0140080200f02c13028050001f80200f02c0204c0a0140080000802c13028050700070200f6180b04c0a0140080200f02cde04c0a0140080000803c0b0280517c0070207d03c0b04c0a0140080200f02c4504c0a014008
  | 9, 0, 1 => 0x200f02c134e40a0140080000803c13028050740070000803c0b04c0509c007000080640f02c0a0140072a40803c0b04c0a0140080000803c0b08c0a0140070000803c0b04c0a0b40070000803c0b04c060140070c40803c0b04c0a0140080200f02cf904c0a0140081bc0803c0b04c0a0140080200f3680b04c0a0140080000803c0b04c0a0140070000803c0b04c0a0340070200f02cc904c0a0140080201903c0b04c0a014008
  | 9, 0, 2 => 0x200f02c13028051000080200f02c13028050700085b00803c0b04c0a0140080200f02c13028050002280215c03c0b04c0a0140080200f0a40b04c0a0140080200f02c1302910014008000310200f02c13028057020bd03c0b04c0a0140083400803c0b04c0a0140080200f0300b04c0a014008
  | 10, 0, 0 => 0x803c0b04c0a014007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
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
  | 0, 0 => 0xfc0000003f0003e003ffc000000000000000f1e00003cf3ccccc039ccd7280cd981bdb3ceb0000ffff0000000000000000000000000000003fffffe0fc00000000fc0000003f00000003ffc0cc000000cd4000f1e01b03ffffffffffffffffc0000000000000
  | 0, 1 => 0xffff00003ffffc0003fffcf0f00000f1bcc000039c03cf02cc000000cd400000001b033cc30000000000003ffffc00000000ff00fc00ffc03f0003ff03ffc3f0f00000f1bcc0f1e39ce3cf3e0000039c000000cd9800db3ce8ffff000000003ffffffffc0000
  | 0, 2 => 0x3ffe03e0fc00000000ffff00003f00000003ffc0ff00fc0000003f0003ff03ffc0ffff000000003f0003ff0000000000e3e0fe3f38fe03e0fff033ffffffff000000000000000000cccc039c000000cd981bdb3ce80000000000003f0003e0000000
  | 0, 3 => 0xffff000000000000000000000000000000f03c00f1e380e3cf3e00ff03ff003fc0fffc00fc003cffff0000ffffc00003fffc0003cc000000cd400000001b03ffc3fcf00000fdfcc000001b03ffc30000fffffe3f3fffffe0ffffff0000ffff00003fffffe0fffffc
  | 0, 4 => 0xf0fffff0e433f0e1c631c30c1f0f00000f03c00f1e39ce3cf3ecc000000cd4000cd981bdb3cc3ffff000000003ffffc0000000000000000000038fe03e0fc00000000ffff0000000000000000000000ffff00003ffffc00000000ff00fc00ffc03f0003ff000000
  | 0, 5 => 0xf0000000f1bcc000039c03cf3eff00fc00ffc03f0003ff03ffc33333fc63328d7f3267e424c3140000fffffe3f000000000000000000fffffe3f3fffffe0fc0000ff00fc00fe003f0003ff03ffc3ffffffffffffff0003ff03ffc3ffff0000f1fcc0f1e39fe3cf3e
  | 0, 6 => 0xc0c00000c13080f1e018c3cf3eff00fc00ffc0000000000000000000039ccc3200cd9800db3cebff0003ff003fff0003ff00003cffff039ccdf2c0cd981fdb3cebffffffffffffc000001f03ffff0000000000003fffffffffffffcccc0000cd400000001b033cc3
  | 0, 7 => 0xf0f00000f1bcc0f1e39ce000000000039c000000fdf80003fffc0000ffff000038fe000003f030cccc000000003ffffc1bd80000f0000000f18000f1e39c03cf3ecccc039ccd7280cd9800d80000ff00000000003ffffffffc00000000fc00fe003f0003e003ffc3
  | 0, 8 => 0xffffffffffffc00003ffffffff0000ffff000038fe03e0fc0000ff00000000003f0003ff000000f0000000f1800000039c03cf02ccc00000cd7080c1801bc33cebcccc039ccd7280cd9800db3cebcccc039ccd7280cd981bd800000000ffffffffc000000003ffff
  | 0, 9 => 0xcc00039ccd4000cd981b033cebf0f00000000000f1e39ce3cf3c0000000000000000000003cf0000000000cc0000000000033cc3ffff03ff01ffc0fffc1ffc003c0000ffff0000000003fffc0003cc000380cd7200cc001bdb3ce3ff00ffffffc03fffffff03ffff
  | 0, 10 => 0xffff0000ffffc0f1e3ffffcf3f00ff03ff003fff0003ff03ffc3ff00fc00ffc03fffffffffffc30000000000003f0003e0000000c0c00000f13c80f1e398e3cf3e00000000fe3f00f1e3e0ffcf3f0000fc00fe003f0003e003ffc3cccc039ccd728000001b033cc3
  | 0, 11 => 0xffff1c1f01c0c701fc1f000fccffff0000ffffc000001f0000030000e3e0fe3f380003e003f0030000fffffffffffffffffc0000c0c0039ccd3280cd9818db3cebffff0000ffffc0fffffffc003ff0f00000f1bcc0f1e39ce3cf3ef000fc00ff803f0003fc03ffc3
  | 0, 12 => 0x39ccc3200cd9800db3cebffffffff0000000003fffffffc0000ffffffffc0fffc00ffffffcccc039ccd7280cd981bdb3ceb0000fc00fe003fffffe0ffffc3fc000000fdc00000039f03ffc30000e3e0fe3f00cc0000db3023ffff0000cd400000001b033cc3
  | 0, 13 => 0xffffffff00003ffffffffffffcf0f00000f1bcc0f1e380e3cf3ef0f00000f1bcc000000003cf00cc00fc00cd403f00001b03ffc3ff00fc00ffc03f0003e003ffc3ff00ffffffff0000000000000000000000000000f1e380e3cf3c0000e3e0000038fe03e0fff030
  | 0, 14 => 0xffff00003f0000000000000000ffff00003f0e1c000030c0ff00fc00ffc03f0003e0000000cccc0000cd4000cd981bdb3cc3ffffffffffffc000001f000000ffff000001c0c0f1e01f03cf3c00000000fffffffffc00000003ffff000001c0ffffffffffffff
  | 0, 15 => 0xf0f00000f1bcc000039c00000033ffffff32bfff0e1fe4fc0000fffffffffffffffffc0003fffc3300fc0032803f0003e400c300ccff03ffcd7fc0fffc1bff3cffffffffffffffff00000003ffc00000fc63320d3f3267e024c314ccccffffff7f80000000000000
  | 1, 0 => 0xff00fc00ffc000fffc00fc003c0000000000003fffffe0ffffff0000fffffe3f3f0003e003ffc3ff000000cd403f0003ff033cc3ffffffff00003ffffc0003fffccccc039ccc3200cd981bdb3cebfff0fc00fffcc0000000000000f0f00000f1bcc0f1e380e00000
  | 1, 1 => 0xff0003ffffc000ffffff00003fffff0000f1bcc0f1e39ce3cf3e0000fc0000003ff1e00003fffcfffffc00ffc03f0003ff03ffc30000ffff00003ffffc0003fffcffff000000003fffffe0fc0000f0f0ffffffbfc0000000000000cc000000cd403f0003fb033cc3
  | 1, 2 => 0xffff000000000000000003ffffcccc0000cd4000fdf81bdbfffffffffffffe3f00000000000000fffffc00ffc0ff0003ff03ffc3ffff039ccd7280cd981bdb3cebfcf00000fdfcc0f1e01b03ffff0000fffffe3f3ffe03e0fffff3000000000000380003e0000000
  | 1, 3 => 0xffffffffffffff0003ff000000f0000000f1bc00f1e39ce3cf3e0000ffff0e033f0e1c601c30c1ffff0000000000cd981bd800000000ffff000000f1e00003cf3c00fffc00ffc000fffc00ffffc300fffc00003fff000000ffffc0f0f00000f1bcc0f1e00003cf3c
  | 1, 4 => 0xffff000001c0c000001f000000ffffffffffffffffffe0fc000000000000000000000000000000000003ff003f00fffc00fc003ccc00fc00ff403f0003fb03ffc3cc00039ccd7200cd981bdb3cebffff0000fffffffffc0003fffc0000e3e0fe3f38fe03e0fc0000
  | 1, 5 => 0x3ffffff023ffffffc60fc003ccc00000000000000001b033cc00000fffffe3f3fffffe0fff03300ffffff003ffffffc00fffffc000003ff000000fffc0000003c0000fffffffff8fe03e0fffffffffffffffffffffffffffc0000ffff000001c0fffffffffc0000
  | 1, 6 => 0xf0fffff00003f0e1c631c30c0fff00000fffcc0f1e3ffe3cf3f00000000ffffffffffffffffff0000fffffe3f38fe03e0fff033fff0fc00fffcfff1e3ffe3ffffffff001f01c0c001fc1f00000cffff1c1f01c0c001981b000cc8ff000000cd400000001b033cc3
  | 1, 7 => 0x380cc3238fe03e0ff3023ffffffffffffc0000000000003ccccffffcd72bffffc1bdbffff00000000000000f1e00003cf3c0000ffe0fe3f3ffe03e0fffff3ff000000f1803f0003ff03cf023300fc60328d3f3203e424c310f0f00000f1bcc0f1e39ce3ffff
  | 1, 8 => 0xccff03ffcd7fc0cd981bdb3ceb00f00000003cc0f1e000e3cf3cffff03ffffffc0fffffffc003ffffffffffffffffffc00000000fffffc00ffffff0003ff03ffc3ffff1c1f01c0c701fc1f00000000000000fe3f000003e0fc00030000e3e0fe3f3fffffe0fff033
  | 1, 9 => 0xf0f00000f1bcfffffffcffcf3e0000e3e0fe3f3fffffe0ffffff00000000000000fffc00fc003cff00e000fe003f0003ff03f003ffff000000003fffffff0000000000ffe0fe3f3fffffe0fffff3cccce3fcff7fb8ff9bfbfffcfb0000ffffffffffffffffffffff
  | 1, 10 => 0xcc000000cd4000cd981bdb3cebcc000000cd403f0003ff03ffc3ff00fc00ffc03f00000003ffc0ff00ffffffffff0003ff03fffffffffc00ffc03fffffffffffc30000e000fe0038fe03e0fff003ffff0000fffffffffffffc0003ffff0000f1bcffffffffffcf3e
  | 1, 11 => 0xffff000000000701fc1f000000fffffffffffff8fe03e0fff03300ff03ffffffc0fffc00fc003ffc00e000ffc0380003ff03ffc3f0f0ffffffbffffffffcffffffffccff9cfff2bfcd9bffdbffeb0000ffff00003ffe000003fff000000000f03c38fe03e0ffc032
  | 1, 12 => 0xe3e000003ffffc0003f0303333fc63328d7f0003e400c300ccff039ccd7280fffc1bff3ceb3333fc0032803f3267e424c300ffff039cfdfec0cd981bdb3ceb00000000fe3f00f003e0ffc033cccc03ffcd7280fffc1bdb3cff0000000000003ffe03e0fc0000
  | 1, 13 => 0xcccc000000003ffffffbfc0000ffff1c1f00000701fc1f000fccf0f0000000003ffffffcfc00000000fffffe3f38ffe3e0ffff3f00ffffff32bfc0fffc00fcc33cf0f00000f1bcc0f1e3ffffcf3fffff039ccd72bfffffffff3ceb00000380cc3200cc0000db3023
  | 1, 14 => 0xffff00000000000003fffc0000fffffe3f0000000003ffffff00000000003fffffff00000000ffffffffffc0fffc00ffffffcccc039ccd7280fffc1bff3cff0000ffffffffffffffe0fffffffff00000f1bcc0f1e39ce3cf3eff00fc00ffffff0003ff03ffc3
  | 1, 15 => 0xffff0000ffffc0f1e39ce3cf3e0000fc63328d7f3267e424c314ccccffffff7fbffffffbffffff0000fc00ffc03f0003ff03ffc3ffff00000000000003fffc00000000ffff00003ffffc00033ce8f0f0e3e0ffbff8ffe3fcffff3f0000fffffffffffffc0003ffff
  | 2, 0 => 0xf0ff0000f1bcc0ffff9cffcf3e0f00ffff0e403f0e1c630030c10000e3fcfe3f38fffbe0ffffffffff1c1f01c0c000001f000fccffff0000f1bcc0f1e3ffffcf3e0000ffff00003ffffc0003f030fffffc00fffcff0003ff03ffc3000003ff003fc0fffc00fc003c
  | 2, 1 => 0xfcfc039cfdfec0000000000000ffff039cfdfec00000000000000000e000fe00380003e003f0030000fffffe3f3ffe1fe0fff0f3ff00fc00ffc00000039f03ffc30000fffffe3f38ff9be0fffcfb0000ffff00003ffffc0003cf3cffffffff00003ffffffffc0000
  | 2, 2 => 0xf1bcc0f1e00003cf3e0000fffffe7f38fe03e0fff0f3ff03fc63ffc13f0207ff07ffc30000039c00003ffffc0003fffcff00ffffffff3fffffffffffffffff000000003ff1e3ffe00000ffcc039ccd7280cd981bdb3cebffffffffffffc0cd981bdb3ceb
  | 2, 3 => 0xe3e0fe3f38fe03e0fff033ff00fc00ffc03f00001b03ffc30000000000000000000003ffff0000ffff00003ffffc0003ffc0ff33fc00ffcd7f0003ff27ffc3f0f00000f1bcc0ffff9cffcf3efffffc00ffffff0003ffffffc3ff000000ffc0000003ff000003
  | 2, 4 => 0xf1e000000000ccff039ccd7fc0cd981bff3cebffff1c1f01c0c700001f000fc0cc000000cd400000001b00000000cc03ff003280fffc00d8003cffff0000ffffc00003ff000003f0ff0000f1bfc0f1e39cffcf3ef000fc00f1803f00039c03ffc2
  | 2, 5 => 0xffffffffffffffffffe0ffffff0000e3e0fe3f3ffe03e0fff0330f0fffff0e433f0e1c000030c0ffff000000003ffffc1bd80000fffffc0000003fffffffffffc03333fc6300003f3267e424c31400ff03ff003fc0fffc00ffffff0000fffffffff8fe03e0fff033
  | 2, 6 => 0xf03c3fffffe0ffcf3e00ff0000000000fffc00fc000000000380cc3200cc0000db3ce3fc00fc00fdc03f00039f03ffc30f0fffff0e433f0000630030c10000e3fffe3ff8fe03e0fff03f0000fc0000003ffe03e0ffffc00c0cffff0c423f0e1c031830c1
  | 2, 7 => 0xe3fffe3f38ffffe0fff03f0000ffff00003fffffffffffff0000000000003ffffc0003fffcff00ffff00003fffffff03fffccccc039ccd72bffffffbff3cebffff03ff003fc0fffc00fc003cfcfc039cfdfec0fdfb9ffbfffffffffc00ffc000000000000000
  | 2, 8 => 0xffff00003ffffc00fffffcff000000fdc03f0003ff03ffc3ccff039fcd72c0cdfc1bdb3cef0000e3e0fe3f38ffffe0fff03f00ff03ff003fffffffffffffffffff00000180c701fc1f000f0cffffffffcd7280000000000000ff00fc63ffcd7f0003ff03ffd7
  | 2, 9 => 0xe3e0fffff8fe03e0fff0330000ffff00003ffffc0003ffff0000ffff00003fcd980003ffe8ffff1c0001c00701fc1f000fc00000fffffe3f38fe03e0ffffff00ff039c003280fffc00fc0028fcfc0000000000fdfb9ff800000000fc0000003ffffc0003ffc0
  | 2, 10 => 0xffffffffffffc0fffc00fc003cffff000001c0c701fc1f000fcc0000fc0000003f0003ff03ffc30000e3e0fe3f3ffe67e4fff3370000000000003f0003ff03ffc3ffff0000ffffc00003ffffffff0000ffff000000fdf80003fffc0000e3fcfe3f3fffffe0fffcfb
  | 2, 11 => 0xff00ffffffc03f0003ff03ffc3ffff001c01408701fc1f000cc8ffff0000f1bcc0fdfb9ffbcf3ef0f0fffff1bcffffff9ce3fffeff00fc00ffc03f0003ff03cf020000ffffffffc000000003ffc3ffff000000000000001f000000ffff039cffffc0cd981bdb3ceb
  | 2, 12 => 0xffe0fe3f3fffe3e0fffffff3f30000f3bdc0f1e3fce7cf3e00ff0000003fc0000000fc0000ffffffffffffc000000003ffff0000ffffffffc0000000000000000003e0003f38fe03e0fc0030ff00fc0000003f0003ff0000000000ffe0ffff38fe03e0fffff3
  | 2, 13 => 0x380fe3f00cc03e0ff302300ff03ff003fc0000000000000fffffffffe3f3fffffffffffffffffe3e0fe3f3ffffffffff033ffff0000000000fdfb9ff80000cc000000cd403f00001b033cc30000ffe0fe3f38fe03e0fff0333330fc00328c7f3063e420c314
  | 2, 14 => 0xfffffc00ffc03ffffffffc00000000000000003f0000000000000000039ccc323fffffe0ff3cebff00fc00ffc03f0003ff03ffffffff000000003fcd9bffd80000ff00fc00ffc03fffffffffffffffff000000003ffffffffc003cffffffff00003ffffc1f03fffc
  | 2, 15 => 0xff00fc00cd403f0003ff03ffc3fffffc00fffcc00000000000000000e3e0fe3f38fe03e0ffffff3333fc63328d7f3267e424000000000000000038fe03e0fc0000ffff000000003ffe03fffc0000cccc039cffffc0cd981bdb3cebcccc039ccd7280cd981bdb3ceb
  | 3, 0 => 0xffff0000ffffffffffffffffffff00ffe0ffff3ffe03fffffff3ffffffffffffc0f1e39ce3cf3effff0000f1bcc0000000000000f0f00000ffffc0f1e39ce3cf3f0000fc0000003ffffc0003fffccccf03ffcd7380cf9c1bdf3ceb0000ffff00003ff1e00003fffc
  | 3, 1 => 0xff00fc00ffc03f0003ff03ffc000ff03ff000000fffc00fc003cff00fc00ffc00000039c03cf02ff00fc00ffc03f0003ff033cc300000000000000f1e39ce3cf3e0000039c00003ffffc00033ce80000e000fe3f380003e0fff003ffffffffffc000000000000000
  | 3, 2 => 0x3ff003fc000000000003c00fc039c003ec0fdf800f8003c0000fffcfe3f3fff9be0fffffbff00fc00f1803f0003ff03ffc2cccc039ccd7280cd981bdbffff00000000000038fe03e0fff033cccc0000cd728000001bdb3cc30f0fffff0e433f0e1c631c0000
  | 3, 3 => 0xfffffffff1bcc0000000000000ffff0000ffffc00003fffc000000ff03ff003fc0fffc00fc00000000e3e0fe3f000003e0fc00030000e3e0fe3f3fffffe0ffff3f0000ffff0e433f0e1c631c30c1ff00e000ff403f0003ff03fcc3000000000000000003fffc0003
  | 3, 4 => 0xf0f00000f1bcc0f1e39ce3cf3e0000ffe3febf78fe03e0fff337ff00fc00ffc03f0003ff03ffc30000ffe000003ffe000003fff033ff03ff32bfc0ffffe4fc003cff00fc00ffc03f0003ff03f003ffff03ff003ffffffffffc003ccc00039ccd728000001b033ceb
  | 3, 5 => 0xfe3f38fe03e0fc0003ffff0000000000f1e39ce00000cccc03ffcd7fc0cd981bdb3cffffff0000000000f1e00003cf3c0000fc00ffc00000000003ffc30000039c000000cd981bdb3cebffff039ccd72800000000000000000000000003ffffffffffffc
  | 3, 6 => 0xffffffffffffc00003fffc0003ffff0000ffffc0000000000000ffff000000003fffffffffffff0000000000003ffffffffc0000f0f0000000003fffff9ce0000000000000ffffc00000000000033300fc6332803f3267e400c3140000fffffe3f00cd9800db3ceb
  | 3, 7 => 0xf0f00000f1bcffffffffffffffffff039cfdfefffffffffffffffff0ffe0ffffffffe3ffffffffccccff9ccd72bfcd981bdbffeb0f0f00000e43000000631c0001f0f0ffffffffc0f1e39ce3ffffffff039cffffc0cd9bffff3ceb0000ffff000000cd9800033ce8
  | 3, 8 => 0xff001f0000c001fc0000000cffccff9cfff280000000000000ffffe3e0fffff8fe03fffff0330000fc63328d4000000000c31400ffe3fffe3ff8ffffe0fff03f00001c1f01c0c0000000000fcc0000000000003f3267e424c314fff0fffffffcffffffffe3ffff
  | 3, 9 => 0xfc000000000000000000000000ffff0e43000000000030c1fffffffffffffffffc1bdbffffffffffffffffc0fdfb9ffbfffff0f00000f1bcffffff9ce3cf3ef0f0fffff1bcc0f1e39ce3cf3e0000e3e0fe3f3fffffffffffffccccffffffffc0cd981bdbffff
  | 3, 10 => 0xf0f0fffff1bcc0000000000000ff00fc00ffc00000001b033cc3ff00e3e0fe3f3ffe03fffff0330000000000000701fc1f000fcccccc039ccd72bfffffffffffff0000ff9c00003fcd980003ffe8f0f0fc00f1bcfff1e39ce3fffeffccfffffff2bfffffffdbffff
  | 3, 11 => 0xffffffffffffffffffffffffc3fcfce3fcfffff8fffbfffffffffffffffffffff8ff9bfbfffcfbffffe3e0fe3f38fe03e0fff033ccccffffcd7280000000000000fffffc00fffcffffffffffffffffffffe0ffff3ffffffffffff3fffcff9cfffefffdfbfffbffff
  | 3, 12 => 0xffff0000000038fe03e0fc0000fffffffff1bcfffffffffffffeffffffffcd72bfffffffffffff0000000000003f0e1c631c30c1cccc039ccd72bffffc1bdb3ceb0000000000003ffffc0003cf3cf0ff03fff1bfc0ffff9cffcf3efffffffffffffffffffffff033
  | 3, 13 => 0x330063000d40326400240014ffffff9cfff2bfffffffffffebffffe3fcff7fbffffffffffcfbff00ffffffc000000000000000ffffffffffffffcd9bffdbffebff00000000003ffe03fffc0000000f03ff0003000e1c001c0000ffcc039ccd72bfcd9bffdb3ceb
  | 3, 14 => 0xffffffffffc03ffffffffffffffff0fc00fffcc0f1e39ce3cf3eff00ffffffc03ffffc0003fffc33330000328d400003e4240000ffffffffffffffffffffff3cebffffffffffffffffff9ce3fffefffffffffffff8ffe3fcffff3ffff0000000003ff1e3ffe00000
  | 3, 15 => 0xfcfcfffffdfeffffff9ffbffffff00fc00ffc0380003e003f003ff00fc00ffc03fffffff03ffc30303fc6302013f020460040000ff00ffe0ffff38fe03e0fff03300000000000000000000000000ff00ffe0ffff00000000000000fffffffffffffff1e3ffe3ffff
  | 4, 0 => 0xffccfffcffffbfff9bfffffffbff000000000000000000000000fff00000f1bcfff1e3ffe3cf3effffe3e0ffbfffffffffffff3fffccff9cfff280cd981bdb3cebfffffffffffffffe03fffffff3ffffe3e0fe3f00000000000000fffffffffffffffffffffffffc
  | 4, 1 => 0xccccffffcd7280cd981bdb3cebffffffffffffffffffffffcf3effffffffffffffffffff03ffffffcc000000003fcd9bffd80000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff00fd08ffc03f54abff4bffc3a0a048a55194d2f1e11403cf3ccccc279ccd7289cd98bbdb3cebffffffffffffe4ab5640b6aabcffff9252aa2b3ffffffffd5543aa00fd0855c03f54a91603ffc0eca06dadddd4dbf5e9bf4bffffffffffffffffe4ab5640b6aabc
  | 0, 1 => 0xaaaaffff55d4fffffd1603fffcf0f048a5f1bcd2f1e39ce3cf3ecc002508cd40094488bb4b3cc3aaaa925200003ffffd16015540ff00fd08ffc03f54abff4bffc3f0f048a5f1bcd2f1e39ce3cf3ecccc279ccd7289cd98bbdb3cebffff9252aa2b3ffffffffd5543
  | 0, 2 => 0xffff9252aa2b3ffffffffd5543aaaaffff55d4fffffd1603fffcff00fd08ffc03f54abff4bffc3ffff9252aa2b3ffffffffd55435555e3e0fe3f38fe03e9fff033ffffffffffffe4ab5640b6aabccccc279ccd7289cd98bbdb3cebffff9252aa2b3ffffffffd5543
  | 0, 3 => 0xffff9252aa2b24ab5640b40000f0f048a5f1bcd2f1e39ce3cf3e00ff02f7003fc0ab5400b4003c55550000aa2b000002e9fc0003eca06dadddd4dbf5e9bf4bfffffcf06dadfdfcdbf5ebbfebffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 0, 4 => 0xf0fb75a0e432d0e1c631c30c1f0f048a5f1bcd2f1e39ce3cf3ecccc2718cd6209cd98bbdb3cc3ffff9252aa2b3fffff56b5554055558240aa2b38fe03e9fd5003aaaaffff55d4e4ab540002aabcaaaaffff55d4fffffd1603fffcff00fd08ffc03f54abff4bffc3
  | 0, 5 => 0xf00048a5f194d250a39c43cf3effffff5affeb3fffffffffffc33333d863328d7632674424c314ffffffffffffe4ab5640b6aabcffffffffffffffffffffffffffff00fd08ffc03f54abff4bffc3fffffffffffffffffffffffffff0f048a5f1bcd2f1e39ce3cf3e
  | 0, 6 => 0xe0e048a5d1b4d2f1e19cc3cf3eff00fd08ffc02400024002aa80cccc279ccd7289cd98bbdb3cebff0090a5aa14ff54abff49557fcccc279ccd7289cd98bbdb3ceb00006dad55d4c000000002aabc0000000000001b54a9bf495543cccc2718cd6209cd98bbdb3cc3
  | 0, 7 => 0xf0f048a5f1bcd2f1e39ce3cf3ea8a86fbd55d4dbfdf91603fffcaaaaffff55d4fcff550003fabceeee925288223ffffdbfd95543f0a048a5f194d2f1e39c43cf3ecccc279ccd7289cd98bbdb3cebffff9252aa2b3ffffffffd5543ff00fd08ffc03f54abff4bffc3
  | 0, 8 => 0x55556dadffffc00002e9feaabffffffffffffffcff57e9fffabfff009000aa003f54abff495543f0a048a5f194d2f1e39c43cf3eccc0258ccd7089c588bbcb3cebcccc279ccd7289cd98bbdb3cebcccc279ccd7289cd98bbdb3ceb00006dad55d4c000000002aabc
  | 0, 9 => 0xcc88279ccd5089cd98bb4b3cebf0f048a5f1bcd2f1e39ce3cf3ea0a048a55194d2f1e11403cf3ccc002508cd40094488bb4b3cc300ff02f7003fc0ab5400b4003caaaaffff55d4e4ab54a94aaabfcc442788cd7209cc88bbdb3ce3ffaaffffffd4ffffffff4bffff
  | 0, 10 => 0xf5f548a5fbbfd2f1e3fdffcf3f00ff02f7003fdbfffdbffd557fffffff5affeb3fffffffffffc3ff009000aa003f54abff495543f0f048a5f1bcd2f1e39ce3cf3ef5f548a5fbbfd2f1e3fdffcf3fffffff5affeb3fffffffffffc3cccc279ccd7289cd98bbdb3ceb
  | 0, 11 => 0xaaaa1c1f01c0c701fc16000fcc000000000000000000000000005555e3e0fe3f38fe03e9fff03300006dad55d4db54a9bf4bffffcccc279ccd7289cd98bbdb3ceb55550000aa2b000002e9fc0003ffffdaf7fbbff6fbf7dcf7cf3eff00fd08ffc03f54abff4bffc3
  | 0, 12 => 0xffffb7deef7badefdefbff3ceb55556dadffffc00002e9feaabf00006dad55d4c000000002aabcffffb7deef7badefdefbff3cebffffff5affeb3fffffffffffc3fc006d08fdc01b54abbf4bffc35555e3e0fe3f28ee02e9ffb033ffffb75aef6b2defdefbff3cc3
  | 0, 13 => 0xfffffffffffffffffffffffffff0f048a5f1bcd2f1e39ce3cf3ef0f048a5f1bcd2f1e314a3cf3cee00fd08ddc03f54a9bf4bffc3ff00fd08ffc03f54abff4bffc3ffffffffffffe4ab5640b6aabcf0f048a5f1bcd2f1e39ce3cf3e5555e3e0fe3f38fe03e9fff033
  | 0, 14 => 0xaaaaffff55d4fffffd1603fffc0a0ab75a04402d0e1c020030c0ff00fd08ffc03f54abff4bffc3cccc2718cd6209cd98bbdb3cc3ffffffffffffe4ab5640b6aabca0a048a55194d2f1e11403cf3caaaa925200003ffffd160155400000000000001b54a9bf495543
  | 0, 15 => 0xf0f048a5f1bcd2f1e39ce3cf3e135f9252222b240a1640b40000ffffffffffffffffff56b7fffc3300d80032803610234400c300ccff27ffcd7fc9efdcbbff3cffffffffffffffffffff56b7fffc3333d863328d7632674424c314ffffffffffffe4ab5640b6aabc
  | 1, 0 => 0xff00fd08ffc02400024002aa800000000000001b54a9bf495543ffffffffffffffffffffffffffff00b508ef403f54abff4b7dc3ffffffffffffffffff56b7fffccccc279ccd7289cd98bbdb3cebfff0fdadfffce4a14240a2aabcf0f048a5f1bcd2f1e39ce3cf3e
  | 1, 1 => 0x55aa02f7aa14c0ab56e948003fffffdaf7fbbff6fbf7dcf7cf3eaaa0fdad55d4fff5e91603fffcffffff5affeb3fffffffffffc3ffffffffffffffffff56b7fffcffff9252aa2b3ffffffffd5543ffffffffffffe4ab5640b6aabcff00b508ef403f54abff4b7dc3
  | 1, 2 => 0xffff9252aa2b24ab5640b40000ecec6fbdddf6dbfdf9bfdbffffffffffffffffe4ab5640b6aabcff00fd08ffc03f54abff4bffc3ffffb7deef7badefdefbff3cebfcf06dadfdfcdbf5ebbfebffffffffffffffffffffffffffffff55558240aa2b38fe03e9fd5003
  | 1, 3 => 0xfffffffffffffffffffffffffff0f048a5f1bcd2f1e39ce3cf3e0f0fb75a0e432d0e1c631c30c1ffff9252aa2b2defdefbfd1443aaaaffff55d4f6fbf51403efbc00ff6f5a55eb00ab5400b6aa80aa55fd0855eb3f54a916b7ffc0f0f048a5f1bcd2f1e314a3cf3c
  | 1, 4 => 0xffffffffffffffffffffffffffffff9252aa2b24ab5640b4000000ff02f7003fc0ab5400b4003cff00fd08ffc03f54abff4bffc3cccc279ccd7289cd98bbdb3ceb55550000aa2b1b54ab56b555405555e3e0fe3f38fe03e9fff033
  | 1, 5 => 0x3ff92f7023fe4ab5440b4003ccc002508cd40094488bb4b3cc3ffffffffffffffffffffffffffaaffffff55fffffffd16b7fffc00aa02f70014c0ab540000003c5555efedfffff8fe03e9fffabfffffffffffffffffffffffffffffff9252aa2b3ffffffffd5543
  | 1, 6 => 0xf0fb75a0e432d0e1c631c30c1f5f048a5fbbcd2f1e3fdebcf3f0000000000001b54a9bf495543fffffffffffffcff57e9fffabffff0fdadfffcfff5ebffebffff00aa00170000c001540000000caaaa1c1f01c0c501dc12000eccff00b508ef402d448afb4b3cc3
  | 1, 7 => 0x5555a3c0ee3b38fe03e9ff7023ffffffffffffe4ab5640b6aabceeeeffffddf6fffffdbfdbffffaaaadaf75194f6fbf51403cf3cff55ffe8ffff3ffeabfffffff3ff00d800fb803f54abff4bdf433311d860328d3632234424c310f0f048a5f1bcd2f1e39ce3cf3e
  | 1, 8 => 0xccff27ffcd7fc9efdcbbff3cffa0f048a551bcd2f1e114a3cf3c55ff02f7aa3fc0ab56e9fc003fffffffffffffffffff56b7fffcff55fd08ffeb3f54abffffffc3aaaa1c1f01c0c701fc16000fcc55550000aa2b000002e9fc0003fffff3f2fe3f3ffffffffff573
  | 1, 9 => 0xffffdaf7fbbfffffffffffdf7f5555e3e0fe3f3bfeabfffff57300000000000000000000000000ff00f100fe003f54abff4bf543ffff9252aa2b3ffffffffd5543fffffffaffff3ffffffffffff3dddde7fcff7fb9ff9bfbfffcfb00006dad55d4db54a9bf4bffff
  | 1, 10 => 0xcc002508cd40094488bb4b3cc3cc002508cd401b54a9bf4b7dc3ff00fd08ffc03f54ab5603ffc0ff00fdadffd4ff54abff4bffffffffff5affeb3fffffffffffc35555e340fe2b38fe03e9fff003ffff9252aa2b3ffffffffd5543ffffdaf7fbbfffffffffffdf7f
  | 1, 11 => 0xaaaa101200000701fc16000540fffffffffffffcff57e9fffabf00ff02f7003fc0ab5400b4003cfd00ed08ffc03b54abff4bffc3ffffffffffffffffffffffffffffccff9cfff2bfddbbffdbffebaaaaffff55d4fffffd1603fffc5555c2e0fa3f38fe03e9ffd033
  | 1, 12 => 0xaaaaf3f254143ffffd1603f5703333d863328d7632674424c314ccff27decd7b89efdcbbff3ceb3333d84232893632674424c300ffffffffffffedefdefbffbeff555540a0fa3f10f003e9ffc033ccee27ffcd76c9efdcbbdb3cffff559240aa2b3ffeabfffd5543
  | 1, 13 => 0xffff9252aa2b3ffffffffd5543aaaa1c1f01c0c701fc16000fccffff9252aa2b3ffffffffd5543fffffffffffffefff7fdffffbf00ff4af710bfc0ab5400b4823cf0f048a5f1bcd2f1e3bdebcf3fffffb7deef7bbfffffffff7deb5555a3c0ee3b28ee02e9ff3023
  | 1, 14 => 0x6dad55d4c000000002aabc00006dad55d4c000000002aabcffaa9252aa003fffffff49554300ff6fff55ffc0ab5400b6aabccccc279ccd7289cd98bbdb3cebfffffffffffffffffffffffffffff0d8a5fbbcf6f1e3dce3cf3eff00fd08ffc03f54abff4bffc3
  | 1, 15 => 0xf5f548a5fbbfd2f1e3dcf7cf3e0000482110845210210400c314ffffffffffffffffffffffffff00006d0855c01b54a9bf4bffc355550000aa2b000002e9fc0003aaaaffff55d4fffffd1603fffcf5f5ebe5ffbffaffe3fdffff3faaaaffff55d4fffffd1603fffc
  | 2, 0 => 0xf0ff4af7f1bfd2fbf79cf7cf3e0f0ab75a0e402d0e1c630830c1fdfdeffdfffffbfffbffffffff00000c0d01c0c0000000000a8cf5f548a5fbbfd2f1e3fdffcf3faaaaffff55d4fffffd1603fffcffffffffffffffffffffffffff000000a50014c000000000003c
  | 2, 1 => 0xfcfc6fbdfdfec0a95200b2aabcffffffffffffe4ab5640b6aabc5555e340fe2b38fe03e9fff0035f5ff7fafe7f3dfe1febfff0f3ff00fd08ffc03f54abff4bffc3fffffffffffffdffdffbfffeffaaaaffff55d4fffffd1603fffcffffffffffffffffffffffffff
  | 2, 2 => 0xa0a048a55194d2f1e11403cf3c5555e7e8fe7f38fe03e9fff0b3ff03fd4affc13f56afff4fffc3aaaaffff55d4fffffd1603fffcffffffffffffffffffffffffffffff9252aa2b3ffffffffd5543ffccb79cef72adcd9afbdb3cebffffffffffffedefdefbffbeff
  | 2, 3 => 0xfffff3f2fe3f3cff57e9fff033ff00fd08ffc03f54abff4bffc300000000000000000000000000aaaaffff55d4fffffd1603fffcff11fd08ffc93f54abff6fffc3f0f048a5f1bcd2f1e39ce3cf3eff55fd08ffeb3f54abffffffc355000000aa00000002e9480003
  | 2, 4 => 0xa0a048a55194d2f1e11403cf3cccdd279ccd7b89cd98bbff3cebaaaa1c1f01c0c701fc16000fcccc002508cd40094488bb4b3cc300ee02f70036c0ab540090003c55550000aa2b000002e9fc0003f0f548a5f1bfd2f1e39cf7cf3efa00fd08f5c03f54ab9e43ffc2
  | 2, 5 => 0xffffffffffffffffffffffffffff55f3e0fe3f3ffeabfffff5730f0fb75a0e432d0e1c421430c0ffff9252aa2b3ffffffffd5543ffffff5affeb3fffffffffffc33333d863328d7632674424c31400ff02f7003fc0ab5400b4003c5555efedfffff8fe03e9fffabf
  | 2, 6 => 0xffffdaf7fbbfffffffffffdf7f00ff0252002b00ab5400b40000cc442788cd7209cc88bbdb3ce3fe00fd08fdc03f54abbf4bffc30f0fb75a0e432d0e1c631c30c15555e3e5fe3ff8fe03e9fff03fff55ff48ffeb3ffeabffffffc30e0eb75a0c422d0e1c231830c1
  | 2, 7 => 0x55ffe3f7fe3ff8ff57e9fff03faaaaffff55d4fffffdbf4bffff0000000000001b54a916015540ffaaffffffd4ffffffff4bffffffffb7deef7bbfffffffff7debffff92f7aa3fe4ab5640b4003cfcfc6fbdfdfedbfdfbbffbffffffffff5affeb24ab5640b6aa80
  | 2, 8 => 0xaaaaffff55d4fffffd1603fffcff00fd08ffc03f54abff4bffc3ccee279fcd72c9cddcbbdb3cef5555e3e0fe3f38fe03e9fff03300ff02f7003fdbfffdbffd557faaaa18170180c701fc16000f4cffffffffffffe4ab5640b6aabcff00fd29ffc47f54abff4bffd7
  | 2, 9 => 0x5555e3e0fe3f38fe03e9fff033aaaaffff55d4fffffd1603fffcaaaaffff55d4fffffd1603fffcaaaa1c1a01c00701fc16000fc05555efedfffff8fe03e9fffabf00ff02d6003b80ab5400b40028fcfc0210a82a1bfdfbbff95543aaaaff5a55c03ffffd1603ffc0
  | 2, 10 => 0xffffffffffffe4ab5640b6aabc0000000000000300a816000540aa00fd0855c03f54a9bf4bffc35555e3e0fe3f3afe23edfff1330000000000001b54a9bf49554355550000aa2b000002e9fc0003aaaaffff55d4fffffd1603fffcfffff7feff7fbffffffffffdfb
  | 2, 11 => 0xffaaffffffd4ffffffff4bffffaaaa141e01408701fc16000dc8ffffdaf7fbbfffffffffffdf7ffafafffff5fcffffff9ee3fffeff00fd08ffc03f54abff4bffc300006dad55d4c000000002aabc00000000000000000000000000dddd279cef7b89cd9afbff3ceb
  | 2, 12 => 0xfff5ffedffffffffebfffffffff1f148a5f3bdd2f1e3dce7cf3e00550000002b00000000b40000ffffffffffffe4ab5640b6aabc00006dad55d4c000000002aabc555582e0aa3f38fe03e9fd5033ff00fd08ffc03f54abff4bffc35555efe8ffff38fe03e9fffab3
  | 2, 13 => 0x55552380ee3b08cc02e9ff302300ff02f7003fc0ab5400b4003cfffffffffffffffffffffffffffffff3f2fe3f3ffffffffff573ffff9252aa2b3ffffffffd5543ee00b508cd403f54a9bf4b7dc3ff55ffe8ffff3cfe03e9fffab33330d821328c7630634420c314
  | 2, 14 => 0xffffff5affeb3fffffffffffc3aa00900000003f54a916015540ffffb7deef7bbfffffffff7debff00fd08ffc03f54abff4bffc3ffff9252aa2b3ffffffffd5543ff00fd08ffc03f54abff4bffc3ffff9252aa2b3ffffffffd5543aaaaffff55d4fffffd1603fffc
  | 2, 15 => 0xff00fd08ffc03f54abff4bffc3ffffffffffffe4ab5640b6aabc5555e3e0fe3f38fe03e9fff0333333d863328d7632674424c314ffff9252aa2b3cff57e9fd5003ffff9252aa2b3ffffffffd5543cccc279ccd7289cd98bbdb3cebeeeeb7decd72adefdcbbdb3ceb
  | 3, 0 => 0x55550000aa2b1b54abfffd5543ff55ffe8ffff3ffeabfffffff3fffffffffffff6fbf7dcf7efbeffffdaf7fbbfe4ab5640b68a3cf0f048a5f1bcd2f1e39ce3cf3eaaaaffff55d4fffffd1603fffccccf27decd7389cf9cbbdf3cebaaaaffff55d4fffffd1603fffc
  | 3, 1 => 0xff00fd08ffc03f54abff4bffc300ff02f7003fc0ab5400b4003cff00fd08ffc03650a3dc43ef82ff00fd08ffc03f54abff4bffc3a0a048a55194d2f1e19c43cf3eaaaab7de4550bffffd16037de85555e100fe2b385403e9fff003ffffffffffffe4ab5640b6aabc
  | 3, 2 => 0xa50014c000000000003c00fc02b5003ec0a95000b0003cffddfffcffffbfffbbfffffffbff00fd08ffc03f54abff4bffc3cccc279ccd7289cd98bbdb3ceb55558240aa2b38fe03e9fd5003cc442508cd62094488bbdb3cc30f0fb75a0e432d0e1c631c30c1
  | 3, 3 => 0xffffffffffffe4ab5640b6aabc55550000aa2b000002e9fc000300ff02f7003fc0ab5400b4003c5555e3e0fe3f20aa02e9fea033fffffbf7ffbfffffffffffff7f000025080440090408230830c1ff00f508ff403f54abff4bfdc3000000000000000000a9480003
  | 3, 4 => 0xfafadaf7f1bcf6fbf79ce3cf3e5555ebe1febf78fe03e9fff237ffaaff5affc03fffffff4bffc3aa00ffe855d43ffea91603fff011ff02f7223fc0ab5640b4003cff00fd08ffc03f54abff4bffc3ffff92f7aa3ffffffffffd557fcc00258ccd50894488bb4b3ceb
  | 3, 5 => 0x55558240aa2b38fe03e9fd5003ffff9252aa2b36fbf7dcf54502cccc27bdcd76c9cd98bbdb3cffffffdaf7fbbff6fbf754b7cf3c00006d0855c00000000002aa808888279c455089cd98bb4b3cebffffb7deef7ba4ab5640b628a80000000000001b54a9bf495543
  | 3, 6 => 0xffffffffffffe4ab56e9feaabf55550000aa2b00000240b40000ffff9252aa2b3ffffffffd55430000000000001b54a9bf495543fafa9252a0283fffff9ee15542000000000000000000000000003322d86332847632674400c314ffffffffffffedefdefbffbeff
  | 3, 7 => 0xf0f048a5f1bcdbf5ebbfebdf7ffffffffffffffffffffffffffffff5ffedffffffffebffffffffeeccff9cddf2bfddb9bfdbffeb050500000a03000000611c0001f0f06dadf5fcd2f1e39ce3efbedddd279cef7b89cd9afbff3cebaaaaffff55d4edefdc1203befc
  | 3, 8 => 0xaa00170000c001540000000cffccff9cfff2a489124092aaa85555e3e0fe3f38fe03e9fff0330000482110844000000000821455ffe3f7fe3ff8ff57e9fff03f00000c0d01c0c0000000000a8c00000000000012102104004100fffafffffffcffffffffebffff
  | 3, 9 => 0xaa00fd0855c02400000002aa8000002508044000000000002080fffffffffffffffffffffffffffffffffffffffffffffffffffffafadaf7f1bcffffff9ee3df7efafafffff5fcf6fbf79ce3efbe5555e3e0fe3f3bfeabfffff573cccc6fbdddf6c9cd98bbdbbeff
  | 3, 10 => 0xfafafffff5fce4ab5600a2aabcff00fd08ffc02d448afb4bbec3ff55f3e0fe3f3ffeabfffff5730000000000000300a816000540cccc279ccd729bddb9bfdb7debaa88ff9c55d0bfddb91603ffe8faf0fdadf5fcfff5eb9ee3fffeffeefffffff6ffffffffdbffff
  | 3, 11 => 0xfffffffffffffffffffffffffffdfdeffdfffffbfffbfffffffffffffffffffffdffdffbfffefffffff3f2fe3f3cff57e9fff033eeeeffffddf6e4ab540092aabcfffffffffffffffffffffffffffffffffaffff3ffffffffffff3fffcffbdfffefffdfbfffbffff
  | 3, 12 => 0xffff9252aa2b3cff57e9fd5003ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000009040823081041eeeeb7decd72bffffdbfdb7debaaaadaf75194fffffd1603df7cf0ff4af7f1bfd2fbf79cf7cf3effffffffffffffffffffffffff
  | 3, 13 => 0x330063000d40224400240014ffffffdefffbbfffffffffffebfffff7feff7fbffffffffffdfbffaaffffffd4e4ab564002aabcffffffffffffffffffffffffffff559240aa2b3ffeabfffd5543000f02520003000a1400140000ffccb79cef72bfddbbffdb7deb
  | 3, 14 => 0xfffffffffffffffffffffffffffff0fdadfffcf6f1e3dce3efbeffaaffffffd4ffffff5603fffc11110000220900000240240000ffffffffffffffffffffffffffffffffffffffffffffdef7fffefffffffffffffefff7fdffffbffff09000aa283ff5ebffe95543
  | 3, 15 => 0xfefefffffdfeffffffbffbffffff00fd08ffc03c5403e94bfa83ffaaff5affc03fffffff4bffc303039042020124020440040000ff55ffe8ffff3cfe03e9fffab3aaaa9252000024ab5400000000ff55ffe8ffff24aa0240b6aab0ffffffffffffffffffffffffff
  | 4, 0 => 0xffddfffcffffbfffbbfffffffbff009000aa0024000240000000fff0d8a5fbbcfff5ebffebdf7ffffffbf7ffbfffffffffffff7fffccff9cfff2adcd9afbdbbeebfffffffffffffffffffffffffffffff3f2fe3f24ab5640b6a030ffffffffffffffffffffffffff
  | 4, 1 => 0xeeeeffffddf6edefdcbbdbbeffffffffffffffffffffffffffffffffffffffffffffffffffffffffcc9210aa223fddbbffd95543
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 524 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 524 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 524 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 524 then wireAt i else 0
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
  | 6 => 53
  | 7 => 555
  | 8 => 481
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd88b9e5d
  | 6, 0 => 0xfdb33d76ef1b95f8e90fd3a8e8eeaaeee5ad2f95e003dd2cd81496dccec49cddcc5064d0cb5ec944c91da7afc8a807b8c491e83abf557c39bc439910b6a53652ae5d1664acc1f48faa0e5f6ea1652ad0a0cde0359c6531169948af81961e5dd97fc765b079d80c0c72e207f472db3eed701514b26e954bad6a652b8e686d49475f7a1b795d84e5965a4285cd55ea166642a4b2b94132c75940e71a3035a3e5fa34660d3d340d56a9321cc000302f06652c4512fc2571854f24f5051124a351e21f05c2681adf24fd0e366e6b07b3984902132b2d
  | 7, 0 => 0x1f545e271f3d62c71cf51ab41cbc460c1bf5e1041a5568401a44a1e419c59291193520121931313f18c6294d183573b7182592c016d9da46165ad6cc15f5d88b146ac20b1338119412f79db512cee1cc1268faa012373fbc12344f2212244500119014121099bed01090d493107bd7e21071185910609285103489f20e602a860de4d43d0cd582ae0ca67d530c51f0e90c3bfefa0ac65b250a6e173a0a448bfe0a27a3d70975d7d209380fd40901a06208c240fe08b6721c085c46f5076ca8b5072f7f9a06ce89bb06702c4b0593684104fa501804f27c6e04c274a2044d5f0d03ccfee4039d8bc802f6ee5302dd72760285c8da00e3454100ddacaa00793825
  | 7, 1 => 0x3a13611739b58883390fc926388af81736e9b4de3670a81d34fe19b334d58648348bc674347febe2327d376f32607e9c3221f12730e893b330cc821c30166e862f2ce4cc2eecde952e44bd4a2df7d7e62d3c4e342c76e7bc2c6d3d172bf421332beec9102bbb73a52b82bff62b6264c42b57d14a2b4d2cc72af3a2e12aeb6d2b2a9d141729689b0728e171ee28a985ec28727a44285c4dd928370b7227a656482795f4ba26cf67d326bde4b62699e792268b581726897c5b265d765724a7126b245979bf23f4142323d66c01231151c222ee679722b3a1fa2277646122508b89224177ba215c413a20e55250207271d8202c095d2014f6c61fbbfa2b1f5c8628
  | 7, 2 => 0x567d76b855e5f96d55662b0855601229554b87375540c7ae545cc9b353f4d428537b9da452b0fb3c527c346052122e8051f7152151b27c0b517d8ba051664bac513b055c5131396850bb997150705f924f9572af4f85a9594f794c924f3dc68f4edfaee24de488b34d8676594cd1460b4cafc42b4c82cf244bd466e34b0369744a1c659248eba98648e36a4a48d1af4748a074f04793b53d47690df2471f10cd452fd3f844fc48b0449cab7f43c02be1432daa8d420439e541665d3f413e9ec74128b8584062af313f0e12cf3ed3e4373eb8c80b3dbe379c3da1925e3d79f0be3cedc8293c58ab683c4c93663bee5ee53b5d85393abf5c353a98b8af3a5a8dcf
  | 7, 3 => 0x744bce2e7431651f73fcdb2e73f21ba57352e457734c64ea7318b3507123656171023ca7710157bd708b22fa6f73b4f66f59fe436ee49ddb6e0704176def1a866de910696d33b51a6d25bd346bfb4b7e6bdbbe3f6bcc5de36b704dad6af5956d6af397156ad46cb368631a7e67ed2e82679e9220679d2e7c6770f194676907366714e3fa6627726265d0d27e657fefb364e7d4c564e4a61b6473707463e0daa362ccf2c46261d50e62369c91621c3cdc61c4ca095fe8db155fbe7b1f5f7f5aa35f57bf115ea905645ea479365e7a48b85d85382e5d2738d75d2251fb5cecb17c5cdb3aea5bc1c96e5b5bdba7588f44ed586b5a9a577cac465738a9f556b3e7e0
  | 7, 4 => 0x8f9cdb348f9203018f58542e8f3c76f18f0439188eec82708e61337f8da15e9c8c6404e28c4d99088aa4cf7d8a6c67b38a0e8f9289a81592898c180c89187f7188b7e00c87e640478754b390868e90528602850185c6cf2f85325e86846045eb83bdb7d783bda70983b5fb2483b3d10983a1def08395fa1282af60f18191f8fd8159c9f080b868b780761e0080035221800163fe7f98ff3b7f7740317f34ac6f7f16c98d7edf79a77ed72b9e7e36f1407e1a41d17e0913087d58310d7d0305217cf4007c7c35fc257b4e07a07b2cdee67a4dbe1a7a11fe8b78b9629277dab3ce774daf85772f27b175e9fdec75ae762f759330d2757ec6317567283f7516bf66
  | 7, 5 => 0xb40281c5b398956eb33107d2b2de4f3db2ab3aa7b21132e4b17be717b151df95b0451b3bb03607c1b02433eaafcd29d1ae532b4aae42d19aad4d2290ad3c9579ac5d5acfac590283ac52b293abc4f88baafa63baaa7b3ef3a9430d46a93de178a7e690a5a71f529ca6b3d68ea5b70c88a4cde5cda378b4b9a13bc272a11191f4a0d8e4b1a060c9f49ee8402f9e57715f9dede79d9dc450069dbd96649d8adec59d693aad9d65316d9d2c109c9cb6c4159c542b6c9a9a9c9d9a9081629a3a2cdd98f0df7497acbdb196e1ddd59598196695774b2a956f33f7946403759181ceca9126bf809113a2ba90faa97290f27a0090a7af9c90907c53904022008ff1716e
  | 7, 6 => 0xd4e71ac7d4cdf401d4a27a0dd457c614d3d70b50d1833311d02833bad0070b00cfa4cb5dce143b7dcde82ec6cdd59e19cd679067ccf611f9cc478247cbc0b069cb1e4658cab28e00ca3e3972c7d6cdfec6ebced0c661a852c639282cc631dc6cc61e73d1c577fa23c506b13dc45af3f8c44cc87bc3e9993ec33fdbf7c25b691bc22a08b0c1ef4465c16ce0f6c1609695c158b9cac11c134cc07bc497c03691f8bf9eb5febf74741ebebb03bdbe6ef6e4bdbbc94abdb777b3bd816734bd0f724abd093273bcf85c74bae0d912ba7e2584ba3051b9b8160f6db7ae08a2b7a1f54db789a7bfb7599c14b754e947b678c9cab5f12616b5cf45d4b59331ccb40f1e9b
  | 7, 7 => 0xeefdf988ee5c41c7ee1c3b25ee0f2c2aeda63b9dec9982bdec4aed53eb5b6847eaf3ab7deab87239ea9f905bea86bbddea7dd9e1ea724ce4ea530b0ce9d5f3dbe8b96856e7f9ecdfe78dad32e5eb0704e512fc49e4d7559fe4cb9d88e444d4e2e43e99c8e41beb4ae3d9d697e3d20e2be37f4679e2e25028e23069f9e2269ec9e123dac1e11b01c6e0f0d7fce02ea024e01c9ac7dfcc4edcdfc005fcde635fcdddf25f6fdda7b50cdd8c6fafdccccfb8dc9f5b07dc1e7956dbef145fdb8828b0db126aabda208f12da13f789d9c529f5d92f797bd9242fc8d8c02ba6d8bc6fe2d72e4955d72631afd7244ef1d69e9c4fd633f60ad62ee011d5c22955d4fca1f7
  | 7, 8 => 0xffd52eb8ff8fa5b0ff27f417feda9194fe2ccde8fd5d2f32fd04dd5bfc6ba056fc5b1017fbdf11d5fbb3eaeffb7b65c8fab63cc8faab7d3ffaa06856fa0eb0fffa0434e2f9ff19d6f9c1622cf9b23920f8c63bfdf6a8dd66f6819ca5f6787feaf59616eef55246cef54c801ef4a87c20f494a606f47418e3f4737d4cf3e928d1f278bd47f264f621f1b34fb0f1814993f12a388cf0af8180f09e2330f080db00f007c874efe5ee33ef3c85c6
  | 8, 0 => 0x21746136209f67771fbbfa2b1e6c691a1dedaf2f1d12c60c1cca14431c4f9d401b23c1681aea0a4d183573b717beeb921795e8971674c538165c071915ecdf7b15d59321158378621526407d143b447a13753dcd13741cbf11f56dd811f2fca4113370611046f5440fc3b1df0f3fa5900f0eb80d0ebf39420e0815b50dcb36fc0c995b070c773f860c51f0e90c0d30c80bfe0a830a944c7d0a39349c09d68ccf08f35af2089092cb0833f0810816e3da07db97c807d6e69c07c4f17b074f5184069910f8068a022605dedabf05c70dc8053879fc04d9263804c063540449746d03b7b65302364b0c022591170177affb011ae94c00e34df100ddf2a300274461
  | 8, 1 => 0x4127055141082a1640fbaa51404f1c0b404bf199403c12c63ff68f7c3f2081f13ef803273eaffdf93e95daab3dd5d1c13d79f0be3d5b38783d4653de3cecc7523cc69ad73c82caf53c5a87423b833cf43a5d6d8d39b9f00639b5888338e13390386f3fd6378e462f375cae6736b8da2f36703f8936650291360b263135758c3a353ad8eb34fa3e9534f24128343d60ba32f7a626316d48f42efd20052efa42272ed6cecf2eaf12402e5ad0f42e4d59812dc2dfc42dbc729b2d85324f2c15bd4a2a709c1529c14690298a64c9294880552946da2728c93b4a281f543527b71d742795f4ba254a64ef24ebbc022406283b23d66c012337f35b22a83ace227957f7
  | 8, 2 => 0x63e0daa363794d07632cf89862e4a824629d57ab611f4c9560e283725faa0f485f41db0e5f0070025e7a48b85e6fdd7c5df314645d9313835d2251fb5ce185ba5c4f4d0e5bc117205b75e7395b642e405abc8ed05a85d80d5a718fc2599a7f1259140b1a586cdc5d5843cc1457897d1857071c3856f6dacc56e8bb2356b3b5c655ca6f1f5531749d547a381d53a138d55288adbf51fdb13b5169f3c25146eedb4f47666b4f402cf04ea4dd984e456e254d8b8bdc4d1f0d0a4c976bcf4b8bd08648729a87475dbbe84732c7a14719203d46710d20455186bb451cc42c44fac76444bce07c446b0d1e4328eb0143007ac442f46acb429c681a41f729fd41a5e610
  | 8, 3 => 0x7fe33ba27fd0a08c7f3218677eb1fcf27e66cd0b7e1a41d17df89e587da9a8a77d7af2fe7cd1c3137c5b23ec7c5139427c35fc257ba151157b9511f57b34b1e67b0689127ae5581c7a7d51517a73dcc5796de2c7789c2ad6781b5a2d777bd8b376f5200b769239d8761042237583527675799391744b2fc67432ac4a742490e173f5bfea73c806ee723112c2722f1a6071df6540716e180b70c409cc709f29e0701cc08b6ff842d26fefbffa6fe334a96ecbe70b6dc9ac696be59fe46bdfc9916aa615616992b6f7698745fb696c7d4d687be4eb686b79bd67fd978d679d2e7c670c27f96673a3f3658d4dec653f8376650d018564551b28642c250c640b0b21
  | 8, 4 => 0xa7d6ccb2a7c9a9c0a7b45779a787170ba729c84aa71f529ca7149313a6c36e48a4bc5e18a4b1058ea31aba40a2816e63a1f93924a1d9244aa11191f4a02f27be9fb759849f8dc5079f665d639e6b37349e57715f9e2ebeaa9d99e6009d7dd3be9c2db8489bab54569af4a6149a24df7599e605dd9980045f980b9786971576b396d0746a96598bf095a5e40293ed392e92e0a5cc92b76c1d92271bc39222e77090ca03d590bdf75290a7af9c8e6174548dbb17a38d7050208c564a1f8bd5dd3d890870db888cc9de87d44ae6878bfb7786ca8c4985e9baae8533b15685096e75848e7339847d64f584515c6283350775825ef9ea8245fc6c80f86743800163fe
  | 8, 5 => 0xcd087d4bccf611f9ccaea0ebcbf8a2e1cbc2a3a1cb644391cb4cccc0cacc134fc92832a7c88e04d1c7b2b977c7a1eb60c78ef939c6961c3bc665ab70c65c11b6c57106b6c56e85b2c50159e2c4fea445c401c7bcc3c94e1ec2838668c25eee5fc1c961a3c1a17268bf932072bf203be4bf043721bee9bc69bed389eebeaa9bedbe46a967be137c31bd29a123bc493651bbe65413ba6412eab94a71c2b8acea46b7304f88b6b87180b5f3d32ab398956eb31d631cb2fefee4b2f317fab2b08fa7b1c03c6db12b8a76b0ba412eaec60e88ae42d19aad2b887fac905a35ac03c689aa179779a9dcb0daa90c755aa87d0737a85be6eea854886da8249728a7d86a90
  | 8, 6 => 0xf3481209f2d2750bf2721ab8f2355aabf1b3c92ff110d2ecf0cb414af0ca0198ef56e089ed560f72ed4cb68ced407379ec87022deb693e5beada512aea52f08fe9c11186e8b5a93ae7919837e7484ecae682d354e6593239e5b9d19ce4f1973be48b24f7e39c45fae2b31bb3e2699555e1daa23be11b01c6e052c65fdf752a01df4c7c1bddcd7784dd4e61d9dcdb46dbdcae7700db8f2f5ddb22e5a3da3e4308d9ce1a0cd98aad38d9572f2ed8a178c2d8a058a1d70629ebd6d9413cd5a17579d56e1b5dd4950c5cd33ae6d7d3360f72d2ef6187d2ef3c3dd2cc32a8d292fa8ed0a58c92d0a04b2ccfe18f39cfa4cb5dcf2bfc21cd94c6eecd2c68a3cd221a8c
  | 8, 7 => 0xff87ae4aff4ee851ff27f417fe2ccde8fdf36a02fdcbb131fdae81a5fc5f5fe7fc481500fbb254fcfbb07c3ffb8c9ad2fb7f6cb6fb7dff07fb692170fb443382fad91c3efa8ae9a3fa15893bf9ebca26f98822def6b1a46cf649ea54f6318ff3f5fca222f589f083f54c801ef50052a3f4d53b27f42190f3f3f7ad9df3b5d1abf383df66
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faac905a35aa179779a31aba409222e7707b9511f56992b6f7586cdc5d475dbbe83f2081f1343d60ba2eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x7081000000584080000014204000001210200000640810000043040c0000000008000000a10000000000018000002840c000021020400000c010200000000000000001840c000000000400320d4203001004a9000010c35080e386298060400054802008e18a4018000118254808000010020000650c52020023062900000d941080000c012a4040030480200000000000080118314808006c12a4040025480200
  | 1 => 0x8a081000c82008000084100400002001220000000200808008003880000000242060000002103001000310000000150408000020820000314c020200000010800000004840000001802060000002102000006a08180000314400000018a2040000006100000008208100000018408000010020400000c8103000004a8810000020040c000b100400000000e10000000070818000031040c000002c2060000016100
  | 2 => 0x8002880000629004000041080200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x21c18a0030305042c3820208280042838a0e08409101c305080c101
  | 6, 1 => 0x20e1c107100c804100810f1c2038d0e08182
  | 7, 0 => 0x2264f97284cf1d225ce173668499305c9032e44b15284c1932648887
  | 7, 1 => 0x2e5d02c4699582545d497504d2182c9c8a64a90897368d1214064c97
  | 7, 2 => 0x3a5d6a432248862245817325d083065c9a358ad2095eb88ad2284b83
  | 7, 3 => 0x2244db522d09ae287d9935ac89936044bb026c4aab068039e382419a
  | 7, 4 => 0x4e78c1e6c0d7932e888932a5cd976478d245c8ce110464ea9325c9a8
  | 7, 5 => 0x72e5c134690a11042549e5c4db946ab569b2ab099f060cd2f4888bab
  | 7, 6 => 0x6554af668c1112254c9a4858a11468049164449b83480e9776c1d03
  | 7, 7 => 0x45dcb22ca51ae5ad5212002451c344c9932e583b566ad3122e5c994
  | 7, 8 => 0x306590222ad513265c89722e5409324cc1d2654b9b60b9e213264c89
  | 7, 9 => 0x265c1b2264439f04b40915e441a12ea8d9d7ab4f91326c9984ce5821
  | 7, 10 => 0x260c897300d61422249933c711113244f932a441b55481c9e265c19d
  | 7, 11 => 0x564c19c26759a610a8d17224cb917c8ce26704c9995a5cd9e3291991
  | 7, 12 => 0x6458b96324d811220cb946ab89110e243a35a659986a4419f3e88e29
  | 7, 13 => 0x5008e27600d62a2e61193404419106bcc9e268dc07646931d2eb8c97
  | 7, 14 => 0x3e4cab24045c9144804882c452192279721722493f04849ab58a4f99
  | 7, 15 => 0x2ee088348e6011504cd1f5a9da95060d699720d51130b101a445cc99
  | 7, 16 => 0x2e58c325080b992e65697361ce933ac819c71050a20624ea35c68495
  | 7, 17 => 0x71997265c9ae0708d97
  | 8, 0 => 0x2e78b93644d997224c9ad2e4c8913e74bb5224cb932e4c8a76445516
  | 8, 1 => 0x5e60b912e9889e2e44ba326b8ba122449b9228099726d48933e5cb93
  | 8, 2 => 0x2244b932254993125cb912644993387c8a62e0c89322708aa264cb97
  | 8, 3 => 0x2644b9f2650b93226cb91225c9936a5c8932e248b3224c8b37281091
  | 8, 4 => 0x225ce91585cb9f3088cae2e611aa385c9ac265d717225c9975c51313
  | 8, 5 => 0x225d820267c8b85a7089306449ad224d12a464c8975645228265c8ab
  | 8, 6 => 0x265c91128cc8932270997325cbb8225cb9d225cb973a45811404d313
  | 8, 7 => 0x2670f1324448ae26789b326648a4225c9977280bb5644cb11584cba2
  | 8, 8 => 0x22889932660c912ec0991260c8a12eb8c13224ca1770448976a59211
  | 8, 9 => 0x225d2174c5c9b82e2489758b4899265cb972e4503926acb176445092
  | 8, 10 => 0x5444b17545c9112e5cb93565c893225d0912644b9d26904a02879811
  | 8, 11 => 0x2644b9322458112ec89892e45911224d6933e5c8933c7c9912e51591
  | 8, 12 => 0x344c9a358b4c2a22451112c44893640c8912284991465ca173a4c891
  | 8, 13 => 0x26c08932e44b9372d52135a4c991704563326ace9e2e0ce24604ce11
  | 8, 14 => 0x265cb9326616922e4dc9e2244893264cb933a25597464c99112448ae
  | 8, 15 => 0x17
  | 9, 0 => 0x9932644b932244897225c9932e5c891
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 4 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_304 : ∀ i, 304 ≤ i → i < 312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 304 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 312 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304)))))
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
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1241 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 1232 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1241 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608)))))) (range_split (range_split (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 (range_split z7_736 z7_752)))) (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 (range_split z7_816 z7_832))) (range_split (range_split z7_848 z7_864) (range_split z7_880 (range_split z7_896 z7_912))))) (range_split (range_split (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992))) (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072)))) (range_split (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152))) (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 (range_split z7_1216 z7_1232)))))))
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
private theorem z8_704 : ∀ i, 704 ≤ i → i < 718 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 704 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 718 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336))))) (range_split (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416))) (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512)))) (range_split (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split z8_576 (range_split z8_592 z8_608))) (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split z8_672 (range_split z8_688 z8_704))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 43 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 43 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282061491047861681920240737320960000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 4]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [13, 7]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113697__k11_aux

theorem PEqualNP.Outside.V_meta_113697__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061491047861681920240737320960000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061491047861681920240737320960000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113697__k11_aux.upper, PEqualNP.Outside.V_meta_113697__k11_aux.lower⟩
