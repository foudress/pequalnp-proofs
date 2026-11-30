import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113089__k11_aux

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

def dom_106 : Nat := 0x505000005050000050500000505
def goal_106 : Nat := 0xffccffccff00ff00cc00cc0000000000ffccffccff00ff00cc00cc0000000000
def roots_106 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_116 : Nat := 0x110011001100110011001100110011
def goal_116 : Nat := 0xfffff0f0fffff0f0f0f0000000000000fffff0f0fffff0f0f0f0000000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffff00ffffff00ff00000000000000ffffff00ffffff00ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xff88cc0000000000ff88cc0000000000ff88cc0000000000ff88cc0000000000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffccccffff00008888000000000000ffffccccffff00008888000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffccffffff00ff00cc0000000000ffffffccffffff00ff00cc0000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffccffffff00ff88cc0000000000ffffffccffffff00ff88cc0000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffcfffffff0fff8cc0000000000fffffffcfffffff0fff8cc0000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_106
def pairsG : List (Nat × Nat) := [(8, 72), (10, 42), (10, 74), (34, 42), (34, 98), (40, 42), (40, 104), (64, 72), (66, 74), (66, 98), (96, 98), (96, 104)]
def r1sG : List Nat := [8, 10, 10, 34, 34, 40, 40, 64, 66, 66, 96, 96]
def r2sG : List Nat := [72, 42, 74, 42, 98, 42, 104, 72, 74, 98, 98, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72611293964872]
def xsM : List Nat := roots_106.map (· &&& dom_106)
def goalM : Nat := goal_106 &&& dom_106
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcfa17d11
  | 4, 0 => 0x52bf0afa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x50500000000000005050000000080800000808000008080000080940000001400000014000000140202000000000000020200000000505000005050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 107 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_106 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_106 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_106 == dom_106) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_106 goalM u ys) : RunD dom_106 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_106 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_116
def pairsG : List (Nat × Nat) := [(4, 68), (16, 80), (20, 52), (20, 84), (36, 52), (36, 100), (48, 52), (48, 112), (64, 68), (64, 80), (96, 100), (96, 112)]
def r1sG : List Nat := [4, 16, 20, 20, 36, 36, 48, 48, 64, 64, 96, 96]
def r2sG : List Nat := [68, 80, 52, 84, 52, 100, 52, 112, 68, 80, 100, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [105708543823940, 105639623017552]
def xsM : List Nat := roots_116.map (· &&& dom_116)
def goalM : Nat := goal_116 &&& dom_116
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaa8f48d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x880088000000000088008800000004400000044000000440000004400020002000200020002000200020002110011001100110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 117 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcf00ce03df00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcf4ade57dfab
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_116 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_116 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_116 == dom_116) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_116 goalM u ys) : RunD dom_116 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_116 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_116 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_116 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_116 roots_116 goal_116 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_116 goal_116 := by
    have h0 : isConstB dom_116 goal_116 = false := by decide +kernel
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

end S_116

theorem low_116 : Lower dom_116 roots_116 goal_116 5 := S_116.noCircuit

def isoMv_120 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_iso isoMv_120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116

namespace S_59
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (19, 51), (24, 56), (25, 57), (26, 58), (27, 59), (34, 42), (35, 43), (35, 51), (40, 42), (40, 56), (41, 43), (41, 57), (48, 56), (49, 51), (49, 57), (50, 51), (50, 58)]
def r1sG : List Nat := [10, 11, 19, 24, 25, 26, 27, 34, 35, 35, 40, 40, 41, 41, 48, 49, 49, 50, 50]
def r2sG : List Nat := [42, 43, 51, 56, 57, 58, 59, 42, 43, 51, 42, 56, 43, 57, 56, 51, 57, 51, 58]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [45231126034474, 54052753975864]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000000f0f00000f0f0000f000f000f000f00c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 6 := S_59.noCircuit

namespace S_115
def pairsG : List (Nat × Nat) := [(16, 80), (17, 81), (18, 82), (19, 51), (19, 83), (34, 98), (35, 51), (35, 99), (48, 112), (49, 51), (49, 113), (50, 51), (50, 114), (64, 80), (65, 81), (66, 82), (66, 98), (67, 83), (67, 99), (96, 98), (96, 112), (97, 99), (97, 113)]
def r1sG : List Nat := [16, 17, 18, 19, 19, 34, 35, 35, 48, 49, 49, 50, 50, 64, 65, 66, 66, 67, 67, 96, 96, 97, 97]
def r2sG : List Nat := [80, 81, 82, 51, 83, 98, 51, 99, 112, 51, 113, 51, 114, 80, 81, 82, 98, 83, 99, 98, 112, 99, 113]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [73749474009680, 73817925046370]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x88a30add
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000f00000000c000c000c000c000c000c000c000cf0000000f0000000f0000000f0000c000c00000000000c000c00000000a000a000a000a000a000a000a000af000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x3c0ff00798fc003e3e0063833236d7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8ff42f9afca5febeb46ba33276d7ff5b7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_122
def pairsG : List (Nat × Nat) := [(8, 72), (10, 42), (10, 74), (16, 80), (18, 82), (24, 56), (24, 88), (26, 58), (26, 90), (34, 42), (34, 98), (40, 42), (40, 56), (40, 104), (48, 56), (48, 112), (50, 58), (50, 114), (64, 72), (64, 80), (66, 74), (66, 82), (66, 98), (96, 98), (96, 104), (96, 112)]
def r1sG : List Nat := [8, 10, 10, 16, 18, 24, 24, 26, 26, 34, 34, 40, 40, 40, 48, 48, 50, 50, 64, 64, 66, 66, 66, 96, 96, 96]
def r2sG : List Nat := [72, 42, 74, 80, 82, 56, 88, 58, 90, 42, 98, 42, 56, 104, 56, 112, 58, 114, 72, 80, 74, 82, 98, 98, 104, 112]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [72680278216776, 44093248000056, 105657039727176, 72782954776674, 72740407758920, 72680111360080]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x95745bd494313c4024ac2c94
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000a0a0a0a00000000000000014141414141414168002800280028002800280028002805050505000000000505050500000000a0a00000a0a00000a0a00000a0a00010101010101010101010101010101010028002800280028002800280028002d050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xeae174752c6885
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
  | 0, 0 => 0x1f007fc03ffff000e79f83fe0000f07e0730796fff1863fc0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf00574015aa2455ef9fc3fea28af47e0f30f96baa1063fea55d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfdd9de2f89219d187b72b67053eefe4331759021
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_106 roots_106 5 s ws hint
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

namespace S_123
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (16, 80), (17, 81), (18, 82), (19, 51), (19, 83), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (34, 42), (34, 98), (35, 43), (35, 51), (35, 99), (40, 42), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (50, 51), (50, 58), (50, 114), (64, 72), (64, 80), (65, 73), (65, 81), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (96, 98), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113)]
def r1sG : List Nat := [8, 9, 10, 10, 11, 11, 16, 17, 18, 19, 19, 24, 24, 25, 25, 26, 26, 27, 27, 34, 34, 35, 35, 35, 40, 40, 40, 41, 41, 41, 48, 48, 49, 49, 49, 50, 50, 50, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 96, 96, 96, 97, 97, 97]
def r2sG : List Nat := [72, 73, 42, 74, 43, 75, 80, 81, 82, 51, 83, 56, 88, 57, 89, 58, 90, 59, 91, 42, 98, 43, 51, 99, 42, 56, 104, 43, 57, 105, 56, 112, 51, 57, 113, 51, 58, 114, 72, 80, 73, 81, 74, 82, 98, 75, 83, 99, 98, 104, 112, 99, 105, 113]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [106803642386530, 72680030286672, 44196039308074, 106760827850824, 45197054595128, 38600001604138, 73783934732370, 54052753975864, 38600001605683, 73882349555810, 73882617995856, 54027085163059, 73784084811848, 73818058672226, 73844198494280, 45231934425130, 55092676020275, 106868201705570, 38599696529450, 45230756935722, 54053292755000, 55186725423155, 29803233815112, 73818059591778, 105656789183304, 38600001603635, 45196531425848, 72680128203088, 72611310807880]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 2
  | 5 => 134
  | 6 => 900
  | 7 => 569
  | 8 => 43
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcc6a371d3860a887
  | 5, 0 => 0x74b9c2846970a5df672d5a8166a770b9665e5aa26524170664f681b063379ae3624f0f55621feb6f61148c4660f87bff607073b65e3b8ef55d7832485cd39d07590bf03858d0e43f537a66e5534b111251f8df005171e0fb4fd1bc634f0e133a4e0752614dfb83a44d6b77844d5f77bb4c72c8ac4bb951494a4b968747a33f9f46417542462ba87c44d55933448aaf70431f1a4b426465bf405b35043f3134f239d06a4338bce5cb32f0a183273ef49426c4e1d5259a7048251947d62209b79d207281ea1e0d43741c80d47a1bee204f18c0e4df1839860515e097af1539698412091a4e11f054ec10aad8ae0e5fbe9306c728e306bc09b204388875040d3a12
  | 5, 1 => 0xf00964abefc8c3c9ef89461bebc2fb03eaa8b263e894c443e7c281aae73c4fe9e4ec5e96e0ec397ddd7576dedcc5e3bad9834136d6ee6e1ad3d35b40d304146cd25a694ecf460d2dcdee273ecd8b8c9acc693422cb6ee38ecb58034fca4d720fc5190814c2771597c096d02dbe567b18be4da233bacd587cba4c300ab9db2b06b8d46a2db2616b82b0cf8d19ae68c7c0ad7351deab50a9d8a8f239f2a7062671a60ef80da5ddc0e2a5ab7743a1717ed29e7f1a1b9dd180519b5f92d799d76f9598022d9a9661123e95d1061e9527d0b093d2cb119072810f8ea703dc890aeca387ac233486e07e9386bb381b8508a38b812274657d6c30eb7d56b22d76d70ddc
  | 5, 2 => 0xfed3430ffaaaa2f7fa522b23f752d3a3f26e1ca1f0df13a4
  | 6, 0 => 0x10bb7a9f10b33a1f109cc8ef1033b1430fb6d46c0f05d05a0ed1cf290eccbee10e899e580e74a1110d4befcd0d35b36f0d233ae70cb3678c0cb0a62d0c22a4c00bd572eb0baed0a30b4485e30b2e5f900aa227f00a89d1570a5ae2dd0a2e9a9309f21d9709aeef5b09ac6b51092fc9eb091d418308a222fb083f47b40839435d0822b262081d5511075b4ebc0721de3906c31c8806b63296060e0a0b05aa185c059fb07d0581444d043b8456040adae903feee0003cb7e8803855bd5035d20d10352cc5802c580ca02b59c2902a7ba0a01a2faf8019c56300198dd860180e95e013c5a61012ff42d0112eed801071bb500962940007182710058fbd2004cd863
  | 6, 1 => 0x21e2ec4b21d1cca0215c430121571e2b21556d2520cb8b2520002e651ffba8501fcf69631fa0b80a1f5bdcbc1f40f3c41f3aa7991ee6e86c1eb28bb81e6611c81e4628e61e3e87d91e07a5031e077b601dd463f01d68c81c1d1249fc1cd9d4cf1cced13f1cb4a6c01c9152101c4be7b21b4349b91b0915271ae1b88d1aa7ca5e1a8a0a2f1a7da1791a613ac919cb83dc197fa945193c889218cf9a8c184864b018379b5717d1c383177ca3371754c8921748944c17443fc617337ed2172fd9a8165a12fa1627f1631626b27215e7169a157e1dec151f7c2f151317a8149ff353146846651463587c140d0c2b13f8ae2e13efe8fa139299821277018f120194a7
  | 6, 2 => 0x31c96c693189bcf6311ac2d030e4bd01308a2cef308a2a8430557bc43034bf7f2fd1e4382f9b17d62f993c9d2eb97ce52e8c39942e82a6492de75b2b2dd8bb682dbcfe092db6afd52daad9ec2d7245542d5ab3762cae80c02c3cb4062c3735b52c1006552beaa13f2bc7c3ba2ba3b68d2b955fbc2afd196c2ac956882a8e50812a3f58b62a15ea8129fdf9c829c187ee29297695292005272917d289290226af28f6d0fa28e0917428b0571b28865498285676c3283c533c280d80ab27e0bc01265d1478261d6e92260bf52e25d83617255693a62555d18e249853fb246c707524495ef423d0112c236e7841235fa4152281c9322261d8c021fcb89021ecd5dc
  | 6, 3 => 0x448aaf70440986fe43e9740a43e829e243771317435caf9d42eea0b0429e7d98428c0c594237e6d741d0df6241ad4ada415429b340fa7f8040ca5cf44089ce0b4045ac4d3fd23c203ef06d8d3eb51c353e9bcb4d3de099023dd727943db94ef63d78a00c3cd906cb3ca66ef83c92ebc73c0289243b390faa3b1dd9bc3afeee213a87f8523a87f5e739741860392392e238d5713c387b2a4138259aae37de341c37abcd053738eb9f36f230e036cd3d7836beeb7b36a90ea63675d0c136211151360dd1b8360c8f92355ed11b355d00bb34f3007434b750d2348c1be433d5f4b833901945335a84b332e787b232bec77032591c0c325442263239c0e831de8764
  | 6, 4 => 0x5b46d3af5a9824775883a1e65878ed5d57f1a12357d28823573174eb56c5bbc3569c0c2d55e47c3455021a4154f00bfc54d30c8d54b4269054a4de8d54837ddb5431a2d35338ab5b52e13bb152d00a3452b750bc5257d5305246269851f2f4ad515d91655140a8d45083c9ec505c31574f00d2814e4d9c5b4dd4bcc04dc9b2254d86ff3f4d78d07e4cd79a534cc529144cb4b6b34c040f214bbfae5e4bbb69e84af240994ae0ba1f4ac2eac64ab8bb3e4aa7132a4a3d51cb4970b8b44939781f490f600648e9baaf48bc5e6248639839483a92844810444f47e6f60647e37316475ae2c0474145b9472c726f46f709a445ffb9b845fa763245f7e52745155f0c
  | 6, 5 => 0x6f83dcec6f7917c86f2725016def188f6dedafa06d83ce3d6d74d1d66d3ddb836d3ac4536cd697a76c89aa906c7012c46c1b6d486be897586be006a46ac7a9d36aafed866aa990716a62472a69ff48ef68fa00b968c5cf49685c7378683f4c2d68002709676e73296652201c65e1e56a659468ba64b604626490e90b644bab1a638602da62ff9c6162a201bf6293376d628bdf2d628143c862514dae624c5389623eeec161d7fbed61957e8661856cbd617c07b860e87f9360d987d160bb318e6076d0cb603be033603460735f9a3acd5f53eeea5f283ca45f172d285ef0e93d5ede5ae15e27dd905d51035e5d38037b5d218ec55c6d1e605c17c0425bd7035b
  | 6, 6 => 0x7fadc44f7f6d0b1f7f51dec47ed0b6527ebd00c67eb66b5c7e6d78737e63a1f97e5858477dbd1e917db2e9097d947d457d588f0e7d5214ec7d18cb5b7c7ac7117c01ae3b7becc1687be6be387b5ca3877af56e857adff5087ab9dc727ab97eba7a928b787a8175da7a716e737a30377c79ade35c796d26cf793b3f7b78bfb59c784bdc18783772d2778dd2ac77807f5877729d397665d0d97632dcab761938ab7608da2875f148fa75955ff37590aa3e757e3c2374f302a074e8f9a874b9908b73fcac2673d1b7e973a80baa7397c962739367117318f83173065b2971fdf26c71eef60571d8b13271b8b87c718eb5f97182f45b708e25c87016772f6fcd8575
  | 6, 7 => 0x93096b0892bcd03491f90ba091f69a5191cdc1d99137406690df352d90a3e3d5901c8fe28fb2179a8f4884a88e3bb8488dfa9d9b8d72c5778d7111ec8d3704d18cdd51ae8c742c0c8c6510fe8c37a1c58c29bfa68ba79f588a9c812f8a8b068f8a4fb53789d8119289b69faa89ab8fb289332994891a9c0c88a49f9f88632d7f880a7de287bd7d9687879e5c877d525b8771392e86ec694c86a61872869ec3098610618585e3732785ca3299854ab945851b0c5b84b74a1d848cc2a283f4a956839cb258839059b3838965f682fa687982be8309822bf443820ea17481d9a6fa8127353181102a97809729118082c657806b2d9e8060e2678051e9d47fd6c7b6
  | 6, 8 => 0xa093aa7da0776e179fdb0ea29fbcb98b9f5a30de9f53a39c9f3a6dc59ed84c509ed0914d9e7e00259e5029b79e311dd49e1295f19df86d5d9dcd239a9dab74a39d559a969d3eec969d2159f29d0d17d79cab9f309c93a0139c38e0f99c1292919be7da9c9b2293909ae8ef549add00909ac783f29a4451e39a01dbb29971b50298e9588698d353c4989e1ded98930bd6988e172f98810c9e983b546b982a874497f868fe97112ddb96deef9696b7b90b9679a2b49670be809662dc61963a03e995beee2895966e54956afda8956602d99520eff194e40c2c94a3b668948e9fba9488d1f294525e5494242d8c9408727e939c7a67937d6ee79374233393536c64
  | 6, 9 => 0xb2453230b227fa8cb2136e9bb2069fd1b1d87c5fb09efd09b03959abb017dcdeb012ce5fafd9b5fdafd8c8feafa51a3eaf308227aefe6c10aea39512ae67d0fcae38c3d0ae29c769adee7611adb6e603ad994a6cad157273ac8a89f6ac21417fabb87bb5ab0576e7aaf8af18aa6c498caa1c053daa1b47c1aa05859ba9d94536a9823401a945c227a93cc1d4a8aec6bca8ac57dfa84766cda8392b90a8349154a80a8ed1a7c98f4aa7c08d75a6f89d6aa66929f9a5dfdda7a5ae1ca6a5ab7743a555101ea5550db3a4eb2b92a469d2b0a43af86da3ffa715a3f0aaaea2bb2a26a28cf180a27ed801a272918ca2689ba3a24747c9a1761a73a10dc442a0dae984
  | 6, 10 => 0xc31a435fc2e6bd42c2e0e9d6c2268afcc2204b16c17f4a58c0d863ecc0d2e3b2bfec839fbf91da05bf71f659bf6ebd4abf64a256bf499a64bf0f077fbedf0657be58567ebe52ed5bbdf11e3dbdeaf5b8bd5ae998bd29a9b5bc431c4dbc374a15bb9bde58baffc826ba0c328bba0c3020b9d19ea1b9353d5eb91c77fcb90f8556b8a16075b89d06b7b8812708b82792ccb80ea9e1b7b4b166b70d0600b6a6a657b6885559b685a3f7b67cbb63b66a7e76b630e756b5fdb4a3b5920bf1b5577a72b5331699b52c0ed3b501d934b486ad7cb4698782b45e9366b45521f8b4351e65b419d0a0b410561db3bb50bcb3b80182b33a8d37b2b47ff0b2b40dd2b2629710
  | 6, 11 => 0xd8cb6a2ed8738f2ed850e609d84a5a62d7c4a955d756c25cd7392bf2d71c30ddd6f4cb2fd625c62cd5428478d50cfdbad4ff43a2d4a3a60cd4a10299d48bbdd6d4887114d4744635d448fc72d42918c6d3f27742d35909f1d30f78ebd2572626d239cfadd224e7d8d2121ea4d1f3fc56d1d9572cd15e5e52cf5e00d7cf1c7cd3cef6e7c1cec96222ce5b8b66cdf104e5cdbfab7ecd9fb8b2cd67a45cccdeb539cbe706b7cba708accb65b441cb4b34f4cb01783fcaca898cca629b58c9bbd98cc9abe350c971d635c9584b3dc94c4f8ac8fb624cc8727329c84cb5e3c76b303fc60a6f12c5e919e1c5905883c541b835c4cb96bfc45a0089c3b04ee8c369d8f9
  | 6, 12 => 0xed510457ed3f3f1bed39b217ed080876ec645d1fec0898f9ebd3534aebd2af47eb70fd04eb4488efeb2dfe07ead82026ead2cee1ea8f9d67ea26060ee9b6660fe997f36be8c51aece86f48e7e83cfa1fe7ea38f0e7e5e327e7c7b707e7588b18e747dedde735893ce70c202ce6d4c7dfe65dfbf7e6586b9be6157938e56e305ee53b6d70e475001be4152344e3bc8979e3b8beb7e3aa55a3e35e1003e307a4f4e2c13769e2bea814e26691bce225a0bfe16e1131e1522d2ee136f755e0f29692e0e65077e0c419b9e0c1cc36dfbc6aa9dfb89aacdfb61174dfb522a0df62b0a2df42654addec6d8ddccb0a38dcbab0f7dc865482da3be360d9603e3dd8f4b324
  | 6, 13 => 0xff323123feaebfbefe9714fffe3b77fafe33e366fdc8b306fd36b8e8fd223201fc9d0594fc80f1a0fc045832fbff014afbe0be6dfbbb4960fbb06229fb8513c6fb70fba1fb4d9391fb482792fae112a9fadfe69efa98c59afa72a3baf9e8ec96f9c886c2f951fc4af93d1185f806cd71f7d7b04bf7a52f95f7412531f7184cb9f7152375f6f6d772f6cff0a7f674d099f64b1cc3f59d72e4f56ec867f5671ac2f564778df53465c0f51ccd03f46d33e1f423d171f4144e0ff38740def33a7bdbf317a14af2fe4c66f2b742dff25476f9f21b762ef1822ca5f14a353ff132e9bdf0ec3459f0e34746efeb2133efb78f61ef8461e9ede97e99edb9a14aedb68a1a
  | 6, 14 => 0xffc7b7c0ffb123f8ff90b6baff55e9be
  | 7, 0 => 0x19a3f21b197aebee195ac5ff1905db9c18aca1a818a376aa174e6197174266fd16da8b0f16283dbf15fc966e15e7169a159fdd6e157f5514155ce7de150b99b0140d0c2b13f04d2b1368e6a612d358fd126203a0121fa41211d9147d112e08301117d84d10877f100fe501130e74a1110e6716ed0e3f29530e31fe6c0e0bfe4b0dfdec970de813b90de7df710dd1ecae0d8d18330d6fd83d0cdcbfac0cc883210c1976230bdf69080bc379b30bb10e720b6e18e20b5cbab709eedb4308d58d9a08ae2ca306b4283b05aa185c0550de6804f9368d04c3c981049b149b0438395403691b930353fb780336bb8202cc7a7f0247e62b016debbb012ff42d00d6ba39
  | 7, 1 => 0x37abcd053752931137390c443733800436f5cea4368278b43623bdfa3500f0fa34f079c034ce2f2833d950b232085485316df3dd30ebf2142fd3f9992fbdc9b62eb0c5532e8e2d512e6a0a942e13187e2dbcfe092cc06d712c76eb412c3c2ef52c25f2972be8f0792a64c9092a56ffdb2a4cf9df2a4789132a34c50b2a140a4b297a107f29566118289f2e83280d80ab27c7ff57279b11302712f18a26ca6ecb24ea1f08249a578423b408a9231b9041229b70a421bafd0621b5bff22020335520170cbb2013dd241ff75add1fa36d301f5895b51ea163201e4628e61d500fcb1d01a1091cf98a011cce6d5a1b1cd72c1b06a7491ac3ec721a613ac91a436fe0
  | 7, 2 => 0x555f5b1755286a1d546f86865436adcb52bead63529a7f28515430d0513237be5124d7dc50ae45ee50a43cf64fbc899c4ed43b7f4db83a234cd79a534cc5f5ae4c37fae64b30b7fc48ee38f048e6955d482f38a64819b5bd4810444f47346c5b4724aab546a6719345899ee44585555344e8fe074463b849441ecddf435caf9d4293be18425eb76941e4e9c04172085a41224f004113c346408bb97f407147b04045ac4d3fdb71ed3f074be33efebc5d3ef06d8d3ed2bc743dd727943cf7e42b3c999f173c0289243bf723813acd987f3a927a4d3a667a6439fb7ab839f6e67139ef1cf93977a1dc396d7ff038de045d38bbc304384236a83817ed5937f61ac4
  | 7, 3 => 0x76c2c74b7621b413760d8be27556c2a6753b6538752ac2bd74ba5f89741bfee37373bd03731577ef725ec2797257cebc72274a8c71f1158671a78fe47181400770e500836fc3b5cc6f0a91e26e28f4d16e1f086e6cc4fbe86c9904396c7bc4436ba57a5d6b7485da6af44e496aafed866a4add8f69f77e266888fc6b686708a867d51b3e67d039c66792710b67101d2c66cac20364c22747645d109f6430efb863f7cd666360710c62ce2b1d62b20a18602f6f5a5fe2ec705f1474c25ef734cc5ebc9a965e97af495e5e55825e1dbdaf5dc9f9d05bdefcb95b96ae2059cb9d27590d583a5886b91657b68b4f574e29205724fb5056ce9747569c0c2d55d9716d
  | 7, 4 => 0x9060c6da9015f7a18ff8e6528f89111b8f28ea918e2dc6118d0ffddc8c9a536e8c8141ed8c6510fe8c5542048c35c4f78bf484ca8b7e43008b6051ec8ad045cc8a8805ea8a34a9e88958e5e588ef8817881bbd8988071dbe87f63b4c87db1dd586e590be8662fb778638627485dcdae685d48395852166c1849e699d846a0a0a83cfc13f83b2814983af7b7983a6438a83467d8582e80c8e82bff4af82ae7de081a7a2db80f08819800865687f637f2f7f463f397f2c1f5b7e4a996a7e1df2267de128657dcc87917c2515ef7bd4566e7baeaf097ac742837a9a84097a0c894179d1f5dc79b4b5e6795180ae792a09d478bc221f77b8d3df7773e10e76d8e6a8
  | 7, 5 => 0xad1acd94ad061b83abcd4d6dab4c298caad2c5a2a9cbd429a99fd440a911690ba8da9b51a82368bca816d6f7a671fdb4a6668392a63bc41aa5bc7f85a5771cdaa500a0ada4ffe906a4e3d39aa43af86da3aa94e7a33532b4a28cf180a2577732a0f0d5c6a09204afa08fa2eba02431939fdd052d9fb105449edcd3239eb4bd4e9e5d4a479e26c2869e1337e99dad3fee9d25f65a9c2360db9add00909a3a991f9a2645809a09efa999f6b1b599dd9aca99ac9e579902d277980b843197ea1b9d970475319691d7889670be809662dc61965ec548958a6fa5942378e4936c464f935b83fa9359130c9257933691f69a5191ec2aa491b101dd90df352d908ea872
  | 7, 6 => 0xc8727329c72c4052c52d7750c4df7e10c498b4f3c48117bec470e624c4454f46c4454cdbc35efe00c2e660fbc2e0e9d6c14e80b3c0733c00bfcb28acbe82f696be56f6adbe4972d8be45c73ebde62b99bc9bb3cbbc791d33bc11991abbff4f8abb9bde58bb7154c2bae1b2adbad819c4baa9e5f7ba27c788b9c91325b8e5c5a5b8be47cbb82792ccb7ce58d8b71ac66cb6ac9533b6970836b5a7f833b549f4efb486ad7cb3bb50bcb3997487b381e50cb36216c8b313b80cb277a1dab26dae0fb243ab8cb210808eb1f9aa30b18409d4b18285c6b0ddb2dfb0398f7dae84dfb4ae38c3d0ae29c769adf49517add08d75ada8c10aad4c55b8ad3b9333ad380d8a
  | 7, 7 => 0xe490ca19e369d59be2ff1316e2f3d800e237fda9e1ee937ae18fdf17e10fcd1fdedcc2c7deb2413adead62f0de82192dde623581dde34c6addd3771bdd61da18dd4895a6dcced7c4dc60f330dc5a80b0db34632ddaef8eb2dac6ce78da6193ead9a1dbc8d969283bd94fd760d9050904d717d1f4d6553734d64caa49d5a42fe4d59e4319d3f81c5dd3259ac6d2ab8fe4d1e8f524d1b83b88d15246cfd137edd4d13506d9d12a0bb5d1241eead1202538d11839b4d0bea8d4d0b671f7d028772fcfeb68e2cf4a147bced5f139cd1a0691ccdeb539ccd822a0ccbdc9a5ccbae2aacc576bd1cc03978acba66481c9f7ef36c9a79b7fc9a4c1e7c9182312c8bc1351
  | 7, 8 => 0xffd68f9ffea6509cfe525650fdd244f0fdbc150dfd50be05fbbb4960fba95028fad4fa85f99db6f8f97249a8f95820c1f941f0def9142fe4f8554b32f81255a2f7e95c25f7c73f88f7aafa6df7412531f73a998af73944c0f6630dacf6470184f60c7005f5f9d2caf5995c87f4fa8aadf43f5995f4168e98f3ef82caf3db2703f3983173f2e8d555f20664a7f1e4de4ef11f3858ee9cd90bee7f9915ee4e3fffee47ca5bee12287bed813fdaed69d689eaff1a92eac16df2ea063cdae9f1b767e998044ce9937253e8fa0659e7793745e6f3cdb2e6f22dbbe690c685e593c427e4ae0a0f
  | 8, 0 => 0xe388f41bdaef8eb2da6193ead717d1f4d2ab8fe4cd1a0691c8bc1351c8901368bfe114eeb313b80cb25c8577a097e2039c90aff190717f2f7dacd9be7d4e94aa60d528e860128e285f6186d85ae762a9569c0c2d4e9cd50441e4e9c0418bafcc3f074be33a0d165439f6e67137f61ac434901c96344d270631d42deb2a4cf9df249a578423b408a9202033551a1e1dce17019fdc11d9147d0d8d18330d6fd83d05e26ce301e4172800801e3f
  | 9, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505050505050505050505050505f0f00000f0f00000f0a000000000000f000f000f000f000f000f000f000f00c0c0c0c000000000c0c0c0c00000000f0f0f000f0f0f000f0f0f000f0f0f00f0f0c0c000000000f0f0c0c00000000f080f080f080f080f080f080f080f08f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xc0c0c0c0c080c080c0c0c0c0c080c08f0c0f0c000000000f0c0f0c00000000c080c080c080c080c080c080c080c08f0f00000f0f00000f0f000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af080f08000000000f080f0800000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f0000000000
  | 0, 2 => 0xf000f000f000f000f000f000c000c00f000f000f000f000a000a000a000a00f0f0f0f000000000f0a0f0a00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0000f0f00000f0f00000f0f00000f0fa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00f000f000f000f000f000f000f000ff0a0f0a000000000f0a0f0a00000000
  | 0, 3 => 0xf0f00000f0f00000f0f00000c0c0000c030c030c030c030c030c030c030c038080808080808080808080808080808f0a0f0a0f0a0f0a0f0a0f0a000000000000000000000000f0f0f0f0f0f0f0ff0f0f0f000000000f0f0f0f000000008080c0c0000000008080c0c00000000f0c0f0c000000000f080f0800000000
  | 0, 4 => 0x303030303030303030303030303030300500050f0f0f0f000500050f0f0f0f00000000f0f0f0f000000000f0f0f0fa0a00000a0a00000a0a00000a0a0000f0f0f0f00000000000000000f0f0f0ff0c0f0c0f000f000c0c0c0c00000000f0f0f0f0f0f0f0f0f000f000f000f008080c0c08080c0c08080c0c08080c0c
  | 0, 5 => 0xc0c0c0c0c0c00000c0c0c0c0c0c0000c0c0c0c0c0c0c0c0c080c080c080c08c0c0c0c000000000c080c0800000000f0e0f0e000000000f0a0f0a00000000f0a0f0a0f0a0f0a0f0a0f0a0a0a0a0ac0c0c0c0c0c0c0c0808080808080808f0f0f0f0f0f0f0f0808080808080808f0f00000f0f00000f0a00000f0a0000
  | 0, 6 => 0xf0f00000f0f00000f0f0f0f0f0ff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a80808080f0f0f0f080808080f0f0f0ff0f0f0f0f0f0f0f0f000f0000000000a0a0a0a0a0a0a0a0a0a0a0a000000008080c0c0808080808080c0c0808080830303030f0f0f0f030303030f0f0f0f8080808000000000808080800000000
  | 0, 7 => 0xf000f00000f000f0f000f00000f000fa0a00000a0a00000a0a00000000000000303030f0f0f0f000303030f0f0f0ff0f000000000f0f0f0f000000000f0ff080f080f000f000f080f080f000f00f000f00000000000f000f0000000000c0c0c0c0c000c000c0c0c0c0c000c00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
  | 0, 8 => 0xf000f000f000f00000f000f000f000ff0f0f0f0f000f000f0a0f0a0f000f00f0a0f0a0f000f000f0a0f0a0f000f00f0f0f0f0f000f000a0a0a0a0a000a00a0a0a0a000000000a0a0a0a00000000c0c03030c0c03030c0c03030c0c0303f0f00000f0f000000000f0f00000f0ff000f000f000f000c000c000c000c00
  | 0, 9 => 0xf0f0f0f0f0f0f0f0a0a00000a0a0000f0f0f0f000000000000000000000000f0a0f000f0a0f000f0a0f000f0a0f007070303070703030707030307070303f0f00000f0f00000a0a00000a0a0000c0c0c0c080808080c0c0c0c08080808f0f0f0f000000000f080f0800000000f000f000f000f000000000000000000
  | 0, 10 => 0xf0a0f00000000000f0a0f0000000000f0c0c0c000000000f0c0c0c00000000a0a0a0a0a0a0a0a0808080808080808f080f08080808080f080f0808080808f0c0f000f0c0f000f0c0f000f0c0f00f0f00000f0f00000c0c00000c0c0000a080a080a080a080a080a080a080a08f0a0f0a0c080c080f0a0f0a0c080c08
  | 0, 11 => 0xf0f0f0f000000000a0a0a0a00000000f0f0f000f0f0f000f0a0f000f0a0f00f0f0c0c0f0f00000f0f0c0c0f0f0000c0c0c0c0c0c0c0c030303030303030300f000f000f000f000f000f0f0f0f0ff0e0f0e000000000f0e0f0e0000000000003030f0f0f0f000003030f0f0f0ff0f0f0f0f0f0f0f0808080800000000
  | 0, 12 => 0xf0f0f0f0f0f0f0f0f0a0f0a0a0a0a0aa0a0a0a0a0a0a0a0b0b0b0b0b0b0b0bf00000f0f00000f0f00000f0f00000ff0f0f0f0f0f0f0f0f0a0f0a00000000f0f0f0f000000000f0a0f0000000000f000f000f000f000f000f000a000a00c0c0c0c030303030c0c0c0c0303030300000000f0f0f0f000500050f0f0f0f
  | 0, 13 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e4040404040404040404040404040404a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0ff0f0f0f000000000f000f0000000000f0f0f0f0f0f00000f0f0f0f0f0f0000f0f0000000000000f0f000000000000f0f0f0f0f0f0f0f0f0a0a0a0f0a0a0a
  | 0, 14 => 0xa080a080a080a080808080808080808a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0fc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f00500050005000500050005000500050000000000000000505050505050505f0c0f0c0f0c0f0c0a080a080a080a08f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f000a000a000a000a
  | 0, 15 => 0x3030303000000000303030300000000f0f0f0f080808080808080808080808b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0ba0a0f0f000000000a0a0f0f00000000e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0af0f0f0f0f0f0f0f0f0f0f0f00000000c0c0c0c0c0c0c0c0c0c0c0c00000000f0f0f000f0f0f000f0f00000f0f0000
  | 1, 0 => 0xa0a0a0a080808080a0a0a0a08080808f0000000f0000000f0000000f0000000000000050505050505050505050505c0c00000c0c00000c0c00000c0c0000f0a0f000a0a00000f0a0f000a0a0000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0aa0a0a0a0a0a0a0a0a0a0f0f0a0a0f0f0000000000000000005000500050005
  | 1, 1 => 0xf000f00000000000f000f00a000a000a000a000a000a000a000a0000000000000000505050500000000f0a0f0a0f0a0f0a0c080c080c080c08000000000000f0f0000000000000f0ff0f0f0f000003030f0f0f0f00000303f0f0f0f0f0f0f0f0f0a00000f0a0000c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f
  | 1, 2 => 0xf0a0a0a0f0a0a0a0f0a0a0a0f0a0a0ac0c0c0c0f0c0f0c0c0c0c0c0f0c0f0c5050000050500000505000005050000a0a0a0a0a0a0a0a0f0a0f0a0f0a0f0aa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0ff0f0f0a0f0f0f0a0f0a0f0a0f0a0f0af0f0f000f0f0f000f000f000f000f00f0f0c000f0f0c000f0f0c000f0f0c00
  | 1, 3 => 0xf0f0f0f0f0f0f0f0a0a0a0a0f0f0f0ff0f0f0a0f0f0f0a0f0f0f0a0f0f0f0af0a00000f0a00000f0a00000f0a0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cc0c0c0c0c0c0c0c00000000000000000000000030303030000000003030303f0f0f0f0f000f000f0f0f0f00000000f0a0f0a0f000f000a0a0a0a00000000
  | 1, 4 => 0xf0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0000000000000000707070707070707b0a0b0a0b0a0b0a0b0a0b0a0b0a0b0af0f0f0f0f0f0f0f0f0a0f000f0a0f00f0a0f000f0a0f000a0a00000a0a0000f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0aa0a08080a0a08080a0a08080a0a0808f0f0f0f0f000f000f0f0f0f0f000f00
  | 1, 5 => 0xa0a0a000a0a0a000a0a0a000a0a0a003030303030003000303030303000300f0f0f0f000000000808080800000000f0c0f0c0f000f000f0c0f0c0f000f00a0a00000f0f0f0f0a0a00000f0f0f0ff0f0f0f000000000f0f0f0000000000a0a0a0a0f0f0a0a0a0a0a0a0f0f0a0ac0c0c0c0c000c000c0c0c0c00000000
  | 1, 6 => 0xf0f00000f0f0f0f0f0f00000f0f0f0f00000000f0f0000000000000f0f0000f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0cc0c0c0c0c0f0c0f0c0c0c0c0c0f0c0f5040504050405040504050405040504a0a0a0a0e0e0e0e0a0a0a0a0e0e0e0ef0f0f0f0f0f0f0f0f0000000f000000f0f0f0f0f0f0f0f0a0a0a0a00000000
  | 1, 7 => 0xf0f0c0c0c0c0c0c0f0f0c0c0c0c0c0cf0a0f0a000000000a0a0a0a00000000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0af080f080f080f080808080808080808f0f0f0f0f0f0f0f0f0f000000000000a0a0808000000000a0a0808000000005050505000000000505050500000000f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a
  | 1, 8 => 0xf0f00000f0ff0f00000f0f00000000000000000000c0c0c0c0f0f0c0c0c0c0c0c0f0f0c0ca0a0f0f0a0a0f0f0a0a0a0a0a0a0a0a80808080a0a0a0a080808080a0a0a0af0f0f0f0a0a00000a0a00000a0a00000000000000000000f0f0f0f00000000f0f0f0f0a0a0a0a0f0a0f0a0a0a0a0a
  | 1, 9 => 0xf0f0e0e000000000f0f0e0e00000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af000f000f000f000f0a0f0a0f0a0f0a50504040505040405050404050504045050505050500000505050505050000a0a0e0e0a0a0e0e0a0a0e0e0a0a0e0ef0f0f0c000000000f0f0f0c00000000a0a0a0a0f0a0f0a0a0a0a0a0f0a0f0a
  | 1, 10 => 0xe0e0e0e0e0e0e0e0a0a0a0a0a0a0a0ac000c000c000c000c000c000c000c00000000f0000000f00000f0f00000f0fa0a0f0f0a0a0a0a0a0a0f0f0a0a0a0af0c0f0c0f0c0f0c0f0c0f0c0f0c0f0ca0a00000a0a0a0a0a0a00000a0a0a0a505050005050500050505000505050000000000c0c0c0c000000000c0c0c0c
  | 1, 11 => 0xf0c0f0c0f0c0f0c0f080f080f080f0800500050505050500050005050505050000000000000000a0a0a0a0a0a0a0af000f000f000f000f050f050f050f05f0f0f0f0c0c0c0c0a0a0a0a08080808000000000000000050505050f0f0f0fa0a0a0a0a000a000a0a0a0a0a000a00a080a08000000000a080a0800000000
  | 1, 12 => 0xf000f000f000f000f000f000f0f0f0ff050f050f000f000f050f050f000f00f0f0f0f0f0f0f0f0c0c0c0c00000000f0f0f0f000300030f0f0f0f00030003f000f000f0f0f000f000f000f0f0f00f0f0f0f0f0f0f0f0e0a0e0a0e0a0e0a0050005000500050505050505050505a0a0f0a0a0a0f0a0a0a0f0a0a0a0f0a
  | 1, 13 => 0xf000f000f000f000a000a000a000af0c0f0c000000000c0c0c0c00000000b0b00000b0b00000b0b00000b0b0000f0f0c0c0f0f0c0c0a0a08080a0a08085050505040404040505050504040404000000f0000000f0000000f0000000fc0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c00000000f0f0f0f050505050f0f0f0f
  | 1, 14 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0af0f0f0f0f0f0f0f0f0a0f0a0f000f00f0f0f0f0f0f00000a0a0a0a0a0a0000a0a0a000a0a0a000a0a00000a0a0000a0a0a0a0a0a00000a0a0a0a0a0a0000a0a0a0a0a0a0a0a0a0a00000a0a0000000030f0000030f0000030f0000030ff0a0f0a0f0a0f0a0000000000000000
  | 1, 15 => 0xb0b0b0b0b0b0b0b0a0a0a0a0a0a0a0af0f0f0f0f0a0f0a0f0a0f0a0f0a0f0a005000f0005000f0005000f0005000f5050505050005000505050505000500f0a0f0a0f0a0f0a0f0a00000f0a000000f000f000f000f000f000f00000000b0b0b0b0a0a0a0a0b0b0b0b0a0a0a0a0000000000000000f0a0f0a0f0a0f0a
  | 2, 0 => 0xf0c0f0c000000000f0c0f0cf0f00000f0f00000f0f00000f0f0f0f0000000000000000303030303030303a0a0a0a0a0f0a0f0a0a0a0a0a0f0a0ff040f040f040f040f040f040f040f045050505050505050505000005050000c0c0c0c0d0d0d0d0c0c0c0c0d0d0d0da0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b
  | 2, 1 => 0x30303000303030003030300030303a0a0a0a0f0f0f0f0a0a0a0a0a0a0a0af0f0a0a0f0f0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0f0f00000f0f0000000000000000000000000000f0f0f0f0000f0f00000f0f00000f0f00000000f0f0f0f0f0f0f0f0505000005050000f0f0f0f0f0f0f0f000000000f0f0f0f
  | 2, 2 => 0xa0a0a0a0b0b0b0b0a0a0a0a0b0b0b0b0000303000003030000030300000303a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0fa0a0a0a0a0a0f0f0a0a0a0a0a0a0f0ff050f000f050f000f050f000f050f00b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0af0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c3030303030300000303030303030000
  | 2, 3 => 0xa0a0a0a0a000a000a0a0a0a00000000a0a00000f0f00000a0a00000f0f000000300030f0f0f0f000300030f0f0f0fa0b0a0b0a0b0a0b0a0b0a0b0a0b0a0bf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0af0c0c0c0f0000000f0c0c0c0f000000f0f00000f0f0f0f000000000f0f0f0fa0f0a0f0a0f0a0f0a0a0a0a0a0a0a0a
  | 2, 4 => 0xf0f00000f0f00000f0f00000a0a00000070007000700070007000700070007b0b0b0b000000000b0b0b0b00000000f0f0f0f000000000f0c0f0c00000000f0f0f0f0f0f00000f0f0f0f00000000f0f0f00000000000f0f0f0000000000f0a0c080f0a0c080f0a0c080f0a0c08f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c
  | 2, 5 => 0x5000500000000000500050000000050505050505050505050505000000000000303000003030303030303030303c0c0c0c0c0c00000c0c0c0c00000000f0f0f000f0f0f000a0a0a000a0a0a00f0f0f0f0f0f0f0f0404040404040404f000f000f0f0f0f0f000f000f0f0f0f00000000f000f00000000000f000f00
  | 2, 6 => 0xf0f0f0f0f0f0f0f050505050000000000000000f0f0f0f0000000000000000f0f0f0f000000000f0f000000000000f0f0f0f0f0f0f0f0c080c080c080c08c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f0050005000f000f00050005000f000f000000000000000000f000f000f000ff0f0f0f0f0f0f0f0005000500050005
  | 2, 7 => 0x3030303030303030303030300000000c0c0c0c0c0c0c0c0c0c0c0c080808083030303020202020303030302020202000000000000f0f000000000f0f0f0f0000000000f000f000000000f0f0f0f00000000000000005050f0f05050f0ff0a0f0a0f0f0f0f0f0a0f0a0f0f0f0f80808080c0c0c0c080808080c0c0c0c
  | 2, 8 => 0xf0f0f0f000000000f0f0c0c00000000f000f000f0f0f0f000000000f0f0f0f0030003000300030303030303030303f0f0c0c000000000c0c0c0c00000000f0f0f0f0f0f0f0f0f080f080f080f08f0e0f0e0f0e0f0e0f0a0f0a0f0a0f0af0f0f0f030303030f0f0f0f00000000f000f000c000c000f000f000c000c00
  | 2, 9 => 0xf0000000f000f000f000f000ff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0cf0f00000c0c00000f0f00000c0c0000f0f0c0c0f0f00000c0c0c0c00000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0ef0f00000f0f0f000f0f00000f0f0f00f0f0f0f000000000a0a000000000000f0a0f0a0f0a00000f0a0f0a0f0a0000
  | 2, 10 => 0xf0f0f0f0f0f0f0f0c0c00000c0c0000f0c0f0c0f0c0f0c0f000f000f000f00f0f0f0f0f0f0f000f0f0f0f0f0f0f00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0cf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a00000000f0f0c0c000000000f0f0c0c50505050505050504040404040404040030003000300030003000300030003
  | 2, 11 => 0xf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0ce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef0f0f0f0c0c0c0c0f0f0f0f00000000f0f0f0f0c0c00000f0f0f0f0c0c0000f0f0f000f0f00000f0f0f000f0f0000f0f0f0f0f0f00000f0f00000f0f000000c000c000c000c000c000c000c000cf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a
  | 2, 12 => 0xf0f0c0c0f0f0c0c0f0f00000f0f0000f0f0f0f0f000f000f000f000f000f00f0f0f0f000000000c0c0c0c000000000000000000000000f000f000f000f000000f0000000f0000000f0000000f00f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0000f0f0000000000000f0f0000000000f0000000f0000000f0000000f0000
  | 2, 13 => 0xf0f00000f0f000000000000000000000000505050500000000050505053030000030300000303000003030000f0f0f0f0f0f0f0f0c000c000c000c00f0f0f0f0f0f0f0f0f0f0f0f0f0f0000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0cf0f00000f0f00000f0000000f00000000f000f00000000000f000f00000000
  | 2, 14 => 0xf000f000f000f0000000000000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e3030303030303030000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f000f00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0ef0f0f0f0f0f0c0c0f0f0f0f0f0f0c0cf0f0f0f0c000c000f0f0f0f0c000c000000c0c00000c0c00000c0c00000c0c
  | 2, 15 => 0x3000300030003000300030003000300f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0cf0f0f0f0f0f0f0f0f0f0f000f0f0f00f0f0f0f0f0000000f0f0f0f0f0000000000000000000000f0f00000f0f0000f0f0f000f000f000f0f0f000f000f000000000000000000c0c0c0c0c0c0c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3014080040180802004
  | 5, 0, 0 => 0x68121e0900140003010143a005000243805020014001b048540a145000081205068014001a02864260050002430050a001400090b81024005000242a140b0014001502850260050003008120880140009080141e005000241c05068014000c05814080050002414050200140009040100e005
  | 5, 0, 1 => 0x2410040e80140009158200800500068500502001400090801408005000081205150014000204814520050006850051380140009028104c00500014401312801400090401048005000240a140908d4001a0488444125018242a210a001800090801022005000684011098014001f0281024005
  | 5, 0, 2 => 0x2410041b0014001a140145c0050002008120980140009028106a00504814680412001800090401066005000680a32098014001b010240a1d50006c340902881400090404862005000241004180014000c028bc24005000300a04038014001a048b822005000242a0516801400091601428005
  | 5, 0, 3 => 0x241c4009001400090a81408005000247e1409001412051a01060006000300a041f00140009028487a005000242a05138014003c0285024005000242005178014001a140502200500024763a0200140009040e424005000240a2e128014001a018e0020050006c12080204940005020486e005
  | 5, 0, 4 => 0x681221171214000c0284862005000300a04180014001a04850244750005450050a00140009230e828005000300a040e80140009228e80800500024741422001400090401086005000242a14088014001a0290824005000300a0412001400090a8145c005000680a140910540028028504a005
  | 5, 0, 5 => 0x68122008801412051d0109e006000400a04098014001a1408428485000301004090014000908014620050003010140913940009268e808005000680a4c098014001b0601408125000242a050a0014000c028106c005000080a14258014000908014940050002492050a0014000c0281066005
  | 5, 0, 6 => 0x6c1256028494000c028108600500024ac051b00140009028804a0050000812052a801400092a01408005000081201028014001a1c14c16005000080a52090014000204814a200500024a005020014000905820080050002420051c8014001b048400a0450006c34051004d400020487422005
  | 5, 0, 7 => 0x24c4142f801400090298424005000240a143000143403048845c0060002410142f8014345e1408428006019747404090018001a04814245c50002408122d8014001b0d0240a2e500024b405068014000902874b20050481474042c0018001a028b82600500024ae0502001400090a88428485
  | 5, 0, 8 => 0x24c805020014001a328502400500024c8050a1394001b0d0a00a145000241c4d0a001400093181428005
  | 6, 0, 0 => 0x681205370a800c000d024286d088018001a028106c13003000361a028484e1360006c34090284862c0004814086c128018000907014281d003000d469028bc24006000240a6b0a10c00c000d0242427088018001b0d0240a04183000d4690a048220060006812680285000c00048146804090018001a0499c0a14003000340902850cc006
  | 6, 0, 1 => 0x6818140904400c000d1e00a140e8018001a04814d827003000361a028102413600068123b0281000c000d0240a713b80180002048142824003000340902048220060006812050a1d800c000d0240a75360018000902850e825003000340902810e60060006812050a1c800c000d0240a71038018001a048502270003000de090581408006
  | 6, 0, 2 => 0x681205021b000c000d0240a14408018001a04850541100300034090285100006000680a390904c00c000d0242829088018001a04814867f003000340902850fc006000680a7d1384c00c000d8681214120458001a04814287c00300012053d8504a0060006812142f84400c003d0240a14121398007a04814f212273000361a048146c276
  | 6, 0, 3 => 0x240a144389400c000d00d0c141b0018001a04a080a040030003409028e46c00600068120b028b800c000d0240a14428018000e028502413003000120b0a0444a006000e004054204800c000d0240a143a0018006f04810241100300034140e84426006001e812050209000c000d8681205020d98001a04a0c0a140030003409410144e006
  | 6, 0, 4 => 0xcd2050204800c00348142812458018007a04814281d27300012050909c4a0060022812050a04800c000d86806860a0498001a04a240a14003000361a04814721260001428240989400c00048380a141b00180009029d4242500300034090e014280060006c3409029f44ec00010240a140e80180009080140812003000340902a2024006
  | 6, 0, 5 => 0x6c34094a01428c000d86816050a04d8000902810242500300034090a24c2200600068120b028bc00c000d02524910a0018001b048380a140930003490028506c0060002474140923c00c000d0244e11470018000902850da2500300034092b014240060006812050a23400c000d0244205170018001b0d024281d08b00034090285118006
  | 6, 0, 6 => 0x6812053a84800c000d014f212098018001a0481c4e1100300012050204934006000240a142f89400c004c8240a12138018001a04840281100300018050a0484a0060006812050a26000c000d86920050a049800094b81428250030003409020451c0060006c34050a24c26c00048152c12128018001a048152a27003000f409028103a006
  | 6, 0, 7 => 0x26412050204800c003d0240a041800180009028513e25003000f40902850664e60006812143984400c00010142812098018001a0a0d8221300300012050a0a84a0060006c340902850a2c000d2793a050a0018001a04814089500300012050a0a44a00600068120b02a7136c0004850d811128018001a00814281300300036090285048256
  | 6, 0, 8 => 0x812050a0d800c000d02c50050a0018001a049780a14003000f4090281066006000240a6b0204800c00010240a14508018001a04a080a2e003000361a0a0482213600280123a0a10c00c000d0240a791b0018001a048bc2411003000f4050a048264e60006812040384400c003d0240a1218801800090405008120030000a140e84c4a006
  | 6, 0, 9 => 0x6812450289c00c000d0240a14530018001b0d024283608b000361a048142855600068129c0904536c000d024286c088018001a048154a27003000340952014280060006812050a28c00c000d01428a2098018001b0d02402050a3000361a04814284b6000680a142784c00c000d86812053c8498001a04814285f003000f4050204826006
  | 6, 0, 10 => 0x2416050a09400c1a2e825580509001c001a140840a14003000f409028106c0060006812050a11000c000d0e00a841b0018000902851562500300154090285024006000680a431384c00c000d8240a140e8958000902851522500300006091d010240060006812050a27c00c004c8240aa8090018001b010240a1409300034a70285026006
  | 6, 0, 11 => 0x2420050a09400c000d00d6214090018001b0d0e00a8409300012053a81c4a006000680a145804c00c000d0140843098018001b0d0240a1457b000340904050480060006812083c84800c00000300a04090014001a0481424ae003000340922814080060006812050a2b400c00048142893128018001a04a08281100300034091085086486
  | 6, 0, 12 => 0x6c34090290c4ec00048142873128018007a04814721200300034050a2e026006001e812080a0489cc00028506c13128018001b0d0254e050a30016e050a0496c00600068069d0285000c0004ad4ac05090018001a04815681200300012050389c4a0060006812050a2cc00c000d86812050a13d80009028516425003000367a0481408126
  | 6, 0, 13 => 0x6c34090285160c000d86812050210d8007a04820081200300036050a048262560006812050a2f000c000d0240a711200180009028bc2425003000126902848620060002428120889400c0004814080712801800095d8140812003000040902851740060006812055c89c00c000d0240a14130018001a0481428ab00300034092301428006
  | 6, 0, 14 => 0x6812050a1cc00c000d02580050a0018001a028506c130030003609028506c2560006870090283400c0004815381212a6d8000902850d8250030003409040503a006002fc12050204800c000d0240a145f0018001a048512a1100300034bd02850960060006812100285000c000d0240a045c8018001a04814ea0700300034821401428006
  | 6, 0, 15 => 0x12100281000a00000680a2009801400a0048e8242700300034031c0143a006000680a146204c00c000d8680a140904d800093481408360030001282028504a006000240a756189400c00048380a14218018001a0482c0a7f003000340902851840060006c34090285066c1a0182442140e801c00c104814081200300012050a0d44a006
  | 6, 1, 0 => 0x6812050a32c00c000d0241014198018001a3c014284300300140091d0102400600068124d0289c00c000d0240a14360018001b0d0240a1450b00034050a328260060006c12690281024c000d025221213801800c904814281200300012050a3204a0060006812053887400c000d014281263b19800090701538120030001205628484a006
  | 6, 1, 1 => 0x33812050a17c00c000d0244212139218001a04a080a140030003409029d58600600068124d0281000c000d0248a14088018001a04848fe11003000340948810240060006810140904c00c000d86812cd028518001a048142835003000120b0a81428006000680a143e84c00c005002420050a00183409028d0282400380034090285198006
  | 6, 1, 2 => 0x812050a10c00c000d014e212098018000204b4c0a1200300012050a3484a0060006812241384400c001c00812050e801800090a8840a1400300034091081024486000240a144a89400c000d0240a14688018001a048202836003000125a0581428006000240a750934000c0004850228e128018001a0a10c22130030019e090285024006
  | 6, 1, 3 => 0x1e812050210c00c000481474142f8018001a04851721100300012d36b0484a0060000812054e04800c000d8681214218458001a048104811003000f40902850864e6000240a140909400c000d024c4141b0018001a0482c0a4a003000361a0482028126000680a140935400c000d01428d4098018001b0d0240a143eb0001214038444a006
  | 6, 1, 4 => 0x240a123f89400c000d0243a27088018001b0d014280709b00012820a814280060006812dc0285000c000d0240a146d8018001a0482d2214003000340925048220060d02442050a12c00e000d00d0c12138018001a049344214003000340902851b40060006812146c84400c00048380a146c00180000049580a1200280034090a35c22006
  | 6, 1, 5 => 0x6816051384c00c0004ab07404090018001a01a180812003000340902851c20060001428430989400c000d0241605188018001b0d01428dd09b00034050a380260060006812df0285000c00048380a121380180009029d40812003000340902851bc0060033812100285000c000d0242a050a0018001a04851ba110030001245028504a006
  | 6, 1, 6 => 0x681205091fc00c00000681205170014000c02850081200300034092685022006000687009028a800c000d0140893098018001a3c0142427003000343804814520060006816050204c00c000481448271280180009070140812003000340902b8828006000240a751209400c000d024081d088018001b0d0253a050a300034054989c26006
  | 6, 1, 7 => 0x6812e70a04800c000d025cc050a0018001a04ad40a36003068ba0902b94240070039012050a04800c000d868120b0289d8001a0909c221300300012050a2384a006000240a145c89400c000d1e00a04090018001b04814284312b0003409090c422006000680a140684c00c00048140824128018001a04810601100300012e30a0484a006
  | 6, 1, 8 => 0x240a3a0201c00c00010240a121380180009029282425003000121502850240060006c34095a81424c0004814ea1d128018001a048d84e11003000361a0482c0a0460006808120884c00c000481428d9128018001a048040a2700300034090292c4e006000240ae90909400c000481428d7128018001a0481428e80030003409029d448006
  | 6, 1, 9 => 0x812050204800c000d0300a79090018001a0481428ec0030003409020d8220060006c34090909c22c003d0240a12139398001a048040a04003000361a04814280d60006812050212c00c000d014287c098018001a0481428eb00300012050a3744a00600068120b028e400c00048143a27128018001b0d0e012050eb00034860a049d4006
  | 6, 1, 10 => 0x680a14093c400c000d8681204090458001a04815442700300034090293c4e0060026412050a01c00c003d0240a04091398ba09028e8081200380034050a1d02600600068128202851e0c000d0242811778018001a04815dc1200300034094108428486000241c0b0285000c0004814081d12801800092d0142812003000340902bb44e006
  | 6, 1, 11 => 0x680a7b0a04c00c000d0247212088018000908014280400300034050a0802600600068127d1384400c00049340a14128018001a0481428f5003000347802851e80060006812080a10c00c0004a44281212801812691081408120038003409538144e006001e818050a0489cc000d0240a750e8018001b0d0240a1479b000361a0481428f26
  | 6, 1, 12 => 0x241c140904400c000d0240ab0138018001a0481428b027300034097c01428006003dc12100285000c00028484e13128018001a04a9c0a04003000f40c0281024006000240a121889400c000006850050a001400090281060250030003409228e8280060006812f60285000c000d0240a0451001800053a84826250030003409028109e006
  | 6, 1, 13 => 0x681205022c000c00048146c27128018001a048140e7f003000340902851f80060006812fb0285000c000d00c12010a001800050204826250030003409029c4860060006828930884c00c0004814ea36128018001a0485024fa003000340b0a04426006000240a146189400c000d86812050a1d18001a04815f22700300012210a0484a486
  | 6, 1, 14 => 0x681205022e000c000d0240aff138018001a028484e130030001205020d84a0060006c12050909c4ac000102416050a0018001a04850a21100300034053a848260060006c12053a8484ac000d025a64d0a0018001a04bf80a14003000361a04814f61460002428240889400c000d02416053c8018001a0481428fd003000340902ae04e006
  | 6, 1, 15 => 0x6812790904400c003d0241605020018001a1c02c0a840030003409028d84e006001a8d2050a0d800c000d86812050a21d8001a028102413003000360902810242560006812053a8d800c000d0240b01090018001b0d024161408b000f40905814284e6000680a143684c00c000d0240a1480001834032e8140812003800ba690281024006
  | 6, 2, 0 => 0x680a141484c00c00010242812088018001a048142904003000340981814280060d02450210285000e000d8680a141204d8000343050242500300034090a154220060006c3409029d424c000d014285f0980180009028e424250030003402048143a0060006812050a40800c000d02402140880180009029f44e2500300034090a12c22006
  | 6, 2, 1 => 0x6818050a0d800c000d0240a14848018000902810250800300012050a04a0e0060006a0c050a04800c00378140812098018001a0481425054db000f4090a048224e60006c340902850dac00048300a0409001800092b014281200300012140e8444a006000680a141504c00c000d0240a041b0018001b0d0240a1213b000366a3481428126
  | 6, 2, 2 => 0x6c340c0285024c00048400a14001398001a048509e11003000361a04a5c0a146001e812040904400c000d4300a1213b198009002850242500300012050a04a164e60006870840904400c000d02428af08801834094e8840a14003800361a04814081260001428930989400c000d0142812850018000b028502625003000340902851de006
  | 6, 2, 3 => 0x240a040942c00c000d86812050a0a9800a0048e828d9003000361a04814282960006812050943c00c000481428511280180009560e82812003000f0050a0484a006000240a148709400c000d0249a3a0a0018001b0d0240a142fb0003409698141a006001bc1205020d800c000d0241012138018001a048161a2700300034090a28822006
  | 6, 2, 4 => 0x6812145804400c000d0240843088018001a06020281200300012d307358240060006816050a04c00c000d82416050a0958001409044262500300034090284a20006000241c050a04800c000d9bc1205020498001a048200812003000361a028503a1360006812050243400c00500247414038018001a86014081263300034092189c22006
  | 6, 2, 5 => 0x2428360889400c00048142855128018001a0281c4e13003000345d048143a006000240a3a0209000c000d0400a1409801800093482c0a040030001201028504a006000240a142589400c000d0240a148a00180009029e42425003000340902810b00060006813130285000c000d0240b12138018000988814081200300000090a81428005
  | 6, 2, 6 => 0x6c34090581428c000d0502411098018001b04850241112b00034050201c2600600068129d0289c00c000481428128c8018001a02850e61300300034090a0cc220060006812148c04400c000d0244214039218001a0481429170030003409028b86c00600014286c0989400c000d01508128b0018001a04814291500306812051d0509e007
  | 6, 2, 7 => 0x6c34090801428c00049a40812088018001a04a740a0400300012050a4784a006000240a142789400c001c0150812128018000902850251d003000340902852380060006812051104800c000481428af128018001a2e8240a30003001320902850480060046c12050a17c00c000d86812050a24d8001a028bc241300300034098d01424006
  | 6, 2, 8 => 0x6c34050a0d826c0934ab00a0409001c009904814291f003000040902850240060006a180b028518cc000d015381209a6d8001a02850d8130030003409028bc6c0060006c12050a1b04ac0004a9c0a14128018001a048506c1100300012053a90c4a0060006c34090281c4ec000d4300a14258018001a04851421100300012050a2884a006
  | 6, 2, 9 => 0x6c3409028bc24c000d0240b251380180009028502459003000361a04850241160006812500285000c000d86812050201d8001b608240a04093000132402850240060006c340902850e6c00918240a12138018012204814081200300034099081428006000240a3a0207400c000d024160590001800090290c4e25003000361a04815ba276
  | 6, 2, 10 => 0x6a1814090458cc000d86812050a1b18001a04814ea4300300012051d04862006000240a3a020c000c004c8240a140e8018001a048142926003000340902890fe006001e812050204800c00918240a04090018000902851602500300012050210c4a0060006c340902811bac000d02504140b0018001a41014281300306806090588428007
  | 6, 2, 11 => 0x6c34094101428c000d024a8050a001800050a048262500300140091d0e4240060006812050a4a800c0004ca4281294001800090285066250030003428028506c0060006813200904400c000d024290d088018001a04850fa1100300012050401024006000241c050a01c00c000d49c0a141b0018007a04814285f00300012050a2e04a006
  | 6, 2, 12 => 0xd00cba050a04800e002e9a40a140900180009028102528003024d2053585024007000240a3a020d800c00048142836128018001a04814252d00300012050a2844a0060048c12059604800c000d1e00a14038018001a0482c0a0f003000340902851f20060006828114704c00c000d0e00a14258018001a04814292b0030000a3a0204826006
  | 6, 2, 13 => 0x69a6d60904c00c000d868121408a39801230482c0a1400306806094108428007000681205139d000c000d0240a9c150018001b048147404093000360902850242560006812050a4bc00c000481408125b0018001a1c14c0a1200300034092b814280060006828070884c00c000d0240a149700180099028502413003000340902874fe006
  | 6, 2, 14 => 0x6812d36b0d800c000482028121280180009028521a2500300012050a1f44a006001e812050a01c9cc000d0240a149a0018010c028502425633000340902ccc24006000681205021d000c000d0240a14990018001a048502531243000340902852600060006c3409028512ac00010240a14038018001a04a742811003000340902be4fe006
  | 6, 2, 15 => 0x4090287400a003d0240a04038018001a0482c4e1100300246090a048220060000034090288000a00048508611128018001a228142813003000361a04851ba116000680a123f84c00c0050024741412001800090285270250030003409028526e0060006c34090a01c22c0004816401212801800090285025089b300013350281024006
  | 6, 3, 0 => 0x6812140684400c000d0240a129e8018000902850253c00300012050a04a760060001428070989400c000d0e0121d088018001a04884282424300034090285274006001a8d2050909c00c000d0144827098018001a0482c08110030001205388484a0060006812051b1fc00c0004ce40a14128018007a048145e12003000361a04b4dac126
  | 6, 3, 1 => 0x6813430285000c000d02672050a001800094e8142825003000d4690281024006000680a145c84c00c005002474140e8018001a04d080a14003000361a02850861360050412050909c00c00048168004090018001a02810481300300034090284a7e0060006812059f0d800c001c0241c05090018001b0d0248a050a3000361a04814247f6
  | 6, 3, 2 => 0x2416100281000c000d0240a29138018001a0481428d40030003409029f4fe0060006c3409028904ec000d02428f3088018000902850254600300034090297c4e0060006812147904400c00000241004090014001a02851ae1300300034090284a8a0060006818050909c00c000d0240b44090018001a04a5c0a270030001215028506c006
  | 6, 3, 3 => 0x6812050a52400c000d0240a04148018001a04884281d243000120b0289c4a0060006c34090281048c000d02690050a0018001b0481428dd12b000340902810be006000680a1d1384c00c00048380a14288018000905814ea25003000340c02810240060051c12050a04800c000d0252e05020018001a0292824130030003609028500e256
  | 6, 3, 4 => 0x256a050909400c000d024a60b0a0018001a048169812003000361a0481428d960006812920285000c000482c0a04128018001a04d2c0a0d0030003438048040a006005280a140909400c00500e82812098018001a028103a130030003409029286c006000681214089d000c000d0240a1d8b0018001b0d0240a14473000361a0481428b96
  | 6, 3, 5 => 0x680a041804c00c00048484e111280180009028e8084300300140091d0506c0060006812640285000c0004814280d128018001b0d0240a1d13b000340905814ea006049a40ae50204800e000d1340a1409801800093a84822250030007009028744a0060006c34090292824c00048380a14120018014e048140812003000134d0281024006
  | 6, 3, 6 => 0x2408120889400c000d02420051380180009029d4d82500300036a0048e828126001a812100285000c000d1e00a14120018001a108502413243000361a04814081d60000c04050a04800c000d0240a14928018001b0d025f0050a3000340902a4c4e0060006812140953c00c000d0142431098018001a0482c0a27003000d4690581428006
  | 6, 3, 7 => 0x6c34092681428c00048142812a90018001a04814295100300034051b09c2600600068180b0285000c004c8240a14218018001a048146c3100300012053609c4a006000240a147989400c000d0240a04498018001a048510e1100300012050a3c84a0060006812d60954000c000d0241605020018001a048280a140030003409040500e006
  | 6, 3, 8 => 0x6812100281000c000d0504811098018001a04814e62700300034093a84822006
  | 7, 0, 0 => 0x6812ac02810240070006c35530481428127000003409020482200600338340902810240070055434090285024007001bc34090a04822007001e834090285048007001e83409029e4240070006aa80902850240070000c12050a0484a0070002442050a0484a0070006812054e010240070006aa609028506c00700280340905814280070000034090909c22006003383409028484e007
  | 7, 0, 1 => 0x68070c028502400700069200902850240070006812051d0484e007000680669028502400700068060902850240070006812210285024007000680a141b04826007000240a1409094004870d00c12050a0102400800024d2050a01024007000240a14360484a00700068120b02850260070006c340905814280070028034090a048220070006812100285024007000680a146b04826007
  | 7, 0, 2 => 0x12053a8484a0060056034090285024007000003409029ec280060006c340902851ac1270006812051d01024007001e83409028503a0070006812050a0484a00700068120b0285000c670006812d3058142800700068f0090285024007000240a14090444a00700000340902850e80060006812050a3586c0070006812050a55c240070006812050a048e60070006813560285024007
  | 7, 0, 3 => 0x6812059005024007001bc12050a0484a0070026434090285024007000003409058502200600338340905814280070006ab409028502400700068121409046b20070006812050a0d82c0070006c3409028506c12700068120b02a70280070006812050a1b0240070000012050909c4a00600068121409044260070006812050a049340070006c34090a048220070046c3409028506c007
  | 7, 0, 4 => 0x68129c0a048220070028012050a0484a00700000d46902850240060006806380285024007001e834050a048260070000034050a09026006000003409029d424006001e8340902850660070006ab60902850240070006812050a10c004e700068120535850240070006812140904400c670006812d30a048220070006812820285024007000001205020484a0060006a18090285048007
  | 7, 0, 5 => 0x340902850520060006cf41a048142812700000361a048142824600000340902850be0060006a1809028503a007000240a860a0484a00700000340c02850240060000034094b81428006001e83409028506c0070000034090281024006001bc340902850240070006806091d050240070033834090a04822007000681205388502400700000340902850da006000003409028484e006
  | 7, 0, 6 => 0x6812050a01c4a00700574340902850240070006812bb0285024007000e00409028502400700000120b028504a0060057034090285024007001a83409028504800700000de0902810240060000034050a074260060006870090285048007000680609028500e007000240a140904c4a0070028034090285024007000681221028500e00700000340902850540060006c12050a0484a007
  | 7, 0, 7 => 0x1214090444a0060033812050a0484a00700068135f028502400700068120b02d78280070006812050a01c2200700068120b028500800700000361a04814281d60006a18050a04826007000697e090285024007000240a9c0a0484a0070006812050a01c0048700068120b028504e0070006812050a0498e007001e834090405024007000240a140909400c6700025a6050a0484a007
  | 7, 0, 8 => 0x6812050909c004e700000340908014280060006812140909c22007000681205b1050240070006a1809028506c007000681269028506c007001a83409028503a0070006812d30285024007003dc340905814280070006812050a04ac2007000687009028503a00700068121409046c0007000003409028512600600069820902850240070006812b502850240070000034090581428006
  | 7, 0, 9 => 0x240a1409095a0007000003409028bc240060000034090a04822006000003409028100e00600068135e0a0482200700068120502048004e7001bc3409028500e007000681214020482200700000340902850e60060028034091d050240070006812054e050240070006c350c04814281270000034050a0d8260060006c340934814281270000012050a1b04a0060000034090281c4e006
  | 7, 0, 10 => 0x687009028506c007000687009028514200700000361a0481428366000681205728102400700068ba09028102400700000340902a70249b600000340902850d8006001a834050a04826007002803409028500e0070006870050a0482600700280340902851b20070006c340902d90281270006812ac0285024007000240a3a0a0484a007000680a140904ec600700000361a0285024136
  | 7, 0, 11 => 0x6812050a2106c007000240a14020484a00700068120b02850004e70006aa6090281024007001e834090285086007000697a0902850240070006812050a04a620070006cd41a04814281270006c3409028500e007000240a140909c4a0070006c343804814281270006aa609028484e007000240a750a0484a0070006812050a594240070000034094101428006001a83409028506c007
  | 7, 0, 12 => 0x34090a01c22006003383409029282400700068121409044004e7000013209028502400600068120e02850240070006812054e0500e007000003409028512a0060006c340902851081270006812053a850240070000034090a0451c0060006ace09028502400700068136602850240070000012051d010240060006812d3028500e0070000012050a0484a006000240b5e0a0484a007
  | 7, 0, 13 => 0x2803409028e4240070006812050a0d8be0070006aa60905814280070d0244205b485024008000680609028515e0070006812050909cfe007000681205020d82400700068134b058142800700068121409046d00070006812050a0904a007003dc3409028502400700000340969b582400600068129102850240070006812051b0484e00700068060902850480070006812210285048007
  | 7, 0, 14 => 0x6812050a0744a0070006804090285024007005ac34090285024007000680a140904c009b70006a180902851e40070000034050a10c26006000680609028503a007000681221028503a0070006812050a090220070006812051d0500e007000003409228142800600000340902848fe006005a8340902850240070006812050a0d8540070006812050a090004870006a18090285086007
  | 7, 0, 15 => 0x361a048142843600000340902810480060006812050a074004870d43012210285024008001bc340902850480070d024d221028502400800068120537050240070006812050a5b0240070000012050a01c4a006000240a1409094004e7001e83409028484e007001e8340902850244e70006816050a04826007001a8f4090285024007000003409028904e0060006aa6090a04822007
  | 7, 1, 0 => 0x3409029282400600068700902a70240070006c34090581428127002803409028504800700025a60e028502400700000340902851ae006001a83409028508600700068700902850860070006806050a048260070006842050a04826007001e8340c02850240070006812050a07422007000687009698142400700068120b028506c0070000034090285172006001e834090281024007
  | 7, 1, 1 => 0x6c340304814281270006c340910814281270006812050a0d84a007000003409028103a006000680a140904c004870006812050a04ad0007001bc3409028503a0070006812d302850a20070006812141b04822007001a8340902851e60070006812050a0d8e6007000680609028506c007000681221028506c007000003409028744e0060006812050909eda007000680a140904c4a007
  | 7, 1, 2 => 0x6812050a28824007001e834090581428007002803409028503a00700000340926814280060006c340902850242570006a1809028484e0070000034094885024006000681269028484e0070006812050a04adc007000680a1409044260070054c12050a0484a007000240a14094204a0070006c340902850480070006812050a394240070000140091d0502400600068ba090285024007
  | 7, 1, 3 => 0x6c340902850241170006812050a04a10007001bc34050a04826007000680a140904c016f70006812050a04a0a007000003409108502448600068134b0285024007000681282028506c0070006a180902810240070000034050909c2600600068126902810240070006812a702850240070006812050a0d8220070006812d3028504800700000340902848620060000034090281060006
  | 7, 1, 4 => 0x6812050a2e0240070028034050a04826007000003409028106c00600000361a0481424276000240a141b0484a007001bc3409028506c007001e834090a048220070000034090a0902200600068120b4e814280070006c3409028503a007000240a146b0484a007000003409028d84e006000240a3a0a010240070006812054e050aa00700000340502048260060006812054e05048007
  | 7, 1, 5 => 0x3409028e42400600068700902810240070006812054e0503a007000003409029f44e0060006813110285024007002803409028506c00700000361a0481408126001a83409028484e0070006812050a01c004e7005c8340902850240070006cde1a0481428127005c434090285024007000687009028484e0070006812d3028503a0070006812050a04a16007000680a140904ee0007
  | 7, 1, 6 => 0x34050a24c26006005d03409028502400700068120b028501a00700000340b0285026006000681205430506c0070046c3409028502400700000120e02850240060006ae60902850240070000034090a074220060006c34050a048260070006d401a04814281270006812051d050480070006a1809058142800700068126905814280070000034034305024006001a834090281024007
  | 7, 1, 7 => 0x68122102850860070006812050909c017570006812d3028506c007000680a9c0a048260070006c340902850241370006a18090a048220070006812690a048220070000034780285024006001e812050a0484a0070000012050a0904a0060006c340902a182812700000349002850240060006812050a0d82600700069a6050a04826007000680a140904ec20070006812050a048fe007
  | 7, 1, 8 => 0x34090285096006001a834090581428007000003409029e4240060006812050a10c4a00700068700905814280070006812054e0506c0070006c340969814281270006c34c1048142812700000361a0482c0a14600000341409044260060006a440902850240070033834050a048260070006812051d0503a0070006812140904401777005d8340902850240070006806090285086007
  | 7, 1, 9 => 0x6c340902852f012700000361a04850241160006d9c1a048142812700000f40902850244e60006812050a10c00487000240a1409096500070000012050a0744a0060006c340902a702812700000040902850240060000034090a0d822006000240a14090940136700068120b02850e8007003383409028506c007001e8340902850240070048c340902850240070000034090081428006
  | 7, 1, 10 => 0x24d2050a0484a00700000340953814280060006af20902850240070006812050a0491e0070000034090285144006001a83409028bc24007000003409028509e006001a834090a0482200700000f40902810240060006870090a04822007000680a3a0a0482600700000343802a102400600068120b02851080070d00c122102850240080006812050a10c22007000240a14090956c007
  | 7, 1, 11 => 0x12050a0d84a006000680a140909c2600700068120b028484e0070006c3409028e82812700068121442048220070006812055885024007000697a09028506c00700000340902851600060000034090281086006001bc3409028508600700068120b0285000f07000000a140904c4a00600280f40902850240070006812051d0506c0070000034090290c4e0060043012050a0484a007
  | 7, 1, 12 => 0x1e83409028500e0070006812053a8484a0070006812050a090004e70000034050a048260060000036090285024256000680609028484e0070006812050a0d84e007000681221028484e007000680b5e0a048260070006813350285024007000680a140204826007002803409028508600700068120b02810240070006812050a04a2c00700000340902851700060006a18090285024007
  | 7, 1, 13 => 0x681205020484a0070006c340902850860070006812050a04aa0007000003409028506c006000681205af0506c0070006c3409bd0142812700068060902810240070006812050a0106c00700068122102810240070006c340902850242770006812050909c4a0070006812050a049160070000012690281024006000693c090581428007001a812050a0484a007000e012050a0484a007
  | 7, 1, 14 => 0x350c0285024c66005ec340902850240070006812050a048e80070006812050a074004e7001a834690285024007001a834090285024007000681205020480048700068700902850240070006812d302850860070006812050909c22007000240a14420484a00700068120b02850009b700000361a04814281260006c340902d78281270006812050909c004870006c34090285008127
  | 7, 1, 15 => 0x68120b10814280070006812050a049d4007001bc3409028484e00700068121409044009b70006af809028502400700068060910850240070000034090a10c2200600068120b080142800700000340902c80240060006812054e050860070000034090405024006000003409028521a00600000340902850fa0060006812050204822007001bc3409028510e0070006812d302a7024007
  | 7, 2, 0 => 0x280340902810240070006812050909efc0070006afa09028502400700538340902850240070002652050a0484a007002dc12050a0484a0070000034050a01c26006002803409028484e007000680a140904c004e700068120b028504a007001bc34090281024007000003409029c42400600068120b0a04822007000681205370506c0070006a1809028500e0070006806090581428007
  | 7, 2, 1 => 0x6812050a048be00700068120543010240070006813290285024007000696e090285024007000681253028502400700000361a04814280760006812050909c260070006c3409028484e007000681214090444a0070006812050a0d8960070006812820581428007000681205430484e0070006806090a048220070006812210a048220070000034094e814280060006812051d05086007
  | 7, 2, 2 => 0x693c09028502400700068128210814280070006812050909c00c670006812d3028484e0070006812050a1b04a00700068120502048260070006c340902810240070006812051a05024007001a83409028500e007000240a1409094009b7000003409058144e0060000246090285024006000687009028500e007001e812050a010240070000012050a10c4a00600000361a0481428dd6
  | 7, 2, 3 => 0x3409028501a006000003438048143a0060006812054e0484e0070006812050204800c670006812d302810240070000034095a8142400600000340905814080060002416050a0484a007001bc34090581428007
  | 8, 0, 0 => 0x68120b0285000c1a04814281209801c361a048142812003868120543050240075006812050a04800e000d0240a04090018de1a0481428120038003409028484e0060d0240a140904400e1a04814281200121c3409028502425003868060902850240070d02442050a04800e1a0482c0a1409001c34090285024004db80034090285086006
  | 8, 0, 1 => 0xd0240a141b04800e1a0481428d609001c35530481428120038003409028500e0060d0240a14090009ce000d0240a14090018340902d78281200386812050a010240070d0240a140909c00e000481428121280183409028e8281200380034090a048220066706812050a04800e1a04815381409001c340902850240063386812d30285024007
  | 8, 0, 2 => 0x1a04814288409001cd41a048142812003868700902850240070006c34090285024c000d0240a141b0018001a02850241300306a180902850240070d024d2050a04800e000d0240a140e8018f41a04814281200380034090285048006
  | 9, 0, 0 => 0x34090285024006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c73e31c6665340000700000000000000fc1fe0fc0003800f800000000fffc1ffffc0003fc0f80000038000ff9ff8fffffc000000000
  | 0, 1 => 0x380e003fe18f0000383ff80000038000039e18f00003fc0000000e38c1cff9ffafc000003fe000000000ff001fff00000003f000000
  | 0, 2 => 0xfc1e00f00000038066032fc001cff8000000fc3800ff873cffff00ffe000ff8e30738e666b2ffffff03e01f03800073fe00000
  | 0, 3 => 0xff001e1c03f03c7c00780fc038000039818c38e3073fe000000000fffffffffff003ffff8000000000003e00000000003fe00000
  | 0, 4 => 0xfc0f1ffc01e30c7fff8c01fffff03ff00001ffffc0000700066680fc0000001ffffc0003800f80000ffff00fc1fe0fc0fc0000fe063c
  | 0, 5 => 0xe003fe1c000fc0000e7863c00000003800003800073fe00000e38c1cff999ac80fc0000e60630ffff00039818c0000070007fe80
  | 0, 6 => 0xffff00fffffffffffc738e666b203ff00039ffffffffc03f000000e38c1ce38000000e00000fe0630ffff1ffc1ffffc0000000e00000
  | 0, 7 => 0x3ff00fc001f000000700000000ffff1ffc1ffffc0ffffc000003f000000ff9fe0fc000003f0000000000e003fe00f00fc3fc0fffffc
  | 0, 8 => 0xff03e01f03f00073fe7f83fe0001cff9fe0fff000738e66032e0001ce3800003f03f83f078703000000ffe000fc000000007803c
  | 0, 9 => 0xffff1c00199a03f00000000000000001cfc1ffafff03ffff01f9c300001c00199a000e03800fe0630fc0000ff8000000000000000000
  | 0, 10 => 0x1cfc0000000003800f80000e38c00039818c00e0003fe606300000e0fc1ffcfc0003800078700038000e39998cb8e0073fe7863c
  | 0, 11 => 0xfc001ce3800000000073f07febf0000ff03ffff000fc07ff0078c3ffffff03ffffff8003f3ff80000ffff00fc1ffffffffc000e00000
  | 0, 12 => 0xffff1cff999acb8e307ffe67ef3ffff0003ffe003fffc73fe00000fc001cfc000000000003f066032000fe003e1e30c0fff8c01fffff
  | 0, 13 => 0xfff0fffffe1cf3fffff38ffe7be0070e0006604338ffc738e7fffffc0000fc000003f003fffffffc00000ff00000003fffc738e7feb2
  | 0, 14 => 0x38000039818c38e30738e7ffff03ffe003fffffc71cf8c01801400000e31c6665340fc0038e6663203f0e003fe1cf3fffc700e00680
  | 0, 15 => 0xfc001ffc000003fe00000e60630ff8f1fff99fbcff00073ff80000e38c1ce39f9afbffffffff8000003f0e003e000000003fc007ffc0
  | 1, 0 => 0xe3801ce39818c0000000007f8000073e31c666534000380007870000001cfc199a03fffc73fe7febfe38c1cfff99afc00038c0180140
  | 1, 1 => 0x3ff0000001f038e30700e006800000e31c6000038e30000e7863c03ff00000000fff03fffff80003ffff1c001ffa000fc3800ffffff
  | 1, 2 => 0xe38c1ce39ffac80fc3800ffff3f0000e3000665038e3073fe7febfffff1cfff99aff8e3073fe7febf000000fc1fe0fc0003fc007fffc
  | 1, 3 => 0xffff1ce39fffff8e33fffe7ffff00001c001ffa03ffff800ff873c03f00000000000003c0000078c3fc00ffffe000038000738e00000
  | 1, 4 => 0xe38c1cff999ac80003fff19f9cfe38c1cff99facffffc73f07febf00001c00199a03fe30738e666b203801c03999ac3f003ffffff83f
  | 1, 5 => 0x1ce0199acbf0007ff007803fc000003800000000383ffff83f03ff1c001ffffff003fff000000e38c1ce39fffc80003800f80000
  | 1, 6 => 0x3ffff001ffffc000000007ffc003f0e003fffcf00fff800ff87fc0070e01c6664378ff0738e7e7beffff00001fe003fffc738e00000
  | 1, 7 => 0x3f0ff03fe1cf38000738e00000ffffffe39fffc80e00000e60630ffffff000000000000700e000001c00e31c6000038e30738e666b2
  | 1, 8 => 0xffe000fc000000000000003f0e003fffff3fffc738e666b2038c0003999acbf0007000666800000ffffe00003fe3073fe666b2
  | 1, 9 => 0xe000ffe3e00003fe33ffffe66b200001cff9ffafc01c38c019994c1c00e31c6665038ff0738fe66be0000ffffe000038e30738e7febf
  | 1, 10 => 0xe3fc1ce3999ac8000000007803cffff00ffe000fffe3073ffe66b203f0e0fffffcfc0e307000666b20000e31c0665340fc000007873c
  | 1, 11 => 0x3f000ff9ff8fc71cf8c019994d00001ce3999ac800038ff1ff97ffff01ce39818c000038c71fffffe0001ce39980c80000038e00000
  | 1, 12 => 0xfc1ffffc70038ff1ff83fffffe003e00003f03fffff800c0000000fc1ffffffffc738e7e6be1c73e31c6665378e3073fe666bf
  | 1, 13 => 0xffff1c03801a000003800f8000000001f0019fb000fc0700e666b01c70e31c660433fffc000f8000003ffe003fe1cf00fff8c71fffff
  | 1, 14 => 0xff8cfffffffafffffc73fe7f83ffc001ce3999a000000700066680e0001ce3999a038e30700066680ffff00ffe0000f8e30000000000
  | 1, 15 => 0xff8f1ce3999acbfe3073fe7febfffffe303e0050070038c719980de38c1c001ffa03fffffc0f80000ff8c1fff999ac8000073fe7febf
  | 2, 0 => 0x3f000001ffcfc0003fc007ffff00001ffc01e30f8ffc738e667f20070e0fc7fe4fc71cf8c001994003f3e003fe7df7fe3c73fe666b3
  | 2, 1 => 0xfc0f1ffc00030f8ffc738e666b2e38c1ce3999acbfffffc007ffc0000000001ffffffffc03ff80000ffffe300066503fffc00007ffff
  | 2, 2 => 0xe38f1ce399fbcff03c03f000003ffff1ce3f99acb8ffc738e666bf0000e3fc1fe5ff8e307f8e67ef203f0e0fffe1cf3f0007ff0078c0
  | 2, 3 => 0xe0001ce3800000000070007ffc0ffff1f001ffffffe3c7f8e666f2fffffffff99ac80003800fff80003ff00001ffffffffc738e666b2
  | 2, 4 => 0xff00199a03f1fffc01801c0fc001fff800003f00383ff80000fc00ffffe000000003fff00000003801c039ffaf00fc3800ff873c
  | 2, 5 => 0x1c00e30060000071cf8c7180000fc0f1ffc01e30c0003800f8000000001ce0199acbffff80019810c03ff00fc1ffffc000000007f83f
  | 2, 6 => 0xffffe31c6000000ffc000000000fc00ff00000003fffc000e7863c03ffe003fe1cfc7fff8c01807c00000ff03e01f03ffff8c0180140
  | 2, 7 => 0xfc0f1ffc0000000fc3800fe0630fc0c1ffc0182080ffc00007ffff03ff00001ffffc00038fff9997fe3ff1cff9ffffc0fc0000e7873c
  | 2, 8 => 0xfc00ff03e000000ffc00007fffffc0f1ffc01e30c0003800f80000ffff00ff9ff8ff8ff073fe7febffc0fffffe00000000003f07803c
  | 2, 9 => 0xffffff03e01f03fffffffff873c0000ff001e1c000003800f80000e3fcfcfffffefc0003fc007fffffc001c00000003800073fe7fe80
  | 2, 10 => 0xffffe0001e1c000fc003f07f83ffc00fffffffffc0fc3fffffffffe38cffe39fffc80fc000007fffc1c73e000660433f03c7c00000c0
  | 2, 11 => 0xffffe0fffffcff8ff3f38ffe7befff0ffffe00003f003fffff87000000fffc1fff03f003fc007ffc003f0e003e01c03fe33ffffffff2
  | 2, 12 => 0x3f0ff001fff03f00003f07f83ffc00e003e00000000003f07f83f000000fc0000ffffc3800ff873cfc0000ffe000000003fc00007c0
  | 2, 13 => 0xffff000000000001cc00001994d00001f0001e303fffc00007803cffffffffffff03ffc3fffffff3f000000001fe003f003fc0f80000
  | 2, 14 => 0xffff0000000003fff3fffffe7befc0f0000000003ffffffffff83fe3fcffe3fffffbffc3ffffffffcfc00fffffe00f00fc0000f8003c
  | 2, 15 => 0x3f007803ffffff03fffff3fffffff07fffffc00ffffffe0000003fc007ffc00000fffc1fe0fc0003800ff873c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1c73c31c66653644abfd247ffc0489549fcbfe0fc9903909fa8214d9bffffdbffffed903fdbfaaa146b956dffbff8fffffe4a49555eb
  | 0, 1 => 0x27d0e427fe18f1b903b7ffaaa1423906427be18f244abfd247ffc0eb9d7dffbffafda801b7feaaa14912aff491fff01225527f2ff83f
  | 0, 2 => 0x489549fcbfe0fd225423c27703bfe40ffffeaa8509fc3909ff873c6ed500b6e000ff8e30f38e666b2b76ab603401f03a801f7feaaa14
  | 0, 3 => 0x912aff491fff0242694892f80fc238024239818c3ae75f7feffebf00006d6daaa853f903ffffaaa1426402427e80851b903b7ffaaa14
  | 0, 4 => 0xd80f1bd801e30c57fe0801555eb01bf00001557ae0420f10466680fe409292400001bb5792dffd23fffffdbfefff7fc9f40909fe063c
  | 0, 5 => 0x2760e427fe1c509fc3909ff873c2640e427ea0853b903f7ffaaa14eb9d7dffbffafc9fc2908f70738ffffb6b3dd5fee44abfd247ffc0
  | 0, 6 => 0x6ed500b6e000fffffefbcf777fb23bf24239d5fefffff6ffbffdffe38c3ce3999ac89f00909fe0634d9bf1bd815f7ac8800908e20210
  | 0, 7 => 0x492a49fcaab7520420f10466680d9bf12901557ae4257fd242aa2b6a956dffbfe8fd200127f2aa81426d0e427fe08f2dfebfdbfffffc
  | 0, 8 => 0x489524911548affb57ffffffa3fea957dffbfe8fffb56fbcf7723be2003ce38888412497924478703912a9224b55751225502d2fd03f
  | 0, 9 => 0xffffbed35ddfaff9024a4900000c99d7dfdbffaff60bf6f601f9c3912abe411ddf009f03909fe8634fe40ffffeaa851225402405502b
  | 0, 10 => 0xc8007dfdaaa8509903b5bfaaa14e38c34a3991ac9ae01b7feeae3449b5edfdbffcfe44abd8047d7c063842ce39998cbae41f7fefae3c
  | 0, 11 => 0xfe40bef3c8884366fffff6fffffb76aff6fffff509fc2252952d28b76ab603401f03b903f7ffaaa1449bf00901557affffedacf757fb
  | 0, 12 => 0xffffffffffffff8e30f7ae66eb22640494a5fe003ffffffffffffffe40ffffeaa851225527f2ff83f264fe427eb4b5c06fc0000555eb
  | 0, 13 => 0xfff0fffffebcf3fffffbdfff7ff0470c0046604338efcf38e777fbfe40dbfeeaa053fdabfffffffd49000ff490aa803ffffffef7fffb
  | 0, 14 => 0x638424a39918cb8e30f38e666b227ffe427ff5ffc518a0801001400000410c222011bfd6b3cf7773b6ff5e4b7ff5cfffffeda4d557eb
  | 0, 15 => 0xd8001bd800a003ff02dacf60630fb8f3ffb99fbcfb900f3dfa2214e39c7ce7bf9afbfffffffffffff27f0e427fe1cf366ffff647ffeb
  | 1, 0 => 0xe3803ce39898c0000125207f8000033410c2665340483900478700c9087dfdbbba53fffffffffffffe38c3ce7b99ad80000000000000
  | 1, 1 => 0x12a00000017028c20d00c006800000410c222013ae75d2defd6bf009500000000aff917ffffaaa17ffffffdb5fffac9fc3909ff873c
  | 1, 2 => 0xe38c7deb9ffac89fd7909ffd73f1022c3080665038e31f7beeeeb6efdd3cf7f99affeefffffefffffd9bfdbfcbff7fe46ebfdb6ffffc
  | 1, 3 => 0xffffbef3dddfefeefffffefffff81087d491ffa03ffffdadffd7ff27f080025414a0003c0000050c3fed5ffffffe8ffaa54f3ce7723b
  | 1, 4 => 0xeb8c7dffbbbad8000125308a804eb8d3dfb99facffffffffffffffc99d3cd11ddaafff32fbcf666b2a3883c63999ac3fb57ffffffa3f
  | 1, 5 => 0xc18c3ce1999acb60146f6007803fe40b6b3c80841bb57b7ffffa3f81bf3c411ddfaff903ffffaaa14e3ae3ce39ddfc89b43909ff823c
  | 1, 6 => 0x91bfff491fffac04a80000555c027f0ed6ffffcf09feb909ff87fc0c71c11c6664378ef0f38e767baffffdbda5ff7affffefbcf777fb
  | 1, 7 => 0xb7f0ff6ffebcf3a800f3ce22210fffffffbdfffedae5492ce7563bffffffdb5fffae8800f18e222101c40c31c622013ae74f3ce776bb
  | 1, 8 => 0x24a0005244aa4800555c027fae427ff5ff3bf74f3cf666bb238c2423991acbfd22fb4d6668000006d6daaa853ff33ffffeeeb6
  | 1, 9 => 0xf640ffefeaa853ff33ffffeeeb648956dfdbfe8fc51cb0c319994c1c62c31c6665139f70f39fe66befe40ffffeaa8538e74f38e776bb
  | 1, 10 => 0xe7fcbce3dd9ee802410092f803c26400026e00053bf30f3dfe66b66ff5edfffffcfe0630f104666a21833c31c26653406c0000050528
  | 1, 11 => 0x6ff5edfffffcfc51ce08011114900002c61888841225527f2ff83ffff0bef3dc9ce00001043088804e2843ce39988c98800b38e22210
  | 1, 12 => 0x489549fcbfe0fd73572ff3ff83ffffff6b7ff5ffff92bffffaaad449bf49fcbff7fffffffbdfff7ff1462c30c622513ae74f3dee66bf
  | 1, 13 => 0xb76ab603401f01b90392dfa8214910a3f4919fb02dfeaf98f777f81c70c31c662430990000090000027ffe427ff5ffc06fd0430dddef
  | 1, 14 => 0xffddfffffffafffffffffffffffff6abef3dddf430630f304666a2e3083ce3999a438e30f30c666a26e45009240000fae744248554ab
  | 1, 15 => 0xfb8f3ef399dbcfff77ffffffebf3662820240050071470c719980deb9d7ddb1ffaaeddaad80d007c0fb8c3ffb99bac80001b5b6aaa14
  | 2, 0 => 0x1b500001554ae44abfd247ffc00000094800a0038eb8f38e667f24cf5c9fcffe4fc71cf0c611994927f3e427fe5df7ae34f3ce666b3
  | 2, 1 => 0xd80f129000030f8efcf38e777fbf3aebee39ddfcbffffff6d7ffeb00000000000001bb5402db8003fffffd39a5777affffe4a49555eb
  | 2, 2 => 0xe38f3ce399dbcd2014024000003e7cc3ce3d99acb8e74f38e666bb58b7cbfcbfe5ffce38ffae67ef26ff0edfffebcf360286f60078c0
  | 2, 3 => 0xe2843ce39988ca04a8f104777c091bf12001557afce38fb8e666f2fffffffffffffc9903b5bfffa1491bf92001557afdfbafb8f667f2
  | 2, 4 => 0x912aff491fff0251aa4801001c0fa003ffb88a843f903ffffaaa14ff6affffffff536003fff6aaa14a3987d6fbffaf2dfebd89ffd7fc
  | 2, 5 => 0x1440820040000071cf0c719994d480509d800a00c9d83909ff8714d9bfbef19ddfefffff4a59dd5ef49bf49fcbff7fc025400005502b
  | 2, 6 => 0xffffd39e7777bc06fc0000555ebfe40ffdb4aa803ffffdadffd7ff27f5e427fe1cfc55aa0801005c000002401000803fffe4a49555eb
  | 2, 7 => 0xd80f1bd801e30c9fc3909ff873cd80c1bd801a208025400000002b012a0000001700000104b288814ebbf7dffbffffc8ec0908e70738
  | 2, 8 => 0xfe40ffffeaa85126fc0240555eb900a1b4800a302d903d89fa8214ffffffffffffffbff7f7fffffbffe4fffffebeb5d224127f2fa83c
  | 2, 9 => 0x26402403400803fffffffffffff9120ff491ebc02ddabd89ffd7d4effdfdfffffefe46fffd247ffebfe40bed3488803ac21f7feffe94
  | 2, 10 => 0xfffff6935f5fadbfd727fbffd3fffffffffffffffffffffffffffff3aeffeb9fffc806e80000555e81c73c21466453640284800000c0
  | 2, 11 => 0xffffffffffffff9ff3f39ffe7befff0fffffebcf3fd83fffffaf14d92afffdbfff53fdabff6d7ffc02760a403401c03ffbbffffffff6
  | 2, 12 => 0xb7faff4b5fffa3fb576ffbff83ffe40f6b7ea0850000125b2aa814489500b4a000ffffc3dadff873c6e4000b6e0005244aad804007c0
  | 2, 13 => 0x6ed500924000ac00cc000011149900a1b4801e303ffff4adbfd5ffffffffffffffffffd7fffffff3f912adb481ff702d902d80d00200
  | 2, 14 => 0xb76a9202401703fff3fffffefbed80f129001430fffffffffffffff7feffeffffffbffebffffffffcfed0fffffea8f09b40009b8003c
  | 2, 15 => 0x12014276007803ffffffffffffffffffffffffffffe40ffffffe8500001b5242aa00d895fffdbfe8fc00019096a8214
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 383 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 383 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 383 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 383 then wireAt i else 0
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
  | 4 => 2
  | 5 => 71
  | 6 => 695
  | 7 => 428
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x664fb50e46102ce1
  | 5, 0 => 0xe2858ecae15d67e8e09136d7dff56c70dc6b73cbd99f9901d8cb6a2ed7c4a955cc736d48cbac65fbc85c9debc7280765c3e210d1bde4f175bb23ac48bb10a653b75bb01eadf93c5ead9f1cd1abf4a85ca8313cfba5f2a67fa2e082f3a159998890c336138c2a9b7c8afa1268812f704581102a977e052cd378ef7118751cc4ed720e6ed77111a8256aa99071655e14f662a332e65c433d025c17c0425678bdc0502f6023500320634d7823294b7eb335451047d7440986fe3d27811a3aaba61a3aa5bec23a6e26b339ca1a6437cea51737bf0f0a3788f60d350a6a833338b21e2f9b17d62b71dea9299f99fd265237fe0cabd7260a643e1d05b8b8d601da2296
  | 5, 1 => 0xfbc2b599f4e09529f04fb65dedb692e7e7492aa4e735893ce38cdeba
  | 6, 0 => 0x1bf6e47d1be69f931bcc9a8a1b3d45411af4975a1ae7d0071ab555c81a286edb19e405ca198191511933cd5519061b181905db9c18c73f6d15f0010a15e82b8515d19e001545c7d614c53d8e144c6adb14124a60137e3eda1368e6a613554fed12e1514f128bd8a9125e686611e2d63e11c93117118be857113f79de1105963610b3c6781032806d0f26e4110f0dc6ec0e53edc40e11997c0d9051cf0cb143380c5f76530c23b7750a80aa0c08c95f3008a7bb90087858d1084e6cae07da2fa307d5e89d07095dab06d6224f06381e0505d052de057de9ba055be6bc0469a80a041ad109038106bf02e72ad8025cff6f0082dea900801e3f0066810900042d0d
  | 6, 1 => 0x36c202ab362761d63623bdfa35dad690357f111e355cb17d354893bd353eaf8b35183e36339fc7b5334ff4d932de5cd732407f3031e60067317eeb3730641f563041e845302425ba2fa4fe702f2d86492ecff2352ec2e42a2eb3722f2e45ed2c2dd847892db484a52d33d1f82c3c2ef52c25f2972ba73dd62b291cc02b0b47432a34c50b298afee7297a107f28f80a1a28f12d6828ac3657289f2e83283d219a27a130a3277e130f2712f18a27044a6026ca6ecb2657b0612522201a24c518c7249a578423f54c2623a2ce22229f964321ec762521b5bff220cb6e3820203355201c171f1ff75add1fc3bc8b1f5412171e8889351d8c1dbc1c3601ef1c055b22
  | 6, 2 => 0x46655d99461cf30b44cc8be9444b082b43eaa260438ef595431cf3b943059c5042f68ce942da111b4292974b427b653c425eb76941e4e9c041a16bb6419b7f054172085a40f15ce9404a82dc403457703fd6fc893f5acc1e3f39498b3f2d7e873f14d1663ecd12843e8c711f3e87c87a3e47f4553e20cb1a3e083f9e3de92aa33de8aecd3de6232b3da382303d5d175d3d4dc03c3cf7e42b3ccf0bb33c5481ac3b5cd85a3b5868403b3c26da3b0eb1033a57f2893a4e67923a3cdaea3a124cf039d2fbf439cdd026399b77f338bbc3043895e2903835cb883834bc283814317437f61ac437b77e953790973a37565e50374e27fc3747bb863716539d36fd4a82
  | 6, 3 => 0x62572b02622168a7620bcf5861e6d7ca611913406112442c611210ed60d528e8601017665f36683f5ebc9a965e1dbdaf5dd634565d3676be5d0926ef5c6554ab5c5caa0b5bbf5b795b96ae205b9286915b502f855b3626665af585eb5a931da85a830f1b5935367258ca34ae588727925886b916582170f758032f9c5724fb50564685905540ec7c551f6bd354c4c239546f5046544b76bb53890b6d521cd30051a49f875167d5d5514cc51750b329c34f4149624f3e79534f3d9e324f1efca24efc7cb64ed81a944dfa09174d7333684c79309f4c26b8294b21a0704ae8df854accaadb4ac6f6d64913dfcb48ee38f048c1f6194819b5bd4745424b4679985f
  | 6, 4 => 0x78a749f9789a4e1978624dd277cb458b7776f83e7773e10e77440d7e76c2c74b768938f67621b41375fdc4ff754dc1d874f001ef7464170e73ae064873ac35bd7373bd03734cf02e731afff87310f76d72c9e94f727cfbae71a78fe4717eb76c70c32f0b7049a8fe6f97aa356eb1f70c6e9e26cf6e7b50946e656b996da421ae6d7d42966d53a9ad6d51eef36cd6168e6cc4fbe86bbf44176b537dc56af44e496aeb2e456ad764eb6ac9a0146a372c5069959bae697eb2c2694f24cb692e017c6911008668d7cac468bfcad166cf1f31661e4e8b65bd082165670bb2654eb7ed64f1669364e08fe464d219066445a6a263a68497637f7733633f1bc462b20a18
  | 6, 5 => 0x8ed6af438e33d09b8e2dc6118df630e78dc69afa8d3cb0588b765ad88b6051ec8b481afb8ad045cc8a5c8b148a2129e38a04e44588ef881788ca327588670fb0883b0fc78828345087f63b4c8781be8c873975038656219d861edd90860a5d0d8558987c849e699d849696d083d2fadb838bfbcb83820dab837288eb833400de82f2f85082ab8ac38279a2a981b5590c815b213f80fa885280de744d80978dcc80325ae77fc9c6f97f89baee7f0346e37ecc67127e87b81e7dd801547dc38b847dacd9be7d9795907d92ef907d72e4527cf38afd7c4569ba7c11cded7b44655e7ac742837a98cb6d7a728ea07a69ebce7a4e55d67a1e2e1f79ced3db795ddd25
  | 6, 6 => 0xa5c1afdaa570bfc5a500a0ada4cdec22a486b461a453bdcfa3a9617ea3814935a3187cc6a2a32ab8a265c116a227641da1735eb8a16aa36fa0f0d5c6a04b60679f5933b09f0d008d9edcd3239e5d4a479e23b0fe9dc18abe9dad3fee9cfbb35c9c72aa449c3c45df9b8346a39b0d9f279ac36bb79ac17f7a9ab8d93b9a782a8b99fbb62f99a1124c998ffbf698edd7949851fe7a97f093c897986bb496e58ee196b2bc1096a24d2f965d4547960f48f19581920095697b969558b988943e010093e613f8936c464f934730a4930f4c749302295d92b5aedb9274dee192721d3d9270b336923e7a7c914f494990ef576790cfc8b38f65ce7a8f5429168f25670b
  | 6, 7 => 0xbf219a0cbeda8ed8be9fe119be4972d8be14bf8ebd78622cbd152898bcd1fa75bc9bb3cbbc6758aebc55518fbc3fbc8cbc2ed84fbc1551b7bc11991abbb483f9bb34fb1dbb33d779bad819c4ba9cdd76ba746ef6ba12d2b8b9f01cb9b999ef4cb974ab2fb8803b1eb7b9446db75a4d25b746486bb71ac66cb68d2be8b6748041b5ce54ccb5a7f833b4db75d3b4994540b43966a7b37edee2b2888007b26dae0fb25c8577b243ab8cb1f9aa30b17fa8daaf6656b1ae6c1c64ae4bcb92ae471e63adff4326ac7439aaab69a187aa27e3eaaa12e1cea98cc057a911690ba86ad086a84edee4a83802c2a8372eeda82368bca81ad808a725a1c3a6b7bc4da671fdb4
  | 6, 8 => 0xd81bcf7ed7afca9ad793bfecd75bbc4cd74381f7d72e1542d717d1f4d66a0634d64cb805d471afe1d46066bbd2b3f113d2ab8fe4d28e5ed1d28e1b98d2191c60d1d293d6d1bae366d1a44cfad19b9de6d11839b4d0e7ee13d0bbab78d0934452cff424abcf6884f4cf469ceaced15b06ce7b908dcdd7b940cd9ef831cd65817bcd1a0691cbfd6ad8cbe7244ccba09fdecb1180a7ca9b50ebc9fd4ca1c9272b50c9182312c879beefc86fbfd7c8038e8ac7db8bc9c6bde6e1c69c33e4c662c55ec6212cbcc5f85444c5832872c55ccbc3c4f8c126c44cc58bc4454f46c4454cdbc39bbe3bc385bea1c349ae8ac1bdf61ec0cf75bebfe114eebfcb28acbfa25034
  | 6, 9 => 0xee6f66a7ee4e3fffee1a6d5dedf9f3a7edefea8aece82b97ec0ea4a2ebb3215deb89fe7aeaf3ee82ea6c3df2ea5dfd7ce9f52fd4e9f1b767e9dc7339e9becb6fe97fcf78e9169d63e886409ce85fb0d0e856ab96e851fc05e84e332ae7c4ab14e77c9ba2e7022752e6f3cdb2e65b9d67e5f04f04e57b0ba5e57aee8ee544a740e40e1538e3bfd7e3e3bbd5e7e329a39ee31bb8e4e21b56f5e212b38de209acc0e18fdf17e188f6b5e100ca5fdfee0cf6dfb9d937df7ba133df250888dedcc2c7deb9c5f6dead62f0de82192dde623581de607eddde1a07fadd4895a6dced146bdce7ae7bdc64384adbf5f7b7dae30478da83d142da3fa1c7d9fd687ed97d97db
  | 6, 10 => 0xffd68f9fff4fd861fefd8d11fea6509cfe38e458fde8bf29fd69364dfd50be05fd30928afcae8785fc8db625fc73495bfbb4739dfb2b5d0dfa99f3e6fa6a8375fa20467cf9cca248f8662122f81a7cf3f7f95a43f7c05acef7b1bb83f7af627ff77f6e05f764f651f745300cf73a998af670c03bf6470184f60c7005f5d234cff59a8daef5835670f478a77ef43b18f5f3ef82caf3974a41f2d8f1eff2d12a67f2441a90f21d5fb3f1964034f109eb8ff0c56ec5f0b95badf09c2883f097556df0642fb2efe4a6d6ef63ae9ceedc9999eed704faeeaafaf7ee9567ab
  | 7, 0 => 0x2ca8ecb52c9017ea2ba53df42aa34119287b75b527c82ae427ae6768279bff6e2748436a26730b352630013825f99cd325bdc6e025ad09a323d7bcc4239ed24f234433722335010222ba1db9227ca276224e2fc920fec7bd1f5d98951ec8bef21ebbc7fe1eac91451d70e6021d0f26af1c7df5d01bd630c31af4975a1a1e1dce1a176ff71a00f7961937359f19181ea517df43a717019fdc1591b07a14501b7e144a34a313a4c8d912e3eec3128789690f6b1cae0f5e5a790e53edc40c79c2e70c76b6b20ae4364a08f51fc70858044206d6224f06a815230652e92806381e0505e26ce30410101903b933c8028facb101e4172800c7368e00801e3f0060a4f1
  | 7, 1 => 0x557abcb1536b73b75341c51752d97fee52439cf9519295a95167cd6c4fcdd1c44f246daf4eabdec14e9cd5044db619184d18717a4cccdad34be729fa4b992bdd4b27b88f49fe200c48b394a2486f17d846b577e6465ab11546025d4e45634a5d454f66e144beabab44af196a440e063243cdcf094294e021427b9ebf4260b939418bafcc41600f224042d75a3f93e2033f7fc78e3e3845023df172133c3ba5483aeb3e263ab14e073a7deab83a51eacf3a0d1654397c1ef6363ea0bf351050aa34d4f11134a25ea634901c96348294743458409a344d2706338da75b31dc96bc31d42deb317a398730bfed24301c74862fac95dc2e36356d2e0ebae82cf6ead2
  | 7, 2 => 0x7da070c97d4e94aa7d25e6bd7cea3efe7cc1e4ef7c3937ae7c11cded7beb353a7b422a8c7ae7160d7a82c5b978344e507826c03477bf137f777912767776f83e77160731760fbadb73ba7e2473b1a1cd737d853272ecf2cc72e6ee5470b786926ffe11716edd27e56ec29a046e9734406e51e6666d8a14846c3d62636bf57e186b99920d683b08bf67035e496666fa1f6616008364ee58e963e3779e62b237836237e4036158986e612e28b860f0032e60d528e86055de8d60128e285f6186d85f3ddfff5eb59f145e6360a25dbcaf685cd79dab5bdfbe5b5bdbba5e5b75927c5ae762a959cd1438597afee258bc97eb57ce43855769c97256e4c72a56724ea4
  | 7, 3 => 0xa3443e13a2d3fe88a2b93b3ba18f0c7fa108f444a09a3470a097e203a0979bd29f909f199e190b949d8aec769d79396c9d2044a69c90aff19be5b8609b9d1d5a9ab7efac9a5356d4991eaa669919025a98fdd2c6981a8fbf962fb24494f7694f948258e5943e0100939c089c938d211393130c5b92319efa90e019f190717f2f8f7fbbff8f084f948ea719558e89078f8e0218ce8dcd670d8db77acb8d4448e88b9472e389ecafdc88d806d887ff24d7876d70e286d416ea8617792584574ada841349d283944a52835b8a7a8333e972831f807982e0e51181d68e23816b31018048d796802ffdab7fc9c6f97f449a067f0203f57e6092157e007b527dacd9be
  | 7, 4 => 0xc46e4ae3c43353a3c3f8c224c31ee260c22797cdc1dbd4e9c19369e0c12f2195c0d024f1bfe114eebf90d5a9bf8a7398bf1e7a2ebeff8efdbe6d72debde3c01fbdd29142bdb330c0bd6f92d9bc3a921ebbfa8f1fbbe62fe1bb920fedba756dd7ba12d2b8b9f34eafb96860c7b8a857b9b8803b1eb814b033b7de0986b7d64162b7ba0699b6fb7880b6e696feb37edee2b25c8577b1e803c9b1d349e6b199eab7b10f9177b0e8e367b04fbf60b03219afaf7c3136ade89a7bad493005acf257f6ac6ebf38ac6e6b4cac65f51fac4e87a0ac111ef4abe37d50a98cc057a86336c5a74e22b7a651f3fda6238e02a58d623aa56c0001a54f0acfa4fa9c35a422d9b2
  | 7, 5 => 0xebc56f1feb631b23eb0d7206eac77145eabab195eab2558fe8f0e5ade8e0e979e8a0c683e6934dd7e567c43ee39f6d89e388f41be22d84bde1f8dbbee15538c5e136a523e049d22adf679b93df65ec34dcf592e0dc5212eddb8547c8da3681c8d9b80babd924799bd9151f8dd88b95bfd8746f42d7d9f036d6368793d4e50f83d4c2746ed456d064d43b11edd4247024d25ade2cd230a453d1f2da5ad1a44cfad17f2342d07286f6cf42ac47ceeffb72ce6c705ece5802ebce4fc308cdc2e1becd99213dcd28a3efcce7e4cbccde6d14cc92a2bbcc3c94e0cb1180a7ca018d11c8901368c81a3cacc70b1730c6278140c61f4c9cc5a945c4c5977520c4dd5b2f
  | 7, 6 => 0xffbd837fffa3ce09ff0c7c2ffe693546fd0a4722fcb65cd8fb9c9bf7fb3d373bfa925800fa1244b6f8c72963f87ff0f8f821172af81160b4f7c973cef785d0d7f7476b78f6c7b215f68b80a2f5aa3641f59f4918f4b6c0eaf41c5357f4035555f3e5eef2f3cd93e8f3913db6f21f3e92f1d3e984f184d398f13f0faaf098d230efddfad6ef7d6b35ef24fba6ee22d52dee2291b8ee180c80edbb1116ed484213ecc0d984ecb0e873ec8db53febceac3c
  | 8, 0 => 0xce6c705eacf257f68dcd670d8048d7964b992bdd2748436a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x840c00c01030004840c00000010001840c00811030003840c000a103000000100000003d420480c00000009530080c00c4101000000080080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x51114120131004240216011205431201
  | 5, 1 => 0x1101101440245004401404204124401
  | 5, 2 => 0x20421
  | 6, 0 => 0x46166c6c1cd1d69c4b66a16791418677
  | 6, 1 => 0x914d67641471cb114c1c41c471666681
  | 6, 2 => 0x1c6474d44441c4181c40664164474e14
  | 6, 3 => 0x16d6211c26871c74601d4d1281618111
  | 6, 4 => 0x46c0df441c144171cf14172466b40414
  | 6, 5 => 0x11c6416e40c81c41e76617cc1114e414
  | 6, 6 => 0x417724f114a746074464d64244174740
  | 6, 7 => 0x6177616641bc476e4c6b76741476b6e2
  | 6, 8 => 0x711681964661468171ec11bc11cf746c
  | 6, 9 => 0xc4cf661d1ecb117c9d4114f4091c0161
  | 6, 10 => 0x7444b1f6c614841164c74e67781469c1
  | 6, 11 => 0x11c716c11e1c96d7417c4f4becdd4616
  | 6, 12 => 0xe1b1c1641461f1461b741c81e8414161
  | 6, 13 => 0x71444c72cb1161b6c6c14114dd6619ec
  | 6, 14 => 0xc942164664111119111c16c1c119b15c
  | 6, 15 => 0x16ccc44974f44164161116714669b7d4
  | 6, 16 => 0x49116114c41c44ac1411c16e1111e6f4
  | 6, 17 => 0x717d117cec71614ef664026f7e611cf2
  | 6, 18 => 0xca4167c1b71611671c71cb7e1cc0c144
  | 6, 19 => 0x14110c461411e84e1641444164c14f1f
  | 6, 20 => 0x14177c9d14cc4dbb94917d88141b0611
  | 6, 21 => 0x1e1a741c4b1046d94704144
  | 7, 0 => 0x46816c47c4c66e664fcb64466d4c7461
  | 7, 1 => 0xbc1c66146b66cc147d6641161179676c
  | 7, 2 => 0x696f6641c8747611464c7766c1c6cc1c
  | 7, 3 => 0x11766e44c4c6f1c6761646c674de611c
  | 7, 4 => 0x141c46146b716161c466c114117e4646
  | 7, 5 => 0xc71661667c667166c97c446e4b7677f7
  | 7, 6 => 0x67c4b6f74176464669417146646c6116
  | 7, 7 => 0x6191cc6664d1cc7146646c1646486e46
  | 7, 8 => 0x7cc661767171b6661411c7661476c766
  | 7, 9 => 0x69d46d61c66c64167c64697461116781
  | 7, 10 => 0x6c464c6647cc6cc1717ca7684c61611c
  | 7, 11 => 0x77e674661f4c1c616176116c41761c67
  | 7, 12 => 0x1ccc76d61466667617c14677c17c168c
  | 7, 13 => 0x6616641618f7
  | 8, 0 => 0x666666
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 2 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 134 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 134 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_896 : ∀ i, 896 ≤ i → i < 900 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 896 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 900 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432))))) (range_split (range_split (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)))) (range_split (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))) (range_split (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832)) (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896))))))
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 569 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 560 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 569 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 43 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 43 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 48, 52)] (by decide +kernel) (by decide +kernel) low_123

def target (x : Fin 7 → Bool) : Bool := (340282366683253975643878406046051467264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [14, 5]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113089__k11_aux

theorem PEqualNP.Outside.V_meta_113089__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253975643878406046051467264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253975643878406046051467264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113089__k11_aux.upper, PEqualNP.Outside.V_meta_113089__k11_aux.lower⟩
