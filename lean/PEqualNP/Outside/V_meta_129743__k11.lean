import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129743__k11_aux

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

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x7240724072407240724072407240724072407240724072407240724072407240
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xc000c0f0c0f0c000c000c0f0c0f0c000c000c0f0c0f0c000c000c0f0c0f0c0
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff000000aa00aa00ff000000aa00aa00ff000000aa00aa00ff000000aa00aa00
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff000000f000f000ff000000f000f000ff000000f000f000ff000000f000f000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x40004072407240004000407240724000400040724072400040004072407240
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x7744000022002200774400002200220077440000220022007744000022002200
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xff000000fa00fa00ff000000fa00fa00ff000000fa00fa00ff000000fa00fa00
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffcc00c0f0c0f0c0ffcc00c0f0c0f0c0ffcc00c0f0c0f0c0ffcc00c0f0c0f0c0
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x7744004072407240774400407240724077440040724072407744004072407240
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(1, 9), (2, 6), (4, 6), (4, 12), (5, 13), (7, 6), (8, 9), (8, 12), (11, 9), (10, 14), (15, 13), (15, 14)]
def r1sG : List Nat := [1, 2, 4, 4, 5, 7, 8, 8, 11, 10, 15, 15]
def r2sG : List Nat := [9, 6, 6, 12, 13, 6, 9, 12, 9, 14, 13, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [16557350979078]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd5ebc12665c52c3b57e3d3b016bd3049
  | 5, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555fafaff00f0f0ccccaaaa00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8d6495148d146884
  | 5, 0, 0 => 0x8d14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2ced3dfc0c3cf22d3103f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaeffffd9ebea26551026
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 6 := S_15.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(2, 6), (4, 6), (4, 12), (8, 12), (10, 14), (44, 12), (46, 14), (34, 38), (36, 38), (46, 38)]
def r1sG : List Nat := [2, 4, 4, 8, 10, 44, 46, 34, 36, 46]
def r2sG : List Nat := [6, 6, 12, 12, 14, 12, 14, 38, 38, 38]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [50775875520006]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000000154000001540282800002828444400004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8278d9ad1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe007cfffd3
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 5 := S_46.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(1, 9), (8, 9), (41, 9), (17, 25), (24, 25), (24, 56), (40, 56), (41, 57), (48, 56), (49, 57)]
def r1sG : List Nat := [1, 8, 41, 17, 24, 24, 40, 41, 48, 49]
def r2sG : List Nat := [9, 9, 9, 25, 25, 56, 56, 57, 56, 57]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [45256758855945]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0000000303000003030000c000c000c000c0202020202020202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf13383da8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83f8ffe9f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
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

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 5 := S_57.noCircuit

def isoMv_60 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 9), (2, 6), (4, 6), (4, 12), (5, 13), (7, 6), (8, 9), (8, 12), (11, 9), (41, 9), (10, 14), (44, 12), (15, 13), (45, 13), (15, 14), (46, 14), (34, 38), (36, 38), (39, 38), (46, 38)]
def r1sG : List Nat := [1, 2, 4, 4, 5, 7, 8, 8, 11, 41, 10, 44, 15, 45, 15, 46, 34, 36, 39, 46]
def r2sG : List Nat := [9, 6, 6, 12, 13, 6, 9, 12, 9, 9, 14, 12, 13, 13, 14, 14, 38, 38, 38, 38]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [16557350979078]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 1
  | 5 => 21
  | 6 => 17
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7d11fbb5
  | 5, 0 => 0xfdcc5a23fdae0f0ee55cee25cb17515ec5ac41f6a9834fbfa835d8cb9b8f49e198fa57c17fec20777b86ccb67764c7f87167d63b66b9fe154f9c2c004c2944254617139e2feb7fd11e84921816b4c83a0f49110e
  | 6, 0 => 0xec19ac9cddfd62dfcec1e1d5cb56f506bcaa8a54a7be4e76983672418151f4be7bde9db267219c705b081aa8578aea253f42ac8c3c08d0230bf0396e058fe465058847cc
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000ccccff000000ff003333000033330f0f00000f0fffff00000000fa000000fa00c8c80000c8c8aaaa0000aaaa
  | 0, 1 => 0x50500000505afaf0000afaffafa0000fafaffff000000ff555500005555f0f00000f0f000ff000000fff0c00000f0c0
  | 0, 2 => 0xffaa0000ffaaccc00000ccc0ffcc0000ffcccc000000cc00fff00000fff0f0000000f000fcfc0000fcfcc0c00000c0c0
  | 0, 3 => 0xeeee0000eeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x61947028d475a5466680aa331d6451ce47028cd1801466381ea3380895198ee028ccd08158a3812a332965519941028d402a546641c0a3300a45
  | 5, 0, 1 => 0x332ac051b4e04a8da23814755500a3128e05
  | 6, 0, 0 => 0xd4702540331c04519a2a381873328e06199470258666a8e06199583818033280551dcca381803334e0519947a0186651c0561d4ca38186651c04600cca3ad466548e06
  | 6, 0, 1 => 0x6651e006
  | 7, 0, 0 => 0x3328e05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdd5228ffc022add107c3faa008fb00cd12047331
  | 0, 1 => 0x104c2577f3efb3dfaa3fb8cceef83c7003fcf820
  | 0, 2 => 0xcfff1cd520dffe28d500efffc8f800ffd3ecd020
  | 0, 3 => 0xdf733
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc4260ffd903bd900341f00000ffd9fc42603351
  | 0, 1 => 0x3351ffffff0026fccaeffcbef0026ffcbe
  | 0, 2 => 0xffd9fc426fffff0c400fffff0fc98ffcbefc426
  | 0, 3 => 0xff777
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 25 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 25 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 25 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 25
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf92659b3cc33711ec7510272a3ae23709fbe80ec9082ffe28b778fc17c1ba1ea78fd1a20776f216d6ce020e0694da5e257be753e3d9fbbbf3b576e7937bfde28362a5f56340902993029c4c72f9f757d2deb890a254090941cc938b519fcdcbd0a53b1a8
  | 6, 0 => 0xfd188c86e9475e4de2354b11db303c9fd975ad84d37ae575d0d157b6a2db35a47f3856a26bca2ef03c6da0a33b576e792c66de4114f99a1c14de6d0405616d1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21010e1010a101c510100000811010610100001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x27feaf35582188d8688
  | 6, 0 => 0x1b018000018
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 1 => checkCutEntry dom_15 roots_15 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 17 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 17 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 9), (8, 9), (11, 9), (41, 9), (17, 25), (18, 50), (24, 25), (24, 56), (27, 25), (26, 58), (34, 50), (40, 56), (41, 57), (42, 58), (48, 50), (48, 56), (49, 57), (51, 50), (59, 57), (59, 58)]
def r1sG : List Nat := [1, 8, 11, 41, 17, 18, 24, 24, 27, 26, 34, 40, 41, 42, 48, 48, 49, 51, 59, 59]
def r2sG : List Nat := [9, 9, 9, 9, 25, 50, 25, 56, 25, 58, 50, 56, 57, 58, 50, 56, 57, 50, 57, 58]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [65125579557129]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 87
  | 5 => 670
  | 6 => 473
  | 7 => 33
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb85f676cb2225285aff79ac1aef90d0fae6d8ee1a8e1e0c3a7309b279db52cf79687f0cb9659563994445263902d1418854a61e084212c548373d33180dfedf87e5f73727d2ca52179b4aa9776013ad16e9efb036e6b5eb36837cf5766a6cc5c62f13110612c865f5e97d6765ba0635e5b742fce536026d74c2709ae49a68f2848f745d847f7fff54685e6a03e5170863e42a4a73d3c2c403b14eeb83aa3540339e616b939b32eab37b6ae8f3635a71833bb6f4731c344443062dfcb2fdaf81b2eb66b182dd85dc72b8d1bd7282552ec24d4650d2475aca02373db4a1ef289971ea7428d1d6d0e2d19f5777413b54d6f133f1bab06b2db0505f4d97e053f4c73
  | 4, 1 => 0xfd3d3d24f74ebd03f0da3e8cef2e41a4e53c932ae504b41ce336cc89e1bb6ef2e0664bedde33f3d2dcab3c66d85eaf50d7c05570d5140869d26e1141d1f9f6bbd078ef44cfb8fa3ec67127bec4ac5f17bf293c0ebd499829b91d0b0f
  | 5, 0 => 0x170f182b16e7a7f5169ae8581691320d164e9199164d00d815e317cc15d2c02015c7fb3815a322ad1527bcfd1466b55f13b73168139fb7151371f59812eb68dd1222b453117139681145c8b11073af3f105428260fa49cb20f8a84e10f63a6900ec4e7290ec24c770ea6880a0e8c41b80d2e66390c62fe9c0bd85cf30bc16a800a84daa70a3946ef0a21b20109a2140a097e48e20970e87a0906c89c08f8d7720898065c07ff2057074e9fbc06b2db0506ada57b067edab1067bf71506624d1e0658de2f053ff4f804942e5403f3e90603cba63e03af9b2e03876782037ee6a102fcea3502f57739020147a00190d498011cc0a8008219980062450f0023559f
  | 5, 1 => 0x36592b57359ae65f353afde235359f9534ea6a5b34a0e8ae338667e63320d03333169a293303b3fb32f20146329a222531a80ded30c6c19f2f91c9742f4793972ed5a54f2e98dd2d2e836b442dec53182dad78c52c0b851c2b198a682ac759e12aa4390a2a3a5d1529de22a2292a930129036ed628a5e313285a5d152834717e280cdca327882bf82779182a27175ea526e61ca726a629f1266cba382557d263253c66e62539e30e2520032622396a8921c98ad1218b2dcc20322cff202340e1201e6a522004ce7c1fc687291f2623591e03d84a1ddce23a1d7b9c641c8e52a31c2b91e01bfb56be1b616a0d1b3f5d0d1a8c31bf19bfe18f178a201d17162899
  | 5, 2 => 0x50a8cb80508d67125034b354501bbd644fdb9a334fbfa50d4ede100a4eaf431d4de777ad4d0f90e14ca6f86a4c5b2bd94c170be74c1250dc4bb1e5a34ac21f504ab779ef4a7a9e054a52068f49ce25c849a5ccad48eb3d9547e480d947dd7ae04737eb3546f67d47464493ee45107b9544c40fa4444244c943a8503143a7a7e94281d5cb421f50a941fbab0140fa423340f1d145407d5d44407a4eca407294bb40677a1a404bd3e2400634443ecca5da3e852ccd3e10334d3d8a7e9e3d15089d3ca3a3563b4174e73b34db5f3b1b31683a87fc2539ce784a39665497392fdef53902f3e138718e223858689d37d7a832372a7c5d36f65ea636ba2bea369e1a45
  | 5, 3 => 0x65d93e4a65c7be4165b6e62764f39de364f0b63364b71dab641c84cb63508bcf6312923e623e14e261d7a7e6615f526260c3122b602b92986013d9b75ffc89cf5fa284fe5f44b7505f3df0585f26cc2d5e02de625d9084245cea16825cdbcc015c10f2625c0768915b97631f5b794efd5b271d485ac4b1fb5aa1b9bf5a4a651a5a29449c5a127efe5a0c081559d718d259b7eb295953990a5942b6a658ca1f7457a28dd3576e24a5574cef98573cfb2e568d498d5684b29355ef10c8556ba3f055690733553b426e54ac6c2954abd7a9546c854d53dc022153617b6d535eedd7531963d2523c101d518fca97517fd18651417a26511efd445100b20f50c12a9d
  | 5, 4 => 0x7fb0ffcd7f7fb8ca7f24ddea7eb2065c7e9f380b7e50c0867d44e9ed7bf4df697bba73297b4628ff7b360c1d7b02b0147acb46db78fb291378e8546378870e8d774d80237732ef6b7731055c77060716768557eb766c204b764a20d57625c621759bf0df75205e6474bf188e736d5709734b89fc730d0031730a82927307bec872d5c74e7201151571fd0d55715d64c87132df78704288986f2cf4196eecf4856ecbae436eca8d4e6e76d6a36e7577b76e5a87dc6e38799e6dcc8fa06dbbd82b6db679de6d2bdcc26c34ad646b848e446a28e83669979141699167cb6973d9d568a4bde068876cac683a1d5e67c86de06719b776670c46a4670125ba65e03974
  | 5, 5 => 0x9abeef2b9a6e4a0c9975d774993f5a4d992dd88498efb2e2987d6418980613a597a0f5bb96ff526196d5190c967b719a9653187f95fbbfbb95dfbc939522cd019491ccab93d367fe9373003292e3088392cd018492949db79179596a91752b1991715b769113e5439107b4e190a824068f5fb4df8e622ab68e5206b18e4cb8cd8d2cb1f28d16bbcd8cb380168c01d3f88b9fb4e98b79f1ac8b3fa4ad8a975eb0899fd78d8990b9838929a5c98928a02e889fc2ef86a5b2dd84e5d0f28449d6ed833854388330e103828cd10b824f00118226a6f681e2eb6781d2e59e819e16a58192d85a8188be458108e5de8103f201805cbce28057f53d80115c127ff6af67
  | 5, 6 => 0xb0c17c78b0aa61b6b08ada9db0723cd8b06b75e0b0153d82afd0a0d7af9b47faaec7bfd4ae877c75ae47cd3eae282f59ada138adad3ff2d7ad34ee19ac4fd0d0abcc6445aba36134ab4b065bab24695fab049e5aaacfc907aacf43afaa6be19ea9c5fbbaa9a95316a96f1a36a828d88ca8184ae2a80cf89fa7b6badaa7adce62a767e30ea74c888ca6f5d577a68464a4a661529ba5cc42e6a5c2ec18a576a76fa567861da558b22ba546e648a468d19ca441e4a1a3db0f5aa3a17829a39cb255a3339caca2f81275a243b188a1baec9aa159237ba1366c63a04eb6d3a046aacd9fcf81cd9f8200039e9636349e95f3639e3d16699dcc49169cfbd8919c9d5f14
  | 5, 7 => 0xc5345a5fc51013a8c4d478f6c4034cd6c3fa3775c3e5d254c2b16a26c295c835c28dc01ec24164b4c232fe10c217b8cdc21193ccc16c6460c11a98cdc0de2a63c0ccab5ac0b82247c0811a67c06d5d10bfdd2740bfb7ce64bf911946bf6bd287bedae6ebbc9edc84bc7eb314bb87914dbb78fa15badb6f9fbac516c9b9ed2077b9bd3035b94721c9b937cce5b92c060fb91c8594b90c042fb7dd73d4b7a9af40b7487768b747241eb737722eb73768a7b732e0a5b71e5a6cb6d19acfb66ab86db61e3bbbb5bb3732b5515529b5271f1cb5200b8bb5153884b50b8a3fb4ceda29b40706ceb3b99276b3762478b1591820b12f14abb0fa82f1b0e84acdb0c9d09d
  | 5, 8 => 0xdb9e1765db830d30db651d93db0f7688d9a41d9ed97fc8e3d91be07fd88f1b14d875a33bd8505c16d831238dd7920dedd717107dd6bd5c32d677e492d6440ce0d63e2141d5e64593d5092bced4780b4dd3c0077ed3ba5693d3b0f1b5d35782aad33081cdd2d3d01bd26ba7ccd25b61b8d1f9f6bbd1a6ffc1d15eb9ecd145a3cbd0fd6e99d04192d6cf7e460ecef0e4cacddfdb8bcd9b38f0cd16b6b2cca3fb39cc9a604fcc46632bcbdfaa51cbd96cc3cbc8bb1acbb75136cb9ab7c8cafe0c58caf0472ecaad909aca2b79edc9e58483c98e85d8c9806d57c93d7c8ac8bada7ac81479e6c7e08f28c7790d20c6e304ffc6d5942dc68a05b6c5eeb8e5c5e7f1ed
  | 5, 9 => 0xf54e5f2ff4d6245ef4a8dc1cf42597fdf3f9d45ef393cb35f37f994ff34fedfbf223f341f19bfe59f0dd32ccf0d71e11f0bdabb3f084f952eff65784ef9f34b5ef8c025aef450f33ef290268ef14c281ee65425eee1eef0fedcc4aededa7df63ed690fd4ececff89ecb908c5ec0035b8eba8940eeaec3cf1ea1393e2e9e8930ae9a67855e97dba26e936d2a0e62e0954e5fcf6d5e5cff3aee5b3673be55c07f1e4fac21be4c1ab10e41ed2e0e40d785ae3f08d34e300b188e266222de2457025e2071320e13f0746e0b5df76e0a9b2d5dfffd923dfbffcf0df313b5ade43c661de1fe8c5de1a0e0fddf781b8ddd98c74ddc4d3f4ddc13115dcc2beeadc0d00b1
  | 5, 10 => 0xffc0e716fea69ebffe3951a1fdf21ea0fd7108affd4cf349fcee41ddfcddec59fc630057fb64177ffb2da651fac360dbfa493175f9f1f218f9ed3ea9f94d85a3f945d06af8ed7376f8c01b92f840a0b2f8071f16f8048daaf7b1ea2cf77243faf73f4caff6fa5c17f6d09d17f630f00ff5b184e9f5ae51f9
  | 6, 0 => 0x2313ceb722dc142022b211b621c98ad1218b2dcc214ab403213b33881f67255c1f65d2121e885fc91d7b9c641d328cd31c69f4651c311d641c2d5a561c2b97601c2b91e01c2883c71bc5544f1bad76361afd6b9b19c45e5419b8168018b614d5181c05f8170178b315ba0beb15b3777a15862d3b14ecd21f13d1fcd7134e83c4133e713f12edf1a3128d66fb125ffa72104786801036f8d60fd568ce0fb6f6d10f63a6900f0260ba0e6d31dd0e5af45c0e310d2b0d6ebd470ca2ad550bbb60490a625f7c09310292090c821007ff205706b4a15706a72c5f0620e99a04942e54044cb8d60447e2470387678202c3087e02ba013b029e0a34021a08300062450f
  | 6, 1 => 0x3f6479383f2806a83ecca5da3ea163cb3e7591563e70bac73dffed743de9876c3d6f1eff3d45a29b3cfbeaba3ce606333aeb8cb53aa69dd83a9ef4f83983e33f39760cc4396d0f6e38c9eb16385ec8e5380242eb3794ccb3378eeb79373604d836af15f835359f9534c5710934c550773483af6e3416765833a9b2a9330ef5223303b3fb31a80ded30d9886e3060454f305ed37a2fd609292f4793972e98dd2d2da41d8f2d2ec19c2cc19fda2c72e1272c4877812c18e5692bb26c992bad960a2b7939922b11d46e2adb6a2a2ab476292a827dde29dfe903293946c128a459e926e50d0f253f1e2e251b493a24bd8a78249d61082476f5f62432575c24076732
  | 6, 2 => 0x5d6d0d235d0e41fb5d06a59a5cf4d2525bafac8c5b7c3a935b25c0045affdcdf5a1c091959092ccc58f63c6558f1d0035777458f56fd873c54abd7a9545ec2f5541ee3ac53f5649553f08e0653de039153660379523241d651be7225519c681a518fca97511efd4450fd74fb501b71054faa48a44ee98b7b4db527d74d0b67864c80fcfd4c2eb4744c2c264e4c0bcfb04bc13e3c4b7aca9c4a5987c14a25c1144a002b7b49ce25c849a5ccad495a244b494e4b3548d48d6a48c860c947e480d947e1077647833b0346fc9e7346dbcea54638bc034602f55d45ef979044c40fa44446364143e5a6ea43cbfcf34370c8e142ab7d4b42ab3da9400634443f6af775
  | 6, 3 => 0x812576f38114018c7ff6af677f95e64c7f60166a7eb9964c7e50c0867d6da2187cdff2217cbd1d137c6681337c4cd73c7bb003667b0a16d1795292f678f12a1a78870e8d7753fbaf7713062576ae9709766ca3b674c3f4f974bf188e7493c4e07407ca1a73f2fc8a7361c2ea734caeea73277821730a829271f4eae17010d4096ecfc86e6ecbae436e6252366dc3019c6dbcc28b6daaec266d380ad06cb2dc486b7825c16b26dd0e69e39a5d696d0a1368b6b4d46842039367df950a670c46a465cf3876641c84cb640fd9c661acb0385fa284fe5fa23d215f90f1ee5f5742815f4ab62b5f4421ba5edd3ff35ebcee5f5e63dae35e6198e25e119dbf5dd032dd
  | 6, 4 => 0xad3ff2d7aca4822fac88a463ac2d6267aa1a58f5a967b509a828d88ca74c888ca60b8ae6a5a38837a576a76fa533b691a5240f61a3ff4a9ca3f04d9fa3954a7ca30732c0a2c94220a01711039fad33469f150c9a9dae82859d544d899d1f6fec9d149ed09cf27d5b9c1bdd469b35481d96e8f65a961dd611949eeb84943086d5942a331093cd76c59374a8b293621e3d92e607d592cc13e3925c6e2e92590b099257979f912c7f739113e543907948c58f97c61e8f8041d08f5fb4df8e622ab68da572488be91fc38bdf46858b8e71108a001e7389a9dbc0895ee1208902944a8850daf3883e11d28747e9818715e09a864fd87f84ad009781abf49e81729c49
  | 6, 5 => 0xd50c53cbd4ec02b3d3d117a3d35782aad2dbdfc6d2d9e1aad2502e8fd19287c9d0fd7416d0c36bd4d0b1d339cf7e460ece1d5439ce10085dcdf7ec3ecdeaa29bcc7c29d1cbf582fbcb4886e5cafe0c58ca1aedeac97e0056c84a408cc75c9e4cc5dd817cc59e75ecc5700b44c4261685c3c051f7c3ad22c1c354cf67c2e35fefc22ab609c1a9de74c0b515ecbffd4df6bf8fd7bebf67a6ecbd59f062bd4cc0b8bc5f363ebbe5f767bb78fa15b99e7f7ab960281ab8ac1506b81bfaa1b71e5a6cb6d19acfb6520438b62466a4b6097297b5f0be62b5ee7c61b5871bcfb5238496b3e83135b32afe92b31a5cbfb1857134b1720463b0895a51af93e06eaf39fffd
  | 6, 6 => 0xf4e01087f33df63bf18240daf1474e22f0dd32ccf0dc2aa3eff65784efef908cef6113a7eec460d1eebe098eee82f3c0ee6432c6ecbc01e4ecb908c5ec490353ebb17d13eaddddefeac8395dea88b906ea01995be9ceeface9732949e9716f70e8c92918e6f491ece6a25b7be66165f1e63fe7e1e59d0667e5549f1fe519d867e4fac21be414ccf6e3a77b58e3671ea8e35629e6e1e88f52e17805f1e13f0746e021f484df9b2bafde2e8696de1a0e0fddc13115dd36efa1dd329d31dc502ae6dc3b20a1dc013c14daf47542da90f8f0d9ec5d2dd9518d6cd929f383d8ba77a3d88f1b14d7f7b97cd6e04b7ad6dc53aed6572792d5d527d2d57ca830d579ca03
  | 6, 7 => 0xff8168a2ff7f26a1ff39a215ff3497e8ff13f26afe8d4fd5fe78a72afdd207b7fd61eb87fd1d9b12fc9147a8fc4496c0fc34942dfba20aa8fb02aea3fac9d792fab971d8fa4cc9e4fa493175f9248aaef8f83b8cf7ceb243f6194ea3f61500dbf5a25667
  | 7, 0 => 0xff8168a2ff13f26aebb17d13e4fac21bdf9b2bafdd329d31cf7e460ebc640ccdbc5f363ebb341e12b5f0be62a967b5099d544d899374a8b29113e54389a9dbc07e50c0867d6da2187a230fa478f12a1a771306257407ca1a6ecbae436cb2dc48638b81de5bafac8c47833b034638bc0343cbfcf33d562263104786800f0260ba0d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0c0f0c00000000f000f0000000000c0c0c0c0c000c00a0a0a0a0a000a00f0f00000f0f0000c0c0c0c0c0c0c0ca080a080a080a0800300030f0f0f0f
  | 0, 1 => 0xf000f000f000f00a0a0a0a0a0a0a0aa000a000a000a00808080808080808a0a0a000a0a0a00f0f0f0f00000000f0c00000f0c0000a0a0a0a0a080a08
  | 0, 2 => 0xa0a0a080a0a0a08f0c00000f0c0f0ca0a05050a0a0505f0000000f000f00c0c00000c0c0c0c00000000f0f0f0f303030303030303f0f00000a0a0a0a
  | 0, 3 => 0xa080a000a080a00f0c0f0c0e0c0e0cf0a0f0a00000000f0f0f0000000000f0000000f000000f0f000000000000a0a0a000a000a0000f0f00000f0f00
  | 0, 4 => 0x80808080a0a0a0af000f000a000a00c0c0c0c08080808a0a0a0a000000003000300030003000000f0f0f0f0000f0c000000000000f0f000000000f0f
  | 0, 5 => 0xc0f0c0f0c0f0c0fc0c0f0f0c0c0c0c0000f0f0f0f0f0fa0a0a0a05050505f000a000f000a00c0c08080c0c0808f0c0a080f0c0a08a0a00000a0a0000
  | 0, 6 => 0xf0e00000f0e0000f0c0f00000000000030f0f00030f0ff0f0f0f000300035050a0a05050a0af0c0f0c0a080a08c000c000c000c00507050705070507
  | 0, 7 => 0xf0e0f0e00000000a0b0a0b0a0b0a0bf0f0a0a00000000f000a000a000a00f0f00000a0a000050505050a0a0a0aa050a050a050a05c030c030c030c03
  | 0, 8 => 0xa0a00000a0a0a0ac0c03030c0c0303a080a080a000a00a0a0f0f0a0a0a0a50a050a050a050af000f00000f000f90909090909090900000000f0c0f0c
  | 0, 9 => 0xb0b0b0b0a0a0a0a303030300000000f00000f0f00000fc0c0c0c03030303f0f00000f000000f0c00000f000000c0c0c000c0c0c000000f0f00000f0f
  | 0, 10 => 0xf0c0f0c0f0c0f0cc0c0c0c0c0f0c0ff0f0f000f0f0f0050505050505050500f000f000f000ff000f000f00000080b080b080b080b00f000f0f000f00
  | 0, 11 => 0xf0f0f0f0f0c0f0c0000000000f000fa0a0f0f0a0a0f0f0000a0a00000a0af0f0f0f000a000af0f0f0f0f000f00f050f050f050f05500050005000500
  | 0, 12 => 0xf0f0f0f00000c0cf0f00000c0c0000003000300030003f0f0f0f0a0a0a0aa0a0a0a0a0a0000f0f00000f0f0c0ce0e0e0e0e0e0e0ef0f0f0f00000505
  | 0, 13 => 0xf0f00000f0f0f0ff0f0f0f0a000a00f0f0f0f0c0c0c0cc0c0c0c00000000c0c080808080808f0c0c0c0f0c0c0cc0c00000c0c00000000f0f00000000
  | 0, 14 => 0xc0c0f0f0c0c0f0f0000c0c00000c0cf0f0f0f0a0a0000f0a0f000f0a0f00a0a0a0a0f0f0f0ff0f0a0a0f0f0000f0c0f0c0f000f000000f0f03030f0f
  | 0, 15 => 0xf0f0f0f000f000ff040f040f040f04f0f000a0f0f000a00f000f050f050ff050f0500000000f000f0f0f000f005050f0f00000000f080f080f080f08
  | 1, 0 => 0xf000f000e000e00f0f0000000f0000c0c0c0c0f0f0f0f0000f0c00000f0cf0c0f000f0c0f00f0a0f0a0f0a0f0af0c00000c0c0000f0f00000f0f0505
  | 1, 1 => 0xf0f00000f0f0f00f0f0a0a0a0a0a0af0f0f000f0f0000c0c0c000c000c00f0f0f0f0f0f0000000000f0000000fd0d0d0d0d0d0d0d0030003000f000f
  | 1, 2 => 0xf0f0c0c0f0f0c0cd0c0d0c0d0c0d0cf0f0f0f05050505f0f0a0a0f0f0a0a00005050f0f0f0ff0a00000f0a0000c0f000f0c0f000ff000e000f000e00
  | 1, 3 => 0xf0a0a0a0f0a0a0af0f00000f0f000ff0f00030f0f0003303020203030202f0f0f0f0000000ff000f0f0f000f0f0000f0000000f00000000f0f0f0f0f
  | 1, 4 => 0xf0f0f000f000f00f0f00000505000000f000a000f000af0f0f0f0f000000a0a0a0a0e0e0e0ec0c0c0c0d0d0d0d00000000a0a0a0a505050005050500
  | 1, 5 => 0x50505050000000000003030000030300f000f0f0f0f0fc0e0c0e0c0e0c0ef0f00000f0f0a0a007000700070007f0f0c0c0c0c0c0cc0c000000000000
  | 1, 6 => 0xf050f000f050f000070700000707f0c0f000f000f000000f0f00000f00f0c0f0c0c0c0c0c005000500050005504050405040504f0f0f0f08080808
  | 1, 7 => 0x50505050f0f0f0ff0f00000f0f0303000050500000505f0f05050f0f0505505000005050000a0a0a0a0a0f0a0f303030303000300f0f00000f0c0000
  | 1, 8 => 0x5050505050f050ff0f00000f0a0000f0f0a000000000000000000c0c0c0cf0500000f05000080f080f080f080ff0f000f0f0f000f00f0000000f0000
  | 1, 9 => 0x10101010101010100c000c000c000cf0f0e0e0000000080c080c080c080c00f000f00000000f0a0f0a0f000f00f0f08080000000000000000f0f0a0a
  | 1, 10 => 0x5050505f0f080808080808a0a0e0e0a0a0e0e202020202020202505050505000500f000f0c0f000f0cf0f0f0f0c0c0000f000f000f050f05
  | 1, 11 => 0x7070707f0f00000e0e0000f0e0f0e0f0e0f0ef0f08080f0f0808c0c0d0d0c0c0d0d3030000030300000000f0f00000c0c303030003030300
  | 1, 12 => 0xf000f00c0c0c0f0c0c0c0ff000f050f000f05f0f0f0f0a0a0808e0e0e0e0c0c0c0c000000003030303a0a00000f0f0f0ff000c000f000c00
  | 1, 13 => 0xa0a0a0a08080808c0f0c0f000f000f00f0f0f000f0f0ff0a0f0a0a0a0a0af0f0f0f0f0f0c0c00000000f0f0f00a0a000000000000f000f000f0f0f0f
  | 1, 14 => 0xf0f0f0c0f0f0f0ca000a0000000000f0f0f0f00000f0f303030302020202f0f0f0f0c000c00a0a0a0f0a0a0a0ff0f0f0c00000000e0e0e0e00000000
  | 1, 15 => 0x5050f0f003000f0003000ff0f0f0f0a000000f0f00000a000000505050f0505050ff0f0000080800000000f0f05050f0ff0c0e0c0f0c0e0c
  | 2, 0 => 0x404040404040404a0a08080a0a08085050f0f05050f0fe0c0e0c0e0c0e0cf000f000f0c0f0cf0f0a000f0f0a000000f0f000f0f0fa0a0a0a0a0a0a00
  | 2, 1 => 0xf000f000f000a0000f000f000a000af0f0f0a00000000f0000000000000050f050f050f050f80808080f0f0f0ff000f000c000c00000000000000f0f
  | 2, 2 => 0xf0f0c0c00000000c040c040c040c0400000000f0f00000000f0f00000a0aa0f0a0f0a0f0a0f00a000a000a000a8080f0f08080f0ff0f00000c000000
  | 2, 3 => 0xe0e0a0a0e0e0a0af0f0c0c0f0f0000a0000000a000000e0e0c0c0e0e0c0ce0e00000e0e0000f0f0f0f0f0f0f00f0f0c000f0f0c00f0f0f0f0f0a0f0a
  | 2, 4 => 0xe0a0e0a0e0a0e0ae000e000e000e00f0f0f0f0e0e0e0ef0f0f0f0f0f0a0af0f0f0a0f0f0f0ae0e0e0e0a0a0a0af0f0e0e0f0f0e0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xd074040d40e06c040b40d01804194050081c18405024041740b0081c1240503c041540a04c1c12405024021140803c040e40181c1a0c405024040b405024040840181c04014018180a0440180802004
  | 4, 0, 1 => 0x78b81c2d40181c040840183c042c4050ac542840d01804044050a4042840d03c04274018984a244050241c234078081c224038240401403884040141003c040e4048080212405024041f40500c3c0c4
  | 4, 0, 2 => 0x181c5e0e40500c0439405024040440d01c040140181c1c2340500c700e4050dc04014018d8041f405008023541a024040e40503c04334018c80424405024620140181c021140502404304050245e0e4
  | 4, 0, 3 => 0x500c1e414048081c404018fc040140500c5e3e40181c040441e8ac042840d0f00424405024020c40d018040141d898042440d03c5c0e40181c620140d098042440500c640c40183c043a40181c04304
  | 4, 0, 4 => 0x258180404405128044540506c920b403808024840d03c044740503c8c0e40181c044540181c020c4050240401405084040140d050040e40503c5c44405058040e405050260e40500c0443401908040e4
  | 4, 0, 5 => 0x500c1c514018081c5040500c9e2340d0389c234050241a0c405134040e40183c980e4
  | 5, 0, 0 => 0x1818040e2f283c0454240494340f030081ca0a07808ba5c50500c1e0408a96c06020714d4b403030081ca0a0d15c1c1150183c042709282806590116141457048c41ca0a0183cac0e5051543649072828120f011514141a01038a6a1a07948040e5
  | 5, 0, 1 => 0x503c364907299c1e02071214146607808a8a0a078941c4850515c040e1aa828063107195414030d80802a640183c046353103c040e092828065701151414033083846a000181c040143000c1e02072828060f029514be0a048081ca0a048081c0d5
  | 5, 0, 2 => 0x19c40c0207282876020714d4140f01038e0a6f01038a61253783c260e0929b80606010394680301038caa0a0183c04015050dcae020729b41e6c071214141a079ac1ca0a3503cd20e5050382223242828340f248394145701038d0a0a0483c1c0c5
  | 5, 0, 3 => 0x500cc22f07280c1e0202049434570103824a0a3d0081c6852d12c0c0207282806021f1954060f01038f2a033c0081c1250503cee0e3b28ec1e06010394ea0307808a8a0a019d0040d5050681e020ca8280657008314de0f011cc1ca720d03c040e5
  | 5, 0, 4 => 0x500c4c022a28281e0e089a14c80f0109090a0a019241c535018fc1e02072828ae0200921414570103890a1a2b81c040e50500c1e5408a8281e0507121414033f008a8a0a3e8081c535078081c2d3428f40657010394140301038f8a033d83c040e5
  | 5, 0, 5 => 0x195c040e2028280454299214340f428081ca0a07808164850515c040e4228290609010394141a0780808a0a0d1e0040e50500d040d08a87006570103941481078081ca0a4003c040e50512c1e020728681e02070914fe1a078081ca0a01898040c5
  | 5, 0, 6 => 0xe00c1e0205a828de0f010394148f078081ca3d0183c1c1154700c1e02122a34340f010394141a07a301ca1a07838221253a83c040e242a2c34020714d4141b0103914a0a0195d120e50500c040e44282806870103941486078081ca0a3d0081c485
  | 5, 0, 7 => 0x4a0f41e021428284c02071214060707808a8a6d0d03c040e50183c040e49a828069201035414550d808a8a0f01038d01250d03cc2021228281e02070b541403488081ca3b078081c2450503c1c1124280cae310704941403480081ca0307808a8125
  | 5, 0, 8 => 0x500c560e08a80c1e02072614be03038081ca03038081c0d52d00c0c050728292e0f34951438030783822a0a01808085350515c12022a2828060f4b039406820103424a0a01850040e50500c1e2a2a2a54340f0103940657038c41ca0a2a824040e5
  | 5, 0, 9 => 0x52741e02072828060f072714340f070449ca9b0183c040e50500c4c02142828060f0111d406070783818a0a01808a8655050241e0200a82834571883941409078081ca0a0d03c04545050841e020728293402072654060e0894c24a1a2b818040e5
  | 5, 0, 10 => 0x383c040e242828060f01281406020708c24a640183c04245051981e020728f4060f15039414032b80802a0a0d208040d50500d3e0206a828062f070454da3b078081ca0a4a0ac04285078081c48092828ae09070314149e078081ca0a0183c9e115
  | 5, 0, 11 => 0x500c1e020428f4340f010394b4030303822a030780946125050ec1e022a280c5602070494de0f0115024a3d0786c040e50500c1ea2072828340e0894d4140f1503890a0a019c4045450183c047350a80c1e61060494140307030caa0a0186c040b5
  | 5, 0, 12 => 0x50081c533428683a0f01039414032b95022a750183c040e50500d06020fa829520f54039414a70d8081ca0a5303c045450500c040e52a828067a010394140301150a6aa40d03c040e50d03c0c0e08a828060f0102d414030f0081ca550e06c040e5
  | 5, 0, 13 => 0xe03c360207280c5e0207049434570103848a0a0d0081c2352d00c040e56a828060f56039414ab078081ca0a2583c0a0e50500c562a072828de1401039414030713846a0a018081caa50500c520207280c7e5701039414020719490a03418081c125
  | 5, 0, 14 => 0x500c4c02072828342b010395601a078081ca950183c04af5052381e02142828060f24951406831b0081ca8b078081c2d50500c1e0108a870340f010394141a0798418a0a079a41cae50500cae0d0628681e02072b541403388088aa0a2595c040e5
  | 5, 0, 15 => 0xd03c040e3428281e02072d94141a5a8081ca035983cd80e50506906020728281e02072d1414940780850a3d018081c5350520c3602072828060f0105d414710103890a1a5983c040e50500c040d592868040e298494146f078088ea0a0183c04b15
  | 5, 1, 0 => 0x36868ae02072828062f3603954e03030081ca0a2b8081c2d50515c1c11242828342f01039414bc0780976a1a07808480d5458681e022a2828060f012e9414030783972a032b808a8125051bcae02072828040e29921414b8078081ca0a018081cb75
  | 5, 1, 1 => 0x2d0680c02072ac006020714d414030103984a0a608081cc050d03c040e5fa8297c0f010394060f0100424a0a0780850bd50183c040e09287006020714d4144b0783822a640183c4a2450500cc20c29a8681e0e1204541403078083ea032b81c04545
  | 5, 1, 2 => 0x5068ae022a2828060f0131d414c6078081ca0a2b884040e50500cf0022a2b14060f0103940636078081ca0307a141cc450530c1e022a280c0e0f0100540607078081ca6d3303cd80e50183c040e0028281e4907121414550d8081ca032b83818125
  | 5, 1, 3 => 0x503c1c1116a9fc06020732d414a9079a41ca0a0d03c040150500d940206a828340f010394ae020712024a030795022125053241e02072828de0f070454060f0103990a0a4e95c040e50e00c1e4907280cae0707031414570480802a0a2b824040e5
  | 5, 1, 4 => 0x2b81c040e242828062f073394141a2b83818a640195c0424505198ae020729b4340f0704559a03078081ca5b0183c040e52583c040e092828063c010394140307330a6a971e83c040e53203c040e3428280602009954144a078081ca0a018081c655
  | 5, 1, 5 => 0x3a80cae020728281e0202121414090783822a0a3c0081c4850500cae0e6a2828340f2a0454140307809a6a0a690081c4850500cae0205a828060f010c1414032b80810ad10d03c040e50500da0020728680c020714d41403078319ea0a018984a0e5
  | 5, 1, 6 => 0x500cae0108a8281e022a1a14060f1283824a0a5303c040e5078081c2d09280c1e021235d414032b8c4a8a0a018080253507838224809282806020714d414034100802a0a6b03c040e5050ec1e020729bc1e02070494140f0135490a8f078081c125
  | 5, 1, 7 => 0x500cae020ba9900626010914c803078097eadc078081c125051f41e02072828060f6d839414032b80962a0a078088868501850040e09280c1c1111849414030e8081aa640183c48115051981e0e08a828060e6d08d4140f01039b2a0a0183c1cd85
  | 5, 1, 8 => 0x500c1e0213a828340f128394fe1a01038a6a3d0183c045453a80c1e0e08a829bc0f01039414036e80802a03078088e1250483c040e09282970570103946803078081ca1a07808a81250500ca81129a828060f0584551c1a0780848a0a4a15c04285
  | 5, 1, 9 => 0x183c040e70a80cae0207049414571883890a0a0d038222350500c0c0202280c1e050704940e09078081ca0a07808a84850503dc069072828060f010f941403190081ca0a0183c04195038841e0207282896020714d4060f01039bea1a0103848535
  | 5, 1, 10 => 0x195c040e0029680606010114060f36039c4ae40183c040e50500c045411a99014032b8314340f718081ca0a430081c5353aa501e021428281e02221214cc0f0103824a8b0d03c040e5368681e6c07292c1e06010394340f01039c4a032b80802125
  | 5, 1, 11 => 0x500c3602022828de020714d4146f0784c1ca0a018ac045455800c1e022a280dd0020739d414032b83846a0a0183dcc0e50500dca020728290402069214b40a048081ca6e0183c042450195c0e0200a80cae07010394380307808a8a0a018981c115
  | 5, 1, 12 => 0x500d06022a282806250714d4141a078141ca0a2a86c040b50530c1e02072828040e298b54060f01039d4a3d078081c285050ec1e250728281c11299214149d01038caa0301150a6125052381e0274a8281202071954060f0102c24a0a4a03c50115
  | 5, 1, 13 => 0x500ddc0207283c0c02070b55163b078081ca1a078081ce75320681e02122aac1e02070494145501039daa0a01bb0040d5758681e020729b434020714d4de140103824a3d078081c48505068ae0200a828060f010114141a2b8081ca0a019e004015
  | 5, 1, 14 => 0x7880c1e020728281e2e071a1414020708c90a0a0d03c040b53783c0447092828aa1b07045414032b8bc1ca03130081c12505024040e00a8681ef0010394340f01039dea0a6e0081c5350183c1c110929b4066c0714d4140317808a8a03078184a0e5
  | 5, 1, 15 => 0x515c120e08a8681e060115141403179a41ca5a01818045453a8681e02072a501e02140494380f0103890af30d03c040e50500c1e027928281e610612147a03158081ca0a048081c5350500cae0218280c0e0f070454de1a078081ca0a0d008a8535
  | 5, 2, 0 => 0xd018040e06a8281e02073e54c83b0780848a0a2583c040450500df002072828120f18839414f7048081ca1a078081cf650500c0a0e29a8287657010395ea0f01038d0a6f2b8081c12501038a648092828060f073d14142b0103890ab0078081c485
  | 5, 2, 1 => 0x503c040e1aa8285e02071214140307808a8a0a0d098040e57e80c1e02072829f80f010394140307809f6a0a01838226550500c120200a80c1e06028394c80301090a6ab07d03c040e5052501e2a142828cc020714d414830103890a0a0d03c1c115
  | 5, 2, 2 => 0x78081c2416a8281e02074054ea3b078081ca6d0d03d500e50500c1e02802828065706151414030780888a0a078081c6850500c040b29a9543602070494060f01039fea0a078b81c48500028120200a0280602073f9414032b8c402a0a018ac04285
  | 5, 2, 3 => 0x321bc1e02072a9c3406010394140356038a6a6f07838221250500c1f040629680c020712152e0f3483824a0a01a08040d501c0c040e09295c120207049415020780850a033d83c045451a00cae020729d406020714d4060f1503824a0a1b83c040e5
  | 5, 2, 4 => 0xd03c04242a28f4060f010394340f01038c6a8b0d15c040e5050ec4c0207280c040e32849414030792416a5703824040e50500c0e0200a8681e0207049414570115090a0a0195c043e50500c1e0222a828060e0894d4ae07108081ca0a1d83c1c115
  | 5, 2, 5 => 0x500cae892a28681e0207421414570703090a0a4a00850535050681e2a072828060f44c1d4060701038caa0a07808024850503c040e242990060f013bd4140f0d8a81ca1a0383c040e5052501e02832968060701039414940780a0aa0a2583c04545
  | 5, 2, 6 => 0x183c040e2028283402071954760f0103824a0a3783c045450503c040e422828060f02811414034100a16a0307c24d80e50500c4c0212280c1e020742943803078081ca1a078081ca15019c4040e092829f40f010394340f848081ca6d078081c2d5
  | 5, 2, 7 => 0xd03c040e272a2c340f0704561a03078081ca0a0183c4a5450195c1c1109280c0e02070054140f011505aa0a53c30040e50503ca81124280ce20701039406020714c24a0a0d0f0040e50183c260e09282a041b0103941403158081ca0a0195c04045
  | 5, 2, 8 => 0x195c0e0e08abc40657010394da03079b0a8a0a0183d2c5450500c540e29a828060289c494140f0103a22a0a018bc1c6550500ca81111aa54340f0115141510078081ca0a0183c044f50181c040e29a828070f010394da1a07808a8a0a018081d0e5
  | 5, 2, 9 => 0xda1a079a41ca0a01818040150181c1e310728280678010354140307c58a8a6f078081d155051c4940207280c1e490704941403078b81ca0a4b9a41c53505068e2020728281e020745141403178081ca0a6e03c04545
  | 6, 0, 0 => 0x3f82806020714d92e03078081c1260500c1e0e2a0458000a0195c045450500c1e022a049814f70183c040e60545c060f010398001a07818040e50500c1e020683181403078081a546001680606010394c80a0d03c040e60503c040e24265814032b83c1c11605154060f248398000a0d0081c535
  | 6, 0, 1 => 0x280657070314140307b8c040e60500c1e0207301814bc0183c040e645828060f010398da0a0183cd80e60500c1e02073898140301038a712600028060f010054000a0183c040e50183c040e09311814036e83c040e60500c1e022a2ed8140307984040e636828340f01039814030103848536
  | 6, 0, 2 => 0x28060f2a0454060f01038a81268c028060f01039806570383c040e60183c0469070498140f010381a4863200c1e0601039814970d03c040e60500cae02071218140307c30040e60195c1e0207049814032b8081c2863202806020714d8060f010382515632028760f010398140f0103822486
  | 6, 0, 3 => 0x5464060f010398ea03078081c2862d028060f028398000a2583c040e5000681e020709141403078081ce7632028060f010919d60a0183c040e63682806020714d814a90d03c040e600028ae0207121414974a03c040e60500c960f010398140f01038901260183c040e060498061a078081c246
  | 6, 0, 4 => 0x525c06020714d8060f011cc1c1260500c1e02072299e60a0183c040e6050681e0234839814030783850116051bc060f010398140f0d808d20e60500cae02071958141a2b83c040e60500c1e02140358140307bc0040e60500c1e02073bd814033c03c040e62d0280657010398140307808d8546
  | 6, 0, 5 => 0x281e02070b54000a07838224850500c1e02073d9814032c83c040e60500c1e02073a58da030d03c040e60000c1e022a0494000a3783c040e50500c1e02070b58140307818045460500c1e0207265a340a0183c040e60500c1e0e089218ea0a0183c040e6050681e02070318141a078081c546
  | 6, 0, 6 => 0x29b80f01039414030d03c04546001b4060f360394b40a0183c1c1160500cae020714d814032ba08040e60500c1e1b011518000a01838222353200c1e02070918006d0d03c040e50500cae020700581403078081cd4605154060f01151814dc0183c040e600028060f1283941403030081c0d6
  | 6, 0, 7 => 0x183c040e24049814f70195c040e600028340f01151414033503c040e60500c040e0614d8140301038a85360500c1e020702d814940183c045460500c36020703581403011a41c5360183c040e1404981403078081c5860500ce80f01039814030483c040e60500c1e02189518140f011b01c486
  | 6, 0, 8 => 0x500c1f1c010398000a0195c040e50500d040f01035814036e95c040e60500c1e02070498000a0183c0a0e50500cae61010398000f01038901250500ccc0f010398be0a0183c040e60500c1e0207035806e8078081c1260500c1f1b010398140f030081c48600028120f01039414032b83c620e6
  | 6, 0, 9 => 0x50681e02070a18140307838225360500c0e0f0103981403078081ccb60500d040f070458b403078081c12636990060f01039814030780848546051541e0207121800640183c0424500028cc0f010394140f01038905c60500c1e020747581403078081c636458280657010398000a0195c04015
  | 6, 0, 10 => 0x500c1e02072858c80a0183c040c632028060f011518140307808a8af6052501e02071218140307c24040e62a870060f0103981403078081d0860002806022a14d4000a0183c040b5052501e02070a18140f010c41c4864a0f4060f010398141a078081c4860500c1e02072ed8140f0d8081c486
  | 6, 0, 11 => 0x500c1e02071398140f011741c4860500c1e02074199160a0183c1c11600028060f0704541403078081d0560500d240f010398b40a0d03c040e60500c1e610704581403078081d0b60500c1e020708d814c1018081c53605478060f01039814030144c1c536001d4060f01039414a70183c040e6
  | 6, 0, 12 => 0x51bc1e02070498000a4a03c042850500d060f010398140301038a6486000280626010394140f01038484864a828060f011518149a078081c4860183c040e2984981403010385053601a081e0207049814940183c042860500c1e2b0103981494018ac040e60500c1f1f010398da0a0183c04546
  | 6, 0, 13 => 0x50681e020714d80003078081c12505069040f010398b40a018081c5360500d3e0f01039814550186c040e60183cc202070498140307818040e60500c1f2101039815200183c040e60525c060f011518c80a078081c4860500c1e2f010398140307948040e636828060f348398000a01038a6485
  | 6, 0, 14 => 0x28ae09010394148e0183c040e60500c1e1b010398000a0183c540e50500cae0f011518c80a0183c042860000c0e0f01039415220183c040e605154060f01039814970183cd20e60500c1e02071718da0a078081c4860500cae09010398000a2a86c040e52d00c1e060103991603078081c126
  | 6, 0, 15 => 0x500d04020714d8060f0103824e76000280602071955160a0d03c040e60525c1e0207121814032b8081c12600028340f01039414940183c040e60500c1e02061518141a07984040e62f828065701039814032b8081c0d60500c1e0234951814720183c040e6000292e0f34839414030d03c040e6
  | 6, 1, 0 => 0x500c1e020744981457078081c4860002806710103941403078081cae60500c760f0103981403078081c2460500d340f010398de03078081c1263f828060f0103981403078081cbd60500c1e02072c98140307808ba0e6050681f0c01039814032b81c040e60500cae0f07031814030783822d46
  | 6, 1, 1 => 0x5234060f010398b40a0183c0404632028060f0103981403078081caf60500c1e0e088498140307a24045460503c040e061219160a018081c5360503c040e2a1218140f011a41c4860002806020714d41403078381a1160500c1e850103981403308081c53600028760f010394006f078081c125
  | 6, 1, 2 => 0x92028060f01039916030d03c040e60500c1e022a1218141a078081ce964a828060f0103981403078085054636828060f010398060f010382212600028060f248394141a078081c2d60500c1e02073698140307984042460500c1e6118839a460a0183c040e60500c040e29b018000a0195c1c115
  | 6, 1, 3 => 0xcae07010394141a078081c116051540657010398b40a0183c045460500c1e0e08939814970183c040e60022c340f01039400032b8081c1250500c1e020733d814030783822236000281e022a121414032b818040e60500d940f0103981403078081c0460503c040e241a18060f010381a126
  | 6, 1, 4 => 0x28345701039414032b83c0401605154060f0102d8000a019e0040e50500cae0f01039814940195c040e6050681e020704981403078081d1560183c040e092858140f0103850486050681e02070358140307808a90760500c3457010399ea0a078081c4860500cae1b01039814a90183c040e6
  | 6, 1, 5 => 0x500cae02070918b40a078081c48605154060f070458140307808a85360500d040f011518140301038225360500c3a0f01039916640183c040e60500c1e020715181403078081ced60000c1e0e088495480a0183c040e60500c1e06070458143d0183c040e632028060f128398000a0183c04045
  | 6, 1, 6 => 0x183c0c02070498c80a0195c040e60500c1e02398398000a0d03c1c11505250060f07045814035983c040e60500c040e298499600a0183c040e60500c040e0694d814030d03c1c1160500d0402070358141c0183c040e60500c1e1b07045814a70d03c040e60183c046c0704981403078081cad6
  | 6, 1, 7 => 0x52081e0207121814030780a260e62a80c1e02070498000a078081c685052f0060f011518141a07808d80e60500c1e89010398140307808480d6000280657188395160a0183c045460503cee02071218000a0183c045450500c040e29b2d8140307898040e60500c1e02071a1814030798404546
  | 6, 1, 8 => 0x500c1e020735d8141a07818040e62d0280606010399ea0a0183c040e60183c04310704981403078081cbf60500c1e61070318061a078081c126000280682010354da0a3303c040e605304060f010398060f0d8081c1260500c1e0e120458da0a0195c040e60500c1ee0010398140f01038a6486
  | 6, 1, 9 => 0x281e02071214c80a01898040e60500dd00f010398140f308081c48605154340f01039814970195c040e6051541e1b010398003d0183c040e532028060f0704581403078081c4860500dd80f010398001a078081c12500028060e0894d52803078081c1260500c1e02070a18140f0103890766
  | 6, 1, 10 => 0x2d028060f01039814940786c040e60500c5e020714d8000a018081c23536828060f070458060f03008d80e60183c040e120498141a07808620e60500c1e0e08b69814570483c040e605238340f010398141a0786c040e6458281e020712181403011b01c5362d028061b01039814940183c540e6
  | 6, 1, 11 => 0x500cae02071518c803078081c12605408060f010399a20a0183c040e60000c040e29849414032c83c0454600028062b01039400b00183c040e50183d0a020704981403030081c5360500c1e61010a181403078081c5e60500c1e0207195814940d03c040e600070060f010394000a0183cc20c5
  | 6, 1, 12 => 0x3680c1e02070498140307c94040e60500c1e020700581403010c41c5360500c040e29b39814030d0081c5360500c1f040103981403079dc040e60500ce20f010398000a018bc040e50500c36020714d8141a078081c24637028060f0103981455018081c5360525c060f070458000a01a0c040e5
  | 6, 1, 13 => 0x1403078081c5360525006020714d8141a07809500e6018681e0601039814034103c040e60500c1f26010398b40a2583c040e60500c1e022a0458140307808a8586
  | 7, 0, 0 => 0x5250060f010398140307808620e60500c340f01039814030786c040e605154060f0103980003078081c1250500c1e06010398140307808d80e600028060f070454000a0195c040e50500c1e020704981403078081c0d60500c1e02070459160a0183c040e600028060f010394140307984040e6
  | 7, 0, 1 => 0x500d040f010398b40a0183c040e6000281e020712141403078081c4860500c1e02070a18000a0183c045450500c1e020703181403078081c5460500c1e0234839814032b83c040e60525c060f010398da0a0183c040e632028060f010398000a018081c5350500c1e02070918000a0d03c040e5
  | 7, 0, 2 => 0x1403078081c536
  | 8, 0, 0 => 0xa0183c040e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 58
  | 8 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3c08c3808e2704f110cfc3f0e2724e110c1c3f7
  | 0, 1 => 0xc3bcef111dc110ce0104f111cffc08e03e0f110c
  | 0, 2 => 0xf111ce03e6f2d12c03c6e0324003f71d8dbfc115
  | 0, 3 => 0xe110ce3f2cf3808ff808c03c0fc000f110c3f83e
  | 0, 4 => 0xe0115c390ce2504f1008018ca03ff8e0000fc007
  | 0, 5 => 0xfe735e3f2c03ffff12eac13cce0324e13ecf0110
  | 0, 6 => 0xf03f0e38081fc1fffc190d2ede3d0cc23041eef3
  | 0, 7 => 0xf3c08fd11dfd008c110cfc1100ed15cd52cde315
  | 0, 8 => 0xf0115e1b2be110cf3d1d32ad3c3839ec9c6003e6
  | 0, 9 => 0xfd91d1d808c07c1e24d3fc3c0e03c0e232403c0f
  | 0, 10 => 0xe3feee2735ffbfe0eee23c431c3bc8fc1153c7c6
  | 0, 11 => 0xfffee00031f3d1f0100dffc19fffcecffee02ac2
  | 0, 12 => 0xffc0cfc3201c011ffd1df1118fc3f4f373dffc0a
  | 0, 13 => 0xfc3f7ffd0cfff2ce2400e0104e27e4e032003c08
  | 0, 14 => 0xe3f2f02404ffd18f3bdef13fffd3f8e3fce03cdf
  | 0, 15 => 0xffc39c3feefc3f13c6f3cfc08c3fce0fc08e3bce
  | 1, 0 => 0xc3b0cfc030e27f703c0ee3beef3bdfe0320fc3f2
  | 1, 1 => 0xfc3f6fd11dffbf8e2304ffff800401eefe61c031
  | 1, 2 => 0xfe7f4e2fe6ffeeafd3fd02ff7f03d0fc731c33cc
  | 1, 3 => 0xf13ddfc3f1fc3f11d0d9ffc09c3fcf0380e007f7
  | 1, 4 => 0xffbcefc2e03c031fffc8f133de27e6001150eae2
  | 1, 5 => 0xec000180b3c7f7f2735fc3f51c431fe724e0000
  | 1, 6 => 0x3ec3303c0be3bce03c0ee3f2c0c42002ee2ffd0c
  | 1, 7 => 0xeff7fc3f302c02feff20c2e0f113d1d8cafc3e0
  | 1, 8 => 0xeef3fc3d0fd00800324cc3e0fc535fc7f13c030
  | 1, 9 => 0xc8c220420ff408e05243c400f3bcefc000003f5
  | 1, 10 => 0x2e2fc104f351d110190eec2c3fcefff28c3bee
  | 1, 11 => 0x2f3fc330f3ffffc3f4e2f261c0d003c0c1d8da
  | 1, 12 => 0x3c6e2725c3fceffd1cf372c000d3f03f7c23c4
  | 1, 13 => 0xf110cfe4313fc3ff391dffffc003f6f0000c3bff
  | 1, 14 => 0xffffec1008ffc0f1d819fff0cf151dffc08f3408
  | 1, 15 => 0x2e71c411ffd08fc1000eee3fc10003eefe37ec
  | 2, 0 => 0x2620f01140feefe372cc3beefd3fc03c3ff111c
  | 2, 1 => 0xc3bcc3c411ff808c00003eef3e03f7c3b0c00007
  | 2, 2 => 0xfe400c2724003f003c0dfd53d30011e3d0ffc300
  | 2, 3 => 0xf133dfe7f0c0100f2734f0330ffffefe3f4fffdf
  | 2, 4 => 0xf331dc330cfff3dffffdffbfff351dff7fd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea0dba80a66205115fffff0a66205115f0015f
  | 0, 1 => 0xdbbdf5115f5115f000005115fffea0ffff05115f
  | 0, 2 => 0x5115ffffff51150dbbdfa66200015f599dffffff
  | 0, 3 => 0x5115ffffffdba80ffea0dbbd0ffea05115f2442f
  | 0, 4 => 0x15fdbbdfa662051000599df00150ffea0ffeaf
  | 0, 5 => 0xa6620a66200015f51000dbbdfa6620fffff51150
  | 0, 6 => 0xffff0ffea00000fffea0aeeaffffff82200aeea0
  | 0, 7 => 0xffea05115fffea0dbbdfffff0aefff7557f82200
  | 0, 8 => 0x5115fa662f5115f5115f8aa80dba80088800015f
  | 0, 9 => 0x599df59880dbbd0a677fffff0ffff0a66200000f
  | 0, 10 => 0xfffffa6620fffffaeea024420dbbd0000002457f
  | 0, 11 => 0xfffff000005115f0000fffea0ffffffffff8aa80
  | 0, 12 => 0xffea0ffea000000fffff51150ffff0f777fffea0
  | 0, 13 => 0xffffffffffffea0a6620a6620ffff0a662000000
  | 0, 14 => 0xa662f00000ffff0dbbdf5115fffff0fffff0015f
  | 0, 15 => 0xffea0fffffffff024420ffea0dbbdfaeea0dbbdf
  | 1, 0 => 0xdbbdfffea0a677f0000ffffffdbbdfffea0ffff0
  | 1, 1 => 0xffffffffffffff0a6620ffff000000aeea000000
  | 1, 2 => 0xffff0aeea0ffea0fffff0015fdbbd0a6620dbbdf
  | 1, 3 => 0xdbbdfffff0ffff0599dfffea0dbbdf0000f0015f
  | 1, 4 => 0xfffffffea024420ffff05115fa66200015faeea0
  | 1, 5 => 0xaeea00000f2457fa6620fffff24420ffea0a6620
  | 1, 6 => 0x244200000ffffff0000fffea024420aeea0ffea0
  | 1, 7 => 0xaeffffffff00000ffff0aeea05115f599dfffff0
  | 1, 8 => 0xaeea0ffff0ffea000000ffff024420ffff024420
  | 1, 9 => 0x888024420ffea02442024420dbbdfffea00015f
  | 1, 10 => 0xffea05115f5115faeea0dbbdfffea0dbbdf
  | 1, 11 => 0x15fffff0fffffffff0a6620599d000000599df
  | 1, 12 => 0x15fa6620dbbdfffff0f76200015f5115fdbbd0
  | 1, 13 => 0x51000a66202442fdbbdfffff00015f51000dbbdf
  | 1, 14 => 0xfffff51000ffeaf599dfffea05115fffea0f7620
  | 1, 15 => 0xf00000ffff0ffff0aeea0ffea00000ffffff
  | 2, 0 => 0xa662051150aeeaff777fdbbdffffff0000f5115f
  | 2, 1 => 0xdbbdf24420ffea0dba80aeea00015fdba800000f
  | 2, 2 => 0xffea0a6620001500000f7557f000000000fffea0
  | 2, 3 => 0xf777fffff051150f7770f7770fffffffff0fffff
  | 2, 4 => 0xd335fd335fffffffffffffffff777ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 295 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 295 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 295 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 295 then wireAt i else 0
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
  | 5 => 90
  | 6 => 55
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb5a6d0e1b5140087b1d36d3faf2f7152a1224313a07b4c549f58283e9d149ed0943086d59350153093439eb3927b6e6090f45e2a90a62f5c8bdf46858a1d57e28623589683b4947d7f1c8f7a7e83cfa67daeae6a795292f676ae970971f6e70d714ac55f70c616296c2a8cf26a0d260b690212fa6529ab8162d23bd95ff288a35d6b64535bafac8c579a7cc15638fbf355a5bc874c7765ce4a526bcd47833b034602f55d44f886f0424fa2393db21d493cf5235b3cebe3cb3c9cdc5e39760cc438c9eb16373604d833a9b2a92e4db70a28706ad524c9dd9c1717e8fc16bcaf5d167381c415597f981496e27b133e713f0fb50d6c0f0260ba0401544502b6be69
  | 5, 1 => 0xfef76155fd09d8e4f5a25667f42ba111f2feaca4efef908cec490353ea8e91b8ea88b906ea0025f7e778ff23e1cc03b7e0ff092fd88c9257d6146af8d5957919d0fd7416cd363325c8d85f2dc62a13b6c4cd2934c2dfdb28c15d8ca3bbcb2a9cba7ad80db6097297
  | 6, 0 => 0xf4e4e716f3b4f85bf1098be0efa8af33ed05baf1e7ec2142e6d7b8d7e06867a9dceac13fd7735298cdef792ac6d05b76c03d848abc640ccdbb341e12bb2aee5ab2a3e9edb038cdb0aea3e454a62f7472a4a5e337a1d413bfa15648f79d513c9f9c0c5c27903d756d8feb424986ef544e7ebb14a77eb9f2877a230fa47990861f7738fc9675d6fcac75b96b53638b81de636b1eaa5af908cd58550ce054a8fd2544ae572541a37f503d5622633c55fb0534996d142f46b81a27a96b3422e0944b1a7060ed18dc7aaf155028801227ae880911589f07e169e40657c985
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 5, 1 => 0x0
  | 5, 2 => 0x0
  | 6, 0 => 0x0
  | 6, 1 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 87 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 80 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 87 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80)))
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 670 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 656 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 670 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split z5_288 (range_split z5_304 z5_320))))) (range_split (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 (range_split z5_384 z5_400))) (range_split (range_split z5_416 z5_432) (range_split z5_448 (range_split z5_464 z5_480)))) (range_split (range_split (range_split z5_496 z5_512) (range_split z5_528 (range_split z5_544 z5_560))) (range_split (range_split z5_576 (range_split z5_592 z5_608)) (range_split z5_624 (range_split z5_640 z5_656))))))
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
private theorem z6_464 : ∀ i, 464 ≤ i → i < 473 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 464 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 473 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 33 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 33 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 8, 9)] (by decide +kernel) (by decide +kernel) low_60

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 6), (4, 6), (4, 12), (8, 12), (10, 14), (44, 12), (46, 14), (18, 22), (18, 50), (20, 22), (20, 28), (24, 28), (24, 56), (26, 30), (26, 58), (34, 38), (34, 50), (36, 38), (46, 38), (40, 56), (42, 58), (44, 60), (46, 62), (48, 50), (48, 56), (52, 54), (52, 60)]
def r1sG : List Nat := [2, 4, 4, 8, 10, 44, 46, 18, 18, 20, 20, 24, 24, 26, 26, 34, 34, 36, 46, 40, 42, 44, 46, 48, 48, 52, 52]
def r2sG : List Nat := [6, 6, 12, 12, 14, 12, 14, 22, 50, 22, 28, 28, 56, 30, 58, 38, 50, 38, 38, 56, 58, 60, 62, 50, 56, 54, 60]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [50775875520006]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb88e7d9fa92b75241c67ee0b1a3d9d91
  | 6, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0b5511551155115512a802a802a802a805555555500000000aaaa0000aaaa000141414141414141422222222222222220055005500550055
  | 0, 1 => 0x55555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x352185435175436525432105
  | 6, 0, 0 => 0x435215
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x333f3321f7e7e43e3c3c7ff8060f00ff0199819982af0e8f838787
  | 0, 1 => 0x7f9f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x332a201ffffffebc3e3e7ffd100ff2ff0199abbfd6bf1e9a878383
  | 0, 1 => 0x2eff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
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
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x9e7b792b85d3f3cd2e36920a0c99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 7 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 7 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 9), (2, 6), (4, 6), (4, 12), (5, 13), (7, 6), (8, 9), (8, 12), (11, 9), (41, 9), (10, 14), (44, 12), (15, 13), (45, 13), (15, 14), (46, 14), (17, 25), (18, 22), (18, 50), (20, 22), (20, 28), (21, 29), (23, 22), (24, 25), (24, 28), (24, 56), (27, 25), (26, 30), (26, 58), (31, 29), (31, 30), (34, 38), (34, 50), (36, 38), (39, 38), (46, 38), (40, 56), (41, 57), (42, 58), (44, 60), (45, 61), (46, 62), (48, 50), (48, 56), (49, 57), (51, 50), (52, 54), (52, 60), (53, 61), (55, 54), (59, 57), (59, 58), (63, 61), (63, 62)]
def r1sG : List Nat := [1, 2, 4, 4, 5, 7, 8, 8, 11, 41, 10, 44, 15, 45, 15, 46, 17, 18, 18, 20, 20, 21, 23, 24, 24, 24, 27, 26, 26, 31, 31, 34, 34, 36, 39, 46, 40, 41, 42, 44, 45, 46, 48, 48, 49, 51, 52, 52, 53, 55, 59, 59, 63, 63]
def r2sG : List Nat := [9, 6, 6, 12, 13, 6, 9, 12, 9, 9, 14, 12, 13, 13, 14, 14, 25, 22, 50, 22, 28, 29, 22, 25, 28, 56, 25, 30, 58, 29, 30, 38, 50, 38, 38, 38, 56, 57, 58, 60, 61, 62, 50, 56, 57, 50, 54, 60, 61, 54, 57, 58, 61, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [69540872848902]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 57
  | 6 => 1226
  | 7 => 1865
  | 8 => 430
  | 9 => 27
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfdb779a7fadf2db3fa38cc17f4a99b9ee8b9bd8fe776916be5e1719be4bdc16bdb8e0172da9af28bd1159cbac49d8738bebbc47dbbfec185bbf1f845ba0ef089b6eed59cb074e3e3ad7e64f2a99f4654a23c66e7a1083eaf9f5a76c790fbba6e8f5951ee8ef6110289380da880ff648b7e27189778ddf59578c863737761b22d70315bce6eb32142591f0201525497855027132443f71d2a40ba5b353cfaed353c3c37cc38b6d6a1389f62c2377c4b012643064223b91a89217db4a41d3e1ee1195e22e11839e6351527b62a124f6a3611fa64ee0c3dfa730c240a5407ede7d106afb149
  | 6, 0 => 0xe6780320e53b7d80dedd4870dbeada80da39ff50da2053a0d5b5e560cf95bb80cf23afe0cae8f810c87c0740bd83bfb0bb692670b51386f0b40bf250b1f83d00aefd4120ad460e80abd53d00aab05840a5702b30a05c417098078e5097c44b109141e6f090d5afe08fdd22408e574bb08de489108bb0c7808811ef4085db15707b65170078055c0077b3a9a0753e396071c99330697059e0684269e066fa55d066c8b9506686530065f1565060d28c705a518ca053f3f98051b02f904ab5bb5045edd3c0419b5a003fe10b5033f839f02f1b20a02911c0a025d0df701e34f9601d8068801ba6a840178a8c1010382b300e101b4006ac78d0059885900591d5e
  | 6, 1 => 0x1aab0e221a9bb37f1a8610df1a5f45191a1cd763192c0bb8190d079618ee008518e4060618cb3b7418a5b517189c252818599eab184144a117f3a1f017ed7c3317d9eb0217ce027417a70846173fcca6173ef35d173b396f16f6a73a16f35f3e16a2122716a0ecb8168791e9167e4ce8165701d01615b491160cd71d158108c2157a56901557aae514ddffef148c080114100e59140a689f13c2db4113810b82136d7ac51343eedc13117ea012d7e57c12b81c6112aa215012982eeb1244d8e4123931b211d5603011c9dc97111ee2ff10ee966510a2e9fe0ffcc1170feaeb3b0fd1a7ac0fb9d6040fb28dd10fa8b30d0f67b32d0efd143c0eb087ef0e8ed81b
  | 6, 2 => 0x27a2dd8f26fd7c9726db24d926cfb50a26c2811a26871db6267c86e325fa3fed25d816d225a0c7b52582335c253e0ff1252fd65e24d47ad724c2625e24a9b4a924995050248d6b56247597512402d8e52380f9392319248122d5a26e227ea116226fa59422649c5e222c51a521e7878021b3d19d21a0ea5f2172ee6e20a20d58209fa9bc20765c63205a957020061bfa1ff2102c1fd528dc1fbb13fe1f9759a01f6915081f1991791ef9f8031e3282e01e23d7fe1e143e1f1e105bb11e0b9a8c1df6b0161def7b811d7ddb241cdbcbe31caa89cc1c7cade61c7212bd1c47bcba1c2bdca01c13341f1bac45c61b38f3c41b1503341afc200f1acf6e3b1acbede4
  | 6, 3 => 0x377c4b0136214d0035e6951d35e1f1b235baf94534cfea2f34b0c9a334702ab83459d0a234546ec6344f53a0343ae5eb341add3733ac9caf33a13f11334484113338718f33347131331c6fcc3309a5be330864a332ee731132914d6532907ee43285b57e3261c009322fe5f03218192a3209c3cc31b4214a31aadc23318ebd1831803b4a3127429830f1e9652f44bc3a2f0dcbd22edbd5562dedd70e2dd139c52cd9dce12c5b7e192be333822bc7bccc2bbc15a42b97558d2b533c942ae88feb2ac8dc0e2aae18712a9e2bc62a8dc8d12a4c7b362a46f32f299acd0e298bee03296113052923be0429050fa028f54f49285ed3c82835f1a728003a5427acc6cb
  | 6, 4 => 0x455bfdd0451959df4509ae5f44b1be2444901af24428a7a3441babea43efdcee43e4d1b54379895843708529432bb4624311746f42cb427842ad9c654283b1dc427cb5b54274edd64231626b4205e9b541db520441be26e141b39a4441861fb24134ac8041349849412982ce41204cd8410855134019f1643fe31ccd3fdd0eb23fae64fe3fa469c13f373c643f25fd303eb19df33ea6d7973e9da1c63e9ad2bd3e7976a53e5c4c553dfde0eb3dc299f73cd6190a3c99ea683c6706143c3e6a7f3c2097f63bbf824e3ba4c3a53afe58383ad43be63a893a123a393188393f19b0390b1dca38e283a638938049383ef5c93814eae737a9f1f7379a7acf37891597
  | 6, 5 => 0x51b796f6517696275146ff415142bba150f3438750bbac66504aa24b501dbf70501a5c0f4fefff494fde0d8b4fac0b864f8b47d34f6a4c5b4f2ff3c24f1143934ecf717a4ecd92f74ec31ab64e5212144e4bc0a04e2ee3624ddec60e4db04cc14d7af3f24d19a7254cba495e4cb8dc994ca0960f4c8328a74c25a70a4bbc58b94ae701da4ad104a64accd0644ab4655c4a803a494a5305234a4de9fd49b45d1b4973119349149a1f48e58c7a4881bf2a487c7d8c485483de4822d9a44818e05547f5c41a47a7ee55479893a047960ce54787814f474fc305474996734743bd7446aa5c2b46631b6e4651d54c45f3083745e9c0634585e859456b35304562eae2
  | 6, 6 => 0x5dea9a3c5dcecf725db9f00a5d92f88e5d8e50585d6f028e5d57afe15d01c5835c5aff065bfc74165bf0e2135baa3e935b5b8b7b5a97854d5a7907335a4c1c605a4222935a2ffd555a2faac75a11148a59ac652559aacf7a599be3125982b312595285b6594637ec5943fd00593895d759356f4c592bb9f058e5e1f35876da115833db9b57e1921f57c602ee5797b04b5769d69f5738c8965709a0ce56c8bc2656a49812566049e356452278563267f6561ab0e955f9cc8655f1208455cb4ade556d618f5546a710552376a754a81d6d543154da53ed5d7f532ceb0153218092531ed8ce530411af52dc833052d4893a52d3c8df52689abb521c677651ba86e4
  | 6, 7 => 0x6a8842006a42901b6a0d4c996a0181ec69dc9eb969a691256986ffe9696dd5726913680668db5e1668a849066864e56167fca0fa67d58962678eb4166747e8e8662089bb65de5ea665bc40d065ba0ce265728722652b51a76526368164f952e764d245e764b66822647a5d336471146c6453f234644ea833641ec4fb640a84c863f97e0a63ef2b8d63b14f2c6365f1496350b78e6341b5bf633a8f0363231bbe630ad4ff622fb086622a71426214991e6205b40d61df50ea61da81d361ce981d61cdb8936191cc516185a17d613c1a6b60c92d5c60c2e6305fa1b2065f3c4d2a5f3454775eddd12d5ea81ca65ea4b6a25e8da30f5e788f4a5e63ce775e3da76a
  | 6, 8 => 0x792d9dbf78fa52ae78e4d34078c1636e78679eb2785b082d7855a9b9782ed6d478291052781b7d7e7817220a7812650477c8fa8d77b7cb43779b84b777366acc76dd444576c8b34c76a4acf1760cee1f760b20f275e16e697599c6ae7576c4be74d68e9e74b702d874a2b3a27480bf347452eaad7312237a7309227572f565a2728b5a4e7288729171d6816871d4d97a716e258c7140c3fa7113bced70a94d05709b0c51706869f5703ffff06fde91e96fab97646f5a34766efe35746e69ef7c6ddce0c86db4f1466daed7776d8f35176d7987716cb445926cb37e446cabf1606c5e9d666c3eefa36c2e04506bedb4e46be933226bc520cd6b98bbf46b31f2bd
  | 6, 9 => 0x83d6233683c8657883b315a3838e1573834ed982832d68f6832bfa5182a1c3b482882d64825abf028228e4e981ddbffe81cdbcc081c118b381aaba45817f4afb817ace0a8178f5c38169c1c081513246815026b381492a8c80fdd74280e91d5d80a7c6db80854553805b5aca80090b597fd2f1d67f7e82e97f6462647f45c0637f3dbb337ee6663b7ed26e517eab6fa67e70de987e1a33e57d785ffd7d63f0eb7d4cf5937d21a6577c93be3f7c77d70c7c64ed247c33f5437c2933727c24ee137be851097bd29ea27bb73b127b45c1027b40b9687b2df5ad7b0fd2567ad9648b7aa014097a8bf7257a86c7ca7a84a8d07a27523079ea28897962f6f2794ca21f
  | 6, 10 => 0x90d0e47c90840bcd900cbbf08fe3a2af8fc335a98f65da888f4f722b8f3fca548f35e3838f346e288e953daa8e8f081c8dfc68998d9be6518d8bf1178d7a67c78d622b388cc2bcc98c78e2518c6551948c0610d58bf0b0bd8b8551708aff76cc8afe01718af21be18aa864508a82c8e58a777ed18a16b9ce89ea70d589d30f758989ed488965372888eca1f188db829f88ad5a9d8888c9e788808739885edf5e8839c24a88272ad888263da48825b57d880c8fed879e68a487846d87871fa1c986e6ffce86e5552c869e1930864bcaa6861db879861c37dc8615dc8385fe4e51857f974384d1c35d84bd6a16847b5ba084405035843895f4843779d7842872a7
  | 6, 11 => 0x9daa3b589da9db219da915e99d6591c79d4504219d13f6189c3b77659be869a39bbdaff39b98b1a59b4865e59b2fe0009b256ec29b18378a9b00c36c9af67b609acdcadf9a855bec9a28005299ef1dd799bd0b2a99b9d90a9993b2b198f341d498dd89619882dad4987892859858aab39820c7a8980c8b649807703e97ce783797add7f2975a5c00963c555296053d6d957dec5b95710ce99511974f94fed03c94f5fdb8944c6e1d9419aea493d61ead93d10387936a0d2692bbeea392247bbe9217b27e9208fdc89204de6591ac87c89175c17f917422299131e66d9131060591201c5790fdd2b990fbd24a90f9298090f8b79390e8dc4d90e5530290e36d76
  | 6, 12 => 0xace90ad3acaa5eacac9cff8dac2f58f6abf2ec2cab3bb61eab0b647aaa9195a4aa10bedfa9d8fc9da9d212b8a9c359c0a9b7b335a934e2d3a93194d0a8cdf6c3a8be965ea8436620a83b521da83445c6a805a2a1a7e045c2a751e8fca6e3d100a65948dca52c1265a5222040a4b6e125a4a14780a4799d08a3ebee37a3cf35eaa3c5c7bea3c13487a35d4775a346d20aa346921ca3445205a320670ba2b342f0a28e1110a24d3e86a22facb0a22ea5b0a20703daa17986b6a1676e4aa10e7a12a0f6e9f6a01736ab9fc9e9f49fa110549f5760bc9f49a2499f36a4059f361a8c9ed2a53b9ecad3fc9ebc5f909e9cca889e4017369e20b1d99dfc2a929db8a137
  | 6, 13 => 0xbb8b9a0ebb680164bb5a982ebb05d432badcfc4ebacc42f9babe0f53bab4c5e0ba880c0bba6dcbd3ba5e0d5eba3a6d03ba346190ba3142cdba204ac1b97b5b93b951e405b8e44ff7b8a03c6cb877bcf7b82f1333b79dd3cab6c38d61b6948d3fb6799811b62d52a7b600ee57b5e1b6f0b5c99767b5619911b55d00aab55a25c5b55657ffb51702fdb4d962f6b4ade340b45d4b20b434601db41e8047b40e9a47b3f62f07b3add681b331a1e3b3096afcb2d977bab2c43ed5b219bac1b1d5974cb1d1053fb127de50b0e0cb63b0e03a97b092519eb0744b39b0385554aefbe5afaeef14f9aea6682eae99f948ae77528fae2fdfe2ade0f235ad4329d5ad40f3b4
  | 6, 14 => 0xc8a63841c88ad363c8457d66c8416a76c7f6f96fc75974f2c6e72400c6ac92f2c672cac1c650e25ec63a690dc618626ec60425b9c5fed3c6c5fd5e6bc4eff10dc4ad9bd3c45ceee0c4175bbdc3c4a733c32bd9c5c3050acbc2edf5adc2c7ab7fc2ac33eac23d8ce6c218216bc20c70eec19031d2c1397415c12b6152c10ee1edc0aeebe3c0920075c0456a9ac0182f3bbfdde333bfab032ebf8e3a7cbf80a1adbf3fd577bf27cfa1bf124768bed58030beb788f6bea3be1ebe5f9947be30d73bbe15a683bdde2026bdbe4901bd2750a1bcfc6962bce7b3bdbcb5ee88bcaa173fbc48b084bc2ca6f5bc2468d7bc238b31bc0ac838bbeebb1cbbe99ff6bbdf3d02
  | 6, 15 => 0xd5d00d53d5bed031d59e56b2d581c069d52858f6d513cb52d4e6517ed4bc6a48d46d1d43d3e0ffd2d3db6814d3c105cad379a2abd33935d3d2ae595fd2526e28d24a5c85d234e1e1d222218ed1e96dc4d1c5a1a2d1a22e2ad188637ad133f4f2d0423656cfc21505cfb1c7d9cf4bcb17cf117426ced57ba7ced06081cec39741ceb01786ce819b2bce57ec36ce1be702cde62272cde3d880cdbb4b9dcd278398cd0a2ee1cce2cceacc899fcdcc75070bcc607374cbcd5e41cba49ca0cb8a8ddccb60718acb3e53c3cb31c66bcb149273cb08d14fcacf55d7cac600b8cab245f2cab20f29ca58c845ca3a9270ca1e08bcc984dee6c8f7aa89c8e76677c8cb476c
  | 6, 16 => 0xe37a4f15e35e32b5e33325e6e31a21c7e2db15eee2d47588e2ccff77e263b4ace25f1884e25145f6e22d262ae229e74ce210c6dce1fd7feee1dc6ee9e1d334e5e1addaffe172b5c3e15b8b8ee1239367e0c9e375e07c7bbde05ad9f2e047a092e005bae9dfa49964df43e6dadf3a5559df0422f5dece92e4de9a69cfde29ad41ddf798f2ddd391e7ddacc143dd580b4fdd467f02dd2f09aadcf336c2dced26b0dcd2474edc488e5ddb76a5e2db15f918dab4de7adaa91dd6da4092bfda14dabcd9f9fb5ad9e0a6c1d9754c48d968140cd9477d61d92490a7d8f4141dd8bfc027d8aba81cd85e159ed80765b0d79ebb6bd74f4fabd6d9003bd6d3e515d6381cf3
  | 6, 17 => 0xf2d57ebff2cd49fef2c2a3def2beae2ff25acdc1f1cec475f1750596f109ab1df0ecc01ff0e113eaf0c85fd2f0be3746f01b3278f006c4c7efebec61efe932f1efc08a1befad403aeeff74a1eec80053ee5fa06eee46e2d8ee05fc0dedff7a58edf013deed9e6765ed4c17f4ed10e6fdec017c18ebd05810eb828664eb5c1b65eace5837eaccb049ea8b42e6ea42b834ea408428ea389ac9ea28da72e9ed97c2e9d2dd78e8fabb2ee8f80c1ce8d668b8e8957ea7e8800051e7f60c43e7e867cde7e18693e7d32e12e7d0a073e7b1365be7a6d6ebe769929de7237c6ce6d02565e668107ce6081801e5f26dbbe5b045d7e580b87be4d5cbe2e3992704e37ccf60
  | 6, 18 => 0xfe4d1684fe3c361bfd382704fd177e65fcaa94fdfc75e371fc54c593fc546c48fc021cd7fbecacadfbe02f8efbd91bf0fbbcc53bfbb8e150fbb42894fb3a027efafc0c65faf00008fa80ce36fa72a4d9f9e50512f9d24909f99f9daaf98a842af970cdbef90141f2f8dd7d20f8ce20e3f8a1e217f884ca72f8351437f83057d3f7a36eddf787f0e7f7865884f730891af6f837e3f6c0de9bf6a76ddef69881caf686f241f63a61f7f62b4b74f60d2cdff60811b9f5e29066f5cc620df5c99623f55cc843f53e9f67f4fecc89f4c774d3f4ae0c90f4a71069f49b64e9f484c98af46647b1f45140fff42e0de8f421fe3af3e96d40f3c4d88ef3ac6050f36e742e
  | 6, 19 => 0xfff6c680ff9248daff6020e4ff2a2000fefac24ffef62520fea983cdfe92ad66fe6d518cfe6d0b4d
  | 7, 0 => 0x7cb813407b893450705884b06f02b1e06d1977a06a471e5068efc24068d4b1306858b01068363c80675b1230672c3e8063c79fb0620bd3c06094b0a05ee8e6e05eae67805d05fe505c6c8a205b329cf05aa94bf057ee34d056af0ba0567fa51053850ae0512b2b4050cdc2204e90f2c04e2808904e13ce0046f34830462e1350451e863043f64450417672403fe10b503faeced03ea890303b1e82a03ae9bb7037b834d037430a9036a9062034f28040335143e0331cac602db817802d3625402a36d9d02590893023de7c80229321f020a349501dd076b01c4f96a01c0e8600188bf7200fd20bf00d64fc300ac236c008e8ae40059d3fb00284ad200230765
  | 7, 1 => 0x10bf090910bc215b108dfb00108893bb1082e40b0fdf85b10fcf05c80fcc143d0fb89c5c0fb57c4d0f9c95f80f7d0cdf0f5e8c8c0f39a9d20f03289a0ede4fb50ed51c0e0ec4bc360eb3ce750e82fdc10e6d989a0e22363c0ded9b600de050250dccdd400db9ad4e0da2053a0d8687440d7874cc0d4b6ee40d2f75e70d152e4a0cfdf2310cb0c6de0c9328990c76b2fc0c578e490c1b94cd0c0600430b9db11b0b9899110b97e4e20b4595710b388be20b1c948a0b0d46330ae4e73e0a9cd3050a5c8d270a4b0a760a01adfb09f7460b09a9e36e09a5801e097f42550945f34c093426e0092d9a5f0918ed4008f9093008c04d1d087caf7b0840464507e52816
  | 7, 2 => 0x1937c60519324a89191132a0190eaf2f1893c35118917f9418786d7f1850d398182891b217f7ae1017e17fa417cbc60d17bd685317bc20f017b900e117970b6317919cb6176707ad1765f31f173fcca61711194c16e93f8616e4f06916c7550716b5a5a3169a6bf31674e95d165a2db31619d68b15e3d4b915befc29158e7f8e158108c2154ef378153fd1581530eee7146f7d5b145b12dd1425a52614236703140984d7140640e713eef65413e81e5613b639f4138eec7e138bc72e135b2fff1359630512d7e57c1290e850125ba4821205328f11ad68021182c6e91174cb241157f08911514c771149f222112ec5f5111b7f221100bba210fa823010ee9665
  | 7, 3 => 0x2304dae022f4630822b12ef022b0f35f226f301822272e9b21f0ebfc21d6d25821d3fb2b213b82992118d8ca20a99be120814bc4202d9691202b40b21fe54a321fcf4aa11fa9b9161f90ec081f6c82d51f0666bb1ecad99b1e99e7201e38c3611e1b2e8b1e0b9a8c1df400891df3a9141de93ccb1dd645d51db7b0c81daa88951d9ebe2f1d9d8e741d64beba1d1a31a91ce99b8f1cbc6c011cb356241ca711891c9436e11c7c854d1c7962b61c5e2e211c4adf0d1c47fbab1c3932451c35b3981b8f4bc21b60776d1b01564c1af0de741ade04d71acffa041ac542801a946ce41a3f53a11a12b0e319ed676819bfab7f19bd3c5d19729319196939d21954cdfe
  | 7, 4 => 0x2ba9181b2b811fed2b77caf02b67fde22afc2a3f2ae3339f2aca669f2aa8dd792a9e670e2a71ab6e2a71985b2a33499429ff93fd29c42b6f29bfe79b2959a0af292d555f292cb8d4291bc8c328c54331287632fc28708577286f8452285367de28508030283bdc1f28288f9f2827e82827f3380327d6774d27a10094279971a12794709c2773e486273c4f3c2732250a2730f4cd272f43b82724f3bb26dbc0be26b6092926b01136267759e5266d2ce425c5372925b7f02025a5bd0325a2fee725897ae4256a2da72565128125613c15254f9c3424ff7a8f24c4815c24bff09524af1e4c24a4de9024831ff6242edaa323b0b507233614b02328989d2305e285
  | 7, 5 => 0x3528cb4435088483346824cf34678be934676613340c055d3403b3df33f5467333e9102333e01fa233dcc8ea33d8322e33bf6f8233b3dc6c338b1457334ba8e4330a93f332e3387432ac8e8132a1d489328aacd0327f1b883276ea7c324f85183219032831aadc2331319405312262403107d3ae30fb29e030e462f930dc60d230ae3005306461c7303247ff2ff39f242fdad49c2fcef3112f56ff032f434f702f3d7c162f3998a72f114bbe2ef501342ef0ffff2ea6e4492e8cc1e52e7ade792e5969022e2ecac82e20d3d72e1add622e19d2062dd5e4112dca65fb2dbb7f932db8ca292cd99b922ca863242c6407552c5e54df2c12ac102c002f4b2bc02680
  | 7, 6 => 0x3eabcb533e209aba3dec83643da547b63d52ecef3d43831d3d10b9f73c9f81c53c86dd7e3c5d338d3c3fee963c1d557b3b1437703aca73853aaffb383aa5591d3aa0f6463a9e17353a9deb413a99cd023a8e31643a7a6f103a5309ac3a5021ae3a255a1d3a046aa139f21f0339bb472c39ae918a397a7fd13967a2a2393591f53918d83838e94e7738de45a838b1b49938a48b9f3887ec9c386dc6753827a0bb37fd769b37f723b837c6110237c36f5d37b130ac374100aa3722316636f8386a36f03f65367f0fb33663604b364f25383612463f35d968a535ccf2f835bfff7d359553413584da75356d3bf93564cd083554693e354c0f9d353ffe893532e67c
  | 7, 7 => 0x4830af334819470e4807b8db47e5621747960fd4478a6e5d470b4f5746da15bd46b17d4546a5aa934697f60b46961e3b468b2a3e465ee98845f648fd45c4616d45bd00e6453f38bf45256a4c4502686244b0da5c4473f26844637b7c444b582443f8662a43f299ad43db200343bdd24743bc3b3e43a70ae5436627984347ad1e433fa33f42e4851042d4ec9142cb68744254bd87423d3c4e4234b332422a1c6e4222f01b41eec1fc4195ebea417c5d42417ae7e74177097541588a44413b4e8c40f9245d40e6327b408d440640765b4d3fe1dd833fe11e263fd339723fbdbece3fbcee743f9fabee3f7c71933f25e83c3efbbcfe3ec683df3ebf5c103eadf8b1
  | 7, 8 => 0x5076a026506f731950672b98504b97f04ffb3acc4f968dac4f5a6fd74f3f67de4f3f04dc4f23cdd54f09552f4ef1dd984ed927454eac70544eabf50f4e5a8cf94e2ff7f04e2ee3624e2e2ce84e162c9e4e0c143f4d8edfa44d6517fc4d5aaba94d2f3c8a4d19e5974cc3be474cacc4fc4caa099a4ca0b7c64c7f88724c3bfec74bfbeabe4bf9df2a4b9c124d4b60c5b44b6020f54b59e9114b43e8b94b3060ba4b08fb274aee95694ae809a44ad05e494acf5bef4acd49174ac954934a6b23fb4a5305234a4de9fd4a4d8f334a17b48049d9a00e49c16cfa49b261b1495faea74938d5194906e25f48c22d9b48ae4b264897f05848954cda4887d501486b9cc5
  | 7, 9 => 0x58e8301f58c7185158bd7e3858ae9f1958ac9326589ceb6e58558d365852a2d8584fd0ca580aba2257e5e13d57b0cc4c57a5f308574a3c075739c7ed5735f67a5710d06856ae68fc56951586567c9fe4565e118d56337c84563267f655dcb79c55da10be55cf56fe5593c9de558acbc4557784d6553eb09b5539a68b5522f610550d954954f8641d54f26f8a54c16f6c54a144df549d984f548fcd2254617bf9545cd27954063e1053fd63be53f6003c53d44d6b53be5018539bb88d534612f9533d603a5301c4ca52f219fd52856c845270ec6c51cea8ce51ccfdab51c02e4f5185f6b551844103515b0c33510843e450fc017750c083ea50a81ba6509f8ca3
  | 7, 10 => 0x60fdff7e60fb4c5660d99d8460b7ee8160a9d91760a0700260958030608a602b6088d7de606e4120603530f4601d50b9601407685ffed7895fc8c0095fb0237e5fae7b465f4dc09b5f1e70305f1383455ef7b5895ef22cfa5eef7e535ebc28465eb4af365e86d97f5e7bfcba5e46b5315e1f89135e053f7f5de69a595dd2db925dcecf725d958aae5d8fa1b45d75ad0c5d4fb8a95d4b27ea5d4967085d42352f5d05a0265cc01deb5c90af7e5c634e8c5c46243c5c4539315bfa05395b7034a45b3c93485b212d615ad7cc6a5a8e3dc25a79a54a5a6bdfcf5a4c1c605a1ff0525a107d7559e91c5c59d2e0925970d7755943b165592a4abf590bc87858f7d5b5
  | 7, 11 => 0x69590a1e69548d2468e6746468c3f13e68badc8d68b9841c688c5c7268832f49687c0e71680afefb68025c1d67e8562f67d6a2c867a812d067a62199679e3502679a9a75677670876772202d6742a7d367287a976722c01366bfacda66ae51336680be2a663ca8c66608c4136603f64965fe36fe65eca50865dc67c365da3c01651a05786506604864ef0a7e649434126493563e645c98eb63d803d463d3984a63b1e9786365f1496327452262f59cad62ec535c62d8cb5d62b0a607629b960b6287a976626f64636262777d6242053b62415fa361db2acb61c7ca4761ac135561a87c95619b7061616dfee361597ca76144815f614251e6613ba4ef613477c2
  | 7, 12 => 0x727e079d724243a371faf0d171d3a02871c312f17162bd457155f40571187a807101265370cd5ae470be6121708c39527084376f703922b3702499e570176ec0700f7e0370065eca6fceca7b6fa224ac6f987e2f6f6ddda66f29ed786edf7c9c6e9f0d0f6e77cd116e69dea16e479ae66e2912af6e09f0ed6dff1bfb6df1abd96dddc0956d60d6bf6d4c4df16d19a2926d0d50876d0489126d041d796ce2ddcd6cca26066c745d036c5e9d666c55ce416c453e1d6c30dafa6c1b55e06ba8875c6b77d9276b6f4ef26b5844706b3af8516b3586e96b3017626b2ac9b66ac996826ac103f16aaeeebc6aa02f9d6a80edbd6a758cf269f45ddb69dafde769859b2d
  | 7, 13 => 0x7b8f5f297b5ee8917b46484d7b3657e27b2c7ce27b235cc07b2108ee7abbaecc7aba2e2f7aa4be5f7a8096417a1e93ab796641d9792ecc97792e45c27920175378ebe05e78e9f11878d0df7878cdfb5b78ae1181789507e1788cb79c7887c6357887bc03786dfc597862d689780206cc77e54d0f77d2564377863a78773f4b90773a3b4c76f54e9076e30130769f1642769d94c27680badb76790efa766e51a8765f42f5760b20f275e68e44757b653c7537454075346f6c74f2ada974e4177e74793236746f8f6a745b069c7452eaad7440dbf1740d7d1d73e5a4f873e4978d73b1119373a86ee7739605b47370e28372df806372d87a3472c7a5f272ba3b11
  | 7, 14 => 0x841a0738840a61a28406f47e83996f828394a9d4838cae8a8381d86c8374dae98369a809834619258342e145832f88fb832ceba58309165482f711c782c9e5be829a5eec82771924821eccbf81f0dfff81eb3d0c81b1675e81a2966481957b35816d22cc8167be34811da4dd8119fa0280fcaa6180ed68f380a29051806fd19380576af38033629c803070bd80245b57802347c38001c55c7f89bf0c7f7cb5047f5e3d1d7f54d9f77f42d0247f18940b7ef67eee7ea436517e9f37be7e9acbe47e62c7897e151cff7dd1079b7da992dd7da6eb497d80ec7b7d6f894a7d6e9ad67d541a817d0f3df37ca340437c9266867c85f1297c810c2f7c1e32fa7bd6da41
  | 7, 15 => 0x8ba78b6d8ba1dbf28b90331e8b6d2c9d8b6866ad8b537b518b226ac38b16173c8adbd77e8ad5ef488aa94f158a7a9db88a3ba25a8a105d908a0f033c89fb74e689d961a389af8da28998ffc98944bb8888e7509e88b6d63c88a614e58856635b884d31468833f55188080379880549f087faff6987f2956287a6116287846d878778745f8766ecea8738119c87276c6e8705671286d42db28687ba56865f7def864345b386355d73860c2be68609f05b860858218602dca985e8258b85c1934085b6fcdc8574e55285721f6a85579f15854f65188522022084cdc56e84b1beab84aaecad8498e7e78490d644847b5ba08469e18484439cc984310318842aef14
  | 7, 16 => 0x9493f2d8948722919486a72a941fa7229419aea4940b25729400e2b093da0a20936a0d269350940a934f2dc493247f639323bdfe9303631892e53e3792c0668592acd3a99289a99a9270e190923924e7921287d091e2fa7491b1205b918a609991687ba191248d7d911fadd990f7e00c90f1fd3290d96db8908ca326908b68299050b5da9026892b902116718ff516208ff0a8ab8fd5231c8fccc2048f9f0b0e8f8cf8c18f86db7a8f7bf8f38f166a708ef1cae28ed3aa658ec5f6a58eaed1808ead3fb68e902fad8e8f081c8e6302838e46ca478e29d7d78dc869d08d7aed198d7869e68d6773708d52e9ac8cb5433f8c870c7e8c839dfd8c120b358bd6858c
  | 7, 17 => 0x9df4f9a79debb0569d843f7b9d3e30579d132a089cebfdea9cc727419ca75a479c87a5cf9c82cd629c7f14889c6f54319c6cacbb9c3918189c2888319c14133a9c0635639bd8bd039bbb16a49ba8ca2e9b5a16b29b52b2589b3429579b2dce579b1ce2779b1923549ae8c2cb9ab180269a22a62d9a1dcd2a99eeacab99baf76b99b00c5c99a112f9996c106f9944f2919936c1f69933b1f798dcf24c989a6e7d9897bb25986e80b79863be119859555f9851bf229851b8fb9836ef269812780897fd24de97ef9c3997e9fd589791bdef974a5a3996d72ef996b2561496b019989663bef3965c95899651769995c62ad9959ee858951aef4794e8795694e072b2
  | 7, 18 => 0xa69d391fa6661967a65571c8a60e8feca60b524da5f87e3ba5f26df7a5ef34eaa5cc6a95a5b52466a5ae4bb6a4fbd245a4caabd5a4a14780a4759156a4626ff5a4586718a4490adba44248d6a4011212a3de66afa3a12717a39e769ca3971464a33be304a2fae475a2bb9b44a29fd1a3a27c2314a24d3e86a227a957a22151bea20703daa1e7ef97a1dbe650a1d18e73a1908e8da1631c33a14b3eada14856ffa13e3f1ca135799ca10922f3a0be116ea0840dbca07d0caea07c696ba072054ba06bbb55a03a73baa028cb9c9fffb3829ff9507e9fa66f5c9f9d87719f7eb5b99f6457389f607b5b9f0ee7459f03282d9ed2f5449eb146729e99c5e79e5912e4
  | 7, 19 => 0xaee5e214aeb1faadae8d1ae3ae8c1e47ae44786dae43e66cae08364cae033efaadcd7a96adb1d04aad74bff1ad642a73ad4fc582ad4fb26fad400959ad1760b6acb91e98acb391a9acac968aac5bebacac3bcc57abe61769abbb8f22abae8fc9ab8e4396ab387fadab23f6dfab1d5ce9aabb0592aab8de38aaaaab15aa932a85aa246dc5aa0d975eaa0d79b5a97834fda9775949a946f7e0a92f1188a92dbdbca8ef89a3a8a95c51a88ca294a862bd1da82101fba7df1306a7c571c6a7ba6418a79c234da78974f5a7683111a7454648a73abbe9a73ab329a737af33a7352dc1a73369e3a72b3a68a726a197a721042fa6f57586a6d679d8a6b4cb06a6a6d81a
  | 7, 20 => 0xb7df6721b7d88107b7be5aaeb7acd4f3b77b8337b72f4b60b727b69fb645a547b63f02efb5e1844eb5df9bc7b5ba8e75b5902909b5784485b556e661b5382bc9b530cb42b52fe6ddb52bb7ccb4d28f2cb4a387b6b4881007b4728320b4603763b426fbacb4074905b3c24a54b33c0441b3277b73b2e2d239b2e24281b2dfd59fb2cecd8eb2ba2b05b2b1414cb2a00218b29fed24b292ea5eb28cc84eb22e5d43b1e34f28b1e33b80b18017d5b16daea2b14a7c74b146b474b13c9edfb0ddae3ab0c810ccb0a5c68ab09a7092b08e7f29b0860dffb0039671afedb434afacb969af8bdd9daf84e27eaf7ea0c3af7e5c2daf1ec88daf0aef8caf0a1d0eaefb6134
  | 7, 21 => 0xc03dbb26c0344e46c02ee938c0210169bfebd318bfea19b4bf8928b0bf625b31bf0a5808beee1fccbee9f73abeb3323abeb104f9be620e8cbe4929dbbe36b069be1fbf6bbdfa3f31bde508e2bdc6d253bdc6c992bd569d44bd1d9d66bcf03cf9bccbccecbcc92f26bc86a26fbc7607b4bc3f83edbc1fcf15bbedd746bbecc5edbbdbb2cabb5f66ffbb2bee7abb21f33dbb047345bb018637bade97aebac6d6c8bab7b315baa42b16ba9c640eba910802ba506113b9f6f76eb9f5dbe8b9f0fb2cb9a8cac8b9839c69b9713336b970d61fb94d0b18b93a9098b8ea9b53b8b9d042b8b4c543b8750d6ab86874fdb85f3f6eb85e0dceb853a286b8111ef0b8091736
  | 7, 22 => 0xca1ff028ca1edfc3ca08f644c9f3d846c9d81675c98447d1c900de10c8e88be6c8e76677c8c8ea72c85246a6c82a4e78c8122111c7db80e1c7b9162ac75b499bc759ab99c722d832c71fc81ac703eb0ec6e14c64c6c77440c69e7be3c6845cb4c6568818c64e8e22c5c5fd30c553eeacc52d6e65c52a3a92c50fba8ac4f3c18dc4f09b0fc4cf5180c4815fa5c47ed87dc46e2e25c4359a57c41bd9efc3f04a81c3ebcccbc382a973c361f8e1c2b9dd55c2a56e5cc281bd36c23b429cc232b877c20f561cc1f9607cc1d21335c1c7035ec1a1f633c14db770c1438dfbc13d9be9c127e76fc10c93d2c0f80b5fc0ed612bc0c3705dc0bd54d6c0aa5d7fc06606e6
  | 7, 23 => 0xd338bdb8d2fb640fd2e0f32bd2d82b2fd2c7c583d2b65212d24c11ead23889ebd2310868d222218ed215ff26d2098388d1efac84d1ddd35fd1b1b30ed148d45ad137c219d130c16fd1085540d0e1c93fd07fa50ed01e03c8d01d5aded00de939d008a737cf9d760bcf8adf10cf73c5f6cf6ae6fbcf215bcdcf0fe20ccf025101ced1b316ce9d354ace7e9b12ce317d5ace1a48aacdfb0190cdc18071cdc149a4cd9de1f5cd65b544cd43454dcd3ae17acd359d45cd197cd1cccc8a9ecccc243accc52a17cca5bed8cc67d89bcc30f993cc2a050dcc295d5fcc06253ecbc8b130cbaa415bcb76f68ecb71db68cb5012d4cb11b533cae3ff00cab3ccd5caa8f2f0
  | 7, 24 => 0xdd4c907edd29ad5edd2587bbdd193586dd0f55cddcae849bdc8d6ceedc56894adc468c75dc15be7adc06615adc03037edbebff0fdbda1018dbc7f80ddba90328db818df6daa3ea24da910cc1da753f05da4e3c2ada1d92b7d99c40dfd982c8fbd966a9f0d95b6233d8efac19d8ec8c0ad8df48fdd8c85780d8b7b395d8b20ce6d88c6a34d88137bcd871e3f2d7f5b952d7c8ad1bd7539f65d734ab98d71e836ad7120befd707e308d6e1b064d69eb6ddd6968a6fd6827ea1d65e32c6d64c4e03d647910fd5b41e40d5a9ffeed58e9e06d53d1000d5220327d520732bd51fedbcd51b0240d519df72d4b61f53d466f399d3fe55dfd3eac63ed3d3e2c2d384b116
  | 7, 25 => 0xe9840b59e97362d4e9191212e8d4db89e8b2556ce8ab8ca6e89fb0f7e87d8fa3e86005fbe83107c0e7e58adae76eb6cde6eba6c8e6eae76be6e4ee01e673c6dde63e8d6de6343ff9e6341ff9e5f3166ee5d30d51e57096d1e54ede62e54da510e5419b8be50cd6afe4966ad9e42f31a7e42d1ab6e3e359c6e3866ba8e31c2994e2c0314fe2a13387e27b5cc0e2785dd5e26d9beee23a18e3e1f1d1f9e1d29937e16bb0c1e1476a84e102d5cae0b9caaae0a57a9ee02e78d6e017b384e001f952dff1817adf38302cdef54073deee0a6ede9849e3de90a8c9de5a6baade5925cfde4dbcd2de2e2f83de29ad41de028f63de020722ddbfcb30dd82a33bdd580b4f
  | 7, 26 => 0xf17420e8f165d328f164aa5bf1260796f1249f18f1232c5af1195156f100d251f100029ef0faafcef0d7b66ff0b9eb6ff08f38a7f07522b8f0521ee7efae69a2ef95be8def956c91ef8df65bef723b61ef37a9a1ef04ec8eeef07f60eee27d5cee8c5e67ee874af1ee35efacee2ae944ee28865dee05fc0deddbee4dedd691e5eda01207ed3de999ed105b43ed06602fece2987aece046c1ec99ef6dec83084fec65e546ec5ed828ec519efdec309f4aec28e3f4ec15bfe8ec01c0ebebe5a1e0ebb44423eba52384eb883869eb874b40eb77fcebeb4332eceb1d37caeacca4d1eabefb5eea94d34aea8b3a97ea843f78ea3d9d77ea159cccea0ad032e9f4609d
  | 7, 27 => 0xf7d411bdf7d3daa6f7ca2db7f7b17ebff7a2778ff79f96bbf78b4fd6f7813a1af76ec9c5f768559bf761f6e7f750281ef72f125df6f0fbb0f6da13f8f6c8de6af68f2ba7f66671a5f65860d7f62f3c0af62b4b74f61f6178f6045146f5ed84a4f5e7bc4bf5dbf51af5b7100ff59b1712f5956cdaf56827ebf535e655f517e2e5f4f4422af4e61d0ef4d2a7daf4ca2b9bf4c32f74f4b303e2f488d54ef478ee65f477dc2af46a7c83f44f1ff8f43e1f1cf437c485f42bd9dcf421cbc3f3f65f4df3d61ba2f3b09a9bf3a8a818f399338af367d1f7f3087430f2d02965f2ccc65bf2bdc7aff2b6aba1f287c40cf225748ef21bf636f217ee22f1fe0360f1eae380
  | 7, 28 => 0xfe69f639fe559d87fdba94a3fdb34b4efd90beb6fd676c26fd03f230fcd7b509fccebbc2fcc6b408fcbec070fcbd4b15fc66a6d9fc59b45ffc1f4ed7fc03fac2fc02cecffbfba3a5fbf8db70fbf76859fbd8e446fbc1bc8dfbbcb1d0fbb39904fba57992fba33aaefba0428cfb98a968fb8694d5fb77b89bfb6b568bfb6ae941fb5bab6cfb50f6a5fb2e4632fb208967fb05e5a0facd95fefac745adfa8c2d8bfa5f5a14fa5d4e62fa554296fa40a18ffa2bdd19fa11d0d1fa01bf3efa0187f4f9ee6814f9c6aa98f98630cef964d1c6f95b18eaf9502422f9208f7cf91f3fb8f9008fb6f8ffd0fff8f99c2bf8dbc959f8bd7003f896582af84408b9f7f54a0a
  | 7, 29 => 0xffbea528ff8dbb52ff4da10aff0402b5fed6b074feb76febfe82066dfe770e46fe6c20c9
  | 8, 0 => 0x214b2741212bd5321fd5f0941e21c84f1d42c60e1d3ebfa81b9b06e31a507ec01a4426601a2ecfee19edd2a919728323196939d218ed5c081844b0bd17c02815179ba56817237154159b56a614c25be713b478a2133606d91106cdc7108d2ef0108a262d106602d20f88aeee0ed133ec0eccb7400e62c7b30db6ae630d4c5b2b0cda57470cd4669f0c56f7340b203b970af1fed60a5133e10a2c5afc09d69a7108719fb80801277907a3890607852a5a075d3abb07540f0806e4120e0626d891058c8cb804be9b5d0499b2c10426a5410406a80e03e5727603cabac20327c5450306fda9020fff7e01dd076b01c0cf2f0185e19d00f26ece00ccee94002f4827
  | 8, 1 => 0x42de074341cd32dd40b9cff8408d44063ff1a89f3f99636b3eca17bc3e22f7d83d99f5103d88f5423d41059b3cc117773bcc4b8e3b8c25f93b6b92a33a9cdd1a3a4179283889bf72386dc67538495668380b1a5e37fc88ca3795ded7376a4f6936fa74a835db239335895b0435736564352b3a5934bd92e334bca48e343759be33641e9c327c9e7a3263f9b831c32ec3315f0dca30a941482ff00c9c2f55b7b22f1583e82ea7d59d2d7c3bfb2d6782ad2cfda1512ceb381e2cc710002c8995d12aa950482900b4f728a5bcb427d93e0026dddbc726b6092926a1805b259565192547379b24c639ab24c4815c248349f2241a19e722b3913a2205790021d460ea
  | 8, 2 => 0x7584e273752fd48174e1c74f747725a773e927a172f58c2c71e3fb2171cfa26f71a8d4f07134998b7040b8f070227bd66f36b6b86ee55b736ea16f056e85fdac6e04382c6d7b8cdc6d6ed5cb6d686cfc6c96dad26c8cdfa26c3774eb6bf5ec266bf2d3266afb3f026a04d46d686021f66722ad006608c4136601c8f463e033f763e020e462ec4049615096cd61318505608a602b604bbc7e6013f4555faaa4325e0ed8325db7a25f596d1b5658652e3d563a36375619d07f55da718053fc1e2653fb90b353ebb6ee5391b86c538ed0be52b23514509f8ca34f2308104def43ed4d2f3c8a49d837ae48a30f48482cc71147e5621746cd9c50452bb7f643cfd022
  | 8, 3 => 0x92bd46099244de8390dec3a29094369190761323902d5b0c8faa1b9f8f0950aa8f0252678ea1b5b78e3118c78e0e71cc8d452c7b8cea63e38cac4f718ca877188c5ba5cf8c53b6888c0b847c8b3625d88b3305c98969c355895dd9a188c8f8608899f1fd87d517c5878389bf86bb2776868acfaf8646d6de861b4d85861a5c81857f377785276cea8513d73f84fccbd184362643836cb1a683490ab0824f20f68130b34b810644fc8077f719801c3ae380067e947f1e4fa97f129df97dd6920f7dcefbd27d57e2b57c3a52057b4367897a98c0657a076bf279ff8fe9794a64cd78e4f5a27774f1d5773a3b4c76e1ad9c76abcfae7673e45e76374ac775a33707
  | 8, 4 => 0xba2b822dba11faf3b8b93da7b800f691b7c55d0cb6b375dab535655eb41a71fab3439a7eb275c1e6b14a7c74b141b29ab0bd8805b0b06ff8aff87daeafabcd08ae1f5e05ae08364cadf473f8adcd0e94adb8d1c0ad70b361ad1f9a1cac2bb981ab7128a0ab4015eaaabb0592aa70fe3da9536d8da90f5829a8aceb64a7e190d1a77db8c7a7787976a68498dba5ef21d7a54e664ba4c9dd97a45e67e1a3ac4ce7a203df1fa1f4e361a156df12a022680c9df24a1a9deb9d439d3b975e9ca6bdbc9bea8a5f9bce994c9bca85189a8d182a991cda3d9839f57d979476b89790a9e097181da9967edfc8966e67f0960bbbd995f96264956af0e49492ddb293494f89
  | 8, 5 => 0xe3cc9162e183f5d5e157c57de07b3ab3e010dfbadf5c7d15dea4ce9ede9c7c68de2570bcddef91dadc06615adb7c6105db2c04c2dabcacbbdab6ff36da39b1c2d982c8fbd5f72ec6d5e9694bd58f793dd4b5a9d7d41a74ead35f5289d2c7c583d271ba71d1c37e0ed14ce07ad111535ad0bc3a17d03a22d3cf7791e2cf54f589cddc3d11cd79adfbcc85cd60cb78c448cad7f953cacb121cc9d81675c9ad816cc9ac6cdec9123a57c90dcec6c8f91191c82a4e78c7fd48dcc77768a6c66c1ee5c638f60bc5af49adc3753fb4c2d474bfc2157f87c1ad5ec7c026c9e4c02126d4c016ba9bbf75efa6bebd2cbbbe620e8cbd95ab3dbd4946fdbcc844cbbb5f66ff
  | 8, 6 => 0xff123350ff0a3806fee73185fdf4a2a0fd8a6278fd76da79fd1304b1fc2019cdfbcfa734fbadfa39fb7f4ed8fb3c38d9fadbc699fab21684fa4e329af8ec2452f8d1a3fdf87f3071f8037aa5f6b22f67f63e7977f4da989ff46969daf303c3f4f2bcd50cf1dccc71f029aa86ef2e9b0feecba126ee9b0dd6ee9a4055ece046c1ec4ae460ec01c0ebebeba476eb8687baeb7c0bb4eb5f51f7ea5d0618e9877a69e8a9e5dbe76e1fb8e72b167be6527f1ce5856fa9e4386609
  | 9, 0 => 0xf61649e1ee12c54deab44034c708d5a6c0a94172bc1d1430ba47a138b749d50ab40748eeb3136853b158ad0fb03b1c5fa4234630a0e187958302b3d662a89ff75d017f514e31041e46d95771448b58423ef2c9303e51fe3b3ba45360358f846f26bd9f66242a74e0196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000ff00fff0f0f0f0f0f0f0f03333333333333333ffffffff00000000ffff0000ffff0000ff00ff00ff00ff00c9c9c9c9c9c9c9c9aaaaaaaaaaaaaaaa
  | 0, 1 => 0xffff003300330033ff00ff0000000000cccccccccccccccccc33cc33cc33cc335555555555555555ffccffcc00000000fac8fac8fac8fac8cc00cc00cc00cc00
  | 0, 2 => 0x33cc33cc33cc33cc00000000ffffffffffff0000ffff3333cccccccc33333333aabbaabbaabbaabbffff000000000000aa55aa55aa55aa550000ffff0000ffff
  | 0, 3 => 0xaa88aa88aa88aa88ffffffff00330033ffcc0000ffcc000088448844884488449999999999999999fa05fa05fa05fa05aaaaaaaa5555555500ff00ff00ff00ff
  | 0, 4 => 0xccccccccc8c8c8c805fa05fa05fa05faffccffccffccffccccbbccbbccbbccbbfa00fa00fa00fa00c8c8c8c8c8c8c8c8fafafafafafafafa8888888888888888
  | 0, 5 => 0xffffff000000000088bb88bb88bb88bbffff0000ffff5555f0f3f0f3f0f3f0f3ffff0000fafafafafafafafa05050505ff00ff00fa00fa00fafafafa00000000
  | 0, 6 => 0xfffafffafffafffaffff0000ffffffffaaaaaaaa000000000000000055555555ffaaffaa00000000ff05ff0505050505ffff0000ffff00ffffff0033ffff0033
  | 0, 7 => 0xffff0000aa00fffffa00000000000000ffcc0000ffcc0005000500050005ffff0000cccc0000000f000f0f0f0f0f0000ffff000055553300330033003300
  | 0, 8 => 0xf0f0f0f0fafafafaff00ff00aa00aa00ff00ff05ff00ff05ff88ff88ff88ff88ffff00aa00000000ffffffaa00000000bbbbbbbbbbbbbbbbffffffffff00ff00
  | 0, 9 => 0xffff00aaffff00aaffff0000ffffff000000ffff0000aaaafafafaf0fafafaf0554455445544554400000000ffccffccffff000000330000aaffaaffaaffaaff
  | 0, 10 => 0xcceecceecceeccee00ff00ff00330033cccccc00cccccc000000ffff0000000088ff88ff88ff88ff88cc88cc88cc88ccffccffccaa88aa880000ffff00003333
  | 0, 11 => 0xffaaffaaffaaffaaaa00aa00aa00aa00ffff0000ffffffccfffffffffafafafaccccc8c8ccccc8c8ffffffffaaaaaaaaafaaafaaafaaafaa0505050505050505
  | 0, 12 => 0xcc00cc00cc00ccffffffff888888880000ffff00008888ffffffff00ff00ffffff0000aaaa0000fafafafafac8fac8fafafafaf0f0f0f0fffffffffa00fa00
  | 0, 13 => 0x777700007777faf8faf8faf8faf8ffff0000ffff00550d0d0d0d0d0d0d0dffff0000ff000000ffff0000ffff55ff33ff33ff33ff33ff0033003300330033
  | 0, 14 => 0xf0f0f0f05050505ff00ff00ff05ff05bbbbbbbbaaaaaaaa88888888aa88aa8800ff00ff0000000000000000ff00ff00ffff00ffffff00ffffff0000ffffcccc
  | 0, 15 => 0xffff000000ffff00ff00ffccffccfffffafa00000000fffafffafafafafa0537053705370537ffee0000ffee00002222222222222222ffff888888888888
  | 1, 0 => 0xcccccccc88888888cccccccc88cc88ccffeeffee00000000ffff0000cc000000ff33ff330000000000ff00aa00ff00aa050505050f0f0f0ffff0fff0f0f0f0f0
  | 1, 1 => 0xeeeeeeeeeeeeeeeef2f2f2f2f2f2f2f2f0faf0faf0faf0faf8f8f8f8f8f8f8f8ffff0000ffff7777cc88cc88cc88cc88fff0fff0faf0faf00707070707070707
  | 1, 2 => 0xffffffcc0000000000000000ffffffccfaf0faf0faf0faf0ffffff8888888888ffff88aaffff88aa00330033ffffffff00550055005500550000000000ff00ff
  | 1, 3 => 0xff88ff8888888888ffffffffffaaffaaffff0000eeee0000fafffafffafffaff00fa00fa00fa00faffffffff00aa00aa00000000fafafafaffff0000ffff0505
  | 1, 4 => 0xff00ff0033003300ff00fa00ff00fa00bbaabbaabbaabbaaffffff8800000000ccffccffccffccff00000000ffffff000000000077777777ffff0000ff00ff00
  | 1, 5 => 0xffff000088880000ffffffff000000fff3f3f3f3f0f0f0f0ffff0000fafa0000ffcc0000000000000077007700770077ffff000000ff0000f0f1f0f1f0f1f0f1
  | 1, 6 => 0xffffffffaaaa00aa33bb33bb33bb33bbddccddccddccddcc4444444444444444fefefefefefefefe00ff05ff00ff05ffff33ff33ff33ff33ffffffffcccccccc
  | 1, 7 => 0xccff88ffccff88ff0000ffff0000ff00ff00fe00ff00fe00ffffffffaa00aa00aaaaaaaa88888888ffffffff00110011cccccccc000000000000000033333333
  | 1, 8 => 0xffff0000cc00111111111111111155555555505050505555555544444444ffff888800000000aaaa8888aaaa88880504050405040504ffccffcccccccccc
  | 1, 9 => 0xfafaf0fafafaf0faaaafaaafaaafaaaf00000000ffeeffeefffefffe00000000ffffffffffccffcccccccccccc00cc0000000000ffaaffaaffccffccff88ff88
  | 1, 10 => 0xaaaaaaaaaa00aa00fffffffffaf0faf0faf0faf000000000ccccccccffccffcc00000000ccccccccbbbbbbbb00000000ffff000000ff00ff3232323232323232
  | 1, 11 => 0x500050005000500ffaaffaaaaaaaaaaaaaaaa88aaaaaa88ffffffff33003300fffffaf000000000feccfeccfeccfeccffff0000aa000000ffff8888ffff8888
  | 1, 12 => 0x8888ffff88888888ffff0000ffff550000ee00ee00ee00ee0000ffff0000ccccffffffff05050505ffff000000aa0000ffccffcceecceeccff05ff05ff05ff05
  | 1, 13 => 0xffff0000fffffafa5555505055555050ffff0000aaff0000ff05ff0500000000ccccccccddccddccffff0000ffcc0000fff0fff0f8f0f8f0aaa0aaa0a0a0a0a0
  | 1, 14 => 0xffff0000fafa88aa88aa88aa88aaddccddcccccccccc00ff00ff00fa00faff44ff4400000000ffff00faffff00fa8d8d8d8d8d8d8d8dffeeffeeeeeeeeee
  | 1, 15 => 0xfcf0fcf0f0f0f0f05555554455555544fffafffaf0f0f0f0f8faf8faf8faf8facccccccccdcdcdcd00ff00ff00aa00aaaaaaaaaa00aa00aa0000ff550000ff55
  | 2, 0 => 0x88888888ffffffffffff0000ffff1111ffcc0000ffccffccff050000ff050000cccc88cccccc88cc00000000fffffafaaaaaaaaaaa88aa882233223322332233
  | 2, 1 => 0xaaaaaaaabbbbbbbbffff0000ffffaaaaffffffff00fa00faafafafafaaaaaaaaffff0000ffff0033f5f0f5f0f0f0f0f0ff00ff00ff00fa00fbfbfbfbfafafafa
  | 2, 2 => 0xffffffff00000033bbaabbaaaaaaaaaa00ff00ff05ff05ff000f000f050f050f00ff00ffccffccfffffafffa00000000f3f3f3f3f2f2f2f2c8ccc8ccc8ccc8cc
  | 2, 3 => 0xff00ff00880088005577557755775577cdcdcdcdcdcdcdcd0404040404040404ffffffff00000505cdcccdcccdcccdccffffff00ffffff00fafafafaf0faf0fa
  | 2, 4 => 0xfa00fa00f000f0003333323233333232ffffffff00550055ccccddccccccddccffffffff00cc00ccffff0000333333330000ffff0000ffaaffff0000ffffffaa
  | 2, 5 => 0x333300003333fa00fa0000000000fffffff0fafafaf000aa00aa00aa00aaffffffff333333333333333300000000ffccffcc88888888fffafffafff0fff0
  | 2, 6 => 0x10101010101010105ff05ff05ff05ff0000ffee0000ffee050f050f050f050ffafbfafbfafbfafbfafafac8fafafac8fafaf8f8fafaf8f8cccc8888cccc8888
  | 2, 7 => 0xfff8fff8f8f8f8f8ffff0033ffff3333aeaeaeaeaeaeaeaeffff000033330000ffff0033ffff00ffffffffffaaaa8888ffff0011ffff00115550555055505550
  | 2, 8 => 0xaa00aaffffffffff44ff44ff44ff445500550055005500aaaaaabbaaaaaabb33113311331133114444444455555555aaaaaaaaaabbaabb5550555050505050
  | 2, 9 => 0xffccff88ffccff88ffff000022220000fafafafafaf0faf0ffff00aa00aa00aaffff0000ccff0000fffcfffcfcfcfcfcccc0ccc0c0c0c0c00f050f050f050f05
  | 2, 10 => 0xf3f0f3f0f0f0f0f0ffff0000ffffcc007733773377337733ff88ff8800000000aaaabbbbaaaabbbbffff000000cc0000cccc00cccccc00ccfff8fff8f0f0f0f0
  | 2, 11 => 0xffff0000ffaa00000000ffff0000ffcc00ff00fa00ff00faff00ff00fe00fe00ff00ff00cc00cc00ffff0000ffff33fff0f0f0f3f0f0f0f33333333332323232
  | 2, 12 => 0xffffffffff88ff88cccccdcdcccccdcdaaaaafafaaaaafafffffffff00000055fafafafaf8f8f8f833333333222222225555555555445544ffffff0088888800
  | 2, 13 => 0xffffaaaaffffaaaaaaeeaaeeaaeeaaeefffffefe00000000ff04ff04ff04ff040c0c0c0c0f0f0f0f00050005050505050000ffff0000eeeeaaaaaaaaafafafaf
  | 2, 14 => 0xffccff8800000000fac8fac8f0c0f0c0fffffffa00000000ffffccccffffcccc05050505000000005555444455554444aaafaaafafafafaf0033007700330077
  | 2, 15 => 0x5050505aaaa00aaaaaa00aaf0f0f0f0f0f3f0f3ffff0000ffffeeeeffffffff88aa88aaffc8ffc8ffc8ffc8fbfbfbfbf0f0f0f0fefefefe00000000
  | 3, 0 => 0xffffffffffff000000000000ff55ff55ffff000005050000fff3fff3f0f0f0f0ffff000033000000ffff00005555555500000000ffffffaaffff0000ffff3300
  | 3, 1 => 0xffaaffaaeeaaeeaaff003300ff003300ffccffccff00ff00ccccccccccffccff3300330000000000fafafafafa00fa00ffffffffeeeeeeee5555550055555500
  | 3, 2 => 0xffffffccffffffccffeeffeeffeeffee5555555555005500fefefefefcfcfcfcffffff00aaaaaa00ffffffffffffcccc0000550000005500ffffcc00ffffcc00
  | 3, 3 => 0xffffc8c8ffffc8c8fffffefefffffefeaaaaaa00aaaaaa00ffffffaaffffffaa00ff00cc00ff00cceeffeeffeeffeeffffffffffffffff00ffffffff55005500
  | 3, 4 => 0xffff0055ffff005500000000aaaaaaaaffffffffee00ee003333333333003300ffffffffffeeffee0055005500ff00ffffffeeeeffffeeeeffcceeccffcceecc
  | 3, 5 => 0xfefefefeccccccccffffffffcc00cc00ff00cc00ff00cc00000000ff000000ffee00ee00ee00ee00ffffffffffffffaacccccccc00cc00cc00000000000000ff
  | 3, 6 => 0xffff4444ffff4444ffffffffaaffaaff00ff00ff00cc00cceeeeeeeeccccccccffffffffffffcc00ffffffffffffaaaafffffafafffffafaffffffffffff8888
  | 3, 7 => 0xfefefefefafafafa3322332233223322ffffccccffff8888ffff3333ffff3333ccffccff00000000ffffffffffff00fffff8fff8fff8fff8ffaacc88ffaacc88
  | 3, 8 => 0xaaffaaff00ff00ffffffffff44444444ff00ff00ff00aa00fafafa00fafafa00ffaaffaaff00ff00ff00ff33ff00ff33ffffffffcccc8888ff00ff00ff00cc00
  | 3, 9 => 0xff00aa00ff00aa00ffffffffcccccc000000000000330033ffffff00ffffcc000000000000003333fffffffff8f8f8f8fffafffaff00ff000000000055ff55ff
  | 3, 10 => 0xfffffffffffffafa0000003300000033550055000000000011001100110011000000000000005555fffffa00fffffa00ccccccccdddddddd0000555500005555
  | 3, 11 => 0x333333003333330000000000cc00cc00ffffffffff00cc000000330000003300ff00ff00ff33ff33ffffffffffffaa00aaaaaaaaffaaffaa0055005555555555
  | 3, 12 => 0xffffaaffffffaaffffffccffffffccffaaaaaaffaaaaaaffffff00ccffff00cc0000000011111111ccffccffccccccccffffffffccffccffbb00bb00bb00bb00
  | 3, 13 => 0xffff0505ffff05055555555500000000ffffff00ffffaa0000ff00ff33ff33ffffff3300ffff3300ff55ff55ff00ff00eeaaeeaaeeaaeeaaccffccff00ff00ff
  | 3, 14 => 0xaaaaaaaaaaffaaff0000111100001111ffffeeaaffffeeaaffffccccffffcc000000005500000055ffffff88ffffff88ffff5500ffff5500ffffffffc8c8c8c8
  | 3, 15 => 0xff00ff00ffaaffaaccddccddccddccddffaaffaacc88cc883333222233332222aaffaaff00000000ffffaa00ffffaa00fffefffefffefffefffffffafffffffa
  | 4, 0 => 0xfffffffffefefefefafafafac8c8c8c8ffffffffffffffccffffffffcc88cc88000005050000050500cc00cc00000000ffffcc88ffffcc88cc00cc0000000000
  | 4, 1 => 0xffffccccaaaa8888eecceecceecceeccffffffffeecceecc0033003300ff00fffafac8c8fafac8c80000000033ff33ff00ff33ff00ff33fffe00fe00fe00fe00
  | 4, 2 => 0xfffffaf0fffffaf0ffffccccff00cc00000033ff000033ffffffffff22222222cccccccceeeeeeee0000000055005500aaffaaffaaaaaaaaffeeffeeffccffcc
  | 4, 3 => 0xff00ff00ee00ee00ffffffff00003333ffffeeccffffeeccccccccffccccccffffffee00ffffee00ddddddddcccccccc0000000000550055ffff2222ffff2222
  | 4, 4 => 0xaaaaaaaaeeeeeeeeffffffffff00aa00ffaaeeaaffaaeeaaffeeffeeffaaffaaff22ff22ff22ff2200000000eeeeeeeeeeeeeeeeaaaaaaaaff00ee00ff00ee00
  | 4, 5 => 0x33003300fefafefafefafefa00ff00ff55ff55ffff00ff00ff55ff550033003333333333ffffffeeffffffeefefcfefcfefcfefcfffff8f8fffff8f8
  | 4, 6 => 0xfffffffffffafffaeeeeeeee00000000ffffffffffffeeee0011001100110011ff33ff33ff00ff00ffffffffeeaaeeaaffffff00cccccc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc020181b05940400c1a034005010030180c0014030180d06418500c060001705940302806030005054020181400140400c06044055010030180c04d40404806034115010060341104140f03806034005010030180c02d4030280902000500c070180001540400c02004005
  | 5, 0, 1 => 0xc070180d02d40302806000175010120180c0014040180c00010501003018240014030282308800500c070840d0014030280202420500c060500006140400c060301f50101d0180c0014030180d044165078030180c00140400c0606c1850101d0240800140400c060441c5
  | 5, 0, 2 => 0xbc030942108140400c020842e50480e0240d00142d0080603419500c060300005940400c2c0300050101d0180005d403008060500b50ac020840d0014030082a0340050101d08c220014030a42809c0050101d008090814030082105000501003034000994120940e084205
  | 5, 0, 3 => 0x4048020181b5010020181b0414120c802034005010030840c0014040480600017500c02018190154040180005c1050c4070180d0014040c006030005
  | 6, 0, 0 => 0x10020180d0003f60f80300821034006010020180d0003d60100308c0d0003c60103b00821000056078030180d00018601003008000143a600806034000e41660480e0180001438600c0a0180d07c1860480e0840d00018600c3708c0d00016601003084200141860d8020180b01416600c02018350143460483300821034006
  | 6, 0, 1 => 0xc021300d00016601003008210344b6010030082103413601003094020242060d8020180d0004a6078490080603400601003110060344860100311c0d00018601003008090340b6010030944601820601003114210340060104401800014106010430180d000186108030180d000186010030840d1041861000301c06034006
  | 6, 0, 2 => 0x10030080d16458600c0201857000166010030180d00056600c2502806154006010060340b060546010030180014c52600c5100806034356010030c8020340060100201800014506048250cc0603400613c060340006016601012110060000560101d0082c0340061380201800014166010020180d02c4d61000303821000056
  | 6, 0, 3 => 0x198020180d000656190630180d0001860bc0300821000056010030086203400601003184000141860103000806034006180030382103400601002084410141060485f038060345e60105d0080603400600c210340b0601660940a018080001061700400c0216c0061682d008060343560104e008060340b60bc0311006034006
  | 6, 0, 4 => 0x106d00806034006048060000506016601003008000146c60106b0180d02c1860101d0180d00018600c0a008210342060106a0080603400601003094230880060101200821104056010031300d00018601003018001a4686010030082c0341f6170030082809c00601800014180401660482502806020006010030180014c676
  | 6, 0, 5 => 0xc020845b00016600c02034001dc166010031d82103400600c0a008210880061700300828000056010030187501418600c020180d1d0166190030180d02c736048020180d02c7260bc71008060340060b4020180d00016601003018570001861c0020840d00016601002018000146f600c021b80d0001661906b00806034006
  | 6, 0, 6 => 0x168150080603400600c440180d07c16601025074060201f600c020180d0004a60102507402084206010020180d0007f61c07e0180d0001661f4030082116c0060bc0309406000056010031f002000056010030080d0007b601036008210342060107a0080600005601002018411e41061e0020180d0001661901200806034006
  | 6, 0, 7 => 0x102501808000546010031b80d0001860103b0080602c0561683600806000056078300080603400604883008060000560480e0180d02c1860101200806104796010710180d000826010030080001481601003200440340060c4020180d000166010030085b0005860780303806034006010020180014810604833008060340b6
  | 6, 0, 8 => 0xc25028062280060100322402034206010030845b00018600c25084080001660bc030084c034006048020a00d00058600c020340022016600c250380621c006168020180d080546010030188600018600c0a0080903400600c85008060341f60102d0180d000186010030840014818601084008060000560101200806000526
  | 6, 0, 9 => 0x10310180d000186010030180d044916010030940600017600c0e0840d000906100030380602c05600c0623c200601660100309408000586010020181f014106010030842006067610003038060341f600c022380d00016600c8d03400060166010022300d0005460108b00806034006010780180d0001860100322402034006
  | 6, 0, 10 => 0x48020840d0009960100301813014186010030340022018601006020001a0106010980082103400625c03008060341f601003018550006860d80203400160166010120080607c05600c020180d0009660d8022540d0001662500300806034006010930180d000186048210a00d0001860106b0940602000600c020180d07c926
  | 6, 0, 11 => 0xd82103400060166010032380d000186010120180800068600c060340014c166028060340006010600c5f0180d07c1660489f008060340062780311806034356010030dc29034006010020180d07c3d60bc030080602c0560109d00806000056010032700d0009b62680603400060106010030180d07c9160bc03008060341f6
  | 6, 0, 12 => 0x1003298210000560100300821034a562900311006034006074020180d07c1661c0020180d02c16601063008210000560480a0180d00018601003084a30006760482503806020006054020180d00016600c0603400060a2600c0603400060a160102507406000696280020180d0007261003103806034006268120180d000186
  | 6, 0, 13 => 0x2b80300821034006010150180d000186010032b40d00018601030008060341f6010030a4210340b60100223800014106010ac0a42103400600c0a01800014186048020388c034006028ab00821034006268030180001418600c06034002a8166010a9018000141860281d0082103400601003008a803400600ca701800014166
  | 6, 0, 14 => 0x78030082103400600cb1018000e01660d85f0180d1781662c00201887000106010032000202c056010af0180d0001860101d0180d07c186010030185202c18600c020342016016600c0a008210341f601003200020341f6074020180d0004a600c020180d064346010120088e00005601003008090340060100300809034206
  | 6, 0, 15 => 0x400c06030005010030188a00068610803008210340062c0120080621c0062dc030180d00018601003018002d8186010020b00d00010600c250180802c16601003008062d4b4600c0a008060344b600c0a0080603413600c021b80d07c1661f4030080d000586010360180001418600c022cc22000166010030840d000b26
  | 6, 1, 0 => 0x10030180d120aa6010030082c000056010032cc22000186010020840d02c546048250382103400601003034201601860107a094060200061f4030840d0001862f0360080603400600c020180d07c4a6168030180d2ec1862e8030080603400605402018b9000b8600c210342006016600c0e0180d02c906010120082c034006
  | 6, 1, 1 => 0x48440180d00016600821000050401660d8060340b06016600c0603435060346010840940602000600c020840d308166010030080d000c1610803094060340060100330002084206010020840d2d010601003018bf0340060100603400060be611006034000401660103b0080d000586010032f421034006010031b80d07c186
  | 6, 1, 2 => 0x48020840001416600c0201814000b860100225400014106100030380d000586010630080602c0560103b0840d0001861000303895034006010030080d3085860100300821034c560101200821034b4601003034000603a601003018a302c6760100300821034c46010c300806000056010030180d1201f60080603400140166
  | 6, 1, 3 => 0x101200800014586048020180d000c96010120089500005601003008211d405600cc80380603400601003008062d44b60100320029034006028ab008060340b600c4401800014166010250180807c106010ac0082109c0060281d008060340b60102500821080106010020180d000c7601002018203181060100200005160106
  | 6, 1, 4 => 0x100300821034ce6010210000506010600c020180d000cd60bc030080d000586138060340006016600c8500806000056010032982116c0060bc0300895034006010030840d308186198020180d00054601012094060201f600ccc0082103400601012094020842060101200806080c6632c03038063280060101d00821088006
  | 6, 1, 5 => 0xc02018d4000d3600c020844101416607803008060340b61680300806348056010120840001418601003008060344b6010030080603413604802038210340b600806034001bc1662b803008060340b6010032c40628c006010d1008060340060100317c090340060100300821104d060100333c0d000186010ac00821000056
  | 6, 1, 6 => 0x10d900806000056010250740622800600c8517c060345e60480e018a3034006010020188f080546360020180d0001662780303806034d76010030084101458610803008060340b60bc03018000143860bc030840d00018600c020180001492635803008d50340060101d0080903400600c0211c000141660102d00821034006
  | 6, 1, 7 => 0x1002018000143d601006034000606f60103100821034006010030dc230340b622c020180d000a16268e20180d00018607803018000141860100338402018206010033800d000df601003094de01820600c020180d37416637003038060340060d8250180800016636c030089503400625c030080600005601003008da084206
  | 6, 1, 8 => 0x10031f00d000186010020180d000e760107a0180d000186168030940e01820601025018001a410600c02018411e4166010e6008060340060105f0185e014106010031f0230340060d8022300d000166170030a00d000186010030844101418601003018a3000e5604825038060340b60100201800014e4638c120080d000586
  | 6, 1, 9 => 0xbc0317c060345e6010030180d37418601003008063ac0060100303400204186028020840d0001060080602c05040166010120940600069607803008060341360740201800014166008060341f040166010ea00806000056010d80180d000186010033a4020340060101217c06178056010031f002034e8600c0201800148166
  | 6, 1, 10 => 0x480a00821034006010030a421034206010033c002018206048020180b01416600c020840d000a263bc020840d000166010840180d0001860100615c000601060103b0180d02c1860100300821034ee6010ed0180d000186048020180d07c16600c0201887000b86168360180d00018600cec008210340060100301800014566
  | 6, 1, 11 => 0x806034000404a60100301800148186010f20840d000186100d803806034006010700180d00018600c020181f01416600c2503806328006048020380623c20601012018570001860100300821034f1601003018411e418600c0a11006034006010300080600005604802254d50340060100300806000176010030a421034006
  | 6, 1, 12 => 0x10030b00800068600ca60840d0001660103611006034006010120180d07c186010030180d120f66048020180d0004a6010030942c0200060100602c05060106190120840d00018601003008063d40b60101d01800014186010030840d000f46170360082103400600c0a00821000056010060341f06010600cf3008060340b6
  | 6, 1, 13 => 0x10033f00d000186010630080d00058601003008213ec00601003008062d40060102d008060340b625c0300806034dd619012008060000560bcd8008060340061f40329821034006190030180d000fa6168030180d3e4186010120180b0141860100603400060f86010020840d000f7600c06020001a01660101500821034006
  | 6, 1, 14 => 0x10020840d0805460100300806034fe61680300806034196010032005f0345e6010030181f0141860101d008060344b60101d0080603413600c02018000144a60bc0300806034dd6010890080d000106010033f402000056010032980d00058601036008210000560bc030180d02c18601003298950340060109d0180d000186
  | 6, 1, 15 => 0x11040080d000586010030190300018600c070180d000906168020180001454604802084280340b60103b0940602000600c020840d001026138020180d000a26010630840d00018601031008060340b6010e20180d00018600c020180d404166010030180040018601003018a30005260101222402034006010033fc0d000186
  | 6, 2, 0 => 0x1003008210350c60d8020180d02c3460110b00806034006010030090a0340b60100342421034006010030090803400600c022380001416600c7e0840d00016601003018a300067600c020180041c0561000327c06034006010033f45f0345e601106008060340060100322402000056011050080603400600c8509406020006
  | 6, 2, 1 => 0x100030388c03400600c020b00d0001660480a008060340b6010032000d02c186010030851000018600c020180d02ca26010020180d000656010d82000203400600c2501808000926010030180d40418601003008210350f60d8020840d02c1660110e0180d0001864340300821034006028020180d02c106010020840d000be6
  | 6, 2, 2 => 0x540201800014166190120180d02c186049120082103400600c0a0080602c0560780300806034006010120088c00005601025018080003d600c0201c06034006048020382103420601003238000141860bc030940602000600c020382109c0062b8030080603400625c030940602000601002230000141060100300911034006
  | 6, 2, 3 => 0x1003008ad0340b600895034000401662c003018870001860100300806458056010030082129405600c020180d2ec346010020240d000106138020840d000166010030840d0011560bc030088c03400600c0a0086e03400601003094060005361000303806035016010030080d001146168020180d000e46010030180d001136
  | 6, 2, 4 => 0x10360080602c056048022540d0001660111900c25084206010034600d00018645c0300806034006010120080903400601036008060341f62c03b0080621c006010250188a000106010030b00d0001860941d0180800016600c020840d2ec166010ea09406020006010030080604c20601015008060340b60080d00058040166
  | 6, 2, 5 => 0x103009406020006010c30180d00018601002018b502c106010032b4000141860840d0001804016600c020180d4781660101209406228006010030080d2ec58600c0a110060341f6010030091d0011c646c030082103400613c020180d000166010030dc2303420600c020840d2d0166010030091a0005860480203400160166
  | 6, 2, 6 => 0x1f403008210340b601002018000144d6010300180800068600c250180807c1660100d000580601060482103400060166010950340006010600c2500821080166010630180d02c18600c020182031816600c020000516016600c02254000141660480e0180d000686480020180d00016601003008090000562bc0247c06034006
  | 6, 2, 7 => 0x10122540d000186010030940208058601003008064900060100300821034596010060000506054648c120180d0001860d8020188f080166290d800806034006010030840d2ec18600c2502821020006010032002502000601122008060340061906300806034006010ac0080d00058601012008062d40b6010020180d001216
  | 6, 2, 8 => 0x100300806034116010ac0840d000186010030942108c2060100300821001266010030180d47818600c850180d0001860bc0309421034006010020180d02cbe600c2100005060166010030082110438649412008060340060104f0180d00018600c7e0180d02c1660104e00806000056010030840d2d01860101203400160186
  | 6, 2, 9 => 0xc062e400060b86010030080d02c3a6010030942108018600c25018080004a62f0020180d000546010030182031818600806034000f416601003000051601860112d00c0203400601006034484b01064ac03018004a8186010060345e244106010032540001418600d290080603400601003008061d4056010034a127034006
  | 6, 2, 10 => 0xc40e0180d0009060485f0180d1781661900301800014736048020180001472600c0a17c060341f60480247c0603400600c0603400060926010120180d1212c6010120180d17891600c470340006016601003009081d405601002019300012f6048020852e0340060106b0180001418617c060345e0401661683600821034006
  | 6, 2, 11 => 0x28ab008060341f601006034000603d60281d008060341f6010020840b014106138020180d02c16610003038210340b60101d0082100005600c060340015816601003018480152c6010030185e014916010030180c0200060102d0080603400625c030180d000186010d90180d00018600c020180d05000600c024c40d000166
  | 6, 2, 12 => 0x10300082c03400600c25018001a41660480e0180001418600c022340d000166198af0080600005601002034004d01060100300933034136174020180d0001660100300932034006010020180d12c106010630940602000600c5f0185e014166010020180d04c1060100603400060e4604833008060000560781d00806034006
  | 6, 2, 13 => 0x7803008060341f600c0615c000601661e002038060340060180d02c18040166010034c40d0001860740603400060166010ea0180d00018604802084280342060bc03008210340b6010120080d001346010310080603400601012008060344b60101200806034136198030180d000186010120082102c0560c0020180d000166
  | 6, 2, 14 => 0x16803224020343560100308408000686010300180d00018600c25028060200b6000030080603419500c0a0086e0341f60bc03018a30340060d8020180d000346048060340b0601660100300800015346010020180d0013560485f0cc060345e600c0a0080d000586010030080612c056010030080604c05600c0a00895034006
  | 6, 2, 15 => 0xbc03094060340b60103600895034006010031f0020340b6370030380600005600c0a0840d00018600c0602c0506016600c060341f060166360020180001416600806034001fc16601003008220013761980201800014106010a90840d000186010030dc0d00136617003008280340b60d8020840d08016600c0a08423034006
  | 6, 3, 0 => 0x10290840d0001060113b008060340060bc710180d0001864e8030180d000186010a70180d00010604825038060341f60000400c06000175010a90080600005600c850080623c2061906b0180d0001860113900806034006010030940e08420601003008210353861981200806000056010360080d0005860100317c06034116
  | 6, 3, 1 => 0xc06034000604a601006034000607f6010030a42109c006010033f40d00018601003094090200061c00201800014166010360840d000186100030380623c20600c890080d000166010030180d0005360101229c060340062c0630080621c006190120180d000186010030080d4f458616836008060340b60113c0180d000186
  | 6, 3, 2 => 0xc0a17c060345e60bc030080623c206010030080d02d406010034fc02034006010030a421000056170034480203400601012018001481860101d0080602c056094060200004016600c25018550001660c406034000601660113e0080603400601015008060340060100600052060106010d801800014186010120a421034006
  | 6, 3, 3 => 0x1012008062d4006048022300d0001661f4030082103420601003518060354560100300806035446010030180050c18600c060340041c186010032240d00018601002018b500010601003008065080560088c0340004016601003008060354161684e0080603400601003018481492c604825018080001661680603400060546
  | 6, 3, 4 => 0x1003298210340b6010440180d00054600c02230000141660114c0180d00018600c0e018000149060100300933034006010030080602d0060114b0180d000186010035280252400601003034005201860103617c060345e600c0603400061476170020840d0005461980320002034006048250380600020632c0302806020006
  | 6, 3, 5 => 0x1003018a3544006010035404403400600c0a0180d02c186010122300d00018600d4f0180d0001660000400c020181b50480e0180d0003860114e0080600005601002084000145463600a0080603400601025074210200060100628c0019c10600c025340d000166010a90180d02c186010030180802c6860108c03400060106
  | 6, 3, 6 => 0x10120082109c0060100323000014186010030940603000600c250188a0001660d80600005060166048445500603400600c850082103400600c7e0180d000726010020842700010600c020240d000166010030082103553601012018a3000676010032000223c206438020180001416600c0a00806034dd6011520180d000186
  | 6, 3, 7 => 0x1003009570000561988b00806034006010020180d0005060100208420014106010035340d000186010030180c0006860106b00821000056010360180d02c18610003038210342060100300908000056174020180d0004a6558020180d0001660000301c0603400500c02084b9000b860bc03094061540060100301800554186
  | 6, 3, 8 => 0x10030180804c6860101200821080056010035702103400632c0356c062e40060115a00806034006028ab00806000056078020180d00010600c02018b502c166010030095903400600c020840d00092600cc00080621c0060281d00806000056010030082100158601003094060204b60100309406020136028020180d07c106
  | 6, 3, 9 => 0x100300911000056168030183501418601006034000604d60bc03008210342060484403806034006580030080603400607812008060340060115f00806000056010020840d10410600c0d00058060166010020180d0015e600c95034000601660480a008060341f625c0300821034006010030840d0015d6010030240d000186
  | 6, 3, 10 => 0x1003018b502c18600c0258c0d000166010030080610562607803008060000560103708c0d0001060104e0180d00018600c0a0080607c056010030082c0340b60480203821000056100030394d03400601012008210344162b80300806000056010020840d000e46278030cc060345e6010020840d0003d60100300806035616
  | 6, 3, 11 => 0xc0a0088c0340060100f00806034006010030b0000141860100300821035656590030080603400600c0a0180800068601003008ad02c056008210340b0401661080300806000056010030180d1d41861700300828034206074020840d000166010120dc2303400600c06034484b016600c060345e2441660100301800015136
  | 6, 3, 12 => 0x4825038060000562c015008062e400604806034000607260bc030180d0006860103609406020006010300082103400601025074060200b659c0347c06034006010020180d07c54638c1200821034006010030dc230000560100300821598006048020840d02c1660101d0080d000586010031f002034006010031f002034206
  | 6, 3, 13 => 0x10210340b060106010360088c03400600c85008060340b60101d0840d0001861080317c060345e600c0a0080603501600c020840b014166010030080d0016a6010020180d00169600c020840d07c166168360080603420601003008210356860100358c0d0001860101d084230340060000400c06034115010020180b014546
  | 6, 3, 14 => 0x103b018000141860104f018000141860101d00806000056010035b00d00058600c02018b902cb861000347c06034006010120840d02c186010f200821034006198af0180d000186010030080d07c586048330180d00018600c02034004d016601003008000156b600c020180d12c16600c020180d04c166010030082c034136
  | 6, 3, 15 => 0x5bc020180d308166010030840b0141862c00300806050006010030196e080186010ef0082103400600c2556c062e4006010030840d07c1862c003008b900058600c020840d0004a60100303809034006010632240203400600c020180d02c926010030080d0014065b4030082103400619012008210340060106b0080602c056
  | 6, 4, 0 => 0x80623c200401662c003084b9000186168020840d00054604802038060341f62bc020180d000a16010020180d02ce46010030180d001706010020180d02c3d600c7e0180d0004a601003008da08800600c0a0082c0340060b4020180d0d434601003034004d0186010030180d12c186010030180d04c18625c03008060340b6
  | 6, 4, 1 => 0x10030188f3d81860116f0180d308186074020180d02c16601003018080006860bc030180001418600ca70180d0001660100329821034206198120180d000186048020188f0801660102d00806000056010030080600100601003008210357263600603400060166010030080d5c4006048020380602c0561980603400060106
  | 6, 4, 2 => 0x10030a40d000586010120080d000886010030a49503400619803018000141860940a2ac060200065d002019300001660108d0340006010600cec0080d0005860940a0740602000601003018a35b8006010780080600005638c030080d001736010250840800010600c290840d0001660100203400220106268030180d000186
  | 6, 4, 3 => 0x48025e021034006010030080d3c4586010122340d0001860080603400040a16010030180d030006048020842800005600d4f5dc0603400601030008060340b6010030097603400600c060005206016600003008060500055d403008210340061c006034000601660100623c2006010601012094210200060103100806000056
  | 6, 4, 4 => 0x1030018000141860b4020180d02c1665ec030180d000186010035e82303400607803094060200060100323400014186010030097900005600c25028060201f600c25028020842060d8440180d000166048020180d000a160101d0180d02c18600c0a008210340b6010120188f08018600c0a008060351e6010030a40d088006
  | 6, 4, 5 => 0x480a0080600005601003200000141860bc03094060341f619012008060340b60116f0180d5f818600c0201800014a2600c0201800014a16010030097d03400607803018080006865f0020180d000166010060340014c1060d8020840001416600806034001503460117401930000186028020180001410600c02018b5000166
  | 6, 4, 6 => 0x190120180001418600c8c0340006016601003008060002e60113c01800014186010300080603413659c0355006034006010030082c034006028020180d0003d601006034002a81060100203400160546010022540d000546010a70180001410600c020180d02c4a6010120180d000536010033f4020340b601036008210340b6
  | 6, 4, 7 => 0xc020a00d0017f601003224020340b601021034000605460100300806030006010150080600005600821034200401662c003018b902c186168020180d02c546010020840d0004d600c0628c0019c166010120180d000aa6010030080628c136414020180d000166010030180014c05601003018b50001860101229c06000056
  | 6, 4, 8 => 0x10b1018000e0106010030080d4305860100301800014aa601003008214680060100203420160106048020840d080166011800080603400616803300020182060106b0080d00058600c02084270001664380603400060166010af0080600005601003094061202060101d0080607c0560104e00821034006198033a402034006
  | 6, 4, 9 => 0xc00a0080603400600c2502806000696010120080d08058601003008270005860100300821034756198360080603400648c1200806034006010250180802c10659c0303806034006011820080603400600c440180d00016601003008060204b6010030080602013600c020180d001816010030840d3d8186010022cc22000106
  | 6, 4, 10 => 0x1120008060340060281d0180d000186078030082c0340061f40300821000056170030a428034006010210342006010601063018000141860106b0840d00018601012094060200b6011830080600005600c020842001416600c0a0080623c20601012008b30880060bc0309406000206010122c4060003860101d01808000686
  | 6, 4, 11 => 0x115f0180d0001860105f0180d17854600c7e0180001416600c020840d104166010120840d080186010031f0290340060100308427000186048020380d0005860480203895034006190030840d000736434030840d000186048020840d000726010030082001458600c060340044c166028ab0180d0001860100361002000056
  | 6, 4, 12 => 0x10030080d1045860d8020180d07c1660bc030180d0003860480e08423034006010030180807c6860100201800014be6010360080623c206010030082108068600c0603400061866011850080d000586
  | 7, 0, 0 => 0x2c0030095b018b9001c0300821034080001672c00400c020188f081c0400c06034b902c18701002018a303400041c0400c020180d00034700c020380603487001c0400c020180d08034701003300020180d02dc000100308400014186010020188f03420041d87010030080d0005870106b0080623c0d001d870100300895034007010020180d02000151c5a00c2503806034007
  | 7, 0, 1 => 0xc250280201800081c04464d80080603400761c5a00c020180d02dc00010020180d0003d6010030848f03400061c0400c020840d0801670100317c06034001a1c04048020188f0342074642f00c250180d001c0400ce00082103400700c0a008060340002dc6400c020180d2e40072780400c5f0180d179c0400c06000051e418701003008060340b621c0400c5f11806034007
  | 7, 0, 2 => 0x48c0400c020180d001d87010030840d0001876240400c020188f081c03008060340019c167010033c0020180d001c0004802038060000560111900c060340b061c000105f0180d178106010030080d02000161c0400c2128c0d000187010020180d00091041c04054020180d000b87010120080628c0d001d2b00c02038060000572780400c020180d35dc00010020180d000e46
  | 7, 0, 3 => 0x168030080600005059c04074020180d00068701003634020840d001c041ac020180d02000717c020180d00010059c0400c020198c03400700c0203806034000d1c0400c02018000158b70100317c060345e061c5a0100300806034b4701003008216280d001c4000c02038060000573700400c020180d001c04094020180d02c107010030945f0188a001c044640300806034dd7
  | 7, 0, 4 => 0x10030840d02000061c0400cde008060340b700c020180d02d45059c0400c02638060340070485f0080603400059c0400c800080d000057000020180d02c100598040d8020180d0000b71000400c5f0180d179c0400c0603400148187010030080628c00015c0404825008060340b7168040180d00018041c120080e0188f034007000040485f0180d179804048020180d000917
  | 7, 0, 5 => 0x6480400c0603400061c64010a900806034007010030080603400645c000100317c0617805600012008060340b05980400c0201800014917640030080603400059c0400d8f00806034007168040480603400061c0400c020380d000587010030080e2540d001c5a01003094020182070100300821034001c9c0309406034080001670101500c020180d001c03008060340b060167
  | 7, 0, 6 => 0x105f0180d00018041c0400c02018b50340076600400c020180d02dc0400c020180d07c687010030382108c0d001c5c010020840d0001070119700c020180d07dc0317c020180001416701003658020840d001c0400c020180d001957000040c0020180d001800010030940600069601003009941840d001c4000c020180d02c16701003094020180b015c0464c0300806034007
  | 7, 0, 7 => 0x3028020840d00180400c0e0840d000187000030080602c0505985c010030082109c007010020180d000102e1c0467003008210340071680400c0600005061c0400c06034000619b7008060340008010059c0000c020180d07c166010030cc020840d001c0400c066680d0001876640400c020180d02dc0400c250086e034007168030080e0180d02dc120080e0180d020007
  | 7, 0, 8 => 0x119f00c020840d001c000100301857000186048020180d00020059d190bc03008060340b7010030180d02d45061c040485f0180d000187000040180d02c18041804360020180d0001870119e00c020840d001cb000c25008062e400761c0400c5f0180d179d7400c02018000141670100303806000050e1c0467003008060359d717004048020840d001c000101d0180d000186
  | 7, 0, 9 => 0x64048020180d001840010030180d02c1870485f0cc020180d001c5c010030082100005701003094440180d07dc00010120180d02c186011a100c0201800015c40010d8008060340070119000c0603400061c0400da00080603400701003008a70180d001c0400c2500806328007010030180d000f6061c0400c5f0180d17891700c020188f0340b059c04048020180d000b87
  | 7, 0, 10 => 0x100300806000052e1c04008060005e01410700004360020180001580000c020180d0004a601003008210340026dc4000c0e0180d0005e72c05a0080603400041c030080600020014167010030080603400689c0001036008210340061006400c020180d001d890106300806034007010030089c0840d001c0400c5f018000141870111900c2501808001c0400c020a421034007
  | 7, 0, 11 => 0x111900c022300d001c045d00301800014187010030080600052061ccb0106b008060340070119c00c250180d001c00010030180b014186010630080603400015c0400c250cc06034007010030dc020840d081c04008b30840d00010768c0400c020180d001d745bc020180d00016701003018a30340019dc040180d000200601070000400c060341f06185a00c0208428034007
  | 7, 0, 12 => 0x10030188f0340b061c25028020180d00010700c020180d10400059c0309402018080001670104e00806034001c9c04048022cc21034007010020840d00058041c04048060340008018701012008060005e015cb0010030082103420700c020180d0200b059c0400c0201800015a472c05a048020180d001ccb010020180d000107010030080603400241c041e8020188f034007
  | 7, 0, 13 => 0x10030080603400589c04048020840d00058761c0400c060340b061c030180d00018059a676940400c020180d001c030080603530000167000b000c062e40006180400c0628c0d02c187010020840d08800041c0400c02018000806870bc030080603400179c040941d17c0603400732c04048020180d001c00168020180d00054661c04360020180d001c0400c5f038060345e7
  | 7, 0, 14 => 0x11745bc0603400061c0400c060340b06091700c020180d000d7059c04048020840d08800701003008b308400015c0400c060002001418701003634020180d02dc120940a0080603400700c020380603400241c000100322402034006010030940a01808001cb016803008060000570100300806034006a1c0469c03008060340076240400c020840d001c0400c25018a3000187
  | 7, 0, 15 => 0x10030180d10400061c0400c25018080001870100256c0603400041c0400c020180d02c72700c250280201800015c04008066ac0d000107010030180d0200b061c000102501808000106010030082100005161daa0100300806034007010030180001418059c00010030940615400632c0400c0201800015c04008060344800010700c0201800014161c9c0400c06035a9000187
  | 7, 1, 0 => 0x10120095b0180d001c0400c020180d0004b7010030080603413001c0400d96008060340b7000040088c0340004180404802019ab0340071900400c020180d001c0400c0603530000187000040482501808001803009ad0180d0001671686400c0603400061c04210020180d0200070100300806000056b1c0400c2103448000187010030945f0180d07dc04048020180d120007
  | 7, 1, 1 => 0x10030180d000d7061c0467003008060340b7010030080612000015c044640309421034007010030cc020180d02dc040941d008060341f7010d80080e0180d001c040b4020180d0003476b80400c020180d001c045d16f00806034c272f0030080603400059c0400c022300d000187010032c406034001a1c36008060340006016700c0a17c020180d001c400100309406020007
  | 7, 1, 2 => 0x10030180d000186d5c0400c066d00d0001871000400c022300d001db3010030080603400700c02018000141634dc0400c06000350141870100320c0201800015c0000c0a008060340b601003038060340b061c04274020188f0340076c80400c020840d001c00010120088c034006011b100c0208400015db00100300806034007010030080628c0019dc0400c026bc21034007
  | 7, 1, 3 => 0x3600806000050598040d85f00806034007010036e0020180d001dae00c02038060340070000400c7e0180d00180400806104000141072785a00c020180d0d5c0400c020840d0012f7011b700c020180d02dc030180d0001805890700c060340002c18059c04094020180d000547010032000203400179c041c4030840d000187010030095b01800015db60100300806034007
  | 7, 1, 4 => 0x1000400c020180d405c0001036008060340b601003018a3034001cdc5a00c020180d0d4187010030080603400621c020180d000050401670107100c0201800015c04048020184100005761c0400c2501808001c0400db90088c034007010036b40603400061c03094020840d0001670000400c022300001580400c020840001438700c020180d000c6059c0400c020a00d000587
  | 7, 1, 5 => 0x48020180d00005059dba010030180d0001872c0040180d00018041c032c402018000141670000400d4f0180d0019890100300806034bb71000400dad0180d001c0400c250080d0005872c0030080600005059d8716803008060342070116f00c0208400015c4000c0e0180d000d7701003094022540d001c360080623c0d00016700c0a0080603400081cbc010030180d000187
  | 7, 1, 6 => 0x2c0040480603400061c0400c020180d1d4057010021180603400041c0000c0203400160166278030080603400059c0400c02034001617376f0030080603400059c0000c022540d000166010030942108c0d001c00010030080903400661c0400c022300d001c0400c066ec0d000187010020180d02cb4041c041ac2500806034007010030842803400061c0400c250086e0341f7
  | 7, 1, 7 => 0x10250740201800081c360080603408000167010360080603400081c0400c250840d0001870116f1c4020180d001c0016803008060d4056010030180d000c6061c0001003094062280060100300806034006f9c04048020180d02cb47010030082103400265c046f4030080603400700004008060340013580400c020180d02cc47010020180d00068041cb00100300963034007
  | 7, 1, 8 => 0x2680400c0603400061c000104e008060340060101200806034001a1dc101003008060340070111900c020840d02dc040180d00005060107190030180d00018059c0400c9f00806034007000040180d00018151804048021180603400701003378020180d081c0400c027000603400701003009bf0840d001d8901003008060340b700c020180d00145059d6f00c0603400060167
  | 7, 1, 9 => 0x1680418c0201800015c120940203806034007010030280603400061c040480603400014187010030940e01808001c6600c0247c06034007010030940201800015c0001003008062d40b60100317c06034000e1c0400cb101800014187000030840d0001805980400c370082303400701003095c30180d001cb0010030180001418701003708020180d001d2b00c020180d000167
  | 7, 1, 10 => 0xd96028020180d001dc601003008060340b701003009c50180d001c0400c02018000146872780400c0603400061c046f0030180d0001870000400c950340006180400c02085c4034007168030080e0180d081c0465c03008060000576600400c020180d001c0400c0211806000057010020180d00069041cbc010d900806034007168040082103400041cb00103b00806000057
  | 7, 1, 11 => 0x1200806034001c989e00c3300806034007010120180d000184b1d92010030082103400701003018000801819dc0400c06034005141871680300806034002e1cb02f003008060340070101200806034001a5c000106b0180d00018616804048020840d001c0400c020388c03400701006034000612c041c0400c060344802c1870111900c0628c0d001c000100303400160186
  | 7, 1, 12 => 0x10030082108c0d02dc04464710180d0001871000400c0603400061c5a010030082100005700c02018a303400059c0400c2517c060345e70103b0080603400061c0413c020180d0001876c80400c020180d02dc4000c020180d0007270105f0082103400041c0400c06035c70001874ac0400c0603400061c0446403094060340b70006400c06034001cd8030080623c0d080167
  | 7, 1, 13 => 0x317c060345e059803008060340024416700c0203806034ca001c0400c020180d001c870101217c020840d001c0400c020180d02d2f71c0020180d0001634dc00010020840d02c1060100301800014184b1c9e100030380603400700004074020840d001800010030180d1212c60000400c060345e24586646403008060340070107100c060340b061c0400c0201848000527
  | 7, 1, 14 => 0x10020180001418041c4000c0e0180d0001872c00400c0201887001c0001012008210340b60119000c020840d001c046c4030082116c00732c0400c2501808001c000480e0180d00018600c25008060340b059c040c4020180d0009070115f17c020180d001c040080603487000107000662bc020180d00180400c020180b014387010030180d0012a061c0400c020840d02c187
  | 7, 1, 15 => 0x102517c0603400041c0400c020180d001cb7100041ac0201800015c0400c0628c0d0001877280400c022300d001c0400c0603400060fa70117400c440180d001d2b0100201800014107010030188f03420061c045bc030080602c057168030180d00018059c04048020180d21c0070100317c0208400015c0400dc9008210340071000400c020840d02dc000103b00806000056
  | 7, 2, 0 => 0x400c020180d12d800010030080603413600c850080623c0d001c0400c25038210340070117400c0208400015c041e825008060340074ac040480201800015c04464030080623c2070000400c020840b01580473003008060340070103b0080623c0d001d89010030080621c0070100300806034a5001c040480201800014187010020180d000100d1c400100201800014107
  | 7, 2, 1 => 0x1003094060340b061c5c00c020840d000167011bc00806034004bdc0400c250180d02d4570101200806034000d1c0400c020180d001cd7100040480201800015c001000303806000056010120945f0180d001da100c020180d000167010030180d00018245c0436025008060340070bc030080603400061c4200c5f008060340070000400c02034004d19671980300806034007
  | 7, 2, 2 => 0x8060340017810059c00360020180d000166100030380623c0d001c0465c0300806034dd761c0400c020840d02dc00198020180d0001060119000c250180d001c002c003008212e4006010030180d02000061ccb0100300806035017010030080600005741c0317c060340006016700c0a0080603400015c0400c0273c0600005701003094020180d375dce0100300806034007
  | 7, 2, 3 => 0x11745bc020840d001c0400c060340006082700066048020180d001803028020180d0001f75d0030180d00018059c0400c0201800014347000030180d02c1805980400c2517c06000057168030095b0180d001c040ec020180d02000701003008067440d001c0400c440180d0001671700400c0203400161c6600c020180d000187010020188f00005041c030080603400058b87
  | 7, 2, 4 => 0x10030080603448245c04094020180d07c107011a100c0603400061c040d8020180d00005701003008060340b755c0400c020180d001d4701003008060340074dc0400c0208400014167011d200c020840d001c04048020188f0000571006600c020180d001c12008060340017816716804008060340b041c000bc03008060000561700400c0203422001c0400d9600806034007
  | 7, 2, 5 => 0x10020180800005041c5c011b100c02034007010030088d03400061c0400c020840d00073701003008210340037dc001980300806000056100030380603408001c040180d0001819c107010030080603400325d1900c25028060340071700400c2103400061cdc010030080600005716804048020180d02dc2f00c020188f034007010030940208408001c040941d00806000057
  | 7, 2, 6 => 0x105f008060340b041c0400c0603551000187010030080623c20061c040745f00806034007010030180d000182e1c040180d0005e0601070000436006034000618046dc030080603400701012094020180d07dc03008b30840d00016700c060340008018059c001c0020180d000166000040080623c20041803008060005e0141676480400c020180d02dc0400d9600806228007
  | 7, 2, 7 => 0x10020180d0000b151c0400c020180d001d6701003144020180d001c0400c022cc0d0005870000400ca70180d0018030082103400160167010032000203400061c040ec020180d000b8700004048020188f08185a010030080602c057010120080602000015c0400c026380600005701003008210240d001ccb00c020180d000167010120180d0001819dc0400c0628c0d020007
  | 7, 2, 8 => 0x111900c2501855001c03008060340b05834775c0400c020840d001c5a0102d0080603400700c020180d001ac059c0300821034220001670000400c290840d00182f00c020180d02000701003094020181f015c040485f008060340b7011a100c020180d309d8719803008060340071000400c020188f081c000101d008060340b6010120180d0005e061c0400c02038210340b7
  | 7, 2, 9 => 0x400c060005206180400c0e018a303400701003008060340014dc0400c250180d00073701003009ad0840d001c0400c0203422000587190120080603400061c0400c060005e0141870100317c0603448061cb0168030180d00018700c020180d000c2059c0400cc000806000207010020180d000b4041c0464003008060340b7000045d0020193000180400c0600005060677
  | 7, 2, 10 => 0x309406020000598cb010030180d0001870101200806034002d1c36094020180d00016700c0603400060161c9c0400c020180d000c47010370082103400041db100c020840d0001672c05a0ec020180d001c0400c020180d001d870100309406020001a1c0001003200020000560100317c020180b015c0300806034480001670119700c2501808001c0400cb30840d000187
  | 7, 2, 11 => 0x38c0400c0203400161c0409402018000801072c0040082103400041c0400c020188f28c007010036345f0180d001c0400c21034001601870117400c020180d07dd89010030080603400700c0256c0603400059d8901003008060342076c47d00c020840d001c04008060348a000107010020180d00010241c03008066ac0d00016701003094022300d001c041ac020180d000907
  | 7, 2, 12 => 0x100300806034002a9c0400c210342200018701003008063500d001c000113c008060000562c00317c02018b9001d9c1080300806034007010120dc020840d001c0400c25038060340b701003008a701800015c046c4030080d0005870117400c020180b015d87010030080623c207010032000223c0d001ccb0103b0080603400700c250280603400061c044640300821034207
  | 7, 2, 13 => 0x2c00400c440180d001c0400c2500806035017000b000c02018b902d80400c06034003081871c4030080603400059c6600c02038060340072780418c020180d001c0404825008060002072c004048020840d001c0001003008062d4006000030088c03400059804048020180d228007010120080603400241c0000c0e0180d00090600c020180d76400059c0400c0201875000057
  | 7, 2, 14 => 0x119700dad0180d001c5a00c25008060343577680400c020180d001c030180d00018058d37010630080603400061c0400c0201800014907011b100c2103400061ccb1000303806034007010020840d00005041c00010020840d000546010030180d12000061c0400c256b406034007010030dc0208400015c0400c06034480801877180400c020180d001d6f00c020840d000167
  | 7, 2, 15 => 0x10120082103400015c0400c020180b014167010030080603400771c5a00c021180603435700c020184100005059c045bc030080d0005870100356c0603400061c0400ddb0080603400701003008060341f059c045d16f008060340b701003019ab03400061cb00100300821000057010020180d00038041c00438020180d000166010032000203408001c120080e0180d0000b7
  | 7, 3, 0 => 0x1196074020180d001c64010020180d000107010030080600005589c400100356c060340072780400c020840d001c0400c25008060200b70000400c8c034000619dd010030080603400700c7e0080603400059c04048020180d0003870100311006034002a9c040ec0256c06034007000360180d0001805980400cb10080600038701003008953540d001c0400c0a00821034007
  | 7, 3, 1 => 0x116f00c2103400061dae010020180d00010700004008210342004180001063008060000560100300806035e0001c000106b0082103400600c0a0080603400179c0400c020180d001df700c020180d00016779c0400c020851d0340070000400c0628c0019d80400c020180d02c737010030080e0188f081c04464030180d000687010030082108c0d081c04684030080623c207
  | 7, 3, 2 => 0x1003018a303448001c0400c020180d0004a70000400c0208427001804790030180d00018701003008060340078dc2f00c020180d001ac701003094020b00d001c03008060340b2d016701003019e203400061c64010030840d000187010030082103420061c640101200806034007011740080603400741cb000c0603400060167010030940201930001de1010030180d000187
  | 7, 3, 3 => 0x1900400c0201800015c0400d96008060341f70100300806035e5001c0400c060000506073732c043a8020180d001c0300806034001a0167010030082c034001a1c400100300821034207010030180d0017e061d9700c020180d000167010030184100005061c030940a0180d02000700c021180603400059dae010120080603400700004048020840d08180418c020188f034007
  | 7, 3, 4 => 0x11eb00c020180d001dae01003008060000570000400c02084200158002b80300806034006010037a8020180d02dc0400c020840d0012a70103000c020180d001c0400cde008060345e700c060340001418059c04008067a40d000107010440080603400041c0400c067a00d000187010360080603400179c00168030180d0d4186011e700c020180d001c04798030180d000187
  | 7, 3, 5 => 0x10030940603400061c047b40300806034007010030180d02cb4061c0400c250180d0014570107100c0628c0d001c0404802019e9034007010630080603408001c040484400806034007464030080600005059c000780300806034006100030080e0840d001c0400c020180d001ec72780400c460180d001c0000c0a008060341f6000120080e0840d00180400c026b4060340b7
  | 7, 3, 6 => 0xc06034000612c059df001003008210340070119700c0603400061c40010030094d0340070100320002034003a1c000100300821034416010030082128c0d001c047bc030080d000587010031180603400061cb0010020180d02c107010030080602dee015cb00103b0180d0001871680418c0603400061c5a00c02018000152a700c020180d00069059c5a00c020840d000167
  | 7, 3, 7 => 0x10030082103400245c047c403008060340b72c004048020180d02dc400100311806034007010030086103400061c0417c020180d00054701003018b900005061c0400c25008060351e700c85094020180d001c0400c4400806000057010033000201800015c5a010030080d000587010030180d000181a1c040ec250080603400761c0400c020840d081c0400c02084280340b7
  | 7, 3, 8 => 0x111900c0600005061c04008060340b01410700004008060340b1518043600300806000057000120940e0180d001804074020180d0000570100300806034007cdd6f00c020180d02c16700c5f0082103400059d87168030080600005701003094020840d02dc047c80300806034007008060340006010059c00010030dc23034006168040080603420041c6400c020180d000907
  | 7, 3, 9 => 0x11f500c020180d001c0400c5f0080d0005876f0030080600005059c047d0030080603400700c250080603400249c0000c020840d02c166010030180d00069061cb0010030080602c057048020180d00018059c0400c02018b502d4571680400c2103400061c04094020180001410716804048020180d081cb001003008060341f71680300806034350d1c4000c2503806034007
  | 7, 3, 10 => 0x25c03094020180d001c000080600005040166011f800c020840d001c0404825008060000570106b17c020180d001c0400c020180d514b470100300806000056f9c0300806034870001670100300806035f7001c0400c020180d001f670000400c021840001580400c0a008060340b7010030180d5b800061c04048020180d02c0575d0030082103400059c030940a00806020007
  | 7, 3, 11 => 0x10030080e0840d081c040080603400080547010037e4020840d001c04684030082103400700c020180001418059c0300806034007401670117400c0203400161c0400d7a0082103400700c0273c0603400059c0400c020180d0019b7010033780201800015c045d003008950340071680400c0201820015c0400c5f0842303400701003008066680d001c9e01003008060340b7
  | 7, 3, 12 => 0x100317c06000050e1c020188f034000401670116f00c060340b061c0400c5f0840d000187000120080600005059804094020180d0003d7010020180d32800041d2b00c0201800014167011f200c440180d001c000106b008060340b6000040ec06034000618000104f0180d0001860106b00806034ca001c0400c250180d00091765c9700c020180d001c2f00c2500806034007
  | 7, 3, 13 => 0xc020180d0019d059c5a0100300806034417100040180d00018041d892c003008062e40070100300821034002e1c400106b0180d000187190030180d000181cdc030080603400058347100030080600005059cb001003008063280071900400c060340b061cb0168630080603400700c2517c0603400059c047e8030080600005701003448020840d001d970bc0300806034007
  | 7, 3, 14 => 0x485f0080e0180d001c043a82500806034007010030180d21c00061c0400c06034480612c7010030180d7ec00061c0400c06034080006870117400c2103400061d990100300806000057048020188f03400059c046f0030180001418719803094020180d001c00010030840d02c186168030080e01800015db0010d8008060340070101200806034ca001c0001003008061d4056
  | 7, 3, 15 => 0x111900c250180d07dc0400c020180d02d2a7010030180d00018741c0400dcf0180d000187010030080d00058059d190bc03008060000570100300806000057f1c0400c022540d0001670100300821034004d9c0400ce00080d00058700c020180d15400059c0001006000050601066b804210020180d001c40010120180d0001870941d0080603400059ccb0100356c06034007
  | 7, 4, 0 => 0x1003008067f80d001c04018a303400060107000040b4020180d00180400c06034000603471000400c0600005061c0400c020180d43c0070d8020180d0000b059c4000c02038060340b70100623c0d00018041cb0168030082103400700004048060000506192b0100301800014187000120080e0180d02d8030080623c00014167010037f4020180d001c020180d02000040167
  | 7, 4, 1 => 0x10120188f03400061c0400c02034001611c7010030080628c0d02dccb010030082103400701003094020188f081c6400c06034b9000187010030180d80000061c0300821034000587270002f00c06034000618045d00300821034c27010030180d0019d061c0400c0e0180d00068700dff0080603400059c5a00c020180d02c16701030094020180d001c120080603408000167
  | 7, 4, 2 => 0x10030180d15400061c6600c020180d000a1748c0400c0603400061c030180d0001819c167010250740603400061c030940a0082103400701003200250080d001c00010780080603400601012018a303400061c0400c250080628c00701003018000152a061c00010030082116c0060103000806034001a1c03094020180d07c167010030840d00018059c046c40329821034007
  | 7, 4, 3 => 0x10030180d00018809c0400c0623c000141870120100c020180d001c045d00317c060345e7000040c4020180d0018030180d0005e0601674940400c020180d001c040180d020000601070006600c060340006180400c02018a3000687000030080623c2005980400c020840d001ac701003008060340b245c5c010030dc0203400700c020180800005059c120080e0180d000207
  | 7, 4, 4 => 0x1686400c020180d001c00010030080d00088600c020840d0001634dc0400d8d00806000057011960080603400041c5a010030180d02c187010120180d02000061c0400c020840d1200073580400c022540d001d870100301800014187010030080629400015c045bc030940602000701003018a300005061c00048020842803400600c5f008060340b059c0400c7c37802034007
  | 7, 4, 5 => 0x400c8d034000618044640309406000207268030080603400061c042a4020180d000187190042a40603400061c0400c0256c2103400701003094060341f061c0400c0201808000687010030180d00018699c0300806034002ec16700c250080603400129c0001003094210200066b80400c2501808001c0400c02298210340075d003008060340b059cb00101500806034007
  | 7, 4, 6 => 0x100317c060345e059c0400c250180d001ac761cbc00c020180d001c0400c020180001472700c0a0080603400061c00010030188f080186010030091f0180d001c0468403008060340b700036008210340005985c010ac00821034007010030180800005061c041e85f0080603400701012658020180d001c0300806034002d01676b85a00c020180d001c0400c020852e034007
  | 7, 4, 7 => 0xc020180d22800059c03008060340005890701003008ad03400015c041c403008210340070000400c800340006180400c5f0180d02c18700c370082103400059c0400c020180d001b572c00300806034000d1c66010af0080603400700003008060340028980000c020180d000a160bc030080603400675c5c01003008210340b700c7e0180d0001634dc030080600005058b87
  | 7, 4, 8 => 0x119c00c0201800015c045d0030180d02c187010030cc0201800015c5a00cc00080603400701003008210340080dc0400c370080d0005870bc030080603455001cb01680300806034bb7010030940603448001c4e008060340005872701174360020180d001c0400c020840d0003c700c250080600020059cb000c020840d00016701003008060340b2e1c0400d9600806000057
  | 7, 4, 9 => 0x64048060340006180400c2556c06034007010030082103400341c0418c02118060340072c00400c0203400161c040941d0180d02000700003028020180001580400c0e018000141872c00400c022540d001c040d8020180d0001878100400c020180d001c045d00300806034dd701063094020180d001c0400c89008460340070111900c06034000e1c0400c06034002ec187
  | 7, 4, 10 => 0xc020840d00005059c03028020188f03400701003008210a00d081e0701003008210340076e80400c020180d001c0400c02018007b805701003008218180d001c0400c21034000609b78140400c020180d001c40190030180d0001870100300806104000e1c0400c9c0840d000187010030dc2108c0d001c00010030180d000536010020180d00005151c0400c06034002d0187
  | 7, 4, 11 => 0x11f100c020180d001c000100329c06000056198040080603400041c0400c022cc210340b700004074020180d07d80400c060348a0001870107100c250180d001c0400c0603400060907010036585f0180d179c0400c020180d00209700c020180d00038059cb016803008060340b7010030dc2103400061c0001015008060340060100300a080840d001c042c4020180d000107
  | 7, 4, 12 => 0x100317c330180d179ccb01003008060340b7011747e8020180d001c00010030180d000aa6010122c4020180d001c0400c020180d0020a7010030080d00005161d89010020180d00010700c020180d02c161c9c5a0100309406020007000040d8020180001580400d4a20002034007010d80080603400059c0400c25018000801872c00400c2103400061cbc00c0203806034007
  | 7, 4, 13 => 0x10360080623c0d001c0400c020840d00068762404048020180d001c0465c030082103400700c25028020180d02dc6400c020180d00016701003008460840d001c6601012008060340070106b0080603400015cb00103b008210340071680418c020840d001c0300806034b9000b87010030180d02c18059c046700317c060345e701003094020840d081c0400c5f00806035457
  | 7, 4, 14 => 0x7d00c020840d0018040180d12000060107010020188f02000041c0400c21034000141870111900c440180d001c00010630180d000186010030080603400831c0400c2500821088007010030082182c0d001dae00c020180d00016700003008210342005980400c020840d0017372c00400c0201800015c0400c020180d02dac700c0a0080603408001c0400c02018b5001457
  | 7, 4, 15 => 0x2b91900c020180d001c00010032c406000386010030940e0180d07de0d010030080603400701003008060344802dd8901003008060000572780400c020180d001c00010030080d080586010020180002c05041c0400c06034000e018700c020180d00079059c660100300806000057100030380603400241c4000c0e0180d0000b7010030945f01808001d670100300806034007
  | 7, 5, 0 => 0x10030095b0180d02dc04048020180002c0570120f00c020180d001c045d00309406020007010360080603408001c3617c020180d0001670000400c250180802d8046587a00806034007010120180d12000061c04048020188f020007000031f80603400059803008060340b058d370000400c022cc22001804008068380d0001070111900c0208400015c046c403008210340b7
  | 7, 5, 1 => 0x1003094020240d001c9e00c020380603400700036008060340b05980000c020180d0d43460100300806035c7001c0400c02018d200005701003840020180d001cb00100317c060345e701003094460180d001c040480201a0e03400700c02019e903400059c03110020180d0001671900400c0603400061c040941d008060200070000400806034002f98120080e0180d000057
  | 7, 5, 2 => 0x10020840d00018041d670100311006034007464030180d00018059c041c403008060340b70000400c02034000e980400c2500861034007360030080603400059c04464710080603400701003018a30001819dc045d0030088c034007010030184800005061dae010030180d0001870000400c210342006180418c020180d21c007010020842303400041c2f00c020180d0000b7
  | 7, 5, 3 => 0x100040082103400041c0400d28008610340070111900c2501800015c0418c020180d000347100041ac020840d001c0400c060340b7b81874ac030080e0180d001cb000c020180d02c1672780457c020180d001c2500806034000401676d80400c0603400061c040480208423034007010020180001438041c0400c06034001e4187010030180d84400061c000103b00821034006
  | 7, 5, 4 => 0xc0201a1303400059c0400c067a40d000187010031100603400061c0400c0602000060677010033000603400061c0400c020180d0021270d8020180d00020059c12094020180d0001676c80400c0201800015c0400c25018080001670101200806000050e1c0300821034000589972c05a00c0201887001c00010440180d00010601003094020180807dc04048020840d000187
  | 7, 5, 5 => 0x61c5a00c0603400061c0400c02018a303400700004048440180d00180001002084000141060100300806034003e9c00138020180d0001668500400c0201800015c0400c02019e000005710004048020840d001c00100030382103400601003008060000577dc030095b0180d2e40070107100c0600005061d2b00c020180d000b87168030080603420059c0400c0208423000057
  | 7, 5, 6 => 0x10020848f03400041c000101200821000056010250180d00018041c04464030084c0340070100300821034004ddc0400806000051e41072c004360020180d001c0309402018000141677e8030080603400059ccb00c0a00806034007010030940e01800081c04360030180d000187010030082100005061c400100311006034007010030088c03400059c03008060340b014167
  | 7, 5, 7 => 0x2c0040ec020180d02dc000bc03008210340060101200806000051e5c5a01063008060340b70121700c022540d001c00010031840d0001860100370c0201800015c0001003110060000560100300821034000d1c4001003008210000570121600c020180d001c0400c2517c21034007010030080603400855c0400c020180d0009172c00400c060340b061c0400c0615c0d000187
  | 7, 5, 8 => 0x10033780603400061c5a010030180d0801870116f00806034004bdc0400c02084000152a701003008060340b1a1c04860030080600005700006034000601005998717003008210340071680300806034001c9c0465c03008060340b7010120082123c0d001c045bc710180d00018701003008460180d02dc04048250180d0001870105f008060345e041c0400c800080d0000b7
  | 7, 5, 9 => 0x400806034001bd8047e8030180d000187010020840d02000041c0400c020180d0021970100320002034000e9d870100311006034007000120180d0001805980400c060340b0141871800400c020840d001c040485f008060345e70100303806034000e1c040941d0082103400700c020180d32800059c040080603400178547010036582501808001c047ac0300806000057
  | 7, 5, 10 => 0x10120082103408001d99010030180d0001870100301800014181a1d87010030082100005701003111540180d001c5a00c0e0180d0001870111900c020180b015c0400c020188f0003870005c00c020a00d00180001003008211040560111900c020180d07dcb000c020180d02dee7000030940a018080019b01980300806034007100030180d00018059c0400c2501800014187
  | 7, 5, 11 => 0x4642f00c0603400061c040ec5f00806034007010030180d000f9061c5a01002018000141070100300806034002e1c0400c25008210341f701003008068680d02dc000bc03094060340060000400c7c0080d00180400c250080600069700003018000141805980400c5f0180d0001872c0030180d2e400061c04008060340019c1070100317c020185e015c5c0100300821034207
  | 7, 5, 12 => 0x10020180d02c18041c00168360080603400600c0628c0d00018059c04074020180d000187010020180d02d45041c5c00c0203821034007010030080603400691c0486c030080603400700c8517c020180d001c0400c25008060344b701003094020180d04dc030188f034000601670000400c020340020580400c210340006067701012008060340019dc0400c06034ca000187
  | 7, 5, 13 => 0x780400c020180d001cb0010030940602000762404274020180d001d920100300806000057010030080615c00061c0400c0a008060341f701003008060340b5c9c0400c06120001481870100300806034131a1c04874030080603400701003018001a405061c0400c0201a1c034007010250180d02000041cae0100300806034007000040ec020180d02d85a0101200806000057
  | 7, 5, 14 => 0x48020380603400179c0400c022cc21034207000041c0020180d0018045d003008210340b70100317c020180d121cb0168030080603420701003518020180d02dc04048250180d0200070105f0080600005041c04048020180d02c1871000317c0e0180d001c40010020180d02c1070000400c02018411e580400c4403806034007100041ac020180d02dc04048020180d02d457
  | 7, 5, 15 => 0x10030080602d45015c0400c020180d07c1870101217c0201800015c0400c250080621c00732c0400c020180d001c00010020180b01410610004048020180d02dc0010003038060340b60100317c0628c0d001c000101d008060000562c00400c022300d001c4000c0e0180d328007010030080e08400015c00010020180d07c10600c060340800018059c000100300806000526
  | 7, 6, 0 => 0x10030945f0180d02dc040080623c0d02c1071000400c020180d07dc00010120080602c0560119000c0201800015c03658020180d0001671680400c0201841015c04074020188f0340070bc0317c020180d001c0400c022cc2108800700004048020180d07da1e0100300806034007010030082103420161c0400c020180d54c007010030080602c05061c0400c800080d524007
  | 7, 6, 1 => 0x10120080623c0d02dc0400cc000806020007100030380603400081cb000c02018b90001870002f00c020180d02d8b00100300806035017670030080603400059c0400c0287c06034007464030080603400289c36008060340001416700c0a00806034001a1c0400c020180d02c347010030082103400241c40010030080602c057010036340603400061d9700c0a00806034007
  | 7, 6, 2 => 0x101d0080603408001c0400c250380600005701036094020180d001c0400c060340006072701025074020180d02dc046c4030082103420738c0400c020840d001c0400c020180d120007010030080603448081c0400c020180b0152a7010020180008005041c00010030080607c05600c020180d00016325c0400c020840d02c1670100300a200180d001c0400c7c20002034007
  | 7, 6, 3 => 0x6245a00c020180d0d5c040080603441000107010036580603400061c0409402018080001070000400ca60840d0018047c8d8008060340070000418c020840d001803008060340005a2271997400c020180d001c04008060340802c107010030095b0180d001c0400c0203400160df7010030940201855001c046416f00806034007010120080600020015c0400c068840d000187
  | 7, 6, 4 => 0x10120940201808001c04670030180d000187010030cc0603400061c04048020180d0200b761c0400c020180b015c4001031008060340070117400c024c40d001c0400c020840d00038700c020180001416699c0400c020180d7640070009a00c0603400061800010a90180d0001860bc030080603400081d8701003008060341f70119700c0201855001c000100301808000686
  | 7, 6, 5 => 0x10030180d0001834dc0400c8017c0203400701003008060340b655c0400c060340b060677010030180d001ee061c032c4020180d0001671900400c020840d001c0300806034001c8d377840400c020180d001c0400c2103400060737011745bc0201800015cae00c020180d001ac700d96214020180d001c0400e2300806000057000030280603400061804048020180d104007
  | 7, 6, 6 => 0x10031f8020180d001c0479803008060340070107100806034006b1c00010360180d000186464030082103400059c0400c02034b90005870000400c800080d02d80400c020180001473701003890020180d001d8900c020180d000167008060340002c10059c045d0030080623c207198030080603400059dae010030082103400701003008062d40d02dc047900300806034007
  | 7, 6, 7 => 0x10030080e0180b015cb00100300821034bb70122800c022300d001c0400cfd17c020340070111900c0203400161c0400c02038060341f72f0040080603400041d3a5d003008060340070111900c022540d001c00010030088e00005600c020180d89c00059c12008060340002c1678980400c020180d001c0400c02019e803400700c02018d403400059c0400e2500806034007
  | 7, 6, 8 => 0x100300a292540d001c03008060000b014167010032000203400081c030940a17c060340072f004048020180d001c5a01063008060342070100353c020180d001c03008060340007c1670104f00c0603400061c0400c21034b900018700c060344800018059c030080623c08000167010032c40603400061c0400c060340014c1871680400c890080d001c0400cc000821034007
  | 7, 6, 9 => 0x32c04074020180d001c0400c0623ca30001876240400c0603400061c0400c37008210340b700c0201a0e03400059c0400c020180d000687010060340002c18041d87168030082103400700c020180d0012c059c002c0030080621c00617003008210a00d001c66010030180d0001876702f00c020180d001c0400c020188f08016701003008460180d001c0400c0211806034207
  | 7, 6, 10 => 0x122a00c020180d001c0400c0208400014d070940a074020180d001c04048060340002c18701003094020188a001d890103b008060340072c00400c020840d02dc0400c7c00821034007010250082103400041d1900c250180d0001670111900c06000050e1c0400c020180d02c907010020180d000c6041c00010030082c03400601003009ad01800015c04464030840d000187
  | 7, 6, 11 => 0x106317c020180d001cb0010020180001410701012094020840d001c047bc03008210340070100300806034008b5c040ec020180d0000571c4030180d00018059c04048020180d000c67010038b0020180d001c0400c020180d0022b7010020180d00018151c030082108c0d000167010030086149c0d001cb000c02018b9000b870940a2ac020180d001cbc0100300806000057
  | 7, 6, 12 => 0x10030091d03400161d921680300806034007010030180002c05061c0400c0208c0d00058700c020180001438059c030082103400060167010030180d0001f061c0400c251100603400701003009780840d001c0400cde00821034007010030188f02000061c0001003008ad000056010b10080600005041c0400c020842800005700c020180d0012f059c000082103400040166
  | 7, 6, 13 => 0x10122c40201800015c0400c068380d0001870102d00c020180d001c00010020340016010600012008210340005989e010020180d00010700c020180d00016129c045bc026b4060340070000400895034000418cb01003008060341f7278041ac020180d001cb001012008060000570100300a2e0840d001c0400c0603400060e570000418c020180d02d80400c020840d0017f7
  | 7, 6, 14 => 0x100030380603400015d6f00c020180001416700c25028020180d07de3101003008060340070000311006034000598048c00300806034007000040941d0180800180400c020180d02c387010030080d00058061c0400d960080623c207100030082103400059c0400c2500821000057010030089503400061c0400c0208c0d088007010030080603400285c0400c020180d0022f7
  | 7, 6, 15 => 0x2c0040080603400391c0400c022540d0013476640400c020840d001c000100300821034b460000404802034001618041ac020180d00018727804048020180d001db2010030180d000187168030080e0840d001c0400806034005141070d8020180d0005e059c00010120089503400607803094020180d001c0400c2500806000387010038c80201800015c000100201800014546
  | 7, 7, 0 => 0x40840d000180418040080623c0d0005471900400c020180d02dccb2c003008062e40070780300806034001a1c044640317c060345e74ac040080603400041c0464003094060200070100300806034008cdc0400c020180d00172700003008210000505980400c060340b060737010030842303400061c40010030080d0005871000400c022540d001c640100603400060107
  | 7, 7, 1 => 0x1003518020180d001e34010030080603400700c020180001479059c0400cc8008060340071700400c290840d001c64010120180d0001874642f00c020840d001c0400c0236821034007000042b0020840d0018040c403008060340072c06600c020180d001c04048020180d00145701003008060340b12dc0400c0a008060000571900300806034001cdc0400c06034000612f7
  | 7, 7, 2 => 0x400c02018203198cb01003008063280074ac04048020180d001c030082123c0d0001670000400c020000516189e010030080600005700c250180d00018059c40010020180d000be70100301a3503400061d8700c020180d0003470012b00c02018004a980400ce1008060340070000400c02254000159ae01003008060340b7010030180001438061c0400c2537806034007
  | 7, 7, 3 => 0x116f00c0600005061c0400dc30180d0001871000400c2103400061c0400c021840d000817000041ac020180001591900c020180d02c16700003008062e4002e1a3601003008210340070000400c250180807d800010120840d0001860100300806034484b1c0400c020180d1789170000400c250082108180400d96008060200070bc030080603400015c045d00300821034207
  | 7, 7, 4 => 0x5a010020180d0004d7048020380603400061c0479c030180d0001871900400c0600005061c0400c0223c0d0005870100309402018001e5c0317c020180d178167010030080600145015c0000c0211c0d000166
  | 8, 0, 0 => 0x40941d008060340071000400c020188f0340080000400c02018000152a701003094020180d0005e80000400c020840d00016761c0400c020180d00018800004048020188f034007010030080628c0d000188000000bc0300806034006010030080623c0d0001880000400c020180d0003470004001003008060000570000400c2517c06034007000040080623c0d0001070000001012008060000560012b0100300806000057
  | 8, 0, 1 => 0x2c00400c020180d0000b861c0400c020188f0340080000400c25008060341f71000400c020180d020008168045d003008060340080005a01003008060340b700004048020180d0200070018701003008060000570100300806034080001880000400c020188f0000571680400c5f008060340080000300806034001781672c00400c020180d000bb80000400806034080001070000019803008060340060000400c020180d154007
  | 8, 0, 2 => 0x2c0045bc0300806034008011a100c020188f0340080000400c020180d000b470000400c0203806000057000045d003008060340b761c0400c020180d0200080117400c5f008060340080000001003200020340060111900c020180d001ac80000400c5f008060340b70000400c0603400178187010030080e0180d00018800000010030080623c2060000400c02018080000570000400c06034000606770119c5bc0300806034008
  | 8, 0, 3 => 0x100300806034480001880000400c020180d0003870000400c020840d000057010030080e0180d0200080116f00c020180d00005832c4001003008060340080000400c020180d02c1670000400c2500806000207010030080603400014388000b001003008210340070117400c020180d0002080000400c020180d2280070000400c020180d0009070100317c020180d0001680000400c3700821034007010030080e0188f034008
  | 8, 0, 4 => 0x400c020180d02dee72c05a01003008060340080011900c020180d0001670107100c020180d000188011974640300806034008001ae01003008060340070000001003008210342066c8045bc03008060340080111900c25008060340080119c00c5f008060340080006401003008060340070100317c33008060340080000400c0603400060737010036585f0080603400801003094020180d2e4008010030080603400080168
  | 8, 0, 5 => 0x10030086103400601003094020180d0001882c0045d00300806034008000b001003008060340b700004094020180d00010700004464030180d0001870000436003008060340070018716803008060340072c00400c5f008060340081680400c020180d000058010030940a008060340080000400c06034b90001870000400c02019e90340070000400c44008060340070000400cc0008060340076245a0100300806034008
  | 8, 0, 6 => 0x5a00c02038060340070004000c020180d0001670000400c2500806000057000047e803008060340070117400c020180d0000582c00400c020180d00020800000048020180d0001660000400c020180d02c0576c85a01003008060340080000300806034000601670000400cde008060340070005a01003008060342071000400c25008060340080000000806034000401660100317c020180d000058000040482500806034007
  | 8, 0, 7 => 0x117400c020180d0012f801003094020180d0200080111900c020180d15400800040010030180d00018701003008060340001416800000010120180d000186000030080623c0d0001670000400c020180d328007001190bc03008060340070111900c020180d0019d861c0400c25008060340080000001006034000601060000000c0201800014166000b000c020180d2e400701003094020188f034008001990100300806034007
  | 8, 0, 8 => 0x624b0010030080603400832c0400c25008060340080000000c0a008060340060000400c0e0180d0001870000467003008060340070000400d96008060340070000400c0201a210340070000400c020180d0007270000400c06034080001870000400d8d0080603400700187010030180d0001870100309402038060340080000400c0628c0d0001870000400c0623c0d000187000030080603408000167000000100301800014186
  | 8, 0, 9 => 0x1000400c020180d0000b800004048020180d0000b700004464030082103400701003008060340002c18800189010030080603400701003008060340017816800004008060340002c1070006601003008060340070000400c020840d2e40070000400cb1008060340070000001036008060340060117400c020180d0005e80000400c020180d000d372c00400c020180d000058648045d003008060340080111900c020180d0000b8
  | 8, 0, 10 => 0x1003094020180d0006880000400c020180d0012f70119700c250080603400800000010020840d000106000041c4030180d0001871900400c020180d0001880000400c020842303400761c0400c020180d0000b80116f00c020180d000188001b201003008060340070000446403094060340070000400c0201a0e0340070000400c020180002c0570000400c06034480001870000400c020188f0200071000400c020180d000908
  | 8, 0, 11 => 0x117400c026b4060340086640446403008060340080116f00c020188f034008000000100300821000056648b001003008060340080100317c020180d2e4008000045bc03008060000570000400dc30080603400700000010031100603400600040010030082103400700000010120082103400616804464030080603400800003094020180d0001670000400c0201800014387100045bc03008060340080000400c020840d000187
  | 8, 0, 12 => 0x6b80400c020180d0200081680400c020180d0001880005a010020180d0001070116f00c020180d0200080000000c06034000601662785a01003008060340080000400c5f008060345e70018701003008210340070000446403008060340b70000400c020848f0340070000400c250180d000187010030080e0180d0000b80000400c02018000147972c00400c020180d0005e80111900c5f008060340080000400c020180d2e40b7
  | 8, 0, 13 => 0x400c020180d02d457000040485f0080603400766440010030080603400800000010020180d02c1060000400c02038210340070100317c020180d0001880005a01003008060000570000417c020180d0001070000400c020180d000677011a15bc03008060340080019201003008060340072780400c5f008060340081005a01003008060340080111900c020180d0002080005a01012008060340070000400c020840d020007
  | 8, 0, 14 => 0x100317c020188f03400801003008060340008018800000010030080602c0560000400806034000801070000001003008060341f6100045d003008060340080000400c5f008060000570004001003008060340b71000400c020180d3280080000001012008060340b60000464003008060340070117400c020180d0001880000400c250180d0200071680400c020188f0340081000400c5f008060340080000400c020180d02c187
  | 8, 0, 15 => 0x100317c020180d0200080000400c02018000800570018701003008060340b7000030080603400059a670100317c020180d000918000002c003008062e40060117400c020188f0340080000400c020188f0340b71000400c020180d00020801003008060340006016861c0400c5f0080603400800004048020180d0002070119c46403008060340080000400c2503806034007000045d003008060000571680400c020180d020008
  | 8, 1, 0 => 0x400c02018000d4057011a15d003008060340080000400c02038060340b701003094020180d0000b80100317c02038060340080000400c020180d4c00072c0044640300806034008010030080623c0d00016861c0400c020180d0002080000400c020180d1040070000400c25008060200070117400c020180d0200080100300806034000d41880000400c020180d0200b70000400c0201800014167000045d16f00806034007
  | 8, 1, 1 => 0x400c020180d000c67100b00100300806034008000b001012008060340070000400c060340002c1870116f00c25008060340082c00400c020180d0001880000400c0208428034007000b0010020180d000107010030080e0180d000208000bc010030080603400701003658020188f0340080000400c026b40603400701003008060340800016800003008060340002c1670111900c020180d0000580000400c02019b4034007
  | 8, 1, 2 => 0x10030080d0005860009e0100300806034007000046f003008060340070000001003008950340062c00400c020188f0340080117400c020180d000c281000400c020180d00005800004048020180d0000570000400cb1008060000570000000c020840d000166000b0010030080600005701003008060340001418800004008060340001410700000010020180d0005460016f00c020180d0001670000400c2500821034007
  | 8, 1, 3 => 0x400c020188f0342070005a00c020180d0001670004000c02038060340071680400c02118060340080000004802038060340061680400c250080603400861c0400c020180d0000582c00400c020180d02000800000010030840d0001860012b010030080603400700064010030180d0001876240400c020188f0340080000400c020180d001457000045bc030180d0001870100300806034000152a80100300806034000612c8
  | 8, 1, 4 => 0x32cb0010030080603400801003094020180d0002080017400c020180d0001670000000c020180d02c1660005a010030180d000187011975d003008060340080000317c020180d000167010030080e0180d0000580117400c25008060340080000400c25008060340b7000000100317c060345e60000400c020180d0009170111900c020180d0005e82c00400c020180d000b88010030945f008060340080000400c02018a3034007
  | 8, 1, 5 => 0x1680400c020180d0003481000400c020180d0005e800004048020180d0005e7000045d0030180d00018700000010030180d02c1860100300806034001781880000400c020180d000b8700004008060340017810700000010d8008060340061680400c020180d21c0080000300806034000801670100300806034000606780000400c5f0180d00018701003094020180d0001680005c0100300821034007000046840300806034007
  | 8, 1, 6 => 0x400c020180d1200070000400c020180d001ac70000400c020840d08800761c0400c020180d0005e8000030940a008060340070000400c020840d0005870000400c0603400060167000cb01003008060340070000300806034000587270100365825008060340080000400c022cc210340070000400c06034000801870000400c0201800178057000b016803008060340072c00400c0256c0603400801003094020180d000358
  | 8, 1, 7 => 0x1003094020180d000058000b000c020180d000167000045bc0300821034007010030080e0180d0005e8000041c4030080603400701003008060340006073800000010030088c0340060119000c020180d0200082c00400c2500806034008000000d8020180d0001660000400c0256c060340070000400c02019ab034007000000100309406020006000030080603400058d370000400c06034000d4187000046c40300821034007
  | 8, 1, 8 => 0x1000446403008060340080000400c020180d0006870000465c03008060340070000400c02118060340070111900c020180d0001880100317c020180d228008000b00103b008060340070005a01063008060340070000400c020180d02cb47000b0010030180d0001870100300806034b900018801003094020180d0001f80000300806034000141670000016803008060343561000400c020180d000d780000400c0201841000057
  | 8, 1, 9 => 0x400106b00806034007000045bc03008060340b70000400c5f0082103400727840010030080603400800004008060340006010701003008060340002c1680116f00c5f008060340080111900c020188f0340080000400c06034000612c70000400c020180d0006970005a0100300821034007000044640300806000057168045bc03008060340080000400c06034000141870117400c020180d0000b80000400c02018b9000057
  | 8, 1, 10 => 0x400c02018000141870000400c020180d001d070000400c0273c060340070000001002018000141060004001012008060340070000010003038060340060000400c020180d21c007000045d003008210340071000400c020180d000188000046f003008060000570000001003008210340b60111900c020180d02000800004048020180d00018700040010020180d000107
  | 9, 0, 0 => 0x4008060340004180446403008060340070100300806034b9001c0400c020180d0005e7010030080603400015cb001003008060340070100300806034000d5c0400c020180d000167010030080603400081c045d003008060340070000400c020180d02d80400c5f008060340071680400c020180d001c0001003008210340060116f00c020180d001c0400c020180d0000b7
  | 9, 0, 1 => 0x10030180d00018600003008060340005980400c2500806034007010030080e0180d001c0400c020180d02000761c0400c020180d001c0400c020188f0340070000400c0201800015840010030080603400700004048020180d00180400c020180d000187
  | 10, 0, 0 => 0x100300806034006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00fe001fea8ff3c38e6078f83c0776c80ee4ab77fffff8000aa00fff001fffc0003c03f87f80ffc0f8b8719f034783f312464617331
  | 0, 1 => 0xfff00800e40077c03f80000aa00f88937f11b548bdde4a7c39d51d033b6e6e7a333be23fd8000aa00f88eb19103ec83c02487c00d500
  | 0, 2 => 0x886d60f18ab88000007fff55fffff001fffc0377e224d83b980ddfff49991e5ccf7ffc0000000000f3348f9079cc38003ff8000ffff
  | 0, 3 => 0xf884919101cc83fffff8039aa1df88001ff180003c0001e4065102fbb2599f6167b3c0fa9e406fb02fcc4906e789b383fc07807f003f
  | 0, 4 => 0xf88937910344803f0561bf904fdf88ff7ff1bff8bffe4e7c79d53df00ea19003ec03e220c6440d120ffceb991e7ecf7e200464405120
  | 0, 5 => 0xffffe00002a803ffc066479513dfff001fffc133b3df8e6079f83dfff00191e544f7ff3ae1b86aec2f00fe19003ec03ff3ae0000aa00
  | 0, 6 => 0xffcff9ffe7fff7ffc007fff55fffcc49000008800000001b9e04cefccff00002a803c0ff99b86aec2fff001fffc00ffffc027fff001d
  | 0, 7 => 0xffe0003ec03fffa80000aa00000ff60003ff8800c0180060002fff001f118000003c019f8705c3000ffe0002bb38001b003802ac0
  | 0, 8 => 0xcf0e3991e7e4f7c03f86400fb00f00fe7fe03ff0be23fc7fc0ffe0fff01000000003ffffc0000aa00fff6d99fe5eff7fffffff80ffc0
  | 0, 9 => 0xfff011fffc00c7ffc007fff55c0000ffe0003ecc7ff3ae6479fb3c000b666e1a3308000007fc655e2fff00000e40003ffd27e47f733f
  | 0, 10 => 0xfcc937f19f54cc3fc078039001df88921f11b5400003ff8000aa00fff01f91fd44ffe2005e4465122f88ff79103ec80003ff8000aadd
  | 0, 11 => 0xfccff1ff87ffc7c012064007300fff001fffd578bfffffe479fb3df88831f11b4483fffffe461fb31fcc5d1ff85dfc400c519b8604c2
  | 0, 12 => 0x880160118008bfffffe440fb20000ffe0003ec83fffff807faa3ffff00191840003ff3ae6440fb20ffceb981e3e8f3fffffe400fb00
  | 0, 13 => 0xfee0002bb7ffe3ae6478fb3cfff001fffc0038c2c519f8605c2fff001fe000003ffc007fff04ff0ff6de0ffcabfc1dc020039001d
  | 0, 14 => 0x30f1c66e181b0bc03f87f86ffc2fff6d99185ecc7e2004644051200ff01e00000000000007f8055c0fff01ffffc00ffffc007fff5522
  | 0, 15 => 0xffe0002a8ffc03f87fc6ffe2fffeb80002a803ff3fe6479fb3d07714e6efc137ff30007fe7000004448000848847ffc0464405120
  | 1, 0 => 0xf8893791034483e224de446d122fccff60002a803ffc007c000000f77fe80002a8003fc04007f00310031467e1c170ffc3fe6078fa3c
  | 1, 1 => 0xfccdb7f19fdccf3d3ae6079fa3dcfce3981e7e0f7fe38e6478f93cfff001fffc137fe224c7c40d520ff0ff991e3ecf001c719b8706c3
  | 1, 2 => 0xfffff60002a800000007fff55e2ff0eb991e3ecf3ffffc6440fb20fff011fffd44c41dc027fff55ff03300e0078003800000007f003f
  | 1, 3 => 0xf88ff19103ec83fffffffe1fff1fff001f19c0003fffafe47ffb3f0fc01801e400f7fffff8061aa3100000191e544f7ffc007fff04c2
  | 1, 4 => 0xf00fe00e02ab03c03a87f80fb00fcc6d19f85efc7ffffc0000aa00fff93ff1ff54fc000007fff55c00000006efc137fffc007f8055c0
  | 1, 5 => 0xfff00191000003fffff8000aa3fcf7ef981e3e8f3ffc0064790000f88000000000001dc03803f001ffff00001fc00033cf8e6078f83c
  | 1, 6 => 0xffffff9186a8c43fdb603f92afdf88b77ff1b77880024998068402ffcfbff1fffcfc3fc57807f04fff77fe9fee7ff77ffffffc46ff22
  | 1, 7 => 0xfff01ff1fd44fc003ff8000ffc0f00fa1fe03fc03fffffe400fb00fcc4919101cc83fffff8018aa0cf88936000200000000003b900dd
  | 1, 8 => 0xffe0003fc000cc92039808cc033b6e006220300cedb98068c02fff01000000003f3004646151200001466e18130be23fdfc46ff22
  | 1, 9 => 0xffce3991e7e0f7f3d25e4677333000001ff9d57cfff3ff8000aa00ffffffff1bff8be224dfc00d500000001ff8557c7e23fdffc0ffe0
  | 1, 10 => 0xfcc4919001cc03fffffe478fb3cff0eb80002a803e224dffc6d5e2000001f119548bffdb600002a00fff00001fc00fc1d1a200392a1d
  | 1, 11 => 0x1406e001303f33fc6461fb31fcc4919185cc83fffff8380aac0fffeb80002a803e23edfc46ff22fff00190000003ffc047fff5120
  | 1, 12 => 0xf88fff9103ec83ffc007fff04c00cc016019c00cc003ff8000ff22fffffe6e1abb0bffc0000610000f88ff7f11bfc8bc0ff9ff86ffc2
  | 1, 13 => 0xfff001fffd44f40ce8a1b9e880cfff00191fc0003c0ff98000aa00f88937ff1b578bffc007fc60000ff0ff991e3ecf3f012460607230
  | 1, 14 => 0xffe0003ecf7f300464615131f88b77f11b74883fc078079003df00fe60002a803ffc067fff003df8b157ff19578bf33fdfc67ff33
  | 1, 15 => 0xff0f3981e3e0f00ced99b9e8cc2ffcff981e3e8f3ff38e6479f93df88937ff1b57883fc0780610031fcc490018488c4003fb8000ffce
  | 2, 0 => 0xf88011fffd57ffffc007fff00ccf88001ff19578bc0c007f860000f88017f1194488000007fff513dfcc4919101cc801dd220039221d
  | 2, 1 => 0xfcc4919fe5cff7ffc007fff5131fffffe01e6a8f7f3d75e4617331fff001fffc00773c3de6078f83cf00fe1fe03ec03fffbe6479fb3d
  | 2, 2 => 0xfffffe0002a877f31b464617b310ff01e6ffc13fc03c019b8704c30ff01ff1fd54ffff3fe0000aa00cf7ef981e7e8f7e220de446d122
  | 2, 3 => 0xf00fe19003ec001dedb9bbf8cdff8b977ff1b57880004198060402fffffe0002bb0be225dffc6d5e2ffffe1ffffff03ff3ae6079fa3d
  | 2, 4 => 0xf00ea18003e8001dda203b92a1dfffffe007aa83be22ddfc46dde2fffffe011aa88bffc0003b900dd000ffe0003ffc7ffc007fff55f1
  | 2, 5 => 0x6c80000ab77c03a80000aa00fffff991e7ecf03300400610031fffffe0ee6ab741ddb200002a00f88ff79103ec83ff3fe7ff8fffc
  | 2, 6 => 0x30400e0003003fc579bff04ff000ff60003ffcc03c519b8704c3fffeb991e7ecf7ff3ac6479fb20ffce3991e7e4f3e20047c465120
  | 2, 7 => 0xff8ff991e3ecf3ffc027fff00ddfcc597f19ddccfffc0003b90000fff009fffc00fffffffe461fb20fff009fffc00300c2da1b988ccc
  | 2, 8 => 0xcc011fffd57ffc03f9ff86ffc2000b606e023303f31266461733d0336c80e60ab30002499b9e84cefcc49191e5ccf40c2da0018880c
  | 2, 9 => 0xf88ff1ff1bff83ffc0000210000ffceb991e3ecf3ffc0400610031fff001f1fc0003fe3fffc7eff3ef8093181034080c0c719f8607c2
  | 2, 10 => 0xcf0ef981e3e8f3ffc007fff5500077fe86ee6bb77e23fc0000aa00fcc6d99185eff7ffc0000460000f88017f118008bfe3fe6078fa3c
  | 2, 11 => 0xfff001ff840000003ff8000ffe20ff01801fc00f7c03f87c00ff00f00fe1f003fc03ffc007fff00ffcf0e3981e3e0f41ddb200392a1d
  | 2, 12 => 0xffffffff03ff83e225dfc46d5e2fcc5d79185dfcffffff8000aa0effceb991e3ecf01ddb200212a11033b6e6e1a330bffff86440fb00
  | 2, 13 => 0xfff491fffdccc7f3125e4677333ffffbe0002a803c03f9ff86ffc23081067e1c170c00c019b8604c2000ffe0003fccff31247fe777f3
  | 2, 14 => 0xf88ff00002a803e23ac6040fa20fffff80002a803ffe4dffffd522003146000000000ce499b9e8402fcf497ff9ddfcc1dc038039001f
  | 2, 15 => 0x6e18130bf300464610031cf0e3981e7e0f7ffc007fff5533ffffff9187ecc7e23fc7fc0ffe0fffef981e3e8f3ff3ef8000aa00
  | 3, 0 => 0xfffffffffea800000007f9e55cefff0006e180003fdffe6078fa3cfff0000e000003ffc001b9e04ce000001fffd57c7ffc007fff00c0
  | 3, 1 => 0xfccff1f187fcc7c01b07f802ac0f88ff7fe03ff03e224dfc7fd53f0006c00000a803ff3ae6400fb00fffffff19ffccc0ced81b9e8cc0
  | 3, 2 => 0xfffff7ffffff8bf33fdffe7fff3033b6e6e023303ff3effc7eff3effffe19187ec03fffffffffff22000b6000023303ffe487fffd500
  | 3, 3 => 0xfff831ffff4483fffefffffff3ffcc4819185cc03ffffc7ffffff10ff01601fc008bfff6ffc7ff73fffffffffffff03fffff9b80aec0
  | 3, 4 => 0xfff00ffffc00380000064615131fffffff003fc001ddb203802ac0ffffffff9fffcc0cc03807f003ffffdb7ffffdccfe236dffc6f722
  | 3, 5 => 0xffcfbff11bfc8bffffffc00ff00f00921fe035400000078000003ff00da1f003dc03ffffffffffff1f88936011a0088000000000003f
  | 3, 6 => 0xfff927fffe100bfffffe47ffb3f0ff01e0118008bf336dfc46f722fffffffffffc03ffffffffffb31fffeb9ffffecf7ffffffffffb20
  | 3, 7 => 0xffcfbf91e7ecf4111b003a12ad1fff937ffff4483ffdb27fff2addfff93e00020003fffffffffaa3fff8ff9ffe3fff3f324c7fe1d520
  | 3, 8 => 0xfff49e01fc88fffffff9806ae02f00fe1fe03ec03ff3a86479fb00fccff1fe03ff03c03fa7f80ffddfffffff11bec83c03f87f80ff00
  | 3, 9 => 0xf00481fe01cc03ffffffc46ff0000000000e40077ffff87fffff0000000000000377fffffe478fb3cffcff9fe03ff00000001bff04ff
  | 3, 10 => 0xffffffffffecf4000020000001d000b600002200000090038008c00000000000133bfffa87ffffb00f88937ff7b57b8002db80008cce
  | 3, 11 => 0x776c00ee4ab00000007c005500fffffffe03fc00001b000002ac0f00fe1fee7ff77ffffffffffb00fcc491ff85dfc40cc039b9e04ce
  | 3, 12 => 0xfff49ffffdccffffe4fffffd53ffcc49f9185ccffffc05ffff00220000000e600333ffe4ffc46d522fffffff1fffcffc01b067807bc0
  | 3, 13 => 0xfff147fffc13080cedb80008800ffffe1ffffec003fc0783ff00fffff6c1fffcab03ccffbff80ffc0fccdb1f187dcc7ffe4f807f803f
  | 3, 14 => 0xfcc49191fdccfc00092000008ccfffdb1ffffdcc7ffe4dffffd50000000e0000003bffffc7fffffe0fffb61fffe3303fffffe440fb20
  | 3, 15 => 0xf00fe1ff87ffc7eee4ffc5ed52efccff1f103fc801dd2003b92211fff49e00008803ffd207fff7300ffcfffffffffffffffe7ffffffd
  | 4, 0 => 0xfffffff1fffcffff3ae6440fb20ffffffffffff8bffffffc40ff20000146000013082200580000000fff931ffff5483c024800008000
  | 4, 1 => 0xfff93791874483e236dfc46f722fffffff11bfc881dc02007f003fffc83191e744800000003ff00ff0ff6de01fcabffc03e87c00ff00
  | 4, 2 => 0xfffeb9ffffecf3ffe4dff80d5000006de0000abfffffff8021aa11f88937f19f54cc000001b8004c0fff49f9185ccc7f33fdffc6ffe2
  | 4, 3 => 0xf00fe1f003fc03fffff8000aaddfffdb7ffffdc8be224ffc46d53ffffda1ffffdc03eeedffc46dd220000000078003bffd207fff2211
  | 4, 4 => 0xfcc491f19ddccffffffff80fb00fccdb1ff87dcc7f33fdffe1fff1f44fe1fe87ff44000007c675533fccdb79187ccc7c03687f80f700
  | 4, 5 => 0xe000303ff3ee7c79ff3d0ff01e6ffc13ffc03f87f9effce0770080ee40377ffffdfffffff3ff8fbff1fbfcfbfff8e7ffff93c
  | 4, 6 => 0x3ffffffff9fffdfccdb600028803fffffffffff3303300800600033ddffa7f80ffc0fffffff187fcc7ffff87c46ff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf66fc04928009b3c38ee97afcbe5666c09ec4ef67fffff92040000ffffc5fffc0003d9bf07fb1ffd989287b292b10995112024a13351
  | 0, 1 => 0xffffc448100003d9bf012000000a9993f613b109a802405800c400abbb7f6d7b32bbfffff92040000df4ebbb7effffe802405800c400
  | 0, 2 => 0x5ff6fe9ffceffc000006dfbffffffffc5fffcef66a664fb5b53bd95444809284cd47ffff1120400005dd4be93bccddc0000e8000ffff
  | 0, 3 => 0x5444809284cd47fffff92040000ffffc5fffc00002640f804e00260222400c4022235b7a16db5ffd9544481256b32b82640f804e0026
  | 0, 4 => 0xa9993f613b1098a485e924a0026fffffffffffffe802405800c400d64e81b6c7ff662420ec84ac426df4ebbb7effffc0000000000000
  | 0, 5 => 0xffffc4481000000000000000000ffffc5ffff32bb3c38ee97afcbeffffc5ffffffff7d3ae80000000f66fc1fec7ff677d3ae80000000
  | 0, 6 => 0xff6ffbffefffffffff17fffffff5444800000000000000495accaef66fc048000003dbff112040000ffffc5fffc009bffff17fff0000
  | 0, 7 => 0x3a0000cd47ffff11204000000003a0003fffc0240100040000ffffc569380000024010485034100003a000332b9599b027b13bd9
  | 0, 8 => 0xcf0e3bb7efffffd9bf036a13351f66fc1fec7ff67d9bf07fb1ffd9ffffc448100003ffff1120400005666c09ec4ef67fffffffb5ffd9
  | 0, 9 => 0xffffc5fffc0003ffff17fffffd900003a0000cd477d3aeedfbffffabbb7f6d7b32b8000006dfbffffffffc4481000017752fa4ef3377
  | 0, 10 => 0xa9993f613b10982640f80040000a99905613b10000000e8000000009903e013800982640f804e0026fffffeda94cd440000e80003bd9
  | 0, 11 => 0xf66fc1fec7ff655112024a13351ffffc5fffffffffffffffffffffa9993f613b109bfffffb6a533517465c0da84cd4482c5112040000
  | 0, 12 => 0x9903e0138009bfffff9204000000003a00000003fffff924e0026ffffc4da9400037d3aeedfbffffdf4ebba5ebf2fbfffffffb5ffd9
  | 0, 13 => 0x3a0003ffff7d3aeedfbffffffffc5fffc009882c5112040000ffffc5fed40003ffff17fffccae5ff6fe9ffceffc0000000000000
  | 0, 14 => 0x30f1c448100003d9bf07fb1ffd95666c09a84cd440000024a1335109903e00100000000006db1ffd9fffffffffc009bffff17fffc426
  | 0, 15 => 0x3a0000009bd9bf07ffbfffffffffe48100003fdbfefffbffff20b14448100003ffff17fff00005444809284cd47ffff112040000
  | 1, 0 => 0xa9993e40100002a664f904e0026fffffe48100003ffff15a040000f66fc04800000026401004e000020b1445a140d07fdbfefb7afcbe
  | 1, 1 => 0xfdddbff3bfdddf7d3aeedfbffffcf0e3ba5ebf2fb3c38ee97afcbeffffc5fffffffe802405800c400ff6ffbffeffffcc3c7116850341
  | 1, 2 => 0xfffffe48100000000006dfbffffdf4ebbb7efffffffff112040000ffffc5fffc0000000006dfbffff09903e0138009800000004a0026
  | 1, 3 => 0xf66fc048000003fffffffb5ffd9ffffc5fbbc00037f7afedffffff09003a0128009bfffff92040000000001b7efffffffff17fff0000
  | 1, 4 => 0xf66fc0dec4ef67d9bf07fb1ffd95666c09ec4ef67ffff112040000a9993f613b1098000006dfbffd9000001b7efffffffff17fb5ffd9
  | 1, 5 => 0xffffc448100003fffff92040026df6efbadebf2fbffff17fff0000ffffc4481000002640f804e0026ffffc4493800033c38ee97afcbe
  | 1, 6 => 0xfffffeda940001599b027b13bd9abbb7f6d7b32baa664fd84ec426ffdfbff7fffffc2640f804e0026f66fc1fec7ff67fffffda4ec426
  | 1, 7 => 0xa9993f613800980000e8000ffd9f66fc1fec7ff67fffffb6a5335154448000000003fffff92040000a9993e401000000000025b13bd9
  | 1, 8 => 0x3a000310000889003100888abbb7f6d7b32baaeedfda4ec426ffffc4481000015112024a1000020b14448100003fffffda4ec426
  | 1, 9 => 0xdf4ebbb7eff2f95352124a53351000001b7effffffffff92040000fffffffffffffea664fd804c400000001b6c7ff67fffffffb5ffd9
  | 1, 10 => 0x5444809284cd47fffffffffffffdf4eba00000002a664ffdffffff000001212b1099599b002000000ffffc449380099591a025b13bd9
  | 1, 11 => 0x20214048000003d9bf036a133515444809284cd47fffffb7b53bd9fffffe48100003ff7effdffffffffffc4da940003ffff17fff0000
  | 1, 12 => 0x3a00000003ffff17fffcc8809903e013800980000e8000c426fffffe48100003ffff112040000fffffffbbfdddfdbff17fb5ffd9
  | 1, 13 => 0xffffc5fffffffeaeedfdb5eccaeffffc4dbbc0003dbff112040000a9993f657b32bbffff17fff0000ff6ffbedebf2f95112020203010
  | 1, 14 => 0x3a0003fffc0000000000000abbb7f693b10982640f804e0026fffffe48100003fffffffff002620b14448100003ffffffeeff777
  | 1, 15 => 0xef0f3be5ebf2faaeedfdb5eccaeff6ffbedebf2fb3c38ee97afcbea9993f613b10982640f80040000544480000000000000e8000ffff
  | 2, 0 => 0x1b7efffffffff17fff0888ffffc5ffffffffdbff17fb50000a9993f61380098000006dfbffff5444809284cd455112024a13351
  | 2, 1 => 0x54448096c4ef67ffff17fff3351fffffe49380099d3d7136a53351ffffc5fffc0003bcbdefb7afcbef66fc1fec7ff677dbbeeffbffff
  | 2, 2 => 0xfffffe48100001599b026a1335109903e01380098024010004000009903f213b109bfdbfe92000000df6efbbfeffffe2660fc84ec426
  | 2, 3 => 0xf66fc048000002aeedfdb5eccaea9b97f693b10988244110040000fffffe48100002a6e5fda4ec426ffffc5ffffff677d3aee97afcbe
  | 2, 4 => 0xd64e81a4c3f261599b027b13bd9fffffe4938009aa664fd84eccaefffffe4938009bffff137b53bd900003a0003ff67ffff17fffffd9
  | 2, 5 => 0xef67593a000000000fffffffffffffc0000000000000fffffeded4ef65599b002000000fffffe48100003fdbfefffbffff
  | 2, 6 => 0x204008000000a6c5f924e002600003a0003fffc82c5112040000df4ebbb7efffff7d3aeedfbffffdf4ebbb7eff2faa6641584e0000
  | 2, 7 => 0xff6ffbedebf2fbffff17fff3bd974d584d294cd47ffff137b50000ffffc5fffc009bfffffb6a50000ffffc5fffc0002acadedb5accae
  | 2, 8 => 0x1b7effffffffffffffffffa22b416c4332215112024a133515666c09ec4ef66a664fd95eccae5444809284cd46acadedb5accae
  | 2, 9 => 0xffffc5ffffff67ffff136a50000df4ebbb7efffffffff112040000ffffc569380003ffffffb7efcbea9093b612b1098c3c7116850341
  | 2, 10 => 0xdf6efbadebf2fbffff17fffc400f66fc1fec7ff67d9bf0120000005444809284ef67ffff1124e0000a9993f6138009bfdbfefb7afcbe
  | 2, 11 => 0xffffc5fed400000000e8000ffff09903e0138009bd9bf07fb1ffd9f66fc168031003ffff17fff3bffcf0e3ba5ebf2f9599b027b13bd9
  | 2, 12 => 0xfffffffed7ff66a664fd84ec4265444809284cd47fffff92040026df4ebba5ebf2f9599b026a13351abbb7f6d7b32bbffff112040000
  | 2, 13 => 0xffffc5fffccd457752fa4ef3377fffffe48100003dbff17fb5ffd920910452140d04024010004000000003a0003dddd5112024a13351
  | 2, 14 => 0xffffc4481000037d3aee97afcbefffffe48100003fffffffffc42620b14448100002aeedfdb5ec42654d4849294cd440000e80000026
  | 2, 15 => 0x15112024a10000cf0e3ba5ebf2fbffff17ffff777fffffe48100003fdbfefffbffffdf6efbadebf2fbff7ef90040000
  | 3, 0 => 0xfffffffffc0000000006dfbffffffffc448100003fdbfefb7afcbeffffc4ded40003ffff15b5eccae000001b7efff67ffff17fff3bd9
  | 3, 1 => 0xf66fc1fa87dd47d9bf07fb13bd9fffffffed7ff66a664fd84ec4265666c0080000037d3aeedb1ffd9fffffffbbfdddeaeed15b5ecc88
  | 3, 2 => 0xfffffffffffffffffffffffffffabbb7f6c533223ff7eff97efcbeffffc4da94cd47fffffffffc42600000000033223ffff17fffc400
  | 3, 3 => 0xffffffffff109bfffffffffffff5444809284cd47ffff17fffffd909903e0138009bf776ffceff777ffffffffffff67fffffdb14cc88
  | 3, 4 => 0xfffffffffc00980000024a13351fffffffa97dd45599b027b13bd9fffffffffffffc2640f804e0026ffffffffffdddfffffffffff777
  | 3, 5 => 0xffdfbf613b109bfffffda04c400f66fc1fec710000000e80000026f44d81f287dd47fffffffffffd9a9993e413800980000000000026
  | 3, 6 => 0xffffffffff109bfffffb6ef337709903e0138009bf776fd84ec426ffffffffff1003fffffffff3351fffffffffffffffffffffff0000
  | 3, 7 => 0xffdfbff7fffffd599b027b13bd9fffffffffc0003ffff17fff3bd9a9993e40100003fffffffff0026ff6ffbffefffffd9bf07fb1c400
  | 3, 8 => 0x5dd4be0138009bfffffda4ec426f66fc1fec4cd477d3a06dfbffd9f66fc1fec7ff67d9bf07fb1ffd9ffffff69380003d9bf07fb1c400
  | 3, 9 => 0xf66fc1fec4cd47fffffda4ec40000000000000003ffff17fffc4000000000000ef67ffffffb7efcbeff6ffbfec7ff6400000495accae
  | 3, 10 => 0xfffffffffffffc0000000000000a22b40480000000889003100888000000000332bbffff17fffffd9a9993f657b32b80000e8000ccae
  | 3, 11 => 0x5666c09ec4ef64000004800c400fffffffed710000000000003bd9f66fc1fec7ff67fffffffff3351544481b6c7ff642640fc95eccae
  | 3, 12 => 0xfffffffffccddffffffffffc4265444ba9284cddffffffffff002600000004402222a664fd84ec426ffffff693b1099599b027b13bd9
  | 3, 13 => 0xffffc5fffc0002aeedf92040000ffffc5fffccd442640fa5ff3bffffffc5fffcef67fffffffb5ffd9f44d81f287dd46a664f904e0026
  | 3, 14 => 0x54448093accddc0000000000888ffffc5ffffdd47fffffffffc40000003a0000009bffff17fffffd9ffffc5ffff3223fffffda4ec426
  | 3, 15 => 0xf66fc1fec7ff66a664fd84ec426f66fc168031001599b027b133515dd4be00100003ffff17fff3351fffffffffffffffffffffffffff
  | 4, 0 => 0xffffffffffffff7d3aec84ac426fffffffffffffffffffda04c400000000000000002640f80040000ffffc5ffff10028024010000000
  | 4, 1 => 0xfffffeda940003f776ffceff777fffffffbbfdddc00000004a0026df4ebbb7ef10980000025fb3bff09903e0138efffd93e07db1ffd9
  | 4, 2 => 0xfffffffffffffffffffffb5c40000003a0000effffffffb6a53351a9993ff3bfdddc000004910cc885dd4be9294cd47fffffffffffff
  | 4, 3 => 0xf66fc1fa87dd47fffff92043bd9ffffffffffdddea664fd84ec426ffffc5ffffdd46aeedfda4ec4260000000128009bffff17fff3351
  | 4, 4 => 0x544481b3afdddffffffffb53351f66fc1fec7dd47fffffffb5ffd9f66fc1fec7ff64000006cebf777fdddbed294cd47d9bf07fb1f751
  | 4, 5 => 0x96c4ef67fd3eefdfbffff09903f257b32bbd9bf07ffbffff00000096c4ef67fffffffffffffffdfbff7ffffffffffffffffcbe
  | 4, 6 => 0x3ffffffffffffffdddbe40100003ffffffffff77700000000000003d9bf07fb1ffd9fffffffa97dd47ffff15a4ec400
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 567 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 567 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 567 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 567 then wireAt i else 0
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
  | 5 => 28
  | 6 => 1714
  | 7 => 3643
  | 8 => 852
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe49ad751e067d8c0dd1a5b1cdbe74a27c0d95b05b5a82bdcb32b5f94ab106746a22682d79f36a4057ce07e4d73f8537770a7b28d6389e42a5c63f4a24f8cd8b24cd75e004ba9d394377d550c364ed47628d7f3c024de99661ede97f309e0dbdb06f786ca0467430000df2f26007b4b3c
  | 6, 0 => 0x8f0d0a308b6f5e5088c4815088b9c370863ad990838a80b0822e6db0804e55f08007da207dde75407d7695207d03541076383fb07294c5e07198c070711348a06e4120e06df1bdc06c8a2e20694e74a066851880644bf33064333f505fcea2e05c7dff205ada71c05a01b610541dae10512e68e05041667049c840e047f2d000462e135042744a004216007041b54f603d201c103a64c4703900594034c3bf70306fda902ed76e0025a9b6e02537e1f0242b36f0206798801df7fda01b70fed01a466690169cc780167a345015216f8014ef8ac012acba00126fbe10120045100eb14c200e98bdb00d8e5c500ccee94006cf3dc005219b10047859e00236153
  | 6, 1 => 0x108d2ef01067322d103c2c9f10266b6f0fd9a1a20fb71aff0fb57c4d0f93597c0f92340d0f6d76840f67088f0f4b7f560f14b91e0f10a02a0eccb7400ea9e4e80e9fc0db0e7ae76c0e6235ef0e4cbf320e2de0d00e2a06ff0e2146200e1f5d0f0e01aedb0da969770d947c350d8687440d785d2a0d2a11440d0dc8ec0d0155ae0cf7765c0cebbba00cbedfb80cb13bb00c6e3f750c354a390c06e40b0bf576830be80e590bdb199f0b95c0c20b5c33ff0b4014f40b3d440e0ae5767e0abc30410aa011360a91a1b10a7f7b200a5a9dcf09d61b6709d5ab8409be2b3a09b767d009af3a5d098ef889096d333e0967f97a096185f409209a71091b5e6b09134cc8
  | 6, 2 => 0x193a73b3192755d619151d4818e3578118b71c4c1892feb3187f7397187deab01872e423184f26fd1837b361181e362d17e1af3c17ba9f9317b900e117ace86d178654da1765f31f175a1491174206ab171ddbd7171c74ba16ec8d4516b4b41316ab8c8d169a6bf316904f3f16597d2316579b5c15d9e3c3157d21671494cebd14887efa147b4687147009e5146e894813d4f773135fb893134399881338484213265151131b153c130cb00912e2b22b12a4d573126ba570126a8001124fc72b1242351f121d415511ef7e1e11d0d96d11cae8ec11bc82c911b2bef111aec9e1116923371161c7841110513d10fc66aa10bfca5310bf090910b922ff10b58a23
  | 6, 3 => 0x229571872293e2882285a59f2275ea9722508f16224f4a5422448b0c221fa88f221c5b1b2209a91121f1577721ee1b6b21bc5e922195a08c21542560214bc6a52120e92d20a99be1209341e6208a8efc202c88941fb2b34e1f9944341f8b04051f6f55d81f68c48d1f601c511f39906b1ef3aed21ee09f6b1ec1db811eae38ee1e75518f1e737ab11e5d01b71e50bf561e0248af1ddf4a2d1dca59811d65883f1d5b79221d4a39ee1d203c581cbfd39b1c9f3e8f1c8279a41c4eba051c47fbab1be6d6b51bbba3751b086a1c1add2a551aac0c6d1a97ec0a1a905df41a64c0851a28d8991a1a529f19d7a2dc19ad922c1983d881197e5ef6196ca7cb195c3283
  | 6, 4 => 0x2bfd54cf2bf9abf82bedc5d12bb6b2682ba9181b2b77b51c2b657b742affed782afc2a3f2af417682aeaee7d2ae18e582abde6b12a8d3c732a2e53372a2958892a0c930729cea7ef29a503c4298fc0a2295f47c12946a22928d42aad28aa193028a847bc2886c90e286575ba285367de27b5f9b32777d0f3275cee04270bac9e26eec65d26c3225026aba19226a1805b26926f57263e43bd25d6265025cdb8bd25abbe0d257be6d0255be6862532ea532528db0a24ebb84a24d5636d24a3cb7024822141247f22b2244f2f9d24268b892412110a23ba2363239d2063238ec9892353c5262353ba9522fdda5c22f092d422c3483722bc3e9b229d69d2229c9509
  | 6, 5 => 0x35955341358d181c34bd92e334b49b2d348687fd3483bda0345432703445deee3408359e33f5467333ca98a333bf6f823392c3bc338e7bf13383eca533641e9c3362427632fecf6832fc7e7c32c1257a323f5ddc3233660d3229d7023204226431b164a9319bf51e3156f6dc30f7aa1230d3574030bbb4ab30b17a1b30688ded3005cad12ff75b7e2fe2e0532fdad49c2fd7a63b2fd1c8e72fae1ef82f9ad2e52f5223272f293e442f28a87a2f21a2752ef46c092eee73662ede23de2ed6258d2ed1f7ec2ecf53042ec611c52eaac7592e891c602e72fc752e7048a52e2ecac82d6e42982d6588672cf97cf32cf5607b2c9599092c425a5a2c2d59f52c0719f8
  | 6, 6 => 0x3de0be6f3d6f0e783d66353d3d6089e83d5352743d482b173cfe0e333cf74d003cf33d923ce2c1c13ccc59643cc117773cacffe23cac4a073ca4775b3ca018123c880b353c69c2423c5e84bc3c5d338d3c479af73bf30c303bcc4b8e3bb28d163ba88e183b9850f93b81e8653b7a7d2d3b7415ff3b6f9b753b6884923b4822d73b0201683a9af2043a8811943a36eaa13a151ed13a08703b39ec9a3e39cae74639baa24d399e07e63925fe3a3910650538d0422438ce83ba38a6759d3827a0bb381aa4aa37f9807b37e8f4943795ded73776c27437745536374ff6ae374712233703b4ad36c6c910367f0fb3367be210364134b435ff710d35dd39db35bf1563
  | 6, 7 => 0x456b0500454834ec45235c1645232a8f4516ee5f4503f0ff44b2fa0c44b01374449079ed446c9038446389a44457196a444b582444290d3c43d6b92f43cfd02243bbb88d43aebfc6439b78cd4396c3e0436e84f94358d5ec43372fb8431ad6eb4319564e42e97f4e42db0dc54272e4f1425a1476424c52e1424b102242353a884232ef0e41c6388441a8ac3d417ecd76417c5d42417ae7e74179ccdf4167ae824133d041410f28464102d35140a630dc405483f140428af740410a5a4038d5dc3fef9ce33fec79283fbf712b3fb9c1a73fa6c9103f99636b3f854bd63f6057293f1fe7b43efbf0ad3efa70103ef14cd93ec89ba53ebf5c103eabcb533e95fe9e
  | 6, 8 => 0x507519d650672b98504084974fc046cf4fbaf8e64f942bb74f04573c4ecd1a174eb7b1364e9b922b4e875dd94e838fd64e7ee84f4e4f451d4e3c6b204defcf834d8edfa44d69dcfb4d5dfd504d3e8c9e4d37b91e4d35b9f34d2afbba4d1ff2134d0033a84c8acde64c7d06104c60aa314c48455a4bda3dc34b57023f4b3ab44c4b0b819b4b0b17e04ac1eb5a4ab321204aad35884a55063e49f837f949f579be49a4ba1c496b331649624401496169f748df0f4448d3e51748acc739486b30f54861f518486056664802432547c3702647a5c6084789a6fd478410d1475143a246daa0cd4688cade46870bba466a8462463121e045ff5bd845c4616d45c1cb42
  | 6, 9 => 0x596d1b5659539691594f9d41593d0b125931355c58ac932658a3698a588002f55814241057ee351557ea655657e0018357090ffe5652c9b15605ee6055df544f5597fd73558acbc4557e24d655747fe055267837552384655519af995513a0ec5506d59c54fa941254e7bb0754b8be01549d984f5483357b5446ba035431070a5430ea8c53ddb7595391b86c53753968535bc67c534d9323532cafce5306388652eaba905254311b5216040d51caace351a3b229519a178651985e7e517d8b9c517c944b5172b5c751719dda514f0122510c094b51056b6550f450e250e9b62c50e4481950be5cb150b372c750a1877b509d4e4450975dc3507c7e61507b3eb8
  | 6, 10 => 0x64c44f9d647296e563bebfda63a03fda63936a04635e23ba6349d23e6338a2ea62facecc62d8cb5d62ba083162b2a5c4628562b1628505e7627e40ba6251f3486234ccc861dd52b961d813c06173164061290975610fe37260d5834a60ae891c606856f160624f3c604f27d65ff2ebbb5fc20e2e5fa7130e5f7a8f235f5e70185f31f7cf5f179e2a5ef1ff3e5ecc03995e3df8dd5dba89105d900afd5d4b10455d1d342d5ccdf2275ca3fff25c86ba0f5c82c4ee5c7cf9a75c2e49325c2be2855c1eece45c0700345bfa05395bce51b95bacc28b5b8ebfbb5aadf26e5a691a725a2cc3f45a1af1ce5a1567d959f2b43d59ee734b59c9995d59c76cee599ca4ce
  | 6, 11 => 0x6e1e97fe6dd9e4066dce3ec56db79b2a6da99f5b6d9a93176d686cfc6d4c4df16d47fe956d1f5b016d1b04d16d0085086ce86a076cbad70c6cb14bab6bdf4b4a6bb6e4136b33735a6ad125e16acf96e26aba7bd46aaefc7d6a8f41ae6a758cf26a2cb56b6a1351986a10d72669eacd2869d154e669a5669b69904ec9694666f5693ad5ce68c1fa2f68c1f05d687a32fa686fcfa06865579f683af68c682bbc98680978ab680882ec67ea1ea167ae2a066778f39867546977673b05a466f3f9f466dfd5d566d15a9666ad06a566a01da06677849f664c100b664a7a62663ca8c666366fae661467a1660dcf2d65ba709865b98f7e656c7857653036f864dc5874
  | 6, 12 => 0x7830bf1a782415f177ab6bb5775e14297720ead2770eedf8770b4cae7701c61f76e2e1a776a7eb1276921e347685a23276791025762af63976239109758b6cc27586f6557580f3237564d4187540895774ee39e674c93bc0749deae2748cfa43747f43c9747725a774297a2b736c3eab72f9122672ea7e1b72d4aa7572cd5cc4729c6145726d3b177261413c725cfb40725082fc71cb974b71c71b6c71b67dcb71a8d4f071a6f7d5714400a0713103a371174ea4706fd1177040b8f070291b23702499e57020915d701232276fceca7b6fcd52b56fb2ab706f9fcc176f6a09046f2e2d7c6f0d190b6ed9c95b6eaf552a6ea8488b6e71bbce6e4d8bd16e37d089
  | 6, 13 => 0x802b40987fc55e3d7fbf407a7f6368507f5676647f2ae55b7f133d5e7f054ab37ef826717ee1d0987e8496d57e5dc07f7ded71687de26d157dde060f7dd1079b7da6eb497d945add7d8f1ee77d8b4f287d821d527d7f8f387d11a17a7cfa12237cc0f2277c8fabce7c8193487c810c2f7c73d1eb7c738cc37c6206d97c2cfebf7c06f5ba7bf653c87bea7d587bca830a7b98ce3b7b4b54ee7b3832d67b2af9937b27c8d97b1320bc7ab6d2f37ab303347a98c0657a6abb6b7a5fb4237a5d67a27a392a017a353b0d7a2688bf7a21c62f79ef43af79e9aa45795dee26795979bf79356a1278b5b08078a44247789507e1787fc80778593f17784c3d10783d200c
  | 6, 14 => 0x8a43389789f9db3b89f5a01189deb892897bf7f8894adca08934036e88e557b988c4acd08888e7a48842759a883ba60a87faf36c87e6567e87e0558b87d517c5877c630a8779fbe0875d8dfa8759faf8875579988746cd07872e69ef87191cef86f2338186d9bd7b8651ea6485ec42fc85cacc2c85c249c085b7a7b2859861bd856a29a6852ef1ec84fd96b784fccbd184d9857284b69fee84acbde3847cbeaf846e5a1f84689b4d83e077ff8390ac28837616078373aa1f834b42e8833bb76a82ddbc4b826338b782435b528228b27882254ac3821debac8213353a82102af5820a2d7681ea047c81910bb18136322281307eda80c1283c805659048038e4a0
  | 6, 15 => 0x96ddc53396534ff1964997ec9619dca795f1c86595b7d2cb95a662159577e7ad955e9e71955365b29505916294b37a4494b1da4d94abc926949aee1594240aa39405793f93f432e293d50124937c351b934b8bf09347c9399310c1cc92fd9fb492e319f0927cc259920df5c691e36ff091db2e509194019a917bf10291774a6690f7e00c90dbc101906e0add902d5b0c8fed9dec8fcefbb08fbe19e68fb7386f8fb21d498fa1088c8f8d39078f8ad1888f5956228f4064bd8f2f72398f2f69968f0b23fc8edd14538e7624f78e35a5dd8dccc3e38d7f36d78d1551f88d0e12bb8c8121748c810a2e8c4966168c0b847c8bd254678b7e7e938b53d3b78b3305c9
  | 6, 16 => 0xa1294789a10fbf7aa1045cc5a101419fa08ea8e4a047219ca03f8b17a02eab3ca02c40f09fd364a59fcbdfc19f9b8efd9f64b6dd9f5b6d509f56aaaf9f2ec4139f071d109ee9d86d9ed14ea29ec5ed839eb63d339e9f7e499e8e7e0b9e6e1c509e69a7589e41297f9dccd3d09d8eef8d9d5f2b019d4743a39d2fde669cdd57e49c86a0589c7f14889c7227e79c1e7ce59b67b3eb9b61d1599b56fdde9b1ce2779abfdc299a850c729a77817f9a439d749a0a879a9a07e4ad99f842c699d8a21899ba6a1e99b24a819956921499256a86990af57e98d9029e98d52a3298911b03985033a19845e133983d3654976b5180972b3f7f972a629797186d1096e098e7
  | 6, 17 => 0xac5a1945ac463922ac269518ac251fbdac15ccd3ab99d814ab47bbb1ab4015eaab2de287ab23f6dfab1a6cb2ab05a790ab03aecbaaf87f51aa2a748daa1f0deca9c20269a98c28c5a98398f3a96993e6a9560329a955eb3da91fb509a90f5829a8ee04eba8cb6b76a8c99fb6a831466da7e64a35a7c9cebba7b0e629a7a3c4cba78e6534a726a197a7076b63a6cf7ad9a6aaa0eba69cd671a69872bda6661967a60a83cca5f407d6a5f153c2a5ca04b2a5c5f9f0a5ac4aaca5738b9ba512ae92a4ffd495a4f182c7a4e0dc78a46bee4da3f9f809a3e24906a39a1810a37fcfb9a36ba67ba31bbbe2a2d1d891a29c64b7a1d7976ca16ce9b6a1605272a14b3ead
  | 6, 18 => 0xb52ca7ecb526162fb51c0cbeb4fd3cf9b4f821d3b4f221bdb4ba3ca0b49260c8b4868cb8b462927eb4543f6bb3ce383cb3589c11b3439a7eb33c7d06b3277b73b3136853b2f6302eb2eb5cb3b2b1414cb2a00218b29ee532b295deb5b1d0120cb1c586fdb17bf377b15ac357b14f1c60b13c9edfb0980c22b0819fd5b06e9943b055bb89b03ee8f2b0041179afee1e00afd73875afb86f67af854da3af7ea0c3af7880bfaf7802c3af16d433af02a982aef58ffaaef48215ae722408ae6d575aae667314ae23d874ae1f5e05ae033efaade9db15adda46ddadcd0e94adb7ec89ad84ee96ad81abe0ad4c093faca1b679ac9ab39cac7bc374ac71d88fac5be4e7
  | 6, 19 => 0xc0951f6cc08e30b6c068d010c05fca4bc035039ac021bcacbffcf3b1bf8eb4d8bf625b31bf47d025bebd2cbbbebb050ebe436800bdd60437bdb06d7cbdaad0dbbd7d04babd76d3abbd119d12bcf2b732bce537febcdcf3b6bcce8ffebcb3df96bc934f9cbc5b93bebc57c3ffbc2f0687bb6f543ebb6abbc0bb2bee7abb11636ebb018637bafdb843bae81dc7ba98a2b8ba246113ba17c9c5ba04a7adb9fc0c5fb9dd90f6b9dd77bfb98347cab97f780bb975f055b8d91b38b8cd9329b8cbf176b88aac22b853a286b841e606b839177ab7efbe9cb7e923a8b7db8071b7c55d0cb7c07274b7b72c71b7782417b70d083cb6eb0984b65a4c58b61bc521b5da9890
  | 6, 20 => 0xcb35d556cb242c4acaecfae6cad7f953cac283b2cab7d73dcab3d7e1caa0be67ca9df167ca90bbebca8c04abca7bf45cca60ff1dca58b31cca4b3dedca46d7f1ca446ee8c9b064c6c9ac6cdec9a40399c98bdb0dc9893235c9398b9cc8e7fd48c8a55b18c89d7b8fc8922a44c8790748c80fd327c7cef2d8c7c87273c776bf1ec6f3f95ec6a43d0fc6568818c64e8e22c5b8ecd4c56d96e2c52ddd54c52d6e65c4d21492c49c84c8c463bb14c4328b1bc41162abc4063764c3d48295c3c1d1d9c3a5fa49c366adedc356cafcc34e9aafc30b1e95c2fa08a0c2df91dac2d474bfc2a07a2ac2954aeec1bf8ab1c125c4ecc120879ac0e68023c0dfaa11c0dc9fcc
  | 6, 21 => 0xd49343bcd47724b1d46a1ad7d3741d2ed34f909bd32dd03bd2e64a1ad2c1702cd2a175fbd2864d18d2524aa6d22b0b99d1ddd35fd1c7dcb3d1bc92d8d1a89724d1a54776d179ef75d16fb7c8d1662fced1658bc5d159f698d148d45ad1085540d1078711d09a93b8d0654483d061f1fed0501900d0484447d0053619cfe16f01cf994254cf9142a8cf6fc594cf54d149cf210986cea1ffb3ce7c5296ce5504bfce2f3b1dce1dc8c9ce10291fce053d60cdf26ae1cd830333cd64509fcd394b11cd2389e1cd1cee91cd15e7faccec3d11ccbe01e8cca5bed8cc9a1a2dcc642701cc264d70cc16fa15cc11d790cbdadb09cbbc4123cb87a5f9cb728577cb5b9707
  | 6, 22 => 0xdfa0b94edf928ff9df1c4d41defd2283deddbc76ded30812deb80e2ddea4ce9ede3480bcde142aa0de028f63ddef91daddd6ec7eddbc9503dd82b20add4d4ba9dd0f55cddccea57adcba4405dc8903fcdc714de3dbd5380cdba5c180db969af4db53152fdb2c04c2daabef79da9f35ecda7af996da5cd4c4d9f65986d9d49600d995793fd9862ec0d94aa282d910124bd8ec8c0ad8e6a549d8c87725d8afbf3cd87adef8d83bcf6bd835bab9d82ff641d8286037d7f56e8fd7c685e2d7c3da68d7a2ada2d78489b0d75d8fdad708d53cd653a031d637c657d62b7bead5ff0acfd5ede292d5a4762ad5918e58d55d5e7ad51fc4c8d4ff01b7d4f8d4aad4b61f53
  | 6, 23 => 0xe94b03f4e93cf5f9e8f6e964e8af74c8e87b3f71e86def79e851231fe8297adce80a176fe79994eee796148de768da7ee74fed5ae707d935e6c47bbfe6af71f9e6964392e6527f1ce633e38be6067214e5f3166ee5bd2872e5b2addbe5a9227ae5a082d1e55a38fee51701ade5161fbde4e82a74e4bdc899e477a166e460b090e4268446e3e26edde3c8fcb0e3c76db1e3c0d86ae3bdf79ee35483dee3311f07e329e21ee3268361e3259c4ce319d0ffe2c92bb5e2790542e250bd77e24836b6e20c44cfe1989ce6e18d0093e13f61a7e11d910ae1051231e1014f7ae0f364d0e0b558c8e0418885e02451dde017b384e016cacddffef380dfdea742dfcf95f8
  | 6, 24 => 0xf2b852c7f2ab1960f28d05daf273b024f2618792f2606b23f24fb645f22ea55df22d40e1f221ca1bf20b8fe9f1ef585bf19c1916f186ff96f168aad2f162538cf13955faf1229710f1165b61f1028f45f0497921eff99ceeefca198eefbe2d73efa3d3ceef7f441eef4f2434ef431fbdef3b0e1aef259376eeb213ebee894bbfee738b75ee48ed56ee04d360ede7ff06edc2abadedba9929ed2150faed082539ed02e943ecfddb3fec78e6d3ec5ed828ec27a291ec269e66ec187e16ebfaf504ebd36ffaebcc8144eb9e1ad9eb87c0bceb865a11eb6f8599eb4f23deeb48384beb268e1ceabf1f4aeabc86e9ea40328fea2a9d4fe9f39f47e9dbd2e5e981b88e
  | 6, 25 => 0xfadc1e7cfa8e9893fa433b09fa373097fa1c3375fa114ba6f9c70b72f997bd61f9963cc4f9872b03f97d1b22f97145d3f9690d25f94acfaef93b88f1f9393ff2f8d3c07cf8aa5e9ff846f607f80adb2cf809d1b5f80590edf7fd2182f7f56088f7b17ebff79af572f75720f9f7340913f7314454f7125fdcf6c8de6af6c879d2f6aedf0ff68ce74bf6633cfdf64991f0f63c3822f6296e59f61649e1f6045146f602324cf5e3054af5a3940ff59ab872f5909ebbf5796a17f56b4b53f551e780f53b6bc1f536cb10f52b20adf524d58ef489b5b1f473c11ef45c0772f45bbd1ff4258d57f413f840f409828ef39db5cbf36b4bd9f36996e1f363ec2ef2cb481b
  | 6, 26 => 0xfff239c3ffbdd9b1ffb16e60ff9b950aff144998ff114ecdfeff5658fec51e4efec3e67afebabb61fea9addffea83884fe5001befe26c8bbfe26a140fe2195f3fe1444fcfdfbf995fdf9659afdf4a2a0fddfd530fdbd97bafd76da79fd71f5a8fd299058fd03f230fcfadf1bfce9979afcc34916fcae0856fc89b454fc7745b2fc6d314afc66a6d9fc4319b7fc34986ffc231ba2fbfc1191fb9b04d5fb8e698efb7f4ed8fb7e7db7fb6ed06dfb5fc473fb4e554cfb40180ffb3b3221faff5aa4fafb7b5efadddce1
  | 7, 0 => 0x4104b4c0406a80e0404f84603fe5f7803f28e3f03eaa8bf03e863b503b92f8603afd08103ad58cf0395147d03656ecf0346c6ec0322f1a10304d67002f9ec8602f5fddb02e42d5302d9ded002c57eb20297582002828f6e027dd2a40265ec62023c573102210919021dfac801e7700301dfe0b301c3b20001bf50c301be086c01b8a8df01ace79001a5ef4301a5002c019520ef018e690b0181477c01766d81016dcd9801608235015f4010015da23b014657c00129179e01271ba701189fc60118105d0115eb3900fda5aa00fc658000fb7f9100bcc88900af5a5c008025c00063460a004aa5ad003a955e002f48270025265100242408001c45a1001528ba
  | 7, 1 => 0x84aa398083591010825ce0e081475360810a577080df7c008028ac807e5086e07c8d1c207957a08078c515207690b4f07595e580758d0260750f5920749dc2007493bb1073325e0072330e406ee887a06e4120e06e0c14b06c6272f06afa0d90694c2350687df060682030e0674bcee0664609a0657c7600650b54406487f4b062bdb560626d8910614be9f060d74be0609d93005eb878605e0f05005d2cb9505b2eac5057fb0bc057823330573298d055450540544cdf60540afd105406a460532d23704fe307304fa6d9d04ec2fca04e70ca904e6013d04ddb57304da22f204d4175504bfe65604b1bc0e049fe5830499b2c1043d33b9043c1e4f04378c04
  | 7, 2 => 0xc9f1b370c7515ce0c6d08f20c5be1980c56f7340c5058ad0c4ef20b0c49c6420c3025590c2ff16d0c1f09b30c1de1fe0c11c00d0bf5a1020bd00f4f0bb355150bb25d320bac83940bab8a350ba8a9e60b77d3700b7770420b66943c0b5e54bb0b51b6a80b2284d00b0ddcf50afaed940aecc12a0ae8f16b0acc9fe20abbeaee0a61674a0a5db90d0a5a9dcf0a51d1c70a3643350a2df8fe0a2c4ac90a2c0fb60a2984140a2632930a200d4a0a0b71d40a0147c609ca1cde099aa7e7099238a4098a34cd097a53e00971ca1b096465950933d49e08eb11d108cacfa108c6990308c4ca8c08b89cc7089658ad0895d519088b9c37087d456408788030086df8bb
  | 7, 3 => 0x119a2057119997dc117d4039116cda6711428062113c00b6112ed0b1112d3dbb112b0575111d358110eed49110c9a57610c7913810c28d2b10ad2744109d794c109959ad10931f54104dd56b10391595101cf3100fef386f0fdf613e0f9f8c4e0f8f22d10f88aeee0f747f2a0f6c8fe30f4d61c20f4449ac0f232de10f1f5e220f08714d0efc0cc20ef2837c0eed89e40ec9762d0ebff0b50eabbbcd0e7b5b730e6bfd880e61175a0e5f28150e5b61820e5684bd0e4fbc360e4dee2b0e4468b30e41de8b0e3e77060e2bde830def0c1a0dea41370dcca99c0db6ae630d79fdd70d6a41550d52fdb80d4c96070d4180e80d16ec7b0d0b05da0cbb9b490cac17b7
  | 7, 4 => 0x175242cc1747ce40172babbb16ec8eb016e53d6716d5f15716c879a316c4ecbb16942b501682538b166975831656f99b1635ced6161b607615f6076a15d61f6415b8d2ee15b46e78159b56a61585b988156f272215653d6815613a2615554fd0151f94c714fbddd214f8f9e214bfde1314b7c4bd149a4ea114887efa147b4687146907d9145be6f1142e49d6141a49b21405c61e140370d213fda56313f1bd2713ec0a3313c54b9e13b98fff13ac2e7a1383ce79136abd3a136786d41357233a134ffb8f133bd655132b161a1311618912f53f0412e4a74a12d14cd912a8c8fb128628ed127d3d8e1255565b123727b51229b7271227f09d122391de119e2c7b
  | 7, 5 => 0x1bf4d3fb1bf4b44a1be597ef1bdb1f341bd07d241bb7adc21ba9074c1b9b06e31b96e8611b7bcb871b77905d1b67bfdb1b5aa7ce1b2d95681af8c3981af7fe711af7262a1af585161ae4f2fc1ad088991accccec1a76b50e1a63bf4d1a507ec01a47a0421a2448241a19dd231a0a201f1a0397ba19f1274919dee4d419d6e25419d3606619728323196c97d4196926bf1968ee0f194a9f68192f3fd619264f94191c880718fae06a18f4e10a18f4153718ca0ce518b4aa2b18b26e22189eabce188635af18828941185ae160184e84e31844b0bd182bf8cf182077a41804d3f117ebe64817e0543f17d900ce17be5b5217a611ad17a485a0178e4e9e17729a95
  | 7, 6 => 0x20b6d82820b14afe20a9da7420a37ff720a238c72090380e208cb324206d00e32056771b2051b98a204cfb9c20448ff32039d1b2201990e62014b8841ff8840e1ff253b41fd5f0941fcef5c61fcadddc1fc1b3651fbd0bc71fb9d1891f90ee121f904b671f8c9a121f7a48501f72fc451f2f304f1f1d1a3c1edbc3051ec8b1a91ec8714f1ec2001f1ea7e76f1e9a33da1e9742441e85d81f1e8569621e82e74f1e56cbc31df8bf6f1df5c4f81dc7c5df1daf8ff81d9fe8291d7fe65b1d4144f21d1ff9bc1d134ea11d0839f91cfe81b51ce26c131cdbe3ae1cd7f4cf1cbbd5c41ca1fc5c1c9385c61c92106b1c54452b1c1695531c166f5f1c0377111bf541bb
  | 7, 7 => 0x249ba4b62485e17f246f838b2457de7a244ffd9d243fc645243ddeef243a18c0242a74e02422aaa3241a19e72412110a23efb98523e95a4623e4b78223dff6a623bebf2123bd856b23bccb4c23a2ef8c2399309c238996f223777eea2371f15e2363757d232fdfb7232f19912305e8be2299ff592293a292228b5c7e226f94e2226904e722475288220a48db21da66e821cdfa6821c06e8b21af1e0a218b094a21883b572181ace6217aae0421701c68216f8e3821677a51216592fb2161cccc2156469b214d3e85214525f52132c46a212bd532212934402125b1672112506520fb4f1320e5768320e47f5820e1a6c420e11eae20cb0c8a20c55f8720c54d0f
  | 7, 8 => 0x29285c96290c4662290449ee2902148e28f432d328f2496d28e0de6528d0b9a828cc0ea028b7dffc28acf73c289b7f93289b697328992b9b289037b82889e91d28668bff285eafc82841347c282ec36b281da14c2817f98f2802931327d27a5a27c003a927872db927827f7c274bf4122709b68a270504e826df479926d54f2426d06c1026c8b5c626c8057926bd9f6626bbad5026a6ede526a1805b269d0485265fed5426144d3626099ed526082bab25f87f7325f197ff25de34b225c7bf3b25c57f8825c4c87525a172b7259918d0258d729325836aef257d279f257200952571cc68256c50fc253f8be52510bf5f24df9f9524d5ba0324cdbb6124bc32c9
  | 7, 9 => 0x2d48cd4d2d3b57e62d1399f12d0b08af2cfda1512cfd4cb22cf97cf32cf45da32ceb381e2ceadb072ce519742ce182462cdf28f32cca49c02cc710002cc6b4a22cbfb75d2cb128462ca651be2ca5acfa2c7c6fca2c79ea952c64bf532c60eef42c4ccf172c42fb072be357312b93415e2b7e36a02b73b5672b6235112b55b7142b343acd2b08aee72b070f5f2aff1c0f2afe093c2afbe5a92afb90282ae6ef722adadf072ada82fe2ad101ba2ac5b9242abf74ef2ab0e0152aa950482a9ff2af2a6a8d172a5f79ad2a3e98622a20277c2a18d0022a14a16929e3d32f29c9cb492993f944297cc0d4297400f8297019d629676491293af7802935e7462929ecdb
  | 7, 10 => 0x316e3c87312d716f31222029311656bb30fab30230f9ec0330ec4ec230dac11430cc7bd630c9794130c5a98230b5147d309c69a1308f3f3f308ead5a306bc8b93062345c3044b910302a880b301e12732ff0c8502ff00c9c2fd90f922fd598a62fd1c8e72fc216982fb801572fb4080e2fa75c792fa0d4092f9ebac62f98a1c82f953ec82f5c210d2f5b45012f4002022f2664432f1c546a2f14219e2efcf30c2efc30ab2ef590472ef118992eee210f2ee6a1a12ee11b4d2edd7aa82ed6258d2eba06822e80ed852e43c3c12e1f778a2e170da32e11824d2dfd8d012de0fadb2dcf06922dadc47c2d91cead2d8a2b0a2d7eac952d7be8992d727c8c2d4d2e3b
  | 7, 11 => 0x3582312935736564355a85df3545db6c3535d36d350e8d4335098d5e34f37d2134d143a234cc7b8334c730bd34b61f7934b3dda7348ee9a334824e4b346c53a4346a03e7346473883459aef93457b9423456a4b43446887b344173433408359e33f8bf9833e7440a33d9a15133d9204b33c0d8fd33b8069c33addc96339b35153376f899337098c03366f94e335987b833536a9733513a60333fecef33102a5c33036e7132f5b1f632e95e9632d4864e32d087a432c69f3432c4a66332c2068732a1551e329dd293329a94e1327951d1327706ba325af17f3247800a32447a0d321977663217679231ceea5331c427d731bb680831b52cbf31af17ac318ad8e1
  | 7, 12 => 0x3a4179283a1fbb533a12271c39f7320a39f42c1539dbb15d39ad638a3964ff5d395f96ae3950403a39473ca03938bd6838f9f1d038db74c438acdaf938a9e04d3893beba388f007838879a07387cf5323865c14c385e3e02384c197a3849566838326dc1382a570f382685c93821731d381e276038168c59380acf453809d1e037d7a33a37b2cada37ac9003376f6246376a4f69374bf4fe37300536372ce08637295893371fff31371be021370a73e83709d18b370601cc36f914db36f1a5a336d40a5d36b623fe36936f6836817d76366071743648c2b736276dd13622fc1e35dc57f135dbba6535db239335d7765e35cdfdea35bdc147358f846f35895b04
  | 7, 13 => 0x3de456ad3dccbcab3dc8296e3dc651123da80a963da22b0c3d99f5103d927cff3d92073c3d8beb8b3d82fb2c3d71fd593d6f2a1f3d6b71c53d68e4823d67a2063d4d45463d4d12c53d35d18c3d21d1683d1bf2473d1bc8603cfa499c3cf600ea3ceaa2313cdd86b93cdb8ba63cb7623b3ca51e343ca233863c7eb0e93c7bdb083c6977bf3c5fea2a3c5aaa9a3c56aaf93c0964e83c05e1c63bfbc27a3bf335c03bd23dc43bbb8b303ba453603b7a7d2d3b6671ed3b62a3043b5fe5fb3b49e5a83b27d3a13b22fa393b1fa0fa3b0bddbf3b050e923b02a7df3af9bf113aea12e13ae45aa93ac456db3ac40a993ac378663aaa5c313a9cdd1a3a8916763a46f6ad
  | 7, 14 => 0x4398ddee437e9152436fcda1436fa5d7434d0023432efcf8432bccc14308932642f9159c42f8136942d10cac42cae76342c7653f42ac88144281d551426f3ddc4258c7cf4239078441deef1b41c7521f41ab85e24197cdb14183d8244173da3e415119e14132cf25410bfc6b4109df9d40bd4a3540bcbb6b40b04b7940a1669c40557fc240300473400633023fdd96333fcfecc43fc6f07c3faa646c3f96f1e83f7552453f5fe1ad3f36e8fe3f12e7d53f02c1643ef2c9303ef1fe203ee60e733e9bf4f73e682fc53e5e03e83e51fe3b3e41d5433e4191e33e3948983e354ada3e2a98cc3e22f7d83e224e9b3e19f81b3e1624123e0dd0ab3e098a5f3de6cc3b
  | 7, 15 => 0x495d70bd494f193048fae8684899c9b0488d5190488041ea486a4b0f486376754860e5784860daab48606377486056664804f0f947de67bc4762dfdc473a6d92471241884702e8f446f9f40346ea14e946dacf1f46d9577146cfadf846b09930469151e1466a8462462698db4625d32f461df00c461b7ae3460ee11d45f3d85945e84e6545d63c9845d1619045cd2be045bc6e8345b5059c45a333574591ff1b4587ac7f4566e49145661be64561370c4559b20f4553c50145379532453113c34520d30e44e281d0448b5842447f5f9c446609b644462f21442d00d14421a80f441fad5c43ff470e43e12dec43c7363a43bdc42543bcd98743b8204c43a4a4f9
  | 7, 16 => 0x4e1ccc4b4e1ca4aa4e10be834df76faa4df6d1214defa2b84def43ed4debd2f94de904b64dd4e6244dc1872e4dae62e54d89c1984d7df7ce4d7c1ea04d5415874d20604a4d1a63024d194e6b4d10dd8a4d0e53624d08351d4ced57874cde4bde4cd683a94cd1a6274cc9e0764cba213e4ca3de694c8b8f134c8a17334c4f89514c36b62c4c36a1474c2e2dab4c1ff7524bfe37d34bef9b8c4be3d4274bc1ea254bb7c0614b6d7f204b4480574b3bc2694b2460544b2026574afc9a304af0c0044ad794c24acc8af24ac781234abb17904ab175a44a4cd7ba4a4cbebc4a23df284a0a94454a07ce4749f1948249d837ae49b6faac49b1cb3f499b5245498aeb90
  | 7, 17 => 0x537f76e65359b3fb5344c02b5337e08353272c7c530dd6955302965c52fe543752b2351452996d67529841815271f78f526f455b5260076a525ccee852504350524746bc522f6d7b5226ff28520b52db5209225152084b2c51e1ba9751d54e5151bb2a80517c944b517bd52f51750ba651701364514d96cf5144eb74512fe88d51004d2d50fece0850fcb6f250f4e59f50af841c50a7d0d1508168075067d0f35047705c5046459e503e3f225008758d4fbcef414fadd4194fa9f21b4fa4e9104f961a4d4f722f204f47ef4c4f2308104f06e9054ee29ddf4ecd1a174ec7e7804ebdb7684e8def1e4e8a2c674e8225634e68e09d4e5aaf8b4e40162e4e31041e
  | 7, 18 => 0x57d412c657d107b557cdbfac57c7823d579b647d578e7901578a7e975789f01b57869d1e578258d0577f45725772c4c3575efb435737fc8657323b6f571af9ba571999785718f8f75701a5dc56f51c3656f3747f56d3c25556cabbf056abf8c1569fd4f85679d04356498a45563a3637563813515626438a560989cd55fd98a955f8209255f262bd55e7a0d655e3586255d9162255ca845455825803557de4d95567461a55073dee550243ad54f2807b54e16e4554d197f45478803b5466d4b05431b23f542a9fec54226a765414ab95540efd8e53f6932f53e480d453e05ed253d4fcc953cd319353c56eb953c3f8a453ac3065539fb7ea5391b86c538ed0be
  | 7, 19 => 0x5affc35a5af33ad65aef23a75aec2af05aca5d735abb7be85ab8a9c85a9cf1fb5a99958f5a96d7c95a910ab55a7d937a5a799ce85a757c235a715b805a656b815a64b4d15a5f46385a4238f35a3cffa55a2e99a55a2cc3f45a2b544f5a24f22f5a1b567d5a10c59a5a10487a59f313b859d9e0d559d8d2e559d88ff459d40e5959d36fc359cb464e59cb15b4599f20be598f6cca598bc63859716586596d1b56595f358159555e3159544cc15949efae594545ac5917dafc590f36fe58fc5c9c58f9f4ac58ec85ee58e3a88858ac94e158abbb4958a40ae158871ddb5874c9ef583bc6215837cd81582e833e58224c15580cf40058039e4a57db40a857d590a8
  | 7, 20 => 0x5ed1d7c75ecd5a0b5ec23d335ebaaa545eb798db5eb338c75eab03e75ea093045e88f3ec5e847b505e7b8a525e7afffb5e6d15f35e4575715e2b0c335dfd04b75dfc82eb5df835fb5df2b9275de6174d5dc76f9b5db7a25f5db26f455dadfbca5da5e68a5da2a9675d995c535d93c7dc5d90f5bc5d7c35235d6f23bd5d6df2175d470a605d45a2725d37922c5d1815015d1784d85d017f515cf0c0825ceb5e295cb8336e5cb2738c5c8704475c7c04cf5c70ee4c5c47f1045c3394dc5c2c90b25c03fa105be7e2d45be1456b5b8e44f75b791fcb5b6d297d5b4d15e35b4c7f215b18ede05b11e29c5b10def85b1019755b0dcb595b0dbc325b06cf325b042915
  | 7, 21 => 0x62e9c1c962d0213e62c0cceb62bc2e5c62adb27b62a89ff7628562b1627d29de6245d479623ca5aa623567bb622d0e0962125aeb61dbd72a61d9161e61d19e6d61cd3b2561c7627361bfce0461b1a3f561a7f2f161a59074618f83aa6157d155615159d7614561e7612e0d7f610981d0610788a560ec0e9560dd91ac60d6c19560a2f9d2608f820d60880811607f8486607f4507605c2bfe603207d2602bde88601dee666013f45560017eb05ff7d54a5ff2ebbb5fdec53c5fcd3a315fb61dce5fb4b20c5fb0106b5faaa4325f9282fe5f83829a5f6c6cfc5f6459b65f63a4c65f46862c5f455d895f3975ba5f2233fe5f13a1b05f0948945f084a655ef57da9
  | 7, 22 => 0x66e46e6666c18c79669265f6668c78806678e4496673126166704cbc66650b9c6658320f664bccff664a2e4d662e0f426625159d66150a3f65f1537665e5a9e965cf15c665be5a3265b9e4e5659ce0e765947a50658fd5736585fe6f657bce9e657066836564da55655c4e5a6555e603655258d665346d21651e206d650bc90d64f86a7064dc587464d9641d64b7656c64ab096464a17618649f79ed64545b1d64499c76644282976438425e6419c5526417ee45640df6756404482963fe5a4f63f85d4063de931563d45e7463c6203c63a5592a63965c286367ce01636314566354dce7633cbe4b633477f26326e6f9631c72746319f457630a53c662ec4049
  | 7, 23 => 0x6accd4e26ac987926ac5e7666ac4e77d6ac1261e6ab557686aa9d6126a9e878f6a715e8c6a5db3226a4b76f66a402a3e6a38ec4f6a2f9d676a161b426a06ec3369fccf4469d7167669cbf6a469cae70769bc6b2669b46fdc69a77bb7699d81266991695b69904ec9698f8f77698ea82c6986998d696e78c4690950a268e6a22a68e1164068e057d568c40f0e68bee2ec68a3fc9b689eda76689e793d688509b6686734ab686021f6684402eb68349a4e6821124f67f8c41b67e36ec267d1992867d0bec567bd3c8767a89e0f67a5ef2867a5dec4679b211f6772a0c867712c07676ae4a96767de4a67598af76739e711672c09646722ad0067068df5670425a9
  | 7, 24 => 0x6e7696f56e7580466e74f2986e73d1506e6a04f06e69c7466e6656486e65169f6e62b4746e550da16e42516e6e3433cd6e238d186e1ebe406e05b5cd6df716036dead8a26dbdca856db1357f6d9d33716d8d14aa6d5eb7c06d1f9e616cfd717f6cfba4ef6cee2f236cdf4af96cd1684b6cd163926cb455396c97a56b6c96dad26c873f416c856a126c75cd1a6c6b07056c3ef1636c3019736c1691c86c07ccbd6bc7b2ce6bc738476bc2830b6bb6c94b6bb684a46bab9a0f6ba70ca76b9ca6a46b8cbb396b78b4ba6b77266a6b750a8b6b58ddda6b4674a76b408f3a6b38a08c6b2864856b21c4956b16fb2d6afb3f026af0fd6a6ad97ffd6ad963c86ad125e1
  | 7, 25 => 0x72d86db472d4aa7572ab5f4f72a64171729b2e07727562f7722f623071fe46de71f3cd6471f2bb8171ebea7c71cfa26f71c71b6c71bad21671afb55271ad590f71a8d4f0718e49e4718b26087178456271686d2e715adeae71541dde7152b6dd70e8ab9670e3dc6970db175f70d1106770cf873f70cbec1270bb007b70ac39d1707653cd707543f17036c48e7032d0ab700eb7ac6ffe82386ff14a9a6fe1c87b6fe06a1c6fd553446fd3bb1e6fd024f66fc727d96fc2e2136fb2fb396fa45a446fa312836f9d17036f508a4a6f43ea976f2eb18f6f2e2d7c6f1f7e7a6f1afbf36f1509bd6f0586c86ee8d5556ee55b736ecf3bf56e9f61156e85fdac6e83e603
  | 7, 26 => 0x782718a17806e96477f91bf477d9cbd577c666a777c0a3b5776e79937758d2ca77540ede774bfb8677496a09773d6e787739752877323623772ab2d9771e7005771e382077188e5177012f0a76fe0e0e76ebcd8676ea9c3776d0c1e376c3411676b692d376abcfae769ada32768fb0a3768d3e1e76883f0f767904da766dc7b0766a83c47669dadc764a298a761777c47600854875f001ec75d1e25675c014537579e848750e8dcf74fde93274fb6bb774e27ce574d692d27480d24774381a62742c69d2741250437404923d73d2f70573d17333739d6ef273964a89739214897371dd96736c3eab736b23c97334a583732864177322a3cc731d845a7311c729
  | 7, 27 => 0x7ca79f477ca027e27c8d51b07c8756477c3f68397c3b9ef67c34289a7c2e85b57c1ebfe47bea7d587bd66e1b7bc4a8807baf134d7bac4d1a7b6ea85d7b5f89e47b41f0cd7b2874407b103aa87afc1e437af3b7bb7acc1eb87ab727927aade3e47a9eb29b7a6c9cd57a5716df7a552bc07a42a7ca7a32e6c47a2c5ad27a15ba6c7a0eec3279fad49979f15f8f79ef6f1079d5350479cc443a79c81d3079c3821679bb6d6379b5a231799d3476799b8d0a798ccf51798544d4797b37ee7976ef167973262679716f92795752d2790cff8978ec302a78ebb70b78de9bf378db4aa878d82ff178b94480789e7b0c7881ab047879d861786a66567860e639785978f0
  | 7, 28 => 0x8147aab08130b34b81227ad1810ceb77810886ac80ec46be80e3c6c680ceed0080c5473880b8c97c80afcb128077f7198071031e8051538380458e7c803d6fd2803bcb2f803b48608038e4a08032d8128030d1098019ed817fe457a97fe1132b7fd996ed7f6c93bd7f69ef527f68323b7f4a638f7f348d087f31c35f7f2ae24b7f21f4997f129df97f0c748e7ef423fe7eeda02d7eed37017ed0a91e7eb5102b7e9e811e7e96f83d7e6b005c7e5eb0787e4c27237e387f3f7e37c5be7e296a9b7ddb18c17dd1f9c17dc1b8877dba73047db5a8e77daf3cfa7d87c3987d4a419d7d4847ff7d2f62d37d1bcfb67d08fd717d0176117cf70da37ce738267cde0bb1
  | 7, 29 => 0x864f2f8686453eb9863b1f63861a5c8185fefde185f0e40385dfea1b85c3ded685b1d8b385a99932857f3777856a8c2985437c808539b2dc852cc3d98518cbad8515b8cd850f3f8385079a6384fab69684f3169584eb872d84dd20f184c8f402846faa3f846eb8568456fc7c844b56f7844692f58444c2a68428a1a9841ff6a4841cbaf9841b710b8413e229841371a883facee083e1371583c492b283be694783b647ca83b6318783b377ea83b23af883a070578346864d83079e278302b3d682e10d7782ce7b9982b94e7b82b6236a82b183cc828ebe06828ac9e38236f38f8232e664820cd8fc81dc083d81cc6ff2819b4b08817f75818168cc8a8157242d
  | 7, 30 => 0x8b933bf28b7e8f3a8b6a2f168b5058e28b4447808b3d5b2a8b3b80918b34a47b8b33bd8c8b3305c98b2f2b7f8b1b39fd8b04dcb88af2be0a8ae2f1388ad241ee8abc62618a7d11458a55b0c88a1656d28a02d8f689f3be1789ef8b8e89d0fe8389ca261c89c7447a89c21aea89bf680789b31dfd89934ba9898c341e895dfe568945ac3a89403b99891c2945891a677e89148cd388ddb23a88d4431e88c8180d88c3bb4f889c2aca888b0dc6885bec33881a721687f2185f87d4a50f87ca6cc487c93d7087c39f7c87c24f3f878389bf8737715887303edc8724adb5871d0e9a870c485c86f9555e86dad20986d9bd7b86d960d486bd9e708669e687865860d1
  | 7, 31 => 0x90dca57990be542290943691908305449078869d90781786907751c8906a7164905c70fb8ff6a4168fe0cb3f8faa2cc78fa4fb548f98755c8f6eb9328f64fe958f4ddcde8f2f8aec8f295bc48f088a868ed6728c8ecc8e8d8ec451bd8e99f7f88e98649a8e9072808e7da6948e6b87e68e5910f58e3ea3f78e3d634f8e3270a98e24afd38e1d627c8e0f90388e0c09808de98ab48dd098838db9dec48db72a9c8db64b228db00d7e8d9225708d8425078d76345a8d53e0eb8d3bd3218d145d498cefa32f8cea63e38ce6acb38cd297818cbb13f68cb905758c89107e8c3d8abd8c3afb688bf682a68be58ad68bdc7e198bd60d088bb9cc5e8bb2b8e58babd675
  | 7, 32 => 0x958f8379958003e09556175c9553881e95522fc3954c1bfa954a07bc953b8997952c1b27951f6917951eb3b8950fa574950e2b6094f20c55949a1183949410e39492ddb294905fde947cc7b294726a869466b5f3941f45fe93b965b793a98caf9395376a938d5b47935f4f1a935b5138934ff48a934eabff934b8bf09347c93993479e159340ec7093384e8a9324bd3992fb6e8992ddd80692cbf65192c0135a92b0f15692a480799289fbce926dc3e992646ea3925aa1b39259b73a92352ad9922ca512922628d29218c5af920b519791f26bdb91ecb7d991d7069f91cac90e91b813ea91950952916040ff915985fb914d9559911bc30c9115af4390f5ae70
  | 7, 33 => 0x98f5fe4c98f5ebb898c6cc9598a9b1a298a6219a98a20661989f8f2f989a8eb09889b7f1985c4b76984429e79839f57d9811f11d9811ba83981060a698032c5597fd6b5a97fc608297e44fd397d861f897d1cea797bda31597a7d92797a3ebd597956ff497941ecf9785ee34977abe1e97725d77977147d69767597b975793bd9733ce05972d529c9709d55196fce5c696f762a396f0963e96d0132196a90ab6969d7c8c9693f7149681d8a3968194de967edfc89677bd2a96730e92964ecda7964c72dd9644366c96305e109626f7f3961833bc96172dd496109a7e960f766f960de7709603bfef95feb81b95d3ba7d95cdd5a695cc8b0495c7433b95aba284
  | 7, 34 => 0x9ce83a339ce503cd9cdc8e519cd5fbe69cc2af719caf22429ca6bdbc9c93e4729c926e6c9c8456499c8088b19c6d66999c4f9bc39c4613889c44bee19c354e9e9c3461a49c224ca49c0945a09bf25ee59beaddf79bea9eb89bd4a9df9bc071759bab3d6d9b65def89b53791e9b1d4b609b0e75849b0132a19af256799af1f8a09ad9e68b9ad5b74e9ab8455a9aa9e49c9a9d4eb79a9a44729a8bf7aa9a82cc2d9a6b6b2f9a67f3379a66c7f69a5d64aa9a56ee569a4707359a43ff869a3c86029a399e549a1ec7f19a1c8ce89a06608999ffef8899cbe1b899bb987e998e521e996e8882995d02aa995421089944d26b993ef4b599338a6b991a12f19908aa04
  | 7, 35 => 0xa1146739a101dc92a0f982e0a0ed920da0eca533a0e8d574a0e18795a0de5c31a0ca5129a0a58af5a09f4f5ea09e1344a093d74aa0855b69a07a564ba06e7d5ea0522798a03392daa022680ca01d9d3a9fc086279fbd4fc19fa3366c9f846c869f6f4fdb9f6aba609f67cab99f56ae149f2debc79f0c24059f0b413a9ee191949ed42a8b9e99574a9e91afe89e80f06c9e7b41be9e6f30de9e6e1c509e6a3a109e68ddc59e672afb9e54cbe69e4ff7719e4e53079e469a269e3e2aec9e33d4ec9e12fb039e08b2919dfb40999deb9d439ddb005a9dcf7e389dccd3d09daa7bcd9d6001c99d3f16bb9d3df8079d246afc9d185a189d14d1f69d14bd429d11ea48
  | 7, 36 => 0xa51841d6a50bcd0ba4f18a74a4ef6b11a4ebb0fea4d4300ea4c294cea4b9a5c8a4b7b929a4a77657a4a56ad6a49c6728a49a79aaa48acf09a473baa0a4484375a42a80b8a4234630a403f25ca3f6f2dea3f3bc78a3e4157ba3e292d5a3d38329a3d1a40ca3bd8ff3a3b74bbea3b71eeaa383bf56a37fcfb9a36095aea34868fda333f748a320cff4a317fe4ba30f43b0a304b735a2f4105ba2f38e3ea2a0d34ba27497a3a26b8c33a266a05ea2669696a265b29da241a4fda24016ada23ca965a23a6990a21667e8a214873fa204a732a1f4e361a1ea4d8da1d8c456a1c22db6a1bcf586a1b636a0a1920643a18ed7a9a165b6a6a15def42a1477cd2a116a24c
  | 7, 37 => 0xa9744f92a9621619a9536d8da927f774a9212de6a917ebcda90f5829a8fa0dbca8dc245ca8d0e661a8cd2faea8c61426a8bd2881a89c906ba86dbc2ca84a90f6a8442ce6a84135a5a82d86afa80cd343a7fb6463a7e3b322a7de7870a7db6d6fa7d98ba8a7ca4bdba7c2b067a7bfe3d6a7930264a791f1bca78a56b5a778c454a7778458a7752a14a76b4f4da76199bca75d1072a744aa91a721479da715035ca7113061a6ff0d79a6e55fc2a68498dba6768364a672bf8ba66aaf8fa66877f9a640a41ca63fddc9a63eab4ba6375980a6365dcfa632cacda6213dcda61e7dd3a60fb293a5f1ecc4a5ef21d7a5d302cca57de989a57dc04fa54714f0a53f8738
  | 7, 38 => 0xae4d2233ae49084eae45eeb5ae3d2a08ae288fb8ae15c46cae0f150dadf473f8add89541add02eaaadb0ef89ad81abe0ad6167e4ad5c62cbad213b67ad1aed5fad09eef0acf4fbe3ace2f47baccfe86cacc6d570aca5b365ac8550d0ac5f1aa1ac584a90ac2bb981ac207a85ac15fde2ac0d8531ac08012babc85e73abae6199ab957475ab94a992ab8b1150ab7f6013ab7128a0ab641a42ab460820ab377bdcab368d94ab277858aaf7e2b6aad3b057aaab18bdaaa40444aa8ef7e2aa87e539aa844201aa820f7faa6baa8baa6547cdaa452991aa439b41aa29db81aa029e10aa0163e3a9ffdafca9eec780a99fc019a99b873ca99385afa9925c3da987160e
  | 7, 39 => 0xb24de503b2069b61b1e9f931b1d56b86b1a60c98b19c21f6b196ba77b177d426b1678ff8b166884cb15ac357b158ad0fb1514e89b1498684b146c193b13fcd78b1215442b11e3aa9b11cca9ab11b3480b10a3f49b104e717b104e2a9b0ec7e09b0ccf1d7b0c74a2eb0bd8805b0b8d335b0afa203b0a168fab08c3973b08687b5b08645feb06d427ab06524d7b044ba39b0443e12b03e1077b03b1c5fb0311491b0264eefb00c731fb0041179aff56afdafdef203afd5efccafcd47d7afcbe12cafc692dbafb86f67afb5dacfafad2b13afa392a4af957413af78aea8af6907b9af2bc6ccaf2022c0aedbeef0aea402e0ae8e3c58ae899376ae7b7888ae7a07f8
  | 7, 40 => 0xb6967739b691c8dfb68b64efb66db2f5b6679c5db6667903b63e8ff7b62da85bb62871f1b6270e3bb619f45cb619a837b61974efb6187b80b5f23f68b5ca4c10b5c668b8b5ba85f3b59cf503b58b1f69b581834bb57ac8adb554a760b533f09fb51da41cb5151766b50d9741b4fddd0cb4f848e5b4ddd1dfb49aea04b4892d2eb4826f84b47e588cb47aa5bdb448d8a7b4438117b4265a72b41f3c63b4122ae2b40748eeb403b48eb3fa7eaeb3d27f62b3a41bfab387edf7b36c0fb2b3667e10b3520c41b34d471eb34c3be7b341a868b334a6f3b3136853b3129c5ab2d3882cb2cdb6f1b2a50143b29c2d66b28f99edb28e26c3b27bde98b275c1e6b274a0a9
  | 7, 41 => 0xbb49c479bb35131dbb067030bad421dfba6ddb7aba4f9706ba4dfb32ba47a138ba40554eba3a7919ba246113ba1aaad3ba0bd188b9cec865b9cd3fe6b9ca7d3ab9b4923ab9a82248b99fd817b96455b7b95bf854b950c380b94ef207b9238bb6b91f90c3b8fa157bb8e55231b8db4ad6b8d3c4d2b8c03314b8c028f6b8b97ddfb8a29804b8997bc3b88ec8b7b87a7005b86683b3b862b3f4b82ebfcdb8110090b80431b8b802dc33b7e69520b7d97460b7d57de9b7c51bbdb7c03409b7a54ad1b7a44205b79ae05fb793cbc6b74adae2b749d50ab73f38ddb6fea666b6e5a233b6e36c7eb6e2d1dcb6e02c80b6c4937ab6bcea04b6b24b4fb6af85aab6aacb56
  | 7, 42 => 0xbf851e63bf6dea7dbf666733bf5442abbf265091bf1f539ebefb92b4bef99761becb0aa5bec8c63dbeb4b934bea165c7be9f0fa5be937088be766b2cbe54e56bbe3c4fb4be3bf042be390894be16890ebdfad6fbbdb59ca2bdb23caebda123c0bd8cffe8bd7b9c44bd6af5a0bd5c98c4bd5c6ceabd189bfabd16353ebd0264adbcf98975bce537febce0ee17bcd904bbbca697d0bc9e6e98bc878051bc6121e3bc4e049dbc3e1591bc3788a3bc1d1430bc148222bc08fe55bc089c99bc08914dbc070e59bbfbd7aabbe6e79bbbdea910bbce6b82bbbf3c0ebbbb2494bbb9d419bbb4f983bbb129c4bbaadf54bb9f5d81bb7b7f1abb6714abbb53be6abb52bbf9
  | 7, 43 => 0xc4d7be61c4b27af7c45b15b3c446fa92c421d5b9c417532cc41162abc40a10d2c3f543a0c3e97801c3e22da4c3dddfbdc3d46081c3aa5cb7c397b805c361b9e4c360deafc35cbd48c35a0575c354292ec34583f3c33c1f16c3291744c3101f35c2e3f30bc2cd7e57c2c4be0cc2843e95c2680f2cc260275fc24e86fec2440854c23da4f7c22b236ac2023a04c1fd94bec1ce592cc1b1df49c17e3825c16eae9ec158b17ac1557e62c12f7080c124aa0ac10593c9c1009540c0e46e0dc0df4715c0b58cbbc0ad9bb0c0a94172c0741789c073f7a0c053e838c0324461c0290e88c0234e78c019e591c00f909ebff53263bfdda1e4bfd73578bfccba17bf8fc338
  | 7, 44 => 0xc92b194cc928cbe7c928a34fc9285529c90b667ac8f6461cc8e2cba9c8c9026fc8c1c799c8b07387c89d7b8fc88bdcdec88abdc6c885a4f9c8833829c87d6749c87c4895c866e722c861da35c840f805c83a8abdc825829cc8144c74c8084020c7c57366c7b58e37c79e44c6c791c312c790037bc77e847ec77768a6c76e594cc75e85bcc744d211c73f73a1c73b4c99c73361a7c7309714c722c4afc7147b79c708d5a6c6faa50bc6f6232cc6d9a3e1c691b632c673f56fc66f499fc66c1ee5c64c00a3c61b1e54c600dfc5c5f87b2fc5d82793c5b19f3fc5a7e8ddc58d9cb2c57aca5cc532c1fdc52e7816c52e1fb3c524134fc4f17c22c4ee133bc4e571b1
  | 7, 45 => 0xcda89e8dcda55937cd96781fcd93536fcd6d5593cd4803e3cd3787ddcd2585cccd15e7faccf8af74ccf29522cce6e03eccc274f0ccbf29a0ccb5ff8bccab3a44cc9e75e0cc6e980bcc69ae55cc5e9a47cc54468ccc42fc48cc32a41fcc0866cecbfa07ddcbf50b6acbef02fbcb9f0c58cb914436cb901850cb69ce5ecb5b9707cb3a78bdcb349801cb275507caf5ba38cae0f3d9cac05273cabe2c2bcab6d1cbca997948ca54dc08ca4770c4ca2b492bca286de4ca2828fbca17292dca06b25cca011952c9fb10a3c9f8ee7ac9ccce99c9afe55ec9ac6cdec9a5a614c9a3c0f6c9916261c976101fc96fe6b4c966dd57c9499d82c93f10aac93668ffc93615f1
  | 7, 46 => 0xd2ca2b1fd2c8a743d2c728a9d2a899a4d2a6016ad2818fffd271ba71d24e972fd24ac501d23c8d64d22df939d227a095d1f4f67fd1d4b423d1cce4d6d1c7e360d1a0d865d17fd6a4d16ca0bed160c262d14ce07ad14568c9d130e37ad12654edd1195ad0d10ff778d10eeb0ed106a349d0eed897d0d31777d0b92cb0d0b2fbe9d0ac00cad0a94cecd0a01b0cd0973915d06fa9abd06ac56ad0656311d04a8bf1d000bef7cfffa44ecff10b82cfed907acf5420d8cf36e63bcf249d9acf229743cf0a6f0ecf06334fceea398ccedf9572cea355f7ce924676ce8368cace5aae32ce4ad0efce2e5755cdfbffc3cdebb28ecdd100f8cdc8ba32cdb98681cdb93fcd
  | 7, 47 => 0xd5cf8f95d5cf0959d5cd4a40d5bf975bd5bd0b15d5a576d8d5a17583d59f3e98d598dff9d571cd3ad5443201d52c7513d509cd6ed4f0f799d4e7b833d4e65e8fd4dfb9a3d4da1c51d4d44b3ed4b5b732d4b5a9d7d4af0c43d4ada4aed4a02f54d444ecb2d44455f0d420b052d41a74ead41890d1d4138bfad4130060d40a27d4d40806fed3fcff7dd3f88ffed3f580b8d3ef151ad3cbe778d3c82579d3b61efcd3ac0cbad3a8e0f7d3a57e94d39eec29d39cc05ad3953179d394c8cad38fedafd388e184d36d52f2d36c2b26d35f5289d35d4250d3571d07d3531a24d34828d0d3172ba3d30c0f25d30a59ccd305e4a5d2e347b4d2e2b363d2d954e0d2d1b7a4
  | 7, 48 => 0xd9e0ee8ed9c3afa4d9bfdfe5d9bf4152d9b07496d9a32247d98f9349d984ba31d95402cdd93d87e6d916e5cfd9137c0cd8f816a5d8f2602dd8ed43cdd8e5b329d8d69c0bd8d63aa6d8bf10e2d869cf3fd8697810d8316a54d825c4b2d8114742d80e38fad80bf947d80abb2ad808765ed7f0ecd4d7e7ef97d7e5e446d7d7b214d7bd1fccd7b7ad4dd7ad4458d7a0e62ad793416cd7899138d78489b0d77dcf5dd755da3cd743468ed74112a8d73f0427d719f753d71460e3d6f560b4d6f1bbdfd6e2b88bd6d8e7e8d6d828a2d69fd3c0d696775cd687bc3ad67efbc7d66d7d6dd66839a3d64732f5d62f68fbd61a1439d616616dd5fe0fffd5ef7797d5d51448
  | 7, 49 => 0xdf0bc77bdee4c313ded930e6ded7855aded5494ddecfab6edea768b3de8a8201de665dd6de50ece8de3eec65de3480bcde2fe2dcde165839de15f73cde03c3c1ddef91daddc073f1dd643a4add28cce4dd244168dd09945fdcc2d6ebdc8e32f7dc8c6496dc7ccd3adc79da45dc530cc6dc46d9ccdc2c4ec1dc0b8b92dc054a56dbff3966dbea5838dbd29b3cdbc58fc1dba5c180dba270bddb9b557cdb7c6105db79602cdb6041fadb5796e8db4ac3addb3dab48db364d67daec7f16dae88803dae3d806dad3c4a1dacbece6dabcacbbdab5fe11daa45531daa03b7eda868036da6a175ada61dd2cda5c102cda39b1c2da25e44eda1a3f7eda17501bd9fa4268
  | 7, 50 => 0xe2c4d2a0e2b50a36e2a3a791e29557f5e2914eb6e28a04cae283c095e27552aee26c23dfe2664f93e25821fce251264ce24bf872e244b55ee243723be22ca416e2295a12e221226ae1f74cd8e1e47322e1e29518e1e1222ae1df1b87e1cb28dee1bd0f07e1b9431ae1785573e162ce29e1560784e1555f30e1410c7ae13e594fe13ba672e1173859e0ec0fbee0e4ad7be0e0bbd7e0d36f7fe0addcd6e08a5211e0864788e07f22d5e0750ed4e06090f5e057fc0ce0528bf0e04ddf18e04d6edde010dfbae00a8c96dffb16f0dfd0a4c9dfb96348df99d6a4df8b7ff1df86cf84df7be3cbdf6ad04adf67008bdf65b29adf541160df46cb22df138139df130c3c
  | 7, 51 => 0xe79d5b38e78ddb80e7750cb2e75621b1e7464db5e731742de72c0a9ce72b167be7253829e71705cde7079fc2e6ef7a52e6e489dbe6d3c175e6cd35a2e6c57e21e6b6f618e6aaed47e694d16fe67c845ee64eaf5de645bae1e645392be629d746e61f9a0ae5f37bbee5efa957e5aec729e58d562ae5728106e56da3e9e54d9ea2e542f83be52648e8e525853ae51e4760e50d18f3e4cf98cce4aea01ae4a9c7bfe4918f0ee47b2b3be44a5e60e4386609e433c65ee3ea8b07e3e26edde3aae467e38f2d78e37cbfd9e37b7f5ae3576ec9e356b114e3518b52e33cf692e32f3b3ce32ad7e4e3247725e3245969e31ed1ebe319d0ffe30df211e30b5af0e2d0f16e
  | 7, 52 => 0xec20b13cec1d97a3ec1a7a9bec0e5b5dec0e5227ebdaeb21eb9e1ad9eb9e1840eb9304d6eb905587eb8c4128eb84c763eb72283ceb676dd0eb538ed2eb406b8feb222eefeb093577eb00fb13eadc87a5ead8cca8ead47602eab44034eaa78c21ea6a2fdcea6043fdea5d0618ea2c176dea2af1eeea1888bbea074306e9fc69b0e9eb6b25e9e08265e9cda674e9c3c2e1e9bcd5cfe9a59219e9a58196e9a4ea40e9a04d5ee99c786fe987797ce967877be964c3aee9430aa7e93d90ece935373ae90a9e26e9060583e8e13f4fe8d9c79ee8cf8ba4e8c7fbc5e8bab8e2e8adb9a5e8a202a5e8538ae5e847af82e82d86d0e812d2c2e7deeac6e7d6a0e5e7bd6f55
  | 7, 53 => 0xf1153c05f0efefcdf0e80b01f0e4d49bf0d81ed1f0d31038f0c49457f0be3d76f0a4ef4bf0923f3af07d827df0296f4df025679cf015890bf01146b0efd1a4c0efa783c3efa703a7ef7db586ef7ab892ef5ce72fef57b8faef4b8c84ef4487f2ef335fc1ef2e9b0fef2c4c96ef122e32eeeb003aeee8ad45eed60893eea663e9eea4fe7beea09446ee985603ee91d2c2ee73e73fee343295ee12c54dee0b492fee04b134edfe44b3edf34286ede1816beddecab8edd63798eda3d274ed8d83bded7b3b92ed2d3eceed27dc13ed26731fed1d5d39ed0525e3ed013e2eecf958ccecf6989eecd22522ecaefd5dec83f7cfec61014eec4ffe10ec4ae460ec2b1493
  | 7, 54 => 0xf5332badf52de445f4fa1d32f4ee35ecf4e8dec8f4c296b8f4b893baf4b2c32cf4a423e9f4a1f9dcf49f418ef49e69cff497a006f48e01d5f4898329f47712f4f476af49f469dc77f46969daf45333b1f42435d0f4211c37f4081177f3f6334df3eec415f3e3749bf3a77070f3a1f4fef39fce9cf396896af386524ef3733036f37209e4f357a9f1f34d028ff346e419f32a4c71f303c3f4f3031826f2df2f8ef2d2b8d4f2caac3cf2c6f385f2abe031f2a0b601f280ddebf27f4f9bf260fc98f2606b23f24e026ef22dc195f21939acf20babb5f1e406f9f1ce1097f1bc7ddcf19ffd03f195bf85f1784439f1411580f136cbbdf1350785f11de759f1167821
  | 7, 55 => 0xfa338982fa25ad8bf9f779d9f9f2d9eef9b38880f997bd61f9963cc4f98a212ef98072dbf96b7c3af9554771f9552142f93a5051f9333263f9091736f8b97696f8b8a9a2f8b584f2f8810711f8806e93f87cc516f8779b9ff874971ff85feedbf8561392f82ca004f82530ccf821a1bdf81aa65df81733abf8037aa5f7c43d1bf7c41184f7949bb9f786ff07f7778d82f75b3d8ef7568747f721c153f6fb34a4f6bce05bf6b5bc52f67ab570f6782e31f660409df65218f3f6519ce5f642186cf635a2a4f61649e1f60f6f16f60e6587f602324cf5e05daef5dd3d9ff5db641af5c50b11f59f4fabf57ec026f576a705f563e839f54a0a26f53d76fff5373f08
  | 7, 56 => 0xffff0634fffc633cffb3f673ffabd484ff9ff7b5ff640b3dff635442ff4a5af6ff46578cff3d1588ff2fc474ff123350ff0f4d24ff002753feff5658fef2921bfee73185fedd3cb7fea35548fe846103fe7e7e7afe3de3e7fe36d7f7fe24198cfdf3875ffdeaed64fdccdb51fdcbce57fd9d02e8fd90ee05fd8afa16fd8a6278fd6ada13fd3ce5b2fd1304b1fcef1659fcb0afc1fcae0856fc615586fc510e04fc4661ddfc3eb1b8fc34fec9fbfcccbffbe92245fbce720afbadfa39fb898e25fb88fb78fb5e8f05fb504875fb3e6e67fb2abd33fadbc699fad792e2fad3ffe0faa86ed7fa9321d7fa8bb0e5
  | 8, 0 => 0x12d88d1712c7ac7e12b5374512a036a6128177ed126f593f126ac74e11f546a611c9fc5911afac1a118cffeb117fcfcb116093e1111d5c611101c9f510eee49c10dfc44d10bcd6ce10af5719108bef30108a8de8100de95a0f970d4b0f1c517e0ecd7e060eb2ba8a0e532e160de1f81f0db3a33c0d359d660cc838990c9500f20c11c00d0c041eab0b8daa5b0b8bbf6b0b5e54bb0b15b6280aeb16150a9f6c030a4a18090a1781740a0dfbfc09efeca509c8d28f09703723092808eb0907828d08cb2a3507f0d02407e6419706940e5505c078cc05a02dba0544cdf60451cc9a0346c6ec02f5fddb02c7e1c601b8a8df019bcd0d01737d880132a60a011dc737
  | 8, 1 => 0x21b4474221a9023c20bd10b42085ba6f204508b51feab86f1f601c511ede1f2a1eb180c41e08fcca1dbf2e791dbda0291da3c2791da0f8bb1d43fbd41d0c61251c91f0b51c8d2d2f1c7f660e1c3bd1d81c1160c61c02e4e51b54b30e1ae554351a52295d1a51558f1a3039c419e4b47719b15e6819959b0d196926bf194eea6e194d07b41917953718b98c20189246be186b8f5c180f157b18097fbf1804d3f11803566017c2485d1773f9151742223f174164871703b38d16c885cc169f5cd9169ad4dc167ebc1d161ad833155b070715303b8814f312d4147be17a147387c8144456111439cce4141f8fdd1418182c140ddc3213ec0a33131d3b5412fd05a5
  | 8, 2 => 0x3a97ffb83a4a87f9392a1219387f886f3860df7e375c328c36b623fe36aa1577368f6cac36209e1535e8537e35a8333933e83ed833c0c90033ac494933833edf33740dd13354954532db8bcc32c96d1e3265f79931b30d7c3116eaad30b17a1b30a6803d3092a0e2307f0a6530797d6f3069bd2d30187380300d39e92ff1212a2f75dc922f21b87a2dbb214e2d2b64b72c9d909e2c33b3742b7a0cc62b5379482b384c952a9cb8fe2a5066c52a339e2929ac83962990644b292c0d9728f2496d280d857f27a4a97826c74c062639e6112563fe1924f1d90e244d7067240356ad23bebf2123937e852358f6eb22f2b390226d9e5f2238b79e220a9a9b21f40ce0
  | 8, 3 => 0x4dcff4e94d2e4be94cfebf194cae6cf64ca3de694c8d80f44c50a0f34be20cd84bba97004b8b4c2a4b0d46544a93910d4a258bc54a1cb69d4a0c99e049e5240849dfd61949c137dd4937a4af49370ffd490e14d748be36e9481a343c47aec13b479295b9477294e64749554c470ecdb246e757da46d9577146ce9687465f78f8455fb1d04541e84844aae8624488eff644333198440fed9243cc419643cb072843a4cbbe438a0115436b49e542b0eb2341a234a6417604ab414c6349411da5b740f62fdf409f8ab4403004733fd89f2f3fd242ec3f643da43f1911403e0800243da3a9703da141243d9cd9ed3d7b1e3a3d0bb5b13c5cd0913c05e1c63aa5adab
  | 8, 4 => 0x5eec2d245ebd6c475e6214035e4e7aea5e471a635dfdbd4f5c6c86d75c5597f65c0fa18f5bf8a09c5bcd8fcd5b8a9b545b7badac5b1760205a910ab55a5fb9955a4482815a24f22f59bf3e1358bcfd2358871ddb57c4634856cff38d56cdce4e56a65876567ab1f4567057c4564cc3ef563d6c9d560409b255fdc57d55e7a0d655b00d5b555e780a5516b86d5514da2a54bb116253e9ff7853e32981533d435d532569085310cae852d41b9452c6dafb52c0d00a526f455b52377d0751bfab7251bbbb7551a2f1b551529dc45123e0195111b38450c1bb7d50ba5f8b50a840dd506e3a1a5046c4424f85907a4f4e6d214f1c75a54f01e97c4ef5be6c4ed13bb3
  | 8, 5 => 0x706ffaba700149d46f321f156f1f7e7a6ebd78496e05b5cd6dad8e6a6d97aec66d42739e6ce0bd3b6cd46e566cb455396bfb0bf96bee9c076be3cd786bd02c766b3d020a6af4746f6ad542766a866f276a75398c6a314b076a20792e6a0e5a8069da45856999900369904ec9690b8184690b0d3968f8c50e6874221a685bd80f67e36ec267a3692b679e3ab8679b211f67360e8c6716b47367108e52664b1a33664a2e4d6640f86d655e0be1655be55d651a01eb64ede01564d6e24c64bb1a68644d15206438425e63ce023662a89ff7621b7fc562125aeb620d6f8d619f6a45611f665760f5b64260c081b760bf4dc960965ffb6091d25860364b425f6ce3e6
  | 8, 6 => 0x867440dc85db428985cf5b4385b3ccb185a3bc0f859d96c685823cea8518316384d0ab2d84689b4d841693fa84135e9583b31a7d836a9b7e8319913682fc963682e694cb81d2870381a2fbbd816c4ed88169110281477311813745fe8129707a8124f5e780d29a397fbb0c1d7f82a65d7f2d59fd7ed5e67c7e2a903d7dd7bdf57db0481d7c40e7c27c1b05047bdc910e7b84bff87b7c8fb07ac3e1087ac297f57a7938dc7a5ac6337a51c30479fc07f67985c097795af53878d7caf178ba6f2e779b444e76cf8eee76b73a477663a7c6764401fc751d0c7d749a204b745985b3742c1b037414985b73f742fa739f2b397278be2071801e4470e422b070821968
  | 8, 7 => 0x99661cd898fd6fd798e639c898c8770b98a7fe43989ed46797de4ccf97b41da897a2ad8897941ecf977c745d96f519d996608734964fc4fc95cb9afe95a70165958aec4595546bd09542aab194ea215094dbd1b494acc952948431fc9452b81d94213f9093080b4c9301e1e192a93537928a057692427637923c767591ffdd07917f8e9791505196913e368f90970119905c70fb903af60b8f9730f68f95124e8f6f46a38f66a91b8ed4acb68e72c8808dbf9f568d8425078d4f66ca8d29a2818cb80d3c8c6c5e0d8c27a7848b9a7c8c8b1d15ca8ac1d3288a3f96dd8911bc2488c3fb8588a3b6dc8875e2ba881c49d687a84624877f470c87263362868b6671
  | 8, 8 => 0xa99d0106a96bd003a92e1f67a906a98fa8fdcabba8fc3611a8dc75baa888922ba7de7870a70cc526a6ea9da8a64e8b36a5dd0329a5c5513da5937c4ea57263d1a558841ea549f6c7a52b97c7a4c92733a4a77657a451de4ea42a80b8a3dc3944a3d3d878a3bebdf8a304b735a26835d3a185d949a184c90da12b7e51a0bdc985a08ce91fa05927dda04f7c21a039bc459f36c9de9ee8568d9e60f45a9de491ff9ddb52d89dd97e959d717a869cf9c3bc9cee05e09c6b500d9c4dfd449c31e4e49c26fc249c0a3ca09c08a19f9bed4a379ba44aeb9b4c7f429b237b579b0e75849b0132a19a80d3c49a7af97c9a594c8199f9d8c399d4553f999e3acc9972845b
  | 8, 9 => 0xc0edcc81c09467eac08ae272c088584abfeb7902bfd6d0e9bfb0bb14bfa320febf942fc8be769f18be2c3e52bdb79b24bd880469bd541193bd4e9e51bd15572dbc64b401bb67486ebb553d6fbab4727aba7a062eba53eca2b9fc0058b9c192a0b9a45e1db99fd817b981579cb940c30cb93140c9b8db3bf4b806c79fb7f96484b7acf0edb7794bf6b750509fb6e02c80b682980eb51da5ecb3ef6d88b3c7f7b0b399a266b35ff266b25ec8e9b1f1f8aeb1838f47b158ad0fb0316723afe37ca7afd73875af8e44b8af359018af1d0a4eaef48215ae6ff2a8ada97aa9ad7136f2acd99b96ac584a90aba98afbab8e1314ab2b8525aaea7c7eaa7319c3aa6baa8b
  | 8, 10 => 0xd4d1d63dd45050ead428db12d4034cd6d3f99519d3f12e28d3ba0645d3ac0cbad358ca24d304bc80d2b37aa2d23eabb7d175aa0ed118e234d0c3bd27d0ab1f49cff609b7cee4c42bceca0d03ceb7c1d8ce904c00ce16f6e3cdef810bcd9702facd52d7cdcb884e68cb694c08cb41d630cab0ad57ca965058ca94fea2ca93785dca8c625dca5896e9ca1e5d15c98e47ffc972257ac92fe007c88323f1c87c4895c7abb727c77d5d96c753aa54c74aa3c2c73f73a1c6dc9e7ac6579413c613a061c5ca4838c58557c3c5825014c5742e9cc5547d17c52d073fc4cca2acc3e57ed0c3827a75c33bcbb0c3101f35c242cba7c18ac36bc169a7a0c165d7e1c14eeb0c
  | 8, 11 => 0xe7125d9fe6c3db03e6a45857e68136c5e64eaf5de5685c65e5563db7e50d18f3e4ee680be45de151e3a3bb46e3412cc1e337d007e286305de27df1c3e2182b15e1f09bdde1edd638e1df1b87e0b0bd65e042b81ddffd34dddfcb65f5dfb8f64bdf81d1a5df0b1436deae0fc1ddf5fcc6ddce86eeddba2f26ddb2f137ddae2572dd44ebefdc851221dc5b1b28dbff73e2dbe0235adb747efcdb4ac3addae1e332da70651bda5e734eda1ba67fda067d68da025fd3d99ad6ebd992242bd963f390d916e5cfd90e7f38d80e38fad7cf11d9d7c3a15ed7c1c93cd7a6873cd753c3f4d6d37c15d69e5019d696775cd68458aed676da41d6494dafd6363344d544585f
  | 8, 12 => 0xf80adb2cf7fa7a3ef7e5a0b6f7af6be0f7a272fef78cfa2ef779aaaaf6b00b97f6a010b9f5b49804f4ed8e48f4c886ecf4643038f452118af3c7c4c5f36e4cfcf29f8f19f29bf981f28c5bebf2894adcf26d989ff24622c7f2084b3af1af9c79f198da04f179c596f0715766f071128befb5a3deeee8ad45eeb98278ee18b783edacebaceda65fbaed71f1d3ed6973f8ed070007ed03ec8bece124ddecc677f9ec9f0221ec663512ec58a0dbebf3dd49ebe13684ebc5bbfbeb7d2b56eb6b0ca8eb5881baeb500845eb406b8feace13c6eac36ef1eaac3b0beaa4b7c1ea929339ea64a11fe9f309c2e9e3dfc4e9b88a37e95ac8b5e8f3ed30e892c0b4e78c552b
  | 8, 13 => 0xfffdfc59ff89d50dff652815ff33d146ff257e59feceb7ccfe5a0e72fe09dc14fdf7bd66fddc089cfc4e4806fc453af5fbd97b37fb8cf931fb1f7172fabb6945f9d0f0ddf98cef47f8efc2edf8350b36
  | 9, 0 => 0xfe971ab2f9554771f92dd199e5f2c308d43a869fc68acfd0c43bc065c02871de9437159c8ff96af68f8b65ae77cbd18269904ec944efaef63d084ce71957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3024406000008140480c0000182601018000005881203001aa01024600000009530080c006c10a0118000000000811020000000218202000011503880c008600c09180000000001210100000000042020000000000019a84228042a000014c510813038a108a010a801d921016215002188428042a0000000000000040000000004205d9410164150000000000000010000000000005ec9000b102800000000001840bb28402c84a007644005841400ec10a0b1088000000000000007b28002c80a00000000000e102
  | 1 => 0x22a86014600000000201880c008c10a03180000004544020300000a018a4060046085210c000000000000000000000006103000004a88040600000c504880c006a8140918000145450c9300000006a8804060016494048c000000000000018008500812300002306a90a600000000204880000ca192091800001a454403000000040a18406000008103880c000021862901800004040e20300082200146000016494008c00000000040880800812148030000000861884060000000038404000000003080801183240a300
  | 2 => 0x1b04280c6000060085038c00008a2804298000000354122000031880814600000000204880c00c622a031800000031406203000344a8806000035406048c00000000005081000003140e203003108a80c60000600d5214c00006a2804298000000059082000010a0101460000000c543080c000000004881000000080a200001b20b20a6000000000028404006a90a20180000411001230000000208804060021514324c00000000407101800d8504853000000040880406000001402880000ca880051800010541002300
  | 3 => 0x1b24a0246000046085028c00008a9a84298000000000c5102000000008220a000014c20480c00c090a01180000d521412300001322001c600000000003840c004202c4298000002028123000000000012202000011520480c00002802690180000314c420300000860044060060085018c00008002c8098000000450c520300000002022060065109038c00000010201101800852100230000000408244060001914038c00004c8a8091800010c500853000012a4a00c6000000085200800000021803101800000180e203
  | 4 => 0x1b0429086000005414018c0000a0a28429800018c41402300001aa808246000043108008c0000000040310000145511093000000080014400000180a048c000042a886098000000038122030031282a08600000010101880c0000218011000001a35440300000008280c406004300a048c000000004071000018c424023000000040a1a4060045540214c00000501c091800010121500300001322000c6000060115214c0000000280310000000204c5203000008a8084060000040048800004aa1820180000024500e300
  | 5 => 0x3188a90a6000045485100c0000001aa021018000001802200003284281c6000046414028c0000c622a05180001183248530000000a010a400002150c018c00006c90a011800001a4508530000000a201c406000010d00880c004280c07180001092150830000230648046000021140214c000086004031800001a5008530000230a090a60000000c500880c00001a8091018000045081203003188290a6000000806038c000084a1001180000580540a3000000c070246000036454048c00000010203101800991500a300
  | 6 => 0x2826a10a6000063109018c00008202c82980000852100e300000800b0826000045514018c00000000c0110180085510c9300003188090a6000051544324c00004c880091800018c4040230000300428146000065085048c00000000020081800d545085300000148a01c6000061509018c000082a8880980000d82140a300000000000000e000011501880c00c010a0918000041214403000022a8610a6000036416214c00004282c421800000052101200002324281c600005154c424c00000020201101800d821412300
  | 7 => 0x40501c6000046485210c000000102401000000201812300000008601c4060000085100800004281c0918000000050122000010aa21026000000015018800000001c031018009915002300001024000c6000043002048c000042a908098000000018122000000407024600000004001880c0040a1840180001085008530000282a010a600000010c0488000086210031800000043004200001024001c6000065105038c00000020a071018011821402300000000702440000000040388000000218609018008543084300
  | 8 => 0x8a00c4000061481200c000000202801000000020505203002028000c6000065101038c0000c2a1284180001852040630000132a2182600005254c414c00004aa1820980000855110130000312828146000026441038c00006aa80429800000051081203000000b10a4000065085008c00000c82c4298000119214123000010a030146000041504028c000080a2807180000854300a3000000403014600002140a038c00006c880031800008501812300000002a0044000043002028c00002c828051800010c21412300
  | 9 => 0x8680c4060046416214c00008c19203180001154304030000000a018a4000036440048c00008c88007180000952144030000000828044060042508018c00006c228429800011435085300000000502440000000040288000000080071018018c4140630000000028804000043108028c0000c622a20180000000100220000102400246000036095104c00000010009100000150500a300001000b1026000000004048800000008009101801154500a300002184a0246000063109028c000042908091800000003802203
  | 10 => 0x1b242908600000011430480c008c10a071800011921402300002320b1926000046095104c000080a0005180000003508120300132208146000065109008c00004ca80429800008551109300003188080c6000015454028c00008290a821800009910412300001b20a0246000021402018c00008402c849800010c214023000010a0101c6000046085100c000062a886098000085431083000008286080600000001403880c006c880051800018121484300000822001c600002140a048c00008c880031800018532406300
  | 11 => 0xa2a1040000000d5028800000010801100000d90590930000232200146000043085420c00002c92803180001893140a3000032a86080600000010d03880c00ca19201180000d821440300001b20b202600000005503880c008600c05180000841500a30000000a020a4000063109214c00000301407180000d9214123000022a8a10a6000026441100c00000ca2803180000002150820000318828146000036414028c00000018809101800854500e30000102a010a600000004d13080c000018a261018010c45085300
  | 12 => 0x84004400000000020440c00000006288180000510c9200000008a01c4000000108028800000019203100000000000210300000608144000000105018800000020a01100000002140220000000000802000000016404800000021a8090000000000121000000000188206000000030040c00002886090000000000c11030000080a004060000115210800000022842900000000010d10300000000082000000115018800000021a42900000002544020000000429084000000105430800000020a821000000025006200
  | 13 => 0xa2a18406000008504880000002184090000000430062000000080a10400000000041440c000000086081800004140e2000000086014400000010401880c000020003101800001500a200000008a014400000000010440c000022a40100000002040e20000000000042000000006038800000012a0310000000304022030000084a104000000101048800000001407100000000010010000000a418a400000011403880c00002022010000000255002030000080824406000000004840c00000aa801000000040006200
  | 14 => 0x4201440000000c9008800000028a4090000000354402000000082a0840600000000184000000000260818000000108100000006280c40000001040088000000080051000000032485200000004a004400000010d43080c0000212091000000021012200000008a90240000000d50188000000000408800000045485200000008a81440000001151008000000218841000000010440200000008081440000000810188000000182091000000043406200000000301440000000161048000000228649000000010406203
  | 15 => 0x42814400000001641480000001000710000000454c9200000002001c400000008102880000001a8429000000050508200000006a90a40000000d5104800000021201100000003000e203000000000820600000810088000000290609000000005006203000002a00440600000c50488000000288809000000020412200000004200c4000000041008800000002c409000000030012203000008200c400000000003440c00000aa051000000043084200000004a02440000000840388000000212051000000045002200
  | 16 => 0x6200c40600000d501880c000002c421000000010412203000004290240000001484148000000128209000000053105200000002a0244000000149314800000019205100000000540a2000000082814400000005403880c000002c649000000000080100000000009a206000014c4048000000192091000000041412200000004000c40000001054048000000080031000000043402200000008400c400000000003040c0000218401000000050484200000004001440000000c5028800000012a209000000043040200
  | 17 => 0xa0a084000000000028400000021203100000005250c203000006080c4000000016304800000018242900000004250c200000008201440000000d5210800000010a03100000004240e20000000a621240000000d540080c0000082031000000043085200000000a80c406000001404880c000010a0710000000430412000000080804400000004103880000002020310000000515092000000080a184000000144424800000021a05100000004040e200000002081c40600000c1008800000020807101800004000e203
  | 18 => 0x6a902400000008131080c000018209101800005050c203000006a004406000014532480000000aa40100000004148520000000208144000000115304800000021a0910180000000051030000020824400000004100880c0000282429000000041002203000008a00c4060000095410800000010a80100000003100e2030000080a1840600000c101880c000018a429000000051081200000000b212400000005540080c00001022090180000314022000000040a08406000011400880c00001aa401000000040485200
  | 19 => 0x108200000000043440000000006288000000000851000000000218200000000041040000000008488000000000c9100000004288240000000c53048000000292829000000042485200000004098240600000c001880c00001aa409018000015012203000000a81c4060000115314800000010a821000000041412203000006a00c40600000954008000000000608800000051481203000000b18a40000000c400880c000000007080000000004110000000209084000000115104800000000080880000003040e203
  | 20 => 0x40040c0000000820818000000105100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc0b00811030020400f038080380c0180d0300b028090200701805010030080100000
  | 6, 0 => 0x24180901304c23088210801f0780b0181d0240c0701b0601a060090641306017058150501300812
  | 6, 1 => 0xc80c04831050300b82b0200c0bc060b82d0b0140b02b0a80005c290a02702409018080981203025
  | 6, 2 => 0x104400003f0f83b0183d0f01c0ec14050390c4220883a030390e0000dc2b0d835000340243302c00
  | 6, 3 => 0x1404a13c4c0601f0504e134091304b128491201211c020244605009114211104305c0805c420f818
  | 6, 4 => 0x16409048090244a1282503002024080884e1344e0745815c5604c551501307c0b14c21148180a451
  | 6, 5 => 0x240c0300b0083c02c170080918831184601280017c080605e00818174310885c16c5a0480c05c55
  | 6, 6 => 0x1c06f1146e020290480906c6d06018030091b06b1a80b0c4690e46819c66194640241205c0618063
  | 6, 7 => 0x1d02a0243108814020390301802437048000306f058701cc4a1c82a1bc210300c16c180087102009
  | 6, 8 => 0x4809000821e812204801fc7e0ec7d05c120507c1f0281ec060247a060791e00c1dc141d8750c40c
  | 6, 9 => 0x2280b2248801802024090204a024211f0120481221c1a0484a04c860c408000022140b0201821083
  | 6, 10 => 0x12802248080e8911f09023c0c0241c0480b05c0202c1a238310487c0001b0301223408230670488b
  | 6, 11 => 0x542240b0509a02c2a264080c4091189802c9702c0c2580c254140dc940300c060930180c0c400
  | 6, 12 => 0x128140484a2787b0c4090600b154120189d12825000020508e2700226c45030171fc06008700b809
  | 6, 13 => 0x130a7060a6074721840c250a517c890484a024091781418400048a428ca2018a11c0a00580927c08
  | 6, 14 => 0x2b812128221284a0481400800048020e412024ad0244a074141508e04864074ac2acaa1a4002a4a8
  | 6, 15 => 0x1ec1201809060392d43a030002d017000b316896030062c86e024b1168120248d2c0af2100c01884
  | 6, 16 => 0xcc061f8bd0841a2f0120884a2ec02020ba2e4b8284b71d4511284a0480c0bc12018022d84301891
  | 6, 17 => 0x60120204e048551a43905c1700894304c0024bf0484d0307b04802048090587205c162f84508445
  | 6, 18 => 0x320c71f802084b70f8c63143b11c1b008c40240c2e4580080b200c30605404c5604cc20d44a0504a
  | 6, 19 => 0xd42205c4a33c080244a3380c1a012334cc32c13030a2030ca07812324120080b02402020140246c
  | 6, 20 => 0x802048d4128020880234c183484a094371c01704c093440c0607006c3c0247f018d02a8aa0c414
  | 6, 21 => 0x35c4a094a9030001cc1203000030021d8001f0250181203066358183549f05c1302409268371284a
  | 6, 22 => 0x8182487002c393784a02c09024dd2b870370062480c36c3c0301736818000d93607c0300202409
  | 6, 23 => 0x3941204ce41c86738ce2058120307c048c10840c0ac0c0b8690002a384001c0e01c04302cdf0e402
  | 6, 24 => 0xc40c19c12030060c4183547c0dc1404ceb3a8e93a01f39c0c0500c0007b1b0e60c4282ec4a0e40b
  | 6, 25 => 0x314f52f4f43cc4a048f202406024bd024a93c4a927c220881c0689c048171f0f03bc023b8ed130ec
  | 6, 26 => 0x128fe3f4fb330063f0fb030fa018a62247c32431008a510cf9094f82f4f702c0802cf60201731817
  | 6, 27 => 0xfcaf070020506740d020e41804c1432c020080b1f008018ad4041400900048131a4fd050131ecff
  | 6, 28 => 0x5a420ef0181a218120e4cc030180940c1bd07048d3114084182201905070d2210024102e02c31
  | 6, 29 => 0x48121684e0240b42c0913002000360083c1c8f2050024284a0ac3c0a860424024041b0480812809
  | 6, 30 => 0x4400c0c4dd05c4743d0e43431020353800211c130490c0300c020a908809048dc060fc0ec06360c9
  | 6, 31 => 0x60560e40c10c3119512048fb030060484a05813060082841200809024e40303b0f0120191144006
  | 6, 32 => 0x46009024d405018128180ad172146108472060090942204caa0241b45861454081ec610500845113
  | 6, 33 => 0x1fc02048000241833c31360210300c0207c0784a0306f1e11c46cf706402469190081d048121385a
  | 6, 34 => 0xa0564883b0ec0202008030912980c0dc2829521030064811f478090711d0308d098390488026c06
  | 6, 35 => 0x18124a1270300b0c4e300126024092bc09264124940c0012448cbf000cf048a12b4130180643c43
  | 6, 36 => 0x4406000873488b70247c024311c12f4b83902c024b4120b92c4ad2a4a4120c47601831128060ac00
  | 6, 37 => 0x204e0490e4343304935138123c93405133051320c40b1280b050090180c4c4ef0e4170240002530
  | 6, 38 => 0x1fc162a05d4ec001d00c0f031000ff1f13a030083f012025390485802d2e28400061383053708536
  | 6, 39 => 0x31075103e2894350800021414ac124381602d400e408008130081207c124fc004081f4f93d0493c
  | 6, 40 => 0x49494747b048170cc3a180170c4600086f064140006f14ccb52147518ef1a42202c130308400145
  | 6, 41 => 0xc42505074158090300619c120884752d2123406438314e813234180884a04831528a40081201892
  | 6, 42 => 0x1000c0083e048080ec12018940983c0194d05d4c2440c0c4590c4092a0911f0a805c060587002402
  | 6, 43 => 0x4c130300254014160580a8a853c0808809148180241253870024bc290a2018bc0240c390131284a
  | 6, 44 => 0x4816024fb04c16441552a80c078025504706d53440313ed52078fb06c0911c02544310d40204817
  | 6, 45 => 0x574f25715b1295a0ec8202158000350300856412560123bc0c05c180081455d210e5564407c04826
  | 6, 46 => 0x584023f0a1138000c4002a41253c310196010c0c0243157c1802c0c0182e4f95e098001fc2617425
  | 6, 47 => 0x500b13012200255200c04c4a4096305c940183d0006d0ec3b0d562248cb1280c1284a030ff08802
  | 6, 48 => 0x59018008c110c6c28c0c05c090000804c0900002021070e01204c510080000018020120887c01839
  | 6, 49 => 0x48330240806017439690180c0cd68018180700004c0c06909020153040c0184e0208c59d6659409
  | 6, 50 => 0x882a048092a07c5c09f5bc0c05c0b048a1030685b8090016d2a16c5ac221c8125a8a90500b2a022
  | 6, 51 => 0xc409048200c42203002024170480c5d00b0497302c09009675c88d5c566008701d0172680901870
  | 6, 52 => 0x120a304c135340c5e8060241708979049781e8251857702cfb250e40b80c12976154cb1817525091
  | 6, 53 => 0x1280c030172f018024675f0121284a0501f154095ec02
  | 7, 0 => 0x61c021b01860d86614090cc1823438610f660d830c43102182604096006c02422344081d97f5f97d
  | 7, 1 => 0x645906380963c5c47431050140258e02017170026398d0098c018021098b024026287c0e18903188
  | 7, 2 => 0x6758f6718366c67669836641800998008020219765995024120080c1d99400818009930199228491
  | 7, 3 => 0x58e300822234081d808020b76201404c086844c03009674180084c63d84680091d99f6782567583
  | 7, 4 => 0x698940e45a4cda569018051a3688090e4093a8760e46b020f66880907009030181702e0c40906899
  | 7, 5 => 0x6c5b05a0092dc0c0edaf6b9ad021ac3e0020184a6acd10c5aa02da902da8024093a98105c9169c08
  | 7, 6 => 0x6f1bb6e8026e5b9024020e409008396e1b76d9b5018cb0242a089b26d0020180c6cdab6c80247431
  | 7, 7 => 0xe4090487c705c0609bf128096f80602c170258013009031a938db2009336304a0084a6f4f004c99
  | 7, 8 => 0x240c63c0c025c86b8820087666dc771818031c50c5c4679b73a80c0240270c08114140a1c21d9b7
  | 7, 9 => 0x285c33c018009bc024f0048e3009cb019ad0200c0482a40c080259602cfd7287604dc904c8d0c409
  | 7, 10 => 0x630080b82e00899740310241802d1d6e40873dce2dc0966061735cc6a5a8024090c4690203140c91
  | 7, 11 => 0x25cb750390f8fd2642e0c51c689d365c0c6dc3b3f45c030b774998008250098362400235b2009d1
  | 7, 12 => 0x70c43024020cda90240b051987307675dd616822618087217e00091008021d84a1280b02402689d5
  | 7, 13 => 0x24220243174d83744060083102ddc2dc170080976dda0b981088331ec09024091d9d970c18689d8
  | 7, 14 => 0x959e679e10c40b1f008780020084c0cc09284006180c025df600096b4990c409679de7746b02110
  | 7, 15 => 0x2a00202cd104c0928400715ba000096b998031ab024cb6780c02017009ab6ada9031e205c0c285c9
  | 7, 16 => 0x4c096f0391d9dc61de60604c795b70000c7900c04d58679e3008457103166c090c402171c85a1aa
  | 7, 17 => 0x679e904dc1024850600200097250086b80978422025e8688096ade76784c04c9424409624091d809
  | 7, 18 => 0x49b80240b0680c67400679e07b1de66002008390009470d94025eb020381d9ea251c13f5ab03014
  | 7, 19 => 0x114387b5be03009234310080817008728390241271d8e0e51d030090081f03002030d1025bc05c39
  | 7, 20 => 0x5c80202c027bcf60240206129624140f8317b4020080b009ee1300867582009c1025ce0b9d3711ca
  | 7, 21 => 0x38c4a095f6018096e809678097d4090000b089b97d07663c026adf37c809245f10c5f075c3802413
  | 7, 22 => 0x6f87605c31024317f1377ed9d025fa03060128310c4317e40c024760250f00196009831d9f87ddca
  | 7, 23 => 0x1300202c06721ff620317385c00031688147f80262060025fd770ea048990c47c024130208267d8c
  | 7, 24 => 0x6e44a0e00926409814026780938e04009ea80c4a0085c0e0020880967202806004cc706740864809
  | 7, 25 => 0x243e824003a9980e0b71d8370ec170fa0866d9e024020e0f0162070e2060240260c3b0180c03009
  | 7, 26 => 0x25c990080c02409830250f9d57b1ff82c090e1b2025ae3f40219c2e0ec5c828080080c6c98803039
  | 7, 27 => 0x704c0c409008097040c06802009cc04c0c0497d7958b6600278ddb04e0e4740202476008080260d
  | 7, 28 => 0x3ba100319d83c3173d98019890b8090c5ee0e46b758080302e025db674083c0080504266c094cc09
  | 7, 29 => 0x48380dc09474080242a38e100799e02c02025980e0080e40963da28480c3440963c39021980ba11
  | 7, 30 => 0xb9833a8021ad9867a06676170e4970e616008386100220a1574c1685009026130319f02402031a1
  | 7, 31 => 0xc5338745c6600c818220319872c02870097244c020090261b661330261a008028644a0219e77218
  | 7, 32 => 0x2831de020221d81440c1301817020096a5f96e4080257e060087b18e878f002409049b91d802
  | 7, 33 => 0x199f4cd8f60c4a78c4c6e5b7050020600988831022210c6200018487c090098f0240c610086e402
  | 7, 34 => 0x208547624032140e00902409662230240963d890001361809020f60e417660020241d600fd01897
  | 7, 35 => 0xc4380e40c02413024136305a0302e02409025fa00a266c5c308a250e0f02dc31026177040202408
  | 7, 36 => 0x4cc0c780020080602031031030002505e287b80684df6678096ac021d80802627128fd0301202400
  | 7, 37 => 0x3038030380098343c3167806009c90e409008fb0258e009f70250f008c40600900a170261883802
  | 7, 38 => 0x300c0c5c10c40c3445c6a04c19ddc79c130080900a140c409094090c48d0088d19dd200a290b809
  | 7, 39 => 0x311f6b8098a81a38c45024126600c0e44c6acc10c59802009000096d03119c0802431245c302002
  | 7, 40 => 0x9fd66008795fe7957e0e598666020e470070097d62b06818708062440c0501840c910719319c09
  | 7, 41 => 0x8b994024396bddc2dc0905008748318b40662008845af1ec1c6f0086e61d00a2c0501a3a9ca04808
  | 7, 42 => 0x1c9ae63db940c8d0a8028148d704220244c050093e812008092640938c1226408000021095851809
  | 7, 43 => 0x1817061a96a4f01d87602cea3c0380080c8c438624f0008090cc0c0f02a022306522f4cd9e74038
  | 7, 44 => 0x8cc0902476032320220b8947c6ba0867809688091adca4fc7c606226f00c0202224409128090a891
  | 7, 45 => 0x8dc8d2dc4a0c4f07b809738380080207c17008080ec138d84a6dc096de35071c88d0140c4fa02ca1
  | 7, 46 => 0x77e0c1d8470c5ae030310080200a386ac0910808129ed170080300265039265a90c4f80209904c99
  | 7, 47 => 0x21838ec0002009008180c43904db770c317d59e0c4096e5c370e3a030227c439252390c57d02408
  | 7, 48 => 0x6481705e3d8961b678763f5c8185986741d00a2a604386f07c030020323c0200c6746b1c1860e42e
  | 7, 49 => 0x70da28b202024370504a0080964c0b8999e7600900808704001719e030090319847c31075982857e
  | 7, 50 => 0x688097e58378c090e409025ca008020005a0e439030126891f0d809025986899f009800c40c8f81d
  | 7, 51 => 0x8604c8c40b168124a5e20243938c020c40c1687b009ca78c060080202c0816a132099c1c1f502413
  | 7, 52 => 0xc44a0258b1ad1d32c09000091f22b021e47101402c0077039024395f9cc024020259e0e40b019e5
  | 7, 53 => 0x8fc3901809114d1024021d8094cc2205c5466925008762dc091f0000c62d00813344136d0091d989
  | 7, 54 => 0x2589031a90300202439024186363062402021c834408009eb114027540203009688391d80c6d180
  | 7, 55 => 0x203e0259b0304a0264200802024169059800002031887c8099003103038114256b80b67a031d817
  | 7, 56 => 0x4c46b0258e6307602402660020e24404d89818020263590c7b0600900994129bc0085c0093302418
  | 7, 57 => 0x621b404a4686c09621a70300c915ba0240940c18094000c40c0958e6100200a070c45c0080900802
  | 7, 58 => 0x9200217247024020240959594048096bdca089296bc4a0240c024027380902c096118e660086c802
  | 7, 59 => 0xe42e0504c0e00905c0902c1874db91d8310c40c92809020fa661db674080199b9240c009b90c588
  | 7, 60 => 0x2070018211ac094cc0202009024851c1883458f024310ad8f03002009b9475ca08802310021f009
  | 7, 61 => 0xddcc008121a5c9020386b8027200203070024120080c92c13008083e9cb724143440605c0800983
  | 7, 62 => 0x25fb691bc04d9331014688096b8e300808749ab7607c0e00677837075be65402024086024c0c61b
  | 7, 63 => 0x2409050090e414605bc3a83905039024f672c251d8136304a0e5aa6cda243da2008370184a025b2
  | 7, 64 => 0x6798b235c96ba176e421651c1624023c03840cfd6607603002008066604a38dc8628310243102600
  | 7, 65 => 0x818941e093c0602c028243993809008020258f3c0ea0e40b62c312dc0993409020098342200809
  | 7, 66 => 0x809008380243871c3c1d876025ca0201f170000b802234171d80c2442e67a510c5bc0240223402
  | 7, 67 => 0x689893c00c02653245a20240c948d1612373444a6a4021284702c0881184611b3000080257f8f1d8
  | 7, 68 => 0x21b701808955dc7c98c661c30201395099820090019b3f5ab645986a44c2dd8c008060080902491
  | 7, 69 => 0x2409030990259e009b70240902595610096f98c024098b409728220c4020222a85529008e3009cb
  | 7, 70 => 0x1280c11c0818022009c8604f00204c024318b02e130090e42e0481400a566249902ddc1d80968800
  | 7, 71 => 0x51331d81400a228dc0970e577c4764cd336f0188f1f863da5024091da010240938c6f0e5c36e630
  | 7, 72 => 0x746038d4316a408905768c40c7fc12961a23a9830a8392640200802009b002000021c50300c05c39
  | 7, 73 => 0x1d9dc250a96eca90c418911dc008096f44a025ff1da0d2a40602009025c8761990e00c0240219c09
  | 7, 74 => 0x964146a40c009f90500900808031ba3c00270c311801c0084c6040206009674381304a04c0c7f133
  | 7, 75 => 0x94c5c6b8766784a0c4086bdc689802088001a43e7040903235678120e1a2210081f19e04c1800806
  | 7, 76 => 0x5c097480c0202a1a5e1024082359e030023ec0296813009d21d9b7625b97483c0240c6bc6965c06
  | 7, 77 => 0x9ae0886c1ac092dc38008910087602647724027dc120080200a078219e025bc008180088f030b7
  | 7, 78 => 0x5a1a2024003f40c38c0c00802009b91d9d0048136a0026a44323402129d402dd602d83049b90c5c3
  | 7, 79 => 0x8ac990019d1acb712a57170120e5336e809130026f0175f5b9025a863d9d021e574c0267402625ba
  | 7, 80 => 0x9386b82031660380201291c0c3c03c0e19d674020262502476024ea96c386e431025e56dc9102099
  | 7, 81 => 0x6046b60c31170430e038604081d80c008021ac090c408030080c5e904da2970146e4310f0096f809
  | 7, 82 => 0x25e30e009009f23c0090000b025df031840c4090943979d9b3c0020e00963c0247dc3008999103c
  | 7, 83 => 0x804380258104d10032530318c009b2024458fd1d0e0f064c0972188171a96540c0200c0243104809
  | 7, 84 => 0x80211c0c631ff7fa5e02c0904a250499e3ea10631b76625d0240611c09026443d8008683800809
  | 7, 85 => 0xb8aa67d9802c090c402030096623c674470e44a00989668090c40b021b900a3c6600c97c4a02408
  | 7, 86 => 0x7cc8d021a20091d0088d0e0086a0062343885c14660097400c00a3c70c3900a0e0259e6107603198
  | 7, 87 => 0x301438c910e45c0080900812980910080b0b8097e40c1280c00800690096019e0200c6600202402
  | 7, 88 => 0xc59e8419e3a8096ea076680000a010323b865b2638137241408998024d10942e030080e65f34409
  | 7, 89 => 0x128098e8083c00212876020170c4000e4ca02099024626b5846343926431030380242172402985c1
  | 7, 90 => 0x266202409060092359b025ca678b7021b9638091d9ba031f966002639d90880902402048021ac38
  | 7, 91 => 0x25b4244020c58f024000c4fd85c130240c1299b0098f05da90cc02020080088260c0007c0c3c002
  | 7, 92 => 0x98e2704cb7030395f99e008029440263db7048a166c090200961031024090098f128098903168818
  | 7, 93 => 0x9200200809781ca78d680c5b30c4020480c265a9678096b8099919e4cc140082e70d8f6acf000214
  | 7, 94 => 0xb9ba75666771988419b994120242e0e47c180430f9c36b533248380248b8b5c19641200876025bc
  | 7, 95 => 0x1700264d9e1da560e43919c6c250026e80c0c5cb8a40c01843625d41b1b76f008771af000090e439
  | 7, 96 => 0x20020200c4cd980c4250e4ea5f80904c310c409008090240c6bd8e7047c10c000e1fb026678c133
  | 7, 97 => 0x6f8096540202402600006ba530084c00a006ba6870dab0e4766e43199c00344020c40c021dc03031
  | 7, 98 => 0x8d00260dbc0084c8cc0c0080c788020182b6780c0c40200a17024091720d0259872a698d40902431
  | 7, 99 => 0x8adf3662380e19807c02704310240979181019ba025c96ea09030940323b0244a9a984051bc1318c
  | 7, 100 => 0x8090600c008021ad986782203009021a4171d61d9f30e4396b9ec024080240c264d1021b716a6b
  | 7, 101 => 0x60a3426406062151d80b725eb02633031c8728080c402235ff02409728b77cc12690f62141295c09
  | 7, 102 => 0x4ccfd1ac0c1d8910e0fd04802128086e44e0083877812030171b009009896900c020020c63d0e26c
  | 7, 103 => 0x7e8130c66e021db018f00c4451ae4489262765810f860050316be6d0000900808024088e2140180b
  | 7, 104 => 0x6801f0323d89c39764091f1a275183020310b998170997a9980b80c07c020c400020b70e19800809
  | 7, 105 => 0x3c01401809021b40e00607e4e78c02668026748d9b8189bcb276ce56f81f0c40c40dc8030020e402
  | 7, 106 => 0x6e402128021700c38d849a8028a41867809009330b85a6067000802009b06881c72194031036745c
  | 7, 107 => 0x7dc31024080084c130603e009689d3025dc025bd7708d025c1021a2021b98b5c3050259c4080b899
  | 7, 108 => 0x6603101a100e0080240c6ac6f4cdf700998244130240c8d8098c060889891da720e04c051837f422
  | 7, 109 => 0x60091d83102431020080e0760e00c0311d9cc0903009129dc70c4a71a0505c18764091a460025f5
  | 7, 110 => 0x6c96878c381d9d7009337fc990c4098dc0900a356c9330080c009fb2dc090e22d1300274c760240c
  | 7, 111 => 0x1d80b720027a80202402052740c40c128180740c800021d80b026304cc080220b04da2660026a412
  | 7, 112 => 0x9d5a06c80962008714088246b8d4090c4020e4380240c025ce0e6082a00c3e0066dd810099e0e000
  | 7, 113 => 0x1a2020319dcfd024020482e3c00970c31024090258e0b802009a2024096e2760e018
  | 8, 0 => 0x87600a7a009ba00a79984310c5ba0098c00a6100a3e008090083100a3e024020c4020240900a78
  | 8, 1 => 0x258e9fa10030389f4386be7a0e4090327c9e661990389f00900a7b0e1cd9e1888f9da026656ea3e
  | 8, 2 => 0xa7e640310c67e8400264c3900a649fdcd0c402842650c67c025b264031769b299031640020c5da
  | 8, 3 => 0x6e5a88fa78009930c59e9e5b90c67b9fdd89ea69008028f8098fa3e63e659f590008396bc096bc09
  | 8, 4 => 0x9ec098f9cd9940c0267f025af9f9af9f1a8008026e5af9f808026648f9d8024090c40264d90031da
  | 8, 5 => 0x20099e27ea003102664025da9e9980c678768099fe690098e9a5d863831a04029ea809e67c8418e
  | 8, 6 => 0x67665641da025af622619e5907627b024029f0768f80900a656bdaf025da021da008319fc0202402
  | 8, 7 => 0xa067d0263e009af768319f809642699a4086ca6473409640319e5a29ee7c0259303038769900223e
  | 8, 8 => 0x9fe7c009900e431020389863e049939ec090c5ba0086b8fa7e0c4760328163e7f6be646bc02a0669
  | 8, 9 => 0xe431840311d8026a0097626102661025cd6600800831025900c402021b9762100098f024390c409
  | 8, 10 => 0x802768026ca7c0e1cd008390e27d0c67d991af6bc38621da62002735cd1d9888f8090098898476
  | 8, 11 => 0x63daf64c0963c090c58f64009640020c5900c59da01930c59364031009b29ea7d0e4318f9af0c5b2
  | 8, 12 => 0x6427a03008008316be69674399f0310c5d86a0399e1b90c5af025b96a27a6a1986e4318f9907680c
  | 8, 13 => 0x24760c63e0c4310267b8f831031af9968064280008020240967802024099a5a89f27800831025a2
  | 8, 14 => 0xc409842780246b0227e64e799a67b99009768098fa7c986658f9da025da025da0c409a02790e67b
  | 8, 15 => 0x25989f19d025cd73409674099f8310258c6be649f679009af0267f6a0099fc09025da985da73665
  | 8, 16 => 0x9a4091da613440202409025a26400968809025a8688399fe7d021af64c02689d867431020020c409
  | 8, 17 => 0x9f610661af841afa0a7c0e0080c5cd1d809026649f40ca09a8008091d831640311d9d864da29e809
  | 8, 18 => 0x6ea809f409678020c669a000c9e2616423e0c4390c40964e7a0e5af840090c409024086a2800e402
  | 8, 19 => 0x64c310c4090080c025da8fa659f0020243863831760029f5af0240ca000804802049da9a5a873678
  | 8, 20 => 0x9e27e9e23e6419899009a019864e7a00a7a6627c0e5da9f8021ae618fa100c59002679640026be7b
  | 8, 21 => 0x678d164c029f4310099e6bc09024318f831025cd9f67f9e0319f5986bcd176a7a631cd00a610c5a8
  | 8, 22 => 0x768390e63e6400900a659e439030029e61064e8000a7b00a800e63e9a63e761a20099e64261995d8
  | 8, 23 => 0x9fe7e9fe796bc021ac76990391ac096a27e1ae7e7683900a64992109e67e0c5da9e6826a27b7698e
  | 8, 24 => 0x84031762650c5d86bdbaa01980e4310c67f0098c0267f660316403176031024310098c0240963009
  | 8, 25 => 0xc408a05da9a4029e831689a2689af008d168809344319e0020e1daa01d8030d102590008090c598
  | 8, 26 => 0x2669840310083102402a0a7a6428202681a0a78008319f00c
  | 9, 0 => 0xe4310e4390e4390c4390e4390e4390e4390e4310c431
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 2 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 4 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 5 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 6 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 7 => checkCutEntry dom_57 roots_57 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 57 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 57 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1226 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 1216 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1226 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592)))))) (range_split (range_split (range_split (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 (range_split z6_720 z6_736)))) (range_split (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816))) (range_split (range_split z6_832 z6_848) (range_split z6_864 (range_split z6_880 z6_896))))) (range_split (range_split (range_split (range_split z6_912 z6_928) (range_split z6_944 (range_split z6_960 z6_976))) (range_split (range_split z6_992 z6_1008) (range_split z6_1024 (range_split z6_1040 z6_1056)))) (range_split (range_split (range_split z6_1072 z6_1088) (range_split z6_1104 (range_split z6_1120 z6_1136))) (range_split (range_split z6_1152 z6_1168) (range_split z6_1184 (range_split z6_1200 z6_1216)))))))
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
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1865 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 1856 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1865 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448))))) (range_split (range_split (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)))) (range_split (range_split (range_split z7_688 (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784))) (range_split (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848)) (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)))))) (range_split (range_split (range_split (range_split (range_split z7_928 (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 z7_1024))) (range_split (range_split z7_1040 (range_split z7_1056 z7_1072)) (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 z7_1136)))) (range_split (range_split (range_split z7_1152 (range_split z7_1168 z7_1184)) (range_split (range_split z7_1200 z7_1216) (range_split z7_1232 z7_1248))) (range_split (range_split (range_split z7_1264 z7_1280) (range_split z7_1296 z7_1312)) (range_split (range_split z7_1328 z7_1344) (range_split z7_1360 z7_1376))))) (range_split (range_split (range_split (range_split z7_1392 (range_split z7_1408 z7_1424)) (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488))) (range_split (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552)) (range_split (range_split z7_1568 z7_1584) (range_split z7_1600 z7_1616)))) (range_split (range_split (range_split z7_1632 (range_split z7_1648 z7_1664)) (range_split (range_split z7_1680 z7_1696) (range_split z7_1712 z7_1728))) (range_split (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 z7_1792)) (range_split (range_split z7_1808 z7_1824) (range_split z7_1840 z7_1856)))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 430 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 430 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 27 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 27 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (8593994265724482112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_129743__k11_aux

theorem PEqualNP.Outside.V_meta_129743__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8593994265724482112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8593994265724482112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129743__k11_aux.upper, PEqualNP.Outside.V_meta_129743__k11_aux.lower⟩
