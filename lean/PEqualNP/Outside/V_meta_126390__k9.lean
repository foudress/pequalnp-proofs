import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126390__k9_aux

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

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0x3300000033000000330000003300000033000000330000003300000033000000
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0xaa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xf000f00000000000f000f00000000000f000f00000000000f000f000000000
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xff00000000000000ff00000000000000ff00000000000000ff000000
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x33aaaaaa33aaaaaa33aaaaaa33aaaaaa33aaaaaa33aaaaaa33aaaaaa33aaaaaa
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x33c0c0c033c0c0c033c0c0c033c0c0c033c0c0c033c0c0c033c0c0c033c0c0c0
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xfa00faaaaaaaaa00fa00faaaaaaaaa00fa00faaaaaaaaa00fa00faaaaaaaaa
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xf000f0c0c0c0c000f000f0c0c0c0c000f000f0c0c0c0c000f000f0c0c0c0c0
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x33000000000000003300000000000000330000000000000033000000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf000f0ff00000000f000f0ff00000000f000f0ff00000000f000f0ff000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaa00aaffaaaaaa00aa00aaffaaaaaa00aa00aaffaaaaaa00aa00aaffaaaaaa
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x33eaeaea33eaeaea33eaeaea33eaeaea33eaeaea33eaeaea33eaeaea33eaeaea
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfa00faeaeaeaea00fa00faeaeaeaea00fa00faeaeaeaea00fa00faeaeaeaea
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaa00aa33aaaaaa00aa00aa33aaaaaa00aa00aa33aaaaaa00aa00aa33aaaaaa
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfa00faffaaaaaa00fa00faffaaaaaa00fa00faffaaaaaa00fa00faffaaaaaa
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf000f033c0c0c000f000f033c0c0c000f000f033c0c0c000f000f033c0c0c0
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfa00fa33eaeaea00fa00fa33eaeaea00fa00fa33eaeaea00fa00fa33eaeaea
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_26
def pairsG : List (Nat × Nat) := [(8, 24), (16, 24)]
def r1sG : List Nat := [8, 16]
def r2sG : List Nat := [24, 24]
def mpG : Nat := 0x3
def pool6G : List Nat := []
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 1 => 2
  | 2 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0x99214f0f0da78d9f
  | 2, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5000500a00000101010128280005040504
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x68882
  | 2, 0, 0 => 0x623
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 10
  | 2 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x109
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 2 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 2 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_26 == dom_26) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 2 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 2) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 2) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 3 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_26 goal_26 := by
    have h0 : isConstB dom_26 goal_26 = false := by decide +kernel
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

end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 3 := S_26.noCircuit

namespace S_41
def pairsG : List (Nat × Nat) := [(0, 1), (8, 9), (32, 33)]
def r1sG : List Nat := [0, 8, 32]
def r2sG : List Nat := [1, 9, 33]
def mpG : Nat := 0x7
def pool6G : List Nat := []
def xsM : List Nat := roots_41.map (· &&& dom_41)
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 1 => 2
  | 2 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0x877741907f08b09b
  | 2, 0 => 0x80d00bcb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30300000000c0000000c030000000000c0c00000c020200000202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x40882
  | 2, 0, 0 => 0x1183
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 10
  | 2 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 42 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x4430
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4437
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 3 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 3 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_41 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_41 == dom_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 2 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 2) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 2) (h : RunD dom_41 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_41 roots_41 goal_41 3 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_41 goal_41 := by
    have h0 : isConstB dom_41 goal_41 = false := by decide +kernel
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

end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 3 := S_41.noCircuit

def isoMv_44 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_44 : Lower dom_44 roots_44 goal_44 3 :=
  lower_iso isoMv_44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26

def isoMv_56 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_56 : Lower dom_56 roots_56 goal_56 3 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 1), (2, 3), (8, 9), (8, 24), (10, 11), (16, 17), (16, 24), (18, 19)]
def r1sG : List Nat := [0, 2, 8, 8, 10, 16, 16, 18]
def r2sG : List Nat := [1, 3, 9, 24, 11, 17, 24, 19]
def mpG : Nat := 0xff
def pool6G : List Nat := [11038235301889, 19868822280193]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 1 => 10
  | 2 => 12
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xd7018bcfd177304b92a8675c8fd50cd0714beb7e286f92ca244cadec213dad19172ccd5f049bf4ff
  | 2, 0 => 0xcf99d911a61acfd3a36b5188659a41e0457b74233936597226ee062926cb78f12262ba4d101a6704056efd1304f6c548
  | 3, 0 => 0xfe59022bb57ca977a43d789957bfa6844a5e9c753e65793b
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303f0c0f0cf0e0e0ef0a0a0ac000c00e0a0a0af000000a0a0a0a
  | 0, 1 => 0xf0c0000f000f00c0c0c0cf0f0c0cc080808f0c0c0cc0000003000000
  | 0, 2 => 0xf0f00003030000c0c0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x22c9442224808221c8c4229088320888202
  | 2, 0, 0 => 0x205a605009c089a82030c006f700c0f0105203239a6023482039b0203
  | 3, 0, 0 => 0x938074919c04005a03031c03905a0493a004
  | 4, 0, 0 => 0x939a04
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 14
  | 2 => 19
  | 3 => 24
  | 4 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6d9e920010000000
  | 0, 1 => 0x801c92f200920000
  | 0, 2 => 0xe06080
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6ddeffff10b748b7
  | 0, 1 => 0xc85c92fa92da0048
  | 0, 2 => 0xe86880
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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
  | 2 => 3
  | 3 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x6d44a6075536e9f62d7eed9a
  | 3, 0 => 0x9d277db1662eab1f2668f2b21327a5fb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 3 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 10 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 12 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(2, 6), (4, 6), (8, 24), (10, 14), (12, 14), (12, 28), (16, 24), (18, 22), (20, 22), (20, 28)]
def r1sG : List Nat := [2, 4, 8, 10, 12, 12, 16, 18, 20, 20]
def r2sG : List Nat := [6, 6, 24, 14, 14, 28, 24, 22, 22, 28]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [11038235301912, 19868822280198, 13245882046470, 11038369519622, 13245982709766]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 1 => 19
  | 2 => 52
  | 3 => 45
  | 4 => 17
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xfc1151d1f80fe21ec1d64b40c1a5c752ac284a75a8ab0e20a2a2deba8adf8d9c8952a650826e54997f3da934680f7b695fa496a45c02fd321c25e0b713f667f7108e1a8a0d3619fb09856bbb
  | 2, 0 => 0xe8cdd75ae884cb61e65a0c41dfded7d4d433e4bcd2189668cee7eb03ccbde114c6b5b1aec1d64b40bf27ebaab82aab45a2ed955fa2a2debaa212af2ca1a1c11fa08391889e7115ba92a55c968d8d986e8c933c6a885d76f587b3d5fc8505766683b76998826e54998086be337f3da9347a5de98472c270816fdf3e8968806976652c83b063a0a9c65f8752a55d167eb4484bdf55424b9b38422dbf663c3f611e2f5079c52c1d6b5a23182eb222a740a5207a6a8b1bb5ac641a014d1814411e9c13f667f711808d0f02aeea07012202bb
  | 3, 0 => 0xec623ba7e65a0c41e5e91e34dc3d7e39db700631cd2ecf21cd09d3d7c6b5b1aec1435824bfe12e7cbf3523feb249b729abc6a8f0a35bc42ba212af2c9d32ef7c8de8b1d08c933c6a8b0fbcc6894fe97a87b37cba837db745708105296ed5667b6c6b62a46aff7ed96a1c7cf45aa792f55445481150ed4782414895f53f6b3ba33d4dffb63bc70fa539a5a7ab36044e102d73ec1c2b6f23c120d6c35a1b9aaadb1a723b2516d5ecb4165ff37d136638690ae0a10a
  | 4, 0 => 0xe7827bf7e65a0c41e17a4c91c84f0f71bc639874ad69f779a757d74d8908f220586372364f6588613c68d64536e74ff536044e1034c5e7fb268f641115927b750b530cbf
  | 5, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaa0a0a111010102aa22aa255550000888800015501010002aaaaa80151515
  | 0, 1 => 0x88888889010101008800000111111110000aaab10000002a80000055444444
  | 0, 2 => 0xa0a0a0a001111110888800050404040aa008801540154028a8a8a8d5555500
  | 0, 3 => 0x22222201414142aaa802a85050505a0a0808155551112a28282844444040
  | 0, 4 => 0x2aa82aa811001100a8a8a8a95401400002a802ad5440000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x38d2080208c2002108b208a21c82246220221c22086214221022083208120001
  | 1, 0, 1 => 0x2112402208f2
  | 2, 0, 0 => 0x1c824c950f325760c7246325758d239530095080214224e30c944f300838844ce3004088248f324e2cc928e3
  | 2, 0, 1 => 0x2095cc90ce30893cc938131c85cc01c8225718c0246211218d2254340938c0089225b3cc4092368938c964f3
  | 2, 0, 2 => 0x24f78c7212348918c85cc30085c8008f200e04824893013388000211c93cc720f375238c93c6300870973cd3
  | 2, 0, 3 => 0x177c8825432573cc824e3
  | 3, 0, 0 => 0x2573c142573e1400414e31125d844095cf40093ce34895cf41225cf46895cf40043a1311238c400024e211244f4008497310724f48125cf4
  | 3, 0, 1 => 0x1c95cf400724f310748f42635cf400825730173c134893ce410849741120ce41123a140135cf37525cf440448e401224e368448e42573c34
  | 3, 0, 2 => 0x2573cc40095cf30085cf3212257411224e40095cc32573ca400021729495cf401a15731173e440093dc32095cf4
  | 4, 0, 0 => 0x2573cc01125cf400449731049525cf500448f71044895cf51128d73d404973cb41125cf0d444973e154044973d404895cf400448f391a1125cf500011238c01055cf4
  | 4, 0, 1 => 0x44973cc5
  | 5, 0, 0 => 0x1125cf4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 16
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc8002f7c020000fffff
  | 0, 1 => 0x22400003760fc0000089
  | 0, 2 => 0xcc889d00000203cddbfc
  | 0, 3 => 0xddb32f0ccdc03c9cc880
  | 0, 4 => 0xcf834eec30f0c80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffd9bfffe4603ff66c00
  | 0, 1 => 0x66d9b9926406c00993ff
  | 0, 2 => 0xeed9b993bb9f27cffffc
  | 0, 3 => 0x19bf9c44eefffeed9b
  | 0, 4 => 0xffe64eee7c60fe4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 38 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 38 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 38 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 38 then wireAt i else 0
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
  | 1 => 8
  | 2 => 20
  | 3 => 19
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xffdd82b0a3ebf3b9a19589c16880697653e7683b23182eb21a9063771a723b25
  | 2, 0 => 0xf7378f23d773f30fc6829f23c200e0b4bd1519df9bf43bdb71edeeba6a1c7cf4618c1b0046e1d0f239a5a7ab246143b11e386f021c6ca0a21bbb50241a723b25184c32ac166afba915927b750d9875d1
  | 3, 0 => 0xe17a4c91cf6b1606c1a2df73bd212104b392cc286d0e2f0a6b6591f3604cc4005473676a3b5fe37b3aeebcaa34c5e7fb1c2c76f51bbb5024178ce0f216db907415927b75136c72fc08b8b621
  | 4, 0 => 0xaeb30c784f93a7ba360efcfa16db9074
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x30084200002104003884200001204030484200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 1, 0 => 0x11b408
  | 2, 0 => 0x6db6db2d8a5b6eb
  | 3, 0 => 0x15daeba6bb5db6d
  | 4, 0 => 0xb6d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 3 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1_0 : ∀ i, 0 ≤ i → i < 16 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1_16 : ∀ i, 16 ≤ i → i < 19 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 3 16 = true)
private theorem z1 : ∀ i, 0 ≤ i → i < 19 → Z 1 i = true := (range_split z1_0 z1_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 16 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_16 : ∀ i, 16 ≤ i → i < 32 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_32 : ∀ i, 32 ≤ i → i < 48 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_48 : ∀ i, 48 ≤ i → i < 52 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 4 48 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 52 → Z 2 i = true := (range_split (range_split z2_0 z2_16) (range_split z2_32 z2_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_32 : ∀ i, 32 ≤ i → i < 45 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 13 32 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 45 → Z 3 i = true := (range_split z3_0 (range_split z3_16 z3_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 6 := S_30.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 1), (4, 5), (4, 36), (8, 9), (12, 13), (32, 33), (32, 36)]
def r1sG : List Nat := [0, 4, 4, 8, 12, 32, 32]
def r2sG : List Nat := [1, 5, 36, 9, 13, 33, 36]
def mpG : Nat := 0x7f
def pool6G : List Nat := [13245882835969]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 1 => 5
  | 2 => 7
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xb479ebdb6b6975ee6abf9b895ad583c12adb05db
  | 2, 0 => 0xbb98facd5af19a874b2733cb4a7d5966418e381d3a93419e0a98c3b8
  | 3, 0 => 0xb0f45b9eb04a81399d6187c28ccd959580b37b3d3816cd20
  | 4, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c33300000303088880000888b33000000000cc000000cc0333300000000ccc80000888b33000003330
  | 0, 1 => 0x33330000330000cc000000cf3000000000000cc0000000332200002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x142011132212102
  | 2, 0, 0 => 0x7593287304524353265324530453
  | 3, 0, 0 => 0x2053203540c753c2754275b42a754
  | 4, 0, 0 => 0x23754
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 12
  | 2 => 16
  | 3 => 20
  | 4 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2c58000318001e
  | 0, 1 => 0x78ce03000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad59dc43193fde
  | 0, 1 => 0x7cce0323b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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
  | 1 => 4
  | 2 => 8
  | 3 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0x6d8033cc556feeb64b2733cb344a69ec
  | 2, 0 => 0xf0201fc1df8c2d94c92d2524a94e0571874be9c47b31cf6c580f50f13295214f
  | 3, 0 => 0xdad9bb2fb2d38d4ea90ba0d690d2d7508b512b7f7abd39526c932c2250ee41a23db6e9742b4b1183
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x851010001840400411008c1048030484201002104040000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 1, 0 => 0x688
  | 2, 0 => 0x20d61
  | 3, 0 => 0x7fc0e38
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 3 s ws hint
  | 1 => checkCutEntry dom_41 roots_41 3 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 5 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 7 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 5 := S_45.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(2, 6), (4, 6), (4, 36), (10, 14), (12, 14), (32, 36), (34, 38)]
def r1sG : List Nat := [2, 4, 4, 10, 12, 32, 34]
def r2sG : List Nat := [6, 6, 36, 14, 14, 36, 38]
def mpG : Nat := 0x7f
def pool6G : List Nat := [13245882835974]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 1 => 14
  | 2 => 16
  | 3 => 9
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xf79a6d46f1c914bcd158939cc4dcd8c6a8d33be995c63fbe8682c12d7124bf2326137b1c20ffdb991c567b6d0f8667be026d3a98018b6e2a
  | 2, 0 => 0xf9ff29f5e1ea7135cedd750ac2bb2885b2b717d69eaa070d927e3c276a51d7a961c00a025f2ab068489d9d0a3aa2a37630b1a292119b7549105266a10a6fc8e8
  | 3, 0 => 0xf84a07f8d7c13c59cfc4b045bcb7b41a616291324d04ef783677dc1a33165f41067b17a9
  | 4, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0000000a001115400011112aa800002aa0005500000055aaa800008889414000014142a8000002200505000004040
  | 0, 1 => 0xa00000008001540000000002aa800002828555000005550aaaa0000aa01554000011102aaa80002222505000005040
  | 0, 2 => 0xa8a800008888015400000002aa800000000444400004444aaaa00000001551000011112a8000002a80555500005544
  | 0, 3 => 0x505000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x80080f270092d26009602508928201c846228080421888202
  | 2, 0, 0 => 0x9c4069608d6911c6e239b6860880854b1d454388806911cd2221a4223824473908d3101a5c23
  | 3, 0, 0 => 0x9b85440262239b05445cc54402c543988f4498a8444ce22488b144
  | 4, 0, 0 => 0x9c4544
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 14
  | 2 => 19
  | 3 => 24
  | 4 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x21a4c679258400
  | 0, 1 => 0xb1ef023490
  | 0, 2 => 0x9380049c124c79
  | 0, 3 => 0x0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x31fffe7fffcc7f
  | 0, 1 => 0x3003ffff9fffff
  | 0, 2 => 0xff9325bc96cc7f
  | 0, 3 => 0x64
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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
  | 1 => 3
  | 2 => 3
  | 3 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0x9fffb5339eaa070d34be6289
  | 2, 0 => 0x3c28f5331fdedac505728dcf
  | 3, 0 => 0xdbeeb815c59b7b69be5f5be87890fc9021492f4a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1044023041200002004000000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 1, 0 => 0x24
  | 2, 0 => 0x13
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 3 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 14 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 16 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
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

theorem low_58 : Lower dom_58 roots_58 goal_58 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040404040404, 24, 26)] (by decide +kernel) (by decide +kernel) low_56

namespace S_60
def pairsG : List (Nat × Nat) := [(4, 36), (8, 24), (12, 28), (16, 24), (20, 28), (20, 52), (32, 36), (48, 52)]
def r1sG : List Nat := [4, 8, 12, 16, 20, 20, 32, 48]
def r2sG : List Nat := [36, 24, 28, 24, 28, 52, 36, 52]
def mpG : Nat := 0xff
def pool6G : List Nat := [52982920258584, 13245882836004, 52983053686808, 13245882046488]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 1 => 19
  | 2 => 37
  | 3 => 35
  | 4 => 14
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xc8323a62c64a2fbaa8a137b5a3225cfa9d86525f9827e34896b662ab9615743c8aa59fd68a536a30705fae3553454df851d278933c8f95cf29fc816d26bb67eb1ed722301df858d60ef9c1f0
  | 2, 0 => 0xf9b2d240f911e3d1d3401a95c00dcbfebf3b407cafee325ca34899faa27c4c01a1e01e5b8de6b9588aa59fd6793b949d72e3f9db693f0cdc64a5ea0a5c2e41b259535dea591f9a775513921552836e3651d2789348eaa456459f2d733f9b965632d6137930c973d92a4ca6a41d225f5918cef2ca1396ee7b0b3ba34c0525c7b6032d3f5a023bc7800153a16b010d4ccf0024f5ed
  | 3, 0 => 0xd77fb34dc9db9bb5c106661cb7b9f123b6c62661b57fddcb94cbeac38f0d2620814120f67bcb625f67832d92674ef8646409bc6462301d9e52c9c2d250a74c9244589c0d4308c1c73981d43d39688cfb38e5a6973844b828343285d93258e50c2fcaff8f1919f07f1831b38f1809599415d8d6fd11a0c6a810b495ad0ca88d4b0b37209f091262170153a16b
  | 4, 0 => 0xf07aa1cdefd9b35eb6c62661872987d5729331ec69d022d74a69f4f6343285d933605d951b2067e019c518d40c74581d083c47c8020372d9
  | 5, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808000000004440444000000002222000022220001110101011000000000000008888888c440444044404442220222022000001100110011001100
  | 0, 1 => 0x8880888088800004444444444004402200220000000001111111111110000000808080088888c444004444440046220222022002201100110011000000
  | 0, 2 => 0x88000000880000040404040444444460202020202000011111111000000000000000088008804440444044404042222222222000001010101010000000
  | 0, 3 => 0x8888880088880004440000044000000000000022220001111000011000000080808080808080c040404040404040000000000222222011001100110011
  | 0, 4 => 0x4444000044462222020222220211111010000000008880000088800000000000000440046222222220202021010101010001000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x10b238f21882384210d2309200b1289224122072046214120011103208120402
  | 1, 0, 1 => 0x452244922102
  | 2, 0, 0 => 0x50978c5246300774d470230116c94257301a648000415065cd71d8351758d4215351220c5180300400851d33
  | 2, 0, 1 => 0x3081cd4207301c809c007330524c0309244200cc24030111c805e0230600d43c037c01cc5207350400c02072
  | 2, 0, 2 => 0xe5c733571ccc382301140852583
  | 3, 0, 0 => 0x51768343850074140347450508040056a230001492305007400e15b3005240300c007300c39a351f01a450521a48545da445401a40051803
  | 3, 0, 1 => 0x505693400e15a35005c740145db3314080401414930005c7231421a431400740005c730051d83505180400e147350501645028c0400e1603
  | 3, 0, 2 => 0x90501a439414241401c34
  | 4, 0, 0 => 0x394140695414035a500038568c05006a64014140691414201a58541406940505080400051768d494501a501415a6100505007400e50569141406985
  | 5, 0, 0 => 0x50501a4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 16
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb8003f370006
  | 0, 1 => 0x30c600f8fff90600
  | 0, 2 => 0x3f30c00635c000
  | 0, 3 => 0xb8003880ca353ff9
  | 0, 4 => 0x47bd803039f504
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe1e1beff1effff1e
  | 0, 1 => 0xffff00ff00ffff1e
  | 0, 2 => 0x1efff5e11efffff5
  | 0, 3 => 0xbebe1ebe0af500e1
  | 0, 4 => 0x41ffe1be00f5f5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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
  | 1 => 5
  | 2 => 19
  | 3 => 27
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xd308071b7bcb625f4558d8d73c8fda181baca259
  | 2, 0 => 0xe543cc7fc51b91fa949a552987701591814120f67308534a53a2256944c282863d49d9c83c5277ee39c3d76033605d952fcaff8f1f87dbcf1691b36115d8d6fd158bac0c0bd13b1d0708317e
  | 3, 0 => 0xdb75ca78cd6aa1ffcd20a742ca6987c1b7a6e061b02fea4fa5d82d7a99a75962917c175e8edf29517f0c7be17baa85db729331ec7136bf8c6c58fd7d638b6caa5975199150bfe4254b7673fb4b040f743892cfc136a17717343f9e2833605d950c74581d0454667802df20c4
  | 4, 0 => 0x90cbf55b36a177171edfd11c099c5c18037515a8
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x30852000010440400401000000000400000000021440000801018c104805000a2000a2008040004100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 1, 0 => 0x32010
  | 2, 0 => 0x40a608890876645404
  | 3, 0 => 0x767064707747676676566767670
  | 4, 0 => 0x67766
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 3 s ws hint
  | 1 => checkCutEntry dom_44 roots_44 3 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1_0 : ∀ i, 0 ≤ i → i < 16 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1_16 : ∀ i, 16 ≤ i → i < 19 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 3 16 = true)
private theorem z1 : ∀ i, 0 ≤ i → i < 19 → Z 1 i = true := (range_split z1_0 z1_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 16 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_16 : ∀ i, 16 ≤ i → i < 32 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_32 : ∀ i, 32 ≤ i → i < 37 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 5 32 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 37 → Z 2 i = true := (range_split z2_0 (range_split z2_16 z2_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_32 : ∀ i, 32 ≤ i → i < 35 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 32 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 35 → Z 3 i = true := (range_split z3_0 (range_split z3_16 z3_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 6 := S_60.noCircuit

def isoMv_57 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_30

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_46

theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c, 24, 26)] (by decide +kernel) (by decide +kernel) low_57

theorem low_61 : Lower dom_61 roots_61 goal_61 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 0, 1)] (by decide +kernel) (by decide +kernel) low_60

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 4, 6)] (by decide +kernel) (by decide +kernel) low_60

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (2, 3), (2, 6), (4, 5), (4, 6), (4, 36), (8, 9), (8, 24), (10, 11), (10, 14), (12, 13), (12, 14), (12, 28), (16, 17), (16, 24), (18, 19), (18, 22), (20, 21), (20, 22), (20, 28), (20, 52), (32, 33), (32, 36), (34, 35), (34, 38), (48, 49), (48, 52), (50, 51), (50, 54)]
def r1sG : List Nat := [0, 2, 2, 4, 4, 4, 8, 8, 10, 10, 12, 12, 12, 16, 16, 18, 18, 20, 20, 20, 20, 32, 32, 34, 34, 48, 48, 50, 50]
def r2sG : List Nat := [1, 3, 6, 5, 6, 36, 9, 24, 11, 14, 13, 14, 28, 17, 24, 19, 22, 21, 22, 28, 52, 33, 36, 35, 38, 49, 52, 51, 54]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [11038906390552, 13245882835974, 11038235301889, 55191170193409, 13409056593956, 55190497920513, 55191169009153, 22205149616164, 55190533448705, 55190666876929, 55190532659201, 22076972341249, 13409057244708]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 1 => 32
  | 2 => 142
  | 3 => 224
  | 4 => 231
  | 5 => 175
  | 6 => 62
  | 7 => 12
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xf8b642b9ef4b54d1e8ba41b3d5eca5fad5d870c4c57b2eaac24073d6bcdb246fb7d3aaa2b39c8898aaacd98a9e87bae2984ac11b97aa3b76922d702486d948cb7d7c1d5c7ab051b5780fd0576f6c2bf06c6a6f0657939346565028514acfac654957f25e49498ee638cbe77f3501d9022c2eac2626830daf0623299a01be3bca
  | 2, 0 => 0x85e84549859ea0ac8205f2d480dd1baf809377127e579eda7e43d80d7bca4af97a139617781d879d76f823d071c99d8b70a7d1186edeebc66c66784765ef3cb864ddf0c263af9b255f12da8f5756ca2d55fb47fc54e1944853ecbbc653d367b14f161edd4db977ef4d6fd3524d1be2fc4acb6ea0481202e3468654ed4610131445d7830643dd47254288aff23ce7d3f83ba35be33b83336b3aed981739934860367809d1355bd36e351bc90230578a2d2d4430f82801d1e12563686324686a922442e55e226e2eb12028fb0d1a824cd91899f0a7178b0dc81538c7d214559fbd140a92881406c2de1267535511700e0109c15f5d0971571e056f1d6203546611
  | 2, 1 => 0xe0313ac8dc981c9ddc4e63b7d9571b2ad87524d2d7488ef4d6498443d5840819d5706322d14bbb05d0b4b31bcf914943cea1a711cb07af43c68b67e6c503c28bc16c4032bf1bb5a2bcdb246fbb02c787ba3a852db5a4cf7eb4107575b39c8898b3014199b2852031b10a2c84b04c54f7ae84e7dfab412b5daaacd98aa9a8bf2da8cc4fb0a8655438a78a0f0ca70db920a589e220a2028f869e1e0a129e1ab6e99dde20079dc0f11b9b6d1e459b5ebacd9a1a41fe999f311a9912e07897d3c62395371df69515f8bd93f936389387d0b6927714c1922d70249203d0fe91fefa5790d5435a8cf026868af13d278ae1136688f70146874553c1872e0e24871704e9
  | 2, 2 => 0xfd328fe5f94f5b5cf3ada92ef2cf68d6f2985b9df18d78bbf0444ec1f010bf85e845d72ae735786ee7211077e53df34ce4623fa0e2d853bb
  | 3, 0 => 0x431df4ce43107c4d4303155841b5cbb0407902743dd642663b603bcd3a3cb5cb3a3a724a38cb18cc3767ff993765cd3b370ffd6136ad26d5367340f4358cdc81355bd36e345aa0b134522ffb3434b2a133af2e9d328663613200a0b230578a2d2f26a4512e2963c22c3c49542af616ca2aed9c7b28cd03f627f7b93527d92aef26be77c0269a69c02539b4b423c51df9220667bc20d7da18207e24eb2028fb0d1f4090341e28e5121daeede71bd7204d181ece02173ad71b17364e811730a4e21718ee721418e2fb13ef5573139a2b950fe408560ef050560edeea5a0ed086e20cba4b4e0986fe5605b1b47f05a7750c048beafc02fad78702ebd263026180de
  | 3, 1 => 0x8936948d891efdb28831626187c76bd2867c06bc866c9acb820100f7813e37eb8046e57f801dd89f80159fcc7d3d6ae57c52e9d77bd453db7b8946a67a4a795379452a6b78f24f73757ce85b7545878174867ba7744dbbd7738f0927736955b372e700947285a94a70b68eb56fb3b39c6e8525f86c637ffb6bb245746b9940b06b6338a968b6b80967f1595367c77c19673642e9671bc88866c4048e65c79f246324e42460692ffb5cdc6ad45bd68b445bce52715ab0c1c15a4e1cf45a35351656b294e4521935605177e820502fe4ad4f47bbcc4e98eb924e449b284dc11f1d4d160d844c0570424a6511de49979e1547afeee64701270146c6464a4520ff6d
  | 3, 2 => 0xdf078127de76d7eedbd99558dbc08819d7b3cc93d732cd36d6b9fc4ad3a26b50d1b5b309d1222d7dcf93c16bce1700f3cdf4315fcc8508a4cc5ca4e0cb5f1e17caa3fdbeca32b384c74533c6c6918eadc5048251c4a9fcbdc2572506c16561e7c0f417adbe0980e5bd79fc1abb6b6fe4ba3a852db875b2d9b804689fb743461cb140a24fb0f5e37eb083bc11ae2d7916adabb5b5acaef625ac8518ebab7a2fdaaab476a4a75d31ffa433ad46a184b840a16a72d09ff649739f84ff399e2999b69d5c84919d2e21519c7b1c899b739df69925507598194f3e95a39b1a9593fc3f93f68479935e8c5792753064909f51d98f8085ff8f7ed89a8f6d8a5389596421
  | 3, 3 => 0xff84e46ffe52df7bfcc20571fa93951cfa88d0fef922e507f918a594f853f778f5b38050f40d7bfaf3bd73bbf1b5a422f09e369cf03335f9ef629d70eeacc242ee75021fed5408d3eb99ed5bea69077fe924b0d8e77eac82e5c28c2be4c945c2e4429c0be37c9ee5e31cd288e31b8e1de1924a35e13ef9cce08e1911e0313ac8
  | 4, 0 => 0x4f597f484bc150294b2dd17b4b2598a84a9b86a64a7f01414a0807f84938e06147afeee64775dc2a4761535e433f3c3740a6aa0e3f3280b13df031c93c9631643c6a588f3bbf813c3b211f6e38a0e19b386187b33755867c3403bcc231b167a22fdb89172eae45ac2dbffe392921532e2872cbcb26d3b22a244bd582243d7e1922cfe6d221b9394b207a6f291fff1dd31f831cbd1ea6bd4e1d879fe01bc1c2601a44e2b218bf566d188161a91874979c1706e66d15fbee85154ceb05152a69d3142daa4313f7c7a913c2b2e513704e5b134abe6e0fac04d40eae75230d0638ff0aee7cb2080bce08077724b30703b357067c3ce203f9d0a7032a9d9302f25214
  | 4, 1 => 0x8951f5fd88568e3687fcd90987a7af2b85a799308355d46b82621c6b7f9d82207eaf59007e43b8657cc326857b6e09917b18dfb37923809478f0e3c578092cfe77466994766f0474765d9e7875d34cf373e694ac711f033270f1ea477033d186700134b76e47193f6dd4d5696d30689d6c94b11c6c1ab9f16c0a9f1a6aa7f8d569e034fc6919137366bc930864ce5cdc64bcbaa56440b98f63a5020e6372653f61c096ff61b849c760a199255d45b8235d32346e5cfaaaee5c78500d5afefdb55ab98b5759c2c0a8596deae759345840582deb2d57bca0f357b4682057b1ea1756e1518e56bf82225696d77055f3b63d5469a1a6536c11f550a364f65060a319
  | 4, 2 => 0xc733f073c45b1ef2c303ae7dc3015537c2b987e1c1bea010c132eb32c090126cbfe83c36bde11d66bda87abfbceb2525ba38125fba20cec5b8a4317eb8631d90b6d94950b67285bfb5dca004b52fd098b494c1a2b469dee8b40142f4b33ceb4db304b611b21e9f59b1524deeb1165233b0d856c3af6595a7af533c17adf4a45badce0928ab7a2fdaaa81c976a96ba3a4a94dd08ca9333314a802f2f5a7f7b692a7c3fc10a675e6999fbc9a879eeb60629ee481599e1890509df1f5129cdcd42c9c7a3dc59c7204f299cfcc5a991b655b94171c1a92fac674905b11bd8feb6e4d8fe3357a8f8732d68eea44a28df67d338c92f91c8ba55dcb8ad624998ad4e123
  | 4, 3 => 0xfd7f9b30f9ed6d6af98ab364f7bafe26f5cad294f3a99612f1556c9ef0faa10cf09db1d0efb0167fef6c1bebef461ff0edf0cfe6edeb4ee9ea0260dce700d53ce63d5e3fe4ec89b5e45d36abe3d19df5e2d62d22dcfb9c79dae809d1d9c55bc0d9396b39d6dff757d6475daad603da16d5e95e13d2eb65dbd151491cd13cd7f0d01e268acff76385cf93c16bcf927df5cf700d71c9112386c81912a6
  | 5, 0 => 0x50ef751e50148e01500c552e4ea1cce54d7c03624d30db994d2e556e4c0b12164ba72e2c4b32682e495b2a284892b377465d31f0462e1eed45b21dd744aea40543058d803ea398b63aa5bc883852b5d637651a853673214c3353535830a4fdd5305cf13a2fe9a45b2f9748fb2d32b4712c0ceaee2b52922c2a47ad9429e451d42921532e28fae8bf285f81d3280ec68a255fd18424b0a07f2060315d1b7ff7121a1245e318d1020c1575210a150cb88513a179e11322cbea0d83507d0d41986f0c5d86fa0b56f12f0a3edfed0a3127ac09e57fa609e430130674cb5c03f8f1e303f0b91003d516a5037b9f75035d3a62032a9d930170821b00f48105008ff050
  | 5, 1 => 0xb1178a8ab0e171b9b03b44cfafdc24a4aeef7634aee83c12abd353c8aac75291a79b84d2a74537fba5cc833aa56ee5e7a34d552c9eaaa9bc960625ea95f7ea5295dcc01593ec3b3e9287b67b8e5266488d13b2f28bf32dbe89691ada87347efa85d617d581c396d08055e5a17f63595a7f4671047e6048c77e5829917ccee67a79cd3ffc7656c1f675629aa7742a62a873a7ccf07368122a717b6da270102efe700a7c566caf8cc06c59edb869c7f27e696e3d51691913736718fd78651dce2f64c738b362dde80061463076610ee6686020bd4860184de759ed0cea59af2a5457e068bc57cf02c054e201c65279228b5240ed4f5238b47c515ad69751535908
  | 5, 2 => 0xfc205fd3fa30bab5f9e5fbe4f76a226bf761e998f7165f29f59f0e8bf3a5d8e4ee95b686e9e0d089e875179fe7aaa3b2e69d8a9ce58a10c2e56b34efe463b65ce0a234b2dd520111d7b285a4d6a1f528d413653ad20f1618d1d14fc4d1217ac7d0b78438cf5cb331cb23b62cca87b377c543023dc527e2d4c4040dd6c315c663c18c834cbf3b5511bf331c3ebe6d00c1be158b8ebc596e19b9afeb9fb825aefcb7753e5eb4187623b2ac8599b2a44cc6b258c257b1fdb55fb186bc16
  | 6, 0 => 0xf9294428f69676b1e7ceeab5e7c6b1e2e6a92132e6453d48e56a562be5621d58e010dfbada914b03d5f72ec6cd0d9aa2cbc270a3cb5234d1c5eaeea0c5b2b964c4cca2acc3865a16c21398fac1959e42c0a85a56c0a2a7aebf9c689bb923e9ecb7f96484af744555ae39d655a6c51f6da3114de3a3091510a1eb8460a187a076a0acb959a0a480869f86efd6936f19a779cd3ffc710ae1ed6fc3ca906adbee80672717ee6717a4f965962e4f60c8ba8a60c081b75a0f56b156e24b764fd73ea53de6e0fa3cc117773913ae5c22697b1c1c0b1db81ae554351224aea40aa88b7209802ad206d135cc06533b140565f72805604480045a056d
  | 7, 0 => 0xf61e82b4f61649e1d43a869fc02871deb160e5e2b158ad0fb03b1c5fa42346309ffe539c77cbd1825b40b6ca58dc2240
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafffaffeaffeafffafafafafbfbfbfb00000000003300330000050000001500fffafffaffeaffeafafafafafbfbeaeafffafffaccc8ccc8fffafafaffeaeaea
  | 0, 1 => 0xfffafffaffeaeeeafafafafafbeaeaea0000000033333333000500050015001500ff00ff33ff33fffffffaffffffeaffff00ff00ff33ff33fffafffaeeeaeeea
  | 0, 2 => 0x3300330000ff00ff00ff00ffff00fa00ff00ea00fafafafaeaeaeaea00ff00ff00cc00ccfafafafafbeafbeafffafafafffbfbfbfffffafaffffeaea
  | 0, 3 => 0x5050500040404fffa00faffea00eaff00fa00ff00c800ffffffffccffccffff00ff00cc00cc00fffffafaffeeeaeaffffffffffccffcc00ff05ff00ff15ff
  | 0, 4 => 0xffffffffffcccccc0505050505151515fffffafaccccc8c8fff0f0f0ffc0c0c0aaaaaaaaaaaaaaaaff00ff00ff00ff000005050500151515ffffffffffeeffee
  | 0, 5 => 0xffff00ffffff00ffff00ff00ff00cc00ffffffffffffeeeefafafafafaeaeaeaffffff00ffffff00ff000000ff000000ffff0000ffff0033ffff0000ffff0000
  | 0, 6 => 0xff00fa00cc00c8000000000000333333ffffffffccccccccffaaaaaaffaaaaaaf0f0f0f0f3f3f3f3fffafffaffeaccc8ffffffffffcceeccfffa0000ffea0000
  | 0, 7 => 0xffffff00000000333300000000000033000000f0f0f0f0f3f0f3f0aaaaaaaabbaaaaaafffffafaffcceac8ffff0000ffcc0000f0f0f0f0c0c0c0c0
  | 0, 8 => 0xf0fff0ffc0ccc0ccf0f0f0f0f0f0f0f0fffffffffff0f0f0fff0fff0ffc0ccc00505050515151515ffffffffffffccccffffffffff00000000ff00ff00ff33ff
  | 0, 9 => 0x33223322f0f0f0f0f3c0f3c0fa00fa00fb00fb00ff000000ff003300f0f0f0f0f0f3f0f3ffff00ffffff00ccff00ff00ff00ee00ffffffffcccfcccf
  | 0, 10 => 0xf0f0f0f0f0f0f0fffffccffffccccccfff0fff0ccc0ccc00000ffff0000ffffff00ff00ff00ff33f0f0f0f0f3f3c0c0ffff0000ffee0000f0f0f0f0f3c0c0c0
  | 0, 11 => 0xf0f0f0f0f0c0f0c0ffffffffffffffcc0000000003030303000f000f000f000fffffffff00000000cccfcccfcccfcccffff0fff0fff0fff0f0f0f0f0f0c0c0c0
  | 0, 12 => 0xff00ff00fc00fc00000000ff000000ffffffffff000f000fcccccccccccccccc0000ff000000ff000f0f0f0f0c0c0c0c0f0f0f0f0f0c0c0cf0f0f0f0f0f3f3f3
  | 0, 13 => 0xfffffffaffffffeaffff0000ffff3333f0fff0fff0fff0ffffffff00cccccc00fff0fff0fcf0fcf0ff0f0f0fff0c0c0cffffff00ffffcc000000000000003333
  | 0, 14 => 0xf0f0f0f0f0f0c0c0fffffffffcfcfcfcfffff0f0fffff0f0ffffffffff00ff00ffffccccffcccccc0000000000ff00ffffff00ffff000000fffffffffffcfffc
  | 0, 15 => 0xffff000fffff000ff0f0f0f0f0f0f3f3fffffff0ccccccc0fff00000fff00000f000f000f300f300fffffffffffcfcfcffccccccffccccccf0f00000f3f30000
  | 1, 0 => 0xffff0000ff00fffffffffffffcfcffff0000fff00000fffffff0fffffff0ffff0000ff000000ffff0000ffff00ffffffffff0000ff00ff00ff00ff00fc00
  | 1, 1 => 0xfffffffffff0fff0ffffffffffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x1321012211002100f20e0d2000c2000b20a0320009208002000720006200052000420302201002
  | 1, 0, 1 => 0x20002001f21e142001720a0021d1421c002001b21a03219002000d20f002001820e1720016215142
  | 2, 0, 0 => 0x2f0314310031632f221432e140d32d15143272c0d32b100331c2a1432922143280307324230b300272620003002102503324092330022212
  | 2, 0, 1 => 0x19301431910033000f14230140d3002c362003521210030d32423133001421227332330a22143353433300321422a1417331151433014163
  | 2, 0, 2 => 0x19143e3340938314173d3353c3b327140d33a2214339140d3012a143301b1430022213002216310031b3202a143000021134380531537143
  | 2, 0, 3 => 0x350021335001630041262001421300141631c242332a14053002e2c2001436200221b30014402002c3f234380b319002232d1003300220d3
  | 2, 0, 4 => 0x101417335343c30130143283214300002120000162242317310030134214173003114220301432a071432010033383b0d3143e1732a06143
  | 2, 0, 5 => 0x280f1432a140b3344746319350034544233190014335000d30022153002e4324215143092a143082a143273c233003a14200140d33438133
  | 2, 0, 6 => 0x2b151434a2214300001b203143e3002e1422515143281214300190023903143383b173104914335001b34834463001b14300000d22a140c3
  | 2, 0, 7 => 0x28141731c343835023173002743228144f300394323500153102e1431008223424e23328144d32a141331514163284c14335344b30300223
  | 2, 0, 8 => 0x35030031b15143412e2c3285314335333b3421003334381731915143242305341032c315140d3195223351031430000152
  | 3, 0, 0 => 0x3222a14435284e23435282e144352f221442a38230b4001b2a14328092214428082214410221416424222316400192a143000000222001914543002028143092a38234351b2a144
  | 3, 0, 1 => 0x3539332344a22382341022140d40055344632422230d44222140d400282e143002f22143412e582341928140d40034570d32822140b419392214400564623335553446422140d3e4
  | 3, 0, 2 => 0x2733233351028034352a3c23424221b2345b34465a4284c382345955344640035343330027412c31910221440035001431924222344228031442735332343534460540000412c2
  | 3, 0, 3 => 0x2758230d400280714328221413435242316428140d17400003500200222a43300235736300224354300000014210221b14442282e1442a38231343534465c4002814053352215144
  | 3, 0, 4 => 0x2d10221443534460b40010141631935345f435032a1442b2803144002423163482a462340042141632746235d40000000015e28221442838231743534465d42a4746234353409464
  | 3, 0, 5 => 0x353c233d435463b0d42f22141643422381640058233630027236130024230d3352a4b23419352423400276023300193914300032a1432803141640003145432853382343524230d4
  | 3, 0, 6 => 0x35344613400241b23300222e14300463b0d36534466442803140d400352a4330022146330019101430027222c300272362300192423300421914335241b234003534623004446233
  | 3, 0, 7 => 0x1934223840069221430022146831c282214428031b1442f28221442e38230d43534674643422380d400002a4320028431631928031442822146641c2a38234292238234003515143
  | 3, 0, 8 => 0x58233f30034330d36c2822144282214174353433464356b344642733230d435101514435463b17445275923434221b3843534330d42a382317400356a233350330144351003224
  | 3, 0, 9 => 0x6e2822144002722143002e5f23342193323400352e143002f141630034381632746230d40027352c3002e5823300422243300192843335346d464353438164222a14164273346234
  | 3, 0, 10 => 0x35341b384221b2a1442801221443823173d40034380d300420314320280314419353438419222a1441c35344642738230d43938230d400002e1423534380d4222a140d40000272c2
  | 3, 0, 11 => 0x55342246400382340342102214428222e144352a1416400341b38327462317435281417435344617400422e143352a33234003510033001934383001c281431938233e4280301144
  | 3, 0, 12 => 0x282214684352e332343534223342741222c40027351433500221442a3823054006023363002a141634144462340014165430041222c30038233636f2822144352815144002814173
  | 3, 0, 13 => 0x2b1022144282207144002a140d370353446428220614419352a144003500223423823174000027142000022143102522144282214054272233234352a140d469282214438233e174
  | 4, 0, 0 => 0x2f382316435284c46235652a466423500353422384352833231753559342246500412258234002746233f400352a23624354a224623500352803144222a3823165000000242326c28223823500352e4623428223823175
  | 4, 0, 1 => 0x74732357400002e3823335672a4623500003422383222a38230d53510282214500734623724006423573f4423528221456e282238235352a46231350027223823400272e46234274122582350071466423400352e38234
  | 4, 0, 2 => 0x2a33230d4352853462353528382317500422e38234352a3346235356b2a46235001c2838234221b2a38235352a33230d500421923574002741235743528462317519222a3823500422822144421946230d575285522235
  | 4, 0, 3 => 0x76353422465002a38231640035222a1443528221416500382316544002b2822144003522145443534224616500283823174004146233645b3446645c528222e38235352a6d46235352a3823165352b282214500424623054
  | 4, 0, 4 => 0x27415823435752e462350027594623428223823055000035343830000222a14300282214164352a38230d56928223823535223378235000022145432822382368500355934464000041582330027353823400421977234
  | 4, 0, 5 => 0x351b2a38235352f2246235272246230d50042195f23400000034382002a38230d4352822140d5352e46230d500747923574353422460d519352a382351c352a4623500002738233352922462350079462372419282277235
  | 4, 0, 6 => 0x7a2746234001b2a38234280922382353528221b1453534221b46500272223574352a4623175002822140d4002e46230d4003422460d400352e2357400192a3823419352822145003534225740019382354419353422465
  | 4, 0, 7 => 0x46230d3d4422238230d500282e38234002f2238234192838230d5282238230b50028221b144193922382352238230d3e555222a462353546230d3d535282e38235352f22382350019282214400192e4623435283c23175
  | 4, 0, 8 => 0x2a1420000281416370352a46235002776462340076353446400274623164743446641650000352a1430035281416400352e7723427412e4623500353446164001969462340019462368435222a3323500224623364
  | 4, 0, 9 => 0x193546233e5002746230d428223823135003946230d40027352357445272246235354623173d52838230d1753528223c235003534460d400192877234273546230d542282e382350027225823400283823054353946230d5
  | 4, 0, 10 => 0x42225f23435552a46235000027235730035242223400423823164001927462340042352214400743464574000034460d35b346d46645001935281445e28223823500003534573001935344644541596423500344664724
  | 4, 0, 11 => 0x352a4623055001939382340035462336400552a4623435280322145000024222334828224623500004222143003546234040000192814300271b46234002a23570d4282247462353528337b2350035341b46400351022144
  | 4, 0, 12 => 0x423546231753528224b235002746233640027355823400421938234352a46235c55b2a465a2352741594623559552a462353546233e1753528467b23500352a33234000046233632f2238231657d28224623519357c46235
  | 4, 0, 13 => 0x19352833235006922382340022382368419352a5f2351c282238235004527462342f282238235352233233e500352822434352a46235d53528227e23535092a46235282238236650000275823300222e3823400223823634
  | 4, 0, 14 => 0x3528804623500003524233357f2246235557c224623535282e7723542352233235352a46230b5
  | 5, 0, 0 => 0x224623540d50035222a235755b7f224664236003522235754500454146642351935222a4623600002722462340000002a3823300002838231640074342246645007446642363500003528221440000352e46234000035342246435222a46230d60081224664235
  | 5, 0, 1 => 0x3528462317500414664233f535597c2246236000042223823400001928382343528222e462365b5934224664600423522382350042352e462350019352838235001c3528462351935285946236005b59794623535221b2a4623600222a46230d57035282246236
  | 5, 0, 2 => 0x35282233235000027354623435282246230563569282246236352822462368600285522462350076352a46235415922466423600282223570d50082466423725742a46642316600352a46231650035462316545005b79222357500421928462353528552246236
  | 5, 0, 3 => 0x748364235750000352a2357400352823571650019352a462350019354623545002a466423725005b79462316500466423547250083466423725000000274623335282246235c600007434466445b2822465a236000000353446300352a46230d52859552246236
  | 5, 0, 4 => 0x35282246230b6193528225f23600747c46642351935392246236352246230d3e642357522462365b3422466416635282246235d600351b2a462353528092246236357528592223600742a642357500002a46230d400284623160d55b2a6d46642360074642357545
  | 5, 0, 5 => 0x5b2f22466423600422246230d50041594664235004235222357500192846230d50074732246235001935282357500005b79235740028642357725002246230d3e500224664233f542352246230d60035282e4623500352f224623519352846230d6005b593446645
  | 5, 0, 6 => 0x4235227723535282267462365e35282246236004228223823500412264235753528224623136352846230d17665282246642360019281b4623542352822382364235282e462360035284623055004219224623500352822236250027412246235005b342264575
  | 5, 0, 7 => 0x4664233f4352f22462316600742f466423500282233230d500414664231653559222a46236352822334623635286b2246236001935285f23535842822462360019353946235352b28223823635282233230d6005b3446641650042354623165002846230d175
  | 5, 0, 8 => 0x27414623400005b34645740000222a3823400282238231650035222e46235000022382354400352246236350074854664235000074734623400421935462353528226d462360035222a3823535282238231660074792246235002b2822382350035223823545
  | 5, 0, 9 => 0x352822462317600192822382353528221b3823600282238230d5863528224623619352822382360035692246235000041642357400352246236851c35282246236352f28224623635282238230d60074824664235352822462366645412246642360000421946234
  | 5, 0, 10 => 0x4235282277236356e28224623600273522462350000352a382340035283823165000074794623400352f46231650035592a462357635222a462360028221b3823535222a462316600744664238755b2a4664235c64219282246236356c282246236
  | 6, 0, 0 => 0x5b3446644007428466423726005b2a466423166005b466423165465b597c224664237000041224664235005b222a6423576005b2264235754600005b342246645000074286423575000042352246235000019352846235005b2f4664231660000005b7946234000028466423725005b592a4664236
  | 6, 0, 1 => 0x7422466423546007483224664236000035222a4623500352822462316600003522462354500352b282246236005b2f2246642360088742846642360042352822462360000352822382350000004146642340035285922462365b752859226423700005b2a6423575005b286423571665b28224664235c7
  | 6, 0, 2 => 0x74282264235760000282246230d55b28226d46642370000352822235750019352822462365b2f2246642316700005b7922462350028224664237265b59222a46642370035282246230d65b84282246642370035752822462360074285946642360076352822462360074222a4664236742822466423167
  | 6, 0, 3 => 0x5b222a4664231670074752846642360000742a4664235007428466423166000074466423545000074834664235000000352a462340000352846231655b2f2822466423700742b2846642365b2822466423667005b22466423636008974284664236003528221b46236
  | 7, 0, 0 => 0x5b2a4664235005b28466423166005b282264235765b7528224664237005b222a46642365b2822466423167005b224664235465b2b282246642370000742846642355b2859224664237007428224664236000035282246235
  | 8, 0, 0 => 0x5b28224664236
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 20
  | 2 => 28
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 60
  | 8 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff01f8079f3e403cc0720001fc00000fe00079800000006000000000
  | 0, 1 => 0x1800000000003cf9f3fffe03fffffe7fffff80fc03cfff20000300
  | 0, 2 => 0xe607fff80fc00000000000000ff0c0030000730003cf9f3e1fe000
  | 0, 3 => 0xff0c183000000000000001fffe33f000018078060003fc33f8dfffffff
  | 0, 4 => 0xff0c1837fffffffc0300000000000000000000007f03ffffffffe19fc6
  | 0, 5 => 0xffff01f80000c03fffc60c0000000f0fffe000000003c3fc073e1fe000
  | 0, 6 => 0x79f3e7fc3060c000000000f3e7c80000c03fc3060c0000000
  | 0, 7 => 0xfffff80798000000000001e1cf8000000078060003c0300000000000
  | 0, 8 => 0xff0c003007870e3ffc38700000300fffffffffff8c1bfc00001ffffcff
  | 0, 9 => 0xe600000730000039800001cc000f3e1cffff80180000601fe1e307
  | 0, 10 => 0xff0f1e3ff860c1800006001e01fff0000ffc80798003c0300000000000
  | 0, 11 => 0xe007fffff18000c183fe1e007ff000007f878c1c03c3ff00000000
  | 0, 12 => 0xf80078000fffc3c00f98183060000fe07f860c1bfc3060c01e7cf9
  | 0, 13 => 0xf0fffe0787ff3e7ffff87fe01830000f0f9c7f860c1bc3fc6000001cf9
  | 0, 14 => 0xf00007ffe7cfbc3ff871fe01fc0fc0c183007f80fffc00001fff9ffe
  | 0, 15 => 0xffff003807873e7c03060001e00000000e607ffe7cfb303060c01e6000
  | 1, 0 => 0xf00fe07ffffcfbc3c0001e1ffff8f000000787f80fffc03f800001f00
  | 1, 1 => 0x3ffc3ff1fffffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffbd7bffffffffc00440120000000ffffffffffffffffeb166dfffffff
  | 0, 1 => 0xffffffffffffffc014e9920000000ffffa7ffffffffc014ff93ff7af7f
  | 0, 2 => 0x42a607fde80fc010bf81ff7af7fffac01b7fffffffffffffffffffff
  | 0, 3 => 0x7fffc2fc010b701ff7ab3f00005807fffffffffbbfedff7a03f
  | 0, 4 => 0xffeeddb00010203feb166d55d5ab455152a580217f000000001fffffff
  | 0, 5 => 0xffff85f80216e03ffffffffffbf7ff0fffe000214203c3fe113e1ff080
  | 0, 6 => 0x58000089127feb166caaaf5cbaafbf7effffeedbffbbfede1ff080
  | 0, 7 => 0x3d7af8029c200010a10155f5efc5557ae5fff77fdbc3ba1015550a34
  | 0, 8 => 0xffac51b557c78f3ffebd7955d5bb400428407fffeedbff0a141ff7a47f
  | 0, 9 => 0x53a64d5757bd0010bf8000854c0aaf9f1effffc2d8010bf81ff5ab37
  | 0, 10 => 0x55070e1fff76edaaaa16681e00f7f0042fe4d57dead3c3fe10155d5ab4
  | 0, 11 => 0xaae8f1a7fffffd8000c182aa0a003ff800106e96ac5eabebff955d1a34
  | 0, 12 => 0x40f80078000fffe140479858b1600007a02a820409541830555f3e7d
  | 0, 13 => 0xffffffff87fd327fff7c7fe158b00aaf8f9e2aa3460bc3ff7000000449
  | 0, 14 => 0xaaf8d1a7ffe7cfbebffd79ff85fe0fceedcb001e807fff0a141fffdffe
  | 0, 15 => 0xf5ff841d57c79f7eab166941f50800042f607fff7efb31bb72d41f7080
  | 1, 0 => 0xf007b07ffffefbc3ea101f5ffffcf0c2840787fc27ffe01ec00085f80
  | 1, 1 => 0x3ffebff9fffffe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 138 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 138 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 138 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 138 then wireAt i else 0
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
  | 1 => 41
  | 2 => 184
  | 3 => 429
  | 4 => 603
  | 5 => 559
  | 6 => 325
  | 7 => 50
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xff91b4e0ff6ef6eff821e21cf6d7429dea1a30d6e8ef3176e44a0ff0dca00c4cdc25b9badaa5d06bd38b4673bf281586becb1aa4a8c9129ea392a9f09c7a3dc5951b0c3f92a254ca927714c190a8f54a84f8094579309891725b5fd36ddacb5064bcbaa5618b0f01614cba2e5d4c11ff5b771dd750c6cf9b4a6511de46f5de8e46193bc63e839e413dd6426638cb18cc26fd8c151150d67c099bdc2705a7750c027d229b
  | 2, 0 => 0x5af601c3591fc55258c11061582deb2d581448fd57bca0f357888a83553bc28d54a87598518422d650c6cf9b45168b1644380023421babf9415f23404041a6fb3e7e37333dd74c6f3dd642663dced63a3bc9a0b13b09fa9139cee63137a8b6f7379abe8c35c4ea3934efe6da34d053c833d30e1f319646382fc52a2e2e6a1b202e308ec62dcabb2c2c3c49542b15c5f029095074257a6c122505f22123c51df9207e24eb1fff1dd31c6eb3a619e95da7192230d4173303b3165c54e31405f42b130deb8012faceb60fdfe42e0fdcf6f60cfb02ac0c0932c90b0b171e0ad4ba9408e11dc2086ef05d05b1b47f04cf5cdb03f8f1e303e5fd6703ba200102bddd83
  | 2, 1 => 0xb8e21215b7d59634b7b3ec2db6e8dd36b6a7eaf6b5abf002b4cd6dbdb361e615b27637f2b10e9747ad3a32d5a8899f34a6df9769a6ca4c8ca419e224a3be0123a28ad00f9fccd3a39f8c731e9f6b044f9d8bb0b59c7a3dc59c6c92e697f24cf395f8c4b7949c01a7919f43629098ca288feb6e4d8f1cb0358ecda9a18ec565a08eb3b11c8bd7d1a88a73df1788535be986d948cb85c4020e833bd40582884c4281bc1497819f7d4a801dd89f7dd35a2d7c1c98417bf0d15b7b9774ec7b03360a7a4a7953766eb71472f83d5e6e83df8d6df411ce6dcd2db76d4498a86aef5b46684ebc04658fc2b964bcbaa5630fda9e61b0bf6f5df204685c2d6e255be5857a
  | 2, 2 => 0xfca1866efade3e85f9ffefbdf9ed6d6af9942f5bf918a594f827664bf74dcdbdf5b38050f58a3630f556fd4ff387b49cf1f7cfa7eba17c67eb978952e84038cde569002fe479176ee44a0ff0e4429c0be2be2131e05dd695df019cf6d7b116d4d65ce034d625d200d611ede8d5a117d5d38b4673d3830272d13e5aa9d01005d4cf63fc8ccdf4315fcdd6e7adcd8a80edcd01690acaf75a67c9ce10bcc745e914c6fc76fbc6f432fac64c2b3dc5048251c4f1ed08c4c2e722c351ee78c1e90960c1bea010c0adf345bff90e88bd928482bb8621f3bab7199cb99495e3b9367f86
  | 3, 0 => 0x259b8079259af24c2592c57f2580168c257c3a62247db9f22286a78321b9394b20de6ecc2060c6331feea1ef1e6791541dc7ea731d2c7cf41c7b5ed91c0e36e81be33ca31b737e1a1ae09a331ac880571ab4c4e51a5e756319ad778719a61d0b19a585d3195b14fb190c22d418ed6aea182fa13618194f1c172a7058165c54e31552df33152af70614d83b65135fd277128ce5e71234749c0fec09da0fdcf6f60dc9b6440d61ef3a0ccc45830c4f786e0c23b1ee0ba0d1be0b6eb2b10b00058d09cd856b093ceb4508c4204c088b2ee7079cb52606bc809906a4ca1904cbf9f7040a963d03f8f1e3035d3a6202f05373024c11dc0170821b013ae6cc00d31fc2
  | 3, 1 => 0x50e14ec04fc659214fc6343b4fc16c6e4f6576164eb6b2554bc150294bbf74414b32682e4a863bc94838a95b46c16344462e1eed45b6424544813ee644527f4843a075be435fb05242180a7441d2c43e4000937e3f090ae13eb7908d3ded8fbf3dd74c6f3da4861e3d50d4ea3c51d21e3b9615f63b6911f83b09fa913a1f8c5e38b29ad237b5304436d0bf3c36c1f7a73654dc92364cc638350817b5345439fb32e99853322194f731f3e3e031b2822731487cf7310c896a31024ccf3057a7b32f1ecc8b2e7b2b192e3aa08c2dd248992d90bce62c1f89582aba10482a41efc429c642bb28927af128720c1b284ab62b282dc16727c56a832706864a262eb9dd
  | 3, 2 => 0x7533f01474809f7873eb6c1573e7422573e6381c73c496ee7318b92872f83d5e71c6eb6e71977806717abda0708e147d708112d8705fd1e06fcbf13c6ea449436e83df8d6e500a9a6de81b006d30689d6cc6b82b6cc5bebf6c1a5b7a6bf5543d6b64b1856a642fb16a3c91a169e14f81693b56c468a780776739570766696de665dc3451657c5e87651f764964f9e4046440b98f638722e86305a52f628e25b661f5101561a794ae6112e3795fbb956a5f3545c65f102e935f0a1a555d32346e5ba9eaa65b01af085afecd505a994fc25a9773da59e893d8597d8b5859623a7b5872b6c457bca0f357b4682056f0236b562fed465621e46b55e42234559f5771
  | 3, 3 => 0x9dab2be19c7a3dc59c407e0e9c06753f9b7544fb9b51c23d9b4bb7739af68d959738e7af968a04fb96804f829551adb193d2a4a793744f2792fcdcbc925a6ea0924f985a91b6a7cf90e6cb61908804928feb6e4d8cbfce928b53a0028b4307848b24b29a8a9e4f768a73df178a6949b589bde2de87fcd90987c0552b87a7af2b879c416f86e57faf85d010ea8547040d84c9ce48831b718982ab2c91812aadde810f6ef080dc6897807f4707807507948044b09c802ea5d47fb2eee87f86ab647eb4380c7e9451a67e471b787de50f9f7ddb09017d990cf07c0868367a7982d478515c60783afed0778f97f9776abdf877305d7e76701ef9761c5d1975ca263c
  | 3, 4 => 0xbe32b6a1bcda772ebc7d07e1bc2729b6bbebfe6abb48634cb9b01929b922e245b902d6f4b8b8b172b8a4def7b8a3d4eeb88233c0b85e6812b84f2acfb7e1bc42b7c1d01ab7b4d158b7b1f2e0b797dc94b6e8dd36b6c31f00b65514d8b5dca004b556008fb3bbabe3b3850f03b361e615b2a5b7d2b2937a85b24a22beb249f5bab0dcf5deb0d7f84cb0cbb204af484bf5af21cc83aee75748ac160f7fab34f139aa5a0dbeaa39fb59a9c64560a90b59e3a72cdc6ba6d3169da675e699a616e85aa6065435a54d8a58a4c352c0a4542d67a44928d4a3c7b727a32c6f19a292fd0ba25887d0a23ad121a221b2d1a1acb1b6a14d9a4fa01baad59e7950949db0c457
  | 3, 5 => 0xe78d31a0e71624a2e6f86df3e6df4fa3e6a7ae5ee688505ae56a562be3dcacaee3b46f49e38d1959e3700a45e36f8579e307cdb1e281ea28e1919716e0c8dd03e0be9d90df9f84ccde6bc104de18b051dd1383addc535f62dc20d1fadbc603a6db3dec54db31051dda50802bda46b709d8904179d7d92df5d78efd71d70d352cd580713bd5012177d49d7829d42fce18d3720464d31ca245d1d954d0d19eb811d0d27d76d0caa8d4d0113cd4cfcd7022ceaf1cdccc017201cb1f5a24ca7e65b4c9122db0c90c1972c8a45268c791db9cc6b38a9ec532a466c4f5eeebc47f4e73c4708bbac351ee78c3015537c253b380c1fee3c7bf59c48fbf3b5511be3d3ab5
  | 3, 6 => 0xffc0a8f6ff8cdfabff62220dfee2d8ecfedc467dfde5ab2cfd7778d5fd764e44fd2e3ba6fd0eb6acfcae1bcdfc58d1fffb954d6ffb5ac1effb402391fad3cb15fa2db121fa139d61f919af9df87948b5f76a226bf7511757f67ae8bdf64c5dbff561ef8cf4a21352f47f4fc8f477f9cbf3bfe1fbf3a4f41af213226af1f29335f0e77eccf0dda2abef969d29ee85ff3ded84cde9ed63f825ebfcb734ebea793deac247dfea814624ea612fb9ea0778dae91e3168
  | 4, 0 => 0x1a51791f19a61d0b1978204a1842238417f337241747d04d173f977a171584d31692aeb116660b6615d6dbbe15ac563715a41d641536c8ca150db95914868cb4140b244d1389a297136548281323796312d0f17c1234749c1224aea412167e0911d8c1dc117e5791111d68fe10dc877810d06d0a0f6e3dec0f46098d0ea332280e51cabb0d24523e0bcf1d820b466b450aeb3ab60ab900d50a03df3909fbd11009d73bee099ee8e7092b65d4091dc7f7091d86bf086eb685085fb8cb078221be06e61b3c06b37e6d0674cb5c066dfa3c06543bb80642220405a5a5240565f72804aa35fb03d627e402df6e74027dd87d01eadaae01d22a7b0129585400b271f2
  | 4, 1 => 0x339b543d339754133369c9d1334513b132d3c97732cb90a4328feb4431fd19d231b60ce631adfff430bb954b3095a7292ffd63202f80ca2a2f5e06412ef834da2e2386ca2d34cab92d32b4712caa34082c74a3092c509d272c1f89582c1ad4fc2c090bfd2bef3fd82be0f83f2bd034272b7cace02af2b4b32a7f3ec22a5a49942944f4f5280ec68a27029cc1269b8dee264664102644f9ff25bbeed3259629c5255fd18424d63d7324592b4c23b3bbd222e323e622cf36c91ff417a01f8ad6051f6070601f15ea661eaa664c1e9d6df81e97163c1e6791541df06f4a1dd088e41d6b56f01d466cc51d1ce90e1d077a3e1c7b5ed91ae09a331abb22291a57cbae
  | 4, 2 => 0x505e6cd84ea1cce54e94d8c04d44c2b54d306bb64cd615cd4badf5e94ba3f36a4b5246bd4b4afa0a4b32682e4ad08f394a98b52a493afeb14872ed8c48695ccd472f9c3246ee1d8b468e6e5a460ef9d045b21dd745531f9844d1de70447816434444498b43ff89fe43058d804293a0d5428447c1422c7990422b52f1419030394177085f410efd4b4051d1af4028814d3fd3e3293f6e3e9e3ee067f33edd0d623ea398b63e8be94a3e44dc5e3e3756e23c95699f3c8c32983c0ab40a3c03609a3b857a2e3b7cb54c3b5f246d3b5da4f43ad39ec33ac90e9239554820391d6c2f38aeafee371335d836e2e66636dc34323673214c35d7612934f8bb0b33d36be6
  | 4, 3 => 0x6753300c67417532672717ee670b93c966b8685566618d0a65e72eb765645f4a64a4cd3b644f6ec063f0d6db63bdc791635b0aca6344076f6330291362ff589b62adc8d7628e25b6627e15bf621a107e61b614e461573c47613b6af16118ece8608ca4436019a29f600b84485fed54d65f4c6d495eec8d9a5e6b03225d79cc7e5d7944ef5cf77fa95c3721b05beae71c5be8859a5bd321a55b6949965b23a8385a0ae42759f4659c59d72ee959be3075598e66b15964e54558ae2945585f198358473f6957e1163556ee2a1e56e24b765670120c55ff563e555cd05d55356b6f548a1d70543aa918539d6edb522aadbf51e1ef1051d136285115553d50854fc2
  | 4, 4 => 0x812439f180c0fd6c80431700803e1198801cc13f7feab4dc7f86ab647ea6e99f7e7fc7b07ddb09017d77d9877d4a862b7ca9ab247c75eed97c3e14a37b023ae47a955b0079b657dd78fb1a2b78b27c26789348b77854f0e5783dc60c7791664977892d76777c3b6b776abdf87729d74675d92f0175bdddf17552ff9974c91cb274bafff273e7e79e738df1c7721844ad71f968da714c3989712d7f1370a007bb706fc1f3702184126fd2d6e76f2e449e6f25ca8e6f142d076e82aff86e44db276e43f9e86cf71e2b6cb86b1a6ca1f44d6c9616e26bbcb1966b0296d16adbee806a798ba56a31b7e16a0ea45e6997107b69864f21696e3d51690da5b767e9c5e0
  | 4, 5 => 0xa028a2ae9ec880f99d988dfe9c0447069bdcf3bb9ba73af09a743b3c997a306398f845ea98c5bd4898a1beb49855e6db97d775d5975c13d997301d5896d5401696c764d7964c39b895da8ed895a96253957444109529cafa951e636f9404decd93fd048393de4a9093bb870693bb5a029321a0d892d73b009237f23d914f59a88f5508b88e5266488e2661e58e1bde958d04f4228ce75e6e8ce422728ccce1108bef7f478ac9a7a58a86ff938a7cbe2b88cce41b88ae93be8899bd5d8777b87d86beeea08690739e8634a53185d939fc85a640b1857d78fd85028b5e84fd65a084e61e1f84e61b7c84ab311282befe9782a6687d818d0f1d8149cf6a81315e73
  | 4, 6 => 0xc16747f6c0fbb175c057ee30bf331c3ebdc4c3aabd69a3c1bce5a688bc5c09f3bc39d83dbaafb558b8e25449b6356673b5fe6505b5920f5cb55da48db49073b9b48f1671b443afc6b3d1c9d9b3a70ab1b27ad6f6b2269c5ab204efe7b17607ecb1717139b13ed46ab0d32981b07db52eb04ba7b6b04699aeaf4d2366aef18c7cae54ad4dae401762ada15bffad840a5aad34f663ad3033caab47e0e7ab1f29dcaab75ba3aa15b6b0a92a7d2ea9033fe4a8b163aca84c5ed6a82ce935a801a441a742fa61a73f4456a6ba0fc3a692ff36a5f0b2bba5632fe7a52407b1a4cf8908a3289ff4a2e7c616a1c5ddd5a1a144b2a15e07f4a0acb959a0a6226ca07a8581
  | 4, 7 => 0xdaa3350ad8c27b9fd8baa155d8b26882d8adba1ed7ec4d05d7bdc207d7b285a4d7af6814d6f58f0fd6f16782d6e62b91d622fd61d60cf67ad604bda7d5fff1cbd5fe2ee5d566dc2ad4e88039d4e72cf7d48fb0c0d3b67fdad38486b2d374085bd363f77dd3359a52d2a711dbd28a337bd281faa8d16469f8d0eeb965d084b435cfbcb269ceab3efcce1354aacd8a80edcd76d7cacd0e7fd7ccd40690cc2bd1ddcc23046dcbe482d9cbd80e9bcb5bc096ca8f95b0ca84594dca61ef80c9f6a51fc9d70ecec97e2702c955ee49c9035758c8cf56c8c7f9b4a2c688ce73c5fffab6c5fb6403c5d3d3b3c54c93c9c4e0e9c1c3f34e70c3a21bf9c1a225bcc1848532
  | 4, 8 => 0xf61e82b4f5e42641f58e2398f53090e0f492a582f3f1131cf3a5d8e4f3a071e9f3915b6cf2c525f7f25ef8d1f1f29335f137e80cf1174c87f0ca9f51f080a3f5f0757573ef026b79eed35382ee8776dfee84270dee6433cdede81a00edc0dcb6ed09fba8eb77ac95eb01640eeaae4f8deaa0696fea60050ee8af8928e7f4348ce7930055e761ec86e75d382ae731a306e6f0985ee6bd0f57e64ea3cbe5d02959e56a562be563c3bde4c3676ee3bd7624e348d280e2a8eca1e17035b1e1594a88e1181fcae0a234b2e07b2c30e0388440df3ccabcdf1952dbdee8dd1dddacb043dd5f5b86dd1383addd0b4adadcb2a432db8501a9db367acedaeae381daab231c
  | 4, 9 => 0xffd8f59cffc86c93fed110cbfeb9385efeb79bcdfe7a634efd2faef3fcd075fcfc51fe7bfbd0e953fbcfd9abfb164657fb0b4024faf30345fa574bc4fa4fac2efa2180f6f9ce4c78f9873f8cf941dcfff864a783f81b6683f7d7cccdf773d61bf76a0999f72eb9bef62f0e0b
  | 5, 0 => 0x1fb640a61fa8bb2a1f25c77e1ed85c351e2465d51d9269021c34694b1b9f673f1b81cc4a1b7a4be11b6ef9eb1acb7ba71ab4c6761a8ed0771a23ff1a1a093fbd18f025571823f3cc17eeb36417dce06f17cf7ff517ca5bd41791282316ffefe416a9b672166a1f531645d2881598bac51537a9ea1477de601332050613241edc1286570410111cfe0fa599d30de607510dbee7360d8c39440d7a70450d60a4200d090bac0cf4354b0cb3708a0c8406340c7f9f700c58349c0b656d100b3cffd20acd266b0a5a16a6075016a5072d531b06cbfb7c068f674a0621420c05ca8f940595df2c05699dc70505b9dd04a978d0048ba552045a056d03cacbae00467d54
  | 5, 1 => 0x3f9d9df23ecd8cab3de8f7423de6e0fa3de0c47f3d9ac6f13ceff3173cad63923c950c803c0279403bf8106b3be8c7603a9f160c39b8a3b139b0fea2393b1c85380b809636fa909936d0a755358a69fc358870f63560d9c03516c6163462a773345a9aad342b541e33fec38933e0fdd8325dd8163241aba33132bbe5300cbdfb2e21816d2d6f03bf2d08733c2cf11b2d2c54205e2b610e0d2a97e1e82a5a499429b6f47e2974ed352969080728f6500d28a763ad285c794128091b592800e28626e351d625ccaadc257614972454688b2444f5962422555d242252ba23a9dbfb2376d17e225abc4c21e29fbb21c679622145477120bfe1732051cc3b1ffd4d92
  | 5, 2 => 0x5cb440735c9ba8c95c6222725c34788e5b27bc255a5657975a37143f59e978a259b6cad95941f56e58dc224058dbfe4c586211b3572f423956bdbe52552c42cc5319cac152ae96d1526a105c51b1d21d51390125509c6a445085914f4ffa9ca44fdcf14d4f0a7dde4e64e8694e5974c94e067dcb4dee2cd84cbee0934cb78d234c6c6b084c4ad1124beaefed4b0874c34af79e0d4a6333974a537bfe4975e770496ffafa49494224487cf8114864920148017cd547ed9aea47d2f15246d5c39245701e22454fdd29452f2bd9452ad0da4487986f43f6804a42d9d2844286781b4264d732422543e44222216741fe088b41a630ed409a3f3240804bec4034f6b3
  | 5, 3 => 0x76eb9f5276db7f8f76513a8975ff93e7756e68cb756ca54d74e20c69747f1f2974489f487424b777734cab6a72cc8c6072c0bdf07023015d700099d26ffd58996fa0ba236f9d35816f2f41946f1f2fab6e7491506e64cf5a6de7763a6d642d7a6cdad1746cc6b82b6cbe7f586ca195f26c9f13a56c9cb2236c28ea196af8a8ad6aa085d369904ec9693da14d6913460c661c955a6610fce665bac76f657d7e4564b0386663f2700a638479e962de7e0562959e39628562b16274378e6260782f61d5ffe261b101d361845891603f691c6037e8b35fde34e55f9a1aa15f4c6d495f3b5d805eff11cb5e1b0f6c5dda09f65dd1d1235dadc2295d03ad0b5ce1909e
  | 5, 4 => 0x96a72528956a09c895432e219376542f9348a00f9322853b92cd92aa91cddec1917529f591623b5f90dc8cd290bdcc72909ee1658fc611958fb17baa8ea65aab8ea3a3ab8e8722e38e3384428e2d97cc8d2772378d222ed38c908e248c01a8b48b9dc4ca8b4987898b1532848a9be1768a047ac689e86dac887f856e86e2e0b686cf3793869e23c486956bf98689e8938640ed50862ccf9c85f9469585a640b1851efd9c84592a5e844e538d82e00a0181c86b6781ad8fe980d5b09b80997cfb80679ed87fe5869b7f9060327f40e9977e2accea7de946627dd5aaf37d75ab4e7ce8e7817c8f52d47a271abf79c7661b79c1d24079177139789e9aaa7792a8ef
  | 5, 5 => 0xb2fd262fb1d39649b19e1213b160e5e2b15a4ef5b152b547b11f847cb00112f4af84b8f2aeee8161ae8240cbae456ad8adfb3e1faccf4d08abf5bd95aab8cc02aa786441aa4e0047aa40bb10a9cdd53ca9b28cefa8db2025a7fa32bba77b9160a73ec5f8a72b7a8da547ce2ea52a9600a4fc3b52a4b90b56a49bd1b7a4359a33a42d6160a424643da3f8fa52a3d671cfa3728de5a30fd0b0a2d8ac3ea297a6c8a28f6df5a2752a16a24618fea1c23174a159459ba0f21560a0a696cea0a48086a001fc8a9ffe539c9f04a3d19ef4b1119eda8e6e9df10ad79ca3abd09b7b5b249a7468d69a6cc3119996f3169848098897d3ea0097a6cabb9727ad2e96f7fa81
  | 5, 6 => 0xcb53802cca5ff633c99680d2c9712253c8ce9c72c8a3074ec7c2029ec70f3af0c6ad7b6fc6a7d03ec645e6bec59c79d4c587601cc553bb25c44dfd04c42198f5c41a50e9c3fe8669c2eff310c29347c5c28d951dc1dfa597c1b5b0b8c187560ac1741195c170f90bc14cefa6c0eb8503c038b8c3bf3274d9bec412d2be400a97be24087abd96c0d6bcaccac6bc909a27bb6e2b52bb6ad0a4bb06ecbabac9e339babd30b9ba2c059dba23cccaba1f1e66b923e9ecb8e25449b8c4ebadb8848d0db7f21b2bb7de6a5db79461a9b77e5ac2b77621efb7715613b658913fb6582dbfb60d79c1b53ecf1eb4e56ca3b4e09e2fb4890233b45ad253b3ecde66b3dccc7d
  | 5, 7 => 0xe976a828e937b043e8f33705e8eafe32e84b0959e7ceeab5e7c8c82ae7c5a000e7a5940be6ffbddce67fce46e59cacc2e54b310ee538b783e438b33be3e9c6dbe33f687ce2aeffd0e223d63ae1cfd813e0aa0e90e0462aa6df96cbb9df6a3ae4df64b88bdf081fdade7462e6de41da44dd9d1f7adc9186d2dc87aa9fdc845acddc64678ddb92e53edb64c1fadb3fb0c0daf8a3d4dab34147daaad1a8da57fb7fda27a69ada21f3f2d8e53a63d8ddf546d8917f5ed8063ce1d779fbbfd631ae26d61f94ecd4015e0cd363f77dd344bfb5d2d38b51d1652ccecff58b55cfd1de67cf597e48cedb15abce4830face292ccbce02e10dcbd0e598cb8cd465cb5bc096
  | 5, 8 => 0xffd8f59cff87800bff144c87fedcbb38fe1c35b2fdc8db49fda73a60fce8941bfcafb7fdfc51fe7bfb7358eefb428c45fb1ba5c6fb143197fae98492fa956d6bf9a67146f9469f05f7d76faef744dc6ef72b2a8ef7202c90f6c49abef6a6ea4ef691331bf61e82b4f4fb06dff471a2adf44255c4f34de3c4f29b7c93f28ecd46f241d152f224623af18ce9daef6db74ceeecf972ee7406f9ee072715ed840ed1ed05e37eecb7cf8dec751f13ec392e32ebe9175fea9cca1cea06ac7d
  | 6, 0 => 0x2f474c872dc35a212d9dd1b22d6fbb802c54205e2b42fd002af026d72ad82ba32944441728910cf8264ce74e261f17f42616df2125029ba324c4815c24998964249150912373bfe122d42c9421f40ce02122450720c549871e4065cd1e14d0a91d2459041d0c61251c4cec3a1c1999991acafc521a1b5c1a186e076717802805175be9b2167ebc1d160972dd153b4ec5147ef8371376485712766fe6126595bb0f90e7c10f1d2e450ed96cbf0e5b66e90d63e4860935ca5608b4fa360879d88b083ad77907f908f70700687906f05917063f5ebf0626d89105ca8f9405af336804f6824d0402104d0342f9cf0337ddaa02f5fddb0218385100993e4c001d03d1
  | 6, 1 => 0x5a9879b35931249a58bcfd2358871ddb5723328d56b96d6456b13491560409b25593a3e15541a42853970991531903bb52b235144fd72b924fd633a24e128a734d9a4e614d37755d4cecc0f04cb6a5c94c88dd064c0b84464c034b734badf5e94ae5bac34a6cd03a497bcdb248bfad1f47732a214704685f46d5d5234667b1cb4556db1e43d808f543cfd022435961484343aa7c40fe68b240957cd93f6fb3563efea07a3ecde4943ecd8cab3e30e84f3e28af7c3dad5fbf3d084ce73a9cdd1a3a2919be3661bf2535e35c6634f9221f34bd92e3336115603284d74d325ebc79325683a631f973fa31740dfc30b17a1b306a6d2f3002663c2fc34c442f9bd66c
  | 6, 2 => 0x8b414c0a8b254e9d8b02f4388695eaf18622955485bc058484fccbd184d8e4008382e9138374ea798130b34b80b185227f453e6d7ed739257d601b887d55c27b7b5db3c97b300d407af95d157aa0f9387a98c0657a01335f79930e21776abdf87742741f7631aace761caa9c7560ce0374c0030e7490fcab737651ba7280f6f3724e874d7212583371631f6770d0c125700099d26fadc3a96ee525036ebc912d6e8e367f6e85fdac6e01e0e96d686cfc6c0725436b0a84206a9da52b69904ec969821e2e69572636694eed6367e36ec26580f9606535248a6414f72b636f1d96615096cd6139bdd85ed8f8ec5d2ba4395c65031a5bcd8fcd5b1760205ad31042
  | 6, 3 => 0xc82a4e78c70cbdc8c70c5a48c6676fc9c629c73fc5f96a81c5825014c21db85ac083ac48c038e57bbfedaa12bfde371dbebed031bb5f66ffbaf4e799b970b8a9b5d6a347b40c0b47b38793dcb37a2dffb34bd351b3439a7eb2fa4587b15ac357b158ad0fb0c4c215b0b62913af973d23ad32a899ac719787aa793710a8fc3611a8fa3d0ba888922ba7cc66c2a5f75aaaa5cfa42ba4d2166aa42a80b89f57d0349da1d2b89d44baad9b770a369b6ed1639b500dff9a1c14dc99ff40fa993e76f19916a4ca9794217297941ecf96f519d996019b3795546bd0911bcb6190c9211890c0e845906c6bd98ea9ee8a8e9d72eb8cc0460f8c5bef5b8bc205318b607f79
  | 6, 4 => 0xfbd7e007faa9c538f9fc3054f99e9bb1f9734b7df96b12aaf879cc89f84d81faf7174645f454d9f5f0b5a60bf05ab396f029071eef36d3e2edb7d9ddeda11fa7ed98e6d4ed3bd728ec7b5624ec4ae460ec35abcbebf3dd49ebacd05deb0c2808eb047504ea5d6b67e98fb33ce8b21eaee4763b1fe25f6f8ae1617b22e159424fe0637ff5e03bb19fe0388440e00daad1dc851221dc07acb5dabf3809d982c8fbd95733d7d75bfcc7d6fa1347d423db70d3a9b4c8d3678b5cd2784173d17de2e1d17c7a57d1198c2dd07db1f3cffee8dccff609b7cc3c097fcc2257dbcb5387c3cae03226cad7f953cad34aefcaa51a6fca5f9173c99680d2c8a647b4c832874b
  | 6, 5 => 0xff1a6c23febb539efdf4a2a0fcf8d4a3fc68aba3
  | 7, 0 => 0xfe971ab2f9554771f92dd199f8c4e5c0ee12c54deab44034e5f2c308dcc8f24bd8af2972c708d5a6c68acfd0c43bc065c0a94172bde6d522bc1d1430ba47a138b749d50ab40748eeb1a2b464a5d0888ea0e187959990e4099437159c8ff96af68f8b65ae8302b3d68061f03269904ec962a89ff75d017f515c62227255d974724e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f2f71dd0626bd9f66242a74e0196926bf1957081117a485a0167ebc1d0ee8d64b043aed2d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa6302a420a8061225504305000004200c60982d0144344844028c92a821828000000000000015288202460a0026544404c8404002886890860200018c1210c1400820246098026412410c1400e0a900b20a80659500d12110098aa89086020100095410c13000f302a420a80748049043050002c8098a42200b7581521054034aa12821828019541012305000000918242182c64c031484402002084218260b95210c0039008348a98042201064941400e4010002c821826000052104304c022a03180422010000000000006
  | 1 => 0x530880990811c16214543101e2a62980422010000a414c83090d30880990811c465501321023020519082a04b214405901408000000000c20c00500d1210c0a906c02c82a01e054832105409ec990a2202810000000021041834a0a0a64204d0588414c8409a0834829908120004904304c0282c4a0a64204a75844040e408c231280990811810394841500c000010860902e1188454c840aa0814829908120015412304c0000001824210283981521054036e1300b2028114d6054841500d904c02c82a04f20d951101408
  | 2 => 0x34829906120032016414c2400072888098471181454c84080020205190610000014841480fb264208092052654951101408e0a900720a8074932144405020000000042883704c8525054090c81c68908804856151532102b826402c82a04b754402901408ac814821908140052016414c0e0a0528264204b754453501408002a06090a6000041109304c0000000000508365584404c840800208841826000000104304801888a98042201325495150c407e6302a420a806166054841500c3cc2202642040000a410c1300
  | 3 => 0x308809906100061515320c2400a62908298180000414c820b0f32a809908100061515320c2800c420a07181800d8059053090029aa420a606000594d414c0c00c429a8298480141414c830900290a620a6060040485320c20004c02c82984d10d90290140800328829926060001901320c20000002460900001053540a309002906420a6120061101038c2000c428a86183800c851101308aeb08809908100000105320825902c82c80a04000995110130800302a420a60600000c121480000caa0a641848009905905303
  | 4 => 0x6ca8805202811886110132102000c4a0a64184f214d51101408ca1908090a8100062115320c2800000000000480184454c830a00190a4a0a61200001083048000082a826418480000424c12000020a640146120003948414c0c000000c6090062584404c840800288052026100052544404c232a03202642040014453501308001b20520a612005200e414c0c34caa026420400000414c120000000608144000036544404c2000c420a64184a6144059014080029aa2202610000001641480c00c099082984801410390c307
  | 5 => 0x2006050c028c1c00a6a928098400000414c92090032a80990610000014440482000c429a80984000000000000c000348a9906140061101324c200000190829048018132006308000008a990412000010532480c000020a07101800005350520900290a2202611852151532102b828612a072038000a3210530900318a4a0a6060005948414c0f10a229a80a040014853505303002880b202610000000030441400a299286183f04c81540a40a00312809906100006901320c21b0a402c82a01801493250c307
  | 6 => 0x212a09906120032101214c20000002c829048000003905203000004299041000000c8018820006c81480984001445250130800000a4a0a4120021541320c28008c990031850000053505203003028a9906100000000018430008ca826418400098059013080010a8a990610000000032440000c0a988498400000404c8208000000018220000000c943081c0000212641050000002905209003108099061000001050388240084a826418400000018c82080001ca0a1860e000014941480c00c099003185001854300a307
  | 7 => 0x232a2990612000000032443000c2a988498480000514c8209002184a81c60e0000085320828006c02c82981800c95050c307000000000c2000042541320c28008c9900318400000531052030000000014200000000a41480c006401482984800c81540a30a000348a990610000000a32082000ca2024298400059059013080000084990410000000032042c00a09928618380085454c830a00000a2a1840e0002941320c2800000004288000185404c830800000a420a4120050485320c280064a8a86183800c802901308
  | 8 => 0x8080c41000000d502882800000006488180000028c820a00000052024100000016404820000029a809040000000000000000006a8144100000115320820000000082881800000000000700000a4a02410000000041442400002020710400000504c820a0000007212414000000642482000002828610380000000c81090000062a0241000000d4214828006c02c8098400115214c830a00000000000060042545320c24000728a86183800005310920a000000721840e0002941320c240000282641048000032505209
  | 9 => 0xa2a124140000109320824000029884904800000000000a000006290a414000010502880c00002124290500000531092080000000000010000000a3208240000000868818000005909208000008a19240e000000043041c000018a8490500000515012080000080992410000000003840c000022a0710380000001091090000000190214000000e424820000002c84905000004300a20700000032124140000000320420000020242904000005210120800000a0990410000000002840c000022a64105000003200620a
  | 10 => 0x708500000000c910a000000021a20e000000004841c0000000628850000000006108000000001c20e0000000018428000000042884000000000a10700000001922100000000314420000000042885000000010910a000000021220e000000032441c000000005084000000000e1080000000202210000000042442000000000508500000000d0107
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 1, 0 => 0xd06430170b054281309014220c0803c1c0d01030160a000141208038180a04018080200
  | 1, 1 => 0x15030783a11010703610
  | 2, 0 => 0x1906852060f8c400300f8bc4a2e16830482c158a85228138004c251208c44011084c401f
  | 2, 1 => 0x1e000263b0007c7439000e0003700094662a1b0c40013000d43230170d03433098bc662d
  | 2, 2 => 0x1e8683e45128186c332204c1e202007c864214804684120030021f0f8bc683f1109c7c3d
  | 2, 3 => 0x120306242180cc7a1f261248c452591c1849170c07c472507c9245240b84a071c11c8446
  | 2, 4 => 0x128889253001184a0c06150563429800523300118a451280946046279389a37030cc0027
  | 2, 5 => 0x198581e59000004a000012cb00c231387c32230987c572b118aa25
  | 3, 0 => 0x268889c67301acd4692d118d04633998ca6431918186230800c05f0d178ba5c1f96cb446
  | 3, 1 => 0x3e1b4005c33800f6753d1e4ce783b84cec75149d0e672389c0de6e319a0da67331b0d263
  | 3, 2 => 0x359c8fe2d06184ea463f00090743a00034822e00102313a200007f128e04a7e2e118fa62
  | 3, 3 => 0x33a305a8b439a114893d95d10633718cb6672b98d0e86182148c663a1dcc65a4220c9c74
  | 3, 4 => 0x4419cfc912f2502685149f80087498f0c661369d4e2923688922901e18d1e5e472350a6f
  | 3, 5 => 0xf9687e743a2609c953999cc096309e5126312868e8972f258ce22271d0fa7400224ca95
  | 3, 6 => 0x1f9a13c7d368e8cc942d2593a744e26cc69a189d0fc63451d4ee923a9b4bc99001d0cc00
  | 3, 7 => 0x3398ce88438938ea8b31800ce9c339a11a3a31a5cc873319ec002f3c234c696429d4d29f
  | 3, 8 => 0x3019cdea33a000e8630019cce903198d44744f138607b3398d107400000c68c508e0e0a0
  | 3, 9 => 0x2e1a94c0043210c64d1c19ce8744c274e86352985483a001d0ce003f98c00633a119209e
  | 3, 10 => 0x541acd06733194de632f920007d3399cd2631e1688c46301d14e46319d0d661000fc7e8e
  | 3, 11 => 0x5400000634baa55675129f8c073232a8bc9033a20c08b2f2a4f4953399cc66f338e00063
  | 3, 12 => 0x369c0ea003f9d0c68a23270007456a8d5885001fcfa674d918e27f00000c6464e9713c4e
  | 3, 13 => 0x4631ab8ae9b0f920ce3c4c91924a9
  | 4, 0 => 0x2d199465a5919944bf002f918bd332f176b25d2e570b75b1696ab431acd44b2462c560af
  | 4, 1 => 0x669d15ecc6599990ca510019266641e98ec662a3d76662d2d588c300308d47f5b28982c0
  | 4, 2 => 0x37ac144b96c9fdb0b66b9b8d4d66719976d52d350c2d369000be663fb4400d05c1699ece
  | 4, 3 => 0x6bb89c27f3fa3d9e5a3f9a9c0df33378ccd26e9b9b8d053b59868f5396960d76dadcbeda
  | 4, 4 => 0x371c6e93fb9506bd5c168feaf74199b8cb69998feb051b9dcc5a6bb5dcae471981b0b2
  | 4, 5 => 0x5bb5000ed5a209b8613329d700061289c6db612d5d8be5119968dc4ca15d8eb5c2ed84ea
  | 4, 6 => 0x57a0982dc3a3298e00699e9d8bc412099ef147999e0da77999c0ee41360dca3332c59e99
  | 4, 7 => 0x7b31dea5a7a229a87d68bb5e48c6996984b372199a8b85cac1aa825b3cda8e56e3c8e8d4
  | 4, 8 => 0x3330cfed47a16976c879ac8b4e47a1fdccef5fae5a8d95c3d0fea76c3dd947f413d1c0c8
  | 4, 9 => 0x2d32da6ba3fb65ceb058169a0f4542e0e8b56f361e6f87b359ba7f479f91ef55da3d9ad3
  | 4, 10 => 0x532c0cca25a335c6ba373b4eaa33a169d0c74135800ef4cbe9787e7c30c9cf97c288ccbd
  | 4, 11 => 0x7eb4d70a77ba0d44f36c2f4006669bb18ce8663d9ace77e34daccb3fbed46c77c1a9907f
  | 4, 12 => 0x3f968fef52d3e1848a6eb2cfecb73199fe5a3f801a2f565ba1185a3a20cfeb07c1b8e8fe
  | 4, 13 => 0x541d1728f5c98dc6f73f198dc7f7f32d905a78b14fed771b3514f431bd1bc7131b19aef5
  | 4, 14 => 0x77b98b4745a97db07f412658b0341139baf2811fdc7015b2e4b4613340178f441344005a
  | 4, 15 => 0x82b2cfe8f3fae504dd6b321bd042d1fd1e994ea98e86a7232998a87a32d906664318cc66
  | 4, 16 => 0x7130d1e5a80b0da07f3716960e05a231647f5bb5ccc9942c1976f800199907d6634586ec
  | 4, 17 => 0x83aed76b06035d6aed80aecfe5a67314eae445a75967f539fcfecb332edbacb3338000e8
  | 4, 18 => 0x425acb74c969aee341bd176d93faecfeba65b60b47f57b5cc7086c39dbc63
  | 5, 0 => 0x83b30011a8e46e35158cc61cf178b42d99108ac4e291389325b5118843e090e86c32170a
  | 5, 1 => 0x664922f2391308011d9099a40bc5d455711a2d441951f64969f51687c4e08665d47a3b03
  | 5, 2 => 0x8926571198fc8e5101908024f268c2e0ccc8633e9751692b2a06eb8ec8d94ba664563315
  | 5, 3 => 0x5d451b52e894b5752c5c456571659c6e55160045d32da64ca5f50f7d4360923654423123
  | 5, 4 => 0x6542a26cc9649621106bc362b1698471b8f48a2f232e78ec4a2d21334422d2f73b29badb
  | 5, 5 => 0x88c360eb38999a1ab29a2ea373393c6e652e94b8e431898cbd991073cb61a00584b25d18
  | 5, 6 => 0x92cde2136413ba1b159acc208e78acb9aefc5d4d5f92133440b51573c39a8cc8d96a5d10
  | 5, 7 => 0x7d4523516664e629298899a3200664860f0b91435710190aea39349a999910b97404b538
  | 5, 8 => 0x7d40e332b8ac32069996c65751a73aea0f1659489711389496471a6544a07277744a46db
  | 5, 9 => 0x86c8d98dc8843619168c37561168bb322b150043620d775c59b92a9c36e46cc8d39e4910
  | 5, 10 => 0x8dc49cf2a9c445a8cc8db262b1086ace3f1b89439f50d86265b5328d39d851f88332432f
  | 5, 11 => 0x85c86650780c0ddd0e8aa66411388441053486cc25f1e6dca22b2687c366b3575c6220cc
  | 5, 12 => 0x7a4c234eb92caa71188b33236cc8d19a24828ac5a2acc8db8e233a96c8da9218ac357101
  | 5, 13 => 0x664f1b5128dc562d1f8cb3217135d44970b38cc4df5239a4b63adb894e6253c9daea2521
  | 5, 14 => 0x6644e1b1566492451f91cd226fc8e44247129836a2b0d7d48e353e664927aca4cb21f503
  | 5, 15 => 0x8c39d991b90d021d2f6daea2101942fe4d187739e48eb954e22d0e654fd751991c41991a
  | 5, 16 => 0x91afe2ab88ac5961219ac85b51b77454012988cbe3b1086c8533258845e2b18934363323
  | 5, 17 => 0x2e231356645a426673c562b20974c1dd24
  | 6, 0 => 0xa5d128707a550e933293522650c83d22872ba3c1e8d154ccf22b458380289439bc9a8541
  | 6, 1 => 0xa8cca872b8941e870799542192ba0c529f26a2d128f4ea449a8b07a6d2a99269e4ae8499
  | 6, 2 => 0xa14ae834e4ccae6552a4d522932a7d26a153004f2654da952a5732a7c9a0f079350a9148
  | 6, 3 => 0xa141e99079949a8a99a250a650ca5d0a87358acae6b079acae8315aad169600a84ae4d32
  | 6, 4 => 0xa1d0aa35583d0e9d0793516654495c323b37a7c9a8b37a55068d4ca5c9a5742a1c529b51
  | 6, 5 => 0xa44ca794f934ae890ca1c9a79378950e4d4aa44ca8532a7d22a09995c1eab48a15225932
  | 6, 6 => 0xa45269326a34ae5c00a7c1e4d459353a8549a445229079351a0f2ba0d4e654d95c9a5746
  | 6, 7 => 0xa2d12452c9e50a8f26a641e6546a450697428951a8707935160f50a2cad3342a1d1e5750
  | 6, 8 => 0xa9d5533264cc9a4d4583c9a9554894ca592ba149a0f48a8c529b4f935164d42a44320f26
  | 6, 9 => 0x9950aa4999953e9752a450a8514a8cae9132a7c9aa554a9c1e4d50a6d26572ba153e5741
  | 6, 10 => 0x12b9bd565947
  | 7, 0 => 0x8a452793c9ba666f379bcde793c83c526f149e4de79374ccde6f3c9bcde6f1483c1e6f3c
  | 7, 1 => 0x2293c9e452293c8a4de79144ccde79378a4de7914
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 4 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 5 => checkCutEntry dom_58 roots_58 4 s ws hint
  | 6 => checkCutEntry dom_41 roots_41 3 s ws hint
  | 7 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 8 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 9 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 10 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 11 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 12 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1_0 : ∀ i, 0 ≤ i → i < 16 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1_16 : ∀ i, 16 ≤ i → i < 32 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 16 16 = true)
private theorem z1 : ∀ i, 0 ≤ i → i < 32 → Z 1 i = true := (range_split z1_0 z1_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 16 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_16 : ∀ i, 16 ≤ i → i < 32 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_32 : ∀ i, 32 ≤ i → i < 48 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_48 : ∀ i, 48 ≤ i → i < 64 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_64 : ∀ i, 64 ≤ i → i < 80 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_80 : ∀ i, 80 ≤ i → i < 96 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_96 : ∀ i, 96 ≤ i → i < 112 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_112 : ∀ i, 112 ≤ i → i < 128 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_128 : ∀ i, 128 ≤ i → i < 142 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 14 128 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 142 → Z 2 i = true := (range_split (range_split (range_split z2_0 z2_16) (range_split z2_32 z2_48)) (range_split (range_split z2_64 z2_80) (range_split z2_96 (range_split z2_112 z2_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_32 : ∀ i, 32 ≤ i → i < 48 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_48 : ∀ i, 48 ≤ i → i < 64 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_64 : ∀ i, 64 ≤ i → i < 80 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_80 : ∀ i, 80 ≤ i → i < 96 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_96 : ∀ i, 96 ≤ i → i < 112 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_112 : ∀ i, 112 ≤ i → i < 128 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_128 : ∀ i, 128 ≤ i → i < 144 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_144 : ∀ i, 144 ≤ i → i < 160 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_160 : ∀ i, 160 ≤ i → i < 176 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_176 : ∀ i, 176 ≤ i → i < 192 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_192 : ∀ i, 192 ≤ i → i < 208 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_208 : ∀ i, 208 ≤ i → i < 224 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 208 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 224 → Z 3 i = true := (range_split (range_split (range_split z3_0 (range_split z3_16 z3_32)) (range_split (range_split z3_48 z3_64) (range_split z3_80 z3_96))) (range_split (range_split z3_112 (range_split z3_128 z3_144)) (range_split (range_split z3_160 z3_176) (range_split z3_192 z3_208))))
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
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 231 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 224 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 231 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96))) (range_split (range_split (range_split z4_112 z4_128) (range_split z4_144 z4_160)) (range_split (range_split z4_176 z4_192) (range_split z4_208 z4_224))))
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 175 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 175 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 62 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 62 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 12 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (70369818790521578 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 13]⟩], 14⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 9 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 9 ≤ t := by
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
  show 9 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_126390__k9_aux

theorem PEqualNP.Outside.V_meta_126390__k9 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70369818790521578 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70369818790521578 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126390__k9_aux.upper, PEqualNP.Outside.V_meta_126390__k9_aux.lower⟩
