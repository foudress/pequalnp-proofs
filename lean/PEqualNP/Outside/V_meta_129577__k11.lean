import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129577__k11_aux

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

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xf0f0aaaaf0f0aaaaf0f0aaaaf0f0aaaaf0f0aaaaf0f0aaaaf0f0aaaaf0f0aaaa
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xf0f0a0aaf0f0a0aaf0f0a0aaf0f0a0aaf0f0a0aaf0f0a0aaf0f0a0aaf0f0a0aa
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xccaaccaa00aa00aaccaaccaa00aa00aaccaaccaa00aa00aaccaaccaa00aa00aa
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xec2aec2aa0aaa0aaec2aec2aa0aaa0aaec2aec2aa0aaa0aaec2aec2aa0aaa0aa
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x30302a2af0f0aaaa30302a2af0f0aaaa30302a2af0f0aaaa30302a2af0f0aaaa
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xcc00ccaa000000aacc00ccaa000000aacc00ccaa000000aacc00ccaa000000aa
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfc30cc00f0f00000fc30cc00f0f00000fc30cc00f0f00000fc30cc00f0f00000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfc30ec2af0f0a0aafc30ec2af0f0a0aafc30ec2af0f0a0aafc30ec2af0f0a0aa
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_21
def pairsG : List (Nat × Nat) := [(0, 1), (17, 1), (4, 5), (4, 20), (16, 20), (17, 21)]
def r1sG : List Nat := [0, 17, 4, 4, 16, 17]
def r2sG : List Nat := [1, 1, 5, 20, 20, 21]
def mpG : Nat := 0x3f
def pool6G : List Nat := [18764997394689]
def xsM : List Nat := roots_21.map (· &&& dom_21)
def goalM : Nat := goal_21 &&& dom_21
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda66e057
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330000c000c220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 22 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x32322
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38f27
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_21 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_21 goalM u ys) : RunD dom_21 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_21 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_21 roots_21 goal_21 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_21 goal_21 := by
    have h0 : isConstB dom_21 goal_21 = false := by decide +kernel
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

end S_21

theorem low_21 : Lower dom_21 roots_21 goal_21 4 := S_21.noCircuit

theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33003300, 1, 9)] (by decide +kernel) (by decide +kernel) low_21

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 1), (9, 1), (2, 3), (11, 3), (10, 42), (11, 43), (32, 33), (41, 33), (34, 35), (34, 42), (40, 42), (41, 43)]
def r1sG : List Nat := [0, 9, 2, 11, 10, 11, 32, 41, 34, 34, 40, 41]
def r2sG : List Nat := [1, 1, 3, 3, 42, 43, 33, 33, 35, 42, 42, 43]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057160961]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x27c2dae9
  | 4, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000000c0c00000c0cf0000000f00c0c00000000a0a00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc033ccba3008aa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0f3ce30f309ef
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 5 := S_43.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 1), (9, 1), (2, 3), (11, 3), (4, 5), (6, 7), (39, 7), (9, 13), (10, 42), (11, 15), (11, 43), (12, 13), (14, 15), (14, 46), (32, 33), (41, 33), (34, 35), (34, 42), (39, 35), (36, 37), (39, 37), (38, 46), (39, 47), (40, 42), (41, 43), (41, 45), (44, 45), (44, 46)]
def r1sG : List Nat := [0, 9, 2, 11, 4, 6, 39, 9, 10, 11, 11, 12, 14, 14, 32, 41, 34, 34, 39, 36, 39, 38, 39, 40, 41, 41, 44, 44]
def r2sG : List Nat := [1, 1, 3, 3, 5, 7, 7, 13, 42, 15, 43, 13, 15, 46, 33, 33, 35, 42, 35, 37, 37, 46, 47, 42, 43, 45, 45, 46]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [15561239691533]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 9
  | 4 => 260
  | 5 => 635
  | 6 => 327
  | 7 => 26
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfb46b0acd1c43d40ca2768e5986225346d42f73449de228e37c15542248a039f2350f4e1
  | 4, 0 => 0x3f71ecdb3e4638303b644c803b0042e239fb138439dd0e5c362f78d0348ca369342b2c7a3409966233409d7d3325702632e453d9311270522ff831312fb128262f951c662f4849e62f05bfa92d875eb02ccc0c8b2c4bbeff2b86cf922af625852ad9587b294a7dd527090e06264b413025f05bd924e7521f2413e00c22b57823225df3942220586422113298201ad8d51e998c581df1fb101da040931d9523b01c1dc7231a8a07c7170fc026165d9ca3159c6b3a149cc0e213873f9912ba67e01049e6810fe9fd2a0d9d13a00cfa21e30aa44fb109544c1f09037cc808c4963e08a3ea4b0729211c0538b8ce040cd9110346d6f502d0494702cca7d6014228e7
  | 4, 1 => 0x78a5ee89784cb29077bab09f778b564f773dccc27704d6d3753976ef7182d48f7152f4577110aaa46ff3e3066fe1a3036fa498706db6936a6d8d36926d50db8e6a9d0b2b6a542d7d69f16f3969916d756965663067e32f5b67444ea166f2a59265771e6365451f2a63bf895563b265836320b80962314d796213491360c2ea2060c23dcb602ed2f15f8b8a745e53b1f95e4211055bbdae00590284625851ce0157c90ad55696e2a0560bc2ae5587484d5513691f5451622f53b985245323cb9e52cd242651c309955022c5e74c91bcca4b3445394ab030894a9134694a87b24f4a0d96ce496ecd1047fd76ff469e483c45e58c54455ca6774072537d4050add5
  | 4, 2 => 0xb5c866f0b4ec2057b44d178cb4027ae6b3854c31b1a43192af60754ead9c5b4bacc7ca08ac6d6d73ac55ba6aabdff0f6a929c522a823fb79a7f9d924a7dead34a71a7e6ba68a0514a652d38fa5c0d19ea5729c3ca487efd2a336aa00a064953f9fdf34169f5d3dad9f4d32259e0fcb459df881da9dbf37819daab96f9ca4c6299c77dd8d9bfbabdf9b9b4c4d98a32c2a973719f696f1e8b996371b3295c42a98950aacde93cccb029229502a921e517691853814900ee5ae8fdc4d738fc5d6a88f93e2758e970d658d54c7318d461db58b6d6982891920eb88e7b45d85086a2183a54cca82c54f627f94f4e07b6468607af8e1d17a6b670e7a2542d179215567
  | 4, 3 => 0xfc282914f959f1a7f93f454bf74cd2f8f7048277f57dbc6ff44bf453f4487f1af3618d88f2b60408f126d69cf09517e9ee413915ed5624efed0072c4ecedee0fec966980ec58ce50ec0b0fe9eb595d7fe8d72650e73778a6e64fc357e606ed6ae2a67161e2568448e202ffcadfe998d7de495376ddafb6c6dda63748dca107eadbcb29e2dab0602dd73297cfd3f03aa3d3dbda6dd0635dfdd02d5316cf7200f1ce6ab63ece3b6726cd051dc2ccfea40acc49f1a8cbf2de12c7f716c5c7ef95b7c5ffd909c55b6c89c503e7fac4f809b8c4bdbfa0c45e9779c3614f18c2c0cd3bc19ce417c03b1816c0247275be846a3fbd9a0374bba911ccb9b0d2fcb7c35ca0
  | 4, 4 => 0xfede5261fe337415fdbea0d9fd7821f0
  | 5, 0 => 0x11250e6410e55ff610df8c3310ae033410752dd71016d69b0ff867160f8615460f49110e0eb7f6fb0e13a1f40e10540d0dab838d0d57074d0cfd36fe0cfa21e30c678d7c0c16e1300bb97ebf0b990dd70b087a0b0afe54800af1ee9b0ae9c7780ae04f580a94bbcb0a5e78830a53b1a80a4e13810a0561d809ca4aac091596180853413707d5f23106bfad53066aa2c606638bad065899fd062f298005b9a97b05b00e7e058fe465057dac7d0576dc480538b8ce05311c35052e6d7605256e5e050a41860482e012045edd9f04048be202cca7d602aaf12c0291f4ec023a23f00215b14e01a9deec014c10ae00deea3000a6b81b0062d54200543e68000900a5
  | 5, 1 => 0x22b57823226216a0225df394224c4daf21cebffc21a8f46521945113212606e32114de4c20e8ac47201ad8d52008ff501f4525321f0bcc481ead1b7f1e8492181e2cc11c1e0a5f821dd36ff01d9523b01d00907d1c8009fc1c2349891b91172a1b8af34b1b7ddff91b1f0c2e1afc200d1aa6f51a1a9ef3561a720e0c19fcdcbd19f21c8519a50bc1194c792e18dd5d5318cf6efa18874a9718441d51183d1b9217db246a172f4eda171b592b16ed01bc16cbd981167f3d69165fe773159273ee1567418e1542b0091510fed214ef6d5d1487416d13f7efef13db54ff130fa4dd12f92a4f12d515c312bb5e8e1265ac17124313d211fb318c1187b91711320a15
  | 5, 2 => 0x34826b35345e2c21343fe85834354a7f3411ad533293645d3291d6e431fe107d31de32a2319f5b863197e35e317a4bec316e1d38311e906b30cfd21d30a93f8c2fe5c2bd2f5055152f26b51e2edde7ab2e96d5cd2e3161502deb890a2dc1c7eb2dc1ab062d875eb02d6d1a962d6a30722ccc0c8b2cc0eefc2ca6b4a92c8ca88c2c0fb2aa2bf819812be1a9422bd434aa2bcb86c62bc397a42acc98342a6c50b52a67f71c2a1c45a82a05c55e29e387c629dda7d22988ced0297828b52967f5e8295f5e472949b901292d9d8f29288773283add2327a68432279a239c268a894926631afb2619c5da2616aa1b25bcf4cd259c133124bcc620236e9793230353b7
  | 5, 3 => 0x47fddb0046f71ad84666209f465417d6463cb7eb46273e5d461d90c34617139e45bf42a245b1873e458142d54557fea744b15d9044363c4043db2c0843a8844a436d628d42cf4d0c429c5b8742610c2141de6b4440ad272b40a7d96c3fb0a4863f57a6cc3f11cee53efa62863eeb80f53e7d55563e567cc03e2c55fa3e19d96d3d6ce25a3d41e6783cf9c3143c8737673c2024113c16750c3bb1a48c3ba04c273b869e6f3b0042e23a94ae7139e6f258399ea23b3965840738c44fda38ba1f25389d85c93877e17c3764ef8c3747e132372a9f95371896cc36e4258f36dcd79e36596236362a5f5635ce306b35a2d593353e051335258ef034e42291348ca369
  | 5, 4 => 0x630dec1a6288791062788d47621e03096213491361e74ef861de8d3a611226aa60a0e28f609723716076d0b0606c85b36056d1605fe3cfbc5fd3bee65f9de47a5f40a30b5ef011875e9c34815e81c4ba5e58082d5e495eb15e3a25245e2d17655d996e945cfe2a975c4fee8f5c0f6e165a9da4a159c03b5059bdd36058e74afd58d2b93358771c2f585a206b57b5efc5573bf7735733be8e55de5afd55cbafb454ba6adf54ab889954a88dc65367caa75290dc5f525f19ba50c01f155071a35e50438364500522014ee6c01b4ea9775a4e7e3d654e51bfe54dbc82424daa0a844da2ae7e4bfc22cd4bad302b4b791dd44adae0e14a24966348dd25c248bdf19b
  | 5, 5 => 0x78a9cb1275d782a175c9ae44753976ef744b4ee2742d5f5c73f2d80b73dc80a2739aad217344437f733b4c7572c14d28728d54bd71f1c94e71bac4bb7167d63b705073217026a4b66fa498706f2c7f716f130c416ed965846e81a9396e72b8436e3f6b906e059f626e01e3476de79a946db9bfe36d9c65286d7b1e896d68986f6d45504e6d20bcd16c9e8d496c6aeb5b6b7303596b6a5fa76b665bae6ab5b6496a542d7d6a3bd29b6a2580d66a21409769d925ab683a5af26813567f67714778675f6d7266ca70d9668e2d3a66867d1f665f90e9664537fc6636395265ad4cd16570b82264ff63e064f23adc64d00bfe63a49a2a638bcb0a6389351a6351d3b3
  | 5, 6 => 0x973719f6971cdfe196ca2dd5965ead85961e5b749561d875954fc74a953b062e94fb19f593388a1692fc80c692b0972d91853814916ba7319136cd7f90f5ae67909622408ef9cc288ee996808e8150868e4d3dbe8e1f83108dbe27668d7e08278c322c8f8b9f8f938acedbdd88637bc08826a3ce88136c9d87f958d986d324918687a929867ce0f0862d36ed852bf01a84d69f4b83da8b1e83a54cca8368e066833e79be82dfded78254d44d81920a2d812f08a5807de67d7f7644f67f11bcb47e42b7e17e3367fe7da9a3277d3d64517cf540ed7ce331f27cc99a587ca7534a7c665bdb7bde9db27b6967487aee93de7ad765577a1c3a7078fd1a2078bdd7cf
  | 5, 7 => 0xb82f6160b70a2e66b6544563b606f8e5b5ff79d8b5dfbf44b4c07a39b3d7fe7bb2e7fd61b2bccb01b1134c2db076c7b5af8bda5faf4da332aee8df7baea0cd70ada448e6ad97e301ad675019ad046ce9acf24c17acee34ddacd2f009ac56c1b2abba4676abae90adaafb61eca927a646a88f50f4a835d8cba7fff11ba7f9d924a7df950aa76722dfa6bd78cfa685a295a674ab1fa4f37b9fa4cfe5d7a49c7d71a488e1d1a42759f1a3b10f6fa38149f7a362da72a2740b20a1309412a0f38366a07541eda0724e89a064953f9e5c61f79dcaa11e9daab96f9d5c2fca9cf9a8709bcdf1409b6eb96e9af030dd9af01ed29ac6edf49a0e9d7198fa57c197df46aa
  | 5, 8 => 0xd6bb0d7ad5a6be2ad514bc39d465718fd34a07ced323b9ded28eb5a9d24569e3d0ffdd7ed07a2c1fd042669eceb38fadce717b2cce6ab63ece14d634cd2b8a7cccfea40accc89d52cc33711ecc0552adcb2c8302cb17515ecac2a409c8782141c857c35ec85013f4c8209cb2c807c373c804d00fc7f716c5c7333145c7110009c6360777c633aba7c5dd81f3c54f354fc48c29f6c45e9779c3f9edf3c357cccec22a1798bfb7b6cdbf74afcfbefe7dd8be69ec91be5965ebbe3d811bbdf12f0bbdbc6006bd7bdb4ebd5c0f4cbcb42c5dbca2d123bca066bcbc9aaea5bc5c9e7bbc535ebdba816a90b9ced48eb99cb93cb95abca0b92531cfb8b9c2abb83e4fd1
  | 5, 9 => 0xffd2ca83ffce16bafed4d303febd7cbcfe8a9facfdbea0d9fc63c7c6fa36c00ff917c02df8c8d201f8c4598bf7a2a65ef74add48f6f3a876f44bf453f3b8b91ff3239960f316f5dcf1ffe16ff012e81eef785d10eec89a6aecedee0feba74958eb8d48c3eb5c4c26ead11a5be8d69701e8c38529e8ad64ade886c96de69fac36e681206ee64e78b0e5536473e43552a9e413c356e3f455c6e3bda8dce38fde95e378ebd1e30633dde1de1f7ae12577a8e12349bce0c2ec00df1319caddfd62dfdda63748dd92ecd8dba790addb6a8001dad91108da766011da4f4c87d78f7d39d7459f64d73297cfd72afb36
  | 6, 0 => 0x204879841facb8561f7033c91f5500e11ec7ac1f1e8492181db20a241cb071271bd883b61bb76bd81b166ba019fcdcbd19e066be18441d5117fa5bd4176629e416b4c83a14de6d0414bc681a14abc546140214ae137fdc2e12a2c9fe12550207117b9b0a115886ef11320a15112d08c510c838451016d69b0ffda3820f49110e0f1d1a690e7023560d8a78630cfa21e30bde243f0b6ff5ef0af1ee9b0aea33540a68c5030a53b1a80a2cfba309e86dfb09dfeacd09c790d609bd6021097b2278094bde38075a67fa073f3ae206a6168f06619de20641460f0628cfec058fe4650585ac3105616d1d05427a1e053fdb7b0514ee4f0352024a0301517901264663
  | 6, 1 => 0x43aa6ef042be05b741de6b4440f974af40a7d96c408997123f84ea353f42ac8c3eeadb903d6e2c573c6da0a33c699caa3c2024113c08d0233be104923bb8f7453b576e793b28c1d23b0042e23aecf8723adc66a7374878f836dbc10036b08dcd3654b14c3645a900362a5f5636255c023602a4dc35ad773a34a7db26348ca369348c7616348506d0345e2c21337bce433321440532acd74431a37a6a315a125c30e710b830d6ffe22f9f757d2f3d66202e699e012e016b932deb890a2de94cec2d532f8b2ca0dbd52c4a52472ba0e59d2ac37c4c2ac1145c2a8e380129ce8d8628b930c127ff330126e19bf9246b0ba323941d5b22bc7a4a21de4b0821c36011
  | 6, 2 => 0x735d5bff72c14d2871f6c4627167d63b70854d276e3f6b906dfce96c6dadd9d66cf5da636cee0d7a6c512b576bf371d96bca2ef06b6a5fa76a542d7d683a5af267cd6ed1675f6d7267243b1367219c7066e558d165ad4cd1643bcb126389351a62887910626ee82d60b6234c5f8491825f507eba5ec168625e850c2e5ac8c95f5929e4ca5916ad99578aea25573077e956115ce05580c95555659c3d54ddcc1a520a4c40518dec9150ec74e05014fdb04f45f8dd4f36a8fa4dccdb544da2ae7e4d81105f4c7768a74bf1d4da4a9c291149ebb80349ad0c0e463cb7eb4617139e460f770545e89c5645dc8d8145812a0a44e9196e44dfc19e443e8d7143db2c08
  | 6, 3 => 0xa835d8cba82e3c32a7be4e76a617fd35a590bfd8a568b28ba426fadaa38149f7a1ed2319a145a79aa0165d289fb6d0a99f1817309e01e5069dfb7ec59db35b619d0893a99bc5e5059ac6edf498fa57c1983672419774e46f961e5b74958f6af294d83cf5934b6f319169f276915af28d907824a99001bed48f6d2d8d8ebfa1028db76d598bed52b38b160d918a2872cb89bd03a78932a25c8826a3ce870a39e186e300408687a92984db3f7782168d297fec20777fa40e6c7f1f75fe7df175d97dd631057cf4cfdc7cb1d1a97c8fff5c7c7db6987bde9db27b34c34d7a2ae74278fd1a2078e662fc77c0b9cb7788e3917620d9db759fbe6d752a9aed73774c1c
  | 6, 4 => 0xf71d06d6f3b8b91ff34f8eabf2ac3561ec8120f5ec224d2aeba74958eba23452e7827e65e5536473e36264dde2354b11e0c2ec00e0afa190df16e2f0df139509de5a4849ddfd62dfda4f4c87da47afeed7c2ee4fd6bb0d7ad6b34f7ad628af5ad37ae575d323b9ded1e22b2cd0d157b6cfd813ffcfc0bdb8cec1e1d5ce74a57dcd6708c2ccfea40acc33711ecb17515ecac2a409c9cc12fdc8a5e75ac7333145c70e3ce8bfeb6912bfbf85dbbdf12f0bbdb7c2e4bcaa8a54bc9aaea5baf37a2eb9c6c625b98a0a69b784616ab751b9acb6f4b333b656a56fb6522288b56b9880b4931f91b2bccb01b0165ac6afefa4c1ae962dd4ac6dc0fda892be35a848e060
  | 6, 5 => 0xffce16bafe8a9facfdcf4d87fdbea0d9fb1f86a4fae0e8cefa8c0fcc
  | 7, 0 => 0xe2354b11ddfd62dfdb303c9fd37ae575d0d157b6cec1e1d5bcaa8a54a7be4e769e01e506983672417bde9db26bca2ef06a542d7d67219c70578aea253f42ac8c3c6da0a33c08d0233b576e792c66de4114de6d041016d69b0bf0396e058fe465058847cc05616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33cc0000ff00cccc0000000055aa000055aacc33000000ffaaaa0000aaaaff000000ff00f0f00000f0f0999900005555
  | 0, 1 => 0xfafa0000fafaa0a00000a0a000ff000000ffa5a50000a5a566660000aaaac3c300000f0ff00f0000f00faa550000aa55
  | 0, 2 => 0x55550000555533330000fffff5f50000f5f5dddd00005555fcfc0000f0f0c0c000000000a0a00000f0f0cc8800000000
  | 0, 3 => 0x888800000000ee000000ee00e0e00000e0e0ffff00000000cccc0000ccccff000000aa000f0f00000f0f0f0c00000f0c
  | 0, 4 => 0xf0f00000a0af0a00000f0a0999900009999f0c00000f0c0fcf00000f0f0ffaa0000ffaaaa000000aa00eeaa0000aaaa
  | 0, 5 => 0xeeee0000aaaaf0f00000f000f4f40000f4f4f0f00000a0a0eaea0000aaaa505000005050005500000055e0c00000a000
  | 0, 6 => 0xcc0000000000f0e00000f0e0fe000000fa0000ff000055fff0f00000f0ffee000000aa00ccc000000000f5f00000f5f0
  | 0, 7 => 0x11ff000055ffff110000ff11ff880000ff00e0e00000a0a0eeea0000aaaaafaa0000afaa5f5f00005f5fffcc0000ff00
  | 0, 8 => 0xf0000000ff8f00000f0f033ff0000fffffe000000fe00a0aa0000a0aa0a0a00000a0accdd00000000e0a00000a0a0
  | 0, 9 => 0xc8c800000000fffa0000fffa0f5f00000f5fa0f00000a0f0ccdd00000055ff550000ff55550000005500f0000000f000
  | 0, 10 => 0x30300000f0fcccf00000000f1f10000f1f1cf0f00000f0feca00000a0a0ffaa0000aaaa00ff000000aa55550000aaaa
  | 0, 11 => 0xeeaa0000eeaafff00000fff0cc8000000000f1f10000f5f533770000ffff77770000ffff030f00000f0f0f3f00000f3f
  | 0, 12 => 0xf0f000000f0ff4f40000f0f0f0e00000f0a000ee000000aaeecc0000aa00ff300000fff0ccff000000ff00cc00000000
  | 0, 13 => 0xf0f00000f0c0a8a00000a0a0f0f50000f0f500ff0000ff00050500000505ccc800000000f0800000f08022aa0000aaaa
  | 0, 14 => 0xff330000ffff33000000ff0055ff000055fff0f00000a000333f0000ffff00aa000000aa30f00000f0f0f0c00000f000
  | 0, 15 => 0x444400000000ffc00000ff00b0b00000f0f0ff00000000ff1f1f00005f5faaff0000aaffbbbb0000ffff22220000aaaa
  | 1, 0 => 0xd5d500005555ff000000fff0fc000000f0000f3f00000fff1f1f00001f1f111100005555ff000000ee00a0a00000a000
  | 1, 1 => 0xf3f30000ffff30300000f0f0f0a00000a0a0cccf0000000fff110000ff550e0e00000a0a33330000ccccf0f00000e0e0
  | 1, 2 => 0xa0800000a000f0ff0000f0ff00f0000000f033220000ffaa0f0a00000f0a115500005555f0f30000f0ff0033000000ff
  | 1, 3 => 0xffcc00000000aa880000aa00f0800000f000cccc000033330f0c00000f0015150000555533300000fff0dd5500005555
  | 1, 4 => 0x33ff000033ffffaa00000000fcfc0000fcfcfcfc00000000c0c00000c0c0333300003333ff000000000000000000ffff
  | 1, 5 => 0xfff000000000303000003030cccc0000ffffcccc00008800333300000000ffff0000f0f0808000000000ffcc0000ffcc
  | 1, 6 => 0xcc000000cc000c0c00000000888800008888ffff0000cccccccc00008888ffff0000fafaeeee00000000ff880000ff88
  | 1, 7 => 0xffff0000fff0a8a80000a8a8eeee0000eeeeeaea0000eaeaf0f30000f0f3cccc0000cc88ffc00000ffc0eecc0000eecc
  | 1, 8 => 0xcc880000cc88ffff00003333ecec0000a0a0ff330000ff330e0e00000e0effff0000aaaaaaaa00000000cccc0000cfcf
  | 1, 9 => 0xff000000cc00faf00000faf000ff0000ffffaaaa0000ffff00000000aaaa00550000ffffcc8800008888ffff0000ff00
  | 1, 10 => 0xcccc0000c0c0a8a80000a0a00000000000ffffa000000000dddd0000dddd3333000033fffc000000fc000f0000000f00
  | 1, 11 => 0xfcfc0000ccccffff0000ffcc03030000fffff0f000000000cccc0000c8c8c8c80000c8c8ffa00000ffa0ffff000000ff
  | 1, 12 => 0x777700007777cccc0000fcfcff8800000000aa880000aa8800cc000000cc0f0f00000000fafa0000f0f0cccc0000ffcc
  | 1, 13 => 0xffff00002222ffff0000eeeecccc0000cc00aaa00000aaa0ffc000000000cccc0000444400000000ccccecec00000000
  | 1, 14 => 0xf3f30000f3f3ffff00001111cccc000000ccffff00000033cccc00008080444400004444333000003330ccdd0000ccdd
  | 1, 15 => 0xf0f00000f00ecec0000ecec000000003333fcf00000fcf0aaaa0000aa0000000000fcfcffaa0000ff00ccc00000ccc0
  | 2, 0 => 0xeeee00000000ff00aa0000000000ffff0000fcfc330000003300aaaa0000888800000000555500000000ffaa
  | 2, 1 => 0x222200002222ffff0000aa00cccc0000c000030300000303f5f50000f0f0cccc0000ccc0ffff0000a0a0f0f00000c0c0
  | 2, 2 => 0x808000008080ccc00000c0c0333f0000333ffaaa0000faaafff00000f0f0333300003300cccf0000cccf333300007777
  | 2, 3 => 0xf0f11ff000011fffccc0000fccceeee0000ccccffee0000ffaaffcc0000ccccfffc0000fff055550000ffff
  | 2, 4 => 0xfa000000fa00fffa00000000003300000033dddd00000000f8f80000f0f0ffff00003300ffff00005555ccff0000ccff
  | 2, 5 => 0xff000000fffff8f80000f8f8fefe0000fefe880000000000fccc0000f000ffff0000ffaacccc0000eeeefefe0000fafa
  | 2, 6 => 0xaaaa0000a0a0bbbb0000bbbbffff0000c0c0f0f00000fffffffc0000fffc0c0c00000c0c00ff00000000fafa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80c0c301004166020500cc12060198040c0830080c0e60103014c020401980802003
  | 4, 0, 0 => 0xe00802254010900c1740108c4006400818060d411018420e401004401f40f0740c0340e004360540d018061940101806184010042e164010542806409848060d401018061140100420034078181c0d4
  | 4, 0, 1 => 0x100462034010c00c0340e818060d4010045e1f417018060d4010b40c174010b00c17401004560640100440104010540c2a4010800c1940109006164010181c294010a00c0340101806274110980c214
  | 4, 0, 2 => 0x1004763140103c1c1640101874194110080c0e401018063941c0046e174010d80c0341a8040c0340104c24174008180634419018060e4008800c0d4010cc0c0341100464064010b006164010540c034
  | 4, 0, 3 => 0xd0040c1740e0043608411018421940100406164010040c434030382e0d41100878064010040c1740300c840d40100482034011000c03400818063f4010045e1041f0040c0341e8046e034190f00c034
  | 4, 0, 4 => 0x10545e064010045e4f4270080c0e4010808006401018064d401018064c40100496034250040c494008c8061f42401806474011180c0341c004064540d00406164220040c0341100420214018382c0d4
  | 4, 0, 5 => 0x8800c2140104c620340101806584010480657401004ac034010182e424011540c034011500c03419018061940f018060e40114c0c034290080c0e400818065140100440164010b40c0340100436504
  | 4, 0, 6 => 0x305c320d4010040c03400984066040097c0c2140e02436034010382e1640103c780642f1206203401040060e401004ba034011700c03401004065b4010045e5a40100c2c4241c0046e0340101806594
  | 4, 0, 7 => 0x11004421641e018060d413018060d40100476064011a40c034010040c6840d0040c0340119c36034011980c17401858320d4011940c03400818066440300c1c0d40098c6e03401098200343100406164
  | 4, 0, 8 => 0xa8182e0d4008c80c174110080c394011b40c034010bc781f40086c066c4010ac78064010c4060e40100440064010bc1c1f42f120061641c00440374010181c6b401004d4034008bc641f42f1200c174
  | 4, 0, 9 => 0x110040c754011d00c034010040c3a40105c2c194010181c17411818060d401040061940100406734008c806164030381a724010180671438018060d401018064240081842294011bc0c03401018066e4
  | 4, 0, 10 => 0x11980c0343f0046e034010f006164010980616400840060d4011f4061643e004360340300c320d4010f00c17401018067b4010980c17400818f472401004f27843b804067640100c1c164310040c034
  | 4, 0, 11 => 0x10c4061940121424034430040c0342f2140c034010bc3e1940101806844011206203401018068340108c24034010043e8240108c62034408040c034010180680401004287f4110040c2140085c2c0d4
  | 4, 0, 12 => 0x11008200e40a818060d4008c4060d40108c061641c0dc060e4008c80c034012200c034008bc3e0d4010bc0c424008ac0c0d4011c0061640108c0c174010542e164010050e064011c00c174011c06e034
  | 4, 0, 13 => 0x12340c0340100518034008182e0d4250080c0e401018fa034458040c034110181c0d40300c720d40100c2c19401018068a4010042017401018060e40e008360c40100406894010182e19401174060e4
  | 4, 0, 14 => 0x100462174010c00c1741c08c6e0344b0180695401004069441c1c06e034010800c0e40101806934010040c924012440c034008dc0690400840062140123c068e400880640640080c2c0d400818860d4
  | 4, 0, 15 => 0x12740c034010053803401018069b4010540c0e401018721741c0dc061940108c0c034010040c9a401054061640100406994010181c724010053006401004561640300c980d40101806974010540c174
  | 4, 1, 0 => 0x8dc069e4110081c16401018061940100c72164
  | 5, 0, 0 => 0x5500802030b2808020601aa543802078181ca1c5400406a7500008021001a29804010300d404a40080d44a0252a91460350e0f8021b01a8080c0351065470a10081806a22010980c0350106c0642502a7c04010d85d404010300d3ca1c0106c74195
  | 5, 0, 1 => 0x8bc0c0306a87070011b80d49402008182ea1c012b4060e50e008261201a808360e0ba81470010300c1aa1c0100558035010040c033aa87004010d85d4040101aad40a1c0087806a250000802170b20080248018594381b019081aa02008182e195
  | 5, 0, 2 => 0xe08836210ca80802ad0ba81564020081806a020080c2c19553004360310a87004010d90d404015886c06a9f010040c0350e06c1c1706aac004010300d404013081806aaf0100436035010040c0357287002035583540401031e406a021206c0c035
  | 5, 0, 3 => 0xe2e402b701a8040c0351035404060183940a1c00ae16e0350e068021b0ba87004010300d404010300d6ca1b018641aa050e00806a20ca809422e0d80d40401032d42eab400818060d5540040c0306a8080206019254380200acc2ea0000818060d4
  | 5, 0, 4 => 0xe018060e06ab1004010300d438020d80d86ac20100582a250100406b50b287004016000d57e020081806a020081806be5012f40c03072808023c0300d404015e01806a1c012ec36035010044c0601a87004015d00d53e021206c06a020081806215
  | 5, 0, 5 => 0x10196e030ca8094aa301a81404010300d9aa020086d98cb501004360365287004016480d590020081806a1c110058e21563008021b0ba870042e0d85d444010d88540a02008500c035010b0360601a8092c010300d438440086c06a0262818060e5
  | 5, 0, 6 => 0xe295460306a978901b01a815a8020086c06a00010045606401005a60601a870040101b494380268a8c06a020300c3e1950e128021b24a8080c030cb41404cf0081806a1c0d0040c0350e0083a1b0ba8099c010300d438480d80c8ea020080d44a05
  | 5, 0, 7 => 0x82a0601a31804010300d40002008c40680200819b4035642840203512b6404060183958c0201a8832a1c27008360e50100562035aab6002060183540002008bc3e80258874360350e009ae03072808020601b59404010300daaa1c0080d440d5
  | 5, 0, 8 => 0x10040c0371a808020601b89402065b80c1aa02008182e7f501384020601a87004017000d4381e0d80c1ca1c29008360e50137c020601ab7804010300d438010d80ca2a020086c06dd501005b8060ba870042d0d80d50c010d80d40a1c01005b6035
  | 5, 0, 9 => 0x1005b8030b2808020601b9d404017300d40a38010046e035010040c03302b9404010d80d402060187c1aa020080c2cab5010040c037228082a010305d438022a86c06ac8010b80c0350103c0c030728880406018654bc020981806a1c0100440065
  | 5, 0, 10 => 0x10045e060ba870342c0d80d404010300d1ca1c012f41cb5511008021001ab0804060186554c020086c06a1c542dc060e51c00802060ba800440203039004061b80c1ca0200818062a5000080c031ca070041b0b909404013801806a385080436035
  | 5, 0, 11 => 0x12840c03072aa804010300d438020a80d44a38010040616577008020601a80802030b1e1438027680c1ca020081806ec575808021b01a87004017500d438020085d56a02118040c0351e808020601a8083603073a558c0101a881aa0200ba036035
  | 5, 0, 12 => 0xd004360601a80802060ba89438020080de2a1c01018064250e0095a030ca80836170ca814380200bc006a0200ab406e95010045e030b2a7c04010d80d40406018382cab4010040c1755400802060ba80802b30300d5de020080d44a00010040c174
  | 5, 0, 13 => 0x610040c0306a87004c70183943802030382ea4a010040c0350106c060e502ad0040101859550020080c2ca1c0d85c320d50e009e603072800040101859038012f86c42a015e8780c03501214020601a8080c0307035444010300c1aa02008182ef25
  | 5, 0, 14 => 0xe008060e0b28083a1b0300d5f2a10086c06a1c2f121f0035010055a0350287004f701ab94381b018381aaf60100436035010b8360601a8704402072894041a0081806a020080c2ca250e00802f501a87004031ca895e8020086c06a5e008196e035
  | 5, 0, 15 => 0x104c0c03072809f8010300d438015680c1aa010d85c1aa050e068021b01a8700c030c835404010300d2aa1c010042ea250e0094aa30ba80004240300d142010d80df6a1c010998e0350100436037d28084c1b01a81404010300d6aa0200818f4035
  | 5, 1, 0 => 0x1004360380287004d701865404011001806a0200819980350e00836037fa978040601839438220081842a1c0d0056603563008021b01a870041b071ad404fe0300c1ca0200ac406a25578080203512870bc480d85d404010300dfaa1c1306c060d5
  | 5, 1, 1 => 0x1004061f0b2871880101c0d4381e0d80c32a020097c0c0350e008480351280802b701859404010300e04a1c00af43cb550108c0c3701a870bc480300d438020088036a00010b00c034010040c0380a80802060f85d40401032dc2ea02008dc061f5
  | 5, 1, 2 => 0xe005ae0306a8080206019fd40002078181c81c542dc061950e088041b1ca870046d0d80d404010300e0aa02030dc0619500818240306a8094a0601839608020081806a020a86c2ea050103c0c030ca808020601aad404010300ce4a020981946035
  | 5, 1, 3 => 0x8783603502870041b0190940406018382ea020300c32425000e0023701a0080206019e14041b01865d2a1c0086c4229500008261201a0702a1b0b835438027c00c1ca020086c070751100802060ba8082a010300d404010300e0ca1c012f56a195
  | 5, 1, 4 => 0xe008020355a888040101859404060185832a1c0104d460350e008030a01ac2404010300d404018401806a02008bc0c035010058e1001ab0804010305d438021600d44a1c0d8381a725008196e0310a870040169bc9470020081806a1c013b406195
  | 5, 1, 5 => 0xe008031101a870040101c41438020086c74a0200818070f56100802030b2ad004010300d61c020081806a22010040c0e500008020601a07004018680d40406018641aa1c008c80c035078040c0306a870041b0705d438025180e18a1c0142c36175
  | 5, 1, 6 => 0xe0084c1b0ba870040f0728940006018381a8020098c0c0350e004367a39287002bd5a835404010300de4aa60100406a25010040c0351280802ed01a81438026380c32a0252819460350e0080c170ca809621b01839438220086ceaa01030dc060d5
  | 5, 1, 7 => 0x2f008900601ab2142017680d40206018581aa000d0040c03489809b81b01a87004030b06540401178196aa020300c420e50e008025f5aa870040101c49444010300c42a1c01018060e50e005da0306a808360308a81444020081842a1c0d80c320d5
  | 5, 1, 8 => 0x6c008020601a8080206018a5438020080e2aa1c00b1c060d50e0040c1706a87102010d80d405140081806a020183944a050100406163b2870040101a89438021e01806ac801018060e50e0084c0601a868021b01b05438220086c42a020981806195
  | 5, 1, 9 => 0x10040cb701ab0804010dc61404010300c8ea020081824175010040c038bab08042c0300d40002008800c81c0080c2c0d5010046e1201a80802240300d4bc01030dc06a1c010045eb550e00c1ca206ab50041b018394380200c5806a5e0101806195
  | 5, 1, 10 => 0x1004580601aa7c04015b80d4ee020080c2cb1a010040c0352f0040c0306a80802320300d404a50300c32a1c010b806a250100436c180a80802120185943802243e006b19010040c035010040c030fa808020601b41426010300c1aa1c01005ae175
  | 5, 1, 11 => 0x80c0e0ba2bc04011880d404a40081806a1c0a86c060d511008020601a87002320d80d438a800adc2ea1c011c00c035010040c370ba8080c030b865636020081806a1c010540c175000080c032120081e010305d438027c00c32a1c0107406a25
  | 5, 1, 12 => 0xe06c063906a87002f80183540006018641a8025886c061950e08804c7072800040307059004010305c2caa500818060d5010057ab15aa808023701859404d10081806a02008182003561008020601a87004230300d438020d85c32a020780406165
  | 5, 1, 13 => 0x8186e0310a80802030b0354051d0081806a020300c1cb550e2a048b701a87094020d8394380200b1c2ea020300c42195012b4060e502808031c0300d4bc02008c406a1c01018061950101806195b28040c030b835438220d8381aa02008182e0d5
  | 5, 1, 14 => 0xe004364306a805621b01835404035106540a0130818060d50e006400371a808020601c7d40206018381aa1c0086c071e5010040c033b2b20040601865438020085c2cac2010040cc150e008021001a870021b0b8354fc020081806a00110040c214
  | 5, 1, 15 => 0x10540c030ba870041b01a4d404019206c2eac8508040c0350104c02030b297804010305d405230081806a010300c420d5010058a0601a870020601835572020081806b220100406a250104c02060ba8080206019154005e2401806921010040c175
  | 5, 2, 0 => 0x819460306ab08042c0db05438021806c2ea020300c32e250080d440d502c9804010d80d4380200b5c06a1c4b06c069552f00802030b280802061880d404010313c06a1c00adc072550e090360306aa5802060183549c020081806a02008bc0c1f5
  | 5, 2, 1 => 0x11008022f0328e004060183943802008bc3ea1c0108c360350129402060ba80002320300d005280081806a1c01004560650e008360e3928045e320300d4048f0080c2cad9010040c0350149c020601a8703603260354ee020081806a1c0105436175
  | 5, 2, 2 => 0x80c030722bc04017c00d4380200af56aa010300c1ae35010040c032d287150015b80d40401030dc06a1c010540c035010bc0c0307287004150d83943802008c406a1c0106c721750e00802f80ba80004060b8650040f0081806a1c1606c060d5
  | 5, 2, 3 => 0x10040c0306a800043c0300d000021301806802008181c1750e0880406072808020601859438020300c72a1c0786c1c0d5010bc780601a80802030b859404f70081806a02008180642500818060d30280004030b065168020300c1caa6010058e035
  | 5, 2, 4 => 0x100428060ba87002f501835438020080c2caaf010040c0350e004360306a80002030b03500206018641aa1c1106c420e5010040c210ba808020307059404013c80c2ca1c010040c175010040c1724a8080c035a865400010305c1a80124018060d5
  | 5, 2, 5 => 0x1004560601a8040c0306a55470023801806b2a010040c0350e008360e14a8040c035a835402063d00c1aa02098040c035010042ea25028080220030dd4380200ca406a1c1109836215010040c0335a808020601a41404010300caea020080c42165
  | 5, 2, 6 => 0x10040c171528081e0117819470020300c32a000108c0c0340e0082a1b01a87004300d80d404010300e58a020081806825014ac020601a80004700300d0048f0081806a00010540c1742f008020601a87004150d8a9404011780c3ea020300c1c1f5
  | 5, 2, 7 => 0x802030b239404010300c2eab401018061950100490060ba87044020d839400020300c328010300c1a7251c0040c3701a8085e0601865444020300c1ca020981824035
  | 6, 0, 0 => 0xe0e004010300d804010d81806c1601004360601ad59681c01004361760e08804016380d838a801004361760e008021b5980d8001c01004361750e009421b018399541c0100436036010055a1b01a81844020086c06a067707004010d80d8380296804360360e008021b01bb18380200b700c036
  | 6, 0, 1 => 0xe178021b5b80d9841c0086c060d60e12804010d80d8000000818060d40e0094a0101a8983802008bc0c0360000802b10d80d438015e878360360e008360307035800af010043603500008020601839584020086c06a060e00a5c010d80d838220086c060d60e008021b0bbc9838020086c2ea26
  | 6, 0, 2 => 0x7004240d80d438020086c06b560e0097a1b01865838020086cf40360e008020601a89800aa01370360350e00836030ca81804010d80d40e9697808021b01a81838020080c2ea26000080206018855681c010040c0360e2a004010300d8001c010040c0350e00834010d80d8001c0100d44195
  | 6, 0, 3 => 0xe00a60010d80d838020086d98036010057a1b01a818385e0106c060e601005b81b0300d8001c0080d440d50e006401b01835838027f06c060e60e0080203512b9838020080c1ca260000802065180d400020080d44a050e008021b01bf5800c8010040c0350e009f8010d80d838a80109036036
  | 6, 0, 4 => 0x8207004010d80d8380200a8c06a260e00802065b80d838020786c061960e008021b01aad838020086c067260e008021b01c959901c0100406a260e008025f0d80d838020086c073160e008021b01c098001c010b0360350e008021b01c05838020080c42a260e004360306a81838020086d6e176
  | 6, 0, 5 => 0xe0e004010d80d80002009200c035002a804010300d438020d80c1c1760e00836030c909838020086c0732601004360601a898382201004361760e0082a010d80d838020086c0706600070040f0d839438020086c0705654008021b0300d838025286c060e60029804010d80d4380200818061f6
  | 6, 0, 6 => 0x7004010d80d438020d80c320d6000000401018590000200818061950e03c021b01835a121c01004360365427c04010d80d83802008bc360360103c021b01a81838025086c061960027c04010d80d438020d818060e66107004010d85d8393301004360360e00436b70188580000010040c174
  | 6, 0, 7 => 0x100436035032d8382201004362160000802ad01a81404a10086c06a06000703603070355841c010040c0360e008021b01bc9838020086c06a260e0094a1b5180d838020086c070f65a07004010d80da1c1c010043603600008360307281438a801004360360e08804010300d8382201004360e6
  | 6, 0, 8 => 0xe008021b01bed838020080d4419664070041b01839838f901004360360100436065b80d8385e01120360360007034010d80d4001c010042ea250e008024801a899541c0100406a2601004360306a81838a10086c060d60e00802b75180d838020d80c420e60e088021b01885800020081806b55
  | 6, 0, 9 => 0xe008021b0187d838020086c06d060e008021b5b80d838020086c064760e00802bd0300d838020080d82a260e00802035aa899841c010b0360360129548010d80d98c020086c06a26010057ab10d80d8385e0106c061966c07004010d80d838020086c062960e00a28010d80d800c60100436035
  | 6, 0, 10 => 0xe00948010d80d8001c0100406ab50e00802ad0d80d8382201004360360e00836060186580002008bc0c0350e00836030b86580038010040c03500070041b019094380207804361760e00802060900d8391a01004360360e178021b01835838025286c06196014d0021b01a818bc020086c06a06
  | 6, 0, 11 => 0xe4bc04010d80d8001c01018060e50e008021b0b8358001c0d80c320d50e00802061b80d800020081806a250e294021b018358380200adc06b560e0081e010300d8380200b7006a269a87004010d80d8380268804360366107004010d80d800b4010040c0350000004010300d0001c0106c1c175
  | 6, 0, 12 => 0xe0043603070359681c0100406a2664070041b01865838a80100406a260e0080206018358001c0100406a250e00802035140d9841c0100436c160007044010d8854380200818061660e00a3a010d80d838020d80c1cb560e004360601835838020d80c421960e008031c0d80d838010d80c2e0d6
  | 6, 0, 13 => 0xe00836030cb899901c0086c060d60e00826010300d838960086c060d60e13804010d80d838020a86c061760000802060187d5901c50804360360e17804010d85d80002008196e0350e004360310835838b9010043603600070bc480d80d6421c01004361760e17804017c00d838020086c071f6
  | 6, 0, 14 => 0xe004360306b8d838020086c6e0360030804010300d4001c0106c2e1950e0081e010d80d8380200af406b560008804010300d4380252804361760e2a004015b80d838020086dda0360e17804010300d8380200cd806a260e008021b01a9d838d901004360360e00a4e010d80d838010da8c060d6
  | 6, 0, 15 => 0x70021b0b835438012406c060d60e008021b018358001c01098360350e00802060185d838020086c1c1760e008021b018598001c01018061950e008360307289838027b804360360e0094a010300d838020086c064265a070041b018398001c0106c060e50e008021b6380d838020086c0c176
  | 6, 1, 0 => 0xe004360306a55a541c01004360360e00436035a835838010d9e8060d60e0080206018858380209804360360e008021b5185da421c01004360360e008021b019ad8001c00818060d50e2bc04010d80d8380200818060e60e00436030c835838020086c421760e008021b0b925838020d80d6a196
  | 6, 1, 1 => 0xe0043603069c98000001018060e40007004015ead54001c540056e0350000802061b80d438220106c060e60e008021b0b8a980002078040c0350e008021b01c61838020086c073760e0080203512818001c010543617501294021b0300d8385e01004360360007004016b80d400020081824035
  | 6, 1, 2 => 0xe008021b019258001c0086c060d50007004010305d43802009200c0360e12804010d85d8000200818060d50e008021b019d5838020086c2e1960e008021b0300d8000200818061650e08804260d80d838020086c061765a070041b0186583802009203617600070041b018655841c0106c060e6
  | 6, 1, 3 => 0x6f07004010d80d8001c01054360350e008021b6d00d838d90106c060e60e00836030cb418380267804360360017804010300d4380267004360360e0092c010d80d80002098040c0350e009420101a89838020086c06216000700401018594380200818061960e008021b5a85d9681c0086c060d6
  | 6, 1, 4 => 0x200818061750007044020d8394001c0106c0639500000040601865038020a804361760e0081e1b01839838220106c06196
  | 7, 0, 0 => 0x70040101a895841c01004360360000004010300d0382201004360360e008021b5b80d838020086c06a265a07004010d80d838a801004360360007004010d80d4380200b70360360e008021b01ad58001c010040c0350e008021b018658001c01004361750e00802480d80d9541c0100436036
  | 7, 0, 1 => 0xe008021b018858001c0086c060d50e008021b01839838020086c0c0360e008021b0185d8001c0106c061950e17804010d80d838020086c060d600070041b01839438020780436036
  | 8, 0, 0 => 0x1c0100436035
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 58
  | 8 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff7bfca0770040cd43940008403535486caf80bf8ac7c3870cdc7975
  | 0, 1 => 0xf7cbefa054004007f40750d74145323868a3f4c7cfc03780532bc6bf
  | 0, 2 => 0xcab7935f88ffbfcff7975cff7975c7f3870074004005438700540040
  | 0, 3 => 0x540040300b78a0743060fffc040077376cf80868a383c78f383878e
  | 0, 4 => 0x383c68ac543840cdc4e59c743860c7c3870fd4bfca300868a35486ca
  | 0, 5 => 0x37786cac7c3840c7f3974c7c004037486cac28383002b40350740040
  | 0, 6 => 0xc743860f00be8a07f7975c7c3875300868a0740040cfc3970
  | 0, 7 => 0xcff7975f88ff9bfd4bfca074004037486ca3d487cafabffbfff7bfca
  | 0, 8 => 0x34005c7c3870ffffffff00bf8a0540040300868a07f40400540040
  | 0, 9 => 0x740040ffcbffa3abc7bf07c007007f4075fabffbfc803900c003800
  | 0, 10 => 0x380c78f0774040cfc7871383c78f0540040fd486ca07f4040cab468a
  | 0, 11 => 0x354b7caffcbffa0540040cfc7975fabffbffabffbf383c78f38bc79f
  | 0, 12 => 0xc7c07cfc7f3870c743840077004037786caf88bfba07f40750770040
  | 0, 13 => 0xc7c38600540040c7f787507f7fca08341050740040c54384035486ca
  | 0, 14 => 0xf88ffbff80bf8acff7975c7c0040f8bffbf0540040c7c3870c743840
  | 0, 15 => 0x230000ff4bfcac5c3870f808035f8bffbf37fc6fffdcffff300868a
  | 1, 0 => 0xcff7975f80bfbac00380038bc7bff8bcf9fc887935f80b78a0540040
  | 1, 1 => 0xffcffffc083830c5400400774045f88ffbf303868af88f72cc7c3060
  | 1, 2 => 0x540040c7f787507c0070f80bf8a380878acab7935c7c78750084035
  | 1, 3 => 0xff7804035486cac54384007708d3383878ac8b7935f88bfbacab7935
  | 1, 4 => 0xfffc8f7fd48040c7f3f7cc7f00400743060f88c893f8080000003fbf
  | 1, 5 => 0xffc8040c0808100773fff0770648f88c000ffff8700540040ff7bfee
  | 1, 6 => 0x370800300000540648ffff76c0770648ffffefa3778040fd4bfca
  | 1, 7 => 0xffffffa0540648377b7ee374b6eac7c78710773748ff4bfea377b7ee
  | 1, 8 => 0x543748fffc8d30770040f88ff9b303878efffc6ca354804007737ef
  | 1, 9 => 0xf80b708f7cbefa07f7fff354bfff000068a02b7fbf0540648fffffca
  | 1, 10 => 0x77306005400400000035fd48040cff7f7df88c8b7c003f08380878a
  | 1, 11 => 0xc7f376cfffffee380ffbfc7c004007736680743668fd4bfcafffc075
  | 1, 12 => 0xfabf9b70773f7cfd4804035486ca0770064383c000f7cb8700773fee
  | 1, 13 => 0xfffc0c2ffff7ee077374835486caff480400773164000372c0770040
  | 1, 14 => 0xffcf8f3fffc8510770064fffc05107700400233124f88889207f777d
  | 1, 15 => 0x383c78a077376c0000893c7c3f7835486ca0003f3cfd4bfca0743768
  | 2, 0 => 0x37ae0003f8a3008000fffff7cf808882354864800039350003f8a
  | 2, 1 => 0x3008082fffc6ca0773040380c083cff78700773768fffc040c7c3060
  | 2, 2 => 0x5400400743060f8bc897f54becaffcb870f88c882077776df88f9b7
  | 2, 3 => 0x78fcff4875c773f6c377b76cff7bfcaff7b76cfffbffacab7fbf
  | 2, 4 => 0xf00be8affc80400084011cff4040c7c3870fffc8c2ffff97507f777d
  | 2, 5 => 0xf80bfbfc7c3e78f7fbffe0000000c773840fffffca07737eef7fbefa
  | 2, 6 => 0x3548040fdccedbffff060c7c3ffffffbffe003070c07f4040f7c86ca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6051a809e725008bfe17f9fae57f75ddefffe23f80e783af01450400
  | 0, 1 => 0xf7dfeff6581af001dc07f6da1bf0ebafbff860e00fe65fa8f7401e80
  | 0, 2 => 0x8a22100618daffefa3bf09e72500fff3ff086020006581af09e72500
  | 0, 3 => 0x1450400fe23f80e783af0fffe5009e7376cfe23f80187c50f187050c
  | 0, 4 => 0x187c50fe783af0145166ce603ae0ffa3ff0fffffff7401e80fffffff
  | 0, 5 => 0xfffffffe783a80efa3bf0e783af0f7dfeff82020000000000e603a80
  | 0, 6 => 0x9e22500e783af0fe23f8001dc07fe783afffe23f809e22500efa3bf0
  | 0, 7 => 0x1dc07ffe23f80fe73f80e783af0fffffff7dfdfff9a7e50ffe73f80
  | 0, 8 => 0x5c00ff783ef061ddafffe23f8065ddaff105c40f9e72500e783af0
  | 0, 9 => 0x9652400fffffff187c50f6581af09e72500fe23f808a22100e603a80
  | 0, 10 => 0xc00f9e7e500e783af09e7e50fffa3ff0fffffff01dc07f8a23bff
  | 0, 11 => 0xfffffffffa3ff09e22500e783af0618daffebafbff005c00f19fc51f
  | 0, 12 => 0xe78200fefa3bf0e783af001dc07ffe73f80ffa3ff09ffe57f0050000
  | 0, 13 => 0xe783ae07581ef0e783af001dda8008201009e72500e603ae061ddaff
  | 0, 14 => 0xffaffff6001a808bfe17fe783a8061ddaff01dc07f6181af0e603a80
  | 0, 15 => 0x8a22100fe23f806581af0fe2257f187c50f75ddeff75ddeff618daff
  | 1, 0 => 0x8e22100fe23ff0fe23f8019fc57f187c50f0000000fe23f806581a80
  | 1, 1 => 0xe78faff6181af0e783af09e7e50ffe23f80187c50f618d26ce783af0
  | 1, 2 => 0x6401a80e7dfaff0180070618daff187c50f0000000e78faff018c07f
  | 1, 3 => 0xfe725007451e80e603a809e72d93187050008201006181af09e22500
  | 1, 4 => 0x61dc8fffffe500fff3ffcfff25008603260618c893fe225000001aff
  | 1, 5 => 0xffa250061808909e73fff9e73700618c000ffffff00400000fe73fec
  | 1, 6 => 0x9e237001870500145166cffff76c9e7376cffffffffffe500fe73fec
  | 1, 7 => 0xffffff075d1efcffffffff7dfeffe78faf39e7376cfe23fe0fe73fec
  | 1, 8 => 0x9e7376cfffed93fff3ff0ffaff93187c50ffffffff75dc4009e7376f
  | 1, 9 => 0xfe23700f783ef001ddaff75ddeff0001aff0001aff9e7376cfffff80
  | 1, 10 => 0x9e7376075d1ef0000007fffa25009e7376c618c8fffe23f801820500
  | 1, 11 => 0xfff376cfffffec000daffe7820009e7376c965366cffa3ff0fffe57f
  | 1, 12 => 0xebae9939e73ffcfe725007451eec005006c187c500f7dfef09e73fec
  | 1, 13 => 0xfffed93fffffff9e737007581ef0fe225009e72500000126cfff2500
  | 1, 14 => 0xe78faf3fffe5009e7256cfffe5139e737608a2210061808909e7376c
  | 1, 15 => 0x187c500fff3ffc0000893ffa3ff075dde800001afcfffff809e23760
  | 2, 0 => 0x1aff0001a807400400ffffffc600088075dd66c00000000001aff
  | 2, 1 => 0x618c893fffff809e73700000c003efa3bf09e73760ffffff0e783260
  | 2, 2 => 0x4012609e2376061dc89ff7dfeffffa3ff0618c8809e7f76f618c893
  | 2, 3 => 0xf01dc07ffe73fecffff76cffffffffe7376cfff3ff08a23bff
  | 2, 4 => 0xf603e80fffe500018c0139e72500f7d3ef0fffed80fffe5009fff77f
  | 2, 5 => 0xfe23ffff7d3efcfffffff1400400fe73f80fffffff9e73ffffffffff
  | 2, 6 => 0x75ddef075ddeffffff760e783afffff3ffc187050c01dc000f7dfeff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 312 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 312 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 312 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 312 then wireAt i else 0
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
  | 4 => 28
  | 5 => 78
  | 6 => 36
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8f205a2ef785d10d5a6be2ad514bc39c5e9fb6ac0e16ff7be699d02b0ff970caee8df7baa2461ca824013fb803f9a3d77c4e1617454e2506b60663a6b41873e661c92e960a0e28f5e9c34815367caa745b1873e37eb94672ed4abf82e357b7d212c74a01cd22faf14329d9413e1d8c2
  | 5, 0 => 0xae80defcacce6adeab36f877a818ed5aa6a9ff26a617fd35a3afc6269e01e5069dcf3a289d976eff9bca8c1a996ca71b972f7d5d96ed3c6694649014928514f28f6cddfe83f9784f7fec20777eef1c8f7e9f9c477dc0e22d7b7f0c3f7b27a2c67a2d061e6e3470616cfeecdb6a354db96a11d46469fa6424672d569f664f880e60df8e6f534354f74e5ded8a48410dbe47f5fbe84566e8094558234c3c752ac63b576e793aecf8723744cc0a371fd3e5348506d0308ecb702f9f757d2bf6e85827f0917b246b0ba31d9df0bb1c56f1ef1c3786351bb371851b166ba01a7c886916b4c83a137fdc2e12598feb0de16f040a2cfba308eed56307e7754f060233bf
  | 5, 1 => 0xffd7ecf4fdcf4d87f08f04f3edd570abec173714e535de90d2e514b2cec1e1d5cca4dab1c9f5469ec7ef7a2cc07b9e0cbd87bbbcbaf37a2e
  | 6, 0 => 0xfe6d716ee35cd0e7e34654cedee4b000db51547ddb303c9fd70574bbbd1a7810b88456d4ae223ad8a3e855ae9da81bad98f2bb288e8afcb88bf6bb2a7f841ff87c3a3973791c2e566e9aaffb6ccdcd166a6fe8176832be596199633c55d9e04753e31fd350ae33c74ff25d8b4ec423293b388eb53afda5203752c90a37397a4e2c66de411720d1bf0bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4c100c4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10000
  | 5, 0 => 0xa22a822aa1a1a420
  | 5, 1 => 0x20aa002a89828880
  | 5, 2 => 0xa222220
  | 6, 0 => 0xaaaaaaaaaaaaaaaa
  | 6, 1 => 0xaa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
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
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 260 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 256 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 260 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 z4_112))) (range_split (range_split (range_split z4_128 z4_144) (range_split z4_160 z4_176)) (range_split (range_split z4_192 z4_208) (range_split z4_224 (range_split z4_240 z4_256)))))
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
private theorem z5_624 : ∀ i, 624 ≤ i → i < 635 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 624 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 635 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304))))) (range_split (range_split (range_split (range_split z5_320 z5_336) (range_split z5_352 (range_split z5_368 z5_384))) (range_split (range_split z5_400 z5_416) (range_split z5_432 (range_split z5_448 z5_464)))) (range_split (range_split (range_split z5_480 z5_496) (range_split z5_512 (range_split z5_528 z5_544))) (range_split (range_split z5_560 z5_576) (range_split z5_592 (range_split z5_608 z5_624))))))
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
private theorem z6_320 : ∀ i, 320 ≤ i → i < 327 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 320 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 327 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 26 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 26 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 1), (17, 1), (2, 3), (19, 3), (4, 5), (4, 20), (6, 7), (6, 22), (39, 7), (16, 20), (17, 21), (18, 22), (19, 23), (54, 22), (55, 23), (32, 33), (49, 33), (34, 35), (39, 35), (51, 35), (36, 37), (36, 52), (39, 37), (48, 52), (49, 53), (54, 52), (55, 53)]
def r1sG : List Nat := [0, 17, 2, 19, 4, 4, 6, 6, 39, 16, 17, 18, 19, 54, 55, 32, 49, 34, 39, 51, 36, 36, 39, 48, 49, 54, 55]
def r2sG : List Nat := [1, 1, 3, 3, 5, 20, 7, 22, 7, 20, 21, 22, 23, 22, 23, 33, 33, 35, 35, 35, 37, 52, 37, 52, 53, 52, 53]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 38
  | 5 => 62
  | 6 => 21
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfe6ffbfbfb05017df9b6b0d5f8e89286efd2e144e664fe3dd84ca929d8327584d4bd960bd2c53fb4d2ab0c0fc9464931c5cba029ae0a1b1c89b7b7a684da56d2841d4629838613bd7c469fea7c2c6c4572830bc970cc490a6d42f22f5eb8f0455ac26499553afb245489626048cc2e5f426b077c3bd8296b3bbdf5c61ff4374c1fda03a71a53ee1a189083d414cc84a5144875e205fbcf2d
  | 5, 0 => 0xfebc5b5afc6186b5fbafedf1ef3b6342ef0fd540e991930dc8582b79bfb70f65be4de4dbbb6f0173b6423f83a269f2bca22b8d0ea0dd3c6696f96cd593e7046c93ccd0c791ce5cb88f1cbef18f028b4c8e6426ae8d8b89ce8c43bb368c29879186d073207f7334ba7f5901157c469fea7c2c6c457be4219c7b894f9779ebcb4579d197a07262c91b706cd4c26d9883a06cf22bba6cdb5fa66b233b576abf7fe568111a2b67ae5bde65381670616d54f35ac2649959158492553afb24538e1b1d50307fd646c0099443c190a92c00e2632b43d1ba2aa6ab60236d2b7b2352f7d619a9975a187225b617cb1ca514697dc00bee6b3e01e8f02a
  | 6, 0 => 0xfebc5b5afc6186b5fab4a6aeede69525bef1a836a5e2e6eba3f876e69661eed3963660d167d0cec2236d2b7b2352f7d6165cbfdc1249c6e811927a610ed4e76f0eb976a60893e0840322b61c01e8f02a003c1023
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c00000000055005500550055cc00cc0000000000005500000055ff000000ff0000f000f000f000f0cf00cf000f000faa00aa00aa00aa
  | 0, 1 => 0xcc00cc000c000cf000a000f000a00f000f000f000f33003300ff00ff0000ff000000ffff00aa00ff00aaff00f000ff00f0f0000000f00000
  | 0, 2 => 0xa000a000a000a0f000c000f00000f000c000f000c0fa00aa00fa00aacc0088000000000000aa000000aa30003000f000f0ff00a000ff00a0
  | 0, 3 => 0xff00cc00ff00ccff00ff000f000fff00ff00000000cc00cc00cc00ccfa000000fa0000aa000000aa0000ff005500ff0055fa00fa00fa00fa
  | 0, 4 => 0xff00aa0000000000000000f000f0ee00ee00aa00aa33003300330033c000c000c000c0ff00ff00aa00aaf000f000000000fc00fc00fc00fc
  | 0, 5 => 0xee00ee00ee00eeff00ff00ff0000ff00ff00f000f0fc00fc00f000f0ff00cc00ff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x852d240c2011428308540c2146440214040cf00d428338540c700d408700b40c030d408030b4283087424814040c21c640c214440c20404
  | 4, 0, 1 => 0x28314d428214b428215a40c518d408518b464308540d815740c81c040d6140424a08540d514040c100d40c500d408500b40d408542830934
  | 4, 0, 2 => 0x28308c46c2140414034b40c218c40c215240ce1404
  | 5, 0, 0 => 0x308519030850065883085014308501750e121c015d24a09c574355c01438021405743700355d09c00b5743502715f0c21405243085015d09c2d25783700355d28309c5
  | 5, 0, 1 => 0xc2945015d0dc18d57427062d4a0c270557590c2715d2830a4574361c5d4309c14650c21402d5d2830a35743086914308501a57430a31943088140500a0c2150a0c21405
  | 5, 0, 2 => 0x74309c494370500d509c1402d4a9c309c5743024355d08090b578309c015d0ce70057438c0355d0a300b50c2700995d28370d574a09c2d400c500d40021402d1d28271a5
  | 5, 0, 3 => 0x3085011d0c2706575009c014308500d50d8085015d28339c50e9085015d2487005003087011d0c27045a0308501400c200c475b09c015d70034b5
  | 6, 0, 0 => 0x1d0c270057430ac700674309c00d67436027006add0c2700601d0dc00d501d09c00b500309c140574309c00b601d0c2024574309c01a601d0c28c057430887006a9d0c2700601d28309c574a0c27006
  | 6, 0, 1 => 0xc2140401d0c2706574309c006674309c01767490c27006
  | 7, 0, 0 => 0x1d0c27005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc88c200acaabd727308003280f5f12fc159d187c3e7ff87d4d550a
  | 0, 1 => 0xc9cf2199118400c5cf079b19eff0ed03ebf35fc2bfebffd6006000
  | 0, 2 => 0x888820191184032230e074d750ac98c20011004001800787cd7f0a
  | 0, 3 => 0xf9eff9dffffc3ffff08064e79cce12e815425502bddff7ff7d75fa
  | 0, 4 => 0xf9ac20000003c3a7ba851b18633c88c381fffd42b3a308067e79fc
  | 0, 5 => 0x74f7dceffffe15fff87c33f30f87cf7f0a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa80aa800700000000000f40fd41fc1ffc007c007d5fd55f
  | 0, 1 => 0x1c0019fc1ffc007c007ff1ffff0bf02bfffffffff83ff87a07ea0
  | 0, 2 => 0xaa0aaa1e81fa83d03ff07ffffff01c000017e057ff83ff87f07ff0
  | 0, 3 => 0xf5cffd9ffe003fffc00000e79ccf40fd414015003d03f507ffffff
  | 0, 4 => 0xfff0000001ffc2afeaafff18633000f381fff557ff800007fe7ffc
  | 0, 5 => 0x55ffddfffffd41fffffc3ff3ff87ae7ea0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 45 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 45 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 45 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 45 then wireAt i else 0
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
  | 4 => 13
  | 5 => 30
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfebc5b5afa5e60a5e40be7cada112955d18cac8abe4de4dbb420db87a269f2bc4c210c5744051f423bb52c1114f4f1a214c63fcb
  | 5, 0 => 0xfa14fe08d5ee495dbcdbea23ba0a573ea5e2e6eb97ae9bff93679564908e91a98a0f6f67820c535281b750a67f334f976b66dd1d688ac3ec5eeb8f225ccb8dd256438df54eae918e4578ba8f40e79bb33ffe12903ec4d9183e50664135c85379165cbfdc130778c311927a61111a234f0eb976a6046f0bf6
  | 6, 0 => 0xd8f9f269ba2e045444608fe23ed527902932dee32659db28
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 38 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 38 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 62 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 62 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 21 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 21 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_43

namespace S_62
def pairsG : List (Nat × Nat) := [(4, 20), (6, 22), (10, 42), (12, 28), (14, 30), (14, 46), (16, 20), (18, 22), (54, 22), (24, 28), (26, 30), (26, 58), (34, 42), (36, 52), (38, 46), (40, 42), (44, 46), (44, 60), (48, 52), (50, 58), (54, 52), (54, 62), (56, 58), (56, 60)]
def r1sG : List Nat := [4, 6, 10, 12, 14, 14, 16, 18, 54, 24, 26, 26, 34, 36, 38, 40, 44, 44, 48, 50, 54, 54, 56, 56]
def r2sG : List Nat := [20, 22, 42, 28, 30, 46, 20, 22, 22, 28, 30, 58, 42, 52, 46, 42, 46, 60, 52, 58, 52, 62, 58, 60]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [59606463419412]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6fa4266
  | 4, 0 => 0xbc615c065731fd6a
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x155555554000000022222222222222225555000055550000a0a0a0a0a0a0a0a154015401540154028280000282800004444444400000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0xc8d48984
  | 5, 0, 0 => 0x689d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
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
  | 0, 0 => 0xfff100385db6fc0fc033613bc38e3c300100385100
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff82469ddb6fe2fdbb767fbebde3cb627db69d824
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (9, 1), (17, 1), (2, 3), (11, 3), (19, 3), (4, 5), (4, 20), (6, 7), (6, 22), (39, 7), (9, 13), (10, 42), (11, 15), (11, 43), (12, 13), (12, 28), (14, 15), (14, 30), (14, 46), (16, 20), (17, 21), (18, 22), (19, 23), (54, 22), (55, 23), (24, 28), (25, 29), (26, 30), (26, 58), (27, 31), (27, 59), (32, 33), (41, 33), (49, 33), (34, 35), (34, 42), (39, 35), (51, 35), (36, 37), (36, 52), (39, 37), (38, 46), (39, 47), (40, 42), (41, 43), (41, 45), (44, 45), (44, 46), (44, 60), (48, 52), (49, 53), (50, 58), (51, 59), (54, 52), (55, 53), (54, 62), (55, 63), (56, 58), (56, 60), (57, 59), (57, 61)]
def r1sG : List Nat := [0, 9, 17, 2, 11, 19, 4, 4, 6, 6, 39, 9, 10, 11, 11, 12, 12, 14, 14, 14, 16, 17, 18, 19, 54, 55, 24, 25, 26, 26, 27, 27, 32, 41, 49, 34, 34, 39, 51, 36, 36, 39, 38, 39, 40, 41, 41, 44, 44, 44, 48, 49, 50, 51, 54, 55, 54, 55, 56, 56, 57, 57]
def r2sG : List Nat := [1, 1, 1, 3, 3, 3, 5, 20, 7, 22, 7, 13, 42, 15, 43, 13, 28, 15, 30, 46, 20, 21, 22, 23, 22, 23, 28, 29, 30, 58, 31, 59, 33, 33, 33, 35, 42, 35, 35, 37, 52, 37, 46, 47, 42, 43, 45, 45, 46, 60, 52, 53, 58, 59, 52, 53, 62, 63, 58, 60, 59, 61]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 31
  | 5 => 398
  | 6 => 1586
  | 7 => 1466
  | 8 => 339
  | 9 => 20
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfcfbff64f12fdbf2efcf9d7cdc80d018dc7efcf7db123930d9b952c5d6aac4ffd3b5e116d1bdaed6cc26248fc70ea3eac625ff90b2ab5abfaba90b06a924cfe69b3a7d5d8d0b13808981fa7c585ded624d3357ad43a6ccfa35aacafe1ee7f386199792c319910e9813cf07bc12c72051111abe980517652704f7b861
  | 5, 0 => 0x25af790924386d1423c9ab69234b75e722c39dee22b38d2c21e7f7aa215019241c6518fa1c4551091bd8c55e1b7794e71ae6eda41aa308cd1a9e7fa81a3c32851a18575517897d491735674716c17d0c161dd2ea16103a5714faa74014f8229c142c3a621411a4f913ba3bf61370478f12f26409126bb491112cfe351013098d0ed225900e921a400da68aae0d9de1e20d638c430d2eed610ca3b5de0c3f047e0c1737180bd902530b5c83b90ae070df0919d54608f621490886e59907af9b44079c765e0766625a075b4079075897c20664c6d006157b6605aaf6a0056baeb104674300041a93ac021da66401eb620a014dcdd40128de6f00e0f2f600a4c504
  | 5, 1 => 0x4c0afabe4a398f274a0772b44892f8a347c8c26d47c492f2469bf55b45cb9b5d44dbbef244578c6e43bfb524429969144276f6234232be8e40968c5c404cda3e3f38540e3e4f679b3e0570df3dc16a6a3dbd11843dab2a9d3af4df543a67e90438e6fda738caf94238b6d6a138aafaf13869de6d381aa70d37ebfd9937e02bcc3789ffca3771a4873767e3c534bcf47d345847e3344d383033f5d35733f368b833086b0532edebd232dac6ec3292c7ec3253fd06320136e43103d9cf30dad80f30065c532ff7c2832d967d012d1b9d802befe67d2b7ea3c92b7a30f22b18b8382a3f13162a2f377c2947ab5d28ccaf2e28413b10282789042643064225edf3e0
  | 5, 2 => 0x70eb365370a18eb4709b64a67006740c7004ffff6f6ce4016dca23e96d7434826c008d296bf805aa6beea8326bcedebf6b8b2acc69fd793168e97b2b68223c0467c1023365ea5bd165c9c5ac65329b4064d93cb8645bf8686424f89a62aff51562a90ef56227e6e961c5fc0460fcfdaa60ec1a1e60d27c346022c87e5f5835b35f3423e55d65640a5cb806b85cafbbd25c2671d25b3613115b01b2d05a7d21e95a203b0f59eb28cf59df37c559acd1285965c30c568e0b495682a35255c29188556d880a556be1e854833df2543401f454303c6f5414b6ad530a8c2151934670507091454fb9b4a74f54f3844ee818a64d8cf65b4d3357ad4cd75e004c238dc8
  | 5, 3 => 0xa12e84239ef6e7d99dd8e4219dc0da579d84fec29cf8e6b69c90ec259b415f7f99bd0b2a997f84579929b0f698fa48d498c9fe4898b28510988611be96b935bc95aa8f3894ffa08194a31b0b935ae74492d1c0da91262c62907d81618eb7892d8e6366a48dd963f48dd3c8ec8d925c3d8d66ee0e8d0b13808c84a7308adc8b0d8a4f22c38736e42086ac68fc8640035e844ef77384451aea843bf86a8425e71d84063a3882d661d681a0f4e58155369080e6af4b80e1ec9c7ee1fdbf7df5a80c7d87bf2b7c93da2e7bd7360b797c5d6677d92537765f0134764fe34e762eaeb475f079ef758ae4187564f14173f51990732e6e92723cb4ec71f57aff717dd9f6
  | 5, 4 => 0xc9de5bbbc99868a7c8f0f369c8dc6b11c87b5050c693fa78c2a4bc85c0a22a1abf84ffa6bf835984beda7445be9ab58ebe101168be040037bda05623bd60d327bcb560a6bbcea17cb9b233cdb97b7ed0b8a13e11b8801e07b7b1da53b6f0a0dbb6eed59cb6d487e8b6b53294b6136dfcb582fea5b3062a65b2aa703fb2654f69b1601d4bb0cf7608b0a4a068b0269735ae854974adebb969ad93e376ad5f5b63ac4de143ac24ffd9abc4c263ab660281aab05767aa639b43aa01b05ea954f45da92ff2eea924cfe6a8c77cf0a8aff28fa8882c3ea798be06a68d770aa5f9e9d1a34c14a7a321dbeca2f1979fa2a3ce02a23b27a4a237621fa2278ce2a150dd8c
  | 5, 5 => 0xf7803f20f77e98fef708ee3af5d8d9c8f458a9a0f3d1b7b9f2c1d3a4f1e11bf6ef4e4b70ef35f02dec12b8deea18c4d3e984f17ee960be15e948852fe9255e01e86022cfe73e1204e6ee7c65e66532dde5eeada7e472b576e3c4743ee1f38322e1f09cd3e0d5e22fe0b9fd0ce0b63787e07608b2e06550e3df1f99fcddeee2dddde3b9feddc040a5dd777e19dd769906dbe2f0f6db95c093da2ee779d888a8d6d7f5c82cd6620548d5eea7f5d5a2a268d5a1ebd1d53e09d0d447290ed42964a0d24dcb7ed246ea01d1cbdca6d16cf0f2cefcf13bcecf860bce888d79ce750903ce5470f7cd9af1e1cd706f37cd5a2cebccdfc7f4cc4f71d7cb527e73ca9affde
  | 5, 6 => 0xfeb4939ffe1c6818fd45f620fcfbff64fcbdc9acfaafa352fa550630fa2c4628fa2c2589fa0bfeddf981083ef8d03563f8c7ed4ff786ee16
  | 6, 0 => 0x6e6ce1c06de02a206ced89f06c89c1506a8decb06a5c8a90663bdf506599b3b06580e540605c2e005fcea2e05f606da05d2bee705cec3ef05bcf4ba05ad6bba05a5d79705810d2f057258ea057134b00546600005008fde04fb835d04ebb28c04eb91fd04ba81f704ac1e9004a502b8044c50f7042c94a50424461b042041de04170bfe03f8295d03f3329903907ad10377195203493699033eb18802ef991902e354b502b19481022328b1021c639c01c99df801974158014dcdd4014ae29b013633cd011b5cc600e0f2f600d63bf000cc52f700c78cfd00bf18a700b29abb00ab9a41007eb38800605b68005988590057198d0045c278002b8b6e001e70dd
  | 6, 1 => 0xe54c2180e5255ee0e49ffdb0e271b450e0ec0020de6c5950de1bbc50dc120930dc001ce0d891f440d2eed610d20fe830cf5920b0cf3249d0cd4dd5d0ca3b5de0c9139b80c66f31a0bf576830bf200930bd8496e0bb2b8d70ba5ab780b368f5c0b1d91b50b1d5a550aeb88b30ac570480ab0d1cc0ab0a2da0a92eed20a7f4ee20a3092ff0a301a7409fbf9cb09ca929809c4af9809c0fa5a09a58680099a0a4f090fe07a08fe913308bad9f608b4e99408b0608d08883943086f29f6085934cd0819ffed0816d0cb080ee65a07c9039907c253a607b0591607a545fc07a351040785ce190782cce10745899d07401cf3073c0d4907246bb907223af306f786ca
  | 6, 2 => 0x15fd2c3215f51c0615e6266715e34c4815ded3bd15b8806c15a7387b1582f96d156a170715671ce8151f33541501b34b14f2c62114d8965114d2c84c148616aa146ce83514206fad140cd7d113ff4b3a137dd1611367ae6b134af856134452dd133b3070133429c2132e8f241326f2ab1326ecd912cbd8ee12b51e8512a8682412829ee612546a7e123b9b8b1237a336121704a811f4231b112cfe3511163d0c10fafe6d10de114410bfcac910be671910bcc0f7108be1541052c39a104ed1b1103c52151023cf941021f42b1019296a0ff474880fa5b6000f6a14470f66ac310f3aec1d0f37674d0ee187360eda00200ece4c780ec763d70eb7c2880e78c717
  | 6, 3 => 0x1d4bb1b41d4a39ee1d44b58a1d0e23c21d036d8e1c78a75d1c6331851c6252531c3398bb1c31b3111c16fae81c0231261bd995601b6f898a1b6e9d7c1b64ac111b5f3c121b39f7dc1b1ee1621b117f5c1b07319d1ae6d1ba1aace10f1a7687131a2d9ca91a1953d61a077bf219ff9d3019eb08fe19a4c687199c1f9e1944bbee19251818191e9ec3191711dd18a9f4301899f499188f0ee9187a49cf1875a6f5186a9a2a18578ae4184b91ca1830d9c4182bc5e6180611ca17e6dd6b17da716e17d30d2617cdcd5717686bcc17358d23170db36c16f06c4d16d6a38c16876d3b167a35171651b523164d846f163ee1681631121e162315cc161dd2ea15fefbde
  | 6, 4 => 0x242bde5923feebf323eed56623d6319c23b0feb723a0a8db2355869823321b232315db4222e8246722e4521e22ce829e22aa660a226a4178226708b8221b035c221614cc2204d48e21ff4e5c21d23fa421bc88db216cbdb02165be512160e6b221600e5021574c5a2156c4ff21308cef212e727c212acd6b21194b2821119116210460b420e8daf220d5dedc20cae57d20afe9b320a9a3db206cba9520621f36203c36fe203a38a62038a1261feed9c61fec0c171fe4fb1a1fafd38a1f9a125a1f7bd9cb1f650f381f631d911f2d37be1edaaf7a1ed917df1ea9d6aa1e69fe891e192f671de18a6b1daadea11d8e1ea71d8abaad1d7d8df21d7d3abd1d64e64f
  | 6, 5 => 0x2d9597072d61793f2cf6ecc32cdf643b2cda95ca2c80fcfd2c489ebc2c2c6b712c25fc322c15226b2bc1a31b2baca28f2b9eabf62b5f6ff82b1adfd82ae3738e2ab1d2282a9d0adb2a5c1c0d2a5a9cc42a39884f2a2f377c2a0f5a6a299ccc40298c2afd295ab8a6293b4ad12925676d290a054028f3295b28ba887228b0ba3228aa9be1282d00c62827890427f2a51b27818ca1275c0372274e1c2c274cf7f2272223422719e1eb26e8846826ddd7b026dc09db269f0bf126805eaa2675e936263f8ca32637015b2634104e263355fe260e5de8260bdf7625f2cf4025db8daf25a65a1825999f73255c355b252abbff24fc46f324b762e02473e906246e4334
  | 6, 6 => 0x34d8c34b34a9831a3462eab93454f35933f5fca733e93e3c33d88edc33c554b033b94b8533a0d13d336981e933521977333a6ed9332a7f6132fc7e7c32f4c74932edebd232dac6ec32d5f4b032d12b1732b690b2327ae4c032674d9732530d61325267343237a3ef3209c3cc31bfdf9c31ad60fd317eee3f31568b9e3133e6fa312bcc01312928d03123a72030fbef6d30e5f21a30e1522e30dad80f30cce83730b132f030900b35306891833053242b3046a9c03030855a302d1be03007566a2fa454b32f8b70902f7d333a2f4b2a782f4764f32f3f5b962f3b37b72ed177ec2ece18e22eb279cf2ea3382d2e70df342e687df52e0693102dd1ad8b2dba89a5
  | 6, 7 => 0x3c7e5e813bf368d73be773e53b8a67773b7aa2a33b5779f83b0041513af777873acd3d483ac872da3aba15463aaaf6cd3aa3e64a3a7cd14d3a7c32b73a75b7db3a151ed13a10761e3a0c9d063a07f87539e0503139c6bb3b39b9eed639b47c57396f023639077c7a38f892d938f1272a38d4220938ca719938c2cc7738ac4d6138ab3d7438a1dcd1389f2a5e38802c0f385f4f113855e975383ef5c93807be3737dd0a0237d8ef7437d2473f37acd33a377d550c37690f74372b7cb937237f1b36d9b4fc36d19d7636af52f13690f0ac364c724b36499911363e103d361ec16d35ff148835bd9f7035ba240335b570ef354ce4d43508e32634f6604934ed0044
  | 6, 8 => 0x446d44a8445612564453074c4451416d441460eb44114ffd43f36cf343e844be43e0583043d974da43c5356843a8eab843a6031e434880f243240793430f9b6642f8d65442ec3a7442c49e3442babc2c42b5338a42b1e208429f98404276f623426c2e3f424e783a423110fb42176f7841aa8eef415c2378411d8896411a8a8d40fb93ad40ec765140e0e81e400292d73fe41e243fc94b483fb9c1a73f950ff73f684bcb3f3d9bc83f25fd303edf30d03eb5f77a3e926ff73e909c2b3e8948e43e7b4b9c3e6fb2193e6b95db3e4f4a523daf70453dadec793d9b30193d8242bb3d7d0f9c3d75f3c43d3ac7123d37eec63d2989a73d0060253cdf8b5b3cd207a0
  | 6, 9 => 0x4cad1bbd4c8d956a4c767b234c62bcd44c0afabe4bde49dd4bb32ce24bacebc84ba56c134b93e9c24b6f522c4b6936264b6882954b4d31944b2378404b0d5b5f4ac1496a4aba2a594a5feaf44a32e2b04a1900084991a2b349687bb04967fe73496612344904d9a748f63de748ebb0e248eae7b648e33b4c48deb89248d56af148c447aa48a8fcee48893a7a487a798d4857182c483894cb480deb8547e7a2b847a369884701a2b446fd49a346edff5e46df894d46dd5f8a46ca6b5146b5e575465d31f0462a020746253e32460dfc8a46020d5945fa689245a90e2e456bed374553cc58451e4d4945143dba44ec175244d58c3444b5f23c44b0b73e44849848
  | 6, 10 => 0x554f5f8754b64011549490cb548bcb8f5483357b54791a405435eb4b543401f454303c6f53afd04e5391f28a5365d992535369f25347fff8533a93705317ee9052fef46952f9ec1052016ecd51c60f9551bb41ec519fe40d5121a0b351193f2f50ff8b9450e4481950ca99ea50ac6bf3508cbf0e504bd577504a31cb5046d144501978e14ff7df894faa861b4f9acbfd4f6020134f478d574f424b1a4f2d25f44f16f8e24f07fbf74ee17d034edc040b4ec6e29e4ebb277d4eb2b32d4e998fbb4e89c6754e25968d4e244a6d4e156f194dce16fd4db990384da892064d9c32c54d6871724d54655a4d34d25e4d1090324d0ac08f4cf636514ce653b94cc706e3
  | 6, 11 => 0x5e27c1645e065eb95dfbe80c5df017045dd1187a5dbeadc75dab48515d978c0e5d915def5d0e7ca65cdc04935ca89c8f5c9d77f85c86ba0f5c6b9e195c651f135c38221d5bef837e5bea14e05b9a8f985b6bfd315b5312bf5b397ed35b378ae95b331ffa5a69eb475a52b9025a3b12535a155a4f5a145ff859f1e22c59e3817959e1720659df37c559b8cd4459a7851a59a4b8df5963a6ba592c192358f3112758d3e795588d17d0588a860b58374024583028e2581db4c9580195be57d4ba1457b0af5257ab02b25795e745575739bf57501212571d3b905710933d56d5eef456cb726756a7eec45670e85f55dbfdde55c4d39e55b77ec655b0b046556d880a
  | 6, 12 => 0x672f8f9a672c3dc86725c4736714ebde670c0f9466dfb82766c7da9466bf572666749cf66653a89c660b8dd665f57f85657e37b6656b2b2265639a65656021d4653402f5646c3d9c64254e356424cd83640906796401622163dc276163a90ac363a05bc96358f79b630908116304eb4d62c8505862bfca7762aff51562ad55c3625ed43b61fce1de61d3c4c661b7c10861b0299e6184f71161807048615e34ce61464e056144ead66142562060d2efe56088fdb2606c1c4e604ea758604e05686041c6245feb93185fda1d545fa5e51f5f932b0a5f8cbdc65f3423e55f31b9465f1fc98a5f16df6a5edf21cb5ebb4e9d5eb484ae5e5eca265e4d5faa5e46bb93
  | 6, 13 => 0x7372d4d87313c5a273115a2f72d6402772c22a1172ae08b57286a192727bcc577260d0ee723ff342721bf259719d45b57182afdc71644d0b7135661a712eddb570f57a3e709dd9147095b10e70000daf6fd531076f9cfe366f89d0866ee766eb6ee4650e6edd048c6ed1f9936e3e271b6e3ab2a76e38274e6e37b97a6e23f8976dce41ad6dc9f2f06db546b16d2bf4e76c0c9b336bc13d416b9007836b6529756b596b326b2d7bb96b1d0d606ad999366a59159f69f3905969b7b8786987f483691ab5ee691770fb690c14cd68edf76a68e97b2b68ae0ce468a984c16877eb5868522fff681ddbe967da8adf67da293667cb503567ae2a0667a393a867982f5f
  | 6, 14 => 0x7ccb1dba7cb4333a7ca423e57c93da2e7c4c10897c1dfc907bf0c96a7bcc9cb17ba536437b9582577b8d1e077b689eef7b67c3227b3f84c27b3832d67b2cd5637ad545617ac5e0807abfddae7a9e70a17a66494d7a2c50757a1a684c79f9780b79e623e079cf110c79c82eef797f16b97972bbc779631b597960f077794913027920d73e78f9241e78f8fed278f437b17895d058786c39b477dc90f977a096e0779342087761de5677494b4c772b22c9771df42776c4582a7675c9477674a179760cee1f75f41564759ba13575784f167576f9bb75717c26756e872f756048f475113404750acad674d433ae74c8c34a7487845a74808cc174610499739f76d6
  | 6, 15 => 0x86c2221886b3612b86b1d03986aa4dbf86865812867d2b058677cf6186558f1585bb727785bb426885756256852cd02b851a016485072ad584cd5cea84a4139a8485fe988444869b843161b583cf4fee83cb685e83c8d699836e7970835c338a833bb76a8317af1c82f5c9a0825b8c1e823530ea8233f4e2822eb0c1820ddd6081ea047c81e24ca881af6f028149945e81252b088103242c80ee1b2880cd4da2807235cc805659048014a3ce80144edd7fee55097fda4eaa7faf9bed7f6e8cfd7f53073b7f08b71f7ef00ded7eeb99327edab9a87e644b9f7e5dc07f7e137b5c7e0ca0657df194ce7dd81e197d9548fd7d5bca797d52a80c7d4ba15e7d47c073
  | 6, 16 => 0x92287eee91c4fd279199043d9178c17891737b0e91534390912a9680910b43a490fffc0490f8bbc890b22092907b0361907254679043d749902b685c90248d098fceff188f9df9298f9a48f68f78e0ca8f7526548f29b3b88f0bd2b78f01c5668efdc7ef8ee553918ec5a6ac8e58c9008e4591378e30c7278dc876538d925c3d8d56bbe88d44c1788d11408e8ccdbc348cc04ca28cb241b78c9c855c8be185198b937bba8b7d19748b2231728aee223e8adb39748ab65a528a8548038a34f76c8a19a66b89f21ebc89c1025589a16a33898984eb898619328984e7508944af5a89318cf88929746488678a8d884ccd34883319a987e7511887632950875d8dfa
  | 6, 17 => 0x9c1a15d69bdf7ff39bba8efa9bb9ec889b5b8b0a9b3d88479b3668669b17b5e29b002ac79acffaf39ac6fcda9ac3ed139a9c282a9a80091f9a44937c9a1114559a012de199ec4e4899e0b1c199bd0b2a99b3ec3999a89e57997677dc99705bd6995fa1b69948fac39943aba0990b77bc98f9b99d98cab8d198becc9e98b28510983853bb9826a2b8982025b897f2574397bfe3249778f0db9752bcfd9733d00596da37c4969b231f96855cb19653408d9615113595b84f29959b8aa2959b74209562efe79436e1fb9436542e9418ab7793b63be693b05d96938a84d39363fdba930aa0f792fd9fb492fcfdc492f33d0292dd867492d2000e92c85df7924a6022
  | 6, 18 => 0xa6e386d1a6cb2424a6c94aada5ab1330a5a499dba5641dbfa549a209a543b1d7a524746ea517b8eda507f8aca4e908c4a4d18ce2a4baadf4a493aa53a4837e01a449e919a33a9d6ca336298da31ae187a2fc52d8a2c459eaa2803ff0a27e68cea276c6ada1f0121fa1c44ad6a16cff42a12eca7da1061a19a069fbaca067d746a018a2d89fe4822f9fe0613e9fd19b9f9fcce88b9f4a98a69eccdad09ec0fab69eb63d339e9971299e6c6af59e4115379e053f839e00d6539d8f32989d80f9859d51e6759d4462319d41f6fd9d344ba49d13f6189d0c3ee59cfcd6279cea49f89cce084e9cc71e0f9cbc2a849cb9d8dd9c91672f9c49dd249c4138ae9c1ae007
  | 6, 19 => 0xb30659c2b303287eb2f6302eb2a00218b250468cb1e305bfb1c21dc4b19b1933b126a5cab116063cb10576fab0d3d6dbb0534604afab9ddbaf6e1f7faf038eeeaefb7943aeb6a9a5ae6a7ee8ae62d233ae5f52e4ae54c002ae3dc87aae3c1663ae2bd887adefbcc3ade14304ad7e8dd7ad5bd9f4acfa9418acf6ce93ace6477bacdf4573acb6fcb6ac8ddc79ac637b96ac24ffd9ac072663abd57d2babad86bfab86da48ab660281ab52f45cab44bc6baa6226a4aa6082d1aa300c73aa29e9c0aa1c15f7aa0edceba9f6a92ea9e7d39ea9c3102ca97f7b19a9100675a8f0b9b8a8c60fb9a88797bba8202b9aa7f6f078a76acc6aa7178beda7030bbea6ee07c9
  | 6, 20 => 0xc0438ef6c026a555c024ff8bbfead40bbfd69becbfcef662bf84ffa6bf66d723bf5e68cabf3ab573bf235216be9d7387be932445be535a46be3b4e52be101168bda423e6bd5c26ffbd166c05bd01c83cbcd754cbbcd5aea9bc881d9cbc6ffab1bbbc7503bb1ac82cba811393ba680446ba634d13ba432106ba4015f4ba0fab1bba0f5725b9e77457b9d75dcab9863be1b9711a74b91b1543b8e6dd23b86b4d86b83bc209b835b31bb80fe348b7b49c29b75cd991b74896b4b7231b45b6eb4d67b6237490b6198a02b6136dfcb5d7622ab4cf0044b4c337deb42972cfb425f3dcb3c2a0aab3b8f06fb3a91a4fb39d4d71b3951f8cb3716a37b36ac015b33b28a5
  | 6, 21 => 0xd0711f6cd056097bd04f7710d0230572d003bddccfc84dd1cfa2773acf994254cf82a2becf6bbf63cef1caa9cec1269ece47c268ce106f1ccdfd02b4cdc0825fcdb7d365cdb6c19dcdb5173bcd706f37ccdfc7f4ccc214d6cc6f6163cc2f8a81cc26bde3cbd59150cbc396e0cb59cdbccb0fec2dcadfa874ca6edb80ca321d19c9fbeedcc9a867e9c9635fcdc91734afc90901fcc8f769bdc880478bc871508fc7cbaa65c7a8a36dc752e58ec719cad5c6cbc6ebc6789399c6552c83c6439b4dc63bac8fc606fb1ac5efdecec4e39509c4d2fb64c4177a4ac2e090dec2acfe0dc29c61c7c27f1a41c22add0cc1f2a3d0c1d91b71c1d26feec1bacb13c12ccde5
  | 6, 22 => 0xe04dadb7e02fa49edf8e7157de3991d9dde8c0cdddd2da2addb0d1c9dd777e19dd1e8a97dcc811b1dc8ee9cddc720888dc64f658dc4a618bdc48bb69dc24626edbe2f0f6dbd41a5fdbb3210cdb9fb214db4cddb6db42581cdab550b0da814efcda720627da0311a6d9dbf557d9da6072d9b475d2d9886679d9873c62d901ff3bd8fede87d8e15eb8d8ad2698d89a6a6cd7f54d44d7ef313ed7d405f7d7b49524d7a44064d6cbc6acd69efb20d66eb03dd653f2e4d5ebe28dd5a1ebd1d54243a3d54000ecd45cb4c5d42f64bed42d503bd3173294d29767a4d2555ac5d2355385d218cb25d2000646d1cffc49d1c5a1a2d17bd32cd1678f42d0d1f22fd0b891e5
  | 6, 23 => 0xf2b0cb84f27ecbfff25e3213f1750596f15c080ff134fb6ef10316d7f09dcfaeefd32eceef87b171ef55cad8ee8938bfee543d88ee1fc888ede6c78aed61feb3ed5ba40bed2f26b8ecf28936ecdcfc96ec4b6c7eec244386ec017c18eb651ce3eb5a0d50eb590c25eb0d46f0eac35034eac1aa12eaa527b1ea639485ea61a2a4ea2bc679ea2205b7ea1e73afea17baf0e9d9061ce9ce9ccce96a7ed7e92385aee8e7bab4e8cf46c4e8a6a468e89d30a8e8757e96e80fd085e7bd9227e7772d12e6bcd3fce5ac0f75e580168be50f7cd1e4307e3fe3f5f7b4e3a30ba9e3968e55e2f1f72fe2b73b4de24bfe7be22d262ae1f38322e1bd6196e120011de0ff1558
  | 6, 24 => 0xff2dacaeff1d2becfec2e34dfea3d4f3fe6073bcfe4dcbcafdaefc54fd305309fd1676e0fd0ab49efc097b0afbf6e273fbcd91e5fb8dc79efb615600fb420e1cfabd21fafa3b88acfa3b41c9f9efc1c5f9d799c2f9b0d2a7f95a1a0cf931ef8bf9191334f8fed2edf8fd2ccbf8f8b681f8ed73b1f86a904ff8694c54f8680f3ef849d3bef835842bf823d60df81e1882f8006564f7ecdc7df7803f20f7797ad7f777f40af6602285f65066bef5a0d373f5978e4ef4fc28fef4f0b84af30f1e5cf2f7050af2c1a6a8
  | 7, 0 => 0x749dc20071ebcc606e0c14b06de02a206dc1cba06b7bd3b06b64ee70694c235068b2e440684a5df064d3412063ea0a605f3a13e05eb793805eac08505dba0bf05c6c8a205b8ad5a05810d2f053cbd1c0532d23704f2c66004ef59c904dbe27c04a185c9043d33b9043d2f1504375bdb0419868003e8aec703e863b503d6fb0403afd081039a82b7037c7fb60372d536036a9062036514f1034547c70331cac60320969002f4f09f02f2e5b202d338cd02c4fbd3028e4848028ca67a026f5e2a023fab94023e59480229321f01dd076b01bcd51601ace790018d11ba0183aeef017d5a380129179e011b5cc6010818cc00cc52f700bd6281009978f5007eb388
  | 7, 1 => 0xed4dee30e769f680e4d53920e49ffdb0df1acdb0de050250dd445c50d8a4f090d76d0770d52fdb80d39b4950d3259230d2f75e70d2e3b8e0ca196390c8fcf4b0c4d96010c2ff16d0c1b94cd0bb355150baf26cc0ba8a9e60b8161930b66943c0b64c0700b5d6d290b3fba200b236e970b1fc7dc0accf95f0accc1e50a83948a0a75aa570a6f545e0a5667000a5133e10a4a18090a3decb80a3643350a1c88f40a0eeb570a03957009a2b5fc098807b80975296a095537f90933f6f008fc76050895d519086df8bb083884a10801277907cb813407b90d8107b0591607a7424707a1618d077cf01507780a8f076568770754b6cd0750f592074e4e6b074e33b2
  | 7, 2 => 0x15bf0bfb15a1e513159de6ef156a170715653d68152b3c711515e2611504deb614e20fca14d1b9a314bb663f14a8cf65146dd678145e7f49141a2b1713f695b113ac2e7a138bc72e1383ce79138177d5136e93d81332ca01132e966a1318a14112f741b012e4a74a12d6319e12848f601246dfb8123727b51227f09d11ec669b11e861ff11d9eb7c11abb53011a63a90117527941158bc8d112565b21117f30010fafe6d10fa62a910c7913810c52f5410be671910b47c75109959ad108dfb00104dd56b1005cc740fe3bfab0fd8b3870fcf05c80fb668330fb14d190f97bb250f8917fe0f856abc0f4a04650f4801f60f4449ac0f26a12a0f232de10ed4fd10
  | 7, 3 => 0x1c014a391c0015e91bc5d1c21bbd02161bb968751bb5a1481bb028501ba9074c1b8f4bc21b6db4001b5deaba1b13bb7c1afbbe891ae6d1ba1acfc10e1a758b3e1a5cf2ff19d6e2541995f1cf1990580c198140021968957f194a9f681930d8ba1929eff619251818191e9ec31914119e19112a6618f4153718e348b818ce2c7618b26e22189a812518963f0b1894382018917f94186d7746184b91ca1841966d183d5a6b181a43c617ec8ed517e17fa417d58bc317b15448178e4e9e1789bd0c1755afb41747ce401746a36f173fcca617340f3917265f8e170706f5170282661701e076170165a316ed244d1658ec56161b607615f4f61115ef008615d199b3
  | 7, 4 => 0x23d67e5123cb2a4223c83e5b23aa133923a8da94239351cc23868f51236ebaf823450ca42335ca8e22e8246722a816392261afbb225e7fbc222383cc21d1d10721c06e8b21bc88db218a645621883b57217a002e2156469b214d3e852146d9af212acd6b211250652111219720d5dedc20d1d0a420b45b682031019e202df90d2014b884200d0098200c227c1fd910571fd8901f1f90ee121f847c961f45831e1ed593121eb4212a1eb263751eb1f0a11ea907111e99e7201e2a12ab1df5c4f81de210981dc0ed751db9edd31d9ebe2f1d88e1d31d7ca4c81d269b9f1d1ff9bc1d0839f91cb356241c97840d1c86a4701c6ef0421c6686f61c54452b1c344458
  | 7, 5 => 0x2c002f4b2bf3edcf2bf0eb492bc334592bb346102b18279c2afbe5a92ada82fe2ad306c62ad101ba2aca669f2a7f6c962a71985b2a6bb0532a20277c29ebd86a29de0b22298caa25298c1c58297cc0d4291c9b9f290c466228c3a7c328b9c5e428b7dffc286ea397285367de2849052c281a6ae62807443f27f462a727c003a927893062275a217c2730f4cd2726dd472709b68a26b7a5be26805eaa2675e9362624188525fd3b8e25f9645025ecd70125bf9df125ae656825999f73257e987e2579079a2571fe8225613c15255eaa50255842f825492096252c37e225044d2724fc8f4624d5ba0324bc32c924aa8acb24946f0f247f7be2246a0b8a23e4b782
  | 7, 6 => 0x34ae4d7b348ee9a334824e4b347b000a346c53a4344e3108341c5d50340c055d3403b3df33e91eb233e9102333e033d933b3dc6c33b2c29e33ab9821338565ee337026a6330871a0328aacd032681bf43260b7ac3240f915323446193227bbc1320d292d320ced2931e72f5931e18fb631c2120a310d147d30efd47d30dd2abe3092400b30500bb9303ee06c302f8f992fef0ce12fea6f1e2fd90f922fae3fae2f9042c42f499f1d2f3679eb2f2a334b2f27a1862f03ee1d2eee210f2ed106232eb569e02e70df342e1037222dd212e02da71c4d2d81375d2d7eac952d61793f2d272de02d0b08af2cdceb5f2cd48a3e2cbfb75d2cb917f12c60e20b2c13df76
  | 7, 7 => 0x3cc98e253cc314d03c8345b73c5fea2a3c54033b3c40a4bb3c394efb3c335e483c1fe1e43bf742e43bd1ee373bbb8b303b8c54ab3b7aa2a33b4e6f203b27fdf73b12909f3b0ed6ec3b02a7df3af81cdc3adbcc2e3acf64c13aa0f6463a9e17353a6372fa39a206c8395514e438ec54873899fd59387cf5323870a9b1382d8f77381d8bc338168c5938132deb380acf4538019ffe37ea771837c82cde37c41bdf379a023e3746f30b371fff313709d18b37080b3036f1a5a336dee19f36dc39d8368109a1365e186a365be2433620a03035bd9f703582312935747c40356e6b02355085b7354c0f9d353a4a59352654443508e32634fbe5a134eea3f034aeaf24
  | 7, 8 => 0x44cda9d344cb9f1544b0b53e441ac05743ff470e43f8662a43e12dec43d3d91443c5659643b89a5d43b669a343a4a4f94391de8d4389e258436bb9d542fc4e1d42d7bbc84273ddb14262b017426118cd42581b1b424c735b42482d394208476141f305b641d36a5540ffb32940a77a9e40811af04074dd63405d83e2405809e44022b212400633024004372d3ffe79263faa646c3f73c4e33f6527fd3f5fe1ad3f4ff09c3f4f96383f4b285f3f3d9bc83f19b5a83f1506d33eb53c103e9bf4f73e8948e43e77a65a3e3f28e83e2424c43e209aba3e0a297c3e098a5f3e0301fa3dd895033dac6b2d3d7d0f9c3d75fd263d75f3c43d71fd593d5db2783cfa499c
  | 7, 9 => 0x4cbb4fd34cba213e4c9e5ede4c9ad3b34c78e36f4c74d9df4c272b804c1937c34c0ca2c24bc432324b6f522c4b6d7f204b6936264b685d854b2f321b4b2d2a544aee24184ae0c4aa4a7819a44a74d1b44a547c6b4a4d8f334a1900084a07ce4749cb3894499f41ff4988577f4903490f48f220d548c7326148b7e8114861424c480f9fe547ef23c547a969a647a1366247836bb6477294e6473a6d924717e5ee46e757da46ba482546a6e0594697f60b465d31f0464f4da14646e00c46373f9e463514bc4628e1604626ec01461fe423460468d245faf31745f52ae245f4fb8345eb319d45bfadc545b2ffb84566e4914557a464451526ee44f5d81444e2bbca
  | 7, 10 => 0x556da6c7556d880a5520f17955073dee54bb755d5498b4a954791a405462e862544656545431b23f5427e82453e8ec6f539e25065396465d538785705385f47e5365d992535b431e52fe5437522f6d7b5200f47051dd5c7f51db4f1a51d54e5151c5c2db51c5651151bcb617517551e951750ba650fece0850fcb6f250e4aaa650af34d550a37433509cfade507c11875054fa0c5047ce8950429db55007c32c4fbdcc704fa4e9104f9cca964f87c10a4f7bf6ee4f3d3c814f2d25f44f2308104f09552f4ee29ddf4ee201a54ec6e29e4e8393474e4e19714e2af6824defa2b84da559464da171e74d7d314a4d5c157f4d54655a4d1090324d0de4ae4cdef936
  | 7, 11 => 0x5edf21cb5ec362915e7af2565e41a1785e393cc15e2767d55e1f89135df94f295ddf67e95db958845db800a55d915def5d5f79e45d49ed445d1518d25cff8ca15c38b4025c2c90b25bef837e5bce5bc35b9966485b9174b95b45a6f85b3254e55b212d615b1b4a615b04eb6c5affc35a5ad085335a69bac65a395d335a1effc559e37c0159e1eeea59dd40be59cb464e59a1e079599470e75992e51b594545ac5943a20058acce975896b7bc585ccce3581db4c958039e4a57f655b757db40a857c93faa57be0d5257bd1bb157b09322578a7e975710933d570229de56ca673256c5df0f56c28bb9565a3d7756590b9555df6cf555c6e1e955997a1a5580b5de
  | 7, 12 => 0x690556e668ec3d0768bb602a68330072681ddbe967fcab5667e20fe067d44f0c67bd3c87679b71076768cb396725c47367079bf067068df5670425a966e015ce66c0728d667cc29c6673126165f8eb4765df9c0165b0da0a64f83f6464ef0a7e64a6aa8e644d1520643e73596412729763ae5c0963a5592a639598e8639357186393540963710aa962b4f35b629b960b6296ccb0628c736e62415fa3623465e0622150c761d9161e61d3b15861c7627360d5ea6c609ba710608a602b6076eb3a605ea91860574072602b50d2601713d95fdec53c5fc4a3aa5fb5718c5fa624535fa494c65f9a3df85f97ec735f83829a5f4b38035f1e84675f16df6a5ef79c13
  | 7, 13 => 0x7290195f727f37757244ecfb723ff342721dd9db71f898b371ebaa3c71e530e771ddbbe771c7d0b27157a2467138b9207134096a70f57a3e70cbec1270ac39d1707e1f5e701416ed6fef05cc6fec830e6fabc8ea6fa9bfe86f987e2f6f88ac4c6f31bd816f1a25d76ef35a186edf7c9c6e976e5e6e7696f56e6877376e47cf636e3726e26e30a92b6e02eec26e0026636df384186df032966db546b16d93f7526d6f61896ca5bfe46c9372ab6c6b07056c3d6c836c39e43b6ba0ff156b5844706b408f3a6b0d71dc6ad97ffd6a8d10a46a6356dd6a161b4269da458569d5f13269cae70769c1909169be6e3d6984f93d69658b7469548d24693e0e7b691e0169
  | 7, 14 => 0x7f7cb5047f743bd97f46f0ce7ec462ed7ebf469c7e9642097e78e3fe7e6fab5b7e387f3f7d4e0a257d460e067d10ffc37cf9986b7c8a058f7c7fc2207c3f68397bcf9d887baeb68b7b8acdea7b81fc207b36f6787b31925d7b28e4477b11ecbf7b103aa87abc8b8c7a9e70a17a831aff7a4f29e87a05332c79f9780b79d6185279d3ecc7799c7100798ccf51794bbfde78f793c278db4aa878bc514e783486df782718a178012ab977dbdffd77b4cbb177496a0977494b4c76f6e2e376eb3c5676e3013076d0a77976bbf7e376af784d75f001ec75c0145375b8e35574fb6bb774f44fdf7440f1177440dbf174293844736c3eab7367eba972d87a3472cbdb6f
  | 7, 15 => 0x8a224c2889f99f2b89f2d53c89ecc348899d1ab4896611f288f651338898b694885da740885bec33884ccd348840b5e587e6ed1d87e3d5d2873c288b8737715887276c6e870c485c86bb989c865f7def865a6026865144c386453eb986280b6386085f6f85f2b6b685b1d8b38591099085203f78849041f48488c06e8433a17c843161b5841cbaf983f73f8a83cb685e83c8d69983bf71ac8379d2b5837590b2836e7970834e0e8c82f798d582b16c358298da87825b8c1e8252ae7c824851608232c4c081a2966481975c238176b02c814109e7813535bb810f97508103242c80fd9714806943d180458e7c8032d8127fca1c1d7fb95caf7fb76ace7f8e9d3a
  | 7, 16 => 0x99760a08993636ee990154d498d247e098a9b5959897bb259816285c9811ba8397e4107297956ff49778f0db974e832f9724c77e970bfc9f96d0132196ac7d51967c8c2e963c85e8962f3f87962c214795dd2641951eb3b894cb46009413c88793ec5d7293b63be69318db6d9309a0c392d67fed92bb60959289fbce9231eb7391373bd591327d4190eb9e8f90e5ada3908a6684907751c89028d0548fdfe3ad8eff01518ef1cae28ed3aa658ead3fb68e433bdb8e26e5f78e248d748db72a9c8d3b326c8cbec0d68c92dcf48c833b648c3afb688bfbe3e68be51f988b8016b28b793b1c8b7197cc8b67488a8b277e8b8ae435ad8ad3bb518aadc17d8a304b44
  | 7, 17 => 0xa61af77ea5f66f26a5d62380a5d302cca5a499dba5a3cc47a5067f7da4abf9ffa4a82a3ca4374f60a435e450a42fc84aa42ac53aa3a81e18a3731f65a317fe4ba2ff2a4ea2df922ca2dee76ea2abd7d4a26b8c33a235e5eea0a0262fa098813da011fdbca0004a119ff515579f1dec7a9ed42a8b9e99c5e79e76fd3f9e68ddc59e672afb9e56811f9e4ff7719e3bb3879dc4f2209dbc6a389db24ae29d3f16bb9cdc8e519cdb96439cd5fbe69c9c72169c7ebe949c6d66999c6d2e439c5870b19c33cacc9c24a0c99b76b5259b3a6fd59b1217d09ac821149ac6fcda9abebe1d9a9c282a9a8bf7aa9a4707359a104a219a06f67199dadac59996391b9976f5ee
  | 7, 18 => 0xb0772feeaf7e5c2daf3327ccaf2022c0aee5216faeb8f7e5ae9a8418ae7a07f8ae43e66cae154043adefbcc3ada685f3ad9e7681ad86a1eead818e10ad4c7c09ad3fac64ad3347adad21d1fcacf5aa9eacaf7e93ac637b96ab9ceb18ab94a992ab7e2dacab52f45cab41a3f9ab159d51aabce512aaa6fe6faa8c54ffaa6f4d85aa668231aa4ba25eaa396a82aa2e5e7ba9791970a9775949a9744f92a8d3998ba8d0e661a8bce68ea8bc2193a8a83ea4a89a1b07a8927858a890f89aa889f1eca849fab0a82101fba803cea5a7f3b818a7c8dcf2a7aada3ca78974f5a74ed718a70aed3fa7070867a6e9f0a7a6e386d1a6b0199ca6ae84b7a6768364a66aaf8f
  | 7, 19 => 0xbecb0aa5bec5fc52be5fcd6abe4929dbbe3bf042be3b4e52be302c54bd6326ffbcd754cbbcb1cb9cbc3e4c92bc375aabbc29ef1dbbf4d41bbbf2c6b6bbd5c741bb9554cdbb8e6e19baecd58bbad421dfbab5d615baab22c7ba680446ba2fc850b9d86803b9cd3fe6b9ca7d3ab9c6ad7bb9a8cac8b972b299b91f90c3b906c6e1b8f867cbb8a23c8fb89bc33ab86683b3b82ebfcdb7fe9d30b7c51bbdb793cbc6b7794bf6b73f3a50b737b8cab6d59dc0b6d32294b6c7113fb6c574a5b6b24b4fb69bbe27b63ea31cb62871f1b5a9bb0bb57ac8adb57154edb4e4b74cb482ffe8b4826f84b43e52c0b390f841b2a179deb2a00218b2069b61b1918fb0b0fe0b1d
  | 7, 20 => 0xd0eba231d056097bd012d5cdcfd1fae1cf87a8aacef74cf6cdb5173bcd32d22ccd19e6bdcc2040afcbf50b6acbc145bdcb349801cb0fec2dcb0b3919cb0a288acac93eebca04774ec9aabb83c8f776b9c8d2dd20c8bf4a13c8a7e1a1c894862fc8903703c880478bc87d6749c85246a6c84a8f73c8144c74c80c58dcc7e4a5b2c7ace813c7a0b93ec748c8efc742499ac6da919fc65854a2c6459ca7c62abf24c5c197f6c5be59adc4f23cc7c4d489a9c4bd49c6c4bc0901c47ed87dc44c184fc406c3f6c3aa5cb7c3a1eedec35cbd48c3583e79c3248b03c3013825c22ee1b1c1a1f633c160793dc0e82d6ac0df4715c0c437dabf84ffa6bf52f044bf325658
  | 7, 21 => 0xe6d3c175e5a19da1e56e18dee5419b8be529538ce2f73a11e27b5cc0e2616bd3e24bfe7be1d5d790e1acba96e1560784e150e5e9e04d6edddffb111edf9e53a0df604d6adf0fbfd0df0bc77bdee76addded3701ade4dbcd2de41790cde3480bcde165839ddea6151dd22f5f6dcf61870dced4dafdc43c788dc2811ccdc0b8b92dba90328dba270bddb493a0bda41df7cd9a8cf76d97a66f1d96a2915d91afd92d8c624d8d879cfbdd7a0e62ad6e7a459d6bbca44d686122cd6830cf9d59e7410d5220327d4ee2432d4dfb9a3d4d5254ed4c51439d4847d5bd45e380ed3a2fce4d36d52f2d2355385d210ee89d1ed60f6d1c6eaa5d14e0b41d0f86a60d0f2c422
  | 7, 22 => 0xfe03d50efe00308dfdff4cebfdaefc54fd03f230fcba23bafb615600fad792e2fa359d84f8fed2edf8f623f3f8b5602bf8aebfc5f895c760f81e1882f6f4ac3ff6d63872f6981e4af660409df5de2985f5cd11c6f58c871ef57ec026f447528af4288d97f3b02e20f38f855ef35482eff31d0850f302aca4f233664cf18dea47f1480d4bf1454ba8f0d31038f0c1c55bf05f7b2cefb87663eeef27a1eeea3911eeb4623aee39e296edc3c90ced5e083ced105b43ecf91ba1ec969ce1ec6e369fec1d97a3ebaed3bfeba52384eb32a35aeb0d46f0eac35034eaa527b1ea817bdde854bc93e7ae4b3f
  | 8, 0 => 0x19e4b47719b15e6819728323196939d2194d07b4191e9ec318ed5c0818bc18ae18b98c201803566017c2485d17b154481703b38d16ed244d169f5cd91658ec56159b56a6155b070714755aa7141a2b17140ddc3213ec0a3312fd05a512d88d17128177ed122bc8a911c9fc5911b6e00f10eee49c10af5719109989db108cbea2108a8de8106602d20f1c517e0eccb7400d8a4f090d31a8270d2c2e290cf6d6570cda57470cd29d6b0c23ba7d0c11c00d0bedd9ed0b8bbf6b0b8161930b5d6d290a5133e10a4a18090907828d0801277907a38906076954520766625a05c078cc0544cdf604be9b5d0499b2c103be3f6101dd076b01c0cf2f0122554d002f4827
  | 8, 1 => 0x3ce83b323c5cd0913c394efb3c05e1c63bcc4b8e3b8c25f93b6b92a3386dc67536aa15773661bf2533dbc03533ac494931c32ec331c2f66d3092a0e230797d6f3069bd2d30452eee2f1583e82ea7d59d2dadaeb82d6782ad2d2b64b72ceb381e2cbbaac62c8995d12aa950482a339e2929e93d1729ac83962942259c2900b4f72862de5627a4a9782563fe1924f1d90e249d63ef24923197248349f2237a559e2315feea22b3913a226d9e5f2232fccd22148900220a9a9b21f40ce020bd10b42029837b1eb180c41de01bef1db36f6a1d43fbd41d291e511cdca4e31c91f0b51c1160c61b9b06e31b92f38f1b7dd38d1a51558f1a3039c41a2efa081a28899f
  | 8, 2 => 0x679e3ab8679b211f6722ad006650e12d664b1a33664a2e4d64d6e24c644d152063e020e4630363cc619f6a4560c081b7608a602b60364b42602cf47e5fecffb25faaa4325b8a9b545b1760205a0f56b156713ef9563a36375514da2a54bb116253fb90b35391b86c5325690852c780f052c6dafb52652dd55164663950ba5f8b509f8ca3509cfade50429db54fbdcc704f85907a4f2308104f1c75a54cfebf194c95027a4c8d80f44c50a0f34b43cfa049e5240849d837ae4864ec2d477294e646f3f1d646e757da46cd9c50449d41de4488eff643cfd02243cb072843a4cbbe4389e2584133469f40fd5c893ff9b6cd3f643da43f1911403eca17bc3e22f7d8
  | 8, 3 => 0x9244de839242763790761323902d5b0c8e349d828c0b847c8b33f1af8b1d15ca8b02f4388ae474e18ac1d328895dd9a188c8f86087a84624877f470c86ac8c48867440dc8646d6de85203f7884d2c17584135e958319913682fc9636824ee3cb8208b7c0811277057d0413697af98ef17ae964887adb1b247ac3e1087a5ac6337a076bf27a05332c77b733fd770282c076abcfae76a6ae13764d3db575a3370775910ad3759045d8745985b373be14ec72f58c2c7278be2071e530e771801e44717dd9f670f15046703428a26f1f7e7a6ed02f1b6ce0bd3b6cd46e566b3d020a6a866f276a20792e69da45856952e2d96941528868f8c50e68bb602a684ad96a
  | 8, 4 => 0xd35f5289d2c7c583d1c37e0ed111535ad0e21cd5cddc3d11cbd6d1cbcb884e68cad7f953ca93785dc9d81675c98e47ffc8357a45c7abb727c762f157c6dc9e7ac5ca4838c58557c3c33bcbb0c2b74169c169a7a0c11b76cfc0edcc81bfd6d0e9be620e8cbab4727aba322c81b96ac126b9653685b806c79fb7794bf6b275c1e6b1838f47afe37ca7af359018af1d0a4eae6ff2a8aba7945fab7128a0aaf7ad3daaea7c7eaabb0592a8fc3611a8845e94a64e8b36a5ef21d7a55b949ea38fee89a2729855a1a94993a12b7e519dc6e8679d0621409c33cacc9bea8a5f993e76f198d247e097e4107297de4ccf967edfc895cb9afe95a7016595546bd09492ddb2
  | 8, 5 => 0xfee14d72febb539efa359d84f542c7dceee8ad45ece124ddeb7d2b56eac35034e9877a69e5f93c5de45de151e2760958e17cf3aadf1b03fdda5e734eda067d68d963f390d676da41d4b5a9d7
  | 9, 0 => 0xf61649e1e5f2c308d43a869fb749d50ab40748eea0e187959cbc2a849437159c8f8b65ae77cbd1825d017f51481af57146d9577144efaef6448b58423e51fe3b3d084ce73ba45360358f846f196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000f0f0f0f0f0f0f0f0ee00ee00aa00aa009999999955555555ffffa0a0ffffa0a0ff00ff00ff00ff00cccccccc00000000a5a5a5a5a5a5a5a5
  | 0, 1 => 0xffff0000fffffafa0000fafa0000ff11ff11ff55ff5500ff00ff00ff00ff0f0f0f0f0f0f0f0f55555555555555553c3c3c3cf0f0f0f0ffffa5a5ffffa5a5
  | 0, 2 => 0xe5e5e5e5a5a5a5a566666666aaaaaaaaeaeaeaeaaaaaaaaa33333333ffffffffffffc0c0ffff00005a5a5a5a5a5a5a5ac3c3c3c30f0f0f0faaaaaaaaaaaaaaaa
  | 0, 3 => 0xd5d5d5d555555555ff00ff00ff11ff11ffffffff03030303c3c3c3c3c3c3c3c3ffffaaaaffffaaaaffff0505ffff0505f0f0a0a0f0f0a0a01a1a1a1a5a5a5a5a
  | 0, 4 => 0xff00ff000a000a0000cf00cf00cf00cffafafafafafafafaa0a0a0a0a0a0a0a0ccccccccccccccccaaaaaaaa55555555ffffafafffffafafffffffff00000000
  | 0, 5 => 0xff00ff00aa00aaff00ff00fff0fff0f5f5f5f5f5f5f5f5505050505050505088888888000000001111111155555555eeeeeeeeaaaaaaaa77777777ffffffff
  | 0, 6 => 0xffffccc0ffff0000ccc0ccc00000000033333333ccccccccee00ee00ee00ee0000005f5f00005f5f1515151555555555cccccc8000000000ffff2020ffffa0a0
  | 0, 7 => 0xffffffc0ffffff00ffffeaeaffffaaaaff30ff30fff0fff0cccfcccf00030003cf00cf000f000f00f0f0f0f0ffffffffcccccccc0f0f0f0fc8c8c8c800000000
  | 0, 8 => 0xfe00fe00fa00faf4f4f4f4f0f0f0f0dddddddd55555555ce00ce000a000a00030303030f0f0f0fffffe0e0ffffa0a0fe00fe00fa00fa00ffffcc44ffff0000
  | 0, 9 => 0x33333333eeeeeeee00003f3f0000ffffeeeaeeeaaaaaaaaaafafafafafafafafff11ff11ff11ff11f0f0f0f00f0f0f0f33303330fff0fff0ff10ff10ff10ff10
  | 0, 10 => 0xffffa0a0ffff0000ffffaaa0ffffaaa0ffffeeeaffffaaaa0b0b0b0b0f0f0f0fff00ff00ee00ee00ff00ff000f000f00ff01ff01ff05ff05ffffffaaffffffaa
  | 0, 11 => 0xc0c0c0c0000000000505050505050505cccccccc2222222200ee00ee00ee00eeffaaffaaffaaffaa5f5f5f5f5f5f5f5ffffafffafffafffaff10ff10ff50ff50
  | 0, 12 => 0xfcfcfcfcf0f0f0f0c4c4c4c400000000fe00fe00fe00fe0000ee00ee00aa00aa333f333fffffffffdddddddd11111111bbbbbbbbbbbbbbbbffff2020ffff2020
  | 0, 13 => 0xffff8080ffff0000ccccccccc0c0c0c0ff00ff00ff55ff55ff00ff00fa00fa00ff00ff00ff30ff30999999999999999900000000ffffffff30303030f0f0f0f0
  | 0, 14 => 0x6666666666666666babababafafafafabbbbbbbbffffffff0a0a0a0a0a0a0a0aff20ff20ff20ff20cccccccc000c000c33333333fcfcfcfcffff4040ffff0000
  | 0, 15 => 0x5454545450505050ccc8ccc800000000e0e0e0e0a0a0a0a0ffff4444ffff00002a2a2a2aaaaaaaaacccccccc33333333b0b0b0b0f0f0f0f0ddd5ddd555555555
  | 1, 0 => 0xff00ff00aa00aa0000007f7f0000ffffff20ff20ffa0ffa000ff00ff00ee00eeffff0005ffff00054f4f4f4f0f0f0f0ff3f3f3f3ffffffffffffc4c4ffff0000
  | 1, 1 => 0x3f3f3f3fffffffffcccfcccf000f000fffffffff11111111333333333333333300ff00ff000f000fcfcfcfcf0f0f0f0f0c0c0c0c00000000eeeeeeee00000000
  | 1, 2 => 0x55005500550055fefefefefafafafaff00ff00ff05ff05ff33ff33ffffffff00cf00cf000f000f4444444400000000000015150000555533323332fffafffa
  | 1, 3 => 0xcccdcccd00050005a8a8a8a8a0a0a0a03c3c3c3c3c3c3c3cf030f030f0f0f0f0ffff0000ffff0505fff0fff0fff0fff0f000f000f0f0f0f033333333fff0fff0
  | 1, 4 => 0xfe00fe00fe00feffff0101ffff050500005f5f0000ffffcc88cc88000000000000bbbb0000ffffececececa0a0a0a000001f1f00005f5f1115111555555555
  | 1, 5 => 0x1f1f1f1f5f5f5f5f0000555f0000555fcccccccc1111111122222222aaaaaaaa0000333f0000ffffffffeeeeffffaaaaccceccce000a000acccccccc30303030
  | 1, 6 => 0xf0f0f0f0fcfcfcfcffffeee0ffffaaa00f0a0f0a0f0a0f0affffd5d5ffff5555cccccccc03030303dcdcdcdc50505050efefefefafafafaffcf4fcf4f0f0f0f0
  | 1, 7 => 0xeeeeeeeeeeeeeeeeddddddddddddddddaaaaaaaa000000000000000055555555f1f1f1f1f5f5f5f5aa0aaa0aaa0aaa0af0f0f0f000000000000000000f0f0f0f
  | 1, 8 => 0xff44ff44ff44ff44ccc0ccc0ccc0ccc00f0f0f0ff0f0f0f0ff30ff30ff30ff303333333300000000fff5fff5fff5fff5fcfcfcfcfcfcfcfc03030303ffffffff
  | 1, 9 => 0xfffffffffafafafa33333333332233223333333330303030aa88aa88aa88aa8800000000f0f0f0f0cececece0a0a0a0a8a8a8a8a8a8a8a8af0c0f0c0f000f000
  | 1, 10 => 0xfcf8fcf8fcf8fcf80e0e0e0e0e0e0e0ec0c0c0c0c0c0c0c0fffffffff8f8f8f8ffffffff55555555cccccccc88888888ffffffff33223322ffffffffaaaaaaaa
  | 1, 11 => 0x88888888aaaaaaaaf8f8f8f8f8f8f8f855555555aaaaaaaaccccccccfffffffff0f0f0f030303030cfcfcfcfcfcfcfcfaaa0aaa0aaa0aaa08888888888888888
  | 1, 12 => 0x22222222eeeeeeeecfcfcfcf030303030303030303030303ccccccccfffcfffc00000000fff0fff0cccfcccf00000000ff88ff88ff00ff00cc0ccc0ccc0ccc0c
  | 1, 13 => 0xccccccccffffffffff00ff00fefefefefefefefe0f0f0f0fffffffffffffffff3333333333333333f0f0f0f0f0f0f0f0a0a0a0a0ffffffffcccccccc
  | 1, 14 => 0xffccffcc0000000033303330333033303333333333303330fffffffff0f0f0f0cccccccccfcfcfcfefefefefefefefeff5f5f5f555555555cccccccccc00cc00
  | 1, 15 => 0xcccccc80cccccc801111111111111111f8f8f8f8f0f0f0f0ccccccccddddddddcccccccceeeeeeeed5d5d5d5d5d5d5d53332333233323332f3f3f3f3f3f3f3f3
  | 2, 0 => 0xff00ff00fffffffffcfcfcfc00000000aaaaaaaa22222222cc44cc4400000000a8a8a8a8a8a8a8a8f050f050f050f050ffffffffa0a0a0a0ffaaffaaff00ff00
  | 2, 1 => 0xccccccccccc0ccc0f0f0f0f0e0e0e0e0ffffffff000f000f8c8c8c8c8c8c8c8cecececec0000000033333333aaaaaaaa1313131313131313ffffffff0f0f0f0f
  | 2, 2 => 0xfcfcfcfc0005000500050005ffa0ffa0ffa0ffa0ecececececececece0e0e0e0e0e0e0e000000000aaaaaaaaaaa8aaa8aaa8aaa8fafafafaaaaaaaaa
  | 2, 3 => 0xfffffffffff0fff0ccddccdd00550055fffcfffcfff0fff08f8f8f8f0f0f0f0fcc44cc44cc44cc44fafafafa00000000f0f0f0f0fafafafa5555555555005500
  | 2, 4 => 0x7070707070707070d0d0d0d050505050fcfcfcfccccccccceeeeeeeeeaeaeaea3333333311111111ffffffff303030303232323232323232a2a2a2a2a2a2a2a2
  | 2, 5 => 0xfcfcfcfc30303030aaaaaaaa88888888aaaaaaaaa0a0a0a0eaeaeaeaeaeaeaea000a000a000a000acccfcccfcccfcccffffffffffefefefecdcdcdcd05050505
  | 2, 6 => 0xaa22aa22aaaaaaaaaaaaaaaaafafafaffffffffff5f5f5f5fafafafaf0f0f0f0ccccccccc8c8c8c8ffffffff2222222233333333222222224444444444444444
  | 2, 7 => 0xc8c8c8c8c8c8c8c8fcecfcecfcecfcecffffffffeeeeeeeef0e0f0e0f0a0f0a0ff0fff0fff00ff00f0c0f0c0f0c0f0c0f4f4f4f4f4f4f4f4aa88aa88aa00aa00
  | 2, 8 => 0xcccccccc0c0c0c0c30303030303030304040404000000000cc88cc88cc88cc88cccccccc404040400000000000ff00fffffafffafff0fff00f0f0f0f0a0a0a0a
  | 2, 9 => 0x30003000f000f000f000f000f000fffffffa0ffffffa0ffffffff33303330fff0fff000000000ffffffffa8a8a8a8fcecfcecf0a0f0a0d0d0d0d0d0d0d0d0
  | 2, 10 => 0x2222222222222222ffeaffeaffeaffeafaf8faf8faf8faf8afafafafaaaaaaaa0000000000aa00aafff0fff0ff00ff0000000000ddddddddccccccccdfdfdfdf
  | 2, 11 => 0xcfcfcfcf0f0f0f0f000000000011001100110011babababababababaffafffafffafffafffcfffcfffcfffcfcf00cf00cf00cf00ffccffccffccffcc
  | 2, 12 => 0xffffffff00030003eeeeeeee222222220f0f0f0f5f5f5f5fffc0ffc0ff00ff00ccccccccccffccfffafafafafaaafaaaffffffffffaaffaaffffecec00000000
  | 2, 13 => 0xffccffccff00ff00ffffffffddddddddff88ff88ff88ff88fffefffefffafffa07070707070707070101010101010101ccccccccfcfcfcfc8080808000000000
  | 2, 14 => 0xccccccccaaaaaaaaffeaffeaffaaffaa7777777777777777ffffffff00110011131313135f5f5f5ff0f0f0f0f5f5f5f5f5f5f5f500000000ccc8ccc8ccc8ccc8
  | 2, 15 => 0xfcfcfcfca0a0a0a0eeeeeeeea0a0a0a0eeeeeeeeccccccccf0f0f0f0f000f00011111111ffffffffff03ff03ff03ff03ffff0000ffffa0a0fffffffffcfcfcfc
  | 3, 0 => 0xfefefefef0f0f0f0ffaaffaaf0a0f0a0ff55ff55ff55ff5555555555fffffffffca8fca8f0a0f0a0dddddddd00000000ffffececffffececff00ff00ffaaffaa
  | 3, 1 => 0x3f3f3f3f3f3f3f3faeaeaeaeaaaaaaaaccccccccffeeffeefffafffa00000000554455445500550030303030ffffffff3333333333ff33ffcccccccccc88cc88
  | 3, 2 => 0xfdfdfdfdf5f5f5f5ccc0ccc0cc00cc00cccccccc55555555ffffffffffeeffee0033003300ff00fffaf8faf8faf0faf0bbbbbbbbaaaaaaaaf0a0f0a0f0a0f0a0
  | 3, 3 => 0xff0aff0aff0aff0acccccccc80808080a0a0a0a0000000002a2a2a2a2a2a2a2a32323232fafafafaffddffddffddffdd555555555f5f5f5f00000000eeeeeeee
  | 3, 4 => 0xffffffff20202020fff0fff0aaa0aaa08a8a8a8a0a0a0a0afefefefeeeeeeeee0000000022222222fffffffffffcfffcffffffff050505053333333303030303
  | 3, 5 => 0x505050555555555aaa8aaa8aaa0aaa0000f000fffffffffccccccccf0f0f0f0f2f2f2f2fafafafaffeeffeeffeeffeeaaaaaaaaffffffff30303030fcfcfcfc
  | 3, 6 => 0x5050505000000000afafafaf0f0f0f0fff0fff0fff0fff0fffffffff0c0c0c0cccc0ccc0fff0fff0cececece000000008c8c8c8c000000008f8f8f8f8f8f8f8f
  | 3, 7 => 0x33223322ffaaffaa020202020a0a0a0a0e0e0e0e0a0a0a0affc0ffc00000000000000000fefefefe333f333f333f333fff03ff03ff0fff0f0011001100550055
  | 3, 8 => 0xff0cff0cff00ff00ffecffecffecffec0000000033333333ffffffff88888888332233223322332255555555505050505555555544444444ffeeffeeffaaffaa
  | 3, 9 => 0xcccdcccdcccdcccdffffffffececececffffffffffccffcc2020202020202020ffffffff44444444eee0eee0aaa0aaa0aeaeaeaeaeaeaeaecccccccc44444444
  | 3, 10 => 0xffffffff50505050ff05ff05ff05ff05005f005f005f005fccccccccfefefefe0808080800000000b0b0b0b0b0b0b0b0fffffffffffafffaffddffddff55ff55
  | 3, 11 => 0xf0f0f0f0c0c0c0c00a0a0a0a0000000000000000ffccffcc575757575f5f5f5fcc0ccc0c000000000003000300030003ffffffffcfcfcfcfffffffff32323232
  | 3, 12 => 0xeeeeeeeee0e0e0e00f5f0f5f0f5f0f5faaaaaaaaa8a8a8a8fafafafaeaeaeaea0033003300330033aa22aa22aa22aa22cececececececece20202020a0a0a0a0
  | 3, 13 => 0x3030303ffffffff01010101fff8fff8fff0fff00030003000f000f0aaafaaafaaafaaafffffececffffa0a00f0f0f0f0c0c0c0c0022002200aa00aa
  | 3, 14 => 0xa2a2a2a2aaaaaaaa555f555f555f555f0050005000500050fcf8fcf8f0f0f0f0ff22ff22ffaaffaa0000000011111111ffcfffcfff0fff0f0000000050505050
  | 3, 15 => 0x70707070f0f0f0f0ff44ff44ff00ff00ffe0ffe0ffe0ffe0ffe0ffe0ffa0ffa00f0c0f0c0f0c0f0ceeeaeeeaeeeaeeea55555555000000000000000000f000f0
  | 4, 0 => 0x202020202020202ccddccddccddccddce00ce00ce00ce0000000000ececececffaaffaaffa0ffa0fcfcfcfcecececec070707070f0f0f0f33333333bbbbbbbb
  | 4, 1 => 0x30303030eeeceeecaaa0aaa0ababababafafafafff50ff50ff50ff50f0f0f0f0f0a0f0a05550555055505550ffecffecffa0ffa0fff0fff033303330
  | 4, 2 => 0xffa8ffa8ffa0ffa00f0c0f0c0f000f00faeafaeafaaafaaa1010101050505050f0f5f0f5f0f5f0f5fafafafaf8f8f8f80101010105050505ffffffffaaa0aaa0
  | 4, 3 => 0xff33ff33ff33ff33fffcfffcfffcfffcf3f3f3f3f0f0f0f0f030f030f030f030aaaaaaaaaa00aa000c0c0c0c0c0c0c0cf2f2f2f2f2f2f2f2fefefefe00000000
  | 4, 4 => 0xf5f5f5f5f0f0f0f0ffffffffc0c0c0c0fffffffff0a0f0a08080808080808080ffc0ffc0ffc0ffc0ababababababababcfcfcfcf00000000fcfcfcfcf8f8f8f8
  | 4, 5 => 0xffeeffee00000000ff0cff0cff0cff0cfefefefefcfcfcfcff0fff0f00000000a0a0a0a0f0f0f0f03333333377777777aa00aa00aaaaaaaaffaaffaa00000000
  | 4, 6 => 0xfffafffaf0f0f0f000000000fafafafaff55ff55ff00ff00eeeeeeeeeeaaeeaaf0f0f0f050505050ff55ff5500000000fcfcfcfcfcf0fcf0fffcfffcf0f0f0f0
  | 4, 7 => 0xfff8fff8fff8fff8eeeeeeeeececececfefefefeaaaaaaaafafafafafaf0faf0afafafaf00000000c0c0c0c0f0f0f0f0fffafffaffaaffaafaeafaeafaeafaea
  | 4, 8 => 0x550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1c0201804401c0204814401c0200400401c110400c404c0204410401c02004124008110400f401c060100c40080e00400401c0d01804401c010000c401c020100b401c020280940200201801401c0601404400c02004004
  | 4, 0, 1 => 0x1c0204410406802004004008060100f40200200400406c0700811401c0200014401c010480c401c020580b4008010000f401c020440a40680206401401c0200418401c0205c014008060580f401c02054114
  | 5, 0, 0 => 0x1c2e01801029407008010400b501c2d0042c031407018050ac2a501c020a42802d40709c010400b501c06004100994070940500424501c0208c2202d407008150500b50841a0080600542001c0201804501c020181f00540707806004105068020180104141d01c02070105
  | 5, 0, 1 => 0x1c060ec010294070083a0e410501c020a43802d41a008250042450dc020183602940703406004105080070081c0414070080602835501c340401402d4030041002c0c506802018290054020180102833501c0600432031403008060c41050c00201801041407018010282f5
  | 5, 0, 2 => 0x1c290ac0b031407008101240b501c02018040a94071200600410501c02118010294070082b0a80b501c060041011d4070084611401501c440041002d403008010404350f84200806005407104010400b5100020180102943f0f80201801501c3d01801041407008060f0105
  | 5, 0, 3 => 0x1c0201801089407008060a02a501c5301801029407148010280b501c510180104145000c0201801501c020181013d4070f406040495008060040a1394070084d0d80b501c0d0182b0a94070180502814504c020180a0514070082d0044c501c4b0041002d4070084a08c0a5
  | 5, 0, 4 => 0x1c020185d0414070340602814501c060401417145b0080600433515802018100514070082516814501c02018380a94031640201801501c58018010414070080a0500b515c020041002d456008250180151543700806005407018340040a501c0608c2203140700801040545
  | 5, 0, 5 => 0x4c020040a02d4030080602814500c02040141a14420082501801501c0219c660294070080104410501c3d0180a051407194060040a501c060040a191407018010402f501c2e018010414070080602863501c02018621854600080600410504c0217c1010d407008010905e5
  | 5, 0, 6 => 0x1c0020180102940700867040095000070081002506f008010400b501c021286e0414071b4060040a501c6c0041002d407008010005e50dc02018010294071ac0600410501c020186a1a540319c010400c501c0208c01001407014010280b501c060ac2a03144200806040145
  | 5, 0, 7 => 0x1c06028140314070041002c5c501c02018780d9456008010400b501c021340102d42001c021dc0b501c02004760914420180500410501c02018451d54070084c05074501c73018010414070540102c0c501c0219c5f029407008061c80a501c02018101c541a008010280b5
  | 5, 0, 8 => 0x1c020401402d4070087e0400b5108020041002d407008251f40151f00201801029403008010280b51f00201845005407008060a41650680201801091407008011ec0b501c020181f05141a0080604014501c0219c5f0c940001c0200412401c021e81002d40700879028145
  | 5, 0, 9 => 0x1c3d018100514070180104084520c02018010414130080607c01501c02018040ad4070340604014501c020040a2094070088102868520002018010294070082d0047f5080070082300140316c0201814504c060040a0314300080604014501c020042c1d142001c02044105
  | 5, 0, 10 => 0x8007008122314071b40608c22501c02018110414070081104043501c020045a179413008670040a501c021180a0514030080604014501c010400b22d40717c1010c0c501c8a04089031407008062206a501c87018230894020180104086501c250d00109140721406004105
  | 5, 0, 11 => 0x1c020408f10d4070083604043500c060140104143e04c0201814510802018290ad4030082509014501c020445f041407008062380a500007008060590070081f0040b501c650940109148d01c020186a5068020041002d407094011680c501c6d0180104140700801040005
  | 5, 0, 12 => 0x1c41018010294070080600432501c3d0041002d4070ec010280b501c0d0041002d442018010400c500c5b0080102d4070183402814500c060040a031407008061e00151580219c010414070081005054501c02094010494130080600491501c0201810241407008060040a5
  | 5, 0, 13 => 0x1c94018101254070180104093501c021149202d4070080104082501c020545f10d4560081900410501c02018100114020181005033501c25090140314070044c1d00c501c020180a1254420086700410500c0219c010294070b80604014501c0209014179407008250d8245
  | 5, 0, 14 => 0x8060401413941a008010905e501c021d824051407034060a42b501c340040a02d4070081c04069501c0201810261407008060a404500c020180125d407008960e024501c0607c01031407008290ac0b5068060041003140001c0200400401c022283604140725406004105
  | 5, 0, 15 => 0x1c020189f0414070089617c9e504c0219c5f029407008141ec0b501c2e0041002d42001c020289d501c520401402d4072689c00410501c020182308949b0080600410508007070100314200680206423501c0219c1f00540700806238105108020181500540726899004105
  | 5, 1, 0 => 0xc02094a200540001c0201804400c020042417940201801040a1501c061149203142001c020008c50800708c1203142001c020041250dc020d81002d40316c0219c01501c0201836281407118010280c501c020947d05147c0080602814501c020403502d442008251f4015
  | 5, 1, 1 => 0x1c050401402d413008100500b501c020d80a02d407094051f40150f81301801031403094010900c500c02094060514072140604014501c06040141914030086700410501c020a4a402d407008060ac2a5008060040a28d4070085f02843501c022280a2254200200208c005
  | 5, 1, 2 => 0x1c060041029d4a60080600410501c530041002d43e04c0219c01501c5201801029407008961f42b501c02004000914071b40604014501c020187a02940201801040a5501c0a0500b031407008150040b501c4109401091407008250040051580201801029456008060d8105
  | 5, 1, 3 => 0x1c3d0401402d407008062902a501c010400b1914070082d0b014501c020406302d407008062a4105018010400c0cd4070084611492501c020180a051407008061f80a51f0020040a02d442008060040a501c340041002d4200680208c00501c02018a8041407004241780c5
  | 5, 1, 4 => 0x1c021d4ac02d4070086707c5f508003008230014070084a00410501c6717c0a031437008010400b5008060d8102ad40700806004a052a87c0080600540219c0104033501c0601401029403008100500b504c02018010294070088122810500c060d00104140700806050325
  | 5, 1, 5 => 0x1c02094012bd407008670288f501c0209401169407008670d80a501c020d81002d4070087d0045e500806004102b9407008062b410504c02018010c941a008060044c5008060041028d41a008060040a501c0217c1010d4070181005093501c0204082051406004100304e5
  | 5, 1, 6 => 0x1c020b4b2005407008010c80b500c020180117942001c230000c501c3d01801029407018290ac64501c022c4011d14070401402c0c501c0d0180102944216c0201801501c251f40103147c018010280c501c0201801011407008b00040a5008670041013942002002018235
  | 5, 1, 7 => 0x1c0209424051407008251f824500c0219c25005407008060040051585900806005407008062cc10501c3b0401402d4070041002c93504c010400b031403018100500c500c250180103147c008010400b501c290142b02d4030080104068501c9a27010051403008060d8105
  | 5, 1, 8 => 0x1f00201845249407008011e40a501c0219c1104140001c0204410415437008060d9407008010285452d802018010414070f48104068500c0219c1005140201801040ab501c020044c2d547c008460040a52d0130080600541300801040435
  | 6, 0, 0 => 0x1c6d01801040bc601c02304060040a60001a0080600410501c02304060d810601c0208c100500b6080071940608c0a601cb908c10030b8601c0201823028c0601c4b018bf00410601c02004102300b601c02018be02814601c02018bd230bc601c022ec0600410601c02004102e80b601c022e401040b8601c022dc06004106
  | 6, 0, 1 => 0x1c020041002ccb608003008060288c601c02328010400b601c0201801040c9601c02018c80040a601cc7008060040a601c060d0010400a608003008063181060000700823040c5508007040c302c0c601c02094010280b60800731006040c3601c5b008060042a601cc200806004106000070080607c01501c4b01823040696
  | 6, 0, 2 => 0x8007008060404960800721c0608c0a601c02004102780b634c07008010400b601c020400a0500b601c02018d20040a634407008060408c608007008062fc6a6080030086700410601c0117c1002c0c63400721c060040a633c0721c060041060800700806040ce608007008060ac2a601c0201801040cd601c02004103300b6
  | 6, 0, 3 => 0x1cc1018100500c601c023701002c69601c02004240280b601c02018db00410601c02018013640a601c06368010400c601c0201836040d9604c9a0080600410601c020181500432601c02130100500b6080072fcd802c0c601c0235c0600410601c020041002cd6608007008673540a601c020186e040cb63500700806004106
  | 6, 0, 4 => 0x3a0030080600410601c0201810050e7601c022dc23040cb6080071b0230400b601c02018e6040e5601c0219c010400b601c02018e4040e36000070080638810501ce1008010400b601c02004e00400b601c960180500410601c0201801040df608007008230005e601cde018010400c601c0209406050ac6000070080608cdd5
  | 6, 0, 5 => 0x1c0209423090ef601c94008060040a63b8070080602814601c0201801028bc601c020e8010400b601ced1940600410601c0608c0104064601c0219c7d00410601c0201801028ec600007008670408f50800712c0600410600007008670d81053ac070180a2300c601c0201810050ea601c020402b0500b601c02018e9040146
  | 6, 0, 6 => 0x1c022280104089601c5b0080609014601cf7008102300b601c02004100905e63ac0700806040f660800700806040f560000316c020180153d007008b93cc10601c022040602814601c02018f200410600c020940608c01601c023c4060040a608003008063c010601c02018013602a601c3d01823040146080071b40608c0a6
  | 6, 0, 7 => 0x8007008fc0400b608007008293600b601c02018fb04069604c0208c010400b600c020182304014601c02018fa0041060800700806040f9600c02018010408c608007008f836810601c8808c1002c0c600007034060041050801a008230280b601c02220010400b601c020045f04043601c020180a050c360002001c02070105
  | 6, 0, 8 => 0x1c02018bf02814601c2e0180104069601c5b0080600503601c02019020040a640407018010400c601d00008010400b608003008063fc10601c3408c1002c6960800712c06360fe601c2d018010280c6080073701002c0c608007008150040b601c060040a0b00c601cbf0d0010400b601c0508c010400b601c023f4060a42b6
  | 6, 0, 9 => 0x8007008060410a60800731006040f6601c020180104109633c07008060040a6420070041002c0c601d0701823040e36000070f40600410501c25004100900c601c024180608c0a6080070084c23074601c02018e600410601c020940604014601c02094061f810634007008064148c601c02018014100a63d0070041002c0c6
  | 6, 0, 10 => 0x1c0644c010400c600c02018dc04069601c230040a02c0c601c020180102912601c020041023c0b601c020180104111601c02440060040a6080070090f0400b601c02004750400b601c02004360400b601c5b008060a4a4601c020190e004106434070080600410601c02018c60d80a601c02004104300b601c020950b08c246
  | 6, 0, 11 => 0x1c02258010400b607407008102300b633c070091a08c24601c024640600410601c9a008063881063ac0700806040cd601c020180102918601c0608c1003117601c020181009014608056008230400b601c020186e0040a601c020180104116600c0219c0600410601d15008010400b601cfd018010400c601c0201914040146
  | 6, 0, 12 => 0x1c020180104120601c0201862004106340070080605401601c9a008670040a60800708c1002c5c601c9a008670d8106080070d0010400b647c070080604014601c020191e00410601d1d0080604014608007018fb0400c601c023701002cef601c02004104700b601c06004101d00c600007008460040a501c020180146c0a6
  | 6, 0, 13 => 0x1c02018010410363d0070080600410601c0201810050e5601c02019260040a601c020b4010400b608007310102300b601c02494060040a601c0201924004106080070080602923648807310060408c6080070080602814601c02004100b00b63400721c232f40b601c8a0041002c0c601c022587d00410601c0201801041216
  | 6, 0, 14 => 0x1c02018010412b601c02094060a414608007008064a80a601c02018b20041063400714c0600410642007008060041063d0072e4230280c601c3d0080604014601c0219c2d0040a63d007008b90040a60002001c0208c1254a4070080600410601c020192800410601c02304d502869601c020180104127601c010401402c0c6
  | 6, 0, 15 => 0x8007009330400b601c0208cbd02cbc60801a0080608c2464c8070080604131601c022f8010280b601c0201829040ac601c020184500530600007008670545f501c02018c6040e3601c020182929010601c024bc06004106000070080611492501c02018014b80a634007008060052d60801a008060408c601c020192c040146
  | 6, 1, 0 => 0x1c024e4060040a6340070183400410601c0219d1300410601c02004104e00b601c02018010285e601c02018104dc14601c250180500410601c0201862040fe604c0209406004106080071b40634810601c02018fb040ef601c0219c5f0400a601c02018014d81064d4070080600410601c5b0080605401601c024d006040146
  | 6, 1, 1 => 0x807c0080608c0a608003008230280b601c020188a00410601c02018151f401640407008063c010601c02018014fc0a634007008063f0bd601c024f8060041064f407018010400c601c020193c004106080070181023026601c020180a230ef601c8708c1002c69601d3b008010400b601c020193a0040a601c02018011305e6
  | 6, 1, 2 => 0x1c02018011300a60800712c062fcd860003e04c0201801501c020180102946648807008060408c634007008100500b6000030082500424501c020180102945601c02018015100a6080070080650c0a601c020180102942601d410080600410601c0201801041406234070080608c10601c0219c0104074601c02018360400a6
  | 6, 1, 3 => 0x1c6d0080600410601c25018010280c601c02018a20040a653007008060408c601d4b008c60400b601c020182900503601c060140104024601c0219c060a42b601c020948808c24600007008060a42b500c9a00806004106528070080600410601c025240600410601c02019480040a6080070080651c0a600d1500806004106
  | 6, 1, 4 => 0x1c022fc883600b608007018050040a601c020b4230042c60800316c020188c601c020181023151608007008f30400b601c0600410030cb63d0070082500424608013008060040a60800700806040cd6080070080654010601c02018010414f601c023a4010400b601c0219c010414e653403008060041060800700825370246
  | 6, 1, 5 => 0x1c06004240280c601c02018fc04069600007018340040a501c020182300432601c5b008100500b60800721c010400b601c06004102780c634c07018010400c601c060400a0500c601c020951a00424601c02040142b00b601c060d0010400b606802094060041063b807008010280b601c020181500410608007008063480a6
  | 6, 1, 6 => 0xc0208c010400b601d580082500424601c020188804157601d56008060041060800701823040846000070080a0500b501c025540600410601c02005540400b6080830080608c10600007008011e410501c020180104153601c250182901401601c5b008010900b601cb90041002c0c601d52008010400b601c0201810050fe6
  | 6, 1, 7 => 0x1c020180a0502a601c02094010400b6080070943408c24601c022fc010280b601c020401402d5e601c0201801184fe601c060a40504014601c02018010415d608007008063602a601c0201947040b8601c020180157010601d5b0080600410601c02018be04014601d5a0080600410608007018230406460000701959004105
  | 6, 1, 8 => 0x1c025880600410601c2e01801040cb60800708c1002c8b601c020947d0041061f002018010400a61580201823040696584070080604014601c020940109014601c0209423168696580030080608c10601c02018102315f63ac070080608c0a6080070085f040436080070088a04089608007008062fc77601c9a008fd004106
  | 6, 1, 9 => 0x1c022e40104043601c02450010400b601c9a008060a42b601c020182905401601c0608c1017069601c020180104165600007008010905e501c02354100500b601c020040a02c89601d64008060040a601c02040d80500b601c020185f02814601c062fc010405c608007018fc0400c608007014230400b6080070080658c0a6
  | 6, 1, 10 => 0x7018010402f5000070b80600410501c02418010400b601c02368100500b601c020401402c69659c070080608c10601cc401810230696074070080608c0a601c2e018dc04069601c020181005049601c0201823088bc601c02418d5040e5608007008231685e601c02258060a42b601c020196600410601c02018bf188106
  | 6, 1, 11 => 0x1d6d008060040a608007008360400b62340712c0608c10601c02004610400b601d6c0080600410601c02018010416b608007008d5028e5601c02018010416a608007008065a40a601c0219c010900a601d0608c1002c0c601c02004105a00b601c02004100a00b647c07008010400b601c102300b03069601d1d008010400b6
  | 6, 1, 12 => 0x4c807008060288c608007094231680c6080560080600410601c025c4060040a600c5b0080600424608007008255c024608007008250045a6000020180104033500007094010900c5080071b40608c10601c020041002ce5601d6f008100500b65b8070080600410601c0201801040bc60800700823040006080073100608c0a6
  | 6, 1, 13 => 0x1c020197704112600037008060d810501d760080605401601c02018015d40a60801a008230400b608007018010405c65d0070080608c10601c024b0010400b601c02094290040b601c96018010400c601c020180104173601c880d0230400b6000070080604035501c025c8060041061f0020180102892608007564230280b6
  | 6, 1, 14 => 0x80070086155c0b6000070183b00410501c06004100b00c601c024d0010400b601c025f0010400b601c02094291f401601c02018230297b6340070086717c1060800721c0604131601d7a0080600410601c060a43400410601c020a4230ac0b601c02018880288c65e40201823040696080071942508c2465e00700806040146
  | 6, 1, 15 => 0x1c020197e00410608003008250908c63d0070080602814601c02018011d42a601c02018bf04014601c020190200410601c020a4100500b6080070081c040e5601c020045a0280b601c02018b1004106080070401402c0c608007008be4c00b600c020940600410601c025f4010400b601c02004380400b601c2d018010400c6
  | 6, 2, 0 => 0x1c02019820288c601c020185f04043600c020191400410601c02018013180a6604030080600410604c020180117c0a601d800080600410601c020196900410634007008060040a633c070080600410601c023e001040e5634007008060d810601c2e0e823040cb601c025fc0600410601c0208c0a02cef601c0251c1002c696
  | 6, 2, 1 => 0x1c02418063540a601d5908c010400b601c023481002c696080070082508c12601c02018f304069601c5b0086717c10601c0201823610bc601c020181005097601c0260c0600410601c020180104112601c0608cbd030bc601c062f8010280c601cc40182300410601c02018012f4bc601c060d11300410601c0244006004106
  | 6, 2, 2 => 0x1c0201801028ac601d85008060a401608003018230280c601c0201875040ac608007018340288c601c02018012900a60804200806004106000070086717c0a501c5b0080611401601c020401402c74608003008060040a601c020401402cef601d1500867004106000070084600410501c020180109097600007008060a4a45
  | 6, 2, 3 => 0x1c02018010298b601c0208c106280b608007008106240b601c5b008060044c608007009880400b601c020188e08c10601d07008060040a601c020192600410601c0261c0600410601c060a40104064601c010400a02c0c6080070080604123623407008060288c634007018100500c60800316c0208c0b601d8600806004106
  | 6, 2, 4 => 0x8007008064a810601c5b00806288016000130080604014501c020041063c0b64f40714c0600410600007008060d80a501c020180163810601c0219c2d00410601c02004103f80b6080070080663410601c020951300410601c02004101a00b60800751c1002c0c601d8c0080608c0a601c02018360400b601c011301002c0c6
  | 6, 2, 5 => 0x1c06040142b00c601c026480600410601c020942423069601c0201810230e3601c5900806004d9601c02348102f40b601c020180164410608007018f30400c600002018010404e5080070080602931601c020199004014601c010402b02c0c601c020187d0040a60dc9a008060d810601c02094010407460000701805040145
  | 6, 2, 6 => 0x1c060401402c0c601c024e4060041064f4070183400410633c070082500424601c02018010405e601c020041002d93601c0201810168146080070080608c32601c062fc0500410601c02440060a401601c024182508c24601c29014010400b601c02018010295e601c02094060a42b63a007008100500b604c02018bf004106
  | 6, 2, 7 => 0x3d0071b00600410600c0608c010400c601c023e0060040a601c0265c06004106000070180a0500c558407008010400b601c0219c0605401608007008066580a6080070080665410601c0208c1002d5f601c0201845004106000070080605401508007008242305e642007008102315e648807008f80414666500700806004106
  | 6, 2, 8 => 0x7148010400b501c022dc0604014601c025a41002c69608007008066780a6080070080664557601c02004106740b601c020194800410601c02018010419c6080070b8060408c601c020180113010601c02018100519b601c020180104146601d9a0080600410601c020045f0280b601c020180104199601c0201810231986
  | 6, 2, 9 => 0x1c3b08c010400b601d4b008102300b60800708c4c1d00c6684070080600410601c02378060040a60800700806041a0601c5b6140600410601c02018a200410608007008011307460000714c0600410501c02018da0040a601d9f0080600410601c020180102869601c062fc010280c601c3d0180104068601cc400806004106
  | 6, 2, 10 => 0x1c02204010400b601c020181005043601c026900600410601c0201801041a3601c020188a04043608007018bf3605c66880700806004106080560081908c10601c021b81002c69608007008062f861601c0201801041316080020181023033608007094242300c63ac07008010400b63ac073100608c1060800700825090146
  | 6, 2, 11 => 0x5e007008010400b601c020041030c0b601c02018290045e601c02018b902814601c02018be4c069601c020180102892601c9a008060d80a600007008251f40150007c008060040a501c670183400410601c02004106940b6000070183400410501c020184500492601c0219c2917c1060800721c060288c607407008d5040e56
  | 6, 2, 12 => 0x80072540608c10601c020180104032601c06004103940c601c02018fb6a512601c0230406041a8608007008dc0280b601c02018290040a601c02094010905e601c02018290d810669c07008060408c601da60080600410601c5b0086700424601c02220230280b601c0219c100500b601c02094060042a600007008100500b5
  | 6, 2, 13 => 0x1c02019ac0406960002001c0208c00501c25018290040c60801a0080600410601c9a0080605401601c026ac0600410601c06220230405c601c2e0182302869601c02018100502a601daa008060040a63d007008010280b601c940080602814640407008060040a601c022fc010400b601c022fc013600b608007008c10409d6
  | 6, 2, 14 => 0x1c020041002c97601c020041002c89601c02094a200424601c02004106c00b601c02608230280b601c4b0182300410601d8500806028146080030080608c97601c0201801041af601c0201801041ae642007008010280b60801a018230400c601c0208c1002dad6080070080607c01601c060a4050402b601c064b0010400c6
  | 6, 2, 15 => 0x1c0201801028ef601c0201801029b7601c02018016d810601c02018720414e6000070080604063501c020182302917601db5018010414e66d007008010400b6074070080608c10601c023f4060040a601c060a4100500c601c02019130040a608007008066cc10608007018be4c00c601c026c8230400b601c02004106c40b6
  | 6, 3, 0 => 0x1c02228010280b6340070041002c0c601c02018011d8106080070d0230280b6080070080608c6a60000300825018015000070f40604014500007194060041053b8030080600410608007008d5040e5601c0219c0104024601c0608c0a030ef601c02418060288c601c0201801028746080071cc060408c60000701801040645
  | 6, 3, 1 => 0x3ac070080604131601c02018010294e60801a008230905e601c02018360414e601dbc008230400b601c020408f0500b601c020040a0500b601c02018010287f601c0201823041bb60800700806029ba601c021d4100500b601db90080600410648807018230400c601c0201801041b8601cf70082508c24601c0209406090146
  | 6, 3, 2 => 0x1c5b00806004ac60800316c02018016000370080600410501c0201801041be601c020940600503643407008064a810601c020041002dbd601c9a008100500b601c02640010400b600007014010400b501c670185f0400c601c59008060040a600013008010400b501c59008060d8106000030080604014501d4b008360400b6
  | 6, 3, 3 => 0x1c06004103f80c601c020181040c1463d0070080604014601c0201801041c3601c0201801029c2601c0201801029c1601c06004101a00c601c06014010402a601dc0008060401460809b0080608c10601c02004101680b6080070340600410608007008bf5d40b601c0208c1002ce3601c0201801041bf600c02018bf004106
  | 6, 3, 4 => 0x1c5b008061f401608007148102300b601c02304063981064200700806040146000071b406004105000070040a02c0c501c020a4100ac0b64f407008060040a601c02018fb00410601c0208c1002cef601db5008010280b601dc60080600410601c02305063540a601c020041002dc5600007008061d4ac571007008060040a6
  | 6, 3, 5 => 0x1c0201801041cc672c07008060040a6000070086717c10501c022580104024601c9a0080604063601c0219c5f0409e601c020180a4c014601c02019ca00410601c010400b5780c601c020180172410601c020942d0041060800721c063f010601c02019c8040bc6080070f40600410601c0208c1002d98601dc7008010400b6
  | 6, 3, 6 => 0x1c02018dc02869673407008010400b601c0242c230400b601c065a41003069633c07008e908cbd601c020041002c43601c02018012780a601c01040d802c0c608007008460040a601c020188a04014601c060045f0280c601c024180636810601c02004103240b601c020184502814601c02018013300a601d85008060042c6
  | 6, 3, 7 => 0x1c02019770406961580201801040d9601c0201823041a86744070080600410601dd000806004106080070080673c10601c020182b02814673807008060041060dc9a00806004106080070080604131601c020181f0045f601ce1008060040a601c0219c060d810601c020940605401601c010400b03069601c022e4010280b6
  | 6, 3, 8 => 0x1cf7008060288c64880700806040c3608003008230905e6340070082500424601c02004100a80b608007008060701063d007008b9040cd600c0201823040ef63d0070180500410601c020180174810601c0201823040226080070080611492601c02018150401463d0130080600410601d4b008064a810601c02018bf0a42b6
  | 6, 3, 9 => 0x1c02004106100b6080030086708c10608007018dc0280c601c023ec1002c69601c02019d404069608007008063f00a601d85008010280b601c06220230280c601c67018100500c6000070087904014500007018100500c55e007018010400c601c020041002dd3601c0208c103b0b8601db5008060401460800700806390106
  | 6, 3, 10 => 0x70082d0042c50803e04c0201801608003094230900c601c02378060041063d007018010280c6080030082500424608003008250188c601c062fc010400c675c07008060040a601c87018232f4bc601c0219c0117c0a601c290041002c0c601dd60080600410601c0201801041d5601c250183400410601c02019ac040cb6
  | 6, 3, 11 => 0x1c0209406004d9601c02019820040a608007008ed355036000070080600432501c022586717c10601c0201801041da601c9a0086717c10601c020e823028cb601c02418230280b6764070080600410601c5b0082500424601c02094100500b601c9a6d40600410601c0d018010402a601c020288c02c696760070080608c106
  | 6, 3, 12 => 0x3008010400b54c807008230400b601d15008060040a601c02118060040a600007018290142b501c020196904117601c0201823088bd601c02018290e010601c060d0010402463400721c0604014600c020190b08c10601c02018010288f6080070080643c0a601c02018011d40a601c02018010d80a601c06608230280c6
  | 6, 3, 13 => 0x1c0208c1002ddd604c020181500410601c590099000410601c0201801041dc608007018230285c601c02220230400b608007018340040a601c010400b1d00c601c02005db0400b601c02018dc028ef601c02258060040a601c02040240500b601c0201810364146080070082508c00601c9a008010406860007c00806004105
  | 6, 3, 14 => 0x80070082300024601c0608c100bc69601c2e0182304069601c020041040c0b601daa008060041063d007008010400b6404070080600410601c060040a0500c6080070288c02c0c601dc0008010400b6080070080a0500b608007008dc0400b601c02018fc00410601c0277c010400b601c02018450402a601c020041002dde6
  | 6, 3, 15 => 0x1c020940109069601c0201801040e3601c02019e100410601c02608230400b60800714c230400b601c02018100ac2a601d850080604014601c0201801041e06000070088104068534007008060410a6080071480608c0a601c650940600410601c02378060a401601c02468010400b601c02018e608c10600013018010400c5
  | 6, 4, 0 => 0x4200708c105780c601d760080600410601d6f0082500424608007008010905e60800701823040a7642007008010415e601c020040a02c5e601c02018014e00a601c020188e0414e601c0201801041e2601c9a2500600410601c023f40600410601c020040a4c00b601c06004101680c608007008064cc0a63a0070041002c0c6
  | 6, 4, 1 => 0xc020181009014601c020181005112608007009470280b601c0201801040b5601c020044c0280b601c020184d0d810601c02018010407f601c0201801041e5601c0608c1003198633c070080604014601c027900600410601c0608c010405c601c02114010280b601c020041002de3601c060a4100ac0c60800708c241780c6
  | 6, 4, 2 => 0x1c020192a388106080030080637010600013008670041050800608c1003033601c02228010415e601c020042b0280b601c020942900424601c6d0182302869601c0201801041e66080020180104033608007094010900c601c410182900410600c020188808c10601d4b008010400b601d4b008063180a600007008290ac0b5
  | 6, 4, 3 => 0x1c02018011e410601c5b008060049e601c5b0080602814601c060041010c0c60800721c060040a601c060d001040fe601c02054010400b63d0030080600410601c020180a050ac601c02018290ac2a63d00700823028ec601c9a0086704014601c0219d9000410608007008103340b6404070082500424601c024bc0608c106
  | 6, 4, 4 => 0x80070082d0b08c608007009700400b601c670041002c0c601c02018290047464f4070080600410601c0219c2517c10601c02019e700410601cdc0400b03069601c062e4010280c601cf7008230280b601c020180a0500b601c02040141a00b601c0219c010405a601d52008060040a601c023f4060a401601c0201801041c26
  | 6, 4, 5 => 0x1c02094060044c6080030183408c10601c02018100505e67a80300806004106080070082531824601c02094060040a601c06004100a80c601c02094060d810601c0251c010400b601c0208c1002cc0601c3d0180104014601c020940611401601c020199104014601c020041002de9601c0201801040ba601c0201801041e86
  | 6, 4, 6 => 0xc020180104014601c02018f300410608003008102300b6000070080608c225080130080608c0a601c02018010905e601c0201845040146000070080605414501c02320010400b601c02018ca00410601d1d0086717c10601c02018017ac10608007008d504043601c0219c060e010601c59008060a40160000700806238105
  | 6, 4, 7 => 0x7b8070080608c10601c020183604024600007008060a428501ded0080600410601c020184c040146080070086717c0a601c0201801041ec601c020181005146601c590082500424601c063ec1003069634c070080600410601c02018d22f4bc601c020181002814601c02018d8028146080070180508c0a601c0209406288016
  | 6, 4, 8 => 0x1c02018010a00a601c25018100500c647c07008060040a601c02018a204014601c060288c03069601d1d008060040a647c07008060d81063a0070082500424601c020180a05069601d1d008060d8106000070080600410501c3d0181005068601c02004103640b6340071b00600410608007008c107010601c0200410090686
  | 6, 4, 9 => 0x1c94008010400b63b807008100500b601c5208c1002c69601c0201801028e5601d6f008060281463d007008060a42b601c25018010900c608007008060d80a634007008bd2300b601dc0008060a42b601c02018011840a6080070084a08c10601c0201801041f0601c0219cb90040a601c0201801041ef601d06018230280c6
  | 6, 4, 10 => 0x1c02018bf36198601c0219c060406860801a0080608c4c601d85008010400b600007008060a438501c0201801041f2601c020180a24814601df1008060041060801a0080608c0a601c06040240500c601c062203408c0a6000070183404014500003018010400c501c02204100500b608002018010404e6080071b4230400b6
  | 6, 4, 11 => 0x1c02418230400b6000130080605401501c0201801041f5601c060041040c0c63d007018010400c601c020196608c10601c027d00600410601c02018290049e675c070080600410601c020182902814601df30080600410601c0222801040746080070180a0500c6000070ec010400b501c02018010e00a601c5b008060042c6
  | 6, 4, 12 => 0x1c020181033469601c060040a4c00c601c020401402c89601c020041002d12601c0219c2500424601c0201801041f6601c4119c0600410601c02094dc090696000071040600410501c06014010400a633c07008010400b604c02018010400a601c026ac0604014601c02258060e01060800201823040ae601c9a00806238106
  | 6, 4, 13 => 0x70080604049501c06114010280c601c020189900410608007018230405c6000030086700410534c0700806005f9601c02018882f810601c0201801041f8601c02018010411c600007008060ac2a501c022580600410601c0219c0617c0a601c0201801041f7601c9a008010404360fc130080600410601c0211806004106
  | 6, 4, 14 => 0x1c5b008011300b601c0230513004106080070080602989601c02494010400b601dfc0080600410601c020041002dfb606802018010405e601c5b008010280b608007008066200a601c020b40600410601c020187604014601c02019fa0d810601c06228010400c608007008251f40160807c008060040a601c0219c10090146
  | 6, 4, 15 => 0x1c06054010400c601c060a4050040a63a0070080602814601c02018232f4bc601dc00080629010601c0201801041ff601c02004104b80b6000070080613436501c020181f0040a601c020189c00410601c060042b0280c601dfe008060040a601c020058e0400b601dfd0080600410600007018290ac0c501c0201801028686
  | 6, 5, 0 => 0x1c020959000410601c02114010400b600007008150040b501c020408c02cef601c06040141a00c601c020041002c5e601c02440062fc01600c024180608c106080030080608c5e600c020181023069601c02018010299362340700806360fe601c020040a02d5e601c02004104c00b601c0201810051bf601c5b00806050ac6
  | 6, 5, 1 => 0x1d4b008060288c601c250041002c0c601c02288010400b601d9f008010400b601c020040a02c69601c0209406004ac6080030940608c0c601c020b4060a401601c020196902869601c020184d00410601c022582500424601c9a0082500424601c961040600410601c02005440400b601c02004d80280b601d1500825004246
  | 6, 5, 2 => 0x1c020401402c43601c028080600410601c02204060040a601c02094061f401601c5b0080604014601c5b008061f810601c020180104201601d6f008010280b608003018102300c601c9a0080604049601c0201801040ea601c02004100ac0b63ac07008060040a6080070080602a00601c6d0182304069601c0201801040e76
  | 6, 5, 3 => 0x1c020182304204601c02018010407b601c020187d04014601db50086700410601c9a0080613436601c0219c0602814600007008060281455e007008060040a608007008254cc246108020187d00410601c020040a2480b6000570080600410501c010402402c0c601e030080600410601c02018100500b6000070d0010400b5
  | 6, 5, 4 => 0x1c0217c100500b601c020180102889608007009630400b601c020a4010ac0b608007018230408b601c020180102a0a601e0900806004106080070080608c00601e08008060408c601c020180104207601c9a41c0600410601c022e410230b8601c0201a0600410608007814230400b601c020a4010280b60805616402018236
  | 6, 5, 5 => 0x33c07018010400c601c023b51300410601c0219c01040d96000130086717c10501c020040a02c74601c02094060a438647c070080600410601c0d008060041063d0070080605401601c0201a0b00410601c5b008060a414600c02018a200410601c020041009043601d64008010400b60800700823130b5601c9a0088a004106
  | 6, 5, 6 => 0x1c02019900040a601c9a008100506860801a0080608c10600007018050040a500013008060040a501e0c008060040a601c3d00806004106080560080631810601c06014010400b600c06004100900c601c060041003112601c020187502814601c0201801040e5601c020192a04069608007008c60280b604c5b00806004106
  | 6, 5, 7 => 0x1c020180183410601c020182904014601c020180a0b014601c02018011680a601c020188e0041063d0070183400410601c0208c105ec0b63a007008010280b601c0201823028e361080201829004106080210680201823601c410940600410601c02258060049e601c060147d004106080070780608c10601c9a00806028146
  | 6, 5, 8 => 0x70088a04089501c0201810051e06080070b4230b00c601c02018011980a60006f0080600410501c020941009014642007008230295e601c0201823028ef601c0201a0e00410601d85018010409763d007008100500b601c0201801029c5601c060040a02c0c601c020044c04074601c020180104137601c020b406028146
  | 6, 5, 9 => 0x1c06004d80280c601c02004102b00b60800308c1002c0c601c02004a40400b601c06114010400c600007018150040c58400700806004106080020182302833601c020181005074600c0219c0104024601c06004101780c601c9a2500604014601c023f40604014601c0219c5f040436000070085f04043501c02018010420f6
  | 6, 5, 10 => 0x7008360400b501c028480600410601c06288010400c601c023700a02c69601c060040a03069601c02018100514e673407008060040a601c02128b908c1060801a0082508c246080070340608c10601d07008010400b601c060044c0400c601c020180102843601c020180104211601c02228100500b601c02019fa004106
  | 6, 5, 11 => 0x3d00721c0600410601c020187904014601c02018010282a601c2e01823004106000560080600410501c590080600424604c020182900410600007008250045a5000070080613401501c021f4010400b601c02094010e024601c0219c010280b601c020181f00410601c590080604014601c59008061f81063d007008db0408c6
  | 6, 5, 12 => 0xc5b0080600410601c02094060049e601c020940602814600007008060047b501c020180104049601c5b008290040b601c020b4060042c601c060a4010280c6080070084608c0a601c02018010ac2a601c020180117c0a600007008061e8105000070401402c0c54f4070080604014601db5008100500b601c060040a2480c6
  | 6, 5, 13 => 0x1c020182402814601c020402405068601c9a008360400b63d0070086717c106000420080600410501c0219c0622810600003008060040a501c020180104214601c0201801041a5601c020181027814601c0284c0600410601c023b40600503601c010400b2240c601c9a2642304069601c0220401040436080070082d08c4c6
  | 6, 5, 14 => 0x1c020b4010280b601dc0008060040a601c020040a0b00b601c020a4013600b601c02019df0040a61589a0080600410601c0201823029dd601c67004100900c601c9a0080613401601c020182802814601c0219c06040146000070080604014500007008061f81055e0070080600410601c9a008010280b601c02004102480b6
  | 6, 5, 15 => 0x1c020041002e16601c020b4010405e601c5b008060045a63a007018010280c601c02784010400b601c02118010400a601c02854060041060800714c0608c0a601c02018b20040a60805000c0201823601c02018010420a601c022040604068608007564010400b601c94008100500b601c020180140c0a601c020180117c326
  | 6, 6, 0 => 0x1d6f00806288106000130080600410501e0c008060041060800316402018236000070082509014501c0219c1517c10601c020041002cb5601c02018290ac0b60000700801130745080560082501823601c020188a0040a601c5b008060a42b600d6f0080600410601df30080604014601c023f4010400b601c0d01829004106
  | 6, 6, 1 => 0x719c5f0400c50805b0080608c33601e170080600410601c020182911410601c022580604014601c0201801041bd601c021180102892601c9a0080604014601c9a008061f810601c670180500410601c59008010400b601c02094060042c601c02018107dc14604c0219c0600410601c02018291f42b601d1500806040146
  | 6, 6, 2 => 0x1c020a40102c74601c061f4010400c64f407008010400b601c67018010280c608007008230905e601db5008060040a60f8130080600410601c020180a05068601c020182900497601c020b40604014601c0201801040af601c02018100b014601c02018010405a601c02018150040a601c06004102b00c600c0201829004106
  | 6, 6, 3 => 0x1c02018010419b601c020189c040146
  | 7, 0, 0 => 0x2001c020940109180001d4b008230400b608007018230040a031c2001c0201823040bc73402001c6d01823041c2001d6d0080608c0a7080070080634810029c07008062211308c10701c0201823004bd029c2001c0208c610400b700007008c1018010298d001c0201801040bc700007008230401402d82001c02018230416b7080070080608c105a9c0001c02004102300b6
  | 7, 0, 1 => 0x1c02018be08c0a1a5c2001c020408c02e1a701c022fc230041002dc07560020182900410701cf70080608c10029c2001c025c40608c0a70800700a1901823041c2001c060408c55c0c70800316c0201823091c2001d1500806004107000200080608c100cd80008007094230900c601c028602501823041c2001c0208c1002ce5733c2001c020186e041c07008060a4230040a7
  | 7, 0, 2 => 0x4f42001c02018bf361c2001c0208c1086c0b70002001c870182302980700867018010404375e02001c0201810231c0001c020180104043601daa5600201801041c2001c024b0230400b700007018013541003182001c025c80608c1070000701801040d803182001c87018230400b7080070089601801041c2001c9a008c60400b734007008063a4232f5c0716c02018b9004107
  | 7, 0, 3 => 0x80070b40608c10031c003d007008b90408c608007018230402c031c0001c023701002c696080070093408c1002dc07008063701037c697080070082d01801041c2001c02040bd2300b700007018010400c1a580001c02018b90040a60800700806004100b1c072694b008060d8107001cd01c020180104180001c020190b08c10608007008c109423091c2001d7a0080608c107
  | 7, 0, 4 => 0x1c0208c100280b1a5cf408007008060288c7340070090601823041c2001c02018bf0408c734007008060408c1a5c07008c10180135410700007008670041002d807008060a40104014708007008231680a02dc070080608c01041577080030082501823041cf4080070080631810701c023040600410361c2001c025f4230400b701c0208c010400b225d783d007008b908c107
  | 7, 0, 5 => 0x80070082335410395c2001d800080608c10708007008065a423041cd0080070080608c0a733c2001c0201823041c070086708c0104024701cc1018230400c1a5cf401c022e4bf08c10708007008f808c10395ceb01c020182304146701c0230406004101a5ceb01c02018230400a733cd001c0201801041c07008231301002c69701c02018230040a7e5c072680201823040e37
  | 7, 0, 6 => 0x3400700825018232f5c2001c0201a1c0408c708007008060408c25dc2001c062f8230280c701c9a0080608c103bdc07008063a4230406970002001c020181030d82001c02018232f4bc7080070183444c23041c2001c024400608c107080030080645023041c2001c02018233180a708007008062f801029cf401c024680608c1070000700806004100a9820604030080608c107
  | 7, 0, 7 => 0x7018290041003180001c020180104184601c5b0090601823041c0001c02018fb040696080070080608c2425dc0716c020181023069701c0219c060045f041c0001c020180117c1064c8070080608c10231d3d01c020188808c1070800700a1d01823041c0001d85008060040a608007560020180a231cee01c020940600410701d6f008c101801041cf43a00700806004107
  | 7, 0, 8 => 0x3a0070080608c01029c2001c02004100280b7080076180201823041c070083a01823040cb73402001c060408c031c0716c020182309069701c024180608c1002dc0001c0219c013541063402001c0201810051c0001c02018c60406960000721c0608c0104182001c9a0086708c10701c02018102300b1a5cf408007008063c01073400700806040bd231c2001c020408c02c747
  | 7, 0, 9 => 0x80070082544c23041cee01c020180104024708007008061b810029c2001cc1018010400c73ac070080636c10231c2001c231301002c0c70800716c0201823131c2001c02304bf354107000070090601823029807008c101801040bd70800741c0201823029c2001c020044c0400b700007008250181005182001c0261c0608c1070800708c100280b031c0001c020180a230696
  | 7, 0, 10 => 0x8007018e908c10031c07008062fc23028697080070080664010231c07269070182304069701c02094062fc01041c2001e1e008230400b708007008010402b02dc2001c02018e900410747cee01c0201801041c2001c02018233c00a74f42001c5301823041cf401c02018230401470000700825018010918070080608da90411270800700823040fe02dc07008c101829004107
  | 7, 0, 11 => 0x80070080608c0a579c0001c9a008010400b60800716c0201810051c0001c02018100901463a02001c020408c02dc2001c590080608cd9708007008be08c1002dc2001c0201810050ac7080070080608d91041c2001c0201810230f673b82001c0201801029c0000003008060041050002001c02368108698004c8070080608c106340070080608c01041cf401d4b0080608c107
  | 7, 0, 12 => 0x1c02018b90a401041c2001c060408c02c0c700007008063c0101a580001c0201823041dd64f42001c060d023041c2001c5b0080600424733c2001c0209423091c2001cf7008230400b708007008060401402dc2001c0288006348107080070080608c10179c0001c020188808c1060800787c020408c02dc070080608c010288c708007008060405a231c07008060a4d2004107
  | 7, 0, 13 => 0x5842001c0208c1002dc07008c1018230411773d00700806370101a5cd001c02018010400a70002001c060288c03180001dc0008060041060002001c020180a05180001c02884230400b60002001c020181508d807008062fc0104024708007008ed0193f041d94080070080608c10701c020191408c101a5c000800700806370106080070093901823041c0001c02019df004106
  | 7, 0, 14 => 0x70091a0180104191f01c020182304069701c0201823004102b1c07008c1418060408c73d02001c6c01823041cf401c0219c0600410708007008f801823029c0001e2300806004106080070080608e22041c0001c0201801041036000f401c020180104180001c0219c2317c1063ac070080608c1055dcd001c024d00608cbd70002001c87018d204182000c0201823004107
  | 7, 0, 15 => 0x80070080628823041c0001c020198208c10601c9a008060045f041cd001c02018010402b70002001c02018103d982001c02018da08c0a70800767c0201823041c2001c02304060288c708007018bf08c0a031c2001cc40080608c1070002001c5208c1002d82001c59008065c010708007008062fc01029c0042007008060041063ac070080608c10415cf401c02018b91b8107
  | 7, 1, 0 => 0x5842001c0201988041c0726802018c604069701c062fc880d023041c2001c020182304131700007008060040a4c1807008061f42300410701c0219c0608c01029ceb08007008230400b70800726802018bf361c003a007018010400c6000070080608c3604180700806004101a51276842001c0201823041c070080608c1039469701c02018dc08c0a1a5c2001c023780608c0a7
  | 7, 1, 1 => 0xd301c02018237e580700806004100280b700007008060041078d82001c06450230400c78942001c0201823041cd001cf70080608c10700007008060041089182001c020191400410708007009a401823041c07008064b02304069701c5b0080600544041c2001c0201810230cd701c5b0080600410029c2001d6f0080608c0a701d580086701801041da2080070080608c107
  | 7, 1, 2 => 0x1c02018236a40a1a5c0048807008060408c60800700823040c302dc2001c0289c0608c0a74c807008060408c55dc2001c02018db0408c7080070080608c0a249d1f08007008060041070008d01c020182304182001c02018b90288c7080074740201801041c0001c020188a0041068982001c0201823029c07009340182304069700007008061140102982001c02018c6040d97
  | 7, 1, 3 => 0x80070080600410395cf43ac07008060408c70800716c02018d2041c2001c02094230905e70002001c023041063d807008230045f0400b70000752c02018010418070082501823040ef7080076980201823041c0700806004100ac0b70000001c02018290ad40001c0608c100500c608007008c1018f0041c0700867018010401475e02001c0208c1002dc0716c02018010402b7
  | 7, 1, 4 => 0x80070082508d3f091c07008c1018010408c7080076a80201823029cf408007008230280b701c062fc2300410031c070080608c101a4b8708007008063481002dd01080070080608c0a73d02001c020190f041c2001c022fc233600b734007008230400b1a5c0716c020182908c01701c9a0080622023041c0001c02018010ac0a60800701823040e5031c2001c020182908c0a7
  | 7, 1, 5 => 0x3ac070080608c0a231cf401c9a00806004107080078a00201823029d0808007008230280b701cf70080608c1002dc2001c064b0230400c700007008060540104180008007008063480a608007008064b001041c07008de01823004107080070082501829005c2001c9a0080637010701c023040608c10051cd03ac070080608c1070002001c02018103358070080636823004107
  | 7, 1, 6 => 0x1c02018010400a1a5c0008007008065c01060000719c060041003182001c020191308c0a708007008060a410051c2001c0208c1002c97708007008230400b225c0001c0637010030696080074d00608c10031c0001db500806004106000073dc020182302980001c020181005068601c0201823040243bdc2001c0201823041af701c020180135410029c2001d85008060288c7
  | 7, 1, 7 => 0x1c0201823040fe1a5cee080030080608c107000070080608c103018eb01c5b0080608c107080070086708c10091c0726802018230040a7080070080608c0a3bdc2001c0201823029b7701c9a0080608c36041c0716c0208c1002c697584d001c02018232f5c2001db5018230414e701c0608c100280c1a5db408007008230400b7080075600208c0a02dc070080608c108a4697
  | 7, 1, 8 => 0x700806320010418003ac070080608c0a601c020b40608c01029cd008007008061b810701c02018230040a0b1c0700a18018bf08c10700007008230280b1a580001c02094010400b63ac070080608c1002dc07878020182304069701d6f0080600410029c2001c02094060908c73402001c230400b031c2001c0201801040b870002000c020940608d8d001c0208c102f40b7
  | 7, 1, 9 => 0x1c020190b08c10091c07268020180104014700007008063480104182001c9a008102300b701c020942300410091c003400721c06004106080071640201823029c07008064510b08c10701c02018010400a249c2001c0219c0617c1070002000c02018102318076a802018230041073d007008230041002dcf408007008064cc10701c02018be08c101a5c2001c02018230294e7
  | 7, 1, 10 => 0x800700806004103f9c2001c0201801040687584070080608c101a5c2001c0201810231217080070080604120231c2001c5b008010400b708003008062fc23041c07008060a4010400a700007008010402402d80700867018b900410700007008060041036582001c06004100280c701c9a52c0201801041c00080070086735410642007008230041002dc2001c020940608d037
  | 7, 1, 11 => 0x80077180201823041c070080608d8402869708007008230400b715c2001e1e008060041077102001c0201823029c0001c0201801040ec601c0208cd50400b1a5c0034007008062f48c60800701823040fe031c075600208c010400b7080070080608c1070dc2001c0201823029c27080070080608c0a705c2001c020181040c8c701c023f40608c01041c07008250180117c107
  | 7, 1, 12 => 0x1c023050608c1002dc2001c02018be004107000070088101810051807008da08c1002c6970002001c6d018230418000800708c0a02c0c64202001c0201810231c0001c940080600410601c0201829004100add3d080070080608c0a7000ee01c020181005182001c02018fb08c1070000700806004102f18070080608c010407470002001c020040a02d82001db5008230280b7
  | 7, 1, 13 => 0x1c0208c010401402dc2001c020180a4c08c700007008060401430d82001c4b0080608c107080070080608dc9041cee01c02018bf004107080072680201970041cf408007008063cc10708007008010400b579c2001c0201829348107000070080608da94498d001c02018bf08cbd7080070182901401041c2001c062f8230400c701c02228230041002dc2001c020192a0414e7
  | 7, 1, 14 => 0x8007008060045f029c2001c0208c103240b7080070080608c0a32dc2001d850080608c2c7080070080631810029cd001c5b0080600410701daa3dc0201823041dcb080070080608c0a701c0208c1002e1a1a5c0716402018230041073402001c02018108a9c070080600410029f9701c020182300410539c07008060408c1a4cb700007614020180104182001c230400b5780c7
  | 7, 1, 15 => 0x8007008c13541040dcf408007008c135410701c0219d0601823041c2001c020180a23146701c020940622023041c2001c02019690406970000700906018230418d001c02018010400b70800708cd50400b031c2001c02018fc040bc701c02018bf22023029c2001c23040d802c0c708007008013541002dc0001c02018bf04014601c023f406004100adc2001c02004103600b7
  | 7, 2, 0 => 0x700910018010418076d40208c010400b73402001c02018104c5c2001cda08c1002c0c7584078a00201823041c0001c02018c60d81060800708c1002c0c1a5c2001c022e4230280b733c2001c6c01823041c2001c0209406370107000d001c020180102982001c020041002c697000cf01c02018010419cd08007008230400b701c0208c102f40b1a5c2001c02018be040fe7
  | 7, 2, 1 => 0x1c9a0080600410365ce801c02018010400a701c5b00806004a4041c0726802018b90041077442001c0201823041c070b8020182304069701c02018230422b1a5c07560f7008230400b77382001c0201823041c0000c02018010402460000708c010400b03180001c02018010411263d0070082501801041d3d01c020182300410701c02018dc04069449c2001c0219c0608c0a7
  | 7, 2, 2 => 0x1c020940608c01029c0001c9a0086700410601c02304230041002dc2001e2c008230400b7080070080637010091cd0080070082508c24701c5b008060041002dc076305b0080608c1073b90101c0201823041c2001c020041002e1a701c020188808c10091c07008670186e00410708007008c108cd5029c2001d6f008010400b700007008061b8010418070082546806004107
  | 7, 2, 3 => 0x800700801040bd02dc070080608c01040cb7080076140208c0a02dcd001c02018013541075e02001c0608c10031c075600201823028697080070080622023029c2001c0219c060401473d0070080600410091c0001c0249406004106340070080600410361c2001c028b40608c1070000716c020180102980008007008060401465e02001c0201801041c2001db5008060408c7
  | 7, 2, 4 => 0x8007094060d023041c07008060041023146701c020182300410279c2001c5b008060a42373400700806004101a5c070080608c1002814700007008062201036182001c0208c106100b7000f401cb908c1003182001c020a4010400b708007018bf0d023029c07008230400b1a4ef7000f401c022e40104182001c02018104b48c700007008060040a02d91f3d00700806004107
  | 7, 2, 5 => 0x1c020940600410051c2001c02094102300b70002001c020b4230b1807008060041002d5e701c020182300424029c2001c023780608c1073d02001c0608c0a031c0001c02018010412e608007008c101810231dd7080070080608c0a73d02001c0201801029cd001c0608c100306970002001c020192a04182001c020195c0408c7080077580201823041c2001c0201823041d57
  | 7, 2, 6 => 0x7008064e80104182001c060d0230402473402001c8701810231c07268024180608c10708007008060041025dc078bc02018bf08c107000070080600410179807268020181023069701c5b0080600410361c2001c020940608cd97080070080660823029cd001d6f00806004107080070080608c10769c0001c0201801041306080078b80208c1002dc2001c5b0082508c247
  | 7, 2, 7 => 0x1c020180104024051c2001c02018bf360fe700007008060054404182001c02040242300b70000700806004d802982001c02018103648c70002000c0208c1002d80716c020180104069701c02018dc0400a1a5c2001d150080608c0a700007008061140104182001c020180a2315770000001c020181500542001d58008060040a701c0201801040d802dc0001c0201810230ef6
  | 7, 2, 8 => 0x8007008063f023041c2001c02184102300b708007008230400b779c0001c0201801028696080071640264023041cd001c020182900410701c02018bf08c103bdcd001c0608c102f40c70002001c020194704182001c230400b1d00c701c02018010400b1a5cd001c0201801040bd700007008060044c04180001c020180104146608007008010400b1d1c0700867018010400a7
  | 7, 2, 9 => 0x800788c0208c1002dc2001c0208c1040c0b73d02001c0208c1002dc075bc02018010400b73d00700806004102e1c2001c020408c02ce574042001c0201823041c0700867018010402b70000700806004100ad8078c0f70080608c10708007008060040a051c2001c02094065c010701c062fc3408c01041c0001c25018010400c600007008062880104182001c020182908c107
  | 7, 2, 10 => 0x1c060d0010414cf08007008064cc107080076140201810231c2001c028c40608c107080071942501823041c003b807008010400b6080070091a08c1002dc07008230408c02c697000075bc020180102982001c9a00806040147080070080664001041c00080070180500410601c022dc0608c101a5c2001c02864060408c7000d001c0208cbd02d8000801300806004106
  | 7, 2, 11 => 0x1c0208c1002c6932dc0000007008100500b508007008fd01823041c2001c0208c0a4c00b708007018230405a031c2001c9a008064a810700007008060040a24980716c020182900410701c020188808c103f9ce80800708c1002c0c7080070080600410169c0001c06004100900c63a02001c020041002dc2001c0209423090697080070080608c1038dc2001c02019e108c107
  | 7, 2, 12 => 0x1c023050601801041c0700825018b90041073ac07008060408c519c07008060a47d00410708007008230400b78dc0001c02018290040a63402001c02018c6041c0008007018010280c608007008060a4100adc2001e320080608c0a74202001c0208c10579c2001c0208c0a02c5e701daa16c0201801041c07008060a4010400b701c023780600410361c2001c060041002c0c7
  | 7, 2, 13 => 0x8007008068cc23029c2001c02304060040a7080030080604024231c2001c0201810231127080070080608c102d5c2001c0208c4c0280b708007008230401402dc2001c02004102300b7080073100608c10231c2001c0208c1002d40701c0201823040df1a5c0730506018230400c700007008bf0041002d8cf08007008060408c708007009e401823041c07008062e423028697
  | 7, 2, 14 => 0x8007008062fc1030dce8340070080600410700007008010400b22580001d640080600410608007008062fc2340dc0001c020185f0401460002001c02019630418f401c02440b908c10701c0201823028692f1c070083a08c1002c6970800752c0208c1002dc2001c0201a3408c10701c9a0080600410029cd001c024680608c10700007008060a4010ad8cf3d007008b908c107
  | 7, 2, 15 => 0x700867004100918d008007008063c010708007008063181002dc07008062fc0117c10708007310060408c519c2001c060d023040fe70800716c020180a231c0726802018010402b73d02000c0201823041c2001c020180104043701c02018be08c01029c00074070080608c10601c02018010400a0b1c07008060a401040d8701c02018010400b1d1d01080070082508c247
  | 7, 3, 0 => 0x80070080679c23041c071645b008060041070002001cc40182304180001d6d0080600410608007018b908c0a031c0008007008063180a64f4d001c0201801041c2001d520080608c0a708007008dc0400b1a5c07008060041005068701c0201829004101a5c2001c020180a2300b708007008062e401029c2001c0201823041c270002001c023541039580008007008065a4106
  | 7, 3, 1 => 0x800700806004100a9ccf01c02094060041073d0d001c02018232f5c2001c02019910408c701d6f008060a401041c2001c0208c1002de973a00716c0201801041c07009060940608c107340070080608c10051c2001c023b4060408c7340070080600410231c07008250181023069701c022dc0608c103bdc2001c020418f2300b74f42001c0201823041c2001c0219c010400b7
  | 7, 3, 2 => 0x8007008063cc23041c2001c02018230905e701c02018100908c1a5c2001d85008060040a7080070080608deb041c07008063a423004107000070080608c105ed8003a007008060040a608007008060408c179c2001c020940608c0a701cc10182300410031c0001c02018880408c6080070082351c1002dce801c02018010400b73b8f401c0201801041cd001d4b0080608c107
  | 7, 3, 3 => 0x340070086701801041c0004c020180117c106000d001c02018010418d001c02018dc04069700007008230400b3bd82001c0201823040d67080070080613010231c2001c590082508c24708007008233481002dc2001c060a4010400c73402001c8708c1002dc003d007008060401465e0f401c0201801041c2001c02018d80288c708007008f80180a231c070090601823040247
  | 7, 3, 4 => 0x80070080608c61029c2001c02094060042473ac2001c020408c02dc070090601823040e57080070080608c107bdd1f080070080608c0a7080070086701823041cf401c02018bf00410708007094060408c031c2001c024180608c0a73a02001c0209423091c2001c02094060401470800700823040d902dc2001c020180a2306973d007008b908c10029cd0080071b00608c107
  | 7, 3, 5 => 0x700806004102b182001c02018100901470002000c0608c1003182001c9a008063180a70002001c060d01023180001c02018012901060000001c0219c5f041407008062fc230040a70002000c020180104182001c0201823028e570800714c062fc23041cee08007008102300b7420070080608c101a5c0001c0241806354106080070940608c24031c2001c0201810231317
  | 7, 3, 6 => 0x1c0219c060041002dc0700825018010405e7080076140208c1002dcf401c02018b90408c701c02018dc0400b1a5cd008007008063f0107080070080608c107c9c0034c07008060040a60000741c020180104180716c0219c0600410708007008064b023029c070080608c0a4c069701d58008062fc01041c2001c06040242300c708007268020041002dc0716c02018dc040697
  | 7, 3, 7 => 0x1c020940600410029c2001c0608c1040c0c7000d001c02018012f5800080070080604131600007008061f4010419d7080070080608c10708007008060041040dcf4080070080600410701c020191408c01041c0001c0219c060040a60800716c02018230b1c0000007008060d8105080077000201801041c0001c02018dc02869608007008065f023029c2001c02018bd0288c7
  | 7, 3, 8 => 0x80070182302930031cee01c023040600410708007008230400b449c2001c020182304236734007008c1018232f5ce801c020182900410701c0209406004100adcd008007008230280b733c2001c0208c1002dd0808007018230400c7080078d40201823029c0001c02018010415e6000d001c02018236118d03ac07008060408c7000d001c0608cbd031807008062fc01040147
  | 7, 3, 9 => 0x1c02018a200410091c2001c020188a00410701cf70082501823041c0001c5b008060a4016080070080611401029cd3080070080608df9701c020192c08c01041c0001c020045f0400b6080070089601823041c070086701801040d8708007008231b81002dc0001c023e00600410601c0608c100306932dc0000007018100500c5340072680201801041c000800700806658106
  | 7, 3, 10 => 0x800716c0208c4c02dc0008007008060a42b608007008c144c23041c2001c02018c60414e7080070092508c1002dc07878024180608c10708007008230400b7edc2006802018230405e70800716c0208c0a02dc07009340182300410700007008de0180104192208007008060408c701c0219c06004101a5c0001c020180104069600007018bf004100318f401c0201823040ef7
  | 7, 3, 11 => 0x3a02001c020180a231c0001c9a008060d8106080070080605401041cd001c0208c010400b708007008060a410361c2001c0208c104b80b70002001c870181023180726802018010400b701cf70080608c10091c075bc0219c0600410708007008060042b029c07008c1018bf004107080070080608c0a63dc2001c5900806318107080077f40201823041c2001c0201823028fe7
  | 7, 3, 12 => 0x7008060a40136182001c0201810231c3708007008230400b179c2001c87018bf08c1073400721c0608c101a5c2001db5008060041070800700806040141a1c0001c02220230400b60800700910018bf08dc2001c0208c0a02d5e708007008230413002dc2001e1f008060288c700007008062e41005180001c9a008060040a600007008060041024982001e370080608c107
  | 7, 3, 13 => 0x70b80608c101a582001c0208d440400b708007008233600a02dc0001daa00806004106000f401c020041002d82001d150082508c2470800700a3801823041c0001c94008060401460010101c020180104182001c02018010412d7080070082564023041c0001c020b4060040a601c0219c060a401041c0008007008dc0400b60800719c0600410031c0001c02018010282c6
  | 7, 3, 14 => 0x4f4e801c0201801041ccf340070080608cbd708007094230400b031c070080608c101a4bc70800767c0208c1002dcd001c02018e900410708007008230280b1a5c2001c02094010400b701c0201823004103f9c072680201801040d87080070080608da92f1c0042007008010400b608007008c101801041c0001c0209401040246080072680209423091c2001c0201a343c0107
  | 7, 3, 15 => 0x5e0070090601823041c0001c0608c10030ef60000700906018102318f401c020180117c1070000700806004101d180001c0201801040ef601c02018be08c01041cd001c8701823040bd73402001c023481002dc2001c0201810231cc700007008fd018010418072680201801040697000070080644c010418f40800700806040c3708007008230402b02dceb080070080608c0a7
  | 7, 4, 0 => 0x7008060041053980001c02004100500b6584070080608c01041c000800700806041ba65e02001c0201823029c2001e390080608c107074070080608c10395c0001c02228010400b63d00716c022e423041c00080570080608c1060800708c100900b031c2001e030080608c1070002001c3408c1002d82001c02004100900b7080070080600410365c2001c028080608c107
  | 7, 4, 1 => 0x80076140201801041c2001c02018dc8e8107080070080608c0a829c07008960182900410701c9a008060a401041ce801c0219c0600410701c02368230041002dc070091001823040697080072690701823041c076000201823040697340070080608c0a1a5c2001c0201a0608c1070000716402018010418003d007008b908c0a601c0208c013541002dc070080608c102f4bc7
  | 7, 4, 2 => 0x8007008ed44c23041ccf080070080600410701c02094060041002dd61080070080634810708007008230280b1d1c2001d1d0080608c10701c5b0082501801041cf408007008063701070000001c010400b0314004f40700806004106000076d4020041002d80001c0230506354106001c401c02018010418f401c020188808c10701e1e3dc0201823041c2001c0208e3b0400b7
  | 7, 4, 3 => 0x7008060041033182001c0201a3e08c10701c028f50601823041c07008062fc23004107080030182304024031c2001c0608c10031127080030080600410091c2001c230041002c0c7080070080608c10395c2001d6d008230400b7000070082501801029807008060540117c1070800700a3c01823041cee01c02018010400a733c2001c0608c10031c07008062fc88040d87
  | 7, 4, 4 => 0x700806370101a580001c02018010900a601c9a0080600410539c2001c9a0086700410701c0219c0600410279c0001c02018010409e6000d301c020180104182001c9a00806041ba700007008060400a05182001c020199008c0a708007268020180a231c0001c060045f0400c608007008250182908dc2001c0219c06354107080078300201823029c0716c0201801040247
  | 7, 4, 5 => 0x1c0201823041461a5cf408007008102300b708007018230280b031c2001c0208c4c04074700007008060402b05182001c02018010280b701c020940600410361c2001c020b4060288c708007008060a410231c0001ce10080600410608007008060282c231cf4080070183408c10701c592680201801041ce808007008230280b700007008b90041002d82001c5b008060040a7
  | 7, 4, 6 => 0x1d6f0082501801041c2001c02018010405e7000070188808c1003182001c0208dc90400b708007008062fcd2041cd001c02018d2040697340070182300410031c07008c14180608c0a708007008ed01801041c07008250180104069701c0201823040ef449c2001c02094100908c7080076140608c1025dc2001c0201823029c573d0070080600410051ce801c9a00806004107
  | 7, 4, 7 => 0x8007008060044c041c07008c10188808c10708007008067e823041c2001c0608cd80280c7000f401c060041003182001c02018013540a700007008670045f04180700806004100906978402001c0201823041c0008007018dc0400c6080070080611401041c00080070080605401608007008060408c1d1c0008007008060a4d8608007018230405e031c2001d58008102300b7
  | 7, 4, 8 => 0x1c02094060a401041c2001c0608c0a030697080070940600410031c2001c02018a200410708007008060408c539c075bc02018010402477342001c0201823029c2001c0230406370107000070083a08c1032d8d308007008230280b73d00700806004104b5c0001c02418230400b60800741c0208c1002dc2001c0608c4c0400c700007008102300b1a582001c0608c105180c7
  | 7, 4, 9 => 0x3ac07008062fc23041c00080070082508c5a63402001c0634810031c0001d15008060041060000001c0209401091407560f70080608c0a701c022fc230400b1a5c0001c02018010408f6080071640201810231c07008064b0013541073d007008c101801041c2001c028480608c1070002001c020190f0418074756f0080600410700007008060047504180001c02018010d8106
  | 7, 4, 10 => 0x8007008060040a249d6134007008060041073d02001c8701823041c07008060a401040247080070180104024031c0008007018230405c601c022586701801041c0001c02018dc040ef60800716c0201988041c0001c022580600410601c9a0086701801041c2001c060a40508c10700020158020182304182001c590080608c247080075bc0201801029c0726802018dc040697
  | 7, 4, 11 => 0x80070082d018230b1c070080608c0a1a4ef708007008f808c1002dc2001c020182317c0a70800700806004bd029cf401c062e4230400c7000070180104014031800080070408c02c0c64f42001c0201810231d0101c0201801040247000070082d0180104182001db5008102300b7080070082508c01091c0001c02018010402c6000d001c87018232f58070080608c10028ef7
  | 7, 4, 12 => 0x8007008060040a7e5c00080030080608c0a63a0070082501801041c2001c02018c60402470800700a1301823041c2001c023b40608d03708007008060041055dc0001c0201801041386080075bc0208c1002dc0716402094060041070800316c0201823041c0008007008064cc106000070080608cbd2f182001c02094060288c708007008c10408c02dc2001c0209406318107
  | 7, 4, 13 => 0x80562680201823041c0700906018230410373d0070090601823041cd001c5b0080608cbd73d007008060408c1a5c0001c020044c0400b6080078fc0201823041c2001c0219c060408c75e02001c0201823041c0001c02004100280b6080072680208c0a02dc2001c9a0080643c10708007008066441030dd1f080070080631810701c9a0080600436041c2001c02018240288c7
  | 7, 4, 14 => 0x7008062fc88361807008c101823040c074042001c0208c1002dce801c02018010402470800712c0608c103f9cee01c02018010400b700007008010402b02d82001c020b4230280b733cf401c0201801041c2001c020a4230400b7340070080608cbd02dc2001c0208c0a0b00b701c02018fb08c101a5cd001c02018bf004107080070080677c23029c0001d4b00806318106
  | 7, 4, 15 => 0x8007008062fd44041c2000c02018230406970000716c02018010918e808007018230280c7000073dc0208c1002d80001c02018100500b608007009e108c1002dc07008060045f0400a70000716c02018100518000800721c060041060000700806040142b180001c02018150045f6080070080608c10829c003b807008060040a6080070091a01823029c2001c020181030d467
  | 7, 5, 0 => 0x2001c020942423182001c020182302814701c5b008060041025dc2001c02018010288c747c0752c0201823041c00080070082313074601c0219c2501801041c0700825018dc040697080070080608c0a78dc07008c1018b900410701c023b40622023041cd301c02018230286973b82001c0209423091c000000700806028145080070082d08c10179c2001c5b0080608c5a7
  | 7, 5, 1 => 0x1c0219c0600410091cf401c9a008b908c10708007008067e8c6041c072694b0080631810701c02018dc040241a5c2001c028f40608c107420070080608c01041d0801c0201823040b87080071640208c1002dc0001c02018103601460002004c020182304182001e0c0080608c10701c02018010400b225c2001d15008060408c7080070080608c10901c2001c0208c1002cb57
  | 7, 5, 2 => 0x80073b4060d023041c2001db50080608c0a70000700806004610418f401c02018010400a701c02018bf004d5041c0001d06018230400c60000700806004105a18074740219c060041070000700806004100a180047c0700806004106080070082d01810231c0001c060408c03069600007474020180104182001c02018100b08c70000700806040141a582001c02018d5040e57
  | 7, 5, 3 => 0x1c02018230400b3bdc0001c0201829040146080070183408c10029c0001c02018010e010601c5b0080608c103bdc2001c02094230280b700020068020182304180001c02094060a40160800700823040ba02dcf401c02018010402b701c023780608c101a5cd008007018230402f74f42001c0208c1002dc0001c0201801040e56000075bc020181005180716c0201990004107
  | 7, 5, 4 => 0x1daa0080608c101a5ce8080030080608c10708007008063a410231c074540201801040247404070080608c101a5c2001c0219c230400b747c2001c020190f041c2001c0208c240280b708007304060408c031c0001c0201823028ef648807008060408c519c070080600410028147080070080608c1010dc070089609406004107080070080608c10335c072680209406004107
  | 7, 5, 5 => 0x80070182908c10031c2001c0608c0a0b00c73400721c0608c01041c0001c02018010406860002001c020181062580001c5b008010400b60002001c020198804180001c06004100280c6080070082304024179c000800316c02018236080070080608c100a9d0801c0208c1002c69747c072680201801041c074749a0080600410700007008670185f0418072680201801040247
  | 7, 5, 6 => 0x3d007008252e423041c2001c020182304109733c2001c0201823029c0001c020180104193600007008010400b579807008060408c1a51270000701829014010418003a007008060401465e0e801c0201801041c2001c2508c100900c73d02001c230400b031c2001c5b0080608d037080070080640823029c0001c06004100ac0c60000001c020040a02d42001c2d018230280c7
  | 7, 5, 7 => 0x4a42001c0201823041c003ac0700806004106080070082d08c1002dc2001dc00080608c10747cf401c022e423041c2001c0608c101d00c7080070080608c0a461c0001c02004103600b600007008060045f02982001c0201823041167080074540208c1002dc2001c020408c55c0b708007560020041002dc2001c0208c010280b74342001c0201823041c0716c020180117c107
  | 7, 5, 8 => 0x1c022e4230400b1a5c0700825018010402474f42001c0608c10031c0001c020a4010400b63d007008060041002dc2001c02018231305e734c070080608c101a5c2001c02018230285e701c02018100288c1a5cf401c5b0080600410700007008670181005180000007008060401450017801c02018010418077005b0080600410700007008810180104180001d6f008010400b6
  | 7, 5, 9 => 0x1c0201801040142b1c2001c020181508c10701c02018290045f041c07008062fc8800410708007008060041032dc0001c02018010409760814d00c0201823041c0001c0201801040896080070940608c0a031c0001c020198208c0a601c0201829004100a9c2000c9a0080608c107080034540201823041c2001c02018231300a708007008c135410395c00080030082508c246
  | 7, 5, 10 => 0x700806640010418077016f008060041070000001c060140104142001c02018235701070000004c02018010414f401c02018b908c0a700007008060040a05180001c02018750401460800719c0608c10031c2001c5b008230900b701c020940600438041c0700806004100500b708007018230900a031c0001c020041002c74601c5b0080600410051c20068020940608c107
  | 7, 5, 11 => 0x1c060040a031407700020182900410700007008060a4100ad80008007008230905e600007008060041071580001c060041002c0c60000700806004101698003a007008010400b6080070082508c1002dc0001c9a00806040146
  | 8, 0, 0 => 0xd0080070080608c0a7000cf080070080608c1073402001c02018230400b80002001c02018bf0408c73402001c5b0080608c10808007268023040608c1080000000007008010400b5080070080608c10029f980002001d850080608c1073b82001c02018bf08c1080002001c0201810230c370002001c9a008060041070002001c0201823040bc7000ee08007008060408c70002001c0201823040ec7000eb08007008060408c7
  | 8, 0, 1 => 0x3402001c0201823040d880002001c5b0080608c0a70800716c02018230400b80000008007008062fcd860000001c020180117c1060002001c02018231b810708007008254680608c108080072680201823040d983a02001c02018230400a80800726802018b908c1080002000c02018230402470002001c02018230411273d02001c020940608c1080002001c0208c010400b7000000800700806040c360002001c024400608c107
  | 8, 0, 2 => 0x2001c0201823041307080075600201823040248080070080608c1002d5e8000d001c02018230041070000700825018230406970002001c02018230412e7080070080608c102314683402001c0201823040698080070080608c100288c8000f408007008b908c1070002001c02018230280b747cf4080070080608c1083402001c020182335410808007560020940608c1083d02001c02018230402480002001c024940608c107
  | 8, 0, 3 => 0x2001c02018230414670002001c02018233540a70002001c02018235101070002001c02018230414270002001c02018233600a7000003d007008060041060800716c02018230406980002001c02018234fc107000070080608c10090697080070080608c103600b80002001c020193a08c1070000008007008063701060800716c02018233541080002001c02018230405e70800716c0201823040d880000001c020188808c106
  | 8, 0, 4 => 0x2001c0201801040247000ee08007008230400b70000001d5800806004106000d008007008063481073d02001c02018230041083d02001c0201823040b880000001c02018230040a60002001c02018230402b70002001c25018230400c70002001c0201823028697000070080608c010400b70002001c0209406004107080070080608c1002c6983402001c0201823040bd80000716c02018230041070002001c0201823130107
  | 8, 0, 5 => 0x75bc02018230041070800726802018230400a8000070080608c010406970002001c022fc230400b708007008c14180608c1080800700825018b908c1080800716e280080608c108000070080608c01354107000070080608c01040d87080076a85b0080608c10808007008de01823040d88000f401c02018b908c1070000001c0201801040146080070080608c102315780000008007008102300b60002001c0608c100900c7
  | 8, 0, 6 => 0x3b8f4080070080608c10833c2001c020940608c1083a02001c5b0080608c1083402001c02018230408c800007008060a4230041070002001c0608c010400c7080071645b0080608c1080002001d6d0080608c107000070080608c01040bd74f4d0080070080608c1080002001c0201823029f97080070080608c100282c8080070080608c1002c74808007879580080608c1080000000007018010400c53a0d0080070080608c108
  | 8, 0, 7 => 0x800700825018230405e8000d3080070080608c0a70000001c024180608c1060002001d070080608c1070000001c0201810230696000e801c02018230041070800756002018bf08c1080002001d58008060408c73d02001c02018bf08c1080002001c02018233181075e0f4080070080608c108000f408007008060408c7000e8080070080608c0a70000001c02018b90041060002001c02018230417573a02001c02018230400b8
  | 8, 0, 8 => 0x2001c02018da08c1070002001c02304060408c70002001c062fc230400c70800726802018233181080002001c023e00608c1070000008007018102300c63402001c9a0080608c1083b82001c023040608c108000000800700806040146000070080608c010408c70002001c02018230415e7000ee08007008060041070800700825018230400a8000d0080070080608cbd700007008062fc230406970002001c02018233c0107
  | 8, 0, 9 => 0x2001daa0080608c107000f408007008230400b700101080070080608c1070000001c02018010402b60002001c020b40608c0a70002001c020182908c1070002001c02018230282c7000070080608da90406970000001c02018010400a60002001c9a0080608c0a70002001c02018b90408c70800726802018230400b808007008c1018bf08c1080002001d6f0080608c1070000700867018230041070002001c023780608c107
  | 8, 0, 10 => 0x1c4080070080608c1073402001c020940608c1080002001c590080608c1070002001c02018230414e70002001c02018230407470002001c0201823040ef70800726802018230406980002001c020191308c1074f4e8080070080608c1080000001cf70080608c1063402001c02018e908c108000eb01c02018230408c7080072680201823040d880010808007008230400b70002001c0209423040247080070080608c010400a8
  | 8, 0, 11 => 0x2001c0201810231467000d3080070080608c1070002001c02018100288c70002001c020180117c1070800716c02018230402480002001c0201823040cc708007008ed018bf08c1080002001c020940608c0a73b82001c02018230400a80800700825018230400b80800716c020940608c108000000800708c1002c0c60013d080070080608c1073402001c02018230402480000008007008010400b60002001db5008230400b7
  | 8, 0, 12 => 0x7008060040a50002001c062fc3408c1070000001c02018010400b60002001c020188808c1070000001c5b008060041063402001c02018230041080800700825018230406983a02001c9a0080608c108080070082501823040d8808007008062fc230400a80002001c0219c0608c107080071649a0080608c1080002001c022e4230400b70002001c02018230900a70000034007008060041060800726802018230414e8
  | 8, 0, 13 => 0x584d0080070080608c1080000001c02018010406960000001c0201801040d860002001d150080608c1070002001c02018102315770002001d580080600410700000080070082508c2460002001c02018230040a708007008064b0233541083d02001c023040608c108080070080608c010400b83d02001c02018230412d80800716c0201823004108000f408007018230400c7000f40800700806004107080070080608c10090698
  | 8, 0, 14 => 0x8007008060a4230041083402001c02018bf08c1080002001c02304060041070002001c0208c4c0400b70002001c0208c100280b700007008062e4230406973a02001c020940608c1080000001c02018290041060000008007018010400c608007164020940608c1080000001d6f008060041063d02001c02018b908c1084042001c02018230402480002001c02018010401470002001c020b40608c1070002001c02018230402c7
  | 8, 0, 15 => 0x2001c02018103608c70002001c023e0060408c70800716c0201823040978000003a0070080600410608007008c1018b908c1080000008007008060288c60002001c5b0080608c2470002001c062e4230400c70000008007008063181060002001d520080608c1070002001c02018102300b70002001c5b008060408c7000ee080070080608c0a73a02001c02018230402483b82001c02018230400b833cf4080070080608c108
  | 8, 1, 0 => 0x8007268020182304024808007454020182304024808007008670182300410808007268020940608c1080000001c0219c060041060000001c02018dc0406960002001c02018102f48c70002001c9a0080631810700007008062fc230041070002001c0201823040e570800716c020199008c1080002001c02018231841073d02001c02018230400a808007008062fc233541080011f080070080608c1070002001c0201810230697
  | 8, 1, 1 => 0x2001c0208c1002c6970002001c02018230419d70002001c0208c103600b708007268020182300410808007008062e4230400a80002001c0208c1002d5e70002001e1f008060408c70000001c9a008060041065e0e8080070080608c108000e808007008060408c70000008007008230280b60002001c02018010402b70002001c5b008230400b70002001c0608c100280c70002001c02018010400a747c2001c9a0080608c108
  | 8, 1, 2 => 0x2001c020199008c1070002001c9a008060408c73d02001c02018230406980000001c0209406004106000d001c0201823040bd70002001c0208c1002c7473d02001c0201823040d8808007008062fc8808c1080002001c0201823040977000f4080070080608c0a70800700825018230402483d02001c02018230400b8000003d007008b908c1063d02001c5b0080608c10800178080070080608c107000eb080070080608c107
  | 8, 1, 3 => 0x2001c0608c10030697001cd080070080608c107080076a9580080608c1080002001c0608c103600c70002001c02018013541073402001c0201823040bc800007008c14180608c107080070080608c010402480000008007018230280c63d02001c0201823040bd80002001c0201823041c570002001c0608c1002c0c70002001c02018230405a7000e808007008230400b70000001c0201801040246080070082501823004108
  | 8, 1, 4 => 0x2001db50080608c1070002001c0201823040147080070080608c100280b80800716c02018230400a8000000000700806040145000e808007018230400c70002001c02018230410370002001c02019df08c1070002001c9a008230400b700000080030080608c1060002001c020940608c2470002001c020182317c1070002001d850080608c0a73d0e8080070080608c10808007008c10182304069800007560f70080608c107
  | 8, 1, 5 => 0x2001c0208c100900b70002001c0201823040d970002001c02094230400b7
  | 9, 0, 0 => 0x3b82001c0201823041c2001c02018230041070000001c020180104142001c0201823040247080070082501823041c2001c9a0080608c1073a02001c0201823041c0001c0201823004106080070080608c101a5c2001c0201823354107080070080608c10361c00080070080608c0a6080070080608c1002dc2001c5b0080608c1073402001c0201823041c2001c02018230400a7
  | 9, 0, 1 => 0x2001c0608c100318f4080070080608c1070002001c0208c1002d80008007008060408c6
  | 10, 0, 0 => 0x80070080608c106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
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
  | 0, 0 => 0xfff00113ffc000903c38fa0030f87c0c001800b2001a048ea79be1365f97c9fff02993ffc01093c03f002fc0ff8120fc039e00c001000e941a3936501409
  | 0, 1 => 0xffeec003fff6f3e80044cba00024f01fc60ff17fef6c3fc0ffd03f007edf0f1c17ff3c1e0fcd579599355f93c900ce0760003e0f03ffc1a7dfff0142d
  | 0, 2 => 0x3f5078e4dd405027158641ec9a06836cfa1b99b2e81b0dbc0ff187fcfffbfffff03993ffc0109316be5c6c9afebf6ff31f89fffc1f0ff2a86a66caa06c36
  | 0, 3 => 0x3f5e7ee4dd7e5f27c03f002fc1ff8d3fffffffc3cc0301ffcc7e270f3e0f07fff1a99bffc1b0dbffc105dfff0102d0f0028800c00100302be1c6c8afebf6
  | 0, 4 => 0xf00fc00b2001a0483fc0e7d03f0072dcfafbf9b2ebfbfd82800a20020004000fc039e3cf39dce32a86a66365f97c9fff1e9ffffc1f0fffffffff03000400
  | 0, 5 => 0xff03ff40e801093c03f002fc0ffbd23f5e7ee4dd7e5f241438580010f83c00a80298008001000c079181345f93c9cfe1b9fb2e81b0dbd5ff59ffdfffbff
  | 0, 6 => 0xfff03993ffc010903c00e2003000400f03fc61fc339cce30006002f80e7812000fd66c003fef6cc179199345f93c90fc029800c001003ffc0044fff00024
  | 0, 7 => 0xfffff99bfffff0dbffc6e66fff06c36f00fc60bf03fef483fc0e7d03300405f001c00bf001e0483c38fa0ffffffff0fc039e3ffc1f0fc3e00e6003000400
  | 0, 8 => 0xfe03ff00e801f903d38fb8030f87c03fde7fe4dd7e5f270006002c8006812f031c01ff3c1e0ffffc0e64fff00424c00f800b203fa04bffc045cfff00024
  | 0, 9 => 0xf03fc61fe3b9ecf8003f19b000ffbdbcfa1b99b2e81b0dbebc7a7ffef07c3ff01fc60ff07fe34c3c38fa0fff07c3ff00fc60bf03fef4bc03f182fc0ff8d2
  | 0, 10 => 0xfff02993ffc01093ffc6a66fff06c36fff1b99bffc1b0dbc2c7047fcf0783ff00fc00be039e04bc03f002fc007812f01fc00ff17fe06fffffa66fffffc36
  | 0, 11 => 0xf0038800c001000c141019345010090fc039e02c8030183f80e7c03e0072cfaafe99bfabff0dbd7ff5dffdfffbffffafff9bfebfffdbc03f182fc0ffbd2
  | 0, 12 => 0xfce3fe00c3e1f003d00e3803000400c00f800be03fe0483f80e7c03a00424f0ffc77ff3ffeffcff79ff9071184c1fabfef9f3ac7b3dfffc0044fff00024
  | 0, 13 => 0xfff02993ffc010903f00e78030e0700f00fc00bf17fef6fc03f002c80fe812f00fc00bf03fe348ea79be1c691e4f100000003f3ffeffc0038180000f83c0
  | 0, 14 => 0xc5619078e5b86c3b2abebe6caafeff6fabfef9ffbffffff0286046c8a06836f00fc00bf03fe0483f00e7803c00428f03fc61fc33fcfe3ffc0444fff00024
  | 0, 15 => 0x54e1660043e0f003e00e60030004000f0038800c001003ffc045cfff00024c0a1811b2281a0d83f00e780f318cc70a0e2e80083e1f00fd79fb9375f97c9
  | 1, 0 => 0xf00fc00b2001a048003f59b000ffbdbf00fc00bf03fe0483fc0ffd03e0072cfff00177ffc000b7d7c745ffdf0783fff3ffe9fffffffffffc0e7cfff00424
  | 1, 1 => 0xf0ffc77ff3ffeffc3fc0e7d03f0042dfffffffc1c461307c0ff1870c3188c70ff03ff40fc010b7ffc7e7ffff07c3f00c00160000000033f86e7e03000400
  | 1, 2 => 0x550166405400f273fbeffecbafeff6f00fc00bf17fe06fc0ff187fcfffbff0ff039f40fc010b4150041801000000000e4664003e4f27c0bf186fcaffbf6
  | 1, 3 => 0xfd039e40d4010242a00a600200040000ce0763c307c3e00038180000f83c0fff00113ffc040b7fc3ffa2ff0fffd2000e0000003e0f03c0ff187fc0ffbd2
  | 1, 4 => 0xfe03ff00f801fb3ffc1045fff0102d000fd66c003fef6c2a00a6002000400000fee8c003fff6c3f00e7803000400000fc66c003fef6cc179199345f93c9
  | 1, 5 => 0xf0ffc77ff3ffeffc0039599000f93c90fc039e01c4613070086006c8a06836000fc66c003fef6fffc6e7efff06c360fe039f00e8010903f00e78030184c0
  | 1, 6 => 0xf0e3e83cf3fdfe3ffc6e66fff06c36f0a1c11bf281e0dbfff9ffdffff97ed0fc039e03cc0301c3f38ff8030f87c0fff1f9ffffc1f0fc3d38fb8030f87c0
  | 1, 7 => 0xcfe1b9fbefb9fcf8ff79ff9f7dff7f9caa1a998080010000000000345f93c93f1e7e84dd7e5f270286046c8a068360f0e3e800c0010000000000fcf0783f
  | 1, 8 => 0xf54fd06bf53fec683c00e20f30e7710f0f1c17c003e0f03c03f182fc0ff8d2f03fc61c00000003fd7ffbbff5fffdb0fce3fe3cf3fdfe3c0c7007fcfffbff
  | 1, 9 => 0xffffffff2ebfbfdbc0ff1870c218806f03fc61c000603032a06a62ca806c3200000000003e0f033f86e7ecba06c36caa1a99b2a81b0d83c38e20030f8400
  | 1, 10 => 0xf8e3f83ce3fdfc3038605ef8e0783e0f0038800c381c03fffffffc38fe7f0fffffffcdd7e5f243f00e78c3806430fffffffc3c86301bfffffffcba06c36
  | 1, 11 => 0xa8029832a81b0d83e38fe0c38fe7f0355e56672681a0d83f00e78ffffffff0f0e3e800c061303ffc7e7ffffe7f3fca01a88b2801b0482a00a60c2806430
  | 1, 12 => 0xc021801be3b9ecfbffc7e7f0f300c07f031c01c30c0201c3f00e78ffcffffa00000003f03fef483fc0e7d03000400fa8fe98bf83ff0480300058f0ce7038
  | 1, 13 => 0x3c339cce3fffffffff0ffc12cfefbffbefbffffbc3c705ffcfffbfffffffffc3cc6331fc0ff187000f83c00f0e3e800c001003ffffffff3ce7738
  | 1, 14 => 0xffcff9e80c001003c03f1820c0188c2f03fc61c3006230bfffffff030f87c00fc039e3fff9fcffffc7e7ffffe7f3f3f5e7ee4dd7e5f243f00e78f30e7410
  | 1, 15 => 0xfc02983cf39d0c0c079181041180c10f8e3f800c3e1f003f00e78f7dff7f90fc039e3efb9fcf8fd79fb9375f97c9f02fc6183086231bfcfffa70f3f8fc7
  | 2, 0 => 0xf00fc00bf3ffeffc3f38ff803000400caa1a998288030181500418010000000a8029830a0190c01438580010f83c0fffffffc0c001003eabfa66fe0ffc12
  | 2, 1 => 0xfc039e3cc39dc403c38fa0030e0700fffffffc0fc010b42b00a78f2c074380fc039e00c001003c0ff187c8a06836f03fc61c30c6231fffffffffff07c3f
  | 2, 2 => 0x3c33fcfe0014001900500009fa0fe88bf83ff0483f00e78f3ce77380f0038800c381c000000000c8a06836ca81a98b2a01b0cb3ebefe6cba06c36
  | 2, 3 => 0xfffffffffc3fff483f40ff9035007c9ffcfffebfc3fff4bebc7a7ffef07c3f05401063c539cc633ebefe6030004000f0e3e832ebfbfd8d579599350f9000
  | 2, 4 => 0x50e1600043e0f003c38fa0030f87c00fce3fe3cf39dce33f86e7ecbae6f36f03fc61c10460307fffffff030184c0c02f86182086231b2886a260a200c06
  | 2, 5 => 0xfce3fe00c0613032a86a66c2806430caa1a998080010033e86e66cbae6f3600a00110028000903fc0e7df3fe773dffffffffefbffff8ff41e7937501409
  | 2, 6 => 0xc021801b2281a0db2a86a66fef07c3ffffffffcdd7e5f273ebefe6030f87c00fc039e30e399cc3fffffff0b200c06f03fc61c208020181500418314e1308
  | 2, 7 => 0xf8039830e399cc03f38e78f3cff738ffffffffefb9fcf83c38e20030f8400f0ffc17ff03fe0483c38e20030f87000f4e3ee0cd3e5f232a06a62ca006c12
  | 2, 8 => 0xfc039e3cf01d0e00038180000180c005001000040000002a00a60f28e74300fc039e00c381c00000000000f003edffafff9bfc3fff4bc3c705fc8a06836
  | 2, 9 => 0x30001403c000b403c005d00f0002dffffe99bfffff0dbfffffff0f018cc2ff0ffe880c001003fffffffc38064300fce39e00c3e10003c38fa0030f87c0
  | 2, 10 => 0xc02180182080201bfebfe66ffafff36cf8fbf8b2e3fbfcbebc7a7fcaa06c360000000002800093fc3ffa2ff0ffc1200000003d37fcfe43f00e78ffffffff
  | 2, 11 => 0x3f3f9ecffc3c705f0000000000100604004003072abebe6caa1ecf6faffe9fffbfff0ffffffe7fffffff3ff001c00bf039e04bff3fe7affcfff3a
  | 2, 12 => 0xfffffffc0cc010173f86e7e0b200c06f0f1c17ff3ffeffffc3fe22ff0ffc120fc039e3cff9dff73ebefe6cbafec36fffffffffebff0dbffc0e7c03000400
  | 2, 13 => 0xffcff9ebfc3ff04bffffffff7dff7f9fa8fe98bfa3ff0cbffbfffeffaffff6f071c07cf1c0603cc041001041000010fc039e3cf3fdfe02800a2002000400
  | 2, 14 => 0xfc039e32e81b0dbfebfe66ffaffc36f57fd67cf5fe6f3ffffffff031004c1f03fc61ff3ffeffc3c38fa0375f97c93f5e7ee40c0010003e00e60f38e7730
  | 2, 15 => 0xfce3fe00c0010033f86e7e03000400cfe1b9fbcf39dce03c38fa0030f8400301e4607f3ffefffc0ff007fc3ff817fff00113ffc00093ffffffff3cff7f8
  | 3, 0 => 0xcfefbff80c3e1f03eabfa66020f8400f55fd66ff57fef6cd579599fdfffbff0a8e2980083e1000ff79ff903000400fff039f3fff9dcf3c03f002fcaff836
  | 3, 1 => 0xf0ffc77ff3c7e3ff2b86a7ecaa06c360fc039e3ffbffcfbfebffe603000400354e5060d43e40000038180fcfffbfff03fc61c33c62fbc3f00e78f38e7430
  | 3, 2 => 0x3fde7fe4dd7e5f243c00e20f30e74100fc039e0dd7e5f27fffffffffefff3e0030061403c00fb73e3efe2cb0fefd2fabfef9f2a81b0d82838a20020f8400
  | 3, 3 => 0xf0afc11bf2bfe0d83f00e78030004000a002880080010030286046c8a06836c02f861b22bfafdbff7fffbffdffffb355e5667f7ffeffc0000000f8ee7b3e
  | 3, 4 => 0xfffffffc0c001003fc3ffa2cb006c12caa1a99b2a81b0db3fbeffefbee7f3e000000002080201bfffffffffcffffafffffffcdd405027c0ff1870c300807
  | 3, 5 => 0x30504064d17e4f272a06a62ca006c1200f00177f3ffeffc3f00e78030f87c0cf2fbe9b2ebfbfdbffbfe7effefff3ecaa1a99bfbfffffc0038180f0cff3f8
  | 3, 6 => 0x50e160004000003ebc7a7ffef07c3ff0ffc17ff3ffe0ffffffffff3c074380f003883fc3fff4b3f86e7e030004000ac029e008001003ebc7a7ffef07c3f
  | 3, 7 => 0xf02fc01bf2bfe0db0086006c8a06836c0e1817b2281a0dbfc3fe220300040000000003e3bfeffbc3ff1df0cf188eff03fc01ff3ffe0fc0040181005003c9
  | 3, 8 => 0xf0cfc16bf03fe04bff3fe7affcfff3a0000000030c6231ffffffffc3806430f02fc01830862018d579599010f83c0355e5664c5384c23ffbfe7effaffc36
  | 3, 9 => 0xfd039e7cf79dce7ffffffff3ce7738ffffffffff3ffce8000000000000000fffffffccd385c233c06e22cb006c12cae1a9fbeb81f0f83f00e78334e1708
  | 3, 10 => 0xfffffffc0c3e1f03c17f01bfc5ff81b05f0177407c00fb43f00e78fbeffffe00800100000000002838ba0020184c0fffffffffebfffdbff7fffbff5fffdb
  | 3, 11 => 0xf0e3e800c381c0302860460000000000000003f33fecebd5ff59ffdfffbff00c001600000000000c000500300005fffffffffff9fcfffffffff0b218cc6
  | 3, 12 => 0xcfe1b9f80c381c03d7c75dffdf07bffcaa1a99b0a0190c33ebefe6cbae6f360030061400c003170086006c8206816cfe1b9fbefb9fcf8000000000000000
  | 3, 13 => 0x30c0201ffffffff07100401ff8fff8bfc3fff480000180000003c0caf1a9ff2bc1b0ffffc0e7cfff00424f0f1c17fc301c0e0008000400a00024
  | 3, 14 => 0xca21a89b2a81b0d8d7f95dd35ff93ed0500160004000f003e38fe0030f87c0f02fc01bf2bfe0d80000000041180c1fffff9fffffff0fc0000000000f83c0
  | 3, 15 => 0x50e1600043e0f03d53f41afd0ff812ff0ff88bfc3ffc4bfc3fe22ff0ffc12f0c1c16bf301e0eb3e86e66fbae7f36355e5664040000000000000000003c0
  | 4, 0 => 0xc0218018208020183f40ff9f3de77f9c001800be039e0480000000f0ce7338faafe99bf83ff0483f38ff8f3ce7738f071c07ff3c1e0ffc0ff187ccb1e8f7
  | 4, 1 => 0x603033f06e7acb006c12fab1e99ffbc1f0ffd43f582fd0ffbd20f0e3e800c3e1000d439580350f93c0ffcff9ebfc3ff04bfc3ffa20f018cc2
  | 4, 2 => 0xfa8fe98bf83ff04bc30705afc007812cfafb99b2ebfb0d80038180000f83c00f5e3ee40d7e1f273ebefe6c38fe7f030104004d1404027fffffffcb006c12
  | 4, 3 => 0xf03fc61ff0ffe35fff3fffaffcffffaff3ffe9c0c3e1f000038180000f80c0caa1a99b2801b0480300058f0c07038cf2fbe982cbe3f1b3fbeffe03000400
  | 4, 4 => 0x3f5e7ee40c3e1f03fffffff030e0700fffffffc0c3e10002800a2002000400ff0ff88bfc3ffc4beac7a67ceb06c37fff1f9fc0c0010003f38ff8c38fe7f0
  | 4, 5 => 0xffeff9f80c001003c33f05afccff83acfefbffbcf3fdfe3c3ff05f000000000a002880083e1f03c0ff1873c7f9bcfc001800b2281a0dbeabfa6602000400
  | 4, 6 => 0xffafff980c3e1f000000000c8afebf6f55fd66ff43fe04b3f86e7efbae7c360f0e3e800c3e1f03d57f59b010000000fce3fe3cc3fdf43ff3fffa030f87c0
  | 4, 7 => 0xff8fff8bfe3fffcb3f86e7ef3ce7738cfefbffb2e81b0db3ebefe6cb0fefd2faf1e9fc080010003c00e20030f87c0ffafff9bfebff0db3ebee66cbafef36
  | 4, 8 => 0x5003c9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff80403ffd40a02bcfcf805fffafc0dcc7f043a02be001a66296895554280fffb2e03ffdebf03f33fc10fc0ff8005cc4f1e280214002698da906aa2bd40
  | 0, 1 => 0x7fbfc002bf5ffbee0100dff50280fddff443f57fea000cc03ef03f007ff50c0c1fe800140fcd571510355d1280f3fbcfe3ffdfff03ffedb90fff7bfc0
  | 0, 2 => 0x9e677a41aaaaf502599d6976aaabd7fcea7bbbf2aabb5fe8cec3875ff7affffffc3403fff40a01967256f955d42bf0c04301c002000ff2a8eaefcaa2ed7f
  | 0, 3 => 0x3d5c7440d5744a03f33fc10fc1ff880fffffffe8021401c3010c0753ce2707fffbafbfffdfbfffffe1110fff51280af3b2e017fdebf01866216f955542bf
  | 0, 4 => 0xfccff04280214000000006f03c0073fefbfbfbf7fffbffe288ca804aa2ad405cc4f1e3cf39dce32a8eaef95554280fffbefffffdffffffffffffa0085000
  | 0, 5 => 0x3300fbc0a8015fff33fc10ffffffc0bf7f7e41fffeff009470500155d02804880a1a200010000846010015550280dee7fbffaaabf5feddfd7977fffbfff
  | 0, 6 => 0xfffcf443fff54a017313c10a0085000a33b0e1d4f189ce3731fc10f80ef8000004d1fc002140fcc561110355512805cc4f04280214003ffec380fff7afc0
  | 0, 7 => 0xfffff443ffffea03fffefefffffeffffffffe43ffffff017313c7fa00850075cc4f04280214002bcfcf805fffafff5cc4f1e2802140fd3212c6880084000
  | 0, 8 => 0x3300fbc0fc01ffefdfdf907fffbfc07ddcf5e2d5754a017313c10a00850000000001c000000fffffcf80ffffafc0fccff043f03fe003fff3d10fffd5280
  | 0, 9 => 0xa33b0e1d6f9abdfc000f2ff0002fd7fdee7fbffaaabf5ff6b8faffeaa2fd7ffddff443f07fe202bcfcf800008003fa33b0e017fdebf03f77fd10fc1ff880
  | 0, 10 => 0xfffb2e03ffd40a03ffeeb80fff7efc0fffffffffffffffd020206f8000403ffccff043e03be003f33fc10a0085000fccff043f03fe003fffffffffffffff
  | 0, 11 => 0xc043000002000004101010200010005cc4f1e2a0a3611c08802ef03e0077ffeeffbfffabff5fdd77357fb55d52bffffffffffffffffff77fd10fd5ffa80
  | 0, 12 => 0xffffffe3ffffff007111c1020081000fccff043f03fe00008802ef02a0057fa33b0fbd7fdebffdf773d78a4195080ebbbafbf3acfb7ffffec380fff58ac0
  | 0, 13 => 0xfff82403ffd40a017313c78f3ce7700fccff043f57fea03f33fc10fc0ff800fccff043f0ffe301a662968c69365b8000000017fdebffe8cec3805ff7afc0
  | 0, 14 => 0x96675a5ce5b2691faeeebefdff7efffebbbafbf7fdfbffd020206f8000403ffeeffa43f0bfe1017313c78a0085038a33b0e1d7fdebfe3fff0500fffd0280
  | 0, 15 => 0x355c5440d5744a017313c78a00850008e273a012aaab503fff1510fffd1280c2a38bbf2a8bb5fd7313c78ac39d8c7ab3b2e017fdebf01f773d10b55d5280
  | 1, 0 => 0xfccff043a02be000001f6ff000afd7ffeeffa43fabff5000cc03ef03e0077ffff80403ffd40a01531347fa008503faf3f3e1d7ffebffffff1d10fffd1280
  | 1, 1 => 0xf3fbcfffffdffffd7313c7fa008503ffffffffe906542028cec3870c3188c703300fbc000000fd7313c7fa008503f50c0c1e2800140037b9feffa0085000
  | 1, 2 => 0x110040005400a03ffffffffffffffffccff043f03fe003fffff97ffffffff000001bc000000fc51114102008100000004040000040028cec3875ff7afff
  | 1, 3 => 0x5cc4f1e2802140032a8eae8caa2ed40f3fbcfe2b0c763e2bcfcf805fffafc0fff80403ffd40a03fffff90ffffffc0ac0f30017ffebf028cec3875ff7afc0
  | 1, 4 => 0x3300fbc0fc01fffffe0100fff502800004d1fc002bf5fd7313c78a00850000003abbc000bb5ff7b9fef8eaaafd400000c1fc000140fc846010015550280
  | 1, 5 => 0x71d8c5fed5554afc001147f0008103f5cc4f1e290654202088c2874aa2ad7f00030bbc000ab5fffffffffffffffff5cc4f1fe802140fd7313c78ac39d8c0
  | 1, 6 => 0xaf3f3e017ffebfe3fffff90ffffffc050c0c1fe800140fffff1d10fffd12805cc4f1e28021401df773d78b55d5280dee7fbffaaabf5fffffff90ffffffc0
  | 1, 7 => 0xdee7fbffefbbfdfdf773d78f7df77b8caa3abbe00010000000000015550280af3f3e017ffebf03220e86fc802e83faf3f3e000020000000000000000003f
  | 1, 8 => 0xfccff043f53fe8017313c10f3ce770050c0c1ffffdfff03fffff90fc3ff8c0a33b0e1c00000003fffff90ffffffc0ffffffe3ffffffe000000075ff7afff
  | 1, 9 => 0xfffffffffffffffe8cec3870c218847a33b0e1c30c62303220e868ca82ed38000000017fdebf017313c7fa008503f4880a1bf0a0994feb03cc005c0fa800
  | 1, 10 => 0xffffffe3ffffffe1430307fa000503f0c0430014f389c03ffffffffffffff8fffffffed5754a017313c78e28a7538fffffffeb0a7611ffffffffeaaafd7f
  | 1, 11 => 0x4880a1a32a8bb5ffbefefe8dfffeff8355c5441aaaaf5fd7313c78ffffffffaf3f3e0030e623017313c7ff3ce773fcaa3aa032a8bb5012202868c2826538
  | 1, 12 => 0x82230a1d6f9abdfd7313c7fa00850070000001c0000001d7313c78fffffff8000000017fdebf017313c7fa0085000fccff1e3f03fe0017313c78f00e7038
  | 1, 13 => 0x14f189ce3ffffffffc0ff800fffffffffffffffd430307ffff7fffffffffffeb0e7631e8cec3875ff7afc0af3f3e012aaab503ffffffff3ce7738
  | 1, 14 => 0xfccff1e2802140028cec3800c3188c0a33b0e1c30c62303fffffffffffffc05cc4f1e3cf39dcff7b9fefffbeeff7fbf7f7e40d5744a017313c78f00e7000
  | 1, 15 => 0x5cc4f043cf39dc00846010004110080efbfbfa37fffbf017313c78f7df77b85cc4f1e3efbbfdfcf571d1077df3780a33b0e1c30c6231ebcfcf875fffafc7
  | 2, 0 => 0xfccff043ffffffffffffff8a0085000caa3abbe2083211d7313c10a0085000caa3aba32a8bb5e2b47cd005d5faa80ffffffffaaabf503fbbfefffc0ff800
  | 2, 1 => 0x5cc4f1e3cf39dc02bcfcf805beeaf40fffffffe802140fd6303878e2827538dee7fbe2802140028cec3874aa2ad7f2118041c1044021ffffffffa008503f
  | 2, 2 => 0x17fdebfe0000000000000000feeffa43fabff5037b9fef8fbeeff788e273a016fbabd0000000004aa2ad7fcaa3aba32a8bb5e3befefefcaaaed7f
  | 2, 3 => 0xffffffffffffff017753d78a1585280ffffffe3ffffff01630387fa000503f5cc4f043c539c803befefef80084000af3f3e017ffebffcd571510340d1000
  | 2, 4 => 0xa73f1e0075f62b00b470d00155d0280ffffffe3cf39dce37b9fefffbeeff7fa33b0e1c10440203fffffffac39d8c0a33b0e1c30c6231e288ca874aa2ad47
  | 2, 5 => 0xffffffe2b0e763032a8eaefc2826538caa3abbf2a8bb5033a9eeefdbeeef7f000001bc000000fd7313c7ff3ce773ffffffffffffffffd7313c78a0085000
  | 2, 6 => 0xcaa3aa1f2a8bb5ff2a8eaefcaa2ed7fffffffffffffff03befefefdfffefc05cc4f1e3cf39dce3fffffffa828d847a33b0e1c2082211c5111410314c1200
  | 2, 7 => 0x4c84b1a34f399ce3fbbfef8ffefff78ffffffffefbbfdfeb8bce805eafad40fccff1fff03fe002b03cc005fcfaf00bf7f7e41fffeff03220e868c802e800
  | 2, 8 => 0x5cc4f1e2802140e28cec3800c3188c004041000002000017313c78f28e75385cc4f1e2c5314800000000003f007ffffffffffffffff01430307fa000503f
  | 2, 9 => 0x1c000000fc000006f0000003ffffffe43ffffff03fffffffac39d8c0fffffe4280214003fffffffeaaafd78feeffbe3fabff500b470d0057df2780
  | 2, 10 => 0x82230a1c2082211ffbbfeffffefff7fefbfbfa37fffbfe36b8faffeaa2fd7f000000000a8015fffffff90fc0ff800000000015f5c9ee17313c78f7df77bf
  | 2, 11 => 0x14f189cfd430307fa00050000110040000400203aeeebefceb3edfffeeffbfffabff5fff33fc7fffcfff3f5cc4f043c039c003f33fc78ffcfff38
  | 2, 12 => 0xfffffffe8021401f7b9feffa828d84750c0c1fed5554afff33fc10fc0ff8005cc4f1e3cff9dfffbefefefdeafed7ffffffffffabff5ffffffff8a0085000
  | 2, 13 => 0xfccff1e3f03fe003ffffffff7df77b8fccff1e3fa3ff4e3fffffffffffffff1040405c8000401c0000000000000005cc4f1e3ffffffe0200080000000000
  | 2, 14 => 0x5cc4f1e3aaabf5fffbbfefffeaffd7fb77f5e5cf5f66b1ffffffffa01850802118041c55540afebcfcf805fffafc0bf7f7e40802040017313c78f3ce7738
  | 2, 15 => 0xffffffe3aaabf5037b9feffeaaafd40dee7fbffcf39dce2bcfcf805c0fa800211804017fdebffff33fc17fc0ff807fff80403ffdebf03ffffffffffffff8
  | 3, 0 => 0xffffffffffffff03fbbfefffeaffd40fddff443f57fea00d5715107fffbffffeeffbe3fabff501f773d78a0085000ffffffe3ffffffe3f33fc10feaffd7f
  | 3, 1 => 0xf3fbcffeb0c763ff6b8faffeaa2fd7f5cc4f1e3ffbffdfffffffffa0085000344c5040d03440028cec3805ff7afffa33b0e1c3fc63ffd7313c78f28e7538
  | 3, 2 => 0xffffffe3ffffff017313c10f00e70005cc4f1e2d5754a03fffffffffefff7f03300e1c0fc01fffbefefe8dfffefc0ebbbafbf2a8bb5feb8bce805eafad40
  | 3, 3 => 0xfccff1fff03fe0fd7313c78e28a75008a232a00000000030a8e2ef8820c87fa33b0e1d7fdebffff77fd78ffdfffb8355c5440d5744afc00000005be6af7f
  | 3, 4 => 0xfffffffea0a36103fffff90eaaafd404880a1be000100ffffffffffbeeff7f000000002082211fffffffffffffff8fffffffe802140028cec38700000007
  | 3, 5 => 0x10404040d5544a032a8eae8caa2ed40000001bd7fdebffd7313c78ffffffc0af3f3e1d7ffebffffbbfeffffefff7fcaa3abbf7fdfbffe8cec3805ff7aff8
  | 3, 6 => 0x251c1400002000036b8faffa000503ffccff1fff03fe0fffffffffa00850385cc4f043ffffff017313c7fa008500058c0e1e280014001630387fe282753f
  | 3, 7 => 0xa22b0a1d7a9eb5fc00000070000003f50c0c1fe800140fff33fc10a0085000000000017fdebffe8cec3ef0c3188fffccff05ff03fe0fc044010001500280
  | 3, 8 => 0xfccff1e3f03fe003fbbfef8ffefff780000000030c6231ffffffffe28a7538a22b0a1c3086211cd571510355d1280355c5440c5304803fbbfefffeaffd7f
  | 3, 9 => 0x5cc4f1e3cf39dce3ffffffffbeeff78ffffffffff3ffce2088c28008208840fffffffec53148037b9fe90eaaafd40dae3ebffaa8bf5fd7313c78b14c5200
  | 3, 10 => 0xfffffffed5754a03f33fc10fc0ff800011005bc05400afd7313c78ffffffff408081a200010002acecb804eb3adc0fffffffffffffffff77fd78fd5ffa80
  | 3, 11 => 0xaf3f3e014f389c01020206f80004000000000017f1ebce0d571517355d12bf5cc4f1e280214000000000700000007ffffffffcf39dcfffffffffac39d8c7
  | 3, 12 => 0xdee7fbffefbbfd01474317fa15052bfcaa3abbf2a8bb5e3befefefdbeeef7f03300e1c00c0031f2a8ea87c822e8475cc4f1ffcf39dcfe088c2804aa2ad40
  | 3, 13 => 0x1ffffffffa0085000ffffffe3ffffff000cc038003f007c0caa3abbf2a8bb5ffffffff8ffffffc050c0c1fe800140e0088028702a0057f
  | 3, 14 => 0x8a232a1d2a8ab5fcd57157f355d12bf0110040005400a03ffffff8ffffffc0feeffa5ffabff5fc000000004110080fccff1fff03fe0fc000000015550280
  | 3, 15 => 0xa73f1e017ffebf03f33fc10fc0ff800feeffa43ffbffd03fbbfe90feaffd4050c0c1e2800140e37b9fefffbeeff7f355c544080204000000000003f007c0
  | 4, 0 => 0x1c0000001d7753d78f3de77b85cc4f043c039c00000000005be6af78feeffbfffabff503ffffff8fbeeff781040405c800040fe8cec3874eb3adff
  | 4, 1 => 0x30c623037b9fef8eaaafd40caa3abbf2a8bb5fff77fd10fd5ffa80af3f3e017abeb500d571510355d1280feeffbe3fabff503fffff90ac39d8c0
  | 4, 2 => 0xfeeffbe3fabff5014303078a0005000eeafbbbf7abfb5fc846010015550280af3f3e017ffebf03befefefdfffeff80000000000000003fffffffeaaafd40
  | 4, 3 => 0xfffffe5ff0ffe31fffffff8fffffff8af3f3e1d7ffebf02bcfcf805c3fa8c0caa3abbf200ba0014303078a0005038af3f3e1d7ffebf1ffffffffa0085000
  | 4, 4 => 0xbf7f7e41fffeff03ffffffff3ce7700fffffffffabff500200080042822500fccff043ff3ffc032a8eaefcaa2ed7f5cc4f1fe80214003ffffff8fffffff8
  | 4, 5 => 0xfeeffbfe80214003f33fc78fc0ff838ffffffffffffffe3f33fc7fa00850008a232a017fdebf028cec3871d758ac7c883a0032a8bb5fffbbfeffa0085000
  | 4, 6 => 0xffffffffffffff0000000005ff7affffddff443f03fe0037b9fefffaaefd7faf3f3e0055740a03f77fd10a0085000ffffffe3ffffff03ffffff8ffffffc0
  | 4, 7 => 0xffffffe3ffffffe37b9fefffbeeff78ffffffffaaabf5ffbefefefdfffefc0dae3ebfe800140003010c005fffafc0fffffffffabff5ffbabeeefdfefef7f
  | 4, 8 => 0x1500280
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 577 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 577 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 577 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 577 then wireAt i else 0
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
  | 4 => 10
  | 5 => 643
  | 6 => 3207
  | 7 => 3122
  | 8 => 511
  | 9 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8868841e13b2a2edf1037b3ca8b6bf7c7f3226a93de254384b03e756c008d293e0570df1d886e72
  | 5, 0 => 0x1c20440e1c0231261beace821add2ce21a077bf2199373b1189c85b5175b41691702e7e31702c5051700529f16f5751415dc6fbb14f94d2314a8cf6514a4860e142cafad141b3ccd139a684213877c15136a069212de080c12d02e201270e965125dc47f12416d8f1209983111e4ee6011755bfa1136e83110f456d30ee204da0e822a580d8dae740ca499370bf488150ba5ab780b62da860b3399260a66712109262b52090c4f3208fe913308ddb63908231fe607a351040776bcd50724188606f786ca06e1f3e806dd795606aad9f0062fcd3c05e917e304db076e04c8485d04badefe03e7d96e035cbce6035ab9fc0315992602e354b5023cb43e0212e534
  | 5, 1 => 0x316e1dca316c77a831479834310cb07d30e3de7e2ff4bd752f9819f42f824df02ef2099c2e990a8a2e8af98a2e0cc4082cddab092c7618e02bba4a672b25b0472b240a252ae3738e2a8a5c352a08414529d8e6c1295ab8a62942259c28d7f3c0289e50b828408a1227e2682e26d27816263a24e72638e30825f656ee25ddcc5e25c93d7825c6a1fa25bad9c9253a3c2b2538802825260383250e9b1724fd80a6245ef5bf244464e124224baf2421822123c9582d23c528b222e8246722ccb83a228dbe8c22053db121ff4e5c2165be51213c9c02211e584420df210b20bb9db120a7d2b51fe5c4c21e99fed41e9516001e88e2291e51cd2e1c6252531c4cb967
  | 5, 2 => 0x48b5d4ee486c78be47f89b6a47a36988478dacf2478b249a476ab54446b5e57546253e3245fa689245f0a7d0451f94a442dbf52e42dbb059425debef4232f2a8415c237840e60f5f40ac39043ff02e263fee88043f43f2cc3eca05dc3eb721783eb4b6d93e7930c53e4754983e2b0cb63e21144b3dcfc7173dcd7df63dc9b9263db2c1883d54160d3d33ff083cfb34543aa2efbf3a10761e3965408b39111fd838de884738adcc5838a1dcd13890f90f387c73b6378cf426377d550c374b7ceb36c3e4c636a7c43935691fe73554a5fb34f0859d34d932de3489148b33bcd41f33511f3c3316a28132e8d72532d01a153289072a31e92a7e31e7845c31e6b44f
  | 5, 3 => 0x5f9d2dac5f9ace045f9698715f31b9465ed604ce5e777a765e46bb935dd1187a5cc8a0805bf4ef3b5bcea9af5acbf6785a55d3ae5a0533cb58f3a58d58cef3b757d7cbcb57575c0156e4dbe956cc48df5619a3fb559d2fc7556422fa552b3e3654bd325c54b10d0b5416c6fc5410adc353ee8f1153e4daab53d9baf75365d992534e8374534ad65f53235b7652ec00cb52d188ef51c167b75161dfac5151e380514835264fa95ec94f5fb72a4f07fbf74ec92b4e4e89c6754e4e1e9a4e02b7fb4d4af6744d3844444cf40caf4cccd6b94cb9adc84cad114a4cab6b284c3b2c1a4bd7b43b4b6936264b4e1ebd4b34a7e04b236e9f4ac539204a1cdfe6491749a7
  | 5, 4 => 0x783582a377c440517785a5a57761de5677494b4c7747a52a77433b2a77269a05772026dc768fb81375f8c77a752699a174f91c6974a6c3a273923d8c737df28872944c8672695704724d88da71ce505c719577e971849f627138b92070da0512705de5327005863c6f545e1f6ed2569a6eb321426e04f1d26db546b16d9b6fc26d6677766ac039c66aa65f0d6a9363086a6ebbe56a6e234b6a0dfeb169d5ad5769b839c269a485af69a056346992f1fd6969016469502370690e17a56868ec0e68231f8866a880ce653e700a64607f316436d8676392d6da637783686358f79b630d1fe962c8505862acfebc6284110f6227878460d8175f60b24988604c3ef6
  | 5, 5 => 0x93c40a2a935f22f993578e8e9332ca3992b5c854928f1070921403bc911ccee7908d169c8feced658fe0b5148fc6d8f48f9a48f68f6349288eac018c8d60b30b8d5012698d2042dc8ca986328ca536288c6243068ba7fd6c8b535a688a8b9fcb8a5413d389ea1dc089e2f8a9895d1f268921c3b988490d4c88179bce8806f10e87c5582384a4139a843dab87818e710e818cad8581416fbd811a3ca18102afce80effcd580bb43b480b1c810805dd66a7fc7b71b7f6e8cfd7edab9a87e4a12657e2822a27d7a65f67d1ad41e7cf8062d7ca9e21e7ca0303a7c9e8a187c8bad457c3f28177b72b77e7b0bce6f79bf504879bf2be67985948279641c3379043ce4
  | 5, 6 => 0xa9d37bd8a982028ca9791970a8e84d6ba8c60fb9a89913e8a7de36dea7d8e206a7ba34d7a77b6ae9a75bcb67a67b72b1a64a1efda5def17ba4f6f2c4a4f18929a4baadf4a48aa74aa47be610a3ec622ca2fc52d8a16cff42a0c8f943a08a055b9fb359019f5629389f4a8c6c9e33788d9e20711a9d930efb9d78e8109d65ff519d0f21a79d0d1fce9cbc2a849c1855a09c1394739bba8efa9bb667219b2cf3999ae7396f9ae037769adecf8a9ad4c9489aa218999a10a72899705bd6996eb5b49945970c99434260993bcd90982ba69097d499a897967c8b95c2249d95b2c98d95b114ab95a9a5b295848c4b953ae4ac9534940b947d9ded94294c1c93ec5d72
  | 5, 7 => 0xc5952345c585873ec527d7e9c46ac1f2c4035024c33ea7c4c2e224a3c2b7b815c2ade952c21be489c1b023bdc18012f7c17680b5c0d32330bf66fb19be0cabecbdf418e2bd9638a1bd7bc0c5bd6bbe60bc6ed570bc5cd5c2bbf93b5ebb65ee89bb2d31d4ba51a3b8b94c166eb7ab9cd5b72c0799b6f1e3b5b5e0b3beb54c1f7cb524e964b51e8a7eb4c5046db4c2fe7fb4601447b3070de9b2d12273b2ac3472b29a3027b2540432b24da15eb22c73e5b2020595b1f34296b19b1933b0f606dbaf9448c1af6e1f7faf58da7aaf15bbcdaec7c790ae4e613eae4b8098ae0f4e73ad3abeeaacdf4573ac588d2fabe45bf8abd88329ab4b287faa9a65fcaa03c531
  | 5, 8 => 0xe366f81ae2af78fde26a5827e2655c90e22d262ae09b07b8e067d8c0e01b296cdfd85f5adf8a7e3cdf7e328fdf5d52a6df50fb78ddf41315dda16ea6dd46162cdd1e8a97dc2811ccdbe5c7f8d9be3f5cd991d375d7ef313ed7dbda80d7b3b419d7b2e75ed77fe4ebd76088ded6fed681d5b175a0d546260ed54000ecd53909d6d4e59ce0d43d29d3d3ee3731d38517bdd3679b0cd3227a36d2ab394ad2824d54d28063aad208a87fd1c387a9d01e0d45ce9654bcce64fc1ace569091ce427119cde21e90cda085a5cd75b2adcd2b4e61cc9aa71ecc66400dca464dc7ca44a7a5ca36f59cc9a8614dc9a7dbf2c9543534c91734afc7dbf48ec69d605ec62589fd
  | 5, 9 => 0xfe03d50efcbe3b92fba17ea9fb702b77fa5fb2dffa3b41c9f9c2b33af9b54704f98ca091f8c0f37df8aebfc5f845e6c9f81e1882f7ad243bf6cd3569f650752af618ed15f54d48eef53d3ad5f4d249d4f4735756f45144adf44221caf4298ec0f4051fbdf3fb9588f38a1309f3603ab7f2f86a89f2af3cfef2121ec1f210d017f1e90876f0b47edcf0affbc8f0ab494def70dd4fef255f7aed13e0c4ed0db93decb1eaf4ec9ffe84ebc47477ebbc17cbeb657b8aeaf435e7eac35034eac1aa12ea754e06ea571392ea1816c9e9a7206ee8818ec6e837e727e817ccd8e76ee728e74a6810e730bd8ae610e1fae5a1eb92e54c056ce542b998e50f7cd1e3e204ce
  | 5, 10 => 0xff9226b7ff3c8639feeee819
  | 6, 0 => 0x32e490f032c92da032bd827032b80090321e57203098ce403093f3002fb5a8202f137ec02e91a2802e58f2b02e28b9102e2284102c624eb02bc129a029fa1b1029b3eb602912df902911c0a028a25980276619a025bf55e02402263023e59480233813c022b13cc0220597a021108a8020c753601fd8ed101f848a301dee43001dd745d01d122d001b31d5801aaf88401a8a893018ca1dd018729870176eeb2013f866e0127db7e0113af0d0112d1dc0109cb5400fdb1c800fcdcb300c7b50800af335c00adcafe00ad0f2100920c190090f864007d3291007821f90075aab500686d7b0058dc6f005446e600425c0f00312d0f002ca12b002a57e400113c85
  | 6, 1 => 0x6e0dacc06ded17406d6bd7a06bf265806b238e206aaf3e4069806e1068b2e4406852096067ae51d06739a7706677b7e063f8509062fcd3c0623b51306035c3d05eb793805d9babf05d1baf605b2ac8c05a464320583c47405734d2d0568691f0534415205338242052de2d8051f1f53051c9d06051447ee050a9b0004f3bf1b04f2c66004f0a16504ec766d04e6bdd804e61be804c24f1204bb1e320461186b0460dfea043ac6c90435b5410435878904248b0c042443fa04000b3703fc25ec03e224aa03ded7a403d2417403d201c103b614af03ab80c9039fbae7038e30490382b875038222610381bee10371376e03685def035c9932035ab9fc03300d4c
  | 6, 2 => 0xa5627210a55ecb40a4a5f250a3e805b0a3b677a0a34a7db0a33c9650a22251b0a0e94460a0a79fb0a08234d09fa4f0909f86ab709dd1bb309daa94d09cf589909cc29a309b9a8d909a9f76109941403095d95c90948f744093969c3092fe367091bf0dd090fa7b8090f19eb08f6177508dff9fb08dcdb3308d1529308bd4ed508b475da088979fd08798b23085e605a085de8d20847169b083cc3770834b1a3081e44ec081750cd0811ea2a07f7db7d07f20b3907f1a12a07dcd96e07dac1a007d0354107cc02bf07c5248b0788d9bc07726a3b076bbed40766625a074d5dec074a4fe9072ae99207241886070e43f4070bcdf007025cae06ea427e06e120ca
  | 6, 3 => 0xe0a24ab0dffffa90dedc98b0d8a4f090d7b3cfe0d3259230d2b1dac0d29be900d28a0a40d26a66b0d0ec3e20ce476d20ce16e530ccd7df70caea4b60c8dbebb0c878f260c76f2140c75a06b0c73bc510c6927430c6705680c5bc44b0c5017350c4514960c3f57c70c3d65e60c2133e40c17764c0c0ca8d50c0a475e0bfa36f10be213320bdcaae70bc1f8050bbe7fc40ba568b80b8161930b7e8efe0b73e8dc0b38d8e20b37d5020b3696e50b29ade30b1cc88f0b13d0f30b13448a0b04352e0affb59b0afdb8ab0aef31430ae2bcb20accc1e50abd41370ab8f14c0ab1918c0aa3eb5c0aa1a23b0a9084330a8a68ca0a7b67650a6cee630a65b0000a61ab57
  | 6, 4 => 0x1117ae7211106fe01105b1e810ddc7e810c1405a10aa18da10901210105b444e1058ded01055891910539afe1051637610341253102299771007ae210ffb8bca0ff40e500fe9f4770fe4cce90fc1ddff0fb982890fb0eddc0fafd49e0fa621d50f97bb250f865d3e0f7069bd0f6d6cb10f6a17a90f52af370f4ae7d30f4a04650f4159640f4002950f3b04990f30fc250f2d65e50f2b15210f17ea420f1633f30f11abae0efd143c0ef55d090ee0f36f0ed68a700ed4dee30eccb7400ec1ded90eb9777e0eb8bfd80eb726720ea83cc00ea03ba90e9f8b700e9bb56e0e9b7ac70e9214770e88cba10e769f680e3867730e37c0470e1d8d4a0e1b4baa0e0fb3c1
  | 6, 5 => 0x15409d03153a668f1510b00d15104edd150a800a14f1bcea14f1689514e51ed514c05cb214bd47ec14a7d965148be0b914778dcd146ce2921461d1371461060a145f48df145e7f49144f060c1433bce0142bc3d1141145aa140853f713e8567c13e597c613dd9fc213d12e9b13cbbba613ba7a1213b1f2c013ad68fa1383d7c7133c6a4b1327e2a61318681e13025e9512d02e2012abc308129c2ced1269bb5c12689f971263f20b124ecccc122124d212211c2e1211c50d11f3b8e911d8c77811bab9c311b606af11afcfee119d256311907d8f119026c01184425411840d40116a4664116a2cec1156a00f1146f6141145f73011398bf6112c6c611125258e
  | 6, 6 => 0x187aae32186d77461841966d183d5a6b17f792e417f3a74417e41f5b17d5a37a17cc5a4417c61b3817bf252a17b1e13317b15448179b26d317995d65179948a917962b7e1789bd0c177c24c6176405ab1763a58a1756792517464c91173fcca6173694bb173187e61700d71116e6e2af16e4bea616d32c1a16bb093316baab0616b973cc16af075116ab8c8d16a22952169df24f16975cb3168918c7167d670d167cc8771678d054166d21fa165954ef1658ec561632e28a16211341161d22bb1615b491161361f916088e3515ec0d0a15e0e5f115dedfd615db5a7715c7fdf615c6f44315b3eeca15b39e9415a43990159977a915805adf156c3af5154cfe25
  | 6, 7 => 0x1c89d32f1c7f80ad1c54be7b1c4176ef1c294c441c1459151c0d58541c0015e91bdc203c1bc97d881bbcb01f1bbc4c8e1bb968751bad4a561ba21d531ba1ee721b8fec2a1b738b3d1b6fbe001b4acb541b0756aa1afda0361af3c8561adc55c31ac936f31ac0c7601abc21a51ab6da541aadd0301aa3b4051a97ec0a1a81fd6c1a741c741a6782841a5cf2ff1a55af901a473df51a42e1881a3071421a25eb4e1a16c3261a10659619e0fc1619d6c90219c12d8419bb90f3199d01ba19959f82197e5ef6196a692819623c73195c3283193396201930d8ba1914119e190f505f190d8fa71909367c18f2302b18f06cc918e0211b18dff9e018cfda09189e5cc1
  | 6, 8 => 0x2025348720201be1201efaa42014f6ab2005b26220058e8f1ff2102c1fe561881fe081751fd528dc1fc5cb281fc025101f9ed6851f8f9bdb1f63f2821f5c7b051f4ceff71f40d3851f17dbf21eec1c211ee649821ee134441ed293cb1ece25f21ec0995b1e9c9a021e9b5ac91e958bfc1e93498b1e5c8feb1e5910f51e4e0aaa1e2ac86d1e2726741e1805381e0c46771e0863601e0626e51e0051bd1dfbc3551de864821de01bef1dd9bf271dd920911da50c131d8d270f1d88e1d31d7bfff91d6979321d4178871d3d3e0b1d2dda8f1d1dc6b51cf8f1571ced24b01ce17dde1cdfd43e1cdca4e31cd16dd41cb162451ca070a31c9b5e561c97840d1c8fcf49
  | 6, 9 => 0x2406fccf2403fa8c23f0701223e28f3023d2efca23bb8db823b1561a23a8da9423a56ed42379cfa02374b2842359cb942356c79723554b08233b97f0232e78c4230cdfeb2307902622ee951e22ea641a22d2df6222c4df5522c19a4822b0789522abcc4322a81639227f24ac226198422238473f221489002212e2de220e924a220a3b1221fe68a721f6db4421f604ad21f40ce021ddc6d321d2fbdf21d1a84c21cc700121c431be21a142472188b08f21886caa21717a882162a56021546218212c59b221246c46211be8072118a1322108263920ecad1220e7f2a620de3eb620cbb08d20c2b35620b8fef020b6e89d20591a8920539d0c2039fdd72031019e
  | 6, 10 => 0x285367de284f6cc8284a2ff42849052c2843bea02835cc9f282dcb34282a949c2817600c28004e1427fefb2727fe839527f30a9527dedf9d27cc056f276b29c5276560c1275b92052757b597270f01fc26e1928126c89653269ae38126643f9f25fc052025fa3fed25f80f3b25f7356625e02f8325923873258081ff257e3db02579de2925782875256e2f302556479b2555f4722531a446250634d524f9ec5224f0cab324ec46a224e5027224e1134524df4e5224daa1f724d883c224a10cf124a1027f249ac84a2496af5e247f7be22470e64e246f06e0246cf13b246614a82460e340245763c2244253dc244161ba243a5b0c24392a8b2437b8a02409cf9f
  | 6, 11 => 0x2bb11f0b2baa29132ba61b2e2b8d1dc92b74d2fd2b7364c12b7142512b6af1fc2b5a38982b1e6b032b0e17532af24fbf2aee85942ad002712ac237612ab027e72aae1d572aad15d52aa288d62a9912172a836b2f2a7121ab2a538f222a4aed382a3fb2fa2a3984952a24e02d29f2719a29d5a71029c8461829bb859529ba25f829a6912b299f7f96299bfd9b298d3485298caa25298c1c58297a14512970901d296aea64296aa2a92961915b2955d0e12942259c2919605f2911c1e7290c39692901ec2e28f6cc1128e40b6c28d63d1928d4624c28c853f928b9c5e428b23ece28ae58f328a2cdf428910f902890f5572888926328775418286ea3972861c210
  | 6, 12 => 0x2fcec6472fb92fc02f9c749d2f8241492f7ce9bf2f7340462f63aa312f5ad46d2f5554632f40ca032f2775632eff8a292efbabc92ef350452ef1def22eec2a652ee301462ee039322ed1554d2ec539bf2ec03a142eb569e02eb4d7332eb023872e9707072e8787272e7cd2602e60e30b2e5918d52e4c65222e1b34722e10aad22e0e60ae2de60aa02dd139c52dc261862d892a1d2d8292792d7859662d2856d92d0021542cf16de62cee908d2cdff8702cd762ed2ccf3f5f2cc777f02c938dc52c7381fd2c6ef2492c662c0c2c4c6b372c416b822c2fffee2c215c712c1813202c14b9a82c05dd8b2bf875492bf0eb492bedc5d12bd2df372bca05be2bb9ff7a
  | 6, 13 => 0x336bea02335dbd2c3341ecff33410475332c2aed332367b2331dd15033074e5a32fd5b1e32e8d72532e78f0d32c034e1328bae7a327d7ddf326a0669324846b332373a38321281573210d65831fc738231f0897031ed4bbf31e92a7e31e72f5931e4faf731e3d3a031e3716331d8cdd531c5695e31c2f66d31b81486318c7a9531817942316e1dca31678e5631636ed831605a123151db66314ff54731373757311a3d6431167e123113545d310d147d310afcac30f84f7c30b6d5d130b5c36230aee23a309ee0f73096b5ce304aea5f30496369303ee06c303d25b93039d7d0302e19303002de872ff09e262fea6f1e2fe926d02fd9f2912fd7a63b2fd2dc83
  | 6, 14 => 0x381aa4aa38132deb38068ee737fff31037f0193e37ead06a37de11d537d1bf1f37cb91c537c8e8e237aa68d037a0b25c379b103e379a7acf376c92f1376b84e3376003e53742e02a36f60cb836dd380436d3836836b4599336a9d19c3690fcc33672a2a73660eff9365be2433656b45e362799a6362447b53615f00f35ec0e7835e23bea35d0118835972cf5357497e8356e6b02355994a3353e82c5353a4a59353629683535ecd8352f86bc352f1f943520161f3516f3b2350fed0434f0859d34cc070434ba44c63499573d348b1bcb347bdd6c344e3108341e4a89341b2bc134022b7e33b3196833b26ba833adc27733a8c35133a8246833a3e9373390e857
  | 6, 15 => 0x3cefdd643ce9c49c3cd48d433ca71ed33ca620c33c77712c3c5dae1e3c5a89743c57f9a43c3bfe5f3c394efb3c2ffe933c2882643bec28d83bcc4b8e3bb5a3673ba67adf3b9114283b89eea73b7281113b5f91763b5e83983b55f9763b5159563b39d37b3b30ea4b3b247bd33b14724c3af913e33af220203ad916173ac8a48b3ac4cac83a9b4d9f3a75176c3a4270b83a2ff2553a1d59af3a1d1cd63a06c63d39f7395239cee14239b2d81e3986b2243973fbef395c7813395c1039395bddd8395ad2523957f0f8394db3df39442465393e121839322d55392c65ef392292d338d3a31e38d26feb38a29faa3891e6cf3870a9b138657e003838b7dd38212581
  | 6, 16 => 0x414caa34413d4c6c4137602e41344220412d44cf412b7caf411219064108fb004103ef4240e5890940dacac640948682405d83e2404fc9ff404cc21a4029cdec40064df3400622603ff02e263fe676c83fdebcd23fd7f39d3fd7f3723fc106953fbe32343fae4e653fa9a0833fa0f1893f9a116c3f8a70a83f598d5b3f4f96383f4c71583f4ae56e3f4a99a53f49bdb93f28f8373f2774f63f26a70a3efe3e423eadeb833ead3a703e99dcfd3e7fe5593e7a99a63e65ca423e621f5e3e10c2f93e0dc7343e0a297c3dd88add3dc215d83db0bf5e3d8106083d72cea93d66537b3d6089e83d50159b3d42ebe03d3bd24e3d3209773d2fd4623d22d0e43d145b82
  | 6, 17 => 0x44f5d81444cf26c344cc828744bf780944b70f6e44b13dd244aea2a444aa1a8144a20d4d44997e5d447e59e4447b3cf74459c9ea443e78e9442c608b442151eb441e71a9440cf3d543f44b2143d6f0d943cfd02243c7a44543ba91a743b89a5d43aebfc643aa882c4395702a4389e25843883c364364f150434cbdb743417a30432f91934325b9ea4317c1184312e07d42d4b17142ad9c6542a8e89a42a05ae5429512a7428a684742792c7f4274edd64273ddb1424b102242223bfc420c2396420ae95f41fabde641e6cd9641e4cd3c41e3e40041dc42dd41d31abd41bde3dd41aca346419b031d41873d3d41826078417ecd76417ae7e7416bc0e2415b7349
  | 6, 18 => 0x48c865a848c7326148c7289948bd55c348b0502a487acf3348766c384875070d48722dfc48492d544846dbc3483e5dbd4838bac248313fe7481b4fe5481af5714812d5b548094ebd4802432547bdd13b47a0d97c479f20504783d9834777208d474fc30547387099471fd75b471ad20f471959e74717e5ee46fb8a6446e06de146d70a1a46ce3cb846ce0fc846bac83946b5517f46a8c206469b33874693748d4690d053468671a2467bd74a466ff9fd466cddad4659b8c7464544614643fb9e4621a04a461083054604edf645f52ae245eb807645b84e3845b526f1458cc1f94582430245813216456ec1d04557a464455592e24544b58e450761ec44fa5ba1
  | 6, 19 => 0x4ce530e54ce037df4ccd68b54cc45d3f4cb8dc994cabc5b34c9f37404c9e6ed44c988b834c9646ce4c95027a4c65d5454c33c2994be67c544be085e64bd446dd4bca87894bbce1ce4b9d93f64b976b174b6abe094b5333214b42168b4b3b852c4b39ea4e4b381e6f4b2d2a544b29ca994b0b17e04afe4f594aee24184ae7fcab4ae5c8824ac360ef4ac1eb5a4aaadde94a964bb44a95952b4a789b1f4a2e5e214a25cdbf4a2206774a2166ec4a138a964a12bc244a00eacc49f8dcd249eef86349ec303749e1815e49cd1abc49cc2a7249c6b0974982d556497ed62d497e0663495d4fe349514094494d6eaf49389d394918007148fa6fb548ea792a48e4b824
  | 6, 20 => 0x51551b20514f0388514afbea512c349a5102219050f60e4750e4aaa650bbb6b3509b8e2150909a755070bba550619484501ca5da500df19e4fd2ed444fbdec264fbdcc704fb554814fb2d8e64fae1e954f49f84e4f46e2da4f370b2b4f2ec0a04f2090054f06faef4ee610954ee43e474ed3db844ece1e754ecdb6654ebc30e64eb63b974eb4bb144e939b964e8830264e875dd94e8683894e81c1c84e5b26ac4e5b1dc54e4fa2d64e3dd0804e2301e54e1594024dfd2f964dd6d4134dc98a5c4dbf78ce4dba24754da559464d8eeb3a4d8bc0534d88d0384d85ec554d7681ab4d7330294d6527614d3844444d35fbda4d2f73754d1ec4a94d0ee47d4cf25f1c
  | 6, 21 => 0x557fac79552ddcb9552c75a2552bf2be55216cfe551e0dd6551d2426551899895516321b5507ee2f550642a354f4cd7154d66e8754d08a8b54b1b7f254b02953549bf823549253f454820acd5478d4a25457b0ed54473c4c5443f5db54351c9f540db023540d544c53fac6ee53ed5d7f53dd26b953cf5bb253b38b1f53ac35d753a4ff7953a181005391b86c537d0680535a31615342c324533f321a5318a9a35301d3ed530110b752dd79da52d7a80652d594d152ca59f952bc272252a082055291db7b52574dff524454c55235acbf51f1be3351dd5c7f51c5c2db51c2f0d551b50dac51af312851a8e9ea51a0d76e519376b15180a205517837df51778f7b
  | 6, 22 => 0x5ab12b455a9fc0415a73f0b95a49e73a5a395d335a216e345a0e12e55a0bf33559e7448f59cfd45959c5a57459bff6ae59beefff59a2cb24598830bf597c759e5951f166594c243a594028f1593fd15d593e7dbb593b77c9593594a35930d393591d73ba58f5094358f1ad4e58f112e458e8767f58d6bd3a58c466e758af46aa5891442c5890ee3c5874e64657de664f57b7847257a5cc035791343157907cce578d50475780a52d576c7dbe576934af5738c8965737c944572838185719efa156cc48df56b5aad35685465c566e39e9566786c45630b69b562c5968560d8b3155f4d1fb55ec6de555e3a3fc55cf781555c521f955ac2880558c8110558b9a5f
  | 6, 23 => 0x5ef7396c5ef65f605eec64035ee828015ed72e925eb9f9205e8938c95e82695d5e61b8405e60f6035e5c21de5e55f4c85e3f23fd5e348aa25e2d71a45e2af7ca5e1265115dfbe1915df171055df0f32c5dea9a3c5de850ce5dcbce6a5dca42c95dbcc0fd5dabf46a5d8e1c935d7ec6a05d7b1bce5d613ae15d512a155d500d0c5d3962c55d25f52c5d03b9ec5cf52bcc5cb4d9595caf62705c9afd395c93404c5c7dc5185c7abb5c5c712dab5c6fd9925c5ab7365c59311a5c57f5f95c4cb2a95c214c205c14e49d5bf180895bf0e2135bd897fe5bce5bc35bbc13735ba382835b9174b95b9029a65b45a6f85b094cdf5b0253085afbfd435ab3cda35ab38f58
  | 6, 24 => 0x62facecc62f88e4562f1770362bcab6062b72cfb62aae37f62a336de628e64e36280166e6269cd4762523ffe622b5ca06208b85061de89b161d813c061cf413a61c5235761aedae761aa741261a15c4b61919f50617b7bb861727146616cb92f612677396122c57a6107c09560c5884060c081b7608711a4608621bf607d879d60503df06044790d6041b7ae6033473e602cf47e602bb2d3602b50d260297d0c60241215601aa19e601713d9600ef6c15ffd11225feaaaaa5fcfe5ae5fc96c595fc86e755fc81b8b5fc4a3aa5f9250285f922d7f5f86bc6c5f7c856b5f4d19b05f3c4d2a5f3a68615f2b95cc5f1e2d065f1844dc5f1795905f0fb2325ef79c13
  | 6, 25 => 0x686418af67fd1f5d67e9bfcc67d59b0167cfcac767bb5db467863c046780ac726769eab067249b53672492b467040de966e05b6166dbcf3466d9b85166b6f01266b45baf66b248cf666bc8aa6652cd7466401a5e663c0617662eca8e661766a56614bf556600620965f6e0ac65f0242d65ede24265b4582a6590e2bc655629b165333af36516dde86514072364ffcad564f952e764f83f6464f01afc64e98b5864db9b3364a9e9a8648cf35f64490cae64462ce76433af6964211eee64133f8764127297640872e764064d2863f332ba63ec1ce663d9297a63d0375d63bac44463b45f48638d5a01637be9d1635e23ba635863a5634e65f1634bd42c6311a5ba
  | 6, 26 => 0x6c7099b46c680c4e6c50abfe6c446d096c41be696c39e43b6c37d1166c1e438a6c0638f76bfc6b606bed0a746bdf3c766bdcae0e6bc1c20e6bbf9a756baf47616b96c0446b8b12a86b85ca486b6d65f56b40f27a6b31b6cb6b2a49786b0de20c6b0427a86b0314456af4955f6aec66fb6aba7bd46ab66b3a6ab082ad6aac699b6aa0cfc36a92a49c6a8aa5e06a6733406a5923076a55ce2e6a315ce76a147e046a14580d6a0de0eb6a06f38269b99c2a699edfe2699e59ba6995a67d6992f1fd69904ec969828d83697ce44a697c9cbe6975d2cf694ed7d9694a86ea693a634a6934bcf469201847690e17a568ec3d0768e90f8568bc52cd68bb602a68a4a409
  | 6, 27 => 0x717dd9f6716db0fe716c61ad71552bba7150393f7145d3d671413b617138b9207129d10470f8986670f4052970d4104d70c0867170b2846f70a0ac77705de532703777bb7036e9ee703428a2700ee5936ffd2a5d6ff3159d6fef8e606fd0f9ef6fc691696fab95366faa8ca46f95537a6f8f925a6f88ac4c6f6ad5346f64937a6f5fa2796f31bd816f19712d6efe35746ef3d2c26edfed176ed02f1b6ebe87276eb4a72f6e7e30026e4b7cb56e3726e26e1b07d76e13482c6df64f406df384186df032966dc6396e6dc45a186da64acb6d9d1d886d9a55386d99367d6d7de5cb6d5f1e8c6d4d4e426d2b2c406d293e1e6cde323a6cd83e9f6cbe2fff6c736cfa
  | 6, 28 => 0x76e9ae0276d1b77e76cbe63a76bb8fd376953cb476783adc76673571764d3db57620e5b376172a01760ffcf975de89ef75d3e5b9759c6b45759a33fe7574e9ce756037767528e477750eafef74ff1f4c74ef243874de420174dab7ab74b25b2374a6c3a274a3d4cc749fb5f9748465ff74600c87743a3e817434465774293844740c46d573e6176e73a0f698737c3018736f5b05736c3eab734f96f6734dfae17339397973336879731e434272f14e7172e8ca2f72dff52872cbfd80729bd900729bb8df728c9e5672597d80724b81977244ecfb723f03db722798b9721dd9db71e94b3671d3a2cb71d2525371cc577b71c7d0b271bde0a071a3506c718db501
  | 6, 29 => 0x7baeb68b7ba9726b7b9e96587b9d310f7b9971867b5f30497b5e6db07b4fab387b4b6bb87ac4853d7ab6d2f37a8b88d67a8848dc7a5b25b27a4b1ea77a49fa6d7a312eb97a1f25bd7a05332c7a01171079fb89b379ec3d8879e2b90a79e2078079dd590079dc74eb79d088d279cef5bf79ccb5b879aa718a799347b4798df3647980477c796b470479527496794bbfde79100676791004af790d09a378f9079b78e8d0b778b7f6c378b1fbae78aca76e7891fcef7891f7a1786bc3597861f65a783e2159783486df782f5f2277d8de8477caaa5c77b7e21377b733fd77b4cbb177a38b4a7791e5717754ed43774166f27724e3e47720ead2770a4f9f76ecf960
  | 6, 30 => 0x814f248781344b838129060281035f8f80dd239280ce3c4080972c9d803cb9457ffea6be7fe2a56e7fd0ed077fce92327fca1c1d7fbc155c7fb76ace7fa9c0077f7e94847f743bd97f5e91497f5676647f505cf97f1b77477edb93d77ed629da7eb988177e85c4cc7e7f06837e46061c7e13e55f7e071e417dd02c097dcb46c07dca2b207dc5d7a07d9396037d8b883b7d7676fe7d47efb37d2c361f7d06afd97d0413697cf1178e7cd3a6877cbc8f907ca0303a7c9517c57c8685b47c743c417c686d067c5e93d67c3a0e577c2cfebf7c29ce927c1f97917c19adc17c1938987bfb234f7bfafb337bf73e527bf02bd67be9e0127be517ef7bd6a4377bb6c85f
  | 6, 31 => 0x85e8695e85c94d9685b00a52859109908588aaa38584ce05857da009857c1f0b8576f3ea855b4936854fbd9c8542b6be853426e78530189b8527976e84fa848984f0b7ce84897d1084891905847b27a4847422e9846c6b57846b655a845bc4488420c15a84096ec683c6ffa083ba4cf383aa05b283a8ac2d8384daba837590b28373aa1f8367a18b835f294583480f24833b1e33833955ec8336ac6c831e196282f8d9bd82f225d882e7924182e41c9182e32c8482d62f5382c13d1182b2c90582b16c3582a170b3827086178261e501824ee3cb82485160823327268232c4c082257039822251718208b7c081dbbfbc81b9915881af0632818bbbe78167ed2b
  | 6, 32 => 0x8a3cac238a3c48a38a34afee8a3384998a32fb918a20f7f189ff9e1089f99f2b89f2d53c89b15c0e899d1ab48989ed48896bc232896611f28944af478940f92b8923c644891eab4789167f2089089357890600d288cd5fa388c17c1c88b2d26588aa11ad88a2737088824e9c8873b86d886582468856971e884f43e9884bbccc884391e68839d26a8822b284881d189a881ae44f8813f62d880cef7f880afa88880693ae8800480087e6ed1d87bde63b87a95e0f8759faf887567ba78751581487510bca8746ee648727abbe8725c7fd86efd45f86eb5ebf868dead286693bf586668464863f764d860b9fde860a47068601b08085fc2d8d85f980f785f1f61a
  | 6, 33 => 0x9072e61b9059a192904d2b71904447f1902d5b0c90007f718f8e62ed8f8bdc5a8f71fff78f5084198f346e288f193eb68ee9afce8ed127688e8cc7068e54373c8e433bdb8e1d81ab8dfd058b8dd8b09a8dd6a0ba8dc8cdb68dc2b3848db717c18db58bae8da312eb8d91473c8d90908c8d830c3a8d7f83f98d72ba568d59a8068d2dccba8d24e46b8d099f818d07ff868cffc24c8cefbf318cbec0d68ca03c838c95ff338c833b648c3b1f5e8c3175ad8c315f5a8c0b847c8c0271fa8be679298bdcd8448bd3af548bc093a68baf69498ba0a5aa8b8016b28b766b3b8b17a7258b063f438b02f4388ad5f1ef8aafbca28aab1e2d8a6a5ce68a6367f38a3fe2a5
  | 6, 34 => 0x96633cf39656da6595e80a1795e0304b95d7f38a9571b034956c6f3795615a3495225146951f0b9e94d5626894b018d39498fc6b94947df0948d9752948c78079473849b945026dc943743389428c5fa941e62de941c8b9a9405fd7b93ff697693ff32f093bb5dc893badcc493b648ec93a4b7de939e6ce1937184a3935eca149357ba4393492c749331946c93255e7c9323b1059318db6d930d8a7392f9ae4292f714dd92d7084292d67fed92ce1d2d92cd72e1928cdf3892799c56926537e8923f7d6b92247771921e08b5921a1fc2921403bc91d7f7ea91d490a591bfc00d91acbc2e9189f3d391686ef591662ced913ee637911aa93790f9298090c3cd9e
  | 6, 35 => 0x9cf716fb9cdb96439cd7f2779caa4a009c8465919c817e059c80b1bc9c5a525e9c34c92f9c33cacc9c1855a09bc14a259baf0b049b8bfdb19b7ae6749b23e7d69b0f4a7d9afd74e39afc9a809ad98c9e9ac821149ab6f0c69aa5848e9a9e76589a93ba059a5dd0fb9a10a7289a104a2199ef1dd799eb01d999e11cb199b8543b99a0fdce999e90c79976b8ad99760a0899434260991d2f319909568e98d7870b98c435b898b6c04a989e508f9889c47498882a1598709071985c0d849841068e98201f7f97d3aa5997d28eaf97b675a697b1bd8897a7848897a1d54d97819ac3970b19e196e3a6ba96dd0d0796ce581196c3d82d96c237e396a5b67696689a06
  | 6, 36 => 0xa23c424fa227e02ba21a4a53a2121118a201593ba1fb17b0a1f0748ea1cb3cd0a1c1e06ca1b9c125a1b488e2a1999934a11d8794a11aeeb2a0e42ac9a0c25b76a0a4712ba09e519aa0993809a08963d1a0825979a04730c5a03bbf51a0392c429fd83c549fc7db2f9fc411e99f7c77999f672f0f9f64b6dd9f56ee669f3f73b09f21f1cd9ef4cc749eebd0569ee57c8f9ec563979ea3b06a9e8488399e71b9079e63e0649e55a0369e3f62909e271abd9e0b92a39e0591d49dfb5ad39de09ce09ddcd3b79dd5b1cd9dcbef189dc4f2209dbeedd59dbe4be59dbb60d39db267799d977c439d934e2f9d7534c89d6991139d663ad89d35e6509d0621409cfc2e2a
  | 6, 37 => 0xa7d54439a7ce8e1ba7cd8d06a7c448baa7c24ebfa7b0a78ea78f566fa76d1e4fa7572706a75349eaa73e6d1da72b80dea6ea7df4a6e2ee17a6c1e16fa6bea468a69869dca69415b9a66f7140a6543fd2a64a1efda614a7c2a60f19d9a5fed668a5cfc1faa5c1ad00a5a96328a59d2d19a589ef61a572aab0a55d764ba5415740a510f155a5067f7da4fa3412a4f3725ea4eaaa62a4c35583a4bd6be9a486ba69a45089aba441367fa43fdfb3a4374f60a42fc84aa423bfbea40fb824a3f19acba3c5c7bea3ae5b66a3a81e18a35e0722a300fbd3a2dee76ea2ded6f4a2d035ffa29b471fa29a5114a28228cfa2792959a26d4f47a25ed69da250c414a24e61fc
  | 6, 38 => 0xac8598f7ac71a12bac68ddf0ac588d2fac39d305ac251fbdac05ab1fabcbb087abb061b1aba30cfaab99d814ab8cc1f4ab7fdbfbab45a4b6ab2990a2ab1fba6eaafb7ec9aaf7ad3daaf24262aaedff06aace60bdaab97e14aa92e9c0aa8e36acaa7ecc3baa69f2b3aa620a34aa5bc1b7aa4ba25eaa2e5e7baa1595acaa00a8d8a9fdfca7a9fc9d9ea9f9ce0ea9d58173a9d2ca8da9d0dee0a9af9b4ea98e344ea98248d7a92db916a915b5dea9145506a908e89ea8fc3611a8fbc730a8d3998ba8c22474a8b7ff0aa89a1b07a890f89aa889f1eca8861101a87b1669a863b72da8483e18a84247a6a84082e3a835cc5ca82adf34a8133496a808a4d2a803451e
  | 6, 39 => 0xb49b002cb485d2d5b482ffe8b46c53b1b4601447b45c8f06b4430b6db432ff91b42b0232b41d5321b3f16906b3d0ece6b3c41c7cb38eeffab348e5dcb30fd224b30c895db3064f19b3021bf1b2e4b1d1b2b59ac7b2b1c5a5b2ad1d0fb2a179deb2680911b260a4f0b250325eb216ddddb1e815e8b18db1a6b178748eb149f06cb10769c6b0ec6b64b0b833e6b0b3b2e4b0976a54b088540fb0412406b018f9a6b00c8a69afd9070eafba26cdaf54f874af4a9b9faf05ed80af047dcdaec8a97faea3c356aea2994fae9a8418ae6f8ed8ae62339dae5f4788ae1e3989ae114b2eae0f20a9adf58da3add09209ad86a1eeac921d94ac874425ac86d0f3ac867ab3
  | 6, 40 => 0xba73dc2dba64b26eba55799fba1cc8c4b9e80509b9e1dd82b9c4dd0fb98347cab9748ba5b97422c9b9653685b946383cb92bcd09b9011766b8fd6484b8fcabe5b8ed26a8b8cf97cab8c8a771b8b4fb80b8ab1332b8a3b440b89dfb25b89898bcb88f33f7b88ea69db8895c3bb876e661b8729e48b8718e0db85e936ab849ff20b83a38f8b82c40d6b7fe9d30b7ef851fb7eef050b7e386b6b7d107d4b7a5c1d2b7a047d4b75a02ecb73f3a50b73049c1b6f7af7bb6f362b7b6abc9b9b69179d8b641a2edb63379e2b62e8f91b62bf274b612a53db6060a8cb5e1ff25b5dc8b17b5da9890b57da4f7b4f49eafb4e1f478b4e0e8d5b4d962f6b4beff3bb49e51ae
  | 6, 41 => 0xc1397415c12b0d76c110c492c0b000c2c0a126d9c006c16abff68d74bfe6efb1bfa40df9bfa22a17bfa1cedbbf89c7f4bf3e5945bf3de6f0bf353697bf01e8c3befe90abbef40addbee64306bedf5475bedd0e47be960ad1be6d2a71be6a6870be5fcd6abe5f9947be566dadbe3bf042be339b1abe2a2a76be11f8c5be03afacbdf418e2bdc4769fbdb77e4fbdb61315bd930f95bd5b7fd2bd38e331bd0cab43bd0185d5bcd5b388bcb1cb9cbc9e9c8abc7fc01dbc5e8a50bc5d74a6bc57482dbc3e4c92bc375aabbc222d87bbf75846bbf4d41bbbef970abbc6c51bbbafb345bb527befbb3b64f8bb1f05a2bb052982bae8d2aebae274b6bad405dabab44806
  | 6, 42 => 0xc80c3c49c7d7ba26c7d0dc35c7b282e5c7aa7151c79b37c9c762f157c7378ae8c73148d2c704ef0cc6e637b5c69d605ec69d17f7c6642a45c6623864c660c4d6c65c4643c64f99b9c6319a54c62589fdc6226034c61f096fc6188826c60b81e3c5d05d84c5c2cb64c5be59adc5bbf161c582e40ac5610694c552a0edc5249b34c523b194c51cd588c512ff2cc4f6a4c9c4d0a546c4ce395ac4b95fd2c481a75bc44d69c6c440a8b8c433fe17c4326895c3db0b69c3ce9304c3c4a733c31d1088c2eb7e7dc2e8adebc2e1dd5bc2b74169c2b31839c2a90616c29255f5c2814172c2346641c2305df4c22b10a1c21984c4c1f4661ac1e46966c1c04571c155b392
  | 6, 43 => 0xce21f219ce162f01cde16e61cdd812b7cdbe907ecdbdbed4cda92b94cd6fdb41cd61bf60cd32d22ccce411efccb2b361cc7c1934cc4535e2cc27e28fcc203475cc10aa7ecbe42abccbdd86bbcbdb091ccbd751b9cbc1ebaecbaca222cb9616a0cb517c5ecb3b0f8acadd8f14cadc2f4bcad7f953cac2c45ccaafc7b8ca9fcffdca907228ca904483ca73a42fca68edf3ca618cb7ca464dc7ca2fbca4ca282544ca205e48ca1b1d52c9fe6402c9c864dcc9aabb83c99de8bcc974be15c95c39cbc90bf016c8f394d3c8f31ef6c8dd9256c8cbaaedc8bf4a13c8a7e1a1c8903703c87949b1c8786d9fc868111cc860b84dc851abc9c84a8f73c83cd241c80c58dc
  | 6, 44 => 0xd564d08dd53e551fd532461dd53029a1d4ee0971d4e2125bd4d1b38dd49bd191d4610cb6d447392cd4232651d3ffc788d3e60002d3e5367fd3ca501dd3b6182dd3b19d9bd3a9c93ed39de106d39674ddd3698e6cd34edbdfd31921fbd317de02d30bc7c6d3056cecd3048b29d2c0fc5dd2bd3c28d2919a78d2859f2fd22ae448d227cfcad2109476d1f4bce8d19c6ca2d18f0343d185c6bdd110e7dad0ffff6dd0fc5b3ed0c8493bd0c194a2d0b9f031d0a46cc1d047e84ad039ea70d02ede41d0298360d017d9a5cfe2359dcfd691bbcfd1fae1cf52d3cacf42f57ccf39ecf7cf32111ecef9d8c9cef79acace8b280ece728219ce600512ce4d646dce333a27
  | 6, 45 => 0xdc7651bedc43c788dc3d214ddc122769dbf5e00edbe8ad1cdbc40c20db6ef1a1db2e2ecedb25d006dae63fd3dae45393dad7dbf4dac1edd0dab50aebda99c636da972b08da61097cda5a9075da4d8ba4da43f0dfda41df7cda26a584da1066f3d9c3a903d9b46e59d9ae25dfd96a2915d95ea688d95b4f02d92cb903d91afd92d8f764b3d8f6a8aad8e85ef1d8d7a3bdd8be380ed881d080d879cfbdd8792186d8660167d836fecbd831bd58d7f0e98bd7cc4382d77bc1bdd77bb035d772e7e2d7533556d702feb0d6c87b60d69dedb0d6830cf9d667bebfd658f0cad61b1bddd604a041d5fc9aafd5f7c86dd5969ed1d5937fdad56daf1ed5691625d567212a
  | 6, 46 => 0xe42bfb8ae426eff2e414bbf7e40c10d7e3f3ec87e3e963c0e3c02ca8e3ba3e4ce38663d9e37019cde369ec32e359a516e3442b05e31540f8e2e3cff8e2de9862e2cf6e5fe2c83763e2aedf67e26e7be8e26a5827e2423db9e206dda5e1a59291e19aac76e17fd13be17cf3aae172eeaae1721471e14e49f5e146f5c0e1204fb3e11a1c87e10470fce0bb17b7e08a700ae06e8c87e0433c71e019a9f7dfeb5d55df817c55df4c183cdeddbc76ded3701adeb912a5de950d8dde71e280de4bbdf3de4a6d2cde41790cde2a61c5de255a01de23be71de0d214addcacf37dd985b94dd8e82ecdd824a7edd6c3f11dd16a8e6dcf6a1a6dcbe37f8dc9c5d5cdc86efc3
  | 6, 47 => 0xed9c5256ed82c8f7ed300a86ed2b8daced2150faed1c51b5ed0d4c9cecfbf224ecfaa420ecf91ba1ececb54eecb6d1cdeca1df11ec78deb7ec50bfc5ec4f6771ec4a9ec2ec1ff04debb14d13eba66e18eb875b68eaf07693eae7b358eae2bbf3eac41f55ea848087ea5be46aea4fbf78ea3e0ea4e944573be8ec51ffe8cb0f95e87a63dfe854bc93e85456dbe820cd83e8176fd1e7dd4f3ce7ae4b3fe73bc57ee733844ee73356a9e6bf584be681fcc4e6717f60e6610035e63fba2de6370f2de611faf8e5ee1bd3e5d120dfe5bd9b56e5b22cbbe5abf055e5a19da1e596a6f9e5817194e5769ed1e5675af7e563b9c8e55a38fee51fae49e475c3f3e46fbfb6
  | 6, 48 => 0xf49a8a59f447528af4316f84f42bccf8f415fa08f3d51d2df3b79a3ff3604112f34a8c37f30da52df2ddf5bbf2bd232df29d61bdf29ac63ff232ff32f225731cf1fdc1f2f1e2bf5cf1bae73df18ff8d9f17e3a7cf1760887f16ad892f160a8bef15fc7d4f1454ba8f14177b6f126ebd8f0f66ff4f0d92c11f0c1c55bf0a5dae0f0a44ed6f08848a5f07f0d48f0720b15f04164acf02cfcf1f023e706efb35c0cefafcc36efab9bd8efa3d8deef9aefa4ef7e6721ef6fcf43ef673538ef510d9def44e89def3bc630ef34bf82ef34ac9eef28b155ef24002deef2eef5eed961f6eed372a1ee97cf0eee57dc76ee39e296edf168c7ede756a4ede55609edc9dc3d
  | 6, 49 => 0xfe7cd751fe6ad812fdff4cebfdea07e6fdbeb438fd90efc9fd86799cfd7f5b12fd46f90dfcba23bafca4f3f1fc90ce2dfc7ce6d5fc56f507fc3653b7fc248e7bfb6d2ecffb67d3eefb515e57fb329154fb2dcd7efb0b9822faf34a05faab3b92fa9c96fafa762daefa319512fa17f70df9d3a705f9d33221f9bc9a75f9b6ab8bf97d6cfdf94cca66f930b652f907a172f8f623f3f8e89f04f88bbf42f8671e46f857a37af81d57ddf7f87e67f7f074d9f7e56a42f7e42d0df79eedb0f71959aaf70cba9ff7003c3cf6dabf3bf6d63872f6981e4af691179cf685e130f5dde8b4f59a76d9f572381ff55cb6a8f552d94cf54551aef524e2a6f4ed149af4a3e3ee
  | 6, 50 => 0xffb19477ff86e21eff6ba0c9ff02e9b1feddbcadfea96ac6fea5eb9a
  | 7, 0 => 0x35871b40335143e032ca92b0321e57202fd533102fbbdeb02d7e51b02d3625402a4c08f02a36d9d0298fc7d0280d1440271d84d0265ec62025c71e502428f47023de7c8023cbf6c022109190220bdc80214279f0212a70a02109fe60206cbee020343d901fbc65e01f5e8be01e1719001c3b20001bc27bb01b5fa6001a5ef43019a2baf01978693018fd052018e690b017af30c01770a73016d7b82015f401001578abe015084100142d29e012d94cb01271ba70122554d01189fc600fb7f9100ef500600dcce7500d8952600d64fc300c2deb500bcc88900a589b600868fed008025c00058a1100048bc1c00400e47002f482700161144001528ba0010041b
  | 7, 1 => 0x761163c07493bb1073325e0072f2891072d26b0072570d406f03fa606e5e20006d6f34b06d1977a06d133fa06b53e5506b4747606a471e506a2a037069d9d16068d4b130672c3e8065df0bb064820340630021d062c153d0620bd3c061848aa0612365d05f6b71805f1fdc805d44a0605d2cb9505b2eac505ab6a7705a7c76305a6943005a31ed905982820055450540551f2ae0544cdf6053af48b050cdc2204fa6d9d04e70ca904e6fbac04e13ce004dab32c04d7638104d4175504b2361a04b1bc0e0499b2c10483261b047e8d150474d6a1046f34830463370a0435b541041cbc31040dd74d0405c08203dc30aa03c7bf7d03ad58cf03a7a7ad03887dd8
  | 7, 2 => 0xb0d46330afaed940ae4e73e0ad79ab60a9cd3050a7f9faf0a6e571a0a5db90d0a57f2870a51d1c70a3a77c00a2632930a01adfb09eaa0c509e2d34409e0494209de1ff009ca2bd409ca1cde09c9466809c0832d09bde8e109baeccb09a8b18809a12a7f098a0e81097f42550975e90a0971ca1b0964659509620eff095d505c094b9571094a91aa0931d263090422d808ea08ce08c5232f08c04d1d0886a73e0883b66b087d4564087547000845bc5108359101083116ee082cbfe4082b9e3d082a1dbb082993330821c8800814753607f8a01807f22e4407e5dbe907e5086e07e0835907c8d1c207c6446507c366990798ef0d07983db6077c2ca50777a26e
  | 7, 3 => 0xe61175a0e5b61820e5684bd0e5391860e4dee2b0e4468b30e41de8b0e418ed50e412b550e2bde830e1170b10e0dbeed0e0b84730e0866650dffa0f40db9ad4e0db61f350daeef0b0d9c40d60d709ee30d6a41550d49920c0d31a8270d30ac4b0d22569a0d20e65f0d1b61d20cfdf2310cea80400cc90c110cbdffe60cbb9b490cb7b5170cb2e1170cac17b70c76b2fc0c7515ce0c6e35b10c6a64f80c5be1980c4e5fdb0c42c18a0c3ea8590c3025590c26e5a30c23ba7d0c1f09b30c1ebdea0c1de1fe0c11c00d0bfacb4f0bf1fbec0be15d200bdcaae70b75dec60b56d81a0b54099e0b39e9e50b3452190b2d9dd90b29ade30b2837460b2284d00b1e9201
  | 7, 4 => 0x119bc96211999682119629ee1182c6e9117f96bc11755fbb1171a556116dac2011514c77114ab62b1145f400112ec5f5112c6c611121d881110084d010f945ef10f5763010ef39b010c9a57610ab151e108cbea210873aff1082e40b107fb680107eac71107e292e1056c74b103db42410391595101cf31010159e750ffd599a0ff3adc60fe9b4720fe714110fe704c20fbfae4e0fb89c5c0fb172a50fa5885c0f9f8c4e0f86f6e30f7d0cdf0f747f2a0f713d840f66eb650f5e8c8c0f4d50c40f3fdd8c0f3fbb250f323d150f2b4f9d0f27162b0f1d478a0f0bff150efd52c50ef660410ee9a55c0ee047db0ec14a8e0ebe706e0ea83cc00e7b5b730e7ab344
  | 7, 5 => 0x158342ca15613a2615601312155737d0154ef378154406d0151d519914fdeccf14ec65cd14e6f9fa14dfbbb814dd730214b7c4bd14b70344146907d9145be6f1144b07f4144955d91425a526141e21831410a821140c94de1405c61e14036ef613fda56313f3fba013eef65413ec0a3313e81e5613dc992013bbab4f13b4922613ab2e5f13a260fd139e8f96138eec7e1379a20f136596861357233a134ffb8f1345c7c5133bd655132f46dc131b9fca131968a613181fe312ed65f812e220cf12d9123b12c11e2012819f61125667471255565b1229b7271218d9d31213dc73120cca60120adf5211d202d411cdb06811cd590511c9fc5911c1c92211bf5677
  | 7, 6 => 0x194f647e194efd8319324a89192783c218f4e10a18ec5cbf18daa2e418bc18ae18baa09918b812dd18b4aa2b18b14b64189eabce18821972184376711838f4ae182077a417f0c40817c2485d17bc20f017b9ecc71798af281797853417919cb6178cea6b1788ef50176a6ff91769b97017460c8c17345874172babbb172893b717155a3b170f83a916fc749216f86d1d16f1fadc16e6092016ddbd6216d6e2c016cf970116c879a316c7550716c4ecbb16ba8b8c16b5a5a316a13f01169ad4dc168d303e1663abc2165fb78c1656f99b1635ced6161fa33915e6d93415e4bcb815e3d4b915c20c2115a9cd7e159e41e5159c89ed159b56a6159b4cde1585b988
  | 7, 7 => 0x1c7573231c6d03511c1695531c166f5f1c055bee1c02e4e51bf4b44a1bdc203c1bdb1f341bd07d241bbe9c6f1bbce40f1bbc4c8e1bb8628c1b9b06e31b92f38f1b88df591b699e021b67bfdb1b60776d1b5aa7ce1b4f49211b4e594d1b4bbe1f1b2cda2e1b23c71b1b0f238c1af7262a1ad576b71ac7ece01ac71a951aa585c61a939d131a90886e1a8db47d1a7cb64b1a70570a1a35d2ba1a28899f1a2448241a1fbe811a0fa1861a0a201f1a0397ba19f944a419efb6be19ed676819e4b47719dee4d419d0341219bfab7f19bb5a8a19ba77fe19b45c2419ad128019a1be1019988184198257a3197692e61972931919728323196c97d4196926bf195e4838
  | 7, 8 => 0x204cfb9c202b40b22009c0212000ab531ffae1ea1ff253b41fcef5c61fb1c2701facd7a31fa9b9161f9210cd1f90ec081f904b671f8803311f7fc9261f7cb4601f76c01b1f4a28031ee942851ecad99b1ecabe321ec8714f1e9a33da1e96e8631e8931f11e84ebd11e7be4001e6c474a1e670a781e6345d71e56cbc31e4d154f1e485f791e3063461e2327cd1e2098c81e1b2e8b1e0058df1dfb146c1df4fadf1de01bef1dd816c61dd645d51dca328c1db36f6a1daf8ff81da5f56b1da432d71da3b7e81d8f9a941d7fe65b1d64beba1d62b3051d57bc371d55b2851d2295f61d0e39401ce465f21cd131811cad9e801ca711891c9476741c92106b1c8242da
  | 7, 9 => 0x2426ef92241fc99b240bed8924097eca23efb98523e1233a23dcc04023d1cb3d2399309c2389cf18235586412352cdb5233bab092313969e230cdfeb2304dae022c0922a22b0f35f22a39c5a22804cc522714da7226f3018225fbea4224a074322148900220e62f32205b905220099e721f77ce121f604ad21f5914321da66e821cdfa6821c61c1021c043852185dc3721701c68216e73c521677a51215d5ec32156c9272148853b213b82992132b0a6212934402118d8ca210940e42102b3f420f24efe20e5768320dc8f2f20da045020d8c76720d2eb0020ce3f9320cc637820b6d82820b6443220b14afe20a37ff7208cb324208660b720814bc420805a1c
  | 7, 10 => 0x273eed21273cfc3b272db5f0271ed4c82716b42b2715934c270d81782700e36326fcb41626f5927926f3a08026e2372a26d06c1026bb68d426bb045c26b6092926aab89b26a3f89e26941af3269314442676ef69267008bf266a556d265099e3264b3a10262fc188262615ab26216ff326144d362613f5a22609b8e826081cd325fd7cc625f87f7325f197ff25e713c925cb6ad425c92d8825c7d53c25c6c31e25c5d19325c5372925c4720925bd0caa25b7586925a5bd032599745a259918d025836aef256512812556479b253426f5252046d72509f80524efddb624c4815c24be376824b28a9424a5a1512485e17f246f06e02461748c245d725e245c9449
  | 7, 11 => 0x2a9ff2af2a9e670e2a9ac7da2a71ab6e2a5f79ad2a335b0a2a14a16929fa197129f280bd29e3d32f29d7aeeb29c9501129c16b4829bfe79b297400f8296a5532296764912961a883295b3541294551f02935e746292ef6f6292d555f292cb8d42920d6ee290b947c290449ee28f432d328e13c0c28e073bf28ddc17728a28008289b697328992b9b28988d05289037b8288ca76e2880dc40287632fc28708577286f8452286eb3dd2862de56283f1c4d282ec36b282a97ad28196a032817f98f2806745a27fcaa7f27e8176527e7e9c027e243f927d6774d27d0218827caf8d427bcf2f7279545952794709c27900bf32787b39d27872db92773e48627591a1a
  | 7, 12 => 0x2dcf7e872dadaeb82d99ac852d918fad2d51abe22d1a98902d189d522d15dbf32d1399f12d06d5182cfda1512cfd4cb22cfccc982ceec5e32ceb381e2ce31b062ccb19e82cba5f7d2cafca952caf433d2ca5acfa2ca409f32c9c92ba2c9c3fd02c9aed5b2c81bcac2c79ea952c60eef42c48fa9b2c1be5ab2c1b9ea82c18000d2c0d41422c05dd8b2bf8c3742bf2514b2be357312bd39e862bc312f32ba509aa2b931ec52b8e1d652b582c9c2b55b7142b3e9fc02b39139e2b35dc852b351a482b32ee6b2b2a190d2b1d2c9d2b184a402b1635bb2b08aee72aff1c0f2ae3339f2adb479b2ad00c512ace4eb92acb0ae02ac1bcd92ab8d5e92ab0e0152aa95048
  | 7, 13 => 0x311656bb3107d3ae30f9ec0330e763cc30dd63b530dac11430da716d30d1cdf530c9794130b5147d3092a0e23074800e30631aa2305d12293033c9c6303247ff302c87ea30228a36301ff8713005b5552fe93fb52fdd446c2fd893442fcef3112fcb51632fc59b482fb4080e2faa7f832f9ebac62f7e29e22f775b232f6289282f543ab32f4c62252f40ca032f3d7c162f3d511f2f2e73542f2664432f11aa292eff80e52efb82ef2ef725142ef590472ee6a1a12ee11b4d2ede5a1a2ed45b9f2ecc80d72ea605a32ea3657f2e990a8a2e8cc1e52e7580902e65c3952e46958b2e2cb24b2e28a2bd2e1f778a2e1add622de957162dddf23f2ddbe4da2dd5e411
  | 7, 14 => 0x353ffe89353bdb3935389f973532e67c3515066c350e8fef350a59ac3509393734ea9d8534e1759d34d143a234ca8d1f34c730bd34c4dcdf34bde41134aa393b349f59433472477e3465f32b343e0ef5342a56d8341e4a89341b2bc133f8bf9833f8b6f933f36b3633d9a15133d8322e33addc96338c9ad2338b145733475c2c333fecef332b6cf03314b5ff3311e29233102a5c33036e7132dfb21b32d4864e32c69f3432c2068732be679b32b5b0c8329103d0328bae7a32887c6f32515a14324a7e83322a4df63217679231f242ee31eb022d31e82b6831cf710831bdaf9d319d211d316e3c87316e1dca313eddd2313cdbbc313a96b5313737573123b955
  | 7, 15 => 0x39172b0f38f9f1d038f267cf38df448338de45a838c12eb938af98d73895e6533893beba386ff2923865c14c385f36ed38326dc1383115dc382fe4e4381516bf38069b7a3805db1037ffa65537f723b837f1618c37f131a537e65f7c37e2065137c08b4037adfd01379e3980378a8f7f37808de0377da855374897ec374100aa37373b89373557a1372daeab3729f273371be0213705812c36fb12e036db17c736c497c636bc996336817d76367a385236727dff366587a23661bf25365515103654ef19364f09f0362f48fa3622fc1e35f43c8c35db239335d975bd35ccf2f835c0614c35bd33ca35937adb35907712358f846f356a9e693551a0293545db6c
  | 7, 16 => 0x3ce6363d3cdef75a3cd921923cd54ec73cc208833caff5e43ca896f23ca51e343ca2ddd73ca233863c9c12de3c83af333c7eb0e93c7923253c7780fa3c6f81ec3c6977bf3c5cd0913c4249073c33c6be3c05e1c63bed95723bd5ea863bd23dc43ba52a863ba453603b86ee0d3b749aa03b6671ed3b62a3043b5254473b43414d3b1fa0fa3b121d523b0bddbf3b0b4b273afc922d3af694ca3ae628293aca73853ac456db3abca5e53aa265f23a9a5db33a99cd023a987e5d3a8e31643a8c8f6a3a8916763a7a6f103a76391a3a4ffc3c3a1fbb533a046aa139e6e1d739bfea1039bb472c39925444397606263944bdf93940525939322d553924d043391bb15d
  | 7, 17 => 0x40587af640557fc240437f4a403b753540221f26400d5dbe3ff9b6cd3fe7e9e73fc572b63fbcee743faff2113fa021c53f9fabee3f87baf03f6ffd453f66d0453f633f803f4eb6553f2da1c53f26a70a3f25e83c3efbbcfe3ef1fe203ebd6f7b3eb986163eadf8b13e9e9afd3e9204e53e7774b13e682fc53e51fe3b3e4fe5173e4c17523e41d5433e4191e33e4085f23e373dca3e294fff3e22f7d83e1dda913e1a70753e19f81b3e1439d73de6cc3b3dcf396f3dccbcab3dcb47be3dc8296e3da834923d76d3cc3d74d0bc3d6f2a1f3d6c849b3d6b71c53d50159b3d4d12c53d4b1aee3d323d673d3209773d1bf2473d1bc8603d084ce73ceaa2313ce909e2
  | 7, 18 => 0x44abab8644936abb448c6f9c448b58424488eff64477af8f44779614446609b64452afa3443651f84432a982442da5b0442c5ec64428d91d441fad5c441e71a9440ba00843f9082943ebd26343cb05f943c11da543bdd24743a70ae543a2f63d43a00a7f436960f94366279843546aa6434d00234345c110433b59b6432efcf84328f2a34310887542d4ec9142bb5f0542a809fe429d17f4428ae6334222f01b41f959c141eec1fc41e2d43441deef1b41de964541dc42dd41d3439141c7695541c764f341c7521f41c3487d417ae7e74177f9114173da3e415b734941588a444133469f411b4eb740fdf0b840fd5c8940e28a1e40e06b1a40ba3bb3408d53e2
  | 7, 19 => 0x4869a69c4864ec2d485d290d485c1743483e5dbd483be767483a61304833548e481eee8f481d4670481af5714804f0f947ea9e3847ce8f2d47cd22e347bdd13b4798a9824795b3e1478cd288478a6e5d4765a89f472f49f74721384b471e1eb2470552fe4702e8f446f3f1d646e0545d46da15bd46d9577146cfadf846ce3cb846bc259e46b17d4546b0993046a5aa9346933c58466217a946591730462698db45e8d46945e42abb45e428f445e12de845d63c9845d3dec045cd2be045c3f60045bcf4fc459d1a4f459a7aba4596a309458c1b08456f150e456ec1d04566213445661be6453c02594537953245361a9f4512459e4508ab2444efaef644ae2560
  | 7, 20 => 0x4c7d50514c7ba56a4c7ac6294c24813e4bef9b8c4bafb81c4ba328f34b9779ef4b976b174b59e9114b4269114b3efbe14b355b7a4b3060ba4b21817a4b1a58174b11a0814b0f0b5f4aee95694aec03d04ae809a44acc8af24ac781234aaf9a9a4aa4504e4a9fd4d04a8e4a264a8332e94a7942af4a6dfdfa4a690cf74a5567234a4f4d0f4a4a12264a4801a34a43d3284a0bddcc4a0a94454a00efde49f48e9449d837ae49d083f449c53bd34985e5aa497318634971e1ec49693c0a495d70bd495d4318495a2b5d49486086492a2f2d4926b5104923bd0d492238204900d45548fdf2d748cf479448c4501b489636af4887d501488041ea487da52d486b9cc5
  | 7, 21 => 0x50f73d0950f4e59f50ebe3bd50c9b01150bc4138509f8ca350744dd9506a9b6350654a6a505a4917504b97f050383ce050259939500d7a315000697a4ffb3acc4fe586c24fdd382f4fc6ce604fc4320d4fbcef414fb908ea4fb750c94fb726354fab41c94f85907a4f74e8544f67ad934f5eb06e4f2ec0a04f1c75a54f1818004f0819274f06e9054f028d144eb9b44b4eafe4014ea27c0d4e8a2c674e83672f4e832a774e532cae4e40162e4e3c11704e2e2ce84e112ff04dd683584daa25224d9909e94d97cbaf4d7e05184d70021b4d1a63024d19ae644d10dd8a4cfebf194cd2cb034cbeda754cafcb164caa099a4c95027a4c9039a14c8b8f134c7de44c
  | 7, 22 => 0x5552ad4f553eb09b5539a68b55003ca554f9d62354d46c4554bb11625494216f54920a80548c96bc547d8254546eb6745466d4b05457b0ed54566bc654351c9f542a9fec541cbc57540bc72853dc75bd53c3f8a453b1962a5391b86c533d603a53272c7c531f29fd53171c8552f219fd52dfc42352d5d4c552c780f052bf5a8352bc8da3527c3a115270f6e452668dd052652dd5525ccee8525043505244b9d752444baf52368d01522087b8520b52db520a8f8352084b2c52083abf51fbbbb351fb892b51f6be9251cea8ce51c75d8e51c4dc135196bc785174bdf351682e7a515e990d5148472e513f899f512fe88d512c6a72510295ac51004d2d50fc0177
  | 7, 23 => 0x5a46de9b5a0964c259f327c159ddc3c659a59285598830bf597460c85954abc05943b16559245b2e590be41458d6963f58b5a95e58a7d3995874c9ef58612ef158543af7582c129a581f15af580cf4005801492e57ff1ce257f2156657e61a9157c5e87c57b15e3257a4a25257a04757578e7901578b36a357607d9f573a319057378c385727e9ff5717228e5710d06857106ce85707a8de56f51c3656d3c25556cdf0e356bf5a405685805356713ef9565e118d563fe677563a3637562ecd41562c12685629aba65618d38c55fd98a955f85bb855f8209255f7ea8955eaa36555dcb79c55d9162255ca845455c4e1f455abb4085582580355676c7a555672e1
  | 7, 24 => 0x5ef22cfa5eba33625ea7c8325ea5e8815e8e6ebf5e7f55035e6d15f35e6a7b7b5e61b8405e5e18185e5c21de5e4644e35e214a9c5e0e26fa5dfe856f5dc894b95d9c625b5d97f1e35d6817ed5d470a605d2b433d5d186c365d16f8cf5d068fe35d03c1395d03b9ec5d017f515cfc47655cf0a9455cd1355d5cb8336e5ca780675c8710fc5c8704475c6db98c5c69bd405c5b81815c57e9525c46243c5be877965bd1ec345bc03fac5ba845b75b78285e5b7034a45b60eb4b5b540e885b1760205aed0b785aec2af05acd5e125ac4f8ad5ac4d79c5aacd4df5aaac4ff5a9cf1fb5a9b5d1a5a96d7c95a799ce85a6e251a5a656b815a64b4d15a5e18b75a4d1c11
  | 7, 25 => 0x63d45e7463d1e19963d0bb3c63b1314c6397fc7263965c286354dce7633cbe4b632d205c632afeaa62e9c1c962ddcc1362d8cb5d62d6318562bc2e5c62a26b28629c8ec9628be68f626faee76250a0a56245d479623567bb6228a12362284e6d6211d3f661d1e15e61cd3b2561a87c9561a5907461a52bff618bb553616d20b0615be73e61597ca7613ba4ef6119697a60e6fd0960dd91ac60d3573560cfe67b60a817b6608f820d608f010960656e9f6061a65e602bde88601d50b960171470600403e25ff7d54a5fef18d95fecffb25fe54eea5fe1aeb85fcd3a315fc96c595faaa4325f79b28e5f5f8f2f5f51c0685f4dc09b5f13a1b05f043c6c5f00935f
  | 7, 26 => 0x689eda7668832f49686021f6685e4d4968571614684bfce06835c0a56826a75267f8cf3967e36ec267d1992867d0bec567bb7b7267adb0e3679e3ab8679c4559679b211f67796d5c67729a9d676ecee46767de4a6742a7d3673d759c672c09646722c0136722ad00671a23aa66e46e6666d4511166af1a9a66a96d15668c788066759eef6661719b6658320f6653a3d96650e12d664adcf2664a2e4d6625159d661766a56607678765fdfdb165f1537665dd7ad365dc67c36591d354658fd57365819eda655c4e5a6515765765152ad3650c7800650953ae64a341b264a33d0b648e682a6460e361645e3d006455bf086422721e63fae43d63f0400763e0f038
  | 7, 27 => 0x6cf10f6b6cdf4af96cd1684b6cc833996c9bff746c98362e6c8b83256c55edd46bf616126bee0e686be231ee6ba8875c6b9ca6a46b8495886b58ac7e6b45dd4c6b3804a96b373abd6b36f6196b3017626b2864856b1e54766af2ed266ad9b6196ad963c86ad492366ac987926ac5e7666ac103f16ac0491a6ab0f7fc6aa9d6126aa0135d6a880e476a8773836a85f1cb6a84d0106a6c21046a6772746a4b76f66a44d0bb6a3bf1df6a3a5f1d6a38ec4f6a25233469f45ddb69f2fe8569dce74669bc6b2669afba8869acb95069904ec9697e6e45696f1b896954d6016930317d68ef514668e0d73468ddca6368d40ef468c3f13e68bf569668badc8d68a4a409
  | 7, 28 => 0x7196453371817b4e715adeae714ed3937124adf071155ac47114f9d6711403f871045df270ff86d270f7e40370e3dc6970db175f70cd5ae470cd1cdf70cb784070be6121708c395270827fab707543f1706ce1567054c9d170504f307037916c703428a270322b677022b7e4700ad3156fef8e606fecf3326fb6c1d86fb2fb396fb0589f6fa5aebd6fa45a446fa3a98d6f696a4a6f21cbf56f1f7e7a6efc04706ee6355d6ee55b736ecf3bf56eca46f16ea95dc96e9f61156e9604b16e6dbd796e49775d6e3433cd6e238d186df1abd96df0fec26dd1c0936dd189666dc7a70a6dad1b0f6d7663b46d71deff6d567dbe6d1b550a6d0d50876d041d796cf69bd9
  | 7, 29 => 0x769725a0768fb0a3768d3e1e76883f0f7683bf93765f42f576539f5e763353c57626e89d76191fca761777c47601dd5b76010ff075e8794b75dd0ce375d3e5b975a7bdd0757b5f077579e8487577282e75651cdf755e16317529db257510a00e74dd2a1a74d7696374c6a80d74abd54f74a1e06674a14e67748985367484cbd37482deb274515eab7415db45741250437404923d73ff5c9c73e5a4f873d1733373ca105f73b91fc173b7125c739d6ef2739605b4738a87c7737a9ffe7370e283736c17ea73536d5d732cb9517328641773238523731d845a72fe1ea77293407a727d876d72689ba7725cc5e471daa3c271d3a02871c7dc1671c573ca71afb552
  | 7, 30 => 0x7ac9b1e87ac3e1087abc96d17aa4be5f7a94e3487a8848dc7a6493437a5ac6337a5716df7a1a79087a129f107a0b256279fad49979b4a839799f598b79991c2c798b54b3797b37ee796641d9796200be795b686a795af538792d7ba9792cb1747918a221790df74a790cff8978fdc95c78d2b4a078c1748478acac15788c2ff578823c8a7881ab04786dfc59786dc4037860e6397858a2f178554573784b0eba7816244b7800c93c77f91bf477f42eca77e5f75777cfa30e77cbd18277c666a777a285027786e69577670e05773bc94d773a9c7c7732d96e772ed445770282c076f81d5176d0c1e376cdf25376cc466276abcfae76a6eed2769ea8ea769d4e14
  | 7, 31 => 0x805a27a48051538380463ebd803070bd80245b5780231ba07fda735e7fda48b17fd996ed7fc8d0e97fa002027f89bf0c7f6c93bd7f4a638f7f491f307f34c9357f2ae24b7f18940b7f0f0a077eee8de77ee672bb7e8e67607e7424c07e5eb0787e4c98d37e1e14b17e1cd9bf7dd02c097da992dd7d6b8e997d5167807d3599047d15484b7d0bb1d47d0413697ced81b67ce0aeae7ccb306a7cbffa9c7c9f7e7c7c894c787c891ed37c77380c7c39f0927c1ebfe47bd8a2127bd6da417bceeb037bb6c85f7ba9838d7ba811bd7b91d8ef7b8d3a337b6ea85d7b6d87f27b594b057b43b31d7b3759e07b3657e27b3164647b2108ee7b113dd27aec6f237adb1b24
  | 7, 32 => 0x8727f9e18700b65a86c28fa186b04920869610ab864345b3861a5c8186189b0a85de10cf85d188c985d0d02a85a4cbd1857f37778577d8858574e55285721f6a8562cae28515b8cd850e5d3d84fe473c84eb872d84de923184d2c17584cdc56e84b77d6d84b1beab84a52c19848eec4d848a74c8847e797f8479c8578453f5e7842e273184135e958401ad4183ed973883cbd3c083ad7b0a8394a9d483659e1d83324e8f8315c73283079e278302b3d682e41c9182cc028f82b6236a82b0af5c828ac9e38277192482615730824ee3cb820ee78981fd176e81c8c2f481957b35818058088157242d8130b34b80e99ccc80d4802180c54738806fd193805bd7b9
  | 7, 33 => 0x8c6e68098c491a168c127d8a8c120b358c0f8f5c8c095adc8bf682a68bd60d088bb1328c8b6a2f168b52409e8b414eb68b3f96228b33f1af8b33bd8c8b2a91f28b1b39fd8b17fb568b04dcb88b02f4388afb01a48af426338af03f038ae474e18ae2f1388ad07e0d8ac1d3288a7aaad08a7a9db88a50c3d78a3e03258a34afee89dea0d689dcda8889bf680789a68daf8998ffc9896bc23289694858893198eb890b7ef088ed27e288ddb23a88dbe91688c731c488c70f8e88c3bb4f88b6d63c885b19828844fe92884294288833f5518827a7ae8826a03488075c2787f329e787d94dc787bae68c87b698fb87a82a1f87886c4b877bfc04875f9cae87299de4
  | 7, 34 => 0x933fd01093384e8a9323bdfe92f9ae4292e53e3792e2ad8592d1721092a481c99296efa9927a6ffc92646ea39242763792352ad991f8bf7991f26bdb91cac90e91b41eab917a56a59155cba09129990a91068cda908305449073fab89063d3a49061903f90443a79900f2a108fd5231c8fca94378fbfa2c28fa7ff0b8fa4fb548f96699a8f8b65ae8f875d3c8f667a3a8f5565b78f533e868f3b7d4a8f2f8aec8f2274678f215ec08f088a868ec351418ebd77748eb88dab8eb6e2ca8e46ca478e34fd268e29d7d78e24afd38e1d627c8dff31bb8de1876c8dbce6708d9225708d6b31b08d389cbb8ce1bde58cdd34a38cbb13f68cb5433f8c82d77a8c764e5c
  | 7, 35 => 0x97e6f62397b1bd889791bdef97862ab6977cddc1977621a49773f442975c9418974a5a399747c874972b5b02970c0fb296fc498996f9ddf196ed6b4b96e4c09796d0bba096ae3f2d969d44cf969c8921967edfc89677bd2a9676787696689a0696305e10962b57129619386496134b2695cdd5a695c7433b957c05e6957a19a9956ad32895645b489556175c95546bd095522fc3954d6df6954c91e495475b8095394b48950f3526950538a994dcaa4894cae8cd9493f2d89492ddb29486a72a947cc7b2946f5c0e9466b5f394603ffe945d60c09437159c942191fd94129d71940baf2d93c23bb693bdae13938d5b47938b73e293779839935241a49340ec70
  | 7, 36 => 0x9df4f9a79de50c1f9da9a9399d8e14769d4f47b19d3a363b9d1c0c8f9d12b9ba9d0621409cf729b79cebfdea9ce503cd9cbc2a849cb659e29ca6e41b9ca61f269c44bee19c36e8f49c3461a49c26f80f9c1719c19c14133a9c0635639bda45ea9bc148d89bab3d6d9ba8ca2e9b65def89b5baa0a9b5a16b29b465a3b9b3429579adaef759abfebe59aa2d5019a91e3199a8dfb799a67f3379a43ff869a3c86029a35e3a59a34c6959a22056d9a1dcd2a9a05b94e99b8363499b1d5d89994f8869983dc3a99542108993e76f199349fce9933d002990ffb6b98f75e4d98f04ae198e8341898d7870b98d545b398c6cc9598b628d59836ef26980f33cf97ed392e
  | 7, 37 => 0xa3991b9ba36d2f96a33c0575a33be304a32d258fa32d150fa2d8c486a2d0bef4a29f09e9a2911af2a277a2b7a26ac316a267a41fa25dfad0a24ca910a241d363a23eb6cca23d3a6aa23a3efca22151bea21667e8a20d4612a2066a62a1e53f60a1cd4ac0a1c22db6a1b636a0a16ff5d6a1600f88a13530fba11cda7da11b5d71a1026935a0eca533a0e18795a0bc3159a0ba2447a09e7462a09ab186a0882d7ca084635fa072054ba06e4f59a06bbb55a0230024a0165e349fe030f49fde78129fd8af6e9fc2b68d9f94cedc9f8bf1c29f7f2c7f9f2467fc9f0c24059ed140a09eb264ad9eb1c3c19e7b41be9e71b9079e59eb029e3553f49e271abd9e20502a
  | 7, 38 => 0xa917ebcda9114592a8fecf04a8e3976ba8ca0453a8b7fff8a88bf54ea8845e94a87db859a871d3eda86f31f2a84a90f6a84315e6a7f552c4a7ca4bdba7ba6418a7b877d8a79f1c77a799698fa76b4f4da75ec7e1a75d1072a740c72ca7407416a7352dc1a72eb4baa719bed2a71603c1a7153f15a715035ca6e5eeeaa6d7c214a6d6bf19a6c1e591a69cbe3ea699bdbfa697cd48a655ef85a65571c8a632cacda600dd48a5f87e3ba5f46310a5ef21d7a5ecf5e0a59335f6a57de989a5765d3aa55d764ba55ba7b1a55b949ea54d45cba5085556a4f6c58da4f18a74a4e95046a4ae868da4a067c7a4755945a440ff2ba427599ba3d38329a3adf523a39c9fa5
  | 7, 39 => 0xb08e6291b08c3973b085131bb0651a68b0443e12b03e1077b00c87c6afedb434afec201eafe9653dafa392a4af7c994caf6a54ceaea402e0ae7c8ff5ae45eeb5ae4495acae3d2a08adee40ccadd89541adcd7a96ad5ab393ad2b6ba4ad1aed5fad1760b6acfbaec3acf4fbe3ace648fbacd6670dacbf819aacb84d77ac6313dfac4ee4a6ac4bf049ac49d75fac3bf529ac203c81ac10d15dac08012babbb8f22aba7945fab87daeaab7128a0ab59cf5eab49c28aab4606c5ab377bdcab17e77baaf7e2b6aac72009aaaaab15aa693e0caa621167aa29db81aa036af0aa01de28a9e768bea99fc019a9925c3da98f8381a96f6c7fa9632682a95b1408a9208db7
  | 7, 40 => 0xb8cf97cab8ab1332b8884e3fb828a78cb80dca2ab7fc86e8b798439ab7970ad0b758a4ccb749d50ab73008afb71b54e9b6def638b6c4937ab6c324e1b6988d61b6967739b678864db6187b80b5a62fd9b58c339ab581834bb57afcb1b57a9931b528e0d8b4f4f1c8b4982a93b4868a20b454cfaeb438a76ab40748eeb3f122f3b3e3cae7b3c24a54b3a3d2d4b3562109b345a3a5b3156a73b313de72b2e6e7d8b2e61f3db2e2501cb2d516e6b28e70d0b280149ab275c1e6b274a0a9b26acb3eb24ac316b24a2b64b231195db22e5d43b1ea3e9eb1d981a8b1838f47b16daea2b16c1065b165918ab10a3f49b0e0351cb0c810ccb0bd8805b0b3b2e4b09450ed
  | 7, 41 => 0xc0e7a473c0b000c2c0a94172c08bf0f5c08bbe84c00f909ebfc1787dbf7f9243bf6dea7dbf654938bf2f53c2bef99761bec8c63dbe9d2b31be620193be196fedbe159bfbbdad5056bd78731bbd5c6ceabd569d44bd517ba9bd462f5abd16353ebd012136bcf80b4bbce1db32bcc7e982bca06b93bc878051bc77fd23bc6f13e9bc4e049dbc43f388bc1ea5fcbbfcd59abbe27a7bbbcb0123bbc7133abb9e85e0bb6bf353bb5675ffbb482591bae5c1d0bad7c12dbac6c97ebabaebcfba78bc5dba6ddb7aba506113ba3faa4eba042ecbb9e170e1b9d56a55b9cec865b9b21282b9a82248b9713336b9472940b946383cb9238bb6b9071e44b8fb36feb8d3c4d2
  | 7, 42 => 0xc732d59ac6cc4bb7c6b93702c6b6223cc6b414d7c69e7be3c68f4af9c68acfd0c6303997c61fa59ec60d0c17c5e921c4c5dbc5b7c5d4483cc5ca4838c5c629a6c595eb9fc582e40ac57c39f0c56b8624c5685230c55fe387c53eb494c53b428bc4f3c18dc4f17c22c4cca2acc4cc71afc4c90870c4b98e87c4b85152c4add3c3c476406ac46d232dc46a124ac447a71cc3e0dee4c3d46081c3aee0ffc38bd864c36f3d6dc35a0575c34759aac31ce7fcc2ef53cbc2c30cb1c2a56e5cc29ce6f9c26e9b1ec2542d04c2008871c1fec366c1f906ebc1cd9172c1739970c1732924c16eae9ec14db770c14d8895c124aa0ac11b76cfc10b07bfc10593c9c0fff13d
  | 7, 43 => 0xce87419dce785afdce6baad8ce6b659dce4f5712cdfbffc3cd9bd94dcd8357a1cd813366cd66305ecd2ea9a9cd168054cd0030facce856d2cce560caccbf29a0cc9c8048cc67d89bcc634454cc5b0663cc42fc48cc294b92cbd6d1cbcbd3d9fecbcab022cb914436cb7d8f0bcb7a0fdfcadf9a3ecac05273cabe2c2bca537f57ca464dc7ca174211c9c45eccc98e47ffc97ba0b7c9791836c9510b1ac92b194cc90a77fcc8f9b161c8f8b2c0c8ee6581c8bad4eec8b2c17ac896cc9fc88bdcdec885a4f9c881f317c8357a45c825829cc8247520c815fd0bc7eb7b10c7bfce93c7b9162ac7b00db7c78785b8c77b0d8ec7780d90c74d1b4bc740ca57c73841c3
  | 7, 44 => 0xd6e2b88bd6d828a2d6c6c233d6b13ff8d6683848d667e130d65e32c6d63092f0d571cd3ad532849fd52fbadad5162aecd4f26931d4e60e6fd4c5c56fd4b5a9d7d4b1b504d4b0a4c8d4574702d454066cd4468e80d43a869fd41d0612d4082c8ad3ff0dd7d3b8c4dad3b5450fd39cc05ad39c367ed3850398d37d0310d35f5289d347bebcd2d79b92d2cb527ed2919a78d28329d5d262a599d257e8b9d228ce82d227a095d1debf45d1bac628d1adc1ced160c96ad11e25d5d10eeb0ed10ba971d1094c4dd0f8af51d0b2fbe9d09d5641d07fa50ed02ede41d028bfd7d0259f77cfe93710cfb6afd6cf65523ecf2fdcc5cf02f654cee52cedced026a6cebb4d1e
  | 7, 45 => 0xe0e569efe0d55664e0d36f7fe04b75d7dffb16f0dfefc40fdfe94487dfce52b2df82c518df705132df6ad04adf6952c0df4964d2dea1ac01de8ede08de83f433de644b05de61b33ade586699de498400de3e5131dd9ef57edd95649fdd8e82ecdcfa5567dcf6a1a6dcaeaf17dc851221dc7a461adc59fb22dc29a676dc018a2adbff3966db9dab59db5cefe6dad9e2cfda4f6143da067d68d9ff41f1d9fe9470d9e1b1ccd9b89b17d9b59298d982c8fbd96c09f3d967d674d952fcecd9137c0cd90bed6ad8e706e0d8b63777d86ead8cd808765ed8028f11d7fdd228d7f5b952d7d1dcf0d7af8505d79918a7d77dba09d75e8d0fd74112a8d71e836ad6ffb433
  | 7, 46 => 0xe8adb9a5e8855882e87b7b15e8764198e864106fe84981a7e843e245e8336057e80761dfe7fd753fe79d5b38e75621b1e7464db5e73ba6c9e731742de71705cde6e95fede6c57e21e6bb05ade69551c9e67a02c0e67125ffe669c3c7e64b7a9de62d6797e617600ee5f93c5de5f2c308e5e191b6e5b41e25e5aec729e5ae65d4e58aa4a4e5728106e54ed277e504fe09e4ce7f86e4c7cb89e4b843a0e4a9c7bfe493496fe48488cae45de151e42d1ab6e40bfd58e405ac2be3fc2912e3e963c0e3e204cee3dc4bb3e3b0eed6e38f2d78e341463fe2de9862e2785dd5e2360009e21be6e1e2145968e1da0eb5e1cb8fa4e19b174de1232a51e1204fb3e1024d27
  | 7, 47 => 0xf41f13e9f40a3a61f3f82decf39e4455f36f07c6f34ea874f2cbede1f2c00b83f29976fbf25261f5f22848f6f1e90876f1ce1097f1a27ad3f17526c4f153a027f1411580f0e4d49bf0e376dff0d81ed1f0c49457f0b6b375f0b66f51f0a7140ff0799319f07522b8f0296f4df0029d09efa703a7eede5f57eeb5fbabee985603ee459ecdee36c9a5edd237eeedcc0d84edaa0321ed27dc13ed0d4c9ced0525e3ecf958ccecf44026ec99ef6dec72facaec6ceab8ec000843ebccdb32eba6b810eb676dd0eb25403feb222eefeb0ebcfeead8cca8ead47602e9e08265e9cd159ce989bc4ce9744493e96f829be963f38ee9205d96e8ca6a3be8c7fbc5e8bab8e2
  | 7, 48 => 0xff96a466ff945926febb539efe24198cfdd20347fd4a38d0fcd41cd6fcbd4b15fcac39c4fca2ea8cfc47648bfc14ee48fbe6a1b5fbc7748afbc60337fb945e59fb898e25fb562a33fb50f6a5fb482a22faef58b7fae284f3faa93951fa00a247f9c5922bf9ac51a9f9ab8732f9a363a4f9836fcef964d1c6f960c2f8f93a5051f89e2a03f880c6d4f7e23b98f7b192dcf782419cf74526e9f7003c3cf67021e0f66671a5f629f526f61649e1f60e6587f5e5e62cf5e05daef5b82fb1f542c7dcf517e2e5f44ddcfa
  | 8, 0 => 0x186b8f5c1867ad1418097fbf17c02815179ba5681773f9151742223f1723715416ff67ae161ad83315303b881512820214f312d414c25be7147be17a144456111439cce413b478a213a260fd12a036a6126f593f126ac74e11f546a611afac1a117fcfcb116093e1111d5c611106cdc71101c9f510dfc44d10bcd6ce0f970d4b0ef521b50ecd7e060eb2ba8a0e62c7b30de1f81f0db6ae630cc838990c5bdf350b8daa5b0b203b970b15b6280af1fed60aeb16150a9f6c0309efeca509d69a710970372308cb2a3507e641970790ca2a07852a5a075d3abb06940e550451cc9a0426a54103490f6b0346c6ec02b51b88020fff7e01737d880132a60a00f26ece
  | 8, 1 => 0x3265f7993263f9b8315f0dca313507a630a6803d3015b40f2ee5f83b2dbb214e2d7c3bfb2c9d909e2c81232c2c33b3742b7a0cc62b5379482ad2a9b42a9cb8fe2990644b293de185292c0d9728a5bcb4279df304276f815f26c74c06265c55042639e61125e008592564f23a2547379b250036df24c639ab24ba3ed62472ac89240e55d523fc0e4423937e85225227cd2238b79e2205790021d460ea216845b4212bd5322085ba6f2039fdd71feb40ca1feab86f1f505e561d7d6fd81d3ebfa81d0c61251c8d2d2f1c8b4a7a1c7f660e1c3bd1d81c02e4e51bebd8d51b2750f31ae554351a6beff41a52295d1a44266019edd2a91983ef5b196926bf194eea6e
  | 8, 2 => 0x4a258bc54a0c99e049dfd61949aa97d8490e14d748a30f4847e5621747c09368470ecdb246d95771465f78f845d1eda14541e84844ea489044333198440fed9243cc4196436b49e54307780a42ed440f42a809fe424b4c7341e4c453417604ab412582f0409f8ab4409e34a4408d44063ff1a89f3fd242ec3e0800243da141243d9f9c853d4b1aee3d41059b3d0bb5b13d084ce73cc117773c8ae61d3c847ce43c79d3023c2d8a3e3b9517d93aa5adab3a9cdd1a3a97ffb83a4a87f9392a1219387f886f3860df7e380b1a5e37fc88ca37a8b67b375c328c3672a2a735e8537e35db239335a833393578c84e352b3a5934bd92e333833edf32db8bcc327c9e7a
  | 8, 3 => 0x690b0d39685bd80f67af13ba67360e8c67108e526608c413655e0be164ede01564bb1a686438425e6430b85d63ff7f4763e033f763ce023663716914621b7fc5620d6f8d61b0ce8d6131850560f5b64260965ffb6091d258604bbc7e6013f4555eec2d245e4e7aea5dfdbd4f5c0fa18f5bf8a09c5b919bb95b7badac5ab5abb15a910ab559428c4e57c463485756509b574ecf15567ab1f4563d6c9d55b00d5b552f3dc75516b86d53fc1e2653e32981533d435d52fb438552b23514527d3daf51d26b8151bfab7251529dc450c1bb7d502e2e444f01e97c4ef5be6c4ed13bb34dcff4e94d2e4be94cae6cf64c9baf514c86d5c94c1adfbd4bba97004ad0615b
  | 8, 4 => 0x881c49d687abe572861b4d85861a5c8185db428985cf5b4385a3bc0f857f3777855c72848547b55084fccbd184d0ab2d83b31a7d83974926836cb1a6836a9b7e824f20f6824ebd76816c4ed88129707a8128f3f38077f719806485287fbb0c1d7f1e4fa97e2a903d7c3f28177bdc910e79ff8fe97937382478e4f5a2779b444e7673e45e7663a7c6764401fc76374ac775b7bbb074e1c74f7414985b73e927a173ba132f735a86ea72675a3b721ea4eb71e3fb217082196870227bd6700149d46f653f376f321f156f0e63416ee55b736ea16f056d6ed5cb6d42739e6cb455396c96dad26bf88c416bf5ec266afb3f026af4746f6a0e5a806999900369904ec9
  | 8, 5 => 0xa7787976a54975f0a52b97c7a4c9dd97a451de4ea3d3d878a3ac4ce7a396f37fa304b735a27129fca203df1fa185d949a184c90da08ce91fa05927dd9f574e1a9f36c9de9e34edaf9df24a1a9d717a869cf9c3bc9cee05e09ba44aeb9b4c7f429b237b579aa7bad89a02cdee99d4553f9972845b98fd6fd798e639c898a7fe43989ed46797b3be83979476b8977c745d96ccd29d966e67f0964fc4fc956af0e494ea2150948431fc9452b81d94213f909406f9df93a06ffc938a468192e1305c92bd4609923c7675919d2cb591505196913e368f911bcb618f9730f68f3934cb8f0252678ed4acb68ea1b5b78e5c135a8d8425078c53b6888b3625d888f2ca41
  | 8, 6 => 0xd45050ead4034cd6d277431ed0c3bd27d09be3c2cf7791e2cee4c42bcedaf033ceca0d03ce63f497ce16f6e3cccd458fcc9e6016cb694c08ca1e5d15c8bac5fac82a4e78c77d5d96c74aa3c2c6579413c638f60bc634e73dc5825014c575c09bc5164b1ec32546b1c242cba7c09467eac08ae272bf942fc8bebd2cbbbe769f18bdb79b24bd4946fdbaa031c9ba53eca2b9fc0058b93140c9b7f96484b7ba7b55b7acf0edb62e8f91b5f481dbb51da5ecb41a71fab3bd8432b399a266b25ec8e9b158ad0fb0bd8805b0b62913b0b06ff8af0a244eae9fb3e9ae5dd3faadf473f8ada97aa9ad1f9a1cacab5189ab858806ab75d046aa7319c3a92e1f67a8fdcabb
  | 8, 7 => 0xfddc089cfb8cf931fb6d2ecffaa3a2ccf9b6ab8bf8ec2452f7fa7a3ef7e5a0b6f7a272fef779aaaaf7679c20f63e7977f46969daf4643038f3d51d2df3c043a5f3544d99f2dc4118f29f8f19f26d989ff179c596f13196a3eee28738eeca28f2edacebaceda087bdec85e6b5ec663512eb500845eb406b8feb1c83beeacf38b1ea36d74ae9f6ba3be9b88a37e8a9e5dbe892c0b4e78c552be6a45857e62388c3e5856fa9e50d18f3e48488cae366f81addf5fcc6dc06615adbff73e2db7c6105db747efcdb2c04c2db27b5cbdae1e332d9f67adfd916e5cfd7fdd228d7cf11d9d753c3f4d74f21ebd6363344d5994774d519e096d5053b33d4c65289
  | 9, 0 => 0xc68acfd0c43bc065c0a94172c02871deb158ad0fb03b1c5fa42346308ff96af68302b3d669904ec949134c5c3ef2c930242a74e01957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x283288081c806dd2510404900c0000208011020008141080304000000020020a9d6050402900fb02482c422018018125104304003028a1086080035504200c103cc092882201f30554100a403408348201c8060020016410c0d380c82c822018001a50504304000000000000add2050420100c000102c82182564020480640300102821006060000000410418000481082182370414100a4030032a82014608194109400900d028c28864a0180000000000064c9b0a0a08806000000000000800000000000080000000c4100
  | 1 => 0x2828a108609046504103900db8a082c82201a05040280e4030029a82100607896210114100fb24802c48a01a050405880403e0b2864a08807d81041610100f02c020807201f60c94100a40340b1060a088060015504200c113aca20801201f04984100e4034a0344aa0880600000000404172aca20805201b71954100a403e8b12608a0807954100202900fb08282c82201f31192045040300130a0a086060050540410c10008202c40181f0494059044030003482014608dc6050400900c004c02c821822649850504403
  | 2 => 0xaa080a014806dc6548141100e080d1000720180181410023040032864a08606190081641100f12c62022820180095251043044e8820b2088060005414410c13828c28864a01d640a04806403a0b2840a08807cc6154141100d3ac0a0807201801590480630400230a21026095d1601201900e38c21aa40a01f04984100a403002302a8146080010416410c10008202c40981f3185404504030012a4a2086069d5054041100c380d12882201f31151400a40300132a02086080026504200c0fb28202c82a01879040280e403
  | 3 => 0xec9080b10a807c91050402900c000aa080518220402059044034ab2864a088071c1641632500d3a822284220197119058c94034a8344a208806dd2041641100c0020a08051820009505904304ea83482014806d94101640500faa4c20801201801040080a304002084001c6060061090008c1382848a001201b71814100a4034c9308201c8060065009410c10006c928821823749805904403e60b240a08806812001641100c00808a0011827649110504403ea3028201c8060050416410c103c8c28864a018009441012304
  | 4 => 0x8e90228100806814108003900eb240824032018795904806403e0932820048060016481410c13b28202c64a01c108005881403e092a4a2088069d1050403900c040d20805201f649150450403e608282004806814100202900c3c4c28282201f050445040403e4982820148060041016404c10004c2080518227581410804034c9300b2088060041014028c13024a92882201e5594410024030d208a0192807d82041620100c000020805102001042000a30300302820146080061501140c12b20702403201b741a50504403
  | 5 => 0x18282100606816204141100e080101407201864180590440300132a0a086080045450028c13b240a82822018001a45084304ec9000b1028060025050400c0c00a08288218220498505044030023042014608994101402900c00ac20801182000184100a304010348201c807814111421100c3a4c02c82201a05040080e40300208400046060046084008c1238c219201201f60c905904403409b0a0a08806992610400900db84ca8282201d0594305044036e0820b2088061d0690402900c006ca28421820019441002303
  | 6 => 0xa0034a0a088060002816410c1208ca80405201a04c1410804034083482014806816304141100e820d28082201f6500059014030013282014608004100a008c1302409288220180098410023044ca080b102806000000014041b02c020805201f04c941002403a0a30a21928060026504008c10004092882181801584100a3046e282a02088060006904008c112a8212801201801040540a30400208a01926060060494410c0c040d12882201f64c950504403a0902a0208807d92050420100c00caa08401820009850104303
  | 7 => 0x34820146060046041100c0c0000120051020001a4100e30300102820146060016416244c0c000002c821020005003806303003206a9026060025504008c10008282c821818009541040303002324a00c6060041002038c0c00c02080518180118510c930300310808a06060046416104c0c006090282181800000000000400000a810a408000009541081000caa08051818018c105043030000084108408006510d018c0d2a409288220180081450843040f1000b2088060006894410c0faa4082c82201e258830504403
  | 8 => 0x2102801c6060006895410c0c00caa0801181801903140a30300122280046080035450240c0c004aa9880981800002501220400282a02086060016101400c0c0028280689818000000806204000000a2084080041084008c0c006082c821818000051090204001b0808a06060020504008c0c002c90203181800490588430300000282004080061495410c0c00282a064981800584040a303000004a2084080006016410c0c000010a42102000d905904303001a2280046060042416240c0c0082004051818000045406204
  | 9 => 0x40a084080005414028c0c0040a08201818018435481303001328201c60600000492108100020a08011818009841002303002022801460600620c5410c0c002802c4218200000410802040001c2a8246060062105410c0c000021282102000d54100a303000a02a0146080026016410c0c008082c281818000010504204002088a0146060000054240810000102c821818000050504204000344001c6060015504008c0c008201407181800004205020400034280146060041140214c0c002802c401818019442406303
  | 10 => 0x12a4a0a060600604c9410c0c002402c8218180099505043030022a280146060003881048c0c002002c82181800002001220300302429086060036041100c0c0000228421020008141012303002300301c6060014150204c0c000d2a0429818001a25104304000a00a00c60800644c1140c0c008aa0842182001150280630300034a0a086060020480018c0c0000202011020000000000003003008201c6060061115008c0c00002082090200000204802040032840a086060014140244c0c0000004091020008141084303
  | 11 => 0x2a084080035450018c0c004812a2818180094059043040032a820806060014150204c10000000000000000004245020400318808a06060064085038c0c000d2808218180189344503030001c0900c6060036495410c0c006a902821818019025450303003028201c6060010016104c0c008aa08421818000020006203002b20900c6060061541410c10008202c429818005920504303000004892040800620d5410c0c002aa08011820010405901303001308201c6060041014048c0c006aa08011818005541080303
  | 12 => 0x2820b2086060043416140c0c000029082102000004045020400000010144080060095410c10000010007101801190500630300282821086060060104008c0c00408a00718180104058903030000028100406000011502881000a62a020981801151400630300308488146060036141410c0c006482c821818000014010204000040b0a06060060491008c0c006a82c82181800954100230300102a0a086060000050008810008c902281818010405840303000b0a81926060026504210c0c000a8a003181800554100a303
  | 13 => 0xa81084080064055008c0c00c8902281818019514090303000004a00c4080041054048c10008202805181800410590430300000a08a04080046485410c0c000000c05102000d9204063030000024208408000004102881000848a0071818000005884204000346aa086060000854048c0c008c02c28181800000480a204000342801c6060015454008c0c000aa08091818005514100303002302081c6060005015018c0c004a8a0801818018834450303001320b2086060006416410c0c006c82c809818000020484204
  | 14 => 0x1028201c6060014016104c0c0082004091818001a510d1303001b0208146060030504028c0c006c90282181801891040a303000b0a89826060065504200c0c00c092828181800001400a2040000082100406000008120080c00822808298200000140122040020a820146060016016410c0c00a08a04818180000511012040020a8201c6060000881018c0c002802c62981801944100a303002082a00460600000500188100000208201020005040002303000b0808246060020544324c0c0028004031818018425504303
  | 15 => 0x208200146060036041410c0c00001aa401020010405905304000004a2084060020416410c0c004a9280318180104501053030000080a004080006416410c10002c82c649818019010440303002124801c6060052544404c0c006aa0809181800584040e303001222812060600160d1204c0c000028082102001414108430400092240246060061101400c0c00c828a4098180195018123030030a60a086060015450240c0c002802c421818010520504303001924aa086060061495410c10000502403181800d950104303
  | 16 => 0x318a89026060032504028c0c004a90282181800500080a303000002a0224080061501140c0c006ca08051818005520412303000008200c4080016115028c0c002c2120918180115038063030002a820146060025050018c0c000021003102000000000a104002080b1a26060025104100c10008c19203181800120280e30300000400144060020016410c100082288409818010402812303000b00900c6060040450038c0c002c92809181800000585020400302820046060041144304c0c0042208051818005000806304
  | 17 => 0xa02a0146060036504008c0c00caa080118200104058c130300128a48826060010504028c0c000002c481020000004450204000000420840800624c1028c0c000d2a064981801415109130300000a21224080024450008c0c00c2a828218180104450843030008282080606001400a038c0c002a8040918180000104122040032840a086080006895410c1000c808201181800950590430300302820146060043450028c0c000002805102000d850450303000a08a00c6060020416410c100082228201818015901812303
  | 18 => 0x32a0900c6080040016140c0c0000282421020004105840303000000000420800650c9048c0c008aa0820181800d9250063030031060a086060035504100c0c0060a08011818008405885303002080b20a60600640d5210c0c0042a0801181800020180a3030032a40a086060046416214c0c006490282181801843240a303001020b1006060063041008c0c006c92882181800940590430300102010146060016416344c0c008228864981801180585030400132208246060062441410c0c00808a0801818011905851303
  | 19 => 0xa02a0046060041080028c1000c8a82281818010415012303000000500c4080016012028c0c008a8a003182000002150420400000821084080042416140c0c00c08a0801818009905904304003288081c6060036494048c0c00ca2080118200194104123030031020a086060050016410c10004ca0801181800001501220400308a89026060006950104c0c004002c40981801154500a30300328828246060046041018c0c00c212a8218200095325043030022a8a00c6060026441038c0c00c60aa051818000010404204
  | 20 => 0x3288080c6060025504048c0c000010a28102000500080e30300000a4a084080026504028c0c0082128011818000010490204002128400c6060061115028c0c00050aa09181800d8104063030032860a08606004100e048c0c002812001181800814100a304000008492040800464c5410c0c00c80aa40181800500280630300320429086060064055048c0c008490248181801041000e303000004a0a0406000005024081000c01aa821818019120480303001024001c6060020450200c0c00ca20805182000d541080303
  | 21 => 0x900b2086080000150104810008282c8218200095410123040032a282006060020402038c0c000010001101800004150420400102280046060026441100c0c008002c2818200115140023030012a282006080010504038c0c00280a801182001844548030300130820146060064085008c0c00c49822818180002048063030012a2800c60600610d5240c0c000012a281020000012504204000a00b2006060016414048c0c00c222a0318200018059043040000020880408004604d018c0c006a8a080181800584540a304
  | 22 => 0x132a02086060014090008c100082a0801181800990500a303002088a014608000011401881000488a0051818011514080303002080a8146060063115028c0c002a81409181801804100a3040000c0501c6060046041028c0c006aa0842181800000588120300000820084080025104048c0c00c892a281818000021002204002100b0a06060000806038c0c006ca8282181801901540a303003028a10860600000550488100028200051818005905905303001b08080c606001610d048c0c00ca09a091818009414006304
  | 23 => 0xb1004060065504048c0c0080202031818019504806303003004aa086060021104028c100082a080518200141305043030021a408a06060041140314c0c00c42022818200181215043030020240a006060041094008c10002820005182001415005030300202280046060065450400c100000288409020004905904304002088a108608000005502881000c818a011818000024450204000000aa084080041016324c0c008202c201820001a510c93030009a0b208606000009440080c002c024071818011812406303
  | 24 => 0x13220a086060041040008c0c008202c40182000c150504303000a8408246060000006008810004a92801181800854100a304003282081c6060015454048c0c002c19209181800000540a20400000a01924060013504028c0c00c22a264981800952501230300320428146060014016104c1000820a801182000550381230300208a010a60800000120188100000108051020000042484204000a08001c6060010481410c0c000018240101800005100920400102a40826060050016410c0c000101407181800901400a303
  | 25 => 0x292a41826060061115028c100024208071818000040412204002028001c606000014d20080c00ca80405181800021541230300102820046080012416410c0c0040982401818000a2040630300208400046080063041204c0c002802c48982001182045030300000050044080042481140c0c000012001102000554101230300004090146060020550104c0c00c092a821818018432402303002b203024608000000441081000c099201181800151400630400130a0a086080032504008c0c008a28864981801014000a303
  | 26 => 0x489204060062105410c10008222820182000810280e30300102a41826060050544324c0c004c2808218200105410023040000004a084080010504008c10000d280821820008150104303003088a80c6060014100008c10008c90a821820009124002303001b2409006060021504028c0c0000012041020018930504303000324a0046060045504100c1000c810a4098180081048063030028240a086060060104008c10008202c409820001a20006303003028208060600001010408100000208091020005002806304
  | 27 => 0x8201c406000004102880c00000a04810180000050122040000001014406000000020041000000000888200000405002030000000080208000011501880c000028848901800000010410400000820144060000000404410000010a8210180000059042030000064a08406000014440480c000000c0510180000000411040000048804406000010400880c00000004088200000410842030000020880406000010410080c0000202091018000000050104000008a00c406000015031480c000028282101800001540a203
  | 28 => 0xa0208406000008500880c00000aa0910180000324812030000001024406000008141080c000012228101800004040e2030000005024406000001401880c0000202281018000054085203000006aa08406000001501880c00000280510180000510c9203000000010820800000d504880c000018209101800000000610400000a488240600000c500880c000019203101800000480a203000002a014406000011402880c00000a00510180000058c12030000082824406000010404880c00000a0011018000010002203
  | 29 => 0x20a08406000010901880c000010a421018000052041203000000101c406000009541080c00000240310180000240022030000024024406000001610080c000018a8210180000100122030000068804406000001504880c000020a051018000014006203000008000c40600000c114080c00000140710180000344502030000003024406000009500880c000020a0710180000520c1203000006a880406000005114080c00000a080101800000008010300000608044060000000048410000002c82901800000480e203
  | 30 => 0xa08a0406000009401880c000008209101800003540a203000002480c406000014434480c0000192281018000035450203000000100c406000009400880c000020a82101800000000810400000a80824060000000124410000001c09101800002040a20400000a6a0a406000010004880c000001c03101800002100e203000002680c406000004003880c00000004808200000250402030000060a0840600000c904880c00000a80110180000204502030000040014408000004101880c0000000800820000002806203
  | 31 => 0xa420a40600000d501880c0000228011018000012006204000002880c408000011502880c00000820310200000001051040000000210208000011510080c00002a064901800001400e203000004a880406000011500880c000020003102000001040e203000000b1224060000054008810000012a031018000020406203000000301c406000001614080c0000192051018000000085104000000b200406000000024441000000a80910180000544c1203000008a10840600000d500880c000002a091020000035500203
  | 32 => 0x2480c408000009514080c0000102281020000035481203000008080c408000001632480c000028242101800002541220300000408044060000050200810000002c80901800003140a2030000040824408000001631480c00002a264901800004140220300000a6202406000015030480c000022805102000002501220300000a2982406000009102880c000022a40101800000540a2030000040024408000015020480c00001aa421018000050085203000008400c406000011521080c000002c48101800004000a203
  | 33 => 0x42814408000005524080c00001aa40101800005108120300000a2902406000014124080c000012207101800005448120300000a60824060000140140810000009a09101800004000e20300000a41a2406000004120480c0000228201018000042406204000000a024406000009002880c000021a03101800004140a2040000068902406000014031480c0000282429018000012006203000004a0044080000000040410000020005102000002040a203000002000c406000014540480c0000202011018000010006204
  | 34 => 0xa012240600000060488100000292829018000040002203000002a900406000008124080c000010209101800001000a203000002880c406000014014080c000002c421018000005841203000006081440600000810088100000100011020000024481203000000b10a40600000000104100000120071018000035490203000006080c406000005114081000001080510180000324022030000068814406000008103880c000021009101800001201220400000a218240600001150088100000290629018000050105203
  | 35 => 0x108206000000000840c000000062881800000000a10300000000a2206000000024440c0000000808818000000040103000000020a206000000001840c00000006088180000001001030000000192206000000034440c00000008208180000000121030000000082206000010520480c0000282649018000020440203000004a80440800000c120480c000010a01102000002140e203000000b1a240600001050088100000000048820000010402204000004a8244080000100008810000010a0510180000524c1203
  | 36 => 0x851030000000120206000000020440c0000000070818000000050103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10000000080100000000400800
  | 5, 0 => 0x3005c0080202c0380a8140260480081100e0040081001e0380580d01802c050090100080380600a01001802
  | 5, 1 => 0x40b81680101e0b0000020560a81482804e09812824046088058210140800601f03c0080e81c01406c0d019
  | 5, 2 => 0x780ec1080100e0e80b0390040601c00006e0d81a8170680cc0000b064004188220020601801b0040080502f
  | 5, 3 => 0x9c1342604b038028250020041242404408e1182280100205022043084004010410800081f82107c0f40101b
  | 5, 4 => 0xc41843005f0bc0b0108180ba1702d8020b41640080d0b015c2b0550a814c038020040042905100214027802
  | 5, 5 => 0x421c8388000e01bc2c0020021b80086d0d8000038120021ac000500d41a4008680ce1980086602e19432063
  | 5, 6 => 0xfe1f81807d00e02c3e00a01a1dc3d8020961103d0000d21e43c0770021d8268750020c03a07300406c05001
  | 5, 7 => 0x421400802108004318010621d00b00d106208008010d0004088810020080d8620040042c0020e000040008
  | 5, 8 => 0xe0280100102c004130161220600109006223c4708d11801c4580a1141c00086c112028440870500dc43043
  | 5, 9 => 0x1320284c00108013c4b80702c1880089609e0741085b014170258830040001a0951280441c0930042483588d
  | 5, 10 => 0x148008160010c2070150001460b0378a2142280010010522544f89e13c2742680113824c4d8160040784d001
  | 5, 11 => 0x40b8248b015e0605700a0362b4560ab0020040503d04c2a8000a9150108108a70040040086614c29401031
  | 5, 12 => 0x42d40085402c0040d8b40e00045a01b166148008011522c839816036224530480d22c40105808800025840
  | 5, 13 => 0x1420084f0020040005d01b032280010841721a05c06305800830828002008000b70022bc5a80116c02003871
  | 5, 14 => 0x5e3106182d0f2308608b21802940000117e1881b8be0e40085e8250042f05d886002084150860361a41186c
  | 5, 15 => 0x8a32c508160040542c09819401c208c908008c00011102320038c70020585e8340000002e00a154318010c5
  | 5, 16 => 0x2c344010c11a033c010621543382c001106288668020042d4008170d222c2704d014000010cc01427857085
  | 5, 17 => 0x1383502c0d90022f06c02400e35c038991ac2b4008d50022f42e06b0040080d8211a80280c0d30b006c69001
  | 5, 18 => 0x3a3783406914a20c1c00b1000ec6e8b7058008008010b42e0130530ee1ec518dc1b608c5a00a00236800885
  | 5, 19 => 0x17a130008e41c60080500211405c360551c40080100006a004008010043840080204200454018000004700df
  | 5, 20 => 0x3940e002
  | 6, 0 => 0x1f03dc7b0f51a40087a0011e63c8008f10023c0778160043b87681c1d802c758ea0023a47400100239c7300b
  | 6, 1 => 0x21a3a08610b2144248400220e4188280a18c41069103204404800020023fc7f0fd0023f0428fb1f4008310f9
  | 6, 2 => 0x23c0b88e91c1fe46c8d1192300082800a0160040111722c2148a914002074899120084447f91000443c87002
  | 6, 3 => 0x40109692c01a4ac008020020040e0022544a4008c60020089412724c494009242464880d92124011c5f91f
  | 6, 4 => 0x44d89a934004028998020360049913110a4c0978020024b80082e0de1609280d002214940fc0024a494085
  | 6, 5 => 0x28e5184100128a004a2143036508761412804fc1713e1744a00093d0020000100111a4f09d93a2724e09b80a
  | 6, 6 => 0x2a84280100100254ca91512a053ca7085002004a694c294094838012964b80114a2925200110100449482001
  | 6, 7 => 0x43a0839632c45840d96001457c630fb2bc5740e95c2b6008ad0012b2004ac0022ae0740115600406c80955
  | 6, 8 => 0x1e040cba8010145d00080203a5ccb91712e05bcb716d2d8008b596a1d25a4b40012ce4d0009661d459494164
  | 6, 9 => 0x30a3f00080130860cc1134004604c017f2fc0047f8f90025f4be17b2f4214bc978002004751772ec30094002
  | 6, 10 => 0x463c930012520041298e084004c692831862cc500f2d2624c41870d22103797530c31c00885002008b592a
  | 6, 11 => 0x3426806908520c45c8211533e678ce9642f2670cd99a3326600003230e06ccb99632a61cca19332443cc8990
  | 6, 12 => 0x34a004d51a901a004949a82860080580134e0040092934c4b8d280234868c008011f2004d101d0044e45b126
  | 6, 13 => 0x27e4a0020040045849f885036004010010020080780a35a348d60010024ec008020021f4cf91303a4b0809ab
  | 6, 14 => 0x1341bc008100143c8948011f24dc010f810a41c0093f002008009b53686cc009b23626c0009af35c0040093f
  | 6, 15 => 0x40349100220e0047e1be1d811cde9bc376004b080203a6e8dc9551f26e00200127e6dc0101b1e611ccd9b6
  | 6, 16 => 0x10a3c0e71cd206730e582e394724008013903c0e395f38c71401047388614051c338470400974380214df934
  | 6, 17 => 0x3b4764ec1d73ac0748a00f380008790ec10a008ea8021e06dcc71d4002028e99252c4060419d23a2740941cf
  | 6, 18 => 0x3c85d4f19e23c2004f000103607401001344074ef9de2aa06c008020084b87500218c66c020013ba770ed81b
  | 6, 19 => 0x406c381253a6008928042024dcf481b01e1c0f31303d0008a38d2202028f380131c008009e601e3f0009e5
  | 6, 20 => 0x2587d0f996b3e47c40510e1f2638f80b61ea7bc009ee3b27b4f601b1d43e4791eb10a004930010027a87e00a
  | 6, 21 => 0x30c11ce392e3f8008820012587ecfd164002538008010027e496001014028fc00138a7dcfb14b3ea6bcd712b
  | 6, 22 => 0x4043a4248010024ec60201002648f690e24a800429ff0044e09a00a0147f8010013d27f40518e22600442801
  | 6, 23 => 0x482d05002300688012094100040091d0023fc05207036818008020024d801002224009029102d2811018b6
  | 6, 24 => 0x10a3c90b80241e004fba1642a3d87ca1442600801212422840791900360050120f41c3b1068014183c0e9943
  | 6, 25 => 0x26809c0201b2fc4040084722a885101a343e2150f00143a580010023be41d0e1d64360090d0024320080b218
  | 6, 26 => 0x2165ac0222744c010db17b002004db80144a89111802004004009550020051101d0040080090f03a4a0ea002
  | 6, 27 => 0xde8b8c00702024e1168010023a1161011f88104292c4564a09402e01a3887c9340141087e22a45247d14002
  | 6, 28 => 0x1d806c9c2341f2008e00020040040093f466008838ff0020049623200200518a3045e3a91192c0023c113802
  | 6, 29 => 0x4004010013904b80523b0023e442a3a004504df0c60367f4020012024d0fea392268e00080146e8d91a8d2
  | 6, 30 => 0x48a0089610710a00813244486004829af0044b00d965180908bba41016900c687047e4ad1f23d03a0051e0ea
  | 6, 31 => 0x20052682100406c00826498004bb08a496818b9801494004d19c800200405a491f24a8fc2480026e523a46
  | 6, 32 => 0x200401255254009108fd3060112a0d240a8a4212530143c0078e94a44a4632514a07a0d10ff29093c00a4e
  | 6, 33 => 0x1f2004008020148c8119ed08e0089281b002004c41cb0020047c8690360052c99c45a960c6a574ac004c71d3
  | 6, 34 => 0x386dc23a6504e5b89612c00440c010014c898c0082530c9888c2614c097c00a5e4ba660009cf4b896d2d16b
  | 6, 35 => 0x20200536801008350791171f69b135a6a4d29a06381b4ce6f8fe80a2e606c050014a60093316b002494aa984
  | 6, 36 => 0x49dc7101d4ec9d8781fd4ea9d0c08014e69c8050850020749a01b4e29c0008e74de3c8b580140c00537001
  | 6, 37 => 0x5009fc00802002618011c836e9f92527d1fe0040127c00206d3d8504f46e00d8ff0026e46927900206d3c161
  | 6, 38 => 0x268028ea28750c1c0009d40364fc9488550a9400128400200800a832685e0942831f245c7628200200541281
  | 6, 39 => 0x22ea4147a570023f000a8e0b0a34791280024d000801518a2c8f28a03606d44a2423a554008010020053ba88
  | 6, 40 => 0x3f67c43800201e49400a9a002a654c237288008bca972024194b01b002a54cca9452600023a9252206069193
  | 6, 41 => 0x23c91f130478a78008f053aa70008c604e3fc0e81d28ea6cc70ab252638349253a8004011680369249a01b
  | 6, 42 => 0x2a8d5112c31c004b79fd0040040127503a45d50a6c32ca800112c0027511f29f424618ae02700241c0114b
  | 6, 43 => 0x2de0095400154ea1c010690043c8bc2a60023a8011071e40080080a54aa9000a30002004010012c2a840092b
  | 6, 44 => 0x420080200155eab87c801016029569fa558aac760011f802c952aa01600800aa92ee06ca521e00400801016
  | 6, 45 => 0x56c95400ab50023d15a00f566a44008ab004601452b20364a40e80b0020344202356200805802004ac0970f2
  | 6, 46 => 0x57aaf15d80b5741295c88500206c0b0011feae00121e56e0480080200400892002002004011984b20b8c3801
  | 6, 47 => 0x1e062d642c758c65007804460b15621a401e4c80e986004b0d6100458241d6027f0020055fabe22e03c01107
  | 6, 48 => 0x1e05e16880f45cb40022cf0026cce2ace00e6dc912cd50c3bd661284dab2d142cb5942802d80a5923f0c3804
  | 6, 49 => 0x24116c00220e6f855ad74ee0053fab85acb540080100250d6a12c2b6004db0000021d0a90005a61a569161
  | 6, 50 => 0x2b6cad9fd004004009d90300056d12955c9fc7500b0022ec69002250ab11e9a24e4010009cb5b279d6c906
  | 6, 51 => 0x2aac010ee5be66c008e94de7242497b0364756f1c9552008ba0181f8b747cadc1d421400a1b47800400977
  | 6, 52 => 0x376008009db008008848fc0044a00000100243801117290004012e15c0495530f92546e4ce00a4f8004b210a
  | 6, 53 => 0x32e6ed729201fe0280e9015c800480ae3594058008853166215f0f93a6004cb0010043a5711b90045e013286
  | 6, 54 => 0x36004982e925c08d1e0022964d1741060020080e802002764008f82f2b9c94ae30040286300158c4b173129
  | 6, 55 => 0x1e4bb95d92b2ee4d0021104e20750d27f43ebb4171852784ec928025d80057581d5d4008008023440b82c133
  | 6, 56 => 0x1f6074aa91d24a03d0581b434350a400a5de004429302a2a2d2c8020020080100a17e8446300a4da0080b001
  | 6, 57 => 0x2f606c0e9072ee474cba83086b7c0507010a3e4762f02cc004050c75504b00119203a490010f225006c4292b
  | 6, 58 => 0x22e0103aaf8426bdc9a2f650c2100780f18ebd4008015e80297980132c60944001002bc8050f92686d4012f1
  | 6, 59 => 0x2009749104380b80e9ed18c88d7e8015f82157dab45f44a54902600245c00945004be4010e8014004b1a99
  | 6, 60 => 0x60635c8b80a002c08131a335e028ae8023f45887c80234278001301600a680210417e008d13005fe6787fafe
  | 6, 61 => 0x36e6718412a1d2a88173072ee098008010026905008501e3c07c80160c58405b056080080080103a00910802
  | 6, 62 => 0x2283a8758e800ec2c0080220cc28021bc24a0080092c03678c079a72dea6584801370921490c835a7940d885
  | 6, 63 => 0x2c4004630d20023e4942370143a87f802362028d8b0e37211c95128036a4c42b0d30a3e400b0c0045e442801
  | 6, 64 => 0x287000b112906882d80100406c05001016008b41070024602c00450c5418801d61e3b14c8f9002318f092e
  | 6, 65 => 0x4aa404f400a002c4801002002a00dc80220e738008f94de78c809c723cc040085c0144d18918e5ba388e4117
  | 6, 66 => 0x6043494c9f50024b07fb183e6004bc802002940f7b172b8914008e82020289e316002c54ae2042aac50f3313
  | 6, 67 => 0x38ac70008024a63fc00a6938ec6d8d0231f221492b1927e3f1699300043c8fc123004a4d779c75d4780c41b5
  | 6, 68 => 0x2c28080c00f63c4c012a103da008008010004a95c12810a9ac0091d18c81c348013dac74008eb3fa67585049
  | 6, 69 => 0x4bc028ef8023ac774050020020047ca830360053a1ed0028580080108ea0942b1f4268480e8010043e563801
  | 6, 70 => 0x145ad009c51f60759116b1e08100132144c8f8051014483e54b0012d6c80782d70087b52a801412404bca21
  | 6, 71 => 0x23000800a5750c0744291121e0047f9060024b1018a003a004011250363e40080b0de0047400230c3c40081d
  | 6, 72 => 0x174004008f055e45c00aeb46e03cfd27d01e47c9db232580048f8012383fd018fc08e4694e01b10a08c9d802
  | 6, 73 => 0x490214079dd18ca392332603a7f46300b57016c8b8ec002028e62e85d0b9992b2425002d8f00219a00400802
  | 6, 74 => 0x47c004429283da0080101d05c06d7400200202c010024d8b980081b33e008012f23f47200c24918cc9c012a4
  | 6, 75 => 0x2e6008b90a04f0904b58010044a4008fc5980092b0ea042ca5940022b83189415f534950c018e084028b5959
  | 6, 76 => 0x1d094c050020363c46921830660596b2c03acacbe8012fa0280080120e0080081808e5d800b2a1805d405174
  | 6, 77 => 0x3223fd24025660cbc7f8f00049a96e8853da68c0680165cb987912859e810b49892583a000a0301e4d14e002
  | 6, 78 => 0x5d4638fdad610a008fc0ff50c67ceb14356800598a7a2ee0047e002338058010e80020053b29938ca0143023
  | 6, 79 => 0x526004f6b0908e7199a80103a008fd3345daa04c7328002b1400a8b38c0048b801046ccc94b32312b2442a99
  | 6, 80 => 0x5ba008052490023c0170186702148080266e0059b257410ad0f68025da11ce09f136a160429062b861882294
  | 6, 81 => 0x140cf09281b4967489733b1f2ce8f98f23b8554ed0253ae9f4139d003a0747933922206c750024da000aa801
  | 6, 82 => 0x1f86387ab1c0043e40080167c004010261d84100100220c0280080130c004a392a67a674ef9d30043ec95984
  | 6, 83 => 0x684d0400a8a2c6b7d8e32244e004780011f60057434000406d9faaf38a5849a1af268aac959d420e0291411e
  | 6, 84 => 0x5863053681d41a1602381b08ece0012080464948011303841c011df1404a45b001216004010011f27fd02001
  | 6, 85 => 0x25c68c7820203606c37ad14323fda20c6686c88500ec2b80740108510a3c14980a016580008011d82148b990
  | 6, 86 => 0x3128a16c85b0025acc71b62083b0d100a0025989418855e0494cb4335a0080d801310710008472aa3a82d801
  | 6, 87 => 0x1ed247e0010024d1a4232682d1ce29fb44e93c009132883c17d81b604d18a380a0d202c0da726024a02c345
  | 6, 88 => 0x23e47e34d3b62291e10622e72000b4c5c26e400b4b03607405917002614e98026823a96fa19036d287e155
  | 6, 89 => 0x364a0ed24c3b2c1da813410a074ce81d5cc444dcb4f3a40080100a1fed38008e90020499101b3a45ac7c8e9
  | 6, 90 => 0x1a4a069228004634fea57004d3cc71f66a24a0008f957031880801014a380d9a2264620011b95322fc9f801
  | 6, 91 => 0x2008928020920489484918c45c0e8250023b14d08d24a868e78014b44b882001260a2c8e80100202c050f2
  | 6, 92 => 0x3bed48b18e23a4008838701ea4052d92b2880048701d1d46380080221c3b0e41722d645cd12684ce77c10a53
  | 6, 93 => 0x1d40042c00b6b0075442d73c0d5dab2c66aa404fd2fe156318050472aa004838f96a85bd7fafb6a05c894b53
  | 6, 94 => 0x1e20048380a0043390c8f9432a6801130310a546926d0144a56480114074c00884002a38b30ff5700608f302
  | 6, 95 => 0x3a68c008f93c24b1180011e489dad1281c45f0b31b15980082381d1d2494b180221c4940e14b1f207400b59
  | 6, 96 => 0x27689400b3f47640580120e4a00d9b91c42ac94a856226882d8ff10a08c0e35b2f2494b79d21404a4038fc
  | 6, 97 => 0x3106e54c9d310ab3cc422b0040047511e6b8ce8750022b87f400adf00400883ac60047200e00a496a0007955
  | 6, 98 => 0x18c68c0693f2680744210118c76442ac910a84c4281b264d74009290020040e8470e0008760071f8878090f9
  | 6, 99 => 0x20040d9012aa3a88381b1d44940093b036074e59cf29006daf0f950a7b400afb22644c7f9290d24a089a37
  | 6, 100 => 0xc847d8010360096b9d9
  | 7, 0 => 0x2dc1b78016dcdb5b636b002005b51676d201108001290da000b676ccd95b23636c4d8407999002d80cdb5f
  | 7, 1 => 0x6c4de5ba3716d03b0078ec6c8ae1b3002338de00100100200407b776ecdd5ba3731d8dbce9b72004dc5afb62
  | 7, 2 => 0x70cdbc0080f70a96c69384706005c1100004e0400804700d8dbfa106fc008800f96e6400008026fadf1bdb7a
  | 7, 3 => 0x4db1c736a004df40092c6e8e35c400100800800b765b4e30008021d8e2dc53783a466db22396f4e25c4387
  | 7, 4 => 0x1e00800a25732dfdcc37472e005cb1347104fdca8043a48cdca378290dd1c98016d0e49c8b76720e21b338f
  | 7, 5 => 0x744005d08022824fc00ba073ee6dcf365282215b800210ae0800b733f603dceb9c718dd1cdb76718005cd373
  | 7, 6 => 0x36e03ca438c750e9dd33a26dc42dd2b8971ee900080274603ca435f002dc4010040080040e80110ae6400802
  | 7, 7 => 0x73a011d8b73760ebc00bae70ad88009d301e009b580205ceb5d637375600800b61014ea9c2ba96fee4c00b78
  | 7, 8 => 0x70aed5ba8ec10aed0a43850049dc7636c002009d980220ee4d5c1347640040080200203d7fb750024b007b66
  | 7, 9 => 0x728dd5cabbb6faee8c31c5004401bebb96e0e958980f01ee0400804002eb5d080400459ddc1d475aedddb35f
  | 7, 10 => 0x43b007a5b0023a9c4148002ef9df0ea008841de8046f4e29ca3bc776e6000b6130c0093bb7f002dedc0bba
  | 7, 11 => 0x2e6c0135f4b6f11e1801002005b800f00200400801002dd9e13706bee45e0b717800107600f6e8efda0948
  | 7, 12 => 0x7580080080201e9b0b380272ad90008016e8008008ec790004b38ec002e6de3b90718521cabc6290f1407801
  | 7, 13 => 0x734005e6bac736dc1ba0016f4f2400802780e5407b7f798f2dc7bca6f4004020016d0e3de499b00400400b66
  | 7, 14 => 0x6f60040200401ee50023d26fa005e8bb801e64ca080401e4fc0139a01ef400100a750005c13cf6eee6dddbce
  | 7, 15 => 0x7b0dd5d100f250eb5080ec008f5de3801728521cdb7371cee8cdb6275aee483b7f002f59eabd47a6e41c2b70
  | 7, 16 => 0x6e6dd9dd801744f70e9b826e8ed5c21486dcf6ded2ea002e05cdbbb734009dfb737b2f1dc0b744b6db52dab9
  | 7, 17 => 0x282c2800b6a70af54a093f7c296db50027c0005efbac76add00080220a00807bae7bc0049a36a3a6dc5d13dd
  | 7, 18 => 0x290eb1ef802776005f281d002e05f2085002009f18ec002de1c080110a005d280a002ec1f1148004d9001386
  | 7, 19 => 0x6e8009f6b9d7d8009f2802002749cabeb3a4005f500201e505f480f002008fe8016e074c00be86d49e1f3be6
  | 7, 20 => 0x7dedfdf73706cc009b33643a4009c7bbf36ad91d8118776009b800173eda1c08ec008005b300f1f27489a373
  | 7, 21 => 0x30c005fa2866dce740080220efcdc13f27e23b1e48ec6e8ee15c8026c0dd1edbf03a6da0079bb4b67490581b
  | 7, 22 => 0x2d800400bf700400400802002011c9aa3706005c100177e009c9bba6d0fd80780130cdd1e081b002e81d1bf5
  | 7, 23 => 0x1d8f1400ba27a2011fe0ec726ae0011d2002fedd03c7420fe9c99fd7f2e7dfc0027d2e4000b626dae0807802
  | 7, 24 => 0x8063b1ce8046d900ca437f805005f50046e6dfdf1c0001e52000b93002ffd2db92002011b98017fc06c07bfd
  | 7, 25 => 0x6e6d84bc8017c4f25f31480020047637874a3b1bb9487740060280101f011e4948792ec9a0bab01e521ba36a
  | 7, 26 => 0x1d8dfdcf8016c2811e2b761d8d91fa4077ae520020016d0d8400b9a0023b1fd1486fcd7dc41f7002eb2033b9
  | 7, 27 => 0x6fcf14009d26d00040239f004e4c078046c274c00ba981502e050026e0dd07c80157d025cb00174c0055cc08
  | 7, 28 => 0x822415b100f820f20022107d6521cd3685d03e407b666ed03c00c0e81afe9fa14801f031b800f78e005b72c6
  | 7, 29 => 0x2824b1d13a071e00401001003051f6b747440040100170400400bbc002efcfd9485a07edb236e65b04e09277
  | 7, 30 => 0x2dd5bb002830fd4009790083a80780482f059c7bea002075dd3ad722e81b7ba2008f95b800182aff400bb0
  | 7, 31 => 0x720f5dbdb786c8dedd81fd002005e5baa002029b23a47ca005ceb8c72003dcc801290009c9be6792dd1b9802
  | 7, 32 => 0x7cc0080780f83ae3db825b002dbc07c1c718005bcb61002f34013747aef2dd83ac837068054193a6dd87636a
  | 7, 33 => 0x1d8521ea8027a6619b225b7e8005e3c1f00203e0f00100403c0080f744f7000bd773ae107cb8f36a00476001
  | 7, 34 => 0x6c83b1ea948758e19ba39573ade80080101e96dd614878aa1807c203f67ddf53787e8004a41ac7aaeb5bc361
  | 7, 35 => 0x29108dd6b9a01f089b200f009085c2a101d8e65ee00101ef69fb39f1d800802305036005b50023fa005dd801
  | 7, 36 => 0x8dc1ba373420009ed38c6e6dc8020047583e4a437073e0047625b7ee009b83bb760005bc3866e90912d804
  | 7, 37 => 0x6c8dd0963ca002005dfc27002dc1e3b64290e4e133e577ede9ec9f784adb88a38f4b703c013b23eeda8a4001
  | 7, 38 => 0x72800a163d77a6520009b27d502215b7a420a1e1540c792e4082b73416009b83131d89b00780185201214374
  | 7, 39 => 0x8ee9b6ba572a0100100f77e7edd83dd004006008f9290dd0a437277e841ef3f26120040236a6ecf4400b74
  | 7, 40 => 0x77e005ceb76002ff8763ba6e841c02395002006179487750a00135f7d8005ceb9985cc161740c82a005b842d
  | 7, 41 => 0x74a21400c327c4749c1001704009deb6a50ce31bfbba004e75ee92c4b6005eab648620ba183740024b1ec801
  | 7, 42 => 0x800400c35628f4db200f290f1db1a106d8dcc00801734029b41c66fed9a1a00181eda9ba0016d50cc00a10
  | 7, 43 => 0x90e1e98016e0db21b8020020080139a77a3b1f2ba06c600a1b00f002da9d6b736fe03ddfb82002215eb374
  | 7, 44 => 0x85ee69deb93008005ea1d373adcca438c0030e61d4396e8dc076100722dd1ccb996e003d080ec7f8844e3421
  | 7, 45 => 0x20ec2a080016c203c0239a0029b0e9001002718009fb876d91f2b75792e65b225b002db8013f07ac005bb004
  | 7, 46 => 0x87c74cc93a36f60120a00273ae961eb910043b1f2b96878ed40200f004009de37b78a7dc00b741d6e4802414
  | 7, 47 => 0x754da9c2bd6866e0a1f801004dfdb7b5f01e521bd8ec008df5f280f004009e3b6f002d85dd3ba7cc00800b66
  | 7, 48 => 0x726db49f8d22900b9e2b710083e402374718eb584b690089b1c2b955b4f70013bb0031000226c842521f5002
  | 7, 49 => 0x2008008016dc21620b733f63b1ce80157cd8db981b842b400137787c03dc7801004f4dd0a04290e4c02370
  | 7, 50 => 0x718d9db21345d1112040026e8f792db90002f8a21a87876e02213dc002bfc00b99002b18960027f084080002
  | 7, 51 => 0x85a005ed3a3290dec00c31870011d78047451162339488ae1407b64736ee5e20026e6d85b2100002df5fa00f
  | 7, 52 => 0x2011b6b5f003125bbbab84807400a5b890005b7bd500511dba37b00842c83b713f6215b74083f6618ea393
  | 7, 53 => 0x6da004760016e8004fdbda8943b000802718eb5ef00f01ed7ce912c332009c6001004f5dc28023260040125b
  | 7, 54 => 0x89af1c0139020e006260016db078763eb6d0e31f50f936a00800948290008761ed00312dafb6a3eedc000b71
  | 7, 55 => 0x7a6004a40013a4e000137d1d800954b676fcdc0008ec7a8005d825b0020088c44d008dcdf43ec004d807600f
  | 7, 56 => 0x7aae6876001702fb000a10736e30a42c60031392d9d273ada8008ec10ae7400b6e0020055f3e62903b1b23f5
  | 7, 57 => 0x73a0052db7401e03ca40ec7a6fd0e90020030d400b9a004d920d00276aee800ae86e603dccbba20edfdcc804
  | 7, 58 => 0x72874dd5b7f7e6d7e092be732d900100474e004010ec7d4af8a4004002005b5001290ee9ce80171908df6b9b
  | 7, 59 => 0x5d0005c7b8e008ee407b9a73eba1bc3920085212d885008008011d30020056339900304400ac66d4fa800b78
  | 7, 60 => 0x20120837d420e05df8011a4d900099c71f1420d3bb89c0062781b008e0400b7a7585200239472c03dda801
  | 7, 61 => 0x203d3c002004dc00dbd677ce4000b816c5064ea00250c005c600487a3b07c9486e10193db73004e41b836d
  | 7, 62 => 0x880dd1c9b64792dd9b836d726ee9b50027e43b1d13f473a06ce281b866009d780100401076001004dd0e9bea
  | 7, 63 => 0x6ded89bfbab7b4ede0037f01e011cf8ec36a03c024511d8f2c7c9b56e2d9800b7b420f59f539f8463b1cd204
  | 7, 64 => 0x420dec75b7f8a4005853a87b6e5df90ec728005ebb8e7daee400b6100474d0800100403c763640023b1b2364
  | 7, 65 => 0x6d51500080270a009dd95578f14d7f8014b696deebbb01f12e081d37aae04023da002004078046e0dd07c801
  | 7, 66 => 0x73a01000885004dd1b200200800400a865d0df400b8c6faaf9ba3eb6e6f322b4467491561238676c009e23ad
  | 7, 67 => 0x6faef6120010023b00127b6eef890237a6e8de9f6b866ee7312db8f008ff80ebc96c8ee9b6b6f7d6e7e2bbea
  | 7, 68 => 0x793165b82e200203d433d700203de080150d16000b8c002005b13f374474db53db71ef954380489000802004
  | 7, 69 => 0x6d51212da10614005ca1d28b6005dc801420dd9bc25b002f54079c572ee4e2d00136ad91c2b6401e511f9001
  | 7, 70 => 0x203db53e66c6eaa2e3ac78e0040239a004dd1dcc4300803dbc00103a561d600180a075d63616dad0475b78
  | 7, 71 => 0x6d4dc0011ed004dd076373817029b98028baeb204b94002005b9804002ee5ba39f75403dbc0016c2f580796c
  | 7, 72 => 0x14e147cb7a7d4fadb5b62744009f5001002ddc75b6525003dc83741d6fe8008016bedc00130a002e6ce9456
  | 7, 73 => 0x2e1000c603f6efdc880277403d2dbe56fe748a4001004dd000c38748005d145f250ffa2f3bc002d91b18ec
  | 7, 74 => 0x408de1c13f7834e45da801408009c144b8c2dcdb5001890dfdba16c004dd1c642a78e009f59071d8fa9cab66
  | 7, 75 => 0x6d4e4c763cf6d403dffbaa728349b1b917ac06e0c305002da5cd002008eb22980f7590721a0ec6d484042a5b
  | 7, 76 => 0x3dae7dba0017b8e7dfb00101f139b23bb01e74c8a3646e0009c0ba8712efde89fb0023b1c7b6e7f00040eb7b
  | 7, 77 => 0x4eb5e23995a0d85ce80170afd0b63d7290751c60ec5fe3b1b33ad792fc883b6a844ec5d700477cf54e9b85
  | 7, 78 => 0x7cad84013766f6daa2b80270cf95ff39472f05d0800f82edcdb239f7cad89bf9ed704ae22301d81cf1dd0802
  | 7, 79 => 0x810d91dd3688cb191b225b85cded5c80f7d884231bf26d0d8a234627aef11ba00f004a1e1539300266cf6ae8
  | 7, 80 => 0x1ee31eabdc754ee002002008f4574390748005eba0b79ed99b0bf86dadc1c4002721031b21d28cc3b0763ca
  | 7, 81 => 0x72a074e9b6a7ca2160bb9375aee4a20016e6e30053747aa3a92dac6290521e3b73002011c10ec6e6d8a33928
  | 7, 82 => 0x6d4ae5b8a106cc3e4a21fb75ae39caa77734004079fb7aefadf28017c6005ddb8c002dddb201d872dfdb50ec
  | 7, 83 => 0x420e0876001754f54009c57140100100f002011b30012890f40245372ced4e9001838749b0bec01e00407b91
  | 7, 84 => 0x5daf4dba36f7fe3b1c9c6977496de9ada01e00400b9d336005b9c687d2d04b60eb754e5807801722009eb3a4
  | 7, 85 => 0x732dcdb0bac80cf5dd60ec008f4dccb741d8f1dbd0027203b2022cc78e82c0237b719070763746d4840a4002
  | 7, 86 => 0x6e04a222bad78e00407a5b752d85d8b6a0020080eba26ecda8078ec3f6da8763747180b9beb6473a21476373
  | 7, 87 => 0x8d6075b800f6cceecfe8028d4510428016e8ee8e9454004e8a0942401eda9ca0026e8ee6041486e6f55bd80f
  | 7, 88 => 0x28859dc7b706ded99d6b8f004c15b6b906ded0401004704749083821d905db8382002011bd9fb6e1090e2b66
  | 7, 89 => 0x1ef55ceb698d83e5ba37f6c4de8e280101e521ee36238ae0800bc9332eb5ba393420e650800472600407ba0
  | 7, 90 => 0x822005bd36f290f8807b74683092368ec7204a1b0a5b1d8d862c80103a004762b85fee4ddd3416f6eb476341
  | 7, 91 => 0x1e4d0078020083b1c835f73e52000b7425021627948416004ccbba6264d0a43706c2f95b80ec7ccda89f804
  | 7, 92 => 0x6de3b1b48041d4f89b4a10008dfc020010083b16301d6e8dfddd37b3a4e752d93f71e00400b737205e5d800a
  | 7, 93 => 0x1e005c7be24b606dc880f6e8e3db4c5d570665eabbb6e6f5400a10002005b481d002ec007c3900803dba390
  | 7, 94 => 0x4b7118011d3008ae0fd80f8a7071dda10324e51bb3a41d8dbdd8b737aaea5dcc386c67b50837a734004013b9
  | 7, 95 => 0x1d4ee9afbba88006dceb74734e19cfb7482edbe0e00f7760048580f336eb400ba46f6004cd9486f71b8008ec
  | 7, 96 => 0x84406cfea106d43a8762c6810009b50026deeedd2004002ee8079d33dab41dcc1775add1084586f48407600a
  | 7, 97 => 0xdb7b6f5175cfb9a00496dcfb7a6f70c4052107d311802374
  | 8, 0 => 0x6c91f23938c8ec3b23dc7a01e3b23bc798f11ca3bc768eb1d001473744006390ec1d8f24764716d91c007c6f
  | 8, 1 => 0x290011e4b6c8ee03db646f01e5223a4798dee323838c8df1f8763e88ed1f23b0011d8db23ec751d91be3b476
  | 8, 2 => 0x8f0e923a47f00200800c821d91e87600200320a388029051fa3e4818e0842404758f80123fb8c8f03b23f001
  | 8, 3 => 0x8e71de3ea108e32023e3e60051ea38b6c0028423e00f00201007c708e20063e4700031ce4047d9071d639c7f
  | 8, 4 => 0x904d923ebe68f92063d477905200a40018e4dd000c838f40063b0018f8521ba0017451f8a40ec8e00052d8ec
  | 8, 5 => 0x9051bc76471005204763a48ed1c1e4c7c9060123800f8e4f9a413e6420e923d47e7491c23d0ec0031f800801
  | 8, 6 => 0x8fd20d2dc718e6840763c99063b23f0018ecd923ab647491dc76481900dca38ba48e31ce40b7490120242471
  | 8, 7 => 0x1d91bc0246f8ec3b23b4828fd1d8a447c0051ca3e4728ea5212dc724b71c9d147e1d8521bbbc98f2f2638948
  | 8, 8 => 0x7f096e38c758f51be3f47774920dd24718ec96e3cc7e00803e4138c8e51f63847e9023b23f4798f11bdd2148
  | 8, 9 => 0x8f32087625b902520a425b7491c63f2108f8010764778eb1f2380028f91de388028f0006388011d8f9a3f47c
  | 8, 10 => 0x1d91f23bc7f8ec3b23aa5b8fc03c00a108f51f23947a1d91d63f0021d852000b640051f1d14838e0dde3c484
  | 8, 11 => 0x52023a3f8744e8a3bc80903201bbb778e11e800c738f11cdd14708e11c1bba5b8f1201080ec8e31f801002
  | 8, 12 => 0x782005d23747f120e39b8f8eedd24100f7f11f23bc739023b0764811d91f241c766f400a41c834203b23f369
  | 8, 13 => 0x8f11fa39c71906fe07647c7491ce3f47c8e31d6410041d91fa38c7e0051ce3d47a9091c4761482903b076473
  | 8, 14 => 0x74920a3e4756e91d638b6990400a40b748e31d07637a1d91c47647c748010760ec002da638c82902de9b48ec
  | 8, 15 => 0xdd2389488f8dd23f3748e31f238c718ea3b007b748e31c407c788ed1e1bd3a41d8840023698fcdea3f47c
  | 9, 0 => 0x1d8520761481d8520a41481d8520a4148290520a4148
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 2 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 6 => checkCutEntry dom_59 roots_59 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 11 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 31 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 31 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_384 : ∀ i, 384 ≤ i → i < 398 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 384 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 398 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)))))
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
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1586 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 1584 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1586 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split z6_544 (range_split z6_560 z6_576)))) (range_split (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672))) (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784)))))) (range_split (range_split (range_split (range_split (range_split z6_800 (range_split z6_816 z6_832)) (range_split z6_848 (range_split z6_864 z6_880))) (range_split (range_split z6_896 (range_split z6_912 z6_928)) (range_split z6_944 (range_split z6_960 z6_976)))) (range_split (range_split (range_split z6_992 (range_split z6_1008 z6_1024)) (range_split z6_1040 (range_split z6_1056 z6_1072))) (range_split (range_split z6_1088 (range_split z6_1104 z6_1120)) (range_split (range_split z6_1136 z6_1152) (range_split z6_1168 z6_1184))))) (range_split (range_split (range_split (range_split z6_1200 (range_split z6_1216 z6_1232)) (range_split z6_1248 (range_split z6_1264 z6_1280))) (range_split (range_split z6_1296 (range_split z6_1312 z6_1328)) (range_split z6_1344 (range_split z6_1360 z6_1376)))) (range_split (range_split (range_split z6_1392 (range_split z6_1408 z6_1424)) (range_split z6_1440 (range_split z6_1456 z6_1472))) (range_split (range_split z6_1488 (range_split z6_1504 z6_1520)) (range_split (range_split z6_1536 z6_1552) (range_split z6_1568 z6_1584)))))))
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
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1466 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 1456 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1466 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720)))))) (range_split (range_split (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))) (range_split (range_split z7_816 (range_split z7_832 z7_848)) (range_split z7_864 (range_split z7_880 z7_896)))) (range_split (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))) (range_split (range_split z7_1008 (range_split z7_1024 z7_1040)) (range_split z7_1056 (range_split z7_1072 z7_1088))))) (range_split (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 (range_split z7_1200 z7_1216)) (range_split z7_1232 (range_split z7_1248 z7_1264)))) (range_split (range_split (range_split z7_1280 (range_split z7_1296 z7_1312)) (range_split z7_1328 (range_split z7_1344 z7_1360))) (range_split (range_split z7_1376 (range_split z7_1392 z7_1408)) (range_split z7_1424 (range_split z7_1440 z7_1456)))))))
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
private theorem z8_336 : ∀ i, 336 ≤ i → i < 339 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 339 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 20 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 20 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (18172284165615034538 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [12]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129577__k11_aux

theorem PEqualNP.Outside.V_meta_129577__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18172284165615034538 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18172284165615034538 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129577__k11_aux.upper, PEqualNP.Outside.V_meta_129577__k11_aux.lower⟩
