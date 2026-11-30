import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96052__k11_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x1557575715575757155757571557575715575757155757571557575715575757
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x1557555715575757155755571557575715575557155757571557555715575757
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x1555575715555757155757571557575715555757155557571557575715575757
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x1555555515555757155755571557575715555555155557571557555715575757
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (3, 2), (5, 4), (7, 6), (11, 9), (13, 9), (25, 9), (11, 10), (13, 12), (15, 14), (30, 14), (19, 17), (21, 17), (25, 17), (19, 18), (21, 20), (23, 22), (30, 22), (25, 24), (27, 26), (30, 26), (29, 28), (30, 28)]
def r1sG : List Nat := [3, 5, 3, 5, 7, 11, 13, 25, 11, 13, 15, 30, 19, 21, 25, 19, 21, 23, 30, 25, 27, 30, 29, 30]
def r2sG : List Nat := [1, 1, 2, 4, 6, 9, 9, 9, 10, 12, 14, 14, 17, 17, 17, 18, 20, 22, 22, 24, 26, 26, 28, 28]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 4
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7d231ebc4dafd327429d6d173868b475
  | 5, 0 => 0xb41bdfa3599be9b2429d6d1726fc623b1f16380d14e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff000f0f0f0f00ffffffaaaaaaaaff000000f0f0f0f0cccccccc55555555
  | 0, 1 => 0xffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x31464214543214432104
  | 5, 0, 0 => 0x721495871465032144732145872145872105
  | 6, 0, 0 => 0x872145
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc4fe018d1a503b77f5bf7fffc4880e72e5ab69d35a40800
  | 0, 1 => 0x77ffff880
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe038f1e707ffff0070e3f80000c70e18368d14ff8f1c
  | 0, 1 => 0xffffff000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (3, 2), (5, 4), (7, 6), (11, 9), (13, 9), (25, 9), (41, 9), (11, 10), (13, 12), (15, 14), (30, 14), (19, 17), (21, 17), (25, 17), (19, 18), (21, 20), (23, 22), (30, 22), (25, 24), (27, 26), (30, 26), (29, 28), (30, 28), (35, 33), (37, 33), (41, 33), (35, 34), (37, 36), (39, 38), (41, 40), (43, 42), (45, 44), (47, 46), (62, 46), (51, 49), (53, 49), (57, 49), (51, 50), (53, 52), (55, 54), (62, 54), (57, 56), (59, 58), (62, 58), (61, 60), (62, 60)]
def r1sG : List Nat := [3, 5, 3, 5, 7, 11, 13, 25, 41, 11, 13, 15, 30, 19, 21, 25, 19, 21, 23, 30, 25, 27, 30, 29, 30, 35, 37, 41, 35, 37, 39, 41, 43, 45, 47, 62, 51, 53, 57, 51, 53, 55, 62, 57, 59, 62, 61, 62]
def r2sG : List Nat := [1, 1, 2, 4, 6, 9, 9, 9, 9, 10, 12, 14, 14, 17, 17, 17, 18, 20, 22, 22, 24, 26, 26, 28, 28, 33, 33, 33, 34, 36, 38, 40, 42, 44, 46, 46, 49, 49, 49, 50, 52, 54, 54, 56, 58, 58, 60, 60]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 70
  | 5 => 432
  | 6 => 1213
  | 7 => 573
  | 8 => 33
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xda463914d27b8ff2c9610434c4532ce6c34da450bb2aa842af07e886a6e2d8b6a651f8c99ce67a35994eae0d7ec412e87ba4882879fd85df7860d9507273196d6f9c013e6c8828576a78105e69fd05b468eb1c2c68915e20634c7a035f974e5d5b348f055adfa4225ab4c2dd5a36b96e52d317594d3f32d34d3bb1d84cf7adcb49e327654616286d445db0b03ebeb5263e6313bf3d31baf73ae6877e39825b9437c7bef737c065a4378ce32b311944dd310a8ca730d606102ce080ed282991b527ffbf5524cdf67123a685e522131f5a20d757db1d8067231d5ca9871bd959141ad7d7df17ad95351592f3c215423a2613e5547b118d108c031b52bf008e1366
  | 4, 1 => 0xfe79e684fb1e94c7ea7c4565ea54a334e5f1f525de165619
  | 5, 0 => 0x1592f3c21498b8db1458c11e1413b853136366fa13205a3712b6127f1168e2c111036410105548951007c3300fce03210e89c7bd0e4455b40e1b94310de894de0d95e0800d87250c0d2678740d213aee0ce3b92d0ccfb8b40cab8f320ca3b5de0c48d9830c3898fe0bda19a70bc49caa0baf0a960ba53b0d0b2255ac0afe9ac80af5ac370a942a3c0a8572060a5155b00a315d030a1adbd709e7587c097748b2095df661083f983608008e8a07d4964407be2f99078d6659077ca0d80778e57d06dba54f06703b6b05e739490578d321055e151e054cbbfb0521616604b2213404561dce03a41b17027d669601c8418e019af63a01167bd800de221b00b04e84
  | 5, 1 => 0x2f8890c22f4ca99d2f1805242dd972982ccd5d412c6f6df82c0e14a12beba9472b2676e22ae7b9182a419e4029b263f928b54e3f2756de812704ae1d26bcf70d26ba18322610c534253f68e224e0e81d24d3203b24c2519524b08e1a2464af08240c6fc2238e47b322bae9302242147121d0dfcf2175889a215bd7b6211131e620d6a234204257d7202215df1fe21c621fb430e41f65ba071f2f0f971ef2605e1ec2c88e1e3ff0841e1856f91e072d6d1d4bad201c811c731c503edd1bbbdf641bb87cb31b78a2d41b6e74481ad7d7df1a077bf2198e268b1985d5f3187ee624182a2d0417f1273f17ccced517adad4517040001163e0d7d162cf7fa160e0d1c
  | 5, 2 => 0x551f6d875451ab2653ee1cf252f2ecc552eb208951cd234251a0c9354f1211dc4ebf37504c503c414c0aad3f4bc369a54b8e4ae44b2379874add30a04ad369574aca242d4a9111814a36d4464a01191c49923ccd49743dfd47c0adfe4616286d45e07b9a44f4df8244bba44a44b8a0fe4313ff5c428e42794266018b423f5ac441fe0f234155f230411f27164089d8d23fd709693fab6a353f6f9b6d3e43727c3e0f01bd3cf59fa73cbb5e973caf63413b8b6db139bf5df5391233bc38db2639383bf86137fa092337cb75e9377c4b0137514c6e358fa63e3550613934a3ae96347b4f2e33ebc5cf32c21d5431371cc530658aff303a89343005508a2ff0fca3
  | 5, 3 => 0x74b28e8b726a145b71b22c7c71b1e0d770d0d5a46fe4f7426f155df76e9060dc6e5dbcde6ce531596c7f449a6c6562766c113f526b21acef6a1ae3c66a0153b269fd05b4692c6ecf6919958b68cf07606806a54c67fc221e67ca1f546739f17b663d78586456e10663f793be62e2f89262c507ea62a19e3f62253be4617cfecd60c65488608eb1c75f888d7a5f80cee15f78dc055ed8d0bf5e9d4c1f5e8eeb995e3e8fcd5df7249a5dc66c1e5d8789625b7a70675b00c74f5a830a9b5a723da35a02037559f3089e59df37c55996a0465971caac596269aa58dbdbed5868ab93585d9d7e583ef84757f26efb57c6dcc757b35c895612588855fa39e25570f1a8
  | 5, 4 => 0x9ef332d59edcba919dce12459d4be3f09d2f1b169b8244c59a188de099b8c97d98a2edd49883fe5b9811b16e9612013c95e02aaa95889c42954ae4b7951c0c82945a2f0e9455e88f93cfaeae93bfa81d93b6baa093b1097a92ccc5db91b2de178f717c948f35e44c8f09dcf78e04a16c8dde86b38a8a2d8089db9cad89b01a3f888ce4528888c5c986c09eb48632cb2683f67197839425b383492c7f8230e3a1811b779d80a91fd4805dbe157fe453c67fba53517f7882e97ebdced97e1b53347da9f8037d81ff367d528d577d4f84c87d47cfd47d2d73be7bd693807a783af77a6a6ba378a13f597852ed4477fb2481765c7e7b75b25e0f7567431c74e0e01a
  | 5, 5 => 0xce097c74ce025923cc316c79cba49ca0cb3a897bcb38e99dca7b43c4ca318363c87b849ec8373744c7f4887ec677c49ec4e68c1dc37dfdffc2c2e66ec26c14ccc215a156c132e081c0ad7dedbef50b2ebe0b1669bba2d236b96b4206b911e62cb8eedfabb76db430b6c79958b5c87e0eb5b5a85fb5a85342b5a82bdcb56d3595b5462c2cb4e19bc9b3343584b2f3d278b2b73a54b1996210b14f655fafd66419ad8c7a07acf65b6eac59c82bac56d260abe9114eab52e798aafeaf40aa922574aa13ab6da90df9d1a853fc20a7fed1d9a764cdf1a6ea4593a6e2d8b6a67803c1a66de338a5be43d0a5b456e3a54819b5a3df8fe7a3537e48a0c19a099fbb6e5e
  | 5, 6 => 0xfc7dfaaafc16250bfad0776dfa210620f9e01c22f5ef0063f30495c1f251048ef163e0b2ef807674ee3caa94ed58e886eb07f5ebea973885e6b4c5b2e64eac33e498c4b8e2f4d104e2acf751e2ac04bee2377662e0abee75dfe4051ede9bb1d7de56981fde322306dd4eb7d5dc8db5eddb6d0b29da463914d970e56dd868098ed79522eed72761dcd6c1282ed61a3b0dd5b3ab3dd4a5fdf8d46629f8d3d1f03ad2289621d1ccf6dcd0d556f0d0866a43cf37e9aecefbcb1ecec72f81ce268ef2
  | 6, 0 => 0x72886b5070b6e2706e4120e06b6b95906974e47068dc3d406533b1406494e0e063e10ec05ff187405fee19c05e9bafe05bfdea505a7632d058d1e990573298d0567fa5105668ea60558c6c40544534b05437c4a0524aa2c0518d5c504e437fd04c9649b0478b5ba04675516045a056d04547ac40445ec04043a407d0438fa7d0401131c03fe10b503e8417903cc60dc0390b6ab033f33a9031c9750031476fa02f60f2802f2e5b202d338cd02a877cd02a69759027b432e026aed280253d81a0240b0b9023e5948023e33a0022ca8b2022760e601d045a501befae20188baf801588b9b0104b42a0084b00c00412c3d0024af72001f238800196e570004ac72
  | 6, 1 => 0x119cc4b91182c6e911465b4811418fe410f7dc1910ee966510d6ef0210c02fbd108dfb0010770cab1042be7e0feca8e60fce03210fc5ca4e0f90e7c10efc98350ed48efb0eccb7400eb869970ea563de0dfe87010df9e0690dc576640d8687440d15d59f0ce919930c76b2fc0c58a3390c5373540c3d02b30c39e7af0c2606440c2387bb0c01601d0baab2fc0b902c6d0b760dc10b2255ac0b052fcd0aff8e180aa50bd80a4b7ec00a3edfed0a232fa50a07784409c5e14a09b2dc29099be5590983cd51097f42550979a5d3095e84ee09571b04090bfa2608eb11d108defe5008c0717608be569a08a714d30892ea83088b9c37083137aa0807ec25079816f4
  | 6, 2 => 0x19791f7d195dd60e1951eec819264f9419084dea18a1f77718917f9418667dc9185ae160184d71d41841966d182d02321817360717e5a7ad178f9dc8178a39e2178028051765f31f1763a33b173fcca617384bbd170095b516e53d6716d1a88d167d5873167b58e81625fbcd15d150fb15c00e1e15a29c41158e7b7d153315f2152b19b514d0213d14cd083e14c11dd314ab8778149e9d9f149a449b148feb9a1477de60146dd6781442dc7a1401a17513e889c513e23a6c13ce865113b13c8e137eabf9137541d9136636bd131b153c12a8bcce12a8906c128e14221274662d126c23b3121dc644120ee26b1203045e11fcb88511ed128311dfeecf11d7ef0c
  | 6, 3 => 0x22de102d22cb4d0d22c6c56222b64e3e22725c46223ceb57223769d321f40ce021d6d25821bc88db21ba041d219084bb217e88df215bd7b62139939a212acd6b20d3d93220cd33b820cb8e522039fdd71fa76a351f1339b11f0910ea1ed2190f1ec054711e68e75a1e3738341de8e6291daf23d21d7550671d62fcac1cc1c7601cb4d3181c321cbe1c0b1db81bdc203c1bd114f51bba40231bac78411ba8fd461b8989a61af080381ae554351ac720e31aab972c1aab4b721a9a0c751a9951631a81704b1a6e248f1a5c11a81a3d0b5f1a2abd101a15fd511a14606c1a09b19c1a00311a19dfaf4d19b9c86819b7757919b22bfc19af0e9619a5521619a09555
  | 6, 4 => 0x2c5e54df2c05dd8b2baf016a2b88840d2b66d5862b42fd002b1b09a12ae7b9182ad82ba32a77ad5e2a419e402a410c032a21e8552a14207329f9f12b29ef1d2f29c9f845299e07c4298caa25296c5440294cfc6729475b4129330f5e28f8263928d427a8285367de283a0e3d281ee37b27bf8f0327bd8e7e27b164f527a2b1ad274dbfde26b622e026a6019926785010267565b7266a576826677163266450272650eca3264570c025cfafe525b515bc25773e40254f9c34254dc783253f8be52509304324ebf29024c13174249e5ee6244eb6272438f92d2422555d241a1c8a2411b25923a8da94237bfe7b2376d17e23582dc023132faa23120fee22fc9bdb
  | 6, 5 => 0x36f8b52a36ca0a013690e87b36874aba367fe06b364134b4363ceb563628707535f050a635d5c69d358fa63e3564ee2135636ed435389f97351c61e83516c61634b9efcf34abc1a9344e166f33f951ae33f5467333bde23333b0f4e333acc47333888b013385f82633746944334b7911332cc9dc32db49ce329818b03266d743325dd81632008a2931be3162318569d3314fc4ae3121131f3116b5de310a6c5f30c5a1fa30bee86d30b17a1b305bb5123020be7a3007617e2ff4f1b92fedf4002fe2e0532f8a205c2f4894ad2f3679eb2f2c033e2f16dd022f149e4b2ee5b6912ee197fb2eb2619a2eadb3d22eaac7592d6ecb4f2d4599c22ce13a5f2c9221e7
  | 6, 6 => 0x417ae7e741794a504177077d41730c304103154f40fb2d0a409f53bf406fa4ca405380cd404296163fd129013fa6ffd33fa021c53f8b2cfe3f7698e23f4ca2aa3f313b653ec0ecb33eaab5b23e8136503e51fe3b3e26d9273df392da3de6e0fa3d9603653d883b833d7b1e3a3d6b019a3d3209773cf948e23cc117773c904c443c5d338d3bd37f5f3b9858393b3a508c3b1c0a203b1a26273af7e42c3a75cc833a728eb63a6071293a4139e73a241b1b39f45ca439c1856939b474a339aa4f6c39a6d15b39955ad53980deed396b594f394fcac6390d0b543899aedb386c35df38591bb5384380063818317e380ca03537efd38437ad143d37a5ab2f3741517d
  | 6, 7 => 0x4b2d11db4b17d48b4b014a6c4af0b99a4ae5bac34ad794c24a974fec4a81d6d94a5fc9114a4bbb034a4282984a19e0d64a0e520d4a01191c49b1cb3f499b5245498f91fb494d6eaf4948fc3d494735504926b51049215d7348efa47c48ef7a5e48d297494889fdae4881c4db4856c310484290cf480017ee47ed9aea47a969a6479a42c34798997147623978466a846246638c154616286d45d63c98458feefb453591d2451dffdb44e317154487986f4475c2c44433037d43fc1d4d43d5dff243cfd02243a6d47543a4ce5743611f16433fa33f431260db42e2380a4298d5b3426d9733422d12f3421efd3341f44f354197cdb141814761417d6d62417c5d42
  | 6, 8 => 0x5785626657050dfa56f5484356c2b53356b21c8456a52614569d4e59566abdf6564bdcd3563267f65630c6f755e63f9755dad25355a8a4e4559b09525586900f557f5c91557be909557784d654f6b5bf54aaa4ce549d984f544d5c36544174af540cc15553ac12f05363c405527c935652138bae51f4736e51eea6ae51e96a1651a3b2295190112651689a82514d96cf50c083ea4fff82024fd63c634fce462c4f852c6d4f5a6fd74ededf1b4ed591294eb4e2dd4e967e4e4e8eef6e4e7421054e2ee3624d71a1d84d0295c24cf748a54ce69ba94cc5fa3c4cb72e2b4cb4cf164cad02654c70991f4c3ac3c24c0b84464c0423914bd9d5a34b8b4c5a4b60c777
  | 6, 9 => 0x6437af456412729763e8e7d0638aeda5632c349263274522628562b16261cfa961ede05661ae76a961998a686182c315617feb5d6130f73c6117005560d36edb60cdeb92608eb1c7608678f4605cf992605add075fe7cd205f3e17145f3c4a0f5f16df6a5eb2b9d25e9d4c1f5e71f8f65e656a0e5e29836f5de319535dd029f45daf1b135d9e8de65d6eca4c5d539acb5d4a6e025d3edab75d03b9ec5d03ad0b5cfc81f05cf2b5ff5c8e153c5c83831c5befa1445b54c5be5b3a8c005b0b3ef55ae82afe5a75721d5a2691c759d95b00599395ba5967cb1f59328847592a4abf58e7bdd358dbfe4c5883ea5058017ea857febcd657f9b4ea57cc0cc357abf56d
  | 6, 10 => 0x715da11471426420713584bc7127bcda7108a762706fc19e703bd372701c39856ff228d76fbc78d96f986eb36f81fc0e6f2dc9df6f090a536f043d436ee8d5556ee525036ed9c95b6eaf552a6e5c328b6e1aba406d5d4dc16cd3af3b6cd020406c9f13a56c8913746bc331326b6f08336b2ac9b66a7ef1cf6a5146a36a0c85c16a0206b569efbffe69d6397469c4a3f968c0db83689eda76689495456866d1d3684ea6b867b83906679c2b59676bb23d6740b072672381046700302366fae65966cfa9b566c30d4f6694b153667b89e2664ccf856624a083661766a5658297b7657fbaeb653afcda64ed5a0164d792ef64d6a626648f1a2b648c061364618c5f
  | 6, 11 => 0x7d39201b7d384bf87ce3df407cd889d67cce63a77cc86c177cb91a417c8f25d37c27920e7c21208b7c07eb4e7afe7e117aee6ced7a92b2b77a5d67a27a2269da7a1a3cad79cd3ffc79bafddb7976ef16796e7aac796125a87959055e792e645b79265e9d7921bb56791c03dd78fc834178ea9f3678be881078b54dc17891b1e4788ff4d678734632784a37a47831d83c77c76e4b7751c4e1772d50a8771196b77702de8176e41f85767b5e72765ac9a9762c3e5d7611a2df760b20f27603a2dd75e0071a75d6a32675d13e92756aeb3674bcc57d74b28e8b7452eaad73e89d1d7393733f7356bdfb729330ea720f427a71fee3ba71fe05ed71c71b6c71a8d4f0
  | 6, 12 => 0x89f0de6989db9cad89cec5d189befd4b89bd2e7189aec08a8972fedf8931f00e88dc7bf188d6051288ad1ada888a4536880cdd5b87f329e78779fbe0874752008697e97e868894d7862eae4f862295548614974685d1b7bf85c3efdd8577d88584fccbd18498e7e7847b5ba0845c63d2840206a983fd562083e13715839ce2a7833fcf368308306482e5430282cf70fa827719248232a1da8231084281aeace1818d60468182b7598103242c80f382ad80dabcd2805dbe157fefa5537fe8c8977fe581c87fcf8a267fa1e4517f5d02fb7f5b88137f20d6ab7f1707227f0b838f7ec2ff147e7f34b57e7658d47e6b005c7e4fd77a7e3c1c8b7de26d157da27d9b
  | 6, 13 => 0x9419aea494135e459353e877934f2dc4933784ad92f9ae4292d7861c928ccb8b927e36f29269c50a925b9ccb92378418922d5e4591d7069f91d301e191c187f391af9a519199b1d9918b201391880d4b9180cfe5915e5498912b58d69124d90190bd793590b9010d90853dfe8fd0af078f9531948f8cf8c18f8431c68f7d1bab8f35e44c8f308dbe8f2338a18eaae5848e8f8f8d8e2636518d7584e38d6af94f8cee96f48cdb19438c6eb7d78c452fcc8c0b847c8bc8cd718ba0673b8b7565708b62f3548b4e15358b4987898b468ce68b3be9d98b34a47b8af4dc708af48f548ad5b1988ad48a0d8ac705ed8a7a9db88a6dfa3d8a5ef65a8a4f9bed8a162056
  | 6, 14 => 0xa75d91e4a713fbb5a68350eba6768364a63d7091a5da4240a58fa037a55d8768a53f6165a4cd1909a3df8fe7a3a74f86a34e01baa3363a9ba32908c7a2b12677a296fa28a2642b0fa24d3e86a1f6af66a1ea4d8da1cf4a14a0c344fda0bf9eaaa05481699f6861d19f2eb7e69f2bfd249f18498f9efdaaf79ea165819e950e899e6e1c509dee67ec9dccd3d09c808b149c7f14889c7b3be79c6f54319c6e691e9bd345fc9b6b0af29b624f859b5a8a139b5572649b27740c9ade563a9adb35989ab199549a3c86029a2ec32299f0e88f99e91fd0998bcfd199748634990056b998341daa97557c8896dc14bf963d16da95b99e2f9582637995225003942d0a49
  | 6, 15 => 0xb6db23feb686bea0b62bf158b6187b80b6142983b5ed3c51b5e529a9b5830b9ab574c2ceb56a9d84b5681dccb533f09fb437600db3667e10b3110d5eb2aa4fc4b22ac669b2295fe2b21e551ab2003480b160e5e2b13c9edfb12a1186b110084db102406bb0f756bdb0d17b42b0b62913b0499080b03a9b5bafd6b392afc57384afa67aadaf58ea2faee36e06aecd9d6cae7a07f8adce3011adc6b8efad81abe0ad70f268ad3efc4fad2c0b55ad245454acf8785aac6c4013ac59c82bab42051eab271925aac31883aab60831aaa94f63aa9b5389aa939139aa7c5c56aa4ba25eaa014fa2a9d0c5fca99d6bb8a9012b27a8cc5a0fa8c22d4ea8047d68a7bee4c1
  | 6, 16 => 0xcb10664fcadec611cad7f953ca2828fbca011952c9ea9cccc9ea613bc9c1042bc9ac6cdec955416bc8fb5bd3c89d7b8fc89b3aa8c8897092c85246a6c82744dbc80b3e80c786c63dc6efaa1ec6d3cde5c6d23c35c664b8dac5cd3b79c52d6e65c512954ac4d78a53c4bc64c2c49e2c96c484c5f5c46e9414c372a021c36f2174c3248b03c269577ec2310365c1fd94bec19cda02c1438dfbc0c5fa01c060a091bfdf6e4bbfc20856bef85166bebd2cbbbeac423ebe3bf042be0b1669bdbc8780bda8a05bbc8b9d4cbc741982bb82d703bb2c83cfba26d3d4b8835ffeb866ab97b82b64afb7c8f818b7ad0865b792a617b763de43b749d50ab71d2031b6eb0984
  | 6, 17 => 0xdf9bd708dea4ce9ede322306de29ad41dd03a133dcf7b9f8dc9e3ae4dc686214dc3ae06bdc0d1a39dbcacfa9db18e957db14ea86daf62e49d9245039d86b01e1d83420ded8326b5dd7c8ad1bd79dcfa3d79522eed7560820d72761dcd6985041d666a11bd62fd79ad5ca8787d57d319dd4861306d45296d2d3dc1b95d2b65212d29d8d76d24b31b6d2289621d2205d4ed1f8e2cbd1bf8f5bd1ac33c6d1a3faf3d1256833d11892ced0866a43d07db1f3cff14dd8cfa9f353cfa8f22ecf9226dfcf89ee0ccf7ef188cf57e870cf363de9cef40486ce6a62a9ce5e6197ce48758bcdbc84d6cd34ca7ccd0d9aa2cce47c04cc68b3bfcc3dbb03cbfdef38cbcbe9ed
  | 6, 18 => 0xffef173afe5cfcdcfe4fb680fdfbf995fd092d12fc02cecffb964055fb1bc502f9f5fb7ff8d2d784f8cfc7b4f84bfb78f7f56088f7ad0e01f6b5bc52f65e8d6cf5d8d152f471a2adf36d449cf3498f0ef1b74c4bf1b6152cf0c4596cf0a2a9e6efdc7d24efda37b6ef959e75eea08ed6ee139e3aedea070ced5e15c5ed14e65eecde4c59eb38b4eaeade12d5e9827d08e8d6a521e7dac0d6e7020a6be65f5618e5c38c76e51c294fe4bf9f8ae4bc6908e4870e49e4529733e3c6f487e3a3dd15e3963e6de356c357e2d0e57ee2ac04bee2295a12e1dcd815e1d78511e17ef874e1309fe6e12b8cdfe0f48f56e032bb3fe0230bd5
  | 7, 0 => 0x147387c814445611141f8fdd140ddc3213ec0a3313c64d7e13b478a213a260fd132f5a02129b112511f546a611c9fc59116ab8e310739a89106602d21044ef600feca8e60f90e7c10f88aeee0edcd7070ed48efb0ecd7e060eccb7400e62c7b30e50224f0de1f81f0db6ae630d31a8270c23ba7d0c0c577e0ae68dfb0a5133e10a4a180909d69a7109c8d28f0879d88b0801277907f908f707852a5a07540f0806e4120e06d33f7406c8af8106533b140626d891058c8cb80544cdf6046cf47e045a056d0451cc9a043aed2d0402104d03edab4903a5f4b3038f05d202fbbdeb02f5fddb02c7e1c60218385101dd076b01c0cf2f0185e19d00f26ece002f4827
  | 7, 1 => 0x264ce74e25720095250869ae24f1d90e24c4815c242a74e0237bfe7b2358f6eb225227cd2222d26421f40ce021da3c20216845b4212bd53220bd10b4209463142070a6002039fdd7201138cd1ed943511e1b1b781df0a8231dbf2e791dad523a1d0c61251cf1298c1cc9b3b41c7f660e1c567a591c1160c61c0b1db81c02e4e51bd38e271b6588df1b30b0d61b22957d1af782c81ae554351a28899f1a1b5c1a19e4b47719c2d80519b22bfc19b15e681983ef5b19728323196939d2196926bf194d07b418bc18ae18b98c20189246be184d71d417c2485d17a485a01780280516ed244d169ad4dc168319a4167ebc1d161ad833159b56a6147ef837147be17a
  | 7, 2 => 0x3d99f5103d7b1e3a3d3b09133d32d0403d084ce73d0508da3cd4cbae3cc117773ca49d893c5cd0913c153f903bcc4b8e3ba453603b4067bb3aefec363a9cdd1a3a2919be3a1a9e3838b8fc73386dc675384956683818317e375c328c36ce802a36c151b135e35c6635db23933578c84e356a86a3352ef43834d1c21a34bd92e33463105d33ac494933513a603284d74d31c32ec3315f0dca30cd8a4230b17a1b30a941483092a0e22ffd69612ff00c9c2f55b7b22f1086872ee1b4002de5fa242dc35a212cf45da32ceb381e2c9d909e2b42fd002ad82ba32ad2a9b42a36041229444417292e66d928f2496d28f185fd28dc699928a5bcb427b164f526b60929
  | 7, 3 => 0x509f8ca3509cfade50429db55015e3964f85907a4f1c75a54eb1e7524d8180284d2f3c8a4d2885244cd3f7294cae6cf64ca3de694c8d80f44c8364a34c1021324c0b84464c034b734c02950f4b550f714ae5bac349c137dd49a1a3af493d4cfb48be36e948a30f48480017ee47e5621747c656fb477294e6470ecdb246e757da45d1eda1459a6236452bb7f6451dffdb4514c0b444efaef644aae862448b58424488eff643cfd02243a4ce5743a4bde943876b20436b52c04323f83b4303f2f442a809fe41ba41a0417604ab4125de8a40fe68b2408d440640564819400015073fd89f2f3ef2c9303ecde4943eb5e2393e51fe3b3e518b853e22f7d83de6e0fa
  | 7, 4 => 0x6bf88c416afb3f026ad542766a9da52b6986998d688b91116874221a67e36ec2679e3ab8679b211f6722ad0067103ec5664a2e4d6608c413655e0be164c1724564bb1a686482b4d9644d15206438425e63ff7f47637ad3176356820c62125aeb61ede05661b0ce8d6139bdd861356e346114172b60a42f02603fd0126013f4555fecffb25f40357b5ee65ec95eb2b9d25e4f53365db7a25f5d3edab75cfc81f05b53dfd65ad310425ab5abb15a910ab55a24f22f5a0f56b1595bb8d4592b668a58871ddb5883ea5057c463485731eb8a56c7b294562609a6555e780a54f23f9c54aaa4ce537f76e652e1023b52b235145223ea5a51f4736e5164663950c1bb7d
  | 7, 5 => 0x89db9cad89bf9e39895dd9a1895198f188c8f86088ad1ada8863d05b87b4a88f872633628644821286229554861a5c8185cf5b4385b3ccb185a3bc0f857f3777855ede988507f4ca84fccbd184d8e40084d2c17584613cd483b31a7d8374ea7983490ab0833fcf368302b3d6824f20f681f06d128130b34b80b18522809d616c8077f7197db0481d7d601b887cf79aef7cc8e7197c7dc63b7c42909f7c3a52057b7c8fb07ac3e1087a98c0657a3e2a5c79ff8fe979fc07f679cd3ffc78e4f5a278ba6f2e77cbd18276abcfae75d4877f739f2b397278be2071e3fb2171a8d4f0719204c56f36b6b86ee525036d7263e76d5d4dc16cb455396c96dad26bfb0bf9
  | 7, 6 => 0xad7136f2ab271925ab1ee052aa7319c3aa014fa2a8d53ae9a8aceb64a888922ba837e8f9a7de7870a77550a7a7376a35a6ea9da8a5ef21d7a5cfa42ba54349f0a4e7f955a42a80b8a4234630a3dc3944a3bebdf8a37ea8d1a32c9765a304b735a258df4ea1f4e361a0c6aa12a07a6a939e950e899e86591b9deb9d439de979739de491ff9c26fc249b500dff9b0e75849b0132a19a31aaa699d4553f99c2b8b898fd6fd797e4107297aac54296f519d9956af0e495546bd094acc95294ab5faf943d5a6793ffe5d592a935379244de839242763791869cbe911bcb6190dec3a28ff96af68f8b65ae8cc0460f8c5bef5b8c0b847c8b9a7c8c8b3625d88ac1d328
  | 7, 7 => 0xcdc8ba32cd0d9aa2cbfdef38cbbcb7cecad7f953cad34aefca2c216cc9ad816cc9ac6cdec98e47ffc972257ac8edb51ec8e27018c82a4e78c77e7691c629c73fc55b362bc43bc065c353e105c2d474bfc2157f87c1959e42c18ac36bc0a94172c060a091c026c9e4bebd2cbbbead66f1be620e8cbe01f3a8bdbc8780bc69a964bbfbc9c3bb5f66ffba6f74b5ba2b822db7f96484b7d2f7b7b7ad0865b7794bf6b749d50ab6c9277eb612da9bb60aa1c8b4ed1118b34b2de9b275c1e6b160e5e2b158ad0fb14a7c74b110084db102406bb0bd8805b0b62913b0b06ff8b03b1c5fb0316723b0049811afd73875af359018af0a244eae08364cadf473f8adcd7c31
  | 7, 8 => 0xff0a3806fee73185fe3ef46efddfc652fd373359fbd7e007fba0a51cfad0776dfac83e9afab21684fa4e329af92dd199f9294428f8ec2452f8037aa5f61649e1f528b1c9f46969daf3498f0ef2f404dcefdc7d24eeca28f2ee503ca2ec663512ec58a0dbec01c0ebebf3dd49ebacd05deb406b8feace13c6e9a9cac8e9430aa7e604fcffe5f93c5de50d18f3e3963e6de2a22ed1e2295a12e173acfee010dfbadea4ce9ede7c5035dcf66048dccedae9dc686214dc5b1b28dc06615ada067d68d99d6794d982c8fbd95733d7d5f72ec6d24ac501d175aa0ed11892ced0c9d227d0bc3a17d07db1f3cff609b7cea8ef3bcdef810b
  | 8, 0 => 0xf92dd199f61649e1f56a71faee12c54dc43bc065c0a94172bc1d1430b749d50ab40748eeb160e5e2b158ad0fb03b1c5fa42346308ff96af68f8b65ae8302b3d677cbd1826e42438269904ec96356820c5d017f5144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf17a485a0167ebc1d043aed2d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc8888cccc88880f0f0f0f0f0f0f0fff88aa88ff888888ccccccccccccccccf0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa333333333333333300ffccff00ffffff
  | 0, 1 => 0xfa00aa00fa000000ff00aa00ff0000005555555555555555ff003300ff00000000ff55ff00fffffff0a0a0a0f0a0a0a0ff00aa00ff00a000ff00ff00ff000000
  | 0, 2 => 0xff00aa00ff008000ff00ff00ff00a000f0f0a0a0f0f0a0a0ff00ff00ff00ff00aaaaaaaaaaaaa0a0e0e0a0a0e0e0a0a0eecceecceeccccccff00af00ff000000
  | 0, 3 => 0xe0e0e0e0e0e0e0e0fcfcfcfcfcfcfcfcc0c00000c0c00000f0f03030f0f03030eecceeccccccccccee000000ee00000000ff00ff00ffffffff000f00ff000000
  | 0, 4 => 0xff000f00ff000c00eeeeeeeeeeeeeeeeaa88aa8888888888f0a0f0a0f0a0f0a0ffccffccffcccccccc000000cc000000ffccffccccccccccff000000ff000000
  | 0, 5 => 0xcfcccfccccccccccfafafafafafafafaa0a0a0a0a0a0a0a0faf0faf0faf0f0f0ff00ff00ff00f000c8c8c8c8c8c8c8c8ff00aa00ff008800ff00ff00ff00cc00
  | 0, 6 => 0xffffff00ffffffffa0ffa0ffa0a0a03333777733337777f0f00000f0f00000ececececececececff003300ff003000faf8faf8f8f8f8f8eecceecceccceccc
  | 0, 7 => 0xea00ea00ea00ea00a8a8a8a8a8a8a8a8f8f8f8f8f8f8f8f800ff55ff00ff77ffc0c0c0c0c0c0c0c0aaaaaaaaaaaa0000ff88aa88ff880000faf0faf0f0f0f0f0
  | 0, 8 => 0xf000a000f0000000ffaaaaaaffaaaaaaaa00aa00aa000000f0f0fff0f0f0f0f0eeeeaaaaeeeeaaaa8888888888888888ffffffff00000000ffff0000ffff0000
  | 0, 9 => 0xffa0a0a0ffa0a0a0ff00ff0000000000cccc0000cccc0000ffa0ffa000000000ffffaaaaffffaaaafffcfffcfcfcfcfcff00aa00ff00a800fff0faf0fff0f0f0
  | 0, 10 => 0xaaa0aaa0a0a0a0a0ffffff00fffff0000000555500005555ff00aa00ff00aa00ffcc0000ffcc0000ffff0000fff00000ff00ff00f000f000ffffa0a0ffffa0a0
  | 0, 11 => 0xfa00fa00fa00fa00fffcfffcccccccccee00ee00ee000000cc00cc00cc000000ffccffccf0c0f0c0fff0fff0fff0f0f0fafaaaaafafaaaaaeecceecc00000000
  | 0, 12 => 0x55550000fffff0a0f0a0f0a0a0a0ffffffffffff0000ffaaaaaaff000000ffffffccccccccccf0f0a0a0f0f00000fff0fff0ff000000ffffff0000000000
  | 0, 13 => 0xffffaaaaffff0000ee00ee00ee00ee00ff00ff00ff008800c3c3c3c3c3c3c3c3cc00cc00cc00cc00ffffaaaaffff8888ff00ff00c000c000ffffff00f0f0f000
  | 0, 14 => 0xffa0ffa0ffa00000ffff0000ff000000ff00ff00cc00cc00ff00ff00cc000000ffaaaaaaffa0a0a0eeeeeeeecccccccccccc3333cccc333300ff00ff00ff00ff
  | 0, 15 => 0x5555000055550000aaaaaaaa88888888ffffffffff000000ffff0000f0f000000000ffff0000fffffa00aa00fa00aa00fafa0000fafa0000fa00fa0000000000
  | 1, 0 => 0xffffaa88ffff88880000555500005f5fffaaffaaffaaffaaaa00aa00aa00aa00fff0fff0f0f0f0f0ffffeeeeffffccccffff3333ffff0000ffccff00cccc0000
  | 1, 1 => 0xff0000ffff0000ffffffff00ffff0000aa00aa0088008800fffffff0fffff0f0eeee0000eeee0000ffffccccffffcccceecceecceecceecc5a5a5a5a5a5a5a5a
  | 1, 2 => 0x33003333333333ffff3333ffff30300000cccc0000ffffaaaaffffaaaaffffffffffffaaaa0000ffffaaffffff00ffffffaa00ffff0000eeeceeececececec
  | 1, 3 => 0xffccffcc00000000ffa0ffa0ffa0ffa0fafafafaf0f0f0f0ee00ee00ee00cc00fff0ff0000000000ff0f0f0fff000000eaeaeaeaeaeaeaeafff0fff0fff00000
  | 1, 4 => 0xcc33cc33cc33cc33ffa0ffa0a0a0a0a0ff88ff8800000000ff880000ff8800000055555500ffffffff003300ff0033000000ff000000ff00ee00ee0000000000
  | 1, 5 => 0xff00ff00ee00cc00f000f000f000f000aaa8aaa8aaa8aaa80f0ff0f00f0ff0f0000055000000ff00ff00a000ff00a000faf0f0f0faf0f0f0fffff0f0fffff0f0
  | 1, 6 => 0xfff00000fff00000ffaaff00aaaa0000ffffaaaaffffa8a8fffcfffc00000000ffffffffffffccccfffffffff0f0f0f0cccccccccccc8888ffff0000aaaa0000
  | 1, 7 => 0xffffaaaaffff8800ffffaaaaffff8080cc888888cc888888fff0fff0fff0fff0ffff0f00ffff0000ffc0ffc0c0c0c0c0000000ff0000fffffa000000fa000000
  | 1, 8 => 0xff88ff88ff88ff88faf0faf0faf0faf0aaaa0000aaaa0000fa00fa00f000f000a5a5a5a5a5a5a5a5eaea0000eaea0000ff00ff00fa000000fffaaaaafff00000
  | 1, 9 => 0xeaeaeaeac0c0c0c0ffff3333ffff3333ffccffccffccffccee00ee00cc00cc00f3f0f3f0f0f0f0f00000f0f00000f0f000ff00ff0fff0fff00ff00ff00ff0fff
  | 1, 10 => 0xf0fffff0f0fffff000000000000ffffffffaaaaff000000cc88cc88cc88cc88aaa0aaa0aaa0aaa0ffffaaaaffff00aaaaaa5555aaaa5555555555555555ffff
  | 1, 11 => 0xffffff00ffffff00ffffafafffff0000fffffafafffff0f0c8c88888c8c888880000ff00000000000ff00ff00ff00ff0eeaaeeaacc00cc00ffff0f0fffff0000
  | 1, 12 => 0xff00fa00ff00f000ffffffcc00000000ff55ff5500000000fff0aaa0fff00000aa00aa0000000000eeeeaaaaeeee0000ffc0ffc000000000ff333333ff000000
  | 1, 13 => 0xf0000000f00000003333333333330000ffccffccfcccfcccaa000000aa000000fffffff0ffff0000ffffffffffffa0a0ff00ff0055005500ffffffccffffcccc
  | 1, 14 => 0xcc008800cc000000aaaaaa00aaaa000000ffff0000ffff0000ff55ff00ff55ffffaaaaaaffaa0000ffccccccffccccccff00ff00ff005500ffff00ffffff00ff
  | 1, 15 => 0xff00aa00ff000055aa55aa55aa55aaff00ff00ff00fc00ff00ff00ff00c000ffaaff0000000000ff55ff5555555555ffff0000cccc0000ff00ff55ff00ffff
  | 2, 0 => 0xff00ff00ee000000ff00ff0088008800e8e8e8e8e8e8e8e8aaaaaaaaaaaaa8a8aa55aa55aa55aa553c3c3c3c3c3c3c3cffffff00ff000000ffffaa00ffffa000
  | 2, 1 => 0xfcfc0000fcfc0000aaaaaa0000000000ff00ff00aa000000aaaaaaaaaa000000ffaaffaaffaaaaaaff00ff00fc00fc00ffffaaffffff0000ffffaa0000000000
  | 2, 2 => 0xaaaaaaaa00000000ffa00000ffa0000000000000aaaaaaaafffffffffff00000ffffffaaffffff005555aaaa5555aaaaffffaa00ffffaa00ffaa0000ffaa0000
  | 2, 3 => 0xffffffffa0a0a0a00000ffcc0000ffcccdcdcdcdcdcdcdcdffffffffcccccccc00005f5f00005f5fffffffff0000f0f0fff0fff000000000f3f3f3f3f0f0f0f0
  | 2, 4 => 0xf0f00000f0f0000ff00fff0ff00fff0000000000000ff00ffff3030ffff3030eecccccceeccccccff00ff00ff00ffffffffffffcccc00000000ffff00000000
  | 2, 5 => 0xffff00ccffff00cc00000000ffffffffcccccc88cccccc8800ff00aa00ff00aaffff0000ffcc0000eeeeeeeee0e0e0e0ffffffff88888888ffff0f0fffff0f0f
  | 2, 6 => 0x33ff33ff33ff33ffffffffff44444444fffc0000fffc0000cfcf0000cfcf0000ffff000fffff000feeeeeeee000000000f0f0f0f0c0c0c0cccccccccffccffcc
  | 2, 7 => 0xf0f0f0f0f0f0000ffffffffff00cc000000ffff0000ccccf0f0f0f0e0e0e0e00000000003030303ffffffff55555555cccccccccfcfcfcfffffaaaa00000000
  | 2, 8 => 0xffffffffccc0ccc0f0fff0fff0fff0ff00f000f000f000f0ffffffffaaaa8888ffffffff00ff00ffffffffff0f0f0000ffffffffff00ff0005ff05ff05ff05ff
  | 2, 9 => 0x33333333000000001f1f1f1f1f1f1f1ff0f0f0f0f0f0ffffffffffffccffccffffffffffcc00cc00fffffffffff0fff0cfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c
  | 2, 10 => 0xfafafafafafa0000fafafafa00000000fffffffff000f000cfcfcfcf00000000ffffffffffccccccffff8888ffff888800000000ffccffccff00ffffff00ffff
  | 2, 11 => 0xff00ff33ff33ffff00ff00ee00ee00fffffffffffff0f0ffffffffffaa00000000000000ffffff000fffff000fffffffffffffeeee00005555ffff5555ffff
  | 2, 12 => 0xffffffff303030300000ffff0000f0f0ffffffff11111111ffffffff8080808000000000fafafafafffffffff0000000ff00ee00ff00ee00000000000f0f0f0f
  | 2, 13 => 0xfffffffff0f000008888ffff8888ffff3f3f3f3f3f3f3f3fffffffffffff5555000000000f000f00ff0cff0cff0cff0cffffffff0000cccc0505ffff0505ffff
  | 2, 14 => 0x55ffff0055ffffccc8ccc8ccc8ccc8ccccfcfcccccfcfccc0ccc0ccc0ccc0c0f0f0f0f00000000fffffcfcfffffcfcfff0ff00f0f0000000000000aa00aa00
  | 2, 15 => 0xffa0ff00ffa0ff00ffffffffccccc0c0ffffffffaa000000cccccccccc00cc003377337733773377fe00fe00fe00fe00f0f0f0f0f0a0f0a0aaaaaaaaa0a0a0a0
  | 3, 0 => 0x1313131313131313fffffffffcfcfcfcffaaffaacc88cc880000aaaa00000000fffffffff0fff0ffaaffaaff00000000ffffffffffff88880000ffaa0000ffaa
  | 3, 1 => 0x3232323232323232cccccccccccc0000f0f0ffff00000000ffffffff8800880000ffffff00000000fffcfffcfffcfffcffff0c0cffff0c0cfafaf0f0fafaf0f0
  | 3, 2 => 0xffff0000fafa000000000000ff00ff00ffffffff00550055ffffffffc0c0c0c0ffffffff00cc00cc000000003f3f3f3fffffffffe0e0e0e0afafafaf00000000
  | 3, 3 => 0x55005500550055fff0f0f0fff0f0f0ee00aa00ee00aa00eeeeeeeeececececffaaffaa00000000ff0fff0fff0fff0f0f000f000f000f00ff00ffccff00ffcc
  | 3, 4 => 0x5050505050505050ffff5555ffff5555fffffff0fffffff0ffff0000ffffff00ffffffff00ff0000f0f0f0f0a0a0a0a0aaffaaffaaffaaff00aa00aa00aa00aa
  | 3, 5 => 0xffffffffffff00ffffaaaaaa00000000fffffffff0f0a0a0eccceccceccceccc0000eeee0000eeeeffffffffcc88cc88ccffccffccffccfff5f5f5f5f5f5f5f5
  | 3, 6 => 0xeeeeaaaacccc0000ffffffff00aa00aaaaaa8888aaaa88880000000033ff33ffff00f000ff00f000eeeeeeeeeeeeccccf0f5f0f5f0f5f0f5aa00aa00a000a000
  | 3, 7 => 0xccccccccc0c0c0c0000000000a0a0a0affffffffaaaaaaaaf030f030f030f0308f8f8f8f8f8f8f8faaaaaaaaa000a0000000000000000f0feeaa0000eeaa0000
  | 3, 8 => 0xffffffffcccc8888f0f0f5f5f0f0f5f50303030303030303ffffffffffffff00aaffaaff00ff00ffffffaaaaffffa0a0ffffffff55ff55ffc000c000c000c000
  | 3, 9 => 0xff55ff55ff55ff55ffff1111ffff1111fffffffff5f5f5f5ffffffffececececf0fcf0fcf0fcf0fcfffffffffafafafa000000ff000000ffcf00cf00cf00cf00
  | 3, 10 => 0xf0f0a0a0f0f0a0a0000ffff00ffffffe0a0e0a0e0a0e0a0f8f8f0f0f8f8f0f000ff00ff00ff0000eecc0000eecc0000ffffffff0c0c0c0cffffffffc8c8c8c8
  | 3, 11 => 0x33333333303030307777000077770000ffffffff00330033ffaaff00ffaaff00ffffffff000000ffffc0ffc0ffc0ffc0ffff0000ffaa0000aaaaaaaa00aa00aa
  | 3, 12 => 0xffffffff88880000fffffffff8f8f8f80033003300330033ffffaaaacccc8888ffffffffffcc0000ff00ff00ff00aa00f0f0fffff0f0f0f0ff00ff00aa00aa00
  | 3, 13 => 0xfffffffffcfc000077007700770077007070707070707070ff008800ff008800fffffffffffff000ff11ff11ff11ff11000000000000aaaaaaaaaaaa80808080
  | 3, 14 => 0xffff00aaffff00aaffffa8a8ffffa8a8ffffffffffffc0c0ff550000ff550000eeaaeeaaeeaaeeaaffffffffeeeeccccffffffff55550000ccfcccfcccfcccfc
  | 3, 15 => 0x5f005f005f005ff0f0f0f0fafafafaff0f0000ff0f0000ccccffffccccffff0000cccc0000cccc3322332233223322ffff8800ffff8800faaafaaafaaafaaa
  | 4, 0 => 0xffffffffa8a8a8a8ffff0000ffff00ff000f000f000f000fff00ffff0000000000000f0f00000f0faaaaaa00aaaaaa00fffffffffffffcfcffffffffffffaaaa
  | 4, 1 => 0xff80ff80ff80ff80f0f0f0f0c0c0c0c0ffffffff0000555500fa00fa00fa00fa55ff55ff55ff55ff00000000ffffff000000000077777777aaaaffff00000000
  | 4, 2 => 0x330033000000000000000000ffffaaaa5f5f5f5f5f5f5f5fffff333300000000f0f0e0e0f0f0e0e0fffffffffcccfccc88ff88ff88ff88ff00ff000000ff0000
  | 4, 3 => 0xffaaffaaffaa0000fefe0000fefe0000ffff0000ffff3333ffccff00ffccff000000ffff0000ff005555555577777777ffff8080ffff8080f300f300f300f300
  | 4, 4 => 0xffee0000ffee0000ffc00000ffc00000fffffffffc00fc00afafafafafafafaf0a0a0a0a0a0a0a0affff0055ffff00555500550055005500ffffffff55005500
  | 4, 5 => 0xaaaaaaaa88880000ffa8ffa8ffa8ffa8000000005555ffff050505050f0f0f0f000000000f0fffffff33ff3300000000fffffffffcfcccccfffffffff0f0f000
  | 4, 6 => 0xff00ff55ff00ff55ff00aa00000000000000aaaa0000aaaaffffffffc000c000ffff0000ffffaaaaffffffffc0c00000fefefefefcfcfcfcff330000ff330000
  | 4, 7 => 0xcc00cc00cc00cccccccc00cccccc00fffff000fffff0000000000055555555ffffffff33333333aaaaaaaaa8a8a8a8111111111111111100000000ffaaffaa
  | 4, 8 => 0x3300330033003300fffffafafffffafa30303030303030300000000000ff00fff0c0f0c0f0c0f0c005050505050505054444444444444444fefefefefefefefe
  | 4, 9 => 0xffeeffeeffeeffeefcfcccccfcfcccccf0f0fffff0f0fffff3f3f3f3f3f3f3f377777777777777772222222222222222ffffc0c0ffffc0c03333ffff3333ffff
  | 4, 10 => 0xffffffffffccffccaa88aa88aa88aa880000000033333333ffffffff0000ffffff33ff33ff33ff33a0a00000a0a000003333000033330000ffffffaaffffffaa
  | 4, 11 => 0xfff0fff0fff0fffccccc0c0ccccc0c0ffffffffffaaffaaa000a000a000a000ffffffffaa00aa00aaaaaaaaaa00aa00fcf0fcf0fcf0fcf0aaaaa0a0aaaaa0a0
  | 4, 12 => 0xfc00fc00fc00fc008080808080808080
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x600200406405c03010024058150100240500301c13402012010024038030440240400400806403c03010024038030100d40300400806400c040080b40200a01002402403008014020070080640140301002400c02004004
  | 4, 0, 1 => 0x38030a802403803010024060030100d40a4030100d40a00301c02409c04008064080030982540382401002408c030880240380a0100240842007c0240201e0740240201c0100240240400806400c1b06802400c07008194
  | 4, 0, 2 => 0x6003010024024150100240d8340100240a403010024020030083540380303401400c020040b4020340cc0240c80301002408031010024080030c00240802f0080640382e0102d40201501c0240802c0100240ac0301c024
  | 4, 0, 3 => 0x6004008064110040083740380301c0240200310c424104400fc3e40383d010024060040340640200301c02400c040083c40381e0ec0240501501c3a40201c0080140200301c0d40e4030100240e00400837408403068024
  | 4, 0, 4 => 0x3802004064128200ec0241240301002400c040340b41204701002411803010454
  | 5, 0, 0 => 0x205900c0400942000c580100250842000c2600942000c040085751442000c0403545608003010025050030103a1554400ac030100d512c5400c040e9453144030100251485100c040094500200301002513c4e00c0400940800c4d0080151302000c0400944b03803010025
  | 5, 0, 1 => 0x10008198040094650501e0740251941407004009464050030100d518c2000c0400940e00c620100251842000c0400946000c040083751044017c33009440020030cc0251782000c0400944000c5d0100251002300c5c00944e0802e0102d516c2000c0400945a05034010025
  | 5, 0, 2 => 0x100140f472009446020030100251000800c07009441050031c40251940301c021c146f00c6e0100251006d00c04009441100141b00250842000c6b0094400201f01002502034010020b546a050030080151a42000c0400946808003010025100030100206541400c04034675
  | 5, 0, 3 => 0x30100202d00800c040347f50a403010021f947d0500a0100251f00800c040094400d80301002505044010021ed4651e803010025104141e4330094201e0030100251007700c04009475080030100251bc14008010194761d4030100251d02000c0400947305003010025
  | 5, 0, 4 => 0x207900c0400948a038030100251007500c89009400038030100d4104400500422140e00c0400806521c1400c0400941400c040088652140e00c040094200e00400884520c2001002019482038030100251000e01002019481050030100d51044000c6e0f948008003010025
  | 5, 0, 5 => 0x2448500c04211440050032400251048f00c0400948e0800300801520c200103b00940808003008015080030100223544102403010025020030d00403540800c020047b52302000c040094080104d0080651382000c0d005465020150100250841400c8b00948100c02004705
  | 5, 0, 6 => 0x194140540700940e00c040084550502900c040094651500300801515003010020e942000c040089752581400c0400944803803010025050030080125540800c0425002510408054040094930501501002524803010021c140e00c040ec0251002800c0400940e00c04008425
  | 5, 0, 7 => 0x5044010022854032801a0100251000800c2610949f080030080151009e2740400944002403010025100032700400944b0200300801526c2000c0400946f050030100d512c1400c040e949a050040080651a81401002019441100142643e520c03010020dd49808003010025
  | 5, 0, 8 => 0x1008500c1b21144e080a90100252a0080d0040094411000329c0252982000c04009464050030100250842000c040354030104d008195294a400c0400944a08003010025020030540400941400c04008a351bc03008011c146f150030100251180e00c0400946528803008015
  | 5, 0, 9 => 0x1008317c0400946a0500301c0251000800cb10094400600400806502003010021fd4b0020030100251bc0e00c020054402bc03010025104402b8042b544105004008ac52904e00c0400945a0800301002505003010022ad4400202c010025194140d03300944e2a803010025
  | 5, 0, 10 => 0x27c200100201946a00c040087052d82000c0400940800c340100251bc140900400944e00c040343752d41400c04009400038030100242d02000c04009421080031340252440800c040094b30500301c02506003010020194b2024030100251941400c020d544002002004065
  | 5, 0, 11 => 0x1941400c070354bc038030100252ec140100201942000c040081950505900c040e9403010020647b5138200783b009414038030080152e82000c0400942000c04008b9523803010020dd44e2e00301002502003010020dd4b7020030100250a0030104d00942108003088025
  | 5, 0, 12 => 0x27c03010020dd46f050030a8025104400500430d446050030103a50ac030104d00944b0500301013510003008010654410501e308025100c100c040094650501c0080153001400c040094bf050030100251941400cbd0094be0500301002524c5400c0400944e080032f4025
  | 5, 0, 13 => 0x20030100232942108003010025038030100221144008c031ac02512c030100206542000c04008c951000800c0403544000c04008c851bcc700c040094b2080c601002512c0800c04315475080030080151401600c040094400502e010575080c400c040094651500301c025
  | 5, 0, 14 => 0x2900c040090280800301002512c1400c043414400501e33c0250a003010021ed4ce020030100252cc14054040094403340333002508c0800c4d009460080030100d52041400c0d00546f0502e0102d51001432c0200548e0500301c0250500800c0700944b0200301c025
  | 5, 0, 15 => 0x13803010020dd49605003008015020030100235d41400c07008d650201e0d00400944e0803d0100251002800c02005440128140ec0253541400c0400944110003350d35038030d00400940e00c040080b50382e00c040094d200c040087051944600c0421144105003010d15
  | 5, 1, 0 => 0x1002b00c0200546a0a403010025080030100211544110004008da5100080900400944e0801f010025100030100202d475080040080650200e00c0400946f05003034015100cd00cd900944b050030e8015360180100201944b0a0030100252f0202740400948a0a003134025
  | 5, 1, 1 => 0x3901400c040094bc1900301002500c04008e30dd41400ce2010025050030080119d4e1080030100251901400c020054e0050030100251000e00c040354df038030100251941400c070094de0500400806537414188040094650500337002500c040083736d44e0800301c025
  | 5, 1, 2 => 0x3a814054040094d8050030080150000e00c0200506400c040088453a42000c040354e8050031340251a81400c0403544108003010ad51f44600c0421148105003008015100e700c040094e60800301002503803010021c14e5080030100d51000800c0400947500c04008375
  | 5, 1, 3 => 0x100f100c04035441038030100251941400c4310946f2f0ae010025038030106b0094b3150030100253c00800c0400944000c1b1b80251940e00c0400940800cef0100253381400c023b94ed080030100251184e00c043b1414060040080652481400c040094eb08003010025
  | 5, 1, 4 => 0x2dc5100c0400940e00c043dc02512c1400c043d944100c04008f5519403010023d148e080030100d50000800c070090f3050030100250202000c04035491150030100251f41400c0700940800c040347b51bc1400c0200544b020030103a503803010023154f213803088025
  | 5, 1, 5 => 0x100fc00c0400949f080030100d5138200080101944b020030100d53ec2000c040094411001e0fc0253e82000c040354f90a00301002512c1400c070e946f0501e0ec0251000e00c04009440020030340151945400c0403546f21403010845100210501f0094f800c04008675
  | 5, 1, 6 => 0x19003010021c146f00c040080b5100140b0040094e9080030100251a81400c0400942000c04008f652385400c0400940800c040085550205400c0400946f00c0403470512c030103a1c14e5080030100253380800c0200540800c040740251044000c043f94403f403010025
  | 5, 1, 7 => 0x500301c020e948100c040087051001400c04411441100030110351bc140f404009421080040080651bcf800c040094403c4030100251500301002359441100140090254042000c0400946f038030100d54001400c0400946f00c04008ff500c040087019d44e00c02004375
  | 5, 1, 8 => 0x1000800c020054651500301002542403010021c1414038030100d50381e00c04009508080030100251bce700c0400950700c8b0100252382000c0400940e00c04008675050030100202d40800c040087b51bc0800c04009506080030100251044005105009440050030c0025
  | 5, 1, 9 => 0x10440090d4211446050030110c51010b00c0411546f00c04008705194a200c040094400201e0ec025100030100d0654d2050030100251044017c2a0b544b020030100251802000c020054fa080030100251500e00c04009400060040080641bc1400c0700950a08003010025
  | 5, 1, 10 => 0x1f45400c04009513038030100251382000c0400944105003011125204140080101940e00c040080d503803010021ed511020030100254400800c0400940843c03010025138200900400940800c04008a151941401c0201942000c040090e54342000c0400940e00c040083a5
  | 6, 0, 0 => 0x2c8400503d01002610119050040080661005100c040088461001446003008016100140b80445c2d605003010021f87b61f440020030100261049e4580301002600014038030100251001400c02005156104400b85f0102d6104a80501501002645040050030100260504e1e403010026194f000c040087061041400c04034376
  | 6, 0, 1 => 0x10021050030ec0261041400c040091e610440050034740260504e080030080161049e0800301002647075080030100263342000c040091761bc1400c040087b60502000c040087e61041400c040091b6104400b8040b470646840050030100260504e00c020047b61041400c2622c4261049e00c040087b6104142e003010026
  | 6, 0, 2 => 0x1048500c042107b61944b0500300801612c1400c040083a610014274040082d60500800c340100261044005003010ad62c85005003010026104400500348c0261012200c04008d6610440078031b80264841400c040087b6104bc080030100261041405404008c561001400c020052061bc140800301002647c400502e0102d6
  | 6, 0, 3 => 0x100143a4030100d6104140783b0087b64a4400500301002610528050040092761052600c040087b61048508003010846104f000c040087061001400c040092562c8400200301002610524050030080161bc1400c040080d61940800c041340262381400c340100263c01400c040091764841408003010026104df080030100d6
  | 6, 0, 4 => 0x100ed05003010026050030100d1ed2e610440278030080161052f00c040087061942000c040088462f04e0800301002614c1400c040092e61001400c021f801610440050034b402647040050033500261044000c040092c619440050030984261052b05003010026104140801e0ec02647040050030a80261001400d2a010026
  | 6, 0, 5 => 0x1040800c0413402610414080032f402624c1400c041340262c840050030cc02648440050030080160004000c040081953c04e00c04008706100cd020030100260502000c040352e6104400500310c42610533050030100261bc4005003008016050034c88b010026100140100201931619440050150100261001400d30010026
  | 6, 0, 6 => 0x4e8400500301002610440050030984261001414404008066104400503d0ec0261005f1e0030100261001400d390100264e0400500301c02610440334030093764d84005003010026105350500301002610440214032100161f446050030100264704031c030100261941400c150100261041400d3401002644c6f05003010026
  | 6, 0, 7 => 0x1001400c040093b6104030100d1c07b6194a8050340100264848a05003134026470400502e0102d61045300c0400870605003011170347b612c6f050030100261001400c0d0052e62c8400500301c02614c1400c04009176104400501501002600075080030100251007500c040087061042000c040088464a44031c03010026
  | 6, 0, 8 => 0x100141380309842619440488030100261008308003010026510400500301002650c1400c040087b61042000c040347065084005003010026504401d4030100261044000c040094061010b020030100261001400c040093f64f840050030100260502000c0445c0d6470cd080030100261001400c040093d6470400513c010026
  | 6, 0, 9 => 0x5304000c04008706050030d004008d66470400a00301002610083050ae01002619414010020187b6100141381501002652c1400c040087b65284014403010026470f00500301002610440051490094861382000c0400884651c40050030100261040322c6e0100261044000c04008f4650c14080030100261044051804009456
  | 6, 0, 10 => 0x104a80503401002610552050030080162c84017c030100261001400c0400951610150138030100264e04000c040087061044031c030984261046a05003010026100140080153c06610440050040094e61001453403010026194140800400806652c1408003010026104400501e2640263a040050030100261f44000c04008706
  | 6, 0, 11 => 0x1000807803010026194030104d0087061941400c040087f6194b0050030100261001455c030100261015617c030100261044000c0d00470610440150030100d61041400c043145565544005003010026100145500400806610014274030100d654c40050030100261001400d170340161044b15003010c563604005004008066
  | 6, 0, 12 => 0x10476050040080660502000c040095b623840050030100d61041400c040095a61bc1400c620100265641400c8b0100263601400c040080660500301002480a161944000c6e01002610014020030100d61044b0500301158650c40050030080162c84000c040087061044048803010026100cd050031c80261000800c04134026
  | 6, 0, 13 => 0x1001400c040095f62a01413834010026104140800400806610440578030100260841408003010026194400500200406610014010020e806652c4005003008016104400501f0084261015600c0400870610414010020187b61041400c02004a16574a8050340100260841400c040087b619440050032c40265711005003010026
  | 6, 0, 14 => 0x10440050032c402647014080030100d6138200b8030100261044000c6e0100264701400c040347b647053050030100262c8141e4030100261051005003008016590400500301002610446080030108461f414080030080161001400c04009636588400500301002610440584030100261044031c031ac0261001400c04035606
  | 6, 0, 15 => 0x1044033424010026104405a8030100261382000c040083762c814080030080165a41400c040087b610414078790100261041400c040096861044005002004066104cd00c6b0087b659c400500300801610021050030080162c81400c020047b605003010021ed666000400a0030100251382000c340100265944005003010026
  | 6, 1, 0 => 0x1941400c040083761004e00c6e010026100fa050030100d6194b7050030100261a84005003010026194080800301002600119080030100251011900c04008706104bc44003010026104400501e0096d61941400c340100261f4bc080030100265b040050030100d61940800c040087b61001400c040096b6104cd080031ac026
  | 6, 1, 1 => 0x1057205034010026470400500303401610014138020040661017105003010026104140803d010026104402780400806656440050030100261001400c040097060800301002210e36104854400301084610014010021f80665bc40050030080161382000c040082d6104140f4040087b6104031b81a0100261041400c040096e6
  | 6, 1, 2 => 0x1041400c040097761bc1400c0400806610440050035d80261001400c04034d661040800c040087b610440050035d40261005a02003010026104400517400806624c1400c040087b61009f050030100d61bc850500301002610014078031c80261048a0504d0080662086f050030100262cc4005003010026100140100d019736
  | 6, 1, 3 => 0x104400503d008016104405e80301002610440051790100262286f050030100264e814080030100d61041400c0400837610003010025e07060006f050030100d5104b705003010026194df080030100260004b050030103a54e81400c040347b619440020030080161000800c040083a624c14080030100262c8f000c04008706
  | 6, 1, 4 => 0x24c40050030080162dc14138030100261051000c04008846104500500300801660552050030100261041400c040098061001400c04008f66104405fc0301002605003010025cc7b65f840050030100261f42000c040088465f4400500301002647040050035f002650c4000c040347065741400c3401002610440050030097b6
  | 6, 1, 5 => 0x2f119080030100261041400c8b0100d610440050240100d61bc1400c040ec0264e840050030340161bc1400c0400842605003010021ed84660c40050030100261001400c260107e61944b02003010026104df08003010026104400200300801610003011820087060502000c040097360504e00c040083761944115003010026
  | 6, 1, 6 => 0x1058905003010026104140800301c0261041462034010026104a8150030100261044033403350026104140801f010026104400500300987610450278030100262c840050150100261041400c070087b661840050030100d610185050030100262c82000c040088461001400c040354f61041407c040087b6100143a403010026
  | 6, 1, 7 => 0x1044b020030100261000800c040087b60518d00c040087b619403010021c07b624c4b0500301002663040050030100260001400c040086751044000c3f0100261001400c020057361004e080030100d6000640500301002505003010020dd8b637c4e08003010026100bc2b8040092e61382000c04008ec61058a08003010026
  | 6, 1, 8 => 0x104400501f0080161001400c040099266444005003010026100140119000806610440050030098f6470400500363802652c40050040080662384008003010026100030080153c7062cc400a00301002619440050030100d61045400c04008c5610008080030100261942000c04008706104402b804008d361944b05003010c56
  | 6, 1, 9 => 0x1047600c0400870605003010021ed9661042017c0301002665440050030100262c8a80503401002665014080030100261944b0500301c0261044021403010d361045f00c040087b61001400c040090c61941400c04008ca610440278030cc0266501400c040087b610403010020dca161000800c040080d664c4000c04008706
  | 6, 1, 10 => 0x104a805004008d76105520503d01002610021050040080662c814010020187b610440050030100d647c1400c040087b610440660030100261042000c040087061944000c0200470610003010020e87061044b05003010c56194401500301002610597050030100260502000c0400996610403010021c07b6100bc2b804009176
  | 6, 1, 11 => 0x1044000c042119f666c1408003010026194ce0500301002613803010021c07b665040050030080161059e050340100261044000d9d0100261001400d9c01002666c1400c040087b61009e00c040092e610003010021c11562c81408004008066104406680400999652c40334031ac0261000800c0400819647c1408003010026
  | 6, 1, 12 => 0x1044000c020047064704005004034066104401500301002668c4000c040087061008500c042112e610003010021c12061001400c020059661382000c04008706100144180301002612c1413803010c5610440050030a80d62c840051a20100262281400c4d0092e61044017c0300801657440050030100d61044000c04685a06
  | 6, 1, 13 => 0x1009e00c04009176105a6050030107f61019b050030080161044031c030100d61009f080030100260000003803010024104403346b0080662c8400500200406647c40050030080161001402003010026100140783b0092e6105a50800301002612c40020030100261944b00c0400870669040050030100262c84000c6e010026
  | 6, 1, 14 => 0x1f4080800301002610440050036b00261941400c430100261041400c04009ab6104141e403008016100cd1d4030100261bc4000c040087062281400c4d0091761f41400c340100260004e080030080151004e00c020047061004e150030100266a840050030100261001400c040096061042000da901002610440051a8011a76
  | 6, 1, 15 => 0x1941400c04008d766bc40050030100266b8140800301002605003008011ed2064701400c040087b618014080030100261008500c0445c84647076050030100261f41400c0400837619414078340100264844000c04008706650400501e0ec0266b440050030100260000800c340100251801400c040087b61048a00c4d008706
  | 6, 2, 0 => 0x5481400c040092e61004e6cc030100261001400db2010026105520500301c026104400783b0087066a840050033500261001400ccc010026104140800348c02610440051b10100261044605003010ec6100140783b0091764701408003010026104cd080030100d610014428030100261001400c04009b06470402f0ae010026
  | 6, 2, 1 => 0x6d8400500301002605003010022852e62a04e080030100261044b05003011b561804005003008016100fa050030100261044000c6e0084261f4df0800301002610440318ae010026100030100d1c12e62c81400c040083761008566c0301084610440288030100265b04005003010026104f0050030100d61001400c04009b46
  | 6, 2, 2 => 0x4e81400c040087b61382000c04008c561041400c261087b61044005004009bb61001400c04008d664a440050030080162c8df080030100263a84005003010026104f000c020047061001400c04009ba61001400c04009b961041400db8010026104bc0800300801647040050030080161001400db70100261382000c041ac026
  | 6, 2, 3 => 0x10440050070080661941400c8b01002661840050036fc026194400502401002610003011170347064e8140800301002610414080030984264704027803010026104f2050030880261055200c040087061041400c4d009b561001400c04009be66f4400200301002610440051bc0100264401400c040092e65481400c04009176
  | 6, 2, 4 => 0x710400200301002652c4000c0400870610014434030100261001400c0470c02610403010021c0a1647040214030108462c9c20500301002610453050030100d6050030100245ca16464b70500301002650c4000c04008706100141d4030100d670440050030100261bc4003803010026104400501e7000264704005003224026
  | 6, 2, 5 => 0x1944000c040081961051000c040087061f440050030100d61000800c040080661042000c022100161041400c8b010026050034c8040087b61f42000c0400870610440050240100264401400c040091764e840050030080162cc400500363802610085020030100266bcf005003010026104400500a010026470400501e0ec026
  | 6, 2, 6 => 0x2c9970500301002600021080030100251002100c040087062c803010021c07b610440051c601002654c140800301002622840020030100264e040050030100d6104400503b009c56618400500301002600040020030100d51044017c0400806612d3805003010c560502000d320100265404e00c040087b61001400cd9010026
  | 6, 2, 7 => 0x72840050030117861001400d320080161044000c040081963c84e0800301002610014558030100d6100140f4040092e61042000c04009c9610440720040080662c840050030100d610014138240100261941400c041340d62c82000c04008706104400502435002666d10050030100262c84b05003010c5671c400500301c026
  | 6, 2, 8 => 0x104400501201002674040050030a8026105cf080030100d6105ce0500301002673440050030100d61041416403010c56104141e4040080664704000c0403470658814080030100261000800c040ec02673040050030cc02610440051cb0100261000800c040084264e040150030100261042000c040099961bcbc05003010026
  | 6, 2, 9 => 0x1944000c04009d36100cd144030100261000800c04008456104140800200406650cf000c0400870610414008010187b610475080030100261a81400c040087e61041400dd20100264701400c04008a1610014038030100262c84000c020047062c8401500301002619440050030a80264a552050030100267444005003010026
  | 6, 2, 10 => 0x47040050040080661041400c04009d6624c4000c040087062cc1400c040087b6100c72940301002610440050030a802610440051d50100261044605003010c56104f00800301002610440051d401002647110050030100261944031c03010026104400f404008706100140f404009176104400503307c0261000800c04638026
  | 6, 2, 11 => 0x1001400c070092e610003010027607061941400c34008016050030d0040083a6194cd080030100261001407c040092e61044000c04009d364e84000c040347061041400d750087b61382000cef0100261bc1400c040088462cc14080030100261044005004009d761002305003010026104bc080040080661055205003098426
  | 6, 2, 12 => 0x47c40050030cc02647040334031ac026105dc080030100262cc400500300801610003010025cc7060004e00c0400837576c4005003010026194400a003010026194f0050030100261001400c045e00d6105da0800301002610014138030a80261941400cef010026104bc2dcae010026105d9050030100261044031c03010026
  | 6, 2, 13 => 0x105e0080030100261044007c040087061005f00c040092e61001400c04009df61001407c040091761041400c04009de6104400513c010026104400501e074026104400501c010026104144d0040080665f41408003010026100c7138030100261044031c03350026100750800301002677440050030100261055000c04008a16
  | 6, 2, 14 => 0x104400502e0a82d6104f005003010026798400500301002610440050261080661042000c04009e561044000c070087061002105003098026790400500301002678c53050030100261944078803010026051e100c040087b61041400c020043761001400c0400857615840050030100261001400c07009176104b705003008016
  | 6, 2, 15 => 0x104147b00301002650840050040080667ac40050030100261052f050030100261944b050030103a6104407a80301002610014010020193f61bc1400c3401002647050050030100261bc140b8030100262cc4b050030100261001400c04009e961005b050030100261001400c04009e8679c4005003010026104400a003010026
  | 6, 3, 0 => 0x7c840050030100266504000c040087061005f00c040091767c440050030100d61044078803010026100141a4030100261a040050030100261048a050150100261941400c040347b63c014138030100261044000df0008706104df080030080167bc4005003010026104bc00c040083761044000c04009ee61044005004009ed6
  | 6, 3, 1 => 0x100141d4030100261044b050030103a6105f6050030100267d4400500301002605003008011ed2e6105f4050030100d60502000c040090c610003010021c1966100141d00301002610440050037cc426100144c80400806610440050990102d62c81400c8b010026000650500301c0250507900c040092e619414080030100d6
  | 6, 3, 2 => 0x470400501f0100262a0400ac030100261019b00c0400870610414080030100d6104407e00301084619440050030340161001400c040e80d6104402f0ae0100d61041400c040347b610476050030100d6105f700c040087062c8400100201870647c4000c04008706104400503d098026104400503d0984260502000c020052e6
  | 6, 3, 3 => 0x100147f803010026000400200301002505003009170047b6105fd0500301002600c04008701ed2060504e00c040347b610403010022103761000800c041700262f02000c040092e61041400dfc009fb61f440050030100261044005003009fa61001400c040351561047900c04008706105f9050030100260507900c04009176
  | 6, 3, 4 => 0x100140e0040088461001400c040352061042000c04008d36800400200301002605020274030100261044b050033140161044000c04009ff60502000c0245c0163c003010021c12e60504e080030100d6374400500301002610403008011c07b61382007803010026104400503d1ac0261045400c040087b60509d00c040087b6
  | 6, 3, 5 => 0x8105003008015194ce050030080161941400c0407402605003010021ed6068044005003010026194140d004008066104405a804008066238140800301002605008080030100261041400c8b0084261944b050030100d62381400c040087b610440050030340160500800c040087b61042000c020047061045408003010026
  | 6, 3, 6 => 0x2c840050033500261001400c7200801673440050030100268101400c040087b6104140d00400a03610440150030080161bc40050030100d61001427403008016100141380303401637c6f0500301002612c40050030103a60502000c0400960600060080030100251804000c040087061042000c0400a0266f44005003011786
  | 6, 3, 7 => 0x106060500301002608003010022112e623840050030080161001400c261092e6104400501501c026104402b80400a05610014020030080161941400c0400855648440050030100d619414150030100262cc400500400806610014558030a80263c0030100245c7061048a050031340d6105cf080030100261944b15003010026
  | 6, 3, 8 => 0x50200100201973627c1400c040087b610098050030100262384b050030100262c8400502e0102d605004008065cc7b612c140200301002610440628031ac0261001400c040089761f41400cef01002681c40050030100265741400c041340261001400c02005606104b705004008066104400501e0ec0d6104400501e0a8026
  | 6, 3, 9 => 0x10552050030100d61bc1400c0400870610440214030120b61001400c040086761001400c0400a0a60502000c04008d661001400c0400a09610440288030080161006405003010026080030100245c84627c14080030100264e84000c0400870605003010021ecd66100140b9560102d62c8cd0800301002605003012080087b6
  | 6, 3, 10 => 0x104401b81f0100261001400c02004d661044000c0400a1161004e00c0400a1066f440050030103a61041400c04034a162cc400200301002650c40050030100d650c2000c040087061044083c0301002650c03010021c07b62c8400520e010026104500503401002683440050030100261044000c0400a0c61001400c04009786
  | 6, 3, 11 => 0x1004a050030100268484005003010026618140800301002610014008010192e650c4000c0200470610510050030100d610440050340cc0266181400c040087b61f414080030100d610414080240100260006f0500300801510414090040087b61000800c040088464712b05003010026104203180301002652c40050030100d6
  | 6, 3, 12 => 0x1941408003010026100a60500301002610440050240080161382000c040080d67c44005003010026104df00c04008376194402f0ae010026104400502e0121561941400c040087b68504005003008016194760500301002612c1400c04008d66104400521301002610021050030100d62c853050030100261382000c040087b6
  | 6, 3, 13 => 0x1044086003010026105160500301002610440050030083561004e08003008016104400080101870610014009170040661001400c02006176104f000c0400a106105f4050030100261bc1400c041ac026104400503b0083e664c40050030100261bc1403803010026618400500300801600040038030100251001400c0400a166
  | 6, 3, 14 => 0x470a805034010026104402142401084687440050030100261061c0800301002610414080030100261041400c0400a1b619440020030100d619440050030080161001400c040083a61001400c0400a1a61bc1400c04008c56104402f0ae010026106190500301002610440050030983e6100080b80301002605003010020dd2e6
  | 6, 3, 15 => 0x68c400500301002647040578030100262ccf9050030100261044073c0301221624c4b05003010c5688040050030100d61021f05003010026618400501e0ec026104148780301002612c4e08003010026100bc138ae01002637c2000c040092e62cc4000c04008706104400503d0100d657040050030100261001401002019606
  | 6, 4, 0 => 0x100b60500301002637c2000c040091761941400c4d0084260502000c040098b61044009004008846194400501e0ec026194402140301084610021050031340261044f0500301002610403010020dc7061944b05003010026106220500301002610440020030100d61044005003008016050030100245c37624c40050030100d6
  | 6, 4, 1 => 0x104400500489223608003010021c12e6100ba0500301002612c1400c043152e6104400500301c0d600c04008701ed2e61044b0500301cc56104400501e0ec0261042000c04008a161001400c04008b9605003010021ecdb6104402140301084623840020030100261009f050040080660006a050030100254844005003010026
  | 6, 4, 2 => 0x65040050030100d6104f005003008016104401500301c0261941400c04008a1610626050030100261001400c040081968944005003010026100cd27c031ac026100141381e0ec0261051108003010026104400501c0080161944000c04034706105100502401002637c400200301002619552050030100261008513803010846
  | 6, 4, 3 => 0x50750800301002619510050030100261044000c0403470637c60080030100261044b00c043147060507500c040087b61001400c04035966080030100245c706105520500301002612c1400c0445cc561941443c03010026106270500301002600c04009171c07b61044017c030100d610003008011c12e61005400c040092e6
  | 6, 4, 4 => 0x1004e00c040347061005400c040091761f41400c040087b610420010020199961f476050030100261019b050030100d654814138030100261382000c040080661000800c04008d668a440050030100261041400c04008a162144e080030100268a0400500301002647c40050030100d650c40050030100261951105003010026
  | 6, 4, 5 => 0x1001400c040095b64e014080030100260008e080030100252384000c04008706050030100d1ed2060504e00c04008a1600008080030100251000800c040087064e01400c040087b610510050030100260000800c040087b51f414080030100261009d00c0400870610003009170047061022a050030080160004e080030100d5
  | 6, 4, 6 => 0x4e040050030080161001400c0400a2b618040050030100d66bc4000c04008706000400200300801580040050030103a6000651500301002510440118030108461f440050030080161382000c040ec02644014138030100261008500c04210e3610003010021c1606504400200301002610414080030340161041400c0d0047b6
  | 6, 4, 7 => 0x1041422c1f010026104400503d0100260004b020030100256d84000c040087061f44b050030100261041400cc2010026100140a003010026194400200301002650cf0050030100261001400c0400a2d60500301002284db61001400c0400a2c6104f000c040347061004e00c04008376194410500301c026194400503d010026
  | 6, 4, 8 => 0x1042000c042100d6106300500300801619014080030100264e840050030100d6100141383d0100261001400c0400a2f60006f00c0400870524c40050030100261bc1400c040086764d840050030100d610014090040092e610003010021c0d6688040050030100261000800c041ac026104408b8030100261001400c04008136
  | 6, 4, 9 => 0x100141d4040080661001400ccf0100261019b050240100261947c050030100266184000c04008706100148c403010026104400900400870610014090040091766bcf000c04008706194460500301002610003011c30087061bc14078030100262441400c040088461184e080030100261001400c04009d861000800c04008c56
  | 6, 4, 10 => 0x5003010020e87b6104400500d0040661bc1400c040083a618040080030100261042000c04009a061041400c0425235665040050030100268d040050030100260006f038030100251001400c040084568cc40050030100261944000c040087061001400c04008d068c840050030100261042000c0400a0b61941400c040347f6
  | 6, 4, 11 => 0x1001400c0400a3a60502000c040092063c01400c040092e6100e5050030100d61941400c04250026104400500310a3961001400c0400a3860502000c0400915605003010021ed1560502000c040083a6104408dc03010026100548d803010026105f705003010026
  | 7, 0, 0 => 0x412f02000c04009841100bc00c040087070011c1001400c04009841100146cc03010027194410502000c04009c402f01400c040091771944005003010020e9c41100147e003010027104400500301002809c651041400c040087b7104140800309804009c411001400c0400a3c7504411001400c02005c41100cd214030100271041400c26010021ede3b1044005003008017
  | 7, 0, 1 => 0x728411001400c04009c6510440050030080171044005003010020e9c410502000c041ac027104400500309802005c412a014080030100271001400c04008844b9c41050030106b0087b7001291001400c040098412a01400c040087b710440050040ec020b5c00104f000c0400870610440050030123e009c4133453050030100271044073c1400c04009c418f44005003010027
  | 7, 0, 2 => 0x4110014054040098001042000c040088461044000c04008841c1c40050030100245c8470013a1001400c0400984137c4005004008067000411001400c261098411001400c6b0080172c8403341400c04009c412a040050030080171044000c04008708fdc411001400c046fc0271045005003010020b5c410502000c04008c571041400c04008c51eddbd10440050030100d7
  | 7, 0, 3 => 0x1055005003010021edc411001400cae008017104400524000c04009c400502e00c040092e71044005003010021f9d431001400c040087071048a1001400c04035c41100bc00c041ac027194400500301002035c411001400c330082d71044005003008c5005c411001400c04034067194400502000c04009c651044b05003010027104402141400c04035c651001400c040087b7
  | 7, 0, 4 => 0x104400500301042035c411001400c040a80271001400c040082d4b9c4112c1400c04008c57001551001400c040098411001400e43010027104400502000c04009c00104a805034010026104400500301002909c411001431803010027484411001400c04009c411001400c040087b7104401d81400c04009c411001400c0400a417104a812c1400c04009c40050030d0040092e7
  | 7, 0, 5 => 0x1001400c340100245dc400502e00c040091771001413803010021edcb347040050030100272c84005003010025e1c0010414010020187b6104400500301224009c413c81408003010027104400500301002915c411002e17c03010027000b210003010021c18411001400c040ec0d7104402f0032b804009c411001400c04350027104400500301002911c411001400c040080d7
  | 7, 0, 6 => 0x2c8400505100c04009c001044000c6e0100261001400c04009170b5c41100030106b008847100141380301002035c6512c40050030100271041400dfc010021edd1c1001400c04008847106461001400c04009cb21001400c041340272c8400501e00c04009c41100030d004008707100141382000c04009c411002e00c040087070004105020010020198411001401002018707
  | 7, 0, 7 => 0x10414080033bc04009c411021c0500301002752c40050030106b009c41100140980400806750c411001400c04009c4112c400500301002700065050030d0040098412284005003134027106491001400c04009d1f1001400c040082d70004110014008010198411001400c0400a487104140b87900c04009c411001400c0400a4771044000c040082d1c1c001008305003010026
  | 7, 0, 8 => 0x2c8410502000c04009c411001400c04009fb71044031c1400c04009cb21041400c040087b70004105003010020dd800104b705003010026104a81001401002019d1c100140b8030100271f4410502000c04009c4110014078030ec027104400500301002929c411001400c4d00842712c400504e00c04009cdf1001400c040092e7000b31001400c0400994b1044005003010027
  | 7, 0, 9 => 0x710651001400c04009cb21044005003008017104400500301002285c413341408003010027470411001400c04035c413341400c040087b72c84005003011bf009c00104df08003010026104df10003010021c1c411001400c0400a4b737c40050030100245dc415484005003010027195bd1001400c04009c4110085050240100274704005003010020b5dca2c84005003010027
  | 7, 0, 10 => 0x10440050030100280dcb21001400c040087b71948a1001400c04009c41100cd05003008017105111001400c04009c0019440050030100d6104404401400c04009c651001400c040080671f4400502000c04009c000502000c040092e61001400c04008704b9c411001443c03010027194402141400c04009c6510440020030100271044005003010028d5c0005003010021ed2e6
  | 7, 0, 11 => 0x37c601001400c04009c001044b05003010c5600014080030100245d840050030100245c707104400500301002019cb21001400c040080d724c400500301002315c0010403010021c07b6104400502607c04009d3a10440050030100d70001400c04009171ed8001001400c020052e6104402141400c04009cb2100140800301002724c411001400c04009dc41044005003010027
  | 7, 0, 12 => 0x104400500400806665c400504e00c04008067105a61001400c04035c410502000c04134027104140801e00c04009d411044000c04008707100850504e00c04009c41050030104d0087b71041407803010021edc412284005003010027470df1001400c04009c651001400c040ec027000411001400c040358651001400c0400842710440050030117c009c001042000c04008706
  | 7, 0, 13 => 0x105281001401002019c0023840050030100261001400c041ac024b9c00100140200301002612d381001400c04009c411001400c040ec0272a04005003010024b9c411001400c04008427104400524c00c04009c001044000c02004706000411005400c0400988a100141380301002719440050030118e009c00100142740301002600040050030091700580010014138030100d6
  | 7, 0, 14 => 0x11c0502000c0400991c1001400c040087072a040050030100245dc4110014934030100270011c05003010021ed8411001400c0463802710014138030103b009c400504e00c040084271001400c04008c54b9c651044000c04008707000400500301002581841100036a4040087072c84b1001400c04009c41100140f403010027104400500313402005c411001407803008017
  | 7, 0, 15 => 0x1044093c1400c04009cb2104400500400806747c411001400c04009c40050030100245cc5710440051a800c04035c411001400c04035a775051c1001400c04009d211001400c041340271044000c041ac021c1c411001493803010027104400505900c04009c412a04000c040087071044031c0301002109c41100bc050030100d71001400c041ac0245dd941044005003010027
  | 7, 1, 0 => 0x104400500301002841c0050c4000c04008706104400500301084035c4005003010020054f71951c1001400c04009c000006f05003010025104403341401002019d1c1001400c2601002700040050030100235984110046050030100270004005004008065cd84194040050030100276191c1001400c04009c004704005003008016104400502e010020b5c411000301002314707
  | 7, 1, 1 => 0x104406681401002019cb21008505003010027470400500301002315c0061840050030100261041408003010021edc411025305003010027000410500322c04009800104400502401002647040050030106b009d1c2a04005003010027104400500301002949c411001400c040347f7104400500301002945c411001400c0400a057104401f01400c04009cb26f44005003010027
  | 7, 1, 2 => 0x10440050030d004035d1c1001400c0400a557104400502e00c04035c411001400c020047b7104400500413402019c4005003010021ed207000651001400c040098411001400c0400a0b7000b21001400c04035841100141e403010027104140800301002035d1c1001400cae010027000401382000c040098b21001400c04008067950411001400c04009c4105003010020347b7
  | 7, 1, 3 => 0x104402f0142b804009e0010440050030100271044b05003010021edc41100bc08003010027104400500301094009cb21001400c040ec0271048a050030104d009c411001400c04009a07104400500300801915d3a104400500301002710440050030080d005c400500309932010027104400500301002959c4110003011a1008707104400502000c02005e001944005003010027
  | 7, 1, 4 => 0x104400500305404009c41100bc05003010027104400500300801929c411002000c040088471041400c040087b7edcb21044000c040087071044b1001400c02005c001044031c03010026194402f01400c04009c403341400c040092e70011c1001401002019a574704005003010027000411001400c2a0098416984005003010027104f010003010021c1c4112c1408003010027
  | 7, 1, 5 => 0x2cc411001400c04009c400501e00c040092e76f4410502000c04009cb21007c05003010027194400500301002211c402f0141380301002719441050030d004009dbd1041400c040087b71041400c040087b8d5c41100146a0030100270004000c04008704b98b31944005003010027104402141400c04211c4105003010021eca17000413c01400c0400984137c40050030100d7
  | 7, 1, 6 => 0x470403341400c04009c400501e00c0400917700041050030100d1ed8410502000c04008067104400500489002019c41050030d004008c571041400c04008061edc4121414080030100276f4411001400c02005c00100141d403010026104400500301002211c412141400c040087b70004000c04009171c18411001400c0400a3f7104400500301002961cb24704005003010027
  | 7, 1, 7 => 0x1000800c040094651001400c34010027104402141400c02005c65100140b803010027504411001400c04035c001f4400500301002610440050ae010020b5c400504e00c04008847104400500368804009cb21001400c04008017000410502000c040358411001400c040347071044005003010021fdc411001e00c04008707104402c01400c04009c411001400c04036217
  | 7, 1, 8 => 0x100141382e00c04009d1c1001400c0413402710440050030ec02005c411001400c02108017104400524c00c02005c411001400c04008377104402dc1400c04009c6510440050030100d710440050030d004009c41100140b80301002710414080030103b009c410502000c04008427000411001400c0d005841050030103b0087b71041400c04008421edc411001400c02004067
  | 7, 1, 9 => 0x104400500800c04009c400502000c040092e7104460502000c04009c411001400c0400a5a71001400c040087b4b9c411001400c99010027104402140301002211c400500301002210e371044005003010c5035c411001400c04009c57194400500800c04009c4137c400800301002710440050030106b035d4a1044005003010027104400525900c04009c400504e00c34010027
  | 7, 1, 10 => 0x104400501e00c6b009c411002000c04008707104df1001400c04009c411001400c04008ec71044b1001400c04315c400502000c04009177104854401400c04009c4110003010021c07b71001400c04009171ede5b1044005003010027104400500301002581c411001400c040095870004005003010025e184110014078030980271001400c040080d4b9c6537c4005003010027
  | 7, 1, 11 => 0x104400500301002359c0019414080030100261944005003010021c1c411001400c0400a5c70006505003010021ed8df100141380301002712c4005003010024b9c411018a050030100271044005003010025b5c411001400c020065171044b1001400c07009c651001400c04008d679504105003010021edc411000301002034707100bc4641400c04009c40050030100245c0d7
  | 7, 1, 12 => 0x1044005003010021c1d431044000c04008707000651001400c020058001001400c040083a6104400500301002885c00104402f0ae0100261044b10003010021c1c001041400c040087b61041400c04250021edc4b1001400c04009177000411d81400c040098411001401002108067104400505f00c04009e5d1044005003010027104ce1001400c04009c655044005003010027
  | 7, 1, 13 => 0x400504e00c020058411001400da901002719440050030106b009c411001400c26010427105a51001400c04009cb21001400c040082d70006512c1400c040099861044005003010027000411001400c020058411001407834010027000141382000c040098400504e00c040087070001413803010021ed8001001400c040091568ec411001400c04009c001041408003010026
  | 7, 1, 14 => 0x10014138030106b009c411001400c04008c57574a81001400c04009c001001400c040352e66f44110003010021c1c413c01400c040087071001400c04008064b9c411001400c041ac02700041100140783b0098402141400c040092e7000411008500c0421193a1001400c040080d710440050030100267dc651001400c04008c57001211001400c040098001bc4005003010026
  | 7, 1, 15 => 0x104405401400c04009c001041400c04008a16001431001400c040098402159b0500301002700041100030100d1c18410502000c0400884700040050030111703584105003010022107b7000415481400c0400984110003010020187071001400c040ec024b9c400504e00c04008c571001400c0400917019c411008500c0400870710085050030100245dc411001400c04978027
  | 7, 2, 0 => 0x1044005003011c0009c41100141d4030100271044073c1400c04035d1c22840050030100271044005003011a1009c410502000c04008377104400500301002725c41100f2050030100271044000c040ec021c1c0010510050030100261001400c040ec0245dc411001400c022100170007d0502000c040098415c8400500301002765040050030103b009c4110014078030100d7
  | 7, 2, 1 => 0x104df05003010021edc412a01400c04134027104407701400c04009c41101da050030100271044005003010020f9c4110003010021c21070013a1001400c040358001044002003010026000931001400c0400987d1044005003010027104f01001400c04009c00104400503d01002610440050033bc04009c41100146200301002710440050030100297dc001944002003010026
  | 7, 2, 2 => 0x1044b1001400c04035c4105003010021c07b70004110003010021c18001001400c040099661044000c0400870681c006504005003010026194400501e00c04009c001944000c04008706104400526100c04009d861001407803010027104400502000c04035c411001400c0400a60710440051e000c04009c4137c14080030100271041408003010023b1c411001400c040347b7
  | 7, 2, 3 => 0x411001400c04008557104400505400c04009c4112c4015003010027100141381e00c04009c0005003010021ed206504410502000c04009c411001400c04074027000001382000c040094001004e00c040087065044105003010021edd411047605003010027104400501e00c04009c410502000c04008707
  | 8, 0, 0 => 0x400504e00c040098001044005003010026000651001400c0400991c104400500301002710440050030103b009c411001400c040084271048a1001400c04009c0010440050030100d6104400500301002019c4110085050030100276f4411001400c04009c4112c4005003010027104400500301002035c4110014080030100271044005003010021edc004704005003010026
  | 8, 0, 1 => 0x4110003010021c18001001400c040091760004005003010024b98411001400c04008c5710440050030106b009c651044005003010027000411001400c020059411044005003010027000410502000c040098411001400c040087070004105003010021ed84137c400500301002710440050030d004009c41100140b803010027104400500301002211c41100bc05003010027
  | 8, 0, 2 => 0x411001407803010027
  | 9, 0, 0 => 0x1044005003010026
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb69d536d3a3518d19a31a3a5fedfdbfdbbb5b69d536d3a35e72e65ce5c5a5bf7feb7efff4962ac92c5ca03b576076e7f
  | 0, 1 => 0xfc4f89f89180fc4f89f89180a40801481000fc4a89f8918003b076076e7fe72e65ce5c5afc4f89f89dc0fc4f89f89180
  | 0, 2 => 0xfc4f89f89980fc4f89f89dc0e72e65ce5c5afc4f89f89fe05bf7feb7eddae72e65ce5c5afedfdbfdbbb5fc4f89f89180
  | 0, 3 => 0xe72e65ce5c5af7bf77ef7e7fa608014c1000e72a25ce544afedfdb6d3b35fc4801f8908003b076076e7ffc4989f89180
  | 0, 4 => 0xfc4989f893a0ffffffffffff5ad7da252b35e72e65ce5c5afedfdbfdbbb5b40801681000fedfdb6d3b35fc4801f89080
  | 0, 5 => 0xbedddb6d3b35ffffffffffff432664864c5aff6fedfedddafc4f89f89dc0b69d536d3a35fc4f89f89ba0fc4f89f89ba0
  | 0, 6 => 0x3b7fe076f7fff6fedfeddda4962ac92c5cae72801ce5000f7bf77ef7e7ffc4a89f895c0ffffffef7f7ffedfdbed3f75
  | 0, 7 => 0xfc4f89f89fe053b776a76e7ff7bf77ef7e7f03b07607645fa60c414c18105bf7feb7e180fedfdbfdb180ff6fedce5d5a
  | 0, 8 => 0xe40e01c81000ffffffffffff584788b08180e72fedce5d5affffffffffff129552252a35fffffe000100fff801fff080
  | 0, 9 => 0xff6e65fedcdafc4f88000100b698016d3000ff6fec000100ffffffffffffffffffef7f7ffc4f89f89fe0ff6fedfeddda
  | 0, 10 => 0x5b67ec864d5affff89fffdc0000000000000fc4f89f89fe0fed801fdb080fff801fed080fc4f89c81d40fffe65fffcda
  | 0, 11 => 0xfc4f89f89fe0ffffff6d3b35fc4f89f89180b40d01681000fedfdbcc1d50ff6fedfedddafffffffffffffedfda000100
  | 0, 12 => 0xe7fe72e65ce5c5afffffffff180fffffff89180ffffdb6d3b35e72e65ce5000ff6fedf89180ffff88000100
  | 0, 13 => 0xfffffffff180fc4f89f89fe0fc4f89f89ba0ae4cc95c9990b40d01681a20fffffffffbb5fc4f89481900ffff89ce5d40
  | 0, 14 => 0xff6fedfed180fff801f89080fc4f89681b20fc4f89681100fffffffedddaffffff6d3b35b69aad6d354a03b07607601f
  | 0, 15 => 0xa408014810005bf7fe252b35fffffff89180fff801ce50000007fe000f7ffc4f89f89fe0fff801fff080fc4f88000100
  | 1, 0 => 0xffffdbfffbb5000000000225ffffffffffff584788b08fe0ff6fedce5d5afffffffffbb5fffaadfff180fedf896d3100
  | 1, 1 => 0xfc4877f8909fffff89fff180584788200b20ffffedfffddafff801fff080fffd53fffab5fedfdbfdbff5bcd99b79b3a5
  | 1, 2 => 0x1202492c4cafffaadfff5ca000552000e7f5bf7feb7effffffffeb7e180fffffffff19fffff89fff180ffffffef7f7f
  | 1, 3 => 0xfedfda000100ff6fedfedffaffffffce5d5afc4f89f89ba0ff6f88000100fcd99bf89180ffffffffffffff6fedfed180
  | 1, 4 => 0xb52d256a5a2aff6fec864d5afedfda000100fed801fdb080000000076e7ffc4a89f895c0000788000f60fc4f88000100
  | 1, 5 => 0xfc4f89f89ba0e40e01c81c405bf7feb7efff18d66431acda000000000e60fc4e01f89cc0ff6e65fedcdafffe65fffcda
  | 1, 6 => 0xff6801fed080ffff88b7e180fffffffffffffffffe000100fffffffffbb5ffffffce5d5ab69d536d3a35fff800b7e080
  | 1, 7 => 0xfffffffffba0fffffffff990b69d536d3a35ff6fedfedffafff989fff180fe4fc94c1910000076000e7ffc4801f89080
  | 1, 8 => 0xfedfdbfdbff5ff6fedfedffa5bf000b7e080fc4f89c81d40432664864c5afff801fff080fc4f89f89180fffffffed180
  | 1, 9 => 0xffffff4c1910fffaadfff5cafedfdbfdbff5fc4f89681b20ef6eedce5d5a000664000c5a03b07637e2bf03b07607623f
  | 1, 10 => 0x18d7fe31afff000000000e7ffffffff89180b69d536d3a355b67ecb6cffafffffffff19f5bf000b7e080a40801481e7f
  | 1, 11 => 0xffff89ffffe0fffffffff180fffffffffddab69d536d3a350007880001001b61ec36c3baffffff681b20fff99bfff180
  | 1, 12 => 0xfc4f89f89dc0ffffda000100fc4f88000100ff6fedfed180584788000100fffffffff180fe4fc8000100fd6aadf89180
  | 1, 13 => 0xe40801c810004962ac92c180fedfdbed3f75584000b08080ffffedfff180fffffffffddafc4f89481100ffffdbfffbb5
  | 1, 14 => 0xb40d016810005bf788b7e18003b788076f6003b07607601ffffffffff180fedd53fdbab5fc4f89f89180fff877fff09f
  | 1, 15 => 0x3b076076000a7b8774f701ffc4f89f89fe0fc4f89f89980ffff88000100fc4f89481100fff8016d3000fc4f89f89fff
  | 2, 0 => 0xfc4f89f89180fc4f88200b20f7bf77ef7e7f5bf7feb7efff584788b08fe051b336a3666fffff89f89180ffff89fffdc0
  | 2, 1 => 0xf7b801ef70005bf788000100fc4f88b081805bf7feb08180fffffffffffffc4f89e81f60fffffffff180ffff88000100
  | 2, 2 => 0x5bf7fe000100ff6801fed080000000b7eefffffffffed180ffffffffffe0a40fff481f7fffff89ffffe0fff801fff080
  | 2, 3 => 0xfffffe864d5a0007da000f75b69d536d3a35ffffff6d3b3500019a000325fffffe000d5aff6fec000100ef6eedce5d5a
  | 2, 4 => 0x18d00031a080fc4fedf89ffa000000000e60fffa25fff4cafedd53fdbab5fc4f89f89fffffffff6d31000007fe000100
  | 2, 5 => 0xfff853fff095000001fffeffb69d536d3a3503b07607601ffff801fdb080ffffffce5d5afffffe252b35fff99bfff3a5
  | 2, 6 => 0x4bf2fe97e5dfffffff481100fff801fff080bed8017db080fff813fff085fffffe00010018d19a212325b69d53fdbef5
  | 2, 7 => 0x18d19a31a180fffffff89ba00007fe000b35e72e65ce5c5a000000108080ffffff481100b69d537dbab5fffffe000100
  | 2, 8 => 0xffffff6c1b30e7be77cf7c5f03206406401afffffeb7ebb5fffffe07611ffffffe31a180fffffff89fe003b07607601f
  | 2, 9 => 0x4962ac00010018d19a31a3a5e72e65ce5e7fffffff6f7b3fffffff681b20fffffffedffabedddb7dbbb5109112212225
  | 2, 10 => 0xfffffffff180fffffe000100ffffffc81d40beddda000100fffffffdbbb5fffd53fffab5000001fdbef5fc4ffff89fff
  | 2, 11 => 0x3b07697e4dffc4f89f89fe0fffffffffddafffffffff180000000076e7f0097fe012f7ffffffffff180a40fff481f7f
  | 2, 12 => 0xfffffe82454a0007fe000d5afffffe000100fffffe040910000001fffeffffffffc81100fc4f89f89fe000000031a2a5
  | 2, 13 => 0xffffffce51001297fe252f7f59f3beb3e7effffffffff1800000003082a0fcdf9bf9bfe5fffffe000b350007fe000f7f
  | 2, 14 => 0x7fe000f7fb69d536d3a35b69f776d3e7fb49d13693a2518d19a000100ffff77fffeffff6f89ce5100000000b08ee0
  | 2, 15 => 0xff6f89fedfe0ffffff6d3910fffffeb08180b69d53681a204962ac92c5cafc4f89f89fe0e72e65ce5c5a5bf7fe864d5a
  | 3, 0 => 0x84088108180ffffffef7f7fffffff6d3b350007fe000100ffffffcf7d5f5bf7fe000100fffffffffbb50007fe000f7f
  | 3, 1 => 0x4962ac92c5cab69d536d3000e72ffe000100fffffe200b2003b7fe000100fffffffffffffff913fff2a5fffe65fffcda
  | 3, 2 => 0xfff801fff080000001f89ee0fffffe000100ffffff4c1910fffffe052115000000b3e6efffffffce5d5a5bf7fe000100
  | 3, 3 => 0xff6e65fedcdafc4f89f89fe0ffffffef7f7ffffffe000100fcdf9bf9bfe51841883083a0fc4fdbf89ff5
  | 3, 4 => 0xa40801481000fff801fff080ffffedfffffafff801fffee0fffffe076100e72e64864c5a5bf7feb7efff03b07607601f
  | 3, 5 => 0xfffffffff19ffffffe000100ffffffce5d5af69f53ed3e750007fe000f7fffffff6d3b35b7bd776f7a3fe72e65ce5c5a
  | 3, 6 => 0xffffff6d3100fffffe07611f5bf552b7eab500000097e4dffc4e01f89cc0fffffffffbb5e72e65ce5c5a584788800d40
  | 3, 7 => 0xb69d534c181000000031a2a5fffffeb7efffe52e25ca5c4a1ad5da35abb55bf7fe800d40000000000225fff801fff080
  | 3, 8 => 0xffffff6d3b35e72e65ce5c5a084088108180ffffffffffe05bf7fe07611ffffffffffddaffffff4f711fa40c01481800
  | 3, 9 => 0xfc4f89f89fe0fff801fff080ffffffce5d5affffffef7f7fe7be77cf7c5fffffffffffff00007600001fbc4d89789ba0
  | 3, 10 => 0x18d19a31a3a50007fe076f7fe72e65ce5c5af7be65ef7c5a03b076076000fed801fdb080fffffe212325ffffff6d3b35
  | 3, 11 => 0x4962ac82454aed6801dad080fffffe02410affff89ffffe0fffffe00011ffe4fc9fc9ff0fff801fff0805bf7fe07611f
  | 3, 12 => 0xfffffe252100ffffffef7f7f01202402400affffff6d3b35fffffffdb180fc4f89f89fe0e72fffce5d5afc4f88b08fe0
  | 3, 13 => 0xffffffef7100ec4a89d895c0e52a25ca544afc4d01f89aa0fffffffffdc0fc4f89f89fe0000000000e7f5bf7fe040910
  | 3, 14 => 0xfff877fff09fffff77fffefffffffffff990fc4801f89080fffffffffffffffffffffbb5ffffff481100b7bd776f7a3f
  | 3, 15 => 0x9012012005e72e65fffefffcd801f9b080b69fff6d3f7f000552000a354962ac92c5cafffd01fffaa0ffffffffffff
  | 4, 0 => 0xfffffea76f7ffff801fff09f009012012005fc4ffe00010000019a0003255bf788b7efe0ffffffffffffffffffffffff
  | 4, 1 => 0xfe4fc9fc9ff0e72e654c1810fffffe00010003b07607601fa7b8774f701f000001fffee0000001dad4ca5bf7fe000100
  | 4, 2 => 0x484288000100000001fffeffbcd99b79b3a5fffaac000100e72e65ce5c5affffffed3f7513b576276a3f03b000076000
  | 4, 3 => 0xfffffffff180fff801fff080fff801fff4cafedf89fdbfe00007fe000f60a40801dad4cafffc41fff890ec4e89d89dc0
  | 4, 4 => 0xfff801fff080fe4801fc9080ffffffe81f605bf7feb7efff18d19a31a3a5fff801fff080a40801481000ffffff481100
  | 4, 5 => 0x5bf7fe252100ffffffffffff000001481e7f00000031a2a500000031aefffd6fac000100ffffffef7b35ffffffce5d40
  | 4, 6 => 0xfc4f89f89fe0fc4f880001000007fe000f7fffffff481900fff801fffeffffffff4c1100ffffffef7f7ffd6801fad080
  | 4, 7 => 0x29052052015b69d016d3a20fffe01fffcc0000001481000fffffe92c5ca5bf7fea76f7f000000000000000001fffeff
  | 4, 8 => 0x4842889085c0ffffffffffff41222482444a00000007601fe60e41cc1c50000000000000a40801481000ffffffffffff
  | 4, 9 => 0xfffffffffffff7bd53ef7a35e72fffce5f7fef6eeddedddaed6aaddad5ca4962ac92c5cafffc41fff8904967fe92cfff
  | 4, 10 => 0xfffffffdbff55ad7dab5aff500000092c4cafffffe000f7ffd6fadfadfea43200086400049600092c080ffffffffffff
  | 4, 11 => 0x1bf1fe37e3bfb69c416d3810ffffffffffff400600800c40fffffeb08fe05bf7feb08fe0f72f65ee5e7a5bf664b7ecda
  | 4, 12 => 0xf40f01e81e60020440040810
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3680006d000038f19e71e3e7f80001f00000368d506d1a14c70e618e1c1800700e00e1e3c972af92e5eb07fd7e0fffff
  | 0, 1 => 0xc00001800000f80001f00000ff8ff1ff1e1cf80281f0000007fffe0fffffc00001800000f80001f00000f80f81f00000
  | 0, 2 => 0xf80001f00000f80f81f00000c700018e0000f80f81f01fe000700e00e0000600000c0000368d506d1a14f80181f00000
  | 0, 3 => 0x60c400c1810f78f71ef1e1c0600000c0000c702218e0408368d506d1a1430000060000007f07e0ffffff80181f00000
  | 0, 4 => 0xf80181f0020036fd5e6dfbf7000000000000c00e01801c00fe8fd1fd1a14300000600000fe8fd06d1a14f80001f00000
  | 0, 5 => 0x3e8dd06d1a14c77e6f8efdfb000000000000c70e618e1c18f80f81f01c00060c400c1810f80001f00000f80f81f01a00
  | 0, 6 => 0x7fffe0ffffff80f81f00000c97fff92ffffc700018e0000368d506d1a14f80281f00400c70e618e1c18368d506d1a14
  | 0, 7 => 0xc000019e0000000000000c70e618e1c1807fffe0fffff060c400c181000700e00e000f80001f00000c70e618e1c18
  | 0, 8 => 0xc00001800000f8700ff0e1e3000000000000c70fe18e1c1836f00e6de1e3000000000000fffffe000000fff001ffe000
  | 0, 9 => 0xf80001f00000f80f800000003680006d0000f80f80000000fff00fffe1e3ff8ff1ef1e1cf80001f00000ff0e61fe1c18
  | 0, 10 => 0xffff81fffc00000ff0001e1cf80001f001e0fe8001fd0000fff001fe0000f80f81801c00fff001ffe000
  | 0, 11 => 0xc00e01801de0ff8ff06d1a14300d00600000300d00600000fe8fd18c1c10ff0fe1fe1c18c7700f8ee1e3368d50000000
  | 0, 12 => 0xff0001fffc00e01800000ffffffffe000f8700ff00000ffffd06d1a14c700018e0000ff0fe1f00000ffff80000000
  | 0, 13 => 0xfff00fffe000300d00601be0f80f81f000000e7cce1cf9f3300d00601a00fff00fffe000f80f80001800ffff818e1c00
  | 0, 14 => 0xf80f81f00000fff001f00000f80f80601a00f80f80600000f8700ff0000036fd5e6d1a143682ae6d05eb07f07e0fe01f
  | 0, 15 => 0xff8001ff000000700e000000fffffff00000fff0018e0000000ffe001fffc000018001e0c770018ee000c00e00000000
  | 1, 0 => 0xfff001ffe000000ff0001ffff87f8ff0ffe30000000001e0ff0fe18e1c18fffd5ffffa14fff2afffe000fe8f806d0000
  | 1, 1 => 0xf8007ff0001fffff81ffe000000000000000ffffe1fffc1836f0006de000fffd51fffa14368d506d1bf4c77e6f8efdfb
  | 1, 2 => 0x1702f92e5ebfff2afffe408000d50001fff007ffe00fffffffffe00e000fff07fffe01ffff001ffe000368d506d1a14
  | 1, 3 => 0xfe8fd0000000f80f81f01fe0c77e6f8e1c18300d00601a00ff0f80000000f8f19ff00000067c4e0cf9f3ff0fe1fe0000
  | 1, 4 => 0x317d2e62fa0bf80f80000000f80f80000000f80001f00000078ff00ffffff80281f005e0000f80001fe0300d00000000
  | 1, 5 => 0xf80f80601a00c00e01801c000000000001e038fe6071fc18000f80001fe0f80001f00000c70e618e1c18fffe61fffc18
  | 1, 6 => 0xff0001fe0000f87f8000e000fff00fffe000ff8ff0000000fffffffffa14ffffff8e1c18368d506d0000fff00000e000
  | 1, 7 => 0xfff00fffe000fff00fffe000300000600000ff0fe1fe1ff8fff181ffe000fe0fc00c181000007e001fffc00001800000
  | 1, 8 => 0xf80f81f01fe0c70e618e1df800700000e000c00e01801c003881907102040670000ce000f80f81800000ff700ffe0000
  | 1, 9 => 0x67c4e0c1810fff2afffe5ebfe8fd1fd1ff4300d00601a00cf0ee18e1c18000e60001c1807f07e7fe3ff07f07e0fe3ff
  | 1, 10 => 0x38fffe71ffff000000001ffffff00ff00000300d00601a000000000001e0fff00fffe003007ff000fe1cff8ff1ff1fff
  | 1, 11 => 0xffff81ffffe0fff19fffe000fffe6ffffc180600000c0000000f800000003f01e07e03f8307d0e601a00fff19fffe000
  | 1, 12 => 0xf80e01f01c00ffffd0000000ff8ff0000000ff0001fe000000000000000036f00e6de000fe0fc0000000f972aff00000
  | 1, 13 => 0xc00001800000c972af92e000fe8fd1ed1e14000000000000ffffe1ffe000ffffffffe000f80f81f01e00ffffd1fffa14
  | 1, 14 => 0x30000060000000700000e00007ff800fffe007fffe0ffe1ff8700ff0e000fe8d51fd1a14f80f81f01e00fff07fffe01f
  | 1, 15 => 0x7f00e0fe000f87f8ff0fe03f80f81f01e00f80f81f01800f87f80000000ff8ff1ff1e1cfff0006d0000f80ff1f01fff
  | 2, 0 => 0xf80f80600000f80f80000000060c400c181000700e00e0000780700f01fcf18331e3060cffff81f00000fff001ffe000
  | 2, 1 => 0xf78001ef0000007000000000f80f8000000000700e000000f87f8ff0e1e3f80f81e01e00fff07fffe000fff000000000
  | 2, 2 => 0x700e000000f80001f0000000000000e1e3fffffffe0000ffff8fffffe0ff800fff01e3fff001ffe1e0f87001f0e000
  | 2, 3 => 0xfffffe000000000fd0001ff43e8dd07d1a14fffffe6d1a14000ffe001ffffffffe001c18ff0fe0000000cf7eef8e1c18
  | 2, 4 => 0x38f00071e000f80fe1f01ff8000000001fe0fff221ffe408368d506d1a14f80f81f01ffffffffe6d0000000ffe000000
  | 2, 5 => 0xfff051ffe014000001ffffff368d006d1a0007f00e0fe003fff001fd000036fd5e0c1810fffffe000000fff19fffe3e7
  | 2, 6 => 0xcff2ff9fe5fffffffe6d1a14ff8001ff00003ef0007de000fff01fffe00736fd5e00000038f19e610204368d51fd1ff4
  | 2, 7 => 0x38f19e71e000fffffff01a00000ffe001a14c70e600c181000000010e1e3ffffffff1e1c368d507dfbf7fff00e000000
  | 2, 8 => 0xfffffe6c1a10c7fe7f8ffc1f0700600e0018fffffe00e000fffffe0fe01ffffffe71e000fffffff01fe03ff1fe7fe21f
  | 2, 9 => 0xc972ae000000f9f3bff3e7efc70e618e1ffffffffe6ffa1ffffffe601a00fffffffe1ff83efdde7dfbf7308110610204
  | 2, 10 => 0xc77e6f8ee000c77e6e000000ffffff801c003efdde000000fffffffd1a14fff001ffe000000001fd1ff4f80ffff01fff
  | 2, 11 => 0x7f07f9fe5fff80f80601be0fffffffffc18fffffff0e0000000000fffff00fffe01fffffffffe6de000ff8fffff1fff
  | 2, 12 => 0xffffff820408000ffe001c18ffffff920408fffffe0000000000018efdfbffffff800000f80d01f01be000000071e3e7
  | 2, 13 => 0xffffff8e0000000ffe001ffff9f3bff3e7effffffffffe1c0000007003e0f88f91f11fe4fffffe001a14388ffe711fff
  | 2, 14 => 0x78ffe0f1fff360d406c1a10368f706d1e1c308d10611a0438f19e000000ffff71fffe1cff0f818e00000000000001e0
  | 2, 15 => 0xf80f81f01fe0fffffe6d1810fffffe000000368d50601a00cff2ff9fe5fff00f01e01fe0c70e61801c0000700e000000
  | 3, 0 => 0xc972af92e5ebffffffef1e1cf87f8e601a0000000e000000ffffff8ffc1f07f07e000000ffffffffe000000f8e001fe3
  | 3, 1 => 0xc1722f82e5eb368d506d0000c70ffe000000fffffe00000007fffe000000ff8ff1ff1ffcfff111ffe204c77e618efc18
  | 3, 2 => 0xfff0018ee000000001f01fe0fffffe0f001cfffffe0c1810fffffe0d0014000001f3e7effffffe0c181038f19e000000
  | 3, 3 => 0x780700f001cff0e61fe1c183000006001e036fd5e6d1a14f87f8e000000f8ff9ff1ffe73801807003e0f80fd1f01ff4
  | 3, 4 => 0xc70e618e1c18fffff1fffe1cffffe1fffff8fff001ffffe0fffffe0fe000c70e6000000007f07e0fe1ff00700e00e003
  | 3, 5 => 0xffffffffe01ff8700e000000ffffff8e0000368d506d1a14000d5e001bf7fffffe601a0037fd7e6ffa1fff8ff1ff1e1c
  | 3, 6 => 0x36f00e6d0000fffffe00e00300700000e0000000019fe5fff80e01f01c0036fd5e6dfa14c78e718f1c1c000000000000
  | 3, 7 => 0x368d500c181000000000e1e3fffffe00e1e3c10e21821c0838f19e71e3e700700e0000000000000003e730700060e000
  | 3, 8 => 0xfffffe6d0000c70ff18e1e1c08708e10e1e3ffffffffffe007f07e0fe01ffff00fffe000fffffffffe1f000c00001800
  | 3, 9 => 0xff8ff1ff1ffcfff2a1ffe408ffffffff1e1cfffffe6d1a14c78e718f1c1cffffff8efdfb00007e00001f380d80701be0
  | 3, 10 => 0x38f00e71e1e3000ffe0fffff000c00001800c70e618e1c1807f07e0fe0003680006d0000fffffe610204fffffe0c1810
  | 3, 11 => 0xc972af820408fff001ffe000fffffe02e00bf87f81f0ffe0fffffe00001ffe0fc1fc1ff0fff001f0e00000700e00e003
  | 3, 12 => 0xfffffe000000ffffff8e1c1801702e02e00bfff00e6d0000fffffffd0000f80f81f001e0c70fff8e1c18f80f800001e0
  | 3, 13 => 0xffffffef0000f80f81f01fe0c70e618e1c18f80001f00000fffffffffc00f90fa1f21fe80000000001e300700e000000
  | 3, 14 => 0xfff00fffe003fff001ffe000fffffffff810ff8001ff0000307d0e60fbe3fffffe6dfa14ffffffff0000378d706f1a1c
  | 3, 15 => 0x7f07e0fe01fc70e618efdfbf8f001f1e000368ffe6d1fff000d50001a14c8728f90e5e3fff001ffe000c07e0f80fde3
  | 4, 0 => 0xfffffe000000fff001ffe01f00f01e01e007f80ffe00000000019e0003e700700000e1e0fffffffffe1cffffffffe1e3
  | 4, 1 => 0xf80f81f01fe0c70e600c1810fffffe001e1c07706e0ee01bfffffffffe1f000001ffffe0000001ffffff007ffe000000
  | 4, 2 => 0xc80280000000000001ffe1e3fffffffffffffff2ae000000c70c418e1810ffffffed1e1407f07e0fe01f07f0000fe000
  | 4, 3 => 0xf87f8ff0e000f7f001efe000fff001ffe5ebfe8f81fd1fe0000ffe001fe0ff8ff1fffffffff001ffe000c80e81901de0
  | 4, 4 => 0xfef001fde000fe0001fc0000ffffffe01e0038f19e71e3e700700e00e1e3fff071ffe01cf80f81f01e00fffffff01e00
  | 4, 5 => 0x700e000000f80f81f01fe0000001ff1fff38819071e3e700000071fffff97fae000000ffffffef1a14ffffff8e1c00
  | 4, 6 => 0xf80ff1f01ffcf8000000000000000e0001e3fffffe001800fff001ffe1e3fffffe0c0000f7ff7fef1e1cf97001f2e000
  | 4, 7 => 0x680500d0014368d006d1a00fffe01fffc00000001ff1e1cffffff92e5eb00700e000000c902a1920408000001f0ffe3
  | 4, 8 => 0xc802819005e0fffe6ffffdfbc102218204080000000fe01fc60e418c1c10388190710204368d506d1a14f7ff7fefffff
  | 4, 9 => 0xfeffdffdfff7f78d51ef1a14c70fff8e1fffcf7eef9efdfbffffffffffff00700e00e1e3fffc41fff810c97fff92ffff
  | 4, 10 => 0xfffffffd1ff40000000001e000000192e5ebfffffe001ffff97faff2ffeb000000000000c9700192e000ffff8fffffe3
  | 4, 11 => 0x3ff1fe7fe3ff368c406d1810fffffff0ffe3000000000000fffffe0001e000700e0001e0f70f61ee1e1800700000e000
  | 4, 12 => 0xf00f01e01e00000000000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 610 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 610 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 610 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 610 then wireAt i else 0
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
  | 4 => 3
  | 5 => 41
  | 6 => 214
  | 7 => 124
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x93cfaeae6f9d4e5a2c9fd06c
  | 5, 0 => 0xf42a5f44f16a8c5fec9b6699e1a03708da8ec3d0d1ac33c6d1687806d11fb1c4d0228659cf9226dfce087972cba9c442c95aa60db8495ae6aac5afd5a82065a9a53fe7299d48dae78f9531948b1bc41a7bf956647a9c161079b8693a71f08e476739cfc85bd57ccf5a980dd7578660e8562609a654a56f364889fdae470050414242fd3a417c5e0b3a54ecda2c48105a2422555d21183c780cde879604dbb7bb01588b9b
  | 6, 0 => 0x3ebf5c103da13db43d3b09133c153f903bcc4b8e3bb15ba63babd8623b113a1f39a255f5395f96ae38e67e7b35e35c6634bd92e33459aef9340c055d33c6beda31180eb22fa11cfe2f24baa32e2316352cfd4cb22c25485b2ae33e892a72c5ea2a4abc0b293a4a232858b90326bcb7da2629066925eb7b9e242252ba209463142014b8841f3289d01ee268961e8569621e377bea1db48e521cb356241a305b9318b1b33e185e1bcc1783d36c1658ec5614c746c7132809e312c8c41611a2fa930f886e6d0f0a2ca10cde87960cd64ec30c12d1f90a9b1ddc071ebcc606a5dad80644bf33043aed2d0330b3530306fda901766d810135cd9e0035ca780010041b
  | 6, 1 => 0x7732ebac76c3c04674391d8f73fbe2cc73b23fea7322275472d87a3472b3d5a26ff442ca6e7c52026e4243826e37ac586e3412e76a570e7369f194fb69904ec96724a55566ea28f06602341965a519ba64ef0a7e6356820c62d8cb5d6114172b60e19024600d32ae5f8a69be5f34690e5e199a5c5e1792275e09049a5bd527465af8a0fc59d2d77957c0308f578660e8577e28155745e0fb562609a65512031d543068025416fb6f539709915391b86c53334e9952e1023b520d5c244e944b3c4d5d3cd44d168c354b3060ba4add3fb54817ca0d46f8474e459a6236454771924487715b4421a80f43bdc425436b52c04323f83b431c26fb4303f2f43f0b3c83
  | 6, 2 => 0xd23889ebd2303464d03db7cacfba4a1cce09d9eccd7920afcaf82cfdca54c8a2ca2c216cc92eff1fc820eac4c74cba13c6fb2141c6cfad13c6c983a8c2d474bfc0f20695bdca00a6bc69a964bbfbc9c3bbf13299b95247afb68c65c3b62fce1db612da9bb4fee7c5b4ed1118b4a3af31b4892d2eb34b2de9b2a00218b1c22c14b03b1c5fafd73875aeec9bcaaebac009ad94f686a8b2cf0da62bfff7a39ac362a2d58b6ca1508fd29fb9dc6f9fae04fb9e2dbe5898e3b7e99486ef908ea119658a7a9a9d88b3a7e48880453c83c714aa836e2af58284318981f06d12819b4b08805053ab7ef04ed37dd241b97be0d6677a98c06579e2078078b94480784d83d0
  | 6, 3 => 0xfd373359fba0428cfad0776dfac83e9af9a8b337f946ca00f705f1c8f61649e1f5f4fc2af56a71faf528b1c9f3702408f17f3cebee12c54dec6f887bea6be848e85bc3b8e754238ae4db98e8e2a22ed1dcc9e4eed35eb637
  | 7, 0 => 0x67108e5266ea28f064f1090061b3740a61279f2a6001d5a75e199a5c5d017f515bcd8fcd563d6c9d55fdc57d55e7a0d6539709915391b86c538ed0be526f455b4e31041e4cfebf194c6505a347f73761479295b946d957714667b1cb4541e8484433319840fd5c89409f8ab43fe16c1f3f1911403cf2ea2c3bbd9fd83b9517d93ac6befb3a4179283a3b4fbd3889bf72358f846f317904b92d6782ad2aa950482870b3da280c081525029ba3241a19e722f2b3902232fccd1c91f0b51b9b06e3195708111658ec5614c25be7132809e3131d3b54126595bb122bc8a90f52f7e70ed96cbf0db3a33c0b8bbf6b07f8bba505a02dba0499b2c10346c6ec0306fda9
  | 7, 1 => 0xfda9c5a0fd76da79f9a8b337f56a71faee18b783ee12c54de6527f1ce3412cc1ddc8da88dabcacbbdab6ff36da5e734ed916e5cfd35f5289d271ba71cf46f35bcaf82cfdca94fea2c708d5a6c169a7a0c0cf08e9c08ae272c088584abc1d1430ba11faf3b9daa94fb8b93da7b68c65c3b40748eeacd99b96ac584a90a5dd0329a312e913a10a5eb9a0e187959cee05e09bea8a5f9bca85189aa7bad89941b91697941ecf96019b3794ffe11f94dbd1b49492ddb290943691902d5b0c8ea9ee8a8d8425078a7a9a9d82843189805053ab75a3370771cce6396f1f7e7a6e4243826a75398c69904ec9694152886724e6de
  | 8, 0 => 0xc708d5a6a0e187954e31041e46d9577119570811
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x643080218629003250c200
  | 5, 0 => 0x86004400d00088000000000430122000b1a040141430800048610043006200862024010d43080218091003250c200862084010c04880000000000010c1000b2184010c0188021807100000000000b21840006430801a003100430c5200000000010c0188000486100430c92008600c4010c3008002c861000010c100
  | 5, 1 => 0x10c10086a184000643080218011000590c200002182001643080000860800010c100
  | 6, 0 => 0x420000018400008608000000000000000000000000000070800010c1000000c200000084000005080000000000000000000000000008608000012100000042000003840000860800000e100000000000043040000030800000000000000000000000000000000000000000000000000430400000000000012100
  | 6, 1 => 0x1c200000000000086080000121000000c2000034040000010800000000000218200000384018a861000010c1000002420000340400000308000000000000000000043040000860800010c100000242000043040000860800010c10000000000000000021801100000000000000000000430402180710000000000
  | 6, 2 => 0x2182000004840000000000010c1000001c20000008400000000000002100000000000000000000860800000000000000000000284000068080000000000021820000430400000308000000000000000000004840000000000010c10000024200000484000068080000000000000c20000000000000108000002100
  | 6, 3 => 0x21820000000000000508000000000000000000043040000070800010c10000000000004304000000000000000000001c2000043040000000000000000000218200000000000000000430c0200000042000000000000070800010c1000000c20000000000006808000000000000000000000000000000000010c100
  | 6, 4 => 0x242000043040000000000010c1000002420000000000000000000000000000000010c01880000010800000e100000242000004840000860800010c1000000000000028400000308000000000002182000000000000070800000210000000000000000000005080000000000001c20000000000000000000000000
  | 6, 5 => 0x4200004304000003080000000000000c2001643080000000000010c100000042000004840000860800000e100000242000043040000860800000210000000000004304000000000000061000000c200000000000000000000000000021820000430400000908000006100001a02000000000000010800010c100
  | 6, 6 => 0x90800000610000218200000384000000000000d01000000000000038400000000000000000000000000003840000860800000000000000000000000021a861000010c100000000000043040000000000010c100
  | 7, 0 => 0x708000002100000000000000000000000000000e10000004200000000000000000000021000000000000000000000308000000000000000000043040000000000000000000218200000484000005080000000000000000000018400000000000000000
  | 7, 1 => 0xc200000000000000000000000000021820000048400000000000000000000000000000000000090800000000000218200000000000007080000000000000000000000000000000000000000000000000000000000860800001210000000000000000000000000000000000000000000000000000000000000000
  | 7, 2 => 0xe10000000000000000000000000000000000000c2000000840000000000000000000000000004304000000000000121000000c2000000000000000000010c100000242000000000000000000000000000004200000000000000000000000000000000000000000000508000000000
  | 7, 3 => 0x42000000000000000000000000000000000000000000007080000000000000000000038400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000430400000000000000000
  | 8, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 70 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 70 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 432 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304))) (range_split (range_split z5_320 (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416)))))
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
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1213 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 1200 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1213 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592)))))) (range_split (range_split (range_split (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 (range_split z6_720 z6_736)))) (range_split (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816))) (range_split (range_split z6_832 z6_848) (range_split z6_864 (range_split z6_880 z6_896))))) (range_split (range_split (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960)) (range_split (range_split z6_976 z6_992) (range_split z6_1008 (range_split z6_1024 z6_1040)))) (range_split (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120))) (range_split (range_split z6_1136 z6_1152) (range_split z6_1168 (range_split z6_1184 z6_1200)))))))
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 573 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 560 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 573 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 33 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 33 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

def isoMv_95 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_95 : Lower dom_95 roots_95 goal_95 10 :=
  lower_iso isoMv_95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000ffffffff00000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_95

def target (x : Fin 7 → Bool) : Bool := (28356863890271174137063797046679918423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [12, 2]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [11, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_96052__k11_aux

theorem PEqualNP.Outside.V_meta_96052__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28356863890271174137063797046679918423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28356863890271174137063797046679918423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96052__k11_aux.upper, PEqualNP.Outside.V_meta_96052__k11_aux.lower⟩
