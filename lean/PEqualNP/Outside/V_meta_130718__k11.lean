import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130718__k11_aux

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

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0xcccc3333ffff0000cccc3333ffff0000cccc3333ffff0000cccc3333ffff
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffff
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x4c4c4c4c7f7f7f7f4c4c4c4c7f7f7f7f4c4c4c4c7f7f7f7f4c4c4c4c7f7f7f7f
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xff00cccc0033ffffff00cccc0033ffffff00cccc0033ffffff00cccc0033ffff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x4c4c4c4c5f7f5f7f4c4c4c4c5f7f5f7f4c4c4c4c5f7f5f7f4c4c4c4c5f7f5f7f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x4c4c33337f7f00004c4c33337f7f00004c4c33337f7f00004c4c33337f7f
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xff00000000ff5fffff00000000ff5fffff00000000ff5fffff00000000ff5fff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xff004c4c00335f7fff004c4c00335f7fff004c4c00335f7fff004c4c00335f7f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_50
def pairsG : List (Nat × Nat) := [(32, 0), (18, 2), (18, 16), (48, 16), (32, 34), (50, 34)]
def r1sG : List Nat := [32, 18, 18, 48, 32, 50]
def r2sG : List Nat := [0, 2, 16, 16, 34, 34]
def mpG : Nat := 0x3f
def pool6G : List Nat := [55191168614400]
def xsM : List Nat := roots_50.map (· &&& dom_50)
def goalM : Nat := goal_50 &&& dom_50
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd56d5d17c435e44bc0eca5b5a7e781e89d91fdab639ee085
  | 4, 0 => 0x639ee085
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a0008000900000001000000000000280028000500000005200020002000340014000000028000000280004000400040004
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x3906863229a10d166883
  | 4, 0, 0 => 0x883
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 51 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe6191679ba6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc803f3370332
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_50 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_50 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_50 goalM u ys) : RunD dom_50 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_50 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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
  scr dom_50 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_50 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_50 roots_50 goal_50 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_50 goal_50 := by
    have h0 : isConstB dom_50 goal_50 = false := by decide +kernel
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

end S_50

theorem low_50 : Lower dom_50 roots_50 goal_50 5 := S_50.noCircuit

namespace S_56
def pairsG : List (Nat × Nat) := [(32, 0), (24, 8), (40, 8), (24, 16), (48, 16), (24, 56), (40, 56), (48, 56)]
def r1sG : List Nat := [32, 24, 40, 24, 48, 24, 40, 48]
def r2sG : List Nat := [0, 8, 8, 16, 16, 56, 56, 56]
def mpG : Nat := 0xff
def pool6G : List Nat := [26491760934912]
def xsM : List Nat := roots_56.map (· &&& dom_56)
def goalM : Nat := goal_56 &&& dom_56
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc1dbac4ac07d2f793c2e252b
  | 3, 0 => 0xf1167d0e6b68f5ef57235c53466e2b353c2e252b
  | 4, 0 => 0x6b68f5ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4040000040400000002020000020300010001000100000000008080808040404000404060202020000000100000001000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x3228882
  | 3, 0, 0 => 0x1a333a1994cc06082
  | 4, 0, 0 => 0x743
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 57 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xba456e2ad5d52a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf807e61f1fe0e0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_56 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_56 == dom_56) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_56 goalM u ys) : RunD dom_56 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_56 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
  scr dom_56 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_56 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_56 roots_56 goal_56 5 := by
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

theorem low_56 : Lower dom_56 roots_56 goal_56 5 := S_56.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(32, 0), (33, 1), (7, 3), (36, 4), (7, 5), (37, 5), (7, 6), (32, 34), (33, 35), (39, 35), (36, 38), (39, 38)]
def r1sG : List Nat := [32, 33, 7, 36, 7, 37, 7, 32, 33, 39, 36, 39]
def r2sG : List Nat := [0, 1, 3, 4, 5, 5, 6, 34, 35, 35, 38, 38]
def mpG : Nat := 0xfff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 6
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd72b3e6f9edc67e95e54d9eb3aa850511926bc6a0756d72d
  | 4, 0 => 0xd72b3e6fb8e17c76b2f4a1b5a71197399b5b931976e5fe7b3e9727f529f1a578
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff80000000805f0000005fff000000cccc000000ccff00000000a0000000a03300000033
  | 0, 1 => 0x5500000055aa000000aaf0000000f08800000088
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x231331732363235343132103
  | 4, 0, 0 => 0x2313493a42931429a04293b4293a493a7429384
  | 5, 0, 0 => 0x293a4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x54a5458bfffa54faba745ab
  | 0, 1 => 0x489b76e7ca54
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7f000fcffc4fc4f8003003b
  | 0, 1 => 0xcc9336c78304
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(32, 0), (18, 2), (24, 8), (40, 8), (26, 10), (18, 16), (24, 16), (48, 16), (24, 56), (26, 58), (32, 34), (50, 34), (40, 42), (40, 56), (48, 56), (50, 58)]
def r1sG : List Nat := [32, 18, 24, 40, 26, 18, 24, 48, 24, 26, 32, 50, 40, 40, 48, 50]
def r2sG : List Nat := [0, 2, 8, 8, 10, 16, 16, 16, 56, 58, 34, 34, 42, 56, 56, 58]
def mpG : Nat := 0xffff
def pool6G : List Nat := [28699407679488]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 2
  | 4 => 65
  | 5 => 101
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd975adbd7aea256b
  | 4, 0 => 0xfdb07d83d6405dddd1306e6cc3279388bedfecd6bdac6491b9901f5db8088b61b4575bb0b214f54eb1fcb4d9a5f185e6a3c4dce5a0c124ec9ff50da89383666392c59962918780e18377f5436dd947c36d446da46783e50c62863a695a4310ff58ba301558b478b0583caf6756fe96e6565f419e4ef003a54e1d21104ab9a3034a6a17ac49df5ed448ae7e7d48897f7845d3b8374171f8c93b38e3ec39c8894437839fce37236c3f361f7ca0359a8b552ed070bb2b7870db274a72ec274a696d228051f822054b43208058521e5254091bd657a31b3a39f711c10fae0fe12db10eac225a0e2594820d863f3a0cea218e0b6140a40ab3ba92048e205702119b97
  | 4, 1 => 0xfed9d1ac
  | 5, 0 => 0x951208bb88edddda8761459a852e724e84f48bc681a9d3c57cda8e8979ce71b5785b6ef876a4735d769223f671983b8a700f5aa06f2f88fd6f26fcaf6bf46a9d6b7e594c66383af161bf4237600a6ef65f8b8a5659b170e857e82288565f419e5538142c4c3906574b61587f48ae7e7d463703964568f6ce442f851e4340e77441a3a8b13c0939fb3b7ec482367456f235df6cb52e0d71ed2d3a8f582c84910329442c83274506bd2520daca23eef55a21ace4d8208f67111e34789a1bd657a31b47b30717316c9214ea85a913aecff91225ef0f0fe12db10e2594820d863f3a0b18c3f00ae00cd3048e205703d5d6a602c263b601544ee5013b055d00f19af3
  | 5, 1 => 0xffff1112ffcb6dfbfe2e2f38fcfab5d3fbeb6cf7f6e1b421f1e858d7f17b5592f11d8868ebe438f8ea97f874e99d1351e5f76e57e56f3226e3ab8e9fdabeff21d4e49d38d2613793d0d856a9d0b69f49cf074846cab89c70c668b0f8c2883e40b7260eaeb6f26b97b384d419b05881c0ade2501aad0aa242aa312069a30b3694a0361526a02856859c962fc298ad8da5969ae9a5
  | 6, 0 => 0xfb5682bae3ab8e9fd2fd553fc94cecabb6f26b97a036152687ff54454c3906573c1b896230f56f512736583c1d5f388d1bd657a310d86e840d863f3a
  | 7, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000000000141414140000000282800002828000101010101010000a0a000000000a0b40014001400140202020202020202000050505050000
  | 0, 1 => 0xa000a0a0a000a0a0140014001400148080808080808080005050000050500000000a0a0a0b40014001400000202020202020000505050505050000
  | 0, 2 => 0xa0a08080a08080801400140014000282800082828000d00000005000000a0a0a0a0808080941410100000000282820202020202500000005000500
  | 0, 3 => 0xa0b40014141400140000028282828282801050500010505a0a00000808000141414140000141400028280000000005000000050000
  | 0, 4 => 0xa0a000140010001400100282800002820000500050105000501a0a08080a0a080941000001410000202020202020282800010101010101
  | 0, 5 => 0xa0a0a0a0a080a09414141014141412020202028282828010001000100010000a0800000a0801400100014001280028002800282d05000005050505
  | 0, 6 => 0xa0a0a0000000001414000014000002828282828002800000005000000050000000000a000b01014141010141682828002828280504050405040504
  | 0, 7 => 0x4040000040682828282828280505050005000500a0a0a0a0a0a080940014001414141682028200000000000000001010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xc204c20403
  | 4, 0, 0 => 0x2072814195081419434c4207089414204b414d38b44d21424191142415004b41853c1418204c418d38c408d30b4185289420708141850844
  | 4, 0, 1 => 0x19108c418205c418f04c419b501414160b42111c24682059414a04b418160c418524e4197142414224b415434b418a04c418224c41850564
  | 4, 0, 2 => 0x19e04c43c130b41a3882419115441850a141850a04207501419114e444508b41c205f4185781414f04b408130b420704e420205d41855094
  | 4, 0, 3 => 0x18f34c418206b418506a41853cd4185a414a02067420708d488204b450130b416604b4185358418528d41a604c404e30b41a508141859014
  | 4, 0, 4 => 0x1a36c24
  | 5, 0, 0 => 0x1ae1420546142b41520615405468c504e58c50812d40191142400614f050018204c41850817d4614205950081c205068c204c5185081b14818504e518508d315a18204c5
  | 5, 0, 1 => 0x1851d4054614f08154c68c509460b204c51b1081314614704e518508175451c204b51856c205468c550151a317009464850815bc614205464451c25187081314014204b4
  | 5, 0, 2 => 0x6501310014138b44c608131450ad04b51a31660545c0204b500604e310008130b418508d2d4614204c51b0081314018f04c4185081cd460813195c450812d481470815
  | 5, 0, 3 => 0x14204c2d4818708151853c131531855015d450812d4614207851b7142054015404b4185d82057518204c518f081315318504e54c50812d401a20814185081d14818508d5
  | 5, 0, 4 => 0xec6142055a185081500608d3106a050815206142055314708151b1142354616208151b0882054615404c5185e82054614204b5185e42054614206751851c2354614138c5
  | 5, 0, 5 => 0x185081f9464450815206081317518508d517a0812d4614138b5f46142054018550d414204b9d46147081518204c2d48185281500614d390014234b42061422546f050815
  | 5, 0, 6 => 0x2814204b52050812d4615404b50061416106142c815
  | 6, 0, 0 => 0x6c4508151851c2054018508141a3142054818508151850812d4018508d41850813175185081500615405131850815006141390014204b4185c02054018204c4
  | 7, 0, 0 => 0x1850814
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc880fc89cbf675cdc880335c8a32377f
  | 0, 1 => 0x375dcca375cd34090376335c8a32ffff
  | 0, 2 => 0xcbf6cca3cff70354febbc880cab20354
  | 0, 3 => 0x375d377f7489cab2fc893409c8a2
  | 0, 4 => 0x3760354cbf6375dcbf68b768a32354d
  | 0, 5 => 0xfffffbfe8b7644813008c8a2335ccbf6
  | 0, 6 => 0xf888cbd4ffdd04010022be3bfbfebb7e
  | 0, 7 => 0x3409fffffbdcffff337eb8080144
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe300ff00e3e061e0e31ff31c9e121ce0
  | 0, 1 => 0xff1f0ce361ed1c1f00fff3009e00ffe0
  | 0, 2 => 0xff120ce0e3e1e300ff12ff00ff12e31c
  | 0, 3 => 0x1fff1c1cff1cffe300ff1f1c0000e0
  | 0, 4 => 0xe0f310e300f31dfff2e3009e1f00ed
  | 0, 5 => 0xff1efffe9eff00e11c1e0ce2f31fe3ff
  | 0, 6 => 0xf300e300ff1c0c0300e39e1ff3fcff1e
  | 0, 7 => 0xdfffcf31cfff2f3ffff0000ed
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 63 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 63 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 63 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 63 then wireAt i else 0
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
  | 4 => 62
  | 5 => 104
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfcfab5d3f70076c9f605320df2bde22df254025cf23c27fdf0ef86e0edb952edecc188f1ea1f7ab6ea036572e2632eaae1a4bdf1dca2b608dbcf624dd77aae48d2fd553fd0d856a9cf9dd4b5cd27a30fc92a95dfc5d31ff6c50fe109c2883e40c080232abde0fd06b9916c4bb8928efab818974ab572cf54a1dc9890a053b7a693306d848ea1abe48e6c4fa489faf8f287ff544587893ada850f7cb879ce71b5743332f372ba41ce6b7e594c66383af16374d8135e389f7a5b4e8cf059d2fe4f57e822884f4c7e01472771fa43a3aaea3d78ac1030f56f51243188031d5f388d1b7ad40a0d1025cf05d25ec1024dc03801138d2f00a41ac5
  | 5, 0 => 0x9961fec5971f9863962d7c5f960915b5941be06a923f5a4f90ae3df68ea1abe489e16fd587ff5445867d6cb085cbc801834da37881e510197e4eebb1797c368077c45b6f7644c9a875403e9a73562fac717f4f576ed088966a067f6b693bf2ea6612986f64856d1160ea66725ed914ca5b3a51d2594e9ccc577ab54256e6f957563554a84ff457fd4b42de06487f7b2845b866083ef34c853c1b89623981e06837b23118376c08fb334b21b430f56f512c3a02322c22113a2ba3de792736583c1ed32c591e81f7e51d5f388d1bac6aad1a9bd5af1a7d6b6f1800446d15dc187a13db13d0133129de10d86e840644dd2c046a0da902e12cbf006ae14d0044dd0c
  | 5, 1 => 0xfb5682baf5b0665cf4911456f0ef86e0ecc188f1eb85b027e3490ed6dfdd2a2bdc385742d7bb23d4d2fd553fd2873bd4d0ae69b3cf89cd3dcf2a1dcbcec8b417cc46f367cabe127dc94cecabc7fe997dc5da6d8ac089ddd3c0294cc3bc6dfa14bc2f3210ba5851bbba082a5bb7cb1861b46862b9b2df81cfb0fe4bacb0cdb3a3addf19a7a7da44afa7b2172ea48f6966a1467852a12a630e9a13a37499d24387
  | 6, 0 => 0xba082a5b81e5101973562fac6a067f6b5ed914ca4b42de061bac6aad
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1000a20100408800000840400802000000001800310080018404000420000000000003080001004040014202000a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 29 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa1a43985602330073431652424232100
  | 4, 1 => 0x42983a4281c62060815234468498b2
  | 5, 0 => 0x3844484824448048444444285a84a145
  | 5, 1 => 0x34840844884388864448848480844484
  | 5, 2 => 0x88845888a18284861184a18368068244
  | 5, 3 => 0x48648b42
  | 6, 0 => 0x8888444
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_50 roots_50 5 s ws hint
  | 1 => checkCutEntry dom_56 roots_56 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 65 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 65 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 101 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 101 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 8 := S_58.noCircuit

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00, 5, 13)] (by decide +kernel) (by decide +kernel) low_39

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 6, 7), (0xf000f000f000f0, 3, 7)] (by decide +kernel) (by decide +kernel) low_50

namespace S_61
def pairsG : List (Nat × Nat) := [(32, 0), (33, 1), (36, 4), (13, 5), (37, 5), (24, 8), (40, 8), (13, 9), (25, 9), (41, 9), (13, 12), (28, 12), (44, 12), (24, 16), (48, 16), (25, 17), (49, 17), (28, 20), (52, 20), (29, 21), (53, 21), (24, 56), (25, 57), (28, 60), (29, 61), (40, 56), (41, 57), (44, 60), (45, 61), (48, 56), (49, 57), (52, 60), (53, 61)]
def r1sG : List Nat := [32, 33, 36, 13, 37, 24, 40, 13, 25, 41, 13, 28, 44, 24, 48, 25, 49, 28, 52, 29, 53, 24, 25, 28, 29, 40, 41, 44, 45, 48, 49, 52, 53]
def r2sG : List Nat := [0, 1, 4, 5, 5, 8, 8, 9, 9, 9, 12, 12, 12, 16, 16, 17, 17, 20, 20, 21, 21, 56, 57, 60, 61, 56, 57, 60, 61, 56, 57, 60, 61]
def mpG : Nat := 0x1ffffffff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 6
  | 4 => 44
  | 5 => 53
  | 6 => 16
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf095e7a2c7c0d56dc2c9216cb1181a83b0b969cb8b353729
  | 4, 0 => 0xfd9ff75df1fc9273f085958dece0a351e7be8d4edf9b4161df3c90a9ddd509fdd553a0e4c97b240abd5febb2bb3c3290b9b85e07afa7d9e2aa338fd1a8a10287a59d2aeba53e7a339dc17fd697f91843853e60a080a08cfc7d62ff8274861f047360070d5ac52629555d063f530309cd4bed894f497dbb16496bf93049552c3a43301409264820e42577331b2518826324d123fe1fac88421f94b6e11f4dd78a186e8c0810be9c7003793a8001026257
  | 5, 0 => 0xfdc6b27bf1a752f6ee5b55e1e822043fd9e8b95cd98a08a4cc44a6b4ca7d5cc2c9e4adb3c4ec6a0dc3198f3aaf62e599abdc9c9aa49a79689c4440869246903e90a0db9c8ece00c98b84ec7a887adca873f7ea0d6a48090d681f6d3359e07bb9537eb18d4be161ca49e216a748b44dcc47454bb04561747c4441741443e2c35c41cbc1cc3dc6de4f3cd0bb9b316e12802fa0b86e2f4207b6292369132907f524280368ab27a4b7f326d9e65b25974e292093ac4b1b1858f415d594b81220986e1204503610f692830c55ed950a972e00095942c0
  | 6, 0 => 0xe8865fd0c7ac3e4dc6921eafc57e2f84b9bca21db479dde19c6afba48cff9f0a788d0285782e51cd6921a5eb6888f6dc433ec29130ead9671c4a1dc114accdfe
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00800080033000000330000000000cccc0000cccf33300003333000000000000cccccccf333333300000000cccc000000000003300200033002000
  | 0, 1 => 0xcc008800cc008802020202020202020cccc8080cccc8083300330033003300cccccccc8888888b300300033003000cc00cc00cc008000033133300331333
  | 0, 2 => 0xcccccc00cccccc03320202033202020cccc00cccccc00cf33333332020202080cc80cc80cc80cf333303022222020888888888888888b333303033333030
  | 0, 3 => 0xcc00cc00cc00cc033033300330333000000004c4c4c4f333333333003300cc00cc0000000000000131300001313cccc0000cc000003333202020202020
  | 0, 4 => 0xc0c0c0c0c0c0c0c0033333300333333cccccccccccc8080000330000003300cc00cc00c000c003333333333330000cc00cc00cc00c003320332020202020
  | 0, 5 => 0x88cc88cc88cc88cf322332222222222cccc88888888888b33333333333303000000c0c00000c0f333222233332222ccccccccc0c0c0c3322222233222222
  | 0, 6 => 0x11111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8424c2108308718c200531000cc20403
  | 4, 0, 0 => 0x9810c409718e408458c45023064084307409530e450230545043034084313408a445409210c410a443409010f4306383408d30642c210a4
  | 4, 0, 1 => 0x8d04c4084851408480c470218e408e7c5410e7c34002100308d11f408445e4096306408431d408d10047046ce408431a4084300409930e4
  | 4, 0, 2 => 0x8c3a6409539f40844df430e143494210c408d3054344303450211f408c3a4408639f40a3191488130e4
  | 5, 0, 0 => 0xa443110d4242a10c570210c394240c44554043110d4210c38352c21277d4210c3e7588210c394210c6ce5014084311c11b9d15a4b08431400842914084a0c9d4b09010c5
  | 5, 0, 1 => 0xad10c9d421a745f5881327456908c1915090306454210c39f5b0210c455c0869d150aa1277d429d17c5512745f0d42a0c1a750843234542a843e75084311ad6908c4455
  | 5, 0, 2 => 0x430e0d0008d10c408430e15425c430e5095327454210c9ef53069d10d4210c9f0508404c3942327466500210e7d0256745f50849ef7d4c9d11435084b8c9d423274645
  | 5, 0, 3 => 0x8c18e4099327454210c18e50971a7454008c3854
  | 6, 0, 0 => 0x8432745f670210c9d1600008430e4084327443688210c9d1608431b9d160023069d150843069d1600232744550043274435084327445609710c9d1608404c9d1600212745f502908431150024043115
  | 7, 0, 0 => 0x210c9d15
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf840b64007aaa4803c002dbfe1ffe92000f556d47f855495fc02a800011eaada8
  | 0, 1 => 0xaf557d4444601263e3ffdb701feabfe8ffaeebef867aaf6a03fd57fd1ee155257
  | 0, 2 => 0xfffffff4447eab6e3c3ffd26fff1d56dff88ea24ffe5775672aab30f35f9fffdbc
  | 0, 3 => 0xf00aa00bf9855095c01c55241ffffffff0f00092003800491fc3ffd241f11d4498
  | 0, 4 => 0xcccf0e4e7f8555b7ffffffffe1e0016c80fc50f647ffffeddc3fd57fd11f1816d8
  | 0, 5 => 0xfaaee3cfd7d665f6beabb8f35ffffffff03000121fd7ffbeebff3ebdbf55fbafba
  | 0, 6 => 0xa22820
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000007ff80000000003fffffffe000000ffffffff800003ffc00001ffe00000
  | 0, 1 => 0xfff001c0444600063ffffc031ffe01fe0fffcc1cd7ff807003ffc00000001fffff
  | 0, 2 => 0xfffffff07ffe00063ffffc03ffff80018888ff00ffffe60062aab30735fffffc1c
  | 0, 3 => 0xff00f8007f8ffc000fffcfffe01fe0fff00000000007f9fffc00001fff80018
  | 0, 4 => 0xcccf0e0e0007fffffffffc03000001fe0fff00e007ffff8003ffc03801fff80018
  | 0, 5 => 0xaaaff1cffffe60e6bfff30735fffffc1c000001f1fffff8e6bfffc3839fff9839a
  | 0, 6 => 0x67c65
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 33 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 33 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 49 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 49 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 49 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 49 then wireAt i else 0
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
  | 3 => 7
  | 4 => 50
  | 5 => 41
  | 6 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xd9453f82d4f613a29dc17fd697cb0ece43db82b130bcdd9e09c9d574
  | 4, 0 => 0xe87f1f25cc44a6b4c6921eafc4a12606c442754ebf7f0cc9b5b2714ab2718dc4a2340c59998f32fd93c269f791d4782b9175c7738ae15cef89223f35884a78fd7ef1915f7e56133a7df762827cfefce879b3641a75cba48875b139de755289266fecfa3363b01c7262cc18cf59ac321f4b8886054afcdafe4a324f0d45bd66dc44751e46438a81613dab2de136b3ea1c30e398bc2f3eb7292e0f10c021783c221874f2911832016b1220986e0c55ed950a014e8809e5792f08829d68057d089c04d1efc201f5afe5
  | 5, 0 => 0xf68c5e80f62dadc8e332af97d777a50db14a8b59aeea3562ae1b1829a89a82b59d56bddd9ad58d1b93e9251593383d588a6841258a3d1f0a89de6e52847dc87b825ca2827e7ddd7e6aff788d6a9e1ad2683282db653667d86455fb33625a9f315fc6f3635ade5245567243e754dbe82e534b1fb94b84ab7e429af5ec41a6179f3c118fb632ee13dc2baa315927a6b25f274801a71a6a579f16690e9712af04df0060053e
  | 6, 0 => 0xe335c3d3e054aec2938a298176e6845d66c80b75653667d8390efd9136487f012f8f293226460bbe1acbddc71944d73e145017b2
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18400000210000028400000000081100800004010041100801000a2000e1008020040200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x5443210
  | 4, 0 => 0x78469746668484643846847664442654
  | 4, 1 => 0x466974464419749669
  | 5, 0 => 0x64669746666966666664488666974667
  | 5, 1 => 0x976668466
  | 6, 0 => 0x6666666666666
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 44 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 44 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 53 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 53 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(32, 0), (33, 1), (18, 2), (7, 3), (19, 3), (36, 4), (7, 5), (13, 5), (37, 5), (7, 6), (22, 6), (24, 8), (40, 8), (13, 9), (25, 9), (41, 9), (26, 10), (15, 11), (27, 11), (13, 12), (28, 12), (44, 12), (15, 14), (30, 14), (18, 16), (24, 16), (48, 16), (19, 17), (25, 17), (49, 17), (22, 20), (28, 20), (52, 20), (23, 21), (29, 21), (53, 21), (24, 56), (25, 57), (26, 58), (27, 59), (28, 60), (29, 61), (30, 62), (31, 63), (32, 34), (33, 35), (50, 34), (39, 35), (51, 35), (36, 38), (39, 38), (54, 38), (40, 42), (40, 56), (41, 43), (41, 57), (47, 43), (44, 46), (44, 60), (45, 61), (47, 46), (47, 63), (48, 56), (49, 57), (50, 58), (51, 59), (52, 60), (53, 61), (54, 62), (55, 63)]
def r1sG : List Nat := [32, 33, 18, 7, 19, 36, 7, 13, 37, 7, 22, 24, 40, 13, 25, 41, 26, 15, 27, 13, 28, 44, 15, 30, 18, 24, 48, 19, 25, 49, 22, 28, 52, 23, 29, 53, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 50, 39, 51, 36, 39, 54, 40, 40, 41, 41, 47, 44, 44, 45, 47, 47, 48, 49, 50, 51, 52, 53, 54, 55]
def r2sG : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 5, 6, 6, 8, 8, 9, 9, 9, 10, 11, 11, 12, 12, 12, 14, 14, 16, 16, 16, 17, 17, 17, 20, 20, 20, 21, 21, 21, 56, 57, 58, 59, 60, 61, 62, 63, 34, 35, 34, 35, 35, 38, 38, 38, 42, 56, 43, 57, 43, 46, 60, 61, 46, 63, 56, 57, 58, 59, 60, 61, 62, 63]
def mpG : Nat := 0x3fffffffffffffffff
def pool6G : List Nat := [34218524540928]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 14
  | 5 => 229
  | 6 => 613
  | 7 => 569
  | 8 => 166
  | 9 => 18
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd406b755c825b50db2ac2f28a4eb5977803ee1287b19142779bfcaae664db1163ea032f014cdeda00fa70ee00e67aa4104d9686802e6a4a6
  | 5, 0 => 0x498522b747cdecf046e88acd458265d24398b9b4437491ef42f8d0993efe56ff3ebbebe23e14b3573e0d42173d1af6763c15f5a43b4f220f3a91ee0e3a46a5a73989b7b2391c8b6b37ea8ada37095c4336dcf2c932a70ea3303333db2ebb55382d66781d2d544ed72d4077d92c8460c52af47f0426b7b6fe25fbcd1925bcb49925b048f92358fc0f1fb2dd671f88e7811cce50b31b84dfdc1a937a52182c7dd817baa1e5165a61cc12ea12ff122bb24f11d2c116117c689c10d8e81810c4577010ad45d50d55db1b0c5a38ef0a2dea1609139f0308bf213c08b887730575ea030478564802b21b75027265ea0252cd0202430aab01bd342e012239b4000ee69d
  | 5, 1 => 0x901ff6669014ebcd8f1119628b884b3e890d5fc28830a7868618ca2685e835c483d8e951837b341c8375498482afea8f8180432480c346a27ffc51c67fab69fc7effb2507e77a45f7d6878f97980eb05786c72b47618337c7602754a75ec91397474d593730fda2072d6f97c6fa6dd566f625af76f0436e86e3167d36e1226226bb2b1e4688e3132647208cd6464335e6235e797607879f3604cd7b05f7059e75e9a563e5dc4ce595d71a3485c7953f35a2dc93e59136386588d9a885823b73a56880e9455d924ac55af8674552d6d0053f72fb6537ae7c453682b20530dbb7d5049afba4fe2c9974f828e494f7197624e9a2d644e13a0674d0a675a4ac6fc17
  | 5, 2 => 0xd4bcf0aad1724577d1593036cf56edacce17363acd6a1e4dcc8b435bcaf3e877c8486f6ac7f1da16c731bb81c62c56cfc4d481f0c4886bd1c2d0933ac2375dbec11bef88c119b1fdc078efc5c02604cdbf09ea40bd7c9c24bbec4f36bbd5054fbb15462dba8e583bb80220dfb7568cf8af774e08ac59b9eaabe616b1ab528874aa9fdfc7aa8dc191aa621f4ea8c593baa8be1c0ba7aa65f5a6fa9037a6667942a5d89d55a5497d86a4188a62a3f948b1a1968ad7a0b2d7439dcf02fc9ce380ff9ce21f709c5a117f9c273f639beddb7a9a37fda1996a52b59934a04798fe4dea97e46b729574fe1c93cd0fc493c8c42993aa56d4936920e491d3690b9172e2c8
  | 5, 3 => 0xffb469abff92d37ffe8f35fafe2f91f9fd3b8c99fd329cbbfc365491f986b6bff93b7c95f47098d3f3bc32adf21ab4baee5ab121ee03590cede9436eec657aa1ec56c412e8dc2f90e4691f49e3b6efc3e3281467e29b7bd0e266f0cee1d2db1be1c7ae57e1a738d8e0d064b3e074e420e04941dddc4d9bd1dbcc700bdaf98fead9c9e87fd870c55bd8156f04d622ab42d5949637
  | 6, 0 => 0x19abd74e18be6c6e1898b14d180ca167180c96db17c2497917b8898e17a4da87169fef74166a24491663518f15dd4c6114c4a183134276531321a9e81315a79c12e8995b12c90853127e6ade1217f96c11fba88611d6c37c11cfa72e119b7c2b1109784410c102dc10a96bc51087fd280fc40a270f9c80850f0ea7f10eeebc9c0ed6d02d0e1643490c5892070bb2190e0aa2aa030aa17de509c9d85809bd178f0999f109084e0fa1082cb0170749f44d06ca0e12067f2d250644770e059eb55b04c40ad904af7a31049868960412365c03e29b9c035c054402f564bf02dfd783029c577d0234ef3d01d6807501a9386c0169909601274604011d8d27001f6b1e
  | 6, 1 => 0x32d7184d32c77c0f32a70ea3324874473138f08930da6a62309c5362302d2e88300bb4342f9af4412f665c532f6503ad2e939e6d2e3dddb52d86e2a62d6c126a2d55e4302cebd8882cd96b6e2c8460c52c817bf22bd022262b8f797e2b5fbdd62b1a88da2af47f042ac8158a29b336f7297d80812928f4d52914642d28fd529228fc0913279cdb152733365226b29ed02649c219258c30002572e1b32559cf982533b04b238617022301662922f62b1c22c6e565227f0188223ffc692172624f2163abc0211c01ce20d9d3b82054a69a203aa875200bfc141f9a5d971f3687271eddf52e1eb252eb1d6b7bc01cfaf1161bd71e831b7efc641b3b26e31a4e3187
  | 6, 2 => 0x49188fc148f7599048b3080e47a0ccfb475c51a146bf48d246b1537d466faaa24646a60645d13f1e456b637b4557252c44e1ffdf442076d743d7cbdb43cfe6ea43538a0241fec32840e0f883406ceda14034094e3f66abdb3f1fdeed3ee6925d3ec336dd3eb21ed83e93a7653ded34513dcc08ea3da8d55e3d778cd83cd4c32c3bfdf79f3bea3ebc3aab2d683aa1feb33a7f8b253a6bc2b23a518bfd3a39b8253a0ade3139627dfa39298b7f390230c338ed58be38839e6a380b152337d8bf6037bf0323375fb4b035da329735bf234035aa960c359baba835845e5e34dad0a734d5488134c151593419436d33f3a7a933efa0f0338f5cdf33502abf32e57d48
  | 6, 3 => 0x5e12c23c5df1a1085d8f63535d3c72495d132f5f5d12baee5ccc37005c9a176f5c7953f35bd6e5605bc49eac5acf61ea5ac99c475a7162b759ff88bc59ddf984593fbaa35917671a58cc092d58ae07f45865e3bd583b77b357f3710257dcd5265751dabf5728298057269427570bf89f55ebf12b558180265552835154f8f8c854bfc51553bbb1a1538dd09b5386804a536d1551535b7ca851ebcca251aff11a5192ee8650ff48d450a9e92f5091c78a50371435503554164f2cff864ed424cc4eb2b5824e52c48d4e30e8604dfdf30a4df85d854dee21544d46dade4cbcf1a14cac627f4b60088b4af8e5f34aee471e4a12399f4a0cedc54992540a49618b0f
  | 6, 4 => 0x731a29c573179f7e72ead51172be6b0f728fcdcd7262c7207227de2471ec184f71916242718f610d71617c34712e96f17122dd5271173f4270b6d09f709074347073e3ac7050a6876ffcc0286fc970c96fa4d36c6f6345ff6f538d556e7d2f796e673deb6e5138496d8974086d7edb4c6d7d79bd6cf772886ce5db8c6ccb15e96c2a68966c1106bd6ba645cf6aaf60f268d911ee67b76afb6749d2286743f82f670916606704cac566e7a9086612e7836464335e6408f5cf63dbea6863bc601163afc0f563a68ecd635bfd026328009063222e18631708d462eed0bb62d2ac1361c1e03d6195b6ff619148736126544a61091e6860f92c6a60af38195f1d5caa
  | 6, 5 => 0x9095132e904063ae8fe6ab4b8fda052a8fcf71508f1babf08f1ae86d8e8ebfe88e229a428dc4450f8d78d41d8c7cb1758c2ba5a78b24f8208ae60c5a89c2764d8996d40a8974f32a8965f1e28955f9f9890417648882ae0e887512ce87b5deb786ab05a085be8bcc8556976884000e8e83def22280e0088280513078802ad6c67fe614a17fd3e3c57f8fdc4c7f81cbc47f5268a97f4035ce7e920a657e1e12137d6015eb7d58c59a7c8d68867a7c2e7f7a5b01a07a3fba1d7a03ece779e246f079745c80794ec91178e7fe0478ca7ce97805b84777c066a477a91f2d772340ef765400b27614db167556a63474d29173749941677474d5937423ff7e73eedddf
  | 6, 6 => 0xaa1912dfa981bd41a8660e35a85551eaa849e9afa81d701ba79b4407a757604aa733474ea72cf074a719c651a6a9795ca5e3e2b7a4b3c504a47ce95aa459193ea4385ad8a33e4f81a2f3d1c5a2c725eda1f8294ca1e32760a1c1c68e9fe83d309fc749f79fbc3d499f50dc659ef387b29ef371099e68d6e39e471ae39df68a199ca93ecc9c0750d99bfa0a129a8915ef9a59755c9a21b27c99c30cf79953c0ab9934a04798d9bf8f9839833b9803ad2397e46b729777ee279751209c9742cf4596c7b11c94eab2f1949dfa049497b523947d41959437c42e940c21eb93f3890293e5cacc93a73dec9397e7e692d1b60792ab573e92aa9ff091163d7f90b9ee58
  | 6, 7 => 0xce53284dce03fc00cc996b3dcc7b2f50cbc215ddcacb884ecac6bd7cca851c93c8936551c8237ad0c81bed6bc6e050b9c4d481f0c4578cfac41e0110c2875377c24172c3c13f5fa8c0f05dcfc0400141bff033e2bedf0b38be704d7cbe2e968ebdfab18abdd5c1bebd298e7abc6e1257bb041212ba0c8d53b99fe2dab90c4072b902e400b8fc9f1fb8e5d0ffb859adfab80c2612b78a2e03b68d2ad2b5d7826cb5a5343bb576fedbb544501eb4b851aab48ab9beb4641286b19b825bb114b13bb0a87178b0182b08afd878e6aeb7e459ae797afcae5df544ad9c6a9cad70c859ad28f7d0aceea840ac31fef0abecbf7babda2c4eab74b95fab528874aa2375c8
  | 6, 8 => 0xee3a518bedcfabeeed71d980ed0f088dec97def9ec6374a6ebbe2d8deb6bc28ceb62d92fea4b3515ea3e18dfea12769ce9d17d21e9396bece8c776cde8ac258ee6fbd3cae68f9407e5bf9b75e5be9486e5018e15e4609d8be3e925a5e372282ae343f534e22bf34ae2028ecfe1d4662fe07c2f00dfacc775de5cff0edce1e5c4dc7231bedbf48e0fdae6f68bd9b55df6d9aabe36d9257210d8f8f58dd8daf454d8c8fc82d80a99ced6fb3d20d6c0ed90d6006c57d5bfbef1d5bf04cbd5ae6c86d4f5b12cd46f1d98d46006e1d43e54ddd434649ed3f53e0cd2de64f8d266ed12d227973ad1726c75d16d8957d038be92cfb792cccf5ead97ce7dfcdbce773a63
  | 6, 9 => 0xffc3dbb5fdf125b3fcfec1c4fcc9e163fb616afbfaeeff82faea4f08fa54366efa3eaf89f9e1699ef9a148e0f995537ff8f76949f8acbc38f87abc60f7ee8d9df7c3d5bdf7613294f65d88abf628d736f5d75671f57ca652f4c62dc7f41c7cc8f415b91df34b630ff2eb576ff2a9fcc7f2489873f21ab4baf2037ee4f1bf2beff0222ddbf0208ec1efc5966bef72ad09ee5ab121
  | 7, 0 => 0x17a4236c17a1f13e1738daf8170f767d16e7b7d816e14ddd168af4f2166a244915d4b86b153e07dc14f531af13f1640f13b177b81369e6bc134521c51321a9e812f51a5f1217437211eecd72117f196c10fcc8f510e4e499105ac2b10ff3de390fc4410b0ec245a40eb7a5e40d71b62c0d17817c0c8922330c4f20390c0824ce0bcdd53e0b6936a60b0d54050af9f5870acbec790ac4f69d0aac75c00a4e74500a0298da0988bf1b094b3c8b08afc44407a2495a0773d4c007347ee806b42b14067f5423067a7105061fb8ab05869eec04f49b0504e3bc31039247470387a34603600ffb0310e3ae02d9df5d021ee52701dcdf1e01a652eb018816fe000d6ce3
  | 7, 1 => 0x2d86745c2d2f91f12d2e4a942d14ae402cfb754b2cd0bd6b2cb21cd32bd021f42aff0b952ae43e1f2aca48162a2aee432a293a5429dfb23329ddf47c295985012922a0cb28c06b422886b57727558021273ec9592710669226fcb28626cc139d26b29ed026822080252d766f24d27e1924c58d232451863623f6d6f523861702236798cf2347393922c9ae99227ec12e21a4c6a72157352b2134718f2078aa3a206fc0dd20481c3e1f0e855a1e8b06b41e46539a1dd45e7b1db90d3c1cf3c9b21cbd9cbf1c6243191c08bb781bf850461bad3ef91b2fe4401acc83231a0e75c319ffefbb19fd65bc1957dee2194b96d818f60d53187f0fd818158fd217d56ab3
  | 7, 2 => 0x477db1644724e11a46e3ab2a46dc8edc44d0f1d544a96833442076d743232af7429dd84341e3804641948ec941505935414fd26440cc892540ac192c409d7dcd3ec9ff3d3e96e6d33da001573d5af74f3d4cadd03d3f1d3a3d09e18e3c56dbfb3adbbd943ac0c31d3ac0774b3a2b277d39bc61df39964f77395a1bab391f1e0a38c101ec3868ecf23814038e3793ef7d36342db2362ad757362a74d5352c52cc34d0c363349a00bd34142b0d32fe0d6132d1b51e3236c60431dc33ce316d78ef30ab8282306e52a93054f2702ffbe7302ff736b62f6df2182f611e1c2f3506e32e9650292e7e98402e6aade62e3caebe2de47bac2dc903e72db9a3e62d87a40e
  | 7, 3 => 0x602770885f9d5ea25f9168905ec01ea55ead15f75e214bdb5e08f0c15dfa8f735cb7c2985c99c15f5c401e005bfd6a9b5bbf867e5a9917ae5a4097f9596d39915892feb058416a4957d3cd1357a782d25791b18e578be93657669825575927f65758b9ac574ce41757369f1a56abb0be56771c265653c1425628e97c561c81575547902354a74545549a5ada542db1e352ce4e6352a198ba51012a15508be41250853a304f7bf0b64eb8befc4e61788c4dc91c454d40f4b54d197e894ced81cd4ceb9f734ccf31274c992ab54b770bf74b30f50c4b1788cc4a08b7af496ca2e7492a771f485bc0f148569913484f5e0147ee5fd847eb00fe47d5f001478b528c
  | 7, 4 => 0x7bbe3b2b7b7c92507b538db47a640cda7a363bd778dcce987884fad277caa2d576aa247a7699c99175f68bff74ea242c74cb2b4373f37a0b73bf068673a08f137333d05f7327809a72b5bd0c7284748671e1aada71c16d2770f7266a70c243e97018eb566faee6616f469fd36f17c5df6eccfa2c6e0f18716dfb261d6dfa406c6d9086186b106a036acc0aee6ab77dba6a9f24856a81234c69e7b8556909a21a68b8d7ad689c448d688464286870bbe6685d126d67f264f667da00a067d463bd67549b7e6702c23f66486a42653a163665189be264a7dbef63c1fca06293ca546255e3ba61f8c03661e6531c61dd5a7361b197cc61914873618e63a060dd09d4
  | 7, 5 => 0x98237d9996cec7eb96a29ead96333bf89616061695e34c0d94ad951b929c4b019220170d921fa29c90175f128fe52cd38f7e4a658eeae1328e4ca2518e244ec88dd8f0db8dbaefa28dae2fb88d8ea5618d0058b08c3eea9c8b4777d88a9d98418a8e67d48a5f6aff8a05e07688c8994f889ab849889367f88882d7e48868645686f8b45086bcd8c8869fd634866c5cbf860c308285b6d0dd8544de238543fbe38491866783d1ce0c83bf9d3083281744830adab883060b2e82fb0902820dbd0381f3eaf581b94a2d8005cda17ffb2ecc7f1f214d7f19d5737e8e7e697e6e72bd7e04413e7dbfefbc7d6015eb7cb636547cadb4a97c0c6cce7bf69b8a7bcc3080
  | 7, 6 => 0xb8ed2dbdb5fdeaf7b5ecf030b55e1826b537be74b49cc3fab47c490eb26cfd99b265ad48b1882407b114b13baf89162daf67e94eaf4ca1cbae81442eae674dd7adf4e5b2add76497ace7c1e0accd4e52acb606dbab60e860ab21c2c4aa638de2a9fd1c16a9a62915a981bd41a962219ca8fbc58da824872ca7cb52bda76af52aa69e49f0a5c3b84da5211121a509a7d6a4b1bb1aa29cc239a1f2c33aa11dee6ba11b2050a0b32d7da06c0ee19fbc48a09f0c75559e471ae39de6b8089dc1232f9d1ff5839c90b05f9c56b9d69c50dfdd9c350c709bf490b69b63a7929b1fcf319b0f0e769a44c11b99cf057898c947bf98836e8e9834e83e982f15c69823f082
  | 7, 7 => 0xdc6447f8dbd89c4adbb6610adb0a4824daf0ca65dae6f68bda7ab6c8d9aabe36d989d108d87124e0d84bc04cd7d44866d7d40d9bd70510fad6f00f0ed5799b37d52f47c9d4248c6fd4006f60d40058b7d30371c7d1efb56bd1143887d106f1c0d0add52ad07bbeaccf665d0acde6a73dcd1094d1cccbef78ccc61715cc84d5d5c9f79a9fc9aae1b2c9a49cd1c9998f47c92321b5c6f0322ec623252dc5c6d606c5a1fadcc55d8f36c54d4b5cc4e6ecd8c4dc58fec42bbaacc428939ec427d01bc3c3aa60c39ba796c2d12cbdc1388d55c031dfcebe81dad8be7fda6bbe72d990be703f54be69fa73bd285654bce8588abc2b4896bbb7ed4ebacb737ab9a1b6a0
  | 7, 8 => 0xffd86ffcff920441fd28d519fc393262fbd4b904f9e1699ef989d81cf7fd591df74e5a71f5fd457df5aae55af5945b2df54ce8eff4fd1b90f33b7e3cf2367628f2260af6f17afa05ef4c8dbceeacca88ee29d24aee0fcbaeee0986cdedb25976ed6695a8ed190dc0ec97def9ec9715b1eab21be9ea83e689ea5137cce9c27932e997a16ce8b15088e800dbdee79c69d3e6a86a09e64057a7e62198e9e5f28a5fe4e56094e4e54875e3c4cc07e36adcf2e235df7ee1fb8feee1baceafe15c7353e13ee69ee0f9a729e0e713fce05f7022df305d76de3657d6dd623998dd2a57c9dca82bb5
  | 8, 0 => 0x60dd09a25f3622025eeadc2a5e6c460d5d939d255ca3fa6e5c099a345bbf867e5b3fbe3f5903bea35892feb0516f2ac7510537f45084e4204d585c524cb10b1a4b97dca04b770bf74a4aef8a48be5f6647242b204609b0a33ec776ff3bc112c238948af436e9c6cc365b6783353b7bf634973bed3282099431461a102ec6e0552eb601812d453e6c2d0a40cb2cac24ad2ab7cd082732f2a42459756a22fa3ec522bf412421cf9e6d21a4c6a7209d3f941ecf60e01d0dc38c1cee2ceb1ca951811b4d3f551aff720d16695b0110e583f810172fd20ff3de390eb7a5e40ce130140b8d13ff0a8682e50931741d08e0547006fc9d1905babcd80588a65a003a42fa
  | 8, 1 => 0xb2551d34b1c31e02b119547cb0d37b4bad91e280acd8507eabb70c28a9d812f1a840b80da6ce54d5a6887ba4a5cf2b97a525d304a07c69ca9dc5bf5b9d914bd69ce6e84e9c0fa9ed9762cb6896be7f7a949e503e93b9fda591c4aa4691ac45f091a6a90d8e7a213f8cb46a808c737fd38c6e914f8c660fa48c4386c88bb8986c8b8403d48b60a8f0893a999187db3611860e11c381f8872181a612638179c8228024707a7e798a957d68a89f7cf7e8ac7a577f8077aabff177133a0576a1767775d970d372ace9057259957e724c04e87216c93c6fcd5ef96ea337256ca0d72b6c701d936bb5c59667de9ccc671ef32066e91b7c62f1635a623b324261e648de
  | 8, 2 => 0xfa6a76e4f938a25af37d2702f376e221f1f54038f1383044eeae9e4eedfa156beb0ad2a5e98930bce62198e9e3743585e1f4a98ede6f094adc77dcd8d7a9a9e7d62807fed4195d03d3540291d2ce0addd22cdd31d19d980dd0708f40d01bf624cf51a8c9cedbed26cd90563ccaf033bbc52446c0c4f21481c29b8d0fc255b3dec14bd24abd8fbf92b9e9a462b812f2dcb700d2a3b26cfd99
  | 9, 0 => 0xf7629b8ceef68c10e76204e2e5e062f9e1e5382cdb956352d5895178c6b92d9ec17b78fdb686afd0b640d69fa17d05419c2bdace91b0e21c8591cbce8265440056dc861b32b299c0
  | 10, 0 => 0xeb4dbe4d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a03333333333333333ffffececffccecccffffa0a0ffffa0a0ffffffff00000000ff000000ff000000cccccccccccccccc00335f7f00335f7f
  | 0, 1 => 0xffcca080ffcca080ff000000ff00ff0000005f5f00005f5f00000000ffffffffff00ff00ff00ff0000005f5fffffa0a0ffff0000ffff0000ff00ff0000ff00ff
  | 0, 2 => 0xffff0000cccc00000000ffff00000000ffff5f5fffff0000ffff00000000ffffff00ff0000330033ffffa0a0ffcca080ffffececffffececffffa0a000005f5f
  | 0, 3 => 0xff00ff0000000000ccccccccffffffffffccffccffccffccff00ff13ff00ff13a0a0a0a0b3b3a0a0ffff0033ffff0033ffffffffff00ff00ffff0000ffffffff
  | 0, 4 => 0xffffa0b3a0b3a0b3a0b30000ffff0000ffffffffffffccccccccffffecec00000000ffffececccccccccf0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa
  | 0, 5 => 0xff00ff00ff00a000aabba0b0aabba0b00000ffff0000a0a0ff00ec00ff00ec000000ffff0000ccccff00ff5fff00ff0000ff00ff00ff00ffffff000000000000
  | 0, 6 => 0xff00ffcccc8080ffffa0a000ff000000ff00ffa0a0a0b3a0a0a0b30033333300333333ff00a000ff00a000ffffffffffffa0a0ffffa0a000000000
  | 0, 7 => 0x33330000333300005f4c00005f4c0000000000330033ffcccccc00000000ffffa0a0a0a0a0a0ffffa0a0cccc8080cccccccccccc808000005f5fffffffff
  | 0, 8 => 0xffff0000ffff5f5fff00ff5fff00ff5fffff0000ffcc000000ff00a000ff00a0ff00ff00ff00ff5fff00ff00ffffffff00000000ffccffcc00003333ffffffff
  | 0, 9 => 0xffffa0a0ececa0a0a0a0a0a0ffffa0a0ffff0000ffff0033ffffcccc0000000000000000333333335f5f5f5f00005f5f00000f0ffffff0f000ff00ff00ff00a0
  | 0, 10 => 0x131333333333ffffffffffff000000000000ffff00003333333300330033ffffa0b3ffffa0b3ffffa0a0ff00a000ff00ffffff00ff00ccccccccffccffcc
  | 0, 11 => 0xfffff0f000000f0f0000333333333333ff005f5fff005f5f00005f5f13135f5f0033003300330033ffffcccccccccccc00005f5f5f5f5f5f0000ffff0000ffcc
  | 0, 12 => 0xffffffa0ff00ff00ffffff00ffffff0000000000ffffa0a0ececa0a0ffffa0a0ff00a000ff00ff0000000000ff00ff000000000000005f5fffff5f5f00005f5f
  | 0, 13 => 0xffff0000ffff3333ff000000ffffffffccccccccccccdfdfffffffffffcccccc3333333333332020a0b3a0b3a0a0a0a0ff00ffffff00ffcc00ff00ec00ff00ec
  | 0, 14 => 0xccccccccccffccffffcc0000ffff0000ffff0033ffff0000a0a0b3b3a0a0a0a00000ffcc0000ffcccc00cc00ff00ff00ffffffff00005f5f00005f5f00000000
  | 0, 15 => 0xffffa0a0ffffffffff00cc00ff00ff00a0a0a0a0a0b3a0b3ffff0000ffff00ffffffffffffccffccffffccccffffccccffa0a0a0ffa0a0a0ff00ff33ff00ff00
  | 1, 0 => 0xcccc0000ffff0000fffff0f3fffff0f3fffff0f0f0f0f0f0ffffaaaaffccaa88ff00f000ff00f00000000f0f00000f0fccccdfdfccccdfdfffcc0000ffcc0000
  | 1, 1 => 0x555500005555ffccffcc00000000ffffaaaaffffaaaa00ff00fc00ff00fcfffff0f0fffff0f0aaaaaaaaaaaaafaf0000000000ffffffcccc8888ffffaaaa
  | 1, 2 => 0xccccffffccccccccff00ff0fff00ff0ffffff0f0fcfcf0f0aaaabbbbaaaaaaaaffffffff00330033ff00fc00ff00fc00aaaaababaaaaababf0f3f0f3f0f3f0f3
  | 1, 3 => 0xffffccccffffffffff00ff55ff00ff55ffffffffffffececcccccccccccc8888ffffffffffffccccaaaaafafaaaaafafff00ff00ff00aa00ffffffa0ffffffa0
  | 1, 4 => 0x33003333333333ffffffccffffffccaaaaaabbaaaaaabbffffaaaaaaaaaaaaf0f0f5f5f5f5f5f5ff00ff00ff00f000fffffffffffff0f0fffff0f000000000
  | 1, 5 => 0xccccccccccccc0c0ffff0000ffff0f0f000055440000554400ff00ff00ff00aaffffaabbffffaabbff00aa00ff00aa00aaaaafafaaaaaaaaffccccccffcccccc
  | 1, 6 => 0xccffccffccccccccfcfcf0f0fffff0f0ffffffecffffffecaabbaabbaaaaaaaa00005555555555550000005f0000005fffffffff0000333300000f0fffffffff
  | 1, 7 => 0xf0f0f0f0f0fffffffccff00ff00ff00ff33ff00ff33ffffffccffff0000ff00ff0fff00ff0000330033fffffffffff0f0f0fff0f0f0ff00ff00ff00ffff
  | 1, 8 => 0xff00ff00000000ffffffcc00000000fffff0f0ffffffff00000000fffff0f0ff00ff00ff00ff0ffffff0f0ccccc0c0ffff5555ffff0000ffffffffffffffcc
  | 1, 9 => 0xffccaa88ffccaa88ccccccccffffcccc0000003300000033f0f0f5f5f0f0f5f5ff00ff03ff00ff03ffffffffffffff003333333333332222aaaaaaaaffffaaaa
  | 1, 10 => 0xccccccccccccffff003300330000000000ff00f000ff00f0f0f0f0f0f0f3f0f3ffffffffffffaaaaffffaaaa00000000f0f0f0f5f0f0f0f500ff00ff00cc00cc
  | 1, 11 => 0xffffffff00000f0f00000f0f00000000ff00ff00cc00cc0055555555000055550000ffff0000aaaaff00ff55ff00ff0000000000000000ffffccffcccccccccc
  | 1, 12 => 0xff00aa00ff00aa0000333300000000ffffff00ffffffffff00ee00ff00ee00ff00aa00ff00ff00ffffccccff00cc000033557700335577ccccccccccccdddd
  | 1, 13 => 0xffffececececececaabbaabbaabbaabb0000000000000f0fffffffffff000000ffffffffffffffa0ffccffccfffffffff0f0f5f5f0f0f0f000000000ffffcccc
  | 1, 14 => 0xffffeeeeffffeeeefffffcfcfffffcfcffccffccffcc0000ffffffa00000000000000000000033330000131300001313ff00ff00ff33ff330000000033330000
  | 1, 15 => 0xffffffeeffffffeeffffffff00005555ffffeeeeeeeeeeeeffccf0c0ffccf0c0ffffffffffffffaaffffffaaffffffaafffffff000000000fffffffffffffcfc
  | 2, 0 => 0x5555ffffffff0000555500000000cccccfcfcccccfcf0000000f0000000fffffaaaacccc8888ffffaaaaff00aa00ffffeeee00000000fffffff0ff00ff00
  | 2, 1 => 0xffffeeeecccccccc0000030300000303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa02c0e0640484c020740184804014018101c064018441e024020380c0c4080241601407808020c401838020d4070041a0c40482c020a4048200e06401814080240180802004
  | 5, 0, 0 => 0x202c040606280c160113095448230202416a0311024160d50a02c42200328243a1f0f01d4061d010041aa0302024380150182416010da86816010383143203020080ca00048200207401860160106a8102e0b008314080b0085818a030205416015
  | 5, 0, 1 => 0x482c023606280c120e0381941201038d418a041402c3c0150182416011a2824160719831406220202c4aa09190041a0c5188c0122f00a80c120b008b940604058045aa04048b0020c501810160115a80c122a0083540809030a418a280581c0c275
  | 5, 0, 2 => 0x483c16010628103a0200831448091e02c0ea030202c0c1651d8241606062810300b0083146230058044aa040c004520c501844740905a824160113031462300482c72a030d02c020750181016010b280c12080081d462090580470a09040040e375
  | 5, 0, 3 => 0x182402071aa80c080900921406042382c02a030203c04015018a08c0106a82410211001948a0b0081c18a0304804880d502060160606280c080921805412420081c82a240482c0e4050185c16071fa80c120b008f9444040482c18a090f8040e3d5
  | 5, 0, 4 => 0x1810a2010b282484500383149e090580418a09059380c0c501868040103a80c22090782d4064d058040ea03088103a02526024160725a890500b0083540609058046ca0302024643950482c024a06280c1232030354120b0088092a07030a44a0c5
  | 5, 0, 5 => 0x1810122a00a80c081805819406040482caea0311010120b52b050160103a80c4404048a5406220202c04a180581c0c5550482c0e540628243e07030dd406220205c16a0302060160151402c020d06280ca60905805406040c00452a030214804015
  | 5, 0, 6 => 0x1824164e0328101232030314484c0202416a0302008025b50182416012528c46009008a540609178041aa311802c040152d02416070628601601270314120b0096418a03058040e585020240244062800080e008310a2010389418a09230041a0c5
  | 5, 0, 7 => 0xc1e0200a00c500b030354280b0081c4ea030482c720d518024160130a80cc00b00835462300482c0ca0309024160150482c3c0720a97c120b0088140604048bc72a0302008023750482c0e5e06280c165d008354060905804b8a0304908a0075
  | 5, 0, 8 => 0x1860160127281030320083143203010041aa030202c7225512044082805a86412080081d406040480488a0905990020c5018248c0106a81012630083140646010041aa030e83c04015020601c0106280c080e008314124203818c4a03020a016395
  | 5, 0, 9 => 0x19a4020712a824022906831416020083418a0302068160150182416062ca80c0809009a14063a048c802a04048bc020c501854160106a80c08090311140651038184aa03049180c0d50199c080200a998040703031406041411802a040c02c02655
  | 5, 0, 10 => 0x4874e4070629c4120b009c1408280581818a03021bc160150202cdc0106280c08180700540809058e418a0302024166d536024780b03a824160606831412510081c18a242602c0e25501810120b35a80c120b009a9462221802416a030482c0e5e5
  | 5, 0, 11 => 0x3b02c020706280cea0b0081d40617058041aa03298681601501888080919280c340b00899432040100418a04058184a0c5020248c01062800280b0081d0060905804e8a0302060640150482ca00706282c020739831406090599002a041802c02165
  | 5, 0, 12 => 0x3d80c080200a80c08600580540604048e452a03048b0020d50181016021ca9e82e0b0383140609030a41aa03058080c0d501810122f032824f20b03031406040597402a03049e0020750c02c020d06280c0a040482d406090580400a090f9dc02075
  | 5, 0, 13 => 0x484c42011029fc120b009954120e0381818a041402c024b501824d20103a810601805805406040491802a03058040e735018108c0200a80c1251038194127e0081c18a030a02c0207501810166e00a80c120b009f546230048c802a03021f016015
  | 5, 0, 14 => 0x30081c6a25501a00160113280cec0b0081d40604049180ca24260240e295
  | 6, 0, 0 => 0x1012011483140028058040e275000101602008314120b0f81c0c0c60c80c8a0b0081d8b409058040e0c601a18340b0088190a09058800c0c63880c080905805806840482c420161880c08091900580609418800c82601810120b40805800242602416075018240401038dd80609058040e406
  | 6, 0, 1 => 0x1824f02100881832094702c02076020243a0b008319168d0c02c020c60000cf4170581d4121f109dc022063b02c42011003181601038941827601a2c1201102318ac031402c0e06601a2c120b00a2980609058040e8960482c4201440318067505884022060182416014381d80003049e416065
  | 6, 0, 2 => 0x1200c22040482d8ac030581c0c256018248401038a583009070040e0c601824162100a5180609070040e0c64980c120b0081d8068b0482c0c8f6468244206148319160949004400c601a2c120b00a458068d0482d200163d824160103831832030581c0c2561222c9809058818120b108191e0c6
  | 6, 0, 3 => 0x12024160103955806040483c160164e80c0809058058068d0588538256018243c01038a593609058040e0c601a2c128300a698060404a381601601825322100a3d806092102c0207601a600809058198f41705884400c600010120b030314060b4b8040e25601a2c12960088192a0905804400c6
  | 6, 0, 4 => 0x18501621008818121d210040e0c650a801201100a591a094f084020c64f82416010383180622020c0120b60c8240207148318068b04a58400661200c0809008a5848030202c0401601824029a14a098068b04a78028f61200c0817058058120b009c80e0c6018440809190058129e108051e0c6
  | 6, 0, 5 => 0x53024160103831806090588402a5601868120b0081d8ac09058040e0c60184408090e82d84803260241607601a90120b518058068b04a88400660182416070318983209058040e0c601a2d1a094f0058060928884400662b024020714831806092102c0e06601968120b039798127e10804400c6
  | 6, 0, 6 => 0x2060120b0083180609058040ea763d02c020712831800030d02c02075048743e01038318067a0482c0e5b60000c0817058054060429024160164d930120b0081d800030202c02165000ec120b008314d8030482c0207601824d221008818060404804520c6018a016010389d8060405808020c6
  | 6, 0, 7 => 0x1a34122100ab18ac090581c0c0c600010300b008314484c048844029601aac120b10805942a00482c4006601824162100a218061a0e82c020760482c0e0606155832090581c0c0c6188106009058058068d04aa8429c6048384220030318068b0482c02a9600025500b038314060905a680c826
  | 6, 0, 8 => 0xd02c4201100318000904084022051880c08091780581601038942c0c63d80c1201038a58068b4682416af601a2d1a180580580080058040e0c501824420614a3d80621008806a25601a2d5c0b00881806090588402ad6048044029410318060b0081c4a2761200c120b038fd8480b0081c4a0c6
  | 6, 0, 9 => 0xc0809160054061804838020760000c0809030a5536030b82c020760000c080b010194068b0d02c022064582506200303180609058040e5e62b130120b0081d806041402c020d601810120b03031962030482c0207601930121d0581d83a80058040e0c64682416214e031942090580440b06
  | 6, 0, 10 => 0x1a2c12a25788180003048c8020d501ad40809058058064c020241601601824162100ad18061a05a40022060182416a300acd812280581c0c0c601810120b00ac980001038a44a0c5019bc120b0081d862030482c020d6048743e210f08193603048040e2960482cdc01038318120b0f8040e4b6
  | 6, 0, 11 => 0x241601270314ac03058040e1663d864121f0081d8480304aa0160763f810120b008318061a058040e5b6018243a0b038fd8060b0081c4a2b60e82c0207128318500b108800c2760482d6c0110031800030482c0e3351200c760905805806094f084028f61880c0828058058068e4002c02076
  | 6, 0, 12 => 0x2c0e0612831462030202c0225601810120b008fd8060905adc0207604ae41620030318300b0081c1855601810124600835806040482c025b601825700b0081d8620302024163960c824040103831806090e90802076018256e01038a58069f0482c020762b00c2e0b0081d8120b038184a0c6
  | 6, 0, 13 => 0x488402201a8318120b280040e0c60482c02070609d84809058780e0c601a2c12bb0088180018058040e55501825500b03831800090f8040e37501a381601038958067a0482c0e4b62b0601601038318120b10880660c601824160103ae9806094f0840c8f6018ec120b00831942a00482d5e206
  | 6, 0, 14 => 0x1a00160103831980030482c020761200c0207148958ac030481c0c296018241c21100198120b008817e0c601af8120b0081d80604180246401601844120b00835806040c024160160000c120b00899406040c02c020c601810120b008dd832030481c0c296018257a0b0081d806bc0482c02076
  | 6, 0, 15 => 0x1b081283008818068d04885382960182416770081d80611020a0160160182416970081d848032282c0207601b04162100a3d9160b100184a0c60000c0818058054060905885388f601824102100881806090e82c02266048204201100dd8120b0f0040e6264582416014d031806090581c0c556
  | 6, 1, 0 => 0x1a34120b10b258120b10b200c0c60000c120f05805536561402c020760482c3e1e0081d80601038a44a0c60000c081d010054068d6082c420160c80c120103b1d8067c0482c0207601868162100881806c60482c020763d80c12020081d98a090580440c460000c7609058194068b04b0c02206
  | 6, 1, 1 => 0x50a811a090580581201038a58e0c60182c0e061285980609210040e37602024840b00831806110202c0225601824166e0081d8300b0081c4a0c6018248c0b00835806090e83c1601604874161e0383199409058040e0c60000c44040482d4ac041802416016020241601068318120b03818520c6
  | 6, 1, 2 => 0x19143a0b0081d806094b005348260482c02076383184803278241601601824160103b35832030482c020d60487c4201100f58060955330028f602024161e00831862040482c020c601a2c12cb0088180809058041865601824160127031848091e02c42206018243e010396d800032282c02075
  | 6, 1, 3 => 0x49084201101058060b038184a0c60000c120b009394f4090081c520c62b00c120b0083580004048c8020c512024162110101806040482c024b604a381601038318068005a40022060182416011316d8067f02024160160185c1621100fd812cf05884020c60482d9c010383180609058041a706
  | 6, 1, 4 => 0x182402071489d8068d0482da201601a0016010396d848090081c520c62282c42011003180618058040e556048a016010392d8120b660051e0c601824020714b41806090f8040e37601825500b038cd8066702024160160000c0e06148954005a0482c0e0c5018ec120b009658cc090581c0c0c6
  | 6, 1, 5 => 0x1a2c12014d0a584220030a44a0c60482c02070b0318000327824160150182d20011009591a0905805040c6018244201100d5848033d010120b60182416010389d848030482c3c07669b481621008958ac030c02c020760193016010389580609058040ed06000c4600905805542a004a8802206
  | 6, 1, 6 => 0x1810160200835806090581c0c27601824160103b598060900881aa826018680421008818067a2d0241607601934162100881822040482c020c60182c02072d89580009210040e6252602416211012d800031402c020d50182416d40088183203048080e0660490802070618981217058040e0c6
  | 6, 1, 7 => 0x1824160103b6580609058040e2b601a2c120b4d0198060b0081c4a37604b601601038318120b0f0040e5560482c040703031848032d02416076018241620032fd8060905b5c020760182416216401984803020246401604874020714831806510081c4a166049084250100318060404804520d6
  | 6, 1, 8 => 0x18101232008318f6033d02416076001980401038314000903818520c50c02c4220031558620302024022961880c080b01005806300482c020d669b4812aa108058120b10880a80c601a34162100b6d8121f108800c37601810124205805806096d084028f601860160103895806090e82c3c076
  | 6, 1, 9 => 0xc120b0096540609540f0160766500c120b038198060905b380207626024160103831806040482c0238601810120b030358120b10805b80c60000c0809009114065a0482c0e0c601810120b0f00580003288040e2550000c12460083540609470040e29601810120b009958ac140588402206
  | 6, 1, 10 => 0x1880c0809058198a221008804a0c62b010120b008318840b0081c4a0c6018240e0614b1d8f6240487c0207601824162100b858068d0482c42e060c810120b008319be090580440de60482d2001100318ac28058040e2763d80c12dd0081d8620318024160160000cb4090581d412280587802076
  | 6, 1, 11 => 0x900828058054b40905884400c63880c120b008358161e0081c4a0c60000c0809190194120b0081c7e0c60482c02070610580618058040e27601824168100835806040482c0261646825c621008318120b0081cb60c60182416070331d8060b108044058601b88120b0081d806041802c02256
  | 6, 1, 12 => 0x46824420173831806980482c020d60482c0207060dd8480333008020760002416010683140609058040ee66018440809008a5806110202c040160c0240207148319ca09058040e0c60196898090581d81201038a4183760182c02071292d8060972084028f60000c120b0397940609210040e626
  | 6, 1, 13 => 0x19980401038318060903818520c60482c421e101058120b0081c18e861200cf40b038958121d010040e0c60482c42202f0318f60302024160160c890121f0081d806090581c0c1663d8243a1f0081d8060921084a02060c824840103831800041402c020c5001ec121f0081d43009058040e0c6
  | 6, 1, 14 => 0x18241601038f58060404918160160482dba01038318064c048040e2960c8243e010383180004058044a0c501a34129e660059d809058040e0c67580c0809058059360302024160160c024160703031812a8058040e0c60184408091600584804180241601604ba81601038318060905ba4028f6
  | 6, 1, 15 => 0x18243a0103b1d806090081c523f60190816010389580609058780e4b604a0c0220410318d80304aa01607601810120b009c180003330080e0651200c120b00835940090580440ed62b090500b0081d81242108800c62600024165003831408300482c020c60a02c42011009d8067a0482c020d6
  | 6, 2, 0 => 0x1824a20103859806ef1d824160160000c12011483540609058040e3360000c1602008354060905a4002ee6018241601068318ac28058040e0c60182c3c0103895800190487c0e0650182416010390580003020245e01500024f20b008314062302024160161200c082805805832090408402206
  | 6, 2, 1 => 0x482c028703831806090e82c020d601860120b0081d8320b0081c4a0c6018241601038dd80651108800c2561200c080b008958ac03020241606601810500b008318487a0482c0e0c6018601201038a5806e50482c020763d80c121f0081d8cc02108800c0c6018240207148dd832030202416066
  | 6, 2, 2 => 0x1860120b038198068d048840ce76018241607030dd80003020241639512024160103989800030482c0c0d500158500b03819406097502c020760181016011283180609058040ee863d80d000b0081d8000304944020754c010120b008318066910804402560c80c12420081d8ac0b0081c4a0c6
  | 6, 2, 3 => 0x48780207148319168d0482c0c0c6000241c01038314125110804400c6049081601038318484c058844025601824160103bc18f4090e82c0e0c6121e898090581d80003020a016065018106009008a5806041802c040161200c12790580580609059400e0c60c8243e01038dd812420081c520c6
  | 6, 2, 4 => 0x1810120b00bc9800030202c0c25501824f20b008319d8030482c0e066018880809058058f4040482c020c601810740905805806097882c020760000c0809230054061d058040e7360182402071492d8d8091e02c422063d80c8a0b0081d8f603058040e2564582544011003180003058040e735
  | 6, 2, 5 => 0x1824780b0081d848033d05c160763d8251c0b0081d8060418024160660482c425010031806040482c0227605884022039831848040482c020c60490816070303180609058040ef360182404010396d93603058040e2560181012320083580019018100401504874427210031832030487c0e066
  | 6, 2, 6 => 0x6097a82c020761200cf409038a580014058840220501bd00809058058120b0381818626
  | 7, 0, 0 => 0x64121f108800cc030482c420110105c068b468241601063800068b0482c028f6002341221008a418cf645824160110031c068b0482c022025b8003203058040e256018243a21008818ee03048840220148fdc000905884028f06334c068d04aa84201700090067a0482c0ec032102c420110095c0609058843c2025ba2c120b0f004400c7
  | 7, 0, 1 => 0x1b94120b1080440efa46824162100831cf6030487c420110380d16094180440827018244201100a46eed346824162100831c06f94582416011038000698020241601601824a221008802cef801a2c120b00881c060905884022019b80000040482c020c501bdd1a095508402e561402c420110031c060b10878022012b800ac03058040e256
  | 7, 0, 2 => 0x1a2dee8d0482c02e2401824161f0081dcac0b108044025063824162100a1c400c701824840b0081c18e2401a14120b00881c06090588402ee2db80c300905884022071200d167a0482c40e1905884022012831c06090588402201bbb4c068b4682416017121e8120b1088018e8d04874162100831c000346825542103300c30091080440297
  | 7, 0, 3 => 0x2b00c120b0081c4ee0001a2d1a0905819806090588402207439ec06800588402207019e8120b108051ee0001824a221008818060905878020706380006092102c020765080c120b0088104e00019e8121d0581d8008d0482c420606300d1a096782c4201701824160103830c4e1901824842100881c06094f02c420147b800068b04a5802206
  | 7, 0, 4 => 0xcf4040482c02c030482c3e0103831c06180482c42200338000609058780207601a2c120b00881dae0342824160110031c06090588440061bb890120b108044062701a2c120b00881bce034682416cc00a3ddf60346824162100b80d1a094f02c4201700158500b108800cc0304ba8162100881c068d6902c420112b80d1a094702c42017
  | 7, 0, 5 => 0xc162100880e6c0910878022014831c002401810120b00b000120e10804400c60490816210088018e000182416014d2099be030482c02204139e8121d05884400c7121e898090588440e5645a80120b00881c480346824420114bb4c068d04a64420170182416212808018e190487c4201100ddc1242108044029063890060905884028f7
  | 7, 0, 6 => 0x7600c120b108800ce0001824420114a3d80024048a0160103b00c12f1058840220701824162100a3c18e030e82c4201101cdd941901824160103b80c122100880524b700158120b0081c18c0001825f80b008818f6032282c42011039ec060b10804402570028540090580440c0345824840b00881c0009058040e0c2ab0003209058040e0c6
  | 7, 0, 7 => 0x46860120b1080418e2401a54120b00881c00032d024160103b00006040482c020c601824042100880b6e9b0182c420110095c000342824162003326c067a0482c0207701bf548090588402e19018243e2110019c06f645824022014b80c121d7e02c02207651580609058040ee0345824161e00881cf62401824160103b80d1a0910804520c7
  | 7, 0, 8 => 0x6980d1a091080452e0905884400606189c06090e82c420147b80c123c05884022071200cf4170588440e0346b4812aa10805cf6094702c420110380df40905884028f70000006040480452aa101a2c160110095c000001810160200a801160941804400c60000c120b0f81c0cc2446b48120b10805c124205884400606380c120b1080440f37
  | 7, 0, 9 => 0xc120b108191ec5a0482c420110031d1ad20482c4201063864067a0482c020770009098090588440c0001810121d05805806090108402201bb80c120b108044040701825ea0b1080440e5645824160110031c06f70482c420147b890067a048844029700024500b0081c18cfe01a34120b10805d362401824160103b865160905804400c7
  | 7, 0, 10 => 0x58840220128304ee000000c0809058194322401824160103b958062805884400670002416010389418c7b018243a0b0081dc06a63d024160103b80c120b10804408970000d1a091081852c0345a35a40905805cac033d024160103ba8516a00482c02207000a01621008804ec003d80c120b0081d8068d0482c4206063824161f108800c0c7
  | 7, 0, 11 => 0x3d80d16090580440e1804838420110031c0609070840220063a4c060905884022073d82416210088018e190182c422003095c000304a78420147b064128e05884022070000016010389418a0004ae41601100318009b01824160103b00df48d0482c4206701bfd1a090588402e561200c120b0081dda60346824162103380c988d0482c42017
  | 7, 0, 12 => 0x1200c1228058040ee9b0482c420110031c005601824020714b00c1242058840220700290120b1080418c5601824160103831c06a40482c420159b8003203048040e2965080d40090580440e030482c020706155c480345825060110380c16214b8044025701a80120b0088104e1901824160103831cac0305884400612b80c12421080440297
  | 7, 0, 13 => 0x4f82416210088018e1904884022014831c0000018ec120b00a95806090e82c020770000d4c09058040ec0345825060110031c320304874160103b8241621009c8400c70022c16011009418c9b01a2c120b00881c48090588402202ab80d1a0905884023f70000c120b0081caac8b0482c022041031c060910878022014b80d1a0905884025b7
  | 7, 0, 14 => 0xc82416210088018e038022c120b00881cac09108044029063800120b0081c520c600024162100b2018c0304908162110019c48030482c020712b800000304aa01607501a3430090588402e032d024162110179c06091402c0207063800067a058040e25601a98121d058040ee00018243a1f0081d8121d21084022006380d1a090588402377
  | 7, 0, 15 => 0x4d930120b1080440e0380a34120b10805c0003058040e250b31b006090588402207000000680058040ea031402c42011009dd4c0905884022006380d1ad2048840229700090060b0081c4ac002b00c120b038198061a0482c420110389006095c82c022072b02416210088018e2401930120b10881c060905884400631380032030482c0e066
  | 7, 1, 0 => 0xc80d1609058800ce000182c020712831806095c82c022006380c341d05884022070482c422003030aae190482c422003031da6034682416214e380012a805884400c60000c3a80058040ec030482c42011029dcf40b108044025063800068d0482c429c60182416010389418e00018681621008818121d0f884022006380cf40905884405b7
  | 7, 1, 1 => 0xea0016210088018e0346c0c120b10805c1621008804a160639ec060910804402971200d160b008804ae5601a2c120b10019c0080058840220063234124205884020c70000c12280581c0cc030588402201289dc0000018040e2912a80d1b020482c420171200c120b108807ee2405884022012831c00660482c0207063158120b108800c0c7
  | 7, 1, 2 => 0xc120b038184ac0345824022014a09d360304884022014b824166e10804400c70482c3e210088096e24018241601038a5c06180483842011038640609058040e3770000c3a0b0081c4ac9b0185c162100881c06090588402202f39589809058840220701a2c120b0088208eb101824162100881c068d69024162103380c98090e82c42207
  | 7, 1, 3 => 0x18243a0b108807ee03058840220128adc3a0b1080440250638000609058844033601824162100a3e0ce0347200162100881c00000182c0e0612a80006095c82c40066001e8120b0081c18c8b0482c022006311c060905c14022041380d160b008804a0c7000640609010040ec091402c422003031c002100880522506300cde090588402207
  | 7, 1, 4 => 0x1200ccc09058040ee0304ae0162100881c320901084022006380c121d21084022070182442b70088052e034f824162100881c068b46824160147b8241621100184a0c72b00c1621008802ce7b0c8243e2100881c00030482c020713b0004809058040e0c61200c12a80588440e030482c020714831c06090588402c806380c340b10804405b7
  | 7, 1, 5 => 0x1825500b1088018e000487c4201100dd8068e05884022012b800068b058800c256019e8120b1088096e560c02c420110031c068d0482c420183b80c120b1080440ba7459e8120b0088018e0001a2c120b00a698000b108800c2506300d1609058800c8270182416215b80440e000482c0401038318300b10804400c2ab80006090580440bf6
  | 7, 1, 6 => 0x1200c4201100a44ae56018244220030a5c000302024160106b00006090581c0c29601af8120b1080440e0333024160103831c068b0482c022013b891160905804400c70c80c12211001852e0304af4162100881c06bc0482c4201103824162128004400c70482c4201100304ee240482c421e10031c0000048040e29062800300b1080440556
  | 7, 1, 7 => 0xc406040482c02c190182442011031dc067c0482c420110380d8c0905884022073d80c12021080440e0001824020714b1d98a8b0482c022006380c120b109dc022070182416214b80440e2401914162100881c00090e82c020706300194030482c020760482c421e00880c4e030482c422003155c0680058840220063b0006090588402207
  | 7, 1, 8 => 0x1200c120b010040ee00019e81201038a580609059b842011038601621008804a0c7000000604048c802a090e82c421e10031c000304a38160103b328120b10804400c7019e8120b0081c18e24018242e0b0081dc00030482c020763b024162110018520c700000120b0381818a9b2b0a0162100881c120b0f8843c0110380c4201100a44a0c7
  | 7, 1, 9 => 0x4a3816210088018e09058859c0110031c06f64582524011038241621008818e0c7018241621008819ae001200c1201038a5806090f88402202db8244201100a58e0c71200c120b0081c18e0305884400612859c068b0482c022062380c12421080440377018243a8e058040ee000000cb4090581d4068b0482c022084380006660482c0e066
  | 7, 1, 10 => 0x1a00162100880b6e2404884022014831c0003048040e2906300c300b1080440557048a016210088096e0304884022014b41c06090f88402201bb80c12a805884403370000c1217058040ec00018844006148958005a0482c42200630000609058040e1663302416211001818e0305884400612831cf40910804402906380c120b010040e0c7
  | 7, 1, 11 => 0xc120b0101c0cc00018243a01038a583203048084220033824842100880186270485c16210088018e090588402200b031c06090e82c020706380c120b10804402771200c120b1087840e0001844080905805800180482c020706315806180588402207019301621008804ae030482c420110341c060910804402913b80cf44c0482c02077
  | 7, 1, 12 => 0xc80c120b108051ee2401968120b10881c060905885ae011038243a2100880520c7019444201100942ce030482c42200309dc06c545824160110380c120b1080440d67000000666010040ea000000c1207030a54068d04a78420147b80006090581c0c0c6019e8120b0081c7ee030588402202d895c000921084022031300006096c02c02076
  | 7, 1, 13 => 0x3d80cf4090588440e003300842011003180009108800c29063000320302024160160000c120b4800440c5601824162100a3dc061805884022012b80c121d058843c20701824162100881b2e0000064121f0081d4060905884022015b80c1621008804a37704b6016210088018e0001930120b0081d8120b1087802202ab8241602108800c0c7
  | 7, 1, 14 => 0x1c251a090588402e030487416010396dcac2805884022013b9ec06096e88402207048a016210f00440e00018241601038fd80609540f01621103b28060905884400673d8640609058040ee000182416010396d8980905884022006380cb40905884400c70000ca221008804ac0304874169000881c005601810120b00b00c128e1080440297
  | 7, 1, 15 => 0x18601621008804ee9b2b00c120b0081dc120b10804405b063890060905b7402077018241621100198ee0001860120b0081d8000346824420173b0000609058040e37601b88120b1080440e0345824170500881c000001824160106a80000561402c020752102c42011009418e0304884400614b1dcf6240487c420110380c3009058040e0c7
  | 7, 2, 0 => 0x1bd9160b008804ae2401998042100881c0609058840220733860122100880520c77282416210088018e0045a34120b008318000304874040103b00cb44c0482c42207048840220148306ee030588402201292dc00030482c42202f300c124210804406270000006041402c02a0b10878022012831c120b10804403f06382416210088018417
  | 7, 2, 1 => 0x1200cf40b108804ae00049081601038318121d01084022006386448090f88402207018241621100182ce7b048743e2100881c0019018243e0103b064124210804400c7000000604058044aa007600c120b0081d8ac1901824160103b800f6090f884022060000c12a8058040ec180482c420110031c48030482c020725b82416210088018377
  | 7, 2, 2 => 0x482dba210088018e000182416010392d8000304a0c022041300c980910804402970c8243e210088018eec0482c420110031c3009058844006063800120b0f0040e0c604aa016210088018e000482c020706189812ea058840220063800060418024160160199804210088018e0304884400614831c00240482c3e0103b02416210088018e87
  | 7, 2, 3 => 0x1b006095402c422070000ccc02108800cc56120a0162100881c0056018a0160103b090068b46824160170002416212808018c000000c127905805400090587c020706300c120b10804403d7
  | 8, 0, 0 => 0xc12a805884022071200c120b10804404b80000c121d01084022074d958060905884022081200c120b6e884022080000c300905884022070000c120b108044037700000ac28058840220600000068b468241601601860120b10804400c8018243a0b10804405b8000011a0905884020c60000c120b10804403f73d864060905884022080000c120b10804405b700000068d04aa842016
  | 8, 0, 1 => 0xdec8b0482c022070000d1a0905884020c700024161f10804400c700000060905884028f60000c120b10804404b70002416210f004400c7000241621008801862700090068d0482c4201700090120b0f884022070000006090587c0207600024840b10804400c70000006850482c022060006406090f88402207003b0060905884022070000cf48d0482c420172b06406090588402208
  | 8, 0, 2 => 0x182416210f004400c80000c124205884022070000cf4090e82c4220701824162100880186281200c120b0f8840220801824840b10804400c800000068d0482c4206600158060b108044025700064060b108044025700090067a0482c422070000d1a090e82c420170000df48d0482c420170034c068d0482c420170000000030202416015001580628058840220700000068d0488402296
  | 8, 0, 3 => 0x4d80cf409058840220865158060905884022083d8900609058840220800158068b0482c0220700090122805884022070000006091402c02076650640609058840220800158120b10804400c700064068b0482c02207000241621008801855700064120b10804400c701824161f10804400c80000c120b108780220700000ac030482c020760000032030482c020762b00c120b1080440278
  | 8, 0, 4 => 0x2b090060905884022080c89006090588402208000241621008804a0c73d80c121d058840220801a98f40905884022082b00cf4090588402208001ec060905884022070c80cf4090588402208000000003058040e2550000006095c82c0220600024500b10804400c7000000609058040e2564d890060905884022080000c120b0f884400670000cb40905884022070000d1ad20482c42017
  | 8, 0, 5 => 0x1a98121d05884022080000c121d0f884022072b00c121d05884022080000d4c0905884022070c80c121d05884022081200c122805884022080015806091080440297000000609058040e2962b00c120b10804400c8000640609108044029701824162100880185580c80c120b10804400c800000068b0580440256000001621008804a0c60000d160905804408270026c06090588402207
  | 8, 0, 6 => 0x198120b10804400c70000c1621008804a0c70000c3a800588402207018241621008804a0c80000c1621008804a167000000680058840220600090060b10804402570000006660482c020760015806090588440067000640609058844006700024162100880520c71200c120b1080440258000000009058040e0c50000006095402c4220601824500b10804400c80000cf40b1080440257
  | 8, 0, 7 => 0x3048040e29500090120b10804400c701824162100880520c8000000609058040e0c600000060b108800c2560000006090580802076001e8120b10804400c700064060901084022070000c120b108800c2571200c120b10804402980000048030482c020760c80c120b10804403780000c3a0b108044025700000067a0482c020760000c122805884400670000006210088052256
  | 8, 0, 8 => 0xc128e0588402207019e8120b10804400c81200c121705884022080000c120b1080440c7700000120b108800c0c60000c12210088052c77000243a0b10804400c700328060905884022070000c120b108800c2970000000030482c0e06501998120b10804400c800000122100880520c60000006090e82c0207600024160210804400c71200ccc0905884022080000c120b1080440277
  | 8, 0, 9 => 0xc12d805884022070000c120b01084400670000c121d1080440297018243a0b10804400c800060120b10804400c7019e8980905884022080000c122100880520c70000c120b108044016701824160210804400c800090060910804402971200c120b10804400c8018243a8e058840220800000065a0482c422060000ccc0905884400671200c120b01084022080000cf4091080440297
  | 8, 0, 10 => 0x32090f884022060000c980905884022070000006660108402206000000609108800c2960000c120b108800c0c7019e8120b10804403f8
  | 9, 0, 0 => 0xc12210088052c030482c420110031c060905808420110389006090588402207019e8120b1080440e0333024162100881c000905884022006300c120b1080440297000000609058040ea000182c4201100958060905884022012b80c122805884022072b00c120b1080440e1901824162100881c06090587c4201103800068d0482c42016
  | 9, 0, 1 => 0x30482c422003300c121d0588402207
  | 10, 0, 0 => 0x6090588402206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa0e412283801288f20ccef2333db638f9a3ffe4373fffff7dbf73ff90dcfffffdf6fdcffffffc0249082448c000000ff492954800ccc4373309271c1970cc6f2300924209123
  | 0, 1 => 0xcce4373fdb6f7dbb70000000ff492df6880001bc8c0000082408c000000ff6dbdf6edc00ffc03fd24bffe200006f23ff6dbfffeffff00253ffffe55305003ff000024920965c
  | 0, 2 => 0xff0025332db614105003ff6b00000209123ff1bedfffffed770dffc0094009244a22c800ffc0000000824003ff90dcfffffdf6fdcffe4373fffff7dbf73ff90dc00924000100
  | 0, 3 => 0xffc00000008240033310dcff6dbdf6edcccfff73fdb6ffffb7003ff23ff492fff8a3a0e4122cfa4969af23fc00b7fffff954d37fffffffff6dbffe68ffc0094fffffdf6edc
  | 0, 4 => 0x1288b22cf906ba0f244a23eb00ffdac00001aacfafffffffccb6de7977fffe437002490000403ff90dcccb6dc7075cf0fc3a3c3f03e89fa2ab9c5aaae384ee3da
  | 0, 5 => 0xffc03fd24bffe202ef9078aaf3c4e63f800ffdac00001aacfac039000ff492df688000ffdac000018a4dac03ff23ff492fff8a3ff003fc02db4001dfffc009400924000000
  | 0, 6 => 0x9240019733310dcff6dbdf6edcff0025002db400197283906ba0e004a23eb333bc8c02490a2c68c039000ff492df6880ffffffffffffffffffff90dc00924000100
  | 0, 7 => 0x3bc8c00000a2c68c006f00000002090000000000000000000033310dc00000000000ffe437283c91288f23ff90dcccb6dc7075cccc4373309271c1970006f23ff6dbfffeff
  | 0, 8 => 0xff00253ffffe55305003ff23ff492fff8a3ff00253ffffe553053fc00dc00b6d00075c00ffc03fd24bffe20003ff00ff6dbfffedc0000003fdb6f7dbb7000ef23ff6dbffffff
  | 0, 9 => 0xffe4373b3db73c9f72839048ffedbdf6fdcff00253ffffe553053ff10dc009240000000000000cd24861a2017c6fb7001242090230003c0ffdb6f7ffb7ffc00ff00b6d00077f
  | 0, 10 => 0x1bc8ccd248e3e28ffffffffffffb5dd370000003fdb6e553050ccef2300924209123ffe43fffffff7dbfffff90dcffdb6df698000ffdaffd24bffe68f3310dcff6dbdf6edc
  | 0, 11 => 0xfffc3f00249080048000ef233349238f9a3001bc8ffd24ad7608c006f231309230d823330008c0249000048fff10dcccb6dc7065c001bc8d7c36ed770dc03ff6b000006ab3eb
  | 0, 12 => 0xfffff73ff6dbffe603ffff94ffffffffc940000003fdb6f7dbb73b390dcffedbdf6fdc00e4003fd24b7da200000000ff492df6880000000000000000003fc6fb700924209023
  | 0, 13 => 0xff00253ffffe75b250000000ff6dbdf6edcccc4373309271c1973ffffffffffff7df7f333bc8ccf6d8e3e68ecf906ba0f244a23eb00ffdaffd24bffefaffc00dc00b6d00075c
  | 0, 14 => 0xccc4373309271c1973300094ff6db954c14ff002dfffffe5534de83ff6ba0e006ab3eb00ffd2000001aacb20031000ff492df6880ffffffc0249082448c006f2300000209023
  | 0, 15 => 0xffe4373fffff7dbf70031000ff492df6880a0e412283801288f23fc0094fffff954e5cffffffffffffffffffff10dcfffffd74e5ca0e4123ffa4b7daf2003ff23ff492fff9a3
  | 1, 0 => 0xcc00253fdb6e553053fff0fffffffff6ffffffc3f3c3f93e89fa3ff9cdefffffdfefde00fc003fd24bfda200000f0300000009003ccdffff309279e59ff300094ff6db954c14
  | 1, 1 => 0x18c840000080408733ffdc00000209000ffe737bfffff7fbf7bfc00fc00b6d00077cfffc3f3ffffffdbff2ab9c5aaae384ee3da000000000925289b733310dcff6dbdf6edc
  | 1, 2 => 0xccfffff309279e5dfc03ff03ff492fff883fffc3f3f3fb7fc9ff2abff7baae386ef3fbffffffc0249082448c03f000ff492ff6880aae7d6eab8e13bcf6fcff0ebf0fe4fa27eb
  | 1, 3 => 0xffc4373fffff7dbb7003ff21ff492fff8a1ffffffffffffffffff3310dccc249c7065cffffffffffffdf7dfeab9f5baae384ef3db00ffc03fd24bffe203ffffdcfffffffffdc
  | 1, 4 => 0x330008ccf6d861a68fffffdcffffffffedcaae71eeab8e13b8fefff9cdeaaf3c4ee3daf0fcfa7d7f0fecffb403ff00ff492fff880fffffffffffffffffffff0fc00924200120
  | 1, 5 => 0xccc4373309271c1973fc0094fffff954c140018c0000000804003fc00ff00b6d00077fffe73fffffff7fbffc039c00ff492dfe880aae7d6eab8e13bcf6f3310dcff6dbd74e5c
  | 1, 6 => 0xffc43ff32db71c1dfff3f0fcfffdbff6ffcfffff73fffffffff72ef9c7baaf3c4ee3fb0018c855430ec4709400002300000000023ffffffc02490a2c68c000f03ff6dbdffedf
  | 1, 7 => 0x3c0c3c06c17605fffffdcffdb6fff88000ffc8ffd24bffe68fffffdcfffffb5dc1400ffc0ffd24bffe20ccc0023fffffdf6ffff0fc3a3fff4bfdbfa003ff00ff492fffac8
  | 1, 8 => 0xff003fc0249000048fffffdc00924209000fffc3f3ffffffdbff0000000ff6dbdf6edc00ffc03fd24bffe203fff0fcccb6de7077cff18ed7ffffed570d7fffffffffffffffff
  | 1, 9 => 0xcce7373fdb6f7fbb733310dcff6dbd74e5c000008c0000000048fc3f3e9f0fc0fa37e900ffc0ffd24bffe20fffffffffffffffdb7333bc8ccf6d8e3e68eab9c5affefbdfefde
  | 1, 10 => 0xccc4373309273c9b70cc002300924000123ff003f002db4001df3c3f0e8f0fc0fa27e8ffffffffffffffffffff9cde00924008102f0fc3a7c3f03e89fa7fc00ff00b6d00077f
  | 1, 11 => 0xffffffc0249082448c000f030000000900300ffc03300039e40015463a50010420102100ffdac00001aacfac03ff21ff492fff8a100000000000000092333ffdccc249e7965c
  | 1, 12 => 0xff0037802db4001d7800ef2300000209123ffffe53ffffffffb70039c00ff492dfe88000e7003fd24b7fa203ff10dcffdb6d748003318c8c0249080448f3310dccc249c7065c
  | 1, 13 => 0xffe4373b3db73c9f72ef9c7baaf3c4ee3fb000000000000000003ffffffffdb6b5d923ffffffffffffffffff33ffdcff6dbfffedcf0fcfa7c3f03e8dfa4000000ff6dbd74e5c
  | 1, 14 => 0xffe737bfffff7fbf7bfff0fcfffffff6ffcccfff73fdb6ed77053ffffdc00924209100000000000000208200006f230000020902300ffc03fd24bffe20000000033492104800
  | 1, 15 => 0xfffff7bfffffffff7bffffff00924209123ffe737bbbdf73f9f7b33f0dcff6dbff6edcffffffffffffffffffffffdefffffffffdeffffff002490824483fffffffffffffffff
  | 2, 0 => 0x18c87fdb6ffdfbf400632100000201021ccc7f7f309271e597c00000300000000003ffe737b32db71e1d7bff9cdeffdb6dfe982ffe73780249002040bfffffcffdb6fff9a0
  | 2, 1 => 0xffe737b32db71e1d78000f0300000009003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa0a000283800000700ccca0033fff38f9e3ffffffffc0031c1873feca00fffff0001c0ffffffffc000000003feca00ff000000000cccd7ff300031c18700135ff00fffffffff
  | 0, 1 => 0xffb2803fc000000003feca00ff000fff800004d7fc00003fff8fc00000000fffffffffffffc03fc003ffe0000135ff00fff0001c0ffb2803ffffc000003ffff00fffff0007ff
  | 0, 2 => 0xffb2803fc0000000000135ff00000000000fffffffffffc000003feca00ff000ffffffffffc03ffffc00078ffeca00ff000000000ffffffffffff1c1f73feca00ff000fffe3f
  | 0, 3 => 0xffffc03fc0000000033335ffccfffffffffffffffffc003fff873ffff00ff000fff823a0a000283ffc000703feca00fffff0001e3ffffffffc003ffe003feca00fffffffffff
  | 0, 4 => 0x3fffffe828000a0fff0001e3004d7fc00003ffffffffffffff000c7061cffffffffc000000003ffffffff000c7061cf0f8383c3f03e01f82aa9c1aaae3806e1da
  | 0, 5 => 0xffffc03fc000000002aa8800aafff0001e0004d7fc00000000703ffff00ff000c70000004d7fc000031c1873ffffffff000fff80000003fc03ffc001ffffeca00ff000000000
  | 0, 6 => 0x3ffc001fff320000ccfff0001c0000000003ffc001ffe828000a0e000001e3000000003ffce3e78ffeca00ff000000000fffffffffffc000703feca00ff000000000
  | 0, 7 => 0xe3e78c0135ff00000fffe1c000000003ffc00078fffffffff000000000ffb2803ff800000703feca00ff000000000cccd7ff300000000000135ff00fffffffff
  | 0, 8 => 0xffb2803ffffffff8ffffffffff000fffe3fffb2803fc00000000000000000fff0001c0ffffc03fc003fff8ffffff00fffffffffff000000000003fff87000000000fffffffff
  | 0, 9 => 0xffb2803ff800000702828000a0fff0001c0ffb2803ffffc00078fffffffff000000000000000003ffce3e78d7d7fff5f000fffe3f000547c03fffe01f800000ff00fff0001c0
  | 0, 10 => 0x3ffce3e78ffffffffffff000000000000003ffc000000ccca0033fff0001e3ffb2803ffffc00078ffeca00ff000000000ffffffffc003ffe0033335ffcc000fffe1c
  | 0, 11 => 0xfffab83fc0001fe07c00000000fff38f9e3ffffffffc003fff8fc0135ff001fffffe3f000000003ffc00078fffffffff000c7061c004d7fc007fffff8fc0135ff00000fffe1c
  | 0, 12 => 0xffffc03fc003ffe003ffff00ffffffff800000000003ffc000703b28000ecfff0001c0ffb2803fc003ffe00000000000000fff800000000000003fff8ffffffffff000fffe3f
  | 0, 13 => 0xffb2803ffffce3e78ffeca00fffffffffffcccd7ff30003fff8ffffffffff000c7061c3332800cfffc000702828000a0e000001c0ffffffffc003fff8700000ff00fff0007dc
  | 0, 14 => 0xcccd7ff33fff1c1ffffeca00fffff000000ffb2803ffffc000002828000a0e000001c0004d7fc00003fff873333500cc000fff800ffffffffc003fff8fc0135ff00000000000
  | 0, 15 => 0xffb2803fffffffffffffff00ff000fff800a0a000283ffc00078ffeca00fffff0007ffffffffffc003fff873fffffffffffc7061cffb2803ff800000703ffff00ff000fff800
  | 1, 0 => 0xcc8000333ffc000003ffeae0ffffff807e3fffab83fff03e01f83fede1aff00006e018fffa803fc003e0000000151f0000007f81fcccd7ff30003fff8fffeca00ff000000000
  | 1, 1 => 0x4879400003e47897ffffffff000000000ffb786bffffc1b87680000ff00fff0007fcfffab83fffffe01f82aa9c1aaae3807f9df000000003fffffffff32141accfff06e1da
  | 1, 2 => 0xcccd7ff300031c1873ffff1fff000fff81ffffab83fff03e01f82aa9c1aaae3806e1dafffffffffffc00078fffff00ff000ff0000aaa706aab8e01be76fc3e0e0f0ffff807e3
  | 1, 3 => 0xffffffffffffffffffffffe5ff000fffe25ffffffffffff1c1f733335ffcc000060018ffffffffffff1c1872aa9d1faae3807f9dfffffc03fc0001b8003ffff00ffffffff9c0
  | 1, 4 => 0x3ffce3e78fffffffffffffffe1caaa706aab8e01b87effede1affe3806e1daf0f8797c3f1fe47f97ffff00ff000f80000ffffffffffffe01f83ffeae0ff000000000
  | 1, 5 => 0xcccd7ff30003001803feca00fffff07f81f004879400003e478100000ff00fff0001daffb786bffffc1b87effede00ff00006e000aaa747eab8e01b876bffffffff000c7061c
  | 1, 6 => 0xcccd7ff300031c1873f3e0e0fcffff807e0ffffffffffffffff72aa9c1aaae3806e1da00487940071fe478940000ff0000000063fffffffffc000e3e78c00151f00fffffffff
  | 1, 7 => 0x547c000fc1fe07fffffffff000fff800ffffc03fc003ffe78ffffffffffff000000ffffc7ffc003ffe00000000000ffffffffffffab83fff03e01f83ffff00ff000ffffff
  | 1, 8 => 0x3fc00000000003ffffffff000000000fffab83ffffffffffc00000000ffff807e0ffffc03fc003ffe07fffeae0ff000c00600fffaf97ffffc000003ffffffffffffffe1c
  | 1, 9 => 0xffb786bfc0001b80633335ffccfffc7061c00000000000000078fc3e1e5f0fc0f91fe5ffffc03fc003ffe00fffffffffffffff8003332800cfffc03870aaa9c1aaafff06e1da
  | 1, 10 => 0xcccd7ff30003fffffc00000000000000000000038003ffc001f83c3e0e0f0ffff807e3fffffffffffc1b876bfede1aff000000000f0f8397c3f03e01f940000ff0000000061c
  | 1, 11 => 0xffffffffc0001fe07c00151f00000000000ffffc03fc0031c00015563e555000f91e25004d7fc000001b876bffffe5ff000fff800000000000000001fffffffffff000c7061c
  | 1, 12 => 0x6803ffc00076800000000000000000ffffc03fffffffffffffff00ff000c7e000ffb7803fc003ffe003ffffffff000c70000004879403fffe47f9f3335ffcc000ff1e3d
  | 1, 13 => 0xfffffffff8031c1f72aa9c1aaafff06e1fb0000000000001fe07fffffffff000000000ffffffffffffffe703ffffffffffffffffff0f8797c3f03e01f8000000000fffc7061c
  | 1, 14 => 0xffffffffffff1f9f7bfffffffffffff07fcffffffffc000000003ffff00ff000000000000000000000e3e78c0000000000038f823ffffc03fffffffe78c00000000fff000000
  | 1, 15 => 0xffffffffffffffff7bffffffff000f91e25fffffffff8e31f9f7bffeae0ff000f80600ffffffffffffffe76bffff1affffffff9dafffff83fc000000003fffffffffffff07fc
  | 2, 0 => 0x4879403ffffffffc0121e500000000000cccd7ff300031ff87c00001f0000000001fffb786bfc000180063fede1aff00006e000ffffffffc000000003ffffe0ff000fff800
  | 2, 1 => 0xffffffffc0031c18700000000000000f803
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 70 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 70 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 266 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 266 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 266 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 266 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1000003 zs)
def CN : Nat → Nat
  | 4 => 23
  | 5 => 582
  | 6 => 2090
  | 7 => 2133
  | 8 => 537
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd59965ff73bea4ae759b4e1c40620abb88213f6b5ea7235a65c28ff9c34d3a598d67c388f4a235a8c182ce5865b77f37e93fff76f0436e86be62a1f5830971347eea151430fb49737ba894b313847bd1714ade305fbbd6905904c89
  | 5, 0 => 0x196d0cb31950e1ee1815d5b417441ed0173c227816de7f0d16b897701637bff115f2ffcb15de8eec15aea19e151c013c14c4a183145f0be213cc15bb13a708cf1395bdc21200fe9d11690ba8111faa16103a2eef101881a010057b1a0f104b440df4ccab0de367400de07f790dce1e100cefe5d50c7896440bc83c5a0aca0b270aa2aa0309eff4e209e1511f09b04713093feda809236cfb091e99ff090f558f090e7c4f08c02c3d08afc44407df380e06da28be06b6f098069c044605b6bdaa056d7659050accd704af7a31047cfa31040722120283fd6601ffbec101e18b3301c2573501b2fbf001675edf0127460400c3c0c600acaf2b0079dce500786eca
  | 5, 1 => 0x3693d1ba368f024d35b64b5b35b112b834dad0a7349c507733f5d10c33b067dc32a123fc3282099430ef173c30672c762f9fd1b02ee9527f2ebf14ad2e9650292e6aade62ddcb5502d86e2a62c48d1f82c228ea22b8f797e2aa41c872aa2a0be2a31720b29ff48ff299b293b2989e581291a1c052898a75a28920e1427a3c01327a308012793bb692708c59926dc5c1f25b83b2925a219a524c9cb97248cf09124055a3623c26d6a22d995c922b766a821d6a7b92175629f2165d29b211722711fe139631fce74171e9f23531e1715621db6e8cc1d5960b81c2e9a5d1bef8c321b8f6e631b2aa7ed1af3da001a9f2f721a884dd819f01bf119b50440198b43f6
  | 5, 2 => 0x51aff11a50dafc8f506697e0503066994fae879a4f6fc33d4f63e73b4e13b2664db39f6a4d911c684c775d264b0323cb4a541fe949f7dd2e49f65bbe49a4bac149188fc14812d4de480f41534802cc4147e95ab247d9f6b7478db835474c5e804702cda646b6712246a51a8f4692c3a745f4dcc0452cd6564525260444e8ee8944c61f50446a3c3d43c2afe0429dd84341fec32841bcb74541b3351041a0085a416b6bc14115b4e540efade640642b98400a664c3f0423903eee468c3e96e6d33e8c49883e28e1d63de7677a3d27c5fb3bedd2c03b3e66713b08a5173b028d213a17367a396a95a838c8c55d38993e0437e69bf137d9514337d68b8337a456bd
  | 5, 3 => 0x6bf601656bcddece6b106f486aeb23556a428cf069b30c7568df5c7e688464286825c1a567fb272667cac94f6761df5766e9d03d65c7577965a3fdcb64a8c1f06469b9d0645af35c6354e347633b716662ee9eef62a986c061ec1d0e61ab96936181cf68613e9ed06132784d608776bf60629f54602a589a5f7043975f44a1545f0442495ead15f75e7930a35e6c11015e5349065e1599245df36e355cc37eae5c90a13d5a54d0825a440b835a07c1b359d16c4d59b2c7e159977e8f592a5248575927f65726942756fe4500566300225582a97f55615340549a5ada547661d7546a608654157b5b53fe37f1537d8bfc535b7ca8533adabc52d885c05203e9b3
  | 5, 4 => 0x841a71cb84000e8e83c588368365736c835cb5fa8278e6368242a9e080f0ad2680b7ffa4808e7bea803b4278801455237f1394387eb3391a7eb192f47e952d6d7db0c3df7d74dac47c7c04737c1c15c87bed0cd47be7ce807bc049f37b9612597b6a70167b03c8e47abee1757a7ff2b97a198abc7a08beb97a03ece778dff3287884fad2785f1335780b0eab7694394e75e9975a759951d3758ff318754cb5f574f7ff6a742665397419db217384991072ead51172aae6dc727c2a1971e186a371a11d1670ca089a70891c286fbdbf126f70da416f51b8376f03adfa6eff1ba66eb727716eafe7ec6e54fde56e4b6b726de194d06ccb15e96ca8fdc16c0652d2
  | 5, 5 => 0xa216e9caa1ed3f78a054946c9eee541a9e57cdcf9e471ae39d4f2bc79c6a56ca9c350c709c1a89849bd4a2bf9bb9d5269b91d2b09b7fddb89a8fe47f9a69fce29a5b617898d67c3898bd856198836e8e986ce1169851ba159803ad2397e8e9549775da0295e7091995427c5a9501a25294ccc27094a781e0940cf0cd938551c5921f5723920ad1a69094c633902f34218f5bba4d8e2d38ac8e152e278cd051278c6e914f8c59c7ed8bf2647a8b96a9038acecbf38a8f4dd589eda14089b36976890e446388c338f18882d7e48831e9e28820abdb88020a3e87a1b369872422cf8717ad6386e3dcf886c7041a8668828e8668058685e6d9c085be8bcc85a293df
  | 5, 6 => 0xbe2de3c9be247c6dbdb05f9abd8b8afabcae26a9bc99e56abbcdfc4fbba814b2bb264815baf351cdb93a8b91b9142c06b7deaa48b78826c7b7780d67b64c1739b640d69fb62df01eb5d789feb4641286b45ec4d9b3c2011fb35a575db3520f80b19b825bb11c039cb0bf95b1b099496ab078591bafefe148af6e9df2ae1aa111ae03ce1dad6a13b7ac2be0ffab807462aad4838faacf8d1eaa3ff2fdaa3739faaa1912dfaa00fdb0a9dc91dca9c8159ba94d46dca8a14968a849fbaea83fd211a825735fa7d703e8a79558f2a766cf09a71777eea62d5974a5b0b9eda4762e1ca45ba54ca4328e01a3ebd00ca3db0409a3a12074a308fe6ca2f5188da232d232
  | 5, 7 => 0xda4a9e6bda19bd07d98af879d85f26ded84bc04cd7f95cead7e6fb81d7d44866d7126bc5d6a79795d69e39abd5f321fed5c31d86d54104efd434649ed412384dd3e3faabd3e39f28d3aed72cd367a531d3509f9cd2879451d0be35bcd048ab33cfe88606cfcf9b1bcf9caf9dcf68bcdfce1914cdcdf1240fcd7365c4cd6b696ccd0effdecc2162e4cbcbd961cab3e4ffca05b64dc9ff716cc936df6bc8c0996ac81f7963c7d85a81c7d3f713c7817cebc7217117c58c1a76c5641800c55d8f36c4d4dfffc3fc50b6c395c380c223ff65c2011569c1d57326c1bab5f3c1985821c0e8c885c01be4c0bf6f349cbf47436cbeb0607cbe703f54be69fa73be56418b
  | 5, 8 => 0xfcf0ded8fb866c20fa6f8e60fa3c3e39f9df3213f9cd6e13f989d81cf9130859f837fb0bf82e0a1cf5b62700f4ccde03f3cca28af3a45743f3a1563ef313ca4df30924bbf2974806f242cb89f22d3e93f0da745cf0b60888f0b48cbff088ea7ceea6c740ee3be5d9edc5ccd7edc36484edb3116aedadb614ed8efba4ed71d980ed6f4956ecd04419ecb5be75ec515b49ec4750e1eb74c512eaee34d8ea6ef7b6ea53ccb7ea50b47fea4b3515e94179ece90c48dee8b61682e8b15088e7b245e1e76878e3e7033ea4e65f7baae555c081e3b6299ae1d4662fe0f75c7ee0ba44bddffd6c3adfa9cf4edf49d21dde80beaede778dc6de3657d6db388787daee48ec
  | 5, 9 => 0xffecd8dcffc619e2ff47d6b5fe86f1b2fe57a8c8fe459464
  | 6, 0 => 0x782b238076c2a83075771b40751259d07125be807103cae070c674e06d5762306b470c40662bae5064a4dbc063718a205e37af5059bde6e0578775b057414860555996e05517f900534a6b2050accd704ce7d5604cc782604a5cdc1049a83e9040c9d1a040925c703f8633903be90f103b7920103b2cb5f03a708d803a4632803807118036e351103602805035a897b03274afa0315707f02cc8ef102c871a90283571e02804d720269934602679982025704f40234b7e302304eed01cba23a01bfc29901b940d101b0c068019ae581016f433e01603c00015fa20b01557563011e69ad00bcd9d1007a70f40068e8f9005947be005632de00413ecf003a42fa
  | 6, 1 => 0xd886eea0d74dd590d3c04af0ce130140cd013a30cbb97620c8308360c7c2b990c265fc80c1f53730bd88a8a0bd85db70bb47f430bb30f7f0bb15e570bab21590b8d13ff0b74abc20b736ccf0b5783160b3deaec0b32484e0b2b132c0b22a28d0b0009ac0ae832ab0addf7c70ad005340aceff610ac9a1ce0a73aef80a731ab70a1cdbac0a19df030a159a4809fcca4609de228c09d5e2b109cfd85609b249ed09a0ecc4095c6afe0949ad0e08fefe9008fd955708f69c7e08f0e25908e9db9a08e0547008d9698708d8cf4308b5e52f08afc44408ad9b39087e22980871501e085d874a085b43d808498bfc08374477082aa82507af4ab107947bff0792c243
  | 6, 2 => 0x14496d83140a7a2c13ffbdb113f12d3413eaca3e13e3260f13b637d3139bac96138da65c138a95901385336413776a39135b6c221324692e12b0364712a320b61296dc1e12885bd21278d5e01263fcf112621fb912247f02120b9c3811f975af11efbe84119cadf41191428d117ce297117b8cc01175709611524e7111236e16111f2e2f10c36d19108cf9bb1064aeec105a66a9104eb2d41045f31810422390101dda47100796010fd7aff70faff32b0fabad080f7698e80f127a7f0f0bb35b0efd11910eb482720ea5908c0e97e0270e3c1e800e3009320e2bf0950def65230dd6c9c60dc0f8820dac89130da589220da027010d92b4c40d8e96830d8dcc7d
  | 6, 3 => 0x1ba813f01b64ff601b52ddcd1aeb60ef1ad7f9621ad697a21ac93b931ab8de041a9795c91a884dd81a72cde01a5318411a4fe2961a4d44f91a2d30a41a02562419e391d41983dc471936958b192f02f219216426191ed30c1905302618d1e35418c31f8b18c3114818c2c9c118b8ae8c18a64111188a0bf0184665e0183e6ecd17f6913917e1c61017c467ff17c3f43917a32307176580be1744fabe17441ed01739de7b170e05a016e14ddd16da83ae16d426e216c42f9c16bf5cad16ace33616a7b58516a289691689bddd164ab094163129951610386d16086fb115e37c9a158c29af15689c02153319a1150a53e814f61a1a14e1ba7e149a469a145ca1e9
  | 6, 4 => 0x227ec12e2262b663224617bf22367c4b220a405b21ff9b4221cf9e6d21c2a623218ffa652188fe52218572d4216d2da52157bdae2157352b2154388f20f6dc0520d49c0820affb5c20a8bcdb209d3f942081acc0205ae210200b1d8a1ffdb52b1ffb1c861fed8bd31fe28d681fdb459d1fd34c5d1fc1e9901fa1ddf31f7bdf641f71f59b1f60b4651f2a357b1f198ff11f14dd8a1f0a871e1f0806381ee81ea11ec26a171ec237041eb908af1e9de9c11e7e9ce71e74ab7b1e1bdda11e155e9e1e0947941d7508421d6898271cfc4a741ce4835c1cc00baf1cbda20d1cb915e81c9dfbe81c88d16b1c7e29751c5731b41c4e42fd1c435f3a1c345b741bf85046
  | 6, 5 => 0x29e6077a2981bcda29429129294195cc293d2fb6291f41382903ca8528e9e71428d279fe28c663682886b57728501f2b2831170928160c692814f4e1280d2d8528078ae027f727e327d4343827c44b9527c01da827bae97427ba115627b27e5d27b0a71d278dc73f276a9e3f274fb337274117d4263e4f0b25a354912598c8092563998625401022252b80bd24f059fe24e2957024c58d2324b44a0524a574d0249afc0c248f8202246b0ee72435ea62242d964a241e5c85240b6f4b240b10d623f80ce123f6d6f523f1c3de23cbdc4123c2050223b3aeee237ee4d4236c718c2369cc21236798cf235daf06231a15bf22d04c3222c9ae992296671522921979
  | 6, 6 => 0x315b37a7311cc5903114906c30fa0a3630e97d9d30c483ac309353ce306e4996306c2bcd305a3add3005ca2b2fd1d1042f89a6342f7ec5222f7c760e2f2ab9b02f06ec022ee5fbb32ede8bd82ec6e0552eb99f592e8e5a292e7813112e682dca2e5d83e02e430c882e3017e12e2a64512e0d457c2df9e9c92de76a3e2ddd66112dd4022c2d9365f62d7e6f3e2d7ae52e2d6515662d2e4a942d29c3bd2d14ae402cf938142cf2f3332cac24ad2c7ddd932c724e722c6658e42c5295472c4c200f2c3aee272c23b64e2bc474042b9c60882b605b6f2b5aa06b2b3634972b17b54a2b12a1a32afa72372abbd2702a7ef47b2a780f562a0d5dcb29fdf4d129f8c241
  | 6, 7 => 0x37475e8f37449b67373c97f237311960372176f236e4a1c036ab56f236883199367919f1366abb603659331736527e3b364c4ce036342db23615995d3606e36d3605d9cd35fd8f6935f5c95f35e5d9d135e2e99535dd2c6335d0a87435b215c135b1a86a359238ed3586eb963586c493355ea096354a81243540dff7352e60b235085b503504ce0634f23f4034d25d3f34bc0e6d349b92b634767a383466abc13417175933e687f6339c1da833649076334c922333356e4d33345521331232f832df256232daa29c32d1b51e32ca4a0e32c4974732bee2ef3296fdbf32820994326185e6323f1dec321bd14c32137ba9320510fd31a1770c31a0eeab31655f38
  | 6, 8 => 0x3e3151323e30ae8b3e3054a93df7c6db3de547503de27aa13dda82363dd7e1983db9a50d3db56b5f3d89aeec3d75bc6b3d67079c3d4cadd03cf936a03cec1fbc3ce093193cb0d6cd3caedd293c7fead03c75bc163c7294673c4cb6b93c41d2f63c1be75d3bf92d923bd8306a3bc8dd443bc66ba13bc3d8463bc203d43b7fbcf03b6f58173b6e44933b6387dd3b2d34833b1bc9413ada7d483ab39ab53a5674cb3a2cabf93a2bbcfd3a01150039ea0ff439e51ea039bc61df39964f77398250033960f46539516e94394327d3393552223932619b391fd7e2390af51338ef5f8f38c4713e388b2864383d03f737d64a6937a90f16378339d93765bff93753a172
  | 6, 9 => 0x4594d9b14561b3b3455141b445237f7944dbae6e44c61f5044bda63f44aa3eb2446890c143f3400c43dd76ac43dc186843da881a43bdec55439804b84392f09243874990436310344355c3ea433f520342f04eee42c232944298b5c44298303f4256852a4253d05e423fb49641fccd8341da1ef541d7b67241b97e95419ec22b4194bb2141948ec94187720e41857df2417d7c72415f9a7241581e364146451140e6b21e40c412ba40afc77840a5b1dd4091a1fd400d1ae73ff94b8c3fd3b0163fc5451b3f80e6ee3f5560183f1f0b2d3efc93a03eee468c3ee384373ed5ee053ec776ff3ebff1d23ebd2ec13ebab0363eb77c6b3ea9ab703e9adefc3e96e6d3
  | 6, 10 => 0x4de596354de42f964dd79f864dc91c454da96c084d944a524d8ceb344d8a45964d66c0774d585c524d51b4614d512a244d1328f14cbb2c7a4c9980c54c8f42cf4c51067e4c3961e34c1612424c1470b34c1293014bd1e0924bae1dd94ba998494b5f59084b5914274b44a79f4b3817eb4b31d4b94ac921554ab181184aa5c4254a8040744a7d1f344a3e27d84a12e8fb49fc688d49dd62da49c51fa449be4371499cb04d499b3ee74943c93e492756d7490b8bbd4906bcf048cbceef48765dec481298e84801ba9f47e95ab247d6e1134783d08347453ba1470fd649470de64b469165c94688f745466b520a466942a7465d4126461473c745f2135745ab2cb6
  | 6, 11 => 0x543e47ba54157b5b541451945410f0365403b75b53fc812d53f06a2353eefaa453d1a5d353ca828653aea78753ae1c2853a98a4f53a5f82353956dd75375648f536d6e8b533e8719533655fe531d3bea52f3442552bff75352aa229352873f115264536452015fe751ec91a651600c8f5118cb8650ec8fba50d749b150cd324c50aea16f509c5611509a5dc95084e4205034678850295e00501ffd074ffe4c6c4fdfd9584fbf9ecf4fa325604f54fd454f2537644f180c4c4ef4bafc4ef1347c4ee294f84ee0e5ae4ec50c274ec450e84ec29f4e4ec1bc5b4eb813154eb4dac04e79f4614e458e9a4e3f96744e0a52354e04631a4df4ef714df0a1d54de5ddfa
  | 6, 12 => 0x5c1a5b195bed6f525ba5af255b01f5b95afdb7185ad4f2fe5ac9b7ff5ac15c8c5abbc2ed5a82616d5a716a725a52b8ed5a1d2fc359f291da59d6b34559d0a167596c4c44595e933e595beb84593ccb1158edd34b58e9ba8158916547585c603a5843289d581c750057d7df1657b4bbdf57a782d2576741b8575927f657545034573bcc135724cd3356fc6d3956ea5e7356e38f6756ccc97656c3f37a5668ac9c5666ff825653c142565022e356182ad855bf533d5570321955448fd655346a915523cbcb551d9b0e550c876d54eec20c54ee211154ebe56954e336ba54d3fe8554ce068f54c6c960547bbf6a547661d75470a6cf54460b875440381054401856
  | 6, 13 => 0x6255e3ba6254801b6233429e62285edb6213e77861d892b16194ad45615e0e2e615134c36142de95612f765060c775fe60a9cdcc60a42599608791cb606d0d2c605ae8c660599c26602c630a602ab32560230da85fe731395fe124265fb104355faf886c5fa19cb75f9753075f9168905f8890ab5f68dbe85f41c2125f29e6b05f0663c75f0507f35ee32ba25edd43c65edaa0a05ec60b615ead15f75ea81f2c5ea810e95e6a2eee5e6a2a4f5e69f3565e4629505e2fc4ee5e2764cf5e20ee005dee71c05de02b0d5dd193575da58f085d9da6485d94021b5d6e718a5cf6f9a45cf5223a5ce5305e5ca3fa6e5c6ebd7e5c60946f5c3155575c2f2e1e5c27d74c
  | 6, 14 => 0x68cc9fd768ca42ab68adf24468712dcc685ce15f684f941f68456487683b2fb56839716767f7776467e0375f67d2f75067b9d09e67aa7566678ab1d56779eb766746629b67443a2f67425bb0672e692667285811671ef3206703d6146702c23f66d657fb667dd4b166546ce366321419662388b86603ac2765fbfeea65f0871365aa75ba659539a4657414246568877865189fea65149db164cd1e4264b0b5f5649a49fc646d91ca64420ed3643afc0b6415bb7b63f63a2d63ee473563e9520163c488a063c2a4f2636f383d63590914634c37f5633cdaf8633339b563189aa762ce386562c08dfd629b0aad629606dd6293ca5462818a9c62689e8162650022
  | 6, 15 => 0x72b46a197228547d721fedc871675933715ffd85714153cb70faba6e70e21b9970d999b770775fdf705522e2703d975a6ff429a36fe2f4726fd0fd946f980d336f4816f46f427aea6f3785636f1c74b16f19842a6f1299e06f0be3266efe0bc06ef68d146eebce196ed53ac66e8ec3eb6e6ac0f96e23e4556de6fbf36dd401c66da625b26d8c30426d24db316d229e236c9477e46c93428b6c701d936c51ddef6c336f6f6c2d31eb6c1b58ac6becfc5c6be4b1f86bdcebee6bda7a126bcf9ce56bc84b1a6bc0b3056bb5c5966b8dc0b16b3de6b16b0b2bb56ac333096ac1f33669ff15b169f38c6b69e7b85569e39ca1698f860d6984bcb969800c66691985fe
  | 6, 16 => 0x79fb0e7b79e5dcc379cf152379b28a3479951b177982850a7980acbf797e124f797723eb793264c678c0e8ae787a65577870b1ba7838e6d67805948c77aabff177a05d35779f71507770aa2e776e949d77528da9770fcfce770fb68c76fc4b1276fa293676e8d22f76d31b9f76c01cbe76a59da3769a24587678536f763babb7762dcca176234e5375fc959475c67c1c75c6446975a18a31759046a0754ddd897546be807530d0dd74de96b474a5c43774a4e3db749e9efa747359ca746c622b74442260743e8c12742665397401772c73dee96a73d0198f73cc69df73c951ea73c265b273a1e58f73a0c79c7347cd3c733e113b7333d05f72f1b7e172d05556
  | 6, 17 => 0x8239cc388200e6fe81f8239f81d683fa81a9384d8179c8228163f6de81467b978145a564811542a880c02d49809638ca8055b98c80218164801848d97ffe7f937ffa0b8a7fc8d63b7fc8847a7f8261767f6f78927f54eecf7f39dcfa7f3398907f1a51c37f04c4dc7ef8ea527ed45f307eaee41b7eac895a7e8b31077e6867127e63bdcf7e5c16407e2203987d47a9df7d3609827d0fb3ef7ce6de657cb617887c9a9fe37c6339237c5065367c2dc8957c2bbaa87bf6c8167bf66b417be8453d7bc6b7e07bb2023d7b9fb7327b95e0f47b9233bd7b8cd62a7b6fd21a7b4f3e407aed5af17abffea27ab277d67aa98f017a742af47a577f807a411d547a02abe9
  | 6, 18 => 0x89c8b2ab8986a8b189834985895be4ac8937adbf8929e7458929dccd88cb139388b6a44c888161f1886c80f688686456883b0c0088360aac8833cb79881efc5f87edb77087deab1b87c5b38587bf1e9687449a138718f7d08710d16186d3b24986c7678a86bcd8c8868ab17e86859b7e86709f9b8652e09f85737f8e85702b41853d4e4784fe80b284e4b7a484dcf507848e56b3847caaeb8459546284535ce684460e228418b673841650d383db18f183d1ce0c83c2fc5c83ad5d78838775db83663ed78352f5248338fd958330d88e83241d4a8302481482f55e0982dc665382bf01b9829e04168294aeea8280a3548274c4aa82737f3f825c3780825abbb7
  | 6, 19 => 0x91a8bb2991842830917f3ad1915097cd90a9fdbc90a407a190a15dcf9047d09e9042e4a0903c0b169039db7c900e75b590049c5790045969900381af8fe52cd38fdfd8b68fd3ca1e8fbc49ab8f76431b8f4ccf918f3c66fd8f35f91f8f14d4208f14a9618ede53fb8ed4f5da8eb0ce908eac96ff8e7b07408e3962028e08eced8e03978f8dd275828dc3b2ae8dae2fb88d8ea5618d8381d68d6f1cf18d4e64478d0f3f1b8cefc0248ce79a698cc0e43f8cace0828c97449e8c6e914f8c661de78c660fa48c4e22118c136d078bf973688bef73e68bd712f88bd16ec38bc55eb58bbb7d8b8bb6aa9c8ba74ae78b04bd9d8aedf19b8a8f912d8a0e110689de2a03
  | 6, 20 => 0x9989d9b498ffbd3698e4df3098d843c69895c533983ba2aa98237d99981db0c298149588980ee06297ea15a397d3bf6e97bda00397926d1e978f49f2978c7d34978bba47975101659738575296bc495296b46e9796a7666696a65909968eb716968b48289667476b964b867e963caa10962fd169962439a095e34c0d95c846b5959a906a958d5003957e99189560060194f924d994de94c29495869c9485e50c944c31849433d99e94325c259414d24093f026fd93cde59d93bdea9993b9fda59378f8af935449009352e2c8931f10de93080eef930055e392dc44c992cc864f928f0c19923cb51592293fc5921f7ee19203605a92017da891ddf60391ac45f0
  | 6, 21 => 0xa07c69caa07329bda05bb212a03809eaa01a78339ff80b039ff1c0269fedfef69fecfbeb9fddda339fc1851b9fb5a1089f9889b99f6b97239f5d69809f4715a79f38cda29f01e56a9eb1653a9e5a89fc9e3022d29e2093f69e1655259dec442c9dec20719dba19df9db049049da25edf9d914bd69d742adf9d41bce99d32a9539cf0ad909cd7b0fd9c8c29889c6f9e9b9c6a7e889c577e589c3df3739c2c3c519c100d329bf6b7eb9bd4a2bf9b82d67e9b63a7929b45906f9b029aaf9ad43f279aaa84a99a92b69d9a727de89a617f9c9a5b61789a3e6dff9a2641709a221e9a9a1a6cb099f975b499de208c99d569c499d0749099cf057899a9c78199932380
  | 6, 22 => 0xa962219ca9418500a9039026a8a58d9ea89b8ca8a896c46da87d0b8ba8397fbca80f770ca7f0292aa7dc067fa7c42741a7b0e419a795ffeda77884d1a73bad37a6f09476a6bcdffca6887ba4a67eb7cfa63c4571a617d99da61162aba6080d49a5e5c068a5ddfe20a5d6f048a59ab6b4a598fd30a59603d6a58373fea580a79fa57bd4b0a5766831a5308191a51c1025a4c7e86ca4bfa041a4333884a42350b4a3e1a06aa3db0409a3ad3e86a3abd134a384b1cfa361e593a30d39e9a30c060ba2ee7c7ea29721dda271f2fba23cf24ba20c92a9a1efe8a6a1dd53fba1d7fd97a1b94092a1a79fdfa1773650a1250940a0f1ea13a0e90920a0c1f537a0971763
  | 6, 23 => 0xafe5b65bafdd382dafd9a10dafb91f10af992261af8cda67af74d92faf65de8caf6534deaf4f0918af2c21b4af26726aaf15d396af12e813aeff62b9aeec4788aeb19f78ae2ca011ae2bac68ae092ceaadf98faeadf83e2dadecb71bade36a5dadc53700adc1728dad9f96bdad91e280ad81f592ad6bfae3ad17f659ad0b9c27ace7c1e0ace0dfb5acd8507eac396c84ac11e0c3ac0c1188abf19a95abede7a2abc3a221aba120fcab88acc0ab4a3882ab2d1a76ab23739fab17eab4ab033159aa74e298aa67f49daa3739faaa32e78caa25aea1aa0c84c2aa088f24aa0192b8a9fd1c16a9d0c4e3a9b07479a9ac3277a9a98841a98847a9a96f7d89a96f4959
  | 6, 24 => 0xb7416241b6fe9fcbb6f5aa91b6b93d84b6a50b89b6442e1bb611f955b608a3f3b6069cc8b602c292b5b5fd35b59b6398b588efecb57d0cd4b5537fd8b54bfdceb51f2ba0b51c8504b5056e7cb5017452b4c036ebb4b04efeb499065eb4852312b4556896b445bf39b3ea420bb3b90167b3b72f9db3b3f173b3a2151bb38d5f24b376d4b3b3735d60b35a575db31da6f2b309f30fb2d5d203b2d00dbdb2c7d234b2bdab8db2b57de4b291a1f3b281c272b2551d34b23b28d1b2384c1eb21df29db1a824bcb1882407b1789e9ab1636f94b126d103b0f9111db0f4b62eb0f1700cb0d37b4bb0c78330b09d1d04b099496ab087273db069af2bb02525efb010b092
  | 6, 25 => 0xc255b3dec212c836c20fdb91c17b78fdc177ec32c166af9bc0ff4c28c0a6eaacc08e8ea2c07dbb44c0398cbbc02922a8bfda8caabf96fd75bf6784abbf6311f0bf3a55a1be9f07c0bdfdc2bbbdea942dbdaa4734bd9d0146bd8fbf92bd78f903bd7589dabd4970bdbd3ed190bd378d4abce8588abcae9b17bc96846ebc3dabf3bc2d64aabc000b37bbf90d89bbab440abb756a3cbb70d935bb63eda6bb5309dbbae95eb2bacb737aba0f56ecba017971b9e9a462b9a1b6a0b98de0c5b937e173b9092651b8e96aa3b8dc9d0fb8a3083bb86dc777b8567b11b854d507b84eb490b83a1666b8142cc0b7e8a508b7e77377b7c921f0b7618fd6b757fbc4b74d31c9
  | 6, 26 => 0xca3bddc5ca0a4f3ac9f2b056c9a6b12dc9925d19c98cd0a8c98296bfc966bad6c9065cf9c8da5daac8c1c281c8c0996ac8be6f37c8aebb67c8a5f576c871eb01c8587ee0c7cf1d6cc7c08981c7a996e2c79698e6c78fddb8c7817cebc780a5eac7748d9ac76b4abfc7682fd8c717b954c6e039b2c6ddd423c6b74039c699bab6c64f0cabc640fe0ec63c9c1ac63ab92dc6183ccec5ecced4c5e220b6c5b693dfc5add5dcc5a1ade1c59eb6d4c5823399c57f1b5bc570703ec552e90bc54ce91cc53c1bcfc537684ac536a2a5c533f220c4c2c99fc49fc58ec44115e1c42bbaacc3a83fcac39b23d7c3947406c392c89cc3563f80c32215d5c2f661aac2e7efc4
  | 6, 27 => 0xd2ad7069d294f437d2909664d25c1375d25b9c2bd2119198d1f86ca8d1eb2e94d1cb10d2d1ab9fb4d1898878d180811dd1469988d12b3959d0ec0ba1d0e9bd3ed0e18a6dd0cb63dbd08f254cd05556efd04de7aad04097ebcfab2537cf82ff3dcf74f4c6cf74394dcf684926cf681b55cf63a89acf4e1a00cf36c1c1cf2810e5cf19dc98cf14dffccf0f8158cf0f204dcee33a2bce9c23f6ce976488ce8d90c3ce67ff2bcdeb2ad7cdd13832cdbfe649cdab5095cd90563ccd7e1684cd7441b2cd360eb7cd11cac4cd1094d1ccf5d102cc900541cc29113dcbd8a00acb6d4ed0cb4b0856cb414fd3cb2e232dcb1b1eaccb1a62dacb0beb49caf3f0c7ca52fda8
  | 6, 28 => 0xdd22cfc6dcf58c7edce3eb96dcbecf37dc909bebdc7bd934dc73b6b7dc65da5edbd29b85db95c008db7d1629daee48ecdad5b658dabc7aeeda7ab6c8da4a9e6bda261de9da088c32d9bd0c18d940e342d93d5b3cd8f8b7bad8e52d63d8dd6a76d8ae0822d8a4e280d859158ad821b4b6d8047e82d7fdf1b8d7f1e5f6d7ed7d49d7ca837dd7bf4159d7a954b6d797f4e0d78dbacad7543ae2d7472c32d73c5907d70d5ce8d7035977d6cf8118d68a2904d5c02cf2d59d1e79d54a0a7cd52f0a84d52754efd4f973f8d4f5476dd47c9798d465b8c5d4272066d4025e5dd3e8b5c7d3e88efbd3aed72cd39a5aebd375486fd364b57dd3540291d328df78d2ece3b3
  | 6, 29 => 0xe52915eae514370ee4fa0aa2e4c5971de449df2ce44841aae43f76a6e41b3395e4152273e413c2a0e3f04f79e3eddb03e3df60bce3cfc735e3c56b47e38a7459e37d03b4e3691821e3602615e35d9188e345bfc9e33e8665e33a4f56e33a4197e2eae70ce276fb65e26b1f8ae2554b3be2549e3ce24f9d9ee24f7e29e1df2599e1d3e628e1b0ef98e15a6c17e138c8ade1172958e0f8e34ae0d56a70e0a0d567e05dc0a3dff3a751df817973df746caadf6db5b6df64d85fdf4421a8df0548a1dec9dde5deb5fc6bdea83459de97fb32de9716afde3dc849de3657d6de26e72cde20a24bde1c2c42de0492aaddcf1544dda37301dd99e533dd4cb9bfdd2c9cad
  | 6, 30 => 0xef4c8dbcef0d3f9fef0972e9eede685beea84e66ee70ada9ee6fc05cee54ea06ee2b61aaedd7aa12edb25976eda71566ed8fbed1ed854efded715092ed54b7e0ec7b93d4ec5a1e4bec340768ebe666e7ebd1549eebb1e08deb9c2fabeb8cfb43eb763806eb6a7444eb65a740eb60d451eb58fee7eb4dbe4deae3b69deac8014aeac2a31feac19a4cea753b3cea526d7bea3b8166e9f12412e9c6a00be97e11e0e96bac87e96942c5e94179ece900fc12e8d4b442e89615a6e82886dbe800dbdee7a80a9ee74ce8dfe74a9223e71bb60de70df392e6ff3b7be6dc47dfe6d6e9b4e6a86a09e684b6f8e67c6d84e668c9bee63bd0d0e57d895ae557c6dae53632f6
  | 6, 31 => 0xf9a922e7f9a39f69f9a1e06bf99376f5f97d6a87f9093864f8f12378f8e7aca9f8dbde32f8d27ccaf8a2ab2ef893fc4ef8766151f84d78f7f80047aff7fd591df7f5914af78af03ef70bd0a4f6c79da1f6b1f27ef5f5b033f5c49baaf5b53df9f59e1eb1f5945b2df54a347ff4ed63fcf4e3565af4de3099f4a0462af466c681f450b5f8f4119fb2f3d7fb9df3d1b6bcf37d2702f376e221f3632939f33acb77f331641bf3123e0cf30924bbf2bd4748f29407d1f284ec64f257c426f25534e6f25014d3f242cb89f2260af6f2100554f1e03018f1c9848ef1a6cd18f19d3577f18fa5f0f13a2c6af10c5e38f0304493f02151fbf00fe0d2ef9667caef750354
  | 6, 32 => 0xffca85dbffc5674eff9fc907ff9be9dbff5e4fbeff497f4bff473e23ff02cb8bfec0009afeac3721fea8e510fe5ed1b9fe4edce8fe43c719fe3b7ab2fe3ae835fdbc4bc5fdbafb17fd32a5dffd2c6111fd2b1069fcc3eefdfca68b0ffc8e6499fc7fb5b9fc7a77c7fc362f3afc2e58c5fbb48c0dfb8b77a8fb6dcad2fb3e90ebfb3a8dbbfafd7ea9fae9a70bfacac7d7fac54b7ffac07db6fa743cdbfa6a76e4fa06ffeef9c736b5
  | 7, 0 => 0x649742906239bf4060a0b9f05f9d31705e7538c05e4bb0a05d1cf8e05c4ecfa05ae41d0056def210568055805623e9d054d7f9904e4a21804b80ce504851d63045b01ae04430eef0434f8930433371a0426c44603e5e33603e310bd03a90ba403a44c360392b975038d00d9035a89b902fedb6702cd4b4902c3253002bacbbe028d7fe70281e05a0278fe440237e28902340026022ae010022ad7e00227341d02248dde021ec2b6021eb272021b001001e8af5101e8aa0901e18b3301e0a9df01abdb6e019cecef0197abd4017e3d36016300a10160001a0135f8eb00e587b800b6dac7007b69be007a367e00725b41003b0adb00353eb0002e01eb0018d2f7
  | 7, 1 => 0xc4940b50c1ac00f0c0b31980c0ace360bfae3a90be09a880bdc68c60bcce8d10ba495230b8e3bd40b4dc2400b1838bc0af50f590ad8d2bf0acd14a00ac5698d0aae89de0a6717a60a20944f0a00688209f7461509b7f31a098fad6709897f460979fbc809774c700972a0730953bec30934081409247ab308f576a908f4874808ed108f08dc7c7b083b7bbc081793fe0810c37a07facc8d07ee719207d49bbb07bb5c7407ba581707a15a940775b851076c2a83076883d90764e8be074e094c07468ee3074642e607305bb2072c33eb06f8164206e967d806ddffc106ba441006ba32b606b988a706b1d28606b192b3069c796006967026068d68cb06538136
  | 7, 2 => 0x110d9edb10fcaeb110f3fd4510ae8d2f10a3a20710a2a7b610919241108b24381089fdd7105c70fc103965be102e9895100e960a0fff474c0ff41ac20fe29e060fd255030fd0113e0f9703dd0f65c2200f5022210f4747dd0f42df6c0f35e1c20f33c4860f3305970f1573e00f05628a0edb16110ec5d2410e68e1d60e4a42ea0e470fc20e40cae10e3e3b020e31378a0e1a86fa0e15f6350e159f510ded78e50db1ca2e0db0722b0d8ca62f0d8348e00d8216ef0d6d0fc20d5639a70d32f4640d1520460d0f2c3b0d0c86e70cfa64f70cf520430cd76b2b0cc0a7c90cb3bfe50ca4dc8e0c9eebcb0c961fdd0c89fa950c835cb50c753f080c6122900c56eff4
  | 7, 3 => 0x16e0cdd616cef72e169a56c7166294c11652c794164e896c164dd9241640c89916350c981605caf815ca007815a986b515a2b6ba159fdd54156e74fb156aa85115538c7015345fa4152da4d31511746415008eff14f0ba2b14a12c09149b8d01149a469a1493df9c148e612114891691147a9d6413edd49713dbb01813c3696213c2e41913a4e2e01379219c135dd2b9135b2063134f6745132913f013117a58130307081302012012ff775d12ff721112f328f912d89ef512d3416212a6cce1128bbc2c12550f2e122fb7741228b4f21218e965120e2950120669da11ab4529119d83991191428d1188c0e2117a4fee1172c20c116f0533116096c41123093f
  | 7, 4 => 0x1c81628c1c75d5121c6a15361c411e721c283ddd1c1f10511be92f8d1be566f21be3d1621be24aa41bbdd5a31b9bc9de1b8f739a1b75b16c1b6d93771b665e2b1b657d3c1b61493e1b513a291b48b87e1b18a8cb1b0127a91ab8de041aa6b3461a8a71081a64ae881a61f3671a431aa41a32e6501a14220019a3dfe8194c5e541944f259193c32fd1935c05219220a211920aa4e191ed30c191742be190add4a1902738018fac2b118ec486a18e0208018dcaee318cf3e8818975c0718914dd51875ffcf186a79361867184c17f9ad8717f6339717e35bb117dce69f17b7570317780738176ea95a176286c9176185ea175abc681757944d1747258d1734b973
  | 7, 5 => 0x22163176220256aa21e50c8a21d28cff21aacb4f218df09c2166ec462140ef1621239fe920f34e9520ef91c620e0dc8e20de3c4c20de15f420cb153b2099e2f1208eeeca208082cd206dbbff2015427720131d94200988361ff09e4b1fd613c01fd4e8f81fd032151fcf8acd1f93de561f8783491f82843d1f8222ea1f7a36b11f78a47a1f5c740b1f555d801f4869141f45c32c1efe0bc01ed387b91e9e1baa1e9b5fa41e95ef1c1e8af98e1e762a731e3ae3031e2f98951e1a53061e17af971e0de3c01de3e5021de19bf01dc421431dad5ce21d5397a71d530ffc1d3679fa1d356e891d2cdaa01d0dc38c1ce9a6141ce4835c1cb186291c94c9621c93e217
  | 7, 6 => 0x28729d222858c353281f25ba28194fb528160c69280dc00227ecf7f127dcebf127adbe6d27ab18d427a0ef7f2791d412277b3b6a276a9e3f27621c94274fb337274de9642732f2a4270634f926fd55b926f7705f26db745a26da4a5a26d5259726aa2b6826aa1d25269c8d9e2699c1fd268c1e19266edf372656f14526116e4f25e156dd25d3e4bd259f1b0825786c30253d2c4125307e6e24a1c2b32459756a244ba0b824460d572424f499241a274d23d9453e23c90f0023b5361423886223237da39a237d9557237ca80a23439e8c23384958232569c922bf412422b3fd1422ae238222a4c21a229ca67f2290f34c227e38402248a6a1223ad08722294b9c
  | 7, 7 => 0x2f4659d62f30afdf2f13e79c2f0f1c042f06ec022ef47fa72ed41e632eb60a952eb601812e9ebd762e8a52352e39bdb42dfe0b262df494572ddc366c2da0e3fc2d8348ff2d81be072d7b937c2d6b837e2d5a60a52d453e6c2d4280f92d0afaa32d0a40cb2ce6912e2ca852e02c9e63792c981e982c96e9102c3bd8962c28d4872c166f692c0941f22c040c122bf097842bf053712bbeda2c2bab2ce22b8c8a472b342b2c2b3281502b27bab32ad183582aa03e222a64d6682a401a3a29f52f6329eb184729b40dae29a05d27299ccb2b29720e5729428e7229389c16293289f3291e87602919837329030a2a28ee4ed028e13a9228cc44c128c3cba3287e0699
  | 7, 8 => 0x34ba77fb34b03d1734a8d18934973bed3482dff6347ec91b346b376c3445f4483422d848342174ef341ebb2033cce84833bfeaff33b91ecf33b5ccbe33b067dc338bb35b337fe32833779558336bb967335bc49633561a5f33487c3b334862603347cfe33342d1cd333aafde331641fd32c941b632c9337332b299c032ab149332820994326fae183257e4a33248af44321bd14c32101dec320c9d0c31fb01bc31de38e231c0a72b31b8c46931b372bd318c9d6731696c62314fc28b30deac9e30dd4b8230c173bb30ae44dc30a87824309005fd307ab280304b7899304ac34d304775693037d97a2ff68eb92fd0c8bf2fcd65642fa247302f8124892f5f12a4
  | 7, 9 => 0x3a5674cb3a418e603a233a8339d2adda39cc732239c76a32397df25839445e9e39054ae738ef834a38e992ed38ddf8ab38bfb30d3897ea20388d58c6387b1cbf387afa25387427b038677129386345be38572f1e3843b1d6383e2d96380f69bf37d5595737ae6ca937a90f1637a5840b379eb14e37857ba037842d183777ce7237767af437726c51376d1d163763eca23760fa853741b5a3373acd8f36eeb71936dc378e36ccaa4736bda81636979f0f366e1764366673c736625d11361dc8d1361379c13602d9ee35f62c8935ea576235daa6a7359475143586eb4e356b247e355ef0de3552002c3546f112352aa7503506694335054a5834d76d8934d24efc
  | 7, 10 => 0x41cf5257418fefe441864645418488944175ff7f417568574150c3174137c60e4118d31e410c23cb40e5456540bff72d40b9170b4080547d404adef7403c2bdf3feadf753fd4877c3fb624253faf91b13f9c45c83f979fd73f8096a63f7f056c3f4436e83f0c55a03ee2ca5f3edba7753ec2ff7b3e7371593e0be63e3e0a7d053df6c3483de651353dc8fc783d7ad6143d682b863d443a683d442c253d0d26b23cf6ae7e3c7bdabf3c7912313c5e0d4b3c243de43c08c0963be25dd13bdfc4ed3bcbdd993bc471ee3bc203d43bbaf9583b90129a3b8d60613b7876ba3b6ef3443b6728543b515ebc3b15ac813acadec03aa8c61c3a93482c3a6067233a5e673e
  | 7, 11 => 0x4770e49f474921c14724e4f8472134e7471c5dff471883e6470eb55c46fb81d546f4c16a46e10be646df8d9946d8be1646c55a9846c47cb246a86c7f46a68bd7469e2a3b469835b94689ca45465f361f465dd38d465448fc46506ec546026c8b45ee488245db3d514599e16945907103455f305f4546c379452ac1f5450b60f144e497a544d36cf944bcdad944aa3eb2449b80e344838096445004654445b1f5441f8a4944189b0943efd63143d8584b43ad1b144375dac4435112cc4349062e433cf0e042fc4cd142e3b17442b270d042a335d642979f04429564db42955698428a6271427044c2424a87394230b15b422d56354211bf0741dc69c841d100bb
  | 7, 12 => 0x4eab1e974ea66ded4e7408034e644d464e2bbaba4e082fb24df0a1d54de0d0164dddb49b4d9b54504d74b9d24d512a244d4b567b4d3a3a864d1cf1064cd14fad4cd0dbe74ca4ab114c8a4cc94c72686c4c5be20e4c51067e4c49b7504c46c6294c12a8694be76b5c4bdb423c4bcf883b4bcc445b4bb9cae44bb49d334b90a9444b7e96c94b3f72f54b340fbd4b2eba714af064484ade106b4aa5a7154a7583b04a51c3cf4a40014f4a0301c849fc9cc249a72e4849742343496eee084944f54849307f47490ca55f48ea299748cc4d3c48c8761e48a894444898d13948716d11483150dc480d285347e7a3ee47e3883c47e0ea7747db8ce447d45d6e47b00864
  | 7, 13 => 0x55e183b655ded93655b754a455a41e015599daff55291b0c55180538550879e754fa738154e5b15254ced13e54b8ebb7549cc376548282335470a88254705f2054460b8753f5064f53cf1eb253c5fe03539c3a58538193295376a280536f4e6b53520f63533b744d5337b133532890875318b0d853162f4252fa393552f18688525e80ee5231f0135225069651f9951651f16b0a51efcdd751cc898151cc5d44518b1123518003bd51769629516fe49f516419625161fa2b515a864b515046e8513ce38f510537f45090647c506ea9ad50508d334ff8489d4fe4e1104fa47d774f858d714f5defc04f44cd924f31d25e4f1f27fb4ef4e1144ec9d35d4eb4dac0
  | 7, 14 => 0x5d7949d05d5d06d95d56f4865d53a8fb5d47866a5d3dfeb75d1a15335d04b9475ce537735cc7d1225cc73c245cbf660b5cbd202b5c7785ed5beaeb105bd8a2ae5bd0e3475bb07e325baf00195b8e86565b388c115b1422c45b0e79095a860db65a8459645a808ca25a7081345a4cf7d05a403e1d5a29b98159ef7d1e59a7e3ba595e213d595beb84592b44335926d4e2591013525903bea358b8410358afd879589a74695893a7fe588bcc825876b3cf5861b97a5855a2da57fca9a157afab61579f0f6a579f01275765ab46575404d4574a0518574363f957375ab656dc861b56b10e51567a1553565f888e565022e3561e655f5616d4005603c3b355f158c1
  | 7, 15 => 0x6413d3b063f2e36163ed221163ae01fa63a920e4639b41d763751578636a6b8e63549553633339b5630cf505630797726304a6eb62f21d3262cd7c6862b21ac86293d897628dca6a6287ccdc624d3f75623b3242623abfea6236ab6b61dadd846174733b60b5b05060a62533607d9c42606d431d605a76e9604cc8316046f308603d00b0602380a0601e9230600759e55ff1c0e75fe795ff5fd928bd5fd81f1d5fcfd4b95fc8ba1e5fc80eaf5f877fb65f84f7045f7d79285f24457c5f0adc7f5f05a9ef5f052a7c5ef7d2fc5ef2ef285ed14e9e5ebb5ec75e9a83825e8ea4885e4f78d75e4a17645e10b2335e02fe6f5dce36745db66cff5db2ec8d5d939d25
  | 7, 16 => 0x6b3953816b02b10d6aec6ce76aea14116ad223b36ac7c0e36abefd6f6abe90186a8b5c5b6a6b88446a5768d26a241c9769ff26ee69cd2bb869bee43069a87a646978b0ac696d61c4693d3cee689ab4506889c1bb67de9ccc67d6103f67d18d3867d187de67d17ef567ca0c2b67b78ca0678bea5d67434d7167346640671ef32067081fd2669fa2f066959b57668ee964668845cc66812279667d6d6d667246e6665d7c0566534c386635eab766343c536629ad3e6621781a661efc096614184665db05e665d16b5a65bb1361658ee4bf6567228b654089e36507f6fb64deb8b264968de2649312ab6474b92864729eff643b232f6438de886437a15e6428ba1b
  | 7, 17 => 0x736b20e9733792d372e4c94672d8dcce7279cc797273ef4a7259957e7212443971ed7ac771bdbe7b71984863717f7c15717509e57152c955714ebaa4714c4bdb711a9ba27106154070fc280570706f8b706315a47058a1c7703d975a703d45a7703b8bf8703b87f77028b0ef701e48e9701cd6d56fae8cc16f5e93596f4c13ce6f21a2976eefb1da6ea337256e987a6f6e6ddc136e64fe2f6e621cb46e500f816e4239d06e17dcc16e0491f26dd158ec6d9810126d78ca7d6d6abd4f6d55bc366d0f042a6ccdf8616cbf49fb6cb955f06cb5f6c46c9477e46c497fa06bd179f16bbe50dd6bb83ea06bb55b4d6baf96c36b8f1d006b59b75e6b509c246b411012
  | 7, 18 => 0x7aed19b07ac060d47abed50a7ab814647aa1c15f7a9f779c7a6e9b617a5e29627a52914279fe5f8e79ca8ded79bf7ada79b7266079b21ea879816012791dd5b378e9001678cad40378a4ec66789fd840788a5865786ff7e2785f1335784d23ef784c39b17811420177b8234a77ae1f1d77795b3577636cd87760b80c7738b63a773099cf771bdbcd77133a0576e194e676a1b11276a1a2cf76a1767776a0399a766bc615760ba73375e6b60375c1628d75bbaa0b75a291bd759e89ab75711bf975319e58752b5977751a02957506550d748ca523746247c67440dc4d74390aec742bf2db73fb7a3373e52e4b73ceaddd73c797e473a9b78e738f5a58736d8437
  | 7, 19 => 0x82fd97c682fd898382d603f382c0189b82b653b682b28d308299d2e282654400825e11d281eeba5081c8142881b60fca819c2a7d819035068179c8228145b6cd81398708811f7aaf811b324c8115dd0080aaaa64803944d27fe61f367fe1767f7fd609037fbe68c67f9664af7f91988d7f8d28227f8a06e27f31a4c37f25d0557f09503b7ef646b87eefe05e7eea4a887ed9145c7ebbd1767ea826957e9f3bb87e6ea0617e48455f7e3c2ebf7e343e857e18736b7e13a49e7e004d437d7f19107d48e7d07d1dffe67cebd3be7cc1ab0b7cadc2ec7c81f2647c77886b7c5aa2467c1eee3a7be7d91b7bcf57037b9ea2947b9e4d777b215b757b0fa6f17afbd954
  | 7, 20 => 0x8976929a894fd3ca894d1fbe894b2f68894a86dc8934b5988930ce4a890585a488ffd36788fd51d188fc2c0088de8d8188d76a3488bb8f3588b1146f88824c3d887a647c887a56398876ecbf884eb4c88843bfcf88020a3e88002bd387f6c54c87ddf20a87ccdf0187c1696987b70a4187651e2c873d1db086f8c29386d59af886cb20d886c7678a868cb118865befc186467522861697d98604cf5885ff435e85eca06985a745778591cbce858e34dc8564050d855cf4388526004e852295e5851a5edd850b341a84ecc1068471526d8438965e84321f1284272dd78424fe3d8401a2aa84014cff83ef7ca683cea40983c1c26e83821e1a833a6650831739e3
  | 7, 21 => 0x90afc53d906c1d3a9058972d90501a01900eebaa900edd67900a9ec68fe1daac8fd69fad8fce443a8fc2cc638f8f491b8f7e52208f612a0f8f5fa09b8f1cebd48edd89158e95a76a8e7933f28e68d3328e5ac6a28e3cc5698e20a6bf8e0d415b8dd76e6f8dc08c858dbb97518d9e4cf58d94ea428d6947e88d624c058d105a4b8ceadff78cb46a808c9949928c660fa48c6137e28c2c07628c26c56b8bf746218bd9b1248bd0db288bcfedad8bbbf7988baad8018b75944a8b73e7308b60a8f08b30537e8b237a138b103d9b8a7d19c78a766ae98a68d4b68a51778489f8cd1789f01e6889c4063789bd57ec89b3697689ab8d84899e2f5e89834985897d8e7d
  | 7, 22 => 0x97df6cdd97cd75ab97c200139788413b977dfa859775862f9762cb689761daab975b95ca9751c8ad973546899713e3a996d1624a96a96f5a96a194f3968d47c2965e1c719655e262956f8fb5956683d4955513b395394ab89521684095102c0194f418e794ae8465949e503e9495785994823a249419281093f8e7c493f0135093ea2b7493d2f30f93b9fda59384347a937711fd93606c5f933e1715932dd5ae92ed12bb92e31e6c92de7b0592a0e9c9929c87fb921c4ea59215f85b920bb6b79203e152920209e891f2180c91c8097291b0e21c91a8558f91a53ca091939a02917bedc69175a8e59134befa91346c9a90ed6d1b90cc3ae190c40ecf90b296d3
  | 7, 23 => 0x9f8fc7069f819aeb9f73cf819f5ac9349f0bfd5f9eee541a9ec23ae29e8cf4149e4f2a8d9e41182c9e10d1629dff2d2c9dd987859dbad9f29da25edf9d9b973a9d94ab029d524c359d4062b59d323c729d2e1e139d045f129d01b6ab9cc820cb9cc6b84c9cc3fd319c86d3249c86af699c633f389c534a499c5121dd9c353fbf9c2bdace9c1309199c0fa9ed9bfa99cd9b891da29b78abf39b6154919b364fea9b3070669ade1b6c9aa802bd9aa221529a7e507b9a6fbcd99a5bdbb79a2768329a21855f99da05f099bdee96997d04aa996a5283994398cc98fb2ee398cf8ca098c6191498a5c649987c1feb98693da898402163983aec7b981dd2579817de4c
  | 7, 24 => 0xa693f05ba68920efa66e2f4da66ce533a64e3b79a6481916a60decc0a5fdfff8a5e68165a5d12180a5c90d66a5bff0d2a5b8d73aa5b3a84ba58ca898a584478da580cb5aa57655cfa5293230a4efdc20a4e4d7e0a4dde542a4dcd29da4d6d469a4ce1ea4a4862a73a473b87aa454fea2a4295c5fa425378da40bbb4da40374c2a3f8b5c7a3a15a73a377a8a7a3593dfda350579fa343bdcfa33dfe58a33bf427a330cc03a3037500a2a499b2a264c77ba249ce01a1f89570a1d7fd97a1d7d9dca1bbef60a17d0541a1498f86a13a1999a1306ffaa128405aa0e9d39ca0e761c0a0cd9ab3a0bb177fa083d836a077e2f3a0617f9fa04ace5fa01813639fcedae4
  | 7, 25 => 0xb10ba83fb103afc4b10352efb0d37b4bb0cbfc68b0c5e3bdb0b24747b0ac9ee0b099bdd8b0811e41b07cb9c8b0704e66b02525efaf8112a2af4e0502af3b066daf0f9397af0319f5aedbfcd1aebf71e2aebeb821ae73fd12ae609c03ae593a5ead9541acad45ce84acd48d64ac914709ac7961d8ac6c445eac427ba6ac253927ac1c9e3aabf5b9ddabb28551ab89b44cab489365aad32c17aa9d2e4eaa9caee6aa76de3faa3db88baa314967aa27fedcaa202d7ba9f3c6b4a9a6cdbba9804178a94774daa9344c0aa8ec9713a8e769faa8dd013da8aecd3da8ab59aca8a51760a84d2884a840b80da83aac62a7fe9f8fa7dd3d04a6ff94f7a6f24faba69d66c9
  | 7, 26 => 0xbc13abeebbe15512bbd44f38bbcf1776bb92832cbb8ecd87bb7b0079bb5fc84dbb566d80bb561b9aba7d12efba49024aba43a28eba25dbeeb9f19f52b968c63fb92b3997b91f14e1b9083e6fb9003726b8e8009fb8e72420b8bed246b8aa0e55b89e3e22b85a022eb845e543b807ccdeb7cbe967b7a4bad2b781ac58b7416241b6e1846bb686afd0b67f25d2b640d69fb6265825b5cd14f7b5a32078b574d216b559be2eb51fdbfcb4d56c28b4c9e351b4a90f38b48f4924b476d2c1b461d67db455c2f0b446c4a8b4273971b33c8ad1b2fc2c95b2fa9166b29d58e3b1f037ceb1ced5ebb1c2ff36b1bcbe73b1bb4d05b1b67992b1b0f06bb162edc8b13ab043
  | 7, 27 => 0xc6af3317c63f237cc63d86eec60cdab9c5fe81a1c5874c1bc546c32ac51b5d63c4f21481c4e0b1ccc4d4dfffc4cc1478c4b9061bc49030a6c47a480dc459b73fc4045b33c3b97eadc3533e16c34ecb5bc310ff20c29b8d0fc2906984c26c07c1c26ac619c1f48217c1d64d98c1bc5af3c1ba631cc18830ddc17b78fdc164b26ec1618f42c15b09bfc12346b5c1065b16c0fc5b94c0ef836bc0de5671c0c3924ac090be7cc068f321c0355850c03311a2c021e8aabfd4ff32bf96fd75bf31a96bbf1af8b4bf0ddce0bf0cecb9bed59a59bea67ae0be68cc5abe44956dbdd7fb41bdc4a723bd8f95bcbd758a18bd2be40dbd19dbc6bcd29b33bccbab5dbc6b3080
  | 7, 28 => 0xd08a2323d0708f40d052781dd050fd1fd001889acfea1eedcf6e674acf684926cf642739cf4b55adcf3e9b44cee25172cedbed26ceb6af2fce33b469cde52b74cdc29fddcd7e1684cd769ebacd2b834dcd217d36cd06ab9cccdb3a1ccca65d58cc9964e2cc98a1f5cc8ef856cc69672dcc453f00cc44384bcbff66e0cbb340b7cb742f19cb720982cb56b244cb3cb917cb31214ecb2cf32ecb20c785cb0f3a79caf033bbca267298c9eb7c70c9591932c945e896c940c14cc93f43d3c8fd0eabc8abca70c88c7ffcc85fca76c832c23cc82ccf4cc814f69dc7e92c77c7a8319dc7865017c74df4c3c7362773c7140239c7104808c6eaddb1c6b92d9ec6b6d687
  | 7, 29 => 0xd8ba2634d81a2197d80442f4d7fee561d7db723ad7ca837dd75ca3d6d7543ae2d7320dd9d7197a57d6fcd054d6ea3ba9d6c60582d6b2884dd66a029ed6433e3cd631f0eed5fed1c1d5e42613d5c02cf2d5a7ebe0d5a7955ed5a3ff11d5930b90d5895178d580116bd56a0fd1d56899c0d4fea7d4d4fae6a4d4ce6cc9d4c288b6d4a57167d48cb046d453fd55d445b550d43fc643d40ecd18d3deca12d3916e63d382b094d3540291d33d0a80d3233cd3d322062cd313ca50d2b9af4ad2af468dd2adbaeed2831df3d27b0d90d25c9d3cd20bc50cd1fd953ed1991136d1966c91d18ade82d17c8649d14adb21d13923ffd10df287d0e18a6dd0d1da47d0b55726
  | 7, 30 => 0xe1f4a98ee1edc763e1e5382ce1c6abace1465432e0facf50e0c7efe1e06766dde05e00cee0572030dfd3381ddf8901f6df678cfadf4f5224df48147bdf4421a8df196c70df0a03c4deb91a25de9855bdde8ac5eade6f094ade4e6caeddcdb03bddb2754cdda3ac1bdd73fdd4dd68b5b0dd2c9caddce8ee2ddcd7d186dcd795eedcd10eefdcbdcbc7dca2e79bdc856c7fdc4894e5dc406875dc3b052cdc0d6e21dbf037eddb956352db8d9255db8b9f7ddb797435db35b4e4db1e4a59db0667e1db0525a6daf91653daf2a816dab835f9daa79e62da88bc5eda834fdfda48e5e0da477606d9d2856ed9b7fbabd9abe65dd9a04c3ad92316b6d8ee8818d8e52d63
  | 7, 31 => 0xec41a45eebc62532eb86a348eb80f110eb5115c9eb4dbe4deb44baaaeac2e4e3eac2a31feac074ccea95d79aea9031c7ea58e57cea0e5c00e9bd36ace9931422e983a793e96942c5e9625044e952a6e7e9355740e8c0d921e8699d47e8546942e816dabde7e2b9b1e7dcf56be7c26592e7bcd97de7b3b557e7a0ef01e79e89a1e76204e2e6f88350e6e3d952e6b50c6ae6b31ef7e6858648e63b3794e605f8cbe5e062f9e5d46adee5cb52d9e57696d9e5320d9de5254f2be4f29e09e4ea1fdbe4e688bbe4a60a0fe4a5dab0e3fbe771e3efa998e3be8726e3b88a8ae3602615e33987bfe30525dbe2b7b545e2ac7e6be28edd40e2400cc7e228c061e20c5bb6
  | 7, 32 => 0xfbc427e7fb7de504fb52c66dfafd7ea9faf78a0ffac37b8dfa7d57ecfa5fd0b9fa40d9cefa279c3ff938a25af935edeaf8c3fd19f8b52778f89fb04af7f4e5b5f7f4d772f7bd7027f7a0075ef7922b99f7629b8cf7326af0f72e8b46f71fafe4f71cc33ff6e807eff6b0fc09f684d3e0f6019bfaf5c8a72af5bc21c1f5467469f4e77458f4a3e523f3bb8021f2b72ee2f29407d1f2827188f1f54038f1a36c1cf192ced1f13a4c58f1214d74f0c9de6ef0b82bb8f070d554f02151fbf013435ef00cfe7df002c0e2ef5160abef0e611fef08e7f5eef68c10eeae9e4eee8b5c94edf4c5a6ede984bded6362bfed088ff0ecf45b25ecd6099eec64e372ec5a1977
  | 7, 33 => 0xff48c573feff9804fe99b856fe8f7e6dfe85eb71fe3678d3fe1344a7fdceaa2ffdcb56e5fdbafb17fdb2dd24fd4063c2fd3b0dbefd34046efd2b9df9fcdc051afccd712ffc8e6499fc817548fc7fb5b9fbeabbd1
  | 8, 0 => 0x147474a8146ba58e13a53d6b13655972131f7df1122c844c120158bc11e4b93411e47d9c1147ecda111eadcf10f09dc5107fec230fa167560f2c21390ec4e3590eb8ce0b0eaa8def0e91d6070e1e09110d0bcd0f0cd76b2b0cc835e60c6122900b32484e0b1fa5300acdb5370acd14a00ab8c1990ab47d0c0a9ff33e0a76f77f0a39ac2d09c074d0099997f408ebb1c0089e561108743952082eedda082ec85a0820b1fe07baa29c079005a10787f53e076984ea074643240739549106ea94d206a3543f0697c630061ada35055de4cd054bb98504b12887045c266a0419bb5603bd77c4039086ce038b837e02cf878b02ba284d022beda2016e6ba100aa4bb9
  | 8, 1 => 0x318c9d67316f6e003083d803305fae1b302e58b22fdc50ef2fb7005a2fafa8e02f8e8f4d2f3483ed2e6398882e42e6322cacef0c2c3f529e2c3b72f42bf9796d2bf4ef9d2b0e83a82a2246d82986f63b29767f77294a139f28f9a02128c867cf2817c88727a0ef7f27339efc269fb67f2649f7a924c9cf5f23bbeb802390929223317c97230a1e752215779e214e8c0c20938af6208dd8be2083415920640ac42023f5f42013f7481fcf8acd1f019f701e762a731de052241d6150f01b665e2b1b5222fe1b0674a31a8610321a84e4be1908cf1f18c72253188ce5741735a80f16d3935a16146e5d1533ba4b151c1d8c150ec2aa14e01fcb14b69fc9147d4bac
  | 8, 2 => 0x48d05110488997e3486da4f44820d57c48097d0047e02910469e2a3b45bb74dd45b7ac42456958aa4561b8ea45237f79446e740b4425aaaf43d1633f438f8170432ff053428efe9d425f2ac441cbf2d74118194640a4db714034da1140171a6d40108e773fe011bb3fc10d1b3f7bcc053e60a6713dd5d5d53d8e844e3d3018093cfb59403cf1cf703cd54c583c88bab03c7912313c71d06c3c532a943bfafa423ba9610e3b6387dd3adfe42b3a83587a3a7958593a74ed063a2aa19239e0db5a39c6601239b9740939b8e48e383b272637c9c3fb37341bcb3727e7be367e2d8c366fe84f359595c535489a2a347bbf683392d31f334360813247f56c323885a7
  | 8, 3 => 0x5f7a3fc15f24457c5ee842765ed78fa85ea9b2d95dde7a765dd0b3515d49daa85d285faf5d1aa7b05d18de3b5ce9d39f5c7785ed5b9905c75aed17a95aac02b65a8553de5a6b723f5a6b63795a624b4d5a3d661c5a0a1eca59ec566d59a30e0f5958886658e62cec58e0a964579ddafa57558e4f573dc8ce56dd3ff355db8742559bd67855360c5055222a2554e57e97549d42cf548576945372a277530ae16652f0ccb051f6229451f16b0a51bf64285182bcc0514e0620513ce38f5136fe9350cabd51505e21d74ff0798d4e95a9bd4e92dc5a4e9130f54e2bbaba4ded082e4d9e35834d73fffa4d5aa7734bdbdedc4b41f44649a72e4849a27765494ae9ca
  | 8, 4 => 0x76190b797506550d7500ffc174c6474174c30bd374193d4e73b2ed3b7388183c738270077296cfd07203962c70ecac9b70c7e10670ab036670855e686deae0596daa9d9b6d591b2f6d1c516d6cb5f6c46cb26bb96c84b6206c757b266c4220756ba3460b6b3e00636b0314376a9de1476a8b5c5b6a780c2c69bd24c569a6cccc6952dbf66937f48969167c38685973286811789567a8b2e96794da4f6764cc516707e96a65602ca664b7f46264af2ede646bfa526428ba1b6413d3b063fddfdd6399af826346a56262645202624d3f7561f6d27b61b53a8e6148c044613f626661333fd560fd3b1f60d1580f60b814906069e45f6034a2615fbc9cb25f9ab984
  | 8, 5 => 0x91be052b8ffdc2928f612a0f8f4d25cb8e68d3328e46fe788dc528b18dc2da5e8da911578cf552d48c661de78bad22d48b6c703c8b46b88b8a786a8389f2990089c516a2894fbe7888485bfb87730584874b8f20872939d686676df98649cb3d85c9ebd58560cba68527401084f8c50f846ad76e83df29bd83c1c26e82fd898382d603f382b4482a825e11d28233feca8227e82a81d80f638166f3aa80dc6fe9804c5aa37fe3fef07fbb106e7f7a16fb7efb605c7e8b31077dd934ea7ceaf6287ce874927ce1451c7c2945ad7bec75477b5d56737afb30307a53ab2779b7266079942a16796e0521791712e278fcbddf77974a1f775d16b1769170427644adbc
  | 8, 6 => 0xb686afd0b5a232fdb5462c80b3d702d4b31ccc2cb249320fb0f4c0c9b02e3511aebf0656ae12d086ad6bfae3ad362381ad1e29afacf8079cac656233a8db958ba87a6be5a840e5b1a7c2fbaca727ad92a6a53011a66eabf9a5a19c53a41ffa6aa27d0eeaa1b6e9d2a180646da12ea253a0c242fba0b3da36a05d83d2a024cf9d9fd4a8919f74d70d9ed85f909e13219d9e0b503c9c32e4659c2bdace9b9bd1129b62afc39b474f359b20fff49af766289ad42e429a14dea999d4fac398c1f72a9840216398147f2097cade5a965df89c958a83f0956162509559afdf94d4f65d93c8e8e9933fa714933170ce92e6c5f892db3fb992c354ad9211a0f591f21f21
  | 8, 7 => 0xe58e05efe5320d9de3f8213ee33b0b8fe2767f55e19e2eb7e1864986dfa49711df3e3115df0a03c4def2214cde7b5488ddf97ec1dd53c111dd0ed021dbff3759dad5f514da9e41b8d9f1bf8ed9321f3bd8ae4221d890fd71d82b7faed8105caed5f77e77d5c7ff2dd584caa1d54d1745d4a2c0a5d449238fd2af468dd21f6dd4d1e411f9d1d0e4dfcd0e3977cc9528e9cc20cb57cb8c978ecad21e93ca61fb61ca1d13afc98f21d2c9420fd4c8c0996ac7916cc1c5d0f67dc34f49fac2e4561dc2cd7433c2a1d1f0c14197e7c03061c1bf41d505beb87532beb30845be119559bd50a77dbcead9b8bbd44f38bb868077bb35860dba2f7d93b931e5ebb72b7cfb
  | 8, 8 => 0xffda6a15fdb8b21efd3fa9eafb4a6e9cfb0b694ffac139c4fa9cb574f81de6cef678a2a8f4a3e523f3f8b7e8f1d8930bf120939cefa7ec47ef508a3cee2bfc8fedf40bceed2110abeba892e8eb8ca86ceb4dbe4de9a74482e7aa4091e5e062f9e5bf2ef5
  | 9, 0 => 0xeb4dbe4de7e3daa9d0f9f2e2a98d55be972b607f8f3271f6894c85118649cb3d7a30672770706f8b6d0235a36106611b5e4e04b84d8e30d03fe6b3ad246efac40617a70d00b358a7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x346a8806080010094038c10000101407180000002100a200000aa68014600000000a0388000062988011800000031480202001282081c600000010520080c00000244010100000354802010000000000000000000202880000a41a2209800000020006201001aa20814600000010c1008100020128091820009504841300ca99009192800000008004880c000000000002800912100e300002884881c6000054484028c03906a99020202000002000e202001b24002460395310123150000000100091008018435480301
  | 1 => 0x1aa2001460800000002004080000192641000000004841200002a0208146000035441038c0000a219207180001442040e3000002a0919260000068d5200c0400a019203180000c810012304000aa0501c6000021002038c00006499001180000d910012304000004000c406006550c100c10006400407180720d910012404000000101c400001040a038c0000609a0409800010942040304000004000c40400000000384080000202641000000041080202001b24000c602004350c100c100000120209000018835440304
  | 2 => 0xa20101460000324c8100c10000008009102000001440a200000004801c40000000c821080000a298203180000940180e300002182002460800514c1310c00002a82442980000060280e300000004020a4060005841028c000040a1060980001502040630000000000000020000006028800006402464980000000000a1050030a6a9006020000890038c00006aa18201820009004841300003188488060800000060388000000108071000000000000003000006210040400001083048000020014071820000224006300
  | 3 => 0x2906081c6000041100324c0000002106290072119354404040028a60908600000000000000800001080110000055048c9300000000000420a0025011038c00006aa0a401808000000000006001b220014608000440a038c0000480040718000000414802020002c2081c60000000d120080c00002006490000141314c4300000820301c60000354c8100c1000a0908071800014432402300002102002460800000c8038800000020840101800151400e300001b22001c6080065440028c10000002c401018004003812304
  | 4 => 0x12a0881c6000021100324c0000a01920518000040058c8304000220301c6000000806028c00000010082900800020180e300002306a90060200504c8038c00002a82207180001081000a304000aa091026000032040028c10006492207180000404500e304002b0629006060024490038c00000020840100800c4048c5300000824201c60000000c8028803100d1aa20202000d5104c4300002a06480c60000460d5100c1000001a24010100000240062000002c809086000025440048c10002001409182000404500a304
  | 5 => 0x84a104080000012204800000008007102000003244020400000001002060000011038800000021a201020000000806200000002001440800000d0204800000002a0510200000000801010000000004204000000000840c00000000908180000520c12040010a420046000034490104c00000019001100000951040e3000002c80990600000010520080400001900310000141420c1300000006801440000540c9008c0000a0192071800011935480301002326a8806080021484038c0000ca99020182000511400e300
  | 6 => 0x20a202000000001840c00001a0401010000031480201000004001c402000010532080000001220710000000424402040021a200246080000016320810000021020102000001040a200000000918a40000000c1028810000020242100000000000a100000004a024408000000004840400001020710000000344412000000000000008000000002840800000220510000000000c8100000006480440000424c8100c1000000000308080000320402040000009190400000000003840000000140710200000048c1200
  | 7 => 0x1aa2002460800000c832480000001826410000000058c5204000006098840000000003044000000000420810000032441200000002881c40000000c40388000000282861020000034006200000006298840000000c5104800000010a01100000001040620000000689084000042440038c10000002c60902000003040e200000004281c400000014831481000000a0071000000035440204000006082440800000c90188000000182051000000010484200000004081440000000911048000000182409000000000006102
  | 8 => 0x3106082460800000c5038810008488009182000003240a200000008298240000000d1204800000000040880000003240e200000004001c40600000c50288000000000050818000000004102002900b18a6080000000430410000018a07100000400590d30400000428144000043440028c10000000064880000003408520000000001082000000081018800000018a42100000002500e204000000018a20400001453208100000082071000000021484200000008690040600000c42008040000082621000000030484200
  | 9 => 0x2420800000c5018800006a0800918200000410c92000000086024408000000041440c002002c849820000031402200000006098a408000014c424810000018801100001091000a30400000001a220600000d502881000c49aa2018200000404c4200000006081c40800100d4048c100000190091020000041081200000004a18a406000001221480000000246490000000204412000000068082400000014c20080c00001a242900000004350c204000006080c40000000000084000000192421000000031480203
  | 10 => 0x18a2000000000320410000028a86102000000000a104000000010a20000000000184000086880071820000043480201001aa848806080000101314800006488009182000004148120000000629824080000108028810000019005102000001540a204000008a01c40800000d1028800006aa1a2018200000424c5200000004a824408000000a0488100000228051020000021081200000008a98240800464c8100c10008c9922018200000420122040000062824408000000e048810000019264102000003140a204
  | 11 => 0xa498a4080000115314810000018a84902000004241220400000868144080000000310404000000062881800004240e204000000001c20200000c5434810000021a0910200000450c1204000008499040800000003244100000000868820000000109104000006a824408000000043440c000021a0710200000000c91010000000210208000000031441000000006088200000000c110100000001882000000141320810000000020880000000008c10300000000802080000000038410000019209102000000000e103
  | 12 => 0x3040c0000212051020000035012204
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2c14090201010040281c0c04028100604018000002000000200
  | 5, 0 => 0x70803e1e0e80438130986c34040c8602e120b054140b0a04c0812088401e0e0200c1a0c
  | 5, 1 => 0x20c460070d8bc5c0916850581a158a830290b0a026271309414240a85846100c0884204
  | 5, 2 => 0x98bc7c041e8f00813180ec0e270506074391404c14041c0dc6c351a090660c0b0546424
  | 5, 3 => 0x118a402161a01004132404c08221011c3646228600844219081441020ec0240050fc0818
  | 5, 4 => 0x2a80460540a858a62e08010685228830262b088103807021409e4e26914983f259289249
  | 5, 5 => 0x97c2c342b0107c5c13978261202174b8362d8804c1e2d0fc02591f160ae56098102c3e
  | 5, 6 => 0x2e05c4e3f101b8c027369b0d6181387c406a348f0d06133810cc65320f44e6305188c260
  | 5, 7 => 0x19050ea430b81030540c0103074178242e1a399c83862348581871178043a70378bc4800
  | 5, 8 => 0xe97502803f8682a363f1f4a87c2d9ecc47a248a00875101e4d4043c1dc144500858ec61
  | 5, 9 => 0xea2840894421c5e0a0a9784e154302c4001300402c634286108180b01106804100c7a47
  | 5, 10 => 0xb0892404429c8086448829202e47938861c31238a88d2384c4e3646058146e42828028b
  | 5, 11 => 0x3b04c921a20a581a0a228c0ba952d938241f218242a1d2480c36810a2503093020f83004
  | 5, 12 => 0x498138120a98d360a24a692c0a0a070b899038a06c274c0600620099e5049702028e811
  | 5, 13 => 0x4e004506a178885ea150010b8020d00c262f099253e6602278341814010e00a0208ca89d
  | 5, 14 => 0x1029002275126008130c28c3e5d0684c268c2709d0203399a8682f008ec3a09122893081
  | 5, 15 => 0x548b938140d00c024d050340204481a86c9b080595061208a14e3653068142052810081b
  | 5, 16 => 0x1181014740089c123e020915a120c2b034700a9584e9a0506c14ab1384c40aa051980821
  | 5, 17 => 0x48bc3c64308548a26180709c0a382b83e1513858027013828e66a049d0242f0a9244c01
  | 5, 18 => 0x15e2405170200c
  | 6, 0 => 0x208f95ab7098655a3e049e8bab62f2d44c142ead07cb3592c4c804212c0f221099708a45
  | 6, 1 => 0x3a0497cbd17abc56b9360f828141e2f1761d09858143e1e9157444092b414155b2e57012
  | 6, 2 => 0x4732992c8330f84e2b2a31c38c61f0718ac40d0588ac361284268c6090c34bb601c97eb8
  | 6, 3 => 0x5dae07a4d12b447cd01f2c5663e67aecf2ce09b341ccc1f04c1270130a8bacb642ecba0a
  | 6, 4 => 0x98502cc32db6506c82f0f16eb766b61a6d70e0f438d66aadda83e022c4f28122b4da4d1
  | 6, 5 => 0x681181c4e2e2e9c0b76fb78261b5c029bab95884c4adc270f9b6da0d068ba275f2d47c15
  | 6, 6 => 0x731dd7a160d205ca091a0f8360e09b9002bd5a0f9c6a7710f824b41889c02e01f0856ee1
  | 6, 7 => 0x689e5865d0504dd844552edb2e009badd4271f395a60c093a5d03e0d2c590d15d911ceb9
  | 6, 8 => 0x7a099e6f2039ede22f780389cd058a404ac202211dee85e971d4e810990c00a093b9da5d
  | 6, 9 => 0x67049f0d5743ddecb10d0f82e04103419c0100bd4f2667004c083b27addd06d1f3104c7a
  | 6, 10 => 0x4bfcf4d900bf9d2b40c388b6e773005622b7e96c24fc4d93d02ad071e9e8fb6f3e9f2b4
  | 6, 11 => 0x810287c3c5e91968f7743801cb72e912025d5ab1df8de09ad200015c2e8564f5b0597613
  | 6, 12 => 0x83415a23e7b0381cc2822e0342636ba14e4672bdcb6b85da692c206040cba145a04d7a10
  | 6, 13 => 0x852e56e1f6caddbc2158add76d80242610b405011d046092f574bb081989d0583b78241a
  | 6, 14 => 0xd43e1c2158838db0d10bcc88c51f1e826126621014295a431d413858f8261422c107ab4
  | 6, 15 => 0x6f3844e207a924bacd1f152264d0d4484a2b8889802131f2f44d1017c28f2cb1f2e4da2f
  | 6, 16 => 0x51ac4bb1a17c10f21a2d861a11959ac5b0ec021701c0a8c0ae2f165eaee2a4e27139a114
  | 6, 17 => 0x6a0489ece23052423e22ae89c3d1f06994266c4823ea08f310571d8e31060b33d1e9a11b
  | 6, 18 => 0x5dae409245818c78260986a471600ae4783c56880083e0984c4abb159e610b4231382722
  | 6, 19 => 0x7310120e4a970ba257ab9da0bb0a89d6e5e3c8f8423e22099a3265e2f1d1076a3aa4a3e
  | 6, 20 => 0x1400576ce2e8107d276802842c4178622c131ebb47c1209099eebf5a1703a661e8f9c6d8
  | 6, 21 => 0x85b81d05b5ca6c44129534e52b8932ec4cd503bb198451f3dc4a13512609e135d805b728
  | 6, 22 => 0x1f4b577297896c283e2b84c26bb5da11892c1f33036bb09aec560113379640a0fcada22b
  | 6, 23 => 0x622ee34f01f4884e491f2f1892f128987d2e5a378b8bb5e8f82c211f1cdfcba8a068346b
  | 6, 24 => 0x9b4176bd222d0085d00b54f4c8560f988135d86a52645fb6002e8684544abb1f3f8503e
  | 6, 25 => 0x8c2e07cb41f2ec203e6cb604401573784cbd2f16d885c88971883e1f1166330232c47c27
  | 6, 26 => 0x5c0f179200d2f58846670507c6399c1419207eaf56932900043e2205028cd0a1e04d083e
  | 6, 27 => 0x10869713455c142c30022c49eca3d444e92c6f0a02c148e0108ab1608f84ca75a48da069
  | 6, 28 => 0x180fa48725a09c4e42690f976eb53cd8086609004ba499ac2c9c1a12af41225132edaae0
  | 6, 29 => 0x5ec45b0b02b16d2011332d01ef65b9e964186ab62161f1f068301a2e05d7a9f5e8f84ccd
  | 6, 30 => 0x990864ee81084c349a090f81d3870041723d6c8f88a04020f99cc45d8625a2610cdc7c13
  | 6, 31 => 0xd06a46be5a2f44cf79c838a8122d2dc7c1a13a85ca2f63ae962cc620fa063c622f1f263
  | 6, 32 => 0x5da9e5ac030099883e228a03ea3822e16e258b0107c3e62811701a23010f21f0b048ba22
  | 6, 33 => 0x80220babb68068261a67124c6bb1e8bc3454688ee38276a3456f1a419749d3a2eb298a3e
  | 6, 34 => 0x10849953d9e422645d670515abd459747c1c6ccec7c64798f9aae8233cc881a6206a40c4
  | 6, 35 => 0x2db98f4f98b918b6af7b97154040ec60d45b628f9b02f72355763e00cfdd33e30a842630
  | 6, 36 => 0x96a3988130d09826d1229b5e016680acc6e809a31685b9d199763e2ed060ae05a4716340
  | 6, 37 => 0x62094881002335a05d1eacd42b12738832bd098e97af0399aa84120533a7c431f17488b4
  | 6, 38 => 0x3c8c028d05c0f962de230528ad133098341334841c63e20c2802fb80804421215d11b743
  | 6, 39 => 0xd1147cfc3d071683c58074200e7404c843e94d1836130504dd85b83b82713e62341a23d
  | 6, 40 => 0x6c8849c0453aee08a15a2f572211f2ed80179951c7c215a5085f0b682287ce50b31c1ceb
  | 6, 41 => 0x704826b70d84a1b0b1f13962e3108c0345d904144e4626385b8de9c1759d0406c81e879
  | 6, 42 => 0xc41d6ebb0d4696e5d72378baf36a8888c4f18aec29031f2e616f168051902756bd020f3
  | 6, 43 => 0x66b54ba0a741107c105d8f954b7303410a3e1f0fa702b5dab4307a274d690c42a011d707
  | 6, 44 => 0x20f90c3b0b1180e6a0c05154300aac47cd067416303c1f0f96e4479925d6270c0f9e610
  | 6, 45 => 0x53828b8b7092f5d046093f5b05d5e861aa04098ad80044d25830e60b2ed7ed509899a0d4
  | 6, 46 => 0x233548ab76696c26810e525c0d52e2f8262b272ed77091380650d00704c242f5c055763e
  | 6, 47 => 0x33b5502bb1f32dc94c090f6914b71028130b5b811741a1e80425272c939721d0232e9456
  | 6, 48 => 0x8e0f434e4022ed6f29a1024bac5231987cec1f4647cf60d0f8f4e80d481e6bb740f9aa26
  | 6, 49 => 0x640848ad51d8381cc7750f969410091a9c5da6c8ce81015c8278131f0387c730a8399c6a
  | 6, 50 => 0x1f48434819993414eb04b3a123e82b5414bb0d2b5aa4222980427d15ad0523e2ea8206b7
  | 6, 51 => 0x15add76915eac69e2e230f8ba3e5d9748c46778f84a461f3a0a8735eae89ef015b800813
  | 6, 52 => 0xa89769885ba1a2d51f5463814828f8092513540cc2f5a389700e0504db2166f09970b4
  | 6, 53 => 0x810297a1b398f84e6a5a0f808135a2edaabb732d0c12f1e848babb6c1e5c7240b36d6efd
  | 6, 54 => 0x5507c7d5430aee2ecc1e8adbc46a987644e510b10374a5b974ba3e7a09554d910976a42e
  | 6, 55 => 0x300f974cf6ac7214bd271187c601f028f4b89fc9c5755538381414741e8f42b15811e917
  | 6, 56 => 0x86998c4232d260bd2738c02a75bc807c1312c5d6882620f8da041f095771860a59e2bb
  | 6, 57 => 0x13aad7ee85bb11c0275d8107c3e6c3d0f43e052f45c4e1f32d90d4132dd8ea99184c285d
  | 6, 58 => 0x1f04c28d60b2d1a80a6204009175a108880953858262f1f29d91045c0d17a2658981bed0
  | 6, 59 => 0x103cc5e3e6a1a576045a09c24d50831177581709da0bb06159fa1a1f5097b575a5588c3e
  | 6, 60 => 0x6a9157af35a17554aa13174240a143916e3e73aea6aba094a002aa5fba1b204622041c0a
  | 6, 61 => 0xd6660bb1f2d16879550f5aa416219989040d0f9685d5b8f82ec471c11e0016f04daa01
  | 6, 62 => 0x980608b85126294d6670287cbf5d805e6c415ad175180911a48bb81bc606b485ba05c2f
  | 6, 63 => 0x6205026b6053807c3e8286a9441008f83401688f48d2d1f3387c465a32970d910175d101
  | 6, 64 => 0x13975042640975775a5a1103554054fd7a140832db0257f8f87cc80b395e6805da30bad5
  | 6, 65 => 0x143e228f81421053a47c80
  | 7, 0 => 0x7884c244688c10245d220f2bcbd79ca244ccaed7216f35dd6a7f3f5b110f43d27d6e7d3f
  | 7, 1 => 0x64119d8448689826c21e3447d618956962cc3d2e2c0d027bd4f444b02fabee67313cf55f
  | 7, 2 => 0xb22e034b38a8f5895b68508f4445eb2d790bad58e1ad0b13919021684360c2b5b9ea847a
  | 7, 3 => 0xb11e87ce376c899c09b34c1a6d091112b91909c7888e0099e9c54b3d0f6bc3e27868f565
  | 7, 4 => 0x822e0f50d689e9a43eae32035385db8d855a80d9da13f6813c2719af08630d98d0949e7a
  | 7, 5 => 0x7b342d0b4820989cf33d2dda138a1bd584cb093ce167a85910267a852c6c519b28f48c7a
  | 7, 6 => 0x9d379cac263d825b6261321c8c7adb217742681e9c046224799119ae176bd69701ea4446
  | 7, 7 => 0x3d2f2461a53c89a07ab193c341a7942c42cb8f3ced4fa62ae88c445a42c4cf12793c2763
  | 7, 8 => 0x3d436d24f7002442cc3d5ad8ab4af3e09eb470111684661345a0fab1048244f04b224444
  | 7, 9 => 0x682dcf5639f3899c4627c347d5a0d13dd8c879c2cbb5e712e88812a532da844701e9de44
  | 7, 10 => 0xa1b09f64f274fdbf0175db09ecb7b84df56658ad17e1a1eb42170bae5a49f695d9e97044
  | 7, 11 => 0xad30888d0b557e164f15cfdd2c8ae568895e5e2e19c0eb4c2ed6d06711ad70bad466c4ad
  | 7, 12 => 0x22112c6b427ad056ce5d9e8276db1ae8f41aaf93c9eb26f9ead6c1b2b42bcc4af2d2d22b
  | 7, 13 => 0xb2d6d6213222dc4a3e5d0f488ce6f176bc4f602e8f4131084da8d086912dc122e912cab1
  | 7, 14 => 0x9b3633231f1eac709b41107c7a10b449e1265d7decbb09c2e86d0672eed2c884b447c3d
  | 7, 15 => 0x93ce7f695ddb2d75e8c84c883e221e87ac16759826cd3d309a0c26732979045c5a6c738
  | 7, 16 => 0x99e87d5b09bea86c458da84244b1320f52285dc2355b235bcf4d13d30a742ba4d8c8963
  | 7, 17 => 0x6a58cf50d685b1636309ca5907a6832dc01379b85d93f65999c14a9fb22170b64110270b
  | 7, 18 => 0x9f84c574115d9ad24fad4fcf4469d34c4cd03d320ba1aad095db636f50e3316660696244
  | 7, 19 => 0xd2c6d41309914275a221eab4b9b8d7d827a673aab8d48e34590bb3d5687cbb10da888b7
  | 7, 20 => 0xaf4e9a0d02234089655d9e824cb09b9ee2b470435a0c4273b6c6d064110896ab91ea0a44
  | 7, 21 => 0x3d1eacf632704cb6b78cb109e4458b2d907a9fb08ba440d0867ed02358cf4c05d11ae67a
  | 7, 22 => 0xae2eab8bb7d5c1711909dd5681a8684ee8cb659e84d4a615a9a0445dda4f444b5341a0c2
  | 7, 23 => 0x27885f44f5dddeb6a79aca17705bb59eb7259f8adc07a858957a3d5dc8a747aa0356830b
  | 7, 24 => 0xaf8f9624527911a2e07d13cf4f3ae1109d228cc4a4563ab32c121358bdc26c8ad8f98971
  | 7, 25 => 0x86c2c56e374da568b8222ea16b765b28f4cb223d1914a1293c252d5d44a165d675889e12
  | 7, 26 => 0x6834a4e21b142970d9a104c24c227c2d7778914fde844b44fd62df222d0561aa0112ceb4
  | 7, 27 => 0x67465711c2dc444c25ae58ebd05613c4f4e52237a247a7d53db2c8852ed910b22899a15a
  | 7, 28 => 0x918f99c4409ac47d6710b46951282c62cad0ad13c267a53daecef68c899687aad0699c44
  | 7, 29 => 0x6157034b85c32e7e3e5a13da0ce7d0adf516271108c46a03a6cb65099e89ecb5dbf59d07
  | 7, 30 => 0x2729c276e61086455f3d4fd693527b0a456262c722d7a1286a5eb13d5889ec8bcaeecb12
  | 7, 31 => 0x22099a3272358888c5098fa16bb86c882644612f8f50b8942e24c2231e83563224647cf0
  | 7, 32 => 0x61580883e86ac2084f6a3e9847ab8d7244d873d72b426ae111697013110cc443d2e89ed0
  | 7, 33 => 0x6633824cb688f996de641eae307bdd509d12ad9195b6aad2c5b35b6a13c9f5a85910f4d0
  | 7, 34 => 0x1e86ae07a135a98b1258d825f6222111e769afc2de15a27111c012134fc7c2b158f87c21
  | 7, 35 => 0xafc68f50b681e834d1b85e47ccb15896f8e5b057990cb98344247a8684dbd65641e49f65
  | 7, 36 => 0xad9e9a01a8c912e2de3d3ea1626914609ed0822e2e2d08591034663d5f49f63278acf4bb
  | 7, 37 => 0x5b340277065bc1964fafc6596121283a170522382b941911eac6d027ad244c209dc99625
  | 7, 38 => 0x9fc45a07a610f5624422bc1cd5e6f41cf50d6cdfab6f77d42da0c8798f88c13279ea7c1a
  | 7, 39 => 0x85b44b75fb8dba48d35c42c896ab5b22b553221e9bc7909ad2163d27ddde8135f93c4b7f
  | 7, 40 => 0x85aec9d05b513ad02186912527aad2c026b4821ea76e2af91034b4af49cf44427bd1c4b1
  | 7, 41 => 0x7a0957f5e2316eb50b3cb81a27ab95797d80ad13c34e35a04ec5011f1eab53a868f184d0
  | 7, 42 => 0x99194e4f701e9a162278985719b2cfd9d6b740fa707aafb22bd706704c8d0b1f320887a
  | 7, 43 => 0xa9b4ece21b293cf444629e82770925699cb0b10f6835e72b1ed95b5a0f9915e5a110261a
  | 7, 44 => 0x2258abcc83d4882579b14e89ece09c89a2c8922c562fa333642625822e088a758a9ec67a
  | 7, 45 => 0x9d8a44d53d5ac43045c1eb02bb27b4088121357584bf1f111a03e279e94e4f5a3404372
  | 7, 46 => 0xd30834d0731eac4b0b151d844f3d54d5a4e27b8056eb6804c4cce1e06996f3272cdc90b
  | 7, 47 => 0x86894f50422309de7a79b947cd0b15c07cd0ad32e32d15893da24e65d8c88d0afdad967a
  | 7, 48 => 0x3d58ebcf7684dd8446b92d0f4edafc6c88d06a0684a7aad4498b713d58de763b4898f55e
  | 7, 49 => 0x9d4e124fb13cdd2e465912c75d859e84ccb3d436cb5c5b9ea7c120d085f6e06f58e335e
  | 7, 50 => 0xae4fe7ec73d50abcb60d2fec61256c35c95c7182568ba13099852966849d13f92309ab82
  | 7, 51 => 0x9cfcf4c20d0f5aa7a3d2d2d704b1d7af209af4a67e447b569a0ec9111027631f301e0c2
  | 7, 52 => 0xad119901386b7cf4d06630996d022b79a0cb3c9119c2b8c8f6c64476cfe08f75c04eb762
  | 7, 53 => 0x1f57c891927bb5a13f85d689f165a11abcc285aedf4259d2d07af370d689e259fba09e44
  | 7, 54 => 0x68314267a6084c9eceadb41d31992bd8bab8bbc35855ead93c4d3f8591239628e589aa44
  | 7, 55 => 0x273e9730db1b458b123d32eb5656538826b175d7984c26c2e0f56777b2d844482c9434e8
  | 7, 56 => 0x9fbd244cf223207b0b7a0ac884f66d89967a5dd6cf43e9113dbced7a340895b2232dd75a
  | 7, 57 => 0x615ae483e09894887a78b2da0e07a316155c5dba232f73d49c42eb65de617657004e504f
  | 7, 58 => 0xa12d09e7a919e968bb7d110887a5caed755e1f2edb00ead41eb9635d911973f1f4fd84e5
  | 7, 59 => 0x6f9eace3e682d2323eb3910f55c3d1382716701ea32b7682e58abc66dad773f3d315bf5c
  | 7, 60 => 0x9fb2c9f6b13435b0c87d301ee266159cf55a53b40885b65898f41388c2daab7b2ae20ebb
  | 7, 61 => 0x235ac8a0eae52a16c2095ad68b05cd69fa4467449bcb42329d62c2ae32e30fa685c168bd
  | 7, 62 => 0x23112ca7a091e9847a0d111a07a6584e896ba51ea6a5d12d7216bb13339b2cb1342d7b22
  | 7, 63 => 0x5edac1cb98904e604f04d689e7965b14886609974f512ad448f4d822112b84fad309e13f
  | 7, 64 => 0x224fc7c7a1f58856265e9ea1b65a52c569045c56aca4464416d62bafb2e84b43d4fedd5c
  | 7, 65 => 0xae04d7abb615ac9e266f2f2252279912756727c881d5a15add7b5c222ec8d625e9126b3f
  | 7, 66 => 0x17ab11e888c41f13c4c4f1f5ad90b4b3b609f429fb2d7b77
  | 8, 0 => 0x9d949e4f2256ee322221e8897089436ca1365910f47a09b22cb5f685959044b3d6826c2
  | 8, 1 => 0xb8d689ec809c8ad24fb15c0275aad309a0cb65c64267a3d13e444f09d69f55c645c6e444
  | 8, 2 => 0x6859c9f62895c6b55f7d57c9ec265b42e044adc2df4d09fd69856289309a1676113df4d0
  | 8, 3 => 0xb143645627d04cf4c8ad32ecf5f89572c5632258a335a86912b67ab2910f562af84d850d
  | 8, 4 => 0x65b082767b15c9975aae58c26c2611e9a16a09d6e1b5a8ccfec50b22322cec2af1e89f70
  | 8, 5 => 0x65c66b6c2681127e4f09d71a1636442e1b6561110275a3d57c27196857eb6d0223e99013
  | 8, 6 => 0xb959e250b7d56acf6a27d9c890dae32ec7653d4fd90faafc649e4f2793da1726593eb56a
  | 8, 7 => 0x615a984d022320f4fa645721a7a9fcfe16cb27b42b55a2784ebf222232d855e27c642719
  | 8, 8 => 0x65b22b4d0afd9d847aaf30ab6cb65b40890d859eab44fb2dc99722911eabecbad1e9a0c2
  | 8, 9 => 0xaf112175a9fb2da11985d6c884faf59596cb68308887a22570276709c367f5b2232d9613
  | 8, 10 => 0x2256ab96586b42333f3d42d84faaf84d96133d578884465912d6447d466444f22321975c
  | 8, 11 => 0x6159cf44422320f50b61594261327d69a0cb6104c88fa09b40892285d69a15b27b089e4f
  | 8, 12 => 0x3d43616d009d69a07a68489970db293df4d03d112bf0d65c88f44f8cd6abf5bb2910f44f
  | 8, 13 => 0xad4889f65ad340f41365c2d976527b42b6cb2242df4c23d59eb4c264464270d3d340f50b
  | 8, 14 => 0xadb2eb56b22309907a2793eb61385b2eb64f3d13df47a099ea1ac2279e8895f8c93c9f5f
  | 8, 15 => 0x27b2eb4136132cf55a65910270b27c66456b65b42b8cb65d9df44f09b2d96d0b2b409f19
  | 8, 16 => 0x15b221eae2cbb3b0ae0139fc8ad67aad13c884f0984eca13b3b2d856b
  | 9, 0 => 0x26130984c261309b2d96cb09b2c26130984c2613
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 1000003 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 8 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 4 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 5 => checkCutEntry dom_50 roots_50 5 s ws hint
  | 6 => checkCutEntry dom_56 roots_56 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1000003 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1000003 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 1000003 zs symsG zs (hk 1000003 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 1000003 ys h symsG ys (hk 1000003 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1000003 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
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
private theorem z5_224 : ∀ i, 224 ≤ i → i < 229 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 224 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 229 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224))))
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
private theorem z6_608 : ∀ i, 608 ≤ i → i < 613 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 608 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 613 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 (range_split z6_352 z6_368))) (range_split (range_split z6_384 z6_400) (range_split z6_416 (range_split z6_432 z6_448)))) (range_split (range_split (range_split z6_464 z6_480) (range_split z6_496 (range_split z6_512 z6_528))) (range_split (range_split z6_544 z6_560) (range_split z6_576 (range_split z6_592 z6_608))))))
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
private theorem z8_160 : ∀ i, 160 ≤ i → i < 166 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 160 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 166 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 18 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 18 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (18374770368976215935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [5, 13]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130718__k11_aux

theorem PEqualNP.Outside.V_meta_130718__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374770368976215935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374770368976215935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130718__k11_aux.upper, PEqualNP.Outside.V_meta_130718__k11_aux.lower⟩
