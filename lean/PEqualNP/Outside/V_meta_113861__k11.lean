import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113861__k11_aux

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
def goal_121 : Nat := 0xffffff00aa0000000000000000000000ffffff00aa0000000000000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffff00f0000000f000000000000000ffffff00f0000000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffff00fa000000f000000000000000ffffff00fa000000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffff00fa00c000f0c0000000000000ffffff00fa00c000f0c0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_121
def pairsG : List (Nat × Nat) := [(25, 89), (40, 104), (41, 105), (48, 112), (49, 113), (56, 120), (57, 121), (72, 104), (73, 89), (73, 105), (80, 112), (81, 89), (81, 113), (88, 89), (88, 120), (96, 104), (96, 112), (97, 105), (97, 113)]
def r1sG : List Nat := [25, 40, 41, 48, 49, 56, 57, 72, 73, 73, 80, 81, 81, 88, 88, 96, 96, 97, 97]
def r2sG : List Nat := [89, 104, 105, 112, 113, 120, 121, 104, 89, 105, 112, 89, 113, 89, 120, 104, 112, 105, 113]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [106967525322856, 107001750841456]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303000000000303030300000000c0c00000c0c00000c0c00000c0c0003000300030003000300030003000300808080808080808080808080808080b030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7807e0f8f218f9f0daafff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d6feafaf2baf9f1daafffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (40, 104), (44, 60), (44, 108), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (72, 104), (76, 92), (76, 108), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120), (96, 104), (96, 112), (100, 108), (100, 116)]
def r1sG : List Nat := [28, 28, 40, 44, 44, 48, 52, 52, 56, 56, 72, 76, 76, 80, 84, 84, 88, 88, 96, 96, 100, 100]
def r2sG : List Nat := [60, 92, 104, 60, 108, 112, 60, 116, 60, 120, 104, 92, 108, 112, 92, 116, 92, 120, 104, 112, 108, 116]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [83752338078824, 110313221154928, 110175243233392, 96998017219688, 110141017714792, 110278995636328, 57365268293692]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb2968124883076ed6946ba64119737c00db77178
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888888888888804400440044004400440044004400460002000200020002000200020002001111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | 0, 1 => 0x1010101010101010101010101010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432805743215431605432505432105
  | 6, 0, 0 => 0x432105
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
  | 0, 0 => 0xfffce0e000606fc03fc0f8f8c31f1fc3636fffc00
  | 0, 1 => 0xf2724
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5268a0a045656feb7fdafafad75f5fc7676fffeb6
  | 0, 1 => 0xe2624
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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

namespace S_125
def pairsG : List (Nat × Nat) := [(25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (40, 104), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (72, 104), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 89), (88, 92), (88, 120), (96, 104), (96, 112), (97, 105), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117)]
def r1sG : List Nat := [25, 28, 28, 29, 29, 40, 41, 44, 44, 45, 45, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 72, 73, 73, 76, 76, 77, 77, 80, 81, 81, 84, 84, 85, 85, 88, 88, 88, 96, 96, 97, 97, 100, 100, 101, 101]
def r2sG : List Nat := [89, 60, 92, 61, 93, 104, 105, 60, 108, 61, 109, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 104, 89, 105, 92, 108, 93, 109, 112, 89, 113, 92, 116, 93, 117, 89, 92, 120, 104, 112, 105, 113, 108, 116, 109, 117]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [111417044330608, 96882537556060, 111244841087080, 83752352831848, 62798199287868, 96882539445340, 58400102248508, 58469091929148, 110175260076400, 84907967408217, 111382818812008, 93790902708313, 96998034062696, 97123055724636, 62901278500924, 93584744278108, 49604059555900, 57365285136700, 58400372189244, 84788651255900, 97192112646256, 49603875006524, 97088695988316, 58400152578108, 111279066605680, 110313238780272, 62798199285820, 62866918764604, 111381879471208, 97122990714969, 111416239209584, 49604279167036, 49672258935144, 96882537558108, 58468823230524, 84908101625945, 58468689012796, 111245377957992, 97088496756825, 93704060430425]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 3 => 3
  | 4 => 60
  | 5 => 427
  | 6 => 1127
  | 7 => 533
  | 8 => 33
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x97ca2cb051c060683bac2969
  | 4, 0 => 0xf77a149af73e8e8fe62323e7df7042badebc4bd5d778a6fcc662c082b3fc50c7b31557c5b0870db1b04e8983aeb1c9f7a3c7c6aa9e570e689cafa03f94a97932892b8e32891dba9c823798717c74784d7bd3b65d7797f5f0763b7d966f2a9a1b6ca277a36698f3336183bef15e02e6615a8b430f5629909754a96725542431ce53e1620d4df6db584db0b29549baa37147a7fa4446b9d6b946321bf53b4477483ac5f71c3a02fd18342582a32b8b9d89297835702684401c260eae031b646d0d145258af12d3b3e61299aa03122b45f50dde46610d8e4b990966442508a947000650af2505f40f4b0543932d009111f9
  | 5, 0 => 0x150ee71d14a9c051148d7464145258af1445ebca132cbf7b12e6424b12c8b27b1270bfc0125b56141249cd9411aaafae11a912ae11a54e7510e7f67f10c6bcd8109fc8c3108ef7bd101e709b0fd396480e0700d30cdeb1840c5302420c2ebd8a0bf613b80bdf1a4c0bc63bec0bb2e5170b6f39180b6266800b3fa9e60aee20c80ab5906309b9f230096e4ebe09440e3308f418dd08ded3b807e1ff8007d3ed3407b0d6b607186cd80689bf930676310b0601dde505ee07f10582eb660547d84204e4ed3704c889bb04929c3e046c1a6103b9631a0364ee03034f900a033c6a74033a232302e2ee0b02d210430238c9a001f77e1c0195a96a0184b51600da5628
  | 5, 1 => 0x2e1bff352ddf460b2dd97d622d4853682d40e58b2be790f62b3528cd2a5a00d92945805a28cb8c8828b0eb7e28a2b2e0288800fe2883d7ff2740ce8a26bacb86269205de266eb1c9266b62da258e46882586a508252efc78251829b824948cab23bddba0230fedf8230d72c721f0a28c21c66d5d20bf7d8d208a560220114b0f1f513a3a1f4fef341ebc59da1e615d211dd24da21d1ea7bb1d03b4251cc46c301cb9d80a1c32fd6a1bcc2b331b8db1341b6874a21a9f02d11a579ded192850ae18e74f8818c83a3a1858ed521807c83617c861b317c7f52217af16c217a8ecce173d870a171e6bb016eb1c5f16ea22331651f09215eb4a8715d6f4cd15c7eef2
  | 5, 2 => 0x4a6f04334a38136549c806ba4994ba1f49321db848a3fd5348624ce4478f4afe478e0e9446758a8846348e0246242b5745f604494590a0e04547610f44b76b0543f5cbcb4395653a42b9482f42829293420855e6402858103edfc3873ec5227d3e5375483dc29a393d4ddf123c5cc7713bf1f79c3b9d99ec3a9612903a698f383a4b9cb83a391c783a04e24a39bd76083917eb6f38c51ea03710181c36480181363eb3363541d565352d555934f83cd034b4675e346b9e07333cc128331579a23303f1f832e73323321193d031c2652831b0be4f314f2bb93148183d3133b7e33106c3f13102e32e30a9458e30820199308182fb2f74fe492ef8c8ce2e9bac8e
  | 5, 3 => 0x6b098ab36a5e93a669b48dfc690d3ac768b0017a67c98bca671ffdba654770e4643aadbc63c53db7639c0ba0632d2e6a632229b062ab0c9260c2a85e60a81dd160813e84603f38f95fdc3db95f4d5cd55f4564285de4c1e55d9051a15d82f4905c6afb5d5c2e2b3f5b385c595a719ee25a27b17558ae6ef75899540c58319e28581298a357394eda55ba15e4559b9cbb556b8edc5559348a554ff899546fd7135464ec425412a2d453e1620d53504e1e51d456735145a92e51383a6450e3ecba505a0e084fe639ed4f92b17b4f8f9d014f66db5d4f564f3f4f3c05d14dc086864d8303474d50638f4cc988ef4c9cb5834bcb84454b8f0fa14ac89e5d4a8c3f45
  | 5, 4 => 0x95aaacf1943e1fb694213d8794152e97936134c6930f6878906b275d8ff91fe68eff74578ef514368ea001e38e6666f18dcc22008dacd3808d65d2158cb0c3f98b38c20a8af250648ae6b42d8aca39db88d7030888c0f2dd8894bcf887b84cd7877662fe85d4a42d85b3518385919a41857555a38391b75681e3472a817fb2718039e5f47e6220537d1174947bb42bf67b7aec137b3a04b17b30bb2f7aa68f067a601ab1788797d177fc3670778a4cfb774e51d7767980aa762642b7758a196b7560186f75447b917430da837374703a72d878f87286352e725079f2714f417d7128e9426ff0b99b6fb30af36f848a7d6f0d42316e89f4116e24a9df6b4bee59
  | 5, 5 => 0xc5e3df28c455174ac33b4fd9c13fe34bc1177ac3c0ffe3cdc040a538becf6fd3be212f2dbe135b97b91c2017b8783c46b874b835b80065d7b6df1553b6c442cfb594c098b43897c0b4271fe2b38adcaeb30a1b5cb2a2151fb279d2afb191074ab0e35adbb0c95758b0c5bfb5b00c47afaf2eabaeae44f6e1ad8a53d5acc13b7eac8bdd5fac7e6f1dabb0bf9aab95ec42aa9f3cb0a8b74189a6257060a60d56e5a55b5ed7a50d9386a4d09950a4a6591ca441ec0ba39972caa3867fb3a2c31ecba2640547a0116de19f628b989e9157aa9e147dd09d9bf8fe9d8f95cc9d55d03b9b8e28b39b3e2deb9990e45f98d8675398d83b7c97f2edea97761cd6975cb2fe
  | 5, 6 => 0xfba41fb2f7f2c9d4f6ed42a3f52b72e7f42fd3bcf3342adff10b57e9efada59deebee185ee5765a8ee303440edfc2c0eec8df4d7eb8cd630eb6ba571eaee9ee1ea592b39e5d61169e3cb639ee2ee80fae2c6c851e1d8e150e1c82252e1334001db964374d8aaaa86d853cc8bd81bfd41d7541a4ad72d3e80d444f43ad2f3a680d2ef0bf6d28bc3fad1f43b4fd1b4cec7d0d1c799cfcdc4faca0b21cdc8333700c7a53e49c78b491cc77c6957
  | 6, 0 => 0x9c633fb09aa1681097e5201097209b008fe9d4308de7f9708a53e33086e1027086a55a90860eb5f0844e4520805bff007f0beb007e7170e07cdf8c507a54c4e07480229072530b50718082c070065be06f08e7606d8bcef066cc18306578a290656a3f20633af36060666a305f6b07405e6eda1057be765057a290105344336052a4f5004fbbe0f04aa50d7046e2974046bd80404463b0e04077d6304044064040436750403586103e0b7c603b9631a036e20940349b80203201eca02ed7171027447bf02664833025c319c0230eb230186750c0112311600f4ef0000cc62f900c7a7eb00b1c9cf00abbc3600529cc5004714f300354fdc0014a7e10005583c
  | 6, 1 => 0x12b1cc8b12a2312d12918818127cb5991249ea2211fbdd2811e80ae311d8452111cfc87711af851a11700d37116b8bad1112a03710e498e510e112b210dfa7671098c5b9106b0a2810209903101f5311101b5e251010242b0fbb86750f34237f0eef19570edf90b60ea035e60e9136120e30a2870de02c3c0ddae1580d7e48240d5cd0dc0d48b5030d187fbc0d0b2a9e0cc3eebe0cbed7690cb53dcf0c95797a0c6243810c3fbd0b0c3f23620c03291b0bc63bec0baf789b0b89de6a0b722ae50b6bba270b50c8a90b2412da0b227f160b1235a40b07e1110b04c8690afa19400acd5a730ac4da650ac20b5e0a98061b0a9427770a89ffb00a818f520a35061a
  | 6, 2 => 0x1aa6e2061a915e731a7134701a58fe731a50db831a3c77cc1a3567fb1a1d605f1a11c0201a0ec67619d789ad199b6b191979d10c1971fab4194a45fd192fa31b192b3174192a11a2189c998e1870fe6b1860588f1851e720183bd2e418262d031818d50e17e1f31017e10d0e17d854a617c58662178d1a0c17831f1b172da57c171d5fc5171a684416e89b5416ce824b16cd8f8f16c7717c168f0bb01672da86166c14811651f092163749ac161aa18d160ee3d515a80ca2158bf448157cc118156cea5f1546ff56153c33cc1522ee8b14de964a14c265201457f785145242de143fe34c14027ef113f29b3413ae26de138bdb8b1300e30212e6424b12dc2df3
  | 6, 3 => 0x239d57eb239b605b23719370236d5b232366320f230fedf8230fc90722fba56322f4a5a522f34eb522c17ea422b116b9227b027d2265f8602253daa82252807022513a7e224a5d8021bea44d219958f52152cdb4214335872130fb36212f292920f6df4220e5df1320c4ae0920b52acb20a24df1207db36d206289f4205a880b202a40051fba998d1fafab8d1f7a9c701f65ab1e1f20fe481ef41ce21eaa12bb1e9264f91e65967e1e4f9b8e1e4ba7671d985ff01d6bbdfd1d666c5c1d2c4ac31d168e6c1ce1ef931cce3c521cbbe71d1cb9d80a1cae539b1c9d9a9b1c7c7e761c32fd6a1c2e6fb31b9f7b961b963fe41b5741f11b441b611b1cf6611aebb943
  | 6, 4 => 0x2e3cb57e2e1c3bea2e1001832dc0b6b12dbe8e8f2d9219f92d77ec5a2d482e772d3a61f52ceafdcb2cdc43ca2c8c40182c8426982c6ef4622c1daf8d2c07dfb32bcccb5f2bba89a72b8029dc2b786d1a2b5143a22b1c93522b1639652af7de5a2af294c92adc154a2aa166702a8a6f0c2a7e9efc2a6d3a272a0e0a4f29f3694529605de028efc82128de2f5028cb8c8828b9228028b4777228b3c95d28894ab4288313122825754827d483a527b12f90272bf89026b1e8f5268a3a482625e7cb2573773c25616b6a252af56624fcaee724db7190249ae8e02484b33a247572652473a6a4244c59202427f1b0240fef1d240677cd2401afe4240040b523d54b90
  | 6, 5 => 0x37f0ba8937f078de37e78b3e37c673aa3791dac0375cdcd33753988f3747ee9d3741da8b3709982036efbb3d36dcad0236c3f778365e81dc365938873609838035f6e52535c4c5b83598197c354d3f6c354938b63541b074353bf15a352c1594351bfc1a3501e5b134ca3c1f34aa969a3485c2153483d0653475fccf3472258a34466fbf341efa4133fecc8f33dc6fcd33be4c4133bd393733b51d57337fb78333541197331579a232c1b02432bd75d8327507db3266bc24324ffaa632311ff13162ee7e3113d03c3100ea313099c0ad304a355830423de7303f5b823028ce912fc076e92fb808462fa98cdb2f635ad62f5e7cfc2f4e6ca02f32b4202ec06d69
  | 6, 6 => 0x4354e7f043386d9e432eb4c842fcd40542d1a678428fbf3c416bbe0f4156e08140d3f8db40b7248840b316f540821c524080ea68406b388d403472c24022414e4019fa4b4007a0443feccc503fd31f163fa9d3c73fa57e063f987f0b3f9091683f02a18f3ee9db9c3edfc3873ed398f23e897c253e7a243a3e39c7203e2dcbf43e25853d3e0e222c3db419253d8f569a3d177ad83cfd73a93cb2c10f3c804d613c6aacd63c4f2ddf3c3ff1bc3beb15943bb1548d3ba42db73b42634e3b3a36273b0e8df43ad6195d3ac095ca3abb32213ab3b6093aad16a53a973bb73a319b5f397ce6d239468ff83901affc38e3d06238e1e0e238d816c438d4e8383821207d
  | 6, 7 => 0x4c0b1c244be5f8d74bdfc32e4bcb5e334b99e7954b7684584b6993ca4aff14ce4adae6854ab9a6634aadd6534a87811b4a7edd9a4a75342a4a7328ab4a47fd044a45ad2b4a393d7f4a36b72149e66a6e497fbef049558e1348d8df2e48d1acd748ac0ae44846879c4822607647d3f06a47c8aff347c3654147b1187f4733cd1e470e2b1246fc238c46e939d646dfa24e469c90df4697573c468214f04674f028466306e2465a321146281e9846237b0445ff9fa745c5aa03457ac8be4575710c4565c1a84553b8dd452c5f42451d98124513d50444ec1b7944de875144cabbb844b6c0df447b887944572ec34419b70d43e5b03c43d88ceb43b54c4243aad68a
  | 6, 8 => 0x576bacf957394eda5738cf77570be45956fc2b4056f32ecf56db6f6c56c231bc55e3d27d55c809da559b9cbb5577bf3d557783705555209b554b315254e1945854c4234454720545546da761544dff8053f31ae153ded49b53c6c79f53c34e0e5399f35553796477530e53735305e04852ea662d52e009e652c57e9b52bd99955254b4bd5249808d520f1c1551d0e77c5181f66751748686516ffd615162d8995150168f5146908250ce64625092578f4ffe0f734fefae404fc0850e4fa756d14f46c1044f0794064eafeb764e3f38da4e2fc89e4e1a01744e13bfe54e130dfc4dedc5e64dec7edd4d7e01734d744abb4d374cb44ce59d764c2b1bde4c180b50
  | 6, 9 => 0x63e2031f6390a19763703aad635f7170635d5e65633e650663125313630d80cc626dd021625995e46251c3556225583c61be85c061340c2860c4e07160bb738d60b153a960914847608e18e6608d1425601122ea5fc8f07f5fa184b15f8396c25f675dfb5f3dd8dd5efbcce75ef72e495e95ddb05e745d0f5e21953f5e1feaf45def3d755de53e1d5d9aba9f5d5c3c765d46b8e35d195e0e5d0eb8c15cd04c445c8d04295bd6342e5bd3650e5b719aa55b6c9e135b4354265ae2ed605ad17a5a5ac6730e5ab4a6e15aa8717f5a0e5af35a08ca7e5a05c9a159f6e96559c795de5940127f58d1ba9858af961958a04df7584f48ad5832fa7757c32baf57a32ef3
  | 6, 10 => 0x7307ed0572ca75c072a2a5a37275d15972245e6571b2cead71b247f571997799716417897153df70713092c170fd4ce670cc7e83706a28d4704bdb65703eb69d6fd8832a6fc2787b6f5ae4486f3f00f86e369c026e333f776df0733f6dd204396db3f4546d9e85806d68cfab6d3fc97c6d33f96c6cd6c8c06c8e6c206c6ff18d6c3212576bff14996bd8eed36b030fc06a3349bd69f27f41690c0991689f5db16882b751686013be6856adc8683568db677d18bf6778b09866d7d9d066cbc836663b838f65fc64ec65d99dd265aa0015659ee689657faceb6577d3696560c7a46555be73654ccf696540b97f651e88ea651b52d06503fc9c64e5f83663fed026
  | 6, 11 => 0x7f7c5c5d7f36a36c7f1985df7efe627d7efd0b8d7eab5acd7e3323437e01b7127df7bdbe7de3a63f7d7689c67d6910797d4ded177d4c96277d4895657d1bc06b7cff839b7cd13d1c7c6ec3d77c14412d7be016927b7aec137b6f67f67b6a2b477a967e3d7a7a96e87a67504879cdc89b79bef2907992077279885db1797951e8796728eb785f608f785a1920783cd1c17809a7c878090d8b77f2630677e49b8a77a4b697771cd26e76f412dc76aac0f4768d071e7660672176586fba7621a74e75df244a759876e3757f9c517550770574d41a1e74addcd174a13c9c745883e87448ee9474225238742122b773a4b7447349856573401a5d731587a7731430b7
  | 6, 12 => 0x8db278e28d42f0e78cd1686b8c700fe18c6571ec8bf883ed8bb6f8028b6fb7ad8b6345508b4c3f518b48a4468b4133b68b3247178b1617098b04360a8a259f5b89b13f438993e25f897ebf998951eb4f894b5962890ef0d188d7030888bd09158879e70188441d8a883d5c6d87d2f28287cc5d5487b62d2e87a97dd8878f7cef876c1b4f8769dd8387626cff8727f55b87222be9871ad09386f5dfbf86e9bed986e4d97a869f228f86449010861fc1e285c4f89285476f1484e7ec288479dcee83fc029683e0a10a83bac7fd83bab31983ba628b83b12b56833cb82383386196833776c2820274fc81e3472a8142cbd680abe197804780bc801ff7f18009fd8d
  | 6, 13 => 0xa1848596a17f2de4a170f891a1361c1aa100b459a0237f6ba00b128c9fff2bae9fde21b49fceb87e9f85a6b49ec074939e2f2ae89e25f7369d952cbd9d4af7c29d09e0d29c1c8aaa9c026b279bf688369bb6e3259b8c32349b8a75cc9ae4402a9ab270019aacfc569a78861f9a3d11df99fe44c199b9901b98ef8c3898c475ba98b89a9d988e97e6987998179858eab7980aee2e9767b102974c20269733db02972d186f97275fb596a87551967e55c0966368ee959baac09404773793c0977e937b5ae3934956019316787f92bf49b4922697e5921e83ea91e17f4c91d7c85690df75ff90b2e10390b20b2b9094cc15906c7ddd8f31e1468e9251ff8de96d42
  | 6, 14 => 0xb6df1553b6438f6fb61817cbb5ccba7db5cae217b4dadc0db480793bb4703a51b467a265b441e830b3e5fac8b3dfcb22b3b47893b31aef2eb3155f91b29308fcb24dbb41b2398fedb0dc558fb0265c2aaf8ebf07af85c095af4d7c34af18c23eaef98204aeccd19cadb86a30ad7a187dac8bdd5fab927ca7ab77db9dab1be3b2aacd81c3aa3e928da9ecf39ca9b80195a97e0793a93c01f5a8e289bea8277720a81534aca803d5f2a7d46a51a7cd922da7aba783a71da247a71410d1a70e5627a6b7932ba650114da5c2db3ca5a05872a5071dc5a412baf7a3ac132ca3a6830ea3867fb3a2fd454aa2f8d69fa2849aa9a25839a2a221c373a21b6005a207cff0
  | 6, 15 => 0xcdfdfeb6cd82a3e5cd5e261ccd2b1630cd22785dccb70c4dcc8fa5d9cc7504cfcc2527f6cc210151cc123fd9cae493f3ca9b78eaca1c2af3c9ed45e0c99a33eac9710852c7f7f30cc7e2ababc7dc174cc7bb4aa5c77c6957c6323645c62f2b98c5ecabfdc5979511c47c3676c38a1c5bc28770f9c2826112c26e75aec26786e8c1e09137c1b3bcedc1819041c0fda177c0bff78cc02e6305bfd11adbbf5e22c2bf15e36bbef208acbe9c7b0bbe96cf12bdf661c6bd961d95bd8a5df3bcc53065bbcbe187bb47af53bb14baffba854ed8ba691daeba03b14cb9baba0db909ba3ab8791b11b84dfcc3b82ec6b8b7a7f989b77b577db777fd29b76d299bb709c7c5
  | 6, 16 => 0xe42cfd40e3e09fcfe36d62f2e2cbb305e2b4861ee27b6a00e2046554e1e57e67e18b650ee0c95fd6e0128a26dfd3fc4edf94ddabdeff3c32def0839bde3a00c6de043250dd411823dd0bcbacdcf9eb0fdceda546dbfac1addbe6fdb1db58506cdad52ea2da2c9523da017a96d9ed284dd95e7b08d941eff6d9340babd8fde151d8969811d88e62e1d87c20aed87880afd86fbc47d86868b2d833a3efd7d9bb6dd77db6dcd6c80b49d68453c0d5877201d556ef97d50a1364d4e613ddd4d3de5ad46677e9d3e3135cd3a04d5dd30a1ecbd2e77768d2d0ac12d2c0acc5d22b4c99d20202d2d1558af3d1373841cfae741ccf57856ecf098a86cef83ffcce189fc0
  | 6, 17 => 0xff39a440feeab0fdfd74e6a7fc74a777fbe657f9fb4381f5faa712fef9a8d446f7eb3f50f7cab86af790367df73e4144f5725183f5161abcf3e5f168f356b641f23c4207f217ca37f1530f7ff04eeb96f0015f4cef72b207ee11c112edb99b76ed8c200beccf53f7eca24e0cec47cc66ec451d60ec3ccac4ec30d105ebca3392eb9ba900e8d6801ce8505ed1e6ebe697e5c23275e50d9412e50c9a44
  | 7, 0 => 0x17f6334517d917ed17c4e74e17c15400171a684416d6ef7a164842351568abc814d0852813fcf83812a49be6123dccb81215eea111f60a431130180710e5719d10e1aa101038121510209903101876130f4321730e5660930df7630e0de0e2fd0d3a29250d2944ea0d2286620cda0e020cc2a0790c33af110aa630da0a9a2e0e0a89ffb00a514ea80a2338b609ef057e09386c970921466b08822e42083e9018079a303206a8ad4205e6eda105944d0f0567ecaf04fbbe0f04f667ef04d93f6a04b7acf104b6b3e704958a0f03a250de0361139b033933e603090392029385fc0250574a01cda44e01ae73400140455e00cc62f900a5407c005fa0ab00352aeb
  | 7, 1 => 0x2e7adc7c2d51bdb92cd722012ccffc602cafd34f2ca630a72ca26dcb2c9d045f2c6628232c2e18562c07dfb32ba31bcc2acd28b42a6238e22a4888e82a0e0a4f29605de0292d2cac28894ab4283dd1f726f5d5a52686efc9262edfa5252af56625160730250ca84925084a6524d67a6324616aa324349659242801fc23f8f12723d79c1323938af523421801230fc90722af3c7122ad818222616a4a2253daa8220aa0652204f54921fb98ce217648042159538d2151869e213f522f20f82a141fe5d30e1fd502311f4ee0a51e355da81d2bb5291d0bd9b11b856f161b72e91a1aced62f1a3d0cf51910777818e5e27e18ab0c99181c5f541818d50e17f7c4d0
  | 7, 2 => 0x42448c64419e3b6b418b1a75414804d0412064d34097f3e7402cc5f04022414e400946a23e73a5743e51f3523dc481ee3d78b30f3d6fa10f3d6dee8a3d3b11083d0cca893cff10213cc3300e3c7cb3ee3c5dacc63c07932d3beb15943b8fb4ae3b7592d33b7419263b42634e3b3748fe3afe52303ab3b6093a6fa4eb3a4b0a6739ef598b39a8e24b397ce6d2389ea24b38084f443691043d367c160735230ddc34e0e0f334dbb71034ca3c1f33fff39f33ecff2b33b9e97f3308732532ddb05532bffb4032709336324f0310324367f8317c3ca63178ef1d312a586c3127b72930fc5b9330cc1678304ef99b3033b5573012a4f72f2d898b2f27c4da2e991795
  | 7, 3 => 0x58e28932588225795867346b583be0e958082a4957114b875666cad456340d2a55f77ee355cced1d5588ceb1556ce241554b4173554b31525549ffc45472ff4153dd7257533f9a9f5323d706530e537352b3627752a23f325201b996518856385176a22250c6227e508e64995087b793507e30f250684bc05039929b4fd7e0d24ef1d2ea4ee25a684eaa13d34d91e9654cc5d8f74cb638f64bcd93aa4b63374b4ac919214a77c03f4a142a9e49618de5488d192b47b1187f476a9c5f47303248470e2b1246f312be46cbb1dc46637b4445c5aa03459f7b6245881f9e456ebd22453bdfa044c50a5f44bcb20b449383bd446ca8414406d36a4375749243459c03
  | 7, 4 => 0x6eae58be6da002dc6d63a1bc6d42e4ca6cfde3586cd7a97c6c75b8a76c6e9d9c6c5cf9416c48fc376c367c336b16476a6ab0d4ae6a6f94e46a145c2969fa174e69da875b699571c568cbee9b683d6be967c202b967ba8cf766fae93366f7d17c668cf68366467a63663b838f659fbbe9653f594864138c6a63bb97dd632e03106310fc586307640c62fbb36862fb93fc62c6480b62c57de862a5c16d628f42a76171a987616212f9614d8407614ba05e6148c22260a9307c605d774d5fe013355fc134215f81ac735f0c2edd5de85f745d18bc485c3ee7c35be6e2555bcfeda75b719aa55ae2ed605aa0b1305a8e725d5a45f78959d819a25957ac1958f5e1b0
  | 7, 5 => 0x8c700fe18c062ebe8b6345508b3181b28b1f34328ab4e4168987a60b89810c4c894b72e888d5f55288a6c13785757f11847b967e847715ea844ddd5d83a055fe832aeabf82b3098382a7888680c0ff2e80a566a48044c2567ff511977fc0e2ed7f1985df7e0eb2217df7bdbe7db1419e7d9a8d127d6910797d33b5df7d2294597c5e3cbb7b7bc0b97ae4a4077a5b6fe07967f08e794b8b5278ff115278e115e5788a667c786b1840779e6d6676ae1e1776594872751ee19774b4c971742122b773bf584e7330ab09731587a7731430b77304540b72e0ac5272d1768972965d377225d74b713036ec70bedf0d7099ceb2706a28d46f868d206f59a2026f40ec78
  | 7, 6 => 0xb5a18292b58465f7b4ff9e88b44a0bb0b34f2922b27087acb1b5501bb0dc558fae218885add226e4ad2eafbfacb5e131ac7ce752ac34c72cab927ca7aa2f3cf5a9cc2e16a916c3b2a8e289bea863200fa7c0dacea71b8175a5b10dd8a5a4b668a4e90765a3e92315a38004c0a2a39e80a214f13ba0b63a23a040bc8da0278cdea002f25a9fb20f489e38162b9d952cbd9ca1b0bf9b8a75cc9af13b599acf3ecd9aceb855986f96369852ff6097a5e6b5974c202697080f08959baac09596530e95552ea0953079c494ac0378935c096d92cf781890c9060990b8d5e99078ed18904020af8ff8c5c68e8bd9858e582f7d8e01b7738d9570f78d7fbf248ceefa45
  | 7, 7 => 0xed3dd7f7ebbe500aea8b2fade90e7425e872f7aae7af6194e5f1db91e347c2abe269e89ce264675ae0d6c9dfe0d06799e086cfcbe07ac925de13d225dd147859dc5f0624dad52ea2da76c2d9da017a96d9bafe76d92520d6d90f5d3bd87c20aed813e0e6d80a8910d7767ee9d6168a69cfc91526cf61a3ebcf57856ecf214770ce189fc0cdd223a0cdb78296cda41de8cc8fa5d9cc342d97cbde24f9ca9b78eaca7d32f1c9ee85acc94ca1a2c8e16654c82ad981c730f0eec4a94bc9c4335effc3d50beec328ce6dc1e573dbc19c1e81c16e9b20bf37f421bd54db6ebd0e5f4ebd0ded51bcf88b7ebc4e2508bbf9d0d5b9bb98d8b8614c40b77b577db5cae217
  | 7, 8 => 0xff8a0354ff636637ff39a440fd28d5c0fa9a03fff9c9c480f9644138f8e25a5ef8e11f9bf5fdf40cf57e9960f578a7cdf4efec1bf2905f2af23c4207f233fbf9f1ef91bdf0987589f0619e8fedfd2574ed57d10d
  | 8, 0 => 0xf2c48082f0619e8fcfc91526ce189fc0cdd223a0c3e03a50bdf27411bcf88b7eb31c75feab927ca7a916c3b29b78a86890b8d5e98b6345508b1f34327f48a6dc73bf584e7330ab097225d74b68cbee9b66f7d17c62c57de85d899d495c5491135588ceb150560ced459f7b623d78b30f328aca9e3012a4f71a9e14f319fc30e913fcf838
  | 9, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccc8c88888c0c00000c0c000033003300320022003000000030000000cccc0000cccc000000000000000000033333300000000003333330000000000cccccccccccccccc00000000000000033333333000000003333333300000000c8000000c8000000c0000000c00000033333300333333000000000000000000
  | 0, 1 => 0xcccc0000cccc0000cccc0000cccc00033003300000000003300330000000000c8c0c8c0c8c0c8c0c0c0c0c0c0c0c0c33333333000000000000000000000000cc00cc00cc00cc0000000000000000033333333000000003333000000000000c8c8c0c0c8c8c0c0c0c0c0c0c0c0c0c33003300330033003300330033003300
  | 0, 2 => 0xc0000000c0000000c0000000c00000022000000220000002200000022000000cc00cc00cc00cc00cc00cc00000000032323232323232323030303030303030cccc0000c8c80000c0c00000c0c000000000000333333330000000033333333cccccccc00000000c0c00000000000032322222323222220000000000000000
  | 0, 3 => 0xc8c8c8c8c8c8c8c800000000000000033003300320032003000300030003000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cb3333333000000003000300000000000cc00cc00c800c800cc00cc00c800c8033333333000000003030303000000000cc00cc00c800c000c000c000c000c0032320000323200003030000030300000
  | 0, 4 => 0xcccc0000cccc0000c0000000c00000033333333323232320000000000000000c8cc0000c8cc0000c0c00000c0c000033330000333300003030000030300000cccccccccc00cc0000000000000000000003333000033330000333300003333cccc0000cccc0000c0c00000000000000330033003300330033003300330033
  | 0, 5 => 0xc8c8c8c8c8c8c0c0c0c0c0c0c0c0c0c33333333333300000000000000000000c8c8c8c800000000c0c0c0c0000000000000000333333330303030333333333c8cc0000c8cc0000c0cc0000c0cc00033330000000000003333000000000000c888c888c888c888c888c888c888c88b2323232323232323030303000000000
  | 0, 6 => 0x404040404040404cccccccccccccccf3330000330000003333000033000000c8000000c8000000c8000000c80000033000000330000003300000033000000c8c8c8c0c8c8c8c0c0c0c0c0c0c0c0c33003300320000003300330032000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c32003200320032003000300030003000
  | 0, 7 => 0xcccccc00cccccc00cccccc00cccccc033333333323200000000000000000000cccc0000c8880000c0000000c000000330033003300330030003000300030000000cccc0404cccc0c0ccccc0c0ccccf3330000323200003232000032320000c8c0c8c0c8c0c8c000000000000000033330000333300003300000033000000
  | 0, 8 => 0xcc00cc0088008800cc00cc00880088033333333332233220000000000000000c0c00000c0c00000c0c00000c0c000022220000222200002222000022220000c000c000c000c000c000c000c000c0022222222222222222222222222222222cc00cc00c800c800cc00cc00000000000000000000000003333333333333333
  | 0, 9 => 0xcccc0000cccccccccccccccccccf3003300320032003300330030003000c0c0c0c0c080c080c0c0c0c0c080c0830303030030303033030303003030303ccccccccc888c88800000000000000033333333333333333000300030003000c888c888c888c88800000000000000032323232323232323232323200000000
  | 0, 10 => 0xcccc0000cccc0c0ccccc0c0ccccf00033003000330030003300300033008800880088008800880088008800880333333333030303030303030303030300c0c0c0c040404040c0c0c0c040404073003300330000003300330033000000c0c0c0c0c8c8c8c8c0c0c0c0c8c8c8ca2003300220033002200330022003300
  | 0, 11 => 0x888888888888888888008800880088033330000333300003333000000000000c888c888c888c888c000c000c000c00333333332200220000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333222222223333333322222222c8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c32320000323200003232000032320000
  | 0, 12 => 0xcccccc00cccc000000000000000000033003300220022003300330000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc33330000222200003333000022220000c0c0c0c0c0c00000c0c0c0c0c0c000033333333330033003333333333003300880088008800880088008800000000033333333000000003300330000000000
  | 0, 13 => 0xccccccccc0c0c0c0ccccccccc0c0c0c30303030000000003030303000000000c0cc0000c0cc0000c0cc0000c0cc000333330303232303030303030303030300000cccccccccccc0000cccccccccccf3330000323200003333000032320000cc00cc00cc00cc00cc000000cc0000033333333222200003333333322220000
  | 0, 14 => 0xccccccccccccccccc0c00000c0c00003333333322222222333300002222000000cc00cc44cc44cc00cc00cc44cc44cf2322222323222223030202030302020cc88cc8888888888cc88cc888888888b0303030303030303000300030003000c000c000c000c000c000c000000000011111111111111111111111111111111
  | 0, 15 => 0x888888888800880000000000000000032003300320033003200330032003300c0c0ccccc0c0ccccc0c0ccccc0c0cccf2323232323032303030303030303030c8c88888c8c88888c8c88888c8c8888b30033003300330030000000300000000000cccc00cccccc0000cccc00cccccf0303030303030300000000000000000
  | 1, 0 => 0xcccccccc8888888800000000000000032303230323032303230323032303230888888888888888800000000000000033333333323232323030303030303030cccc888888888888cccc88888888888b3330000303000003030000030300000c800c800c800c800c800c800c800c8030303030202020203030303020202020
  | 1, 1 => 0x888888888888000088888888888800033330000322200003333000032220000ccccccccc8c80000ccccccccc8c80003232323232003200303030303000300000cc00cc00cc00cccc00cc00cc00cc03333330033330000330033000000000000cc00cc04cc04cc00cc00cc04cc04cf0303030303030303030303000000000
  | 1, 2 => 0x40404040404040404040404040404072323232322232223030303030003000cccc0000c8c80000cccc0000888800022222200222222002222220022222200c8c8c8c8c8c8c8c8c0c0c0c0c8c8c8cb0003000300030003000000030000000888888888888888888888888000000030033003300330033003300330033003
  | 1, 3 => 0xc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0cf3333333303000003030000030300000cccccccc00000000cc000000000000033333333323230300000000000000000cccccc00cc00cc00000000000000000333333333232323233333333323232320000cccc0000cccc0000ccccccccccce2222222220022002222222222002200
  | 1, 4 => 0xccccccccccccccccc0c0c0c0c0c0c0c3333333322220000000000000000000000000000cccccccc0000cccccccccccf3330000333300003300000000000000c8cc0000c8cc0000c8cc0000c8cc00033003300330033003000300000000000c8c8c8c8c8c8c8c8c0c0c8c8c0c0c8cb3333333222222223322332222222222
  | 1, 5 => 0xccccccccc800c80000000000000000033333333303030300000000000000000c0c0c0c0c0c0c0c00c0c0c0c0c0c0c0c1011111010111110303333303033333cc0000cccc0000cccc0000cccc0000cf33300002222000000000000000000000c0c00000c0c00000c0c00000c0c00033330000323000003333000032300000
  | 1, 6 => 0xcccccccc88008800cccccccc880088033333333222222222222222222222222cccccccccc00000000000000000000033003300330033003300000000000000c8c8c8c800000000c8c8c8c800000002222000022220000000000000000000000cccccc00cccccc00cccccc00cccccf3330000323200003333000030300000
  | 1, 7 => 0xc8008800c8008800c0000000c00000032323200323232003030300030303000000000000000cccccccccccccccccccf0003000300000003000300030000000cccccccc0000000000000000cccccccc000333300003333003333330033333300cc00cccc00cc0000cc00cccc00cc033333333323232323333333300000000
  | 1, 8 => 0xcc00cc00cc000000cc000000cc0000033333300000000003300330000000000cccccccc00000000c8c8c8c8000000000000033333333330000003333333333cc00cc008800880088008800880088033333333333333333333000033330000cccccccc88888888c0c0c0c0808080833330000220000003333000022000000
  | 1, 9 => 0x4040000040400000c0c00000c0c00032323333323233333030303030303030cccc0000cc000000cccc0000000000032323222323232223030300030303000ccccc0c0ccccc0c0ccccc0c0ccccc0c33330000333300000000333300003333c0c08080c0c08080c0c08080c0c080833303330222022203330333022202220
  | 1, 10 => 0xcccccc0000000000cccc000000000003030303032323232303030303030303088cc000088cc000088cc000088cc00000000000333333333333333333333333888888888888888888880000888800033330000332200003333000033220000c8c8c8c8c8c8c8c8888888888888888b2220000322200003222000032220000
  | 1, 11 => 0xc8c8ccccc8c8ccccc0c0ccccc0c0cccf2323232323232323000300030003000c0c00000c8c88888c0c00000c8c8888a200220022002200220000002200000000cccc0000cccc0000cccc0000cccc03030000032320000303000003232000000000000040404040c0c0c0c0c0c0c0f3003300330000003300330000000000
  | 1, 12 => 0xcc00cc00cc00cccccccccccccccccf3333333323232323333333330303030c0c0c0c0c0c0c0c0c0c0c0c080808083232222232322222303000003030000004040404040404040c0c0c0c0c0c0c0e2220000220000002222000022000000ccccccccc8c0c8c0c0c0c0c0c0c0c0c33303330333033303030303030303030
  | 1, 13 => 0xccccccccccccccccc0c0c0c0000000033330000000033333333000000003333cccccc8888888888cccccc888888888b33332323232323230303030303030300000000004040404cccccccccccccccf3333333333333333333333300000000cccc0000cccc0000cccc0000888800000000000333333333333333300000000
  | 1, 14 => 0xccccccccc8c8888800000000000000033333333222200003333333300000000cccccc0088888800cccccc00888888030303000303030003030300030303000880088008800880000000000000000000000000000000000303030303030303c0c0c0c0ccccccccc0c0c0c0cccccccc0000000323232320000000032323232
  | 1, 15 => 0xccccccccc8c8c8c8c8c8c8c8c8c8c8c80000033000000333333333333333333ccc0ccc0c8c0c8c0ccc0ccc0c8c0c8c222222002222220000000000000000000c0ccccc0c0ccccc0c0ccccc0c0ccccc1330133013301330333033303330333c8888888c8888888c0000000c00000022222222222222222020202020202020
  | 2, 0 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccf3333333000000003333330000000000444400004444000044440000444400000000000111100000000000011110000000c000c000c000c000c000c000c000e2222222323232322222222232323232cc00cc00cc00cc00cc00cccccc00cccf0003000303030303000300030303030
  | 2, 1 => 0xcccccc00cc00cc00cccccc00cc00cc0222233332222333322223333222233338888888888888888cccccccccccccccf3333330333333300000000000000000cccccccc88888888c8c8c8c88888888b2333233323332333233323332333233c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc0000000222222220000000022222222
  | 2, 2 => 0xcc00000088000000cc000000880000033333333333300003333333333330000c0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c33003300330033003300330022002200cccc0000cccccccccccc0000cccccccc0000000333300000000000033330000044404440444044404440444044404440000000000000003333333333330000
  | 2, 3 => 0xc800c800c800c80000000000000000022223322222233222222332222223322080800000808000008080000080800030303030300030003030303030003000444400004444000000000000000000022002200220022003300330033003300000000000c0c0c0c000000000c0c0c0d1111111111111111100110011001100
  | 2, 4 => 0xc0c0c0c0c0c0c0c0c0c00000c0c0000030003000300030003000300030003008888cccc8888cccc0000cccc0000cccc10100000101000001010000010100008888888888888888c8c8c8c8c8c8c8cb333333332322222333333333232222200cc00cc00cc00cc00cc000000cc00033333333223322333333333322332233
  | 2, 5 => 0xcc00cc00cc00cc00cc0ccc0ccc0ccc0f300330030003000330033003000300000cc00cc00cc00cc00cc00cccccccccf333000033330000333300003300000088cccccc88cccccc88cccccc88cccccf0303330303033303030333030303330c080c080c080c080c080c080c080c0833003300220022000000000000000000
  | 2, 6 => 0xccccccccc8c0c8c0ccccccccc8c0c8c22222020222220202222202022222020444444444400440044444444440044022332233223322332233223322332233cc88cc0088880000cc88cc00888800032323232323232323232000032320000888888888888888888888888cccccccf1303130313031303130313031303130
  | 2, 7 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc3333222222222222000000000000000000000000cccccccc00000000cc00cc022222222222222220000000022222222c0c00000c0c00000c0c000000000000000000000033003333333333333333330000c0c00000c0c00000c0c00000c0c30300030303000303030003030300030
  | 2, 8 => 0xccccc0c088888080ccccc0c0888880800000000003300330000000000330033c0ccc0ccc0c0c0c0c0ccc0ccc0c0c0c00330033003300330333033303330333cccccccccc00cc00cccccccc000000033330000333300333333000033330033c0c00000c0c00000c0c0c0c0c0c0c0c33333232333332323333303033333030
  | 2, 9 => 0xcccccccccc00cc00cc00cc00cc00cc02323232322222222232323232222222204040c0c04040c0c04040c0c04040c0f3333232222222223333323222222222cccccccc88888888cccccccc000000033003300330033003333333333333333cccccccc88008800cccccccc000000033333333333333332222222222222222
  | 2, 10 => 0xcccccc8800000000cccccc880000000110011001100110011001100110011000000cccc0000cccc0000c0c00000c0c33330000333300003330000033300000cccccccccccccccccc00cc00000000011111111111111111111111100000000888888888888cccc888888888888cccf3333333333333333300330033003300
  | 2, 11 => 0x88888888888888888c8c8c8c8c8c8c8f2302200323022003230220032302200cccccccccc000000cccccccccc0000000330033003300330033003300000000888088808880888088808880888088800000000222222220000000000000000cccc00cccccc00cccccc00cccccc00cc0330000003300000033000000330000
  | 2, 12 => 0xccc0ccc0ccc0ccc0000000000000000020202020202020202020202020202020c0c0c0c0c0c0c0c0c0c0c0c00000001111111111111111101010101010101088cc00cc88cc00cc88cc00cc88cc00cf3003300330033003300220033002200c8c8c8c8c8c8c8c8cccccccccccccccc0000033000000330000003300000033
  | 2, 13 => 0x4444444400000000444444473332222323222223333222232322222c0c0c0c0c0c0c0c0cccccccccccccccc000000000000000303030303030303000cc00cc00cc00cc00000000000000003030303000000000303030300000000ccccc0c0ccccc0c0c0c0c0c0c0c0c0c33333333111111113333333300000000
  | 2, 14 => 0xc0c0c0c0c0c0c0c0c0ccc0ccc0ccc0cf3333333323232323333333322222222cccc888888888888cccc0000000000032323333323233333232333332323333ccccccccc8c8c8c8888888888888888b3333232323232323333323232323232cccccccc88888888cccc88888888888b3333333333333333300000033000000
  | 2, 15 => 0x8888888888888888cccc8888cccc88881010101010101010000000000000000cccc00008888000088880000888800033333333333322223333333333332222cccccccc00000000cccccccc0000cccf3333333020202023333333302020202cccccccccccccc0000000000000000000330033333333330033003333333333
  | 3, 0 => 0x888888888888888880008000800080032300000323000003230000032300000c8c8c0c088880000c8c8c0c0888800032003200220022003200320022002200cccccccc00000000cccccccc0c0c0c0f2303230323032302200220022002200cccccc88cccccc8800000000000000003030303030303030300030003000300
  | 3, 1 => 0xcccccccccccccccccccc0000000000033333333000000003333222200000000cccccccc44440000cccccccc444400033323332333233323332333233323332000000004444cccc000000004444cccc303030302020202030303030202020288cc88cc88cc88cc88888888888888891111010111110101111101011111010
  | 3, 2 => 0x8888cccc888888888888cccc888888891111111111111110000000000000000ccccc0c0c0c0c0c0c0c0c0c0c0c0c0c3030000030000000303000003000000088c888c888c888c888c888c888c888cb33322223333222233332222333322220c00cc000c00cc000c00cc000c00cc033333330000000003333333000000000
  | 3, 3 => 0x880088008800880080008000800080033333333000000003333303000000000cccc0000cccc0000cccccccccccccccc0000000000000003333000033330000c0c4c0c4c0c4c0c4c0c4c0c4c0c4c0c70303030303033333030303030303333cccc0000cccc0000c8c80000c8c800033333300333300003333330033330000
  | 3, 4 => 0xc000ccccc000ccccc000ccccc000cccf33300003300000033000000330000008800880088888888880088008888888a2222323222223232222232322222323cc00cc00cc00cc00cc00cc00c000c0011000000110000001100000011000000cccccccccccccccc0000000000cc00ce2202200222022002220220022202200
  | 3, 5 => 0xc8008800c8008800c8008800c80088033002200220022003300220022002200c8c80000c8c80000888800008888000223322332233223300000000000000008800880088008800cccccccccccccccf3333333333333333232323232323232c8c8c8c888888888c8c8c8c88888888b0303333303033333030303030303030
  | 3, 6 => 0x8800880088008800888888888888888a22200002222000033330000333300000c0000000c0000000c0000000c0000032323232320032003232323232003200000000000000000000cc00cc00cc00cf3223322222222222222222222222222cc00cc00cc008800cc00cc00cc0088003030202030302020303020203030202
  | 3, 7 => 0xcccccccccccc0000cccccccc0000000030303030300030003030303030003008800888888008888880088888800888b33333330000333333333333000033330000cccc000000000000cccc000000022222233222222332222223322222233cc00cc00cc00cc0088008800880088032323232222222223030303000000000
  | 3, 8 => 0xc0ccc0c0c0ccc0c0c0ccc0c0c0ccc0c30303333303030303030333330303030cccccccccccccccc000000cc000000cf33333332222333333333333222233338888cccc8888cccc00000000000000030303030303030303030303033333333cccc888800000000cccc8888000000033333300333333003333000033330000
  | 3, 9 => 0xcccccc00cccccc00cc00cc00cc00cc00011001111111111001100111111111188cc88cc88cc88cccccccccccccccccf30000003300000033000000000000000000cccc0000cc000000cccc0000cc033003300330030003300330033003000cccccccccccccccc00000000cccccccc0000000333333330000000000000000
  | 3, 10 => 0x80808080808080800000000000000001013333010133330101333301013333888888888888888800008888000088880330033003333330033003300333333cccccc00cccc0000cccc0000cccc00022222222222222222222333322223333000000000c0c0c0c0c0c0c0c0c0c0c0e2220000222200002200000022000000
  | 3, 11 => 0xc8c8c800c8c8c800c8c8c800c8c8c80303030333030303330303033303030330000000000000000cccccc00cccccc033333333000000333333333300000033c8c8c8c88888888800000000000000000000000111111110000000000000000444444004444440044444400444444033223322332233223322332233223322
  | 3, 12 => 0xcccccccccccccccccccccccc888888880000000111111113333333333333333000000004444444400000000cccccccc1010101111111110101010111111111cc00cc00cc00cc00cc00cc00cccccccf3333333333033300000000000000000cccccccccccccccc00cc00cc00cc00cc0000000333333000000000033333300
  | 3, 13 => 0xcccccccc04040404cccccccc04040407333333322222222333333333333333300000000c0c0c0c000000000c0c0c0c00000000333333330000000030303030cccccccc00000000888888880000000333333330000000033333333333333330000000000000000cccccccc000000033333333222200002222000022220000
  | 3, 14 => 0xcc88888888888888cc888888888888881010101010101011111111111111111c0ccccccc0ccccccc0ccccccc0cccccc30303000303030003030300030303008888888888888888cccccccc888888880000000010101010000000001010101c4c4c4c4c4c4c4c4c0c0c0c0c0c0c0c00000000111111111111111111111111
  | 3, 15 => 0xccccccccccccccccccccc0c0ccccc0c33333030333330303333000033330000000000000000000044444444444444443030303030303030000000000000000000000000000000000000000cccccccf030303031313131303030303131313188cc888888cc888888cc888888cc888a0202020222222222020202022222222
  | 4, 0 => 0xcc88cc88cc88cc880000000000000003330000033300000333000003330000000000c0c00000c0c00000c0c00000c0f3333333333333333333330033333300ccccccccccccccccccccccccc0c0c0c3333333333333333332233223322332200cc00cc0000000000cc00cc000000033333333300030003333333330003000
  | 4, 1 => 0x44440000444400004444000044473303300333033003330330033303300cc888888cc888888cc888888cc88888b3330000333300002222000022220000cc00cc00cccccccccc00cc00cccccccf3333330333333303333333033333330cccc8888cccc8888888888888888888b3000000330000000000000000000000
  | 4, 2 => 0xccccc8c8ccccc8c8ccccc8c8ccccc8cb33333333030303033333333000000000000000000000000cc00cc00cc00cc033333333333033303333333333303330cc880000cc880000cc880000cc8800033333030000000003333303000000000cccc00000000000000000000000000033333333333333330000333300003333
  | 4, 3 => 0xcccccccccccccccccccccccccc00cc033333333333300003333000033330000cccccc88cccccc88cccccc88cccccc8b33333333333330033333333333333000000cc000000cc000000cc000000cc000000000330033000000000033003300ccc0ccc0cc00cc00ccc0ccc0cc00cc033333030303030303333303030303030
  | 4, 4 => 0xcc00000000000000cc000000000000022222222333333332222222233333333cc00cccccc00cccccc00cccccc00cccf3303030333030303330303033303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20180530100100cc02004003
  | 4, 0, 0 => 0xf0381408d0000081e088034000080742103100003c1a0801f40000203c1e00d00003c1d0700b40000f06c1a00d0000080f064034000040201800d000010170580340000f05414031000020130480340000f0201104100f0380d0300b50000a020090150000080801c054
  | 4, 0, 1 => 0x2a0c83100d0000080f0c00040002a0202f0b900003c080b42640000f0201a07d00003c080b01f40000f0201107d0000082b0800340a8080500c01540003c290700b40000f020280310000081d09c0b400002020130990000081b090034000020942000d0000201a0901f4
  | 4, 0, 2 => 0x20203d00d000008240f01f4000020203b00d0000203a0680340000f0201a0e500003c08068264000020202b00d000008380500b40003703c08069000010350c40340000204c1e00d0000082909c0b4000020202500d0000d80e050034000020d431001000008340cc004
  | 4, 0, 3 => 0x205c1600100003c410c40c4000400080804d0000083f0040340000a0201401502a038350c4035000040d01400d000008380340b40002a020310f900000808090264000020d0140010000201a04c034
  | 5, 0, 0 => 0x2158550880350000203c081501f50000f02053048035000400a8520c44250000f020510480350000210c500880350004f028080c44250000203c4e0500350000203c471340350000f0204c1080350000203c0810c4b50000203c081284950000f020480c40c50000203c470c44650000402045110035000020e0431080b5
  | 5, 0, 1 => 0x203c6610c0350000203c650c0035000021900818c0350006203c0e0500350000f054311840c50000f1803117c0b50005e020311100c50000203c5d00c0b50080f020311700560000a0204216c0550005a028080c40550000202059090035000400080f0201850a808038580c4036000020201d15c035000020fc350c4035
  | 5, 0, 2 => 0xf038311c02350006f1a8081b8035000020206d1100350000203c081b0035000040d031058035000080c4421ac2e5000020201d09c035000021a8080c42650002a14831154035000020c4271080b50002a020311082e50000202051088035000021a431154055000680a808114035000040d0171080350002a02031108675
  | 5, 0, 3 => 0x203c7e1f40350000203c081f02350000203c7b1e8035000000080f0780340000e0c4421e40350000f0683c1087850000203c140800350000203c081dc1f5000020e0451080b5000021d8080c40550000203c431d40350000203c081d0035000361cc0e0c40350000f180721080b50000203c080681f50000f054711080c5
  | 5, 0, 4 => 0x80f020351b8036000020208404c0350a80e0d01d0c4036000020d0311540050000f020290700350000210c271080b50002a020431082e50000203c1d1280b5000830a8080c42e5000020201800c05500002020821100350000f020810680350000203c1d0f00350000814422048035000021a8082000350000f0383108c7f5
  | 5, 0, 5 => 0x203c8b0c4425000021a8081b80350000a0c4420800550000203c7b0f0035000520c4421ac0350000f05020048035000020d8470c403500808228451080360002a14831108035000021a4311080550000203c312240350000f0381d0c42350000203c082208750000f020860680350000f054310308550000203c0801c035
  | 5, 0, 6 => 0x40010340c4425000020d031108675000690c442048055000021a4921080550000f020882440c50000f0206e0301f500002050200880350000203c901080350002a0203123c2e50000203c080c4265000020201409003500002238080c40350008d0a8080c40350000203c410c40350000f0743c0480350000203c08230035
  | 5, 0, 7 => 0x40d0311540350003603831260035000022380810c0350000f0203104826500002190080c42e50000203c3c25c0350000203c0825803500002254080c40350002a020451082e5000020d031108005000020d0312500050002a148431080350000f02018048035000020743c088035000021f87d0880350000f02093048035
  | 5, 0, 8 => 0x340c4420480050000203c1505003500834074310140b60000f0544216c0c5000020209e10805500008274311080550000203c080c49c50005a03c150c40c50000f0201a1081f50000203c431089b50009a03c08068035000080c4422640c500002020180880350080f0380d00c0b60000203c0810c265000020203a0c4035
  | 5, 0, 9 => 0x22a0080c40350002a148451080350000203c081502650a808074310300560000f020a70681f50080f0204300ca66000080c44229405500008290311080c500002020a30c403500002020310882650000f0c4a21080c500002020a1088035000020d0431080050000f280600c40b50000203c0827c035000400080f020145
  | 5, 0, 10 => 0x20205809003500002020300880350000203c082b0035000022ac311080350000202086090035000020204500caa5000040d031108035000040d031250035000020208109003500002020582a40350004003c080501250002a020311102e50000203c4705c0350000f054881080c5000020903c1087850000f0383108c855
  | 5, 0, 11 => 0x21a431014b250000203c290f0035000020c4422c400500002020090900350000203c150c4875000020203104c035000022c0080c40350000203c1b29c0350000f180311540b50000a020311540550000203c080c4af50000f0206e2b88550005e020311c00c5000020203a15003500040008080502250000203c08108ad5
  | 5, 0, 12 => 0x203ca70801f5000b803c080c40c52dc020204500c056000020201d08403500036038311082350005e020312d80c50002a02031108b5500036038311c003500002020380500350002a14831110035000021a4311100550002a020631082e5000022d0311080550000203c291280b5000040d0431080350000f020b30c4265
  | 5, 0, 13 => 0x9a008080900350000a020311080550000203c080780350000f020140480350002a148bc108035000080c4111080550000f02031108bb50000203c3c0c0035000020c4422e80b5000020fc340500350000003c080681f40000f054312440c50000f0384216c2350005a03c0e0c42350000f0c4422e40350005e0201d0c40c5
  | 5, 0, 14 => 0x2020a70901f503c2a0201400c0c6000040c4422c403500002308080500550000203c080cc0050000203c083047850002a1486310803500002300081140350000203c1b16c0350000203c0e0c00350000203c082fc035000600e0311080b50000203c082f8035000360381d0c40350a8080c40c014856000bd0a8080c4425
  | 5, 0, 15 => 0xf0741a0800350000f020c50c41f50082a020350c40360000203c08200265000340c442310035168020d0310140b60000f020840680350000f0201a00c1f50000f180431080b50006f03c081b8265000020e0311c00b5000400080f11c4350000a020431080550082a0205810c0360000203c4330c0350080f020140300b6
  | 5, 1, 0 => 0x203c0833c0350000203c08338035000cd038311080350000203c0833003500008114111080550000203c081b82650000231c311080550000232c080600350082a0201400c0560000202031108ca50000203c080a003500002190083240350000203cc810c035000020e01d0c40b50002a31c31108035000c60d031108035
  | 5, 1, 1 => 0xf360311080c50000203c840800350000203c08210785000d7020311080550000203c4710c0350000f020d6048035000080741a0900350000202045354035000d403c150c4425000021a43134c055000020204521c055000360383100c8550000203c320c403500002348470c40350000f0201a3440350082a020d010c036
  | 5, 1, 2 => 0x4003c080741a50080f020090300560005a0080804c035000020201300c8750000203c0829c1f5000021a4313700550000f0201a1e08550000203c0805026500002020ce08803500002308080240550000f11c43048035000020c44236c0350000a02031014b250000f020da0480350000f054311080c50000203c08364035
  | 5, 1, 3 => 0x21a81b0c4035000400080f06c3150000203c81380035000150c4420880c500002020df0880350000f020a70481f50000203c0837803500002020580c40050000203c5d080035000360384216c0350000203c083740350005a0d80e0c40350000f054431080c50000211c43088035000020e03102c855000020202400c1f5
  | 5, 1, 4 => 0x20d01d0c40050000203ce30800350000f054451080c5000400080f0208450000f020310681f50000f0201d0b003500002020243440350000f0201d044035000020fc08060035000020fc1705803500036038313880350000f020dd0480350000f054541080c50000203c08384035000020d0311c0005000021a831080035
  | 5, 1, 5 => 0x203c1b0c4035000e603c080b403500002020581f40350000f0207b0680350000f0201d0681f50000202024108ae50000203c0839487500004020580c4035000021f831088035000040d031108005000020e04216c0b50000203ce40800350005a008380c40b50000203c080040350000f0201d0680350000203c08050ae5
  | 5, 1, 6 => 0x203c083b0035000eb0080f0203150000e0c442088235000ea03c080500c5000023a4080c487500040008080742450000f054311100c50000203c080500050000f02060050035000370080f020a75000e803c080c44250000203c080502e5000400080f0205d5000020e0721080b5000040d0311c0035000e7008380c4425
  | 5, 1, 7 => 0xa020311c0055000ed010340c40350080f0201800c0c6000020d0310008550000f020840480350000203c52050035000400080f020e350005e054311080c50000203c0829c3950000203c0829c2650000f0201a25c035000040d01d0c40350000203c1b10c0350000205c420140b50000203c082100350000f06c31048035
  | 5, 1, 8 => 0x5a008340c4005000040d03100c855000023d4340c4035000020d0f410800503c0e0c40c02cf360000203c0816c2650000f038311102350000203c083c81f50000f0205d0480350000a0201d0c40550000f020f13c00350000203c1b1140350000203c083bc1f50000403c08050035000ee020311080350000203c08174035
  | 5, 1, 9 => 0x2074240f00350000f02088030855000020d031000fc50004003c0814412500002190083ec035000040d0f41080350000203c083e80350000203c431540050000203c083e40350000f020e30480350000f0201a3e07850000203c080c4f75000400080f0205150000202013108035000020d04216c0053d8020204500c056
  | 5, 1, 10 => 0xf02014068035000020d0310580050000f020ff068035000020d017108005000fe008340c44250000203c082102650000203cfd10c0350000a02031014855000040d04216c0350000f0201d3bc0c50005a010340c4035
  | 6, 0, 0 => 0x5a0080f0210700d8004180f020311080360000203c730204300d800008080c5050880360000f0201a108031e18000080f020840c40360000203c080c50400d8000085e02031108036000b70080f0c42000d8000080f10c4240c0360000f1cc080c41200d8000080f020811b80360000f020314081200d8000080f020311082660000203d010c44200d80003c0840042048036
  | 6, 0, 1 => 0x203c640205b00d8000080f074310800360000203c080340302d80043440008080c42260000203c450f04200d80003c311c0200480360000203c082186e00d8000080f020311090c60000f0210b0c41a00d8000080f429090800360000f0c4200490800d8000000f020510480350000203c312d82000d8000080f06c1d0c4036008080d01d0c403015c000080f0205b25c036
  | 6, 0, 2 => 0x5a008081f42200d8020a8081144200c0570000203c080c51100d8004400203c080c44260009a0080f020310998001680203c0813403600002334080c44200d800008380c44200c0b60000203d091542000d80043c0f0383110803600002308080c4052c98000080f10c700800360000203c080c50e00d80003c08074f10480360000f280081803100d8001680203c080c4466
  | 6, 0, 3 => 0x20d8080c4032158000080f021151080360000232c081603100d80003c080c41200c1f60005a0080f4503100d80203c0e0c40302c857000021cc080c42200d8000080f020442a4036000020204500c052c9800008c2020311100560000f028080c40321580044c080c4424480360005a0080f11c4300d8001000203c080c4d360000203c083d0032158000100f0c442080036
  | 6, 0, 4 => 0x203c081504400d8002686f03c081b80360080f02031030052c9c000080f0204300c1f60000203c080c40346d8000080f0211a0c40360005e020311081200d80003c081b8424640360000203c080c51800d800008081144400c056000401680203c0816d80003c0810c440480360000203c0845c3100d8004340203c080c4036001160080f0201400d800008080c4241c0036
  | 6, 0, 5 => 0x1220080f0203100d8000080f1f4420800360000203c084704208d8000080f1ec310800360000203c311092100d8004800203c080c4036000021780810c4200d80003c080c41a00c8560000203c080a4a700d800008311c0200880360000203c080c40347d800008080c51e088036000000a8080c4420b94000080f020a9474036000400080f0c4202158000080f0211c1c0036
  | 6, 0, 6 => 0x9a0080f0208000d8000080f020314ac0360000203c431080302d80003c080c50e048036000020212a1082200d8000080f4a4420800360010d1000203c0811580003c1d0c4200480360000f020631081200d8000080f0203100d2860000203c0849c7000d8000080f109260800360000203c080c52500d8000080f02031490036000400080f021230c58000080f02045414036
  | 6, 0, 7 => 0x203c084c83100d8000080f0201404803600002020431102200d8000080f020314c40360000203c084c03100d8000080f4bc311080360000203d2e0c45500d8000080f0c4424b40360000203c0810d0e00d8000080f02031174036000024b0080c44200d800008080c42200c1f60004003c08180311098000080f07443080036000080c4440881200d8000080f1a527108036
  | 6, 0, 8 => 0xf020314d81200d8000080f020314d4036000023a4080c44200d80000808074310900360006803c080c41200d8004340f020310480360000203c084d05b00d8000080f020a715478600002028080c4420158000080f0205929c0360000203c730204500d8001000203c314d0206000ea03c150c4420318000080f02043444036000000080f0502000d4000080f4cc080c4036
  | 6, 0, 9 => 0x203c0810d3600d8000080f4244208003600002020631082200d8000080f020a73e07860000203c08110fb00d8001bc081b842088036000680080f0204300d8004340203c0810c0360000f0205b048032158000000203c1d0f00350000203d381082000d8004582a0204216c0360000203c08220032158000080f0207200c856001161682a0203100d8004dc0203c080c4036
  | 6, 0, 10 => 0x400080f4fc431098000080f0203100d3e60000f020600c45500d80003c080c4424f40360000f020310493c00d8000085e0213b1080360000203c080d01400d8004e80203c080c442600002020314382200d8020a8080c403014b27000020207d1093900d8000080f0201d3bc0360000203c080c4550b98000080f114700800360000203c310f04400d8000081d0c420088036
  | 6, 0, 11 => 0x203c4241c2000d8000080f0c49708003600002020311dc4201580003c431081200c0b60000f020313441200d8020a8080c44400c0570006203c0e0c4032158001680203c083240360009a0080f0206e00d8000080f054311c0036000400080f0203142180f0a8080381d0c403700002508080c44200d8001000203c085044260000203c080c4550018000094003c08050036
  | 6, 0, 12 => 0x203c080c54821d80003c080c4980480360000203c640c42000d8004340202031088036000000a8520c44200d4000080f0206323c0360000203c080a44a00d8001000203c690c442600000008690c44201540003c08114440480360000251c0f0203100d80003c0e0c4425180360000203c085144200d8003a80f020311540c60000203c311094400d80050c0f020311080c6
  | 6, 0, 13 => 0x2020310844200d85a0080f0383100c0b70000f028081085b00d8000087d108200880360014b0080f0205b00d8001680f028080c40360014a1000203c431098001680203c083d00360000203c0810c9800d8000080816c2200c856000000080f0201800d4000085e020451080360000203c081744300d9490080f0203100c0b700002020314d82200d8000a8080c44200c2e6
  | 6, 0, 14 => 0x80c50e0881200d800008080c4d10880360000203d4f0c44202d8000080f0201d3c80360000f424420801200d8000080f0214e16c036000020d8081085b00d8001000203c520c4426000402dc0203c080c58000080f02031534036000020207d1144200d8000080f4fc431540360005a008360203100d8000d8080383110803600002020314942200d8000094c03c080c4036
  | 6, 0, 15 => 0x400080f020312d9800008cb020451540360005a03c080c41a00d8000080f020311542360000203c081150e00d8000000203c080c42650005a0080f0205b00d8000080f0201400c786000400080f1085b0818000080f0205b00c8760000203c080c4e300d80203c08038580c40370000203c1d1142000d8001005a0080f0c42060000203d500c44202d800008431082200c0b6
  | 6, 1, 0 => 0x202031108ba00d80003c0854c311080c6000400080f0201d0c58000080f0541d0c403600002020312602200d8000080f02031548036000d43a80f020311098001000f020311c012600002540380c44202d8000080f0205f16c03600002020451102200d8001000f020310490860000203c690c45500d8000080810d0e0880360000f0201a1085b00d8000080f02031544036
  | 6, 1, 1 => 0xf020600c44200d800008080904200c7860000203c081645b00d800000020d0311080050000203c520c45500d8000080f0201700c8560000203c081153600d8000080f020311082e600002550080c44200d8001a00203c08114036000400100f020311098000080f02031108676000370080f0203100d8000080f020311400360000203cfd0203100d8001000203c0810c706
  | 6, 1, 2 => 0x20d8080c4e200d80003c080c41200d5a600008180380c44200d8000080f020480c403600002564311095800d80055c0f020311080360000232c0f0201400d8001000203c080c55660000203c760203100d8004880203c0811403600002020311095500d8000080f1ec450800360000203c5516c2000d80003c080c4d30480360000203c080c4420018000080f02031250006
  | 6, 1, 3 => 0x203d5010c4202d8000080f0c4425700360000f0c420048032158000080f0207217c036001160a8311082000d8000080f4fc4356c036000400080f0207d1098001680f0205b048036000400080f0207b0c58001680203c082200360000203c080c40329980003d500c4420480b60005a0080f0207200d80010002020311c02260000203c0810cd300d8003a80f020311080c6
  | 6, 1, 4 => 0x2178080c44400d8001000203c08074436000020d0311096000d8000080f020a705003600002190080c44500d8000080f0203157c036000400080f021291098000080f020452600360000203c43080032158000080f0215e0c40360015d03c0e0c44200d8001000f0201d0c41260000403c080c45500d80003c0829c42048786000620d80e0c44200d8001000203c08109266
  | 6, 1, 5 => 0xf0203110812001800008c20203134c0560000202031090032158000080f020315900360000203c6d1082000d8000083f020580c40360000203c3158c2000d8000080f588311080360080f0201d0c40502dc00000400080f0201450000f02031108120b98000083f0d0311080060000203c150c46100d800008080c4d30880360000203cc91082000d800584400080f020316
  | 6, 1, 6 => 0x203c0810c420018000080f0204259403600002020454382200d8000080f020631100360000f0206010c4200d800168020205b0880360000203c08470032158001bc0f0206e1100360080f038340743100dc000080f0207d1540360000203c690c44200d800008080e0311c003600002540311082202d8000080f0203100c3960000203c080c4030998000080f020431082e6
  | 6, 1, 7 => 0xea03c0810c42031800008081dc451080560000203c080756a00d800008085a445108036001680080f0203100d800100020201d0c42260000f028311082000d8000080829c420887860014a0080f10c4200d80052c0203c310800360000203c431080359d8000080f3d0420800360000203c5b5982000d80203c082043100c05700002020380c44202d800008310802200c856
  | 6, 1, 8 => 0x25b80f0203100d8001000203c08109076000400080f0203125d800008080c4420882e60005a0080f0c42000d8005b40203c085b04260000203c310800321d800008340c44200c0060000203c520c44200d8000080f0203121c7860005a0080f06c3100d800008080c4500880360000203c290c42000d85a008080d03100c057000020d8311082000d8000080f10c4200d6b6
  | 6, 1, 9 => 0x203c692484200d8000080f020434200360000203c08114d300d8000097103c080c40360080f0a8431080302dc001000203c6402031600002021700c4420158000080f0210a4240360000203c470d03100d8000080f0205b5bc0360000202031108220018000080f020312d80360000f4fc431081200d80003c31068420800360000203c4216c2000d8000083f0d0311c0036
  | 6, 1, 10 => 0x203c0810c4208d8000100f020312500360080f020340c40321dc000080f540451080b600040008081f4420898000080f020315cc03600002020380743100d8001680203c0805c0360000f1a4311081200d8000080f054311080c600000010340c44200d4000080f021091540360008d0080f0203100d8000097203c080c4036000ea0203110822031800008314d020088036
  | 6, 1, 11 => 0x5a0080f0208400d8000080f0208400c8760000203c085dc4200d8003a80f020541080c6001760080f0203100d8000080f021265980360000203d750203100d8000080f1142000c8560000203c085d03100d8000080f10c4400c0b60000203c6910c4200d8000080f164310800360000203c080c48f0b980003c08314311080360000203c081983100d8000100f02031108036
  | 6, 1, 12 => 0x203c5210c4200d8005ec0f020311080360000203c082445b00d8000080f220420800360017a0080f0205b00d8001680f0c4200480360000203c081584200d8000080f0a4430800360000203c721082000d8001000203c0805003600002020310890800d8000080f020311097960006203c311097800d8000080f0543100c8560000f148311081200d8000093f10c42088036
  | 6, 1, 13 => 0x203c081092600d800008690c4420880360000f038311080c02d80003c08180451080360005a0080f10c2000d8000080f0203100d7e60000203c081c0a900d800008c2020311c005600002020311082208d8000080f020315f4036000020fc340743100d80003c080c4b60480360017c008640203100d8000080f0207d1080360000f1085b0801200d8000080f0201416c036
  | 6, 1, 14 => 0x203c080c442605800008360211c1080360000203c081098000d80003c08274311080360000203c081507000d800008ed03c080c403600002020451c0030158000fc040d0311080360000f020431c01200d80003c0810c124200360000203ca70f0421e18000080f020432d80360000203c080c47500d800100025fc0f0203160000f0201d0c41200d800008081f455088036
  | 6, 1, 15 => 0x403c0810c4200d80003c0a021271080360000203c08204a700d80002031068241080360018303c080c44200d8002dc020203108803600002020241085b00d8001bc0203c3c1080360005a008080c42400d8001000203c081ec456000400080f0205516d80000808114420140b6001610080f0203100d8000080f020316080360080f020342204200dc000080f0209e108036
  | 6, 2, 0 => 0x203c0810d8700d8000080f020882440360000203c081b80307d8001000f020310488560000203c086183100d800008640203100c0560000203c086143100d8000080f021840c4036000404582a0203110980003c08144310480360000f020315581200d8000084216c200880360000203c085784500d800168020c420088036000400080f020314d18001680203c08470036
  | 6, 2, 1 => 0x3c2a0201d0c403031c000080f1a4451080360018d0080f0203100d8000080f630810c40360000203c080c58b00d8000080f1483123c0360000203c08074a900d800008c20201d0c40560000203c0816d8a00d80003c08109260480360000203c316242000d8000080f020316200360000f0207d1081200d8001000203c0810c8560000f0207b0c41200d80003c080c442294036
  | 6, 2, 2 => 0x19003c080c44200d8000080f0746e0800360000203c080745400d8000080f020140800360000203c310816f00d8000098f02031108056000020201d114030158000080f0210b0c40360000f0201d10c1200d8006380f020311080360000203c080c49700d800008085d0310880360000203d500c44402d8000080f020542d80360000f021291081200d80203c08074310300b7
  | 6, 2, 3 => 0x14b03c080c4030318000000a020311080550004052c0203c080c58001000203c083d04260000203c521144200d8001000203c0816d6660000203c081099100d8000082a020580c40360000203c080c44211980203c082043100c0c70000003c080501200d4004582a0203115403600002020315582200d8000083f03c080500360000203c640203100d8000080f020703ec036
  | 6, 2, 4 => 0x400080f0203121d8001680203c150c40360006203c0e4704200d8000080f0205b00d9660000203c086544200d80000836021941080360000f020600c44400d80203c080d01d1b803700002020424982200d8000080f0c59308003600002648081603100d8000080f11c4310803603c0e0c44200c0c02dc001680203c450800360000203c171082000d8000080f0201d090036
  | 6, 2, 5 => 0x203c086684200d800008086643110803600002020690c44201580003c08109070480360000f0203125c1200d8000080f0503108003600002660081144200d8000080f0c4910800360000203c6a0203100d800008081ec4500c0560004003c080c41a1098001000203c081085b60000203c080c59700d8000080f0544216c036000401680203c080c58001bc0203c1b0c4036
  | 6, 2, 6 => 0x400080f020590c580003d4f03831108036000020d8080c45500d8000080f0201d068036000025fc0f0203100d80000808290311080360019e03c080c44200d80003c64020310480360000203c0805c1600d80067402670080c44260000203c0e0c44208d8000080f0204325c0360000203c083d05500d800008080e03100c8560002a020520c44200d8000080f0219b108036
  | 6, 2, 7 => 0x203c080500307d8000080f020316900360000203da30c44200d8000080f020316880360000f020310685500d8020a8080743100c0570000203c080c44268580000831090420800360000203c080747700d8000080f02045680036000400080f0c4550818000080f0201d3800360000203c310f19f00d8000080f1900810c0360000203c081155600d8000080f0208116c036
  | 6, 2, 8 => 0x1160a8080c44200d8000080f020a71081f60000f02031068f800d8001000f0204216c1260009a0080f020a700d80003c082204200c0c60000203c083e05b00d8000080f1a431110036000020204241c2200d8001000203c082204260000f020316941200d8000080f05488108036000401680f020310498000083f0d03100c856000400080f0207210980003c5e020311080c6
  | 6, 2, 9 => 0x203c080c56300d8000080f02031108b560000203c4416c2000d8000080f6a43108003600002020340c44200180003c080c4423100361680203c080c40502dc00028080c44200c0560000203c080c41800d8000080f0203100c49600002021a81082200d8000080f021a710803600002190080c42200d8000080f49c4208003600002021a60c44200d8001005a0080f020436
  | 6, 2, 10 => 0x203c0856c5b00d8000080f020316b40360000203c31080036b18000080f020f42500360000f020311082c00d8000080f020423c87860000f020310444200d8006ac400080f02031600002020451080c015800008080c5970880360000203c086a83107d80003c081ec450480360000f0205516c1200d8000080f020881540360000f020c60c44200d8000080f02072154036
  | 6, 2, 11 => 0x203c082084200d8000080f19008114036000020204500c0521580003c0810c1200c856001160a80810c4200d800458830a8080c40360000203c310800365980203c080c40c02c8570000203c080c54e00d8020a8340c44200c0b703c2a0203100c0c215c001880f038311540360000203c086b83100d80203c0e0c44200c0b70000203c082a403215800008c202031014856
  | 6, 2, 12 => 0x2020381085b00d8000080f020316c80360005a0080f6c43100d80016802020380c40360000f0201d1b8030318000080f020426c0036000400080f0201d1b98000080f021af0c40360000203c0810c031258001000203c080c56f60000f020310684200d8000080f0209416c0360000203c08150032158001bc0f0206e1c0036000400080f0c4420818000080f0203100c876
  | 6, 2, 13 => 0xb80080f0203100d8000080f204310800360000203c2a0201400d80203c150d031108037000400080f020316dd8000083f0d0f4108036000400080f02017109800008c203c080500360000203c081112600d8001000203db60203160000203c08109b500d800008080c53408803600002020380c45f00d8000080f021b40c40360080f0a8080744300dc000080f0c4426cc0b6
  | 6, 2, 14 => 0x400080f020312458000080f05431244036000020fc341085b00d8000080f218310800360005a0083f0d03100d8000000203c4710c0350014b0080f0204300d8003980203c080c40360006803c2a0203100d8002680203c0816c03600002021a71082200d8000080f0201d0c42660014b03c080c41200d80003c083d0420480360000203c080c5b800d80003c0816d66048036
  | 6, 2, 15 => 0x203c0805c5500d8000088303c0816c0360005a0080f0204300d8001000203c431082060000203c0810c0321d8000080f020fb00c856001160a8080c48f00d8000080f160310800360000f0204216c1200d8000080f020316e80360000203c43109b900d8001680f020310480360004003c311082004980003c080c41200c876000400080f020140c58000080f0c4f8080036
  | 6, 3, 0 => 0x1bf0a8080c44200d80013c02308080c4426001160a8081144200d8003080a020311080560000203c081110700d8000080f020140b403600040008080c4241098000080f020426f80360000f020590c41200d800028080c4420880360000003c150c442031400008080c5bd0880360000f0201d0684200d800010080d031108036001bc02031109bb00d80003c0806843108036
  | 6, 3, 1 => 0xf020721081200d8000080f0201438c0360000203c080c40370d8001680203c082a40360000203c087084200d80016802308080c40560005a7040f0203100d800009c0020311080560000203c315982000d800008080c45f0880360004f008081144200d8006ac0203c080c40360000203d091c02000d800100020c4420802260000203c081644300d8001000203c08470426
  | 6, 3, 2 => 0x203c1b0c44200d8000080f021c71080360005a00808114030158001680f020430480360000203c080c58900d8000080805c4200c056000000080f020a707d40003c08074a706803600002021c61082200d8000080f02031109c56001c4008080c42200d80003c08220420480360000203c081f50e00d80045802190080c403600002308081085b0158000083f03c43154036
  | 6, 3, 3 => 0x202031109cb00d800008080c4243e0036000020c4550802200d8000080f020315bc0361a00203c080c40302dc0203c08228311080370000203c0823c5b00d80003c08114111080360000203c311082000d8001000203c080756c60000203c312502000d8000080f72831108036000400080f021a90c580003c081501a1080360000f02031109c97218001680203c08150036
  | 6, 3, 4 => 0x203c4241c0302d80003c150c44200c0c6000400080f054311098000080f020310301f60000203c080c5ce00d8002680203c31080036000400080f020316598000080f021af1140360000203c083fc3100d8000080f07509080036001cd0080f0203100d8001000203c451082060009a0080f06c3100d8000080f021271540360080f055cc0c44200dc0203c0e1144200c0b7
  | 6, 3, 5 => 0x203c080c4700018001000203c082043160000f0a8080c4420b98000080f020435bc0360000f020600c47000d800008080e0317400360000203c431082000d8000080f020311c02e60000243c340c44200d80003c080746e0480360000f020310496f00d8000080f020591140360000273c340c44200d80003c31108200480360000203c082104200d8000080f020a71c0786
  | 6, 3, 6 => 0x6f03c081b80321580000836038311080360000203c31109d400d800009d302031108036000020fc340c41600d8000080f0203174803600002020310904200d8000080f02042744036000ea03c080c4700318001680f020b30c40360000f020171081200d8000080f020a700c1f6000020207d4382200d80003c08180311080b6000020fc3405c4200d8000080849c4200c056
  | 6, 3, 7 => 0xf10c420801200d8000080f0201410c0360000203c080c58a00d8000080f020432440360080f038311100302dc000080f4fc431c00360080f0a8080c40321dc000080f074a70800360000203c084145b00d80003c08050310480360000f020312441200d8000a80e0d0311080360000202031089d500d8000080f148311082e6000020c4420802200d8001000203c080c4f86
  | 6, 3, 8 => 0x400080f020431558000100f02031108006000080c4241081200d8003a80f0201d0c40c60004003c080c4550498003a80f020312d80c6000400080f0c4440818000080f0201d0c40060000003c080741a00d40203c730383100c0b70000f020600743100d8000080f0206e25c0360000203c541082000d8000080f0201d0c42e60010d1000203c0816d8000080f02031758036
  | 6, 3, 9 => 0x203c080c5d900d80203c2a0202910c0370000203c7016c2000d8000080f760470c40360000210c420802200d8000080f020315201f60000203c451082000d8000080f148311c0036000020201d0904200d8000080f0203108c7f60000203c083fc5400d8000c44208022048036000400080f0203156d8000080f0205b00dd76000400080f0203159980203c0873031108037
  | 6, 3, 10 => 0x402680203c080c58000082a020451100360000203c082043100d80000808074a70900360000203d09080032158001680203c080c426600002020580c4030158000080f0205b00c1f6000020211c1082200d8000100f020311c00360000f021a90c41200d8000080f0203100dda6000000080f06c3100d4001000203c080c4426000400080f020312518000080f020a7344036
  | 6, 3, 11 => 0x80f0208400d4000080f020a7108ae60000203c0810c03659800009dd03c080c44260004003c080c4420498000080f0745b080036001dc03c080c44200d8000080f0207d1c00360000f0203104803659800100020fc340c44260006f1680f0206e00d800008c2021271080560000203c080c4ae21580003c45108200480360000203c520743100d8000080f0203100ddb6
  | 6, 3, 12 => 0x20fc340c45500d80003c080c4427800360000f020810c41200d8001a00203c0816c0360010d0080f0205b00d80003c08074c50c40360000403c080743100d8000080809045108036000020d0311080502d8001000203c081145560000203c0877c3100d8001680203c08394036000400080f0204310980003c081506e1080360000203c087784200d8001000220c0f020316
  | 6, 3, 13 => 0x4000808114420158001000f020431081260000203c0810cf800d8000080f020310b88560000203c081441200d8001000203c08074a760000f020313e01200d8000080f0201d1f40360000f0206e108032b980003c080c4ef1080c60000203c31109e15ad800008310903c1080360000203c730c42000d800008150c4420880360000203c0829c782158000080f0208110c036
  | 6, 3, 14 => 0x203c080d43100d800008084385b0880360000203c431102000d8000080f020317940360000203c080c5e400d8000000203c081740350000f0c4440801200d8000080f6c4311080360000203de30c44200d8003b40403c080c4036000ea03c080c40c2158001000203c080c48f6000400080f020541098000080f020310008560000203c080c4427898000080f0205810c036
  | 6, 3, 15 => 0xf020312501200d8007980203c080c40360000203c084704400d8000080f020140600360000203c080500302d8000080f300080c4036000020fc340c44200d8000083f0d0312500360000f028080c4d300d800008080c4241100360080f020340c40307dc004582a020311082e60009a0080f0203100d8001000203c081c05b60000203d3f10c0321580003c080c566048036
  | 6, 4, 0 => 0x5a0080f020a71e18007b8400080f0203160000f020f1109ed00d8000080f020a70c41f60000f02031109ec00d8001680f020317ac036001ea7a40f02031109800008080c55b0880360000203c080c5e800d8001bc0203c080c426600002020431542200d8000080f020432500360000220c0f0203100d8000080f020313c0036001e70080f0203121d80003c080c442048036
  | 6, 4, 1 => 0x403c080c4032158000000203c0838c0350000203c08074a700d8000083f0d043108036000023d40f0203100d8000080f0204216c2e60006f03c080684200d8001680203c080c42e6000020201d6643100d8000fc340c4420480360009a0080f0204300d8000080f020f41080060000f020a7068421e18001000203c080745b6001160a8080c47000d8002680f02031048036
  | 6, 4, 2 => 0x203c083d07000d8000080f020317c8036000ea0080f0201400d8000080f021f10c4036000020203109c4200d8000080f05431110036000ea03c081085b031800168ea03c080c40c60000203c081504200d8000080f0c4980800360000f020431081200d8000080f0204216c0060005a0080f0203100180003c080c4123c00360000203c080c5f000d8007bc0203c080c4036
  | 6, 4, 3 => 0xf020317e01200d8000080f7dc080c40360000203c080c48702d80003c080c41a1c00360000f0201d29c1200d8000080f020317d80360000203c0816d0800d8000080f020313040360000203c087d44200d8001680203d3f10c036000e60080f0201400d8004582a0201d0c40360000203c08074a707d8000080f020427d0036000407cc0203c080c58000080f0207d00c856
  | 6, 4, 4 => 0xf0201d0c41a00d8000083f0c4422c40360000203c080c4003f180003c081c05b048036000401bc0f0206e1098000080f020881c00360000f0205b0490800d8007b80203c080c40360000203c082d85b00d8000100f020f4108036000020204309c4200d8000085e05431108036000400080f0203107d8003a80f020881080c60000f020541081200d8000080f020141b8036
  | 6, 4, 5 => 0x6f0080f0201400d8000080f021fa0c4036000400080f0203134580003c080745b048036001f30080f0203100d8003f80203c080c44260005a0080f0207d00d8001000203c0816c856000ea0080f0203121d800434400080f0203160009a03c082cc3100d8000080f020317e40360000203c08050030318000100f0204216c0360005a0100f0203100d8000080f020a725c036
  | 6, 4, 6 => 0x80f0203100c1f60000203c0805c7000d8003a80f020312440c60010d1000f02031049800008040d0311080360000203c08074f100d80003c080c4427ec0c6
  | 7, 0, 0 => 0x203c0807431048037000000080f02063108036000001bc0f0206e1080360010d1000203c080c40370005a0080f02031200037000620080f02031154037000020a8080c44208803700002308080c442088037000400080f0201d0c44270000203c080c4427f4037000400080f0203110c4270000203c080c403030857000000085e020311080360000203c081085b00dfc7000000080f020431100360005a0080f0204216c037
  | 7, 0, 1 => 0x4340203c080c40360000203c080d01d0c40370000203c080c47000c7870000203dd8020431080370000203c080c4431540370000203c314d0420800370000203c080c4425a80370000f760080c4420480370000203c08074810c403700000008080c444088036000000080f0203143803600002540080c442088037000ea0080f0204216c037000000080f0743108003600002648080c4420880370005a3a80203c080c4037
  | 7, 0, 2 => 0x203d500204510803700002760080c442088037000000080f10c4200c0b6000000080f02031344036000ea0080f020881080370000203c2a02045108037000020fc080d031108037000023080f02045108037000027f80f020311080370006f0080f020a71080370000203c311082000c0b70005a0080f020311b80370019d0080f02031108037000000080f0205b00c856000001a00203c080c40360006f0080f0203100c857
  | 7, 0, 3 => 0x203c080c4428040370005a0080f0c442080037000400080f0200e0c44270000203c0829c311c0037000000080f424420800360000203d3f0204216c0370005a0080f4fc080c4037002000080f02031108037000027fc0f02031108037000620080f020311080370000203c081085b0880370000232c0f020311c00370005a0080f02031088037000000080f02045110036000027a40f020311080370000203c311082000c057
  | 7, 0, 4 => 0x620080f020431080370000203d8c0201d0c40370000203c08038311540370006203c080c4420480370000232c0f0201d0c4037000ea0080f0c4420800370000203dd802045108037001160080f0203100c8570000203c080c445154037000001000203c080c47060000203c080c4b61080370005a0080f020315bc0370000203c081085b00c0c70005a0080f0203100c0c700000008080c50e0880360000f0200e0c44200c0c7
  | 7, 0, 5 => 0x80f0c42000c8560000203c080c41200c857001160082a02031108037000001680203c0816c0360000203c08074a70c40370000203c081ec311080373a80203c080d031108038000000080f540311080b60000203c080c4422a40370006f0080f0204216c0370000203c08074b30c40370006f1680203c080c40370009a0080f0201d0c4037002000080f020431080370000203e0202031108037000023080f02031110037
  | 7, 0, 6 => 0x3c08180311080360000203c080d03100c857000000080f020311082e60000203c080c424108037000ea0080f020312440370000203c080744310803700062008080c442088037000001000203c08074316000000080f020a71087860000203c311b8420800370000203c08150311080370000f0201d0c44204803700002020311144200c0570000f0203110c420480370000203c080c4427ec0370000203d5002031110037
  | 7, 0, 7 => 0x203d3f0c442080037000400080f020311080b70000203c0a02031108037000020201d0c4420880370000203c080c4428140370000203c080c44200cae7000028100f020311080370000203c080c47016c037002030080f02031108037000020203110c42088037000003a80f020311080c6000400080f020311c0037001bc0080f020311080370080f020340c46e1080380000203c3110820088037000000080f02031108006
  | 7, 0, 8 => 0x203c08380311080370000203c6402031108037001161680203c080c40370000203c080c442580037000620080f02045108037000000080f4fc43108036001e70080f020311080370000203c080c41a108037000020a8080d0311080370000203e06020311080370000203c311082000c0c70000203c080c44225c0370000203c08038311080370000203c31109e10800370000203c085204216c0370005a0080f02031520037
  | 7, 0, 9 => 0x203c080c44200c2e70006f0080f0c442080037000000080f148311080360000203c080c45500c057000401680203c080c4427000400080f0201d0c40370000203c0829c4200c7870000203c311082000d6b70000202031108224e40370000203c080c45500c0b7000000080f1a431108036000020fc0f020311080070000203c080c4031e08570000203d500c44200c0b70000203c080c477108037001160080f0204216c037
  | 7, 0, 10 => 0xea0080f05431108037001bc008080c4420880370000003c080c470048036000020fc0f020311c00370000003c080c4124200360000232c0f0203100c857000000080f020312d8036001ea1000203c080c44270000203c080c4700800370000203c080c44200c007000000080f1085b0800360000203c080c44200e0770000203c081085b048037000001680203c310800360005a0080f020310480370000f0200e0c442048037
  | 7, 0, 11 => 0x20200e0c4420880370000203c080c5341080370000203c0829c3100c8570017c0080f020311080370000203c081085b4980370000203c080d04216c0370000203c081ec45108037000000100f020311080360005a0080f020340c4037000000080f020431c00360000203c080c44200e087000020203111442088037000000080f0201d0c40360005a0080f020470c4037000ea03c080c44200c0c7000403a80203c080c4427
  | 7, 0, 12 => 0x80f020424980360080f0a8080c4431080380000203c31520420800370000203c0807431080037000000080f0207d1080360000203c080c44200c0b7000000080f0207b0c40360000f020311b84200c0c7000400080f020311b8427000ea0080f0203115403700000008080c470088036000620080f02031110037001430080f02031108037000001000203c080c48560000203c086a831108037000000080f02031558036
  | 7, 0, 13 => 0x28280f020311080370000203c0854c31108037000400080f4fc080c44270000203c08038451080370000203c080c46e154037000023080f0203134c0370000203c080c609108037000000000203c080500350005a0080f0203100c787000400080f020311082270003f0100f02031108037000000080f0201d10c036000000080f021291080360000003c0807431048036000020fc0f0201d0c40370000203c080c4426cc037
  | 7, 0, 14 => 0x1ea0080f020311080370000203e0e02031108037000000080f0204241c036000000080f0203125c0360000203c080e0311080370000203c31108200480370000203c080c4550880370000203c0810c4200c0b70000203e0d020311080370000203c080c44200dfc70000203c080c4428300370000203c081dc45108037000400080f020311080c70000203e0b020311080370000203c080c44200c8770000f020311081200c0b7
  | 7, 0, 15 => 0xf54008180311080370000203c08424420800370005a0080f020a70c40370000203c340c4420800370000203c080c45500c0c70009a1680203c080c40370000203c080c45b00c8570000203d3f020311540370000203c080743100c1f70000203c080c44283c037000ea0080f02031108037000400080f0203100c8570000203c0810c4200c057000000080f190080c40360000203c085c0311080370014a1000203c080c4427
  | 7, 1, 0 => 0xea03c080c4420480370000203c2a020311c0037000023080f020311c0037000028480f020311080370000203c080d0171080370005a0080f02043108037000400080f020315b04270000203c080c44200e117000001000203c081085b6000001005a0080f0203160000f82c080c4420480370005a03c080c4420480370000203c080c442840037000401bc0203c080c44270000f020a70c41a1080370000203c0829c4216c037
  | 7, 1, 1 => 0x203d3f0203156c037000000080f0207b1140360000203c311082000c787000000080f0205516c036000620080f020312600370000203c080c4420880370000203c730200e0c4037002140080f02031108037000ea0080f020431080370006f0080f020311540370000203d090c442080037000023080f1a431108037000d40080f020311080370000203c08038311100370000203e13020311080370000203c080d031058037
  | 7, 1, 2 => 0x28600f020311080370000203c080c4425bc0370000203c080c44200c0c7000000080f0204300c8560000f020311b8420480370000285c0f02031108037000400080f020315204270000203d3f020311080370000003c080c41200c856000020fc0f0203100c857000004582a02031108036002160080f020311080370000203c080c42000c8570000203c084b8311080370000203d50020311080b7000400080f022150c4427
  | 7, 1, 3 => 0x203c0810c420880370000203c080c44200d6b70000203c080c5340800370005a0080f0203116c0370000f0203110822048037000400080f0204216c0370000203c080c4428680370000203c080c44200d677000026480f0201d0c4037000401680203c080c40370000203e19020311080370000232c0f0c442080037000404580203c080c44270000203c2a0201d0c40370000203c080746e108037000023080f0201d0c4037
  | 7, 1, 4 => 0x80f0204216c036000001680203c080c4036000001000203c31108206000000080f0203100c8760000f020311081200c0c70000203d3f02043108037000400080f020311081270080f0a8080c44200c0b80006f0080f020311080370000f4fc080c4420480370000203e0e020451080370000203ca70c4420800370000203c0e0c44200c0b70000052c0203c080c4036000000080f020f4108036000000080f0205b598036
  | 7, 1, 5 => 0x6f03c080c4420480370000203c08854311080370000203c08148311080370000203c080c4550480370000203c080c442724037000020fc0f020f4108037000000080f020590c40360009a1bc0203c080c40370000203c080c442464037000400080f020340c44270000203c080c403014b270000f02031108128680370080f0a8080c44200c0580000202031108226ec0370000203c0810c4200c0c70000003c080c41a108036
  | 7, 1, 6 => 0x400080f020311087870000203dd802129108037000620080f020311c003700002020a70c4241080370000203c086a4311080370000203c08114420880370000203c080d0311540370000203c081504200c0c7000001680203c0810c0360006f0080f020431080370000003c081085b048036000020fc0f0204216c037000000080f02088108036000001680f02031048036000000080f020721080360005a0083f03c080c4037
  | 7, 1, 7 => 0x80f020315bc0360000203c080c44286c037000000080f0c4420800360000203c0810d481080370000203c080c4420480370000203c080c45500c78700002020340c44200c0570000f02031520420480370000203c2a0203100c857000023080f0203100c8570000203c080c4431c00370000203c311085b080037000400080f0c4420800370000203d3f02045108037000620080f020311082370000f02031109c9048037
  | 7, 1, 8 => 0x20fc0f0c44208003700116008080c442088037000027040f020311080370000203c080c4440880370000232c0f02031154037000400080f020a70c44270000203c080d031108037000025640f0c442080037000000080f020171080360000203c081f431108037000028740f020311080370021c0080f020311080370000203c0820431108037000620080f0201d0c40370000203c5e02031108037000000080f0201d1b8036
  | 7, 1, 9 => 0xf0a808038311080370005a008c203c080c403700002020311082286c0370000000831108200880360000203c080d04310803700000008080c4241080360000f020340c4420480370000203c0829c313e0037000001000203c080c45560000243c0f020311080370000203c0829c311540370000203dcf02031108037000000080f10c420800360000203c0810c420480370000003c3110820048036000000080f020140c4036
  | 7, 1, 10 => 0x203c080743125c0370000203c0829c31108037000000080f114420800360000203c082cc311080370009a0080f020311080370021f0080f020311080370000f020311081200c787000400080f020311085b7000028780f020311080370000203c080c44200dc87000000080f021a90c4036000026480f0204216c0370005a0099203c080c40370000203c2a0204216c037000023080f0204216c0370005a0080f0a8080c4037
  | 7, 1, 11 => 0x203c08074a7108037000400083f03c080c44270000203c0829c431080370000203c080c47000c0b70000f020a70c4420480370000203c080c44300c8570000203c080c4422c4037000000080f020810c40360000f020311081200dc870000203c080c4425180370000203c080c45516c0370000203d50020721080370000220c0f02031108037000400080f02031154037000001000203c080c4426000000080f0203100d966
  | 7, 1, 12 => 0x1160080f020631080370006203c08038311080370015d0080f020311080370006f0080f0206e1080370006200836020311080370000203c080743100c0b70000003c080c455048036000020fc0f020311540370000203c086a81d0c4037000400080f020311080370000203e2002031108037000000080f0c4440800360000203c080c4420140b70000203c081085b5a8037000001000203c0810c426000001000f02031108126
  | 7, 1, 13 => 0x3c080c442048036000020fc0f02031108037000020fc0f020312500370016d1000203c080c4427000000083f0d0311080360000203c080c46e1c00370000203c083c431108037000002680203c080c40360000203c080744216c0370005a0080f0201d0c40370005a0080f0203110c037000400080f020431080370000f020311085b0480370004003c080c4420480370000203e2102031108037000ea0080f020311c0037
  | 7, 1, 14 => 0x203c080c44200c1f7000000080f02054108036000400099203c080c44270000003c0810c42048036000020fc0f020431080370000203c080c4420300b70000203c080c622108037000000080f0201d29c03600040008c203c080c44270003f03c080c4420480370000203c080c47000c0c70000f020f10c442048037000000080f020431080360010d1000203c080c4427000000088303c080c4036000ea0080f0201d0c4037
  | 7, 1, 15 => 0x203c080c4d11080370006f0080f0201d0c40370080f02031108030300b8000ea0080f020311080c70000203c080c4ef1080370010d0080f020311080370016d0080f020311080370000f0203188842048037000000080f0207016c0360000203c080743100c0c70000203c080c4b600c0c70006f0080f020311c00370000203c080c4427ac037001e71680203c080c40370000203c080c40302c8570000f02031108127b4037
  | 7, 2, 0 => 0x203c080c4700480370000203c080c41242003700040009e903c080c44270000203c08074315200370000203c080c46e00c8570000203c081085b00c0b70004f0080f020311080370005a0080f0203100c0b70000203c0888c3110803700000434400080f0203160000203c080c4423c80370000203c080c4421ac0370017c1680203c080c4037000023080f02031108037000ea0080f0203100c857000000080f0201d16c036
  | 7, 2, 1 => 0x5a0080f0203100c8770000203c080d0311c0037000000080f0203100c1f6000020100f02031108037000c203c080c442048037
  | 8, 0, 0 => 0x5a0080f0203100d86f0080f020311080370080f0203110803031c0203d3f020311080370080f020311082200dc0203c080c46e1080370000203c080c4032158ea0080f020311080371680203c080c44200dc0203c080c44200c0b70000203c080743100d8000080f020311c00360080f0200e0c44200dc0203c08074311080370080f0203110c4200dc620080f02031108037
  | 8, 0, 1 => 0x8c203c080c44200dc000080f020431080360000f020311081200d8020fc0f020311080370000203c080c44200d80203c080c44216c0371000203c080c44200dc000080f02031154036000400080f0203110980203c0829c311080370080f02031108031e1c0203c080d0311080370000203c311082000d80203c080c4420480370080f020315204200dc000080f0204216c036
  | 8, 0, 2 => 0x26480f02031108037
  | 9, 0, 0 => 0x80f02031108036
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff1fb30780780000cc0001e00ffc0000000000001fffe0ffffff800003fc0001fffe000000000007803fffe00000
  | 0, 1 => 0xffc07fe07c000001e07e0f01e3f079e7bfc00000000000e03f800003fc0001ff800f01fbc079e780380ffe07ff
  | 0, 2 => 0x780000018001900e03ff81f83f07efc1e79e001f8007807803fffe0001fff0000078003307ecc00000
  | 0, 3 => 0xfc1fbf0000000000fc0079efc1fbf67df7ffc00000078000003f781ffffc00001e78000003c001e78007e001e01e
  | 0, 4 => 0xffc000007bfc7efc00000001fc007807803ff001e01effe03f800003fc00fe007e000ffc0078003fc7f001f800
  | 0, 5 => 0xfc1fbc079e7bffff0000000fc0000079e0003ffffe187f001fc007e078000001ff800cc19bf665f7ff07efc1e780
  | 0, 6 => 0x3e040fffffc038001ff81f00000060007c038001e001ff01fbf079e78000001e07fff01e3c079e780000fc0079e
  | 0, 7 => 0xfffffffffffc7e00000000019800000780380fe0079effe07ff87f84007e019f01ff01e3f00000003ff01e001f
  | 0, 8 => 0x33781fe7ffe6fe00000001e000780780066019901900003c001e7b3066cd9965900003f781f80000001fffff
  | 0, 9 => 0xff003ffffffc0000fde07fef0183c079e7bc3870e1e781ff19bf000003fffffe0079ecc19bf000003f07efd9f7c0
  | 0, 10 => 0xff003ff87f840000fe007fe000033601967fc78f01e79e0fe040f86180038001e07fff01fbf079e7c0000ff807f9
  | 0, 11 => 0xcc19b360196403ff01ff800cc19bf001e7bfc00cc000000fe1c3f86187fc66cdffff9f01fbc67de7c007e019f01f
  | 0, 12 => 0xffc00000000000cde07e0fcffbfff9ffc006601ff819f01e00079e7bff80fffffff000033601903fc0001e07e0
  | 0, 13 => 0xff1e3c7ffffbc000001e780001fc007e07bc07ef01e79effffff801ffc007e01ff81f00e03ff8007ffc6601ffff9
  | 0, 14 => 0xffffff87807bfc66cdff819ffffcc87e01b307ecc1e61ecc19b37e5fe7c078f00079e00003c001e00cf9932669a6
  | 0, 15 => 0xcc00330000000000ff807ffff1e3f879ffbf078fc1e79ecc1fb367d97c0380fe0001eff1fff801f83c078f000000
  | 1, 0 => 0xff19b3000003c078fd9e7dfcc19b3000003fc7efc1e79ecc19b37ff9640078001e01e00003f601f7fc060c01e798
  | 1, 1 => 0xcc1980665964006601ff81fff1f807ffffff000fc1e79eff1fc0781ffc03ff01e07e0ffffc087e003c078f01e780
  | 1, 2 => 0x3e040982083f066fc1e79e001f807fe0640066cd99659fc1fbf079e7c0000f00001ecc19b36659003c07f001f9e
  | 1, 3 => 0xff1fff07fe7bfc78001e01eff0000780003fc7ef00000000e03f800003fc7efdfffffff003f801fff3000cd99659
  | 1, 4 => 0xffffff879e7bfc66000000000ffff801ffc03ff01e0000001fc067e07c0380fe00780fc1fbf079f7bfc66cdf97f9
  | 1, 5 => 0xff003f000003fc78f000000f01e3c786184cf8133e1fe1ffe00078007c0066000000000e1c0786004007801ff81f
  | 1, 6 => 0xff00337fffe7fc66cd99659ffe0000000000380ffe0000fc000067df0000660000000ff1fff87ff80007e01ff81e
  | 1, 7 => 0x33000078007efc1e79e00003ffffffc0000000079eff000000007ffc00fe1ffe0ffe03f87e07ffc7efdfffe0
  | 1, 8 => 0xe00078007c000001e07e0ff000067df03fffffe0001f000033601967ffffffff81fff19b3079e60000001ff819
  | 1, 9 => 0xe040786007fc7efe1e79e00e0007fe003307efc1e79ef0fffc7ffe7c03ff00007e0c01e3007987bc060cdfe7f9
  | 1, 10 => 0x7fe003c07efc1e79e001fc067e06403fffffffffcc19b366406403e601ff81ffc1fbf6659640066019901f
  | 1, 11 => 0xff1fbf879ffbf07efc0079e001fb307807c0000cd80019001fff87ff80007e001e01f00e040f86184038001e07e0
  | 1, 12 => 0xff1fc07ffffffc7efdffffef01e3c079e63307ecc1e01e03e040f8618400000199019ff1e3f079e7bc3f8fe1e79e
  | 1, 13 => 0xffffff879e000000ffff800cc19b37fffe7f07efc1e79e00e040fffffffffffffffe000ffc07fe06403fffffffe0
  | 1, 14 => 0xff1fb3000003fc6601fffe00019b37fffe40078f01e79e000033000000000001e1861f0ffff879e7c007efc0001f
  | 1, 15 => 0xff1fbf67df7ffc0001ffffff01e3f7f9ffc0066cc00000ffe1fff87f87ffff03ff861cc19b300007b3066cc18618
  | 2, 0 => 0xffffc3ffe187fc0001fffe000e64019a018039900000060f01c0006003307efd9965f00e03ff81ffc0078f00079e
  | 2, 1 => 0xe03ffffffffc66ff997f9cc19b37fffffc3fffe00000ff19b367df67fc7ffd9ffdfff1ffc07fe780066cc00019
  | 2, 2 => 0x780067ffff01fffffff1ffc079e780380ffe07f900ffffffe07c03ff000001f33e64099a080000001fffff
  | 2, 3 => 0x3f0000033066ff997f9000180604007c000f01e79e00e6400000000000cde07ff00e1c3800004cf9932601a6
  | 2, 4 => 0xf01e3c07807803800fe0061ff19bf801f8003810060800cc19b367df7ffc7ecdfffffff1fc007e003fc7fcdffff9
  | 2, 5 => 0xe03ff87ffc0000f1e07feff1fc007e07c03ff01ff81fff1fffe7ffe7c078fe1e7fec0183c061e780000cc00000
  | 2, 6 => 0xff1e3f7fffff0066c19961933e00c99a69bfc7fcd9fe590019807e5fe7f07efd9f01fcc19b366597fc3f8f27e7be
  | 2, 7 => 0xf0fe3fff9fff3066cc0000000ffff80007f3066cc00019001e00078000007f01ffffff0003c001e03c078001e01e
  | 2, 8 => 0xf019b07ffe64007f0000000ff1e3c07fe7bfc7f01ff861ffe03fffff8003ff01ff81f001e00079e7bf3fffdfff9f
  | 2, 9 => 0xffe03ff81fff3c66cdf9e790fe043982183f066cdfffd9ff19b37fff800380fffffffff00337fff83ffffff99659
  | 2, 10 => 0xcc00007fff80038032601a6ff003f801e0003ff01fe01ffffffff81f80cf9932669a0cc19bfe65967ffffffe07ff
  | 2, 11 => 0xcc19b37e79e40078cd9e65fffe0007ffffffc7f001f800c018336619640066cc00000ffffc07fe07c007f001f800
  | 2, 12 => 0xf0fe3f80000030060d810410fe1c3f86180cf993206186ff1fc067e0640380ffe065ffc1fbf7ffffffc000000000
  | 2, 13 => 0xe64c80001b307ecdffe5ff01e3c7ffffc0000001e79eff1fc00000003c0001e1860f0fffc079e7bff9933fffe0
  | 2, 14 => 0xf01e3c07fe7bfc7efdffff9cc19b37fe003fc7eff9f7ffff1fbf665967f07efdfffdfff19b37ff967ffffffe001f
  | 2, 15 => 0xcc19b37ff97c0f810200000001980664067ffffcdfffffff00007fff83fc060dfffe1ffffff800003fffffe1f81f
  | 3, 0 => 0xcc19b30018600078019e01ff0198067de640000cd807d9ff00007fff87c078fd80659ccffff8000003f870fe0061
  | 3, 1 => 0xffffffffe003fc0001ffe40ffe6407fff9bf3feffff7ff00e67f8000183c060de1861ff1ff3665964c3993066986
  | 3, 2 => 0xff19b3665fe4cf993200000f01e3c079e780000001e01efc1fb367d96733ffcdffe5f00e03ff81f87c00001fffe0
  | 3, 3 => 0x33001863fc0001fff8000ffc07ffffc000001ff81ff31e7c07be7bc078fe1e79e00ffc067c07c03ff01fffff
  | 3, 4 => 0xff003f801ff8038001e001f0019b36019673c66cf9967900e03ff81ff803800060006ffffff8000000060cd98659
  | 3, 5 => 0x3360197c0000cde0659001f80664067fc7fcc000000000337fffffffffff9f7dffc19b367df67fc78fe1e79e
  | 3, 6 => 0x33665964006601ff81f00e000780007f000fd9f7df00000007e0033066cd9965900e033781ffc33870de1841
  | 3, 7 => 0xffffc07fff803f800fe1861cc0033601967fc00fffffe0ff0000001f83fc66cd9965900e03fe01967f066cc1e780
  | 3, 8 => 0xf01ffc07fe7bfc78f01e7feffffff800003fc66ffffff9ff19bf800003c078f01e79fcc00007ff90003ffffff81f
  | 3, 9 => 0xfffff81ffccf993206806ff1ff37ffffc038001e0000ff003f801f800380f1e07ffffffff80007c03fffe00000
  | 3, 10 => 0xc0183000003ff81fe60fe0cc19b3001903fc7ffe1f80000ffc07fe07f3066cd997f900e1c3f8618400660180019
  | 3, 11 => 0x1fbf67df7ffc78f01e79e0000007ffffffc0001fffe0fc19b30000000399320000000e64c99a69b33e6fff97ff
  | 3, 12 => 0xffffffffffe4039933fffff00e64c80007c0f99326082600e03ff81ffffff8fe00000ffffff87e00003fffe0001f
  | 3, 13 => 0xffe040ffff83fc66cdfffff001e3c00007803fffe0001eff0000665903fc0001fffff0000007fff83fc660199019
  | 3, 14 => 0xcc19b37e59640f8102669a6ff1fff87fff803870fe1861cc19b37fffe403810200000f3fe7c879e78039932669a6
  | 3, 15 => 0xfffffffffe7fc3fff1ff81f00000019a6983f870e0000000000000007fc3f9f21e79ecc1ff367f9670066cc18619
  | 4, 0 => 0xccf9bf80000003f801fe01f0f0003800183ffffffffffffffffffffffbfffffff97ffff000007e003fc00f1ffffe
  | 4, 1 => 0x33000c80068003f8fffe7ffccf9b37e597c03ff019901900fffff81fffc3fffffffffccfff366596403800000000
  | 4, 2 => 0xfcffff7fff7ffc78f1fffe0000000781ffffff8fffffff00f9807e407fc00001fff80000000000003fffffe007e0
  | 4, 3 => 0xffffffffffffffff01ff81fccfffffffffffffffffffff00003f801f800380fe0001ff0e03fff9fffc078f1fff9e
  | 4, 4 => 0x78000333ffff9965fffe03ff81fffc3f8f1fe79f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffd57aaffea7ffaaffd5556057fe55abfffeaffffffd575d7fe55abfffea006a956a8a7fffffff55d75
  | 0, 1 => 0xaaffd57fea7d5600abea7eaf47ebf6f9f7ffe55ab55d6055eabfd015d7fe55abfffeaf87fbd6fde7d57aaffea7ff
  | 0, 2 => 0x4a142a8a7800a2458821955eabffa9ffff1fefdbf7dfaaffd57fea7c01aa5400015ff956affffabb1fedd15455
  | 0, 3 => 0xfc7fbf45555557aaffea7fffc7fbf6fdf7ffe55abfffea55eabffa9ffffe55abfffea55eabffa9ffea1fe55bf29f
  | 0, 4 => 0xaaffd57fea7fffffff55d75aa7fd56fea7eabff55ffa9fffffffd575d55400aa00560aaffd57fea7ea8550015800
  | 0, 5 => 0xfc7fbf6fdf7fffffff55d75fc152a6fdf2801aa5400015aa7fd56fea7eaa5501ffa8adc7bbf6edf7ff1fefdbf7df
  | 0, 6 => 0x38040baaaaaabff55ffa9f006a956a8a7c03aa55ea29ffc7fbf6fdf7d57aaffea7fff05e3c2f9e7951aafdaa7df
  | 0, 7 => 0xffffffffffffffffff55d75aaffd57fea7d57aaffea7ff55002a801582abff55ffa9ff47ebf451556abff55ffa9f
  | 0, 8 => 0x55a8bbfa9fefffffff55d75a05e142f8a7a20e64599219504a3c2a9e7b30e6cd9965955eabffa9ffc000000aa28a
  | 0, 9 => 0x55002aaa9fa957aaffea7fff05e3c2f9e7bc0d2a4be78bffffffd575d7fffffffffffdc7bbf445557f1fefdbf7df
  | 0, 10 => 0x55002a8015815528faaa7fe4428b3621967ff7dfbffffe0f8142d0618157aaffea7fff07ebd2f9e7d54a2ef88779
  | 0, 11 => 0xcc39b3665966abff55ffa9fdc7bbf6edf7ffef7ef55d710fa1c3d06187fef7efffffbf87fbd6fde7ea1fe55bf29f
  | 0, 12 => 0xffffffd575d556a2efea7fbfdffbfffdffeaaf745ffa9bf05e3c2f9e7bfffffffffff4428b3621967fe55abfffea
  | 0, 13 => 0xffdf7efffffbc050a0be78aaa5f542fea7bebfff5fff9f556abf8015d6abff55ffa9f55eabffa9ffffef7efffffb
  | 0, 14 => 0xfffffffffffffef7efffffbaa5744056013b1feddbf6dfddb9bbfedfefc178f0be79e504a3c2a9e78cf1932669a6
  | 0, 15 => 0xcc39b344514555aaffaa7fff55e3eaf9ffbf1fefdbf7dfec7fb76fdb7d57aaffea7ff55002a801583c178f014514
  | 1, 0 => 0xffbdfbd575c7d1fafdbe7dfcc39b3445147fffffffffffeebdf37ffb6eab7d51ffa9e546abf6a9f7fc070e0be79a
  | 1, 1 => 0xcc39b3665966abff55ffa9ffffffffffffff1fefdbf7dfaa15402fea2bfffffffffffaa1540056003c178f0be79e
  | 1, 2 => 0x38040902083f1fefdbf7dfaaffd57fea7f30e6cd99659fc7fbf6fdf7d4128f0aa79ecc39b3665965692df0abf9e
  | 1, 3 => 0xfe7fff6fff7fff7dfbffffeff956affffabffffff55d75ffffffd575d7fffffffffff55002a80158330e6cd99659
  | 1, 4 => 0xfffffffffffffef7ef55d71006a95000056abff55ffa9faa7fd56fea7d57aaffea7fffc7fbf6fdf7ffef7efffffb
  | 1, 5 => 0xffffffd575d7ff7dfb55d74f05e3c0514504e01224092000ea957a8a7eaaf745558110aa1c1506006abff55ffa9f
  | 1, 6 => 0xffbdfbffffeffef7efddf79ffffffd575d557aaffea7fffc152a6fdf2a20e64511011ff156a857582abff55ffa9f
  | 1, 7 => 0x446ab76a9b7ff1fefdbf7df0000002a8a294128f0aa79eff956ad575815400aa00560aa7fd5056057fffffffffff
  | 1, 8 => 0x55eabffa9ffffe55abfffeaff956affffa801aa540001555a8bbf21de7fffffffffffffbdfbffffeeaaf745ffa9b
  | 1, 9 => 0x28040102003f5feffbf7ffaaffd57fea7ff1fefdbf7dffafffd7ffe7eabff5555815e05e342f9a7bd6f2effe7fb
  | 1, 10 => 0xff956affffabc1faf4be79faa3dd167686401aa54aa29fcc39b3665966abff55ffa9ffc7fbf675d7621ee55bb29f
  | 1, 11 => 0xfd7fbfefdffff1fefdbf7dfa07e952f8a7d10a2cd88659ff156a85758281fa54be29f00000000000157aaffea7ff
  | 1, 12 => 0xaa15402fea2bffffffffffff05e3c2f9e7bb1feddbf6df03804090208220e64599219ffffffffffffd7fafffe7ff
  | 1, 13 => 0xfffffffffffeaa5501ffa8affbdfbffffeffbfffdfffdf0000002a8a2bfffffffffffaaffd57fea7c01aa54aa29f
  | 1, 14 => 0xffffffd575d7fef7efffffbffbdfbffffefc178f0be79e4428b340114400000000000f07ebd2f9e7c01aa5400015
  | 1, 15 => 0xfffffffffffc000000aa28af5febfff9fff30e6cd114515fa1ebd07586ae550255820cc7bb76edb7f30e6cd99659
  | 2, 0 => 0xafb5c3d56187fe55abfffea22c64419a218010810000040a014000600331eedd9965d55eabffa9ffd4128f0aa79e
  | 2, 1 => 0xffffffffffff74e6ef99779cc39b36edb6fffffff55d75ffbdfbffffeff9fffdbffdffa5f7c2ffe7800a24400011
  | 2, 2 => 0xa8917a8a6fffffffffffffa5f7c2ffe7957aaffea7ffaaffd57fea7c01aa5400015238440912080000000aa28a
  | 2, 3 => 0x546abf40155774e6ef99779082181404007c178f0be79e22c64411201110a2cdaa6db002081000004cf1932669a6
  | 2, 4 => 0xf05e3c2f9e7816820f40061dd39bbc455c40a010040800cc39b36edb6ffffffffffffaa1540056003fef7efffffb
  | 2, 5 => 0x55eabffa9ffd5728fbea7feaa1540056002abff55ffa9fff3dfbe77de7d578fabe7fed05a3c2e9e7956a2ef40571
  | 2, 6 => 0xffffffffffff20e6c59961933c64c99a69bb8f7cd9de59ddb9bbfedfeff1fefdbf7dfcc39b3665967c778f2fe7be
  | 2, 7 => 0xf5febfff9fffbaf7cd55c51006a9500005730e6cd11451a05e142f8a78000000aa28a500028001402817850be29e
  | 2, 8 => 0xfabdf97ffe6c00000000000fa5f7c2ffe7aa8550015800fffffffffffeabff55ffa9fa05e142f8a7bfbfffdfffdf
  | 2, 9 => 0xffffffffffff3ee7cfd9e79078042902183faf7edfffdbffbdfbffffed57aaffea7ffffbdfbffffefffffffddf7d
  | 2, 10 => 0xff956affffa8470832621a655002a801582abff55ffa9ffffffffffffccf1932669a6cc39b3665967fffffffffff
  | 2, 11 => 0xcc39b366596791faddbe6dffffffffffffea8550015800c438b366196400a24400011aaffd57fea7ea8550015800
  | 2, 12 => 0xf5febfd515d430860d010410fa1c3d06184cf1932669a6aa3dd167686557aaffea7fffc7fbf6fdf7c00000000000
  | 2, 13 => 0x4204000013bbffddffedff05e3c2f9e78000000aa28aaa15400560003e050b41860fafffd7ffe7fff5dbbfffee
  | 2, 14 => 0xf05e3c2f9e7bfffffffffffeebdf37ffb6ff5feffbf7fffffffff77df7fbfffdfffdfffbdfbffffeffffffffffff
  | 2, 15 => 0xcc39b36edb6c0e010240820aabdd1776867fffffffffffff956affffabfed7affffebffffffd575d6a9ff5415815
  | 3, 0 => 0xcc39b366596681fa55be29ff83db96fde6d50a2edaa7dbff956affffabd1fafd9c75dffffffd575d43e870f41861
  | 3, 1 => 0xfffffffffffffe55abfffeaffd76effffbbf7feffff7ff0042040000103e870f41861ee3df3677964cb193066986
  | 3, 2 => 0xdd39bbe65de4cf193244924fadf7c7ffe7a817850be29eec3db3675967bbffddffedf55a0abd01587fe55abfffea
  | 3, 3 => 0x4428b3621967fe55abfffeaaaffd57fea7c000000aa28af25e7c2fbe7bc178f0be79eaaffd57fea7ffffffffffff
  | 3, 4 => 0x554a3eaa9ffaabff55ffa9f4428b362196734e6cf9967955eabffa9ffc03081062086ffffffd575d710e2cd98659
  | 3, 5 => 0x446ab76a9b7d12a2cdea6dba87f95674877b8f7cd15c514428b36a9b6fffffffffffffc3dbb6fdf6fd578fabe7fe
  | 3, 6 => 0x4428b362196620e645bb29b00a081500007f1fefdbf7df00000000000376e6efd977955eabffa9ffc3a870d41841
  | 3, 7 => 0xfffffffffffc3e870f418614428b3621967fe55abfffea55002a80158330e6cd9965955eabff21df7f0f6edbf7db
  | 3, 8 => 0xfa5f7c2ffe7bd578fabe7feffffffd575d7fef7efffffbdd39bbc455c7c178f0be79eee95627ffb2bfffffffffff
  | 3, 9 => 0xfffffffffffc89191004804ee3df36ffb6c03aa55ea29f55002a80158157aaffea7ffffffffd575d401aa5400015
  | 3, 10 => 0xc21834041055e01aa40d60cc39b3445146a8550015800ffffffffffff30e6cd9965900208100000620e64599219
  | 3, 11 => 0xfc7fbf6fdf7fc178f0be79e0000002a8a2bfe55abfffeafc3dbb4555440108100000433c64c99a69b77eefffb7ff
  | 3, 12 => 0xfffffffffffc010810aa28e0042040000100f09124082455eabffa9fffffffff55d75ffffffd575d401aa5400015
  | 3, 13 => 0xff956affffabfef7efffffb004a1400005001aa5400015ff956af77da3fe55abfffea0000002a8a2bfef7efddf79
  | 3, 14 => 0xccb9b37edb6c0e0102628a2ff5f7eaffff83e870f41861cc39b36edb6c00000000000f3de7cbfbef801081022086
  | 3, 15 => 0xffffffffffffebfff5fff9f0000000882083e870f41861000000000003c178f0be79eee3df367796700e2c498619
  | 4, 0 => 0xddfbbfd455d683fa55fe29f050002800183ffffffffffffffffffffffffffffffffffaa1540056003ff7dfbffffe
  | 4, 1 => 0x110008800483d7fafffe7ffccfbb77edb7eabff55dda1d55eabffa9ffffffffffffffeefff777797403aa5540015
  | 4, 2 => 0xfeffff7fff7fff7dfbffffe0000002a8a2bfffffffffff88fb957eca7fea55a1fff8aaa9540556003ffffff55d75
  | 4, 3 => 0xffffffffffffffffffffffffffffffffffffffffffffff55002a80158001aa5400015f5febfff9fffeb7df1fff9e
  | 4, 4 => 0x80007a8a2b31eedd9965d55eabffa9fffc3faf5fe79f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 548 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 548 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 548 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 548 then wireAt i else 0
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
  | 5 => 4
  | 6 => 287
  | 7 => 178
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf980fdaa71ea7ea34b63374b1e4f9b8e
  | 6, 0 => 0x2a359b2129cec54c294396cb2888992f282d96bd2810da0b2778cfd825e1a72a252a8831251607302482e91b23d79c13234da47623466821233786312313ad4c22d5b7142255d5d421822437213df3e02110a0be2034d4b71d0497df1c0150e91b5422791b277a211a3d0cf5198e1e571888d63517c5553e171cc9601660135614470cb912a98a23123fc99e11f60a4311e805fd111bbd0910c24293108f5438101876130f9b85870e27f31f0ce463f00c6c95f90c33af110b3484ef0aa630da09d8996e08acc538085788d006a8ad4204b6b3e704958a0f044e288603838d1f034146690290684f019485810175ec0b00a27298005fa0ab004ea30a00309dbf
  | 6, 1 => 0x55753a1a53a46f21535f22be5323d70652c3affe5170fa7450df83f54feaa6fa4f23d2044ecb7dd74e3072bb4b63374b4af10c0349cc69fc4969cbdd49618de5488d192b4809b618479968ae4686cdda46680b5f45fb889a45c486fd45881f9e44da517644bcb20b440860c84406d36a439f038543459c0342f978be42e6959a4172320d40be235c3eb22c7a3e73a5743d78b30f3d1621fe3cc3300e3c5dacc63c5312243bbe54363b56b17839677c0d3936a9f937c954d937b2f0cd379ce951359d13c135515e4a33a05d3d3363f467328aca9e3225475631a1daee3178ef1d308787fc306e2fc32ef8a23c2e9b01772e2099fb2cf3c1892b66a4102a81eee7
  | 6, 2 => 0x8e7291938ceefa458bfd437b8a63a37a8a4dd5cf8a2a56d38920de2888dbec3a887ffaf286ef7edf86a183f88603971485de2e418458da628375ffde82fe8b507ea157677e59f2337e53d7de7e2e02ce7d9a8d127d33b5df7ab9b9f378ff115277923a3e73bf584e7330ab097305d38072ce4803714e42f36f868d206f59a2026f40ec786ebda9806d69eb6869f8d11b683d6be96744bbd066e702de668cf6836638963b661221b165f3be5465d45fbd64723b286307640c62fb93fc621c8e675ff414315fe3fe645fcf7cc95f8ebd495f8d49f75e2abadc5ddcd4915cac0bfa5c99256a5c5491135bc264765b08540f5ac4ab625a8a829c5a230c6a5a092b54
  | 6, 3 => 0xc6a5f72fc3e03a50c3c59946c22591eac223744bc156b1d7c071b401bff79411bf61ce7abf2db8f6bdb1529abd54db6ebbf9d0d5bb8e2f22b885eb7db812ed83b7ae0df4b737a979b6360cc6b60709fbb598b56bb426f44ab31c75feb1f690a8b1f3d490af68df96adb85129ac9426b9ab1167dcaadc139daa3a2f93aa2f3cf5a8af3249a889ba2da7974c47a39b7a2aa399fcfaa38004c0a2908ab2a22111eea1fb5f17a0e0154c9ef052729eed42e29ed08ebe9eae7fef9e7a96f59e5154bd9d821b439d3fdd0c9bd36bf49bbfe90e9aceb8559780e0d5975e24259596530e954d414494fe66d49307779c92b60b309106356e90576571904020af8f0b1660
  | 6, 4 => 0xfa38d87ff80f6eadf73e8449f73305d1f30dd6a6f16e8120edfe5a04ed57d10decd0d7c5ec74d4f4ec075da5e8f21ac1e435547fe269e89ce1e7eb19e03775b3dcf8bdc8da148bf9d9f497d0d9c8de5cd5ff1043d4e769b0d3c757dad26a1da3d02a9b3ccfc91526cfa9e9fdce6045d9ccb3eccbcbec8d5acb355562
  | 7, 0 => 0x4de9643b4cec19ca4c664e5c4b98c8ea4b57c6664562cdcd43b258674368eb07412ef61b4020f5e03f92489b3d2967b93ced43f43bd6bdb43bcef5e83b48106f3979f2f737980d69378aecd0377b75573709602436d3393f328aca9e32254756308eb735306a1fcd2e9cb62d2d1008de2b73aa482b5f4e6624066418235b0c0722b07b8222aef98621e213ef212c354e203dfda42034d4b71c4c448c1b9907581a9e14f319fc30e919e891f219830eaa17bcfd9f1511212713941bc212a98a23111bbd090fb02c820f4aa93a0ee265060d68bb470b3484ef0b300bb509da50a1089344dd0656eec805a63a7d059018750584ed610151682a0122d05000fcfdf7
  | 7, 1 => 0x9b78a8689a7a3d5299972713998b3e85991f32b997e07a8c96a7afdc96300526954d41449443ae4b93a1ca419394a9a89307779c92c034ee92be174f91f154db9041d7e28bf79fb68b38d7458948a54187b8ef6b85eda97685690eca834234f480f2d3bf7f48a6dc7e417bfd7dcf1e9b7bac0ae07b948c4a77f41a3974349ffe73ff768c73cd11c073a9e20d7272a328723ac111714cfb16702cd9806f6b31c26f4922f36e84e28a6af4774b6972781f67b5f9c061a0d872616f10d060e82f755f69152e5d899d495c5491135b66dde157c4e2e25410a2e253a46f21537aaab651929d0650560ced4feaa6fa4f8a7d514f3bfa6b4ee9cfaa4ec8a5d24e0dfba3
  | 7, 2 => 0xf9ff35f9f7626ed9f5ff2f27f2c48082edf3372aeaeeef9eea2146efe95910f5e8ca63b0e7b0e42be65c1748e55ac7d8e52045c7e37c50acdb3e6c64da733c72d7221608d5ff1043d2dc12e9d28f9980c9db4ee7c7cda8d5c766d1a2c3e03a50c3c59946c0fceff2bf8f4a80bf61ce7abf009d3bbdf27411bd43fcffb98cbdc5b974083bb8fd3be8b87262dbb71e4c67b598b56bb31c75feb3126bb6adc11c50ad3a7fcfa761833ea574195ba0eafb2a9f7461539e5154bd9d1ec7109c87305e9c2ab2b89b8d2969
  | 8, 0 => 0x9041d7e28bf79fb687b8ef6b3979f2f70fb02c82
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6100121000e1000a1000210040100000010000080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1110
  | 6, 0 => 0x21302116201124112225225402102312
  | 6, 1 => 0x18113421222851111212213268725262
  | 6, 2 => 0x12131366627223171212112231204123
  | 6, 3 => 0x11222221614112123114228215272114
  | 6, 4 => 0x47053216227822452722386221212860
  | 6, 5 => 0x12156327851741218712227112121212
  | 6, 6 => 0x76412231463172218621761112112122
  | 6, 7 => 0x21121642107682712342101422222131
  | 6, 8 => 0x2212121222222436121211112222416
  | 7, 0 => 0x22571113126612111111211121111118
  | 7, 1 => 0x28412361241214111422121122112211
  | 7, 2 => 0x11711117217212101211821811118222
  | 7, 3 => 0x26128316113212161111111111112272
  | 7, 4 => 0x22222111411212212111102221111132
  | 7, 5 => 0x171112141221112221
  | 8, 0 => 0x11111
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 60 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 60 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_416 : ∀ i, 416 ≤ i → i < 427 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 416 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 427 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304))) (range_split (range_split z5_320 (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416)))))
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
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1127 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 1120 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1127 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400)))) (range_split (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544)))))) (range_split (range_split (range_split (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)) (range_split (range_split z6_624 z6_640) (range_split z6_656 (range_split z6_672 z6_688)))) (range_split (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752)) (range_split (range_split z6_768 z6_784) (range_split z6_800 (range_split z6_816 z6_832))))) (range_split (range_split (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896)) (range_split (range_split z6_912 z6_928) (range_split z6_944 (range_split z6_960 z6_976)))) (range_split (range_split (range_split z6_992 z6_1008) (range_split z6_1024 z6_1040)) (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120)))))))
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
private theorem z7_528 : ∀ i, 528 ≤ i → i < 533 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 528 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 533 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))))))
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 10 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 10 := S_125.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccccccccccccccccccc, 52, 54)] (by decide +kernel) (by decide +kernel) low_125

def target (x : Fin 7 → Bool) : Bool := (340282346715901018978753027402224369664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113861__k11_aux

theorem PEqualNP.Outside.V_meta_113861__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346715901018978753027402224369664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346715901018978753027402224369664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113861__k11_aux.upper, PEqualNP.Outside.V_meta_113861__k11_aux.lower⟩
