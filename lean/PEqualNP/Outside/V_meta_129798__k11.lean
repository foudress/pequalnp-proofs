import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129798__k11_aux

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

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0x33c033c033c033c033c033c033c033c033c033c033c033c033c033c033c033c0
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xffaa5500ffaa5500ffaa5500ffaa5500ffaa5500ffaa5500ffaa5500ffaa5500
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xffcc3300ffcc3300ffcc3300ffcc3300ffcc3300ffcc3300ffcc3300ffcc3300
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x11c011c011c011c011c011c011c011c011c011c011c011c011c011c011c011c0
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xffee1100ffee1100ffee1100ffee1100ffee1100ffee1100ffee1100ffee1100
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x5faa55005faa55005faa55005faa55005faa55005faa55005faa55005faa5500
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x3fcc33c03fcc33c03fcc33c03fcc33c03fcc33c03fcc33c03fcc33c03fcc33c0
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x1fee11c01fee11c01fee11c01fee11c01fee11c01fee11c01fee11c01fee11c0
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x1f0e11001fee11c01f0e11001fee11c01f0e11001fee11c01f0e11001fee11c0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_14
def pairsG : List (Nat × Nat) := [(0, 8), (2, 6), (4, 6), (4, 12), (14, 6), (10, 8), (14, 12)]
def r1sG : List Nat := [0, 2, 4, 4, 14, 10, 14]
def r2sG : List Nat := [8, 6, 6, 12, 6, 8, 12]
def mpG : Nat := 0x7f
def pool6G : List Nat := [15453527738376]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x2fa62af8
  | 3, 0 => 0x8773d62f74567b5861f8bd762c529ee11d70052f0e657dcb
  | 4, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80801416aa8505088880156a804440
  | 0, 1 => 0x1111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x148313731363513314334323
  | 4, 0, 0 => 0x1433
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa08fe5ce43f870
  | 0, 1 => 0xd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2c87fde2c5b496
  | 0, 1 => 0x69
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_14 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_14 goalM u ys) : RunD dom_14 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_14 goal_14 := by
    have h0 : isConstB dom_14 goal_14 = false := by decide +kernel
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

end S_14

theorem low_14 : Lower dom_14 roots_14 goal_14 5 := S_14.noCircuit

namespace S_25
def pairsG : List (Nat × Nat) := [(0, 8), (1, 17), (9, 8), (9, 25), (16, 17), (16, 24)]
def r1sG : List Nat := [0, 1, 9, 9, 16, 16]
def r2sG : List Nat := [8, 17, 8, 25, 17, 24]
def mpG : Nat := 0x3f
def pool6G : List Nat := [9934410876936]
def xsM : List Nat := roots_25.map (· &&& dom_25)
def goalM : Nat := goal_25 &&& dom_25
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe0be1cc3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030000c000c02020202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 26 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3030e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ab5a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_25 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_25 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_25 goalM u ys) : RunD dom_25 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_25 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_25 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_25 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_25 roots_25 goal_25 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_25 goal_25 := by
    have h0 : isConstB dom_25 goal_25 = false := by decide +kernel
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

end S_25

theorem low_25 : Lower dom_25 roots_25 goal_25 4 := S_25.noCircuit

def isoMv_26 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_26 : Lower dom_26 roots_26 goal_26 4 :=
  lower_iso isoMv_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25

theorem low_15 : Lower dom_15 roots_15 goal_15 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 8, 9)] (by decide +kernel) (by decide +kernel) low_14

theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a, 8, 9)] (by decide +kernel) (by decide +kernel) low_26

namespace S_29
def pairsG : List (Nat × Nat) := [(0, 8), (1, 17), (4, 12), (5, 21), (9, 8), (9, 25), (13, 12), (16, 17), (16, 24), (20, 21), (20, 28), (29, 21), (29, 25), (29, 28)]
def r1sG : List Nat := [0, 1, 4, 5, 9, 9, 13, 16, 16, 20, 20, 29, 29, 29]
def r2sG : List Nat := [8, 17, 12, 21, 8, 25, 12, 17, 24, 21, 28, 21, 25, 28]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [32010878322696]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 3
  | 4 => 47
  | 5 => 21
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe70d657ccc9cdf001d9b2955
  | 4, 0 => 0xf0d483acecbbbbbee2ad2193dc9a0b92dc9878b9d7564fbbd1c462c8c5d99a0bc4ad1d07c0b2aa22bfcdfbe9bae57387b6fa207db62c23d8b5a1b7b0b410f389b00fcabdaecd37b2ade290bda93b4abfa89ed4e6a4e6fa879fa33eb09a1151bd99d867948774a90382d36d7a7184a9af6ecfb1946a70a3f66191f9ba5ce757655c4e3de357a08a9156bc50f0420e420735ebf28633ab6be82f1772882d9855e7280668f423c90f5522c2ad1d1fed79861d12e953159ce3aa134890b1
  | 5, 0 => 0xdf04d5e2dc9a0b92d7564fbbd1c462c8a05e836f95e373678ff037468c6034cc865805667f3a6b5974bc40266b7d44eb68219fae64e0fdab64a36d5b5dceed5d57a08a914ea4f45b2e4aa4b60b4ff38e0a23838c
  | 6, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888800003000300cc00cc0300033338888888b3330000c400c4011111111
  | 0, 1 => 0x8080808003300330000888830303030000cccc2020202cccc888b0303030
  | 0, 2 => 0x880088031313131c0ccc0cf3223322c0c000011113333c000c0033331111
  | 0, 3 => 0x888888033333300cc0000020200000c8c800003030000c0c0cccf3220000
  | 0, 4 => 0x33303330c8c8c8cb3333030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x510330810cc20403
  | 4, 0, 0 => 0x9444340854c041480cb41530c741480d241510cb440520041433cb408800e42031ce41480cd41481c0414330b40850ca424520740850c64
  | 4, 0, 1 => 0x833ce41510c740853c0420338b41431cf414800b408330e408500c41431cc40850da41590cb460520340942174085583408554340930ce4
  | 4, 0, 2 => 0x8521f479d203440520340880ce41530cb408520041480c741431dc41481d740950ce408558040910ce415b203408564340854404
  | 5, 0, 0 => 0xa21480d421612035085203014008520342421480d6008520350857480d421480ce50852032d4008544340021433d001480cb400214331021480d750021530d025052035
  | 5, 0, 1 => 0x21480c75002203390008520040052031d1e0852035
  | 6, 0, 0 => 0x852034
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe000030e1c387fe1ebf80e100785
  | 0, 1 => 0xe12078f01e81b301fc032ffebe4c
  | 0, 2 => 0xe1c3fcdff3f87af8007ffe103f85
  | 0, 3 => 0xe1c3ff0e003800f800180f9ff800
  | 0, 4 => 0x3e7cf9fbfcc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6aa9131d5d64556aabfaa9556555
  | 0, 1 => 0x2820a8a00011b301550a2feaae4c
  | 0, 2 => 0x4082f5dbb3bfffb8225559113fff
  | 0, 3 => 0x6aabfffd480a08faa91a2b977faa
  | 0, 4 => 0x3f7dfbbbfee
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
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
  | 4 => 18
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xec73bb34e8a74740e3e6d3fad7bc89c9d5b4e443c765099dbb09ecb0b92955b1b25d3a2c865805667a6d3ca964a36d5b6160c10c5dceed5d4ea4f45b4658d50615bee6ab0b4ff38e
  | 5, 0 => 0x9d29867a9655067c872b0d7a43d60cad
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 47 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 47 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 7 := S_29.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 8), (2, 6), (2, 18), (4, 6), (4, 12), (14, 6), (10, 8), (10, 26), (14, 12), (16, 18), (16, 24), (20, 22), (20, 28), (30, 22), (30, 26), (30, 28)]
def r1sG : List Nat := [0, 2, 2, 4, 4, 14, 10, 10, 14, 16, 16, 20, 20, 30, 30, 30]
def r2sG : List Nat := [8, 6, 18, 6, 12, 6, 8, 26, 12, 18, 24, 22, 28, 22, 26, 28]
def mpG : Nat := 0xffff
def pool6G : List Nat := [33114701694984]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 15
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfdaaaf94eb2de2ffd3935756b8ae3f5ea8423205943eba597eb331aa7d6570b661c2f0b058f5ebb1400a2fe0322ed3841b9aaadb1903966416d5ecb4
  | 5, 0 => 0xecbe9476e7827bf7c84f0f71bc639874ad69f7798908f220722128d15afd4e8e571d9d083c68d64534c5e7fb
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808155544446828282811111111aaaa0001540154028a8a8a8c4444444
  | 0, 1 => 0x8888808000001414282828284040404aa88aa8910011002aaaa82800550055
  | 0, 2 => 0x2aa82aa854545454
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1882441140f4194884181a841140e41888d41880c44940841acaa4488a44180e84308a04188e44308a44188204
  | 5, 0, 0 => 0x650210622808a0188a441c4450280620350628140a0488a041ac45028c450294622810a0188074
  | 6, 0, 0 => 0x188a04
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe120fe19f9381e19fe00e1e0ff39e1e6
  | 0, 1 => 0xe12000c706c700c6e1e6e1e0ff381e1f
  | 0, 2 => 0xf9f8f9fe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x282affd5b93a9551fe84d5d1bd7b6aae
  | 0, 1 => 0x6aae004146c54284ffff4080ffbe2a2e
  | 0, 2 => 0xfdfbfbbe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
  | 4 => 20
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe9564709e17a4c91c8c87686c56cc43bc4e6c204bd212104abaf0da0aa01aa0c8c419b9063a7ba1b3f3835163e10d3b93b5fe37b315d9a8e24531d1e1e6e2f681cd96c1919065d3c0ae0a10a05af48bf
  | 5, 0 => 0xe374b20ee17a4c91de11ff24c9b6fb73aeb30c78a757d74d8f106827586372364f93a7ba4f65886136e74ff5360efcfa268f6411
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x5080021008020000004000006100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa528985624c2288
  | 5, 0 => 0x124a289251
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 7 := by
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

theorem low_30 : Lower dom_30 roots_30 goal_30 7 := S_30.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 8), (1, 17), (2, 6), (2, 18), (3, 7), (3, 19), (4, 6), (4, 12), (5, 7), (5, 21), (14, 6), (15, 7), (9, 8), (10, 8), (9, 25), (10, 26), (11, 27), (13, 12), (14, 12), (16, 17), (16, 18), (16, 24), (20, 21), (20, 22), (20, 28), (29, 21), (30, 22), (31, 23), (29, 25), (30, 26), (31, 27), (29, 28), (30, 28)]
def r1sG : List Nat := [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 14, 15, 9, 10, 9, 10, 11, 13, 14, 16, 16, 16, 20, 20, 20, 29, 30, 31, 29, 30, 31, 29, 30]
def r2sG : List Nat := [8, 17, 6, 18, 7, 19, 6, 12, 7, 21, 6, 7, 8, 8, 25, 26, 27, 12, 12, 17, 18, 24, 21, 22, 28, 21, 22, 23, 25, 26, 27, 28, 28]
def mpG : Nat := 0x1ffffffff
def pool6G : List Nat := [34218525067272]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 137
  | 5 => 743
  | 6 => 1163
  | 7 => 324
  | 8 => 23
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x808fdd347f1d63707e22609e792ac26078920c7d744f276d740fc4596b9f28196548456b63bc9a2a6081090a606ba0b55c8abc045961ca6a589f147057c2fb0856599fd855a17e7554dd92a054272019540910c65393b55952f1c8765069e1b74cd4ebcf4963f2de494ed7b043b34671424889a6412c87813fc320213cacb3373b32ea2f3922cb27378b24883510806634ac1089344567b0305bc86c2fe76d832c4796f92c36963d29f752662763dfa524e847ce1fe551891f397c741c5e77211b49218f1a28649518fdcfe71807feb812b78b85129757fb1090b9390f35db0e0e667a170d75c94c0a4a74d708a4f3630788354e059f775c054cc4c8005fe325
  | 4, 1 => 0xf2d6fb04f1b0e498f112c2ccf0130959eee874abe89b77bce720145ee67b5dfde4251acae3e60cb6e390f1efe0c965dedf2f22b6de8b9828dc8ee4d8dc67af41db8a1c20db37698cdad354afda1c6aead9f06228d964ca10d8b11ecbd53b305dd4537113cefeac0bcc12f7d9cb4e740cca80764bca6cd622c78fcb64c6c72cbfc034af49bdffff53b9fe2ebbb9f5b580b87f9cb4b5232ce7b34e44e3b2c5dcb7b1893c8bb0070faeacb61639ab112c0aa8548208a62e6b91a2a4155ca1bc9843a1280824a04c9b77a026c4c59ff7573d9f9734629a403e4b96fbc37c9643c8f19501f50d94625da993e3a71b8dd1f56688fcf3e2878bb104863ec41a80f6860d
  | 4, 2 => 0xfe9742cafdd11961fcbed60bfb9a287cfb0114a8fad2ec92f54a7fdaf49ef78cf343de21
  | 5, 0 => 0x17498e92170044ca16c27ce916ac27f014d7dc681499e390147bb30613db9d6b124364ac10350746102e255a1024be600ff96cf80f1bf2330e9fa01c0e4ced880e348a0c0dd562070d9c61660d6cd3660c877bd20c1ec0a80bfcb3fa0bef8b9b0bab56430b34e18b0a39d09f0a17037e0a16fef909fac62709dc328109a6e4c90973542b0954ddba09452c150931815c090fe61208bfc5aa083fd3f407c7a40306eb245d068cadb7065402530607be7705ddd9e605d0ed490547292904a42edf046053a4044269cd03b597b80384b62602c41d7702be0ac102a7927102440df002365a3a020124d101d4d20c018304950153356a0150bf5a0115e9c300c18c4c
  | 5, 1 => 0x2de8708e2dbb82bd2db9676b2d54d9e42cdea2fc2cacfeb42c349a672c1081532abca5122a9a7ccf2a66215f29a4d64228da8ab328547d83283191822762896b271b6ba526e2cff325f66cbf25e5e15425830bb02515df9724e4656624cf2aa723b40be423afe856236e7ec623288d5522dca83c2275900721e7238f21a5f73f219528b121040a5c201f286a1f4f889d1f09f5531ee226d21eba60ce1eaa31781e489d4d1dd9f1da1d7fe32c1d1c39c61ce5a5241c471a211bab6e4d1b0168181ac19c561ab2784e1a8888e01a1fd7d419c88e841990c86b1980568e197338bb192fa3721905f212190368bc188ba610181edb9b17b211bc1780e7431766a2d7
  | 5, 2 => 0x43f206a343b7330143aca4354337795642db2cab42b8add242a4ecff427afcd94271024941c76cf8416c21034101643f40def64140ae1eee404c1dbe3feab9153f14726f3f060ffe3ef9a7153eed37a43e0331403de7e5423daa4cbd3c5b39773bd71de33ba2c2733b402e9a3a4dfb543a0bd3aa39eaf3b93937742937f3c48637e3583137e08dc537d1ce6c37bcaef437af9290377d70cf36552b1135890aa63581492b35479667352101903515cbe4345a1128341a064e33e1404633859a35335a87513348542732824dab3218b95931e9092331d9831c317ddd0b317c0cbe316ec658314c26e43144c1f7304e5b1c2f8e181b2f096bb52eb98a1b2e63836d
  | 5, 3 => 0x572b44c45728ffd556db4c8a56a8157b5659fc3d55fc2358557713f1550d7fce549ac958544e402954300c9453f9ea0353b98e0f53b066635338fb7252984e9f52537348524f007052284f6a5216550c521266bd51884925517d00fb5131d99550660d68505886fe4fc7e1b54f69120c4f442bd54ec1edae4e0660a94d83da024d6687c64d5e99354d5e76d44cf0d80e4c661c7e4b8cd3554b7a333f4b4887044ad8c72c4a3483a64a25def64a0d9da549492b114940862f493c16bd48b7b2fb467a26184662321646336cfe46336c084610a13345b2cfb445acdbf7459faa6b459c508c454761ae452bd0a84516c35444f38a6944f1175844bb11614465e362
  | 5, 4 => 0x6dfabd026da976486d9720886cd1b94e6c9a971a6c359cab6b7a091b6a943b576a8a23ce6a7cb3876a2a00f369aa880b6972812369671285694cb48e69321aa468de8c7f68cb71cb6827ab4368096cda6800d40767e314a767d5829f67d2893c6756d52a66b25d5d6683ef0f6613040865eb15e665cacc1265c6e9d265b8d5856569cea764d970c564212ee663b1185b6394b5bd6394381b637e4ff862c297836284cfa2626e7aa96269c1226246bd9961f5e9016183ab4c6130f36160cda11460bca0585f94c19e5eb48b365e16d8615d60bbf55cf1d2ca5ccc0c5e5c9f20365b4378f65aea15a0590adb94580ab8e457bf06b357ae9770576fff9b576da8fc
  | 5, 5 => 0x81439be480d81e9d80cf8fe2804ac0d28029bfb77fb5a5867f96f4a57f95d5887f66ad437f05a0c07e0b36847ddb0c127dcee94b7dab5bdc7d9f06047d76798d7d663c7b7d58a9487ce91db47c9f8fbb7c84ef827c7656dd7c3aa33c7be0f6fe7aadf8f17a80e7967a6651847a32e61279f1e291793d7ddd7896b9d078402b1277e0198777bca9097775b28e76dd75d176bd4219765ccf8875986977757e6938756df56474bcc77e7483a05f747c0706737455167343b6427324dc24720a3b4171ecc13071b47ce9717ac003713863d871334014710ce09170950eb170502b556fe640c06f61e55f6f4181cc6eea5a686e801ab66e486e2b6e37e2c06e099923
  | 5, 6 => 0x950713259502287f94f34de994f1aad094d532b1948d1cc093ff0ea593d55bfb93be8fb993841f8893405aad9234491591f5bec191b7bcc99109b46790ba1a04907d641a8fcfda2d8f95c1d58f7f29e38ef254928edd7ff68e9681c08e7f07338e673fb88e3355028dceae058c7071a78bf268b28beb107d8bb5ccb68b89d60a8b58921f8adfa9f38addaa108aa45ae38a4096d889c583f989aa37fb896e090f89639cbb889c9db9881d8c3087eed6ff87dffd8e874f46f0869f264f86725e978614465f85fc4e2985363bfd8515425e84422519840ea4ed84018cbb83f8cbce83d66a6f83cedcb683ca4fa08363db4a834e6dc48325f6d381d3802a81cd1b0b
  | 5, 7 => 0xa9b3ced2a977d388a949ab72a935a776a905cc5ba78dee7aa6ecded8a6870c11a6272335a5d633aea593196ea53aaedca484c52ba438dc40a3e6c235a358af0ba337a8eca2ce7846a189ef62a16ea364a163f43ca0cfd287a0a1331ea098b5ad9fca8bf69fa0826f9f7ed77f9ef878699eb8ae169eb332a99eae664e9e9975f49e6a30639e15c6019d7bc0129d6f3f2d9cf42c4e9ce3cfdb9c6860b39c05ce629b8a346e9b67bad19b59a9e99b4dbf149b0eb6ad9b067e8e9abfa8a09a98dfc89a7def45997114ce99310a1c9908074d98d5fc6d9892b8319842a44598384ce29749b586973d4d4297288e7b95b6fd7c95a20d4a9565ab209542d97a950b7dca
  | 5, 8 => 0xc8ab600cc8840feec7caa064c6f83debc5879b76c540241fc539742cc5129ebbc3c02812c3a5add0c359ba87c346a26fc30c5d61c30ae191c2dd4d63c257ff81c15abc30c15454a7c0cce63ec0be9d68c07f1a37bfe2575ebf08a925beea6c07be78c594be14abaebdcc8dfabd82d95cbd28dea7bce70b4fbc9aa0d9bb5a659fba1b872dba0e9a90b91e7abab907afceb8ef936db858f19fb7f3b464b7c60648b73c5bd4b7208c61b71f9c05b701cabeb5f4fd8fb5da316ab5cb27f2b544cb35b4b897b7b31f9bffb315e7b8b2a86ab9b25ff6b9b1f84e9cb0d70250affb0528afe6ce8baf970908aecf4526aebf1938ae2c13dbac8fece6ab66f537a9f3ff7f
  | 5, 9 => 0xdc878d1ddc8587b0dc8196d7db58148edac2a455da8fdcb5da7dca86d9edc82fd8bae72bd8b643cbd7a11a85d71ae4d8d6eed067d69232b8d676d23ed66fbeded63ae159d6230c5ed60fd9bcd5e3a486d5803a65d52cfc65d4834383d46801b4d3b129b8d38d35e4d35f06aed2e7debfd1fd8f0dd180b181d13c7bb4d0d79517d03caf21d0278527cfdfb404cfda4989ceb6f294ce8f8330ce1c5171cdbe03d5cd411603cd2f2baecd2d5027cd1126b7ccf22bbacc77f1f7cc47e224cc3f6bfdcc2d3ec0cb77f83fcb679c38cb4c7836cb498100cadee71bcaca33aeca4f34b6ca4d3dfdca3218c0ca2b621cca258196c9a9559fc8ed4b0bc8e8f638c8ce0f82
  | 5, 10 => 0xf198f24df17c41b5f0b72554f04ad7a2f014cb2af0054b46efe06fbaef907d21ef821e70eea19148ee3a5497ee09805fedfd1847ed8d6668ed343356ed1c41b2ed1501b1ecb43f06ecae5014ec7e6595ec71f83beb360289ea70b907ea551263ea132764e96a61f5e8fefd24e7f7e6dfe7cf90cae7983498e6f143b2e5abb718e5a81b7fe5336787e52651a5e52450d4e515a712e49adb26e4251acae413c2ace3fa9f9be3544035e31c93aae30c083fe2eae134e2261dd5e1c5f4f4e13a8640e127fdd9e0d5c46ee04e2e9adf8ad031df72d2f8df5be715df559350debe8de5deb0b527de61ce18de5acc06dd5a60bedd5429ebdd2b42f4dce1405cdcda8c23
  | 5, 11 => 0xffd47e27ff86b02fff425dd1ff14bc57fe6dc03dfe42c420fddf6c2cfd12c273fce3e225fc5f1a95fc5ed108fc1f49b1fc092fcefbddf7a1fb444f0dfaee94fdfad073a8f9d9fdd3f8fc196ff8cc4dd0f8c0e346f7fd93cff7a6a19df741348df72947f0f6bfdceef6369af7f57cf774f576218bf574ca51f4fde536f489cb05f480c9aef4548098f3db9f59f3c6acf9f2af3191f286096ef1b0e498
  | 6, 0 => 0xe3201560df4d7b40db94e030d6df93c0d5e3aea0d3003ad0d2027ab0d1d83600d02b7ca0cfd5be00c9086050c5fb18f0c57b3560c188b550b4b2d6b0b183cd30b15c6360ac433dc0ac1b0090a921cc00a7b6f510a5a15d80a4ea73a09f7608009b3068009774aba0974d4bb090d6eb408d8769f08a877ea084c3d56080ea58f06eb4e7b06687d6d06540253063034fb0626599c0608a86305ee31b205e661c205df0b8505d9187d05c1d47605892043055f43550508c39b04efebed049871030496729d048f4957047bccd0033cfcaf0304abf7029aafff0279aee4026b400102440df001eff17a01c0ae8f01b535c9017b2eea00e9e4910046f4b6002afb3f
  | 6, 1 => 0x1b7edaf41b71e4061b6f9ca41b6957791b4de6391ae126f51aa8641d1a7ccf611a2e259a1a189c761a1517b319cce36a19b971a219aa5aef199abba71985094c197e4e85191b5bbf18dbe7151890669917e1c8d317a29dc51792c8a71791d0991752c81516e0048016bf64c016ac27f016a1067c16458e3015b8324715b4877f15b1772f156b351414ef78f11434b78c1433403013f0992913db9d6b13da77741382dce4137112781359a39412fd38ce12864391121ad4c911e7374211e06ad911b0f68811a013d9119299121149bb3c111ab21910f82fb0108c470f105a0b3c102916810fe263470f5d0e780f0d163e0f0a69570ee251b70e97e0e60e524e12
  | 6, 2 => 0x29a8ccd129567bcf29474262293ef0cb29141a62290f0418290e26a528c7924328a9a4f2283c36052806214e2766c33d27353bac2729d2b4269c9586267c5f24264f9a5c2635bd9c2627e4cb261dd0b225bdec562515df9724e9217024360279240d8b8823e5e55022e05a1222c05eb2221a68b12216817521c6893b21b724972180da6d216c555f215f04ed214103b6211f045b20fd10f420e57bd4204e41f82049b752200ba5691fbf2e5a1f7108561f33bf081f3178c81f1cfbd21ef2cb391eed030f1ea518591de4ebf91d85073f1d39514a1d1c39c61d153ea81cebad9e1cb457561c9469691c559ae51c47feca1c1b15b61bb5ea671b9dc5711b8933b4
  | 6, 3 => 0x375e32e037148da536ad095736872eec3646b8aa35dae29e35d93f8535b5e6c535b04b1e3574b17534d8e9653481c3723481939a347d9e62346500263457340c3427ef6234073bd233eec38a33df811f33c867ec32f3ca583275e13832519b95324af45532459d3f3235091b31efdee7319d99df315e8b56313b98a83116bba03113944e3084056f307af95430791190306478042fd9e9472f7e16752f61f1a42f0915632ed1494c2eb3570b2e440af22e322e792e2704ac2dd70c722dbe63ba2da820352d848f212d5257eb2d2a35522caf42182ca7dc8f2c9d616b2bf1e0f12bee805f2bc73ea82ba71cdc2b8bef982b42ebdb2b277ef32ab1621c2a03018f
  | 6, 4 => 0x44ce56ea44bb1161441f3da143e31893439320594371aa2f435ad26e434d718b433e56724325aa3742d2f7a3424b88f142087f1f41f0a53841736cc1416bbb0541088dd53fe00d1e3fd684e43f4269ec3f1d5b413f04b6753eea90063ee601e03eb4bd733e8a56bd3da0d34f3d5665d53d2e82053ca4834a3c5ab0113c4f4f863c22e08b3bfb0d3c3b661e1a3b6583fa3b1c905e3b12b7d23b0cbf523b0397a63ae2f7e63ada0c6e3acca65b3a63e4013a47de913a3aa2ca39ae5ff1398c4b01396c74f2395e67b7395e60f0392a38fa391c7cb838d53c27389c65b43899dbd338584ab2383c42d938386ec038338c053824e1f738114aad37d9369a376485df
  | 6, 5 => 0x53fd7c6d53f9558e53b17603538fff6e53478b6e521213c051ebccc751e8ac5551be297251a9b8d950ce08e550a60a2b506f222b505ac3bc501ea93e4ff15e874fef61944fe315494fd734f54fa4d6cc4f1b7b1b4e8867bc4e7d2ded4e5d02b84e4e989f4e16ec144e0660a94dc7e76c4c8880ec4c7b51494c7570c34c25c57e4c06f15e4becacf24b7f60474b6aeb2e4b4887044b36cd4d4ab70a4d4aa78e7f4a591dcc4a50a71f4a0feb7e49f33c6049492b1148fa91e048f0fed748c03ad7482544d747f930a847f77f9647f71c93479d33104757a6b4470d064d46995043468606aa46526cf845f25b6d45efc26c456bffb4454fe98a454ae6894543dce6
  | 6, 6 => 0x613c56c060e177e060b5a01860a495d36093963560581c2f60439dfb5ff83da05ff03dda5fecd8325fd200bc5fb4c41f5fa419185f84236f5f4013645f3ff98c5ef01b2a5e7940db5e434cd05db722105da989fb5d51b01d5cb79b9d5c9c331a5c3db75c5c1fa72c5a7c76da5a5a339f5a288e665a060f6f59f6b9fb59ef448359c0120a599be9b259704c8758f770b158ef21d3588eb700581fdb78581a060f57ae9770577b86cb57715f43573b97715731a6be572d3d6a56b2bca7568402c25669306556664a685602923155dd411155b9b33955b299f7559567db556b85ef554f6acd55372774550d7fce54e287715452eb2a54206d4c540e900f540730b4
  | 6, 7 => 0x6d6979df6d2157a66d1fe5ee6d1f6a6b6c942cd66c51f2806c4f30ed6c10cd336be43cfb6b4d37b46b36c96b6b19ad756af611c16ad94e756a7fdf706a6259386a47d60c6a0f14c169ea225669debf4269b5a437698d0c2f694132df68f6c7c068d4455768c5e9e468b235196876aa0f6874cda568112fc667b21269679d2b4c677445a16709615e66f5d4c366d4d2f866bfbe65669ec374666e4da1662bd7b865fa337065cacc126554e91f654f3c7a653ad061653a5091650a0f8a6452b95263f4caac63b2ff3b6377ed0663551b60634f6d18633f9436633877d862e98d88627b75b6626e7aa9623f718661c3901461b03f6d61af845961abd64261a6321d
  | 6, 8 => 0x7be04e037b10d2737a56e92b7a4d82fc7a3e5ef47a38d9cf7a3466c27a3368d47a32e61279f4813279ee66ba79cfef9c79cd6bc9799dd8807986e26c79772173790fcc1b783d3d1c77e7bb1077ccec0c776a5989775e66f3775b9c8777423cb0771a614f770aa11376f70c6476ce0da7769a71fc767e156d764585d57627cb177616911f75f7304d75d6908d75611ce675342909751566f1751157637501438474f8dff8746aff1573c87407735aedcc7316c80a7308fdf972e523c272c239b772885be1727696507234ab51720a3b4171803f0f70d8325070a8eaa66f9e87496f7717e56f7137096f2ed5236e9bea006e7eedcb6dd999856dd8d42e6d88dbf4
  | 6, 9 => 0x8e6344938e3f7ac88e1bc80b8d4b149e8cb4ff0c8cafea5b8ca5e5938c8b077a8bc702ed8b938a3f8b53ba8a8acfdfff8ab161878aace2bf8a9281028a51f6aa894a976089245836891053d388d44a4488c1c1b288c0f0ca88bd056588b7257f885702638833a9b4878089a386d50a8b86cf120b86a848028671d6e286202099860be589859b272684fcb60b84fb576184691f64843bd4ea842ae0e783fb34b182ad89a982abb2fc827ee24d822f41f281f6ad4781d69f5c8178397e81549f8a811746727fb829597f95d5887e2bb0037e12d7a97dc220d87d6d1c657d692b8c7d3dbd167d3c18587d20de0f7d1a010c7d12b4f97cfc17c67c26cabd7c0e738a
  | 6, 10 => 0x9c85e94c9c691ec29c5b8cba9c35f1129c2be3c29bc5fa859b2987329a754b2299efd8c299d5469599c03c8199b3e285997d9f7d995bcc9498b3bfd5983da4029837c37c982936619716b1ad970ad9bd96e9d2bd96a2d67c96648c29965c5f06963f931295e579eb95d9715195b6fd7c95b461b395685e6395646979953c154d952a9fee94d78f7b94d4095993de5da893c603a793bb8361939c72a993349cd1932b7525929678d792808702924fe66491c3dcdd91b2ef0f915cc90c91412ba691326c5791123c4390b151ce909cdcb590877c03906ac0ad9031bdab902ac01b8ff137948fc983118fc44b848fbc1fb38fa56b4c8f5573128ef115148e8731c3
  | 6, 11 => 0xad0cb583ad06555dace23b4dace08555abfbbca9abb03f0aab666bd1ab467628aae25adcaac3c736aa187b12aa0f5366aa059f89a9f77ac7a9f3ff7fa9e39ea7a9e05a4aa9908ec4a94d20c1a90c6d67a8cc6cd5a8af38b8a8ac664da798fb65a75eb3a0a742fea4a6c94d29a6a4a923a690455ca6319f7ca5eae11fa5c28b0ca5be6df3a55f001aa4fc6b94a4e4dd69a4d63570a46c4adba3650b98a31deeefa2ce7846a26a994aa20ef659a1fd7e78a12dd8a8a083fa08a029f2869f5f58909f4ebd9a9ee91bf49ebbb04d9e962e049e7a7c519e3092269e1510ae9e13164a9dec8b6f9db788b79d4921479cdfe11f9cc58c569c905b9e9c8c6f529c86de22
  | 6, 12 => 0xba240f09ba2349b2ba1b872db9ff81bdb9d35178b9bc4618b96bcd2ab948446fb9067050b849fba1b835eec8b8312347b8064da0b7c8edd9b7a68fb4b790d9c6b780f8d1b7408745b7310097b71c290bb6cc30d1b69ba12eb63850dbb5bf711db5ac750fb526a223b5038598b4eee7b7b4b10ff1b48a7366b36f17c4b32af961b3116ecfb30876f8b2e81e35b2b16c8fb27de8ecb27d65efb261162db1ec4696b1a00b27b19878c7b142a9e8b10af99db0cb377ab0b3729ab07d5c4bb05d3702b03e20e4b0328fe8b00386e8b0020f6bafb71d65af11bfd1ae83f61bae4d1aefae41b5daadf59f28adf1bda0addea7d8adc5e35fad8eaf9ead88ada9ad729226
  | 6, 13 => 0xc79a72c0c6d3252cc67dde58c66432ecc5fd9e63c5cc6c5ac5cbfa1bc5c818f4c5c7147ac5b6bf5cc5b47355c58fbe82c5876883c538edacc4d21ed4c4770e6cc46be923c40533fec30d3bdec305114ec2b95f1dc2906060c26a5805c2406826c23c86cfc207d88ec1d8e3d8c15dd4f2c15454a7c135f476c0f67bc2c023acc6c005b32cbfb5baf2bfad9df3bf9be436bf8e2810bf8267b0bf3ec943bf2e5eb4bf2a64febeeed109bed70c29becb50b2bec1868fbe3d997ebe04fe4bbdcd39d9bdb4a4bcbd430f80bd26b1b9bd22a7d4bce62531bcc463c6bca3964bbc3ae2e6bc2bcc33bc2b06dcbbdb0ea2bb738a54bb36063cbadd0adebac393ecbab02339
  | 6, 14 => 0xd4876499d4842e67d4811c31d4460c51d4082b82d36f260fd32203add319878fd2a2a0b3d272958ad25a7094d2229940d201ca2dd1c1fb18d169d9f6d159016ad12f3668d0cac924d0aa9e98d0a7fa5ad058c2fdd02b721dcfe24645cfd3c92fcfa901b3cf404a60cefb553dceef2316cee61164ce6d6354ce46469cce413506ce3c6e99cdf71ee9cdc2b693cd98f215cd411603cd39339bcd2c2020cd19945ccb5d25e2cb582841cb370373cb30db78cb28e097cafd9891cab5f2b4ca7b43ffca52abf7ca10c0f8c9f1bfa7c9c21f68c9b6acf0c99102f7c95f5eafc93a6d6dc9192637c909662dc8fe6b11c8bc31c7c8859b82c81824bbc7ca64a8c7c664c8
  | 6, 15 => 0xe42122b1e363ef53e2ac2576e264b1f3e214b9b9e1e46545e16d7a84e11d824ae115f701e0d24dcae00fbf5be00a309cdfeda4b3dfd4cc59df821d39deef0f63de772eb3dd037e5fdce55545dc9724dedc5f2f6edc2d1366dbd74a58db869e3ddb72e8f3db55503ddb2bc58adb1c88f3da9c9c8bda5c3dc9da58f374da01cd81d9e50a35d9d7a130d9c0b8f7d96e14f8d8e8c029d8c8227ad8a9f992d898c7efd8650584d8481634d82ff951d8239297d7e00117d7cc11b8d7bdb307d792aaead76592c4d73cbfc6d71220f7d70ce76dd6b908b1d68e697bd671629bd649d930d6107c3fd6089645d54e1fabd52144b9d4fa7943d4c8d4fbd496048bd4895efd
  | 6, 16 => 0xf16fe0c6f16c2f4cf13a74a9f137e23bf10dbaf2f0985d58f087d1edf050a6c1efe06fbaefa98263ef96ad97ef4cd18bef20a52deed83467eebcb49beea19148ee858bd8ee3ab466eda2a1ffed376bc3ed13eb6cecf468b8ecda12fbec79f020eba23326eb633606eb523aeceb397b52eb21ab49eaec09c3eaeab69eeab2f777eaaab60cea902df2ea712d85e9e36613e9d56903e99f47b0e93f2494e9371a0ce9148542e8d3de3ce8d2407fe8c4ba34e868abd4e7fcf376e749c6cbe73776aae72fe04ce709ec39e6fe30bee6d18551e6a6de37e6775f4fe5d3b07be5c16c43e582ad65e55468e7e5514195e54d7817e5307e86e50745d4e48cdc77e46cd8a6
  | 6, 17 => 0xfdb3a113fd90d141fd6f0053fcfde81efcd8813bfc2b0dabfbc0baccfb5d4ea8fa901a3ffa4e230ffa35fe19fa3008b4f9fc6be8f9b7f1e1f9a54ce8f9883618f9818a2df9057406f8a656a9f83017e4f8246ba4f812d979f806ffa2f7c91738f7c2e13ff76bd6d6f7687644f74a156bf717e83af6f65b19f6e9dcbbf6b5e703f6ab19b3f6a174d8f655f61bf6462c66f5dacdcbf5a5f160f55dc3c5f535d4def52bdc59f517a149f4cec020f4c13847f497fb18f489cb05f4686179f4621271f421ee51f4209027f3801733f3707622f36a77b0f3536250f338b215f333b5c6f2a01a82f290f67af286b6eff26495b0f2529815f20fc1b2f1ae3836f184ddc5
  | 6, 18 => 0xffeda653ffdef60bffa89875ff66e384ff401c19ff390ce1ff2e3ab3fef4b794fe96cb13fe740cd7fdd9677f
  | 7, 0 => 0x3623390134b1055a341309da33445ff732ab719231c1c2363161aefe315e8b5630b117c62e71161b2e2b57032e0794482d8b7e212d2c60c42c5545952c4f21532b7ff88c29bbdef92941749e29014be2289999ce27bebc3027b9bfe12726249d25bdec56251e67732515df9722fed1a02216817521c6893b2199f5871fe940211fc249c41e69702e1e2551cb1ceeb5ef1b578f6c1b2ce8521b25f3a91ad5fb6f1ab175cf1843313c162c9838151f25271495c97613622b7012d00b3f10e53989105d54731058cbbe0fb522fd0f837eb50d5df6510d0dfe170974d4bb090f6918090d6eb40755e2560675769906257e5f0550d33f042f0bce019d2ee600dfd255
  | 7, 1 => 0x5f84236f5f247df25e2e0e305dd68d6a5d129b915d0a1a1c5cc2a3575c5b1f095c34cd135b21c40c5aa47af95aa3dacd599be9b25767f31d569c8b90564c93565606e48855e50f0855a50e76556b85ef54cfc16d53b9c923522a38b65171b7b950ce08e54f6731104f3843994ea7eb694e9ea6914e0ae47e4cee56dd4c67d2ee4c17dab44975830c47dfadaf472264c6466d415d46261df444e04f8d4490575344686d624428d30543e3189343932059431efabb431deb0142b80b71428d035441fd8d204188c1e541690f404119170640b192b84093c2374043c9fd3fd137863f47ba243f1826db3c94afaa39e54d7038df2825372727c736892dda365280ab
  | 7, 2 => 0x9a2d7b7f99c05aac990f53ed95d2cc11959813a094c2c69794580ad793788b2f925b8bc49241ef53922f941691863ebb91223d358fe463b18ee03dba8d14c11b8cf1d9728bf7695e8b0a0cdd887f5fa986b042d186981ddb85b08dd78508766b84a4b35984691f64829cf62f8215fd6d8140b06480abcf997f95d5887f2d989a7d809bfb7cb1f2f17cab4ef27a04c1c178b3a66d78a547bc77f7b44a77a09d66764585d574efc037736c0bfb7308fdf9712a8d6570e0ba2c6f92c96d6f89a1c16f54f8096c18702d6be43cfb6ad94e75696d303769676b8f68adf97d6894e69f66bb1336655ea32164d1457163f4caac62c36fa262446dd561b03f6d6011f9b3
  | 7, 3 => 0xcd39c9f0cc603af1caea9644ca3a6bcec9ea7394c7c55438c522e6d0c4ba6a74c228986bc13b0927c0049087bfced975bf55ea1abd3d2f9abd32e713bce62531bc666fa9bc0693bebb551c26baa62ab4ba91efa4b9bba6c6b982c026b8e659bdb7eab974b4ae3198b41bdfa3b366aacdb2b1ba1eb1734439b1419ff1b066581eaf19960baeb972efae36bc5dae051815ade2fa2fac6dc52baacb8ff0a9e72701a99b710ca78f0814a690455ca55e3c6ba468a341a4249164a385b72da25fa3a0a25ede49a20ee60fa1a761c1a15198b3a1451a55a0d53b08a096d74e9fd341cf9f7c1bdc9f5f58909ee863539e13164a9d7cd1db9d5a4f729d4bf3ff9a7d73b9
  | 7, 4 => 0xfd9f3052fc6db732f9818a2df97e1a4bf7af5776f75132b1f68de2a9f53a7fdff414322bf3dbecc8f3d9f264f3515acdf16c2f4cf114d409f1063df3f0c4dbcff0bec9aaef362d54eefb8f7eeea19148ec4ef7f4ec16e3e1eba23326eb523aecea902df2ea290f74e95dcf15e8df144be88e01bae884c7c5e7c60b1de5fc240ae5514195e5397cb5e264b1f3e251e373e214b9b9e201eb39e05b7550df155b97dec5635dde666465de1698dfdde07f51dc4db2cfdc0e4c9adb2a61e6d96ae784d946d8ecd8d3f1efd6950074d5653317d55cb1a2d4affca1d4876499d36f260fd1cf2b62d160a645cfaf914dceef2316ce6c23d6ce52c4face39eca0cd96d6cd
  | 7, 5 => 0xffde325cffbd0d8efed8b612fe96cb13
  | 8, 0 => 0xea902df2e39fa026e269044ad5d7a2ceceef2316b98e8086b41bdfa3aacb8ff0a78f0814974979bd92b4184b6ad88ac662f72036599be9b2569c8b90564c93562c356191258c480e1f16380d14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeeeeeeef0c0f0c0eeee0000ee00ee00ffff0000ff00ff00f1f1c0c011111111
  | 0, 1 => 0xffeeffeef0f0c0c0e0c0e0c0f0f00f0faaaaaaaa33333333feee0000ffee0000
  | 0, 2 => 0xff000000f0f0f0c0ffff111100ff00fff0f0f0f0eeee1111cccccccc1111ffff
  | 0, 3 => 0xf0f3f3f0000ffff0000eeeeffccffcc11ff11fffffff0c0eeeeee00ffffff00
  | 0, 4 => 0xe0e0e0e0f1d1f1d1e0e0c0c0f00ff00ff0c0c0c0eeeeeecc0f0f0f0f0f3f0f3f
  | 0, 5 => 0xf0e0f0c0e0e0e0c0fefef0f000330033ff00f00000000f3feeeee0c0eecceecc
  | 0, 6 => 0xfffff0f0ffffeeee11111133fefe00001f1f3f3ffffff000f1f1d1d1fefec0c0
  | 0, 7 => 0xff00ff00e0e0e0cee11ee11ff0000ffffffffccff00ee0000000f0ffeeef0c0
  | 0, 8 => 0xeeeee0e0aaaaaaff55555555e1e1e1e10e0e2e2ef1c0f1c0f0f0ff0fffeeffcc
  | 0, 9 => 0xffccfccc0f0f000ff0c0fffff00000f0eeeecccc0e2e0e2e11ee11eeeeeeeec0
  | 0, 10 => 0xf0f0f0f3f1f0f1f0ffff1010f1f1f1f1f0f3f0f3aaaaaa000f000f0fccddccdd
  | 0, 11 => 0xee00eefff0fff0fa00fa00f0f000f0ffffe0e0ffffcccc0000ffeeaaffaaff
  | 0, 12 => 0xf0e0f0e0f0f1f0f1fcfccccc1f1f1f1f00333333f0f0f3f3afaf0000fff0ffc0
  | 0, 13 => 0xf0f0e0e0e0e0e0ef000f000f0f0fff0fefefefeccccffccf0f0000055555500
  | 0, 14 => 0xf0ff000ff000fffff0fff0ff00f000f00f0f0c0cffaaffaaffff0f0f0f0f0000
  | 0, 15 => 0xf000ff0fff00fff0eeff0000f0fff0f00000ffccff0eff0e000000ffcfcfcfcf
  | 1, 0 => 0xf0ff0000f0f0e0e0fffffff000000fff00ff00cc0fff0f0f00003333e0f0e0f0
  | 1, 1 => 0xccccccc0aaaaaaa000110011eeffeefff100f100ccffccccf0f0f00055555544
  | 1, 2 => 0xf0f0f1f1fafafafaffeeeeeefffcffccfeeefeee0f0e0f0e0f0c0f0cffff1100
  | 1, 3 => 0xff00cc00cfcfcccc01010101ff11ff110fff00f00000fefefcccfccc000f000f
  | 1, 4 => 0xf0f0a0f0fffffcccffccccccfeccfecc11113333ddddcccc0fff0ffff0ff00ff
  | 1, 5 => 0xfffcfffccccfcccfcecececeeeeeeee0ddddddcc11001100eeeeeefffeeef000
  | 1, 6 => 0xfefeeeeeffff001100ff0ffff0f0f3f0ffffee000f0c0c0ccccccfcfcfcccccc
  | 1, 7 => 0xf0fff0ffffffcfcf0f0c0f0ffff0033ddccddcc111111ffffff0101eeeee000
  | 1, 8 => 0xffcc00000f0f0f0caaaaaa88ff00ff3333333330fcfcfcfc5555555000550055
  | 1, 9 => 0xff0fff0f0fff0000cfcccfccdcdcdcdcaaaaaabbffff00ff00ff00000000afaf
  | 1, 10 => 0xafaaaaaa0000003300ff00f0fff0ccc0fff0f0f0ffff00f0f1f1f0f0ffffaaaa
  | 1, 11 => 0xfff0000011111100ffccf0c0aaaaaaaffe00fe00cccccccfffeeff00ffaacc88
  | 1, 12 => 0xffffccffffff0f00eee0eee01111000000001111f0f3f3f3101010100f000f00
  | 1, 13 => 0xafafafaffffafffaccccccfffffffefefffefffeffaaf0a0fffffafa00ff33ff
  | 1, 14 => 0xcf00cf000f000000ffe0ffe0a0f0a0f003030303fc00fc00fef0fef0fafffaff
  | 1, 15 => 0x303fff0ff00faaafaaaff00fa000000ff00aaafaaafccffccffcfcf0000
  | 2, 0 => 0xfffffffaffff005505050505ffaafaaaff000f00c0f0c0f005000500f0a0f0a0
  | 2, 1 => 0xfffff0ff00000505afaaafaa00000055ccfcccfc0000000f0000f0f0ffffffaa
  | 2, 2 => 0xfffffaaaff0f0000feaafeaaaafaaafaaabbaabb000f00fffcfffcff0000fcfc
  | 2, 3 => 0xaf00af000f0f0f00ccccfcfc00fa00fa0000fff000050005ccff00000000f000
  | 2, 4 => 0xf0f0fff00ff0ffffffa00ffffffee000033000f0a0f0afff0fcf0f0f5f0f5
  | 2, 5 => 0xffff000f00030003ffffaafff0000000aaaaafaffffffffc00f00000ffaaeeaa
  | 2, 6 => 0xfc00fcfffffc0000000f0003000300ff0fff00fcfc0000f0f0f0fffffcfcfc
  | 2, 7 => 0xfffff0a0aaaabbbbff00fc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xd00826004018080c1940301c0a1440c05c2c0740101c0a0d40a8081c00401818001440104c24114010180e1040183c1c044018081a00401030160a4010240c074040080c074010180a0440180802004
  | 4, 0, 1 => 0x10380a0040e04c081040183c0c044018084c0740181c4a144018580e1440407026044018900e1140188c0e14401888421440101c401e40e0180a0440a8080c0740101c3e1e4010380e1d40e04c0a1b4
  | 4, 0, 2 => 0x181c3e144018082c194038144a14401808322e4010b41c07409814082c401014502140c0ac26224018084c004010180e294010180e1d40104c0e2a40104c44294010140825401014502740a8080c004
  | 4, 0, 3 => 0x18082c004010d00c0740d0180e14412044161e4018084600401808620040101c0a33419090220b4010180a0040701c281e406044161440181c401440180862074010c01c074010bc0e05401890160a4
  | 4, 0, 4 => 0x10144a0041e044162141d85c261940e0e8260540e014082740104c0e294010380e394010e00c0740e05c261941b808263541b0080c0540301c281e4010580e0540101c1a1e40184c6a144018084a004
  | 4, 0, 5 => 0x1104220b40181c1a144010b40e2540104c4439401900260440101c0a2040882c7e1e40e014082141e04c0e11401038001e401808002040101c0a1f41b8380e14401808443e401808001f40184c7a114
  | 4, 0, 6 => 0x40081c074010380a044018885c14401018001e401890224541e04c160a42004c0a0440180888114010c0260740d04c0e144018080e4341b84c4414401014080d40d0080c004010180a2840180884074
  | 4, 0, 7 => 0x10180e2a40184c441440184c22494018081c1940701c0a1440180802074010e026074018380014401890220b409814501440180826484010300e114010380e47401808840040c05c0c0741e04c22464
  | 4, 0, 8 => 0x11340c074010580e1e40183c080d41e130220b40a808264b40a8081c074018086a2141b8081c004018080e4a4
  | 5, 0, 0 => 0x104c0a112c280c04570882d404130204420a000d0082607401808ac0708a954041308801406020882c7ea0301150220b501808a60716280c265205051406110594428a030104c0e5050184416200a280c0413110654064f0104c0ea030882c9c145
  | 5, 0, 1 => 0x1808264b00280c041323029406020701c00a13089841614501980040e03a80c26112c17d4065e0882c7ea030e174260750c05c261908a84c220b0a0754065c0882c28a5b2d0080e2750384442140f2808260708965480020981c0aa0e0882c281e5
  | 5, 0, 2 => 0x1870046b13a80c04071409d40413039a83ca023481c8e11501808226810a8c838020981d404670882c3ca36010142221501808cc1105a80c04650980140411059903ca320104c220050784c08110f286838020981d406020981cc6a030118822455
  | 5, 0, 3 => 0x1978040603a80c0411059bd40611059b828a150104c220b51d80c040e03a808d60513845406533684416a0301188220b52d0080e210f280cd811058514065e0104c44a370104ca40a519008264505280c0406038b1410130384428a130281022145
  | 5, 0, 4 => 0xe04c0a0405a968041302811406022b04400a3c09844167950184c0e780a280c04770882d406540384428a5e011d8220b50183c26110da80c04072589d4067503844e8a03010448a735019c8040603a80c0413070014e211059c028a130384420145
  | 5, 0, 5 => 0xc008d81105a80c040714085404130701c0aa133e81c221450d018220b0a28700413028a1410021384416a5a0104c0e4750000c220b1fa0080e781087946e020604416a033e044161450104c0e1e3da80cf411059b9406243684416a00018081c004
  | 5, 0, 6 => 0x1870260502280c38022981d4b4030980028a5a01808a8075011b00e110f280c220b1085146e1c011a40ea3b0104c0e1e501808fe1105a9f8da1105879400020701c0a80309864221451b808d211002808a8050882d4061c0209c16a030981c082c5
  | 5, 0, 7 => 0xa84c0e110a29680602038954160a108503ca5a018082c0754280c041311280c380209889406020392c42a0203844dc1e50104c22460f280cf41105885404110588508a020992c0a00501808260741a80c220b41051406130385102a034004416145
  | 5, 0, 8 => 0x18080c0700280c041308a2146e870882c28a05138441614504008220b10a8602e1308801406024304400a170882c427950e00826000f28dc04130c845406540880028a5e36844168452d00c04130ca80c1e02098a140c11058503ca5a0981c0a145
  | 5, 0, 9 => 0x1038220b1ca8d806020701d476030104c44a0309810228d509a300a110a296806023101d46e020981d02a5a0181c4e14501951161105a80c0411059394061303a2828a030e0101621501224220b1ca8dcb402098014301c0b84c0ea030e0090c075
  | 5, 0, 10 => 0xc0ac261122a8ec30170981d40427088003ca3b018080c0750a8084e1105aa4004130882d4b4030115000a340984416145019e8260708a808260708a11404134782c3ca5a0a808260750183c040e03a8090c070284540407258144ea030104d1c0a5
  | 5, 0, 11 => 0x1809260603a844c20b1085146e5a0101c4ea150104c0a11501870e41302285c2607089e5406020882d24a021684c0e4b50199c220b0a280c041303001430170389c22a1c0101c4e1e5019d4160a3a280c220b320514bc6d038443ca030e0080e915
  | 5, 0, 12 => 0xc00c04131aa9680602039cd4046b1a09c22a030125c220b5012584e110f28dd12110585142a130880028a030104cd00a50a808a80708a814220b10851406950109c22a00018080c0040c05c26112329a4220b0a0e5406023604416a034a00826075
  | 5, 0, 13 => 0x1808441110a808d80b0507941e080981022a5a0183c260450101c960510a80c3802030014060209a3d1ca0301044166e5019b422454c28082606038154043c0984416a030104d1e5250c0ac261105a9c826050204546e0e0882c28a5a0181c42145
  | 5, 0, 14 => 0x1a2c261105a84c0e110a07540411000843ca032e01c221452d054041300280c389c0981d406023101d02a150104416215019c8082708a80c041105a6d404130882d34a5a018080e1f504008ce1105a809321303879406022a01c22a00010180e054
  | 5, 0, 15 => 0x1b968046d03a80d4011059d146e5a0101c42a0209844a43950114c220b0f28080e11320794301709a3c16a0336844169850c05c0e1110a80c0e781085143802038843ca1c010180e05501808d60e03a80c049f0701d4060203a7842a030109c229d5
  | 5, 1, 0 => 0xc042210a0082e130c8454b4020981c3aa030e04c080050a808a81100282038020981d4b4020701c3ca1c0104c0a0451d80c26070a282004130880140406089143ca0222828421e50119c0e110f280c04130c8454bc1105a843ca03011980e115
  | 5, 1, 1 => 0x183822450a28080c07058794060f010180ea020984420005019c8081110a8dc061c3681d404130582908a030101c226f50181c226e0a2854041303845404270882c3aa750882ce81e51b00c040603a86806020301d406130891828a000180846074
  | 5, 1, 2 => 0x19f00e110a280006020b01d0bc6d058283ca033d01c226e51b84c22520a280c381300051464130891428a030e008a80750104c0e0551a808ec1105885438130381408a030104cf00050180826a200280c0454088014003c098441681c0104c0e105
  | 5, 1, 3 => 0x5300c041303a80c38070209d42e1308918f2a1c099b40e1e52f1d8da1105a808268c02845404050882cdca170982c14795010e8260508a820040713845404050209c22a035284c0e14501809481303a8ec6e020981d4061c4e04c00a00018080e254
  | 5, 1, 4 => 0x1584c220b3ca80c268f058514061c0104c32a030701c16145018080c070f280c0452050854061346044bea1c0981c0a1450d04c220b0a2808220b488794061c010580ea5a018080e6e50104c0e053c284c0a1100051404540381422a030e0e826075
  | 5, 1, 5 => 0x104c320508a80c0413000b14061c0389c28a034e04c22aa5018081c0725a80cf4070888540411058843aa030104d521150189c22000a280950130882d4b40203884e0a030104c0081501a9c220b0a28080e2708841406074004428a320984416145
  | 5, 1, 6 => 0xc00c26220a28080a0408885404130381502a3b018082619501a584e110a28602e0b0508542a1c0104c0ea030104d581152d008260500280c04073c1b947603010580ea150104c2200501970160a0a280c041355845406020981cd4a000e04c0a044
  | 5, 1, 7 => 0x1951160708a80c380702085406a50108c0ea36012180a1150104c0e05162978da050882d4061c0115000a130882c281e501abc040603a80c041913845406020981d5ca070289c2214501808d60603a8200407088854060203ab4dca180b818220b5
  | 5, 1, 8 => 0x104c0e0512a808a80508801406990981c28ab60104c220b50c04c220b5aa80c040713a05406600104c0ea03012d0220b559808260508a860561105885406022a09c22a030104416b2501808260758a968065e3681d4b4030109c00a03012c016215
  | 5, 1, 9 => 0x5c808261105a80006020387d10a2b3484416a030e01c421452d0080e0513a854040713845520020981c22a023589c221e5000080e0512a00c220010851468130384428a0209ae0220b50180826073da80c0407138b1406025b8380ea020384420215
  | 5, 1, 10 => 0x1808d80708a80c261147051438130202c3ca03030448a1450c00c040e03a80c1e1c09811578030104c0ea032282842145018080e1149280cce0708851406020981d76a0303844c8145018080ead10a80c041308ae946e03010380ea181b80826225
  | 5, 1, 11 => 0x8181105a168060200085404130701c3ca00018080e2040104416bf0f2af806020701d42a1c0104c00a035e8441614501018220b152968042d0981d4b4030701c28a030106422215018092e0708a808260c0882d40e050888428a033e02c14145
  | 5, 1, 12 => 0x18080e2116280d0c1105851406130204580a032a22c220052d00c040732280c040702035400020701c3c8021a09c220b501150220b0f280c040710a05404670284416a030104c22465018080c071428080a110599141e130281022a181584c0e115
  | 5, 1, 13 => 0x1809841311280d16130384540613089a028a5a0101c0a2150a8080e1110a8d82605088514060f0209c22a030104d1e4550104c0e114d280c3802038814b811058503ca030301c161450c00c0422172820046703845406020984582a5a01808ce075
  | 5, 1, 14 => 0x2d04c0e140f280826050880142a021384400a900104c220051b968040e03a80cda0708a61438020981c3aa03011e0002150104cec0b05280c2611628514044d0304416a03620082607501058220b0f280c041305b0d4061c0982c36a0209844001d5
  | 5, 1, 15 => 0x18700c0405a80c041325811406020701c08a030e04c0e5f50101c0a7810a8ec06020980144e11058503ca0801018220b501808261165a80c220b488514060209aec00a6c0882c281e565170220b64a808261105b21476c70104c0ea030104416c65
  | 5, 2, 0 => 0xa808220010a80c266d038b1406020701c28a000d0080c0740d00c041303a80c2607140514061c0101cdca3b0104c0e0550891442140f280c1e04088854060208800dca024301c221e50101c4e110ea8c8220b10851404340882c42a030109c22005
  | 5, 2, 1 => 0x882c42140f28082611059654341c010180ea18018080c0750c05c2c1105a80c046c058294061105a8530a020882ce61e50101c0a113728ec06020389d40602298448aa0301158220b501a94041300280d16130880146e03010180ea030104d98005
  | 5, 2, 2 => 0x101c22210ea80c04530882d404110587c3ca030104c0ecd5012a0260708a80cd62708851404130301c3ca033284c0e1450104c0a280229c8260408879464130384428a0301038160050184c0e4b0a2860561305829438020981400a130882c28845
  | 5, 2, 3 => 0x19b4160a4c280c04240882d5a003010180ea03679d4220b501a94040713a80c047c05829404690384472a032f070da07501870042700280c481105a614261105b3828aca0882c42c95019d422453a280cbc6d08801410130882c28a00010180e1e4
  | 5, 2, 4 => 0xe0080e0513a978da0702845406130701c28a370104c0e4b50184416bf0a2808220b1007950a174484416a3b018080e21501044164e0f28c8b4020981d404130284554a020289c220050104c960502280cbc6d22829406112908428a1c010180e1e5
  | 5, 2, 5 => 0x1808224610a80c041122a454045c0882c3ca1302844b01450000c1c070a200da8020981d4065e1204416a032a04416145019d4220b3a280c461105851406720984436a18699b4220b50183cce0408ab48d211058514b403011ac4ea030134422005
  | 5, 2, 6 => 0x180822d710a80c041303b59406020988828a0309810162c5019d4220b6aa80c2c1105851594130384592a021a04c220050104c0eb808a84cfa1105851406020301c08a5a0104c8e0b501870561303a80c049909801404960289c22ab60104c0e115
  | 5, 2, 7 => 0x191b4220b4c280c38023381d406d80104c0ea1c0981c081e501870040732280c0413111e5406023384400a024c84c0e05501808226400280d4a02038854040c0882c72ab90104c0e11501870040010a8dcd207088514b4020981c72a1c010d026075
  | 5, 2, 8 => 0x101c0a1132280c26240882d40411059b83ca5a018081c00501871b61303a870040702885406620882c28a020882c42c852d968041303a80c04136d02d406131104428a130392c0a14501014220010a80c040603851406d90981022a001b8081c074
  | 5, 2, 9 => 0x1904c160a0a280d0c07088514bc020882d9ca1c0981c281e501900041303a8082611058a94000312044168030105c0c075010d00e2708a80826073c07942611000503ca022a01c221e50119c0e0508a854261105851406020701d02a030104c22dc5
  | 5, 2, 10 => 0x11a4160a1ca8082619088794060209845bca370104c441150c00c042210a8d83802098154061c0981c36a5e368448a1e53684416980f280dba020981d42645050503ca5a010380e0551b96826070a280c040605801404130284436a02098448a845
  | 5, 2, 11 => 0x2d00c048603a86078130882d4060f098a008a03638080c075019e8261105a8080c070282d404130882d08a030e04cda0052d00826000f2808220b1087940611059cc28a03390081c0756784416e00f2a15be6d0882d4065e010380ea181584c22525
  | 5, 2, 12 => 0x1844161f0a28086807088854041302845c6a1308918281e50184c0c070a280c38060381154c320104c0ea020981c581e52f1b4220b0f286006020b01d406130385106a0301388220b501808a81170a81c4e110a079400030101c1a8000184c44144
  | 5, 2, 13 => 0x6c84c0a0408a8080e4b02895406020301c0aaca0982c14c950197022450a2854041308b91476034f84c0ea030101d9a21504008260408a808a8110007942a022a04416a030e0080e0d50000c0c070a20d8040513845438133681c0aa133b04416145
  | 5, 2, 14 => 0x6e02098890041302b9422a030e0180e1452d0080e270f28dcd20b0505140602098a000a1105b3842145
  | 6, 0, 0 => 0x184416210a2618049f09844161e61b80c386d0882d80000018081c0740184cb8110585186c0301218220b6018082607058b18340301018220b60000c04540882d46e0234844163960184c220b0a355800030108c220b501808f811058518041105885c01e67300c04130882d806071384416146
  | 6, 0, 1 => 0x1ba804130882d9d2030104c0e1160000cb8110585155e0209844161e65980c04130882d806020984416e860c0dc04890882d8041303844001e67380c04130882d83017099b4220b60184d1807088518301709844162160184c0e05088518060f01018220b60a80826070882d8046b09844161e6
  | 6, 0, 2 => 0x1b80c041308801806df09844161460004c0a1105851406a5098441614601808261100391806025204c220b61d8dc04130882d806eb0104c220b60000c04160882d406d90104c0e11601808220b108518065e0104c220b6000602e1105885594030981c2214601808a8110580186e130882c281e6
  | 6, 0, 3 => 0x168061303851406020882c427960e04cda1105879806720104c0811601b4c0413058299940301170220b6011ac68130384586e030e0082607601bb8261105851804960981c221e62d00c04071382d8060209bb4220b67600c04130882d806950104c0e1160c04c220b0a07980037011a40e115
  | 6, 0, 4 => 0x2f008260b050798061308bbc1614601808220b10a4582a030104c0e11601808160a1087986e030104c8a0a601808c4130882d830030e008260760187004160882d806720882c4214601978da11058518065e0882c421460104c220b6007994c030104c220b60184c4e1105851830030104c22006
  | 6, 0, 5 => 0x1045de0b108798b4020882c427060185c260b05051830030104c8a0a6013c82611058798b403010448a2160000c04620882d406027884c0e1161b808260702845806f009844161460181c220b10851806023a84c160a639008260b050798060203044161e60000c4e1105851400020981c96055
  | 6, 0, 6 => 0x1808266a0882d806020882c42f6601bd40407138458060209844168d60184cda11228518000209844001e50183c26040882d806130891442146019c8260702045830034f84c220b60c008260702845800150104c220b5018082611003858065e0b9b4220b60184c220b7a05180602098448af36
  | 6, 0, 7 => 0x1d86006020981d8065e011a40e1160180826117d02d8061c09be4161461d80c04160882d8000308914421451b80c040713845806027c04416216000c80413058294300309844a4146000602e13038454067c09844161460000c0486038454001c0104c0e1e50180826f70882d806020981c229d6
  | 6, 0, 8 => 0x1809f8130882d8065e0104416e060c00c0407138458000209914141e50104c160a0f3ed800033e044161456800c0413088018e20309844161460a808261105801806c70104416216000dcb4020981d4062b098441614601a700413038458041308960161e60117426110587990a030104c22456
  | 6, 0, 9 => 0x184cd20b05051830030104c224660183c2611058518b4030104c0e816019c82607088518e2020882c421e61900c261105851806af01018220b601978260708851806027e84c160a62d00c0407058858060209844167361b00c261105851806020981c227966800c38020981d8060209ab8220b6
  | 6, 0, 10 => 0xc0082e1305829864020984416846011b4220b108798069909844161464280c04130882d800030882c421450198004130882d8060209ac4220b62d00cbc6d0882d804130389c221e601b3c261105a61800030104416735013082611228798061336844161460184c220b10851806a50108c220b6
  | 6, 0, 11 => 0x6c8082607028458041303844161d60180940130882d8bc0209814220b61b80c04890882d800033904c081150a80c0413088018060209844167b601808260408801830370104c225260180826110597d804133684416846000080e270887940602098448ae0601bf8041105885876030104c22456
  | 6, 0, 12 => 0xc00856130882d8b40339008260760000006020301d006130882c283962d00cbc020981d9a0030101c4e1161b80c040e0882d9940301044162160180826f9089158000301044161f501808261105bfd8061c0882c421460180826f9058b186e03011d4220b601870041303811800030104c0c075
  | 6, 0, 13 => 0xc00c040708885994030982c141460184c2302058518061c0104c0c0760197804270882d8300301038220b65e00c04130882d8060209844170161b8c804130882d806ee01400220b61b80c04134782d9d2030104c160a60782004130882d86e03011b40e1161b80c040708885806cf0882c42146
  | 6, 0, 14 => 0x2d00c1c11058518061105884287460984416140f1e58069c0104c220060000c38020301d40037011a4160a5018082611000518041344844161e61d80c04130382d830320104c220b601a58220b10851830030104d1e0b60180a061105885806020984416e060104416210f0e5804130381408116
  | 6, 0, 15 => 0x18441621700518041303844421e607808260708879800030104ca40a501808261105b558041307044161e60000c041105881406024984c220b60180826070887597c0301038220b601258260b0507986c020981c221e601c1004130882d8061c0104c0e146011d42611058798066d0882c28746
  | 6, 1, 0 => 0x1808da1105a618065e010448a216018082e13088018000207044161e501808220b10a61806020982c1470601808741303845994130882c28c960180826450505180602038104e1160180826112302d8067e0104c220b601808220b10a05806020981c2305601bf8041303845804133681c221e6
  | 6, 1, 1 => 0x1be4220b10851a0c030104c220b60187004170981d806020882c422c6018098413089498000209844161d5019ac2611058518069f09844161460104c0e05088518000301170220b57300c0411058858000203844421e501808268c03845806023604416fb601978046d089158060203844166e6
  | 6, 1, 2 => 0x1934004130882d806c40104c220b66800c0407088858061303844285f60180826112c3018065e36844169860187004130580182611058503d0968400c0411058858300209844163968380c04130882d806cf0104416e066500c041303845806af09844161460184c0e11000518061c0104416206
  | 6, 1, 3 => 0x1db1c04130882d80003011b0220b52d04c220b0a0798065e011b4220b601978041105885806960981c221460184e1611058518065e011a4160a601808261105c29800080104c0e1150000826050204546e5a01038220b6018080e2708851800180b84c160a5013f4261105879806023604c220b6
  | 6, 1, 4 => 0x1978260b050518060209844166e60187004133481d806027804c220b6018718e020981d838020981c0a0b601808260b051e5806021584c224560c05d84130882d800030e04c0e0450180826070c84580602099a4220065f0082611058798041302844160061b80c041105a85806130384428746
  | 6, 1, 5 => 0x1c40411059c1400020981c22105018080e11109c18060203810222160000c0411059b9464030104c2245601808a81303845806f2098441614601808260708a618065e391b4220b6018082611231e58060209844170c60006056130882d406720982c14146018082e07138458b4030104c0e006
  | 6, 1, 6 => 0x187004137c82d8303709844161462d00c04960981d806110588428c9601808220b10bed804130882d421e60187004071382d86c03012180e1160000c0413039e14000309844001450000c0454038454065e3681c220b60c05c26890882d806020984416aa6018084e1105801806117782c42146
  | 6, 1, 7 => 0x18081c1105851800030991414145018700413038158001a01018220b50d00c04130882d8065d09844161466504c220b0a079966030104c0e1160184cda1105a618060209814220060180856130882d97c37011a4220b6018093213089158046b0981c221e60000c381303851610030104c0e116
  | 6, 1, 8 => 0x190082611058518065e1584c220b61b80c046d058298061c010448a21601bac04130384586e030102c1421601a1c261105851864030104c220b60000cbc6d089154060203844421460000cda1105a61404070289c220b61d96806020981d806027b8441621601808a807088018061336844162c6
  | 6, 1, 9 => 0x104c22450a0798000301044162150183c041302045800036784416e050c00c040b05085806c2098448a14601978ea11058519d8030104c0e1160000c04130c84540602098448a3963880c220b10851806721584c220b601808261105c3980602098461a0b61b80c04060882d800130381422145
  | 6, 1, 10 => 0x104c160a108798b403010382245601809b6130882d830030104c226860000c0e2708851464020b84c220b60000c041303a054066d0882c421460180932130382d806020b81c2221600168060209801406130389c221460104c0811058798341c01018220b601808220b109cd8300301018220b6
  | 6, 1, 11 => 0x18080e0513845806130384428c960184df211059d180675098448a1464280c046d0882d806020981c22fb64280c041105885800030104c0e2c50104c0c1105879806020982c1505601994261105851806fe0104c160a601808220b00085800032f1b4220b50104cda0b05079a1e030984416146
  | 6, 1, 12 => 0x104c220b0a079804133b1b4220b6018080e11059918060f0981c081160104c0a270882d8000203044161e50104c220b0f4418005a0104c0e05501808a81308801800150104c0e11500008160a10879406720119c220b6018082611058e5806020891442e06018700407058858060209b34220b6
  | 6, 1, 13 => 0x1808261105c498e2030104416e0601abc041308915804c20882c421e62d00c04130389d800020289c220b5018700413038b190a032f1b4220b601978386d0882d800030115022005018093e130891580711098441614601808ce070882d806d309844161466500c041305829806020981c228d6
  | 6, 1, 14 => 0x2d00c040e0382d8005a018080e2752d80c04130882d86e32011b4220b60e0080c11058798bc130882c281e60180826110586d8061105884281e61b80c2611228518061344844161466800c04060882d82a020981c220060104c220b0f1e58040702844162166800c040b050858060209846260b6
  | 6, 1, 15 => 0x19c80413088018060f0981c2214665008261105b25806130582828746019780413088018061308c50161460184c1c110585183003098448a14601808220b10b81806960982c141461d80c0411058858645a0104c220b61b00c260708851806750984416146018085a13038458e4130882c281e6
  | 6, 2, 0 => 0x180a2a130882d8065e0104c8a0a601808260b052618003209844161454280c04130384580003038444214501809f2110588580003070441614501b5004130882d8061c39008260761b808d211058518065e0e0082607601870266d08915826070882c281e60184cda0708851806130384442146
  | 6, 2, 1 => 0x780826050882d806724f84c220b6390082607028458001308914281e50000c04110599142611058503cfb60000c1e13020454bc020981c0a11601809e413089158060203814222160180826070897d8060205828427064280c56130882d86e0309844161460187056130882d8060209844a4146
  | 6, 2, 2 => 0x1808261105b8d80002089841621501bf4261105851a10030104c160a61b808da11058798b40209844163961b16806020981d8060209844a47961b808220b10879806020984416d660000c04670882d4041336814220b60c34c04130882d8041302844162160c00c261105851804133484416396
  | 6, 2, 3 => 0x5f00c26110585186c030109c220b60c008220b108798061c099b40e0b62d00c04133681d8003701224220b50c0dc0413089158061303844281e60005404130880141e080104c0e1162d00c041303885806df0104416216000080a1105885406a501044162162d00c1e020981d800023484416395
  | 6, 2, 4 => 0x1c580411058858065e6f9b4220b60004c220b0a079430170984416146018080c11058518003701038220b50187004670882d806d80104c220b6001680602038854060f0109c220b601808260708b81806750882c2874601808160a10851806720101c4e11601978040713845806ee0104416216
  | 6, 2, 5 => 0xe04c220b0a079806727904c220b60184c220b50851806020b818220b60c0dc04130882d804133c044161e601808220b10b25806020b82c14216018081c1105a0583017098441679601808220b109b9806023a8441698601bb8bc6d0882d8060209b94220b601809261303845804130882e0a1e6
  | 6, 2, 6 => 0x184cdaf90882d8300301044a42160184e321105851800030101cf02150104c220b0f461800ca0984416c950184c160a0a32586e5a09844161461b808260708879806020982c14fb61b84cd21105851800020981c221d5019ac260708851a2e320104c220b6650082611058799d2030984416146
  | 6, 2, 7 => 0xc26112905146c03010441621601978040e0882d806ee0104c0e1164b04c220b0a079806112c02c421460197804750882d806020981c5004601808261105ad5830020981c221e601808561105885800373484416145010b42607028458061c0104c0e0060197804890882d806dd0104c220b6
  | 6, 2, 8 => 0x1b1c04060882d8041303814220060184c220b380518061302044161461917804130882d8060f01044162160197804134782d806720101c222161900c0411058858003b0180826075011ac26050882d806024b04c2200601978046d038458065e0101c22216019c8040e0882d8261105850e81e6
  | 6, 2, 9 => 0x1808ea130891586e0301400220b61900826070882d8bc02098448a1e68780c04130882d806020981c226e60104c220b4c0798b403011ac260762d00c049f0981d804130882c3d1b62d00c04860882d8060209844171a60187004960981d8060208c3416216191c804130882d8b6030109c220b6
  | 6, 2, 10 => 0x18080e2708801804960981c0a11642b7c04130882d800030101c226e501808d6270882d826f90882c281e60184c0c110585194c320104c220b61d80c38020981d804130882c581e61900cbc6d0882d800030104c224650184cda0b050518300301058220b60184c160a10851806130882c28836
  | 6, 2, 11 => 0x1808da11058e5800030e00826005000c8041308915406020882c42396018099a1105885804138e844161e601978d211058518067209844b01460000c040e08915406028884c220b60c3282611058518000303044161450184c220b0a47190a030104c160a60000c160a10851406020981c22aa6
  | 6, 2, 12 => 0x18092c0713845806130882c2879601808261105a11830030104c441160104416210a0798000352808260750104e0011058798bc0209844161e60184c0e112c051806029004c220b601b08220b1085180602098463e0b61d80d3e130882d806021584c0e11601808261105c79800370104c22525
  | 6, 2, 13 => 0xc040e0382d406750882c4214601808260b053818b403098448a146000700413038154001a0104c220b501978da11058798060229844162c6000082605088014060209940220b60184c160a0a0798064f0104c220b61900c041303845807210104c220b6018700c1105851806023a84c220b6
  | 6, 2, 14 => 0x184c220b0a4258641336844161461b97804690882d8060f099b4220b6019c8266d038458061c2e84c220b60187004130389d80602098441723601808261105c8990a0301224220b601978041105a85806020989c22006000c804130882d57c030104c224560104c0e0408879806f50104c220b6
  | 6, 2, 15 => 0x1b8082611059e58641c0104c220b64280c04134782d8065e0104c225260000c38020389d406af0104416216018080e1100085800032f1b40e1150d07004130882d80602098441663601808d61105885806024f8441621601809b613038458066001038220b60000c042708801406020991c220b6
  | 6, 3, 0 => 0x9280c04130882d86e020982c141e6018080c11058b1806020984400aa60104c0e110a07980413038144e1160104cd411058798065e0104c228e6011b4220b0f425a48030104c220b60104416210f42586e0336844161460183c04670882d86e030882c4214601b1c261105851806020981c22396
  | 6, 3, 1 => 0x1808261105c9d86e5a0104c2245601b7c04130582999403098448a146019780411059c1806024b01c22216000080e051384540018018082622501808ea11059d1806af2f1b4220b60184c2258059d180003012584e1150c00c220b108518b4030981c1614601c9804130882d83802098448a1e6
  | 6, 3, 2 => 0x1978046d0582986c030104c2200601978040b050858266d0882c281e60984416210a079806750981c221462d00c04130392d8760301038220b62d80c041303845806ee0104c160a60180826070886d804130882de61e66900c261105851806020882c42c060c008260b050798b4020882c421e6
  | 6, 3, 3 => 0x104c220b0007980602099b4220060004416210a079406134604416146018082611000858000301264260750183c04130880186c030e00826076019c804060882d8305e0b84c220b601ca004130882d8065e01018220b6019c8040b05085806130882e0a146018080e1110b81806fe0984416146
  | 6, 3, 4 => 0x180826119582d806020982c14c961b80c041105b818000301044002156500c26110585199e0209844161e600008681303845406024301c220b60e0082607058798061c0104cda076018700413038858060f0e008260769500c04130882d806130882c2929642808261105879806133c04416146
  | 6, 3, 5 => 0x1808266d228298060209914142161b008260702845a5a0309844161466800c220b108518061105a84421460c0dc046d0882d80413038443d0960000c3802038854303701044162161b96804130382d86e030981c22146011e0220b1087980613960441614601808a6130882d804130882c3c7b6
  | 6, 3, 6 => 0x18085613058298000301018224550104c220b3a0798000301114142150000c046703845404133681c0a1160000cbc1105a854041303814222160c00c041329029830030981c22146078082607028458046b1a04c220b60000c04530882d4060208960162160000c040708991406690882c28746
  | 6, 3, 7 => 0x180984112288586c030101c4e11601808261100079804130882dc01e6428dc04690882d8060209844172e61b87004690882d806132c02c1414601808260708b018760209844161e61bbf804130882d8000203814222150a80c04130882d80602348441698601808260708b8d8b4030104c1c076
  | 6, 3, 8 => 0x1978261122851806130882c28986019d42611059d18060209844168360101c4e110587990a030104c225260187004130894980602098448a7960184c220b0a205864030104c160a60183c040713845a5e030104c220b601870041303879806027884c220b60187004530882d8005a018081c075
  | 6, 3, 9 => 0x2d00c04160882d8000301218220b501808261105a75806020981dca1160000cea11059d14fc0209844161e60184cda1105b01806f50109c220b619178046d0882d8001303844281e50184416213805186e5a01808260760104df2110587990a030104c228e60104c0e110f0758061c0101822456
  | 6, 3, 10 => 0x1b3c0411059c19a0030981c221460180a62130882d80672099b4160a601a7004130882d830370104c0e11601cc004130882d80003010180e0b58400c2611058518046c0882c3cfb6019c80413089618060209844161461b80c04270882d8305a01808260760c32804130882d8060203844426e6
  | 6, 3, 11 => 0x1978261105851876030104c2252601ccc041105885806d301044162165f16806020981d8060209844167960000cbc6d05829406023584c2200601cc8261105851806020981c2258601808ba1303845830030109c220b60000c0413089a1430371584c220b6000d80413028455ce030984416146
  | 6, 3, 12 => 0x1808231f0588586e02098441681601808220b10c7980602098441691601abc38020981d9dc0209844161e6011b02611058798061c010180e0b6018080e270887980613450441614601808260b050e58061c011ac26076428602e130882d8301c0b84c220b601b4c046d0882d806138004416146
  | 6, 3, 13 => 0x1808ea11058858061336844b00b600008d811058794e4020882c421e62f008da110587986c0301038220b66500cb811058518bc020882c421e62d00c04620882d864021584c220b61b80c046d089158041313844161e61b80c041122885800030e04cda075001680413038794041305828281e6
  | 6, 3, 14 => 0x19d4260b050518b6030101c4e1160101c220b10879830020882c427060184c0e04088518060f0101c222160185c220b108518046b0981c0a116000084e11058794041709844167960104c22ef0587983003010448a21601870041308b15800030104416915018092c0b0508586c030101c22216
  | 6, 3, 15 => 0x104416210f3ed830030104c3211601808d6071384586e03011b4220b61b80c041105885806020882c432260104cda11228798041308914421e6000c80411058854061c01044169160184c220b0a3ed8065e014b0220b61d8602e130882d8760301018220b601808160a10b818061c0104c080b6
  | 6, 4, 0 => 0x9844b00b0a07980413058283d096000c8bc6d0882d4061c098448a1461b80c260b050518e20209844161e6010ac261105879876030104c22c5601b4c0413038458041302810220b60c00c041105885806940104c220b6388082611058e580602098441735601808261105cd18000208914421e5
  | 6, 4, 1 => 0x3900826070887980003098441614519008261105879830030982c141462f0082607088798b4030882c42146018080e11108799a4030104c220b6010d184130882d8061c0981c080b61b80ce46d0882d8b4030104c0e046019a4220b1085186e032f1b4220b62d00c0411059cd994030104c22456
  | 6, 4, 2 => 0x1808268c0882d806025b84c0e11601808260b05301830020b844162160185c2607088518061c0104c0e2860180874130882d806020209c220b60104cda1105879806130882de61460104c220b10879830032f1b4220b601808ea130384597c03010441621607808261105879806022e04416146
  | 6, 4, 3 => 0xc008261105bed994030104c220b62f04cda110587990a0309844161461b80856690882d806130882c0014601808a8070882d8b40301044161f600008261105a114049909844161e60184c220b0a4dd8061308914287460104c0a1105851a6c030104c220b61b84c220b0a325800020882c421e5
  | 6, 4, 4 => 0x9680c04130882d806024f044162160184c220b0a17d80003011942607501808261122a05806029c04c220b601b3c2611058518001305828281e5018702607058518b4030104c0e146019d4266d0882d806023104416816000c80413038454e41336844161e601808260502045806f50104c0e116
  | 6, 4, 5 => 0x18082611228b186e033a844161460197805000882d80602138441614601808d60708885806020981c8e1160104c0e110f3ed806780882c421467480c041105885838020882c421e60183c266d03845806a00984416146018093e0e0882d8005e36844161e50000c046b1384540602098448a986
  | 6, 4, 6 => 0x184c220b0a1d18260702844161466800c260b05051806027e84c0e1160c00c56130882d86e5a011b4220b60c0dc041305829984130882c281e61b968041105885994030882c421460184df2112285199e020882c421e60180a06130882d800170984416795650082611059e5804130882c3c396
  | 6, 4, 7 => 0x2d0081c11058798060209844171b60000c0411290854b4030104c160060184c220b7005187603098441614601258220b108798060209846720b60000c38130202d4060209960160a601808ba13058298060209864220b66800cbc6d0882da48030104c0e1160184cd207088518060f0119c0e116
  | 6, 4, 8 => 0x30104c1c0753a84c220b0a0798060202044162169d00c04130882d80602089144214601808260705a05a2e030104c220b601808a8130882d8060209844169860c0082e13038458101c0104c220b6
  | 7, 0, 0 => 0xc04170882c42c030e1c804130882dd0a032f008261105b80cbc1c0104c220b7018082e133684416e030105c261105885c00030104416210a3000060209c00220b60000cbc020984416c030e0082611058b1c0602099b4220b0a380c04130882c421470034006020981c22c008400c04130882d8000309be4220b0a3000060209844162c6
  | 7, 0, 1 => 0x1b80c04c20984416e000c00c0413058298005a01808220b10b000060234844162160000c3802098448ac001b80c0413058298b4030104cda1105b968060209844162170000c04130384428c362d00c04130882dc065e01258261105b80006130882c28c960000c04130882df6c030104c0e1105801c06020984416140f380006020981c08116
  | 7, 0, 2 => 0x1bb8bc020984416e0001808f011058858065e6f808261105b860060209a24220b75f00c04c20984416e0001b3c04130882d800000104c160a0f2800061c0104c0e0b60021406020984416c0001808261105801800000184416210a286006026104c220b70000c266d0882c28c000184c220b10851800030105c260708b00006020984416f36
  | 7, 0, 3 => 0xc04137c84416c00018080e270882d8b4030127c261105b8606e030104c220b70187004960984416ed00180984130882dc06020981c4e1105b80006020984416e06000ec06020984416c000184c220b0a079800030104cd20708b000060209844167460000826070284416c006800c041305829806ee39008261105b80004c209844161e6
  | 7, 0, 4 => 0x1b00c04130384416e0001bb804130882d806720104cda1105b80ce40209844162170183ce4020984416e032f008266d0882dc065e0104c220b10b800300209844161e60000004130284416a0001a9404130882d800370104c220b0f300006020981c0a1165f0dc06020984416e3b0187004130882dc060209844b00b0a380000030981c22145
  | 7, 0, 5 => 0xc04130891442c00018082e1305829800030101c220b10b00c04c209844161470000006021384416a000180826117782d80602099b40e1105b80c041303844162170000ce4020882c42c030780826070882dc00032f008da1105b000065e0104416216748dc06020984416e000180826270882d800002d00c041303a80006020982c14146
  | 7, 0, 6 => 0xc04133482c14c000183c04130882d8000339008260708b00064030104c220b60000cbc020981c22c001b00c04130882d8000309844b00b0a3000e2030104c220b60000c042b0984416c000000c041122885406023a84c220b0a380ddc024b04c220b700060060209844a4c030105d84130882dc065e0104c220b0f38000602099b422456
  | 7, 0, 7 => 0x65e3684416a18018082611059e5c00000184c160a0a280c046b0981c220b70187004133684416e00019c8266d0882d8061c0104c220b10b80c1e1c0104c220b70000cbc133684416c035797804130882dc30030104c220b0a380006024c84c220b60000006020882c42a3701808261105851c00030104cda1105b00006020984416216
  | 7, 0, 8 => 0xc16806020984416e372d00c04130882dc0003010441621703000067509844161460187004130882c3ced001808261105851c005a018081c1105b00c04130882c42e070000c04960882c42c5a01808260e0882dc06720104c220b60380004130882c281e60000d84130882c28c0001b3c041105885800030104c220b1cb000061c0104416216
  | 7, 0, 9 => 0xce4020982c14c03011ad2c130882dc00032f008260b05300006020984416c060000c38133684416c002d0082611058798000301258260708b00d5e1c0104c220b70006006130882c28cbe2d00c04130882dc000209844161e84b0006e0309844161460000d5e020984416c000180826070880180003011ac261105b00006024f84c220b6
  | 7, 0, 10 => 0x1900c04133684416e003880c041105885800000104c0e0508a80000030104c8a0a50000c04130896016c0001808ba130882d806020b84c220b0a3801a003098441614600000061c0104c0ea000c0dc04130882d8000001808261100280ce4026104c220b70197804c20984416e000180822ef05885800000984416140f280006027904c220b6
  | 7, 0, 11 => 0x18082611058843ce0001b4c04130882d830030104c0e1105b8dc06020981c220b70c00ce4020984416e180197804130882dc000301194261105b168060209844161471b80ce4020984416e030104cd21105851c0000018080e2708a8dc065e0104c220b70000c046d0882c42d080c00c04130882dc00030104c0e2708b00006026104c22456
  | 7, 0, 12 => 0xc04133681c22c00018082607088858000307808260708b000061709844161466500c04130882c28e0001808260e0882d8001801808261122b00006024b04c160a6000d806020981c22c0001808ea130882d800720104c220b0f3000bc0209844161e60000c0411058843cc001b80c041308915800030104d121105b00c041336844161e7
  | 7, 0, 13 => 0x16806130882c28c000180826070887990a3701808261105b8dc061c0104c220b70000c26690882c28c0001809fa130882d8001801808261105b0000002098448a1e500008261105879f6c001b80c04130882d8000019008261105a80000030101c222150180984960984416e000000c040e0882d5a0032f008261105b800041303844161e6
  | 7, 0, 14 => 0x1d86006020984416e001b80826690882d80003011ac260708b001d2030104c220b60007004130882c3cc0339008261105851c00030104c220b50b00cbc0209844161470c00c04960984416e37018092c130882dc00000104c220b0f280c041303810220b70006004170984416c850c00c04130882dc30030e008261105b8017c030104c220b6
  | 7, 0, 15 => 0x6020582842a032f00826690882dc00030104c0c1105b0000602099b4160a60000c04130582842ce9018092c130882dc00030104c081105b0000602098448a1462d00c04130882d02e00012582611058799a0030e008261105b80cbc020b84c220b7000006e023484416a001b96804130882d806020981c220b0a380194030984416146
  | 7, 1, 0 => 0x1b80c042b0984416e000184c0e1105851800030104c160a0f300c380209844161470000ce4130882c28c000187004060882d800032f04c220b0a3000060209844167960000c04c20882c42c030e00826060882dc00032f008d21105b000060209844161462d00ce4020984416e00000602e130882d40000018080c1105a968065e0104c220b7
  | 7, 1, 1 => 0x6006020882c42c002d00c04130382d8003701808da1105b0600602099b4220b7000dc06020882c42c1801808261105885c00000184c22450a28dc0602099b4220b71b80c04130882c42e0001808261105c25800320104cda1105b00c04130882c287470187004170984416e0301258261105851c06026104c220b0f3800b4030104c22456
  | 7, 1, 2 => 0x2d00c04960984416e000180826780882da100339008261105b80000020882c421e50000c04130882e0ac0001bf804130882d80002099b4220b0f300004130882c421e60000006130882c28a37018082611058e5c06af01308261105b80c3802099a4220b70197804130882d30e030e31c04130882dc060235b08261105b80c04137c84416147
  | 7, 1, 3 => 0xc04130882d02c030104c220b109c1c00030984416143a300c04130882c28c970000d2c130882c28c032f00826070882dc001801808260708b0ecb4030104c220b70034006020882c42c033900827000882dc065e39008261105b8006e030104c0e1160032806020984416cd001808266d0882dc00030e04c220b0a334006020984416217
  | 7, 1, 4 => 0x413038443ca0001808220b109c1800032f008261122b00006020984416986
  | 8, 0, 0 => 0xc00c04130882d86e030104c220b60180984130882d800030104c160a50000c0413038454060209844161e60000c04110588540602099b4220b601808261105885806024b04c220b60187004130882d800030104c220b50000c041308915406020981c220b6019c804130882d8065e0104c220b6
  | 8, 0, 1 => 0x309844161452d00c04130882d80602099a4220b6018082e130882d8060209844161466800c04130882d8000209844161e5
  | 9, 0, 0 => 0x30104c220b5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff03ff9f7f8183003fc000001fe07fc00fffc00007f81ff003fff8180001f800c1
  | 0, 1 => 0xff03ff9f7ff103003fc0c1801ffc1f03f6d01ad9924fe94f0ffc000001fe000000
  | 0, 2 => 0xff0000007ff183003fff0018201f803ffffe307e07f8000306d80b587801ffffff
  | 0, 3 => 0x1df9ff8001ffffc000ffe7dfe07fc3c00fc01ffffff83003fc0ff801fffffc00
  | 0, 4 => 0xff0307807fff83307fc081801fe3e0c3fff0206007f81ff0f00073e07e01f9f3ff
  | 0, 5 => 0xff0306007f8183003ff8c1f8001f803c3ff03060000007cffffc0c1801fe07fc3c
  | 0, 6 => 0xffff07e07fffffcf803f00787ffc0000000fdf9ffffff83003fff81983ffc40c00
  | 0, 7 => 0xe0f9e000007c0f3fffff983fe0003fffffffe1e7f81ff0000003e07ffe060c00
  | 0, 8 => 0xff0307803680d6ffe4bf9499bfe3e0f010001f99f7f8183003ff8ff87ffe07fc3c
  | 0, 9 => 0xff03d61e000e000fffc0ffffffe0003c0ff02d61e00007ccf80000067dfe07fc00
  | 0, 10 => 0xffe307e1fff183f03fff00181fffe0fc1ffff07e1b680d60000003e07f6dfdacfd
  | 0, 11 => 0x19f7ff1fff03fc0eb801ffc003c0ffff07807fff6b0f0000ffe7cdbfb5bff
  | 0, 12 => 0xff0307807fff83f07ff8b587801f9f0ff00fd29e1fff197f0db4700001ffc7fc00
  | 0, 13 => 0x1cf81f00007c0fbfc0c1801ffc7ffc0ffe3ffff5b01ff0f3ff80000125fca400
  | 0, 14 => 0xfffc001fff81ffffffffc1ffe01c003c0001cd01e7f81ffccbfff3e07e00380000
  | 0, 15 => 0xff03fe1fff81fff03fff00001fffe0fc00003fe1e7f81ff0f8000007ff6c3dfc3f
  | 1, 0 => 0xfffc00007ff183c03ffffff800001f3ff00fc001e007e7c0fc0004a787ffc60fc0
  | 1, 1 => 0xb602d6003680d6c0003f00183ffffffffff0306005b7f6b0f3ff8c180125fca40c
  | 1, 2 => 0xffe307e0fff1d7fcbfc0ffe7dffc7fc3cff03ff9f00007c0f80003e079fff80000
  | 1, 3 => 0xff02d6005b0f6b0f000700003fffffcc100fc01e00001ffffbfc0f58780038003f
  | 1, 4 => 0xffe105e07fffeb0f3fc0b5879fe07fc3c00fd29e1db7f6b0f003f3e7fffff803ff
  | 1, 5 => 0xffe3fffe5b0f6b0fed80bf87dfe07ff00b6fed61e000000003fc0ffffffe060c00
  | 1, 6 => 0xffe3ff9f7ffe0030403f3e7ffffc65fc0fffffe000000680f2d80bf87f6c05ac3c
  | 1, 7 => 0x1ffe1fffffebff3ff881f81fff803c3b602d61e007e00ffffff00003fe060c00
  | 1, 8 => 0xff000000000e7c0f1b406b061fe07ffc349fd29e07ff1ebff24bf9498001f800cd
  | 1, 9 => 0xff1ffe1f807e00002d80bf8796dc5acfc6d01adf9fffe00ffc03f000000003fb3f
  | 1, 10 => 0x6d01ad99000000f0c03f00781ffc5ac00ffe307e07ffe00f03fffc1f81fffb5b32
  | 1, 11 => 0xffe00000007e00003fc0c1800da035b3fff03fe005b016b0fffc0ff801fe05ac30
  | 1, 12 => 0xfffed7fffffe7c003fc0ffe0001f8000000000060ffff97f0c038001800001f000
  | 1, 13 => 0x6d1dfd9ffff1fffcad80b5ffffffffffeffe3ffff7f8183c03fffebfe401fa53ff
  | 1, 14 => 0xb602fe00000000003fc0ffe00dbc20bc0001c2801ff81eb003ff8fff81ffff5fff
  | 1, 15 => 0x2801fff1ff003fc0ebe65fe075c000003fe00368ed6cfedbfb5fff6c380000
  | 2, 0 => 0xfffffff97ffe003340071401bfe075f32ff00f8005b7103f0000014001fe060f00
  | 2, 1 => 0xffff07ff800028035b407f664000000cdb6e2d7fe0000000fc000c1f81ffffff32
  | 2, 2 => 0xffffaf997f8e00003fc0ffe64dbc35bf26dfdadf9800e00fffffff5ffe0007affc
  | 2, 3 => 0x6d01fc00000e7c002d80f5ff801c003f20003ffe0000e00036dbf0000000060c00
  | 2, 4 => 0x1cf81fff81ff0fffffeb801ffffff3e0001280000007c0cbff8f5f81fffe0fcd
  | 2, 5 => 0xfffc001f800e0000ffff6b7fffe0000006d01fd9fffffffff003800001fe07ff32
  | 2, 6 => 0xe001fe7fffeb0000003e00000005000ff1ffe007ff000003ff8c1fffffc7affc
  | 2, 7 => 0x7fff83c01b406b7e7fe07ac00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f6ce7bf636183750fdb384547001c000fffce1157c49fc2071fc01ea981263081
  | 0, 1 => 0xffffffffe3f003d5019001aa98fc032012d24a59964db9ca0fffb38455fff9c22a
  | 0, 2 => 0xf890e00063f183f53ffffe5560ed80f7ec7e307ea1fb7fcaacd9231af981263dd5
  | 0, 3 => 0x381ff85580018f75400001aa9fdb7fdfdc7ff1ffffffff3ff8fdb38455fffff2ab
  | 0, 4 => 0x76007aa63698f7541d801ea9811e00aac6c006aa1fb673df8e073e0567279f22b
  | 0, 5 => 0xc7e307ea03b003d53ffbf9ffc02480202f893e04000000c004fdb39efc7c91cd7c
  | 0, 6 => 0xffffe7ff7ffe73dfb024c6103ffd9c22af89ff855fffff0aab1fcc7fabffd9cf7e
  | 0, 7 => 0x3f70ffaa9c06700a8e0038001f121cd54fffffffffc487000000006003ffdfcffe
  | 0, 8 => 0x3f6ce7bf169253ddb4b6d699a0ee03f55380ce01563698f7571f8c6503ffffffff
  | 0, 9 => 0xfedbe6fe1c0e700ab1b0c7bab81000d543f6ce7bf1c96708ab1ffc7ffe7ed9cf7e
  | 0, 10 => 0xc7e307ea63f98ff57ffff85558fe63fd5c7e707eb169250888e043e0026c918d7c
  | 0, 11 => 0x76c07bf7ff9fff57a20e81018fc00f54fffce7bf7ffe73df8000c7baa5ed94f7e
  | 0, 12 => 0xc7e307ea63f183f53dfa31ef9f13ff0ab01271941e3f18ff54f4f38455ffe7ffd5
  | 0, 13 => 0x381ce0151c06700ab020c01018fc63fd5ffefe7ff1b25ef7f71f800401a5b6b089
  | 0, 14 => 0xc7ec011560418f7571fbc1ffc0ec00f54381ce0157edbfeecffff3e4567039c02a
  | 0, 15 => 0xc0831840fc49ff754fdb384558fde0ffe00031eeafc4ffc2ac00001aa87cb9fd7f
  | 1, 0 => 0xc7ec011563f003d53fffffffe00003d55076c07bf1fbe7c8ac000c61020ec00f54
  | 1, 1 => 0x3648c6be169252cc8000000007ed9cf7ec09318409bb663dfb1f8c0501a5b6b4cd
  | 1, 2 => 0xc7e31feaf7f3d3fdbfff39efdfff7fffdffefe7ff1c0e7c0ace063e053fffff2ab
  | 1, 3 => 0xf890e0001f2e735f800406003f127f0813f7ce7bf000183753db2f1bf80018002a
  | 1, 4 => 0xc7e007aa7ffff3ffbfb639af9fd97cdfcc0931840fb6c635f0fdf3feff8fd80f7e
  | 1, 5 => 0xfffbfffe9b26635f8f9339afc7ed9cf7ef6dbdefee0498c204fdb39efdffdfc2aa
  | 1, 6 => 0xffece7bf7ffe708a81db07eff8fc63fd5fffce1151c0c700a0d9237afa7cb1cd7c
  | 1, 7 => 0x381ff855fffff3ffb1f801ea9fff9c22af6dbdefee0498f757fff3e4567ed9c22a
  | 1, 8 => 0xfed8e0141c0e7c0acb4929665f127f081c9b73941fbf5e3ff34b6d699a0490044c
  | 1, 9 => 0xf89ff8559fbe708a8f963fafbed978dfc2d24a5997ffe73df81db0045400003911
  | 1, 10 => 0x3d34e5990000000001db01efdffe1cf54fff3e7ea7ffe73dfb1fcc1fa9fff9cb3a
  | 1, 11 => 0xfff0e10060498c207fb6f9bf85a494b32f883e0401b24635f3ffffe557fb69cb32
  | 1, 12 => 0xfffce7bf7ffe7c8acfd839ea98120000000031840e3f38ff5f020c01007021f001
  | 1, 13 => 0x3d3cfd9dfffbfffdcd9231af9ffffcffefffffffffedbf2ecbffff9ffc0ede3fff
  | 1, 14 => 0x3810f8009c0870003ffcfffaa0ec00f5408143801f841e0203ff8f9fa9dfdf4ffe
  | 1, 15 => 0x1800fff9fca07b69e9765f127c08000031840969652ce8ddb31efc7cb9c02a
  | 2, 0 => 0xfffffffffffe719b840616013fb6fcbb2f890f80083b003d50404160038b460b90
  | 2, 1 => 0xffffe7ff00000c004f4d3f666000004443768c7be000000000000c1ba9fffffbbb
  | 2, 2 => 0xffffe5dd7c4e700abf69f97645ec94f762d24a5990006035fbdfbf1ffc00060dd4
  | 2, 3 => 0x3810f8009c0e7c0acd92f1bf80ec80f7600031eea800400020ddb3045400060080
  | 2, 4 => 0xc1815fc49fc207ffff8555ffffffff000318409c0a7c08fffcf9fa98fd60fdc
  | 2, 5 => 0xfffce11500020000bfff39efd810000002d24bd99ffffffffc1d800401fb69cb32
  | 2, 6 => 0x76807be7ffff0aa80000600210207001f89ff855fbf4608a31f8c1fa9fff7cffc
  | 2, 7 => 0x7ffff2ee8b49ef767f127c080
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 33 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 33 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 315 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 315 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 315 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 315 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 117
  | 5 => 998
  | 6 => 1981
  | 7 => 437
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x82258d3c8159907580ff232b80ee226f78402b1277dc1c3c721529fa714ab3117018a1b36a0af0066a015b2269ce4bdf69321aa468cb71cb6751136f66a4da15647d396760e52c7760bca05860717ae25b923130598647a8580283a15508083453de424250b7c2da4d8df8034d83da024a463cd0466870ca4516c354436df8d542cfaa184269013f3e5a60053e0a67cb3aaa28063a5a2fcc3a542dd7386d925935339b782d5257eb2ba98d6c2adbbf762636eeb323e507b5236e7ec61f67a48a1e489d4d1c77b5a01b0168181ae1f4291a47bd9e16b99702152343b51413e4ab11e266af10d3bd260ff92d45099a0073052ac45a0519364a0384b626033cfcaf
  | 4, 1 => 0xffd47e27fedf6901fe508047fe37c23afe1711bff8cc4dd0f7238351f5d348aaf5c247eef286096ef0457f1aee98190bee218499e8f6ee3ee4511edbe424e8a7e170ddf4e120e5badf5dd17ada784176d94eb6e6d81f7828d5737ba0d55aa346d087b42bceb757a3ceb6f294cdf23d65ca26d8bfc322ef74c257ff81be95ebb7be5f9f7ebb3c9649b93f5199b88ce469b4cc653ab2a86ab9b279899cadb0fc02ab45480aa89dcbc8a69b34159f35a66594f1aad091e67d8b919eab618adfa9f38ad25a838ab709fe89639cbb893a31d186b68c2e
  | 5, 0 => 0x10a5eeba105c26331045cb9e10332667101670cb0fcfc2bb0fb90a5e0f99d7b00f2e1f4e0eac3e2f0ea52e0d0e2caabe0d8db9000d51c2c30d16a7600c9eacee0c776f4e0bdfa3d20bb38be80b4ce30f0acb96920aa8b9fb09b3068008d8769f08d8015408beeedb0873633a08133fff07b4939607b27ea007376f0606c237f006bc112606afdace0638175f06278bf405bc299305aa64540564ce1c0515fe3f04e9895604c3cfaa043649af040dd83d040405ed03e12259038bc5380369b24f03573a10034f1258033cfcaf02b8873e0251165d0208c12901f688510160441301590f9700fdfc1200f814f700a3c9c5009f8413008cf76700541227002a5a39
  | 5, 1 => 0x23cc2d9d2368ec29232f4925230d21f122f9b61122c05eb221f7f31621928606218832a32154a44c208f382d203c63ec202872802016f6261f16380d1ee456661eca04c01ea757af1e0bf0701debf75d1dab422e1d91dfbd1d5288ab1c8854931c2b28101b7fd6151b4282631b28fcef1b052ae21ae126f51ac77f721a8fa5f41a2e259a19b971a219a9a165195ecc8b18d8e38a18d79031186c16d11863ef7c1822217f180a2b191808b74c17ed24a517cf3ab7178d95561764285e168dbc62166c588415cab54614fbaebd147ab2b013ff38a713eadcaf13ab3b0613a1f83913459e7e12fcbeaf12e7812412e0d6211251c35d11e06ad91133b43f10a60fa2
  | 5, 2 => 0x31dcb34b31caf46a31435d373126cafb30ddff3030c0881230a553cc3064a87e304176892fc1ad942f14041c2ef580582ebe94dd2ea0f0322e29117d2e1fe2e62df627c72d839c282d611b372d5257eb2d3282ae2cfe7fc42cd849ba2cb699672ca7ac082c2cabb82c123da02c0f60af2bc73ea82ba98d6c2ba486e32b9e9eb32b89aa1f2b7233852b5b0f3d2b1ba08c2afaef602a21c6862a03018f29e0a4ac295ac230294955d528f95d9b28f81fa828e7943d28e0206128bf11b62880a94d285a371027bf995227b9bfe127b4bf6627816389274df9b9274db7ae2744afa327353bac26b312772636eeb3261e908225fef66b252ff26325277dc324a8d9db
  | 5, 3 => 0x41d238bc4194ff274113ce6240c6090740abffa6403aa4c8403015f93f4a654e3f47ba243ef635d63ef6087f3e7e441f3e06496f3e04ab983db78b773dabbd553d941f613d88b0413d4fae3d3d4e10283d37e26b3d305f753bf38b553bb5d1ae3ba4db873b12b7d23af740333ae367bb3ada0c6e3ac415893ac350323abe217a3ab2464e3ab00bde3a8658bf3a82c7723a78543c3a7357f83a71816f3a63e40139fdeeba392d9ec038bc53ca38915fb6382407c5380eb5db38056c7d37bbec9637a3143c37731c143754b77a3709acd336573f5b365280ab3608384335d93f8534f234e534de02a3349643e534945c00333639bc32c08377328ff05a3254115d
  | 5, 4 => 0x5455f80f53df2c9253d592b8538fff6e53611e5151acec7451a243e1516cb70d515a0adf50cc7316506b50bf4f6731104f2c05084f10c9314f08ddcc4eda9d7f4ed383dc4ec2b80f4e6d6a054e4e989f4e2018804dfa1e074d7788824d6d1f134d2dcd814d030b484c139f714becacf24b96083c4b828eba4ad84c9c4a635bfd4a1f895549e4655449dfba91495b46cc491ca55947fb928047f7a80547c09d6a475d61fd471de4d846f1ee2c46c07aba46ba19ed467a3911466d415d46526cf84629060c461b9dbc457c3e2545772408452c19bd450e68294507ba3443fcd4d64393fe124344a080432b38284325aa3742eceb6d42e82fb342b9dd7442b80b71
  | 5, 5 => 0x648768c5645163e2643cee7c63d80ada63708b87636016776344e096633f943662fcc67f62e98d8862868bef627600846254c6aa623f718662152aca61cf5d8c60ed76385f9df0245f84236f5f461f075f4048c95f2b89015e959aa95e2e0e305e1fa4205e0bbb295dff4b715dcab9835db20b0f5daad2395da989fb5d7e4ab85d61e18c5d4762405cda879e5c6a0ad25c2aed675be893865aefa3915ab4d9845a9c10fc5a26e64e599be9b2595b8bde5934e5e158f770b158a222a75890df035859df62584037f257bbf91656f8fd81568402c25674c9ae55f31b8155b3f9ef557674a855755939554f6acd5529dbfd551419a654f4cade54b3d73f54791905
  | 5, 6 => 0x73fc0f2973927135738d6836737a7e42736aa8c1735ee3e1721929d6720d0341720c22d571c442fe71b66990717a67e771668bee7124900070f715c170e2022370d83250705f695e7004212d6fe1d10a6f9eec586f9e87496f98b3276f8910976f4268d16e82b16b6e08847a6dd0438d6d10c7aa6cf3b5bb6cc253c26c1039d26b76eb1b6b4174746b249c2e6b0e6d746aff70676af3a29d6af1cd336aabb75a6a82417869475d29692c34206914db6468dffaab68b693a368284212680641b767f28672679e09386747742d670857c6670771c36635fbe3660f5bc465f0785365eb407165e2c448659d83b4657c1b6f64ea128064d8ab6e649596556488b334
  | 5, 7 => 0x82087a6f81f6dd0981e313a281b8690e81b1045c819b923e813e571a81162d94810d05ce80e0b969809b275d8045662f803f6fff8001a2b47fb1aa7a7f8a257d7f5bfd677f3ee2277eb61d117ea593707e8c38287e5f90477e00e2077ddad2477db0e9cd7dafabda7d8d03ee7d50e6be7d1f09bd7d0642d27c5ccf197c54815c7b84004d7b5fd62b7b4024087ada8a687a846b1a7a3a6bed7a38d9cf79772173787ecf79785e46d87829c82677eefe7177b6111a77899161777f1efa770de2d676f70c6476de1a847616200175fba60575e1ee2e75a5a1ef7593cb597578e8cf7569191b75611ce6755316077543d31f753429097511576374c7e55374c4c196
  | 5, 8 => 0x912d13cf907357509018b39e8fc983118f2fe06e8f09194e8ee5c27a8eaa40c08ea285ed8e80d1f18e6344938db3136f8db2f7f18d74f4d58d5751e08d39cd988cce4a8c8c4efcb68c41bbe98b407e038b0a0cdd8aec16828acfdfff8a4a082e89f632d9898b05418980f73e897ad4f988db9cda88d44a4488c0f0ca887f5fa9887adc3388761db8884b20b2881495bc879c11598790539787797da98714730c86efc64b86d50a8b86b49058869c5f278699511685851780854eebce8547d22b84ec8bb384d5331384be917984a4b359848dcd2d844ebc3383a7eb058379538c83631977834a411d832548c7829cf62f8287edc0825872a98246c1768209775e
  | 5, 9 => 0x9f70643e9f651ee69f5252279e5a67a59e116a659dc496719db545289d67e0829cd919da9cace4569c86de229c82fce29c78908d9c5b8cba9c3594269bb367c89b89b5519b71a61f9b44aa669b33e49a9ad31bea9ac971ba9a4474649a3792399a238dcf99b3e2859988d0c0990d72e09903374698b3bfd5989ce8d79838f87b98221a07980b18069803db6897c9441797b67533970ad9bd96badd5f965e3ef0965567a7957eaa3495635dac9550fcaf954ed81b95077ab294f53979948316f69443876c943bae239418ecc593cd846d93b0282f9327d44c93048f719274a7e992634987924c7a0b922f941691e7eba791bd781d91a2547491a02b7491980e05
  | 5, 10 => 0xb2b747c2b261162db260dc62b221e15cb1ec4696b03f41c7af59145daf371a70af01e6efaeb09810ae8e567cae77ecacae01c43fadc41bfead861d21acc81938acb77915acab8d40ac898cc4ac3c1b35abea8af4ab87eba6ab7a7998ab593fbeab467628ab3c33a2ab1a040aaa73c360a9e72701a9840ffca9771fc3a96d24f2a9495aa1a8ee4258a8e14501a8a78edba8509d18a7fa5f31a7b37c11a7aae63fa711283da6d3b7ada69b3415a6922cf0a690455ca63a8704a615d5bea606276aa5a7d2b1a57f034aa55e3c6ba4b9c36aa4b4d209a49f7f46a48506e9a46caaa5a46c4adba4599ddaa4249164a3a1ffa5a2c62570a2972d58a1a4c9c0a14070ab
  | 5, 11 => 0xc40533fec3ff8fd5c3c26647c3a697c8c36bcc95c34ce748c2e94eaec2b95f1dc2b2904cc26a5805c25c697fc21d630ec2130f4ec207c6acc1b4cc52c1aa80adc1a440e7c0f67bc2bfb61603bfa4d19cbf8a8d30bf55ea1abee66742bec35afdbeac8efabe639f5abe62143dbdd79aa8bd8b7666bcaa5af1bca3964bbc284803bb60da02bb4cfc9ebb2f5253baf6ae0fbaed8815ba8b7ed1ba65393bb9fe6770b9d270c4b8b52566b8359f63b7ff5da7b7f4d21bb7a12bb7b78a7be3b78a5011b73e1821b70df7dbb6c38a75b6b4bc77b686e9beb67ce724b670d7e1b66e0a13b615cde7b60ad86ab5c5d5adb515ce8fb459d828b41bdfa3b33998dfb3160808
  | 5, 12 => 0xd201ca2dd1da9cedd19247afd1476a39d13e3051d1250926cfd6fba7cfd3c92fcfc3c910cf8c0055cf5b183ecf13709acef798fbced26344cead46cace52c4face41528dce39eca0ce2afeb0cdfcc61fcdf71ee9cde74eaccdd7bbaccd735715cd439f59cd39c9f0cd159834cd0e0596cccec8b4ccbc1f61cc9550efcc912221cc795ddacc334f23cbd7abfbcba4501ecb99ef1acb8cd682cb582841cb4c77aeca3a522cca26aae2ca21e300c9847391c9395c04c92e3b22c8cdbb75c8b85ff7c88fbc94c85b6616c85b0dd4c7a75927c7475764c72ddfacc6d4ae5bc6d0b608c68fc8ecc6726352c5fb2c88c5eff00ac59f108dc58fbe82c4cc9c6ac455e448
  | 5, 13 => 0xe2f7bd7ee2a130b4e2392db6e18e5259e12bff39e115f701e1134f68e11030e3e0c038a9e07247aee05b7550e05a3cc6e005da25dfd1e149dfc7c81cdf5666f7df41f4badef1fc80def088b3de65012bddd3f074dd8aea58dcc9781cdca88830dabf65f0da84cdffda733140da6754e8da5c3dc9da3ca3b2da067800d9ff5e5dd9c0b8f7d9b7e5b2d98b35c7d968ac50d9652b0ad9258961d8fb9e0ad894d366d7cc11b8d75c8801d728fef8d70c8fc7d7068dd2d6fe4232d6e13e5fd6dd7474d6ae693bd61b302dd60c5ae7d5c06919d5737ba0d5661b9dd541b7a3d3a11e7cd33acc35d32203add30a77a0d2c30aeed249bf59d23642fed236070bd21dc8ad
  | 5, 14 => 0xf30369f1f2d50786f2850f4cf283d159f27cdb11f2529815f1fcd9bdf1f4985ef1d1cca8f1bd4333f193a980f1600116f1529103f13a6e1cf10298c9f0a52428f07dbd2ef05b619df05b22ecf032f585f02e9d94f0150e22ef36b312eecc2e6cee73abf6ee2aa757ee28a100edd6ba0dedd0c650eda7ca3ded7f59c9ed752170ed6b4c07eceef9a1ece68e07ecc1a277ebdb1d5aeb9264c1eaf11d9feac056ccea94eca2ea902df2ea6570dbea4057fee9fdd3ade9140821e8d20947e8af37a1e843cbaee8330960e6fe30bee6a87266e63c0f7ae5c3bbd9e5aa777ae576353ee4e9c926e4b4aea0e476128ee46cd8a6e373f3fde35095f4e33c6787e307186a
  | 5, 15 => 0xffeda653ffecdcf4ffde325cffcf8b1bff7e4ddeff231b08fedb95edfea5ccc8fea3bdfdfd6f0053fc393fc7fc313992fb95b060fb46d582faf422eefa72eac9fa2a317af94c1570f8e55a9cf80f554ef80a3eb5f7807d27f6f65b19f6ead286f68eb916f68d1205f66901b4f60f0cd3f5a9ce4af4b4e39cf4ac03b5f4686179f45aa78ef441f7bdf412efd1f40edca8f343965ef333b5c6
  | 6, 0 => 0x9812c10097b6625090f691808ff825308beeedb08a949e4087b0db0086945a307f5eb1507c8e67707c8b25707c0faa8076c23dd0728aace06d80d0806c052ef068518690663b0240654425d0642b82606289bd10618b573060ad7ae05cd745405c0402305bfe30f05a604170578eca7057047e9056afecc054512df052483310517f4bd04ef4e1e04c01d73046c5910044f36280447ab2c043c24ca042f0bce03b8f40f035f4dfa033d4e8d033350e502eea69002be43e202b3f8ad0292e66d027e1df802705c5a025dc5c7019d2ee6015456e800f7b9a500b2a159005db6160050d134002db3bc002ac174002a5a39001d64ce00123c0f0000d8fa0000846c
  | 6, 1 => 0x1319fc1a12ffbc4a12f3b78a12c5061812b9fd4d12a81bdc129dfe451288ee2a12564ce21201859111f3001b11c4ce1b117fcf9b10f9aea210e9d43d10e6f4cf10e5398910d02a87107734ac1070a54c105d547310273c721008f6b60fa39d7f0f99d7b00f67519f0f666dd70f4bd7500edcab7f0eb7d8420ddb4a700dc639c10dc07dda0d7cdf9a0d6be9a80d59fc0a0cf0ecb80cc8b49f0c7e7de50c3ac9150c14f5d50c0c30e30bf46c9c0bf2d4d40b9dbf440b768e190b04c0d00afd82840af6a9760aea6c850ae321810addd8b70ac11fb80a7a0e600a71277e0a62d5c60a6110d40a60b3610a2eeead0a09a33009e2bbbd09c78f6009c16d9609c00d9a
  | 6, 2 => 0x1bd0cad71b716d8c1b6fba831b4ac88a1b2ce8521af96f9c1ae9aed11ae49aed1ab175cf1a525d171a0e1e011a017b3719fc3f5919f7eb2f197de8f81966642e1949af15193c0e4419142d2018fc1ca918ec160a18e7cd6b18aef6d2189da5cf189c4a841867c24b1813da52180e40ae17e28e2a17c271a2174f57d617273acf17260a01171bb45e16f24c1216dbe4e816ace8fd167f9671166a1b46161d4ee516145c7415fd83de15fcbe8715acc64d157a04071578c5de154541ff152a45d1151f252715006b8014e3a3de14e17f6b14a74cdf1495c97614731b461463a74f144dd2371437dad4143499381424f735141bd5751406f3c5137692ce1337f341
  | 6, 3 => 0x2404385c23d2dba623941154236f8275235ed6af2356c57f2346e1472342beb622f9b61122f7a82222f10c1322de71be22dbf21d22d6efac22b7764922888f8c2257532d2243e26921f76a5921ed36e921a8620b218f5499214bc1e12115b8de2104986a21011c2e20ce0f8220a4e1b02075e4d520724f5a2067d9ec205f4d0c20462c591fbc84251f9db1c61f8726571f86e7691f55dfec1f3338981f16380d1ec3870c1e8bef141e69702e1e50a10f1e33f1491e2ba0b81e2551cb1e069e721dedd7871dc1954c1d917e1b1d8a038e1d6c0d851d11a3431d054f551cf16bfb1ceeb5ef1ca642361c9ff0f71c6200b61c57d3141c37d7fb1c27b8bd1c245547
  | 6, 4 => 0x2d49553e2d20a0642ce584b82cde55712ccea50d2cac5b972c9a21ca2c4f21532c3561912c2cabb82be4164f2ba3d6cf2b55bb882b25634e2b0f472d2b00d0ed2a7c4cb82a51d5e52a4be9df2a28b71e2a143dd429da46e329d8eb9829d57b0529c3318f29bbdef929a354c3295db26d29215307291f354b2901e57728a8ac5c289e87ba2877e84c28526206282de87027d75b0027bebc3027b9bfe127b3f4b827a809952780e5cb276808e8274801af27187daf26d4a99926cf288c262f66e0262e661625c401ca25b71e3c258c480e258255562554d964254f218d2547a61524c6014e249b183d2460e841245240ba243c5d7924298d69241cb7b224159d24
  | 6, 5 => 0x3497bce434868e873482e162347522d434637c9f340a509433e7d27a33be143a339fd5cb3343e39a33318efb32fcf47f32fc546632f3a6de32d3405c32a50cd23289e9293287c0293263a5c8325ff7083241397e31faa9a731f5e56f31d5e0433182cd6d3152f94b3139c50d31255c9e3100485330f1e3fb30e4b5d730db0fd830b117c630adda62308f182f3018df953005b71f2fd51f962facb0e42fa473fc2f9634912f541d1e2f2115aa2efbc28d2ef2fc642ed06dfa2ec602422eb96d9d2eb518e42e9aa8242e9a8ca62e81b44c2e71161b2e307bf72e2fcfe22e2c4abc2e1718722e0b8d202e0794482db55c1f2da5b6192da2906d2d8b7e212d56fdb3
  | 6, 6 => 0x3cf96d553cc890ac3cb1320b3c94afaa3c7273ec3c714a063c6008eb3c3888bb3c27e7bf3bf165523b49ff043b0b22843af8800d3abe217a3ab073193aa316733a5bd65f3a4233ae3a3a6fc13a3a53b33a33b4c03a01d00539ab2092398e074e39589ce038e9325f38e4aaa938d6d8eb38d448ec38c0c70e38bd86df38b94b3a37d3d8fe379c315d378ab61237892bca3783a576376c07f43758a0b837578c1837540943373e915936faa6cf3691b31d3673b32436663ee936574049365280ab364af2613623390135f5a7f4359c7ee435662e7d352f2a30352342d8351585553513018234fa32fb34eccfe034e36e3934b5192234b1055a34b0cb8f3498462a
  | 6, 7 => 0x452bf8d544ffc00544b9308244b54cac4489945a44686d624426b100441fe1cb43dfabe243951abd432b382842f73de342f19a6e42e8a1c5428d035441fb1dfc41ea7b7641d9e42241d8989441d7ccde41cb779e41ae5c7341a966674188c1e541790f1f4169a659411f0aa040fccd7540d2d5a540c8b4c140b2036a40a33cfc409afff04061416d3ff7a8783fd9bb9f3fd137863fb4d4913f7076a03f6e5bb03f4a3df73f40ca6a3f3e42403f1826db3f084f663ef8ff1a3eef0ece3edcfdfe3eaa30213e9cd9dd3e8876823e85f6523e7d13513e5b67f63e4f75373e0d4ad33df8dc6a3db78b773daaf50d3d8ece203d867f143d5453633d305f753d0117cb
  | 6, 8 => 0x4c079e4e4bed142d4bdfb7874bd22be64bc1edc04bb056664b9420f54b64397b4b621eb54b5b58154b0b41fd4ad7f59e4ac220864a95f1cc4a9023c44a79475e4a50bf614a4e74df4a3e3c624a294f244a28113149d5d70d49a52f42498f2390498510814961830b492a0d3f4920a53548ff6b5b48fce79948efa41d48b79b02489b10c6488542c24875d3e0484ddcdf47f5801447dfadaf47ab30fb4786c8a64782c8ca4779c1a5473cff1747265e484701690546f7e27b46f2fd0b46ec485246a7f74a469194cd466d2e50466697ff465fe3ec463eadf046261df445bdca2545b9be5a4580ef2f457eb7a6456d0ba045665d14454c0a15454a356f4535ec66
  | 6, 9 => 0x534617a15334a877532e7696532d61ca531539a852d5617a522a38b6520444a35200147151b4791d51aefe8d518b59705181ed3f5171b7b9512422d951165cb350ff824c50c9518450b0460f505e32f45040a91250321f92501eaf25500b3c2b4fe384424fc88c7e4faf070a4fabd24a4f9374f64f887b6f4f6731104f1921214ee958f44edb48364eb239ba4e9ea6914e7adee24e5cd91a4de114844dd79d914d9f0dca4d89c0dc4d8640f64d5f819f4d2fc3374d23afea4d0a25b34d08c7c24cf14d594cedcc664ce3515e4cceb44f4ca2250e4c9f68ef4c8ec1674c7936224c71d22d4c6898454c67d2ee4c66e3a84c5fb0ae4c2ed2744c17dab44c139f71
  | 6, 10 => 0x5a52c6e95a4a0be55a3d037f5a30115a5a1cc70359f696eb59c88d0c59b5fc7e59a371cb596861d9595e5af258fe586858e6f25c58d652b458c905b058c2679458c15e0c58b1525d58af978458a222a7586544815861853858529ef3580fb53357eef64457c0103057b5278d57b46a9a57a41dad57a2a2bc579d4727579c512c579754e857647bd956fd629c56cb950156bd89a056b8fc2f56ad6a62569da964569c8b905684d0bf564c935655fd634455e50f0855a81a555582605355416cdd5515772154f1fce754ede40754ea5b3954e24da654d1bbd154cfc16d54c4ef5e5487e91c544d4f7b541ed8c053fd9cbd53bd633d538c6ae15389b1ec5382dcac
  | 6, 11 => 0x6420fcd363fc720b6352a3c062f7203662e888ed62d40d9262c36fa262b6f1306294660f62446dd5623763e462164d6d619d293b61534b90612db62360c0382e609daab8609a907560627d45603fd9006025fa086011f9b35fe1a4ac5fdbe46d5fd924e85f9423af5f60a3c25f25078f5f12d6095ef024185edbaede5e97d1415e6050fe5e2e0e305dcf5ff05d7f67b65d7e29c35d4222545d3e4bb25d2650f05d0a1a1c5d0363f15cfe4b205cf6ce0f5ce473a75c865a945c56672d5c4f4d8a5c34cd135c2e13b05c07d4df5bfdf6d95bb39c3c5b4f406c5b0f668c5ae5fc255ae5dcc15ae4feb15ab570fb5aa3dacd5a87ab0d5a80ceeb5a8009945a6ef1c6
  | 6, 12 => 0x6bab92da6b7ed6de6b6e814a6b1cb35a6b18b12e6b17bd386ad88ac66a75fe226a694e416a4e82cf6a3262896a2bc2e76a12f3c869edf37169ec389869e7a48469e3119969c608fb6972d9fb69478eab693f614869375359691c4e0068dd3e2768b1fc6168b108a868adf97d688f5855688d45ed684ee990684073cb682835df67ea0b7667dcaf5867775da16764071666ef3b0b66da9e3a66d7558c66bd75ec66bb1336669f7d9c6686a542666183d7661d0b9265fb51eb65e0e92a65b193486594f8d265868292656abff26568c27d655e10cb6501036f64ecbd9864eab29964cff18e64c7715e64bfffb664b538e364a4ca4664a41e316464de7f6432baff
  | 6, 13 => 0x74a13adf747db293743e165d73eb4b3a73c8a1b273a7b60873810ee9737c129a73764771736c0bfb734be359731dd7b3731d9bc07304ff5972f94ceb7231c7707225db9b71e4d2ad71b669907172420371630ac6713d10907130a46c712a8d6570e5b83f70e1439270e0ba2c70dd6c9770b681fd70adf1da7042acf3700d93e16ffb054f6fe9a6886fd0091f6f92c96d6f89a1c16f367d346f20099f6f0dd68d6f0c402c6f0868366efe5e576eca9dac6ec079dc6e9a9d966e708f1a6e5dbf0a6e48274d6e312aad6dfd2ce96df59a4b6dccef076db314ae6dae51176da3b4166d6ab4c46d58f2016d3f55556d065b786cbf40b06ca34cf36c84ff456c12b7dc
  | 6, 14 => 0x7cad49567cab4ef27c89fc9b7c8480f57c7b8a2f7c736a7f7c6365397c1d87db7bd1b70d7ba6354e7b848e5b7b6c62b47b563d147b4ee99d7b4024087b29f5077b17bfe17b0042dd7af0c72d7aeca21a7ad3bdc97ac6224a7abf87967a776b9d7a72ca7c7a6c2fa37a61aa097a3f244b7a3db0e879f82a8c79d9cce879c9e70179921ad9798ca74e7977ada1796a729a792fe1c6790be50578f1ea3878eeb37d78b3a66d78a0a82a7824af4278147fc57811740c77e0dc8977d957d077b5d47477145f5a770f4e3f76fde26376e9837376a7fdce767716f77617c20e75efb07475d4341275a40bc0757e31b2753b0f24752a849575294717751eb6f174f479e9
  | 6, 15 => 0x8559de4085505a07852f202d852688098508766b84c5da1d84992ba48485e9b5848319c7845b88b283df523383b67d78839f2b3c833d4ca783311a81832851d28320c26b8313b73e82dce69482b2d6b1829619e282941f7e8261afec825e80c88243af018227ff8681e58bba81c2b0bc81b3d79c81b0a40181788a91814d6486811c8b778118530b80fd68ae80ddd3b380af5cd180abcf9980731e488070fc6a8048e14080451a898033d1dc8025cf587f2d989a7f162ddf7f0f2a6c7ef39ffb7ecb07137eb4797a7eab3e337ea9835a7ea593707e9593157e8bc9fc7e667ce37e6481407e006d167df394e07db5bc987da39ca67d901ce57d674b5a7d2e058d
  | 6, 16 => 0x908c962d902dcbfa902695cb90090fc88f8ba20a8f5b40ab8f33c2bf8f123c0c8ef56faa8ee03dba8e91f7428e878f0f8e6481688e4f560d8e4314e28d9c36db8d05ac678cabab228c5695ee8c4efcb68c4761988c44f81c8c305f5e8c2394268bf7695e8b967e3e8b703d3f8b2aefdc8b0c90b08b0a0cdd8ada79948a6c82da8a4e29868a31b18c8a2352358a1dbaaf8a1b71f68a162a8289fc36f689c874a889360db7891a9e158919d9c18915e1088913063088ffc9fb88c9cc3288625c36883f882087c94b2f8772b6c78765ed6c8736dd57871dd8fc86ee49ea86ed849386be98d286b042d186a160688698f39a86981ddb863101f48584f3e8855da743
  | 6, 17 => 0x971ce011970c960a96ba7eb896b4274f96a08266969ae38d969a4857968d9872965567a796334bec960b80a895f1e76695d4f21195bfd2c3959e892d9593986a9578d28c956781fb9537d5c59530690a95298c7294c2b52494c1be1494b3aab194b0204494580ad794305a06940192f093bc9c3b9387205f936ca4019360880693491b5f9348193993173b5d9306114b930355a692ed4ba092e46e7292dc2d1392c354b992b4184b92a4d7e8927b3e3592685561924c4cbb923bd706923a25b8922f94169227074a9223d5e3922202d191ee814d91ea2d7e91e870ad91c980f691c3320991a0bc9e918cb8dd91801cde914341e891223d35911a8a3a90f51d3a
  | 6, 18 => 0xa0d53b08a0a4a05fa0990c23a096d74ea08e387ca07c35afa0741dcba05eb50b9ff071979fee74229fed01919f9862ed9f8f81d09f7c1bdc9f79acb89f66b86a9f4d23039f12f8d89f1172df9f0cddc49f098a4b9ee863539eb86ca49dcd98c69d7cd1db9d5a4f729d59bf379d4bf3ff9d3ca2d59d340a729ce1902a9c7a78cf9c4c4a2b9c2e52649c2602879bd872909bb4ab1b9bafa85c9b5c9c6e9b383dea9b11c62f9abc05fe9aaf928f9a7b68d69a567ad59a3f46db99c05aac993bdbfd9934b364992ad46198f1d36a98e3998d98bc47b198aff4a398a5a4179878d25b983789b1982aeafe97d2673b97a18fab978fcbc19752602697509669974979bd
  | 6, 19 => 0xa7b112ffa7a9cca5a7a3a5dba78f0814a7119325a6f4b12fa6c1d13ba6bb0535a6b6bb62a6b50909a69f33f1a677c3b4a6662d86a63e9811a63a8704a5ec9609a5d19baca5d11e0ba5b4c229a5a3f32ea59d6edda57d1fdca562fc09a55e3c6ba53e18ada51dde64a50886fea4ce50bca4c8b70ea4a94515a4a17999a471ea3da46ad70ea44ef804a44d0fd9a44883daa4249164a3f88ba0a3cd4050a3b7df49a3ae418da3817cdaa34fdd95a338ab12a3383f36a3368cc4a326ce92a27861ada26f1797a25fa3a0a25ede49a23f864ca2390c89a2117339a20ee60fa2003086a1c93741a1a761c1a1a57486a15198b3a144b377a13215ffa1295e5fa0d7fc9b
  | 6, 20 => 0xb143bae8b13a7099b12d6053b12d12abb129d22db0d6726db0c3d634b084cadfb0717212b066581eb006cc9eaff50db8afaef8bcaf803354af4e0784af19960baebc3a59aeb972efaeaf0df4ae8e567cae85c25bae06c08eadf88df8ade2fa2fadbba341adb5d25ead99ae17ad8641a3ad832daead6508b7acba9654ac6dc52bac6d0390ac63fec3abd44c6cabcfd18eab95585aab728618ab40601fab303c00aacb8ff0aa9dcc29aa9aa165aa24ccbdaa226dcaa9f060e9a9e72701a9c1193fa99b710ca985995fa9226f5aa8fc8faca87d017ca84ee598a81f03bba818b9e6a802226fa7f71fcca7f06669a7e69052a7e004aca7ca2798a7b89cd3a7b6aa4f
  | 6, 21 => 0xb91f48aab8e666bcb8752a0bb803f3d9b7ff5da7b7ebe12fb7b3b732b7b31f99b7ae5bedb7818fa0b77afbd4b74dab72b72c53d7b70df7dbb7065085b6da0ff1b6cf437bb6ce7e24b6c3425fb6bbcb3fb6ae09a1b69f9d1db67e85eab67ce724b65e91e5b617019cb60a4000b5f80412b5affb01b545393bb53566ecb5352cb4b5213178b509e164b504667db4830305b4704c36b461dc1db456dbe7b41bdfa3b3ebbbb7b3af6ee0b3848d44b381053cb3771debb36b98bbb34153fdb3395812b331484eb31a485ab2e59a62b2c7ff8eb2b60719b2b1ba1eb260dc62b25bb59cb207fa7fb202e6e6b1f8dcaab1f45d85b1d1db1cb19b561fb194ffe4b157e592
  | 6, 22 => 0xc01c7639c0067883bff04eb2bfcbeb1bbf8eec64bf6a08c1bf55ea1abf1b01a9bf0b9b5abee8cf14bec30c54beb7bba7bea0830dbe94372fbe79597ebe24dce1be074fe5bdff1addbdc4202ebdbe2cbebdb6cc26bda72566bd983225bd965deebd71fe8abd629839bd3d2f9abd3202dcbcece01ebccee9c3bc9688f7bc7db09dbc7024fabc676acabc53237bbc4daddcbc2ad8debc0693bebc009bd6bb7fb67bbb7d8dedbb551c26bb4bf47abb0f72afbb02a347baf8cfedbaee2e2ebaa62ab4ba91efa4ba13798bba0b219bb9f37d66b9e3b15eb9d4f5e9b9cddc46b9c3fe32b9bf24e6b9b88c03b9b34a3fb99cf09cb99bdf84b9968efbb98e8086b982c026
  | 6, 23 => 0xc9061393c8fe3146c8f05846c8ed28f2c8baece1c86da1abc845fac1c83c42f8c803a936c7c08a2bc7bd3932c79aa72cc76d40f8c757a961c71c8981c6e9ec34c61e1820c6178718c6027b62c5820377c57b2755c57ad8abc5375be9c524a216c50f97f7c4f2347fc4ba6a74c4b76331c4abb28fc475f926c4679a75c455e448c451ebc4c451e493c41e0c58c3e14ac6c3d0ab1ec3cea4e9c378272dc36bcc95c330fe99c2e94eaec2e817d0c2d1a0f8c2c539c5c2779b01c251d361c232085ac1e81418c1affff0c1a38aa1c1a21ea2c1a0df75c1835c6fc13b0927c11dcf80c10578c8c0cdf160c0bbab6cc0baba4dc0b5dda2c08a78d1c06f7163c056389c
  | 6, 24 => 0xcfa6f5fecfa38227cf6c4c43cf6bbfd2cf617df5cf5373e9cf371ce3cf07779bceed20aaceeaf506ceddbc7cce9f394dce900a5ece8acc57ce5cfd57ce52c4face41bb0bce39eca0ce32d042ce1e91c9ce0cd204ce03a998cda4c8dccd4d9a72cd39c9f0ccf6f564ccf6b593ccf00397cc98b1d2cc912221cc8472d3cc75139ecc6e2252cc6047d2cc59c83acc3c7f4ecbc372bdcb975ab3cb90755ccb795abacb739af6cb63b748cb27f900cafd1207caefeb53caea9644cad88098caa7c88dca5afc2cca4256e5ca3a6bceca30ea8ac9ea7394c9e0f250c9c7b516c9b67325c9b5e799c98c361dc982ef46c965ef5fc942eeb4c941cbc5c91a9387c90664d4
  | 6, 25 => 0xd87e4608d8534a6bd829a178d80a6b6cd7fce579d7d9ff22d7d1a5a4d7d09b3dd7c9f8c1d7b9bc17d7b7651fd79472c6d70d1046d6950074d6614fe0d645c018d5e24e13d5d7a2ced57dd89ad55cb1a2d4f07d9cd4affca1d4698a68d44fe58dd44f654cd431abc3d4268c8ad41dce71d3e33b88d3e1e03dd3c7c128d3c573c8d3b08606d3afd9f1d377850fd3284025d3229a7cd2e37ddad2d2a11ad2ccdcd4d25e5f80d1cf2b62d125a026d11a8567d0e4eef8d0cdffdfd0cc169ed09b624ed07ba496d05e7cabd04335e9d0331386d02401b1d0234ea9d0233c5ad0087832cffb98d1cfdb01bccfd539aecfd34420cfd2ad51cfcbf3eecfc4bc01cfaf914d
  | 6, 26 => 0xe0ea08dee0e589d6e0c63a42e05b7550e059f5b9e01a5d90e0120207dff71dbcdfdd9d34dfc23dbddfb1d0b9df6f2322df66f12adf3178fbdeb9f9ffdeaad6d8de95aa1ade93520ade7b2aa2de6f5347de666465de58d030de3b8428de1f7720de17f42ade1698dfdde67a18ddc6a0a5dd53e30ddd3f92bedd3053eadd10ba39dce48feedcd8aac7dcc3a4f2dcc2df9bdcb37b25dc72e761dc4bd9bbdc121738dbe010a9dbcafc70dbaae4e7db99db03db71ee7edb5aecaddb59c1c8db591624db32cb6bdb1d9364db13ea21db07ec4bdb04c413dae5836fda7a3d0ada246ceed9bb20d2d9a3e87fd998bfc3d978f46bd9652b0ad9258961d908a030d8d3f1ef
  | 6, 27 => 0xe8bf70b9e8af1290e88eeaf7e83b2f9ee805798de7bfa2fae7a1aea2e76c1e4be73a01ade7033271e6f83f13e6f376d0e6de4c6ee6a1530fe67ee6c5e67e58b7e66fe3d7e65eb8bde64c824ee61b09ffe619d1ece5c07ab4e5aca96ce5a71b7be567d70be50174b2e4fe2eb6e4f282f6e4ed271ae4e4698be4d5abeee4c86da3e484276be47e9a6ae4704c9ee412ccdde40a1b75e3ed587ce3d48022e3aeda62e3a44e27e3a17229e39fa026e36eb5c0e349d21de330a9abe32781ffe2edd61be2e4bddbe2d45d72e2c67b84e27e9813e26c3903e269044ae22fdb2ee21de81ce21a3f52e20eb7c4e1e22b3fe1cf0aebe1ad9dbce1a48a4fe122397de0f83345
  | 6, 28 => 0xef1032abef08b4aaeedc8d8cee9983a6ee9510b5ee73abf6ee6e1e36ee60dec9ee573519ee54b3c8ee3af611ee259996ee1c9916edb6f9f3edb53f1aed7a9ed4ed4eb84ced4391caed3243dded2257f0ed1de3ffed079d84ecfb3426ece2f8ceecdbb08decd230a5ecb15418ec978dc1ec92cc0aec73071aec6a236fec600eefec5186abec4327faec16e3e1ec1085feebd4ade8ebc152bdeba9b53beb959488eb95395feb610e02eb51d489eb4987d9eb385416eb2027c2eb0c8c1eeadbca4aeacf307deaad2e7dea7abf5de9eefb46e9df7989e9ca96f4e9b5a24ce9b3e61fe9a5969de9a3dbc4e99d8a4ce99cf978e99bd8aae98feb7fe91d7441e90e46b8
  | 6, 29 => 0xf73d0b7af7395226f7071100f6dc3d9df6c3666cf68de2a9f68c4563f68b08ddf67ac6d2f65e095df63ad66df6056820f5e8ac2cf5e713aef5aed30ef58854ecf563c5d3f53d8cc4f51082ecf4a9b6e1f4867331f4823c03f449afd7f43243c9f42e44f7f414322bf4103972f40871cbf4073968f3f8ccd4f3bc1a1cf38b728bf35c08a9f3515acdf2cb78d8f2c3a399f2bac098f2b703e8f2b40e1df2775bc2f230784ef21f72fef20fcc9df20678bbf200eacaf1e8a254f1aee8c2f142999bf133bb46f1190b1df1063df3f0fb9201f0d009e3f0cbe5cbf099be39f05d80aff054e802f015dc6bf009246eefe6e41defcacb4eefbb1891ef6314f9ef362d54
  | 6, 30 => 0xffff9b07ffe3fa89ffde325cffbd0d8eff95499cff8ee1d6ff52034aff0e6f6bff0738d5fef39b07fef1e02efedc9b13fedab076fed8b612feb6f4a5fea7ed1bfe930854fe8a5247fe66fc6bfe65df6dfe4d3641fd90d7d0fd2eac1efcf3f22cfce8d9b7fc28aad7fc0b2293fbd848e7fbc91f57fb9b8740fb6a01fafb5d9281faeee004fae231f1fadbe8c4fad037dffac7ed85fa706788fa6fa231fa6a6548fa1fa9f7f9fa532cf9f0ab88f9d2e8e6f99168d0f98d6586f9797632f93d6d4cf9386295f881c38ef8584b56f843de63f840ce7bf8055e75f7dfc4a2f7d0dc11f7c9302cf7af5776f77033caf763577ef757ab13
  | 7, 0 => 0x2649ec73264668cd258c480e24daf21d249ff5e022f9b61122f48f8c22474c8e2200a8ef21c99be521a8620b202fbf561f7d4f3f1f16380d1ea802361e50a10f1e3bac671e2ba0b81e29e5df1c27b8bd1b8aa26a1b0173181a79258e19ef57cd19d6483219b88af7199f5f93184e1a8e1701e54116eb4bab162a946a1600da7614e17f6b1463a74f13f52d3d13d00c0b13195c25129dfe450fec26080fa39d7f0e7383530d59fc0a0c74e5bb0c6da9dc0b9f98b20b13579c0afc43060ae759fb0a26f5fd0a03e2b509e2bbbd08f6698f08211c8608088c3707d6cfc007c232ef078efde60752e6ef0728aace055409fa03732ac503254368002ac174001d64ce
  | 7, 1 => 0x55b0396255604128551e732d548f0387545eb2a0532816c452b9fb6451db3928513ae4335081c56d4f96a2a94f6aa5084e94281c4dc3a3e64da683cf4c6898454c5a1acd4ad7f59e49a52f4247bdfd5c472e25f74696b5484543d869441fe1cb43e767d24318489242b0cbf64207508d41cff513415bb2803fdbc0b63fae35903f63e2d23f4a3df73c148c763b26db903b1e5a1b3845e13f361f6a7a34b0cb8f34868e873414ebf133d80d6532d3405c327a6bcf3216e1eb2fe39c9c2f96325f2f61f2df2f36eac22ec78b8f2d4ee8da2cde55712c3561912b490f632b00d0ed2a4d93002a49f71c2982f0a9292bcfa3281e720c2780884f26a5cf57266c889d
  | 7, 2 => 0x7529471773ba35cf714e9ac7704feb47701649ba6f367d346e312aad6e245b706e1e5c2d6da1c3b66d6ab4c46d5a53076c44dd8a6c371f126c0ce20a6bf2120f6be726d86b17bd386ae1d4516add4a646ad88ac66a2a836969ec38986972d9fb6955366069478eab673bdbb865d9036665894a34656abff2648bc13a6432baff6410a77f63bbb514636bbcda62f72036625700df620c88e1620ace08618cfab1612065036029e0ea5ef517795e59933f5e5072d55c2e13b05bd2e1d65b6e43635b4f406c5ab570fb5a9c45fa592eb58e58e6f25c58debd5458c2679458af97845876b19f57f58c9057b612d957aad71457661a9f57647bd9573d80645660260a
  | 7, 3 => 0x992ad461992a6f0b992a284c989ce8d798630106981c81d197d8addb97ab739f974979bd965d278f964b5a88954642499515d9ac93b7475f9398e02492b4184b922a2e5090a071368fd54a878f9570a78f5b40ab8dd2e6d98ce78f538c7d293d8c58e9438c461a4b8c115cc38a836d5f894af97988a81302889a1c76886ab2df87cc21bc87c4cf6d87341703863508a885d40fba858d3dba840e858a839f2b3c82dce69480f7dc4880c5dacf80731e487f5dffb97f5bec7e7f482aa17f162ddf7e190e847e17e89f7d5c793d7d2e058d7cfbddfb7ce14cc37bec58c87b72526d7ab5bcec7aa2b5877aa1ce3779cc812e7891b3b8776eabe0770f4e3f75ff193a
  | 7, 4 => 0xbc20aa84baa807cfb9e3b15eb9ac9224b98e8086b8a22e58b799c159b762f0afb6e4533cb6ae09a1b6945b02b6166fd6b5e349fcb58372c9b53566ecb331484eb32f8d75b2250ec3b1ed5575af69b01eaf59c7e4aef8a561aeadce76ae64744fadd8816dad5db9eeace40d3fabe51739ab95585aaaecc24aaa213212a9df3dc2a9d1b302a9850e5aa8c42078a8a88f5da84eabcda7d24483a6f26c63a6a2b5e6a5a6b4aca53c8c18a4a088c4a45b0436a443a8c7a2ce3168a252f922a22f745fa1cb2f68a18c6593a15a2756a1454acb9ff48b659fcc52739f9ebb499eb86ca49ea754479dcd98c69dbf89be9cf4740b9bd674b99b6916489a610ae799dba3bb
  | 7, 5 => 0xe3828b93e30bcc76e2f6cc52e2b34df8e269044ae20eb7c4e1ae80efe17cb21ce0ea08dede766b04de17f42adc6c9a6ddc66beb4dbb99604db979d40d8f0e129d869ccccd8534a6bd8344ba8d6f12a17d5d7a2ced553ec49d503f40fd4eb50a0d3b632b0d33acc35d1e36423d1814d14d100744ad0b127e4d0acc847d008aa5fcfb7b15bcf291408cecfcd40ce8d4acece7fd506ce02d0e8cd3587facd2be1a2cba2ea2ccb3a316acb205272ca5afc2cca575ac7c9b67325c75b9e0ac70ba5d0c6adaa0ac57b2755c5375be9c4821a33c41b66cbc3e14ac6c33ee7e2c2e94eaec276e94ec0a4267ec0662372bfe4b3a3bec2c28cbeb7bba7bdd900b0bd299b96
  | 7, 6 => 0xffae031bfeb6f4a5fe66fc6bfde5dfd5fd6f68affb6ff64ffb679e49fb43d8d8fb17a60ffa9d9133fa8b0680f96e2178f93d6d4cf93a33a8f8267fbaf80397ccf7914169f760da4af62828bdf609668af5ee16f0f5d9919cf51082ecf414f67ff33668d9f2c3a399f1e8a254f12017d5f10913a9ef882dceeee94432eeac7819ee9983a6ee994bf8ee32119cee22fab7ed2257f0ecfb3426eba9b53beb723650eb6ff03dea15b027e9a3dbc4e98feb7fe67ee6c5e631ca24e5c07ab4e4fb2e48e4b9276fe489b698e4063d6fe3f418aee39fa026
  | 8, 0 => 0xc3e14ac6b762f0af9dcd98c68fd54a877f5dffb934b0cb8f21a8620b202fbf561e29e5df
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3444020300140c020300000000030034040203000004010000410c82030030080203003100a2030000000004000000210000120412020030040205941440230300210c02030021041202002100220300344842030000000000002100e20300314c42030000000005001044820200310c0203000004110200000000060000000002003100220300214842030000006100000000a1000000000001003100e203
  | 1 => 0x32402205000080a205003000a203001440a20300344022050030440205000000a1020010440205000000a105001000a205002040e2030034484205000080a2030014402203000280e203000440a20300048c0203001000e20300008062030004006203000000410000000c41030041081205000000e10200240062030030006205003000a20500324c8203002100a203002004020500314842030031406203
  | 2 => 0xa103004108120300000841030034081205000180a2030000040105001440220500300402030010440203003400620300000c9102000280e20500104c0203002040a2050010002203000180a205003440220300410c1203002148420500410c12050024402205001040220300048402050030002203001000a203000180e20500000c0103000400a203003140a203003140e203003040a20300400c9203
  | 3 => 0x6103002140e2030000806205000008010300324c520500304c020300304c5205000400e2030034006205002040a203001440e203001000e205003140220300104062030000049100000180e203003000620300000c1105003240a2050000006102003040a20500048402030000041106000400620500410c9203000400e2050034041203002000e20500000c5103001400e2030020480203000080e205
  | 4 => 0x20440203001040e203000008d10200204c020300000c9103002040620500324c420300214c020300204022030020480205002000a20300144c0202002140a203002400620500048842030030402205003040620300214c4203002044020500204c02050030402203003044020300100022050020402205002000a2050030002205002048420300214c0205000080e20300048c42030000048102002000e203
  | 5 => 0xc81030000084105000004110500000c510500000c0105000004110300000c910500000021050000040103000000e1050000002103001440a205002000620300214062030032440205002040e205002004020300244402030020006205003440a2030021402203000000e103001040a20300324842030030080205002040620300340812030032406205001400a2030000080105003040620500144c0203
  | 6 => 0x1400e205003200a2030031006205002100a20500000021020021402205003440620500344062030024406205002400e203003440a205001040e205003140a2050032406203003400a205002100e2050000085105003200a20500048c520500000c0102002400e20500214062050000081105001400a205003140e20500000c1103000000610500324c820500000851030021002205000008110300314c4205
  | 7 => 0xc410500000c8105003100a205003240e2050024406203003400a2030004406203003240220300314c12050010406205003140220500320062030032002205002100620500000851000004406205003240a203002140a205000440a205003148420500314062050031002205003040e2050032006205003240e2030031006203002140e2050021006203001040a205
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1010f0101010e01010d0c010b0a090807060501010104010201030201010100
  | 4, 1 => 0x1010a031901181301171615140101010101010f0213030a010e0112110e1005
  | 4, 2 => 0x1e0e010e01181f011e0d1b050e01150f0f0a01011b1d0101171c0103011b1a02
  | 4, 3 => 0xe060a1b0223180a0322010e01011501212001010e
  | 5, 0 => 0x310e3332310b07190101302f2e1d2d2c012b2a02292824050f0727260b252406
  | 5, 1 => 0x430142413f403f3e08013d1705233c013b103a010b2c0739383733060f363534
  | 5, 2 => 0x174e174d084c0e4b4a0f3e2749310d014847170b333946080418020b17453e44
  | 5, 3 => 0x80217071d560e015554531708340b040e5201324c510728070c18500e50174f
  | 5, 4 => 0x1d5f2e5e4c1a5d5c01235b3e590b16082a17315a1b1759012e1d0b2758410857
  | 5, 5 => 0x68670716662d013d6564632b01064c621717015d6108170f3106600b072a0107
  | 5, 6 => 0x17037170470101700e6f1d27076e6d1610010b6c5e3117073c496b6a0817694f
  | 5, 7 => 0x34e6801590b680e2578311b081d77760e243b730144753b740e7372072b0151
  | 5, 8 => 0x500729011d172b290b0a0e7d4317747c7b170c1d1d0e7a01315058082908791d
  | 5, 9 => 0xb820e0f8103060b013c34462c2e3f804601337f08271a085b6c780e1d7e5601
  | 5, 10 => 0x3d2807145507480f1707460e01075f0f39082c833d5f750f1d674d013b331724
  | 5, 11 => 0x4786858384080b0d2b453e59597051473775071707421b3129831d0723074701
  | 5, 12 => 0x89081d0749258807580f0e175d0b46576d080e060e872c0f86013c01195d0e01
  | 5, 13 => 0x4c0e010c2e8c36013c031d8b6b015b0e5b7001560718261d0356775d895f298a
  | 5, 14 => 0xe071d5e8d5907392a1d100e5b822d40073b7b6c5969103c39541a2d07617065
  | 5, 15 => 0x2093922707910e468a9002077d212079018f0c7d023d12256f8639678e013e3b
  | 5, 16 => 0xe0840290401757d5d7808177047955000890b1d4d9406310e0107833121081d
  | 5, 17 => 0x73a019b580728073b27029a24994e013c3758833d98283b977a96330e7f2860
  | 5, 18 => 0x2f187d17182c81565a019e077c8d9d0e078f3b1d085b73039c082e3d17011d25
  | 5, 19 => 0x6f820f0129542b1d0b617b3b0b012b704ca066072e020b011d239f470c5b0b60
  | 5, 20 => 0x817751d06070117a45b1d3c071d9d0106a37017a2546501073300a1701f7860
  | 5, 21 => 0x8558a7280e8501170d785f17700e0100a603575b06a56868045b0d0f54729117
  | 5, 22 => 0x18280739a717320a0e07012e060750a8861da51d581d1917210420180154311d
  | 5, 23 => 0x10174c06067d0b5e0e07050e2205331b32174d172f062c011d8908674d0e084d
  | 5, 24 => 0x4c08a902341631400c033d0c074c960b170717040e0f50142a1d172b296f810b
  | 5, 25 => 0xe4e7d47742d175d8371ac1d01833e06ab0d2a04070728173a70aa17171d170c
  | 5, 26 => 0x551401320660060c5d0129010ea4010d98074f0b0e49ad1d1d0478080a24310e
  | 5, 27 => 0x8026923af07171717a1541d1707542e0f07502eae83014c602a1d1d27581926
  | 5, 28 => 0x6f1d2602170b010e5e540eb1915b6a610eb00717001604233b465b461707180b
  | 5, 29 => 0x670d7060240f1d0806aa700c047fb2012996062a0f540106474c2b174f310e14
  | 5, 30 => 0x11703a4074017a5197817061759012b280429407f4e1b030157b3170e6c2931
  | 5, 31 => 0x2a3e31070117
  | 6, 0 => 0xbaaa172a040646b9631745b85a5d065fb7b6065fb5b6b51d5d173706aab47f23
  | 6, 1 => 0xc0bfbe63376e5f332a17bdbcbb2a0f173c07aaaa030c08b75d7f7f07070e1785
  | 6, 2 => 0x7fba0b0bc3c2beb8541d6e060b6cb6b9b7021d5f5d1d7fb70e2783c10b5d4507
  | 6, 3 => 0xc6013c5d035f1d1d7db673085a0e17b77cbdbe1d39c5aa1d3706c4071d5d5fc1
  | 6, 4 => 0xeaac5bc5dc117c55daa5d7f1bb6c116281d4c0bc4062aaab61d39b8c7b5c53e
  | 6, 5 => 0x60b39b96308b85f5f0b029b5d17be2a1d07aa7f07060b5b07c839bc542a3406
  | 6, 6 => 0xca060c01bec03e0b17c59bb65f067f8e011d7f017f0b28c93917c5162a1d1d06
  | 6, 7 => 0x6301cd3106bbc5061db81d932a075f06aa066eaa0b5fb6bc39cc5d34cb5d370b
  | 6, 8 => 0x830739b95d07aaba5070b55d03c56c504d02aa1d0ea2c30f07b631b9025b177f
  | 6, 9 => 0x7171db61d0801aa0b060bce01bc07b85a106017bb5f171d0e7fb5061639b503
  | 6, 10 => 0x9b077fba37455017d2d13706ba370607b89a245d28d0aa01cf0b07636eb6bb07
  | 6, 11 => 0x61d3901060b0146071d071d7c1daa17071d0b0e08c1071d0b185ac3019b6d63
  | 6, 12 => 0xd42807170e37aa08cf06b7280e07285f9e5f030e5fb58f0ebbaad30e1d5a0b0b
  | 6, 13 => 0xb55fc3062a4c0b5a37c5371d7fb5503908aa371dc51d28b8775a375a377caad5
  | 6, 14 => 0x54bb5f0306b80e37061607bf7b290634072b5d0e17bb1d0c7d06c507c1605f5f
  | 6, 15 => 0x1d7f1d06a1c5030b170745061d285fbb0ebb035d0817b7cf372801071da20e33
  | 6, 16 => 0x7b5375d37c5285a1d3c01b5b7bcaa371d065da31d06c5450bb7377f675f6eb5
  | 6, 17 => 0xc537aa16b8c90bd60e0f065f37c9d35db706077fb817061d6eaa345a5a062a07
  | 6, 18 => 0x702483b92d08c9aaa61d0b5fab5b24b55d0bb70e5faab82a5fb6bebbc501c5aa
  | 6, 19 => 0x37d7450b0ebe371701173706bf07bd0e06bdc50b072a170e0b2ac50e455fc528
  | 6, 20 => 0xd91d2106d8b7201d070e0718c90717015f0837aabb17c3546cba6e1d705a2a01
  | 6, 21 => 0xb06067f6c6ec11dc91dda1daa469bb67f397f5f0b5f6e010e37080bb8c0c61d
  | 6, 22 => 0x1d5f5d7fb81dc16ebe1dc16c07c5a2c507c55abf633737810ec5c55d06aa5d7f
  | 6, 23 => 0xcdb2806c77f5f0e07076c4d9117aa3e4d0b06aaaa7f7c0eba1d460e339b1d04
  | 6, 24 => 0x1d072a3963aa0b5dc5c429170b171dcf077d0b07bd070b4506070655dc5f0b0b
  | 6, 25 => 0x7f0e5f06deaa0b6eddb9509bb6081d7f0716bc5fcf0e0b0701172a2a071daa56
  | 6, 26 => 0x1d1d37bdbfc51d16e15d1d0e0bc50e7fe006aa175fc6061d0b700b02a90101df
  | 6, 27 => 0xb5f020e3e0717aaba06b824315ddb1d0e071db65daa1dc35506b5015f37ac06
  | 6, 28 => 0x63cf07db07b616c65d08bc07aa17bf0706371d070bc55f060bc57f5fb6b84d04
  | 6, 29 => 0x17c3bc1d379bbebac6be062ac51d1d062a1d161d37e2071d0706060e0706b517
  | 6, 30 => 0x663020754c50b061d080b085d0b5d0e0b5d2831c5aa06067f0e07b9074c5f06
  | 6, 31 => 0xe3b8b8333717b7077c1706b806070702075f37b5becf065d7d545f017fb51d0e
  | 6, 32 => 0x1b5b0e4506e4bfb81db0030eb50b37c90b060e0bc90b460106370b08be0f695b
  | 6, 33 => 0x170706b80e5fc34cb5b7c5b8c95f70bbbe0e0637070601bb07c60b170e45bf17
  | 6, 34 => 0x5a0301b7065f1d065d1daa702a07b504b77fb67f60b2176c7fbf0745b7072a5f
  | 6, 35 => 0x2b8075f01aa5f2ab7bfc90e50b5b8010e0ebf5417395ab6012a0b060d7f70a2
  | 6, 36 => 0xba066e5f0706175f170be5560ec906070e0b0740b80eb760b8b604bf010b7f1d
  | 6, 37 => 0x2abb0bb90b6cc3e3a407aa0b45c6bb0e07c9c507e6b6c51d39bc7f0703170e0f
  | 6, 38 => 0x379b24e92ae85b1d02e75a292aba1d0e01b65dc3be067f062ac117285dc94501
  | 6, 39 => 0x1d34310637062a064cb75ac55d061d0b2807b80f397f397f4c3006c31daac17f
  | 6, 40 => 0xb287f0b0b6337b6061d2a280e5fb65f065d34db0eb7351db917c537c55ab50b
  | 6, 41 => 0x1eb420b5e0607c5bc63bb0b2d37015fb8aa9b5f5f17ea28070b0e0745b59bbe
  | 6, 42 => 0xe5f5f2d2abb1d066e01020e6e0eaa17060745bbbf06bbb8cf0b28390e1d5007
  | 6, 43 => 0xe2a3107aa3739be0ec5450b5a1db6aab6be08b7b608c51d1dc939c5b507b6bc
  | 6, 44 => 0xbd0cbd1734060f1d7fbabfcf0ec5a2bcaa28b7087f1dc5174c171702e8370b07
  | 6, 45 => 0x6600104521706070706c51db77f0639c145061d07171d06c65063c3c3c30e5d
  | 6, 46 => 0x17060e1d46281706080bcf3792bec516c00bed02775fb601b56308c501ecc00e
  | 6, 47 => 0xb5c9082a06c30b0b7f065d1d7fc6b602bb4106065aee06b71717375b015daa0b
  | 6, 48 => 0x17165f2a0728a20e060637065d5d0b07c5075d237f5b0bb6170dc117c12ab67c
  | 6, 49 => 0x63bdc4c9082906623e0817370b1d17065d5d172d7f01635d7f0b1d1dbc2a010e
  | 6, 50 => 0xef7f070bc59b5f02397fbf1dc40229075f1d4d01b6c0be0b631db9c5177dbd55
  | 6, 51 => 0x637fb87f060e077d0e1717bb0baa5f2a17066b37c05daa06270e0b063301f055
  | 6, 52 => 0x177f605d7f7f2a03557207170e077f01635fc5066e067ff1bf1d4d2706b63f37
  | 6, 53 => 0x65a0637ba2abd06317f5f33c9c65a0606766c9b060b04075f070607f3b50ef2
  | 6, 54 => 0x1b5aa4563c429070ef41dee03babf1db57d830b0b060e17c5bf0e6c07370bb8
  | 6, 55 => 0xe060e0b81aa43077c170601060b060b011d2a50060b450e0b0117060b019bc3
  | 6, 56 => 0x5daa06c5b50637ba061d45075a086cf5173ec50bc5545f0b285f17b82a1daa17
  | 6, 57 => 0xb82df606aa5f0e070b060b280b3970370e37c637371daa17015a5d2a067f7e55
  | 6, 58 => 0xb8635d06070ef2b7c57f0b450ec50b1746175f06016cb80654f7032acf46067f
  | 6, 59 => 0x6cbf5f07379b071d3e1db57fdb5a0b03c90b1d070e10172dc6c50e071d370737
  | 6, 60 => 0x6b8faaa395fb508f9017f01b907b8b6e1087f460b28f8b906064d063707060b
  | 6, 61 => 0xb8b8aa3917375f062908aa17becf5d450e457f0731371b0e60630107bb
  | 7, 0 => 0xbaab51d1d1d0b1d0b0b0b1dcf9b0b1dcf0b0bc1c3bd63aabc0e060eb80b3706
  | 7, 1 => 0x6631db61d1d0b060b0b0b0b0b0bcfb61d061d1db9bd0b07c60607bc0bfb0b1d
  | 7, 2 => 0x1d061dc90bc6bf0b1d0b1daa060b0bbd1d5f0b0b060bbab80b079b2ac906c907
  | 7, 3 => 0x5d7f0ebf6efc1d0b0e069b1d0e0e5fb6635f06b81dfb0e0b1db92a0e0bc3bc37
  | 7, 4 => 0xb60101061d06aa062a0b07c606c51d3737c517beaac50e7f061dbe06c51d1dbf
  | 7, 5 => 0xb55f1d060ec506fb061d0b0b06be5d0bc50606061dc11dbcc35f371db60b0b0b
  | 7, 6 => 0xbc32a0b1d1d1d06371d9b0b1d170b0b0b0e07060b066e0bfcbf0bcfb606370b
  | 7, 7 => 0xb061d0bbd1706061d1dc9b8c601b51d170e0b0b5f071dba0e0b1d2a0b07c11d
  | 7, 8 => 0x60606bcb80b06630b1d630b1d0b1d0b0e06cf1d1d0e1dc50e1d1d0baac506bd
  | 7, 9 => 0xb0b7fb50bc61d0b5db67f060e0eb606aa1d1d060b06c1bac3b9bdb90bbabc9b
  | 7, 10 => 0xcf0b176e175f0eb60e1d1dc51db6bec50b1d060b0e1daa0b5f0eb91d061dc9bc
  | 7, 11 => 0xfc1d0e1d0606aa2a061d5f0b0e060b0bfb7f0efb065d7fbfb61d1d37babe0e37
  | 7, 12 => 0x61d0bfc06c5b9070ebe0606c50e0637aa37fb061d5f1d066e0bfc6e370b011d
  | 7, 13 => 0xb5d7fc1060e5db67f1dc9017f6e0bfc1d170e1d7f
  | 8, 0 => 0x1d0b1d0b1d0b0b0b1d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 2 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 3 => checkCutEntry dom_29 roots_29 7 s ws hint
  | 4 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 5 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 6 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 137 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 128 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 137 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 (range_split z4_112 z4_128))))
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
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 743 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 736 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 743 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 (range_split z5_192 z5_208)) (range_split z5_224 (range_split z5_240 z5_256))) (range_split (range_split z5_272 (range_split z5_288 z5_304)) (range_split z5_320 (range_split z5_336 z5_352))))) (range_split (range_split (range_split (range_split z5_368 (range_split z5_384 z5_400)) (range_split z5_416 (range_split z5_432 z5_448))) (range_split (range_split z5_464 (range_split z5_480 z5_496)) (range_split z5_512 (range_split z5_528 z5_544)))) (range_split (range_split (range_split z5_560 (range_split z5_576 z5_592)) (range_split z5_608 (range_split z5_624 z5_640))) (range_split (range_split z5_656 (range_split z5_672 z5_688)) (range_split z5_704 (range_split z5_720 z5_736))))))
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
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1163 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 1152 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1163 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560)))))) (range_split (range_split (range_split (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)) (range_split (range_split z6_640 z6_656) (range_split z6_672 (range_split z6_688 z6_704)))) (range_split (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 (range_split z6_832 z6_848))))) (range_split (range_split (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912)) (range_split (range_split z6_928 z6_944) (range_split z6_960 (range_split z6_976 z6_992)))) (range_split (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 (range_split z6_1056 z6_1072))) (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 (range_split z6_1136 z6_1152)))))))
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
private theorem z7_320 : ∀ i, 320 ≤ i → i < 324 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 324 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 23 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 23 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 10 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 10 := S_31.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 6, 38)] (by decide +kernel) (by decide +kernel) low_31

def target (x : Fin 6 → Bool) : Bool := (2237744757083083200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [13, 10]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129798__k11_aux

theorem PEqualNP.Outside.V_meta_129798__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2237744757083083200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2237744757083083200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129798__k11_aux.upper, PEqualNP.Outside.V_meta_129798__k11_aux.lower⟩
