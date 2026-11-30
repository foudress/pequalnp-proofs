import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104824__k11_aux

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

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffff8888cccc00000000000000000000ffff8888cccc00000000000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff0f0f000f000ff00000000000000fffff0f0f000f000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffff8f8cccc00000000000000000000fffff8f8cccc00000000000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffff8888cccc0000ff00000000000000ffff8888cccc0000ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffff0f0fcccf000ff00000000000000fffff0f0fcccf000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffff8f8fcccf000ff00000000000000fffff8f8fcccf000ff00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_115
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (35, 99), (48, 112), (49, 113), (50, 114), (51, 115), (66, 82), (67, 83), (67, 99), (80, 82), (80, 112), (81, 83), (81, 113), (96, 112), (97, 99), (97, 113), (98, 99), (98, 114)]
def r1sG : List Nat := [18, 19, 35, 48, 49, 50, 51, 66, 67, 67, 80, 80, 81, 81, 96, 97, 97, 98, 98]
def r2sG : List Nat := [82, 83, 99, 112, 113, 114, 115, 82, 83, 99, 82, 112, 83, 113, 112, 99, 113, 99, 114]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [89349838565458, 107001650827888]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000f00000000f0000000f0000000f0000000f0000c000c000c000c000c000c000c000ca000a000a000a000a000a000a000af000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7c07c078f780f9cd9ab7ff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ea7cafbf7a5f9dd9ab7ffff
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

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 76), (24, 56), (28, 60), (28, 92), (36, 100), (40, 56), (44, 60), (44, 108), (48, 56), (48, 112), (52, 60), (52, 116), (68, 76), (68, 100), (72, 76), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120), (96, 100), (96, 112), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 24, 28, 28, 36, 40, 44, 44, 48, 48, 52, 52, 68, 68, 72, 80, 84, 84, 88, 88, 96, 96, 104, 104]
def r2sG : List Nat := [76, 56, 60, 92, 100, 56, 60, 108, 56, 112, 60, 116, 76, 100, 76, 112, 92, 116, 92, 120, 100, 112, 108, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [57296279587896, 92480114800716]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00ff00f8f0ecc40ef033cddfff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfaaff6af8f6ecd55ef577cddfffa99
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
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

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f0, 96, 100)] (by decide +kernel) (by decide +kernel) low_115

namespace S_123
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (24, 56), (25, 57), (26, 58), (26, 90), (27, 59), (27, 91), (35, 99), (40, 56), (41, 57), (42, 58), (43, 59), (43, 107), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (66, 82), (67, 83), (67, 99), (74, 90), (75, 91), (75, 107), (80, 82), (80, 112), (81, 83), (81, 113), (88, 90), (88, 120), (89, 91), (89, 121), (96, 112), (97, 99), (97, 113), (98, 99), (98, 114), (104, 120), (105, 107), (105, 121), (106, 107), (106, 122)]
def r1sG : List Nat := [18, 19, 24, 25, 26, 26, 27, 27, 35, 40, 41, 42, 43, 43, 48, 48, 49, 49, 50, 50, 51, 51, 66, 67, 67, 74, 75, 75, 80, 80, 81, 81, 88, 88, 89, 89, 96, 97, 97, 98, 98, 104, 105, 105, 106, 106]
def r2sG : List Nat := [82, 83, 56, 57, 58, 90, 59, 91, 99, 56, 57, 58, 59, 107, 56, 112, 57, 113, 58, 114, 59, 115, 82, 83, 99, 90, 91, 107, 82, 112, 83, 113, 90, 120, 91, 121, 112, 99, 113, 99, 114, 120, 107, 121, 107, 122]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [98180425543762, 47396229438008, 98076036577392, 115772342024291, 29043833656120, 82580064122962]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 2
  | 5 => 6
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x926a9ad683d88d9e
  | 5, 0 => 0xbd8c1d77895830fc7ac623c475ad10a263e6a8633e490e09
  | 6, 0 => 0xdf0605d7d717d1f4cd1a0691c8901368c71ce7d4c2852d10bfe114ee7dacd9be569c0c2d3536a42f2020335500801e3f
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0a0a0f0f0a0a0000000000000000f0f0f0f0f0f0f0f0f000f000f000f00f0f00000f0f00000f0f00000f0f0000f0f0f0f000000000f000f0000000000f0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0000000f000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ac0c0c0c0c0c0c0c0000000000000000
  | 0, 1 => 0xf0f0f0f000000000f0f0f0f3030303030303030303030303030303a0a0a0a000000000a0a0a0a00000000f0f0a0a000000000f0f0a0a00000000c0c08080c0c08080c0c08080c0c0808f0f0f0f0f0f0f0f0000000000000000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 0, 2 => 0xa0a0a0a0a0a0a0a00000000000000000000000000000000f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0ff0f0000000000000f0f000000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a80808080808080808080808080808085050505050505050505050505050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x290204188204
  | 5, 0, 0 => 0x1854a14a52202a518901528ca95a94654a0ea3298205
  | 6, 0, 0 => 0xca942acc0a8ca94058034a034530cb34a02a700ca90a80c01c8a94298032a5115300654a20a6015280bd4c0194c80a98032a42e5300654a1aa6
  | 7, 0, 0 => 0x654a02a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 39
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31bff6000003fffffc03efc003fc0ff03ffff000003e00ffc000fffc0000ff00000fc31b336ccd72b1800fc00000
  | 0, 1 => 0x3fff0003fce7ff003c60c318000ccd400c60003ff500000036f0c7cffffffc00000f83c3800fbf31800ffc39f3
  | 0, 2 => 0xc6ccd800000000000ffffffff00fc03f00000000ff0000c6ffdbff5ff000036c0c70b393324cca35
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffaa868ffffffffffffad7fdbff7bffffaa93fff5cffeaa4fffd72b5ff6ffdeff73b336ccd72b5a55fe821a3
  | 0, 1 => 0x155b00028ca5aa003c60c73a224ccd523ffaa93fff5cd6957ff0e7cffffffeaa1a3f83c3855fbf35a55ffc39f3
  | 0, 2 => 0x1ceccda221820000005579714a009002100ad6a80ff7973fffffffffff529136c0c70a313324cca35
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
  | 6, 0 => 0x7663a0f660d528e8599af9dd41e4e9c0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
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

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (18, 82), (22, 86), (24, 56), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (36, 100), (38, 102), (40, 56), (42, 58), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 82), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (72, 76), (74, 78), (74, 90), (80, 82), (80, 112), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120), (96, 100), (96, 112), (98, 102), (98, 114), (104, 108), (104, 120), (106, 110), (106, 122)]
def r1sG : List Nat := [12, 14, 18, 22, 24, 26, 26, 28, 28, 30, 30, 36, 38, 40, 42, 44, 44, 46, 46, 48, 48, 50, 50, 52, 52, 54, 54, 66, 68, 68, 70, 70, 70, 72, 74, 74, 80, 80, 84, 84, 84, 88, 88, 88, 96, 96, 98, 98, 104, 104, 106, 106]
def r2sG : List Nat := [76, 78, 82, 86, 56, 58, 90, 60, 92, 62, 94, 100, 102, 56, 58, 60, 108, 62, 110, 56, 112, 58, 114, 60, 116, 62, 118, 82, 76, 100, 78, 86, 102, 76, 78, 90, 82, 112, 86, 92, 116, 90, 92, 120, 100, 112, 102, 114, 108, 120, 110, 122]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [77095575500876, 77422564232292, 57364762743352, 116677858310226, 96989460183152, 50707564876344, 33115981632056, 77095574321228, 96989459789936, 55088431516728, 77163890751588, 55432027720760, 59503892778040]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 3
  | 5 => 15
  | 6 => 100
  | 7 => 41
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbc654ca679fdccdc3b224896
  | 5, 0 => 0xe669e27ae4501ae2ca71dd8cc2cb5947bba7681d994c6e8f969f65dc8fcc305d88f167b2702ebe1547371ba93c7b0e5f18707089173b10c60f6e5c8e
  | 6, 0 => 0x90e8d0e18d5c9d228894dcf88870eb7688224fa48329b9df7cb03c9e7bebb8af7829dace77c76deb7660c4f2721a0e6b718be26f712ef3976be170976806fd8b6554d610641f764d63b46ff862e1810160b214fe5de930955ce13a79576f6dfb55e7fa535204903b4d2160bd4c3355634b190a204900c2cb47d0e34d47cb630846c0ecab449e8a5c3e29456d37c11af0365b989035b0a3a6321fc6b130d29d682f2285752ded25b22d59dd0c2cc3c19824ddc689233de51b2208855820b6c2f51f376cbd1e7f40b4194f89781756431316aba0df154a00fa1361871f10cc2e1b0bd32a630b71a2b90a90a29f0794ed70065f8dad055a1b150474f4880114de3f
  | 6, 1 => 0xfdfd1678fb022fcef8bc6304f77c9c79f14685faef1d8f74eb478e99e630d416e4501ae2e399ed5fe28b4b38e20582fbe0d02338df64ab5bd6936ff5d55e1032d53f521ed2f2f7e6cf097fc5c9dcc0d1c4d8a5dcc44f0aa1c0e5ddb8b9965a73b6213bcdaffe837bae5a0ed7ade52d54adb1ba19abe7c392aab263cfa419e3219d1a1e159cefd9f0941b81309406effe
  | 7, 0 => 0xffa47019fb022fceef1d8f74dd5a9d66d37497c9ce630649ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38ade52d54a95904f9a6db6515a2731a4e9f0900429eb586be9ea5623e9629d1cc91edaff88ed503768a8e20287d93125077c76deb743552236b3ea21163fab46e635d6ed14900c2cb47cb630845cf79b544996c48407e18383b20f4e134e3af23313480692cdfff6127880699183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaa000155555555111000000000000000000002828282828282828000000000000000055555555000000005555555500000000aaaaa0a0a0a0a0a0aaaa00000000000154015401540154015401540154015402222000022220000222200002222000055555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaa00000000aaaaaaab55555555111000015555555511100002aaa8000000000002aaa80000000000000000000000000005555555555555555a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000015554444555540001555444455556aaa8000222200002aaa80002222000055555050545450500000000000000000
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaa0000000155555554000000000000000000000002aaa8000222200002aaa80000000000000550055005500550055005500550055aaaaaaaa88888888000000000000000014141414141414141414141414141416aaaa8282a2a28282aaaa8282a2a282844444444444444444444444444444444
  | 0, 3 => 0xa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa00000001111111100000000111111112aaaa828282828282aaaa82828282828555500005555000055550000000000000000aaaa0000aaaa0000aaaa0000aaab555555551111111155555555111111108888888888888888888888888888888c4444444444444440000000000000000
  | 0, 4 => 0x22222222000000002222222355555554000000015554000000000002aaaaaaaaaaaaaaaaaaa80002aaa800055550000555500000000000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa1400140014001400140014001400140022222aaaa2222aaaa2222aaaa2222aaad5555050000000005555505000000000
  | 0, 5 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa0154015401540154000000000000000002aa22aa2222222222aa22aa22222222255005500500050005500550050005000aaaa888888888888aaaa88888888888911111111111111115555555555555556a802a802a802a802a802a800000000055555555444444445555555500000000
  | 0, 6 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0154000001540000015400000154000002a222a222a222a222a222a222a222a2250505050505050505050505000000000aa00a000aa00a000aa00a000aa00a00141414141414141410101010101010100282828282828282800000000000000011111111111111110000000000000000
  | 0, 7 => 0xa8a8a8a888888888a8a8a8a88888888844440000444400004444000044440002828282828282828282800002828000055555555505050505555555550505050a0a0a0a000000000a0a0a0a00000000155554141555541415555414155554142828000028280000282800002828000055555555550055000000000000000000
  | 0, 8 => 0xaaaa0000aaaa0000aa000000aa00000155555555555555554141414141414140282828282828282aaaaaaaaaaaaaaaad5555555000000005500550000000000aaaaaaaaaaaa0000aaaaaaaaaaaa000155555555540154015555555554015402a802a80000000002a802a800000000055555050555550500000000000000000
  | 0, 9 => 0xaaaa8888aaaa8888aaaa8888aaaa888951515151515151515151515151515152aa22aa22aa22aa22aa22aa22aa22aa255555555444444444444444444444444aa00aa00aa00aa00aa000000aa00000155555555540154015401540154015402828282828282828280028002800280050505050500050005050505050005000
  | 0, 10 => 0x55555555555555554444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2090421020704182a8406080805
  | 5, 0, 0 => 0x42a085805001048216014004122ca005081c10b001980040e0898550010482240147040e08005608341010015800422241005081c18220018009042c780500386821601400c082410b5001048200154004042c5005
  | 6, 0, 0 => 0x103a344400300081c10b420180200e0859000c002071604a006007c6040e0883000e0858f3c0180043a1c11000c00d07042c78060010e021640030008085813601801a082410b00c006040e085996001038232002b000e0858f006180040e0858026c00b87042c8166
  | 6, 0, 1 => 0x103ad042c0300081d60b20018004561c10b00c015040e085806001c10b323c0300081c482160180040ea459000c014040e08580600302071640a300081c814001580040e085a700c0038220487806001d30216400300181010b206d80040440d800ac00225042c8246
  | 6, 0, 2 => 0x30207042c0b00081c1010015800e081c10b00c00d040e08900600103b3164003000e2c8141e0180041a0858100c0020704480186001038220902b00042c81b1e0180040e0883200c00207044003160010382160183001810382164180040ebc5905cc0020704400056
  | 6, 0, 3 => 0x1038216f80300081c13d200180040e2ca0030c00207046490060068202166c0300781c13b20018004042cd8030c006040e0880560011d02724003000e085901e018207042c80070e002376c2c8006001048216400300081c1351601802a181038216c0020704d08006
  | 6, 0, 4 => 0x81c68220002b808a1038220018007051059000c002071664a006010c68216400300081c812280180420f0459000c00d040e085806001010b326c0300181c10b203d800704407800ac002022048d806001038216420300081c13f16018007042c08f00c00d040e2ca006
  | 6, 0, 5 => 0x103cb164003000808590360180040f2859000c00207040490060000209042c0280081c1492001801f081c11000c0061a081c10b6006820704002b00081c1482001800c081c10b30c00207040029860010590286c0300080a38b200180040e0a3100ac0020704409006
  | 6, 0, 6 => 0x3020704409300081c59028018004042d09b00c00207042e6006
  | 7, 0, 0 => 0x81c10b200173844a1c10b2001c2370e0859000e006040e085906001038220002b04741c10b2001c207053859000e103821640d807341038216400397081c10b2001c0040e0858100c103821640a007081c10b444003840f3410b2001c207051859000e00207042c8006
  | 7, 0, 1 => 0x1810382164003840e085900059c01a081c10b00c10382822c8007081c13616400380081c10b006182075e0859000e10382164002478410382164003bc081c10b2001c2071a0859000e12787042c8007081c10b764003840e085900015c007042c80f00c103a3042c8007
  | 7, 0, 2 => 0x1038216409007001038b2050030008085903601a1840e0859000e00207042cc806081c10b724003840e085d02001c207042c80f00e0020704409006
  | 8, 0, 0 => 0x207042c8006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff007f807fcff00000000000001c1f0000000ff00007fff800001c1f7f80000f0e0e0007e7f3000000660066cffffff8000000
  | 0, 1 => 0xffff80007ffff00007fffe6c0000007f800000000007ffffff001c1f7879f8bffffff807f9930000007f8066c001c1f0000000
  | 0, 2 => 0xffffffffff800ff000000000000000007f800000f1f1fff8180cff00dc8000000ffe3e08786074001c1f7ff9fefcc00dce66566e
  | 0, 3 => 0x1c1f7ffffff0000dc800066e001c1f7ff9f8b00ff007f80000ff00ff807f803ff00dcffffe6e33ff23199a991cc00dc8000000
  | 0, 4 => 0xff230000191ff00007f80000ffffffff807fc00ff000000000f0fcff787fffb0000000078783ff00ffe67fe6f0000007ff9800
  | 0, 5 => 0xffffff807e7f3f0e0e00000000fc00dce67f66ef00000007e783cc00dcffe566ecc00dcffffffff0e0e0007e000ff00dcffff800
  | 0, 6 => 0xf0ffe07ffe7ff00e00000007f0cc00dce67d7ef001c1f787980000e00000787f3001c1f606160affe3e0800000033ff230000000
  | 0, 7 => 0xcc00dcfe7de6e00ff001980190001c1f7800788ff1c1f7ffff8b000000787980000ff1f7ff9fff001c007800788ffe0e00000000
  | 0, 8 => 0xff0000007f0fffffff879f8bffe3e0fffffffff0000007e000ffff007fffffcffe0e07fffff3f00000007e00000ff1f0000000
  | 0, 9 => 0xccffdcffe57fecc1cdffe7dfeffce0fce67f7ffff00dce66566ef0e0e000007f0ffe0e0007e7f3001c1f00787830000007879f83
  | 0, 10 => 0xffffffe66566e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaff88ffae7fcffb79ad551c4c555c7f5051d0bff92127fffab0ffde7f7ffffbbf0e8e52afe7f3882588e62466cffffffd551d4f
  | 0, 1 => 0x6ded800054fffb79affffefcaa92007fae2b00000002aae2b0555c7f7879f8b5548770051903aab788ffae6fcffffffd551d4f
  | 0, 2 => 0xfffffffffffffff92125551800aab788ffae6fc0f171ad50180cffb7ded551c4eaaa3808786074fffffffffffffcc25dce66566e
  | 0, 3 => 0x555c7f7afffbb0025cc800044effde7f7ffffbbaaff88ffae7fc5500770051803ffb7deffffefe33da23199a991cc25dcc44144e
  | 0, 4 => 0x48210000101ff92127fffab0fffffffffffffaaff88d50054cf5fcff7affffb5048652878783dd25ffe675e6fff92127fffab0
  | 0, 5 => 0xffffffffffffff0e8e50050543fca5dceeff6fef0c8652afe7b3eeb7dcffef6fecc25dceeef6fef0e8e52afe7f3ffb7deffffefe
  | 0, 6 => 0xfaffedfffe7ffa0e8802aae7f0dc6dfdee7d7ef555c7f7879f8bf0e8e52afe7f3555c7f7071f0baaa380850004433da231110901
  | 0, 7 => 0xdd35defe7deee22da00198a190555c7f7879f8bffde7f7ffffbb5510127879a80fffffffffffff005c087828788fffaf75551d43
  | 0, 8 => 0xaaff88ffae7fcfffffffd79fcfaaa380afae2f4ff92127fffab0ffff9affffffcfffaf77fffff3f080002afe2b0ffffffd551d4f
  | 0, 9 => 0xeeffdcffef7fedd7dfffe7dfeffcedfdeeff7ffffb7def775e6ef0e8e52afe7f3fffaf77fffff3555c7f7879f8b5558777879f83
  | 0, 10 => 0xfffffff775f6f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 81 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 81 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 81 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 81 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
  | 6 => 22
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe6641d04e0379701d3864eabd37497c9cbfa0de6b2630033a2731a4e97485f958eac80a87cc3d5997bdbd96d78a8109f74da41bc59c88df7556cd20e4b8d86624541cdfd427ffe9d3134806928dd5a3c1c041e2e14e06d24
  | 7, 0 => 0xbe7047f660b05f565f4485972faee1db2ebb9d35112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 100 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 100 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 41 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 41 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (14, 78), (15, 79), (18, 82), (19, 83), (22, 86), (23, 87), (24, 56), (25, 57), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (40, 56), (41, 57), (42, 58), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (66, 82), (67, 83), (67, 99), (68, 76), (68, 100), (69, 77), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (73, 77), (74, 78), (74, 90), (75, 79), (75, 91), (75, 107), (80, 82), (80, 112), (81, 83), (81, 113), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 100), (96, 112), (97, 99), (97, 101), (97, 113), (98, 99), (98, 102), (98, 114), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (106, 107), (106, 110), (106, 122)]
def r1sG : List Nat := [12, 13, 14, 15, 18, 19, 22, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 35, 36, 37, 38, 39, 40, 41, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 66, 67, 67, 68, 68, 69, 69, 70, 70, 70, 71, 71, 71, 72, 73, 74, 74, 75, 75, 75, 80, 80, 81, 81, 84, 84, 84, 85, 85, 85, 88, 88, 88, 89, 89, 89, 96, 96, 97, 97, 97, 98, 98, 98, 104, 104, 105, 105, 105, 106, 106, 106]
def r2sG : List Nat := [76, 77, 78, 79, 82, 83, 86, 87, 56, 57, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 99, 100, 101, 102, 103, 56, 57, 58, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 82, 83, 99, 76, 100, 77, 101, 78, 86, 102, 79, 87, 103, 76, 77, 78, 90, 79, 91, 107, 82, 112, 83, 113, 86, 92, 116, 87, 93, 117, 90, 92, 120, 91, 93, 121, 100, 112, 99, 101, 113, 99, 102, 114, 108, 120, 107, 109, 121, 107, 110, 122]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [115754928393316, 60676199305784, 92816012305234, 98093283162224, 93583968981580, 93765064945746, 56192489770040, 82665760634979, 48499968398136, 78199263082579, 77095591164236, 78199398873166, 54328238165560, 115755096232547, 115685739149424, 93592561662044, 47396228911672, 59503674608952, 115755161761892]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 173
  | 7 => 962
  | 8 => 589
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x601dfd165ea3d55e5c34ead85b5bddee5a50880e594311d45772cbb05759650d55e796e6516df801502c78914ab86ccc48772ecc480f9dc246cf5a8e459642d4454da5af442f1a9044268b8440b9d19e4067eae43e71a7183d60f0df3a5adc013a3792363a1a93ae3701c37135b7360134f2d1b234d3a3f6347aa6c6324a02a82fdecf212e861d9b2db29caf2aab857929a47855293d0a2a28396680261ab0d22578852e24d2b3922450544221b7d72220fbb69c1ff19ae71f8dc9211ec7fd361e344ad11c1d82981a8cda1118792c7c17f6bf5a1596114a1430cdc81273cb661145bd3b1117e7910d2ed5530ba2292c08842f720793203e03eb20ac01c6b552
  | 6, 1 => 0xb4f82930b337375ab1c02771afd9bab4ae397018ac3c8ddbab90a10ea9f3d39ba6e6e17da67c8fdca618b5b3a52337c5a4edac6ba4ea2474a45716bea394177ca1ee93e6a02b8d439f328e169dc423759a706eee99af52529938394d99259f9c967ec552915eb73c8f9c22a68f881c218cdf4d178cdb9e198ac8a0d289ccfdcc890e09fe88c4b2de881156b087a5bc7987242ec286a76f5b85c92c2a8511a357830c9d948126580f7f2d6e337d4c6cc57b26f3a77a86e556790f6f5a789afcba7845aabd75303ff97498eadd73f7307371fa85f270425a697009635a6f1c74b16d0915d56cd95718688e850e674df78065ac2f42652543f165029d7f6021796a
  | 6, 2 => 0xff9a644ffd74eb31fc533bfafb524c77f9c7d885f7adaf7ff5d78a13f490ecd5f2560dc0f21e6accf14572d9f003f4a1eed28331ead6ecdde8cdeabbe867a518e748449fe704dad0df4548b4dda1e803dda12460dbd353eada3e5987d968b742d9649b7cd65f2a26d57b893ed3a4b9c9d22f1d96cd9b62cbcbc1d730ca7af238c6f9422dc5299855c405e489c39f0062c2b68119c18e893ec11ed75abfe084e4bce47d3abab34785b96108cfb6ca3547b50012d4
  | 7, 0 => 0x106f59aa105fae6e105b5a6710315fad0ffd77280f9d2b490f4dab8f0f2336670f00ef090e9ae28d0e657e930e150fb00d8014360d1c85c60c902a490c8712ea0c5d80320c18f2de0b54e87e0b37ca880b0786ce0aef37990aec1de60ab1d04f0a35e04f0a16031a0a03363809e8b8d709928d3a098f4acd09085715089e00ac089a90f10891d3ec0877477e07f0224907b3f6a50797afc70728576d06eb86ba06e6a5af06a58873061c45b505856809054191a1051f44d704b838b3044817e30435a42203ac647f037b8987036ac18803688d6502a5da0702884e510241e29601d9bbc601701e9d016e37730162624001520e1401065a0200bd337000a61875
  | 7, 1 => 0x222e29c8220de88921b89a862179fbd52116864820cf6a4720cd21e820ae554020917237207ba2a3206c5824204a2fe5200418631ffdbfd21e1458bc1e1359b71df8bd821de6f7991d79596f1d63285b1d172a851cd19f961c71e4881c5e9a9f1c355ec21bd8fca61b072cbb1ae187861a8af6b419bff79919a027c1188ddd5718879ead1823ad111815c0da17f82e6017f3691517ac9467179f56e0175f864b171e1a7d165ad6cc163d2d17162a77ff1626f00815e1007b15c963171557faf414eff6b114e9bf22149703f3147ae8ee13cca60e13b644a21385109f12dfbd1b12a578e8124b489e12468c3811ca90d311a7f58910c2f5051092fa6510820ec2
  | 7, 2 => 0x2f75b3682f3605002f3496002edc79862ec3067e2ea2529b2e62bb862e0e63d32dfeff862cc663a72cbc7aba2bf013192bba257a2bb31bf82b895bc02b6ded562b57f9062b067f2b2b03cfe62ae907422adb17f52a838c252a6230c02a5c92ff2a23497e29e3487529e0b7ed29dbb78d29ce02d5296ceded28e7344628b48a2f28a985ec2879f2b52814a993280700db27daf6192773b8db277030e4274327e326668a4326653d7e263cde682634f4c4263428a32604191425f6fac7259602d12578852e25592b36251ff9a024d1ae5b24a7126b249ed592247402ee246cacb823daaaca239e6b4b237f6d0822ee679722cbbd5722c9928a22bed46022776461
  | 7, 3 => 0x417fc094412de94d4128b85840cb0ceb406732c93f939def3ed82e5f3e7ea2cb3e47ef593e43a00d3df1af803dab0aa53d96ae563d8a41553d6d90453d3953f53cd70c963cabcc2d3c766e513c763adf3bbfd1513bb7bdcc3baa8bb13b3596cf3b1ec6503af7f12a3a12801f39ab11f439896197395d73d2395041b738d819b0386169bc380135dd37ffac03377e35a03730aaf5372e54cc36c2c61035bd43ca35a12336357a787a352a871634dbcbf634b1ebf2347ab70e34628ba7343c79b93433f14833a14aa83352c39633444f0033153461328181fc327dfa05325fc724318250eb311d507830fd7c3030fc9c9530ea050630c18748300855542fa77c28
  | 7, 4 => 0x50216f3b4fce385c4f9b58fd4f8217a04f5f5cd54edfaee24eddeff44ed921a54e08ec434e04f6154dd8066a4dd0041a4daf738d4d974eeb4d745a754d00fea84ce3b64c4cafc42b4c83a5fa4bea8d404b9ba3ea4b5bdbda4ab535fe4aa582d64aa167104a77870c49dd75b749c38200498c6bec494dc8ea493db084491384b7484b38dc48471d164842a79c481ce81547ea3dfe472b46ac4723bd6146cafe8146b854d2468e74ce46250cd2461e97fb45c9e80e45c7f0564598f8e74575c7ca45553f8844f1bd3d448c9cec445e0ad8442856a043c44e01434e2aa44305b75b42c8812e428bfec14286ca784283469f42669154421a610e41dca50e41c1df4a
  | 7, 5 => 0x66e391a56602d47965f834e6659cd13d6526cf0a650b8bc764e9940364271bc16401096263f6989a63d7187c630a18df6275a1f86236c44d61e7721761824b9e612176f4602730d05feaad155fe289355fd6dc105ec9502f5ea340ce5e84028c5e7a70745e3f49095e0842b65d3864b65cf5910d5c6f06355c13b8715beec3b25beaa7ec5bd7019d5bc1c96e5bb8ca865b2f385c5a1bbdbb5a0cd13059e6eac659b96e77599be48f593190ac5922ea86591952a0580195ae56cf2e8f56b5173b56b3e7e05584b28754ff3522548765b65410e65d53b74a9a536a91e252ab434551cf51f151bd31125172d670515f63465156c23f513cafa55127d9685025c54b
  | 7, 6 => 0x79405c1378d5104f78c5d11c78804a33786ac26e7816f833776d562d76f25705760bd12475d321767570a54975421adf746eb0957468dbe873ed845973dba24373c3aba073b93c3b737a66e67372886072562a0c721be5d9720bcf6a7114574c70ff8aad709b34bc708f8134708c04e0707fc9aa70522094703d20ac700816366f25326b6f0d31046ed9ebf36ed607c66e93a4626e43f5286dd475796d5cf94d6cfe579d6cf2899a6ce793366ca2f2a26c895a616c30ddd46b7f01cc6b34f9f16b12ba756b04a4196acca3e36ac6aa1c6abfb9166a9942516a5d6d8d6a24b61069dc7ee56983752668ca45766884795d67dfa940670e1cb866fc8cd366e94840
  | 7, 7 => 0x895177728949df0988f805f588dc4f8288856b3a88816c49883f3445880cee8687ef607b875bae16872572fa86e9adc286db185886d2dcde86a76f5b86543c5d8647bd1d8645f255860575f9856d995c84a63bd9848f9194847892e484634d44844e253484219e8283ae5f9e83134f6282efcd1082a48f0e82729e0282688dbc8266625e82649a20821844638159c9f080b062338096d1e3809451947fee75a57f570ff07f19fcc57f15e1c67ebd748f7ea82eef7e8f65687e8830077e15482a7dd76e347d7f39fa7d475ee27d2177ed7cfc958b7c8bd1457c867c877c674eb07c4de4f57b4e07a07b205a2c7a68497c79f31e1879e874f879bc33b479945916
  | 7, 8 => 0x9a79d5be9a61f4169a5d01ff9a552cae9a3e723999f2fabf9964da9a995eda829886f9ef981f8bc4981c1dba980f254a97577c669714bc0196ec295d96b6da3896abe951966c1a70965f42d8957fab2195738f3a94e8dc58944781f693e5cbe99392007b937bc7e4933652cc92cbdb9a92ad7b9991d10b0191a1805b91945fd9913fc5b2913362cd9113a2ba91109a7f90fc68cc9021a2cd9004c8ca8f7116658f58542e8f4736618f156fc48f0d1f5a8ef38f198eb422b48e8f31768e51afca8dc931fe8d5a4e2c8d32f1478d2a907c8d1a424e8cd53edd8c0003358b9b95078a89fb078a344baf89fc154189d827e989b5f810898d9a64898c180c8977fe13
  | 7, 9 => 0xadede56aad8ac0eaad5428b2ad49e388acda571bac9d4b7eac65e7a8ac5bd2c7ac2a84c5ac1afb15abe4202babc3169aab915a7fab392a54ab2b35feab1e6490aa660666aa5056b2aa1d5a1ca9e134e3a9bea70da92d13a9a881cff4a868787fa84fa4dfa84b7043a7bb624ba7a959eca76d6ab2a7501816a736751fa6b7216ca6b712faa699e0a7a681b100a5f12649a500c3e0a4d55030a38b0130a314a13ba2d7f20ba2349ef6a1d49452a1c4a359a1bba7cca14e09a6a0ba5741a0801229a07a6f98a03607f49f8d98769f73db939e9fc99c9e4b06549e1e2fe69e0e98239dede79d9cea299f9ca0039b9c9b90cb9c115c8e9b680f909aff38ec9ae143e9
  | 7, 10 => 0xc1894602c17e92afc14a74a5c0f7b388c0f31e4bc0e62d03c0c99b53c047c27ebf16cc31bf127549bedce13abe8be309be3316a8bd635636bd492427bcb499b3bc8cd5b6bc7cbc86bc53f60abbe8989fbbc864ccbbc3745abba7e2a8bb907953bb30c93fbace1b3bba5aac42ba0ae387b9509c4ab94cd0e8b9388b3db9113bbdb8d0c4b4b84bc6d0b7c8b347b7b5fe2fb754e947b6d0dfbbb6a0808bb60561f4b5678a0cb55bb435b5582c3eb54488cab50cda0bb500ac5bb4b86120b48a66c7b4098ec8b37d6ce8b363f10bb30c7f63b2115aa0b1f69d32b1d6f7a8b013b2c7b0040d53afae72acafa095e0af9c5338af6debc9af24759cae322b3fadf88a58
  | 7, 11 => 0xd02833bad020475cd01ebc8fcfcce651cf8e34becf64d7cccf03fb04cf007eb0cefcf6b9cec838b8ce860bb7ce4da72fce143b7dcde4a846cd886acdcd846b84cd7b9949cd71b66ccd2dcdf1ccb0237dcc669e25cc5ab0bbcc478247cc057ca9cb214f4fcb176c72cb060661ca468591c992870bc945605bc8c84686c873b82fc8673e74c825cba5c800b15fc7d6f5bac7846e85c76058dbc7383d11c694e9fcc61e73d1c5d810bac59b4121c5687563c56630fac55a2346c537b917c53386e3c5336dafc53154c8c4c92326c4a27a40c47e3942c42598aac3ede37cc3ec82f8c3a53f24c33fde0ec33df6e4c3246cf4c2aac395c25696b2c244f79fc1a9f9e5
  | 7, 12 => 0xdf6be908df358e02debaf748deb3187cde50faa1de495e59de1622acde096a95dda7b50cdd777b33dd5f9754dd4a099fdd455094dd3d3700dd2554b7dcc11cffdc198727dbef145fdbbbd8b2dbb49797dba99926db2e107ddae8fa02d9ec8cf9d969bdaed960f761d8b3a6c1d84cc917d83d9c09d838efc3d7e9df34d7b888aed79fc674d6ab4168d670a0d3d654ba97d63f6913d633f60ad5fe0f03d5221d85d4c61c2dd46a395dd45cea96d43ee6d4d42dbc0fd40d082cd3e51f19d3c7b23dd39c51fed31ed56bd27a56d6d275bea4d240b5b8d202a09cd1d9204fd16d7dc2d15e44fed15ac8aad140a754d130158dd0f9b3c2d0563805d04e8caed045cd86
  | 7, 13 => 0xef55f99cef2bee39ef189e53ee893859ee0f2c2aedb54efbedb1d2a7ed853575ec63bf3bec1a5c24ec1a55b1eb477ce2eae07d5beaca10f1eac536a7eab89a10ea5ac554ea4dbb54e9f35729e9d6bf0ce9d2a346e9cd6afbe9c8c069e92f0392e8eb90d0e8b96856e87fa702e83f33b2e81b4a50e788a9efe7014dfae668c321e5e99108e5d3c32de5abbc3ae592816be5661d35e4d7559fe485ba91e411372be3fe676ce3d9d697e3c0d0a5e3aa4360e3375186e31ab5a9e2a785dae2a5312be2a40986e28e07fae2225662e1e899f6e1a96f2de17f25fde15be786e13de105e0dd078ce0a04c60e062fcdbe02fe6a6e02ea024e01c9ac7dff0c459dfc13122
  | 7, 14 => 0xfe8323fafe3e28e3fe204b9ffd9c6aa0fc792c06fc6db308fc5978d2fb44f4a7fb3400ebfaebec65faa06856fa6d2ca9f9f3480af9dc8960f9573119f900f0f7f8e4b3acf8d54773f870220ef8652d4af85763bff853e3f6f827f406f7c4f1aef7ae3510f7481018f6c177d0f6be407ff6a6a6fdf665e77af64e6eebf5ffd47cf5ef30d3f4f61812f4dc82a0f4d3bca8f4b52652f494a606f48dc47df4809262f3f424f1f3c522d2f3c3f0e4f342bbfbf2cf0fadf2c866d9f2967310f27cd53cf26323a3f2536c16f246c421f2366f09f234ecb7f1ff58a8f1aa0670f197618bf0eb88a8f0ca90eaf0b3f493f0934123f024e4b7f008d9a9efd50b66ef5f6388
  | 7, 15 => 0xff8e5b83fef49eac
  | 8, 0 => 0x20e76f1520d7c66920d53b2f20d44a15209f67772073dbac1fdcceb81ee09f861d6cc1251cf51ab41ceb37d71ac0a6871a69146e19cec221198c7073191da051190c087619056fde179e9253168f19c1166078f415c9f8f41526407d14e4c63813e03d4013d5d67113741cbf13525e1412afea6012034bf411a74fbc1134d98b10cf47f7105fae6e100673930ff72b020f8b0a810f5b4b4d0f4b63b70e5087eb0e1ba54d0dadfa5a0c5d09e50c3965cf0bfe0a830b0c56a20b0609310a944c7d0a7c280e0a1fa6d609362f25090539cd084ce464072f7f9a0681adb404f8aa720455b239040b5797039fa6b502c61e3b0207384501701e9d01203cb5011ae94c
  | 8, 1 => 0x3ea9d6383e8e344a3e70b6583db6d5af3bec44403b6409d33b20111c3ac0c3fa3ab903833a9b4ae039a40a08394fb8b438fa1ff638b59803379bce513758d8c1367039433665029135fd664935d682b234ee810e3415ef493380ffa732b0d2f1327bf053326090e2322fe9df316461b030f8a76830ef0df92ecb0af82e8161812de250752dc2dfc42d9c2f0a2d8fa4172d85324f2c6d94d32c54b4db2c07c3d52b61d0852b1fd4852ae1f8ba2a68cb132a23fcd82a134ad929cf964b299e18fb28e43b1e28d33cda28c93b4a286ba29d27b71d742651bd622603f20d25eb3ab625b8ea7e25050bbd247c3e7f24582c84242898c823d66c0122643afd211ed878
  | 8, 2 => 0x5b0a368f5b03cc9f5aec5f875a9e160e5a659f515a5db14f5a3189ca58afec955843cc1456cab36256bc14ea555817c954faa4b6536d36bc5320374052f4ce4052c743405288adbf528778155259d3f65214412e51e8ca4851b693ab4ff417044fd860234ef8d9b44d1f0d0a4bc1e32f4bb054c54b8cf7014b7de22048c49ed048812873487a7262485d335648262bfc47b97a1f479eb2bf4747e7a84729fcca46a7880d467d24f34674aa7a45c7f056454ab35b451c491b44a1f912443d19be437dd1d54340ea8c431145a44210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b40cb005240bb7374404bf1994005044c3fb6052e3f3c6838
  | 8, 3 => 0x744b2fc673ed845973e2a59b73d65445739aba4d737eae2a72f0848b71d18b37712eded371246430709f29e0709007b3700d6a296fed42076f7703606e9f6f316ddf9bf86ddf391b6d7021b16ccba2d86c7230226c53776b6ba5f3e66ba28d866b6945db6aad1ab569a020e96990f25068cac9576810f87c67fe436466c3c21666a00faf6633c4bb65a3f96a65386bc5641f140362e4a8246256236e623d59bb61c4ca0961aab76f619d587e61437d3a612176f460de9ed75ffebdc45fe8db155f9c88fb5efb95e65ed814615e7a70745e76f40d5e46c38d5e10b92b5df314645d5a6afc5d220a4f5cf92bd15cd9d4965ccd19515c09abb45bd7019d5b104e75
  | 8, 4 => 0x8bf9ac1f8b313f378b240d1c8a59084f8a31c075887fc3178836d176873e4523873abcfc873a781287229b29869920c38679d8ee863e8dca85d3cf8784c7ef0684a4eb0984554d61843c13038379858d8335bccb82bdd06b82912c5381825f1680f867438096d1e380761e00805cdfa18033a9f37f4e6f717f4caa8d7eb1fcf27e439ce07e29b6107dc3de7e7dbe67387d8efbe07caee35a7c35fc257bf5a68f7be224367b71e4607b6994847b4f81ea7b34b1e67a915ed17a7d51517a4dbe1a7a4a86af79dacc407947844078bbf1df789c2ad678684b4e781bbe8877d54625778082467761408c76f5200b7656ba3b75f5044775ae762f757993917546e97a
  | 8, 5 => 0xa53e5d47a4df4548a493f4f9a3bc95ada32a8da4a2dc573ea2856c09a23a47c4a22ad984a1f93924a1227608a0cdf1f5a0996627a0580e3aa01ea3699fdffdca9fabd1cf9f9d36f59d99e6009d74f3089d5b548d9d4346a79c702a6a9c35912b9b2729919a1ae87b99f3538199e605dd99563c299953801d9856c76d9749932f973ed5bb971d1063971b78fa96bfd52d9631d63d95d973159598196694c20398946db52f943c37c093ef512a936e5d7d92e0a5cc92b76c1d924c0e4492251e76913ca0a890f3b9b09016997d90063eec8fd5b8278fb8059a8f50254b8f0d1f5a8e53f6198e51afca8d7050208d2ca4e58d0962348cf9d90f8cf5db518ca08ee2
  | 8, 6 => 0xc24a4dcbc2054b3fc1c7c6d9c1905420c0b1d38bc01f313fbf45b7d7be91cc00be9151c1bdadf2e6bcfa3e40bceb6dddbcd86f7ebcb47917bca76cc7bc9a7581bc61b383bb6cf243bb004d94ba7e2584b9b6b765b8a6039ab816bc4ab7f3667ab7709ca2b7687b7fb6e81122b6b9fdb8b5c96880b3a73663b38bd90ab38388a0b36f1e86b3491b5db3294770b2eae545b2b08fa7b270e6dfb1c7f7b8b1b9b89cb1aaa775b1835a13afdf0f0dae42d19aacfa78fdac857047aba938e9aba72f48ab8d39dcab5143c1aaab0016aa913bfaaa8f5ebaaa0ea173a9167427a89c5e09a87d0737a86d7689a7b45779a7451c10a69ea38aa6132c8fa5979a20a570bcdc
  | 8, 7 => 0xdb22e5a3db194a79db1011a3dacbd15ada67937ed980a4dad92f797bd909a4cbd8bf007fd8233b4ed76b586dd7575791d744e4e4d64c5e49d63718a9d5a17579d57b2f68d56e1b5dd4f48d21d4e71ac7d4950c5cd46d5c29d4555e61d4289873d3dcceafd3c2bc15d3770f2dd33a43c5d303e22ad2e7ae7fd220727dd2093797d1c2410ad170931fd157a9bfd134612bd08ef8b3cfe6e6c3cf7e006acf56029bcee4c0d7ce21b05ace077de0cdfdc547cc498e70cb9ed109caa8a944ca6f605dca5fb61aca30b375ca247a61c93813c2c8056c20c74fc98cc749d4ecc712a95cc665ab70c4fea445c4c3a943c397ce49c30c1d85c2938dd3c2797b39c25b793e
  | 8, 8 => 0xf8213c27f7c4f1aef7705476f5d284e5f5b7f4c5f50052a3f4eb2b32f4e5aef1f4abbd70f412b20ef3af6996f39a63bcf2d80fa1f2becd6af28e22a6f2301733f1551f9cf0ca0198f09436ceefa70086ef463ff4ee43f5cfedc89cd9ed4cb68cec628b55eb9a0147eb96dffceb6e52dfeb2abf7bea5ac554e9f35729e9b0e5b2e7a23e5ee7919837e7489cb8e6c9add1e6b6c017e60659a2e548998ee5439b84e4fa4eb6e4ee52bee4c3df4fe3e7eb29e3db6be9e2699555e25122e0e15a8946e144e1cae11b01c6dffc3c88dff6d8e6df80c0bcdf7e4a35df632782df333469df3041e7deea97d0ded08536dd2676c2dbfc84aadba8f6f6db9cc1d4db6181a4
  | 8, 9 => 0xff11ddb5fea82cddfe1aa226fe120a71fdae81a5fcfd74c7fc1715cdfbd7cab9fbb7c077faea3f8cfa3b72c5f891dd94f88aecd1
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc9544dabc56e85b2c2f82f95b777c4cfb398956eaa83b7faaa179779a4f402a5904481bd85e9baae7be7163e4d8b8bdc4328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe425b09a1419d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc33cc33cc33cc33cc33cc33cc33cc33ffffffffffffffff0000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000
  | 0, 1 => 0x505ffffffff00000505ffffffffffff0000ffff0000ff000000ff000000ffffffffff00ff000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ffffcccccccccccc0000000000000000f0f0f0f0f0f0f0f00000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xff00f000ff00f000ff00f000ff00f000cccc8888cccc8888cccc8888cccc888888888888cccccccc88888888cccccccc00ff00ff00ff00ff00ff00ff00ff00ff00000000ffffffff00000000ffffffffffff8888cccc8888ffff8888cccc88880000000000000000ffffffffffffffffcccc8888cccc88880000000000000000
  | 0, 3 => 0xffff0000ffff000000000000000000000000ffff0000ffff0000ffff0000fffffffffafafffffafa0000000000000000ffffffff00000000ff00ff0000000000f0f0f0f0f000f000f000f000f000f0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff0000ff00ffff00ff0000ff00ffffffffffffffffffffffffff00000000
  | 0, 4 => 0x50500000505fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffaaaaffffaaaa0000000000000000ffffffff00000000ffff000000000000cccccccccccccccccccccccc000000000000555500005555ffffffffffffffffccccc8c8ccccc8c8ccccc8c8ccccc8c8ffffffffffffffffffff0000ffff0000
  | 0, 5 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffff0000ffff00000000ffff0000ffff33337777333377773333777733337777fffffafa00000000fffffafa00000000fafafafafafafafa0000000000000000cccc8888cccc8888888888888888888888888888cccccccc8888888888888888cccc8888cccc8888ffffaaaaffffaaaa
  | 0, 6 => 0xcccccccccccccccccc00cc00cc00cc00ff00ff00ff00ff000000000000000000ffffffffff00ff00ff00ff00ff00ff0088888888cccc888888888888cccc8888f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f0f0f0f0c0c08080c0c08080cccc8888cccc8888ffffffffffffffffffff0000cccc0000ffff0000cccc0000
  | 0, 7 => 0xfffffafaffff0000fffffafaffff0000ffff000000000000ffff000000000000ff00ff00f000f000ff00ff00f000f0000f0f0f0f0f0f0f0f0000000000000000ff00fa00ff00fa00ff00fa00ff00fa0000000000ffffffffffffffff00000000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0cccccccccccccccc0000000000000000
  | 0, 8 => 0xffffaaaa00000000ffffaaaa00000000cccc3333cccc3333cccc3333cccc333333333333333333333333333333333333ffffffffffff0000ffffffffffff00000000ffffffff00000000ffffffff0000ffffffffffff00000000000000000000ff00ff00ff00ff00ff000000ff000000fffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 0, 9 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000cccc8888cccc8888cccc888888888888ffffffffffffffffff00ff00ff00ff00cccc8888cccc8888cc888888cc888888ccccc8c8ccccc8c80000000000000000ffff00000000ffffffff00000000fffffffff0f0f0f0f0f00000000000000000cccc8888cccc8888cccccccccccccccc
  | 0, 10 => 0xffffffff00000000ffffaaaa00000000cccccccccccccccc3333333333333333ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ff00ff00ff00ff00ff00aa00ff00aa00ff00ff0000000000ff00ff0000000000f0f0f0f0f0f0f0f0f000f000f000f000fffffafafffffafaffff0000ffff0000
  | 0, 11 => 0xc8c8c8c8ccccccccc8c8c8c8ccccccccf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fafafafa00000000fafafafa00000000ffffffffff00ff00ffffffffff00ff0077777777333333337777777733333333cccccccc33333333cccccccc33333333fcfcfcfc00000000fcfcfcfc00000000ff00ff00ff00ff0000ff00ff00ff00ff
  | 0, 12 => 0xffff0000ffffffff0000ffff000033337777333377770000000000000000fffffafa00000000ffff000000000000cccc8888cccccccccccc8888cccccccc88888888cccccccc0000000000000000ff0000ffff0000ffff0000ffff0000ffffffffff0000000000000000fffffffff0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 13 => 0xfffffffffafafafafffffffffafafafaffffaaaacccc8888ffffaaaacccc8888ffffeeeeffffeeeeffffeeeeffffeeeeffff0000cccc0000ffff000000000000ffffffffccccccccffffffffccccccccffffcccc00000000ffffcccc00000000fffffafaf0f0f0f0fffffafaf0f0f0f005050505050505050505050505050505
  | 0, 14 => 0xffffffff00000000ffffffff0000fffffffffafafffffafafffffafafffffafafafa0000fafa0000fafa0000fafa0000fafafafac8c8c8c8fafafafac8c8c8c8fffffafafffffafaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb33333333333333330000000000000000ffffc8c8ffffc8c8ffffc8c8ffffc8c8
  | 0, 15 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaaccccccccccccccccffffffffffffffff33333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafafffffaaaaffffaaaaaaaaaaaaaaaaaaaafffffafaaaaaaaaafffffafaaaaaaaaa
  | 1, 0 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaafafafafafafafafafafafafa00000000ffffffaaffffffaaffffffaaffffffaaff00aa00ff00aa00ff00aa00ff00aa000000ffff0000cccc0000ffff0000ccccccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000ffffaaaaffffaaaaffffaaaaffffaaaa
  | 1, 1 => 0x3333333333333333fffffffffffffffffafafafafafafafafafafafafafafafafefefefefefefefefefefefefefefefebbbbbbbb00000000bbbbbbbb00000000aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffccccccccccccffffccccccccccccfffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 2 => 0xfcfcf0f0fcfcf0f00000000000000000ffffffffffffffffffff000000000000fafafafafafa0000fafafafafafa0000ff00ff0fff00ff0fff00ff0fff00ff0ff000f000f000f000ff00ff00ff00ff00ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 1, 3 => 0xffffaaaaffffaaaaffaaaaaaffaaaaaaffffccccffffccccffffccccffffcccc00000000ffffffffffffffffffffffff0505050505050505ffffffffffffffffbbbbaaaabbbbaaaabbbbaaaabbbbaaaafffffffffffff0f00000000000000000ffffffffcccc8888ffffffffcccc888805050505050505050000000000000000
  | 1, 4 => 0xffffaaaaaaaaaaaa0000000000000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00ffffaaaaffffaaaafafaaaaafafaaaaaf0f0f0f0f0f0f0f0fffff0f0fffff0f0ffffffff00000000ffffff000000000005050505ffffffff05050505ffffffff
  | 1, 5 => 0xffeeaaaaffeeaaaaffeeaaaaffeeaaaacccccccccccccccccccc0000cccc0000cccccccccccc0000cccccccccccc0000aaaaaaaaaaaaaaaaffffffffaaaaaaaaccccddddccccddddccccddddccccdddd00005555000055550000555500005555bbbbbbbbbbbbbbbb0000000000000000cccccccc00000000cccccccc00000000
  | 1, 6 => 0xf0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff000000ffccaa88ffccaa88ffccaa88ffccaa88333322223333222233332222333322220000fafa0000fafa0000fafa0000fafaffff0000ffff0000ff00000000000000aaaaaaaaffffffffffffffffffffffff
  | 1, 7 => 0xfffffffff0f0f0f0fffffffff0f0f0f0ccccccccccccccccc0c0c0c0c0c0c0c0000000000000000000ff00ff00ff00ff33333333333333333030303030303030fafafafafafafafaffffffffffffffffffffaaaaff00aa00ffffaaaaff00aa00ffffaaaaffffffffffffaaaaffffffffaaaaaaaa00000000ffffffff00000000
  | 1, 8 => 0x5555000055555555555555555555ccccccccccccccccccccffffccccfffffefeaaaafefeaaaafefeaaaafefeaaaaffff0000f0f00000ffff0000f0f00000ff00f000f000f000ff00f000f000f00000000000ffffffff0000ffffffffffffaaffaaaaaaffaaaaaaffaaaaaaffaaaaccccccccccccccccffffccccffffcccc
  | 1, 9 => 0xff000000ff00ff00ff000000ff00ff00ffffaaaaffffaaaafffffffffffffffffafafafafafafafafafa0000fafa000000000000ffffffff00000000ffff00008888888888888888ccccccccccccccccfffffcfc00000000fffffcfc00000000ffffaaaaeeeeaaaaffffaaaaeeeeaaaa00ff00f000ff00f000ff00f000ff00f0
  | 1, 10 => 0xffffffffffffffffcccc8888cccc8888fffffcfcccccccccfffffcfcccccccccffff0505ffff0505ffff0505ffff0505ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0aaaaaaaaaaaaaaaaaaffaaffaaffaaffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa
  | 1, 11 => 0xfafafafafffffffffafafafafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffff0000ffff0000ffff0000f0f000000000000000ff00ff00ff00ff00ff00ffcccc0000cccc0000cccc0000cccc000000003333000033330000333300003333ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 1, 12 => 0xaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000fcfca8a8fcfca8a8fcfca8a8fcfca8a8aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee00000f0f0f0f0f0f00000f0f0f0f0f0fcccccc88cccccc88cccccc88cccccc88fff0fff0fff0fff0fff0fff0fff0fff000555555005555550055555500555555
  | 1, 13 => 0xffffffffffffffffccccccccccccccccffffffff00000000ffccffcc00000000ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0ffffaaaaffffaaaaeeeeaaaaeeeeaaaa00000000000000003333333333333333fffff0f0f0f0f0f0ffff000000000000fafafafafafafafafa00fa00fa00fa00aaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 1, 14 => 0xffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffffffffffffffffffffaaaaffffaaaaf0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffffff0f0f0f0ffffaaaa000000000000000000000000
  | 1, 15 => 0xf0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa
  | 2, 0 => 0x33333333333333333300330033003300f0f0f0f0f0fff0fff0f0f0f0f0fff0ff00003333333333330000333333333333ffffffffcccc0000000000000000000033333333333333333333000033330000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffffafafffffafafafafafafafafafa0000ffff3333ffff0000ffff3333ffff
  | 2, 1 => 0xffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaaccccccccccccccccc8c8c8c8c8c8c8c8ffffffffffffffffff00ff0000000000ffffaaaaffffaaaaffffaaaaaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffff0000ffff3333ffff0000ffff3333
  | 2, 2 => 0xf0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00fffac8fac8fac8fac8fac8fac8fac8fac8f0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffffffcccccccc0000000000000000ffffffffffff0000ffff0000ffff0000f0fff0f0f0fff0f0f0fff0f0f0fff0f0
  | 2, 3 => 0xffff0000ffff0000ffff0000ffffffff00005555000055550000000000000000ffff0000fcfc0000ffff0000fcfc000005050505000000000505050500000000ffffffffcccc0000ffffffffcccc0000fcfc0000fcfc0000fcfc0000fcfc0000fcfcf8f8fcfcf8f8fcfcf8f8fcfcf8f8ff00ffffff00ff00ff00ffffff00ff00
  | 2, 4 => 0xffffffffffffaaaaffffffffffffaaaa0033003300330033003300330033003300000000ffffffff00000000ff00ff00ff0fff0fff0fff0fff00ff00ff00ff00fcfcf0f0fcfcf0f0cccc0000cccc000003030f0f03030f0f03030f0f03030f0fffffaaaaffffaaaaff00aa00ff00aa000000ffff0000ffff0000ffffffffffff
  | 2, 5 => 0xfafafafafafafafac8c8c8c8c8c8c8c8ffffaaaaffaaaaaaffffaaaaffaaaaaafefefafafefefafafefefafafefefafaffffff00ffffff00ff00ff00ff00ff000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f00000000000ff00ff00f000f000ff00ff00f000f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa
  | 2, 6 => 0xcccccccccccc8888cccccccccccc8888fffff0f000000000fffff0f000000000ccccccccccccccccffccffccffccffcc000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff000000000000000000000505000005050000050500000505ffffccccccccccccffff000000000000
  | 2, 7 => 0xff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ffcccccccccccccccccfcfcfcfcfcfcfcfaaaaaaaaaaaaaaaaffaaffaaffaaffaaffffaaaaffffaaaaffffaaaa00000000
  | 2, 8 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaffffffff0000000000000000f0f0f0f0f0f0f0f000000000f0f0f0f0ffffaaaaffffaaaaf0f0a0a0f0f0a0a0fafafafafa00fa00fafafafafa00fa00ffffff00ffffff000000000000000000ffffffff00000000ffffcccc00000000
  | 2, 9 => 0xccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00005555555555550000555555555555aaaaaaaaffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaacccc8888cccc8888
  | 2, 10 => 0xfffffffffcfcfcfc0000000000000000aabbaabbaabbaabbaabbaabbaabbaabbffff0000ffff0000ffcc0000ffcc0000ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffafafffffafaf0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000cccccccccccccccccccc8888cccc8888
  | 2, 11 => 0xf000f0f0f000f0f0f000f0f0f000f0f0ffffffffffffff0000000000000000000000ffff0000fffffffffffffffffffffafac8c8fafac8c8fafac8c8fafac8c8fffffafafafafafafffffafafafafafa00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffff0000ffcc0000ffff0000ffcc0000
  | 2, 12 => 0x3333333300000000333333330000000000000000ccccccccccccccccffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffccccffffcccc000000000000000033333333333333333333333300000000ffaaaaaa00000000ffaaaaaa00000000
  | 2, 13 => 0xffffffffffff0000ffffffffffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00fffffff0f0fffff0f00000000000000000ababababababababababababababababffccff88ffccff88ffccff88ffccff880000ffff0000ffff00ffffff00ffffff
  | 2, 14 => 0xffffff00ff00ff00ff00ff00ff00ff00ffffffff00000000ff00000000000000ffaaaaaaffaaaaaa00000000000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcfffff0f0fcfcf0f0fffff0f0fcfcf0f0
  | 2, 15 => 0xff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00fafafafa000000000000000000000000f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffff00005555ffffffff00005555ffffffffffffcccccccccccccccccccccccccccc
  | 3, 0 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff00005555000000000000555500000000fffffffffffffffffafafafafafafafaaaaaaaaaaaffaaffaaaaaaaaaaffaaffbbaabbaabbaabbaabbaabbaabbaabbaa
  | 3, 1 => 0xffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc000000ff00ff0000000000ff00ff00000000ffffccccffffccccffff0000ffff0000fffffcfcfffffcfc0000000000000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000
  | 3, 2 => 0x33333333000000003333333300000000ffffffffccccccccccccccccccccccccffccffccff00ff00ffccffccff00ff00f0f0fffff0f0fffff0f0fffff0f0ffffffccffccffccffcc0000000000000000000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0
  | 3, 3 => 0xffffff00ffff0000ffffff00ffff000000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0fffffffffccccccccffffffff00000000ffccccccffccccccffccccccffccccccfffafffafffafffafffafffafffafffaffffccccffffccccccccccccccccccccffffffffff000000ffffffffff000000
  | 3, 4 => 0xffccffccffccffccff00ff00ff00ff00fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000ffff0000ff000000ffff0000ff00000000ff00ff00ff00ff0000000000000000
  | 3, 5 => 0xffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfc00ff000000ff000000ff000000ff0000ffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffcccc03030303030303030303030303030303fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 3, 6 => 0xffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000ffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000ffffffff00000000cccccccc00000000ffffffffffffffffcccc0000cccc0000
  | 3, 7 => 0xffffccccffff0000ffffccccffff0000ffff0000000000000000000000000000f0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 3, 8 => 0xfffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000fffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00
  | 3, 9 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff0033003300330033003300330033003300fffffffffffff0f0fffffffffffff0f0ffcc0000ffcc0000ffcc0000ffcc0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffccffccccccccccffccffcccccccccc00cc00cc00cc00cc00cc00cc00cc00cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x600c2c1e09819812080600c2c1d6040703602008198100c0b0682606604064060200819830080600c2c006048202e030b019810030a8502606604848100c01819822090403006106048201806050418100c018081e066048380602008358120806004160a60482006070081980a040180802006
  | 6, 0, 1 => 0x403006290981982209140201803613824100c018098120806094141060409018030b01984c1104820181660882018030a84d81208060584a0a6048201803010758480c010043e0a6040302a1303029810040188c0200611024100c0102981208018842806602830040100029812200600c2c1f6
  | 6, 0, 2 => 0x48201803108758101c018dc0236604820182a03029812081a80c2c0660403006340981981208060cc2c066048202e031081981208060586406618824100c01819812300600c5e066048300602008b982209040300621604820062d0a0198580c018083c06613024100c010ad81208018a828066
  | 6, 0, 3 => 0x882410030b051858081d80c04066048202c14030298220904030061560488018031507d874080600c04016048201815030298101c198080206604830061e0304181208060e42c06604820181a030418220904030062d6160201803030e18220904030062a604820182d03029812080185428066
  | 6, 0, 4 => 0x4820183901095812080600c8a1d6040300613030418120e198080206608824100c0b0298883e0600c2c0660600c04012181987c0c01004840a60600c2a1e09819812082080c2c06616100100c010198100c0a86826066048206a01050e187e3e0600c04066048207a030b01981208060580c3c6
  | 6, 0, 5 => 0x1210406020087d8101c018046c386238206a030101982209040300648604820182a0d019858080600c040662382018330101981240040302c066048200414128298100c0e00c2c06604820184512829858080600c2c0660482076030b0198120c018843c0660482006020a0758120c0191802066
  | 6, 0, 6 => 0x48141803270198120c018543c066048202c1a0a0198120c0700c2c0660482018150d019812082680c2c36604030062109819810040180400386048202e03010758120c0700c980660482018030e92d8120c018b43c06604830062a0f0198940c0180802066048201801248e181208060b434066
  | 6, 0, 7 => 0x8824100c0b069812300600c2c06604820180300959812552a00c2c06604030062d09819812082980c2c06604030062a0981981052018041a3860482018510b019858080600c42066040303801050e1812500600c041f60480c2c140f019812080613c2c06604820760310819862110482018036
  | 6, 0, 8 => 0x481418030b019812080613c042562e020a4030b0198100c0196c26066048a0100c018198100c01968020660400c2c14098198120c07004143860e0380602008d98480c27808021f613024100c0b0198600c2c80c020660882418030b079812080180802586048302c1e030298ae080600c2c066
  | 6, 0, 9 => 0x482008030b0198100c01990260660403006130318d812080600c3a386049880602008198100c018080261604830041e1282981208061802c06604030065f098198580801808280660482018162f019822080600c2c136160201803228198100c0b04c0c0a60483006020f075880080617404066
  | 6, 0, 10 => 0x58080600c041d6048207603010758100c0104c4a0a6048200614030418120c0b0683c066160202e0301019812670600c0401602830c002008018100c01808261d604820180303199812080609414386088b0100c01809810650600c04066
  | 7, 0, 0 => 0x24e0080600c0406700020181c018040c38700044120806008bc017001bc100c2e80c0406700024dc080600c0406700024da080600c2c067001108e080600c0406700024103e0600c2c0670002410031180428067000241035018080206700024d80c0180802067000248e080600c8a067001acd4080600c0206700024d2080600c04067000600a0c01808020070004412080600c04687
  | 7, 0, 1 => 0x24100c01808f4067000249a03010043c36700024100c019e40c38700024f0080600c040670004412080618004017000248008060040c38700024100c2e80c8a06700024180e0100434067001dc100c018080206700024ec0c3a80c0406700024100c3a00c0406700024100c01808e6067000248e08018082806700024100c391140c0a7001ac12080600c2c06700024100c008680c717
  | 7, 0, 2 => 0x2500080600c0c717000250a084200c04067000241803010050606700024100c01a080206700024105d018082806700024100c01809020670002500082680c0436700024fe08060080c0a7000241801228683c067001f812080600c02067000241803008780c717000201803011f426067001f0220904030021a700024100c01804f60670004412080600ce4457000001208060580c0a6
  | 7, 0, 3 => 0x25000801068280670002512080600c02067000201803010bc260670002410030105828067001f012080600c023870002500080600c0c107001f022090600c021e70002510080600c041d700025000c0700c0406700044127f0403006027001ac100c2c80c020670002404010d0503c0670002410870600c0c38700024100c4300c0406700025000806114340670000022090403006166
  | 7, 0, 4 => 0x24188e018780c3870004412080200c0401700024104d0600c2c06700098f809040300206700024184f010043c06700024100c118040c0a7000201803011e42606700110803e060080206700100100c010042606700025000c019143c06700024100c4680c5e06700024100c0180918067001f02209400201803700060100c3000802007001f11611048201803700024100c0122834067
  | 7, 0, 5 => 0x24100c010040c9770002500080614404067000252c0c01808021f700024100c4a80c0406700024109401808020670004412084980c040170004412080600c4601700060100c4700c04007000248e08060080c0a70002418034900522067000241803012283c067000250003010503c0670002500080613c0406700024100c0100520067000241851010043c0670023c100c0180426067
  | 7, 0, 6 => 0x601004018080200700024100c4700c041d70002500082980c04067000253e0c0700c04067000253c080600c2c067000201803011c8260670027430080600c0401700024600c010043406700024104d018046c3870027012080600c04067000441247040300602700024100c018093606700024100c01808029a70026412080600c2c06700024100c018080c987000210e0c0180826067
  | 7, 0, 7 => 0x24100c4700c6e06700024100c010580c0a70002410010d0500c38700024ec080600c8a06700024aa802a00c0406700024100c5180c04067000441208061740602700060100c0188c0200700024400c4700c041f700025440806008020670002512300600c0206700024180e018040c38700284100c0180802067000311c03010782606700024100c018094006700024100c018580c1f7
  | 7, 0, 8 => 0x12080600c041d600024ec0801808280670022c220904030041a70002500085280d4806700024100c5680434067000241017018048a0670002500300600c04067002b012080600c0406700044120c01004341e700024100c01aad5406700024100c019140ca97001ac100c540043406700024100c018080ca7700024109f0600c0406700024100c5300834067000254a03520043c067
  | 7, 0, 9 => 0x1ac1803540043c067000241803530083c067000241803010796406700025000c010780c0a700024100c01915540670002406010a0780c38700024100c278040c387000209a0301004263670002418b10180802067002c012080600c0406700200ae080600c0406700044128004030041a70002410af0600c0406700060100c018048a0070004412080600c0416700024100c27ab802067
  | 7, 0, 10 => 0x301c030100426067000982209040311c027001ad00080600d50067000256c0c01808020670022c22090600c041e700024100c019140c2b7000241803568043c0670002418b501808021f70002410b40600c04067000601003010042800700024100c01a280c3870002500080600d66067000250008018500c38700024100c288040c38700020180122868260670002018030084c0c717
  | 7, 0, 11 => 0x1208060084a0a600024400c018048a1f7002ec220904030060270002574080600c0406700098120c010043c0670003006012287826067000241003010500c2b70002572080600c04067001f022080600c021370002004010d050260670002500080600d5a0670004412800600c041e700024100301051540670004412b8040300602700024100c010056e06700020480c4700c04067
  | 7, 0, 12 => 0x24100c018583c06700020188e0184c0c38700024100c01809820670002500080600d7c06700024400301004281f70000c04010a0782606700020184f010042606700024aa54018040c3870004412c004030060170009812800403004067002fc12080600c2c06700200100c01914260670002418035f0043c067000241003010057a367000991609040300406700024100c0180578067
  | 7, 0, 13 => 0x209a1c018080236700024100c6280c040670002510c40600802067000441208060043438700024100c0185826067048201802008003e0a8000240a0c010043406700024600c018040c387000248008618080206700024100c010680c257000201803010058406700200100301050260670002410031b8042806700020185101004260670009822090424c040170002500080600c42067
  | 7, 0, 14 => 0x2592080600c04067000241003010059006700024100c018098e06700030380e018080206700060100c01004000a70017100082900c040670002500080601814387000241803010780c257000441276040300602700024100c01b180206700020480c018048a067000982209040300245700024104d060041438700170a403010043c0670002418010f01814387001f012080623806067
  | 7, 0, 15 => 0x4412080600c04aa700024100c6680c04067000214a035200426067000c018030100426067000201803010059806700044128004030063870002500050600c040670022c220904030063870004412080600c04cb70004412080b80c04017000204803010042806700328100c018080206700024100c012a80c0a7000982209040080214700154a803010042606700044120c018043c387
  | 7, 1, 0 => 0x350180301005a606700024400c010043e0a700024100c2900c2c0670003004010f04c0c0a70004412080600c042b70002418d2010043c06700024100c01809a206700024100c0087c1438700024ec080b80c0406700044100c010043413700024100c01b408a0670002410354700c04067000981208060040c387000219e03010042606700020181c01808020670033812080600c04067
  | 7, 1, 1 => 0x2418022f0043c067000441803010043c13700024108e019142806700024100c391143406700024100c019c80c717000201803530082606700024100c01b5c2c06700025ac080600c0206700200100c0104c0c0a700024100c1b8040c0a70002006010a04c0c387000250008063480406700025aa080600c04067000248008060080206700020181c2880802067000241803011a03c067
  | 7, 1, 2 => 0x2592300600c040670002418036d805b4067000241860010043c067002ec4c1104820180270000012080605834066001f01208018042806700024ec080600c041d700025000806008bc0670004500080600c041370004412080600c6e01700364180301005b00670002440080600c2c0670022c22080600c04137001107c0c01ab4020670002500080600c5a0670002018035680426067
  | 7, 1, 3 => 0x240a0c018040c38700020480c010040c0a70002018035f004260670002018df0180826067000207c0c2e80c0406700024100c198048a067000250008061800406700024100c018184a38700024100c6f00c2c06700025ba0c0180802067000241803391143c0670002458080600c0406700024fe08060083406700024100301005b806700098100c0100426067001701052018040c387
  | 7, 1, 4 => 0x24100c118043406700024100c018041a387000249a0e018080236700024100c7280c040670004412080600dc80270004410240600c0401700024fe0c018083c06700024100c01005c606700024100c2a00c2c06700025127f040300606700025120806238060670002500080600dc406700000120c018583c0660002410e10600c2c067000241035018048a06700024100c01809c0067
  | 7, 1, 5 => 0x44100c018042638700024100c018040c71700024100c01805d63870002410ea06008020670001418030100426067000248e08060083406700024100c7480c040670002018030104c0c257000240803010043c06700024100c018a80c1f70004412e8040300602700024100c018580c00700024100c019a00c387000201801098181438700024100c01809ce06700025cc0c0180802067
  | 7, 1, 6 => 0x1f02209040300601700024100c300040c3870002410350d808020670002500080600d56067000248e0c018083c0670002500080600c46067000250008018582806700025da080600c0406700024180e0180802067048207c0c19808020680004412080623806457001f01208060040c0a700024100c01bb004067000241803118043c0670002500080200c0406700024100c2f0040c387
  | 7, 1, 7 => 0x241035010040c0a700024100c018080cf0700080480c01808021f700024185d018083c06700024100c018040c0b700024100c010583406700024100c4700d5c067000201803011a02606700024100c7797802387000251208018042806700021dc0c01808020670022c12080600c8a0670002018d2010042606700024180e28808020670004412084700c0414700024100c01a308a067
  | 7, 1, 8 => 0x24100c01bd80206700025000c010683c0670004412081a80c04017000241803010583c067000250a080600c2c06700024100c01a6c8a06700025ea0301005e806700025e6080600c2c06700024aa080600c2c0670004412087903004017000253c0c4700db6067000441208060cc0401700045e209040300401700024fe080600c0c3870002018022f004260670022c12080180828067
  | 7, 1, 9 => 0x2510081e8080206700024180301005fc067000212c0c018080200700024100c4700dde38700024100c01809fa06700024100c01bbc2c06700024100c7e00802067000241004018040c387000201803013ec2606700020180301005f40070002018030084df2067000241001228500c0a7000201803391142606700024100c01809f006700025ee0c01808020670002018600100426067
  | 7, 1, 10 => 0x24100c8080c0406700025120c01b6c02067000248e080600c0c38700044fc09040300601700110fe3e0600c04067001fc100c0180826067001107c0c4700c0406700024100c018580c36700024180301006000670002440080600c0425700024100c009140c3c7000441208018048a147000250008060580c0a7000b110080600c0406700024100c01005fe06700000100c0185826066
  | 7, 1, 11 => 0x24100c2e80c0c38700024100c019e4540670022c1208060080c0a700024100c018060a0670002008030100426067048201803010040d048000241003570042806700024100c01806060670017012080600c2c067000251208060040c0a700024103d018048a06700024100c8123804067000241002008500c3c7000441280040300616700024600c01808020670006010350180802007
  | 7, 1, 12 => 0x98f811048201801700020190b0180802007000241041018048a067000141803010040c0070002614080600c0406700024100c018582806700024600c8480c0206700026100c01808020670002418010d0780c387000253c036d804280670002018031180426067000201803450542606700024100c018060e06700024100c0180964067000441289040300601700024100c8300802067
  | 7, 1, 13 => 0x901803010040c1f70043c130e0600c04017000261a080600c040670002410037780428387001107c0c018048a067000981208060080206700024100c010695406700024ec0c018083c06700024104d01808020d700024100c4700e18067000b0100c4700c0406700060100c0100434007000250008060680c3870008812080600c040670011c100c018082606700024100c0080014387
  | 7, 1, 14 => 0x44120801004280a7004447c0c018080206700024100c01854260670002500080b80c040670002018034511426067001107c030100428067000601803010043c00700025000c018780c38700020185d018082606700024100c880080206700024100c018580c257000242e03010043c06700020181c4700c0406700024100c6f80c040670002410a50600c2c067000441208060048a0a7
  | 7, 1, 15 => 0x24100c8b0080206700024100c570040c0a7000241803010780c2b7000262a0c0180802067000200602450502606700024100c8a00c0406700024100c018184a10700024100c898080206700024400c01004341f70003004010d0782606700024807f0403004067000241003013042806700024800806238040670006100080600c040070000058080600c0406600024100c01006240a7
  | 7, 2, 0 => 0x45580904030060270002500080600c041d70004412080600d5c017000253c0c6d8040c0a700024100c010062e0670002510080600c2c06700024100c010040c497001ac12080600c5e067001ac600c01aa00206700044120806008023c7000203803010040c3670004412a2040300401700200100c01068260670023c1208062380606700024100c1b804340670002018030105826067
  | 7, 2, 1 => 0x24100c018080d1e7000263a0c018080206700044129e0600db601700024100c0180a3806700025e6080600c042570046c7c0c01808020670002500200600c041f7002001803010782606700025100c8d008020670002418031b8043c0670004412081e80c040170004412080600c0238700170101c018080206700024100c8c80c2c067000263003010043c067000240a0c0180802067
  | 7, 2, 2 => 0x241124010040c3c7001107c0c010040c0a700024100c019e48a067000248008060048a067000203803010042806700024100c0148c0206700024100c010064406700024100c9080c0406700024ec080600c0c387000241803010064006700024100c778041438700020480c010043406700024100c018083e2b7000263e0c01808020670002500080600c6e06700020181c018048a067
  | 7, 2, 3 => 0x98220940020180270002018024504c0c0a7000200803010040c00700044883e0600c04017000241003011e42806700024100c01aa80c38700099161104820180270002480080100428067000901803010043c06700098220906008021e700060100c018040038700024100c8c80c04067000250008060084a0a7000241003010bc280670004412082080c04017000241017018040c387
  | 7, 2, 4 => 0x11c100c018080c007001f01208060043406700024180e4700c0406700024400c01ab8021f7001d8100c018082606700044100c0180914137000201803014a0260670049c12080600c2c067000241003520064c06700024100c4700c0c717000201803010064a06700024100c01818563870023c120801804280670002410870600c8a0670002018010d04c0c3870020010240600c04067
  | 7, 2, 5 => 0x265c080600c04067000241c03010040c36700024100c9680c04067001f0120c018043c067000201803012a8260670002658540180802067000241003011c82806700200100c0184c0c38700024188e019143c067001f02209040311c03700024100c0100656067000202e030100426067004a8100c018080206700024400c018043e3870003006010f04c0c3870002410030100652067
  | 7, 2, 6 => 0x24100c0180a6206700020480c01ab80206700024104d018048a367000241035010043406700024ec081d80c0406700024404101808021f70002411300600c0206700024100c0180a5e067000248e080600c2c067001f0128004030060670000012080600c0c1060002018030104c0c2b70002614050600c0406700020181c010040c0a7001f116090403006067000251c03010503c067
  | 7, 2, 7 => 0x23c1208060040c0a700024100c01a282a067000241833010043c0670004412089a830060170004412080600c042f700024a8030100668067000201803010066732700080180301004261f700020480c018040c38700024100c011e40c0a7001d858080600c04067000982209040300238700170120e018080206700044100c0e00c0401700020a403010040c0d70033822090403006027
  | 7, 2, 8 => 0x204841018080206700025000806058340670002500080600e6e067002fe6c080600802067000241c0301004280670002500081a80c040670023c22090403006017000247e080600c040670004412080600c04797000250008060cc040670002410012286828067000246a03010043c067000241003008500c717000441240040300401700024180e018048a0670002018031b80426067
  | 7, 2, 9 => 0x2512080600434067004ec100c018080206700024100c01a288a067000250008019142806700024100c288048a067000982208060080213700024100c01ce8020670002510080600c4206700024100c011c80c0a7000240601228503c06700024100c278048a0670004412089c83006027000441208438300602700024600c4700c04067001f022090400c021470002670080600c04067
  | 7, 2, 10 => 0x24100ca100c0406700044120c4700c041e700024a803010040d41700024100c01be08a06700500100c01808020670022c120806008340670002410030122828067001ac100c4700d500670011012080600c2c067004fc12089f00c0401700024108e018500c38700024100c01004840a70004412080600c0472700024113d018080206700025000c018583c0670002418030087a78067
  | 7, 2, 11 => 0x20188e01914260670022c120c018083c06700024100c008181471700024100c198040c38700024100c4200c2c0670002512800403006067000241146018080206700024aa54018048a06700020181c018dc020670002018030104c0d45700000100c018542606600025120c018043c0670002018020084e88067001708e080600c0406700024100c4700d5a06700024100c01d0c04067
  | 7, 2, 12 => 0x24100c8480c2c06700024100c0180a9606700024100c4700c42067001f0100c018042606700024100c0180a94067000201803015242606700024180e010040c0a700024100c0180a9006700024600c018048a067000241035018040c38700024d80c018040c38700024100c0180a8e067000250008060e4040670002570080600c0406700024400c01808f21f70009812080623804067
  | 7, 2, 13 => 0x24ec080600c2c0670002580080600c0206700024100c01806a238700044120c0700c0401700024600301004280670002500080600ea0067000241801228780c0a7001f0220904030020a7000201803a78069c067002ec12080600c04067000248203010040c1f7000211c030105026067000441208060048a1a7000229a0c018080206700024100c0180a980670004412080600c02717
  | 7, 2, 14 => 0x4412800403006457000250008010500c0a700024100ca980802067000f81803010040c4270022c220904030064570000012080600c4206600024100c5700434067000201833010042606700044120c018048a1e70002404010a0780c0a7000981208498080206700024d40c01b6c02067000250008061140c0a70004412080100434147000240a0c300080206700024100ca900c04067
  | 7, 2, 15 => 0x253c0c6d80434067000441208062380638700024a0080600c0406700024100356804280670004412080600c2c067000240a0c4700c04067000241802008780c3c700044120301004281e70004412080613c0401700024100c018595406700026aa0c0180802067000206a030100426067001ac10035400428067000241003530082806700024100c018080354700024100c012280c0a7
  | 7, 3, 0 => 0x57412200600c0401700024100cae00c0406700026b640040300406700024100301006b406700024100c01d6402067000241803570043c06700026b00c01808020670004412080600c048a7000250008060080c3c70004412800400c0414700024100c0180a5006700024100c0180803577000441208061440401700024100c0180aac067000981208060048a0670022c22090400c04147
  | 7, 3, 1 => 0x24104d018dc0236700024100c69238040670002411600600c040670002410035f004280670002500081e80c0406700024100c7780434387000240a0401808020670022c12080600c0c38700024195f010043c067000253c300600c020670002500080600d5c06700024100c01808035e700098120801004280670002006012285026067000247a03010043c06700024100c018080ca97
  | 7, 3, 2 => 0x24100c01806c2067000241803778043c387000248203010043c06700024180e018dc02067000206a52018080206700044100c4700c04137001701052018048a0670004412552a00c04017001107c0c010043406700024600c010040c0a7000240a0c0188c020670002018030105426067000253c800600db606700024100c96b480406700200100c01858260670002411100100428067
  | 7, 3, 3 => 0x206a1c0180802067005947c0c01808020670002410010a018143870000012080600c5406600024100c0180ac80670002500080600dde3870002500082080c04067000240a0c018048a0670004412085280d4801700111123e0600c0206700020180245068260670004412300600c0401700024100cb18080206700224100c018042606700024100c01006c40a700024100c019140c257
  | 7, 3, 4 => 0x4412080180428387002ec4c0904030040670022c220904030040a7000240a03010042806700024100c568040c0a700111003e0600c040670000012080600c5a06600024400c27808021f700044120c010043c0a7000241003010500c25700024111801808020670022c100c018082606700020180354006ce067001f012080600ecc017001ac100c540040c0a700024100c530080c0a7
  | 7, 3, 5 => 0x2018012284c0c0a700024180301006dc1f700024100c0180ada0670004412080600d5a0170049c8e080600c0406700024100c288dc0206700020a40301006d806700024100c01806d638700024100c0180ad406700044d6080600d500170002411690600c2c0670004412080600d4c02700044128004030040a7000300602450782606700024100c00818703c700024180301006d0067
  | 7, 3, 6 => 0x20480c018080206700020181c0100434067000982209040300401700024100c2f0048a06700044100c018048a1370006012080600c2c0670002004010a04c0c0a70002410d201004280670002418020087ae406700024100c3008c0206700024100c018080c1d7000441208065c40401700026e008060080206700024103d018040c38700024100c01914d006700110180301006de067
  | 7, 3, 7 => 0x24100c4700c4606700024100c018080d75700024100c011e434067000b100080600c0406700024100c300048a0670002018020084c0c3c7000441003010042813700024104101ab8020670002500081d80c0406700020480c27808020670004412080600d7c01700024180301006e8067000241003011a02806700024104d198080206700024100c01b400c71700024100301006e6067
  | 7, 3, 8 => 0x200100c0e00c0406700024100c01de0020670002480890403002067000241177018080206700024100c018080d4570000012080600c2a066000241803010bc3c06700024ec080600c420670023c120806004340670002019760180802067000201803570042606700026b6080600c0406700024600c01aa002067000303803010043c06700025d0080600c04067000241041018040c387
  | 7, 3, 9 => 0x2410040188c0206700024fe080600c8a06700024117b0180802067000241803011e43c06700020180301006f40670027818036d8042606700044b8082900c04017000441208060041438700024800c010043c067000240a0c010040c0a700024100c0180af2067000241003391142806700024100c01809a0067001107c0c018040c387000207a03010042606700024100c010184a0a7
  | 7, 3, 10 => 0x24100c01e008a06700024fe080180828067000247c0c01ab40206700024100c011c83406700022fe0301006fc06700024100c018080d7d700026e0300600802067001f012080600c020670004412050600c0401700024100c0180a9206700000120801858280660002018034504c0c3870023c120c018043c0670004412080600c04257000248080040300406700024100cbe00c04067
  | 7, 3, 11 => 0x3c41208060080206700024100c01808038a7000241803011c83c06700024180301007138870061f0c080600c0401700024100c0180b0a067000f818030100708067000241004018048a06700024100c0180b06067002e4100c01808260670002018037780426387000208203010042606700024100cc100c042b7000250e0c018083c06700024100c0180b020670023c12800403006067
  | 7, 3, 12 => 0x44100c01004260a70004412080634804017
  | 8, 0, 0 => 0x24100c0180b1a01034000100c0180802140981a0000904030060200e300d00004820181c01808020680002716080600c02061c400000090400c02450a019c006b04820188e018080d000048214a0c018040c38800024fe081f030060203400012081f0311c030101a0005c0403006020084c0d00004820180301005b406800024100c01d3c04010340000009040d4060200819c000904030060200ccc0d0000403006025200426068
  | 8, 0, 1 => 0x24100c01808036e034000000944820180300819c00085283006020084c0d0000c024100c010040c0a800024100c0136c02060540001288040300601030e20012704a00100c018080d000000441208062380602700024100c4700c044503400012080600c058f0081a00009046381803010040d00004880100c27808020680002018030100426061c400000094002018030b019c00090600c04010f3600d00004a78100c01b6c02068
  | 8, 0, 2 => 0x1208060048a06053800d6090400c04010a01a000090403006020081885000048207c03010042806800024104d06238060203400012080600c04010364e0006b048201803009140d000048201803010072406800044300904030060200c00088081f03006020081a000110482018030136c030000022c12080600c0406700024103e0600c024503400013910403006020081a00009040332003010040d0003e024100c0180802068
  | 8, 0, 3 => 0x24100c0180803970340000009040300401030f1c0026048201803010040d0000004412080180802147000241003010048a1403400012080600f2c020081a00009040311c03010183f00004a78100c4700c0406800024104d0180802061b4000001104820180300915c00000482004010a01814e00048232a0c018080206800220100c018080213034000120cca00c04010f01a000094011c100c018080d0000482018030100712068
  | 8, 0, 4 => 0x24104d01808021403400012080600f32020081a00009040323403010040d000048207c0c010040c0a800000129e0600db601033800123e0600c04db0081a0001104e18100c0180803000358253c080600c020680000012081e80c040103380012082683006012281a00009400201803010580d00022024100c0100434068001f0220904030060103400000090403006ae00819c005c048209a03010040d000cc024100c0180802068
  | 8, 0, 5 => 0x61c12080600c040103400000090403006ef008e1c000904031bc035f0040d0000002410410180802067000253c080600c024503400088094002018030101a00011048207c0c018080300004823360c01808020680043c220904030060200c00012080600c0401b381a0006b048201802008181500004823340c4700c040680059412080600c040103400088090600c04010f01a00009448201803010040d00004bd41803010043c068
  | 8, 0, 6 => 0x25000806424060203400022090403006020091600009040311c03010780d0000482018d2018080206800000100c018091413033800120c8480c04010f01a00011048221c0c018080300000044120806008020a700024100c010048a0605400012080180802140307e00009400201884018080d00004a781003010042806800000883e0600c040103380338090403006020081a0001135824100c0180803000048201803009140c1f8
  | 8, 0, 7 => 0x44120826830060200c00012080600c04010368200011048300602008780d00022024100c018040c38800024100c4700c042f034000139f0403006020081a000bf04a20100c010040d000048209a0c010040c0a800024100c018080206b1400012080623806025401a000093b200100c018080d0000403006020084da606800024100c4700c041303400022090403004010d01a0000904030060200e780d000048201803010073a068
  | 8, 0, 8 => 0x12080600c042f033800129e0403004010302a00009042581803010040d000d2824100c018080206800000100c0e00c040103380012080600f48020081a0006b048201803540040d0005f824100c018048a06800024100c0700c040103400012080600c04017d01a0001104a00100c018080d000d1824100c018080206800024100c018048ba203400012800403006025501a0008b08824100c018080d00004823420c0180802068
  | 8, 0, 9 => 0x24100301004281e034000008f04820180300819c013f048201803010040d00008824100c01808021f800024100c8480c02061c400012080600c02450981a0000904030060200e100d000088253c080600c040180000012080600c0479033800138b0403006020081a000090469c180300818710000002480080600802067002fc120801808021403400012080669806020081a00009040300601228780d000048201802008183e0a8
  | 8, 0, 10 => 0x201909018080213034000120806009b6010d01a000090413418031b8040d0002e024105201808020680004412080600c02061c4000120c01a4804010f01a00009040321603010040d00000024100c01808e4067006a412080600c040103400350090403006020081a000090400c04a8008500d000048214a0c8480c020680000012084383006020338001220040311c030101a000090400c04010a04c0d0002202018030100426068
  | 8, 0, 11 => 0x601280040300602034000123e0600c04010307e00009040311c03010180100004a00100c01809b60680000012082680c04011b3800120806008021e0302a00009100201803009140d0000c0241803010043c0680002418030136c021e03400012081803006020081a00009040300602008181b0000482018b5018080206800024100c2900c024503400012550415006020081a00000048311c03010780ce000c024100c0100434068
  | 8, 0, 12 => 0x17012082a00c040103400012080600950010302a00009044b01803010040d00000024180e018080206700024100c6f00c024503400022090403006020087a00009100200602008500d000048201803010075406800024100c01004260605400022080600c04010981a0000904030060200bac0d00004820180301005b006800024100301004298c03400000090403002450d019c000004820180300818e2e0008afc12080600c04018
  | 8, 0, 13 => 0x24100c018080334034000100c018080213034ca000000480c04010a0780ce000482018ef011780206800000128004030064503380022090403006025400600009043780602008500d000048201854018048a06800000120c018048a1e03380012087083006012281a000090403007ac010040d00008824100c018080213800000f81104820180300b80356090403006020081a0009d048201803010040d0000002410020086828067
  | 8, 0, 14 => 0x1ac120806008021a0340035e090403006020081a000090400c04010a01801000048201803010064c06800024100c0180802d30340003009040300601030e2000092a820188e018080d000048201994018080206800024103e06008021a03400013ae0403006020081a000090600c04010f3d00d000048201803009140c00800024100c0180803ad034000000904030060245019c000004a001003010500ce0000024100c4700c0c387
  | 8, 0, 15 => 0x12085280d4801033800000918030060200819c000936a00100c018080d0000882440080600c04018001ac120c01808021e0340001280040f818030101a00009040300602d80040d00000020188e01808260670002410050600c0401034000123e0600c04010f01a0000904030060122e5c0d00000024aa54018080206700024100c4700dde0203400012200403004010302a00009448207c0c018040d00008824100c2900c04018
  | 8, 1, 0 => 0x24aa080600c0245034000000940020180203029c00000482006010a01870e00048201803016c4020680004412080600c056600c00012080600c0401b781a000110482018de01808030002e024100c4700c0406800000120c010043c0605380030080600c04010981a000080600c04db0084c0d000048201803010040d418001ac1280040300602034000001104820180200869c0009040300401228680d000048201803010040c718
  | 8, 1, 1 => 0x24100cd980c040103400012550400c04010a01a000000882500080600c04e00048209a0c01004340680002500080600c0445034000008b08824100c01809c0000048201803568040ce0004823640c018080206800044120806150060200c00012087a83006020081a00000088241803010043ce000882410e10600c04018000241803010048a1e034000f8110482018030100600000358201803540040ce0000024100c01a9804067
  | 8, 1, 2 => 0x2411a70600c0401034000000801808021409819c000904294188e018080d000049341803010043c0680004412080600c040100400000090403006be00819c00090400dde02008500d000048201803009140c368000241803010043c91034000002604820180200819c00000403006012284c0ce00049a8100c018080206800024100c4700c04061c4000117f0600c04010981a000090403004010300015000048201803778048a068
  | 8, 1, 3 => 0x253c0c01808021e034000005c04148060200819c00000482018010302870e002e0241003010042806800098220904030060200c0002209040327c0301006001b5048201803010040d00035824100c018040c38800024100c0100434060fc00012081a83006020081a0000904033048e018080d00004ed0100c01808020680017012080600c0245034000129e0403004010d01a00009400209a0c018080d000048207c0c018040c388
  | 8, 1, 4 => 0x276c080600c040103400040081203006020081a0000904030060200db00d00004954100c010040c0a8000207c0c01808021303400012080623806023401a00009400201803010183f0000004412080600c02387000253c80040300602034000000902830060200819c000904030b203010040d00004820188d4700c040680000012080600c040612b80012080600c02450a01a000090600c04010f0183f00004cd8100c0180802068
  | 8, 1, 5 => 0x61c220904030060200c0001208268300601030e2001b8048201803010040d000048214a03010042806800000100c01004260605397012081f03006020081a400000482018d2010040ce0904030060200818001f900024100c77808020605400088090403006ad0081a0001104954100c0180803000048201803db808020680002410a50600c02450340001208018080214030e20006b0403006020084c0d000048200602008500da08
  | 8, 1, 6 => 0x12080600ce445033800129e040300601030e20001104820180301290030000c024100c018080200800024100c01004341e03400012880403006012281a000090600c04010f01b110002e024100c010040c0a80004412080600c04011b400000110403006020084dc0009046e41803010040d000040300602009142606800024100c01808020699400030080600c04010300200011048201803778080300000024100c01808d0067
  | 8, 1, 7 => 0x127f0403006020338001240040f818020081a000090403004010302871000048201803490080206800000000904030061603300013bb0403006020081a00009100300602008183f0005f82500080600c04068000209a0c01808021303400012080600950010d01a00009440200602008500d00004823740c018080206800024100c018040c1f1c4000120806008021a0981a000112e024100c01808030005f8241803010043c068
  | 8, 1, 8 => 0x12080200c040103380013bf0403006020081a0009e0403006020084c0d00004830a803010040c1f800024100c018080206df400012800403006025401a000d9048300602008780d000048214a0c010040c0a80004412080600c04011c400012800403006020981a000090600c04a8008780d000040337a0301004260680004412080600c04010a4000120c01808021e0981a00009040300602de0040d00004a00100c018083c068
  | 8, 1, 9 => 0x24185201808021e034000104d0607006020081a00009e00201803010040d00004880100c010043406800024100c8480db6010340001208bf83006020081a000081f030060200818010009f84412080600c0401800000124704030060203380012081203006020081a00009040311c5d018080d00000024100c0188c020670009822090403004010340002209042941803010060000904030060200af40d0000403006020084c0c1f8
  | 8, 1, 10 => 0x2410030100429ad03400012764402018030101a0000940080100c018080d000000241802008683c06700024100c0180426061c400012200600c04010f01a0006f04820188e018080d00004f04100c018080206800000120806174060203380012081a80c0401030020001104a20100c0180803000048201803008780c388000250008061480602034001a8080600c04010981a000bf048207a03010040d0005f824100c018040c388
  | 8, 1, 11 => 0x24100c0100434060040021e090403006020081a000080600c04010f04c0d000048201803011e40c1f800024185401808021e03400012e10600c04010f01a000094002018de018080d00004a2010170180802068002fc100c01808021303400013c20403006020081a0004404820188e018080d00004831bc03010043c06800000128004030041a033800120806238ea030101a00009c30201803010040d00000024100c018082c067
  | 8, 1, 12 => 0x2500080600c04060040001276040311c030101a00009044381803010040d000048201803010040d518000241803010043c0600400013c40403006020081a000090600c0401c48780d000048201852018040c388000201803012a0021303400012080600c0245031c6001c3048201803010040d0000403006020084efc06800025000806150060203400000094003006020f019c000940021c20c018080d00004880100c01808021f8
  | 8, 1, 13 => 0x127604030060203380012086203006020081a0001104820188e018080d00004c44100c018080206800024100c6f00c02061c4000124d0603806020081a00044048200602008500d00004a20100c8480802068000201803a78080213034000000904030021a030e1c006b048201909018040d00004030060200ccc260680002440080600c02061c400088090403006012281a00009047141803010040d00004880100c01ab802068
  | 8, 1, 14 => 0x1ac12300600c0401034000100c018080213a701a00018048141803010040d000000241017018080206700024100c018080206e3400012080640806020081a0000904030a8030081871000048801041018080206800000120c018043c061c38001208708300601030e200009040332003008187100004820188e018080c2b800024aa0806008021a034002ba090403006020081a000080614806020084c0d0002e024100c1980802068
  | 8, 1, 15 => 0x2410030100429c803400012554002018030101a0011b048201803010040d00000024100c018080c2b700024100cde80c040103400012088480c04010a01a000000403004010d04c0ce00048209a0c288080206800024aa0c01808021e034000000904030060255019c000904031de02008680d00010020180301004260680071c12080600c0401034000001804030060200801c000004a00100c0181870e00048201909018048a068
  | 8, 2, 0 => 0x100080600c0413033800000904030063700819c0011048201803009140d000048300602008780c3680002500080600dde0203400000091003006020087dc00080615006020084c0d0002e024100c01004340680002411c90600c0401034000000c01808021e09819c00087083006020084c0d0000483006ef010043c068000250a8004030060203400012080600c0206000e2000080637806020084c0d00004bcd00080600c04068
  | 8, 2, 1 => 0x24100ce500c0401034000120806008021a030e20005c04a00100c018080d00004b50100c018080206800020180301004260600400012400403006020081a000090403006020081ad70000891012080600c04018000601208061800401034000b8090600c04010f01a00009400201803012900d000048201803010040d128000441208018080214034000120c0180948010f01a00009400201803010186d00022024100c010040c0a8
  | 8, 2, 2 => 0x254a0c01808021e03400012080600dde01030e20000904030060200e880d00004a00100c018080c38800044120806424060200c00012080600c04010362200009400201803010500d000048300602008780c38800024aa080600c02061c400012085283004010d01a0001804820188e018080d000048300602008503c06800024100c4700c04db034000000812030060200819c00001304412080600802e0004823960c0180802068
  | 8, 2, 3 => 0x110123e0600c0401034000007c04820180300819c00550403006020084c0d00004f38100c018080206800044120806008020605400012080600c0245e681a00009400201803010184b0000c024100c0188c02068000001208062380645033800100c2900c04010300200009400214a0c018080d000048201803008186c3880073012080600c04010340033809040300601030e2000000403006010981870e000c02410040180802068
  | 8, 2, 4 => 0x48201803008500c3880002018030100426061b400030090400c04010a01a0000944200100c018080d0000482006026d804280680073c12080600c040103400012080600c048a0981a000080600dde020084c0d00004a201803010043c0680036412080600c040103400030090403006012281a0005c048201803008187100000024108e0180828067
  | 9, 0, 0 => 0x2e024100c01808020680482018030129002068048201803010040c3680002018030100426067048201803778080206804954100c018080206800024100c018040c387048201803010040c0080002500080600c040670482018540180802068000241803010043c06704821c20c01808020680482018de018080206800024100c010043406704880100c01808020680482018520180802068
  | 9, 0, 1 => 0x48201803010048a06800024100c010040c0a735824100c0180802068048207c0c0180802068000241003010042806700024100c018048a0670c024100c01808020680482018030136c0206800024100c4700c0406708824100c0180802068048201909018080206822024100c018080206804a20100c0180802068048214a0c0180802068048201803010040c3880482018030100428068
  | 9, 0, 2 => 0x48201803012a0020680482018030100426068048201803010043c0685f824100c0180802068048201803010040c1f804a78100c0180802068048209a0c01808020680004412080600c04017
  | 10, 0, 0 => 0x24100c0180802067
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 58
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe01f03fff80780f0ff0e1bc3c0cfffffffffffff000000000000000000ffff00000ffff0000000000ff00fc00fe0000000fff8000000000003f001ff8ff00ff07bfc0cfe0e00000f9f87f0f0f0e67c3cfc1c1ce38ce5c66ccccccd57332aaffff00000000000000000000000
  | 0, 1 => 0xe3e3fffffffff000000283fffff0000ffff00000000000003fff00fffffc00fe00000000000000000ff00fc00fe0000000fff83fff0fe0e00000f9f8700000000000000000003f001ff800000000000000ffff000000000ffffffffc000000000ffff00000ffff00003ffff0
  | 0, 2 => 0xfc00000000000ff003fff0f00000000e1c06f0f0c0c47c3cf800000000f9f87c0c0c0c47c3cfc00ff03ff01fffffff0007c000f00000fffffffff000000003fffff00000000e1c06ffffc0c47c3cf80000000000000ffffffffffffff00000000e1c0600000000000000
  | 0, 3 => 0xffff0000000000000000000ffff0000fffff0000ffffc0000f1c1cffffe5ffe00000000000000ffff0000000000000fff800000000000000000000000ff003fc00ffffffc0ffe00700ff00f8403f30ff0003ff01fff0000fff80000f0fffffffffffffffffffffc00000
  | 0, 4 => 0xe3e300001a001ffffffffffffff000003f001ff8ffffffffffffff1c1cffffe5c6600000000000000ffff000000000ffff0000000000e0e00000f9f87f0f0f0e6400000e3e300001a399ffffffffffffff00000000e1f86f0f0f0c67c3cfcfffffffffffffffff00003ffff0
  | 0, 5 => 0xe1f86f0c0f0c67c30ec0000ffff000000000ffffc0000fffffffff1e3f90f0f3f3b83c3071c1c000000000ffffffd7c000001c1ce3fce5ffe0000000000000000000000e1c06c0c0c0c47030a800000000f9f87c0c0c0c47030a800000000e1c06ffffccd57ffffa
  | 0, 6 => 0xe0e00000f9f870000f0e03c3c0cff00fc00fe00000000000000000fffffc00fe0000000fff83fff0f00000000e1c06c0c0c0c47c3cf80000000000000ff00ff07bfc00f000003f001ff8f000c0043c00c800000000e1c06ffffffffffffff0000000000000ffff00003c3cf0
  | 0, 7 => 0x1c1cffff00000ffffffd7fffff00000000000000ffff0000000000ff000000000000000fff83fc00ffffffc0ffe007000000000000001c00fc00e40000000ffd03fff0f0000fffffffffffffffffc00000000003f001ff8ff00cc053fc0cae0e00000f9f8700000000000000
  | 0, 8 => 0x1c1c000000000ffffccd54000001f1f000006078f0f00f19bc3cf31f1fffff060780f0f0f1983c303ffffffff00000fffffffffffff0ffffffff000000000fffffffff0ffffffff0000000000000000000ff00fc00fe000000000003fff00000003f001ff8ffffff07bfc0cf
  | 0, 9 => 0x3f001ff8ff0000003fc0c000000000e1c06f0f0c0c47030a8fffffffffffff0000fff83fff0f00000000e1c06c0c0c0c47c3ca800000000e1f860000000000000000000000fffffffff000000000f000003f001ff80000000000000000000000e1c06f0f0f0e67c3cfc
  | 0, 10 => 0xffff000000000ffffccd5400000e0e00000f9f870f0f0f1983c303ff00fffffe000fffffff83fffff0000fc0000000000000003fff00ff00fc00fe0000000ccd03fff0aff000000000000000fff8000000000003f001ff80000ff003fc00f1c1cffffe5ffeffff00003ffff0
  | 0, 11 => 0xf9f87f0c0f0c67c3cfc000003f001ff8f000f0063c00cc1c1c000000000ffccffd7c00000fffffc00fe000ffffffffffff0fffffffff060783f3f3f3b83c303e0e0ffff06078f0f0f0e643c303e0e0000000000fff0ffe7c00000ff00fc00fe000ffff0007c000f0
  | 0, 12 => 0xffff0000fffffffff00003ffff0ffffffff1e3f9000000000000001c1c000000000ffff000000000000000000f9f87f0f0c0c47c3cfc00000000f9f870000000000000000fffc0001fff00000007ffff00ffff000000000000000003fffff000003f001ff8ff00ff07800000
  | 0, 13 => 0xffffe3fce5ffefffffffffff2ef1c1c0000e1c06ffffccd57c3cf8fcfcfffffdfe7fffffcf77ffffe0000000000000ffff0000000000ffff0000f9f87fffffffffc3cfce0e0000000000fffff0e64000001c1c03f001ff8ffffffd7ffc0cfe3e31c031a00100330028000d10
  | 0, 14 => 0xffff000000000ffffffffc0000f1c1cffffe5ffeffffffd7ffffff0000e3fc00000ffcc00003ff2e01c1c0000e1f86ffccffd7fc30ec1c1cffffe5ffeccccccd57332aa1f1fffffe7c7ecfcfcfddf3f3ab1f1fffff06078000000000000000000ffffe1f86fffff0c67ffffc
  | 0, 15 => 0x1c1ce38ce5c66ffffccd57332aae0e00000f9f87fffffffffc3cfc1c1cff8cffc66ccccccd57fffafe0e00000f9f87ffffffffffffff1f1fffff000000f0f0f1983c3001c1cff8fffc67ccccccd5733fba1c1cffffe5c66ccccccd57332aa1c1ce38ce5c66ffffffd7f332aa
  | 1, 0 => 0x1c1cff8ce5c66ccccccd57fffaa1c1ce3fce5ffeffccffd7c00000ff1cffffffc66fffffffd7fffff1c00fc00e40000000ccd03fff0affff0000f9f870000ffffc0000ce0e00000f9f87f0f0f0e67fffff1c1c000000000ccccccd54000001c1cffffe5c66ffffccd57ffffa
  | 1, 1 => 0x1f1fffff06078ffffffffffffff1c1ce3fce5ffeffccffd7fff2effcfce3fcfdffffffcfff7fffeff1f1f000000000cfcfcfddc000001c1ce38ce5c66ffffffffffffff1c1cfffffffffccccccd57fffffe0e00000f9f87fffff0e67c3cfc0000ffff01ff8ffffff07bfffff
  | 1, 2 => 0x3f001ff800000000000000fffffffffffffffff00000000001c1ce3fc00000ffccffd7fff2e0fffffc00fe0070000fff87fff0f00000000000000000fff83fff0fffff0000ffffff0f0fffffc3cffe0e00000f9f870000f0e640000cfffffc0ffe00700ff00f8400000
  | 1, 3 => 0x1c1cffffe5c66ccccccd57fffaae0e0fffff9f87fffff0e67ffffc0000fffffffffffffffffffffffe3e31c031a001ffffffffffffff1c1cffffe5c66cfcfccd573f3aaffffffff01ff800000000000000ffff0000e1c06fffffffffc3cf8e3e31c031a00100000000000000
  | 1, 4 => 0x1c1ce38ce5c66000000000000001c1ce38ce5c66fcfcccd57f3efaffe0fc00fff87f0f0fffe7fffffe0000000f80000000f0e03c3c0c1c1cffffe5c66ffccccd57ff2ea000003f001ff8ffffff07bfffffffff000000000fffffff8000000e3e3fffffffff003300283fffff
  | 1, 5 => 0x1c1cff8ce5c66fcfcccd57ffffae0e00000f9f87f0f000003c3cf0e0e0000000000f0f0f0e67c3cf01c1ce38ce5c66fffffffff332aae3e30000fbf9ff0f0f3eefc3cfde3e300001a3990000332a8000051f1fffffe7c7e00000000000000e0e0000000000f0f0f0e6400000
  | 1, 6 => 0xfffffc0ffe00700ff0000003f300000ffff00000ff0000003fffc0fffffffffffff000000003fff001c00fc00e5c06f0f0ccd47ffffa1c1cffff040600f0f0c1103c3021c1c0000e5ffe0000ffd7c0000f0000ffff00000000000000000001c1cfffffffffffffffffffffff
  | 1, 7 => 0xffff03f001ff8ffffffffffc0cfe0e00000f9f87f000f0063c00cc0000000000000ffff0007c000f01f1fffff060780f000f0183c0031c1ce3fce5ffeffffffffffffff1c1cfc00e4000ffffccd57fff0a1c1cfffffffffffffccd57fffff1c1c000000000ffffffffc00000
  | 1, 8 => 0xe3e300001a3993333332a8ccd55e0e00000f9f87f0f0fffffc3cff1c1ce3fce5c66fffcccd57ffefa000003f000000ffff00003fc0c000000000000000000ff003fc00f0000fffffffff0000ffffffffff1c1ce3ffe5c66ffffccd57332fae0e00000f9f87fffff0e67ffffc
  | 1, 9 => 0xfc00fe000000000003fff0f1c1cffffe5c66ffffffffffffff1c1ce3fce5ffeffcc00003ff2e00000fffffffff000000003ffff000000000e1c06f0f0f0e67c3cfce0e0000000000ffffffe7c000001c1ce38ce5c66ffffccd57f3efa000003ff01ff8ffff00078000f0
  | 1, 10 => 0xffffffffffffff0f0c0c47c3cf8e0e00000f9f87ffffffe7fc3cfce3e3ffff1a001ffff00283ffff00000fffffffffffff00003fffff0000ffff00000000000003ffff0000003f001ff8fff0ff07bffcff1c1ce38ce5c66ffffccd7f332fa1f1fffffe7c7eccccccd57332aa
  | 1, 11 => 0x1c1cfffffffffffccffd7fffffffffffffffffffff00ff07bfc0cf0000ffff00000ffff00003fc0c0000003ff01fffffff0007c000f00000000000000f0f000003c3cf01f1f00000607800000f19800003ffff0000fffffffffffffc0000fffff0000000000000ffffc00000
  | 1, 12 => 0x1c1cffffe7c7eccccccd573f3ab0000ffff00000ffff00003c3cf0000003f0e1c66fff0ccc57ffcfa1c1ce38ce5c66fcfcfcf77f3efefffffc0ffe007000000f8403f30e0000000f9c06f0f0f0e47c3cfcff00fff0ffff8ff00ffffbfffcfe3e300731a3993333332a800055
  | 1, 13 => 0xffffffffffffff0f0f0e67c3cfcffff000000000f0f0fffe4000001c1c03f001c60ffffccd57fc0ca1c1cffffe5c66fcfcccd57f3efa00000000000000f0f0f1983c303000003f001ff8ffff00000000001c1ce3fce5ffe0000ffd03ff20f1c1ce38ce5c66ffffccd57ffffa
  | 1, 14 => 0xffff00000ffff00003fff00e0e00000f9f87fffff0e7fc3cfcfffffc00fffff0000ffffffff0fff000000fe0000000fff800000ffffffffffffffffffccd57ffffa000003f001ff8ff00ffffbfffcf000003f001ff8ffffffffffc0cf1c1c00000000000000000000000
  | 1, 15 => 0xfffffc0ffe007000000f8003f00ffff0000fffff0000fff800000f1c1ce38ce5c66ccccfffff332af000003f001ff8ff00ff07bfc0cf1c1ce38cfdfe7ccccccd57f3efe0000000000000000000003fffffe0e00000f9f87000000003c3cfc1f1fe38ce5c66cfcfcfddf332aa
  | 2, 0 => 0x1f1fffff0607800000f1803c303000003ff01fffff00ff07bfc0ff1f1fffff0607800000f1983c303ffff000000000000000000000001f1fffff060780f0f000003c300e0e003f001ff8fff0ffe7ffc0cf1c1cffffe5ffeffccffd7fff2effffffffffffff0000ffffc3c30f
  | 2, 1 => 0xffff00000ffffffffffffff0000000000000ffff00003ffff01c1ce3fce5c66ffffccd57ff2eae0e00000f9f87f0c0f0c67c30ecfffffffffffff0000fff80000001c1cffffe5c66ffffccd57332aae0e003f0f9ffffff0ffe7fffcff0000ffff06078ffff00003ffff3
  | 2, 2 => 0xfffffc00fe00000ff00f8403f00000003f001ff8ff0fff1fbfc3cf0000ffff00000ffff0007fffff01c00e000e5f86f0c0ffd67ff2ef000003f001ff8ffffff07ffc0ffffff0000f9f8700000000000000ffffffff00000ffff00003ffff0000003ff01ff8ffffff07bfc0ff
  | 2, 3 => 0xffff00000ffff00003fffffe3e300001a39900000000000000000003f000000ffff00003ffcf0e3e300000000000330028000000ffff000000000fffffffffc3cf0000003f000000fff000003ffcf0000003f0e1ffefff0ffc7fffcfffffffc00fe0000000ffffffff0f
  | 2, 4 => 0xffffffffe5c66fffffffffffffa001f03ff000780f0f00018000000000fffffffff000000003fff0ffffffc0ffe0070000fff83fff0f000003f001ff8f0f000003c3cf0fffffc0ffe007000f00f84003001c1cffffe5c660000ccd03fff0affff0000fffff0000ffffffffff
  | 2, 5 => 0x1c1ce3fce5ffef0c0f0c67c30ec1c1cff8ce5c66ffffccd57fffaa1c1ce3fce5ffefffcffd7fffeffff00fffffe0000000fff83fff0ffffffc0ffe00700f000e0403c30ffff000000000ffffff0780000000ff03f001ff8ffff0007c000c01c1cffffe5c66ccccccd57ffffa
  | 2, 6 => 0xe0e00000e1c06f0f0f0e67c3cf80000000000000ffffff07800000e0e00000f9f87f0f0fffe7fffff00ff000001fff00000007c00000fffffffffffff000000003fffff0000fffffffff00000000000000e3e300001a00100000028000000e0e00000f9f87ffff0000000000
  | 2, 7 => 0xff00fc00fe000ffffffffffffff00000000000000000fff83fff0fff00fc00fe0000000ffffffff0fe0e00000f9f870000f0e640000cffff000000000ffffffffc000f0e0e00000f9f87f0fff0fe7c3ffc1c1ce38ce5c66ccccfffd7fffaf1c1cffffe5c66ffffccd5400000
  | 2, 8 => 0x1c1ce38ce5c66cfcfcfddf3f3abff00fc00fe0000000fff83fffff1c1cfffffffff00000000000000000003f001ff8000000003fc0cf1c1cffffe5c66ff00cc053fc0ca1c1ce000e4000ffccffd7fff20fff00fffffe00000000000000000ffff000000000fffff0e6400000
  | 2, 9 => 0xe0e0ffffffffff0f0f0e67fffff00000000f9f87000000003c3cfcffff000000000ff00ffff8000001c1ce38cfffffccccccd57332af1c1ce38ce5c66ccccccd57332aae3e31c731a3990000332a8ccd551c1cfffffffffccccccd57332aa1c1cffffe5c66f0f0c0c47c3cf8
  | 2, 10 => 0xffff03f0f9fff000000000000001c1fe3ffe5c7ecfcfccd5f332aa0000ffff00000f0f000003ffff0fffffc00fff8700000000000000000003f001ff8ff00ff07bfffff1c1cffffe5ffeff00ff07bfc0cfffff03f001ff800000000000000e0e00000f9f87f0f0c0c47c3cf8
  | 2, 11 => 0x1ff80000ff07bfc00ffffffffffe00000000000000000ffff0000fffffffffffffffffff0000e3fce1f86ffccf0c67ff2ec1c1ce3fce5ffeffffffd7fff2ef00ff03ff01fffffff00000000f0e0e00000ffffff0f0f0e67c3cff0000fc0000000ffff00003ffff0
  | 2, 12 => 0xffff060780000000003c3030000000000000f0f0f0e67c3cfcffffffff00000ffffffffc000001c1ce38ce5c66ccccccd57fffff000003f001ff8ff00ffffffc0cfe0e0fffff9f87000000000000001f1fffff060780f0f0f198000001c1c000000000ccccccd5400000
  | 2, 13 => 0xfffffffffffff0000ffffffffff00000000000000000ffffc0000f1c1ce38ce5c66ccffccfd733fba000003ff01fff000000000000f00000ffff01ff8000000000000001f1fff8fe7c66cccfccdd7333aaff00fc00ffc06f0f0fffc7fffffffff0000fffffffffffffc000ff
  | 2, 14 => 0xff00fc00fe0000000fff83fff0fffff000000000000000000000001c1cff8ce5c6600000000000000ffff0000fffff0000ffffc0000000ff03ff01fffffff0007c00000000003f001ff80000ff0780000f000003f001ff8fff0ffe7fffcff000003f001ff8ffffff07bffcff
  | 2, 15 => 0xff00fffffffff0000fff83fffff0000fc00fe000000000003fff0f1c1c00000000000000000000000e3e303f01bff9ff00ff2fbfc0cfff00fc0ffe0070000fff83fff3f0000fffffffffffff0007ffffffe3e3fffffffff0000332abfffffe0e00000f9f87f0f0f0e67c3cfc
  | 3, 0 => 0xffff000000000ffffffffffffff0000000000000ffffffffc000001f1fe38ce7c7ecccccfddf332ab00000000fffff0000000000000fe3e30000000000000332a800000fffffffffffffffccffd7fff2ef1c1ce3ffe5fffccccccd57332fa1f1cff8ce7c66cccccfdd73f3ab
  | 3, 1 => 0xffffffffffffff0f0f0e6400000ffe0fff0ffffffff0ffffffffff0000ffff00000f0f000003c3cf000ff000000000ffff0007c00000e0e0fffff9f87ffff00003ffff0e0e0fffff9fff00000000000000fffffffffffff0000ffffc0000fffff0000fffff00000000000000
  | 3, 2 => 0x1f1f0000000000f0f0f19800000ffff0000f9f87f0f0f0e67c3cfcffe0fc00fe000f0f0fffe7fff0fffff03f0fffffff00ffffffc0cfffe0fc00fff87000000000000000000fc0ffe00700000000003f30ffe0fffffff87fffffffe7fffffe0e003f0f9fffff00ff07bfc0cf
  | 3, 3 => 0xff00ffff00000fffffff83ffff0ffff0000fe007000000f8400000000000000000000ff00f8403f30ffff0000f9f87ffffffffc00000e0e0fc00f9f87f0f0f0e67ffffcff1cfffcffffeffccffffffffefe0e0fffff9f87f0f0f0e67c3cfcfffffc0000000ffffffffffff00
  | 3, 4 => 0xffe0fc00fff870000fff83fff0fffff03f001ff8ff00ff07bfc0cffffffc00fff87ffffffffffffff0000ffff00000ff0000003fc0c0fffffff0ffff8ffffffffffffcf0000ffff000000f0f000003c3000000fc0000000ffff00003fff0000ff03ff01fff00000000000000
  | 3, 5 => 0xfffffc00fe000ffffffffc00000e0e0fffff9fffffffffe7ffffff000003ff00000ffff00000000f0ffff000000000ff00ff07800000fffffffff9f87fffffffffffffc1f1ffc0f06000000f0018000300fffffffffffffffffffffffc0cffffffffffffffffffffffffff0f
  | 3, 6 => 0xffe0fc00fff87f0f0f0e67c3cfcff00fffffe000ffff00003ffff0ffff0000f8000fffffffffc3c0cffffffffffffffffff0e67ffffcffffffffffffffff0ffe7fffcffffe0000000000f0f0fffe400000ffff000000000f0f0f0e6400000ffffffffffffff0f000003c3cf0
  | 3, 7 => 0xe0e0ffff00000fffff0e67ffff00000000000000000000000000000000fffffffffff00ff07bffffffffffffffffff0000f0e03c3c0cff00ffffffff8ffffffffbfffffff00fc00fe000f0f0fff83fffffffffffffffffff0f0fffe7ffffffffffffffe000ffffffffffffff
  | 3, 8 => 0xffff03f0f9ffffffffffffffcffe0e003f0f9fff00000000000000fffffffffffffff00ffffbfffcfff00000000000fffffff8000000ffffffffffffffffffffffffff0e000fffff8000fffff0e03ffffcfffffffffffffffffff07bfffffff00fc00fe000fffffff83fff0f
  | 3, 9 => 0xffffffffffffffffffffffc3cfcffffffffffffffffffff83fffff1f00fc000600000000f1803c303ffffffff01ff8ffffffffffffff0000fc0000000f0f000003ffff00000ffff01ff8ff00ff07bfc0cfffe00000f9f87f0f0fffe7c3cfc00e0000001f87f0f000064000f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe41b264af84d05a5af0e1bc3c0cfffffffffffffaaaaaa87eaa8ff9292ffff50903ffff55783ffff0ff00fd20fe4a85555fff83fff0f49494bf02fff8ff00ff07bfc0cfe4e42495f9f87f0f0f0e67c3cfc3c3ce38ce5c66ccccccd57332aaffff924a81254aaaaaa87c00000
  | 0, 1 => 0x6db57edab000000002aa8ff9292ffff50903ffff55783ffff0ffffff6aff6fcaaaaaa87eaa80fff00fd20fe4a85555fff83fff0ff6f6b6dff9f87aaaaa0866828fc49494bf02fff8aa00aa07aa80cfffff924a81254ffffffffd557009292ffff50903ffff55783ffff0
  | 0, 2 => 0xdb00fd207e4a85555ff783fff0fa4a42495f1d07f0f0d0e47c3cf824242495f9d87c0c0c0c47838fc00ff02df01b57aaaa0007c000f000006db57edab000000002aa8ffb6b6b6dff1d07ffffd5fc7d7ff8000000000000055555578155700a4a42495f1d07a0a080846828f8
  | 0, 3 => 0x9292ffff50903aaaa00002aa8f06d6d0000af6fc0000aa87c0000ffffffffffffffaaaaaa87eaa8ffffff924a81254ffffffffd5570049494b602f6f8ff00ff07bfc00fb6b6b40fd000700ff00f8403f30ff009095809035555fff81557f0fffffffffffffffffffffffffff
  | 0, 4 => 0x5555557815570049494bf02fff8ff55ff7fbfd7cfbebefffff5d67aaaa88856aa8faffff924a81254ffffffffd55700e4e42495f9f87f0f0f0e67c3cfc414100000a2985555777a955705e4e42495f9f87f0f0f0e67c3cfcfffffffffffffffffffffffffff
  | 0, 5 => 0x64642094e9f86f0c0f0c67c30ec9292ffff50903aaaa00002aa8f05b5bdb6a0e2f80f0f2f1b83c307ffff924a81254ffffffffd557007d7debfcefffeaa88aa87eaa0efa4a42495f1d07e0e0c0c47838f824242495f9d87c0c0c0c47838fca4a42495f1d07f5f5d5fc7d7ff8
  | 0, 6 => 0xe4e42495f9f87f0f0f0e67c3cfcff00fd20fe4a80000aa802aa80fffffff6aff6fcffffffffffff0f24242495f1d07c0c0c0c47838f849494b602f6f8ff00ff07bfc00f49494bf02fff8fa00fa07be80cfa4a42495f1d07f5f5d5fc7d7ff89292b6df50903ffff55783d7ff0
  | 0, 7 => 0xffffffffd1b57fffffffffffff09292924a00000ffff5578155700ff00d920ae4a85555fff83fd70fb6b6b40fd000700aa0080402830ff00fd20fe4a85555fff83fff0f00006db57edab555555783fffff49494bf02fff8ff00ff07bfc0cfe4e42495f9f87a0a0a0866828fc
  | 0, 8 => 0xbebe924a81044ffffddfd555700898924955697bf0f05a61bc3cf31b1bdb6a060780f0f0f1983c303ffffffffd1b57fffffffffffff06d6d6db5d1b570000aa87eaa8f0ffffffffd1b57aaaaaa87eaa8f0ff00fd20fe4a85555fff83fff0fdbdbdbfa2fff8ffffff7fbfd7cf
  | 0, 9 => 0x49494bf02fff8ff00ff07bfc0cfa4a42495f1d07f0f0d0e47c3cf8fffffffffffffffffffffffffffa4a42495f1d07f0f0d0e47c3cf8e4e42495f9f87a0a0a0866828fc9292924a2e4a8ffff557815570fdbdbdbfa2fff8aaaaaa07aa80cfa4a42495f1d07f0f0d0e47c3cf8
  | 0, 10 => 0xffff924a81254ffffffffd55700e4e42495f9f87a5a5a59e696bfcff92fffffedabfffffff83fffff9200fd2050000555555783fff00ff00fd20fe4a85555fff83fff0fff009000800005555fff815570049494bf02fff8ff00ff07bfc0cffffffffffffffffffffffffffff
  | 0, 11 => 0x64642495f9f87f0c0f0c67c38fc49494bf02fff8fa00fa07be80cf7d7d824881254ffccffd7d55200ffffff6aff6fcffffffffffff0fdbdbdb6a062783f3f3f3b87c703e4e449208722cf0f0f0e6569403eded024081254fff0ffe7d55400ff00fd20fe4a80000aa802aa80f
  | 0, 12 => 0x6d6d0000af6fc5555ffffd5570f5b5bdb6a0e2f80a0a2a03828007ffff924a81254ffffffffd55700a4a42495f9d87f0f0d0e47c3cfc24242495f9d87808080846828fc926dfd20512545555557fffff00ffff924a81254aaaaaa87c0000049494bf02fff8ff00ff07bfc0cf
  | 0, 13 => 0xfffffbfeefffefffffffffff7efbebeb6dff1d47ffffddfd7d7ff8fefefffffdfe7fffffdff7ffffe9292b6df50903ffff55783d7ff0ffffb6dff9fd7fffffffffd7ffcf6f6924a81204fffff5fe555700ffffdbfaafffcffffffffffd7cf828214031000100330028000d10
  | 0, 14 => 0xffff924a81254ffffffffd55700fffffffffffffffffffffffffff1010ebfc40902ffcc55503ff2e07d7da2dce9fd6ffccffd7fd72ecfffffffffffffeeeeeed7fbbaff3f3ffbeee7c7ecfcfcfddf3f3ab1b1bdb6a060780a0a0a01828003f6f6fffff9f87fffff5fe7ffffc
  | 0, 15 => 0xbebef3cee5c66ffffddfd7777aae4e42495f9f87f5f5f5fe7d7ffc3c3cefacffceeccccccd57bbaafe4e42495f9f87f5f5f5fe7d7ffc1b1bdb6a000500f0f0f1983c3003c3ce78df5c67ccccccd5733ababebefffff5d67eeeeccd57bbafafffff3cee5e76fffffffff777aa
  | 1, 0 => 0xbe3cffacf5c66ddddddfd7fffaa7d7debfcefffeffccffd7fff2efffbeffffffdeffffffffd7fffffbe00fd20f44205555ddf83fff0a6d6d0000a96d40000aa87c0000ce4e42495f9f87f0f0f0e67c3cfcbebe924a81044eeeeccd5511200bebefffff5d67ffffddfd7ffffa
  | 1, 1 => 0x1b1bdb6a060785f5f5f7997d7037d7debfcefffeffccffd7fff2effdfdeffdffffffffcfff7fffeff3f3f924a81054cfcfcfddd153003c3ce38ce5c66ddddddfd7777aa3c3cefbdffdefccccccd57bbafff6f6b6dff9f87fffff5fe7d7ffcdbdbffff7fffbffffff7fbfffff
  | 1, 2 => 0xc9c96ff57fffbaaa0aa07aaa8fffffffffffffffffffffffffffff7d7debfcc1b56ffccffd7fff2e0ff24fd20fe4ac5555fff87fff0f490049202e4a85555ff783fd70feded2495ffffff0f0fae7fc3cff64640000a96840000a08640000cb6b6b40fd000700ff00f8403f30
  | 1, 3 => 0xbebefffff5d67ffffddfd7ffffaf6f6fffff9f87fffff5fe7ffffc00006db57edab555555783fffff828214031000155775578155f103e3efbeee5c66cfcfcddd73f3aafffffffffffffaaaaaa87eaa8ffffffb6dff1f57fffffffffd7ff8828214031000100220000000810
  | 1, 4 => 0xbebef3cee5c66aaaa88856220aabcbce79df5d67fcfcdcf57f3efaffe4fdb5fffaff5f5fffe7fffffe4002400f84805050f0e03c3c0cbebefffff5d67ffeeddd57ffafa49494bf02fff8ff55ff7fbfd7cfffff924a81254ffffffffd5570082827db77edab003300282aadff
  | 1, 5 => 0xbebcffbdf5d67fdfdddfd7ffffae4e42495f9f87f0f0f0e67c3cfce4e42495d1b07f0f0f0e67c3cf03c3ce38ce5c66ddddddfd7777aae5e52495fbf9ff0f0f2e6fc3cfd414100000a298000022028000053f3ffbeee7c7e8a8a8a85e2a0abe4e4000081204f0f0f0e6541400
  | 1, 6 => 0xb6b6b40fd000700ff00f8403f309292ffff50903ffff55783ffff0fffffffffffffffffffffffffffbea4fdb5f5d27f5f5ddfc7ffffa1a1adb6a040600f0f0d1903c3026d6d0000af6fc0000aa87c0000f9292ffff50903ffff55783ffff03c3cefbdffdefddddddfd7fffff
  | 1, 7 => 0xffffdbfaafffcffffffffffd7cfe4e42495f9f87f0a0f0867c28fc0000000000000000000000000001b1bdb6a060780f0a0f0183c0037d7debfcefffeffddfffffff7efbebeff6af5464ffffddfd7fff0abebeffffffdefffffddfd7fffff3c3c820881044ddddddfd555700
  | 1, 8 => 0x414100000a2981111332a844505e4e42495f9f87f0f0f0e67c3cfcbcbceffdf5d67fffcddf57ffefa9292dbfa00900ffff55783fd7c0db00d9202e4a85555ff783fd70f00006db57edab000000002aa8ff3cbee3dfe5d67eeeeccd57332fae4e42495f9f87f5f5f5fe7d7ffc
  | 1, 9 => 0x9200fd207e4a8555555783fff0fbebefffff5d67ffffddfd7ffffa7d7debfcefffeffccffd7fff2ef00006db57edab000000002aa8ff24242084e1c06d0d0d0e47434a8ffff924a81254ffffffffd55700bebef7dff5d67ffffddfd7f7ffa00db02df01b53aaaa00078000f0
  | 1, 10 => 0xffffffffffffffafafae7febcffffffb6dff9fd7fffffffffd7ffc9292ffff50903ffff55783ffff09292ffff7edabffff55783fffff00006db550903000000002aa8f0c9c96ff57fffbfff0ff67bffcff3c3ce38ce5c66ccccccd57332aa3f3ffbeee7c7ecececed5f3b2ab
  | 1, 11 => 0x7d7deffdfffffffccffd7fffafffffffffffffffffaaff87ffe8ff9292ffff50903ffff55783ffff00000009500903000000000000f08080249550903f0f050603c3cf0090900000607800000a01800003ffff924aaf6fcffffffffd5570f6d6d0000812540000aa87c00000
  | 1, 12 => 0x3c3cebace7c6eccccccd573b2ab9292ffff50903ffff55783ffff0acac6ff5f5d67fff0dde57ffcfa3c3ce38ce5c66dcdcdcf57736aa24242405d000700000080402830e4a42495f9d87f0f0f0e47c3cfcff49fff0ffff8ff55ffffbfffcf41c300530a39922222202800055
  | 1, 13 => 0xffffffffffffffafafae7febcffffff924a81254ffffffffd55700bebedbfaa5d64ffffddfd7fd7cabebefffff5d67fefedcf57fbefa000000000000005050518014300dbdbdbfa2fff8ffffff7fbfd7cf7d7debfcefffeffccffd7fff2ef3c3ce38ce5c66ddddddfd7777aa
  | 1, 14 => 0x9292ffff50903ffff55783ffff0e4e42495f9f87f0f0f0e67c3cfcff6dfd20ff6fc5555ffffffff0f6d000000ae4a80000aa8000000ffffffffffffffffffffffffffff49494bf02fff8ff55ff7fbfd7cf49494bf02fff8ff55ff7fbfd7cfbebe924a81044aaaa8885400000
  | 1, 15 => 0xb6b6b40fd000700ff00f8403f306d6d0000af6fc0000aa87c0000f3c3ce38ce5c66ccccccd57332aadbdbdbfa2fff8ffaaff07bfc0cf3c3ce79dfdde7ccccccd57b3afe000000000000000000000000000e4e42495f9f87a0a0a0866828fc3f3ff3cee5c76cfcfcfddf373aa
  | 2, 0 => 0x1b1bdb6a060780f0f0f1983c30349494bf52fffbff00ff07bfc0ff090949200607800000a01828003ffffb6dfd1b57aaaaaa87e828f01b1bdb6a060780f0f0f1983c303eded4bf0afffcfff0ffe7ffd4cffffffffffffffffeeffd7fffaff6d6d4920af6fc0000aa87c2800f
  | 2, 1 => 0x9292ffff50903ffff55783ffff0000000000000055555578155700bebefbfee5d66ffffddfd7ff7eae4e42495f9f87f0e0f0c67c38fcfffffffffffffffffffffffffffbebefffff5d67ffffddfd7ffffaeded6ff5ffffffff0ffe7fffcff9292ffff5692bffff55783ffff3
  | 2, 2 => 0xb6b6b40ad000400ff00f8403f0049494bf02fff8ff05ff1fbfc3cf9292ffff50903ffff55783ffff07d64e9b4effaef5c4ffd67ff2ef49494bf02fff8ff00ff07bfc0cfffffb6dff9fd7aaaaaa87e828fcffffffffd1b57fffffffffffff049db4bff2fffbffaaff07bfc0ff
  | 2, 3 => 0x9292ffff50903ffff55783ffff0414100000a298000022028000059292ffff50903ffff55783ffff0828210020000000330028000500ffffb6dfd1b57fffffffffd7ff080806ff550903fff055603ffcf0eded6ff5ffffffff0ffe7fffcffff6dfd20ff6fc5555ffffffff0f
  | 2, 4 => 0xfffffffff5f77fffffffffffffa001b024a000500a0a000180000000006db57edab000000002aa8ffffb6fd2ffe4af55fffff87fff3fc9c96ff57fffbfaf0fa67bebcff3636900a80004000f0098400300bebefffff5d67ffffddfd7ffffa6d6d0000af6fc0000aa87c0000f
  | 2, 5 => 0x7d7debfcefffefac8fac7feb0efbebeffeef5c66ffffddfd7fffaafdfdeffdffffffffcfff7fffeffff92fffffedabfffffff83fffffb6b6b40fd000700fa00e0403c30ffff924a81254ffffffffd5570000ff02da01b54aaaa0007c000c03c3cefbdf5d67ccccccd57bbafa
  | 2, 6 => 0xe4e42495f1f07f0f0f0e67c3cf8dbdb924a01250ffffff7f955700e4e42495f9f87f5f5f5fe7d7ffc006d00000125400000007c00000fffffffffffffaaaaaa87eaa8ff00006db57edab000000002aa8ff000000000000000000000000000f6f6b6dff9f87fffff5fe7d7ffc
  | 2, 7 => 0xff00fd20fe4a85555fff83fff0f000000000000055555578155700ff00fd20fe4a85555fff83fff0fe4e42495f9f87a0a0a0866828fcffff924a81254ffffffffd55700e4e42495f9f87f0f5f0fe7c3ffc3c3ce38ce5c66ddddddfd7777aabebefffff5d67ffffddfd7ffffa
  | 2, 8 => 0x3c3ce38ce5c66cdcdcddd7373aaff00fd20fe4a85555fff83fff0f3c3cefbdffdef888888856aa8ff49494bf02fff8aa00aa07aa80cfbebefffff5d67ffaadd857fe8fa7d7deb68ef6fcffccffd7fff20fff92fffffedabaaaaaa802aa8ffffff924a81254ffffffffd55700
  | 2, 9 => 0xe4e46db5fffaff0f0f0e67ebcff0000249578d83000000002828fcffff924a81254ffffffffd557003c3ce38cefceeccccccd57332afbebef3cee5c66eeeeccd57332aa41410c311a399000022028888553c3cefbdffdefccccccd57bbaffbebefffff5d67fafad8e57ebcfa
  | 2, 10 => 0xfffffffffffffaaaaaa87eaa8ff3c3fe3cee5c76cececcd5f332aa9292ffff50903ffff55783ffff0fffffffffffffaaaaaa87eaa8ff49494bf02fff8ff00ff07bfc0cffffffffffffffffaaff87ffe8ffffffdbfaafffcaaaaaa87ea80cfe4e42495f9f87f0f0f0e67c3cfc
  | 2, 11 => 0x494949202f6f85500ff07bfc00ffffffffffffffaaaaaa87eaa8ff6d6d0000af6fc5555ffffd5570f7474ebfce9f86ffccf5d67ff2ecfffffbfeefffefffffffffff7ef00ff02df01b57aaaa0007c000f0e4e42495fffaff0f0f0e67c3cff9292ffff50903ffff55783ffff0
  | 2, 12 => 0x49200602800000000028003000000000000050505060141400ffffffffd1b57fffffffffffff03c3ce38ce5c66ccccccd57332aa49494bf02fff8ff00ff07bfc0cff6f6fffff9f87aaaaa0866aa8fc1b1bdb6a060780f0f0f1983c303be3c920881044ddddddfd555700
  | 2, 13 => 0x6d6d6db5fffff0000aa87eaa8ff0000000000000000000000000003c3ce38ce5c66ccddccfd7337aa0000009500903000000000000f0dbdbffff7fffbaaaaaa07aaa8ff3e3ef38ee5c66cccfccdd7333aaffa4fdb5ffdaff5f5fffc7fffff6d6d0000af6fc0000aa87c0000f
  | 2, 14 => 0xff92ff6afe4a8fffffff83fff0fffff924a81254ffffffffd55700be3cffacf5c66888888856aa8aa6d6d0000af6fc0000aa87c0000f00ff02df01b57aaaa0007c000f049494bf02fff8aa00aa07aa80cf49494bf02fff8ff50ff67bfd4cfdbdbffff7fffbffffff7fbfffff
  | 2, 15 => 0xff00fdb5fedab5555fff83fffff00006d207e4a8000000002aa80f7d7d824881254aa88aa87c0000049494bf02fff8ff00ff07bfc0cfff00fd25fe4ab5555fff83fff3f00006db57edab000000002aa8ff41416db57efbb00002202aaa8fff6f6b6dff9f87fafaf0e67c3cfc
  | 3, 0 => 0xffff924a81254ffffffffd557000000000000000555555781557003d3de38ce7c7eccccced5f332ab000000002e4a80000000000000f414100000021000002202800000fffffffffffffffeeffd7fffaff3c3ce39de5d67ccccccd57332fa3f3cfbace7c6ecdcdcfdd73f3ab
  | 3, 1 => 0xffffffffffffffafafae7febcffffedfff5ffffffff5ffffffffff9292ffff50903fafa50603ebcf000ff024a01254aaaa0007c00000f6f6fffff9f87fffff5fe7ffffcfffffffffffffaaaaaa87eaa8fffffffffffffffaaaaaa87eaa8ff6d6d0000af6fc0000aa87c0000f
  | 3, 2 => 0x1b1b924a000500f0f0f19814300ffffb6dff9fd7fafafae7fc3cfcffe4fd20ff6acf5f5fffe7fff0f6d6d4bf0afffcff00ff87ffc0cfffe4fdb5fffafa0a0aa866aa8ff000024055000300000000002830fff6fffffffaffffffffe7fffffeded6ff5fffffffa0ff87ffe8ff
  | 3, 3 => 0xff92ffffd0903fffffff83ffff0242400008000400000080400000000000000000000550078001700ffffb6dff9fd7fffffffffd7ffcf6e4fdb5f9f87f5f5f5fe7ffffcff7dfffcffffeffddffffffffeff6f6fffff9f87fafaf0e67ebcfcffffff6ad1254ffffffffffff00
  | 3, 4 => 0xffe4fdb5fffaff5f5fffe7fffffffffdbfaafffcffaaff87ffc0cffffffffffffffffffffffffffff9292ffff50903ffaa55003fe8f0fffffffaffffcffffffffffffcf1212db6a000000f0f051803c3009292ff6a50000ffff55783fff0000ff02df01b57aaaa0007c000f0
  | 3, 5 => 0xffffff6aff6fcffffffffffff0ffffffffffffffffffffffffffff009202df00903aaaa00000000f0ffff924a81254ffaaff87d54000fffffffff9fd7fffffffffffffc1212900a00000000f0018000300ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 6 => 0xffe4fdb5fffaff0f0fae67ebcffff92fffffedabfffffff83fffffffffb64af96d4fffffffffd7f0cfffffffffffffffffffffffffffffffffffffffffffaffe7fffcffffe4900081204f5f5fffe555700ffff924a81254fafafae7d41400ffffffffffffffafafae7febcff
  | 3, 7 => 0xf6f6ffffd1b07fffff5fe7ffff09292924a00000aaaa000000000049496ff57fffbff00ff07bfe8ffffffffffffffffafafae7febcffffdbffffffffbffffffffbfffffff80fdb5fedabf5f5fff83fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 8 => 0xfffffffffffffffffffffffffffeded6ff5fffffaaa0aa87eaa8fffffffffffffffffffffffffffffff92924a80000fffffff8155700ffffffffffffffffffffffffffff692fffff8d83fffff5f83ffffcfffffffffffffffffffffffffffff92ff6afe4a8fffffff83fff0f
  | 3, 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff1b00d9200602805050f1803c303fffffffffffffffffffffffffff9280fdb550903f5f555783ffff0dbdbffff7fffbffaaff07bfe8ffffe4b495f9f87f5f5fffe7d7ffc00e4009501b07a0a000064000f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 464 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 464 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 464 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 464 then wireAt i else 0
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
  | 6 => 88
  | 7 => 904
  | 8 => 634
  | 9 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xbf1217fcbedce13abc11b76fad135f6aabcf0593aba36734a7bb624ba7866724a6a272ada32a8da49aa5a5b096c5216b8d4adf938bb421a58aebf8368956d8cc88ad703481e3624e7fb542847d1c3d3c777dbebf766eff17763075bd74cbc701747c505b738a6252700816366dabdd016ae0096369c1871765dd9fa6653db47864dc6ee96301468f5f20eae75bc528bb5b9114b05a553e3457a802725156c23f4e1f4a124d16a6e64b9ba3ea4aa01b6645cb79963e9267dd3a522b1438a9b07d371892c731ce23c32f75b3682f1885a11e4937331dffcd751bf062291b8a1c8616a92db20ef5cb580e68adde0c8712ea089e00ac049b476e031638fd02399954
  | 6, 1 => 0xfe11ef7efa1bb99bf6c177d0f65e0344f6022481f2348f6af1ff58a8f18246f3f0753d77ef4695beec1ae263eb9aa5f7e5f80545e15be786e0ed13e1da975a00d511171ad4e1cc67d42be51ed2904fdacde99b74cc5ab0bbcb97c18fc85223dc
  | 7, 0 => 0x11ed677b11c3d67511452137110d86001100ace410fe772e109319550facef040f3775340f34d85c0efaac110e9bbe830d65691d0cbe7aec0c7697f70c52304c0c51f0e90be626c50ba477470b9cd77b0b6f40850b5267ab0b4507a70b20270b0ae507220ac65b250a91bd830a6775ad0a61ec200a5779500a1830860a106d0709ff173d0975d7d208ff991c08ff05a50898c72f0846faa1076ca8b5072b8fbc0693111506702c4b05f4b6be054d91460508f76c04c274a204bc783904b784ae04a619a8039d8bc802df34f902d6b59702bc342702af43b602862a770285c8da01c1d4af01c0a2e700e3454100ddacaa00d8554d00ab292d005fcfe3002483ea
  | 7, 1 => 0x20b904b8208cfc252086e9f0205bea2e2014f6c61ff036351e9c7e4d1e502afe1e4bb9171df2033f1dd37b561d5ce7251d18c2e81ce40faa1cd9d5571cbc460c1caf01861cadccc41c9b82401c1b4f211c0f84c21c0c404f1bf5e1041bbca6341ae869901ad7126d1abfa9ea1abab8251a7d1fc81a7a907b1a42a17d19f6988819832d151931313f1910df2a190d62d619011df91874ded0184dc4d1182d10ee17bf34b4175808f016940d8a166030cc1629b54d160187df15fa42c915e7beba152e33751524509814a27132149189b61467593813f42cec13db80c4137d159a13525e141320877212e3be4f12373fbc12344f22122108601217d218120d0f3e
  | 7, 2 => 0x32958d943269850132607e9c320b3f6d31e4291431d1db6930e893b330cc821c30be63352fbed9f72fa1bc442f996bda2f60310a2f4f3ae72f3b37e52eecde952e8bd2fe2e7a9d432e51cea52e44bd4a2e2d98992e17c79a2de8c92b2d8fa4172d4f0c542d3c4e342c0bc31d2ba14e5f2b2ee6b12ae9ebb22931c0292891e9e228727a44283e128928025eef27af3d69278b7ca527240e7a26cf67d326c412482699e79226921873267858ab265d76572608a2b825fbf88525d0e70c25c8bcd825b09a142592bbe824b2ba812490f63623d66c0123aa1506238c1e2823576d9f231151c222e8322522db000a2203a0be21811b9d21377e6e20e5525020d7c669
  | 7, 3 => 0x4abd17144ab3b23d4a4c44124a1e2fb049ff5948487a726247d0da8745d30e8d452fd3f8449cab7f446036eb43e7c84943c02be143442cca4238d4a8420439e541d1236f4173eeaf411cef8640b9507d40b38b23407c8821403f4462403b1c193fd7371e3fbaa9753faf4df33f61959f3f4384b93ea0d5ee3e5784fc3e2400eb3e0109173d7fd1de3c1d7d8b3c1464d73b8dcaae3b8770e43b5279633afa2f403abf5c353a6e72be3a6dfa2b3a5a8dcf3a15bdcf39c157c7398eef7039886664393070e13927368d38d1d5df3735b41236a54b32367e9fd23652973f35d2ac5935a094a8354007b034f5a8ff34ee810e343e2e1c3435bb9833a2557d32b0d2f1
  | 7, 4 => 0x5f4ccf1d5ef28c9d5e21f32a5e087dba5e0501665dfe5fd95dfd2e695ddd122b5d8b50955d774cf85d448e255d2738d75c75eba05c5f2fc45c35b7855c240b335c19f3645aa9b1995a9eb6445a3f1ea55a25d2055a1f30785a1bef2859fde2ca5991b0c8596e5c37595a8fb559571cb458ff5b21585f81d55821f3d6581dde9757b36da45767d8d757105f8756b38935563cbfc755e5f96d55cf12405476faa35442c47554101a5e53fe502253f4d42853e2c52953c23a7953ba0d8353b5266e52e70f8f52bede43529eb8125235187251f84f4f508cb8124ff417044f3155844eafde7c4deb8f024d9065bf4d5727714cdeec904c16ca034b0b215c4ad8304c
  | 7, 5 => 0x72f059f372b66a12729ab36a72226be571ca9ab871b9222871809d0170f2bb8470f0696570e818fb70e66c6970b89b577044a6ce6fe18a426fb99b076f14064c6edb41df6ea2cc196e295eb96e0351376df8c5416de78ef06d33b51a6d0f56f16c9e0db56c8448876c269d1a6c15e9156be08eaa6b93c19d6b56f87a6af397156ac05b6868f7627768c920746889e0736810f87c67ba188f679e922067886c836770f194673ef01566cc1280664e8db965d8a34865cee4de64e7d4c564e74fd264e4a61b63e67dd563e0daa363abe7b762e9a1cf62d1bbfe62ccf2c4622ef63a61c90b8661c30af861b2090b610723526105ed175fe1b2e85f58cc9f5f57bf11
  | 7, 6 => 0x8327345182fb099982f8a7a782bdd06b8211b84281b2eb5a81aa4a1781a629c48130b352812d36fe809a22397f34ac6f7f16c98d7f0d5c5f7e6a34f27e36f1407e1af66f7e0913087dfe23147dbd17867d9d1b4f7d6c15fc7d58310d7d4e079d7d4424c07cf068a87caee35a7c8e66227c35fc257bf5e21c7bf58cb67b4e4f277b35cfc17b2246947af6e92c7a9af9cf7a33575079f6d084796f10ab7964f55f7929a61478cfeaa478af36c178975718788830f177353d2376a18abe768628ac7679e2cb7664c19b762e75cc761b0032759330d27567283f754a76b3753cd87c746f70fc746f14e6740f871773c3faf373a2ad45738713bb7318b35072fb49e7
  | 7, 7 => 0x91bb27d0919a97cf91607a00915194519117501e9110daea90faa97290c31ddf9085ce4d9066cae3901edd428faa386b8f7be49c8f212ce38ef1d9fd8eef412e8ec5d16a8e6aeefe8e1bccad8e112fb38de891008dd215928dd132278d4c72af8d31ab898d0962348ca089dc8c5bedf68c3f7de58b2c5d868afb01f28a6c67b38a45159489a8159289791292896d434e88c48f8688100a5d8746381b86e56b8786e0833686a76ee98698f625868ac88b864f6fe98611d76785ab29b385966c7e857a9b80854bebae8492fcc7846045eb842f58ea842ce847841b5931841b1ca483bdb7d783b60a8a83b3d1098395fa12837e504a836a57f8835d25dd833ce7a0
  | 7, 8 => 0xa8dc69f8a8d35f4ba8b0567ea816a15ca7f0e008a76b286fa7474a8ea6d67604a6b39975a67bea5ba620dd3fa5b5c75aa4fdc4b4a4f402a5a498c873a46037bda411b0a7a3c6529da37e4e9ca32a8da4a3120dc9a2ed63c6a2d4b0bba23591f7a1d88848a17419bfa0fc0317a0a291f7a00a0aa49fabd1cf9f473ef19f28fb8b9ef5815a9ee8402f9ee672889ebae6bd9e97a83f9e522e459dbfc3e49d94ea5e9d693aad9d1cd3b69d1992669bab27c59b78c7539a8f70539a3a2cdd99ffa31e99d39a8b993a63059927118b9907b8ee98d1428797acbdb1979656a2974c7aef96d95f6596cabf2795981966955aa24e93358ca09309bfda9303171f9254013c
  | 7, 9 => 0xba28122bb98de3f4b966b376b9375b9fb89c9b0fb89a4bd5b893aa48b88eb957b88b3d03b81bab46b7d04792b7ae08a2b7a1f54db7a087e6b78e6097b777c4cfb7599c14b7551651b739b4d9b6c19e31b6783b91b5c72fceb5a4d64fb599ab0eb55e57c8b4b13997b4ac0da2b4a22ac5b3a760c3b398956eb350a29bb2df2d80b2b73e45b2b65ccfb253f4acb1aaa775b1a32fb5b17be717b14d27d4b123c7cdb11e3baab0c2fb64b0645f7aaffadb47af9e39efaf36190aaf12edf9ae500f21ae42d19aadc0bf04ad121609ab8d39dcab51ddd3ab4a57d0aaa6637baa10cf39a9b9bcbfa98fd9d3a9873909a96d16baa966df96a9430d46a92903cba8f144dd
  | 7, 10 => 0xcc446739cc3dd6abcc37351ecc15e770cb82671bca67c5dfca0578e5c9c41893c9544dabc8af9a56c861f688c854c46dc8024131c675d919c65ac91bc62dc337c5fd51b4c5fce653c5e5c489c57678aac5469705c439c78cc3f6374ac3d0f86dc3418c63c2a30e25c25b691bc24e5a2fc21db6f2c18604b2c1816788c17a63ddc1609695c12b4a28c1275bc5c11c134cc10ff2eac0babac4c0ad224fc041c7fec03691f8bfee87bcbfe32be9bfd91259bfd66a53bed35d5dbdc78934bdb67b22bdb64b1ebda6d551bd816734bd6fdd6cbd67066dbd482c64bd343ab3bd26e0acbd0f724abc9a7581bc62989dbc2fee86bbed5815bbacd4a2bb3418a8babe8c3a
  | 7, 11 => 0xdb126aabdad63e3ada706628d9c529f5d9bea2ced9a07129d99397fcd9541a87d8c02ba6d7d96f2fd7b762f6d74b9fccd744fe3fd739dc77d7377236d72631afd723b091d6ecf6dfd6cee20ad68ad725d621e117d6193a7dd6076318d6037abbd600ba5dd53a5323d511be73d4fca1f7d4f9c91cd4eb6a13d4a41cafd4467142d40fa247d3f0c7d1d3bef083d3984e2ad3628d8ed303e4a1d2c8d0b7d1c2410ad17678aed168923cd10f2d3ad10a9143d0e8f49cd0cfb8d0d02fd559d008803ecffe75a4cfcc2646cfb91ec9cfb41cb4cf40c71fcf1008b0ce85770ace2a00c4cdfef3fbcdb430fbcd97494dcd679067cd3d5fe9cd203388cc76e58bcc493475
  | 7, 12 => 0xeca061deec48cf8fec26a709ebf66933ebeee81bebda0d36eba62559eb8a2c20eb7cfa05eb7388ebeb5b6847eb4dbf57eac73b67eab87239e9614a7ae95de944e8d49d57e8bdf12de888e5d8e87e4c4ee8314373e804970ae7e1bd1ee7627b59e73c13c8e6d02b6de604c103e603d098e5fdd998e5eb0704e5ca9898e5ba54d6e59e1bbbe574d706e56d3d5be54fd431e5272d10e4b2b810e4ae3a4ae316bd54e2e25028e293de15e22c6feae2269ec9e13c4d92e11b01c6e0f8803fe0efbecce0cf0ae9dfc005fcdf6a9961de6f68a2dd8c6fafdd7ee344dd1950dedd191330dc9f5b07dc8ee90edc1e7956dc185a64dbc2816ddb57c61adb4e918ddb322c43
  | 7, 13 => 0xfd1e2335fcef2995fcbd0637fc09642efba17b77fb97cd91fb914d86fb8547f4facbcf63fa73d564fa479e7dfa0eb0fff9b970c1f9b23920f9a9375ef97bbcf7f93ef3d4f906bdb1f8d869e2f8230059f7aedcd5f79fce03f766e720f72cb833f6e9d742f6be1b59f68ac326f6819ca5f64e45d9f6316362f5f1064ff5aa601df53c2b1cf53ae9b1f510cbeff4a8c1edf473714bf4216b0bf3cf99bdf3c09ea2f3b3e885f38df48bf2d5091bf270447af264f621f2348f6af21c923ff1ee5b8bf1e1c55ef170cccdf1558e16f0efa983f0a4b23ff06e3af4effe0a6fefc8a02fefc08131ef660c43eefdf988eeaa9cb3ee9f484bee5ea42fee587d50edb5ee6d
  | 7, 14 => 0xffdf9f6aff6babe3ff68985bff49b02ffeeafb53fed01455fd5aec58fd3b8b21
  | 8, 0 => 0x1795e897165c071915ecdf7b143b447a13f18257139e092c1398ef5013172ba7127e08431212504611f56dd811aa665d1133706110fb98ac0fd78a7a0f3fa5900f3ad1d20f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0c96cc030c773f860c0d30c80bb540450adca4e30abeb7b10ab35a530a7b81a90a7084620a6e173a0a6775ad0a4627ff0a39349c0a332f510a2c1565092d7b59089092cb088e2d480833f081082f42f207db97c8074f616d06f85203069910f8068a0226068504fc05dedabf053879fc04d92638048b09aa0449746d034fb32f030b9f2e02b2e7c002aad2c5029f3d0302364b0c01dbcf0800e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x2d964cd22d616a342c76797b2c75d4d22b7606152b6edaf12b6276682b44983c2adb030f2a709c152a4383fa2a03bd0c29c1469029ad3a94298a64c92946da27292cd5a028f77bf6285ea28a27fb74ab2770017727335ae8264ef7d72629e4ba25c7729b2592bbe8254a64ef24ebbc022406283b23c8f7f123ba19b02386ef3923511c7e2337f35b22e2f89f22cbe4a522a83ace224ab55921bca9591f6c42e51f598dcd1f233dd11e1f0c7f1dedaf2f1de9b2d51da0ad9c1d29cf891c4f9d401bfa5e071b7a5e6c1b23c1681afe2ed51aea0a4d1a512f1a1a3c9bce1a19358c194af0fa18f6971718d249fc1884162218668b021849a47e17d0b1b817beeb92
  | 8, 2 => 0x465611ed462e36a1460f732745c4a49d455186bb4518904744bce07c43b590c343007ac44273a13c423aaae841ce8a674127055141063c8740fbaa51404f1c0b3ff68f7c3f22939f3ef803273e95daab3e26646d3dd234a33d79f0be3d64d1663d5b38783d4653de3d421e443cecc7523ceb48163cc3a4413c82caf53bef7fd43b6203c23ac240543a909cad3a5d6d8d39b58883392c4c5d38066d96378e462f37839df3375cae6737599ab236b8da2f36703f89360b263135a63ddb357b370535758c3a353ad8eb351f28e73517af4534f24128340a2dc333fa8a6f32c6f131321af59831b98c5b31a9088331579351313616a92efb36e42ee480802e5ad0f4
  | 8, 3 => 0x6119ebcc610b409960e283725f0070025ec4e5225dfdfb1f5d9313835d2578a05d16d8ca5c99a7b05b642e405abc8ed05ab1743c5aaf22835aa50f2359e10fc759ae262458d9d417583fe4dd57b36da457897d1857273c375709eed657071c3856f6dacc5679e50d563eb45255802c5955432b30547a381d5459f5dc53f2a6e153af9a6d5398c6f2530624a652d9dbb3520cb6185169f3c25146eedb4fd261444fb656414f47666b4f3dc68f4f2eb7bd4f23b3f54ee79c974ddd2f934d654bd94d6518eb4d625a1e4c976bcf4c197ce34beff0934b8bd0864b68370a4b4f885c4a46c8134982a83a493fdda948729a8747aa86504732c7a14719203d465f8381
  | 8, 4 => 0x75835276755088bc74c2d76b74b531aa7433b9e77432ac4a74202eff741b9d7c73f2d57473c806ee72de8bd972ddcc4d7265fc27724be98d723112c2716e180b6ffb47d66ff842d26fe334a96fc23a426f18262b6efb5b9c6e6019a66def1a866dc9ac696d9071996d0443e06ce1db266caaddd26c3fb0cc6c2af9786c21c35c6be756ea6be59fe46ad2bbe86ab65cf3698745fb696c7d4d687be4eb686b79bd67c38335679d2e7c6718f764670c27f9668492776673a3f3661c891c65a9e55465a07173659bd6d4658d4dec6589e6d0657e3cb1650d018564f452d764ea79b164bf7039640b0b2163e0daa3638c7ff9632cf89862e1516561ea5a3f611f4c95
  | 8, 5 => 0x8f532f108ed83cbc8e9eb3de8dbb17a38d9263128d8d8c8c8d6196138ca131358c564a1f8bd5dd3d8b44b64e8af104c38aebb8cd8abc432d8a80765f896abc1d891d8b73890870db887d9a7e8870e3ea87d44ae6878f7c00878bfb77860986fd85618e7785096e75847d64f584515c6283f51b858245fc6c8162dfe380bf2f298059a252800163fe7fe33ba27fd0a08c7f3218677e66cd0b7e5546467e22d36f7ddf8e827d7af2fe7cd1c3137c5139427b560a617b4906297b0410d47a73dcc57a72d5957a32246e79eed83c79eac4a4796de2c778e8b0d5781b5a2d77f911f877666fac775fe21d77039448769239d8768099a47610422375a3384475846a72
  | 8, 6 => 0xac03c689abd1ae2fab8343f3aaa5def9aa3c91dea9dcb0daa9c4022ca9a9ef92a9873909a873edcca854886da8249728a787170ba7325707a6762c30a54897d8a4df6420a408e3d7a390573ea381d7eaa34944c9a2bcd0bba2b5914ca250b03aa230c1ed9fe86e8d9f796eda9f7083209f665d639f1e214a9e7fde839e6b37349e57715f9d9b0b2d9d88b8ae9d7dd3be9cf9dcd99c2db8489be8037b9af4a6149a6fb1559a2e810c9a24df759a1f044199b0d3c298a02c33980b9786973e1753971b0b0c971576b395f6170295cf9faa95a5e4029575775e94964da39462b9ff93ed392e92239134916cbbed913f15cc9117501e90bdf752904481bd8f9deae2
  | 8, 7 => 0xc6b13515c6961c3bc5abd254c57678aac541960cc401c7bcc3c94e1ec35c2706c31a71ffc28895cfc249bed2c23db30dc1c961a3c1a17268c18d666cc11ea7c2c0847af0bf932072beaa9bedbe46a967be3cff8dbde04f65bda79e73bd803bb0bd678d02bd29a123bc493651bbec2fc5bbe65413bb73ec4ebb57e24fbb314856baf6b536bac7e909ba6412eaba5dd02cba193071b94a71c2b91bb9acb917cd8fb91526ddb8d96746b87c35b6b7304f88b6b87180b5f3d32ab359fd8cb2fefee4b1902a73b12b8a76b1209a82b0ba412eafe6373aafb0dd90af18598aaec60e88ae13f666adeac070ade478c5adb40031ac905a35ac6a2aeaac36fad4ac0707d9
  | 8, 8 => 0xe4491768e39c45fae2b31bb3e1daa23be1b418c1e1424fc0e10884fde052c65fe02ff8c6dfdc66f4dfb9ecf3df3590d5de745541dd4e61d9dcdb46dbdcae7700dc400327dbced63cdadfddefda3e4308da3bba91d9ce1a0cd8a178c2d8a058a1d85ec19bd7a55292d702bf77d6d774dfd6069045d544fd3ed4faffb6d4f91132d4029aa7d3803890d3261dd9d2ffd68cd2ef3c3dd2cc32a8d12c9509d0a58c92d0a04b2cd0198869cfa4eee7cf2bfc21cf1e1ca8ce88a557ce791111cd8669b3cd75390ecd221a8ccd087d4bccf611f9ccaea0ebcbf453a8cb4cccc0cb0bf4d2cad798a1caada87dc9819739c88e04d1c8755623c7b2b977c78ef939c6fce2b0
  | 8, 9 => 0xffa59132ff4ee851ff42f187ff27f417fe02d276fdcbb131fd7c02acfc481500fb8c9ad2fb7f6cb6fb10db2cfa8ae9a3fa551912fa15893bf9cf5244f9305a69f7e6f7f4f7e43a7df6ba45b7f6b1a46cf65a6128f60d202bf5fca222f589f083f4ea3e47f4d53b27f4a87c20f3481209f2d2750bf1c13b9ff16dda4df110d2ecf0cb414af0c94cbff09d6ea6f07ed1b1f02010b5ef56e089eda38237ed407379ed235708ec49cb77ec02065ceb937f53eb5d2db6e9ece1f0e98d012ee955a311e90c618ae7b46f4be7484ecae646e807e642a797e5b9d19ce5b3348ae5427ecae4f1973be48b24f7
  | 9, 0 => 0xfbb07c3ffb97cd91d292fa8ecbc2a3a1c439c78cbe137c31b2f317faac905a35a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d475dbbe83dd5d1c12eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xeca18601800798c404c039880a0060000164c020060b188098073101048c00000c024401d943054300e6202031800010d300803988c828601c56310130020b1880980000c004880000000000001663101300e62022a180000c0038803988082860000300062000032860900f3101028c00006098040000610c1201001a82a10000118304806328618060000058c0200001802a10075101150c000000000005c163101300
  | 1 => 0xc091000018845480000c620240000018142000021a8610000000150400000c81c4000043412200002320a10000181058800006a9a8400006050c200001926410000184454800002c81c4000042412200000000708000000028404000522840000038142000000000002001802548000082814400000000e10100000000018000001840400012284000000000001003002a900000060388000060014401d4464c0300
  | 2 => 0x3006a9000000a048800008081c40000054122000002c8a10000194314800000002420200650062000002c051000001641480000c282c4000000812200002282a1000010101880000001902020005802200000142a10000000304404008c1aa4000045514200000000b0800001603880000c418a4000003812200000042a1000000a05080000808244000005414200000002a0808000e15080000c022a4000005806200
  | 3 => 0x1aa031000000004840000408a84000045454200002000510000016048800000021020200404142000012a0710000012150800002081c40000001441010002c2a100000c1028800004a80c400000581420000202801000018c454800008c18a40000620d52000018201100000120508000084a104000015014200001020510000115028800000002c202006210520000202609000000040040400408044000045402200
  | 4 => 0x1b20a100000d5048800000101c4000001914200002326010000006028800006c12a400006010d200000040310000194008800004a9284000000002100001aa0a10000095048800000000820200104122000002c801000000202880000800a84000025414200000340a10000000018400002082840000265142000002c6090000185430800006a81c4000030454200002304a90000195038800000b1024000005915200
  | 5 => 0x2182a10000100018800008c12a4020016015200003084a90000000050404006081c4000004914200001820310000105048800004081c400004540e2000002c2a90000118038800004080c4000045406200002280a10000194038800004c82840000000c01000020a0a100000d80088000040900400004640e20000030071000005502880000ca2024000003914200000aa011000000a03880000c0a10400004140e200
  | 6 => 0x2020110000016054800000a8a8400000010c1000002c809000010004880000209804000006901200002022a10000016434800008618040000360952010002c849000010d1508000060824400000540a200002122a10000019450800000a80440000204122000022a09100001010288000060828400004340a200003086a90000081050800008a828400004240a2000021a0110000000350400008001c4000042402200
  | 7 => 0x21a0a100001050088000000004202000540e200002120a10000191058800000b1aa4000005406200000b20a100000d515080000ca824400004340e2000002c4a90000109038800000b08240000434062000012a2a10000109018800006a814400003540220000132071000005504880000c2212400002540a200000006288000041028800002a8284000025402200000820110000101104800000c824400001540e200
  | 8 => 0x4204000000102200000010510000000400800000025040000001922000000041100000006088000000254404000002a200000010d100000004a88000000450400000021220000001151000000080080000002144000000028200000005510000000050800000032040000001aa2000000101100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x40041601080041e0e00834180b050240201008200e06008040201008040a04018080200
  | 6, 1 => 0xd0643008030040201008482e010082c160b008582a06008501008098042411058040201
  | 6, 2 => 0x80442200407c3208040780c080080402150e8700201058203608
  | 7, 0 => 0x1b09022351a0cc6431180985e01008b8222d16004222b150a450010489c4c11128904622
  | 7, 1 => 0x8048e2c159188a442110c84412004402011f8f87a11008f0021100804763a1c8e06e2b
  | 7, 2 => 0x16090b05715958aa5422104a63f21948a2272813c7c4e088049a4c259289428088449248
  | 7, 3 => 0x339984e4432824224e15190221131988c22b1a98002482f978505d13888565c2d968b227
  | 7, 4 => 0x38844562b269542270121bc566537110da6c35090d6480089c986a141a4d039089642224
  | 7, 5 => 0x3e9f0027b089e8b201241a8f2433c0ac0211088f022243b88cec270e004ea273a1cc7672
  | 7, 6 => 0x430440226428040208122108a51418449c3f08a08024e26205007f271246c7e088b05665
  | 7, 7 => 0x48134aa27008051e24120451c8d008f82224460a802244589c74241aa29124c242210e01
  | 7, 8 => 0x17804d8992396530274ba585611138f44e19350ad2a221100528934409c685f492450643
  | 7, 9 => 0x5228c56582b8b906a200a85401100a7c221108805109e280989e9d4e0046c9b0889d3436
  | 7, 10 => 0x361e466113f2a0488e00938f2a71e04412111400422013229822a5440209c5f349882228
  | 7, 11 => 0x579bd2eae568048cac322ac7e34009cc8401550ac764c04100021124aa47a24230b05844
  | 7, 12 => 0x122d04699270040e4717154a8b3218d490954d121643658ac04c2713a600265250045043
  | 7, 13 => 0x5c8050c4326804aa702c15c4e0100a0c02243116570681eadca250278ac965e00ad842b5
  | 7, 14 => 0x3504528c05f824e0be5e8204e6e17991169413a609c112f9bd78015da284e59121a4d0ba
  | 7, 15 => 0x212c223b3f320b2110880402111b31d8c65629d888273600c38c461b098201201e42211
  | 7, 16 => 0x4e8451cce3c0d84ecd0889934991584422cc65a5d1096048452aca00b240201009cc567a
  | 7, 17 => 0x422c48341727410d6121050c2400845aa01130f9a8ac69b49448368b405c3600a504ecf
  | 7, 18 => 0x1110c02dc15aa4222b1e91c1011008dc2227008cdb6276d289b246138f422116c005ae91
  | 7, 19 => 0x8845302b3f12850582b8d0026f170444e5e08891bc65230044e5815908a04f08951ba40
  | 7, 20 => 0x170059401250f1c29a0888c022b38264aa65089504c647037c224208ab12e96340445695
  | 7, 21 => 0x159c0862c371cc02013b0ecd268088b0781171288024b36044227432ae848274e9782236
  | 7, 22 => 0x88dc50e83b35c38e7730fc44e519830727408939c80b00890987903045c6653d124867e
  | 7, 23 => 0x89bc4e6515919062a131086a7a2c89c82652436c4e0e08938802b158047ae908805523d
  | 7, 24 => 0xbbc2201350f0bc2312134aaee08805da552a164482454a19d8eb1726022ea2509c2224
  | 7, 25 => 0x15934a40148821e8693410422ac3500558f3120f8222b3a045e44378844be2b00bc00224
  | 7, 26 => 0x9004de11088ac22977ba59ec59328f52a2b2e8044811158906c431f9c0486e13bd44e2b
  | 7, 27 => 0x51045fafc0084450fb009e8025100891109d4ebe86c0111268dc01273e4ec247c2643801
  | 7, 28 => 0x258451cff1e3f9442a
  | 8, 0 => 0x120bd29078310c023a00c144894820be063a12044028a1209205014a400022f08a29b82e
  | 8, 1 => 0x890ca594a432108a85c2803031389e0001088bc022408a52124b008ea11023f0bd584b
  | 8, 2 => 0x6e005151112250487e8189e0a2482c40564b61250490f08c3a0a4e13c345e4e1d4160628
  | 8, 3 => 0x25a5227058889c8624809fa1b12178e822243f1f9584b25c34030380090fc114509c023a
  | 8, 4 => 0x8ac545e24088ac74273f0460b072c996170308844967e1212e022417c1558271d4262824
  | 8, 5 => 0x158ae08e71204423001245a10ac00844482f1230822248789023051200606018a090484b
  | 8, 6 => 0x178ac48278a0905e24810b85f038343c22271209c5110822284c943ca28027e808044905
  | 8, 7 => 0x120e8227e8609c230027371142813b704f071209cfc2f28892149412044490c17c0c4905
  | 8, 8 => 0x892022b1240c2224888921503450444e2712459282b1399497054a09022244a414022f
  | 8, 9 => 0x88ae0a0145092190784892042b17c184d13159f8482482448867e120461627450be1b16
  | 8, 10 => 0x8a8460a7e258985710088909705158e9142481c285f092c8e8482b1209e2801610ba170f
  | 8, 11 => 0x86804480182a50222f08996267e88b9c571473890962413c200305138902211008b8022f
  | 8, 12 => 0x1240c02598b004742e1390c4824159f8ca2b848984e1100c0e270500c4a07073f250967e
  | 8, 13 => 0x81a504e24810a05f060889096941212e08271222803151d42056ac80c420a7e120045624
  | 8, 14 => 0x1589c489482098030c138900224122284e2485090226581c0c2211120adce2b454549c94
  | 8, 15 => 0x86844964b4a0bc490f880922201258bc74010089c228a818ea0043828b848274509c02dc
  | 8, 16 => 0x25806244e328044828120ea0b038009e130b2584528111244d290a0892e24593f0044824
  | 8, 17 => 0x2189cfc94138ac747e1389d584e08804502b860062a8a15844222e12415850587c142303
  | 8, 18 => 0x8180529078584448942590cfc59120045e7e1789c491413c1a07085622a210315b9c9624
  | 8, 19 => 0x20a011389184268b098b24b800044e270089cfc4e13c0c4e01120a05e11
  | 9, 0 => 0x120442211088442224088442211088902211088444811120902211
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 4 => checkCutEntry dom_115 roots_115 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 173 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 173 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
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
private theorem z7_960 : ∀ i, 960 ≤ i → i < 962 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 960 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 962 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))) (range_split (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896)) (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960))))))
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
private theorem z8_576 : ∀ i, 576 ≤ i → i < 589 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 576 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 589 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 40 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 40 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282224388483914516077855917465403392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_104824__k11_aux

theorem PEqualNP.Outside.V_meta_104824__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282224388483914516077855917465403392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282224388483914516077855917465403392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104824__k11_aux.upper, PEqualNP.Outside.V_meta_104824__k11_aux.lower⟩
