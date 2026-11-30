import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113372__k11_aux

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

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfa00f000a00000000000000000000000fa00f000a00000000000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfeccf000a00000008000000080000000feccf000a00000008000000080000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_125
def pairsG : List (Nat × Nat) := [(29, 93), (44, 108), (45, 109), (57, 121), (60, 124), (61, 125), (76, 108), (77, 93), (77, 109), (85, 93), (89, 93), (89, 121), (92, 93), (92, 124), (100, 108), (101, 109), (104, 108), (105, 109), (105, 121), (113, 121), (116, 124), (117, 125), (120, 121), (120, 124)]
def r1sG : List Nat := [29, 44, 45, 57, 60, 61, 76, 77, 77, 85, 89, 89, 92, 92, 100, 101, 104, 105, 105, 113, 116, 117, 120, 120]
def r2sG : List Nat := [93, 108, 109, 121, 124, 125, 108, 93, 109, 93, 93, 121, 93, 124, 108, 109, 108, 109, 121, 121, 124, 125, 121, 124]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [115780934524268]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x96b4deb0
  | 5, 0 => 0xf2d1af5667c369aa
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000cccc0000cccc00022222222222222222222222222222222cc00cc00cc00cc00cc00cc00cc00cc033333333333333330000000000000000cccccccc00000000cccccccc000000030303030303030303030303030303030888800008888000088880000888800033003300330033000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x1f582ba8c5
  | 6, 0, 0 => 0x1fab46
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83e392e8fadc73dffffffc0ffc03e30f3f7280e29c73dc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc3eb96e9fadffffffffffffffe97eb3f7f76c1ea9ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(15, 31), (23, 31), (27, 31), (29, 31), (29, 93), (30, 31), (44, 108), (45, 109), (46, 110), (47, 63), (47, 111), (50, 114), (51, 115), (54, 118), (55, 63), (55, 119), (57, 121), (58, 122), (59, 63), (59, 123), (60, 124), (61, 63), (61, 125), (62, 63), (62, 126), (76, 108), (77, 93), (77, 109), (78, 110), (79, 95), (79, 111), (82, 114), (83, 115), (85, 93), (86, 118), (87, 95), (87, 119), (89, 93), (89, 121), (90, 122), (91, 95), (91, 123), (92, 93), (92, 124), (94, 95), (94, 126), (98, 114), (99, 115), (100, 108), (101, 109), (102, 110), (102, 118), (103, 111), (103, 119), (104, 108), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123), (112, 114), (113, 115), (113, 121), (116, 118), (116, 124), (117, 119), (117, 125), (120, 121), (120, 122), (120, 124)]
def r1sG : List Nat := [15, 23, 27, 29, 29, 30, 44, 45, 46, 47, 47, 50, 51, 54, 55, 55, 57, 58, 59, 59, 60, 61, 61, 62, 62, 76, 77, 77, 78, 79, 79, 82, 83, 85, 86, 87, 87, 89, 89, 90, 91, 91, 92, 92, 94, 94, 98, 99, 100, 101, 102, 102, 103, 103, 104, 105, 105, 106, 106, 107, 107, 112, 113, 113, 116, 116, 117, 117, 120, 120, 120]
def r2sG : List Nat := [31, 31, 31, 31, 93, 31, 108, 109, 110, 63, 111, 114, 115, 118, 63, 119, 121, 122, 63, 123, 124, 63, 125, 63, 126, 108, 93, 109, 110, 95, 111, 114, 115, 93, 118, 95, 119, 93, 121, 122, 95, 123, 93, 124, 95, 126, 114, 115, 108, 109, 110, 118, 111, 119, 108, 109, 121, 110, 122, 111, 123, 114, 115, 121, 118, 124, 119, 125, 121, 122, 124]
def mpG : Nat := 0x7fffffffffffffffff
def pool6G : List Nat := [117988581268844, 68433735152159, 128880114999154, 113452488029804, 113624687275122, 68425145216031, 67308402928671, 103617128262749, 65074852162591, 112555380137324, 95998549584927, 116953493741420, 117850601650540, 128905780359788, 112417404559212, 112417400910700, 128905783943020, 112348684820332]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 2
  | 5 => 65
  | 6 => 1129
  | 7 => 3129
  | 8 => 1431
  | 9 => 62
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe087c3c9db2131de
  | 5, 0 => 0xfaed9c49f7ef52a3f3dad5e6f2c68245e883debae237f742e220beb0df17eacbdec1fd5cdd706d52dcd2d1b7d6e4d940d420fa9acfeb685ecc40e174c9508720c6dd7cb5c373194ec082f6e7ba164528b6be8e3eb4bf1d7aaf588b8fadd5831ead1cc2c4a4750236a105cc649f0e704b9a6f647797afe5b4901f6e8789dfe68e882ea3117a3da3f47951ce6b749a19a7740c6a6071bb67826df7c2366a3f91e269a6ca88549011e549839a1245e69c0c44d95fda4231ae9c40f7b9843bc24eed365bbd02347094f23368975d2b5ac1d02423dde0209386551fdd80a31d39a11f14e6907214e49302132388a30ff54925082c9872072689a30540e5820290c1a2
  | 5, 1 => 0xfec51148
  | 6, 0 => 0xea4666b0e95b2d20e2804040e228d240dfdc9e40db46dc90d47d0100d2aabd60cf95e9b0ce4ac8d0cd7b27f0c94f1bb0c0d30cf0bc3b1190ba8322e0b94be8b0b6e3f9e0b1fe2b00a9316b30a59e01b0937f7cd08d41cf308afeee108668c9b080017c807bebb47079ff10e0782753b075255380702293106fd25fd06ebe7c806c5cab8066dfd120643d6690641a043062a8c4006189ea705c4575f055acda604ee6d670462f93a0453b61d03eb20ac03aa6b8f0389c452033fbd94032a9d5c031861e102941f4d02869e590258bf760235835e01e5ae7c01bf6e1501b1e652014e01630134b9bc012cd39a0123acfa011bf20200f4df220086150e005bcbc5
  | 6, 1 => 0x1ce117df1c8bfb3f1c54db261c1324611bd8e0cd1b94df161b5059e71b4473701ac877751ac69fd71ab6dea11a2adf891a1df5bd19f772eb19f5bffe19dc3442198b26f2197e94bc18b0d4811887e57917f6bf5a17d72e3717c0eeca175ba1f5172f504a16fa0b4516f48f3c16ee493b168b058316138286160c47d915c35e00159f655b15634e7715375ec5152eb91714f5b0cb14e6531a14da6b6e145f84c013f9e9c213ee828513cd3d5913a4e03213a0ea8f13863b64137f6384136587f3133958aa1327f512130cf0cc12e08d1f12b3e27b1227235f11f6fb6d11d0385e111cf13a11061f4010fb5076107f24e6105993cc0ff9a89e0ff549250fc615a7
  | 6, 2 => 0x2d23ed9e2d166caa2cec23da2cda56452c8b239a2c81572b2c5aabf92c56322b2c2dda752c14dabd2c0753bf2b25f3822af4b2242ac7bcee2a9be54b2a98a2ef2a734c132a22c4702a170c892a164d3b29ab90c1298ffe9a2974b4cc29653102295071f82925bac728c76b962896356627d20a7d275e69d92737d30b26d7f7eb265faba32613a92f25e549e925a04fd725522eea248b12442478ddea244f20f523dca28723b9815f237e8f1522529226221cb35c221a1a05221807d92216ec2821fe232b212413f620c376242092ea8d207120d2202af72b2013c4031fd500f11f2b4b1e1eec2d581ed65ab01eada4721e9f2ddc1e14e46a1dd3fc5a1dd29bfc
  | 6, 3 => 0x3979cb6c396569a03904826238afad0c38acef773881f6da386f0727386e5ce6384dae2438350bf6382c4e28380f1f78380d5cdb37e1ea7f37c389063768ac9737681ecc3701c37136fc6ff636e8cd5a36a731c2369b6fb8367d8b87366fd6a236645d4e36437f9d3638007f35b7eedc35af3ae435a915c7357c230b3541882b353e5abe34ba403734b9034d347b67a43377c0b93373299133711f33334a799e3334d20b3313d6073310d8b7321f64643211508031e8103531c3226a31b11639316da87630f788cc30d6b87e30ba5a913053fe043006928d2f68287b2f5b85be2f5af4462f1f946f2ec2f4722e8c164a2e8298612e14d65c2dbbb41b2db1fa70
  | 6, 4 => 0x45c01f83455bcfa34526b76a451fede044cfdaf944786ef4445c0c2444352748442f1a90441ee50343bb6435432fdfb9431e554e4308efc842befc8f42912947427d23964245c91e4232ada6422f1be7421f0aee41f8eb4d41e9ba9a41e65bcc41c7408241c1171041b82a4041a5d814411a644b40c4e22c40bddeb140aadbb63feeca0b3fc4d69e3f91e78d3f8ac88b3f8976c73f65e7f43f11dd093ec517fa3e7eb8b43e6a19c23e65710d3e2596733dfb43f23dde24393dc2256f3db8981a3d63f4443d63938e3d5b49d43d2ad4bf3c140ca73c13f3cf3b8b1ec73b7595533b22f5be3b0fc9103b03cd293aa4eca93a7f17023a26784039fc888039d3a6b0
  | 6, 5 => 0x54c05023548bc94e547bf2f5542bf4c153679f54531e286452f7785f52edec7852ae7b585262709e524bda1852107a4152020a5551e79df551d9a7c151cdb86d5135d96c5105bc2e50f2401150cc37c550c2a47750ac99ed508c01604f80664b4f30967e4f2f28c24f2c73cc4f15610a4f08ac3b4e2c07c74e010d694dc63fc44d8782494d21f2fd4c96ab504c8e24dc4c1573b74bb3e2474ad5ee674ad4c2d24a722e714a219f0049d7aa8249c79969497473f7491a439a49048f0148d8e97f4899fabe489671a4487fd2fd487f2d4b487e45b548748329477d0a9c4776b153474006c7473dd5be473343904732b86c469d14ef468b59574624709c46116da1
  | 6, 6 => 0x6542b56564d6dd1464bac39664642ada6425a81963fc78a863c2386763afa25363672396632b32476285c9bf6267bfe46242f804619bd5a760cce5f660ccbe3a60c98be560b7578b60b30b41607b70a660726b07605dd7ca6038e4185fced0e35fb0ad315f6c19bc5ebf03865e4f72a25e17403f5e0cd01e5dcb4cc65dbe5cb95d8c6fa05d78d8875cf97a5b5cb08e775ca5c0405ca3be805c65fcc25c0c6fb45bbe0abb5b6c0afd5b5fecf95a69aca759ff9c6c599286ac594311d4593f70895929d5e6591270ca58e4630158a5e03b5898ba935857cace583537485804c976577bf22b576a2496575116b1561d88855595dfde55471c1e5503184854e4eb8f
  | 6, 7 => 0x72eb459572d7044472b4e408728d3149727b8fd2720c742771fb1f4671e78f6871d095da719c3850718c8a5b7131eff770b43eed708165fe706e2e007050d2d270211b96701f1e267009635a6fe52a476f7523ed6f0df9ae6ee50a506ec57ddc6ea6be286de139446da3e0896cd4e84e6ca9f0d96c9c42da6c71ce686c6b0fd06c3cfee36be73f656be3239f6ba5d1876b81f52b6b7154076b5677d26b2fd4496aa947506a9e64296a913f026a51646869efa3fe68e3c37e68e16bf6683faae067ebded367bd7f8a678063ad6771f7da676bc1a26756decf672b6edb6723986a66ac4a076686beb0667753fb66403ae365def1ef65dbb60565d98a3e657d2e3a
  | 6, 8 => 0x827dbd8a8264aa988253d980820cdccf81de880c812b696a81044057808e93d58079e4b780511482802e744d801d4ce4801406697f66e1307f54d1e87f4fca9c7f2756ce7f0bc1467edd2d267e7e89fa7e74399b7e5b0c067e497ac17df76da57cbf41307bd099eb7b83a8a57b1f57257ad375807acd4feb7a879e317a57d5bc7a392a687a2c12177a1415af79a5d5e27989735e792f912b78ac5be7789afcba7876b417780fc81677f062b377d5a3fa76e68b3f76e0827276db589376bf3d9576a609e77684993c768331e275f0c13675ab413a756cf263755077ac749ef861746778d37437d7d0741a191f7413df2b73b4ca1a7345c9fc7338c80b7324aeaf
  | 6, 9 => 0x909856a5906ec0408fdea9848eb4e7088e3bd6d58df247078dd563308d85b4158d07e7708cfb33508cf978fa8cdb9e198cd45e178c6343218c03d5198b72df238ac8214c8a8531b28a72b4818a5ca7748a59df148a3754aa8a2145cb8a14189289b9a84589a5c8f2893ffff3892c9697891dae6c89134ef0890e09fe88fa873688efdf2688e2329b88d3745688864e978880aca4887d42da88412aec87df928c87b76a0187990550875e0c5e8756b368873d5d3687193fc286fb328c86c78a1c86a3082386954cf486595ba58647d490861e87a98601c26e855682a28555aae185491ce18517d38b84b65c87836b2d9e835b9844835527ed82f3c59a82e3f6ce
  | 6, 10 => 0x9f8617be9f4b4a0a9f395bfc9f059b0d9efb77f59eae64619e8589199e731fde9e6bacfe9e5191159de295f09d8535f59d84e3ab9d7a1f5f9d0b7e099bda2ff19bd9d0d69b7e0b3c9b13f4c89aef140a9ad4445c9aa179349aa0f1cd9a9d509b9a7b28029a68f3a89a584fad9a4de649998d2593996fdb82996317d39938f22898d9e5aa98d8cad098a36eb0984e5152983718c097ec637e97de8f6497701c499740354796c33dfd96426e2695dc2b6795bfa29a95932e60952e44db94ba509894ab630f94981b2a93c13eca9394e2759386c76292e92bc7929427f79275498f9266a6f991fc2bdc91cf06cb91acaa46918796dd90f9bbb490ee38c190c31e76
  | 6, 11 => 0xad761784acf44a32acc9f550acb99f1caca7f892ac493138ac362388abea224eabc471b5ab992b85ab85b20eab67c858ab55b5bfab053593aaf7b49faab9d2a0aab446dcaa9b4a91aa0902ada9f12ff6a94a4177a92efbeba922048fa865091aa858544ba828f032a814996da812dd21a7fdfed5a7f8547ea7d9fea1a7c636e9a6fe8980a6fe7610a6af55eba66caadba632999aa5b48097a58fd4dfa589b37da515bc59a4b42faca4635603a435a433a3f5e28ea3cd565ea3bb2b54a3b1baf9a3640776a3543962a31f5a1fa2b3650ba296240fa26647dea1de7c20a1bdea7ca19f0fc2a19f0113a16d0681a1212730a076eb29a03bba52a03b9f6ea013eafe
  | 6, 12 => 0xbe6a3660be40317cbe3edb35bdf8c20abdeaaff3bdd9188dbdbdd455bd21106ebd059b76bc53fda5bc230078bb665cb0bb2b31b9bb22420dbabd3c41bab5375bba746958ba61021bb9d466c9b9b69b01b96c66bcb96108cfb920c377b7ff3c3bb7649171b74219aab71bc37bb6b227ecb66f50f3b6594fffb5e0c637b55aab0db528d456b4db6b58b4194874b3cfce44b36cc8c7b3653eadb34f447cb2b15729b25b4aecb20ff1dab1c02771b1a7c703b17d3180b16bf22fb15546e5b0ceb3ccb0ce5a43b084f411b0704765b06b4fc2b05fa40eb033b271b0308a44b002e146afe3ff80af93b330af80f5e2af5357f1aeed18b3ae74ea36ae49456fadf4fb33
  | 6, 13 => 0xcd77f19fcd3cc00ecd21c2b5cce9f430cca6866dcc64c6cacc5b6996cab14746ca21cfb7c995695ec9886a33c95d90adc9439cb4c8be1d28c8a47e6cc87d8d5ec8122f97c76f959ac755bbecc750938ec7160065c6fddbf6c6d96467c66b6c2fc639a8ebc62a5cc8c60ba335c5e7aa90c575afe5c57362dbc520c3d7c4f17e39c4ddb49ac4a5645dc46b4bb3c465d48ec4500553c44d9194c405e489c355d519c3354ef2c2ef0bf2c2d3c695c289b0abc28381ddc1ea01a3c1e713d8c1a05aabc19f4a33c18e893ec18e6182c11ed75ac115d336c104c0eac091c10dc08118a5c07b5541c05bb76ec001035dbfcb5c21bf8de7fcbf557c39bec6be75be9a0d72
  | 6, 14 => 0xdb4414aedb2393c4db048e4fda278e90da238181d9c9fe02d9a3753bd9419791d8f78ad7d8d62860d89fcd77d860007ed85b6956d84d46b3d84bc830d7f92d12d7d7c55cd79c2441d790068ed75efb7fd74cea9ed6e2bbc0d6cfd7a6d6c81b53d68a7a14d64906d4d4d15312d48c598fd4878c83d46e1752d405cc96d3b25371d26ab654d26286f6d2625f3ad2179857d1ef6ff1d1ef4e40d1a62e9dd12d4ba0d0f02f3bd08418ced082004dd0578a59d0575b62d01d4626cfd4a4cbcf9f241acf9effb2cf71a7dfcf665090cf54733ccec49cddce66b984ce2c89c7ce2b89f5ce12424ece0305d0cdd62be9cdc0b020cdaf5c1bcdacf359cda9f147cd7e540f
  | 6, 15 => 0xe8c9e2d6e8c2a832e87d227be83b0c22e81c9c59e7df7535e7ac0757e7aaaf5ae76ce2fde74f12ace704dad0e6f88525e6e12b12e6c9c847e69a245be658141fe5e1d838e59cf1ede546c071e51a71b2e508611de4561c41e451d096e4179292e3f98f72e3d217cee39835b3e392bed3e3692e35e34c9d40e34217c4e3157cc8e2bd823fe2538373e1e52835e1711be0e13b87ffe1194f81e0a272b6e088c4aae084ab19e0532956dfe73059dfdcef84dfca11cadf8da33adf4548b4df0b3ad0ded8d5f3de9cc70dde7f031ede4012e2de32c728de2c2ce8de1a2c0dddec45d7dd952f3cdc5a8829dc0d47fadbbf686bdba84108db8544fedb5e2894db463488
  | 6, 16 => 0xf7884bfcf78125a2f765388cf6b22716f67371f9f6502ff1f646d690f5dd3640f5d78a13f5b9396ff5a4871ef443f1d0f409b2def3f65370f3e97a80f3e6424bf3175b07f2e23436f2d2782ef2ae7f89f29c8539f28e4b8ef287dc84f221ba11f20f85b7f1ef7556f1cbc740f19eeec4f184c1bef163e770f1628940f10d2761f08e08f9f0594891f03333e1f01dc986f00481dfef8b0171ef575ccbef0badbfee9586e2ee57065bee29aea8ee12e1cdee11e559ee01eaacedff1194ede4d075eddb89bded265bceec419747ec2d096dec261583ebcee7c0ebc22e38eb8032e9eaec39f0ead38026eacca1f6ea946691e97ef16de9447cede91becb3e8dffbfa
  | 6, 17 => 0xffb3482effaf8d5aff57df3bff4b6dfbff293433feee962afed3f6a6fe95b60efe409320fdd95365fdc7b43cfd2d8d62fcf22d8bfcf167bbfced093bfcec52e2fce41b1ffc8562b2fc8134ecfbfcf61cfbe76f78fbd8b59afbce27d1fbbe1c20fb8e4d37fb50e650faefb9eafac39b6bfa9a7e07fa48fb6ffa21cb67f9e4bafef9c0bd78f9676783f955e751f94cd436f9223e8ff880a269f865fa3af817cd58f7be7670
  | 7, 0 => 0x4597f0c0414915903d1490503ccfee40392df6f0387ae64037b8987037143a703652a720356ee20034829b803460249033fbd940333febc031333420307533202fecccd02f6ee5302d6b59702c3a51a02c36ffb02af43b602a8b17402941f4d02869e59027a56cc025be6850258bf7602451e7e023627df0232ae4b023088800217769f01ed0a5801db3ac101db182601c8edaf01c1d4af01c0a2e701b41d4201adefc0019b0ddb0195f83c016d24be014e0163014b17eb0145ee080134b9bc010daddf00fe0bba00f4df2200ef0bbb00eb1ce200e3454100ddacaa00dcd76100dc2c9a00ca600300c27d4b00774d64005db2ab003debbf002bd691002734cd
  | 7, 1 => 0x8ff05a508f32e1e08f199e808ef1d1108b33f4708b20ca808a9fb46089a90f10891d3ec088a59470863fbfc0854b334080ed2800800c97f07f001d107dca6b807c4f17b079ebdd60798688407560cf30752c675074f5184072f7f9a0702ce9706eb86ba06eb5efe06e6a5af06e6829306d3b6a906cb4f90069311150679547206702c4b065e0f150630f1ee0625404d061fa530060a6a3f060460e005f64e7405f3d59705d95f5205d5d5b505b0d54a0596c05b059368410587632c056a15c80562d82e055d923e05566afd054582d205382aab052bbb1a052a474c051f064b04f27c6e04e05b2604d04f7504c274a204bc78390484cc9b0469870f045ad592
  | 7, 2 => 0xd4d055b0d46f84d0d16d6460d0c48db0ce706bd0cdaac260cd661dd0cd582ae0cd142340ca67d530ca660d80c7135af0c52c6710c51f0e90c451f2e0c3bfefa0c33e2950beef12f0bda75390bc4e2d70bbf7f350bb16cc90baad0170ba8322e0b9a2f320b802fe30b5aefaf0b4e86960b4468b70b2a34c60b20270b0ae7b09c0ae101ee0a9c659f0a924d050a91bd830a8dbed60a6f5a300a6e173a0a5779500a52c2c80a448bfe0a43a2c80a3ba75e0a35e04f0a27a3d70a15f3e70a0e18860a04f85209e6949509deeaa409d4292b09bd396809af755a09a3f18a098f4acd0983d093097f3202097dd11a097a66210979dcf50975d7d209380fd40934966c
  | 7, 3 => 0x14550642144725c414351d6613db80c413cca60e13c0d0781399e5af139202bd138e4896137d159a1364e40d134d365e1339c75f130fd46b130cb9c812ba189012a63424127d7552125300e012373fbc12344f22122b43041225f8b4122445001217d218120d0f3e1200bebe11a581a2119b4df51193db23119117b4116fd0db1129b4bb11113fdd10fb507610e7060f1090d493108e2896106aac061050cf871019c3b41015f67c0ff63e310fd0eae90fba4e5f0facef040fa412380fa26a3a0f9e0ce50f5e5ebb0f3ec5f50f3ad1d20f2ad1fc0f0a59680ece68190eaf14a30e6fa2b50e617db40e18e35e0e150fb00e0758090d9595f80d903e330d69f8b3
  | 7, 4 => 0x1a35a33b1a2c8aec19f6988819edad7f19d4989619d2bfb619cc541719a37236199cc2f119796659195f3bea195e111b193520121931313f1925f70c19233267190ee44f19011df918f72615188644d01874ded017f3691517e67a6017bf34b417aac0af17942e81178e88c9178314c9175e0d31173e0bcc17219a4d1720c06616fa6d0e16f48f3c16db87d51686e5971677a176166ec1281665bcdd166030cc165ad6cc1656649f164f3e281634d8161633c682163044fe161db57d15f90cac15efc27f15e7beba15c96317159d0695158ea45c152fb4ee14fe3c5e14f1262514ea93a514e5f05114e2356714c0bcb214c0460a14b534d61488b2a1146ac20b
  | 7, 5 => 0x1ee4a5a61ec9a6f71ec5cdd51ebb6f221e8106d81e6fda161e4bb9171e42d59d1e2997161e0e51b91d9eec041d821bb21d69b1791d3c2d0e1d39f27a1d2d173c1d248cc71d2196c81d1043301cf51ab41ceaccc41cdae5cf1cd9d5571cd1546f1cbc460c1caf01861c93e7991c92a7e71c8e841f1c71e4881c5f6c3a1c5b2ca51c463f541c39af881c1b4f211c035abf1bf686361bf5e1041be5404a1baa94c31ba487b41b93884a1b6db82a1b5a390f1b591b101b45f92f1b28d0711b265ac11af3f4e61aefe2661ae869901acda2741ac9611a1abfa9ea1abab8251aa4a1991aa030a61a9034131a8af6b41a82b8fc1a64ce491a609bfb1a565cc81a48c752
  | 7, 6 => 0x23cd57b723ba3a9923b7bffc23ad2b2823981680237c27332373e94e235f00c7234cbabb233bb589231f235d231151c222ee6797228d49a2228b1eb222853e74228314d1227764612271615e225358f322508b89224177ba2238671a22296db4221f1fc421fdaa3a21fd997521f97daf21e5623521c76e4921be607321af3d4421833ea12174f911216f511921462e592119934a20e5525020d44a1520c57e8d20bb1b6b20b904b820b4be3920a9d5a320a799122095c482208cecac2086e9f02080df44205b4efb205258932037593c202c095d2014f6c6200418632003596b1feb3bf81fdc4e6f1fcdfbc71fa05fb21f5c86281f53c7001f384a711f303c13
  | 7, 7 => 0x28e9e73f28e7344628c747de28c61b1628b5cf0b28b34ca628ab0abf28a985ec2899f5ac2891e9e2288550a62875e74f28727a44285c4dd9283e33262829122c27e88e0527b70218279ef9052795f4ba278b7ca52763609f2757fe6827531fb92748aa8e274327e3273ffb7f2738bc4926bde4b62699e792268b58172688cd3c267a268c267858ab266ee026265d76572647d3f226089d152604191425c4919625b8ea7e259602d1256d331d254d36b025489d9f251f172e24fb646024f4c5d324b2ba8124a7126b249ed592249403332478ddea2465667b244f18fe241e76af241b42532413e44d24115f1d2409b63023fd98f423f78d4323f4142323daaaca
  | 7, 8 => 0x2df55b692dd1e7c02dcef4e22dc2b55f2db8c1c32da3ac5a2d920e5c2d8fa4172cf1b2a32cf0b8ef2cee09c62cd3970b2cc663a72c9af34c2c8ff57a2c76e7bc2c6d3d172c6d3bcb2c5edd722c4f33532c49b8e12c46766c2c3c23272beec9102bc41b672bbf38c12bbc8b712bb7946e2b92157d2b8dda0b2b895bc02b6ca5b22b6264c42b57f9062b57d14a2b2ee6b12b2a4f652ae907422adea7142abb391d2ab7031e2aafe87f2aacedf72a9d14172a994cca2a6230c02a5c92ff2a5397032a46f2c52a3517812a23f4e02a205bc929ffda8d29e3487529a144a8296a5fe529689b07294ccd722942d9d1293cc1c1293a71f929019fa529018c1128fb3b44
  | 7, 9 => 0x3312508032f7c6e732f7a62632bdc416328181fc327e91ab327dfa05327d376f32574ada3254bfcc3233e70f3202a67731fa49f931e6f3fb31df1fd531d1dc0f31bf4deb31b117213181ca61316384fa3101204b30ff854030f8a76830ea050630e893b330df926030c1874830c0c03f30be6335305d900f3056d5993043c9653020404e301a41eb3006928d2ffe65202fd35c222fce003c2fa98a592fa77c282fa364ae2fa1bc442f9746aa2f96fda92f8b2ff32f4f3ae72f45eb3b2f3605002f2ce4cc2efe886c2efc0c8a2eecde952ed47f692ea2529b2e51cea52e30869a2e2d98992e2af0ab2e2622262e1b1a982e17c79a2e1788322e06bcc32df7d7e6
  | 7, 10 => 0x39504cc23926d0fb3918c5e2390a1faa390150a338da970a389862be3878e26b386169bc3852705d3833d259382d9bbf38095fd837ed4d1737e6fc0437a61aa8375921fe37364ba43734ec3337235dc336fff84636e9b4de36c6481136ae2358369f19953698b3b8368252be367e9fd2367e3a47366f70bd365e1ee8365c1b03364a85543644ce5d361da6be35fff72035eabe0035d32f5835d2ac5935a915c73582d5673547af683539ee0d352a871635221b5634fde58b34fd8f9434d71e5234b1ebf234a4212b348bc674347febe2347c9b2f347ab70e3416267d33d34bc133b233f733a2557d339a8ba23395f47a338539b5335a973e3352c39633153461
  | 7, 11 => 0x3ef440913ed3e4373e9706b43e80882b3e608d083e5784fc3e4b1ee13e43a00d3e0d8eb23e02b9c43df1af803de8c5c73dcc738c3dbcd7213dab0aa53da1925e3d79f0be3d6d90453d57ec1e3d53b7463d46296d3cfd7fda3cdde42c3cacf7b63cabcc2d3caba7043c9cdd8f3c763adf3c7613233c6e50853c58ab683c26095c3c1464d73c01a6cb3bff9f2c3bf15eaf3bdd40a63bce382f3b8dcaae3b8a2cb03b772aa23b6cdcb23b5af21b3b56b80b3b30234f3b2e2d9b3af7f12a3ac82e5e3aa4eca93a73dc373a6750383a45c5f43a1361173a12801f39d7523139cae2fd39caa02339b5888339900e233985b8d03976a0a93971f254396d524c395d73d2
  | 7, 12 => 0x446036eb445677d744046dfa43ebbd4043c3903843c14207438791e1437b43b7436738a24361a93f4357b9f7434e2aa44345535f432daa8d431a00594316132142e5da05428bfec142799d314263db8e425cbab84257473b424d1e5142331049422a4e42421dfd1941f71efa41e127b141dca50e41c9edef41ba6c9041929f43418a3b5f4159779941473f4b413e9ec74131d7c84128b85840f555e240f0e39e40ce6aa1409b8bc2409b4a5c4080d437407c8821406ff8b6406732c94062af3140383abf402ec049400fab323fec9e6d3fc732ad3fac57df3f8e0aaf3f66c3a93f565a033f521db63f3de41c3f3526313f341a963f29a9003f0ca2f23f002887
  | 7, 13 => 0x4ab9876f4a80849f4a77870c4a476bf94a4638e34a0e0cb44a07da0049f55fe149e29aeb49dd75b74991c11b4982a83a49767a6a496638ed495d7fa14955a030494dc8ea493c112549356774491614e1491384b748eba98648e36a4a48d1af4748a6f85548a0f85a48a074f04890b207485aadf0484b38dc48471d16483e998a47f5327947f4ffc147c3045647bfe5134784e905477c226b4776b23b47690df2472c79c2472ba342470492d147025da046ef871d46ec3db946dcc42c46532d6d463433174624709c45ea104045d8022045cebaee4598f8e7459366d14574402345553f8844f49c9a44e646a044c5664a44bf3d6644b8bfaf449cab7f447f0811
  | 7, 14 => 0x4f9b58fd4f95f2914f9572af4f919e404f90c4e54f7e7cf44f56b0d64f56601e4f3dc68f4f30de944f0acf314f084cb34edfaee24eb8a3384e663a524e5f7b5c4e0d03524e04f6154deb8f024ddd2f934dcababa4db178524daf51624d9dd3c94d9b1f0e4d8676594d5d4d194d5c45354d5727714d568f574d51dbb64d4a38974d4a10db4d23f2344d005ddb4cdeec904cd1460b4cd092494cbfb1264cbf4ce24cafc42b4ca055284c9ddf6c4c37c6724c30b8a94c0a60d84bf21a1e4bef3d264bdef1464bd794d14bd606374bd5fcaa4ba1a81c4b8e6f574b8ca2ce4b7e4d8d4b6418664b4903c74b3f0d034b2f01524af7ca634af02cde4aebe4204ad973d7
  | 7, 15 => 0x549be3295497707f54907275548979ee5482070e547bf2f55478e2af5476faa35473c18d547039965465cdfe5462dc16545cc9b3542b245f53e2c52953da855c53be1ef953ba0d8353b93c0053b74a9a538940e053679f5453431af7533f520a532dee8452f7785f52e892b352dad34452c2d72052bede4352b0a2c652b0354c529265b7527fbf775251faeb5249152a5246ebc5522ec7565225c30b5205269551f0fd5b51e0962451bceae651aa5b7b51a930b251920652517d032a516870d5514ae523512f9fc6512a4ed851231ff2510e3f3a5105728150d1a3e050b7d34450a8957350a69b455094922c5048b8cf4fee32ef4fdeef984fd735c54fd24aa6
  | 7, 16 => 0x595d75275913de8958a89c8e58990b0c586e969a586b5a9a5852ae1558384a3758349362582cb8af581f7268581ea64357f4d63057efe95c57d5f08357bfedd657bbc01057b1f5d25795859a57896fd057836091577cac4657725e565744d1d65737814057365bbb572a3662571c0e9657105f875708b2f557070c4f56f8a74456c95de356b5173b56a319c9568b717456832d61567f2d78566cf69f566cd1dc5660e57656522feb564b7952562a450e55eca32755e8acb955e79f9b55e5f96d55cf124055ab7c24556ef3b35569db405561a41a555c568b554d3e56551f4622551bf51d5511d20554ff352254ff0d6654f180ab54c5ed8654c5c3a154ab7b94
  | 7, 17 => 0x5e1458e55e12bb1c5e0501665dfd2e695ddd22a35dbf7c615dbe5cb95d934a9a5d85382e5d81b6995d725f225d448e255d3e28165d2738d75d2039a05cf146355cc5affb5cbea7345ca815a85c8581a55c6f7e7f5c6f44e05c5f392f5c5e381e5c40e5725c16ec3d5c0f4d6a5c09abb45bff5dc45bf9ce315bf685265beec3b25be9bf4c5bc1c96e5bc0aead5b8875b95b72c7095b5bdba75b4e31865b2b97465af9d14a5ae63bb05acaf7bb5ac2e8765a82492a5a6aa0d55a659f515a5679105a50481d5a4a07d05a42c9925a3f1ea55a29214e5a25d2055a0c3c9e5a04736659df749a59c7dc1a59b50b9859b0721d59aaf6c4599286ac598bd127597b1e44
  | 7, 18 => 0x632d2c43631af7e9630aa4426308b0bc62f9466b62e9a1cf62d1bbfe62ccf2c4629bae856297adce6261d50e62571286623d36c26236c44d62369c916220231a621c3cdc6213a720620cbce16200c30661c4ca0961c4648d61ba7c1961b8fef3617e618d617bcd0261644d16615329cb610e0eaf610723526105ed176101f15c60fee28360fd27c860b4ef9f60b1a4a160927ba8603d677f6039df886038e418601628c45fe8db155fbf91bb5fbe7b1f5f93d1ef5f8fb3395f8d5de55f722f0b5f5fcfd65f57bf115f02e4255ef28c9d5ee1b02f5ea905645ea479365e7b632a5e7a70745e7a48b85e77ec1a5e6eae5b5e542e935e2af37d5e2937315e21f32a
  | 7, 19 => 0x68cf74db68c73c9868b92df768afb5526884795d68825b3468631a7e685f18586810395f6809bf0f67f995c067dc4fd167be2113679e9220679d2e7c67938b90678286006769073667626fc1675cdf6967429e446706b16a66fc8cd366eefd9966ea559366c92d0466b9bbb666b227d966a7d9e96681a9d2667c5d7c6667be1c664bf569664a0c8166411bde6633502566277262662613dc6606f8f366028f3c65f834e665e403f765a3f96a65a24d6f65a0717365774867655879f064e7d4c564e4a61b64cfb05664cd68a364b2fce3647e4f74647e3e52647282f164598769644556d4643c4cfc642b931f6401096263eb229463d7187c637cb39063794d07
  | 7, 20 => 0x6ddd217a6dc9ac696da735336cf595426cf2dada6cf2899a6cec92016cea09f46cd8ee756cd6c8606c9c42da6c99d2e26c908d566c85ab036c6c735f6c67603c6c4a3ae16c3955c36c1d2efc6c15e9156c04b9156bdbbe3f6bb9b00a6b9178b06b7f01cc6b71051d6b5e07266b2fd4496b2975c86b2186926b181bb96b12ba756b05c4486af397156ac0a9766ac05b686abe8e9a6aa947506a91573a6a785b596a7750716a5e80fa6a5d6d8d6a40c5b76a395ca76a367b926a1c891469fb154c69fa57be69e6285469d17f0b69cdb26d69944ca76989a0f66983ba1369659e8c6963b288695d184869374aad6931d89668f996fa68f7627768e6710468e1c6ae
  | 7, 21 => 0x743ee0ce7415c86473fad5ba73a5f5c373a42ebe7377417d7371a3f3734e1a337347d38f731dec597318b35072bce2ca729ad50472962d19726aa55e725cb801725a3bca72395a88722f1a60722e46e571f9328571f1dd7f71f0a60171e78f687199e6aa719899b9718d988e717cb6c0713c407e711e87ac70fde92470f0696570ec57cc70c409cc70abd6ca709007b3708c04e0705baf72705a60a27047e444703d20ac70303bef702d52ec7029b86d7014f6927001187e6fccf5116fb564ed6f2fc79b6f0d31046ee49ddb6ed9ebf36ed12c216ec921136ea37a076e93a4626e7d88a06e6c0d696e295eb96e0474926def1a866dee6d9f6debdad26de91069
  | 7, 22 => 0x79945916795538f8791c75f3790c87ae7907e916789757187887574278871243786cfde4785591a87806fab378005bb377fcaf7477f6ef0277e914aa77d9df2c77d838fe77cd98d3779190027787a82f776d562d775bb9297756b3d0774daf8577475998771b1afa76ffd32076f2570576e5e75976d780d676cf6a3a76bc47ef768628ac7671f94a7655c9c176497d337620981f7603029975fe789e75f169c575d861e675d6697375d65ac475b65fd375ae762f75a999bc759330d275904a58758df98c758401bd7570a549755880e175517b82754b76757516bf66751052f074ffc07c74dd188574d73a4a74c31e3374bbd4ba74b0678274ae44da74ac33e3
  | 7, 23 => 0x7e4275977e36f1407e2889a77e1cc0b37e1a41d17e0913087e0543c57dd0fff87dbea5f77dadb6747da3ab0a7d96e0037d7f39fa7d6c15fc7d66ed9e7d5f779a7d595e407d58310d7d573e807d52a5717d475ee27d4071177d3698b97d2c5a757d2b15527cea26557ce243177c6e9b6d7c4bf31e7c4a36d27c315e367c049b887bfd909a7bf5e21c7bce67de7bc7bc8f7bad60697ba893367b87862a7b7562417b6994847b4e4f277b4e07a07b3f20127b3c6fc47b35e3317b35cfc17b2df68d7b2cdee67b0f8c157ae2c92f7acfa6757aa4048c7a9ebdb07a9af9cf7a7bde1f7a665f637a11fe8b7a10e5d479f31e1879cd94e079a8cbf579a807f879a5d5e2
  | 7, 24 => 0x844de24684289c5e84219e82841b5931840328a083f5b6c383e51be583d8973a83d55b4e83cb0ce183c1538f83bdb7d783b6b3ff83b3d10983b1fbbd83af9dc383a1def08395fa12834844aa8327345183134f6283004e4082af60f18284bb3982649a2082483f6781f99a1681e2ca168168d1ec816145a2815e45788159c9f08146080f81123de180b06233808e49ac808cba0e80761e00806bd0108059dc058056f25480427f47802d20f9800163fe7fefb15a7fabc36e7fa338027f9565377f89ac197f7777bf7f7740317f6643967f480f877f273ed07f172dab7f0d5c5f7ef40c837eeebb767eed86c67ebd748f7e738c597e5895597e5022147e484667
  | 7, 25 => 0x88d0d83988c1d22088bb6c9588b7e00c88b09445885e78c28850a225884a06e7882df267882318eb8822531b8815067f880cee868805ca0187ef607b87e6404787d8f01a87b2204c87acb57887a8c8a68789bd6f8778908f875cc5a7875bae16872c744a8706894b86ff133186f5959186ef078086e9adc286d4761386d07f6f8698f625868e9052868b433b86798d9d866db5728645f255860495ee85d32e1385caad4c85c8c0fd85ad787d858b4554856ed5b285636a5b8552b6c78550838c85325e868515a65e8505c93884f56da284f1a8d884e61be584bc4dc284b65c8784b54a5f84a2a97384a1dbd0849fbc26848f9194847892e4846045eb84554d61
  | 7, 26 => 0x8e0bc07a8deb1aab8de4625f8da15e9c8d75558f8d6344ae8d6196138d581d288d4c72af8d44168d8d32f1478d31ab898d2b7cd68d1a424e8d103f4f8cf059758cec95968cafb00e8c8f94688c5688328c54985a8c4661908c3351a28c0fcc978bfecba98bec974f8bcb13fc8ba885288ba7fbe18b7973b78b41456d8b411db18b313f378b2418278ae13be38ac96ee18aab6d888aa2b39f8a9de6938a6c67b38a5a1f938a4cadd08a1f818a8a0e8f928a09ebf989f3052f89c6a16e89bda9a389a81592898c180c8973e9a489717e80896d434e89602e0789517772893ffff389260e28890a3ec5890a1709890870db88eecc6488dc4f8288db1f0e88d88a2d
  | 7, 27 => 0x9347b7de93455bfa9334d6a192d4ce4892cbdb9a92c4af03928964119270e239926ace639267466c924def039248a4349236fb1a920fd1ec920a767e91e1bce691d5fadc91c827d0919ee87291945fd9918535209172b72491728ba3914b90ad91498a07913362cd9113a2ba9112ac209110daea9101121490fb7e4b90faa97290f27a0090f0952e90e37b6190ba62dc904022009033c7bb90274c788ff4cb5b8ff38e718ff1716e8fe67b148fe15a178fdbb7558f599bbe8f4736618f212ce38f156fc48f0e14ce8ef59ee78eec82708ed7b53c8eb7a4f68eb24bdd8eadb4b58eac1c1c8e765a8e8e71c3668e70a8f48e4e612b8e4a8ecf8e112fb38e0f8722
  | 7, 28 => 0x993a6305991a769d98e7b53998e705cf98dcbe0e98d826ea98d6290598d142879886f9ef987ee8d79805368397f39fc797f0b82f97c6b54897b68f5e97b63d4197ad9c0c97acbdb1979656a29745dae597457b0a9736c0d697047a5c97033c9d96ec295d96c9241496c5a9eb969f2afe9675137a965d80e2961a9478960ed42695c5ea9c95774b2a9575994b9575767695738f3a9569810e955b5d46953208b3950e31d49508a4849507528094c06ab994b8725694b4569094b35c5a9464037594492138943f0d869430861d93e2e59293e0da4193da54a193c5aa7593c53f1393b4f31693b141d293ab894c9394e275938c263b938090af936f971a93646bf0
  | 7, 29 => 0x9d8054429d693aad9d68ba619d66ebda9d56dcac9d1ccf2c9d1992669d01cba69cf785229cf576d99cc42ee09cc06a8a9cbee8b19cbc98229ca0039b9c8253ef9c5450049c542b6c9c1267809be566da9bdba5659bc412cd9bafd1fb9bab27c59b8fb2109b7673659b704e7b9b69b2ca9b53d81d9b1fd6049b0f5f309b0e5f319b0d9c679adddd159ac401eb9ab5ef7f9a9a9c9d9a9081629a8f70539a8db0ae9a74c3bf9a71029c9a5a1d339a552cae9a53094c9a4de6499a3c17a69a3a2cdd9a383f6a9a1f04419a1ae87b99ffa31e99f0740999eba47299c5c77f99a96ef699a7df6a999ffc31999572f6998ff080998af3f99980fa6c9979e3b99958ef64
  | 7, 30 => 0xa21f608aa20951b7a1d88848a1d567b1a1d49452a1c4a359a1bba7cca1b94fa8a1af4b50a18c6aafa17419bfa1732308a1588327a14bf8c5a13bc272a133486ea1237ddaa11191f4a10f8fc9a0e86eb5a0e0fb07a0c97d86a0aa0458a0801229a0761805a0677c75a04373e3a02e964ca02b5c09a00816c69ffb52999fd86ce49fac8b849f73db939f55cc2d9f4f3b7b9f2dd7079f059b0d9ef5ef599ef5815a9ee8402f9edafe179ed902429ec525f09eb92ada9eb04ee49e9673539e937c8b9e6a6add9e5a14da9e58e0729e5494c79e2165459e176ecb9e0b91d79df5cf459dede79d9de821ad9dbfc3e49dbd96649db7aeba9d94ea5e9d8adec59d833d0d
  | 7, 31 => 0xa6c5ca76a6a46309a699e0a7a699b8eba6971700a659c14ca6572f44a6478cf2a638dc61a626a7f1a61adbefa610798ba5fb676fa5f962d5a5ecd2b1a5d35ca7a5d11986a5b70c88a5a8c2cda58839a3a56db6dba5285e4ba5131d6fa50d1fa2a4e76e44a4d64457a4d55030a4d3afe8a4cde5cda4bc5e18a4a1ccdca48eb513a45b35b2a458f83ba454e127a44f2b4aa41844bca40dcb03a4086663a401d783a3f43a8ba3ea7307a3d65963a3d0fcc8a3ba5e21a3b8d0d9a3af0e4da39daa41a37e26e0a378b4b9a36da1b9a328886ca3120dc9a30438a1a2d4b0bba2d128c4a2afe7d0a29728c2a27a91eba2754b28a2685d91a25e0fa1a243637da23c6f93
  | 7, 32 => 0xac5bd2c7ac564c50ac52b293ac523555ac5197deac2ccb35ac2c6002ac16f3faac124d99abdf3a6dabc7603fabc4f88babb50135aba20c32aba17a17ab992b85ab965530ab40e85fab392a54ab05ec51aafa63baaaf7b587aae116caaacc2962aac1d3c5aa9420a4aa91324faa806085aa7aa341aa69b3e6aa66fef0aa5056b2aa200ceeaa1d5a1caa0902adaa085ec7aa074610a9d8b1f0a9c9db72a9c19100a9c144a7a96ad020a960d11da94deda7a93de178a93d05c2a92d13a9a920f00ca8f88e46a8b96270a8b2df49a8aa1022a8984b13a890d603a86871caa830697da82e5aaba825fb50a825773ca7732e94a7158c16a6eb05f3a6d8d384a6d67604
  | 7, 33 => 0xb151df95b12b8a76b12b313eb12a34c6b1227ec1b11cd10cb11c225ab0ce5a43b0b93c27b091e1dab06b73f1b0512fabb044a1abb03607c1b01a02b1b0062f0caffadb47aff6235bafdf39f1afc067caafbc9eafafa095e0af95b2a8af93b330af7d8e39af7c2f46af67e2a1af667fe5af5c0aa0af476e04af44ccefaf18598aaf12edf9aee51bb2aea20834ae996afaae74d7b7ae5adb32ae59d2a2ae536968ae322b3fae320383ae27b593ae1e1c33ae1cc239ae0157b3adfba401adf88a58ade9067cadc0bf04ad977fb2ad87244fad5428b2ad4d9ebcad4b0565ad3c9579ad222919ace75973acd84cc7acc838f7acbd1471ac9d4b7eac910fbfac65e7a8
  | 7, 34 => 0xb78e6097b777c4cfb7599c14b754e947b74b13ccb7474332b73af671b739b4d9b732f888b7103733b710088cb6e288a1b6b87180b6a69621b6a0808bb678c9cab67811cdb6717681b643162fb63d3effb624a680b5f12616b5d0ec02b5cf45d4b5c10d88b5a4d64fb5a174f8b57b861fb56e394bb55bb435b5582c3eb5179399b4dc7c21b4cd11d0b4cbe86fb4c5a41cb45d2689b4098ec8b3dd09e5b3b5714eb38e477eb35d48eab3540f91b34f9867b33107d2b3269d65b303634bb2df2d80b2de4f3db2d420beb2b65ccfb2789a5bb2754e97b268be6bb25f9167b2115aa0b21132e4b2050e1db1e481e1b1c24a7fb1a7239cb1935d20b17be717b16bf22f
  | 7, 35 => 0xbd67066dbd2c47f6bd18fb95bd188341bd0f724abcdc24c8bca82f10bc53f60abc1a0e58bc150371bc0d280cbc041709bbf1e2afbbe8538dbbe2b39abbe2090bbbc864ccbb907fecbb7339fdbb70eca8bb377dedbb3418a8bb1884c3bb0557aabade83e6bace1b3bbac087cfbaa00935ba9b07fdba8f6dd0ba7e2584ba712868ba50a5e2ba48ed3eba286b0cba269788b9f98eaab9e1e8c2b9b416a7b9b383c1b966b376b951cb63b951b987b94cd0e8b948e646b9381a76b9375b9fb9012b50b8d73c9cb8be81a0b89cf869b89a4bd5b87582eab84bc6d0b846c6edb7f81430b7f16464b7cf8f64b7b1508bb7ae08a2b7ad1ebbb7abe818b7a1f54db7a087e6
  | 7, 36 => 0xc3b6e2eac37c0453c365f756c3246cf4c313fc70c2d5e48fc2c02331c2ac82fec2931cfdc25b691bc22a08b0c222323fc1ef4465c1e6d52bc1d83ae8c18604b2c1816788c16ce0f6c1609695c155e733c1417b0cc1322c55c1141562c0f75b16c0b3ed53c0ad0e6bc07bc80fc07bc497c078fbfbc05b6139c057779fc047c27ec03691f8c014774ec0116838bffec577bffe1095bfee87bcbfeb2b97bfb78c9abfaf7f29bf9f4a40bf9eb5febf96f89dbf861b63bf7ad17dbf6b8354bf602095bf4c849dbf3703ccbf2e94b3bf16cc31bed23e65be792b0cbe749380be65bd6bbe44c167be31eb63be1065d6bdefc212bdc054e3bdb64b1ebda6d551bd816734
  | 7, 37 => 0xc871f6cbc86f33eac861f688c83e3575c820d431c81d73e1c813aa97c80d557dc80901c9c7d6f5bac7d6cdfec7adb006c7ac598cc7a849aac7a59af4c77d6521c73cdfefc73b98b8c71c7950c6e5d93ac6e41e55c6e1bd74c6db6c58c6b2796bc67ed741c675c761c66feddcc639282cc61e73d1c60ba335c5f41714c5e7aa90c5d9fc4ec5cbca26c5c6048cc5bbbe75c5afee9bc59cfdfec59b4121c59afce5c58af705c577fa23c56630fac55fe14ac55a2346c5464492c537b917c53766f3c5321e52c526a1a9c522a6e1c51ee278c506b13dc5049210c4e86bb0c4aab6ccc490a242c47b72c3c45af3f8c4552337c41bf71ac3e25d53c3d239f0c3cac7d9
  | 7, 38 => 0xcdc71827cdb60cafcd8b460ccd88ff95cd88a925cd886acdcd679067cd3d5fe9cd333cd1cd3327f0cd221a8ccd0b20feccfe52ceccf82be2ccf20270cce9f518ccd6c374ccd5d24dccc7157fccab5ddbcca371dacc9c318dcc6544b9cc5b6996cc478247cc057ca9cbeeca11cbc0b069cba16045cb8a6b6ccb8040fecb7fffd3cb5a5184cb3d801fcb214f4fcb1fb56bcb03894ccac3a190cab28e00caafaf11caaacbaaca4f05faca4884d2ca3e3972ca148ff1c9f1aed5c9e3a425c9dbe0cfc9c9b956c9bb3a42c9b7449fc9af3318c9a4e676c9815435c952a32ec945605bc9234adcc91b24fdc8f6e72fc8ec387fc8c44279c8a27a5ec89102e4c8844109
  | 7, 39 => 0xd22da76ad229cd8fd202a09cd1e0950bd1d9f268d1d9204fd1bdbd06d1b12bfdd1833311d181a991d160406fd15acd80d1561b06d144a0a0d130158dd129873cd12462ecd0f9b3c2d0ecd712d0e5cc5ed0e5aa67d0d75b43d0cd38b1d0aaf3fad06dac55d06336b0d0563805d044fbd9d0344fcdd02833bad01d4626d01640fcd0100f4bd008803ed0070b00cfeac9e9cfcce651cfc44362cfb91ec9cfa4cb5dcf8088dccf7262f4cf6612a8cf407144cf1008b0cf007eb0cefcf6b9ceb9b6ddceaf5402ce860bb7ce805520ce638dd7ce5dcd96ce592518ce4fd9a5ce4e1258ce44f224ce2a00c4ce143b7dcded8847cdd866edcdd53e1bcdd1fc9ccdcaa175
  | 7, 40 => 0xd70629ebd6fa48d4d6f4d70ad6e6c563d6d05c5ad6cf33c0d6c199b2d6be2800d6aa6eaed69e9c4fd6901927d682427ad676759dd659e249d6586272d654ba97d64c5e49d63ff00fd633f60ad63069a2d6210114d61d082dd606e056d600ba5dd5e7c505d5c22955d582a74bd5669d3bd544694ed5028768d4fca1f7d4faffb6d4f9c91cd4e71ac7d4c61c2dd4c3fe82d4a27a0dd46a1c4fd43ee6d4d42cda16d40d082cd3e8f60cd3e6e70bd3e51f19d3c8e790d3b13f3bd3b0be5dd3a96ad8d39c51fed39c43abd3984e2ad382c7acd3608de4d34fbd5ad30e7a80d30e61ebd2d0c6edd2cd0fbfd28c1497d275bea4d271b2e9d263a3ccd2625f3ad240b5b8
  | 7, 41 => 0xdc3ecb7bdc2a033fdc232b71dc185a64dbef145fdbdf2e83dbd42853dbbbd8b2dbb49797dbb46fdbdba99926db8b9fa6db89aee9db80e385db6cb036db6756b3db640746db57d808db57c61adb4e918ddb2c0f0edb234179db126aabdae8fa02dae355f5daa84752daa16c54da8f37fada78f9f4da706628da4d867dda39067eda222d67da208f12da17b84ad9ec8cf9d9c529f5d9baf25ad9a827dbd98405e5d969bdaed95a882ed92f797bd90c5cb6d8c49050d8c1d1d4d8c02ba6d8bcdf0bd8b84927d823e535d7d4ee3dd7c9d0fdd7b888aed7a57b10d79fc674d761f70dd74fbb92d74b9fccd739dc77d72ae5a4d72631afd7244ef1d71006a7d70b250f
  | 7, 42 => 0xe16d110ee16874dae13de105e13c4d92e123dac1e0f8803fe0f0d7fce0e9f8b1e0df838de0943642e0877466e05786c3e0551c77e02ea024e0277a65e01c9ac7e0166d60dfdf8bdfdfdd4bbcdfcc4edcdfc005fcdf9f142bdf9914e2df7e4a35df752a01df5ce021df55726ddefaa3cadeea97d0dedfcd84ded807dddebad3e1dea8297cde7f64e2de635fcdde5a3219de2863bfde1e15cfde1a2cf5de1a2c0dde0c4de9ddf25f6fddf1c139dde397fcdddf66b8ddd6be4adda7b50cdd8c6fafdd749ccbdd6ea5dadd632c39dd455094dd34b4b2dd1f7e3fdd1950dedd191330dd188955dd0b76a4dcd3cf97dca10135dc9f5b07dc9dc650dc7605b3dc420a23
  | 7, 43 => 0xe619fd63e602ac70e5f923f7e5eb0704e5d3c32de5cd9ef2e5abbc3ae592816be58bbf71e571dfcee5714e56e563cd62e53d78f1e53031e4e52a800ee5131811e500e72fe4f43369e4d7559fe4cb9d88e485ba91e4761044e44dda14e43e99c8e43dce63e43165f4e42b306ce41c4841e411e8c5e3f062c0e3e840e8e3d9d697e3d20e2be3d1af63e3c85480e3bb37c8e392bed3e37f4679e3784443e36e83d1e36cade1e36622a8e353a926e32ee5ede32cc6bae329c42fe2e37376e2e25028e2d39074e2a5312be2a17daae2989782e287cdf2e270f368e2690cf4e2646d41e25f5db5e2443485e243d4c0e2269ec9e2079320e1ed1569e193e6c9e1843e2c
  | 7, 44 => 0xeba172a9eb936030eb795483eb5b6847eb57e23beb50b2f4eb1ba777eaf3ab7dea9f905bea86bbddea5ac554ea4dbb54ea43a18aea2c7e8aea2a57a9ea27aeb4e9d6bf0ce9d5f3dbe9d2a346e9a35f3de97b99cce96eb876e96612c8e95de944e92cd22be8f24772e8e546cfe8d49d57e8d3fd05e89fd68fe88de3d0e87d227be83a225fe835be74e8314373e825346ae804970ae7ff7344e7f9ecdfe7ee5fdde7e1bd1ee7d186bee7c77049e7bf7392e7aefa62e79dce45e7889a4fe776c717e76e486de761dcf6e74bdd42e7474c9de744fa7de74256dbe7391618e6cb2dc4e6c04563e6bc9ed9e69cf65de69c1567e668c321e65905a8e651a75de64d9b50
  | 7, 45 => 0xf007c874efeb3a30efe5ee33efb97255ef7bc3b0ef728f91ef3c85c6ef1f004cef0db3e2ef03871eeefdf988eed4f82aeec89ea1eec41471eebbc534ee9f484bee9850eaee936416ee5c41c7ee5af4e4ee587d50ee4b3756ee42a838ee23b6ebee0badebee090659edf7bc3aedceb31bedc280a3edbd5e8cedb5ee6dedb4ffc6edb1d2a7eda63b9ded853575ed828e9eed7f06a7ed784389ed73e364ed6a18b7ed4a3ecaed36b700ed279227ed22a832ed0991efed046030ecf5c8ddecea6ecdecd489f7ecb5e121ecb0f16cec8630b2ec6d1331ec3446d8ec1a5c24ec1a55b1ec0c0acfebfda99aebf8487bebe9a055ebcdba36ebbf6fd7eba62559eba35667
  | 7, 46 => 0xf5a37eccf590d538f55b6da7f55246cef523895df500ba11f4dc82a0f4cad83af4b52652f4a87c20f49da2f7f494a606f48dc47df481db33f47c8197f47bcb1df477fa83f47418e3f4737d4cf469caf3f441931bf41d8411f4119e02f3e928d1f3d87f7ff3a93316f371a3e4f3709640f3667e36f3643e79f35e7998f345da00f3412ecff335e1abf3127b3bf2f19ae5f2967310f287ca2ff2801299f2669c4ff264f621f256d183f25253aef23ecf1cf22ac0b5f22a66b7f20f85b7f1fdc921f199cb83f180fe26f11a2739f10d2761f0efa983f0e6f45bf0ca90eaf0c94cbff0c74a94f0befecff0b3f493f0b3b958f0af8180f0804fb8f0759afdf008d9a9
  | 7, 47 => 0xfac0a2e2faa60f4dfaa06856fa6d2ca9fa6b5027fa4ff806fa157eacfa0eb0fffa0434e2f9ff19d6f9fde3c6f9edf692f9e8ef85f9d88315f9d7a988f9d0eff8f9c1622cf9c01992f992519bf96a46d3f968ac25f9573119f94cd436f93ddf5df926833ff91d2114f905cab7f8d8aad7f8bf6ecff8b68fc1f8b10098f8aa079bf87c35dcf877473af86e9ce7f868353ef85763bff8534844f84907b6f7cd2e3af7cbbf4ef7b1e8ddf7aedcd5f7a652a3f7a2b9c8f78a13eaf7884bfcf771dbe4f6be1b59f6b5523af6b2e08bf694b99ef6819ca5f65173b6f64e45d9f6371d7cf61f19a7f5ff47bdf5ed20b0f5cd4e70f5c805f0f5bb2721f5b5b326f5a8419d
  | 7, 48 => 0xffd52eb8ffcfb59fffa51c9eff8ace07ff873e38ff76e918ff3a73d5ff3887e2ff27f417ff0e5f39feff169ffef5b678fef47c63fed01455feb054cefe8e9fb3fe3e28e3fe0a99f5fdfcc605fde618fefdac0e7dfd9c6aa0fd9364acfd903369fd8d0b63fd3d5f87fd3b8b21fd0886c5fd01813afcef2995fcdd15f5fcbd75bbfcb7da38fca1b367fc86c718fc792c06fc6db308fc6ba056fc67ec09fc5b0708fc5978d2fc29c4fafc09642efbcc198dfbb3eaeffbae2ffffba9e25dfb9fd784fb7b65c8fb764576fb763187fb762a92fb3647f0fb33ed66fb228e94fb21b90cfb0291e7
  | 8, 0 => 0xa79ceff0a6e173a0a39349c0a332f510a1fa6d609de22d109d68ccf09c00ece09b19a35095975070958a75709362f25090539cd08f35af2085d45d508132e7707db97c807d6e69c07c4f17b078c2302074f5184072f7f9a06eb5efe06d3b6a9069910f8068a02260674480d066678db0630f1ee05dedabf0542e9eb053879fc05133d1404c0635404a55b440449746d03c5ab7203b7b653039fa6b50373a729033fbd940335e21d030b9f2e02c61e3b029f3d03024505f002259117021425eb0207384501dbcf0801556713012c952501203cb5011ae94c00e490f200e34df100ddf2a300dcd76100cfb35b00c2c4c70028e6e600274461002734cd000825aa
  | 8, 1 => 0x165c0719164f3e2815ecdf7b15d5932115c9f8f4158378621526407d14e4c6381472a59a143b447a13e03d4013d5d67113b9b299137f559c13753dcd13741cbf136e7e0313172ba712d340b412afea6012859ef0127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1149201a1134d98b10fb98ac10cf47f7100673930fd78a7a0fc3b1df0f43a3cf0f3ad1d20f0eb80d0ebf39420e0eabe20e0815b50dcb36fc0dc84fe20dadfa5a0d82bce40d3268a60d1f0d050ca67d530c96cc030c8c6ab90c773f860c61d3620c5d09e50c51f0e90c3965cf0bfe0a830bec28f30b907baf0b0609310ab35a530a944c7d0a924d050a7c280e0a7b81a9
  | 8, 2 => 0x224177ba2240676921eb7d3521b113402174613621462e59213adaef211ed87820e76f1520d53b2f20d44a15209f6777209a6c6e2073dbac20413c611f7a0c981f6c42e51f598dcd1f54e0291f233dd11f1de2f31ec5cdd51e7a9e281dedaf2f1dca0a4a1d7eda631d6cc1251d29cf891d12c60c1cf51ab41cca14431cb620801c4f9d401c4397801c429a3b1bfa5e071b7a5e6c1b5837d81b5611741b23c1681afe2ed51aea0a4d1ac0a6871a8a871e1a69146e1a64ce491a23b7671a017ca419d9378519cec22119adf71319629407194af0fa191da05119056fde18f6971718d249fc188644d0182316f117beeb92179e925316fa6d0e168f19c1166637bb
  | 8, 3 => 0x2d9c2f0a2d8fa4172d85324f2d5db3a82ca599e42c6412602c54b4db2c11e6672c07c3d52b7606152b745f432b6edaf12b61d0852b57d14a2b1fd4852adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2299e18fb2993b03c298a64c9294880552946da27292cd5a028e43b1e28d33cda28c93b4a28b34ca6281f543527b71d74279ef9052795f4ba2770017726404a90263c19f42629e4ba2617efd52603f20d25b8ea7e2591e646258b0893254a64ef252c39f925050bbd24ebbc0224bbdf5924adcced24582c842417f12f2406283b23d66c0123d4433c23c8f7f1230d28dd22a83ace227957f72276c645224ab559
  | 8, 4 => 0x375cae673758d8c13740a3f836c21e2336b8da2f36a4a3bc3674907336703f8936650291362d840b360b263135d682b235a915c735758c3a353ad8eb3539ee0d351f28e73517af4535099d5034fd8f9434fa3e9534f24128346eef69346df1223415ef49340a2dc333fa8a6f33ec113e3380ffa732f7a62632624d2e326090e2321af598320ae77e3209bee431f8b32431f62cad31e4c1ee31cd2cc231caa44b31b1172131a90883316d48f4316461b0315b8c383157935130f8a76830ef0df930be63352fd2b83c2f407caf2efa42272ee480802ed6cecf2ecb0af82eaf12402e8161812e5ad0f42e4d59812e1d54c32df04a142de250752dc2dfc42dbc729b
  | 8, 5 => 0x4129e34b4123d2d441082a1641063c8740fbaa5140c7e70740bb737440656172404f1c0b404bf199403c12c6402ec0493ff68f7c3f6bf1183f565a033f4c73e93f3de41c3f3c68383ef803273ed3e4373eb9d19d3ea9d6383e95daab3e8e344a3e70b6583e050c1e3dd5d1c13dc259163d79f0be3d6e44253d5b38783d421e443d156d413ceb48163c9cdd8f3c82caf53c5b53ff3c5a87423c1a0eb13bef7fd43b860e3b3b7a38d33b772aa23b6409d33b26574a3ad1ad2e3ac240543ab903833a93fdb63a5d6d8d39b9f00639b588833958a0f3394fb8b4394f0793392c4c5d3918c5e238e1339038b598033878e26b386f3fd637db8c59379bce5137839df3
  | 8, 6 => 0x4d8b8bdc4d654bd94d4d1ae64d4a10db4d1f0d0a4d0926484c976bcf4c197ce34beff0934b8bd0864b7de2204b1f15314ad6c4c94a80849f4a46c8134a3e12424a0329c54999d4f84982a83a48c49ed04881287348729a87485d335648262bfc4824f9f147aa8650479eb2bf475dbbe84747e7a84745eed1473ca4804729fcca4719203d46a00c7e467d24f3466ebc01465f8381462e36a1460f732745f211654553225e455186bb454ab35b451c491b44fac76444cc331244bce07c44a1f912446905d64464ac9d4328eb01431145a443007ac4429c681a4273a13c426ce242422334834210a9cf41f729fd41dca50e41bedf3841a5e610416b83fa41579f7d
  | 8, 7 => 0x5ad971495ac2e8765abc8ed05ab1743c5aa50f235a85d80d5a718fc25a659f515a3189ca598a10785975dd8458d9d41758afec95586cdc5d58627f1a5843cc1457897d185759a0dd574bad0e5709eed656f6dacc56e8bb2356cab36256bc14ea55eec6f455802c59555817c955229a35551bf51d54faa4b654e7127f5497707f547a381d53af9a6d53a138d5536d36bc53064a7252f4ce4052d9dbb352c7434052c2d72052b0a2c65288adbf52877815526dcb4f5259d3f651e8ca4851b693ab5169f3c25146eedb50cbe84550a5f51e4fd860234fb656414f47666b4f402cf04f3dc68f4f23b3f54f18fda44ef8d9b44ee79c974ece85e74ea4dd984ddd2f93
  | 8, 8 => 0x63e0daa36388f31c63794d07632cf89862fdb38362e4a82462c0d36d629d57ab6256236e623d59bb61c4ca0961acaf4061aab76f619d587e615fcb716151ec7461437d3a6123ef47611f4c9560e2837260de9ed760800df65ffebdc45fe8db155faa0f485f8fb3395f42f66a5f0070025ee1b02f5ed814615ecd2f0b5ec4e5225e9179445e7a70745e7a48b85e76f40d5e6fdd7c5e46c38d5e10b92b5dfdfb1f5df503545df314645d934a9a5d9313835d85382e5d2be6265d2251fb5d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c83f2055c6f44e05c5f392f5c5a729c5c4f4d0e5c09abb45be9bf4c5bc117205b75e7395b642e405b4e31865b104e75
  | 8, 9 => 0x6db13d6a6d9049156d7021b16ce1db266ccba2d86c9dac1a6c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bc50eb06ba28d866b6945db6ab6de616aad1ab56aa615616a9ca6ba6a865dcd6a64da186a08f33d69b0504269a020e96992b6f76990f250698745fb696c7d4d6905f1de68cac957687be4eb686b79bd6865a01267fd978d67f995c067d1ec9567c38335679d2e7c670c27f966b9bbb666a83bea66a00faf66963696668492776673a3f36633c4bb661c891c65b7cff065ac0cb865a9e55465a3f96a65a07173658d4dec6589e6d0657e3cb1653f837665386bc5650d018564fe0ced648b31c7642c250c640b0b2163edca6b
  | 8, 10 => 0x79eac4a479925e63796de2c7790c87ae78bbf1df789c2ad678684b4e781bbe88781b5a2d7761408c775fe21d7703944876f5200b76ce8273768084537656ba3b762e800a76104223760a403575df2cbd75ae762f75a3384475835276757c98e9757993917546e97a7506df3b74b982d1748f851c744b2fc67433b9e77432ac4a742490e173f2d57473effae773d6544573c806ee739aba4d72f0848b723112c2722f1a6071ed8a39716e180b712eded37124643070c409cc709f29e0709007b3701cc08b6ffb47d66ffad12e6ff842d26fefbffa6fe72bac6fe334a96fdeeb236efb5b9c6ecbe70b6e9f6f316def1a866ddf9bf86ddf391b6dc9ac696db8b952
  | 8, 11 => 0x8335bccb8315e72a82fcaaae82bdd06b82912c538245fc6c81a96b4a81825f168166b81280f8674380f2af9380bf2f29808328c380761e008065600a805cdfa18059a252800163fe7fd0a08c7fc58d287f7777bf7f4e6f717f3218677f1449e07f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e1a41d17df89e587dbe67387d4071177cd1c3137cc8d37b7cacc4a47c6652a27c64df8a7c5cd0ed7c5139427c35fc257bf5a68f7be7163e7be224367be06ce07ba151157b9511f57b71e4607b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a73dcc57a72d5957a5260d57a4a86af7a11fe8b7a0189a879eed83c
  | 8, 12 => 0x8fe15a178fd5b8278f7e85b78ebfc4d98e70a8f48e6174548d8d8c8c8d7d2b808d7050208d6196138d217f1f8cf9d90f8cf5db518cbc55858ca08ee28c564a1f8bfe1f158bf9ac1f8bf8ef468bd5dd3d8b44b64e8b411db18b313f378af104c38addefd28abc432d8a80765f8a5c00318a59084f8a4cadd08a31c075891d8b7389162207890a1709890870db887fc3178836d176882cc92987eccaff87d44ae6878f7c00873abcfc873a781286df1b5f86ca8c49869920c38679d8ee863e8dca85e9baae85ac8cf985618e778552cf178533b15685096e7584a4eb09848e733984833e2e847d64f5847427a684554d6184515c6283cb0ce1838f11738379858d
  | 8, 13 => 0x9b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a6434249a24df759a1f04419a1ae87b99f3538199eba47299e605dd99d191d899a889eb9980045f995f26dd99563c299953801d98e75f9c98d6290598a02c33988a940b9856c76d980b9786976cea5a973ed5bb971b78fa971576b396d0746a96bfd52d969dce7696598bf095f6170295beaa369575775e955b5d469535e3b29510fdda943c37c09430861d942285489415222e9403e07a93ef512a93b4f316936e5d7d931d62d092e0a5cc92b76c1d925f47ca92586433924c0e4492271bc392251e769222e77091ea8263916cbbed913ca0a890f3b9b090bdf75290bb5efa90a7af9c904481bd9016997d
  | 8, 14 => 0xa7b45779a787170ba7451c10a7325707a729c84aa707e295a6c36e48a69ea38aa699b8eba676e48fa6478cf2a641cd3da624e046a6132c8fa5b90342a5979a20a54897d8a51d260fa5131d6fa503ab16a4bc5e18a4b1058ea4219285a3bc95ada37e26e0a31aba40a2dc573ea2856c09a2685d91a22ad984a1f93924a1c2e01da1b7ccb9a1227608a11191f4a0cdf1f5a0580e3aa02f27bea01ea3699fdffdca9fb759849f7083209f665d639eb37de09e937c8b9e7fde839e6b37349e3da5289e2ebeaa9ddc40279db428559d99e6009d7dd3be9d74f3089d5b548d9d4346a79d31aa1e9d1ccf2c9cc887c49c702a6a9c5450049bdba5659b6022589b53d301
  | 8, 15 => 0xb34f9867b3491b5db3294770b2eae545b2b08fa7b288bb04b2840b19b2716118b270e6dfb21132e4b1c7f7b8b1c03c6db1b9b89cb1935d20b1835a13b12b8a76b0ba412eb07988ffafe6373aafb0ccd5af22ab5caf18598aaedf1bd4aec60e88ae320383ae13f666adeac070adb40031ad8c860fad3efc7bad2b887face34454ac905a35ac857047ac6a2aeaac0707d9ac040c56ac03c689aba938e9aba72f48ab8343f3ab623f55ab5143c1ab31a285ab2c30bbab18fe74aaf8f363aaab0016aa913bfaaa8f5ebaaa83b7faaa57ed2baa085ec7a9dcb0daa920f00ca9167427a8adeb37a87d0737a85be6eea854886da850758ba8249728a7d86a90a7d6ccb2
  | 8, 16 => 0xbe46a967be3cff8dbe33af47be137c31bdadf2e6bd919daabd29a123bd0b56b6bceb6dddbcb2b5c1bca76cc7bc61b383bc493651bc1bf5eebc0d280cbbec2fc5bbe65413bbd8456ebb73ec4ebb4b2d4bbb377dedbaf6b536bad4500ebac7e909ba9b07fdba926bc4ba84f501ba7e2584ba6412eaba5dd02cba193071b9dbbcf5b9c254c7b9a9397fb94a71c2b917cd8fb91526ddb8c5c946b8acea46b8a6039ab89cf869b873dd03b7f3667ab77b7096b777c4cfb74b13ccb7304f88b6e81122b6d8d75bb6c6f64cb6b87180b6ad522db68da774b5f3d32ab54ee1f2b5416367b4cd11d0b43e4dd5b3a73663b398956eb38e477eb38bd90ab36f1e86b359fd8c
  | 8, 17 => 0xcb4cccc0cb0bf4d2cb078035caea6e3dcacc134fcaada87dcaa8a944ca6f605dca247a61c95ae30ec93813c2c9317ce4c88e04d1c8056c20c7d6cdfec7a1eb60c78ef939c74fc98cc749d4ecc6ff1725c6d9260ec6961c3bc665ab70c65c11b6c5d12534c5b466f5c5abd254c57e8c6bc577fa23c57106b6c56e85b2c520b378c4fea445c4c3a943c41d1915c401c7bcc3c94e1ec397ce49c35c2706c31a71ffc2f82f95c2838668c267a10bc25b793ec24a4dcbc2054b3fc1c961a3c1c7c6d9c1a17268c162c2b1c1162fb5c0b1d38bc05ae385c01f313fc007f3c7c004294ebffa6377bf203be4bf043721bee9bc69beaa9bedbea0b357be91cc00be9151c1
  | 8, 18 => 0xd56a2110d5615f69d54d50f2d513ef94d513864bd4faffb6d4e71ac7d4a765cad4950c5cd46d5c29d4289873d4029aa7d3c19d67d33ae6d7d3360f72d3261dd9d303e22ad2ef6187d2ef3c3dd2e7ae7fd292fa8ed271b2e9d22da76ad220727dd2093797d1bae1c4d170931fd134612bd0cad57cd0a58c92d0a04b2cd01640fccfeaf2a6cfe6e6c3cfe6bf07cfe18f39cfa4cb5dcf7e006acf539ec1cf3c511ccf2bfc21cee4c0d7ceac2f17ce88a557cdfdc547cdd866edcdaa8891cd996ed9cd94c6eecd75390ecd3d5fe9cd2c68a3cd221a8ccd12eb77ccf7257bccaea0ebcca371dacc9d3fa7cc1e29fccbc2a3a1cba16045cb9ed109cb644391cb56f0a8
  | 8, 19 => 0xe11b01c6e0839152e052c65fe04b7191e02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfdbee33df995cf2df7e4a35df752a01df632782df4c7c1bdf333469df3041e7def13f23deea97d0ded08536dec9a6b6de635fcdde2863bfde2301cdde1a2cf5ddcd7784ddcd5c28dd836026dd82e64bdd2676c2dcdb46dbdcae7700db9cc1d4db22e5a3db1f1e4fdb1011a3da8f37fada67937eda3e4308da3bba91d9ce1a0cd98aad38d980a4dad96314cbd9572f2ed92f797bd909a4cbd8bf007fd8a178c2d8a058a1d866e599d76b586dd7575791d74a8cf3d744e4e4d7244ef1d7202886d70629ebd6d9413cd6901927d64c5e49d5a17579d5785759d56e1b5d
  | 8, 20 => 0xef602a22ef56e089ef463ff4ef3c85c6ee9ef714ee936416ee43f5cfed87fde6ed4cb68ced046030ecdca221ec4d3744ec49cb77ec02065cebbf6fd7eb9a0147eb6e52dfeb693e5beada512aea804462ea6b2033ea5ac554ea52f08fe9c11186e9b0e5b2e9ac4e8ae98d012ee98519f3e955a311e90c618ae8a34a82e857eb01e815afe5e7ee5fdde7b46f4be7ab06f8e7a23e5ee7919837e7484ecae6c9add1e6b6c017e646e807e61bc707e60659a2e5b9d19ce5b3348ae548998ee5439b84e4f1973be4ee52bee48b24f7e43e99c8e42de242e3e7eb29e3db6be9e3ba066ae39c45fae3693597e2b31bb3e2699555e2079320e1daa23be1b418c1e145aa89
  | 8, 21 => 0xfb7dff07fb692170fb443382fb21b90cfaea3f8cfa3b72c5fa15893bfa0434e2f9499722f9305a69f889789af886cad6f8213c27f7e6f7f4f7cd2e3af7984b9cf7965a78f7705476f6ba45b7f6b1a46cf65a6128f65271f2f649ea54f5fca222f5d284e5f589f083f54c801ef50052a3f4ea3e47f4d53b27f4a87c20f43ab31cf42190f3f412b20ef3f7ad9df3b5d1abf2d80fa1f2d2750bf2b86089f29d48ebf284aa95f2806609f27bd459f2721ab8f2355aabf1b3c92ff1714c2bf16dda4df1585dc2f1551f9cf110d2ecf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff09436cef08bbb4af023cf4beffe5403efced22eefbf048eef8f5aa1ef83ac5c
  | 8, 22 => 0xffdd1f43ffdc5800ff59cf87ff42f187ff27f417ff1600c5fea82cddfe2600bafe1aa226fe02d276fde618fefdcbb131fdae81a5fd8f0165fd22c8dffcfd74c7fc959272fc481500fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e77090a7af9c904481bd8e70a8f485e9baae7be7163e7b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e586cdc5d52b0a2c64d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000ccccccccccccccccccccccccccccccccaa00aa00aa00aa008800880088008800aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf000f000f000f000f000f000f000f000eecc0000eecc0000cccc0000cccc0000aa00aa00aa00aa00aa00aa00aa00aa00ffffffff000000000000000000000000
  | 0, 1 => 0xcccc0000cccc0000cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa0000ffccff00ffccff000000000000000000fffff000fffff0000000000000000000ffffffff00000000ffffffff00000000cccc8800cccc8800cccc8800cccc8800aa000000aa000000aa000000aa000000ffffffffffffffff0000000000000000
  | 0, 2 => 0xf000f000f0000000f000f000f0000000ff00ff00ff00ff00ff00ff00ff00ff00cccc0000cccc0000c0c00000c0c00000aaaa0000aaaa0000a0a00000a0a00000f0f0f0f0f0f0f0f00000000000000000ffccff0000000000ffccff0000000000ffcc0000ffcc0000cccc0000cccc0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 3 => 0xcccccccccccccccc0000000000000000f000f000f000f000f0000000f0000000aa00aa00aa00aa00aa000000aa000000ffff0000ffff00000000000000000000aaaa8888aaaa88888888888888888888ffccffcc00000000ffccffcc00000000fffff00000000000fffff00000000000ffff000000000000ffff000000000000
  | 0, 4 => 0x88888888888888888888888888888888cccc0000cccc0000cc000000cc000000aaaa0000aaaa0000aa000000aa000000ff00ff00ff00ff000000000000000000ff000000ff0000000000000000000000aa880000aa880000aa880000aa880000f0c0f000f0c0f000f0c0f000f0c0f000f000f000f000f000c000c000c000c000
  | 0, 5 => 0xf0a0f000f0a0f000f0a0f000f0a0f000ffff0000ffff0000f0000000f0000000f000f000f000f0000000000000000000f0f0f0f000000000f0f0f0f000000000cccc0000c0c00000cccc0000c0c00000aaaa0000a0a00000aaaa0000a0a00000f0f0f0f0f0f0f0f0c0c00000c0c00000eeee0000eeee0000cccc0000cccc0000
  | 0, 6 => 0xeecceecceecceeccccccccccccccccccf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0000000f0000000f0000000f0000000aa88aa88aa88aa888888888888888888fa00f000fa00f000fa00f000fa00f000a0a00000a0a00000a0a00000a0a000000000000000000000ffffffffffffffff3333ffff3333ffff3333ffff3333ffff
  | 0, 7 => 0xaa008800aa008800aa008800aa008800fcccfcccfcccfcccccccccccccccccccccccc000ccccc000ccccc000ccccc0000fff0fff0fff0fff0fff0fff0fff0fffff00ff00ff00ff00cc000000cc000000ff00ff0000000000ff00ff0000000000cccc0000cc000000cccc0000cc000000aaaa0000aa000000aaaa0000aa000000
  | 0, 8 => 0x88008800880088008800880088008800ff00ff00ff00ff00cc00cc00cc00cc0000000000ffffffff00000000ffffffffaaa00000aaa00000aaa00000aaa00000aa888888aa888888aa888888aa888888aa00aa00aa000000aa00aa00aa000000ffccffccffccffcc0000000000000000eecc0000eecc0000eecc0000eecc0000
  | 0, 9 => 0xf0f00000f0f00000f0f00000f0f00000ffff0000ff000000ffff0000ff00000033333333333333333333333333333333ffff0000f0000000ffff0000f0000000f000f00000000000f000f00000000000ffff0000ffff0000cccc0000cccc0000aaaa0000aaaa0000888800008888000055ffffff55ffffff55ffffff55ffffff
  | 0, 10 => 0xffffffffffff00000000000000000000ffff0000ffff0000f0f00000f0f00000ff000000ff000000ff000000ff000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fffff0f0fffff0f000000000000000000000ffff0000ffff0000ffff0000fffff0f0f0f0a0a00000f0f0f0f0a0a00000fffff0f000000000fffff0f000000000
  | 0, 11 => 0xffffff0000000000ffffff000000000000ff00ff00ff00ff00ff00ff00ff00ff55555555555555555555555555555555ff00ff00ff00ff00ff000000ff000000ff00ff00aa000000ff00ff00aa000000ff00ff00ff00ff00ff00ff0000000000f000f000f000f000a000a000a000a000ff00ff00ff000000ff00ff00ff000000
  | 0, 12 => 0x55775577557755775577557755775577ffffffff00000000ffffffffffffffffaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffff0000ff000000ff000000ff000000ffff0000f0f00000ffff0000f0f00000ccccccccc0c0c0c0ccccccccc0c0c0c0f0f0f0f0f0f0f0f0f0f00000f0f00000cc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 13 => 0xffffffffff000000fffffffffff000f000f000f000f0f0f0f0f0f0f0f0eeee0000eeee0000eeee0000eeee0000cccc8888cccc8888cccc0000cccc0000aaaaaaaaaaaaaaaa808080808080808000000f0f00000f0fffffffffffffffffff00ff00ff00ff00c000c000c000c000ff00ff00ff00ff00f000f000f000f000
  | 0, 14 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fffffffff0f0f0f00000000000000000ffff0000f0f00000f0f00000f0f00000fffff0f0ffff00000000000000000000f0f0f0f0f0f00000f0f0f0f0f0f0000000000000ffffffffffffffffffffffffcc00cc00cc00cc00cc00cc00cc00cc00f000f000f0f0f0f0f000f000f0f0f0f0
  | 0, 15 => 0xcccccccccccccccccc00cc00cc00cc000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcccc0000cccccccccccc0000ccccccccffff0000ffff0000ff000000ff000000ffffffff00000000f0f0f0f000000000aaaa8888aaaa8888aaaa8888aaaa888855ff000055ff000055ff000055ff0000fa00fa00f000f000fa00fa00f000f000
  | 1, 0 => 0xffffffffaaaa0000ffffffffaaaa0000aaaa000000000000aaaa000000000000ffffffffff00ff000000000000000000cccc0000cccc0000ccccccccccccccccffffffffaaaaaaaa0000000000000000f0f0f0f0f0f00000f0f00000f0f00000aaaaaaaaaaaaaaaa000000000000000000ff00ff00ff00ffffffffffffffffff
  | 1, 1 => 0xccccccccccccccccc0c0c0c0c0c0c0c005ff05ff05ff05ff05ff05ff05ff05ffaaaaaaaaaaaaaaaa8800880088008800ffffffff00000000ff00ff0000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffff00ffffff0000000000000000000ff00ff00ff00ff00ff00ff00ff00ff05555ffff5555ffff5555ffff5555ffff
  | 1, 2 => 0xffccff00ffccff00ffccff00ffccff00ffcc0000ffcc0000ff000000ff000000cccccccccccccccc8800880088008800f0f0f000f0f00000f0f0f000f0f0000055555555555555557777777777777777ffffaaaaffffaaaa0000000000000000ffcc0000ffcc0000ffcc0000ffcc0000aa88aa88aa88aa88aa88aa88aa88aa88
  | 1, 3 => 0xc000c000c000c000c000c000c000c0000f0fffff0f0fffff0f0fffff0f0fffffffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000ccccccccffffffffccccccccccccccccff00ff0000ff00ffff00ff0000ff00fff0f0f000f0f0f000f0f0f000f0f0f000eeeeeeeeeeeeeeee0000000000000000
  | 1, 4 => 0xfa00fa00fa00fa00fa00fa00fa00fa00cccccccccc00cc00cccccccccc00cc00aaaaaaaaaa00aa00aaaaaaaaaa00aa0055ff55ff55ff55ff55ff55ff55ff55ffcccccccccccc0000cccccccccccc0000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffccccccffccccccffccccccffccccccfcccfcccfcccfcccfcccfcccfcccfccc
  | 1, 5 => 0x55aa55aa55aa55aa55aa55aa55aa55aacccccccc000000000000000000000000ffffffffaa00aa00ffffffffaa00aa00aa00aa0000000000aa00aa0000000000aaaaaaaaaaaaaaaa8888888888888888f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffff0000aaaa0000ffff0000aaaa0000aaaaaaaa00000000aaaaaaaa00000000
  | 1, 6 => 0xffffff00000000000000000000000000cccc8888cccc8888cccc8888cccc8888ffffffff00000000aaaa000000000000ccccffffccccffffccccffffccccffffcccc8080cccc8080cccc8080cccc8080aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0cccccccccccccccc8888888888888888
  | 1, 7 => 0xffffffffffffffffccccccccccccccccff00ff00f000f000ff00ff00f000f000ffffffff00000000cccccccc00000000ffffffffffffffffff00ff00ff00ff00aaaaaaaaaaaaaaaaaaaa0000aaaa0000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a500ff00ff00ff00ff33ff33ff33ff33ffeecceecceecceecceecceecceecceecc
  | 1, 8 => 0xffff0000ffff00008888000088880000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0a0f0a0f000f000f0a0f0a0f000f000aaaaaaaaaa00aa00aa00aa00aa00aa00aa55aa55aa55aa55aa55aa55aa55aa550000ffff0000fffffffffffffffffffffffff000fffff000fffff000fffff000ccccccccccccccccc000c000c000c000
  | 1, 9 => 0xff00f000ff000000ff00f000ff000000f0f0f0f0f0f0f0f0a0a00000a0a00000cccccc00cccccc00cc00cc00cc00cc00ff00ff00ff00ff00aa00aa00aa00aa00ffff0000ffff00000000ffff0000ffffffccffccffccffccccccccccccccccccaaaaaaaaaaaaaaaa8888000088880000f0f0f0f0f000f000f000f000f000f000
  | 1, 10 => 0xffff0000aa000000ffff0000aa000000cccc8888cccc88888888888888888888aaff0000aaff0000aaff0000aaff00000000ffffffffffff0000fffffffffffff0f0f0f0f0f0f0f0f000f000f000f000ffccffccccccccccffccffccccccccccffff0000ffff0000c0c00000c0c000000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
  | 1, 11 => 0xaa00aa00aa00aa000000000000000000fffffffff0f0f0f0fffffffff0f0f0f0cccccc00cccccc00cccccc00cccccc00ffff0000ffff0000aa000000aa000000ffffffffffffffffaaaa0000aaaa0000aaaa0000aaaa0000000000000000000033337777333377773333777733337777ff00f000ff00f000ff00f000ff00f000
  | 1, 12 => 0xf0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fffff0000ffff0000cc000000cc0000000033003300330033ffffffffffffffffcccccccccccc0000cccc0000cccc0000cccccccc88888888cccccccc88888888aaaa0000aaaa0000aaaaaaaaaaaaaaaaffff0000ffff0000ffff000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 1, 13 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffff0000ffff0000aaaa0000aaaa0000aaaa00aaaaaa00aaaaaa00aaaaaa00aaffffffff00000000ffff000000000000f0f0f000f0f0f000f0f00000f0f00000ff00ff00ff00ff00aa000000aa000000ffff0000aaaa0000aaaa0000aaaa0000fffff0f0000000000000000000000000
  | 1, 14 => 0xaa88aa88aa88aa88aa00aa00aa00aa00aa00a000aa00a000aa00a000aa00a000ff00f000ff00f000ff000000ff000000ff00ff00ff00ff00f0000000f0000000f0f0f0f0f000f000f0f0f0f0f000f000fffcfffc00000000fffcfffc00000000f0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffff00ff00ff00ff00
  | 1, 15 => 0xffaaff00ffaaff00ffaaff00ffaaff0000000000ffffffffffffffff00000000ffffffffaaaa00000000000000000000f00ff00ff00ff00ff00ff00ff00ff00fff00ff00f000f000f000f000f000f000ff00ff00aa00aa00aa00aa00aa00aa00fa00fa00aa00aa00fa00fa00aa00aa00fa00fa00aa00aa00aa00aa00aa00aa00
  | 2, 0 => 0xff00ff00aa00aa00ff00ff00aa00aa00aa00aa00aa00aa00aaaaaaaaaaaaaaaaff00ff00ff00ff008800880088008800a000a000a000a000a000a000a000a000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaa55555555aaaaaaaa555555550f0f0f0f0f0f0f0fffffffffffffffffffffffffff00ff00ffffffffff00ff00
  | 2, 1 => 0xaa00ff00aa00ff00aa00ff00aa00ff00aa00ffffaa00ffffaa00ffffaa00fffff080f080f080f080f080f080f080f080ffffffff00000000aa00aa00000000000000ffff0000ffff00ffffff00ffffffffccffcc00000000000000000000000000330033ffffffff00330033ffffffff0000ffff0f0fffff0000ffff0f0fffff
  | 2, 2 => 0xffffffff0000000000000000ffffffffffffffffcccc0000cccc00000f0f0f0f0f0f0f0f0f0fffff0f0fffffffffff0000000000ff00ff00000000000000ffffffff00000000ffffffff0000fff0fff0fff0fff000000000000000000f000f000f000f000f000f000f000f00f0f0f0f0000000000000000000000000
  | 2, 3 => 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0ffccffccff00ff00000000000000000033330000333300003333000033330000fffff0f000000000ffff000000000000ffffffffffffffffffffffff000000005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f0000ffff00ffffff0000ffff00ffffff000000ff000000ffffffffffffffffff
  | 2, 4 => 0xffffffffffffffffffff0000ffff0000cccc888888888888cccc8888888888880000ffff0000ffff3333ffff3333fffffffffffff000f000fffffffff000f000fffcfffcfffcfffc000000000000000000ff00ffffffffff00ff00fffffffffffff00000fff00000fff00000fff00000cccc3333cccc3333cccc3333cccc3333
  | 2, 5 => 0xffff0000ffff0000ffff0000cccc0000aaaaaaaaaaaaaaaaaa00aa00aa00aa00aa00aaaaaa00aaaaaa00aaaaaa00aaaaaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0ffffaa00ffffaa00ffffaa00ffffaa00aa88aa88aa00aa00aa88aa88aa00aa00cccccccccccccccccccc0000cccc0000cccccccc888888888888888888888888
  | 2, 6 => 0x333333333333333333ff33ff33ff33ffaaaaaaaaaaaaaaaaaaaaaaaa888888880000ffff0000ffff0f0fffff0f0ffffffff0fff0fff0fff0fff0fff0fff0fff0ccccc0c0ccccc0c0ccccc0c0ccccc0c0555f555f555f555f555f555f555f555faaaaaaaaaaaa0000aaaa0000aaaa0000fffffffffffffffff0f0f0f0f0f0f0f0
  | 2, 7 => 0xaaa0aaa0aaa0aaa0aa00aa00aa00aa00cccccccccccccccccc000000cc000000ffffffffaa00aa000000000000000000ffffffff00000000aaaaaaaa00000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555fffffffff000f0000000000000000000
  | 2, 8 => 0x55555555aaaaaaaa55555555aaaaaaaa5555aaaa5555aaaa5555aaaa5555aaaaff00ff00f0000000ff00ff00f0000000eeeeeeeeeeeeeeeeccccccccccccccccfafafafafafafafa0000000000000000cccccccc88008800cccccccc88008800ffccffcc00000000cccccccc00000000aa00aa00aaaaaaaaaa00aa00aaaaaaaa
  | 2, 9 => 0xf0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0aaff00ffaaff00ffaaff00ffaaff00ffffffccccffffcccccccccccccccccccc55557777555577775555777755557777ffcc0000ff000000ffcc0000ff0000000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f
  | 2, 10 => 0xfcfcfcfcfcfcfcfcccccccccccccccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0c000c000c000c000ccccccccc000c000ccccccccc000c000fffff0f0f0f0f0f00000000000000000aa88aa00aa88aa00aa88aa00aa88aa0000ffffff00ffffff00ffffff00ffffff1111ffff1111ffff1111ffff1111ffff
  | 2, 11 => 0x33ffff0033ffff0033ffff0033ffffc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0ffffff00ffff00000000000000000000ffff0000ffff0000a0a00000a0a00000aaa0aaa0aa00aa00aaa0aaa0aa00aa00ff00ff00ff000000ff000000ff000000ffff0000000000000000000000000000
  | 2, 12 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0f0f0f0f0f0f0f0f080808080808080800f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f05a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5acccccccccccccccc3333333333333333ffffccccffffcccc0000000000000000ffccffcc00000000ff00ff0000000000fa00fa00fa00fa00aa00aa00aa00aa00
  | 2, 13 => 0xaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0f0000000f0000000ffaaffaaffaaffaa00000000000000000f0f0f0f0f0fffff0f0f0f0f0f0fffffffccffccffccffccffccffccffccffccff00ff00ff00ff0000ff00ff00ff00ffeeee0000aaaa0000aaaa0000aaaa0000ffffff0000000000ffff000000000000
  | 2, 14 => 0xffff0000ffff0000ffff0000ffff00ffffffff00000000cccc000000000000cccccccccc00cc00cc00cc00cc00cc00ffffccccffffccccffffccccffffccccff00ff00cc00cc00ff00ff00cc00cc00cccccccc33333333cccccccc33333333ff00ff0000000000000000000000000099999999999999999999999999999999
  | 2, 15 => 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffffff0000ffffffffffff0000ffff0000a0a00000ffff0000a0a00000aa00aa00a000a000aa00aa00a000a000fffffffffffffffff000f000f000f000ffffff00ff00ff000000000000000000cccc0000cccc00008888000088880000ff00ff00ff00ff00ff00ff00cc00cc00
  | 3, 0 => 0xfcfcfcfcfcfcfcfc0000000000000000cccc8888cccc0000cccc8888cccc0000aaa0aa00aaa0aa00aaa0aa00aaa0aa000f0f0f0fffffffff0f0f0f0ffffffffffffff0f000000000f0f0f0f000000000f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a05500ff005500ff005500ff005500ff00aaaaa0a0aaaa0000aaaaa0a0aaaa0000
  | 3, 1 => 0x5555555555555555aaaaaaaaaaaaaaaa0f0ff0f00f0ff0f00f0ff0f00f0ff0f0aa00aa00aa00aa00a000a000a000a00000ff00ff00ffffff00ff00ff00ffffffffffffff00000000f000f00000000000f0a0f0a0f0a0f0a0f000f000f000f000ffffffff0000000000000000ffffffffaaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0
  | 3, 2 => 0xcccc000088880000cccc000088880000aa80aa80aa80aa80aa80aa80aa80aa80f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a000ff00ff00ff00ff00ffffff00ffffffffffffffffffffffaa00aa00aa00aa00ff00cc00ff00cc00ff00cc00ff00cc0000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff
  | 3, 3 => 0xaaaa5555aaaa5555aaaa5555aaaa5555fa00fa00fa00fa00f000f000f000f000fffc0000fffc0000fffc0000fffc0000ccccccccc0c0c0c0c0c0c0c0c0c0c0c000000f0fffffffff00000f0ffffffffff0f0f0f0f0000000f0f0f0f0f00000000000ffff0000ffffffff0000ffff0000f000f000a000a000f000f000a000a000
  | 3, 4 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000cc00cc0000000000ffff0000ffff0000ffff5555ffff5555aaaaa000aaaaa000aaaaa000aaaaa000aaaaaaaaaaaa8888aaaaaaaaaaaa8888ffffffffaaaaaaaaaaaaaaaaaaaaaaaa555555555555ffff555555555555ffff
  | 3, 5 => 0xf0f0f0f0f0f0f0f5f5f5f5f5f5f5f5feeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0000000055555555fffffffffffffffff0c0f0c0f000f000f0c0f0c0f000f0000000ffff000000000000ffff00000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000
  | 3, 6 => 0x44444444444444444444444444444444aaaaaaaaaaaaaaaaa000a000a000a00033333333333333332222222222222222aaaaffffaaaaffffaaaaffffaaaaffffffffffaaffffffaa00000000000000000000ff000000ff000000ff000000ff00aaaaaa00aa00aa00aaaaaa00aa00aa00aaaaaaaaaaaaaaaaaaaa8888aaaa8888
  | 3, 7 => 0xccccffccccccffccccccffccccccffccffffffffffffffffaaaaaaaaaaaaaaaafcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffff00ff00ff00ffffff00ff00ff00ffffffff00000000ffffffff0000ffff000000000000ffffffffffffffffffffee00ee00ee00ee00ee00ee00ee00ee00dddddddddddddddddddddddddddddddd
  | 3, 8 => 0x33333333333300003333333333330000ffffffff00330033ffffffff00330033f0f0f0f0f0f0f000f0f0f0f0f0f0f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee55005500550055005500550055005500ff88ff88ff88ff88ff88ff88ff88ff88aaffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaafafafafaaaaaaaaafafafaf
  | 3, 9 => 0x55550000555500005555000055550000ffffff00ffffff00ffffff00ffffff0000000000ffccffcc00000000ffccffccffffffffff00ff00ff00ff00ff00ff00ffff0000ffff0000ffffffffffffffff55505550555055505550555055505550ffaaffaaffaaffaaffaaffaaffaaffaaffccffccffccffccff00ff00ff00ff00
  | 3, 10 => 0xaaaaaaaaaaaaaa00aaaaaaaaaaaaaa00f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a000330033003300330033003300330033ffffffffffffffff000000000000fffffffff0f0fffff0f0fffff0f0fffff0f0aaaaaaaaa0a00000aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaaa000a000ffffaaaa00000000ffffaaaa00000000
  | 3, 11 => 0xfff0fff000000000fff0fff000000000ff55ff55ff55ff55ff55ff55ff55ff5500f000f000f000f000f000f000f000f0ffffffff00000000ffffffffffff0000f0f0f000f000f000f0f0f000f000f00000ff00ff00ff00ff00aa00aa00aa00aaffaaffaaffaaffaaff00ff00ff00ff00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 3, 12 => 0xffffffff00000000a0a0a0a000000000fefefefe00000000fefefefe00000000fffffffff0f00000fffffffff0f00000ffffffffffffffffa0a0a0a0a0a0a0a00000cccc0000cccc0000cccc0000ccccfaf0faf0faf0faf0faf0faf0faf0faf05555555555555555ffffffffffffffffaaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 3, 13 => 0xffffffff00000000ffffffff55555555cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfffff0f0ffff0000fffff0f0ffff0000ffffaaaaffffaaaaffffaaaaffffaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f00000ff00ff0fff00ff0fff00ff0fff00ff0fffffffcc00000000ffffffcc00000000
  | 3, 14 => 0xfffffffff0f0f0f0f0f00000f0f000000000000000000000ffff0000ffff00ffffff0000ffff00ffaaffaaffaaffaaffaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0a000a000a000a00000ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00cc
  | 3, 15 => 0xff00ff00ff00ff00ff00cc00ff00cc00ff00ffffff00ffffff00ffffff00ffffffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000cccccccc88880000cccccccc88880000ffff0000fafa0000ffff0000fafa0000eeeecccceeeecccceeeecccceeeecccc88880000888800008888000088880000
  | 4, 0 => 0xf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0555555555555555555ff55ff55ff55ff0000000000000000ffccffccffccffccfafafafafafafafafafafafafafafafafffff0f0f0f0f0f0fffff0f0f0f0f0f0aaaaaaaaaa88aa88aaaaaaaaaa88aa88fffffffffffffffff0f00000f0f00000
  | 4, 1 => 0x505050505050505050505050505050500ff00ff00ff00ff55ff55ff55ff55ffaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aff00ff00ffffffffff00ff00ffffffff00000000ffffffff00000000ccccccccffffffff000000000000ffff00000000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0fffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 4, 2 => 0xffff0000ff000000ffff0000ff00ffaaffaaff00ff00ffaaffaaff00ff00f000f0f0f000f0f0f000f0f0f000f0f0ff00ff00ff00ff00ffffffffffffffff55554444555544445555444455554444ff00aa00ff00aa00ff00aa00ff00aa00f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 4, 3 => 0xffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffffcc00cc00cc00cc00ccccccccddddddddccccccccddddddddffffffffffffffffff000000ff00000033333030333330303333303033333030eeee0000eeee0000aaaa0000aaaa0000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffffffffffffffffffffffffcccccccc
  | 4, 4 => 0xaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0fe00fe00fe00fe00fe00fe00fe00fe00f0fff0fff0fff0fff0f0f0f0f0f0f0f0ffff5555ffff5555ffff5555ffff55550f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff00000
  | 4, 5 => 0xffffffff00000000ffffffffaaaaaaaa000000000000000000ff00ff00ff00fffffffffffafafafa000000000000000033333333333333333030303030303030cccccccc00000000cccccccccccccccc0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f1111111111111111111111111111111155555555505050505555555550505050
  | 4, 6 => 0x55555555550055005555555555005500fffffffff0f0f0f0f0f0f0f0f0f0f0f0cccc0c0ccccc0c0ccccc0c0ccccc0c0c00000000ffffffff0000ffffffffffff00005555000055550000555500005555f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0aaffaaaaaaffaaaaaaffaaaaaaffaaaaffffaaaaffff0000ffffaaaaffff0000
  | 4, 7 => 0xffffffffffffffffcccccccc00000000ff0fff0fff0fff0fff0fff0fff0fff0f0000ffff0000ffff0000000000000000fffff0f0fffff0f0ffff0000ffff00005555555555ff55ff5555555555ff55ffaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa
  | 4, 8 => 0xccccccccccccccccffffffffffffffff00ff00f000ff00f000ff00f000ff00f00303030303030303030303030303030300ff00ff55ff55ff00ff00ff55ff55ffff00fa00ff00fa00ff00fa00ff00fa0000000000ffffffff55555555ffffffffccccccccccccccccccccffffccccfffff0faf0faf0faf0faf0faf0faf0faf0fa
  | 4, 9 => 0xff00ff0fff0fff00ff00ff0fff0fffffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffff55000000550000005500000055000000fffffafa00000000fffffafa000000000f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc00000000
  | 4, 10 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffff0f0fffff0000ffff0f0fffffffffffffffff555555555555555555555555555555550000000000000000ffffaaaaffffaaaaffff0000ffff0000ffffffffffffffff0033003300330033fefefefefefefefe0000000000000000cccceeeecccceeeecccceeeecccceeee
  | 4, 11 => 0xcccccfcfcccccfcfcccccfcfcccccfcfaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0afafafafa00000000fafafafa00000000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ffffffffffffffff0000ffff0000ffffaaaaaa88aaaaaa88aaaaaa88aaaaaa8800ff00ff00ff00ff0fff0fff0fff0fff
  | 4, 12 => 0xffffffff0000ffffffffffff0000fffff0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ccccccccccffccffccccccccccffccff00000000000000005555555555555555ffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 4, 13 => 0xffffffff0000000000ff00ff0000000000003333000033330000333300003333ccccffffccccffffccccccccccccccccfffffff000000000fffffff000000000ffff0000ffff0000fcfc0000fcfc0000ffff1111ffff1111ffff1111ffff11110000000000000000ff00ff00ff00ff0033003300330033003300330033003300
  | 4, 14 => 0xffff8888ffff8888ffff8888ffff88880000000000ff00ffffffffffffffffffffffffffffffffff00ff00ff00ff00ffff00ff00ff00ff00ff55ff55ff55ff55ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000aaaa8800aaaa8800aaaa8800aaaa8800ffffa0a0ffffa0a0ffffa0a0ffffa0a0
  | 4, 15 => 0xff00ff00fc00fc00ff00ff00fc00fc00ff00f000f000f000ff00f000f000f000aaffffffaaffffffaaffffffaafffffffff0fff0fff0fff0f0f0f0f0f0f0f0f0ffee0000ffee0000ffee0000ffee0000ffffffffffffffffc0c0c0c0c0c0c0c0aaaaaaaa000000000000000000000000ccccffffccccccccccccffffcccccccc
  | 5, 0 => 0xffffffff00000000aaaaaaaafc00fc00fc00fc00fc00fc00fc00fc000000ffff0000ffff0000aaaa0000aaaaccccfcfcccccfcfcccccfcfcccccfcfcffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafaff0f0f0f0a000a000f0f0f0f0a000a00033333300333333003333330033333300
  | 5, 1 => 0xffffffffeeeeeeee0000000000000000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff00ff00ee00ee00ee00ee0000000000000000003333333333333333fff0fff0ff00ff00fff0fff0ff00ff00ffeeffee00000000ffeeffee00000000ffffffff55555555ffffffff5555555555555555000000005555555500000000
  | 5, 2 => 0xffffffff00000000fffffffff0f0f0f0ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff00000000ffccffcc00000000aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffffffff000000000f0f0f0f00000000a0a0a0a0a0a0a0a00000000000000000faaafaaafaaafaaafaaafaaafaaafaaa55555555555555555f5f5f5f5f5f5f5f
  | 5, 3 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affff0000eeee0000ffff0000eeee0000f0f0f0f0f0f0f0f0f0f0f000f0f0f000ffffffff00000000ffffffffff00ff00ffffff00ffffff00ffff0000ffff0000ffaaffaa00000000ffaaffaa0000000055555555555555554444444444444444f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0
  | 5, 4 => 0xffffffff0000000000000000ffffffffaaaaaaaaaaaaa0a0aaaaa0a0aaaa0000aaaa0000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeef0f0f0f0f0f0f0f0f0f0f0f000000000
  | 5, 5 => 0xfa00fa00fa00fa00fa00fa00fa00faffccffccff00ff00ffccffccff00ff000000ffff0000ffff0000ff000000ff00ffffffffffffffffffff000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffffffffffffff0000ffff0000ffff0000ff00ff00ff00ff00ff00aa00ff00aa00
  | 5, 6 => 0xffffffffff000000ffffffffff000000555555555555000055555555555500000f0f0fff0f0f0fff0f0f0fff0f0f0ffff0f0f000f0f0f000f000f000f000f00000000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00
  | 5, 7 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0ff333322223333222233332222333322220000ffff0000f0f00000ffff0000f0f00000ffff0000ffff5555ffff5555ffffffffffffffffffff0000000000ff00ff33333333333333333333000033330000eeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffaaaa00000000
  | 5, 8 => 0xffffffffffffffffff00ff0000000000aaaa8080aaaa8080aaaa8080aaaa8080fafafafafafafafaaaaaaaaaaaaaaaaaffaa0000ffaa0000ffaa0000ffaa0000aaaaaa00aaaaaa00aaaa0000aaaa0000555555555f5f5f5f555555555f5f5f5f33333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00
  | 5, 9 => 0xffffff00ffff0000ffffff00ffff0000ffffffffffffffff000000ff000000ffffffffff000000ffffffffff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000ff00ff00ff00ff00ff33ff33ff33ff3300ff00ff0000000000ff00ff00000000f0fff0fff0f0f0f0f0fff0fff0f0f0f0ff00f000ff00f000f000f000f000f000
  | 5, 10 => 0xffffffccffffffcc0000000000000000afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccf050f050f050f050f050f050f050f0500000000000000000ffff0000ffff00000000ffff0000aaaa0000ffff0000aaaa
  | 5, 11 => 0xaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffcccccccccccccccc888800008888000000000000ffffffff0f0f0f0fffffffffffffffffffffaaaa0000000000000000ff00ff00ff55ff55ff00ff00ff55ff55f0fff0f0f0fff0f0f0fff0f0f0fff0f0
  | 5, 12 => 0xff00ff00aa00aa00ff00ff00aa00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ff00ff00ff00ff00a000a000a000a000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00ffff0000ffff0000ffff0f0fffff0f0ff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00
  | 5, 13 => 0xffff0000fcfc0000ffff0000fcfc0000000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff333355555555555555555555ffff5555ffffff00fc00ff00fc00ff00fc00ff00fc00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00
  | 5, 14 => 0xaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a80f0f0f0f0f0f0f0f0fff0fff0fff0ffffafafafafafafafaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffffffff000000000f0f0f0ffff0ff00fff0ff00fff0ff00fff0ff00ffff0000ffff0000eeee0000eeee0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffff
  | 5, 15 => 0xaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaaaaaa8888aaaa8888aaaa0000aaaa000033333333330033003333333333003300aaaaaaaaaa000000aaaaaaaaaa000000fffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000ffeeffeeffeeffee0000000000000000
  | 6, 0 => 0x555555ff555555ff555555ff555555ff55555f5f55555f5f55555f5f55555f5faaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff00ffffffffaaaaaaaaffffffff00000000aaaaffffaaaaffffaaaaaaaaaaaaaaaaffffffff000000008888888800000000
  | 6, 1 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae3333333333333333000000000000000000ff00ff00f000f000ff00ff00f000f000000000ffffffff00000000f0f0f0f0aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0
  | 6, 2 => 0xaa00aa00aa00aa00aa00aa00aa00aa0000eeee0000eeee0000eeee0000eeeeffffff00ffffff00ff00ff00ff00ff000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000ffff0033ffff0033ffff0033ffff0033aaaafafaaaaafafaaaaafafaaaaafafa
  | 6, 3 => 0xffffffffcccc0000ffffffffcccc0000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff0000ffff0000ffff0000f0f00000f0f00000aaaa0000aaaa0000aaaa0000aaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaafaaafaaafaaafaaafaaafaaafaaafacccccccccfcfcfcfcccccccccfcfcfcf
  | 6, 4 => 0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeefffcfffcfffcfffcfffcfffcfffcfffc00000000ffffff0000000000ffffff00aaaaaaaaaaaaaaaaaaaaaaaa000000005544554455445544554455445544554455555555555555555050505050505050ccccddddccccddddccccddddccccddddaaaa8888aaaa0000aaaa8888aaaa0000
  | 6, 5 => 0xaaaaaaaaaaaaaaaaaa88aa88aa88aa88ffffffff000000005555555500000000fffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcf00ff00ff00ff00ff000000000000000000000000555555550000000055555555ffffffff00000000eeeeeeee00000000ccccccccccccccccdddddddddddddddd
  | 6, 6 => 0xfefe0000fefe0000fefe0000fefe000055555555ffffffff55555555ffffffffffffffff00000000ffffcccc00000000ff00ff00ff00ff00ff00ffffff00ffffffffffffccccccccccccccccccccccccffffffff00000000ffffffff00ff00ffffffffff00000000ffffffffccccccccff00ff00ff00ff00ff00f000ff00f000
  | 6, 7 => 0xffffffff33333333ffffffffffffffaa00000000ffffffaa00000000000f000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0ffffffffffffffff00000000ccccccccffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000
  | 6, 8 => 0xcccccccc00000000cccccccc0000ffcc0000ffcc0000ffcc0000ffccfafa0000fafa0000fafa0000fafa0000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ff00ff00a000a000ff00ff00a000a000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 6, 9 => 0xffffffff00000f0fffffffff00000f0fff00ff00ff00ff00ff0fff0fff0fff0fffffffffffffffff00000f0f00000f0faaaaaa00aaaa0000aaaaaa00aaaa0000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000aaaa0000aaaaaaaaaaaa0000aaaaaaaaccccccccffffffffccccccccffffffff
  | 6, 10 => 0xf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050ffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00aa00ff00ff00ff00aa00fcfc0000fcfc0000fcfc0000fcfc0000ffffffff00000000c0c0c0c000000000ffffffffffccffcc0000000000000000
  | 6, 11 => 0xff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffff0000ffcc0000ffff0000ffcc0000ffffffffffffffffaaaaaaaa00000000fffffffffcfcfcfc0000000000000000eeee0000aaaa0000eeee0000aaaa0000aabbaabbaabbaabbaabbaabbaabbaabbffffffff00000000ffffffff0f0f0f0f
  | 6, 12 => 0xfafafafaaaaaaaaafafafafaaaaaaaaaaaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0ffffffffffffffff888888888888888800ff00ff00ff00ff00cc00cc00cc00cc33333333222222223333333322222222cccc4444cccc4444cccc4444cccc4444aaaaaaaaaaaaaaaaaa000000aa000000ffffffffffffff000000000000000000
  | 6, 13 => 0xffffff00ffffff00ffffffffffffffff0000000055555555ff00ff00ff00ff00ff00ff00ff000000aaaaaaaaaaaaaaaaaaaaaaaaaa00aa0000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fffffffff00000000f0f0000000000000ff00ff00ff00ff00ff00ff00aa00aa00
  | 6, 14 => 0xccccccccccccccccaaaaaa00aaaaaa00aa00aa00aa00aa00f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f055555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0fffffffffafafffffafa0000000000000000
  | 6, 15 => 0xfff0fff0fff0fff0ff00ff00ff00ff000f0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcffff0000ffff5555ffff0000ffff5555ffaaffaaaaaaaaaaffaaffaaaaaaaaaa00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00
  | 7, 0 => 0xfafafafaaaaaaaaaaaaaaaaaaaaaaaaa0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fff0cff0cff0cff0cff0cff0cff0cff0cff00ff00fa00fa00ff00ff00fa00fa0000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff00ff00ff00ff00fa00fa00fa00fa000000000000ff00ff0000000000ff00ff
  | 7, 1 => 0xffff0000ffff0000cccc0000ccccffffffff00000000ffffffff33333333ffffffffffffcccc0000000000000000ffff0000ffff0000fafa0000fafa0000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a00000000000000000ffffffffff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fafafafaf0f0f0f0fafafafaf0f0f0f0
  | 7, 2 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8000000000f0f0f0fffffffffffffffffffffffff00000000ff0000000000000000550055005500550055005500550055ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ffffffffffa0a0a0a00000000000000000
  | 7, 3 => 0xf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0fffffffffffffffff0f0f0f000000000ff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffff0000000000000000ffffffffffff00000000ffff5555ffff0000ffff5555fffff0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ff00000000000000ff00000000000000
  | 7, 4 => 0xfffff0f000000000fffff0f0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffffffffff0000000000000000000000aaaaaaaaaaffaaffaaaaaaaaaaffaaff0f0f0f0f0f0f0f0f00000000000000003333333330303030333333333030303000000000ff00ff0000000000ff00ff000000000000000000fffff0f0fffff0f0
  | 7, 5 => 0xaaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffffffff0000cccc0000ffff0000cccc0000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f555555500555555005555550055555500
  | 7, 6 => 0xff05ff05ff05ff05ff05ff05ff05ff05aaaaaaaaaaaaaaaaa0a00000a0a0000000ff00ff00ff00ff00f000f000f000f0fffffcfcfffffcfc0000000000000000fffffffff0f000000000000000000000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8f0c0f0c0f0c0f0c0f000f000f000f0000000000000000000ffffffff00000000
  | 7, 7 => 0xf0f0000000000000f0f0000000000000ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eeeeeeee00000000eeeeeeee00000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 7, 8 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffcccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaa88888888aaaaaaaa88888888f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c033333333000000003333333300000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 7, 9 => 0xffffffffffccffccffffffffffccffcc22222222222222222222222222222222fffffffffff0fff0fffffffffff0fff0ffeeffeeffeeffeeffeeffeeffeeffeea8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffffffccccccccffffffff00000000ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaa
  | 7, 10 => 0xfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaafffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafa
  | 7, 11 => 0xffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaa0a0a0a000000000a0a0a0a000000000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfcf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffffffffffccccffffffffffffcccc
  | 7, 12 => 0xfffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffffcccc00000000ffffcccc00000000ffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
  | 7, 13 => 0x30303030303030303030303030303030ffffccccffff0000ffffccccffff0000fffffff0fffffff0fffffff0fffffff0ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffc0c0ffffc0c0ffffc0c0ffffc0c0fcfcfcfc00000000fcfcfcfc00000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 7, 14 => 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeececececececececececececececececffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0eeeeeeeecccccccceeeeeeeecccccccc
  | 7, 15 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fafaaaaafafaaaaafafaaaaafafaaaaaffffffffc0c0c0c0ffffffffc0c0c0c0fffafffafffafffafffafffafffafffaffffffffcccccccc0000000000000000fffffffffcfcfcfcfffffffffcfcfcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0201000400c02004004
  | 5, 0, 0 => 0x58100080100140b078060741c50581003c1b00141a00c0f038085064030180902141805c060040850481003c0902140b058150501350480303c0e0214030181101000502c1003c0903540b00c0f02408502c0303c0e03540b00c060240c502c030280902140700c06014005
  | 5, 0, 1 => 0x1c030183400140b0cc0f0c80850c40b00c0f02540b00c090c008502c2f03c0902140b0b8060042d501c06080050014160b02b0a80850580f0a40e0014160402809c00502c100982509140303c0400023502c0303c2202140b0840f02408502c070800507d41604002010005
  | 5, 0, 2 => 0x2c031002702140b00c0f0fc08501c030f80100140b00c3d02408502c0f0243c02140b00c0201008502c030080102141003c3b038005064350180102140700c370100050e8100e43802140700c3700400501c060800100141603c3603800502c3501801031403018090001c5
  | 5, 0, 3 => 0x1304b0180102140b0402603824500c0f004000714030184a00400502c1e018010714160400f12400502c0303c4802141003c0900024502c031004702141003c4603800500c0f0244502140b00c0f11008500c0f0380009140b00c0f10c085060170184202140b00c0f038415
  | 5, 0, 4 => 0x303c09020005
  | 6, 0, 0 => 0x1c160183617400602c5c040060101c60581003c0e11408601c03018040002460605b0400601008601c5a00c0601000602c0701801164086060580400601057602c161580601013602c5500c0f01008602c1613c0615053602c030044d14808606016144060100861401613c060100861383a0400413408601c1a018040f0086
  | 6, 0, 1 => 0x2c101a00f03808602c07040060040d602c0700c0619c08601c100184600400602c100b8060102461980700c0600408601c0301865020006190100180400024618c160b06201008602c550400f0100d602c5c184060101c602c07040600100860c40b0581003830617c550400602408602c0700c06004086040060385e0001c6
  | 6, 0, 2 => 0x2c071c00600408615410018041bc08602c160400200408602c1600c3d03808602c0700c460101f601c1003c3b01000602c071b80600408602c1600c6d09c08602c160406c038086068030180414808602c160400f06c08605861018041141c601c16040061ac00602c1603c0e0f00861a80b0584f01804601c1001869010006
  | 6, 0, 3 => 0x2c071fc041f8246058101f40e11408601c03018010002d602c7c00c0601024601c7b1a0060101360581003c7a02000602c0700c061e408602c071e0061dc08618c160b006010766058750180400013602c1613c06010746060161cc060380861c807058060d804602c070407103841601c10018460100060605804006004086
  | 6, 0, 4 => 0x2c070180422408601c120400600408602c1600c0f22008621c160400f21808601c3a00c0601085602c160408403808602c160400f0388360601620806010086048550400f0100860581003c0e000816060580400601008601c1a00c7101008602c7c0400f01024602c16040020100860000b00c0f0240852000b1f010018046
  | 6, 0, 5 => 0x1c160d8041340060645500c0601008605810128040001f6058100180e0009260c40b2440301804602c07118360101f602c9100c0624008602c101fc0414824601c1623c0400013602c070187723808601c16040062340060588c0400f03808602c1603c091f808602c550400622c8a602c07078060040860c40b01c060043c6
  | 6, 0, 6 => 0x1c160409b01000601c060d80417800602c07018900f00861c8070400600424601c9a0400601008602c552640f01008601c160402700098602c9700c0f03808602c0705c0610808602c960400601024602c0700c0619408602c070400125424602c6404006010246060162500601008601c160400624c00602c0700c09134086
  | 6, 0, 7 => 0x1c3a040a629408601c160b06201076602c070400425424602c0700ca413408602c07040461741f602c0700ca300408602c160d4060100c602c160400f0107460c40b00c0600452601c162880601000602ca100c0f0100860c44e0e81001804602c0303c0402023602c072809f00408614016018042780862740700c9c004086
  | 6, 0, 8 => 0x6016040a301057601c160403e01000602c7c0400617424605882018040001c602c030b80600408602c161588f01013602c030189014808601c030044d11408601c1a2a87101008602c5b0400f03808601c0303c0102000602c160400f0fc0862a416040062a083602c161d40601013602c0729c0f1dc08602c161440f038086
  | 6, 0, 9 => 0x2c160400f03857602c550400f0108a601c160d804000ae601c160182001000602c0700c0a00408602c160400f0384160581003c0e02000602c0700c0f01041602c5500c060108a62b40700c062b008602c160b80601013602c970400f02408602c0700c8f00408601c100044d00024602c160404009c08601c16018ab1f8006
  | 6, 0, 10 => 0x1541001804228b7602c070bc0602408602c1600cb6038086058100180e2d41c602c0700cb400408602c16040b303808605861018040001c602c030180f02408606058040a301008602c0700c062c808602c160402809c08602c07058b12c081605810018ab14800602c07040062bc08602c0700c060040c602c9104071010416
  | 6, 0, 11 => 0x2c5c00c060101c60580303c0e11408602c07040c001024602c16040060380c6058102fc0f03800618cbe0b00601008601c102f4460101f602c071c4041f841602cbc0400f03824602c5c040062ec1c602c07058062e808602c160400f10c08602c160400a03808601c10018042e40060584f0180411453602c0700cb809c086
  | 6, 0, 12 => 0x2c101b42717808601c10018c400024602c070400630c08602c030b80601024602c070cc060c808602c0700c0f0040860c40b01c030180960581003c0e00024602c5c0400f0101c601c0303c040002463080b058610180462000700c0601000602cc10d40600408602c161580f0101361401613c0f01008602c580400f038086
  | 6, 0, 13 => 0x2c16184060041c601c030180100013602c0700c0617441602c160402b03808602c9100c0603808602c030180e07024602c550840f01008602c7c0400413424602c070400f0040d602c0700c0600485601c101fc0411424602c160400f11008602c101c40414841602c073140600408602c16208060101c602c0f0387e178086
  | 6, 0, 14 => 0x2c07040cc2c081602c1604006010cb602c0700cca0101f601c160400632400602c9600c0601008602c0700c0125408602c55040061748a6060160400f01057602c0700c060100d601cc80180400024601c03018460100060c40b01c03018a46058100180431c00602c160400f03808602c070840600408602c163180f038086
  | 6, 0, 15 => 0xc40700c0600445602c1634c0f03808601cd200c9c01008605810018d10100061383a04006038086198160400f03808601c1003c4601000601c1601804340086064160d4060100861c80700c0600408602ccf0400f01008602c160180e3381c60581003c091140860587b1580601013602c07040cd01024602c161840f038086
  | 6, 1, 0 => 0x58100184a2ac00602c5c078060101c602c160400f12008602cd813c0f01008602c1003c8817808601cbe0b0620100860605800c0601008601c16040ab0001f602cd700c0600408602c160400e35808602c1003cd517808602c16184060101c602c55264060108a6058730180435008602c160404011c08601c7b00c06004086
  | 6, 1, 1 => 0x1c120400f00408602c5c040061741c6378160b00f0380861383a040a601008601c030185d00024617c55040dd01008602c100180137024601c030189011408602c161580617413602c100180907024602c5500c0f1740861401613c0617408602c160400f36cda602c1603c29038086060580400f01008602c160400e364086
  | 6, 1, 2 => 0x2c0700cb811c08602c1800c060240860c40b0581003ce2602c070182001408601c162703601000638416040060380062a416318062a008601c061183601000601c030044d02000602ce00180114808602c160407d03808601c3a040a600408602c16018290101c602c0729c7713408617c550400600408601c0301801000df6
  | 6, 1, 3 => 0x5810018e90008160584f0180414ce8601c160180439c00602c160400f05008602c10018e601024602c10018043702463940b01c101c40460640700c0600408601c8c0407f01024601cbe0b00601076602c0700c0f19408602c031000600408601c1200c0601008605810390040001c602c16038301f808601c16040e32a0836
  | 6, 1, 4 => 0x308160400f01000602c031000601008602ca900c0600408602c16018ee2c48161c80700c0601024601c1a00c0601041602c160400f3b40860c40b0580f0387e602c0700c041344163b016040060381c60c40b058101b427602c0700cc000408602c163ac060101c602c1003c0e3a808617c550400601008601c0301804000df6
  | 6, 1, 5 => 0x2c7c0402601024602c16040880c008602c16040390e00860584f018040005361383a3cc0601008601c1600c3e01000601cf200c0601008602c163c40f03808602c073c01001804601c163bc06010086064160400603808602c10018043a81c602c1600c0f1e808602c5c040060741c602c55040041348a601c1001846174006
  | 6, 1, 6 => 0x5810018bb0001c602c161580413413601c03018bd00408602cf5040060101c601c101c4041144161401613c0413408602c103d0060101c60581003c04000da601c1a0407124008602c0303c0e02408602c0700c060740860581003c010001c60580303c0e0200060605804006174086058100184a00400601c1601836038006
  | 6, 1, 7 => 0x2c0700c063dc0861404f018041780860581003c040001c601c1a00c06004086058100184a01000602c102d80e17808602c0700c0113408602c070402601024602c0700c060048a602c91018040f008602c5c040041341c601c030104d00024602c0700c063d808602c0700c012c00860c40b0581003c8861c80704006118046
  | 6, 1, 8 => 0x601604006038fd602c073f00601008601cfb0180400013601c10018fa00081602c330400f03808602c1613c0600453602c060043c148086058060387e0001c602c0700cc001024602c1600c060380c602c10018ee3308160400f0385e11408602c073e4061dc08601c10018f802000601c101fc0400024602c5601804178136
  | 6, 1, 9 => 0x4040b0585601804602c070cc061dc0864003a0400f03808602c073800629008602c16128360101f602cff0400f02408602c0700c060d0086058100184a12400601c161ec8f0101360c40700c0600400601c10118041340060c40b01ca70187760581003c0902000601c1a00c060100863f807058100180461383a018041f8086
  | 6, 1, 10 => 0x2c0700c0624041601c0301890020006060580400413408602c160400a02408601ce00180111408617c550400622c08602c1600c0f03808602c0729c064100861c8070581026c04602c070780607408602c0301801370086060161cc0640c08602c03018090201c601c160400640808601c160400601400602c1613c06010536
  | 6, 1, 11 => 0x18c160b0060040861400700c0600408601d07040062a083602c0700c0641808602c16184062ec1c601c033280601000602c161581501013601c160400f32400602c160400f0380d602c0700c0f0100d602c9100c7101008605810018880001c602c070840f00408601c100180441400602c7c0407f01024602c070407f004246
  | 6, 1, 12 => 0x1c100180143024602c100180442c24601c101c4041050a601c030180442408602c161840f0101c602c070bc0600408605810038301140860581003c0e00013602c0700c6513408602c07040460381f602c07040063e00860582c018044200861303a0400601008601c16318e32a008602c5500c040c008602c160400f038856
  | 6, 1, 13 => 0x58101ec0f03808602c1603c360380860c4160400f03845601c1011804000ae602c0705c0600408602c7c0400603824602c160401503808602c160400f02408618c160b0060100861c8160400f0380860c40b1540303c0460c4500584f01804602c0734c7f0102460c40b058102d80e602c030190e14808602c0743406004086
  | 6, 1, 14 => 0x48160400f0380860581001811010006058100180444c08601c1200c0f0100861983101c0301801601c030180400112602c162a80f0380861383a0403901008602c070182000408602c1603c290101c602c1603c0e44408602c07018090f008605875018040211060c40b01c0301801602c0700ce300408602c030190f148086
  | 6, 1, 15 => 0x17c550400f01008602c160402603808601c101c4040004164600b1541001804602c1003c7a1780860c40b01c6e018016140d813c0601008602c0700c0624008602c03018ee00408601c3a00ca601008601c030180102117602c912a87101008617c5500c06010086058104580f03800602c16018044541c64505504006010086
  | 6, 2, 0 => 0x2c0700c060111e602c1603c0e2c408602c0700c014740864701613c0601008646c0700c06004006060161cc0601057602c0729c0646808602c07118200101f60641600c0603808602c0301809148086058102f44a0101f6058060d80414800602c16078060101c602c0700c370040860e8100180446408602c07018a40f0086
  | 6, 2, 1 => 0x4900712c0600408602c0700c06011236138100180448808601c16040062ac00602c0700c060fc08602d2100c0f01008602c0700c3701008602c160412001008624403018041140860400f0385e02000602c1647c0f0c808602c16184061741c601c060043c11408601c3a040a601085602c162640f03808602c1601804278536
  | 6, 2, 2 => 0x1c16041280008160580303c040001c602d2700c060041c602c070407100441602c1604126038086058100180449400600c0600452114086058030184a010006060581cc0601008602c3a00c0f0380860c40b058102100e615403018040001c601c060047e00024602c160401505008602c03018a41480860c41816010018046
  | 6, 2, 3 => 0x4bc160400601000601ce00180102000602c070407f4b824602c1003c3b03808602c030192d14808602c55040060388a602c0700c064b0086040060045200024602c0700c7f0040860c40b01c03018656058101280f01000602d2b00c0602408602c0700c064a808602c0700c060384163b016041290101c6060161cc06004086
  | 6, 2, 4 => 0x1383a04006294086068160400f03808601c1a00c0f01008602c161b4271f80861301612c0601008602c0700c0610c08602c1003c0e33008605810019310001c602c100183b0101c602c160400f0388a6060161cc0601008601c3a3cc06010856058102f40f03808617c550400617408602c164c00f03813602c07058362ac1f6
  | 6, 2, 5 => 0x1c16040064d800606891040710100861401613c0603808602c16018044d413602d3400c0f0380861401613d330100860c40b0581003c7a601c102704601000601c160d8040001f601c030180143008602c0700c064c808617c552640601008602c160400f09408602c07118041f81f60584f01804020e8602c3a0400f024086
  | 6, 2, 6 => 0x2c0700d3300408602c1613c0f01053602c5c040060381c602c16184041341c601c3a00c0601138601c030180e00024602c07040044dc2460605b0400603808601cec00c06004086058061283601000602c1003c0e17808602c1615806038136058100383002000602c5500c0f0380863b05c040060101c60601614406038086
  | 6, 2, 7 => 0x58100184a1740061303a00c0601008602c070413e01024601c3a040060053d602c61018041781c602c6300c060040860c4160400f038006130160b00601008601c160193c2c481602c0700c0611008602c164ec060100864e8160400601008602c10118041481f602c0303c0e00408602c7c018041f824602c0705810019396
  | 6, 2, 8 => 0x2c0700c010c008601c160187700143601c3a0414200408602c073800600408601c100184603800601c030180911408601c030194101008602c160840f0380862000b01c101fc04602c0700ca600408601c03019401140860581003c5d0001c6060160400603857602c0700c064fc08602c1603c881f808602c0700c7f010246
  | 6, 2, 9 => 0x60580400603808601c060043c02000602c161580605013601c160400612400602c0700c0612008602cd813d3301008601c160182901000618c160b00f010086140160400f03808601c1a00c0617408618c160b02b01008617c550400413408602c1600c0f02408617c55040060108a601c100180900024602c0700c3e004086
  | 6, 2, 10 => 0x1c100193c33081601c10018a400024602c1003ced17808602c1613c0617453601c160413c2c08161c8160400f0101c602c1604006518086061450400601008602c9100c06010416244030180402000601c16040bd2ac1f602c160400e0c00861c8160400612804601c160414409c0060c40b01c0303c01601c03018a4114086
  | 6, 2, 11 => 0x17c0700c0600408602c160400f53008602ca7018771480860c40b0581003c0e60581003c0e2d408602c0700c0f2400860581052c0f01000602c160400f52808602cf103c0e17808602c07018040f041602c9100c060880865243a0400601008602c0700c6200408602c0701801520086060161cca301008601c160400651c086
  | 6, 2, 12 => 0x2c070407f174246060cf04006010086058101280413400602c10018045448a602c160402754008602c10128460101f6198310581003c0e602c55018041f88a601c160194f01000601c061182001000602c161cc0f0380860581003c0400023601c160194e00013600c060045202000602c0700c0653408602c160400f088086
  | 6, 2, 13 => 0x40061280417800601c160195501000602cd80400f03808601c160400f2ac00602c9100c0600408602c030180414841602c0700c0600476602cc100c0602408601c3a00d5401008602c1613c060115361401613c0615008601c1600c062ac0060581003c0e0211760605805c0601008602c0700c065480863081604006038006
  | 6, 2, 14 => 0x58101b42711408602c0303c0454408602c07018010f008601c03018010001c601c1a00c0413408602c0700c0656808601c060103c00024602c1003c0107024602c0303c0e020246564100180402158646c160400f0380060400f0105e0001c602c5503c040f008602c162d80e1f808618c160b00617408601c1655d56010006
  | 6, 2, 15 => 0x2c1613c0413453602c1603c0e33808602c07040460141f601c160195d00081602c161580653813602c55040060115c618c160b0060a808602c160180456c1360601605c0601008602c9100c0601008601c10118041141f61383a0400600408602c5500c3d01008602c5c018041f81c60580f0387e11408602c0700c06005386
  | 6, 3, 0 => 0x1383a0400601008600c06010520002461f010018041142460581003c0400162601d6100c0601008602c1000c0f02408602c16018043381c602c07019601dc08601c16018362ac006058100180e0001c60c45f1541001804602c16018d101013602c0700c0610808602c0700c7101041602c030180457c08602c070595e010086
  | 6, 3, 1 => 0x1c160180459800601c030180902000601c06118041f800602c0303c0e17808602c07059650180460581012804000ae602c1003c0902024602c070580659008602c16040b622008602c1003c3b0101c602c070581001163602c1003c46038086060161cc0f01008602c030180114808602c4f0180417853602c4c00c06004086
  | 6, 3, 2 => 0x6016018045b008618c160b004134086040061180414800602d6b00c0f03808606058018041f808602c07040060116a605810010300001c63940b01c03018046058100196902000606058040061080865a0550400601008602c55040060248a602c160400f12408601c030193c00408618c160b00659c0860581003c88114086
  | 6, 3, 3 => 0x1383a040060e008618c2c0180417808602c0700c0643c08601c3a0400629485601ca70187711408602c165b8060101c602c07018650f008602c072a87101041602c7c040060942460c40b01c030044d63b0160400f03808602c160400f0e008601c03018a402000601c10018010016d6058100193c3b881602c0700c06438086
  | 6, 3, 4 => 0x2c0700c901340862307c0400601024601c8c040060042463b016184060101c602c070407117441602d070400f038086061590400601008601c1601836004006190100180402171602c073800f00408602c07058105c00861c80705810018ab601c160196f0001361401613c0601053602c1003c0917808602c5500c0f024086
  | 6, 3, 5 => 0x2c1600c0e0c008601c1603c2901000602c160402609408601c030180411441602c160bc0f03808601d730409c00408601c160417201008602c1613c060100c602c0700d290040860c4070680301804601c1a00c0624008602c5c041290101c602c16184060381c602c0303c01024086060161cc0617408602c0700c06004536
  | 6, 3, 6 => 0x2c0303c010201c601c105d40400024602c1603c7a1f808602c0303c0402408602d7400c0f00408602c030184a00408602c1604039038086160100180435008601c680180400013615410018041148a602c0700c0602408601c160183601000602c0700d5400408601c160b06259c08602c030186514808602c0700c06500086
  | 6, 3, 7 => 0x1c10118040001f601c10018ab17800602c0700cbf0041f60580f0387e020006058101b427020006058102d80e11408602c0700c0629008601c8c34c0601024602c160400e5e40860c40b0580303c0e601d780400601000601c16040ab13400602c10018045dc08601c16018b100081602c07040462ac1f60581003d76038086
  | 6, 3, 8 => 0x58102704a01000617010018041141c6040061284601000656410018040001c602cd813c0601053602c0700c065f008602c075ec060042d605856018041141361540303c0411408617c550400603808602c55040060100c60c40b01c0301906602c5500cdd0100862a507040062a008602c55040060117a601c160b00659c766
  | 6, 3, 9 => 0x2c561a0060101361f0100180400024601c100180100024602c160400f60008617c160400f03808601c5a0400600400602c100180e3a81c602c07058060117f602c163cc0f03808602c070588f53813602c0700c0f5480865f81800c060040861541003c0400024601c030180111408602c16040090c00865f4160b006010086
  | 6, 3, 10 => 0x2c032d00114808602c55040060100d601c10018cc0008160581003c0e000da60581003c8802000602c070180160808602c0703c010f008602c0700c0601408601c16040b0000816058100182801000601c1a040710104160c40b0581003c09602c160400f604086060161cc041340860c4630582c01804602c0700c064b4086
  | 6, 3, 11 => 0xc40b01c0301890601c03018041050a61541001804020b7602c0700c3d004086058030180e0001c601c100184601400601c16040ab000ae602c07040460041f601c16318062a083602c160400f38808602c070417501024602c9100c0f01008602c0303c04070246060730180417808601c700180111408602c160400f038766
  | 6, 3, 12 => 0x2c0700c0662008601c030180100081601c165580400187602c160418603808602c0303c0114808602c7c0400600424602c1603c0e1f808602c0700c066140861383a0400f0100860581003c0e0001c601c100183b01000618c16018046100860598313c0601008601cd3018040002461383a00c06010086058100184a038006
  | 6, 3, 13 => 0x1c3a0400600485601c3a3cca6010086060100180463008601c1a00c0603808601c8c00c0600408601c0362c060040861383a0400601085601c1a0407100408602d59040060101c60641613c0601008602c076280600408601ca70187702000602c160403d03808602c0700c0600483601c160400601189602c0700c060053d6
  | 6, 3, 14 => 0xe8640400601008602c1613c0603853602c1613d3301053605810018090001c602c1601804638086048550400601008602c55264dd01008602c0700d4200408602c0700c0663408601c030186511408601c10018010002d602c7c0400601024601c16040060d000602c0738001134086060160400640c57601c8c040064b8246
  | 6, 3, 15 => 0x2c9100c061740860581003d3c03808602c160400f22008601c161ec0653813615410018040008a602d9200c0f01008601c1001804644086058104a4040001c602c160400f35408602c7c34c0601024602d90040060100860603a00c06038086384160400f01000602c07058100198f601c162f4360101f601c0301804000416
  | 6, 4, 0 => 0x2d4900c0601008602c070407124041601c03018040210a602ca70400f0380863b0160400f0101c602c07654060040860581003c7a11408605810018e601000602c10018046501c6064550400601008635c3a04006004086060580400640c08601c160400606c00602c0700c0664cdf602c03018110100863b016040062ec1c6
  | 6, 4, 1 => 0x2c163800f03808601c103287101000635c3a0400601008605856018040001361540303c0402000617c100180454408602c160400f0a808602c0700c0665808617c55018041f8086058102d80e02000602c160402b0a80860c4180587301804602c070407f03824602c160400f038fd61383a0400617408602c1003830178086
  | 6, 4, 2 => 0x2c076600600408602c1003d4c17808602c0700c0f02408601c1603c360100060c40b0400f0385e602c55040dd0108a618c160b00603808602c0700c0600441601c03018010200060603a0400602408602c160419703808601d07040e32a008601c8c00c0601024617010018040001c601c0362c0601024602c0729c061dc086
  | 6, 4, 3 => 0x2c0700c0601041602cbe0400f0380860584f0180466c0863080b1701001804605810018ee000816060166680601008602c071a08f01013601c160409c2ac00602d99058100180461c816040060381c601c10018462ac00601d7300c9c01008602c160400f03853602c0700c0600457601c100192e00024602c55040060048a6
  | 6, 4, 4 => 0x2c9100c0413408602c0700c0608808602c07678061dc08602c16185290101c601c160403700400601c032fc0600400602c0700cb600408602c070044d0f0086058820180402158602d9d00c0601008602c55040060108a602c0700c0f2900860581003d760101c602c5500c060100c601c16670040001360582c1d406010086
  | 6, 4, 5 => 0x2c7c00c0600408602c07040042e41f602c5c040060041c601c03018010002460c40b01ce00180160580f0107e0001c602c160b8060102d601c0303c011140860689100c0601008602c0700cdd00408601c030180400023602c161580600413605806128041f800602c5500c0f00408602c4e00c060040861401613c06004086
  | 6, 4, 6 => 0x2c7c040064b824601c160403701000602c5c0400f038086058100384d0001c601c1003c0100024602c031b40600408602c160400667c086200070400600400602c5600c06004086
  | 7, 0, 0 => 0x2da40581001804021c0b01c160400668c087000500584f0180402180b058100180414841702c07058f10180e021c0b01c164c00413413702c0705810019a2021c16040060105202000746c070580301804001c0b01c160400600476702c16040bf03c0e021c0b0581000c0f03808701c16040060100061dc0b01c160400668481702c0705810019a0021c5f01c1604006010087
  | 7, 0, 1 => 0x1c16018040f045021c0b058100180f22008702c1604006039aa021c07040680180411408702c07040011345e021c0b01c160400f1e808702da904006011a8021c0b01c1600c0447408702c073601003c04021c0b69c16040060380876980705803018a8021c0b24416040060040870000b058560180404d807058102f40413408701c160400669404021c0002c5500c0f010086
  | 7, 0, 2 => 0x2da90400f0105e021c0b01c162d8041f808702c072f0060107e091c0b05810018041485772000b01c0301804021c0b01c100196717808714007058100185d021c0002c5c040060101c6000160400f038450219ac02c070581001804727407058102700e021c0001c030180400024602c07059ab01804021c0b01c10010cc2c00871c83101c1604006011c0b01c5804006108087
  | 7, 0, 3 => 0x2c0705806011af021c0b01c16040a30380870c407058101ec06011da601c160400f2a008702c160400f03808091c0705810018044f08170c40b01c1601836011c0b058106b80f03808702c0705806011ad021c0b01c0303c040202470c40b058100180e149c0b01c10010cc1340870000b01c0301801021807058bf018041f800746c070581003c04001c0b01c16040041348a7
  | 7, 0, 4 => 0x2c07058060116c021c0b0581003c046c8087058102d00414845021c0b01c030180e0240870c40b01c1601804445c0705810018010001c701c10018bd0105e021c07058030180e02000702c0705810019b1021c0b0585503c041f808702c4e058060107e021c0b01d300180417813702c0705810019b0021c07068160400413408702c07058100195a021c0b01c58018041f8087
  | 7, 0, 5 => 0x2c074d0030104d021c0b01c162a80624008702c0705810018041d9c0b01c036e40601008702c07040042c05e021c0b01c16041b86dc08701c16018041f800091c070580f0107e11408702c0705803019b6021c0b01c16040046d408702c160400f01151021c3102c0705810019b4701c160400601000369c0b01c16374041f808702c0705810018046cdd2401c1612c06010087
  | 7, 0, 6 => 0x2c0705810019be205c0b059bd0400f0380876f0070e81001804021c070581003c0e02000702c16158060107e021c0b01c160400615008702c07040041345e021c0b01c5500c0413408702c161f0060107e021c0b01c16018011f80876ec070581001804021c0b01c10018041788a702c910581001804021dba02c070581001804701c160400629445021c3102c07058aa018047
  | 7, 0, 7 => 0x2d2705810018bb071c0b01c1600c0670c08702c0700c060040804dc16040bf0180414800702c077080301804021c0b058102d80414808702c0705803019c1021c0b01c160400670008702cbc0400601052091d0002c160400f03808701c1a040060105e021c07058100384d114087378070582c18804021c0b0586d018041f80870c40b01c1604006221c0b058106fc04148087
  | 7, 0, 8 => 0x2c077240301801021c0b058100180431c08701c1604006010533a1c0b01cf10185d17808702c077201001804091c0b01c160407101041702c0741d9801804021c0b01c160400471c08702c16040060115f021dc601c160400601008702c16040060115b021c1600c060105211408702ca905810018a8021c0b01c167140601008701c16041c409c45021c0729c1001804020007
  | 7, 0, 9 => 0x2c070581003dc1021c0b01c160408f03808701c160400601000071d7e060160400640c08702c0704006005c3021c0b01c03018460100870c40b01c1604006175c07058100190311408702c0700c040044d021c0b01c10019c100408702c070581038c5d021c0b058101580653808702c160104d1f852021c0b01c160400610808702c580400601052021c0b49c1600c060101c7
  | 7, 0, 10 => 0x1c100180e17845021dcb02c160400f01008702c0705810019ca021c3101c1604004134007058100180414800091c160400f0105211408702c07058031fc04021c0001c100184601000601c165841001804021c0b01d590400601008702c0705810018044e1c0b05810374041480871c807058100180445dc0b01c160400f70c08702c0705810018c9021c63058100b006010087
  | 7, 0, 11 => 0x2c5f1541001804021c660c407058100185d702c1604006221cf021c07058100180411483702c160400634404021c3102c07040030180177385f1541001804021c0b01c161cc06174087490070582c01804021c0b058100180114808702c070400f11804021c07058100180473408702c077301001804091c0b01c16018041f808702d270581003c04071c0b01dc90400f004087
  | 7, 0, 12 => 0x6980b0581003c0e021c07058100185d02117702c075cc1001801021c0b01c160400653808719807058060107e021c0b0581003c0e17808702c0700c0f0105e021c0b01c33040060380870c40b01c1626406011c0b01c1600c067440870c40b01c16018042c5c0b018041f85e14808702dd0058100180e021c07058e00180402000702c0700c06011a8021d0102c0705930018047
  | 7, 0, 13 => 0x2c070581001804751c07058100180400053700018160100180402180b74c1613c0603808702dd30584f4cc04021c1604006010e902000702c18058060387e021c0b01c101a006634087378070582c018041d9c0705810018090200070c40b01c1001801091c0b01c1604006748087490070e80301804021c0b01c16040ab0201f70c407040060105e001c0b05810018ee174087
  | 7, 0, 14 => 0x1c160412901008001c3102ca90581001804702ca90581038c04021c0b059d85580414808702c0705810019d7021c0b01c16040b403808702c070400301890021c0b01c167580601008702c07360100185d021c0b058100180414808701c180e81001801021c0b058c60180414808702c1604006128ab021c07058100193c00408702c0700c06011d5021c0b1301604006010087
  | 7, 0, 15 => 0x2c07058101751d021ddc01c160400601008702c160406d03c0e021c073b016040062ec08702c161840601052021c0b01c030185d02024702c07059db01804021c0b25c550400f01008702c0704006011da021d1b01c16040061740070c40b01c3a00c06011c0b05806010ee2c40873940b01c1604006011d0001c3a0400603808702c077641001801021c0b01cff04006024087
  | 7, 1, 0 => 0x2c07058100190e021c0b01c100180465008702c1634c0601052021c0b01c970400600408702c160400678052021c5001c160400413408702c0729c1001801021c0b5ac160400f03808701cec0580301804021c66058100180414808702c0700c060040837dc0b01ddf00c0601008702c077780301804021c0b01d6b00c0f01008701cbe0400601008001c0b01cf101804774087
  | 7, 1, 1 => 0x1c16040060113c021c0002c0700c06194086794070582c01804021d740581003c0402000702c0705810019e4205c16040061280402000701c160400629008001c07058061747e11408702c16040b4011e3021c0b01c162703601008702c07058030180e021c0b01c1678806410087784070581001804001c0b384160400603808702c07018460d804021c0b01c1600d33010087
  | 7, 1, 2 => 0x14007040060105e021c0b73855018041f808702c16040062d80e021c0b01c160400f0380870c40b01c160400659dc0b01de9040060100877a0070581001804021c0b01c16040bf2ac1f701c1604006011e7021c0b0580303c040380870c40b01c1604001135c160400f010080001c705810019b414845021c0b5ac910407101008701cec0581003c04021c07059e604006010087
  | 7, 1, 3 => 0x7bc070581001804021c0b18c160402b01008702dce0400601151021d0001c3a040a601008702c161541003c09021c0b01c030d40600408702c0741c0301804021c0b01c167b8047b40877b0180581001804021c0b01c160400643c08702c07058e001801021c0b01c160180439c08702deb058060387e021c0b01c167a80601008702c160402c03c0e021c0b18c1600c06010087
  | 7, 1, 4 => 0x2c0700c062a001021c3101c16040062f404702c0704006011f2021c0b0601604006220087060160b04f01804021c0b01c3a3cc0601008701c16040062ac45021c0b154030180f01008702c07058061947e021c0b058100184a01000702c0705810018047c5c0b01c107c00417808702c0729c1001804021c5f01c160400622c08702c4e058100e404021c0b01c0301804020df7
  | 7, 1, 5 => 0x698a905810018a8021c0b01c1604006010fd7058100185d14845021c0b01d070400f010087058100180f03845021cde0582c018041480870c40b01c16040042c1c0b01c10019f417808702c160400f01000071c0b01c16040060388570c40b01c1001801179c0b18c160400f01008702c07058031744d021d7e02c0700c0600408701c160414401804001c0b01c16018017cc087
  | 7, 1, 6 => 0x2c160400f00409021c07058100196f02000702c07040061185d021c3102c07058100104d70c40b01c1001804331c0b01c160400600453702c07058102404d021cc202c160400f01008702c075ac710107e021c0b49c16040061741c701c1604006010007d9c07058102fc040001f702df50581001804021c7246c070581001804701c5c0400601008001c0b01cf10104d178087
  | 7, 1, 7 => 0xb0581003c7a02180b058100180446408702c07058e001804021c0b7e81604006010087058102fc0612804001c0b01c160412900408702c07058101fc5d021c0b01cd8040063d80870c4070681604006011c07068160400624008702c07058107e5f8021c0b01c16184060101c702c1604006038d4021df702c070581001804701c16040060380004dc0b01c1600ca6010087
  | 7, 1, 8 => 0x1c10019c117808001c0b058100186514808702c072f81001801021c0b01dfe00c0601008702c070581001940021c3102c074d0030180477f4070581001804021dfc01c160400601000702c07058030f804021c0b01c1600c040c00871983101c1604004135c07058100180411441702c07058730104d021c0b74c160400f03808702c0700c061745e021c0b01c16041fb038087
  | 7, 1, 9 => 0x2e020584f01804021c07058100180411457702c070400f1745e021c0b01c160400602408702c16040043b8b0021c0b01c16040068040870c40b01c1001804179c0b0584f0180402053702c070680301804021c0b01c10018901780871c807058100180e021c0b01c1038c041780870c40b01c5500c06011c0b01c168000601013702c0705806011f3021c0b01dff04006010087
  | 7, 1, 10 => 0x2c070e8060047e021c0b5ac101c40414808702c070581029804215c07058101ec0603808702d740581003c01021c0b01c160400601053702c160400612801021c0b05810010ee13408702c10018043b8cc021c0b01e040581001804702c07058060d80e021c3101c160400603845701c16040041340845dc0705a030187702000702c1604006010e9021d7e0601604006010577
  | 7, 1, 11 => 0x1c101a00601008001c0b01c160180e44408702c160400f01008369c660c407040060105e702deb0581001888021c070581003d7601008701c10018043e808001c07058060107700013702c160400f00408071c0b01c730180417808702c168204f01804021c0b05a0701804818087274070589c0107e021c0b01c160400681408702c160400f01009021c07058100b006010767
  | 7, 1, 12 => 0x2c07058101e84d021c0b01c1628c041f808702c07360100104d021c3102c070580303c047000160400f0380800180b01c100180483808702c160400601150021c0b01c1601a0d1f808702c070419e01804021c07830030180411408701c16040060120b021c07058060103c02000701c16040060120a021c3102c0700c0601001702c0705a0901804021c3102c16018041f8527
  | 7, 1, 13 => 0x2c070581001a13021d0001c3a3cc0601008702c078480301804021e1102c0705a1001804702c0700c0413408091c0b04006010ee17808746c07058100104d001c07040060105e02117702c072f81001804021c0b01c161852901008702c16040062ec08071c0b01c160187783c08702c077600301801021c0b01d6b00c0617408702c07058aa0180e021c18058101cc06010087
  | 7, 1, 14 => 0x1c1603c041f808001c0b0581003c0e22008702c160400612804021c0b01c160400629008701cec058100185d021c07058102d80411408702c160400601217021c0b01e1604006004087058102d00414808001c072f0100180411424702c078301001801021c0b058f10180414808769807058102a04d021c0b01c168540601008702c070580622c7e021e140c40b01c10018017
  | 7, 1, 15 => 0x2c161541037404021c07058041347e11408701c580400601045021e1801c160400601000702c070580318804021c0b0581003c040201c702c070580601148021c9d058102700414808702c07058104cc5d021c0b01c100187a17808701c160400629408001c0b01c1600c0673c08702c07058064b87e021c0b01c16040bf0041f702c3a0400600452021c0b01c5c04006004087
  | 7, 2, 0 => 0x1c160400e13408001c0b0581003c0e17408702c07058100121b021c0b058100180486808701c16040dd01045021d1b01c100180417800702c07058100197c021c0b01dc800c0601008702c0705a1901804021c161541003c0411408702c0700c0601090021c4e058100180411408702c070407f01008091c5f01c55040060100875f8181601001804021c3102c0705810019067
  | 7, 2, 1 => 0x8880b01c1604006885c161f0100180411408701c160400600445021c0b01c1623c041f808701c16041c409c08001c0b880160400601008701c16040060121f001c0b01c100111d17808717c070580301804021c0b01c1001a1e01024702c070581003dcf021da601c10018a817808702c070581087404021c0b0581028c0414808702c168701001804071c070591404006010087
  | 7, 2, 2 => 0x2c0741c100185d021c160406d0180411408702c078981001804021c0b01e250180417808701c160400640c08001c0b058100188b14808702c160180e1f808071c0b01c163cc0f01008702c63058100185d021c16040560180411408702c070581003d52021c0b890160400673c0875f8180581001801021c0b01c1600c0668c08702c070580601223021c1600c0601052020007
  | 7, 2, 3 => 0x2dce1541001809021c0b01c16041c113408702c070581001a28021c0b01c160400689c08702c0705810018db205c160400f0105202000701c10018bd11804021c0b01c5c0400601008702c07058990180e021c0b01c100199300424717c070581003c04021c0b01c100180463008701c060107e17845021c0b01c160180e2c40874600b01c1604006011c0b74c1613c06150087
  | 7, 2, 4 => 0x2c07724100044d021c07058100180420c00702c07058f301804215c0b01c16040064b40870c45001c1604006011c16040041345211408702c07058100196f021c0b01c160400640c57702c16040064b852021c0b01c16018048a808701c100180e17808001c0b01c16041c313408702c070581023d4e021c0b05a030400f03808702c070591f01832021c0b01c16040278a4087
  | 7, 2, 5 => 0x2c63058100182a021d2402c0700c060040870000b01c0303c0102180b040561a00601008702c07058060043c021c0b01c16040a617408702c55040060101c091c0b01c16040048b00870c40b01c0301801021cde01cbe0b00601008702c07040460104d021c0b01c101a00600408719807058108ac04021c0b01c5c1840601008702c074840301804021c0b49c16040041341c7
  | 7, 2, 6 => 0x2c0700c041345e021c0b01c10019c117808702c0700c0600477021c0b2441600c0601008701c1604006010ab001c0b2a416040060380875f8180581001804021c0b0581023c0414808701c167615601045021e2f01c160400601008702c07040060122e091c0b01c1600c0601076701c160400601045021c0b01c16040060122d701c163180601045021c0b058100184a124087
  | 7, 2, 7 => 0x2c16040b400452021c0b01c160400f01076702c0705a0301877021c0b01c162d0041f8087040060105e14845021c0b8c0160400603808701c161840601045021c0b01c160405d0c008702c070400601193091c0b01c1600c066f881702c4e05810018a5021c0b01c160400601408702c070400670c5e021c0b01c3a00c0603808702c070580301854021c0b18c160b006010087
  | 7, 2, 8 => 0x2c070407f0105e021c0b01c10018043e808702c070581003dbe205c0b058100180e8cc08702ca941c1001804021c07058d30180411408702c070581003c54021c0b01c103800600408702c070580f0047e021d0001c3a018041f808702c910581003c04021c0b0581003c0407024702c181540301804021c0b01c168c80601008702c070581001a31021c0b49c10018041781c7
  | 7, 2, 9 => 0x2c070581001a37021c07058100184a01000701c168d80601008441c3102c073c4060105e702c0705803018044e1c0b01c100180441408702c07058062ec7e021c0002c160400f03808602c071601001903021c0b01c168d4041f808702c07058060103c021c0705810018048d008701c1600c0601000071c3102c07058030185d702c070406801804021c18058100180e114087
  | 7, 2, 10 => 0x1c160400f01000071c0b05803018011480870c40b01c160400f175c0b8f01613c0601008702c070581001a3b021c0b01c16040068e808702c160400f03832021c0b01c16040068e408702c160400622008071c4e0583a0400601008702c071e01001804021c3102c0705810018907140073601001804021c3102c070581038c04701c160400601041429c0b01c16040068e0087
  | 7, 2, 11 => 0x5810019b414808001c0b01c160400661408702c070580f0107e021c0b01c164c0060381370c40b01c161cc06011c075ac1a00c0601008702c078f8060047e021c0b058102d00414808701cbc2301001804091c07058061747e02000702c0700cca01804021c0b0581003c040223d702c16041c41b427021c0b0587c0400609408702c070581003cc9021c0b01d6b00c04134087
  | 7, 2, 12 => 0xb0586101804071807470160400601008702c0705810038b0021c0b01c16040060053d702c070581001988021c073b0160400413408701c160400600400205c0b18c160400659c08702c07058030194e021c0b01c160400629408702c07900060105e021c87060160400603808701c16040068fc04001c0705810018bd03808702c160400f00452021d000e81001804148087
  | 7, 2, 13 => 0x2c070595601245021c0b01c160400f53808702c4c0580301804021c0b01c100180491008702c0790c1001804021c3102c1604006010ee702c16040062ec52021c3101c160400601117702c07058100384d021c0b01c100180e33008702c160400f0380804dc0b01c160406217408701c160400601242021c0b01c16040060388a702c070581090404021c0b01c1604006004837
  | 7, 2, 14 => 0x2c070581001903021dce154100180411408717c07058100185d021c0b01c160400609408702c07040060108e021e4701c160400601000702c070e81001809021c0705810018ab02000702c070400601246021c07068160400603808702c1600c0601052021c162307c0400601008701c162301001801021c0b724160400f03808702c07058f30185d021c0b01c16018041f8857
  | 7, 2, 15 => 0x2c0741c100104d021c0b0581003c0414808702c074d0030180e021c0b01c160400692c087058100180e02000561c3102c07058100187a702c63058100104d021c3102c0736010018047058100185d14808001e4a01c160400601008701cec040060105e021c160400603c0e02000701c16018041f80004dc0b01c1601804924087920070581001804021deb058100180e114087
  | 7, 3, 0 => 0x698070581038ca8021c0b01c160400601083702c91058aa01804021c3102c0700c0601024702c07058c60180420dc0b01c16040060113d702c0729c0301801021c0b01e4c0400601008702c07040060385e021c0b01c160414200408701c160400601000205c0b01d7300c0601008702c07058100198d021c0b01c5500c0603808701c160400619445021c0b01c104cc04178087
  | 7, 3, 1 => 0x1c1600c060113c021c5f01c16264060100871c807058060107e021c0b01c166680601008702c070581001804949c075ac101c40411408702c070581001804945c0b058109400414808702c0705810018ab001c0b01c1613c0601053702c1003c040385e021c3102c07058100111d702c07040060124f021c0b938160400601008701c16040060124d021c316980705810018a87
  | 7, 3, 2 => 0x1c161ec060107e021c3101c16018041f845702c0700c0603801021c0b01c970400f00408702c160180e1f852021c07058105d40402000702e560581001804021c180583a0400603808702c63040060105e021c0b01c160400695654701c180e80301804021c0b058100180414885701c162301001804021c0b94c160400603808701c160418b01804021c070581001804000417
  | 7, 3, 3 => 0x2c070405d1345e021c0b058100181101008702c91058100185d021c3101c160400603800702c070400601258021c070581003c044f008705810018041480004dc07040060040800171701c160400601057001c0b01c160400617476702c070400600522021c0b01c160400695c08702c0700c0601008449c0b01c3a0400629008702c166481003c04021c0b01c1600c0f038087
  | 7, 3, 4 => 0x2c07040a60105e021c0017c550400601008601c163c40601045021c0b01c1601a5e1f808701c160407b0194e021c070588c34c0601008702c0725c0301804021c0b01c16974061dc08797016040060125b021c0b01ca700c0601008701c16040060125a001c0b01c16019b41f808701c16040bf018ab001c0b058104580f03808702c070581001a59021c0b01c160400664cdf7
  | 7, 3, 5 => 0x2c070400698001021c0b05810019160101c701c160400617400071c3102c0705810019c370c40b01c1600c04135c0705810018040210a70c40b01c1604006705c0b74c1613c0601053702c070581097c04021c0b01ca70400f01008702c07058062207e021c72058100180414808701c3a0400600445021c0b01c101c40402041702c073c4067045e021c0705810018040016d7
  | 7, 3, 6 => 0x5f8180581028c04021c3102c070400611804701cbc0400601000091c0b524160400601008701c16040a301045021c0b01c160400699081702c07040040c05e021c3102c077241001801702c07058100180498dc160407b0180414808702c07058066f8b1205c070e8100189c00408702e620581001804021c0b058060d8041480870c4160400601052115c0b9841604006010087
  | 7, 3, 7 => 0x1c580400601008001c0b05810019b41480870c40b01c160407f011c0b01c10018010f008702c070581001996021c0b01c03018049a008702c160180444452021c07058100112802000746c0b01c0301801021e6705810018046a808702c0705a6601804021c0b01c160185d1f808702c0700c0603c01021c0b01c160426501008702c070581018967021c07058102d804020007
  | 7, 3, 8 => 0x2c180587301804021c0b2441000c0601008702c169ac1001804021c0b01c1600c0602408702e6a0581001804021c07058820180402000702c07058e003c04021c070581001804020e870c40b01c0301804179c0b058aa01804148087058550400f01008001c4e058100180402000701c160400622c45021c0b01ce00180400408701c169a41001804001c07058041347e020007
  | 7, 3, 9 => 0x1c160400600408001c0b01c5b0400601008714007058104cc04021c07058100192e11408702c07058030180414dc0705810018049bc08702c160400622052021c070588c0400601024702c160400f0126e021c0b01c580400601057702c0700c0664c01021c0b058109b4041480879b0070581001804021c0b01c161440601008701c16040dd01008001c0b01c03018011f8087
  | 7, 3, 10 => 0x2c070581003c09021c0b9cc160400601008702c079c81001804021c0b01c16040062ac08702c070581001a71021c1604056018040200075f80b0581003c0e021c0b01c16041cf1340870c40b01c1003c04179c0718c160b00601008702c160400f2a00e021c0b01c160400600441702c07058104a4bb021c5001c160400603808702e70058100180e021c161f01001804020007
  | 7, 3, 11 => 0x1c160408f01045021c5f01c16040060108a702c0741c10018a8021c0705810018049d400702c160400603808561c07059730409c01008702c5500c0601008071c0b01e740400601008702c160400617452021c0b01c160400600457702c07018011f808091c0b01c160400f01053702c07058f30104d021c07018041f85e02000702c07058034a404021c160406d01804020007
  | 7, 3, 12 => 0xc40b01d6b00c06011c0b01d6b00c0624008702c07040063b45e021c0705810019a102279702c07058109e004021c0b9dc160400603808702c070e8060103c021c7201c16040060101c7058100180e11408071c0b01c1600d54010087058100104d14808001c0b01cbe00c0601008702c073fc1001801021c5f01c1604004134087794180581001804021e7602c0705810018047
  | 7, 3, 13 => 0x2c160400601125021c0b01cbe0400f01008702c0700c0600427021c07058c60180402000702d740580303c04021c0b058030184a01008702c0705803018a4021c0b9ec160400601008702c07778030185d021c070581001a7a01000702c07040620105e021c0b040030180114808702c160400403830021c0b2a416018041f808702c070400673c5e021c0b01c160400659c767
  | 7, 3, 14 => 0x17c07040060105e021c0b01e7e0400601008702c070581001a7d021c3101cec0581001804702d7d0581001804021c00058100184a01000602c1600c0f01008071c0b058990180414808702c160420001804071c0002c0700c0113408602c16018042c452021c07059d85580402000702c070581001804105c0b01cf30180417808701c160400601008001c0b01e7c00c06010087
  | 7, 3, 15 => 0x1c160414b01804001c0b01c160400601057702d9d0581001804021c0b01c160400652808702c073c4060385e021c000581003c040001c602c0705a8101801021d0001c1001804488087040060105e14808001c07058610180402000702c160404a03c04021c0b01c1604004a0008702c070581003ca4021c07058100193c17408702c079fc1001804021c0b01c101a08f010087
  | 7, 4, 0 => 0x2c070581028d03021c07058106700402000702c070581001a82021c0b05810018db0381c702c07058100194c021c07058102fc0600400702c070e810018a5021c0b01c16040b60040870c40b01c1604006039c07058100180e2d408702cbc1f01001804091c0b01cbc0400600424702c070581038c0e021c0b04006004520202470c40b01c1604133011c0b01c1001801021717
  | 7, 4, 1 => 0x60160400603808001c0b4bc160400601008702c07058011347e021c0b244160400413408702c071601001801021e140c40b01c0301804701c1634c0601008001c0b01c16041be2c08170c40b0581003c04039c0b05810a100414808702c1647c1003c0e021c0b01c1604006088087a0c070581001804001c0b01c160400413476701c1600c0600445021dd30584f01804114087
  | 7, 4, 2 => 0x2c070581037401021c0b059d80400f03808702c0729c100185d021c0b01c16019671f808702c07058730180e021c0b01c16041be13481702c07040066f8cc205c0b0581001804a1408701c16040060100008dc0b01e0c00c0601008701c16040b401045021c0b058107e40f01008702c0717010018bb021c0b058550400f00408702c07058101504d021c0b1381604006004087
  | 7, 4, 3 => 0x2c070597b018040b5c0b0587c04006004087970160400603845021c3102c0741c1001804702c0741c1038c04021c0b01e860400600408702c07058032fc0407dc0b01c030189f00408702c3a00c0601052021c07058100180100024702c071700301804021c070581003c011140871983101c1604006039c3102c630581001804701c16018044f0b1021c1a2441604006010087
  | 7, 4, 4 => 0x2c16040063b80e021c07058100104d0001c702c1604006039cf021c0705810018bb11408702c160406d01801021c3102c07058101744d701c16040060380845dc07058062f4041f808702c0705a8101804021c0b01c1001804178767a24070581001a88021c0b01c16041bf010087198070581001804001c0001c1a00c0601008601c160400601287021c0b0581015806004087
  | 7, 4, 5 => 0x2c071601001804021c0b01c1604004a301f702c07058060107e229d7e0601600c0601008702c07a2c0301804021c0b01c10019be17881701c1600c0601045021c0b01c1647c061dc08702c07058042c07e021c0b01c100185417808701e8a0581001804021c07058102fc0601000702c07018011f85e021c0b244100180417808702c072f01001804091c0b01c5c0400f010087
  | 7, 4, 6 => 0x2c07360100180e021c0b01c162080601008702c070428d01804021c0b01c164c00653813702c07360104cc04021c0b058550400f01008702c4e0581001804021c0b058100044d14808702c0700c067045e021c0b01c102704601008701c160409b0100845dc0b01c160104d1f808702c07018043307e021c3102c070581029804702c07058e00185d021c0b01c160d8040201f7
  | 7, 4, 7 => 0x2c07154060103c021c0b01c16318060040870c40b01c100185d179c070588c040064b808702c160184a0d804021d7e060160400f0100870000b0584f0180414d807058100180400024701c160400f01045021c0b01d34018040f008702c0700dc401801021c0b058100196714808701c1a058060107e021c0b01c16040064d808701c161681001804001c0b0584f01804070137
  | 7, 4, 8 => 0x738550400601008001c0b059300180414813702c07058100391d021c0b01c160414e13408702c160405601804021c3102c070581001030702c07059d855801021c0b01c100180107024702c161f01001804021c0b01c160400600408702c070400f7045e021c0b01c030180e02024702c07a381001801021d1b01c160400603800701c100180417800071c0b01cbc34c06010247
  | 7, 4, 9 => 0x1c160400619408001c0b01c1604006a4008702c16040042c052021c0b01c030180454408701c160400601045215c0b040060045e14808702c070586101801021c0002c1600c0f03808602c070581001804a3dc0b01c060107e17808705810018bd01052021c0b01c1680c0f1dc0877ac160400603808001c0b058101b40601008702c071a00301804021c0b01c1604006174537
  | 7, 4, 10 => 0x808070582c01804021c0b01c16018046080870c40b0581003c0e021c0b01c1603c040f008702c160400413452021c0b01c101a00f01008702c100180433052021c0b3041613c0601008702c070581001867021c0b05810018041488a702c07018040043c021c6601c160400600408701c160180e1f845021c0b01c1604129174087400070e810018a5021c0b01c1625006010087
  | 7, 4, 11 => 0x2c075ac101c404105c075ac101c40402000702c0705806038ce021c0b058032d004148087068160400601052021c0b01cbe0400617408702c07040065385e021c0b01c1604006a5008702c070417b01804091c07058060107ea4c0876980741c10018a8021c0b01c1800c0600408701c160400601000a49c0b0587c34c0601008702c07058d301801021c0b01c16a4406410087
  | 7, 4, 12 => 0x2d3400c0601052021c0b058100184a1740872740b01c0301801021c0b01dde0400670c08702c0705a9801804021c3101c16018041f800702c07058101180407de9701c160400601008702c0705803018a5021c0705810019a12a0087a58070582c01804021c0b01c162fc360101f702c160400f03877021c07a54160400601008701c161c00601045021c0b01c1631806010087
  | 7, 4, 13 => 0x2c070581001804571c0b01c1000c0602408702e9b0581001804071c0002c070407f01024602c07a681001801021c07058100183601000702c07058030384d021c0b01c1604006a6408749cec0581001804071c0b0581003c5d0201c702c100180417852021c07058100113c2c008702c070586101804021c0b154030180414808702c07058030f404021c0b5d0160400f174087
  | 7, 4, 14 => 0xc40b01c1604062011c0b7ac16040b603808702c0705810019e0021c0b49c16040060381c70c40b01c160400673ddcb02c160400603808701c160183601045021c16040060100e0001c702c070580371027021c160400603852114087198070581001804021c07058100113c13408701c10018044f0cc021c07058100180400162702c070581003ca5021e9c01c1604006010087
  | 7, 4, 15 => 0x2c07058061dc0850dc0b00c060100114808701c160180444445021c0b01c1601804a7c0870c40b01c163cc06011c0b01c16040061e4087378070582c01801021c0b01c5c0780601008702e9e0581001804021c0b01c1600c0640c08702c18058100180e021c07058f10180402000702c07040061180e021c0b01c16a740601008702c07058d301804021c07060161cc06010087
  | 7, 5, 0 => 0x1c162a80601045021c0b01c030180e17808702dce1541037404021c07058030180400081701c160407d01045021c0b01c16040062948570c45f01c1604006011c0b01c100180902024702c1600c0f01052021c0b0587c0400601024702c07058100180454dc0705810019b411408702c07058101fc0e021c0b01cbe0b006010087140070581001854021c070e81001801020007
  | 7, 5, 1 => 0x1c16040a301008001c0b01c16040bf1741f701c160400601221001c0b01c5c0400617408702c07058030180420dc0018c160b00601008601c10018044f05e021c16040750180402000702c0704006a845e021c0705810a800601000702dfe04006011b2021c0b01c160400f40c0870c4160400601052001c0b01c030180111c08702c0729c100104d021c0b13816040060e0087
  | 7, 5, 2 => 0x1c1600d8b01804021c0b304550400601008702c070400f0385e021c0b01c160182901008701c160400f01000205c0b01c16a900601008701c1a058101c404021c070407b1a00601008702ea30581001804021c07058100188811408702c160400f0101c04dc0002c160400f02408602dce1541001801021c0b7ac0700c0600408702c070598a01804021c0b01c16042a2010087
  | 7, 5, 3 => 0xaa4160400601008561cde01c160b00601008702c070581051027021c0b01c160400f01083702c07aa01001804021c070581001804a9c00702c070581028c0415dc07058100188b020007a980b01c1604006011c0b01c1604006a940870003102c0700c0600580b01c1000c0629008701c160400601255001c0b01c160400612408701c162300301804021c0b01c0301801134087
  | 7, 5, 4 => 0x1eae0e81001804021c0b0581001804ab408702c075ac101c401021c07ab0160400601000701c16040064b808001c0705810018040002d701c162301003c04021c0b01c1604006aac08702c07058e00104d021c0b01c16042aa0100875f818058100185d021c07058103900402000701c160400617445021c070583a04006010857058100180f01000071c5001c16018041f8087
  | 7, 5, 5 => 0x2c16040b46d052021c0b7ac16040060380870c40b01c1604006151c0b73855040060100870c40b01c100104d179c07040030180111408702c0705806012b1021c3102c07058060047e702c0705806012b0021c3102c910581001804701c160400601000249c0b01de200c0600408702c910581001890021c0b01c1001804abc08702c075ac030180e021c0b01c10018a4020247
  | 7, 5, 6 => 0x2c0725c0303c04021c073b0160400603808702c070581001865021c0b01c101a00617408702c07058100104d14dc0b01c03019be00408701c162640601045021c0002c0700c0624008601c16018042c445021c0b01c163ac0601008701c160408f01008001c0b01c16040060e008702c070581001ab2021c075a0160400601008702c07058100244d021c0b01cbe0400659c087
  | 7, 5, 7 => 0x2c071601028c04021c0b01c5c0400607408702c0705806012b5021c0b01c163c406004087140160400601052021c07040060044502024701c0301804020005c5c0b01c030180448808702c07058104cc0e021c0b01c16ad00601008702c1613c06012b3021c0b0581052c0f010087058100180e02000071c0b25c160400f03808702c07058061743c021c0b01ce001804178087
  | 7, 5, 8 => 0xadc070e81001804021c0b01c1638c041f808702c072f8100104d021c0b0581003c0402023705810018bd12804021dcb0c40b0581003c047274070581027001021c0b05803019b414808702c070581001ab6021c0b01c100180917808702c0700c060043c021c0b01c10018043a808702c160411603c04071c0b01c5500c0602408702c07058065380804dc0b01cbc00c06004087
  | 7, 5, 9 => 0x2c072f0100192e091c0b18c160400603808702c16040066f8ee205c0b01c1603c5d1f808701c1604006ae408001c3102c16040060045272a4160400601045021c0b284160400f01008702c07040060105e14dc0b01c160194f01008702c070184608004021eb801c16040060100870c40b01c16018041f9c0b058102d05d14808702c07058062407e021c0b01de200c06010087
  | 7, 5, 10 => 0x74c1613c0601008001c0b058100180e78c08702c070581001804aedc07058060115d02000702c07041290105e021c0b01c16040dd22c08702c160404a0104d021c0b01c16040a413408702c160400f6d052021c0b01d070400603808702c070599501804021c0b01c1604004ae808701c3a00c0601045021c0b01c1629c061dc08702c070581028c01021c0b058100180e0001c7
  | 7, 5, 11 => 0x2c0705abf01804021c0b01c1604004af808701c16040b401008001c0b01c163c40601008702c1604006012bd021c3102c07058100194e71983101c16018041f9c070e8030189c01008702c0705803018ab021c0b01cd80400615008702c3a1541003c04021c0b01c030180102408702c1604006012bc021c0b1383a040060100873080b058100180e021c070580301801020007
  | 7, 5, 12 => 0x2c07040062905e021c07058100044d11408702c16018043b87e021c0b3c4060105e14808702c070581003cab021c07058060107e02117702c161f0100192e021c0b01c16040a603808702c070582f0180e021c0b01c3a0400600408701c160400f00408001c0b01c1604004b0408702c1600c0617452021c0b058030180f03808702c07b001001804021c0001c16040062ac006
  | 7, 5, 13 => 0x2c070595755804021c07058100196711408702ec40581003c04021c0b01cf50400601008702c070581001a0d021c0b058101d40601008702c07040f401804021c07058102fcbd0101f70c40b0581001804149c0b058100189014808702d740400f0105e021c0b0581038c0414808702c070581001ac3021c0b040061280417808702c070580655404021c0b01c1604006b08087
  | 7, 5, 14 => 0x2c07018040f008091c0b01cd8018041f808702c070581023c01021c0b01c1600c0601041702c07170100104d021c07058030180402000702c070581001ac6021c0b5d00700c0600408702c070581003830021c0b01c1601ac51dc08702c075ec0301801021c07058100185d00081746c0b0581003c0e021c0b0400f0105e0201c701c16040062ec08001c0b0581003c5d148087
  | 7, 5, 15 => 0x198310581001804149c0b01c16b300601008702c0700c0600408071c0b01ecb0400601008702c07058100188b021c07059300180411413702c0704006006ca021c0b058730180414808702c160405623c04021c0b01c16b24060100870c5dc01c1604006011c0b01c10b200601008701c16b1c1001804001c0b01c160187a1f808702c0700c0601009021c0b01c1604006174837
  | 7, 6, 0 => 0x2c070581003c04105c070581003c0402000769807058062a07e021c0705810010b011408702c070581001804b39c0b01c1600c0601057702c161541001804229c070588c040061740872b40705810018ac021c07040060045e11408702c073e41001804021d1b01c16018041f8007b34070581001804021c0b0581003c0e1f808702c0700c06004a4021c0b01c1666006010087
  | 7, 6, 1 => 0xa580705810018a8021c0b058100b8060100875f818058100104d021c0b0581003c0e21808702c070581002801021c07058100104d11408701c100180433045021c1604006010520211770c40705810018044f1c16190100180402000701c160400601045229c0b01c16040064b808702c070597b0180404dc3102c07058030180e702c07040061fc04091c0b01c160111d1f8087
  | 7, 6, 2 => 0x2dd30584f01801021c074d0030180411408702c0705ad201804021c0b058100187a14808702cd80400601052021c07058060387e02000702c0705a031dc4d021c07058100180421400772c0bb441604006011c0b01d301a00601013702c1604006012d0021c3102c070581003c0e702c07041c11345e021c0bb3c550400601008702c070581003c0415dc0b01c102fc041781f7
  | 7, 6, 3 => 0x60160402c0180e021c07154030180411408702c0705ad801804021c0b01c16018362ac08702c070581001804b5dc0b01cd200c060100870000b01c101c40410585001c160400601053702c0705806b5ad5021c0b058100180e0201c70c40b01ca704006011c0b01c1634c064b808702c0700c06010a4021c0b01c10b5004b4c08702c0705806011e404dd001383a04006010087
  | 7, 6, 4 => 0x69816040062a052021c0b01c1600cb601008702c07b641001804021c0b01cbc00c0601024702c07058041343c021c0b01c16040b400408702c030180414808091c00060161cc0601008602c07040680104d021c0b0581003c0402162702c0700c06010085c5c0b058100180f0240875f818040060105e021d1b058100180414800702c0705810018b2021c07040060105e114087
  | 7, 6, 5 => 0x2000b01cbc04006011c0b01e030187717808702c07058067047e021c0b01c5800c0601008701c550400601000091ea9060160400601008702c07058101880e021c0b01c16040b809c087400070e81001801021c070581001804b6c08702c070581001804b69c16040060113c3b808702ca9058100180420dc7201c160400601081701c1600cbf01804001c0b058100111d148087
  | 7, 6, 6 => 0x2c070581001804031c0b01c1600cdd01008702c0705810018045e9c0b01c060103c44408701c16040bf03c04001c0700c060100111408702c0705add01804021c16018041f85211408702c072f01003c04091c0b01c163cc0603808702c161540303c04021c0b01c160400eb7008702c4e0580301804021c0b01c1001a3117808702c070580670c7e021c0b01c3304006010087
  | 7, 6, 7 => 0x2c07018040f05e021c070581001804a30007058100180e14808001c0b01c160180457408702c071601003c04021c0b0585c040060101c702c07018460107e021c0b01c1604006b7c08702c070581001980021c0705803018040002470c40b01c1638006011c070580303c0411408702c0705ade01804021c5f01c160400603808702d27058060107e071c0b01dc9018011f8087
  | 7, 6, 8 => 0x2c070581001ae4021c0b01c161fc041f808702ee30581001804021c0b0585600c0601008702c07058102944d021c0b01c160180459808702c0705ae201804021c0002c1003c0e17808602c4e0581003c04021c0b0587c00c0601008702c070580301801021c0b74c1613c0601008701c160183601008001c0bb84160400601008702c07b801001804021c0b18c1604062010087
  | 7, 6, 9 => 0x400070e81001804021c0705810019b402000702d6b2440301804021c0b738550400622c08701c160180444408001c3102c070581001809702c070581001981021c0b01c1604006b9808701c160400f01000091c0b01c16040b401008702c1600c6d01804021c0b01c168200601013702c0704006012e5021c0b01c1001a38178087200070581001804001c070400601001000247
  | 7, 6, 10 => 0x1c16019560100004dc0b01c0f0107e17808702c160400670c52021c0b058101b40f01008702c1600c0413452021c0b05810019c114808702c4e0581001804215c0b040b40105e14808702c07058aa01804105c07058aa0180402000702e5c058100180e021c0b058101580f01008702c0704006012e7021c0b01c16041f909c08702c161f01003c04021c0b01c160400f004087
  | 7, 6, 11 => 0x2c100184601052021c0b01c16ba80601008702c07058f329804021c0b724100180114808701c160400603800369c07058100188802000702c0705810018bb021c0b05810010300201c702c07040062945e021c0bba416040060100870c40b01c1604129011c0b01c160410313408702c075ec0301804091c0b01c1601804ba008702c07058060d804001c0b01c1601804164087
  | 7, 6, 12 => 0xc40b01cbe04006011c0b01c100384d17808701c160400413400205c0b01c160400638808702c07058104cc54021c0b01d6b018040f008702c91058100180e021c0b058100180e07024702c070581001aec021c0b01c9100c0601008702c0700c060101c091c0b01c1600c0601008702c070581001801215c0b01e8e00c0601008702c07bac1001804021c0b01c1604006038767
  | 7, 6, 13 => 0xc40b01c1604006291c0bbb4160400601008702c6305810018041d9c0705810018042a083702c07058c603c04021c0b00c060105e14808702c078f81001801021c07058100180100013702c07058100185d105c0b01c107102717808702c07058100104d20dc07058100185d02000702c16041c403c0e021c0b01c10018010216d702c160407f01052021c0b01c16184062ec087
  | 7, 6, 14 => 0x2c070581000495021c0b01c160400617457702c070581001804035c070588c0400413408702c07a441001801021c0b058640400601008701c160400611804001c0b01ca7040061dc087198070580301804021c0bbbc16040060100870c40b5d0160400f011cde02c0700c0600408702c070400640c5e021c07058bf018360100070c40b058100184a011c070582c01804bb8087
  | 7, 6, 15 => 0x2c07360100180414dc0b058100180e0223d702c16042f101804021c07040060105e00081701cec058060107e021c0b01c160425001008702c18058030180e021c07058100180e0001c702c1003c0417852021c0b01c161840f01008701c1000c0600408001c0b01c16bc00601008702c07058103280407dc3102c160400f0101c702ca90581065c04021c0b0589604006010087
  | 7, 7, 0 => 0x2c0700c0600452021c07348160409c01008702c07058060387e021c07058990180402000702c070586e01804021c0b01c164cc041f808702c07040060105e20dc0b01c1604006012f3702c070581001804215c0b05810010ee5e408701c4e0e81001804021c0002c073800600408601c16018042c408001c6601c160400f0100871c8070581001801021c0b01ef200c06010087
  | 7, 7, 1 => 0x21c0705810018a8021cad01c3a04006004087058101ec5601804021c0b0580f0100e1f808701c8c040060105e021c07040060040800024701c16040060100004dc0b058101b40409c08701c160407b01801021ea905810018040001c701c1604006010082ddc0b060160400f03808702c07058060d801021c3101c160400600445702c0705af401804021c0b01c1634c0f010087
  | 7, 7, 2 => 0x2c0741c060107e021c0b01c1604006bdc08702c072f0100185d091c0b01c030180111408702c0705806012f6021c9d02c160400f03808702c63058060107e021c0b01c16bd4061dc0870c40b01c5c04006011c0b3045500c06010087060161601001804021c0b01c161c00601008702c070580600511021c0b35c160400600408702d6b00c0601052021c3102c07058108ac047
  | 7, 7, 3 => 0x2c070585d1347e021c0b01c58040061740871983101c160422b011c0b01c030189c00408702c070580f0a404021c070e803018040200071c8070581001804021c0b5d0160400f1e80873b0160400601052021c07058030185d11408702c070581001804be1c07058102fc061740072a4160400601008001c0b01c1000c0601041702c07058102d85d021c0b01c162a806004087
  | 7, 7, 4 => 0x2c16041b413452021c0b01c16018360100870c4070581001804115c07058100189011408701c16040e301045021c0b058100180e14808702c0700c0413668021c0b01c1604006012fa7be4070581001804001c0b058550400f17408702c160413301052021c0b138160400617408702c070400600400091c073c4060105e11408701c160400601000261c0705803018040002d7
  | 7, 7, 5 => 0xc40b01c10019c1179cad01c3a0400601008701c160400617400091c070581003c5d11408701c1604006bfefe021cde01c160b00f01008702c070581001afd021c0b01c1604004bf008701c160407b01804021c0b01c680180402013702c07724e001801021c315f8180581001804702c07058103745d021c0002c160400e0c00860c62f01c1604006011c0b01c1604006bec087
  | 7, 7, 6 => 0x2c0705810019b4021c3102c0705a0301877702c16040560185d021c070581001801000df702c070580601111021c0b35c1604006010087c08070581001804001c0b0587c0400617408701c16040062f4ab021c0b0581001b0114808701c160400601300021c0b01c160180445408702deb058030180e021c0b7385500c0601008702c0700c0655801021c0b01c16298041f8087
  | 7, 7, 7 => 0x2c180581001809021c0b01c1604006c1408702d070400601052021c0b01c160400697808702dce1541003c04021c0b01c162a80601008702c070185d1f85e021c07058100044d02000701ce10581001804001c0b01c16018b102081702c070580601304021c0b058101b40617408702c070580301865021d7e060161cc0601008701c160400601303021c070587301804114087
  | 7, 7, 8 => 0x2c160404001801021c3102c070406801804701c120581001804021c0b01c16264dd01008702c070581001b06021c0b040066d05e14808702c07058109b404021c0b01d9200c0601008702c0704071011d5021c07058100196702000702c075e01001804021c0b01c16010301f808702c07058102e047021c0b01c16040ab13408702deb0581003c0e021c0b01c1604006354087
  | 7, 7, 9 => 0x2c070589901801021c0b49c16041290101c702c0705806004b1021c1604006010ee11408701c160400601309021c000c40b0581003c0e602c070581003c65021c0b058101744d14808702c070581001b08021c0b01d6b00c7101008701c16040064f00e021c0b01c1604006c1c08701c160400645804001c0b01c16078060100870c40b01c16018040f1c0b01c1604006220087
  | 7, 7, 10 => 0x2c0705806c307e021c0b01c160400617408701c160400601000c2dc7201c16040bf01804701c100180117808001c0b058102980414808702c07058c60185d021c0b01c1001804c2808702c0705810188041d9c07040060105e9bc08702c0700c0600504021c0b4ac0700c0600408701c160418301804021c0b7b01613c0601008701c164c0060100004dc0b0581003c04220087
  | 7, 7, 11 => 0x1c160400601000229c0b74c160180427808701c16040061e845021c3102c16040b401052702c07058060130e021c073601001804114087c34070581001804021c0b01c1680c0641008702c07040460100807dc0b058101580601013702c07040062ac5e021c0b1541000c0f01008701c16040042c008001c070581001804000df702c07059d85585d021c500581013c06010087
  | 7, 7, 12 => 0x2c070400301801021c0b058100103014808701c030180411408091c0704006012751780070c40b01c1604006295c0b0581001b0f03808702c100185d17852021c0b01c161840617408702c100180f0385e021c07040030180400024702c07058100104d105c3102c070580f0107e701c160400413408001c0704006010cc02000702c0729c100180e021c073b016040060101c7
  | 7, 7, 13 => 0x2c160400f6f80e021c0b01c1601804c5008702f130580601312021c0b01c160400413457702c07058100180e3f5c0bc44160400601008702c0700ed401804021c07058100111d11408702c1604006c4052021c6601c160400617408702c160409c12804021c0b058101000601008702ca90581001801021c7201c160400601024701c1a0581001804105c0b0400612846010087
  | 7, 7, 14 => 0x2d2b058100180e021c3102c070581071027702c0700c0601317021c074d0030180402000702c07058100182a021c0b01c162809f01008702c070589901804021c9d01c1600c9c01008702c160400601316021c1901c160400601008702f151541001804021c3102c07058100384d702c07058d30185d021c0b01c16018042c408702c070e80301801021c0b1541003c04020247
  | 7, 7, 15 => 0x2c070580328c04021c0b01c163800603808702c7c0400601008091c0b01c100180102024702c07058620107e021c0b01c100180417841702c070580673c7e021c07040060105e02000702ea90581001804071c0b01c5a0400600408701c5500c0601008001c073c8160400601008702c070581001b19021c3102c1600c0601052702c0705810c6004021c0b01c163c40f010087
  | 7, 8, 0 => 0x2c07040065305e021c0b2a416318060100870c40b01c100180e179c0b01c1600c0622c08717c07058060107e021c0b01dc90400629008702c0729c0601077021c3102c160400f01052702c07040060105e15dc0b01c160428401008701c100187101000091c0b01c16788061dc08702cbc0581003c0e021c0b01c032e00600408702c070e81003c01021c3102c0705810019037
  | 7, 8, 1 => 0x2c07058100180e14dc0b01cbc040041342470000b01c060043c02180b01c3a00c0601008701c1600c0f01008001c0b49c0700c0600408702c07058104cc0414dc0b01c102fc460101f701c16040069545d001c0700c060100102000702c070581038c0420dc16018041f85202000702c070587301903021c0b01ca000c0600408702d271701001804071c0b2a41604006010087
  | 7, 8, 2 => 0x2c160400f03808369c0705810019c31140870c4070588c04006011c07058030104d114087378070582c0185d021c0705810019c111408702c070581003c8b021c0b0581003c04c6c08702c07058102c008205c0b0581001b1a14808702c07058030192e021c0b058100182801008701c16040bf0104d001c0b0581003c0e02408702c07058100181d021c073b01604129010087
  | 7, 8, 3 => 0x49c160400601045071c0b0581001804c7008701dc90400600445021c0b058101880414808702c0700cb801804021c0705810018bd00408702c164c0560180404dc0b138160400413408702c160400673c52021c0705810018c402000702c070400633008205c0b01c164c00600413702c07058104a40e021c0b058030b80601008702c07160100104d021c0002c9100c06010086
  | 7, 8, 4 => 0x2c070581001801229c0b738550400617408702c072f8100180e021c0b01d6b2a87101008702c163cc0601052021c0b01c1600c8f01008701c160400413400091c0b01c16040063d808702c0705810004b0021c0b3fc160400f038087c7c0b0581003c0e021c0b01c160400f4b808701c100184601045021c0b1541001804c7808702c070581037404229c070581001804c75177
  | 7, 8, 5 => 0x2c070581001b20021c0700c060105e11408702c07058060107e1d9c0b058101580413408702dec0581003c04021c0b058030180e0201c701c102fc060105e001c5f058100180414808702c161f0100104d021c0b01c160400113408702c070400633001021c0b01d3000c0600408702c07040b60105e021c0b01c100184601408702c0700c06012ca021c07058101fc04114087
  | 7, 8, 6 => 0x2c0705810018f7021c0b138100180417808702c070581001b23021c0b01c16018541f808702c0734c0601008091c0b01c041347e17808702d740581003c0e021c00058100180e0001c602c16040061280e021c0b01c1604006c8808702da90581003c04021c07068160400600408702c0705810c8404021c0b058101b40413408702c91058060107e021c0b01c160400659c087
  | 7, 8, 7 => 0x2c074d00301801021c0b01c164c00601013701c163200601008001c07040060105e00024702c07c980301804021c070581001804c9408701c1003c0417845021c001383a0400601008602c07040dd0105e021c0b0581003c0e0201c702c632f81001804021c07058100193102000702c07040060ec04021c0b01c16019be1f881701c160400601324001c0b1541003c04178087
  | 7, 8, 8 => 0x1c16040062a32a021c0b01c030180102081702c07059560100861dc0b040560180417808701c160432901804021c0b01c1600c060100c702c0705810ca004021c0b1f0100180417808702c07040060045e021c0b0581001b2714808702c071540301801021c0b738552640601008721c180581001804021c0705810018bd01008702c075ac101c45d021c0002c0301801148086
  | 7, 8, 9 => 0x2c07058032d004021c07068160400601008701d6b00c0601045021c0b01c1012c0600408702c1604006010521d9c073b05c040060100870c40b05810019b4149c070584f0180400013702c0704006010cc021c0b01c10018010232b76980705810018a820dc0b01c16040060108a702c07058c60104d021c0b0406d0180417808701c16018041f800071c3102c07058061747e7
  | 7, 8, 10 => 0x1c103ec0601008001c6601c160400413408701dcc04006010085c5c0b01c163c40617408701c16040061dc00205c0b05810019be14881702c070580303c01021c0b74c1613c0f010087400070e80301804021c0b01c10018049d72b702c07058102fc0e07dc0b058100185414808702c07170100180e021c0b040041345e14808702c07058610104d021c0b058060047e148087
  | 7, 8, 11 => 0x2c07cc01001804021c0b01c100180417808702c070581001b2f021c0b01c1634c0413408702c071540301804021c070581001804cb808702c0705a030191a021c3102c0705810018ab702c070400301865021c0b01cc60180417808702c070581001804cb5c0b058102d80403808702c074d00301804021c3101c160400600400702c0705810cb004021c0b05810019b4c6c087
  | 7, 8, 12 => 0x5f818058100180e021c1604006010520001c701c160400603845021c3102c16040061745270c40b058100180f039f3201c160400601008701c160413301045021d0001c3a0400f01008702c0705803018bb021c0b01c10018010202d702c18058100384d021c9d01c160409c1740870c73101c1604006011c0b01c160194e1f808702c07761560105e021c0b01c16040060d0087
  | 7, 8, 13 => 0x19807040060105e021c0b01c03018012b008702c070581003cbb021c070581001804a4c08702c1604006004dc021c160400f0100e11408702c180581001903021c0b304160d40601008702c070581028c5d021c0b05810018090201c701c160407b23c04021c0b01f340400601008701c1604333010082b9c0b01c030180102000702c07184060105e021cde01c160b00659c087
  | 7, 8, 14 => 0xcd4070581001804021c0b060100180e17808701cf10180417808001c63058100180411408702c070580303c04021c0b01cd30180417808702ce10581003c04021d0001c3a0400601085701c16040066f93c205e1402c079a41001804701c16040bf010002b9c070581026c0411408702c0700c0601001021c0b01c030180402041702c16018041f852021c07058030185d020007
  | 7, 8, 15 => 0x2c160400653852021e1402c070400600408702c07058c501804021c0b01c160180e0f008702c0705810018c4021c0b01c101a00603808701c160400f17408001c0b15410018040208a701d070400601045021c0b01e9100c060040870c4070581001804001c0b01c160400624041701c160400624008001c07058100180466c08701c16040e301008001c0b058104a4040201c7
  | 7, 9, 0 => 0x2c07058990188b021c07058103280601000702c16cdc1001804021c070588c0407f01008702c07040060042407dc0b890160400f01008701c161cc0601008001c0b01c160400f0100d702c070580301804215da601c1604006cd808702c073c40301804021c07058100180400143702c91058101c404021c0b01c160400606c08701c160405d13445021cde01c160b004134087
  | 7, 9, 1 => 0x2c070581001b3b021c0705810018041173a7140070581001801021c0b73855040060108a702c072f81018804021c0b01c160408f17408701c1600c060100004dc0b05810018e601008702c0700c06010ac021c0705b390400601008702c070581001906021c07ce0160400601008702c07ab80301804021c07058102980411408701c16018044f07e021c0b0581001804370087
  | 7, 9, 2 => 0x2c070581001931021c0b01c16cf006010087378070b0060105e021c0b058101581501008705810018043b808001c0705a360b00601008702c161541001030021c0b01c1603c0e1f808702c07058101b427021c0b01c160840601008702c070581003c04215c0b7ac160400e13408702c0705ad20185d021c0b01c161cc0601057702c16040b403852021c0b7385504004134087
  | 7, 9, 3 => 0x1cd80400601008001cde02c160400f0380871c8070580301804021c0b01c1604006d0008701c16040060133f021c0b01ca7018041f808702c07058102d1b4021c070581001804424087cf8070581001804021c0b01c163200601008701c16040040c045021c070581003c0400013702c0700c060133d021c0b01c160406513408702c0713c0301801021c07040061745e114087
  | 7, 9, 4 => 0x1c16d081001804021c16040060113c14808701c16040060106f021c07058100180400117702c074d00301865021c070587b00c0601008702c07d041001804021c3101c1600c0601045702c07040ca1c404021c0b058030180e14808702deb040060385e021c0b058560180402013702c160400643852021c3102c07058102d804702c07058c6018a8021c07058100187a020007
  | 7, 9, 5 => 0x2c160400601346021c3102c161541003c04702c07040061945e021c3102c4e0581001804702c07058100185414dc7201c160400f01008702c5c0400601008071c0b3040700c0600408702c16d141003c04021c5001c16040060100870c40b01c160104d1f9c0700c060100800024701f440581001804021c3102c071601001804702c070581001b43021c075ac1a04071010087
  | 7, 9, 6 => 0x2c073c4060045e021c07058101ec0f01008701c160400603800205c0b01c1603c3601008702c0705803019b4021c3101c160400f01045701c1604006d2445021c0b0581003c0e1480870c40b01c16040dd011c0b058100180e07013702c071f01001804091c0b74c1613c0617408701c160434801347021c0002c0700c0602408601c160400447408001c0001c1601836010006
  | 7, 9, 7 => 0x2c0705810298a5021c0b0587c04026010087400070e8100185d021c3102c160405601804702c07040064b808091c0b1401613c0601008702c0705810019f4021c0b01c160400603883702c072f810018041d9c3102c161f0100180470c40b01c1604006005c0b01c581cc0601008702c070581038c01021c0b01c103ec0601008702c160400643c52021c0b01c16040b4174087
  | 7, 9, 8 => 0x2c070e8100044d021c070588c0400603808702c07058060247e021c0b0581003c0e11408701c160415701804001c0b01c0301804000247d2c07058060134a021c3102c07018041f85e702c070580301888021c0b01c160400f6d008721c070581001886021c3102c160406d01804702c07058f10104d021c0b01c1603c0444408702ca70400601052021c0b01c1601a7a010137
  | 7, 9, 9 => 0x2c070581003c88021c0b30416040060380870c40b058100104d149c07048160400f01008701c160406201045021c0705810019cf11408702c07058060107e14dc660c4070581001801702c16040063b808205c0b0581003cdb03808701c160400601000449c0b01c161cc0600408702c0705810270ab021c0b7380700c0600408702c07058aa03c04021c0b01c10018462ac087
  | 7, 9, 10 => 0x1c160e81029804021c3102c07058c601804701c16040060040845dc0b01c16318e301008702c073c4060105e021c0b01f4e0400601008702c070581001804d35c0002c0700c0629008602c07059290107e021c07058f30180411408717c161541001804021c0b01c1604006d3008702c07058030185d021c0b01d07040060108371a80b01c1604006011c07058104580f010007
  | 7, 9, 11 => 0x1c1604006d4404021c31a5c070581001804702c1604006010db071c0b01c160400622c8a702c078f80601111021c0b01c16040060135070c40b01c1676156011c3102c070581001804701c1604006010b5021c0705810019c302000702c070581001890021c0b05810018ee004087d3c070581001804021c07058030104d02000702c163800601052021c0705810019c1020007
  | 7, 9, 12 => 0x1c100184601008001c0bd50160400601008702c07058100dc01021c0b7f8030180414808721c0b0581003c0e021c0b01c032fc0600408702c0700c0601065021d2705810018040001c701dc90400600408001c0b01cbe018041f8087274070409c0105e021c0b01c552640601008702c070581003c5d021c0b01f530400601008702c070581022c4d021c0b05b5204006038087
  | 7, 9, 13 => 0x2c160184a0107e021c0b01c164c08f01013702c07058062907e021c07058101fc0402000702c07040a30105e021c31a70070581001804702c07058104b84d021c0b01c161cc0601008702c073601001801021c0b0581001809148087064070580301804021f5801c160400601008702c0705b5701804021c3102c10018041785270c40b01c1618406011c0b01c16d5806d54087
  | 7, 9, 14 => 0x2c1603c041f808071c3102c07058d301804702c160435a01804021d1b01c160400600400702c07058100185d215c0700c060105e02000702c072840301804021c0b8f016040060101c702c16040060105214ddcb0c40b058100180e702c070581001b59021c0b01c1000c0f00408702c0700c060100808dc0b5d01603c041f80870000700c06004450218660c40705810018047
  | 7, 9, 15 => 0x1c16040060100845dc16040060105282808702c160412901052021c0b01c16040060111e702c070589903c04021c0bd74160400601008702c07058100051d021c0b01c100188b17808702c070580f010b1021c070581001804d7000701c160400687804001c0b01c16040060107470c40b0601604006039c0b01ec90180417808702c070581001804d6dc0b01c0301801020247
  | 7, 10, 0 => 0x3080b49c1604006011c0b01c030187100408702c07040064b85e021c0b058100384d0201c702c070400f00408091c07058060121f1f800701c1604006010451d9c070400f0105e02000702c070400611804001c8002c070400600408701c16040061740004dc0b01c1001804d7c08702c1604006010ee021c0b01c1600cc001008700007040060040009180b01c160435e010087
  | 7, 10, 1 => 0x2c070581001b61021c0b01cd80400601008702c168540601052021c0b01c16040060fc08701c16040066f845205c0b484160400f01008702c070581001804d81c07058100185411408701c100104d17845021c0b01c161440603808702c07058100dc04021c0b2f8100180414808701c16018011f845021c91058100180411408702ca90580301804021c0b01c10018a470c087
  | 7, 10, 2 => 0x46c070581001804001c0b0581003c041e808702c07058bf0107e07deb706016040060100874000b01c0301801021c0b01c5a00c060100871c807058100185d021c0b01c5c018041f808702ca90581003c04021c0b05810018a414808701c160433327004021c0b01c160400601123702c0705810d885d021c0b01c5b0400603808702c07058f3018a5021c0b01c16040061e8087
  | 7, 10, 3 => 0x6980705810018a8021c07058102fc9c01000701c160400609c00205c0b01c1604004d8c08702c075ac0301804105c0b01c3a00c0f01008701c102fc0611804001c075ac030180402000702c16041ae0180e021da601c16318062a008702c0700c0601008091c3102c070581021004702c160406d01877021c1615410018040001c701c168d8060100004dc0b01c1023c04178087
  | 7, 10, 4 => 0x2c0705a2501804021c0b060580400601008702c0705b6701877021c0b01c1604006d9808702c07b60060105e021c07058101ec0617408702c072f0101fc04091c0b040060385e0201c702c07058060d85d021c3101c160400617445702e9b1541001804021c070581001804d940070c4de01c160b006011c0b01c160400447408702c070400601364021c0b0583a0400f038087
  | 7, 10, 5 => 0x2c07019c11f85e021c3102deb058100180e702d270581001801071c3102dce1541001804702c07058060136a04dc0705810da40601008702c070580301967021c1604006004521140875f818058060107e021c0b01c100180458008701c16018041f845021c0b01c160185d44408702c07da01001804021c0b01c1600c0113408702dd30584f0104d021c0b01dc204006004087
  | 7, 10, 6 => 0x2c0705810019b6021c0b4ac160400602408702c07db41001804021c0b01c16040064a808702c0705806010ce021c0b01c100186901008702c070581001b6c021d0001c3a0400413408702c160406101804071c0b01c1001804dac08702c07058100180e105c07058100180e02000702c070400611801021c0b01e1c0400601024702c07058aa0185d021c07058104cc04020007
  | 7, 10, 7 => 0x2c07058100192c021c0b01c55040060108a701c1600c062f404021c07058100194e11408702c16040bf0105207dc0b01c160400f59c0870581003c0403808001c0b170100180414808702c161f0101fc04021c0b01c160407f00408701dcc0e81001804021c3102c070581001865702c07058100186b021c7201c160400601013702f6f01c1604006011c0b01c16040060136e7
  | 7, 10, 8 => 0x2c070581001b72021c0b01c68018041f808718c160400601008001c0b01c16dc4060100876980b01c0301801021c07058101ec0601013702c07058102ec4d021c0b058100192d14808702c0705803010b0021c0b01c1003c3b01008702c070581001804dc1c0b01c030180117808702dd313c060105e021c0b01c06010cc16408702c07058100180e15dc0b49c160400f038087
  | 7, 10, 9 => 0xb01c101180407d80b01c03018010201f702c0705810019c3021c07058102f40f01008702c07058030104d021c0b01c030180433008702c0705810019c1021c0002c1603c0e1f808601d070400601008001c0b01c164c00f01013702c07dcc0301804021c0b01c102d00417808702c070580301804229c0002c160406d09c0860c40b01d6b04071011c0b01d6b04071240087
  | 7, 10, 10 => 0x2c070581003c04229c0b01c100184601008702c10019c117852021c0b01c1604006dd808701c16dd40601374021cad01c16040062a008701c160405d13408001c0b49c16040060101c702c077241001801021c070681600c0601008702c0700c4b01801021c0b058107e40f038087058100180414845021cde01c160180461008702c070400f0045e021de102c0705810019be7
  | 7, 10, 11 => 0x1c16040a601008001c0bdec160400601008702d270586101804071c0b01c160400610c08702c1680c061dc52021c0b01c10018bb17808702c07de81001801021c0b058b40107e14808702c0700c0601111021c0b01c1604006d9481702c164c01003c0e021c0b01c101a00653808702c070400f010cc021c070581027004de408702c07de01001804021e4702c0705810ddc047
  | 7, 10, 12 => 0x1c16040060050c021c0b058100180442c08701c16040bf0180e001c0b01c16040064c808702c075ac0301801021c0b01c160400664c8170c40b01c163c406011c0b01c16040b603808702c0700c06004080b5c0b01cbc0400603824702c07058990185d021c0b01c16018a51f808702c0700c060105e021c0b01c16018b117408701c1a0581003c04021c0b01f7c01804178087
  | 7, 10, 13 => 0x140070584f01804021c0b01c160400674408702c07160100180e021c0b4d0160400f0380870000b1f0100180409180b01d3400c0f01008701c100185d17808001c3102c070e81001801702c07058100104d215c0b058060103c14808702c0700c0601008cadc180e8550400601008701c1600c0603845021c0b040680180414808702c07058060137e021c0b01c16df406010087
  | 7, 10, 14 => 0x2c07058103740e021c073b0160400600408702c07058d31fc04021c0b01c16710271f808701c3a0400601380021c070581001804228b7702c161541003c0e021c0b01c1003c0417808702c4e058100180e021c0b01f7f00c0601008702c07058560180404dc07058100103002000702c071540303c04021c0b01f150400601024702c070580e1347e021c312740705810270047
  | 7, 10, 15 => 0x2c160400601135021c0b01c160413300408702c0705a4001804021c0b01c16019031f808702c160400601383071cad02c0700c0600408702c070581001b82021c3102c070581028c04702c075141001804021c07058100180e00024702c071701001804071c070581003c0e11408702c160400f03808205c0b01f8104006010087490070e81001804021c07058100104d000137
  | 7, 11, 0 => 0x2c160406d0180e021c0b01c0303c0400408702c07040060105e215c0b01f85018041f808702c1603c041f852021c0729c100180411408702c070e8030185d021c0b25c550400601008702c16040560180e021c0b01c2c00c060040870c4070580301804001c0b01f84040060100875f81604006010d4021c0b0587c0400603808702ca9058100185d021c160404f018040001c7
  | 7, 11, 1 => 0x1c16040060110c021c0b01c160400611008702c070588f0100804dc0b01c1601804e1808702c07058100188d021c0b01c162815601008702c070587328c04021c0b01d6b00c0601008702c160400629452021c07058062f43601008702c070180e1f85e021c07059301ec0601013701c16018041f800205c0b0581003c0e00408702c0705a360180404dc3102c07058100188b7
  | 7, 11, 2 => 0x2c07058360104d021c0b01d07040060040870c407058100104d115c0b058100384d14808702c0780ca701877021c0b05810128040201f702c160400603808249c3102c07058100192e702c630581001801021c07040060105e00013701c1604006e1c08001c0b01c165b8060100870c4070581003c04001c0b01c16018041f88371c807058100104d021c0002c160400f220086
  | 7, 11, 3 => 0x2c160400f03808001c0b01c160104d44408702c072f8100197c021c0b01c1604006e2c08702c07058c60180e021f8a02c070581001804702c4e0581029804021c0b01f8900c0601008774c500584f01804021c0b058107102714808701cec0581001804021c070588c018041f808702c070581001893021c07058101ec0413408702c160400601108021c0b01c16e20061dc087
  | 7, 11, 4 => 0x2c07058aa0104d021c0705810019cf02000702c070581001804e35c0706016040060105771c807040060105e021c0b01c16040064fc08701cec0586101804021c3102c070581023c04702c07058106d04d021c0b01c160407f01024702c070581009c08261c0b01c167615603808702c16e301001804021c0b01c160400603808702c160400640c52021c07058e001804114087
  | 7, 11, 5 => 0xc407040060105e115c0b058102d00f01008702c07170104a404021c0b040060385e14808702c07058610180e021f8e01c160400601008702c070582103c04021c16040060105200081702c070581001b01021c0b01c16040a60040870c40b058100180e071e1402c0700c0601008701c160400650045021c0b0581003c0403808701c160406201008001c0b74c0700c06004087
  | 7, 11, 6 => 0x19807058100180e021c0b18c160400601008702c07059300185d04dc0b0581001804148837e440704006012ca021c0b01c160408813408702c0733c1001804021c07058100180911408701c101ec060105e021c07068162a80601008701c163cc0601008001c07058100194101008702c070581026c04021c0b01c160400601390702c07018360105e021c0b0581001804e3c087
  | 7, 11, 7 => 0x140070580301804021c0b01c10019b417808702c070581000430021c0b01c16040b017408702c07058d30180e021c0b01c060111117808702c0741c1001804021c07058100180411453701c160400668400205c0b01f9300c0601008702c07058a201804021c0b01d073180601008702c0700c060102407dc0705810018bd17408702c071601701804021c0b01f9204006010087
  | 7, 11, 8 => 0x404070581001804001c0b058102fc4a0101f702c07040063545e021c0002c0729c061dc08602c070581001b97021f9602c070581001804701c16e541001804021c0b01c160405d13408701c160400413400c2dc0b01c10018cc17408701c160412901045021c0b01caa0180417808702c070400600794021c0b01c16040061748a7b3c180581001804021c162301001804148087
  | 7, 11, 9 => 0x2c073604f01804021c0b01c1000c01134087058100180496852001c0b058066d07e14808701cbe0400601045021c0b01c160bc0601008702c16040060139a021c3102c07058030180170c40b74c1613c06011c0b01c160b00659c08702c0705b9901804021c5001c160400f01008702c07e600301804021c0b01c10018881780870000700c06004080018070681604006174087
  | 7, 11, 10 => 0x1c16040061772e021c0b01c16010b113408701c160400629045021c0b01c06010cc2c408702c160404f03c0e021c07830100180111408702c0705810018db369c0b01d3400c0617408701c181601001804021c3102c07058102d004702c070581001848021c0b01c1643406010087e6c0b01c1604006011c0b01c16010b12c008702c0705a9101877021c0b01c163c406704087
  | 7, 11, 11 => 0x244160400601008001c160400f010450201c702c07058100f804021c0b01c10019c1c5c08701c160439e01804001c0705810018041d800702c07e741001804021c0b01c162640413408701c16040060139c021c0b01c100185d1780870c40b01c160400f005d740581003c041140870c50001c3a04006011c0b01c16264060108a7058100184a01045021c0b01c5500c06174087
  | 7, 11, 12 => 0xc40b01c16040062edc07058100197601008702c070581701804021c0705810019be00081702c0705b9f01804021c0b01c100044d02024702c07058062ac7e021c0b058101580605008701c160400615008001c07040041345e02000701ed10581001804001c0b3041600c0603808702c070581001b10021c07058060047e02000702c910581001804105cde01c160b006038087
  | 7, 11, 13 => 0x378630582c01804021c07058108400601000702dce154100180e021c0b01c1600c0f17408701e0c04006013a1021c0b01c06010b11780870c40b01c1604006389c3102c070580301804702c0700c060045d021c0b01c1600c0624008702c160185d1f852021c0b138163cc0601008702c070580338c04021c0b0580603c0e1f80870000b01c030180410580be800705810018047
  | 7, 11, 14 => 0x2c07058f301801021c0b01c3a00c0413408702c0704006c645e021c0b01cf103c0417808717c070581037404021c0b01c1604006e900870000b154100180422983101c160400617400702dbc1541001804021c0b244160400608808702c07058060121fe8dc0b2a4160400413408702c070581018801021c0b01c1604004e8808702c16040066d00e021c0b01c9901804178087
  | 7, 11, 15 => 0x17c070581001801021c660c4070580301804701c16040bf0104507dc07170100180411408701c1604006013a7021c07564100180402000702c070581001b87021c0b74cd813c060100870c40b01c160400f011c0b01c16e980601008702c070581001b49021c0b01c1604006013a5702c070581003c90021c0b01c100180177408702c070580608004021c070681000c06010087
  | 7, 12, 0 => 0x2c075ac101c40e021c0b05810018ab14808702fad058100180e021c0b01c16eb00601008702c0780c0301801021c0b890160400f17408702c070581001bab021c0b01c16ea806010087058100180114808001c0b01c16ea40601008702c07058100194d021c0b01c160400605008702c07058060107e105c07730100180400024701c16018041f808001c0b01c1604006ea0087
  | 7, 12, 1 => 0xc40b01c161b806011c0b01c160407f4b808702c07058060107e15dc0b05803018043b808702c070581001bb2021c660c4070581003c04701c1600c060100845dc0b2a4100180417808702c0704006038ea021c0b01c16ec40601008719bb001c1604006011c0b01c1604006ebc08702c070587303c04021c0b01c1604006c6808702dce0581003c0e021c180581001804eb8087
  | 7, 12, 2 => 0x2c0704006013b5021c0b01c10018042e408702c070581001952021c070581003c0402117702c070581059c4d021cc201c160400601000701c10019c117845021c0b01c1604006013b4701c160400653808001c0b0581013c0601053702c0705810019cf021c0b05861018040201c702c16040060125a8f5c0b01c16040063b408702c070581001804ecdc3102c07058060387e7
  | 7, 12, 3 => 0x705a030187711408702c07edc1001804021c0b01c1604006ed808702c07058030187a021c0002c16040b603808602c073600301804021c0b058109e00414808702c160400f010ee021c0b01c163cc06010087
  | 8, 0, 0 => 0x2c0705810d200601008802c16040066d00414808801c16154100180402000802c0705b670400601008802c070581001804c7408801c16040061c40411408802c07058100180441008802c070581001804c5c08802c07058060105d1f808800016040060105202000702d2b01c160400601008801d34058100180402000802c07060160400617408802c07040060107e1780880005f01c160400601008702c0705803018040f0088
  | 8, 0, 1 => 0x2d2701c160400600408802c0705a03018041f808801c16040060100102000802c07059d8041560100885f80b01c160400603808802c07058103180601008840007058100180411408802c0705810018a80380880000002c0700c0600408602c07058100180402083802c07ee0160400601008802c0705810018049b80882740b01c160400617408801c16040060100800081802c07058102e00600408802c072f0160400f010088
  | 8, 0, 2 => 0x2c070581034c06010088c7c0b01c160400f0100880000b01c16040066f881702c07058102e0060100880000b01c16040061500870000b01c100104d1780870000b01c16018011f80870000b244160400601008702c16040060105d14808802c07040060102717808802c160400603c0403808802c0705810018040008180000b01c160400601076702c07058101840601008802c070583a0400601008802c0705810018042ac088
  | 8, 0, 3 => 0x2d2701c16040060100880003102c07058100185d702c07058100185d13408802c0705810eec0601008801c16040060105e11408802c07058a00400601008802c0705810ee80601008802c164c0101580601008802c0705810ee40601008802c0705803018040201c802c07059300400600408802c070581001804b2808802c070588c0400601008802deb01c160400617408802d7401c1600c0601008802c070597b00c06010088
  | 8, 0, 4 => 0x4000b01c160400629408802c074d016040060040880c40b01c16040060100e802c070591f0400603808802c07c9816040060100880000b01c16018041f808702d2701c161840601008801c1604006010450201f802dd301c160400601053802c070581003c040201c802c1604006010526a808869807058100180411408802d7401c160400f0100880000705810018040001c702c07058100184a01008802c1680c1001804148088
  | 8, 0, 5 => 0x1d6b0581001804114088ef00b01c160400601008802c0705810019be17408801c1604333018040200080000b01c160400653808702c160400601052c6c08802c07059300400601008802c07058100180102081837807058100b00601008802c07058107100413408802c07059d80400603808802c070581001a3f01008802c070581001ad601008802c07058107e40601008802c0705855040060040880000b0581001801148087
  | 8, 0, 6 => 0x2c07058066f8042c408802c0772416018041f808802c0780ca70400601008802c07060160400413408802c07058550400601008802c072f016040061740880000b058100180414808702c07058060107e02013802fbe01c160400601008802c074d0160400601008802c07041c40180417808802c0705bbd0400601008801c160404f0180402000891c0b01c1604006010088400070583a0400601008802c070581001804e0c088
  | 8, 0, 7 => 0x2c0705810efc060100880000b01c1600c060380870c40b01c16040060107e802c07058100180400408802c07058100180402041802c0705810018012b00882740b01c160400413408802c070581001804bb808802c07058100180102000801c160402c018041140880c51b02c07058100180485f807060160400601008802c07058100180499008802c0705b880400601008802c0705810018040208180c40b01c160400603c048
  | 8, 0, 8 => 0x2c07058100180402000802c1681c100180414808802c070581001804ca808873807058100180402000802c07058f10400601008802c0705810018049680882740b01c100180417808802c07058102fc062ac08802dc905810018041480880000b01c160400f0380870c40b01c160400603808802c16040060105202013802c0705810018040205780000705810018044f008702c07060100180417808802c070581001804468088
  | 8, 0, 9 => 0xc40b01c16040060102783780b01c1600c0601008802c0705bc10400601008802c07058100185d0201c802deb01c160400413408802c078f8160400601008802c07058102d00414808802c0705810f000601008802d7401c160400617408802c0705810018042b008802c07ab8160400601008802c0705810018040216d874c0705810018041140880000b01ca7040060100876980b01c160400601083802c07058100180e1dc088
  | 8, 0, 10 => 0x2c070581001aff01008802deb01c100180417808802c18058100180403808802c0705a690400601008802c070581001804d280880000b01c16380060100873780b01c160400f010088d2c0b01c16018041f808801c16040bf0180402000801c16040030180402000802c072f0100180402024802c070581001804cf408802c070581013c060040880003102c07058100104d702c07058100185d02254802c0705a9104006010088
  | 8, 0, 11 => 0xb01c160400601053702c07040066f80433008802c07058102fc0601000802c070581003c0414808802c0705810018040701380000b01c160400602408702c07058106f8042c0088adc0b01c160400601008802c070581001804f080888440b01c16040060100880003102c07040060105e702c07040060104d17808801c16040060100800024802c0705810ccc0601008802c074d0160400619408802c070580301804148088
  | 8, 0, 12 => 0x2dce01c160400600408802c072f0160400413408802c070581001804f1008802c07058100180400024802c070581003c041140885f80b01c16018041f808802c07058030189c01008802c0705806010a81f80880000b01c160412901008702dce01c16040dd01008802c0705810018049d408801c16040061c40402000802c0705810f0c0601008802c070581013c0601008802c07058030180411408802c07058106f804134088
  | 8, 0, 13 => 0x2c0705b52040060100880000b0581003c040201c702deb05810018040380880000b5d0160400f0100870000b058100184a0100870000b01c16040062900870c40b01c16041c401804802c07058030195601008802cc101c160400601008802c07040066f80417808802c070581001a7a0100880c40bec007058100180480000b01cbe0400601008740007058100180402000802c07724163800601008801c16040060105d114088
  | 8, 0, 14 => 0x2dce01c160400601008801c160400601045bf808802c0705810f1c06010088a0c0b01c16040060100885f80b058100180414808802fc601c160400601008802c1604006010a814808802c0705810f140601008802dfe058100180414808802c07058102fc0600408802c07058100180419408802c070581000c0600408802dd30581013c0601008801c1680c100180411408802c072f0100180417808802c070581052c06010088
  | 8, 0, 15 => 0x2c07059300408f0100880000b01c5c0400601008702d7401c160400413408802c0705810019b414808869807058100180402000802c0705810018010202480c40b01c180581001804801c16040060105e02000802c07284160400601008802fc901c160400601008802c07058030180441008802c07058100180402023872c3102c070581001804800007058100180111408702c070581001804de408802fc801c1604006010088
  | 8, 1, 0 => 0x7058100180411408702c070583a00c060100884000b138160400601008802c07058102fc060100883780b01c160400617408802c0705810018710040880c49d02c070581001804802c070581000c0601008802c07058100104d0201c802c07059d8018041f808802c07058100185d6dc08802c070e8550400601008801c1604006010080001f81980b01c16040060100880000b01c16040bf0101f702c0705b5604006174088
  | 8, 1, 1 => 0x2c07058100185d14808802c075ac160400601041802c070583a0400f01008801d6b058100180402000802c07058100180f03808802c07b10160400601008802c070581001804b5408802c0705810018040202480000b01c10019c117808702c07058106b80601008802c070e8100180400408802d7401c10018041780884000b01c160400600408802c070585a040060100880017e0601604006010087f280b01c1604006010088
  | 8, 1, 2 => 0xc40b7ac070581001804802c07058100185d11408802d2701c1600c060100880000b01c101a00601008702c0705810710061dc0883780b01c160b00601008802c07058100180e1f808802c07058a000c0601008802c1676010018041480888883102c070581001804802d2701c16040062ec08801c168d810018040200080c40b01ed1058100180480000b01c1680c061dc08746c0b01c160400603808802c07040060105e0201c8
  | 8, 1, 3 => 0x2c0705810018044b808802c070581001804da808802d2701c160400f0100884000b01c160400601008802c07058100189c17408802c07058100180e21808802c07058100180402292801c1604006010450201380c40b01c16040060104d801c160402c018040200080c40b01c160421001804802c07059bd040060100880000002c160400f03808602c07058100180422c08802c070581001804f2c0880000b01c16018040f0087
  | 8, 1, 4 => 0x2c0705806010771f808802c07058100183601008802c0705810018010201f80000b01c160400629408702c07058100180433008801c16040060104596c08802c070593000c0601008802c07dcc16040060100880000b01c1603c041f808702c0705810019561740880c40b01c16018041f80880000b058102d0041480876980b01c160400600408802c07058100180117808802c070581001804acc08801dc90581001804114088
  | 8, 1, 5 => 0x2c070585500c060100883780b01c160400659c0880000b058030180414808702c074d01600c0601008874c0705810018040200080000b01c16041c409c08702c0705810018044440880c40b01c16040066f804802c07059300400f01008802c0705810018042780880000b01c160400e13408702ecf01c160400601008802c16040060100e0201c802c07058100180e09c08802c07f30160400601008802c070581001804021628
  | 8, 1, 6 => 0x7058100180400081702c07138160400601008802c0705810018048840880000b0581003c0414808702c074d0160400f0100880c40b01cbc0581001804802c0705810a800601008802c0705810018040232b80c40b058100180414808802c0705803018040208186980b01c160400601008802c075ac16040060040880000b01c160400640c0876980b01c163180601008802c07058102a80601008802c070581001804178088
  | 8, 1, 7 => 0x2c070581001804a9c08802c16040066f8043b80882b40b01c160400600408802c070581001804f3808802c07059ee018041f808802c070581001804954088f340b01c160400601008802c07058030180400408802c16040060107714808802c07058100104d47408802c070581003c040208180000b01c160400601083702c070581012c0601008802c07dfc16040060100880000b01c100180e17808702c07058550400f010088
  | 8, 1, 8 => 0x2c07058030180402000802c07058100180402092802c075ac160400601008802c07ab0160400601008802c0705810018040202d802c070581003c0400408802c070583a0400617408802c07058101b40601008802c160400603c040201c8f3c0b01c160400601008802c07058100b006004088000070588c0400601008702c0705810158060100882740b01c160409c0100883780b01c160400413408802c070587c04006010088
  | 8, 1, 9 => 0x2c07058060107e7b408802c070581003c0402000802fd201c16040060100882b40b01c160400601008802c070581001bd101008802c07e24160400601008802c0705bd00400601008802c07058107100603808801c164c0101ec0601008802c0705810264060100883780b01c100180417808802c0705a360400601008802c0705810018042c408802dce01c160400622c08802c0705810018042ec08802c07058100104d148088
  | 8, 1, 10 => 0x2c0705810018040901f802c07058106e0060100880000b01c160185d1f80875f807058100180411408802c07040060105e14808801c1604006010a81140888500b01c16040060100880c40b01c16040060101c802dd301c160400600408802d2701c160400617408802c07058100104d11408802c07058100b00601008802c070581001804eb808802c0705a9100c0601008801c16040060105d0200080c40b5d00705810018048
  | 8, 1, 11 => 0x2dd301c160400601008802c0705b98040060100882740b01c160400603808800007058100180102000702c07040062700417808802c070584f00c0601008802c16040060105281808802c0705bd30400601008802c07059300400617408802c07058060100e1f808802c07040060105e11408801c1680c100180402000802c0706016040060380880000b05810019b414808702c070e81000c0601008802c07e4c1604006010088
  | 8, 1, 12 => 0x2c07059300400601013802c16040060100e14808802cc101c1600c0601008802c07058100185d020818f540b01c160400601008802c07058550400617408802c07040065580417808802c070581013c0f0100880000b058100185d14808702c074d016040061740880000b058100180f038087f500b01c160400601008802d7401c16040061e80881c807058100180402000802c07058100180483c0880000b01c16040062ac087
  | 8, 1, 13 => 0x2c07040060105ec5c08802c0705810019b401008802deb01c160400603808802dce01c550400601008802c07058100180117408846c0b01c16018041f808802c07042d40180417808801c1676010018041140880000b01c160400601041700007058100180402000702c070580603c041f808802c072f0160407f01008802c07058f1018041780884000b01c3a0400601008802c16040b40180414808802c0705ac704006010088
  | 8, 1, 14 => 0x2c071541000c0601008802dce01c160400f01008801c16040060100800279802c07058100185d02000802c074d01000c0601008802c0705a030400600408802c07eb4160400601008802c07058100180402085802c0705810018042200885f80b01c160400640c08802c0705a1c0400601008802dce01c1600c060100880003102c07058100180e702c070583a0400413408802c07058100180e1340880000b01c1604006010577
  | 8, 1, 15 => 0x2c07040030180400408800007058102fc0601000702c16040060107e14808802c07058d80400601008802c0715410018040202480000b01c16040b601008702c0705810019be0380880000b01cbc0400601024702d2701c160400413408802c07058032fc0601008801dc9058100180402000802c070e8100180417808846c0b058100180414808802c07058100180417408801c16040060100800013802c160400603c04148088
  | 8, 2, 0 => 0x2c070581001804a3008802c0705810018046a808802c07040060105eb2808802da701c160400601008802c0705810018040001380000b058550400f0100870000b138160400601008702c07058030180402024802c0705a03040060100880000b01c160104d1f80870000b01c580400601008702c07058102fc0f01008802c070581000c0f01008802c0705806010271f80880000705803018041140870c4de02c0705810018048
  | 8, 2, 1 => 0x2c070581003c040202480000b0587c040060100870000b01c160400600408702c07059300400413408802c07058106b80f0100880c40b01c160400601052802d2701c10018041780882000b01c160400601008802c07040060100102024802c07058100180491408800007058100180400024702c070581001804bf8088000070581003c0411408702c072f016040060380880000b01c16040dd0100870c4070581001804114088
  | 8, 2, 2 => 0xc40b01c160400601045802c07058065580402013802c16040060102714808802c070581001804c6c088f600b01c160400601008802c07058100180e0240881c80b01c16040060100880000b01c060107e17808702c070581013c061740880000b058101b40601008702c0705bd70400601008801c1604006010771140880000b058101580601008702c07c54160400601008802c070580301871010088f580b01c1604006010088
  | 8, 2, 3 => 0xb01c16040060100874000b01c160400f0100880000b01c163180601008702c07058100104d02081802c073fc16040060380880c40b01c160400627004802c070581001804cd808802c07059bd0400f01008802c074c0100180417808802c0705855040041340880000b058100104d14808702c07058100180e020da802c074d0160400413408802c07058101ec0601008802c07058106e4060100884000b01c1600c06010088
  | 8, 2, 4 => 0x2c070582c13c0601008802d7401c160400603808802c0705810018460100880000b040060105e1480870000b01c161840601008702c07058100100113408802c074d0100180417808802da901c160400601008802c07724160400600408802c07058bf018360100880c40b01c160400655804802c0705810018040c808802dec01c160400601008802c0705810018010201380000b01c167615601008702c077081604006010088
  | 8, 2, 5 => 0x2f1301c16018041f80886980b01c1600c0601008802c0705810f64060100880000b060160400603808702c07058030180417808802dce01c16040061740880000b01c1634c0601008702c07040060105e0208180006601c160400601008702c07058100180e0201c802c070581001804c780884000b01c160400601085802c07059c4018041f808802c07058100180459c08801c16040060104502117802c071541001804178088
  | 8, 2, 6 => 0x5f807058100180402000802fda01c160400601008802c0772416040060100886980b01c160400f01008802c070580312c0601008801c1604006010a802000802c070581003c0417808802c0705803018040201f802c1604006010526c808802c07058100180402013802c07058100104d02000802c07058060107e023a3802c07040060100117808802dd001c160400601008802c0705810018046a008802c070581001804022798
  | 8, 2, 7 => 0x2c07058100180402098802c0705803018040202d802c07040060105e02000802c073c4100180417808802c0705810018047540885f80b01c160400601057802c07058100180496c08802c0705bdb0400601008802c16041c40180414808802c07058102fc0617408802c07de8160400601008802dd301c1613c0601008802c070581000c0617408802dce01c162640601008802c0705a070400601008802c0706016018041f8088
  | 8, 2, 8 => 0x2c070581001801020df802c0777c160400601008802c07778160400601008801c16040060100e11408802c075ac160400f010088c080b01c160400601008802c07058101cc0601008802c070581001804f7008802c07058100185d02024802c0705a5d040060100880c40b01c160e81001804800007058100185d1140872740b01c16018041f8088be40b01c1604006010088000de01c160b00601008702c075ac1600c06010088
  | 8, 2, 9 => 0x2c07058100b00f0100884000b01c16040061740885f80b01c58040060100880c40b49c070581001804802c07058060107ec480882740b058100180414808802c07058100191601008802c070581013c041340880000b01c160400619408702c070582c00c0601008802c07058100187117408802c07384160400601008802c1805810018041480880000b7ac160400603808702c07058100104df080880000b7385504006010087
  | 8, 2, 10 => 0x2c0705810018a800408802c070404f0180417808801dcc058100180402000802c16154100180f0100880003102c07058060107e702c07f74160400601008802c070581001804020df8d2c0b01c160400601008802c07058060104d1f808802c0705810018040230b802c07059070400601008801c16760100180402000802e2401c16040060100880000b01d6b0407101008702deb01c16018041f808802c070593001804020138
  | 8, 2, 11 => 0xf7c0b01c16040060100883780b01c160400603808801c16040060107e1140880000b01c163c40601008702c0705810018bd0100880c40b01c1604006ddc04802c0705810018043500880c40b01c164c01001804802dd301c1600c0601008846c07058100180411408802c070400601275178088f780b01c160400601008801c160400603c0411408802c0704003018040202485f80b01c160400600408802c0705810018040208a8
  | 8, 2, 12 => 0x2c077f816040060100880003102c160400601052702c0705be0040060100880c40b01d340581001804802c16040060104d1480886980b01c160400617408802c07058066f8041f808891c3102c07058100180480009d01c160409c01008702c07058100d40601008802c07058100185d17808802dd301c160400f01008802dce01c16040041340880000b01c3a0400600408702dce01c16040060108a802deb0581001804148088
  | 8, 2, 13 => 0x2c072f016018041f80880000705803018040200070c40b01c160400601081802c07058100180e14808801c16040bf018bd0100883780b18c160400601008802c075ac162a80601008802c07040061c40402024802c07058100185d0201f80000b01c16040a301008702c0706816040060100885f80b01c16040060100880c40b01c161541001804802c070581001804e5008802c0705b450400601008802c0705810018042a0088
  | 8, 2, 14 => 0x2c075ac16040061740880000b01c16040064b808701c16040060102711408802c07058100180e114088000070581003c0402000701e0c05810018041140880c40b01c16040060100180c4070581001804020008f880b01c160400601008802c07058102fc0413408802c070581000c0413408802c0705be10400601008802dce01c100180417808802c0705810800060100880000b01c160400622c08702c070581001a55174088
  | 8, 2, 15 => 0xc40b01c16040060100086980b2a4160400601008802c0705803018041740880000b01c160408f01008702c07040bf0180417808802c07040030180417808802c0705a120400601008802c07058100104d02024802c07058100189c03808802c16040060105278c08801c16040060107702000802c16040066f80414808802c07059d80400600408800007058100104d11408702c0705810018db03808802fe301c1604006010088
  | 8, 3, 0 => 0x2c07059d80400601008801c16040066f8044f008802c07040060105e020248a240b01c160400601008802c070581003c0417408802c07058100180477408802c07720160400601008802c07058100b00617408802c070591f0400601008802c07058100180424008821c0b01c160400603808800007040060105e11408702c070581001804c900880000b058100180e0201c702c07058100195603808802cbc0581001804148088
  | 8, 3, 1 => 0x2c0705a030400f0100880000b01c1600c060040870000b74c1613c060100870c40b01c169a410018048f980b01c160400601008802c075ac1000c0601008802c070584f0180402013802c07040061c404178088f940b01c160400601008802c07058060107e0201c802c07730160400601008802c0705a0300c0601008802c07058106e00617408802fe401c16040060100884000b01c160400413408802d7401c16018041f8088
  | 8, 3, 2 => 0x2c072a4160400601008802d7405810018041480883780b01c16040620100880c40b01c160404f01804802c0705810fa0060100880000b01c160400f0040870010001c3a0400601008701c16041c4018041140880c40b01c160400600408802dd301c160400617408802c07484160400601008802c0705810018770208184000b01c10018041780880000b01c16040b40100878443102c070581001804802fe701c1604006010088
  | 8, 3, 3 => 0x7058100185d02000701c18058100180411408802c0705810018048cc08802c1805855040060100880000b01c1600c060100876980705810018042a00886980b01c160400413408802e3001c160400601008802c0705be9040060100880000b01c16040062ec08702c070583a0400603808802c07058100104d17808802c1604006010520201c802c0705810018011dc08802c5001c160400601008802c0705810018041e8088
  | 8, 3, 4 => 0x2c07040060105e0201f802fea01c160400601008802d2701c160400603808827407058100180411408802c07058100180402143802c07040060105e0232b802c0705810018041dc08801c16040060100e0200086980b01c100180417808802e9b01c160400601008849c073b0160400601008802c07058100104df380884900b01c16040060100880000b01c160400f0100870c40b01c160400601008802c070581001804e00088
  | 8, 3, 5 => 0xe440b01c160400601008802c07058100180470c08802c0705810019c101008800007058100180400013702c077241600c0601008802c07058107e4060380885f80b01c16040a30100880000b01c160180e1f808702c07058030180402013801d6b06816040060100883780b01c16040060107680c40b73807058100180480000b01c160400601085702c0705810328060100881983101c160400601008802c075ac1604004134088
  | 8, 3, 6 => 0x2c07058100180402117846c07058100180402000801c160400603c040200080007201c16040060100877ac07058100180411408802c07058107b8060100880c40b01c16040bf0180480c40b01c160400301804802c07724160400f0100881983102c0705810018048fac0b01c160400601008802c07058100b00413408802c07724100180400408802c075ac100180417808802c07059300400603808802c070581003c04020138
  | 8, 3, 7 => 0xc40b01c160400601024802c070402c018041780887940b01c160400601008800007058101ec0601008702c07059730400601008802c0705855040060380883780b01c16018041f80880000b01c16018360100870003101c160400601045702c07fb016040060100880000b058100180e14808701c16040060104d11408802c074d0160400603808802c070581001804d5408802c0705a030400617408801c160400601008001588
  | 8, 3, 8 => 0x6980b01c16040062a008802c070581055c0601008802c07058100180e0040880c40b01c16040061c404801c160400601045dd008846c0b01c160400601000802c07058060107e14808802dd301c160400413408801c180583a040060100880000b01c162a80601008702e5301c160400601008802c1604006010520223d80000b01c16040066d00870000b01c160180444408701c16040060107e02000802c07058100180e020818
  | 8, 3, 9 => 0x2c07058100180e02000802dd301c10018041780880000b01c160400617408702c0725c160400601008802c07058060107e11408802c07058a7040060100880c50002c07058100180483780b058100180414808802c07058104580f01008801c16040066f80411408802c07058103cc0601008802c180581013c060100880000b01c160400622008702c07058100180402112802c07058100180481808802c077641604006010088
  | 8, 3, 10 => 0x2c0705810018049a008846c0b01c16040060040880000b01c162640601008702c07058030d4060100880000b01c16018042c408702c07058100180f00408802c0705806558041f808802c07058102d0060100880000b01c1000c0600408702c07058100180403808802fed01c160400601008802d2705810018040201c800007058100104d02000701cbc058100180411408802c0705806270041f808801c160400601027020008
  | 8, 3, 11 => 0x2c16040062700414808802c07058060121f1f808801c16dd410018041140880c5a602c070581001804802c0705810018011f80886980b01c16040e301008802c07058100185d0201380c40b01c16040060105e80000b01c10018010202475f80b01c1600c0601008800007040060105e02000702c070581001ac501008802c0705803018042a008802c16040060105211408802c070581001804d7008802c070581001a1e010088
  | 8, 3, 12 => 0x2c1615410018040201c802c07058100180402158846c0b01c160400601008802c070581013c060380880000b01c3a00c0601008702c1604006558041480880000b2a4160400601008799c0b05810018041480885f80b01c160400f0100880c40b01c16040060101f802c070581003c042a00880c40b01c160400601221802e7001c160400601008802c07058100105d13408802c07058100199300408802c077241604006174088
  | 8, 3, 13 => 0x2c0705810018041f80880c40b01d6b0581001804802c075ac160400624008802c0705a030400413408802e7701c160400601008802c07040060105d17808802c0705810018048b808801c1604006010450201c802c07058be0400601008802c070581001804d9408802fee01c160400601008802c07058102fc9c01008802c07058100182702081801c16040060100800110802c07040bf018460100885d0070581001804114088
  | 8, 3, 14 => 0xc40b01c160402c01804802c07059d800c0601008802c0780c100180417808802c0705810018048a408874c5001c16040060100880000b01c160400659c08702c0705810fc00601008802c0705810018042180880000b01c160400113408702c070581001804fbc08802c0705a7c0400601008802c070583a018041f808802c07058100180109c08802c07058100180464c08802c07778160400617408801c16041c401804020008
  | 8, 3, 15 => 0xb01c16040060108a701cbc0588c0400601008802dbc01c160400601008802d2701c16018041f808802c07059d80400f0100880000b01c16040042c008702c07858160400601008802dce01c160400603808802c0783016040060100880000b01c100180117808701c18058100180402000802e2401c16040061740888503102c07058100180480000705810018bd01008702c073b016040060100880000b01c164c006010137
  | 8, 4, 0 => 0x2c07058102fc0603808802c070581001804a200880000b01d3400c0601008702c07a2c160400601008802c070581000c0603808802c0705806b58041f808802c0705810018043b808802c07058100180473c0880000706816040060100872740705810018040200089700705810018041140880000b01c16040041340870000b01c10018043300873780b01cbe0400601008802c160e8100180414808802c070585c04006010088
  | 8, 4, 1 => 0x2c16041c41b40601008802c07058100180e02024802c07058100104d0201385f80b01c160400617408802da901c100180417808802c0705810018a817408802c07058107100600408802d27058100180414808800007058100180e11408702c07058100180461008802ff101c160400601008802c0705810019c11780880000b01c10018041780870000b01c5500c0601008702c0705930018041f80880c40b74c0705810018048
  | 8, 4, 2 => 0x2c07058060107e02081801c16040060104d02000802c0705810018046c80884900b01c1600c060100880000b01c1600c0f01008702c0705855018041f80880c40b01c1600c0601008802c07058101a0060100880000b01c03018040040877ac07058100180402000802c160404f018040201c80000b058060107e14808702c074d016018041f808802c07724160400413408802c07059300400653808801c160400668404020008
  | 8, 4, 3 => 0x2c0705806010011f808802c07724100180417808802c0705810fcc0601008802c07058107100601008802ff201c160400601008802c07060160400600408802c07040060105e0201380c40b01c160400f01008802c164c0100180414808802c0705803018041dc08802fb001c160400601008802c07040060105e6a008802c07058100180402110802c0705810018710380880003101c160400601000702c070581001804544088
  | 8, 4, 4 => 0x2c16040060105202081801c16040066f80402000802c070581001804023a3802c16154100180414808802c0705af50400601008802d3405810018041480882740b01c1604006004088aa407058100180402000802f1301c160400601008802c0705810019be01081802c07058103800601008802c070581003c041dc08802c0705810018041500884000b01c160400603808802dd301cd804006010088378070581001804114088
  | 8, 4, 5 => 0x2c07058100104d0230b8fd40b01c160400601008801cbc058100180402000802c16040060100114808802c078f816018041f808801c160400601045e8408802ff401c160400601008802c07059d80400617408802c070601604006010088a240b01c160400617408802deb01c16040b601008802d2701c16040060101c802c07058060107e02000872c0b01c16040060100880c40b01c16040060105d801c160400601052114088
  | 8, 4, 6 => 0x2c07058060107ed2808802c5f01c160400601008802c16040060125a14808802c07058100180e0201f87385f01c160400601008802c07058100180453808801c16040062700411408802deb01c16040060040884040b01c16040060100886980b01c16040060380880c40b01c1680c100180484000b01c16040a60100880005001c160400601008702c07058100180111c0882740b01c160400601008802c07058100180e178088
  | 8, 4, 7 => 0x2c0705810010a813408802c0705810019a101008802c075ac160400603808802c070584f018041f808802c0705810019be0208188880b01c160400601008802c07fd8160400601008802d2701c160412901008802c07b44160400601008802c0705810e780601008802c0705810018040207686980b01d070400601008801c16040065580411408802c1604006010520200080003102c070581001801702c070581001801134088
  | 8, 4, 8 => 0x2c0725c160400f0100880c40b01c16040061740880003102c070581001804702c0705810019be0040880000b01c16040062400870000b01c16040e301008702c07058100180e7e008802c0705810840060100880000b01cf1018041780875d007058100180402000801c160400601008000ae802deb01c16040060100880000b01c1600c061740875f80b01c160400413408802c07059e20400600408802c070581001804c48088
  | 8, 4, 9 => 0x2c07058550400602408802cbc0587c0400601008802c072f0160400600408802c070581003c040380880000b01c161cc060100875f80b01c100180417808802c07058100187717408802c07058100b00603808802c0704006010a817808801c16043480180411408801c16040060100800171802c07058100180448808801c16040060131d1140880000b01c160400f17408702c07058030180403808801c1604006010080001c8
  | 8, 4, 10 => 0x2dce01c16018041f808802c07058100185d70c0880c40b01c16040060101383080b01c160400601008802c0705810019be0100880000b05810018043b808700007058100180402117701c160e810018041140884000b01c163cc0601008802c0705810018040001c802c0718c160400601008802ea901c160400601008802c07059e20400601008802c160404f0180414808802c070581001804dd0088000660c40705810018047
  | 8, 4, 11 => 0x2dd301c160400603808802c070582c018041dc08802c072f0160400601008802dd301c160413301008846c0b01c1600c060100880000b01c16040061e80870000b01cd80400601008702c07058030180f01008802c07058100180402187802c0705bf70400601008802d2701c5c040060100880c40b01dc90581001804801c160e8100189c01008802c07058100180102408802c0705a03040061dc08802c070581001a60010088
  | 8, 4, 12 => 0x2c07058100180402408802c07040060105e77408802d7401c160400600408802c07058bf018041f808849c07058100180411408846c0b01c160400f010088fe00b01c16040060100880000b01c160400447408702c0705803018041f8088001a601c16040062a008702c07058100185dd540880000b01c03018040202470011b01c160400601000702c07059d80400413408802c0705810018040f008801c160400601045d1c088
  | 8, 4, 13 => 0x1c164c0100180411408802c07040060105eb4c08802c073fc1604006010088c7c0b01c160400601008800007058100180e02000702c0705b750400601008802c07058060107eb5408802c07058060107e02024802c070581001804020da802c07058100180129008802c07760100180417808802c0705810018010201c802c070581003c041f808800007058060107e11408702c072f01634c0601008802dce0581001804148088
  | 8, 4, 14 => 0x2c07348160400601008802c07058100180429008800016040060105211408701d34058100180411408802c0705810018040201c80000b01c160400670c0870000b01c1600c0413408702c0705810018044f00880000b01c160400670408702d7401c160400601008802c07058100180e22008802c07058105ec0601008802c07058030180409c08802c16040bf0180414808802c16040030180414808802c07058061c4041f8088
  | 8, 4, 15 => 0xb01c160407f01008737807058100180402000801c16040060104502081802c07058100180e17408802c072f016040060102480c40b01c160400413408802c1604006010520202480000b01c100184601008702c07058100180402171802c074c0101a00601008802c0705810018040225480000b49c16040060101c70000b01dc90400600408701c16154100180411408801c18058100b0060100884000b01c16018041f8088
  | 8, 5, 0 => 0xc40b01c1604006010a884000b058100180414808802c07058060107e4440880000b01c1003c0417808702c0705a030400603808802c070581001804023f980c40b01c100180417808801c16040060105202000802c0705a860400601008802c07058030189f01008801c16040060100111408802c16040061c4041480880000b01c030180417808702c07058100107713408802c07058580400601008802c070581001804790088
  | 8, 5, 1 => 0xa580b01c16040060100880000b01d6b00c0601008746c0b01c16040061740885f80b01c161cc0601008802c0705a080400601008802c07058060107e0201f802c07058100180f17408802e5c01c160400601008801c1604006010450200086980b01c16018041f808802d6b244160400601008802e0201c160400601008802c07040060107717808802c07058060107e17808802c0705810018040205380c57e02c0705810018048
  | 8, 5, 2 => 0x2c16040060105e1480880000b01c160413301008702c07058107100f01008801c1604006558040200087840b01c1604006010088000073b0160400601008702c0705a03018041dc08802c07058100185d1f808802c07244160400601008802c070581001804070248e440b01c100180417808802c07a38160400601008802c07fe8160400601008802c07040067040417808802c07058037100601008801c160400627004020008
  | 8, 5, 3 => 0x2c07058105100601008801c160404f018041140880c40b01c16760100180480000b01d070400601008702c07bc816040060100880000b18c160400601008702c0705810018040223d802c070601600c0601008802c1604006010520201f80000b0581003c0403808702c07058100180e0c80883780b01c160400600408801c1604006bfc041140886980b05810018041480880000b01c160400603808702c075ac16018041f8088
  | 8, 5, 4 => 0x2c07a68160400601008802d6b058100180414808802c07058100180429408802c0705bfc0400601008802dd301c160400615008802c070581001804021f6802c07058102fc040201f80000b01c160405d13408702c07058100180447408802c0705b560400601008802c0705810018271740882740b01c1600c0601008802c070582c018041f808802c07060160400f010088fec0b01c160400601008802c070581001801148088
  | 8, 5, 5 => 0x2c07058100189c00408801c160e8100180402000802c07058100185da2008802c07058107100409c088ff40b01c160400601008802c07058100100e13408802c16040bf0184a0100880000b01c16040a601008702c07724160400603808802c07058100180111408802c0705810018a81dc08802c07058100185d73c0882740b01c160400f0100883780b01c160400601008802c07058100180e02013802c072f016040064b8088
  | 8, 5, 6 => 0x2c07058060107702013873807058100180411408802c070581001804e8408802c07040060100e17808802dce058550400601008802deb01c1600c0601008802c07058100195600408802dd301c16018041f808802ffe01c160400601008802c160402c018041480880000b01c16040040c008702c07058100104d9a008802c07058100180414808802c07058100180440c0880000b01c100185d1780877f00b01c1604006010088
  | 8, 5, 7 => 0x2c07058100180141008802d2b01c160400600408802c07058107100617408800007058060107e02000799c0b01c160400601008846c0b01c160400413408802c075ac16040710100880003102c070581003c04749c07058100180402000802c07059920400601008802deb01c160400f01008802c07058100180436c0885f80b060160400601008802c0705810018041140880003102c070580301804702c070580301804134088
  | 8, 5, 8 => 0xb01c160406201008746c0b01c100180417808802c070581001b0f0100880000b01c160400673c08702c07058100104dfbc08802c070400603c0417808801c164c0100180402000802c0705803019be0100888600b01c160400601008821c0b01c160400601008802c07058100104d1f808801c16040bf0180411408802dd3058100180414808802e3c01c160400601008801c1604003018041140880c40b01c1604006010778
  | 8, 5, 9 => 0x2c072f01600c0601008802c070583a0400600408802c070581003dbe01008802c0705810b50060100880000b01c163cc0601008702c07058100180487c08801c160400601045020248
  | 9, 0, 0 => 0x2c07058100180402024800007058100180411408702c07058102fc0601008802c070581000c0601008802dce01c160400601008802c070581013c0601008802c07058100180402000802c07058100180400408802c07058100180402081802c0705855040060100880000b058100180414808702c074d0160400601008802c0705930040060100880000b01c16018041f808702d2701c160400601008802c070583a04006010088
  | 9, 0, 1 => 0x2c0705810018042a008802c07724160400601008802c0705810018040201380000b01c16040060100870000b01c160400600408702c0705a030400601008802c07058100180417408800007058100180402000702dd301c160400601008802c07058100b00601008802c075ac160400601008802c0705810018040201f86980b01c160400601008802c0705810018041780884000b01c160400601008802c070581001871010088
  | 9, 0, 2 => 0x2c07060160400601008802c0705810710060100880000b01c10018041780870000b01c160400413408702c07058100180409c08802c0705810018041f808846c0b01c160400601008802c07058100180f01008802c0705810018040380880000b01c160400617408702c0705810018041dc0880000b01c160400f0100870c40b01c16040060100880000b01c1600c0601008702c07059d8040060100885f80b01c1604006010088
  | 9, 0, 3 => 0x2c07058100195601008802c07058100189c01008802c07058100180411408802c0705810018041480883780b01c16040060100880000b01c160400603808702c0705810018040201c802d7401c160400601008802c072f0160400601008802c0705810019be0100880003102c070581001804702c07058100180413408802deb01c16040060100882740b01c1604006010088
  | 10, 0, 0 => 0xb01c1604006010087
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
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
  | 0, 0 => 0xffc0007fff03fff07c0078f3ce77c63bfc9c00cc001b0360603028cd9b2837b6c6dd69f0000007800ffe00ff2000000cff6063be09800cc001b03636834effffffc00000000000
  | 0, 1 => 0x673b031df04c3300000dec01b7407b80fe01ffeff0000007fe0003ffffe000000ffffff800003ffff80006000ce77863bf89c0000001b00036800e7ffffffffffe000000
  | 0, 2 => 0x780003e00ff1c07f00ff81fffc1ff40000019cec0c070110cc000037b0060c01a1e007e783cfc000001c07f00000007ffff03800001ffec0c77c130f003f3c1e7ff0e7fb
  | 0, 3 => 0x3c79e73be0000000000000f001ffc000e000cc001b03636800e7fe0003fff8000000019b06106f6c019ac0fc07ff3000007ffff03ff000000000ffffe07fe000000001fff800
  | 0, 4 => 0x30610632c019ac0e000000ce76063800906600001bd8036800e701fc03fe07e000000e000007fc0000000000000000de401b74078000001e0e3ff873fd8000003c007f800721
  | 0, 5 => 0x1800007834ffe18ff7ff8000fffe07c000e0000001e003f0000000f003f000001f0e7c00000006038031df044330000006801b740687801f9e0f3fc070110cc00033ff818ef826
  | 0, 6 => 0x3f79e7fbfb1dfe4e3c00fcf079fe039c8c000001e0000f8001c0019b083796c0cd6070000007ec0fffa0ffa30000000680183006800000000000ffffffffffffcc627e7107d9
  | 0, 7 => 0x300006c0c0da0c3a0078f3fe77fe3bfc9c0000019cef8c77f93ffffffc3ff800ff806e03f807fc0ff1c0049c07f00000007fc1f000000019c000c77c120cc0000360006dd01c
  | 0, 8 => 0x30000600c0180c0bc07f00ff81fe381c94000001fffff00001f8c0000037a006dc01e00306106f2c0dbac3e0066000d8001b41a7380ffe7ffeff00000000000033fd81eff83e
  | 0, 9 => 0x1e0000783c03e1c075ff8000ff8007ffe0f3ff0e186310738806c7fe0003c0001fff838000000000003e00f81ff8000fffe063be0986600001bd800668037ffffffc9fff92ffe3
  | 0, 10 => 0xffffffffff00000001ff8000fffe07c380eb800001ff000ff801e0cc032037b6c6dd69fffc07e7ffffc000000007fff0001f8001f047801f800d00f873ed7fe03f000001ffffc0
  | 0, 11 => 0xffff80000003ffff803f80ff007e0003e00b99326be4249c914b0701fc03fe07fff003ce03f8006c003fe0fb9c07f00ff81fffc1f00000001e003f30034cf01fc03fe001ff07fc
  | 0, 12 => 0xffcc9ef90d272452c1ffffff000007fffffc60cd901bd3636e34fffe0003fe001ff003cffc000783c03fff0740078f3c071c63bfc8c7801f9e0f3ff8701d0ffe033382718e0725
  | 0, 13 => 0x7ffffffc00007e000000f001ffc39fec6600019ffc0f7fc1f001830b39de18ef82619b36506f6d8018c06007f03000007ffffff80fe01ff03fc00390f01fc03fe07ff007f9
  | 0, 14 => 0x1800640034d8c18d37fffffff079f8000003ff0001e0f00f8701d7fe03f3fff800000001e007e783c03e1cff4000000fffffffffffc00f0019c038c703928000003c1e7ff007fb
  | 0, 15 => 0x3c79e73be31c0e4bc3ff030f86003c60100000019cef8c77c13ffe0003fff81ff003cffffff800003e1cf803360c20ded81b7587fff0001e4fc0c97c110019803c007ffd07f9
  | 1, 0 => 0xffffff86f603ffffbc330000000001b74003ffffffff03f000000000000339d818eff27ffffff86f6d80000003c00fcf07807c380e866cd941bdb60000000fe03fc01f81ffffff
  | 1, 1 => 0x3c79e73be301ce47ff99ff027e000be00866cd941bdb6060302ffffffc00001ff07c019b30006f6d8dbad3fffff00fffff8000003f8fff81ff0007f003733ffffc84ff922fe1
  | 1, 2 => 0xe03f807ffbffffffffc00000fff607fc00f000f1e79cef80603028f00003c1e01f0e7fae64c9af90927e653f1ffe6caffffb0000003800001ffec0fffc1f0019b083796c6dd69f
  | 1, 3 => 0x6000e3000e43c3ffff0f87f83c7f17ffffff9cef8fffff3801e3cc000018eff00003c79ffffff1dfe4fc07f00007e07fc1f08780001e0f3ff873fd8cdfbef3fffc000000
  | 1, 4 => 0x33007ec0fffa0ffa0078f3ce01c63bfc9466cd941b03636eb4effe67ffc9f9392f962003c79e73b031dfe4c3c00fcf079ffc39f8f80f1e7ffef8ffff9f801e3cff9dfffeffff
  | 1, 5 => 0xf98ce579362725a2c40078f3000000000003fffffe1b036ffffee8019800000006d068019b36506f6d819ac0e0000f0f071ffc39fefff00001bd80fffc0f0cd9b28000006dd680
  | 1, 6 => 0xffff800000000000000060c2ce77863bf89ffffffe0000036e800001ffff39dff8effe7000060673bc31dfc4e3066ca0dedb1b75a7c7801f9e0f3f30634d801e3cf39df00cd607
  | 1, 7 => 0xffffffffffff1dfe4fc07f00f001fffc1fe7fffffe00000c77f807fffffffffffff07fd19b36506f6d8dba03df099c9026bb18b3a6c7f01fe00fc038fc6d001fbcf3fdfdefffbf
  | 1, 8 => 0xffc0007fff0019a00c3c00fc0069b7c39f6c600191e003ff863fc8cd9b283606c6d069d06731a86c9d8da5d3a007fff0001ffffffffff0001fffffffffff801e3cf39df1800721
  | 1, 9 => 0xe000007fc003fe0ff83c00fcf079f983006800f0019cef8c70392f01fc03fe07e6d069dffc0007fff00000f83c07ff3fff7fe3bfc9c66cd941bdb60668030f003f3c007ff007f9
  | 1, 10 => 0xffc00006c003fff0380060c2ce778033581c7f00001bfc036fc0f001ffffffffe0007ff1e007e783cffe00ff3c07ff3ce77c7ffff9fff0001fffc0c0701170ffc0fc1e7e0f183b
  | 1, 11 => 0x330006c0d8000001fffffff079ffffffec00f0019cef8c77f93ffe0003fff806d001cfffffffffffcdba03c3300000dec00000003ff3e7a6310f3880ec7000003fe07fff07fd
  | 1, 12 => 0xe1ff8187c300fe31b9ff8000fffe063800907f001800100ffffff801e3cf39d818ef826003c798632c31dfe0e3300000dec01b75a7fff0001fffc0fffc000c00323c1a7ff0c7fb
  | 1, 13 => 0x1e007e07c303e1cf89ff8000fffe01b740786601941bd8036e80f7fffffc00001fff8001e0000783cffe1c075c07f00ff81f9b40073ff00001bd8036e80f7fe03f000000000000
  | 1, 14 => 0x336106f2d8da0d3a0000000d81b1b41a77800001ff03fff801e701fc03fe07ff000381e007e7800ffe1cff3fc7fff000007ffff007f01ffe0ffff87ffd8fe03fc01f81ff07fd
  | 1, 15 => 0xf9bf807ff6ffffaffe000000ffffffffff03fffffe1bd8000000000e000fc01fff01ff9e03f807800ffe00ff3c07f000d81b1b41a7400cc001b036fe83ee80198003606c6d069d
  | 2, 0 => 0xe03f8006c0dbfe0fba0066000d81b1b75a7f80fe01ff03f06030280000000006c60069919b36506f600dbad3c3366caf21249b75a8387fe061f0c0ffffffffffffffe07ffffffd
  | 2, 1 => 0x3f8006c0fcda0fba007fff0d81f9b41f74000181e0c3ff863fdffffffc000006d0680003fff8000fc01ff87c07ff30000000000007f0019fffff00001f801fffc3e1fe0007c5
  | 2, 2 => 0x7ffffc000001fffffffffffe3be09b87fe061f0c0078fe2ffffc0000001ff07c0003fffffff00000ffdfc7ffcfff9f800000380fe001f0000780020f003f000000000000
  | 2, 3 => 0x1f807e7efefffbefffc07ff3ff81f8000003ff00006310038800c7fe03f000001fff800ffffffffffffffff81cfff37ff964e7ce59000fffe00fff0003e180003fc00001ffffff
  | 2, 4 => 0xfffffffffffffff07c0060c20c65863bf81c00fffe0003f3883ecfffffffc007ffffff9fe3ffffffffc0000003f80fffffff803e0fff80001fff00fff01f0001c3339d8f8ef8e6
  | 2, 5 => 0xffc0007fff03fff04c3366ca0dedb1b41a7400cd941b03636834e8c19b2037a6c60c69bfff3007fffdbfffd7e0066c20d81b1b75a7400f1e79cef8c77c13001e3cc319600cd607
  | 2, 6 => 0xffc38618c41ce3f1b43366ca0dedb1b75a1c00fffe0003f078fe2ff1fff3ffe7fffe7ff000078673be31dfe4fcf9937f2164e48e58066cd941bd8036e80f7ffffffffffff0e7fb
  | 2, 7 => 0x18336406f4d8da0d3a0078f3ce77c6380093fffffe1b0360000007fffffc000006dd6801e3f81f83c03e1c075ff80000001ffffe00466cd941bdb6c914b07ffffffc007e000000
  | 2, 8 => 0xe64c9a86f6db2452bfcce6caf213b648ba8780fe01e0000ff83fc0cdfbef3fffd8eff271fb37f7efefc0000000078f30c01863bfc1780ffe600000c77f80001980037b6c6d069f
  | 2, 9 => 0x787838ff01ce463366ca0dedb1831a6c60cd9000d3636e34d8fe03fc37f806df81efffc79ffffe31dfe4fcc9f3df2127e48a783800001ff000fffc1e73ffcdc3e5800f3804
  | 2, 10 => 0x1e3c7fff3fff1dfe4e0000f0c071c6039c8c7801f9e0f3fc00390801e3cf000718eff21ffc07e783cfc0000000066000de5b1b75a7c7ffffe00fff007fe1f33fffcc007e1007c1
  | 2, 11 => 0x1fffff8004fc000f83c387f0c1f1c6079c8c7801f800d3630634dffffc03fff80000000ffc0007fff00c180343066c80d81b1b71a7780fe01ff000ff801e7fe000000000000000
  | 2, 12 => 0x19b3650034d8dbad363c00fcf079f803180f87fe061f0c0f873fd83d98dbf65139d3164003c79e73be0e201b1fff8f3ffffc000000380ffe600000ff83e00019803f607e6d069d
  | 2, 13 => 0x19b3650034d8c18d363c00fcf079ffc000e3e6ff95ffdbf00000070ffc0c3e1fe0f1805e03ff9fffbffffffffc07f00ff81f803e0086600001bd8036e80f7fffc0000001fff800
  | 2, 14 => 0x1fff80003ffc01ff87ffffff0000063be00000f1e79c038c70392fffe3cfffff1ffff3fe03f806700e3fe0fca0078f331883e3bfc6380fe00000000000007338718f19621cd647
  | 2, 15 => 0x1e007e783cfc1e3009fffffffffe07fffffbff000000d00fffc0d00198000006c6d0699ffffffffffffe00ff3ffff00ff81f80000000000019cec0066803701fc03fe07fff07e5
  | 3, 0 => 0x1e3c7fff3ffc0000000060c2ce76063bf89860cc001bd3636e34ff0ffc0fffffe0f183fffc07e000003e1cf803000c8f069f9831a6f80fe01e403fc903f08cc032037b006dd69e
  | 3, 1 => 0xe64c9af90924dbad3fc380fc0f87f83c7f1400cc001b03630034c8fe03fc01ffe00f803ffffff800003e00f803000c8f069ffc01fe7fffffe0000000001f8c0032037a6c6dc69f
  | 3, 2 => 0x632031df00c0066c00de1b1b71a7c60019000d36f863ed8fe03fc01f8000ffc3fffffffffffcda0d3bc07800ff81c7fc1cf47f01ffff03f007c1ef0003fffe001ff003c
  | 3, 3 => 0x198c9a86f624dba2bc006600fd81ffc01fe7f80001fffc0fffc1f001e3cf01c7180e723003f81fffffc00007e3c00fcf00007c39fe000fffe0003ffffc1f00000000006df007d9
  | 3, 4 => 0xfff36506f6dbfffd3fffffff0dedb7ffff7ffffffe00000c703807fe0003fff81fff97e19800006f6d8dbad3e3366ca0ded81b75a7ffffffe1bdb636eb4ff3264d7c84ff922961
  | 3, 5 => 0xe1ff8187c3033e72c83366cacfffb7bffaff87fe061f0c00688020000003c8493ffffff0000787800ffe1cff2007fff000000001f03ff01fffffc0fffc1f0fe000001f8000f802
  | 3, 6 => 0xc18e109230452403366ca0dedb1801a67ff0e186310730804c0cdfffc37b7e6dd7dfffffe57ffffc000000007f000001f8001f0466cc001b03636eb4e8cd9b2837b6c6dd61f
  | 3, 7 => 0x3ff9e73bff1dffcffffffffffff9b75a7c7801f9fcfffff7fffffffc03fe07ffffffdffffff800003ffff820000000001fffffffc00fc019f03ef783def33e7dff9df39eff67
  | 3, 8 => 0xffc38618c400e201b1ffffff000807ffff007801f9e0f3ff873fd8cdfbef3fffdefffbfe00c807900272402c1c07fc2ffe5ffff5ffc7fcdfe1bff636ff4f8cd9b283fbec6dd69f
  | 3, 9 => 0xe64000790903245041ffff00fffffffffffc000001ffeff00001fffffffffe07fff07fdffc0007fff03ffffffcc1934f2104e488583e6ff95ffdbfffebfff01ffcfffdffff07fd
  | 3, 10 => 0x19b36506f6d8dbad3e3c00fcf079ffc39aec7f0018001000000007ffffffffffe000001ffc07e7ffffffffffe3366ca006801b75a6866cd940003636eb4cfff9b2800001fffe80
  | 3, 11 => 0xfe3ffe000003ffcf81ccff35ff93fffcbff47801f800f000070017fffffc00001fffffe1e00007800ffe1cff23f80ff007e0003400be6ff95ffdbfff83fe8f1e3fff9ffffeffff
  | 3, 12 => 0xffffff800000c18d003f7eff000007ffff03ffffffe0f00fffffd7ffffffffffe60c69b003c798000e0000e023c66fcfdf9fff79fff99326be4249ffffff8cdff2837b7e6dd7df
  | 3, 13 => 0xffffff800003ffffc1c3fff3cff7c63ffc9c00f0061c0c0070c027fe03f3fff81fffffefff3657fffdbfffd7e3c00fcf079ffc39feb80fe07ff03fff83fefffffcc00001ffffc0
  | 3, 14 => 0x3fffff63c0000f07800000003ff0001fffc0fffc1f0ff9bfc37fec6dd69f1e007e783cfcc00d323fffff007e0003e00bfffffffffff00000000003cf39d818ef826
  | 3, 15 => 0xe03f807fc0fffe0e7bc07fffff81fffc1ff7fffffe00000ffffe07ffffffc1e7fffffc0003c798632031dfe0dff8000fdfc07ffe0f866f1e79fff8f7ff9f8000000319000cd006
  | 4, 0 => 0x1e3ffff83cffe1cff60000fc0001f8001f0799326be4249c97cb1000000000001ffffff1fb37f7efefffbefffff80fcf079ffffffec66cd941bcb636eb4ffffffffffffff0e03a
  | 4, 1 => 0xe04c808101000410003f80ff007e064be58806cc041b0b6368b4ef01fc03fffffff07ff0000007ffffc00004fffffff000000001f007801f9e0f38f873fdffe03f3ffffff0e7fb
  | 4, 2 => 0x3fff8000fc000f83f37fcaff81ffff5ff40001f9e003ff803fcf01fc03fe07fffffffe64c18f90923245241c06600ff81b7fc1af47801f9e0f3fffffff800000000001f0e7fb
  | 4, 3 => 0xfffffffffffc1e3009fffffffffffe381c9400f1e7fcef9c77f93ffffffffffffff003cffc00618c41ce201b0330000cffe01b740787801f980f3ef873fdffffffffffffffffe7
  | 4, 4 => 0x19806406f6d8c18d36007e00ff81fffc1ff47f01ffe0ffff873fdffe64d7fff93fff97ee1ff8187c3001e30083366ca0dedb7fffffc0000000000036eb4fffe0003fff81ffe03e
  | 4, 5 => 0xffffff800003ffffbe00000000000003e00bfffffffbfbf0000007fe1c30c620e7000d8003c798000031dfe4fffff0f0f8e003c60139902086000108002073264d7c0413922960
  | 4, 6 => 0xe64c9af900272452c1fffffff079ffc39fec00f0079cec0c77c130000003ffffe0007ff000c9a8000240002803c00c8f079ffc39fec7fcd941bff636ff4ffff9b2bfff81fffebe
  | 4, 7 => 0xffffffffffff1dfe01c3ff03ff87fffc7ff400fffe0003f0000007fe03f3ffffffff83ee64c9af93f272452c43366c80dedb1b75a7f99326be4249c900b00ff9bfc37b6c6dfe9f
  | 4, 8 => 0x3c79e73be3fffffe3f80fc007e0003e00b870e00030000080000fe03ffc9f9200f822e033007fc0fffe0ffa000000fffffe48a5fc00f1e79cef8c77ff38fc03fbc1f7ff0f7fb
  | 4, 9 => 0x1fc07f87ff0001f00dff8000ffec07ffe0f8000001fffff00001f701fc03fe07fff07fde00000790003240041ffe6fe000007ffff0387fe061f0c0078c027ffe3fc00001ffffc0
  | 4, 10 => 0x19b36506f6d8dbfd3fff8000fffe07ffe0fbfffffffffffc914b073264d7c8492000000fff3657fffdbfff07dfffffffffff80000007efdfffffff000000001fbef39dfd8effa7
  | 4, 11 => 0x3ff9e73be31dfe4e3366020dec01b740787ecdfc00000fefbe07fe0003ffffffff83f0000007fff0000007dfffffffffff8001f0466cd841bdb636eb4f8fe03fc01f800ff806
  | 4, 12 => 0xffffff8000ffffff823f80fcf079ffc39fec00f1e79cff8c77f93800000000001922960fffffffff6fc000001ff8000fffe07ffe07bff0001fff00fffc1f7cdff2bffb7e6dd69f
  | 4, 13 => 0xffffff80000001f00000070c00003800030000ffff9ceffc77f93ffffff000001ffffc0ffc0007fff03fdf07dff8104fffe0fffe1f800000000000ff83fef001c00c600e7100d8
  | 4, 14 => 0xfff0617fffc3fffc7e000000007e07fffffffffffffffff007c01701fc03fe07fff2ffdffc0007fff03fff075c07f00ff81fffc1ff466c0001bdb036eb0fffe0323fffedfffebf
  | 4, 15 => 0xe03f807f00fffe0ffbc00000f001fffc1fe47ffffe1bfff36ffefff1fff3ffe7ff0e7fbf980007fff03fff07dfffffffffffe039c8c66cd9400000000000001ffff39df18effe7
  | 5, 0 => 0x7ffffc00003e007800fe01fff81ff400fffe0003f000340801e3ff39dff8effe7ffffffffff03ffff80337fcb0dedb1b75a7c7801f800036f873ecffe1c00c620e7100d8
  | 5, 1 => 0xffffffe7fff8000001f07fc8ffe9ffff1fff80fe01ff03ff783de8000000000007100d8fe3ffe7fc0ffffcffbf37ffb000007ffff03ffffffe4249fffff073264d400001922940
  | 5, 2 => 0xffffff800003fffff7ffffff0069b7ffff6ffffffe00000ffffe00cd9b2837b6c6dd69fffffff8000001e30003000c80069b000000066cd95fbdbffeebfff3264d7c84939f3964
  | 5, 3 => 0xe1bf8107c2001e2009ff8000cffe07ffe0f87801f9e0f3ff873fdffffffc00001fffffdffff807ffffffff07df37fca000007ff5f0399326be4249c114900c003e3c1e7ff0e7fb
  | 5, 4 => 0x7e000000000007ffff7c6601901bdb636e80f0f003f3c1a7ff0e7fbffc0007fff03fff0780078f3ce77c63bfc9c66cdf61bff636ff4f8f003f3c1e7ff0e7c0
  | 5, 5 => 0x1f807f003e0001e005c07ff3ff81fffffff400fffe0003f0003e0fffffffffffffff80019b36506f6d8dbafbe0078ffce77c63bfc9ffffffffffc0fffc1f701fc03fe07fff06bd
  | 5, 6 => 0xffffffffc003fffff9cc9935f2120648a58387fffe1f0c0078c020f00003c1e7ff007f9003f818000000000003366ff0dedb1b75a7f87fe001f0c0078c0270ffc0c3e1800f0004
  | 5, 7 => 0x1e007e783fffe1cff7ff8608318831c4026000fffe0003f0003e0801fffc0007f922fe1fffffffffffc000005ff870c318839c4006066fdf61bdb636eb4fffffffc00001fffe80
  | 5, 8 => 0xfffffffffffffe0f803300c00ded81b7587c7ecdfdfbfbf36eb4ffcc0003ffb01ffd03e19b30006f6d8dba03dcc9935ff964e48a593ff0e186310738806c701fc03fe07ffe07fd
  | 5, 9 => 0xffff807fff03fffffdfffffffffff8000003fffffe00000ffffe00f003f3c1e7ff0e7f9e03f807fc0fffe0ffa3f80ff00000003e0007f01ffe0f3ff87ffdf000003fe07ff007f9
  | 5, 10 => 0xfffff9fffffc000001f3ffcb0fefb1bf7a7c06cc041b0800688020ffe3ff39ff18eff27000079803b0001f0040c0034f011ffc09fe400000000000fffc1f001fffc0006c0007c1
  | 5, 11 => 0x19f36586f7d8dbbd3e3c00fcf079ffc3ffec7801ffe0f3ff873fd801e3cf39df00cd0060000007ffffc1e307fffffffffffb000000380fe01ff27fff83fe8fe03f3c1ffff0fffb
  | 5, 12 => 0x1fc07f80360001f0043366ca0dedb1b75a7b80fe01ff03f30034c8cd9b2837b6c6dd69fffc0007fff03fff07c3c00fcf079ffc79fefff0001fffc0fffc1f701fc033e07dff07fd
  | 5, 13 => 0xffc0007f3f03fff07c0000000f8600000013ff0001fffc0fffc7f73264d7c8493922fe1e03c007fc0fffe0ffa3c00f0f079ffc39fefff0001fffc0ffe81f70ffc0c3e0000f1804
  | 5, 14 => 0x19b06506f6d8dbad3fc3ff030f86003fe0187ecdfdfbfbff873fd8f003f3c1e7ff2effbfffffffffffc000009fc7f00fff9ffff9fffff0001fffc0f7fc1f0f003f3c1e7ff0e7fb
  | 5, 15 => 0x19b3657ffffcdbad7e0000000dedb000007c66c1841bdb036e80f7fe1c30c600e7100d819b36506c000dbad39fffffffff9f8000003ffffffff03fffffe07cdffefffffe000000
  | 6, 0 => 0xe64cfff909272452c1ccff37f2124e48a58066cd941bdb636e34ff01fc0c3e1800f18040000007ffffc00007bffffff0dedb7ffff0066fffe1bdbf36eb4fffffffc000000cd600
  | 6, 1 => 0xfff3657fffd8dbad3fc3ff030f8600386013fffffe00000ffffe00cdfb2c3fbec6fde9fffc38618c41c0000003f80ff00780003e008000001fffff00001d8cd9b2837a6c6dd69f
  | 6, 2 => 0x19806500360001a004007efb0001f0001e07fffe01fffffff83fef0ffc0c361000f1804ffff81ffff03fff07dc380000f86003c6013ff0019fffc0fffc1f0cd9bf837b7e6dd7df
  | 6, 3 => 0xffffffe73b03ffffcc0000ff000000000003fffffffffff00001f801fffc0007e0007c10033650000d8000d02337fff0dedb1b75f7c7ecdfc1bfb636fb4f801e3cf3fdf18eff27
  | 6, 4 => 0x19bf7d86f6f8dbaf3ffc7ffffffffffffffc000001fffff00001f8cd9b2837b6c6dd680e00c98f909272452c1cc9935f2124e40858000f3ef9cef9c77fb38cd830837b006dd61e
  | 6, 5 => 0x19b36506f6d8dbad3fffffff00000648a503fffff9fffff000000001e3cf39df18fff271fc07f803f00000000000000f21248000083fffffe00000f7ffc0001e3cf39df19eff67
  | 6, 6 => 0x1f80007fff03fff07dcc9935fffffe48a5fffffffe00000ffff80701fc03fe07fff07fdffffffe73be31dfe4fffffff000007ffff0bfffffe00000fffff3f01fc03fe07fff07fd
  | 6, 7 => 0x7ffffce201ffffffca000007ffff00070006000c0000c000f003f3c1e7fe0e7bb19b36506f6d8dbad37fffffffffff800009ffffffe00000fefbe07fffffc00001ffd7c0
  | 6, 8 => 0x673be000004e007ff30001f8001f047e0001fbf80fef81f7fffffc00001ffe7c019b36506f6fcdbad3fffffff000007fbff0380fe0000036ff83ec8cd9b2837b6c7dd6df
  | 6, 9 => 0xffffff800003ffff81c07f00ff81fffc7ff7fffffffffff0000000cd980037b006dd69effffff87c303ffff89c3ff030000003c60006600001bdb636e80f801e3cffffff8eff3f
  | 6, 10 => 0x1e007e783cffe1ce77fc99fdf27bffcbbfec180069e0209c810b07fe0003fff81fff83ee03f807fc0dbfe0ffa3c0000fe7e07fbe0fbfffffe00000c073807ffffffffdfe000000
  | 6, 11 => 0x1fc07f803f0001f0040078f3ce77fe3bfc9fff0001ffec0fffc1f7ffffffffffe6dd680ffffffff3ffc0000003300000dec07bfe0787fcd9c1bdb636eb4fffffffc00001ffffc4
  | 6, 12 => 0x1fb37f06f6dbfbefbe3300c80069b1b75a6ffffffffffff066b038fe03fc01f8000f802ffc38600c418e201b0001831ce76463be49866cd941bdb636800e7ffffffffffe000000
  | 6, 13 => 0x3fffffffffffffffff800008380fe01ff03fff83fe0cd9b2837b6c6dd69d1fc07f803f0001f0040000000000003c6013fffffe00000f87000701fc03fe07fff07dd
  | 6, 14 => 0x31dfe4e3366000dedb1b41a747801f9ffffff873ff8000003c1e7e00003bfe3ffe783cffffcff7cc8034f2124e48a5807801f9e0f3ff873fdfff9bfbffffe000000
  | 6, 15 => 0xfe3ffe7ffcfffe0ffbc3ff030ffe003c60187801f9e0e3ff873fd8f003ffc1ffff0fffbffc0007fff27fff07df37fca0dedb7ff5f7c0000006310700000c701fc03fe071ff07fd
  | 7, 0 => 0x1fb37f06f6d8dbad3fc3ff03ff96483c609380fe07ff0ffff8ffef01fc03f607fff07fd000000000000000f823366ca0dedb1bf7a7f80fe01ff03ffe83fe800000001f80000002
  | 7, 1 => 0x3fff8000fc000e03ffffff000007ffff63ffffffffff80000007fe0003fff81fdf03e19b36506f6d8dbad3e000000000007fffff7f801f9fff3ffff3ff8fd9bfbc1e7ffdf7fb
  | 7, 2 => 0x19b3650636d8dbad3e0000000f8607fffffffffffe00000ff800003200d400480002800e03ff87ff8ffffcfffc07f00ff81fffc1fe7fffffe00fc0ffffe17fffffc01a6c000000
  | 7, 3 => 0x1e007e783cffe1cff7ffffffffffffc39f0380fe01ff0ffff83fe8000003ffffe00f83f000000000003fffffc007ffff213f8001f847801f9e4f7ff873fdf00000000001ff0000
  | 7, 4 => 0x7ffffc00007e3c00fcf079b7c39fefffffffff0000000000cd9b2837fec6dd69fe1ff8187c300000001ff870c300839c40360000001ff03f00001e800000000001ffffff
  | 7, 5 => 0x19b3e706f6dcdbadbe0000000001f8000007ff00019cec0fffc130f003f3c1e7ff0c7fbe64c9af909272450403c00fcf079ffc39f6c7901fbe0f7ff877fdf326403c8493922960
  | 7, 6 => 0xe07f80ffc1fffe1ffa3366ca0dedb18300687f01fe00fc00070017ffe3ffffffe000000fffffff83c000000003366ca0dedb1b35a7c0001e1e0e3ff803fc800000000001ffffc0
  | 7, 7 => 0x1e0000000003e1c001fffff3fffffffffffc78f1fffcffff873fdfffffff3fffdffffff19bf7d86f6dbdfff3e3000f8c079f7839eec66fdf600000f7ffc07cd9b2bffb6dffd6bf
  | 7, 8 => 0xffffffffffffdfff7ffff8f3ce77c7fffc9c66cdf59bfbef6fbdf8cd9b28319606dd6871e0078783ce3e1ce77ff870c000001c4030078c1fdf8fbffe7bff8f003f301c71f0e7e3
  | 7, 9 => 0xfffffffffbfffffffe330608018831840263fffffffff3ffffffffcdffeffffffffffff1830650636d8d9ad3fffffffce77c7ffff03ffff95ffffffffffffffffffffffffffebf
  | 7, 10 => 0x1e3c7fe73be3fdffcfffffffffffb7ffffffffffffffffffffffdfffffffffffffffffd1fbf7ffffffffffffffff8f3ffffc7ffe0f866fdf79fffe36eb4ffffffffffffffdf7ff
  | 7, 11 => 0xfffffffff6fffffffffffffffdfdfffffffffffffffffffffebff8c003200000060c6801e3c79ff3fe3fdfe7ffff8fffffffffffffc780191e0f36f8735dfffffffffff1ffffff
  | 7, 12 => 0xfff37f7fffffffffffffffffce01c7ffff97fffffffffffffffefffffffffffffffff3ffffc79800003fffe01ffffff0c6587ffff1ffffffffffffff7fff8f1e3f3f9e7ffee7ff
  | 7, 13 => 0x1e000618041ce001b1fff8f3fffe07fffcfbfffff9fffffffffffffffffffffffffffffffffffffffffffffffff80f0ffffc7fffcfc78f1fe00000ff7fe00cdfb2b3fb7defd7bf
  | 7, 14 => 0x1e3c7ff83cfffdfff7ffffffffffffff9ffffffffffffffffffff7fffbefffffdffffbf183c7de73ffbddff7ffff800ffffc7fffcfffffffffffffffffff8cdfbef39df1efffa7
  | 7, 15 => 0x1fffffffffffffffffffffffffffffffffff8fd9b2bf7f6dfdf6bfffffffe038e3ffffc7ff7ffefffdffffdfffffffff9cef80000007fffffff9fffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea51ffff4bfff47e95f8f3ce77c6bbfcbcc4cc90bb53676a35f9cd9b2977b6cedd6bf9415ae7a54ffe88ffef7d4a3dffe97bfe8fcc4cc90bb53676a35fffffffead5db5bbdc0
  | 0, 1 => 0x4ae851e73b435df45e7344825dec93b748fffffffffffffaddee87fffffffffff5bbdd0ffffffd5abb7ffff8095f0e3ce7786bbf8bcc48800bb51276a11fffffffffffff5bbdd0
  | 0, 2 => 0x9415ae7a54ffe88fffea7f5cffa9fffd1ffd2ba1479ced0d77d179cd120977b24edd23f9e15fe7a7cfea14ba1ffffffab576fffff03ffa947fffd2fffd1fcf0aff3d3e7ff4e7ff
  | 0, 3 => 0x4afc79e73be2157a01282b5cf4a9ffd11ffcc4cc90bb53676a35ffff528ffffa55bb81039b2612ef6c9dbac7fffffffab576fffff03ffffff56aedffffe07ff528ead581fffa00
  | 0, 4 => 0x8b0612632c159ac5e95d0a3ce7686bbe8bce68904bbd9276e91ffa9fd73fea7f5b05d0f52a007fd44ab600207344825dec93b748fe7857f9e9f3ffa73ffca0ad73d2a7ff447ff
  | 0, 5 => 0x9c15ee7a74ffe98fffffd4a3fffe97ffe8fe5056b9e953fa802e84f0aff28145bf4e7c04ae851e73b435df45e7344825dec93b748fe7857f9e9f3ffa73ffbdf528f7ffa5effa3f
  | 0, 6 => 0x7bff7deffffbdfff7f3c2bfcf4f9ffd39ffe500001e9512fa211f9cd9b2977b6cedd6bfb537ae7ed4fffa8ffe30008054e8939308fc00000000000522117da8bd70c625e5105d0
  | 0, 7 => 0x3132202ed4c9da8c7fbdfbfffefffffbfffd2bf1e79cef8d77f97b5f528c2d5800bb800f53fae7fd4fffe8fffea7f5cab016ffd1f012ba1479ced0d77d179cd120977b24edd23f
  | 0, 8 => 0x30202610c1588c5fea7f5cffa9fffd1ffc000000a951200001f9c9120177a24edc23f39b2612ef6c9dbac7e6266485da9b3b51afffffffffffffaddee83df528f7ffa5effa3f
  | 0, 9 => 0x9e00507a7c4be9c47fffd4a3fffe97ffe8fed40e18631072880687ff528ffffa5fffa3f9415ae5000b7e88f81ffd4a3fffe97ffe8fce68904bbd9276e91fe76effe895db12bdc0
  | 0, 10 => 0xfffffffffffeb77ba1ffd4a3fffe97ffe8ffd4a801ff512ffa11f9cd9b2977b6cedd6bffffffffffffeb77ba0002b5c0001680017027857f9e9f3ffa73ffffffffead5dbffffc0
  | 0, 11 => 0xffffffd5abb7ffff801580a300560002e00319326b442498914a07a9fd73fea7fff47fff53fae7fd4fffe8fffea7f5cffa9fffd1f425056b9e953ffa23fffa9fd73fea7fff47ff
  | 0, 12 => 0xc64c9ad10926245281ffffffab576fffffbce4cd90bbd3676e35ffff528ffffa5fffa3fffea51ffff4bfff47e95f8f3ce77c6bbfcbe7857f9e9f3ffa73ffa01e14338871ae472f
  | 0, 13 => 0x2a544800007f282b5cf4a9ffd11ffdefa947bffd2f7fd1fa57c38f39de1aefe2f39b3652ef6d9dbad7e0000000000029108bfd4feb9ff53fffa3fffa9fd73fea7fff47ff
  | 0, 14 => 0x1811642a74d9c98d7ffffffffffffd6ef743ffa947fffd2fffd1fffffffffffff5bbdd09e15fe7a7cffe9cffe00000054a8929108fd00f0a19c438d72397ca0ad73d2a7ff447ff
  | 0, 15 => 0x4afc79e73be35dfe5ec3d4030b06002c60012ba1479ced0d77d17fff528ffffa5fffa3fffffffd5abb7ffff807364c25ded93b758ff3b214744ac0895c005a9bd73f6a7ffd47ff
  | 1, 0 => 0xfffffffffffffffffe734482094403b74803fffffffffffaddee8257428f39da1aefa2ffffffffffffeb77ba13c2bfcf4f9ffd39ffce6cd94bbdb624ca48056028c01580a4fa2f
  | 1, 1 => 0x4afc79e73be35dfe5e9590a30256000ae000e6cd94bbdb676eb5fffffffead5dbffffc039b3652ef6d9dbad7ffffffffffffd6ef741aca94016a0005d000632edf6884db122dc0
  | 1, 2 => 0xffffffffffffffffffffd4a3fffe97ffe8fd2bf1e79cef8d77f97cf0aff3d3e7ff4e7ffc64c9ad10926245281fff6ebffffb56ef243ffa947fffd2fffd1f9cd9b2977b6cedd6bf
  | 1, 3 => 0x14286210e3488e5ec3ff5f0b07682c7703ffffffdeefdfffff7a57e3ce295d1aeff004afc79ef7feb5dfe7fea7f5cab016ffd1f027857f9e9f3ffa73ffbdffbef7fffd4bbd90
  | 1, 4 => 0xb537ae7ed4fffa8ffe95f8f3ce77c6bbfcbce6cd94bbdb676eb5fe7666de8959312b9404afc79e73be35dfe5f3c2bfcf4f9ffd39ffffff9e7ffffaffff9fef7effffbffffeffff
  | 1, 5 => 0xcc8ccb51222625228095f8f38a57442af403fffffffffffffffff989992024048ed468039b3652ef6d9dbad7f3c2bfcf4f9ffd39fffffa947fffd2fffd1f9cd9b2825148edd680
  | 1, 6 => 0xffffffd5abb6b77b8095f0e3ce7786bbf8bfffffff56aedffffe0257efff39dfbaeffef4af871e73bc35dfc5e7366ca5dedb3b75afe7857f9e9f3ffa73ffa57e3cf39df1aeff2f
  | 1, 7 => 0xffffffffffffffffffea7f5cffa9fffd1fffffffff56aedffffe07fffffffffffffffff39b3652ef6d9dbad7eb0b2c956ebb39b3afc2b014600ac0005c003dffbef7fffdefffbf
  | 1, 8 => 0xffea51ffff4bfff47f3c2bfcf4f9ffd39ffe7057b9e9d3ffa63ff9cd9b2977b6cedd6bf337334aeddd9dadd7e002b5c00016a911fbffffffffffffffffffa57e3cf39df1aeff2f
  | 1, 9 => 0xf53fae7fd4fffe8fff3c2bfcf4f9ffd39ffd2bf1e79cef8d77f97fa9fd73fea7fff47ffffea51ffff4ab77021fffffffffffffffffce6cd94bbdb676eb5fcf0aff3d3e7ff4e7ff
  | 1, 10 => 0xffea51ffff4bfff47e95f0e3ce7786bbf8bcef8946bbfd276fd1f800ad7152a7e0005ff9e15fe7a7cffe9cfffffffffef77efffffbfffa947fffd2fffd1fb0f500d7eba40b183f
  | 1, 11 => 0x3133242ed4d8920921fffffffffffffffffd2bf1e79cef8d77f97fff528ffffa5fffa3ffffffffffffffffffe7344825dec91264042d41e386310f2880e87a9fd73fea7fff47ff
  | 1, 12 => 0x61ea01858300163001ffd4a3fffe97ffe8fc00000000000522117a57e3cf39df1aeff2f4afc79e73be35dfe5e7344825dec93b748ffffa947fffd2fffd084e0af73d3a7ff4c7ff
  | 1, 13 => 0x9e15fe5028b7e9cf81ffd4a3fffe97ffe8fce68904bbd9276e91fffffffead5dbffffc09e15fe7a7cffe9cfffea7f5cffa9fffd1fffffa947fffd2fffd1fffffffead5db5bbdc0
  | 1, 14 => 0x39b3652ef6d9dbad7e6266485da9b3b51affd4feb9ff53fffa3fffa9fd73fea7fff47ff9e15fe7a7cffe9cfffffffffab576fffff027b57ffe9ffffa7fff856028c01580a4fa2f
  | 1, 15 => 0xfdbfef7ff6ffffaffe00000054a892910843fffffffffffaddee84a6ad7fd2bfff45ffff53fae7fd4fffe8fffea7f5cffa9fffd1ffed4deb9fb53ffea3ffda9bd73f6a7ffd47ff
  | 2, 0 => 0xf53fae7fd4fffe8ffe6266485da9b3b51affd4feb9ff53fffa3ff880892152a6ce446bf39b3652ef6d9dbad7e7366ca094523b75a0187a806160c057ad17ffffffffffffffffff
  | 2, 1 => 0x3137ae2ed4fdda8ffe626f5c5da9fbb51ffe7057b9e9d3ffa63ffffffffead5dbffffc00015ae0000b4000b81ffffffab576d6ef700000000a951200001f800ad700005a0005c0
  | 2, 2 => 0x2a5448000021fffffffffffffffffd87a806160c0058c007fffffead5dbffffc00015ae2a54fc000bfffe7ffcfff9fd6e974184a800160000580004f0aff28145b50a5c0
  | 2, 3 => 0xbfb7ff7efefffbeffffffffffffffd6ef742d40800631022880087fffffead5dbffffc0ffffffffffffffffa1cfdd37ab164c6ce5000056b80002d0002e0000000000000a4422f
  | 2, 4 => 0xfffffffffffffffffe95f0e3ce7786bbf8bc0056b80002d0002e07ffffffffffffffffffffffffffffeb77ba01580a354fe9002e0fffca941fff12fff11fa574ebf39dabaefaef
  | 2, 5 => 0xffea51ffff4bfff47e7366ca5dedb3b75afcc4cc90bb53676a35f9c99b2177a6cedc6bffffb75ffffdbfffd7e7366ca5dedb3b75afd2bf1e79cef8d77f97a57e3cf39df1aeff2f
  | 2, 6 => 0xb5038618c41ca201a07366ca5dedb3b75afc0056b80002d0002e07f9fff3ffe7fffe7ff4afc79e73be35dfe5f8d9937a2164c48e500e6cd94bbdb676eb5fffffffffffffffffff
  | 2, 7 => 0x3933642ef4d9db8d7e95f8f3ce77c6bbfcbffffffffffffaddee87fffffead5dbffffc09e00507a7c4be9c47fffd4a3ab5607ffe800e6cd94bbdb624ca487fffffffffff5bbdd0
  | 2, 8 => 0xc64c9afb5d6e2452ff8cb269a2132448b203d4feb9ff53fffa3ffbdffbef7fffdefffbfbfb7ff7efefeb36ba095f8f3ce77c6bbfcbfffffff56aedffffe0189992176a6ced46bf
  | 2, 9 => 0x9e15fe7a7cffe9cffe7366ca5dedb3b75afce4cd90bbd3676e35f9df128d77fa4edfa3ffffe79ffffebfffe7f8c9b3da2126c48a703ffa947fffd2fffd1fb1f508c2c5800b3800
  | 2, 10 => 0xdefdffff7ffffdfffe1428f0c471c6939cbe7857f9e9f3ffa73ffa57e3cf39df1aeff2ffffffffffffeb77ba07366ca5dedb3b75afc2b57fe00aed005ee0420ad708005a1005c0
  | 2, 11 => 0x15ae0000b4000b80562cf0c571c6979cbe7857f9e9f3ffa73ffffffffffffff5bbdd0ffea51ffff4bfff47e7266c85de9b3b71affd4feb9ff53fffa3fffff528ead5815bb800
  | 2, 12 => 0x39b3652ef6d9dbad7f3c2bfcf4f9ffd39ffd87a806160c057ad17d3d34daa45131931404afc79e73be2157a01fffcf3ffffd56ef443ffffff56aedffffe05a9bd73f6a7ffd47ff
  | 2, 13 => 0x39b3652ef6d9dbad7f3c2bfcf4f9ffd39ffff6ffbdffdbfadcae830f500c2c1800b1800ffffffffffffffffffea7f5cffa9fd6c1741efa947bffd2f7fd1fffffffead5dbffffc0
  | 2, 14 => 0xad5ff802bb4017b81ffffffab576fffff012bf1e79cef8d77f97ffff3cfffff5ffff3ff53fae7790f7fe8fde95f8f39adf56bbfc43d4feb95602dad82e04658719b1962bcd66f
  | 2, 15 => 0x9e15fe7a7cfea14ba1ffffffffffffffffffffa947fffd2fffd1f989992176a6ced46bffffffffffffffffffffffffffffffd6ef7412ba1479ced0d77d17fa9fd73fea7fff47ff
  | 3, 0 => 0xdefdffff7ffeb57ba095f0e3ce7786bbf8bce4cd90bbd3676e35fb0f500d7eba40b183fffffffd5abb7ffff81382bdcf4e9ffd31fff1076b94402d8902e01cd9b2977b6cedd6bf
  | 3, 1 => 0xc64c9ad109276cd6dec3ff5f0b07682c7700c4cc90bb53676a35f856028c0158000b800ffffffd5abb7ffff81382bdcf4e9ffd31fffffffff56aedaddef79c99b2177a6cedc6bf
  | 3, 2 => 0x4ae851e73b435df45e7266c85de9b3b71afe7057b9e9d3ffa63ff856028c0158000b800ffffffffffffffffffea7c50ffa9d7fd1cfc2b0146a9fd2005c1ffa95003fea25ff423f
  | 3, 3 => 0x39a6cb2ef66ddba6ff6a6f5cfda9fff51fffffa947fffd2fffd1fa57e3cf39df1aeff2f0000002a544800007f3c2bfcf4f9ffd39ffc0056b80002d5223f7ca0ad73d2a7ff447ff
  | 3, 4 => 0xfffb75ffffdbfffd7fffffffffffffffffffffffff56aedffffe07ff528ffffa5fffa3f39b3652ef6d9dbad7e7366ca5dedb3b75afffffffffffffffffffe3264d688493122940
  | 3, 5 => 0x61ea01858300163000f7f6ebdfffb7bffafd87a806160c0058c00000000000000a4422f9e15fe7a7cffe9cffe002b5c000168001703ffa947fffd2fffd1f856028c0158000b800
  | 3, 6 => 0x424c18c109220452007366ca5dedb3b75afed40e18631072880681cdbf7977b7eedd7fffffffffffffeb77ba0002b5c000168001700e6cd94bbdb676eb5f9cd9b2977b6cedd6bf
  | 3, 7 => 0x4afdffe73bf75dffdfffffffffffffffffff7bf7fffdfffff7fffffffffffffffffffffffffffd5abb7ffff800000000000029108bdc4fcb1bf53ef7a3dfe77e7dfb9df3beff6f
  | 3, 8 => 0xb5038618c41ca201a1ffffffab576fffff027857f9e9f3ffa73ffbdffbef7fffdefffbfc40c8a510026240281fb7fdeffedffff5ffcefcdd6bbff676ff5f9cd9b2977b6cedd6bf
  | 3, 9 => 0xc64810d10902245001fffffffffffffffffc000000a951200001fffffffffffffffffffffea51ffff4bfff47f8c1934a2104c488503f6ffbdffdbfffebffffffffffffffffffff
  | 3, 10 => 0x39b3652ef6d9dbad7f3c2bfcf4f9ffd39ffc000000000000000007fffffffffff5bbdd0fffffffffffffffffe7366ca5dedb3b75afce6cd94bbdb676eb5ffffdbaead5c9fffe80
  | 3, 11 => 0xff3ffe55a8b7ffcf81eeff7dffbbfffdbffc28014000a000050007fffffead5dbffffef9e15fe7a7cffe9cffe1580a300560002e003f6ffbdffdbfffebffef7effffbffffeffff
  | 3, 12 => 0xffffffd5abb7ffff81ffffffab576fffff03fffffffffffffffffffffffffffffffffff0014280000a0000a017e6ffcfdf9fff79fff19326b44249db35b79cdbf7977b7eedd7ff
  | 3, 13 => 0xffffffd5abb7ffff80d7fcf3cf77c6bffcbd03a006140c0050c007ffffffffffffffffffffb75ffffdbfffd7f3c2bfcf4f9ffd39fffd4feb9ff53fffa3ffffffffead5dbffffc0
  | 3, 14 => 0x148845f3c00a0f4f895428043ffa947fffd2fffd1f9df9bad77fecedfebf9e15fe7a7cffe9cffe1580a300560002e003fffffffffffaddee8257428f39da1aefa2f
  | 3, 15 => 0xf53fae7fd4fffe8fffea7f5cffa9fffd1fffffffff56aedffffe07fffffffffffffffd04afc79e73be35dfe5fffd4a3fffe97ffe8fdeff9e7bfffaf7ff9f845020931920acd22f
  | 4, 0 => 0x9e15fe7a7cffe9cffe002b5c00016800170319326b442498914a0000000000000a4422fbfb7ff7efefffbeffffffffffffffffffffce6cd94bbdb676eb5fffffffffffffffffff
  | 4, 1 => 0x4048008101000410001580a300560002e000c6cc94bb5b676ab5ffa9fd73fea7fff47ff0000002a544800007fffffffab576d6ef7027857f9e9f3ffa73ffffffffffffffffffff
  | 4, 2 => 0x15ae0000b4000b81fb7fdeffedffff5ffe5056b9e953ffa23fffa9fd73fea7fff47ffc64c18d10922245201ea7648ffa9b7fd1afe7857f9e9f3ffa73ff800000000000a4422f
  | 4, 3 => 0xfffffffffffeb77ba1fffffffffffffffffd2bf1e79cef8d77f97ffffffffffffffffffb5038618c41ca201a0f7d4a3dffe97bfe8fe7857f9e9f3ffa73ffffffffffffffffffff
  | 4, 4 => 0x39b3652ef6d9dbad7fea7f5cffa9fffd1ffe7b57ffe9ffffa7ffffff76dffffb7fffb7f61ea018583001630007366ca5dedb3b75afc00000000000522117fff528ffffa5fffa3f
  | 4, 5 => 0xffffffd5abb7ffffde000000000000000003fffffffffffaddee85a81c30c620e5100d04afc79c52ba35dfe5ec3d4030b06002c60021002084000108002063264d688493122940
  | 4, 6 => 0xc64c9ad10926245281fffffffffffffffffd2ba1479ced0d77d17800000152a2400003f00048a0000240002813c2bfcf4f9ffd39ffcefcdd6bbff676ff5ffffdbaffffedfffebf
  | 4, 7 => 0xffffffffffffffffa1ebff5fffaffffd7ffc0056b80002d0002e07fffffffffffffffffc64c9ad109262452807366ca5dedb3b75aff19326b442498914a01df9bad77fecedfebf
  | 4, 8 => 0x4afc79e73be35dfe5e1580a300560002e00084080002000008000056028c0158000b800f53fae7fd4fffe8ffe00000054a8900000fd2bf1e79cef8d77f97cf4affbd3f7ff4f7ff
  | 4, 9 => 0xac051802b00017001ffd4a3fffe97ffe8fc000000a951200001ffa9fd73fea7fff47ffc40800510002240001ffffffab576fffff0187a806160c0058c007fffffead5dbffffc0
  | 4, 10 => 0x39b3652ef6d9dbad7fffd4a3fffe97ffe8fffffffffffffaddee863264d688493122940fffb75ffffdbfffd7ffffffffffffd6ef743fffffffffffaddee8257ebef39df9aeffaf
  | 4, 11 => 0x4afc79e73be35dfe5e7344825dec93b748fefedffd52aadfefbe07ff528ffffa5fffa3f0000002a544800007ffffffffffffd6ef740e6cd94bbdb676eb5f856028c0158000b800
  | 4, 12 => 0xffffffd5abb7ffff813c2bfcf4f9ffd39ffd2bf1e79cef8d77f97800000000000000000fffffffffffeb77ba1ffd4a3fffe97ffe8ffffa947fffd2fffd1ffedff7bffb7fffd7ff
  | 4, 13 => 0xffffffd5abb6b77b8000030c0000280003012bf7ff9cefdd77ff7ffffffead5dbffffc0ffea51ffff4bfff47fffd5a7fffe9fffe9fc00000000000522117da81c30c620e5100d0
  | 4, 14 => 0xfffa71ffffcbfffc7e0000000000029108bffffffffffffaddee87a9fd73fea7fff47ffffea51ffff4bfff47fea7f5cffa9fffd1ffce6c984bbdb276eb1ffffdbaffffedfffebf
  | 4, 15 => 0xf53fae7fd4fffe8fffea7f5cffa9fffd1ffcefdffebbfff76ffffff9fff3ffe7fffe7ffffea51ffff4bfff47ffffffffffffffffffce6cd94128a424ca40257efff39dfbaeffef
  | 5, 0 => 0x2a544800007fa87b5cfea9fff91ffc0056b80002d0002e0257efff39dfbaeffefffffffffffffffffa07366ca5dedb3b75afe7857f9e9f3ffa73ffda81c30c620e5100d0
  | 5, 1 => 0xfffffffffffeb77ba1fa7fdcffe9ffff1fffd4feb9ff53fffa3ff800000000000000000ff3ffe7ffcffffcfffffffffab576fffff03ffffff56aedffffe063264d688493122940
  | 5, 2 => 0xffffffd5abb7ffffdfffffffffffffffffffffffff56aedffffe01cd9b2977b6cedd6bfffffffd5abb6b77b803022c854e9b1021242f6dfbdfbdbffeebffe3264d688493122940
  | 5, 3 => 0x61aa01058200162001ffd4a3fffe97ffe8fe7857f9e9f3ffa73ffffffffead5dbffffeffffffffffffffffffffb7fdeab456fff5f0319326b442498914a04f0aff3d3e7ff4e7ff
  | 5, 4 => 0x5e0000000000029108bce6cd94bbdb676eb5fcf0aff3d3e7ff4e7ffffea51ffff4bfff47e95f8f3ce77c6bbfcbcefcdd6bbff676ff5fcf0aff3d3e7ff4e7d0
  | 5, 5 => 0xa8051002a00016001fffffffffffffffffc0056b80002d0002e07fffffffffffffffd039b3652ef6d9dbad7e95f8f3ce77c6bbfcbfffffffffffffffffffa9fd73fea7fff47ff
  | 5, 6 => 0xffffffffffffffffff8c9935a2124c48a50187a806160c0058c004f0aff3d3e7ff4e7ff0000000000000000007366ca5dedb3b75afd87a806160c0058c0030f500c2c1800b1800
  | 5, 7 => 0x9e15fe7a7cffe9cfff6a06083188314402400056b80002d0002e0000ad700005a0005c0fffffffffffeb77ba16a070c318839440341effdf7bfffef7ffdfffffffead5dbffffc0
  | 5, 8 => 0xffffffffffffffffa07364c25ded93b758fefedffdfbfbffefbfffed520bffb25ffd23f39b3652ef6d9dbad7f8c9935a2124c48a502d40e18631072880687a9fd73fea7fff47ff
  | 5, 9 => 0xfffffffffffffffffffffffffffffd6ef743ffffff56aedffffe04f0aff3d3e7ff4e7fff53fae7fd4fffe8ffe1580a300560002e0027b57ffe9ffffa7ffffa9fd73fea7fff47ff
  | 5, 10 => 0xfffffffffffeb77ba0f3f6cb5fefb3bf7afc86880412080048800257e3cf39df1aeff2f0ac051802b000170012c2b7cf4b9ffd19ffc00000000000522117800ad700005a0005c0
  | 5, 11 => 0x39f365aef7d9dbbd7f3c2bfcf4f9ffd39ffe7857f9e9f3ffa73ffa57e3cf39df1aeff2f0000002a544800007ffffffffffffd6ef743d4feb9ff53fffa3ffcf6afffd3ffff4ffff
  | 5, 12 => 0xac051802b000170007366ca5dedb3b75affd4feb9ff53fffa3ff9cd9b2977b6cedd6bfffea51ffff4bfff47f3c2bfcf4f9ffd39fffffa947fffd2fffd1ffa9fd73fea7fff47ff
  | 5, 13 => 0xffea51ffff4bfff47e000000000000000003ffa947fffd2fffd1fe3264d688493122940f53fae7fd4fffe8fff3c2bfcf4f9ffd39fffffa947fffd2fffd1fb0f500c2c1800b1800
  | 5, 14 => 0x39b3652ef6d9dbad7ec3d4030b06002c6002fedffdfbfbffefbffcf0aff3d3e7ff4e7fffffffffffffeb77ba1fe7ffcfff9ffff9fffffa947fffd2fffd1fcf0aff3d3e7ff4e7ff
  | 5, 15 => 0x39b3652ef6d9dbad7e00000054a8900000fce6c984bbdb276eb1fda81c30c620e5100d039b3652ef6d9dbad7ffffffffffffd6ef743fffffffffffffffe87fffffffffff5bbdd0
  | 6, 0 => 0xc64c9ad109262452818c9935a2124c48a500e6cd94bbdb676eb5fb0f500c2c1800b18000000002a544800007fffffffffffffffff40e6dfbcbbdbf76ebffffffffead5dbffffc0
  | 6, 1 => 0xfffb75ffffdbfffd7ec3d4030b06002c6003ffffff56aedffffe03cfdb2d7fbecefdebfb5038618c41ca201a01580a300560002e000000000a951200001f9cd9b2977b6cedd6bf
  | 6, 2 => 0x88041002200012000002a58000160001603fffffffffffffffffb0f500c2c1800b1800ffea51ffff4bfff47ec3d4030b06002c6003ffa947fffd2fffd1f9cdbf7977b7eedd7ff
  | 6, 3 => 0xfffffff7bbf7ffffde000000000000000003fffffffffffaddeff800ad700005a0005c0001124000090000900736fde5dedfbb75ffceecdd4bbfb676fb5fa57e3cf39df1aeff2f
  | 6, 4 => 0x39b76d2ef6f9dbaf7ffffffffffffffffffc000000a951200001f9cd9b2977b6cedd690c64c9ad109262452818c9935a2124c48a5012bf3ef9cef9d77fb79cd930977b64edd63f
  | 6, 5 => 0x39b3652ef6d9dbad7fffffffab576d6ef703fffffffffffaddee8257e3cf39df1aeff2f0ac051802b00017000000000000000000003ffffff56aedffffe0257e3cf39df1aeff2f
  | 6, 6 => 0xffea51ffff4bfff47f8c9935f6badc48a5ffffffff56aedffffe07a9fd73fea7fff47fffffffff7bbf7ffffdfffffffab576fffff03ffffff56aedfffff7fa9fd73fea7fff47ff
  | 6, 7 => 0x2a544800007fffffffab576fffff00030006000c0000c004f0aff3d3e7ff4e7ff39b3652ef6d9dbad7ffffffffffffd6ef7ffffffff56aedffffe07fffffead5dbffffc0
  | 6, 8 => 0x22104000005e002b5c000168001702fe8945fbf92fef91fffffffead5dbffffc039b3652ef6d9dbad7fffffffab576fffff03d4feb9ff53fffa3ff9cd9b2977b6cedd6bf
  | 6, 9 => 0xffffffd5abb7ffff81ea7f5cffa9fffd1ffffffffffffffaddee81cd9b2977b6cedd6bfffffffd5abb7ffff80c3d4030b06002c6000e68904bbd9276e91fa57e3cf7bff5aeff3f
  | 6, 10 => 0x9e15fe7a7cffe9cfffbcbbfdf6fbffdbbffe181269402098810a07ff528ffffa5fffa3ff53fae7fd4fffe8fffbdd0a3fefe97fbe8ffffffff56aedffffe07fffffffffff5bbdd0
  | 6, 11 => 0xac051802b0001700095f8f3ce77c6bbfcbfffa947fffd2fffd1fffffffffffffffffd0fffffffffffeb77ba0f7d4a3dffe97bfe8fce6cd94bbdb676eb5fffffffead5dbffffc0
  | 6, 12 => 0xbfb7ff7efefffbeffe7366ca5dedb3b75afffffffffffffffffff856028c0158000b800b5038618c41ca201a095d8b3ce76c6bbecbce6cd94bbdb676eb5fffffffffffff5bbdd0
  | 6, 13 => 0x148845ffffffffffffd6ef743d4feb9ff53fffa3ff9cd9b2977b6cedd6bf0ac051802b00017000000000000000000003ffffff56aedffffe07a9fd73fea7fff47ff
  | 6, 14 => 0x148845e7366ca5dedb3b75afe7857f9e9f3ffa73ff800000152a2400003fff3ffe7ffcffffcfff8c9935a2124c48a5027857f9e9f3ffa73ffffffffffffff5bbdd0
  | 6, 15 => 0xff3ffe7ffcffffcffec3d4030b06002c60027857f9e9f3ffa73ffcf6afffd3ffff4ffffffea51ffff4bfff47ffb7fdeffedffff5ffc000000211020000087a9fd73fea7fff47ff
  | 7, 0 => 0xbfb7ff7efefffbeffec3d4030b06002c6003d7febfff5ffffaffffa9fd73fea7fff47ff0000000000000000007366ca5dedb3b75affd4feb9ff53fffa3ff800000000000000000
  | 7, 1 => 0x15ae0000b4000b81ffffffab576fffff03fffffffffffaddee87ff528ffffa5fffa3f39b3652ef6d9dbad7e0000000000029108bffcfff9fff3ffff3ffdfdbffbf7f7ffdf7ff
  | 7, 2 => 0x39b3652ef6d9dbad7e0000000000029108bfffffff56aedffffe0012008400480002800ff3ffe7ffcffffcfffea7f5cffa9fffd1fffffffff56aedffffe07fffffffffff5bbdd0
  | 7, 3 => 0x9e15fe7a7cffe9cfffffffffffffffffff43d4feb9ff53fffa3ff800000152a2400003f00000000000148845e002b5c0001680017027857f9e9f3ffa73fffa95002ac001ff4200
  | 7, 4 => 0x2a544800007f3c2bfcf4f9ffd39ffffffffffffffaddee81cd9b2977b6cedd6bf61ea018583001630016a070c318839440340000000a951200001f800000000000a4422f
  | 7, 5 => 0x39b3e72ef6dddbadfe000000000000000003ffa947deed0fffd17cf0aff3d3e7ff4e7ffc64c9ad109262452813c2bfcf4f9ffd39ffe7957fbe9f7ffa77ffe3264d688493122940
  | 7, 6 => 0xf57faeffd5fffe9ffe7366ca5dedb3b75afc2b014600ac0005c007fffffffffff5bbdd0fffffffffffeb77ba07366ca5dedb3b75afe7857f9e9f3ffa73ff800000000000a44200
  | 7, 7 => 0x9e0050502803e9c401ffffffffffffffffff7bf7fffdfffff7fffffffffffffffffffff7bff7deffffbdfff7e342af8d4f9f7939efdeffdf716aecf7ffc07eddb2bffb6dffd6bf
  | 7, 8 => 0xfffffffffffffffffffffcf3ef77c7fffcbceeddf5bbfbef6fbdf9cd9b2935968edd6af9e14787a7cebe9ce7f6a070c2100294403027ad7fdf9fbffe7bffcf0aff391c7bf4e7ef
  | 7, 9 => 0xfffffffffffffffffe620608118831040243fffffffffffffffffffffffffffffffffff18b1652e76d9d9ad7fffffffef77efffff03fffffffffffffffffffffffffffffffffff
  | 7, 10 => 0xdefdfff73bf7fdffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcf3ffffd7fffcfdeffdf7bfffef7ffdfffffffffffffffffff
  | 7, 11 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffff8c08b2001048e4c680defc79ff7febfdfe7ffffffffffffffffffe7845d1e9f36fa735fffffffffffffffffff
  | 7, 12 => 0xffffffffffffffffffffffffef77efffffbfffffffffffffffffffffffffffffffffffffffe79d5aba3fffe01ffffffef77efffffbffffffffffffffffffef1eff3fbe7ffee7ff
  | 7, 13 => 0x94018618441ca001a1fffcf3ffffd7fffcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcf3ffffd7fffcff7bf7ff54aedff7fe03cdfb6b7fb7defd7bf
  | 7, 14 => 0xdefdffff7ffffdfffffffffffffffffffffffffffffffffffffffffffbefffffdffffbf5afd7def7ffbddff7ffffcf3ffffd7fffcfffffffffffffffffffbdffbef3ddf9efffaf
  | 7, 15 => 0x1fffffffffffffffffffffffffffffffffffdfd9babf7f6dfdf6bffffffff7bbf7ffffdfff7ffefffdffffdfffffffffdeefdaddee07fffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 71 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 71 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1023 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 1023 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1023 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1023 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 29
  | 7 => 160
  | 8 => 90
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x6b1378d7143d0bd3
  | 6, 0 => 0xff873e38f8fc93e9e4791643dea8297cddd6be4ad9ebdf16d6e8eeb3c7203ea9c61212acc2c12d37af0d3f48a86766da97b460aa8e75521a83e51be5838976287cd609647a42825a6ffc36976f3ba5a8663350254f33e2233dce6b9b3b3b3a7e349bccf51ee9cfb81ee4a5a60302d9d0017201ca
  | 7, 0 => 0x78273e62744b2fc671b922286d25bd346bfb4b7e6770f19466dbb401640b0b2163e67dd563e0daa362feb19d5d8b50955d2251fb5b2597be5aa9b1995a85d80d53877f1851b27c0b508cb8124f794c924f29e0d14f18fda44cca61154be2eb4c44b8afa143c02be142158be13fa462ac3e06d4c33d459d153c5a87423ac8ab9f3a7ddcbe393eacb738548d8334169700341521d832607e9c31e7888830166e862dc2dfc42d3c4e342cb24ee02ba14e5f29d8b8d127b71d742616ccf42520698c24e08d7223d66c0121d7fe3c1c9b824016e0cb6b16d9da4613f7d32513a9910b10e8bd150ac65b2509568153079798d606059bde0508f76c02dd72760285c8da
  | 7, 1 => 0xcd12eb77cbf0bfaccb505e02c8395986c6ebced0c65511a7c4a68e92c11c134cbc6a13d8b6223002b5c738d6b5c72fceb44b4698b3bdce26b398956eb2ab3aa7b28eac9cb288bb04aff01394ada54cd5ac013418aa2adcf2a84c7657a7d3d57ba737b137a49e2640a46037bda4504e7ca2f4d02da257c8cfa0d8e4b19f22ad409ed0b86f9d5503c29cb6c41598cd057098b731ef9813b1fd9751a6df973c8cc7960e62e590a7af9c9066cae3901edd428f9cdb348f7a01798cd699228c5bedf6887a3a6285f34bf984bb531e848e986f83b5fb2482bdd06b829bc4ac7f34ac6f7f16c98d7d6d98b07c35fc257b694c667b256e8a7a7d515179f6d08478819ebb
  | 7, 2 => 0xff17005dfe2600baf8181159f746a627f72cb833f5edb246f5aa601df54c801ef53ae9b1f29d48ebefc8a02feb693e5beab87239e973ebefe772088ce11b01c6e084a31fdf5e8ecfdd85be9cdc48edbad972d370d7eff94dd7b78622d5411c2fd53a5323d3fe8630d1f036bad1172375ce7fff8fcdd59e19cdb5eb8acd78b763
  | 8, 0 => 0xbf932072bd803bb0b8d96746b87c35b6b2f317fab074c118aa179779a390573e9ea809f79d88b8ae9c2db84895cf9faa95a5e40293ed392e92e93b1e8ed83cbc8dbb17a3878bfb7783f51b857d7af2fe77e7dc9d769239d874c2d76b74b531aa73f5bfea71df65406be756ea64551b2861ea5a3f610435b357071c3855ca6f1f4b68370a493fdda94732c7a146710d2045189047412705513f2081f13d4653de3cecc7523b833cf4378e462f343d60ba2f2a78582efd20052c15bd4a28775138264ef7d72337f35b1795e89711f56dd8113370610fccaf800f3fa5900ebc67fb0dd52f760c0d30c8089092cb0833f081074f616d04d9263802aad2c502364b0c
  | 8, 1 => 0xff4ee851fdf36a02fbb07c3ffad91c3efa8ae9a3f9cf5244f98822def60d202bf4062968f3481209f11ca230ed407379eb937f53e682d354dfb9ecf3dd4e61d9d85ec19bd3803890d2cc32a8d12c9509cd087d4bcbf8a2e1cad798a1c7b2b977c28895cfc23db30d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3004000094100c025080250c0200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8
  | 6, 0 => 0x36d34da49b69a6d26d26d2
  | 7, 0 => 0x91c92492492492472471c724
  | 7, 1 => 0x9249249249249248e4924924
  | 7, 2 => 0x6a492492492491c924924523
  | 7, 3 => 0x91b9249248e4924924723724
  | 7, 4 => 0x9139249249247249248e3923
  | 8, 0 => 0x924924924924924924924924
  | 8, 1 => 0x924924924924924924924924
  | 8, 2 => 0x24924924924924924924
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 65 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 65 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1129 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 1120 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1129 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400)))) (range_split (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544)))))) (range_split (range_split (range_split (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)) (range_split (range_split z6_624 z6_640) (range_split z6_656 (range_split z6_672 z6_688)))) (range_split (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752)) (range_split (range_split z6_768 z6_784) (range_split z6_800 (range_split z6_816 z6_832))))) (range_split (range_split (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896)) (range_split (range_split z6_912 z6_928) (range_split z6_944 (range_split z6_960 z6_976)))) (range_split (range_split (range_split z6_992 z6_1008) (range_split z6_1024 z6_1040)) (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120)))))))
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
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2592 : ∀ i, 2592 ≤ i → i < 2608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2608 : ∀ i, 2608 ≤ i → i < 2624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2624 : ∀ i, 2624 ≤ i → i < 2640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2672 : ∀ i, 2672 ≤ i → i < 2688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2688 : ∀ i, 2688 ≤ i → i < 2704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2704 : ∀ i, 2704 ≤ i → i < 2720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2720 : ∀ i, 2720 ≤ i → i < 2736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2736 : ∀ i, 2736 ≤ i → i < 2752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2752 : ∀ i, 2752 ≤ i → i < 2768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2768 : ∀ i, 2768 ≤ i → i < 2784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2784 : ∀ i, 2784 ≤ i → i < 2800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2800 : ∀ i, 2800 ≤ i → i < 2816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2816 : ∀ i, 2816 ≤ i → i < 2832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2832 : ∀ i, 2832 ≤ i → i < 2848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2848 : ∀ i, 2848 ≤ i → i < 2864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2864 : ∀ i, 2864 ≤ i → i < 2880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2880 : ∀ i, 2880 ≤ i → i < 2896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2896 : ∀ i, 2896 ≤ i → i < 2912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2912 : ∀ i, 2912 ≤ i → i < 2928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2928 : ∀ i, 2928 ≤ i → i < 2944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2944 : ∀ i, 2944 ≤ i → i < 2960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2960 : ∀ i, 2960 ≤ i → i < 2976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2976 : ∀ i, 2976 ≤ i → i < 2992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2992 : ∀ i, 2992 ≤ i → i < 3008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3008 : ∀ i, 3008 ≤ i → i < 3024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3024 : ∀ i, 3024 ≤ i → i < 3040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3040 : ∀ i, 3040 ≤ i → i < 3056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3056 : ∀ i, 3056 ≤ i → i < 3072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3072 : ∀ i, 3072 ≤ i → i < 3088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3088 : ∀ i, 3088 ≤ i → i < 3104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3104 : ∀ i, 3104 ≤ i → i < 3120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3120 : ∀ i, 3120 ≤ i → i < 3129 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 3120 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 3129 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)))))) (range_split (range_split (range_split (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split z7_832 (range_split z7_848 z7_864))) (range_split (range_split z7_880 (range_split z7_896 z7_912)) (range_split z7_928 (range_split z7_944 z7_960)))) (range_split (range_split (range_split z7_976 (range_split z7_992 z7_1008)) (range_split z7_1024 (range_split z7_1040 z7_1056))) (range_split (range_split z7_1072 (range_split z7_1088 z7_1104)) (range_split z7_1120 (range_split z7_1136 z7_1152))))) (range_split (range_split (range_split (range_split z7_1168 (range_split z7_1184 z7_1200)) (range_split z7_1216 (range_split z7_1232 z7_1248))) (range_split (range_split z7_1264 (range_split z7_1280 z7_1296)) (range_split z7_1312 (range_split z7_1328 z7_1344)))) (range_split (range_split (range_split z7_1360 (range_split z7_1376 z7_1392)) (range_split z7_1408 (range_split z7_1424 z7_1440))) (range_split (range_split z7_1456 (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1568 (range_split z7_1584 z7_1600)) (range_split z7_1616 (range_split z7_1632 z7_1648))) (range_split (range_split z7_1664 (range_split z7_1680 z7_1696)) (range_split z7_1712 (range_split z7_1728 z7_1744)))) (range_split (range_split (range_split z7_1760 (range_split z7_1776 z7_1792)) (range_split z7_1808 (range_split z7_1824 z7_1840))) (range_split (range_split z7_1856 (range_split z7_1872 z7_1888)) (range_split z7_1904 (range_split z7_1920 z7_1936))))) (range_split (range_split (range_split (range_split z7_1952 (range_split z7_1968 z7_1984)) (range_split z7_2000 (range_split z7_2016 z7_2032))) (range_split (range_split z7_2048 (range_split z7_2064 z7_2080)) (range_split z7_2096 (range_split z7_2112 z7_2128)))) (range_split (range_split (range_split z7_2144 (range_split z7_2160 z7_2176)) (range_split z7_2192 (range_split z7_2208 z7_2224))) (range_split (range_split z7_2240 (range_split z7_2256 z7_2272)) (range_split (range_split z7_2288 z7_2304) (range_split z7_2320 z7_2336)))))) (range_split (range_split (range_split (range_split (range_split z7_2352 (range_split z7_2368 z7_2384)) (range_split z7_2400 (range_split z7_2416 z7_2432))) (range_split (range_split z7_2448 (range_split z7_2464 z7_2480)) (range_split z7_2496 (range_split z7_2512 z7_2528)))) (range_split (range_split (range_split z7_2544 (range_split z7_2560 z7_2576)) (range_split z7_2592 (range_split z7_2608 z7_2624))) (range_split (range_split z7_2640 (range_split z7_2656 z7_2672)) (range_split z7_2688 (range_split z7_2704 z7_2720))))) (range_split (range_split (range_split (range_split z7_2736 (range_split z7_2752 z7_2768)) (range_split z7_2784 (range_split z7_2800 z7_2816))) (range_split (range_split z7_2832 (range_split z7_2848 z7_2864)) (range_split z7_2880 (range_split z7_2896 z7_2912)))) (range_split (range_split (range_split z7_2928 (range_split z7_2944 z7_2960)) (range_split z7_2976 (range_split z7_2992 z7_3008))) (range_split (range_split z7_3024 (range_split z7_3040 z7_3056)) (range_split (range_split z7_3072 z7_3088) (range_split z7_3104 z7_3120))))))))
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
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1424 : ∀ i, 1424 ≤ i → i < 1431 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 1424 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1431 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336))))) (range_split (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416))) (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512)))) (range_split (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split z8_576 (range_split z8_592 z8_608))) (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split z8_672 (range_split z8_688 z8_704)))))) (range_split (range_split (range_split (range_split (range_split z8_720 z8_736) (range_split z8_752 (range_split z8_768 z8_784))) (range_split (range_split z8_800 (range_split z8_816 z8_832)) (range_split z8_848 (range_split z8_864 z8_880)))) (range_split (range_split (range_split z8_896 z8_912) (range_split z8_928 (range_split z8_944 z8_960))) (range_split (range_split z8_976 (range_split z8_992 z8_1008)) (range_split z8_1024 (range_split z8_1040 z8_1056))))) (range_split (range_split (range_split (range_split z8_1072 z8_1088) (range_split z8_1104 (range_split z8_1120 z8_1136))) (range_split (range_split z8_1152 (range_split z8_1168 z8_1184)) (range_split z8_1200 (range_split z8_1216 z8_1232)))) (range_split (range_split (range_split z8_1248 (range_split z8_1264 z8_1280)) (range_split z8_1296 (range_split z8_1312 z8_1328))) (range_split (range_split z8_1344 (range_split z8_1360 z8_1376)) (range_split z8_1392 (range_split z8_1408 z8_1424)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 62 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 62 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (338688007316332214535327544937644294144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113372__k11_aux

theorem PEqualNP.Outside.V_meta_113372__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338688007316332214535327544937644294144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338688007316332214535327544937644294144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113372__k11_aux.upper, PEqualNP.Outside.V_meta_113372__k11_aux.lower⟩
