import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113704__k11_aux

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

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff000f00000000000000000000000fffff000f00000000000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xf800f80000000000c000c00000000000f800f80000000000c000c00000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffff8800aa0000000000000000000000ffff8800aa0000000000000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffff000fa0000000000000000000000fffff000fa0000000000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffff000f0000000c000c00000000000fffff000f0000000c000c00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffff800fa000000c000c00000000000fffff800fa000000c000c00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 92), (44, 108), (48, 112), (52, 116), (56, 120), (60, 124), (76, 92), (76, 108), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120), (96, 112), (100, 108), (100, 116), (104, 108), (104, 120)]
def r1sG : List Nat := [28, 44, 48, 52, 56, 60, 76, 76, 80, 84, 84, 88, 88, 96, 100, 100, 104, 104]
def r2sG : List Nat := [92, 108, 112, 116, 120, 124, 92, 108, 112, 92, 116, 92, 120, 112, 108, 116, 108, 120]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [110313222200432]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb50c7429
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22002200220022002200220022002201010101010101010101010101010101088888888000000008888888800000004444000044440000444400004444000200020002000200020002000200020011111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0xc63ccc6ebf80f81f3d0038fffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6bcdceebfd6fabf7d52b8fffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_111
def pairsG : List (Nat × Nat) := [(14, 46), (15, 47), (38, 46), (39, 47), (42, 46), (43, 47), (43, 107), (44, 46), (44, 108), (45, 47), (45, 109), (75, 107), (76, 108), (77, 109), (78, 110), (79, 111), (99, 107), (100, 108), (101, 109), (102, 110), (103, 111), (104, 108), (105, 107), (105, 109), (106, 107), (106, 110)]
def r1sG : List Nat := [14, 15, 38, 39, 42, 43, 43, 44, 44, 45, 45, 75, 76, 77, 78, 79, 99, 100, 101, 102, 103, 104, 105, 105, 106, 106]
def r2sG : List Nat := [46, 47, 46, 47, 46, 47, 107, 46, 108, 47, 109, 107, 108, 109, 110, 111, 107, 108, 109, 110, 111, 108, 107, 109, 107, 110]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [49664475491374, 115642722889324]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x2e66ff02
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000ff000000ff000000ff000000ff00ff00000000000000ff0000000000f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x356886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff07fcf83ffcfe007f007bde3f19c87f356b9abfff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fffffffffffffffffffafbdeff59caff756b9abfffd40
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(25, 89), (27, 91), (43, 107), (48, 112), (49, 113), (50, 114), (51, 115), (56, 120), (57, 121), (58, 122), (59, 123), (73, 89), (75, 91), (75, 107), (80, 112), (81, 89), (81, 113), (82, 114), (83, 91), (83, 115), (88, 89), (88, 120), (90, 91), (90, 122), (96, 112), (97, 113), (98, 114), (99, 107), (99, 115), (104, 120), (105, 107), (105, 121), (106, 107), (106, 122)]
def r1sG : List Nat := [25, 27, 43, 48, 49, 50, 51, 56, 57, 58, 59, 73, 75, 75, 80, 81, 81, 82, 83, 83, 88, 88, 90, 90, 96, 97, 98, 99, 99, 104, 105, 105, 106, 106]
def r2sG : List Nat := [89, 91, 107, 112, 113, 114, 115, 120, 121, 122, 123, 89, 91, 107, 112, 89, 113, 114, 91, 115, 89, 120, 91, 122, 112, 113, 114, 107, 115, 120, 107, 121, 107, 122]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [109209398761840, 91583255638105]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x8122bd3d
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca000a000a000a000a000a000a000a00f0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x23ca86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f03f8736836f55fff0007fc003ff1fef1cce366630000f41ffffff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8f4bf8776976f55fffab67fcadfff7fef5cce366672152f41fffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 34 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 34 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(25, 89), (28, 92), (29, 93), (44, 108), (45, 109), (48, 112), (49, 113), (52, 116), (53, 117), (56, 120), (57, 121), (60, 124), (61, 125), (73, 89), (76, 92), (76, 108), (77, 93), (77, 109), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 89), (88, 92), (88, 120), (96, 112), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117), (104, 108), (104, 120), (105, 109), (105, 121)]
def r1sG : List Nat := [25, 28, 29, 44, 45, 48, 49, 52, 53, 56, 57, 60, 61, 73, 76, 76, 77, 77, 80, 81, 81, 84, 84, 85, 85, 88, 88, 88, 96, 97, 100, 100, 101, 101, 104, 104, 105, 105]
def r2sG : List Nat := [89, 92, 93, 108, 109, 112, 113, 116, 117, 120, 121, 124, 125, 89, 92, 108, 93, 109, 112, 89, 113, 92, 116, 93, 117, 89, 92, 120, 112, 113, 108, 116, 109, 117, 108, 120, 109, 121]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [89512712363120, 111382818812012, 97089504434524, 115815494742105, 115780915851372, 110313239042416]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 5
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xeba07f78dab6cf2f932e1b746f74985a38ae4df0
  | 6, 0 => 0xd61221bdcfc91526ce189fc0bcaf0a72abc55a29ab927ca78b63455073bf584e7330ab0951458ca53d78b30f0437be2d
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc800c800c800c800c800c800c800c8030303030303030303030303030303030cccccccccccccccc00000000000000033333333000000003333333300000000cc00cc00cc00cc00cc00cc00cc00cc022222222222222222222222222222222cccc0000cccc000000000000000000030303030303030300000000000000000
  | 0, 1 => 0xcccccccccccccccc03300330033003300330033003300330c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333222222223333333322222222c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cb3003300330033000000000000000000cccccccc0000000000000000000000033330000333300003333000033330000
  | 0, 2 => 0x3333000033330000333300003333c000c000c000c000c000c000c000c0000000000333333330000000033333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x43082a541849528cc2485488398aa4188205
  | 6, 0, 0 => 0x20cc29158881c445640cc2815883308a1640cc22a59e440cc26220c2715888189a5661103315888188a062206b315888308aa6
  | 7, 0, 0 => 0x88198456
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc0000ff07c3c1e3d99effffff8003ff0001ff8f0380ff87f3219b3555003ff000003c1e3c000
  | 0, 1 => 0x7ffc3f1fc01e0f0f8709987ff19b3ffdcf87eff77fc0e03e000ffc000000000ffc1fe7
  | 0, 2 => 0x3ff003e01800000f607800fffe007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd51aaff07d7c5e3d99effffffffffff9569ff8f53aaff87f3239b3555aafff5ff9d7c5e3d99e
  | 0, 1 => 0x2b15401e0a0e8709987ffbdfbffddf9feff77fd4eabfe1fffe55a7fe2abffd7fe7
  | 0, 2 => 0x154002801855128f6078006a96007
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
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
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7d9d939f
  | 6, 0 => 0xf476c5d5c3e03a50b31c75fe5c549113328aca9e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 46), (28, 92), (30, 62), (30, 94), (38, 46), (42, 46), (44, 46), (44, 108), (48, 112), (50, 114), (52, 116), (54, 62), (54, 118), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (76, 92), (76, 108), (78, 94), (78, 110), (80, 112), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (96, 112), (98, 114), (100, 108), (100, 116), (102, 110), (102, 118), (104, 108), (104, 120), (106, 110), (106, 122)]
def r1sG : List Nat := [14, 28, 30, 30, 38, 42, 44, 44, 48, 50, 52, 54, 54, 56, 58, 58, 60, 60, 76, 76, 78, 78, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 96, 98, 100, 100, 102, 102, 104, 104, 106, 106]
def r2sG : List Nat := [46, 92, 62, 94, 46, 46, 46, 108, 112, 114, 116, 62, 118, 120, 62, 122, 62, 124, 92, 108, 94, 110, 112, 114, 92, 116, 94, 118, 92, 120, 94, 122, 112, 114, 108, 116, 110, 118, 108, 120, 110, 122]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [112520868945008, 99085871640668, 94894721757276, 92617184259696, 59503925817390, 86020114361964]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xecf73152738f0766
  | 4, 0 => 0xc88cecccb6d2f8dfa8dfcdba4f5351df303b22cb
  | 5, 0 => 0xfdddb320f8571894f402dd65ec23bf33c4b90b47b4e940d39a1faa0e9297435822c988850bd0de45
  | 6, 0 => 0xf1c05751ef1d8f74c9dcc0d1bfe287be77c76deb4d54fdfa4900c2cb4121a499
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00880088008800880155540001555400015554000155540002aaaaaaaaaaaaaaa800000000000000055555555000000005555555500000000a000a000a000a000800080008000800140014001400140014001400140014002aaaaaaa80000000222222220000000055550000555500000000000000000000
  | 0, 1 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aab400140000000000140014000000000000002aaa80002aaa80002aaa80002aaac444444444444444444444444444444400000000aaaaaaaa00000000aaaaaaab54015401540154015401540154015402aaaaaaaaaaaaaaaa22222222222222250505050505050505050505050505050
  | 0, 2 => 0x282828282828282828282828282828280000000000000005555555555555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x830188203
  | 4, 0, 0 => 0x520204308254209204220e04218654
  | 5, 0, 0 => 0x1148481404130a0504086131404309255010cc7954861398560104c695404320e550184c595406520255
  | 6, 0, 0 => 0x2194261588a431a562194c8958043098553290c59588a430a06810ca431886521256
  | 7, 0, 0 => 0x86521856
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 34
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03c0f300b400ffc3ff0effffff00003ff0003fff000000f0003400003f00cfffc000368c000ffc00000
  | 0, 1 => 0xfffff03fcc000000300c0ffc00f003c732ccb0da3d003fff0003fc0f03fe0efffffff368f43c0f3f1cdf
  | 0, 2 => 0xf0fc3038c80000003ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf53d4ffa3feabffd7ff0effffffade2bffaaebfff555154fd23fd54553f48ffffeabafffd6abffd6b70a
  | 0, 1 => 0xaaeab02dc0154002b48f555000a003c732ccb1da7d0015450002bd4f53fe8ffffffffffffd7c5f3f5cff
  | 0, 2 => 0xa0e83028c000000014875
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7e76b2636c43d8354c81f0422ef31284
  | 6, 0 => 0xd37497c9a17fd5a883f0f7ea14e06d24
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2008004100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x54
  | 6, 0 => 0xaa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(14, 46), (15, 47), (25, 89), (27, 91), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (38, 46), (39, 47), (42, 46), (43, 47), (43, 107), (44, 46), (44, 108), (45, 47), (45, 109), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 120), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 62), (60, 124), (61, 63), (61, 125), (73, 89), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 112), (81, 89), (81, 113), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 89), (88, 92), (88, 120), (90, 91), (90, 94), (90, 122), (96, 112), (97, 113), (98, 114), (99, 107), (99, 115), (100, 108), (100, 116), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (106, 107), (106, 110), (106, 122)]
def r1sG : List Nat := [14, 15, 25, 27, 28, 29, 30, 30, 31, 31, 38, 39, 42, 43, 43, 44, 44, 45, 45, 48, 49, 50, 51, 52, 53, 54, 54, 55, 55, 56, 57, 58, 58, 59, 59, 60, 60, 61, 61, 73, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 88, 90, 90, 90, 96, 97, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 105, 106, 106, 106]
def r2sG : List Nat := [46, 47, 89, 91, 92, 93, 62, 94, 63, 95, 46, 47, 46, 47, 107, 46, 108, 47, 109, 112, 113, 114, 115, 116, 117, 62, 118, 63, 119, 120, 121, 62, 122, 63, 123, 62, 124, 63, 125, 89, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 112, 89, 113, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 89, 92, 120, 91, 94, 122, 112, 113, 114, 107, 115, 108, 116, 109, 117, 110, 118, 111, 119, 108, 120, 107, 109, 121, 107, 110, 122]
def mpG : Nat := 0x7ffffffffffffffffffffff
def pool6G : List Nat := [49664475491374, 99297134342233, 113624692250992, 95791581392988, 115703154486891, 99205680803696, 59503943964974, 115711710801516, 93721007435376, 95998545129561, 109209465937008, 65005846032430, 66221574548270, 95791581392985, 111417078001264, 89305781120624, 87123937537644, 99090186186332]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 19
  | 6 => 576
  | 7 => 2075
  | 8 => 943
  | 9 => 51
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc211877b
  | 5, 0 => 0xf9c914caf3978e3eed0d0c45cc40e174c043f12aa737e628a31527979ce5e05e8dc5e5c68bf947598ae22bb583e9a4766a1c3f32682c24585e5128ad434b614b2cd7e0ac1a22b5af103462f9
  | 6, 0 => 0x1b94df161aec2c851ac877751a5272321a2adf8919f6221a19e1aea019630a93191af200188d1be71869082d1849ce9517f6bf5a1782bafc172f504a16acae381654c8f21632648315310e301486977c13bb1926136587f312c5851212b3e27b11cc76e71135b87b0fa4811f0e8bfe3a0e228d240e174c960dfdc9e40decbaba0c9a5cf30b94be8b0b21abef0b1fe2b00a8f700309fb626609d0b28f093d9a560934693708a9e75008081b6f06a0307506615761062f5c0105f7c8be05dbc1c704dc939904d665f304ceecd804cb94f404a7dfe4047c4d100425aabe037338c2036736bc024493b902223f6201e5ae7c01c6b55201b1e6520123acfa0086150e
  | 6, 1 => 0x3979cb6c3951d36f38e52c1537ea9a4a37e1ea7f37dbcef53789c9153701c3713651b677351a2db4348c67ad341829333417139f33354f043328cf3f3313d607328ad25b30ba5a91302a7d07302150a52fe70c722f86394c2e5bf54a2db092bb2da3528d2d58a64e2d23ed9e2d05baa12cd4620a2c722a542c29ce802c0f6c0f2c07acee2b3792ec295071f829373c2c27cbf4bb279185352721cce7270d9af626c7a2422640630b25a4ef3b2554cb7b242bc8332429213d23dca28723d0559723ac96242388e11422a588b2227f5c37221cb35c21fe232b21b7d722213c20d7207120d2202af72b1fd500f11e9313081df67c0e1de4185f1d7b666a1c1dc3f1
  | 6, 2 => 0x56409cf9556b0a0154d3bbeb5474307453c019bc538d408952c8679652ae7b58525dd9765237f8d8520e787851a9ec4150f240114f8ca83b4ed219624e5d17a64e5898a24e2c07c74da1b48b4c5d94a04c54a6844c1573b74b6e659b4accdbb54a722e714a219f0049ee62e449d2efa2489d698447ad4ab94777826c4732b86c4707fb3646cdd4f8468c7e4f451e3a7944b108244485f06b442f1a90441702774377875a4331026e432c53cb422f1be742149fb741054e4b40bddeb1406b17813f8ac88b3f65e7f43e5d895d3e5398e33d2f7e003d2b63013cd77d3e3c637e093bcc5ebe3bc586cc3b96a0e83b8b1ec73a7f17023a6c604d39d3a6b0399d807c
  | 6, 3 => 0x730d3cae72a6bb4f721714f371b7a378714cac3770b43eed6fe9c5106f757dd26f6609b36f617d356ea6be286e46e6156d6f38916d17509f6c61348a6b81f52b69eb2818685890696828e33067baf87d675c983866c5d7b966bceaca66ac4a07665440366471a63064642ada645b74886424bb1a630983e062a1f64462813297622bb4b860f5a0e760ed734660cce5f660b30b4160781772605dd7ca5f7f8f245f0090775e4f72a25e0a596c5da319b15d349a135ccce4c15c4afb385b87e26c5b52c6ea5b3254f15b22d1cf5a76dac35a5bcc97594311d4593f7089591270ca584162d6583537485822fa9f5820fe2757d36576574b98ab573b1b6857170eb7
  | 6, 4 => 0x87f6335987b1fa848756b3688737989e8709e46086a30823865587cc85eadf0485e06207858214c68531ec9b84ee1e6684c119e5836b2d9e835527ed8352a76082dea46182cbd807828f471681e679a8810440578079e4b780511482802fb1347fc6f6717f9ec73d7f6b606e7edd2d267ed0f1177e901fd47e86ff277e497ac17e0822e47de191a77cbf41307cadd5227c06c20b7ba544237b5ea5627aae1c8f7a923dc17a7fede97a57d5bc7a1415af7a0e015979cd74b179048c48789d7aa878721cef783530eb774c814876e68b3f76e08272760baf8c75ab413a756cf26375221b9775219e297521280874e11faf74d71f6c73831f237338c80b7325846b
  | 6, 5 => 0xaa4f8a7eaa0902ada9b7f14aa9077304a6d66a29a69a6feea6979b44a62e0272a4416bbaa43bc6aca3ee5459a3e50755a3cdad1ea3cd565ea3863730a05776a6a038174b9fb29c269fb18f199f8617be9f8464909f10b2649e85ec6f9d84e3ab9d801a9c9c4578699c25971b9bac10fa9b800e539b044ea29a7f5d0d999d6cfc9947ad7e994391b8980a8623965048c59607d25d95dc2b6795932e6095679b999517c3fc94802370935346ff932bef9a92dd9c53923891b091fc2bdc90952a709041d7c28f6962678f53a7978ebe12398eb33f7f8e427e658e3c95ac8d7a59078d6d18d98d32b0d48cf978fa8cdb9e198b1288818b015938894cad778902f3e4
  | 6, 6 => 0xc916b237c82256b5c7f2a97cc7e7eeb0c6fddbf6c6f4f36dc6e7d77ec6d2baefc575afe5c520c3d7c4b6ea21c2dbc266c2673860c25bd0fac259306fc18e893ec18e6182bf2e0c2ebec7f37dbdf8c20abd35bea9bcc4bd4fbc77b2b5bc53fda5bb8ab6c4b9a6cec1b980bd87b96c66bcb96108cfb8cefa3db8c16a90b8114c45b74219aab62c3fd7b49d8237b2c13eabb27841a4b201bf24b169cf96b0bc065db07aad55b0397270affe6fe3afd04c90af80f5e2af7decb7af6be562af002c46aec237eeae6065fcad6f6630ad6b7ad7ad1d1fd6ad0e8fd1acc924bcac8d87b4ac1e6cd0ac06bdf7abf47c4fab94945dab67c858ab29dd55ab229c62aac5a9b7
  | 6, 7 => 0xe5e1d838e4ffa65ce4fbb2e7e4e87e77e3f98f72e3d217cee3157cc8e2bd823fe1e52835e13b87ffe11d35abe1194f81e0a272b6e0627a8ce05d2cebe043ab03df4548b4df40e43edea6f372de981b59de50c573de13410ddd510cfcdd2ab001dc1bd68cdbfc78d4db5e2894db1428bedad781b2da601ae1da40ab0eda330bd0d8ecad24d8ebdbffd85822b8d7c7eb31d755e02bd690940ed6459ad3d61c7d30d5a299cfd5750786d5639b87d51c635dd4ecb1fdd26ab654d2336af2d1ef4e40d1df8b0ed19a5c26d12d4ba0d0578a59cfcf2610cf8ef8eccecd749ace7c4cabce10ac61cde12d76cdc0b020cd09bf8acc660926cc3b94b4cab14746c92956fd
  | 6, 8 => 0xffa506b5ff88075bff64e739ff4fde0afe509d54fe409320fe3eed2ffdd95365fd4ea9f7fd476ea9fd110ed6fc8134ecfbbe1c20fb4c4f28fb47a9f5fb1520eaf9c0bd78f988d5a9f7836886f6f5d777f68a9f64f63996dcf5ffb6a4f490ecd5f3fae82bf3f65370f395e540f3284a41f30ec489f28e4b8ef1e18245f1c94177f1c5f228f184c1bef1628940f0dd77dcf029c7f7ef67062cef47644aef3328b3ee9586e2ee8a6ea9ee065bf8edff1194ed76a70bed0c3b79eca7bc5feb031569eaf66373ea946691ea120499e92614a8e90070eae8f75848e8d3a338e8c54baee83b0c22e824142ae7e3846de7bff9a5e7ac0757e74f12ace704dad0e6d3aaac
  | 7, 0 => 0x752c67506eb86ba06e6829306cf1f8106cb4f9006a5887306931115067fba650679547206702c4b06700013065e0f1506477c68062a64c9060034db05fab79005f3d59705d54973059368410587632c055b9fab05417767053fd13905382aab052e909a052a474c04d04f7504c274a2046b9328045ad5920451b7250402e11603e90c9103d14905039fdf87037b8987036ac188030833790307533202e3c52702e1221302d6b59702c3a51a02c36ffb023088800217769f0210f54d01db182601d9bbc601c8edaf01c0a2e701688d9601446282010daddf00e3454100dc2c9a00bde8f600bd337000b2724200a6187500a4a32e008cadbf006f4674002734cd
  | 7, 1 => 0xffb2b260fec53740fc78a690e9ae28d0e6fa2b50e5087eb0e2613790e150fb00de7e27f0dba13390db699dc0d4d055b0d1c85c60cdaac260cd661dd0cd582ae0c52c6710c2204c60c18ba750bf902b20bda75390bb538790baad0170b9faaee0b840eb90b7a9a260b66c6c60b5dff560b4e86960b37ca880b31ff410b2989630a91bd830a8910280a6f5a300a5779500a3ba75e0a3ab76a0a35e04f0a15f3e70a0e18860a0cd57a09fcc31209dd284109d4292b09b7ea8709a42ae609a2783c099af120098f4acd097a6621090bc32608ff05a508f32e1e08a9fb460891d3ec080ed28007f0224907c812d807b3f6a5079c6dbe07986884076ca8b507689f95
  | 7, 2 => 0x1901e0c219011df91881bb0a181305c3180d010817f82e6017e67a6017a34129179f56e0178e88c9175f864b16f48f3c16d5794f16aed34e16ac241d166030cc165248d91625dedb161db57d15e1007b15d0503915ce4e6915c96317157da31b15670eae15622a0e152e3375150d896314e9bf2214d1eced14ba806414a27132146ac20b1441992f1414fd4d13fbf5b413c0d07813870ab21384daeb1380f38d137d159a1363aba613525e14134bd76913271eb9130d36ff12d65d86127d7f6312649485123acfc01210122411ae482d119b4df511523d8b1135b87b1129b4bb111ba5e111191dab111824b810fb507610cb774d10c2f5051062d7fb1050cf87
  | 7, 3 => 0x20ae554020a9d5a32094ee5120917237208cfc252086e9f020829a1e205b4efb20525893203b44382014f6c6200418631ffdbfd21fd811c61fb5873e1f5c86281f3b8bc11f384a711f13ed181ed15e401ec773911eb55ebf1e89ccb61e0a49531df8bd821de6f7991d2d173c1d1043301caf01861c9097a41c8e841f1c77f5541c71e4881c60ea6b1c5b2ca51c58d3871c4774511c359b2d1c1b4f211bf5e1041bdec9bd1bd8fca61baa94c31b6db82a1b591b101b45f92f1aefe2661ace934f1ac96d751abab8251aa030a61a9a4dc71a8ed1bd1a8af6b41a7a907b1a609bfb1a42a17d1a1c587a19f6221a19edad7f19cc541719a027c1196d810c190d62d6
  | 7, 4 => 0x2931c02929018c1128fb3b4428e7344628c747de28be297128b5cf0b289e16f42891e9e228727a4428557edd27f6417227c49a3a27af3d69277ca5ed2757fe68274327e32738bc4926e631ac268b5817267c45fe267a268c267858ab266ee026265d76572647d3f2264359e626089d152604191425c807b9256d331d25489d9f251ff9a02519bf82250832b524dbb8c024b64aa324a7126b246cacb824115f1d23e44d0523daaaca233cdc41233bb589231abb222303c0fb22cbbd57227eed502271615e2266d554224850102238671a222e29c822296db4221de1df21af3d442182218f2175bda52174f911214a7dcd2115b41320f2b3e120d44a1520b904b8
  | 7, 5 => 0x301a41eb2ffe65202ff925e82ff0dabd2fe70c722fd35c222fca71a22fa77c282fa364ae2f96fda92f8cd8d72f86f8c52f5530392f3605002f3496002efc0c8a2edfd7012ea2529b2e62bb862e4893422e30869a2e2d98992e22eb642e1b1a982dd1e7c02d920e5c2d7306ce2d62ead42d4018832d3b36c72d36a8552d20ab452ce0e2382cd3970b2cc663a72cab4d172c9b14692c8ff57a2c6000622c5edd722c4f33532c46766c2c12554e2c0e6a0c2be83dee2bc090202bbf38c12b92157d2b57f9062b2ee6b12adb17f52ab7031e2a994cca2a838c252a80bb2d2a6230c02a53970329ffda8d29e3487529bb752129aa786a295b6156293cc1c1293a71f9
  | 7, 6 => 0x386169bc3844886a37f1644637ea356937364ba436d04aee36c2c61036b585e236ae23583698b3b8367e9fd2366f70bd36630e69365c1b033652973f364a855435fff72035f6951735eac76035d2ac593582d56735286c36350338fa35001e8d34fde58b34fd8f9434d99d8934d5f65034b1ebf2347ab70e3449c641340361eb33e7426f33b070ed33a2557d339b8194338f676d33386e2b331534613302765532efd1de32bf066232988ce5328181fc328060c9325632be32385ea93233e70f322ea591322aa14b322685853207558931fa49f931bf4deb31b1172131a30c97315eedd2311da77830f34d8830ea050630d7469130c1874830be6335305d900f
  | 7, 7 => 0x41dca50e41ce606a41ba6c9041af5a8141add90841597799414eaa50413a5ccf412de94d40e2dda140bdba3d405c40e3404457483ff6b5433ff50f153fec9e6d3fc23a413fbaa9753f66c3a93f61959f3f3928bc3f0ca2f23e9e3d9f3e956d863e5784fc3e2281c93e16d9033e02b9c43de22c653dbcd7213dab0aa53d965fef3d6d90453d57ec1e3d46296d3d30a39d3d1eba793cff9faf3cfe7afe3c9cdd8f3c763adf3c7613233c6ac7813c58ab683c2e3a943c26095c3bdd40a63bce382f3bc964ca3b8dcaae3b89c3ea3b7d12d03b41eb9b3ae486833a15bdcf3a04e49639f3234e39caa02339732b503969f3d6395d73d2390150a338e0563c388b9820
  | 7, 8 => 0x496638ed494dc8ea493c112549372780491384b748dad23848a6f85548a0f85a48977e17488aaf3a4884a17c485b9b8f484b38dc48471d164842a79c4819dac647e2478347d8c0a347bfe51347bc7a9a478b049c4784e9054776b23b474f6aeb46dcc42c46d742a246c0e4b8466e980e464e6ea4463da08d463433174624709c45ea104045cebaee4598f8e7458405e84575c7ca4563981445553f88454df6fc453e4e0445381c644501609d44a83e89446036eb442e6dcc442856a0440e2e5c43ffd6d243ff596443dd4b3943c3903843a169a24398d6e6434e2aa44345535f431e0f9142e5da05428bfec1427d6d0042749ce74251943e421ddd7141e127b1
  | 7, 9 => 0x5149e0dc510786b550a69b4550767cff504b4d284fe0084d4fdeef984fdc9dd44fd24aa64f9b58fd4f95f2914f8361d94f7a0c0e4f30de944f2f8ef04edfaee24ec40e8a4ea913474e95a0e14e6507c84e3631694e0cadc64deb8f024dcd86d54db3d8414db334394daf738d4d8076044d5c95d24d0c2ab44cdeec904cd089404cbf4ce24cb435194ca055284c940c4e4c83a5fa4c79eec84c645d534c4da15a4c3e11154c30b8a94be803844bdc2bbb4bd2fda94bbb31544b64531b4b6418664b5b35714b526d134b4903c74b4226204af7ca634ac5b9a74ab6d7b14aa191504a77870c4a43093d4a1ccfee4a07da0049e29aeb499efa2a4991c11b498c6bec
  | 7, 10 => 0x5913de8958fc3f3e58b753e758b6388d586b5a9a58542b185843081a5821f3d6581f726857eebc4c57cfe6d45790f39457542c315744d1d6571ac8f0570331b856f8a74456c6a0c756b3e7e056b3893556a319c95686da4c56832d61567f2d7855eca32755e79f9b55e5f96d55de241e55c1e8285596417f5566d9d955440f9954ff352254ff0d66549851f05497707f5476faa35462dc165442c475543b8d5a5422d80d53fe502253da855c53be1ef953874a4753416915533f520a5320374052f7785f52cde0da52c8439f52c7798552bede4352b0354c529eb8125283bea7526be1095230629b522ec75651f3d5ae51bceae651aa5b7b518effe4516161f9
  | 7, 11 => 0x600c5bfc5fe8db155fe26b085fd6473d5fce97245fbf91bb5f8d5de55f696bda5f57bf115f24d4995efdb0f25e3ef37e5e21f32a5e0842b65e0501665dfd2e695de5ef405ddd22a35ddd122b5da43b845da346425d8657255d8215b45d2039a05cc82cfa5cae030c5ca815a85c9683485c8581a55c6f06355c5e381e5c40e5725c2afb815bffbba95bf9ce315be9bf4c5bc0aead5bb5aa935b8875b95b77f64b5b5f7c945b4e31865b4a2c2d5b2f385c5b2601d15b21f82e5b1e81915b0e71645a9ac02b5a82492a5a6ac51a5a6609ad5a659f515a55f5c85a518d535a3f1ea55a25d2055a0cd1305a04736659fde2ca59b96e77597b1e44596704bc593190ac
  | 7, 12 => 0x695d18486938c578692745de68fdd11e68c9207468b92df768b2210768afb5526884795d68631a7e681828b06809bf0f67b06867678f6e0067828600672b96f966fc8cd366f3a02e66e94840669d7bca669225b2665c3713664bf56966411bde6602c52a66028f3c65bad45c65a3f96a6548fcf3652db796651e8881650b3db36501af0364e4a61b64cfb05664cd68a364af0ee4649007776469dafc644556d464271bc163f9c22763d7187c63acfd4f63a10d95637cb390637b8abd630a18df630983e062fa3f2962d1bbfe629bae856279d816625712866236c44d62369c9161e77217617bcd0261164ceb6105ed1760927ba860834485603d677f60171ebd
  | 7, 13 => 0x721be5d9720bcf6a71f0a60171ee1d6671d18b37718f54167170b811716ac3be7145a06f713c407e713b168570dfdc7e70d40c7e708c04e0705cf0cc705baf72705a60a27047e444703d20ac7001187e6fe36aab6fb0790f6f0d31046e9bb6316e94f23d6e93a4626e7d88a06e730c246e6c0d696e57fb536e37b2066e295eb96e144d456df490486dee6d9f6de78ef06da50fba6d7205746d069cc06d06753f6cf2899a6cec92016cbff7ea6c9c42da6c6c735f6c4a3ae16c41dfd46c0ef7276b9178b06b34f9f16b2975c86b1de3326b1513196b12ba756a7ae5b86a3c36a16a1c89146a09992e69fa57be69d17f0b69cebe9e6989a0f66983ba1369673a65
  | 7, 14 => 0x79f31e1879cd9e2c79cd94e079a807f879945916797f781b7974d16b792b006d79269ed0790c87ae78bfda4378af36c17897571878860f82787d85aa786cfde4786ac26e77f6ef0277f5cd5477eb28e977d7ebe6779190027759196a7713c9a1769aab27768628ac7679e2cb766efcd776547652763400c9762c3d857625c9ff7613468f7610b7967603029975d65ac475ae762f759330d2758df98c758401bd7567283f75517b8274ffc07c74c34c0c74c24d2f74ac33e3746f70fc744c7a99743ee0ce74048e9873a5f5c373a2ad45738459b9732c3d9a7321822a7318b35073146fcd72d76e6472bd4620729ab36a726aa55e725cb801725c1e62722e46e5
  | 7, 15 => 0x80df7a5f80c26a0880b0623380a2ed7280980f6f803e17a8802d20f97fb69e797f771df27f6653577f63ac617f480f877f273ed07f19fcc57f172dab7f15e1c67f0d5c5f7f05c65f7eeebb767ec36c387ebd748f7eb5b3787e738c597e59516f7e3cba347e2889a77e1cc0b37e0913087ddea6b47dd0fff87dbea5f77db005917dadb6747d7f39fa7d6c15fc7d595e407d2c5a757d1437bf7cf068a87ce243177caee35a7ca5710b7c8e66227c6316e47c5e952b7c0960437bfbffca7bd4fcb57b6994847b5f54757b4e4f277b3f20127b3c52347b35e3317b2246947b205a2c7b0fbf7b7b0f8c157ae2c92f7acfa6757ac9fa527a9af9cf7a7d1bd87a13302a
  | 7, 16 => 0x879e27248799327c875cc5a7875bae16873f709d86f21fde86ef078086e9adc286d4761386c9ad6386a5779886a47f5d8698f62586916997868b433b868b2fe3868ac88b8687d549867d885d86798d9d8676cf7186721e1086706f308607c49c85eadf0485caad4c85c8c0fd85b558cd85ad787d8536f97a851263eb84f56da284f1a8d884eb44ee84bc4dc284b54a5f8496e31e848f9194847892e484554d61841b59318411c8bc840328a083c1538f83bdb7d783af9dc383ad5b2583a1def08395fa1283901014836a57f8833ce7a0832734518322bf5c83067fdf82efcd1082cc1059828dfe7f82649a2082483f678168d1ec816145a28142ead88141899c
  | 7, 17 => 0x8ebddac68e999fa78e71c3668e4e612b8e441ff08e1d882c8e112fb38e0bc07a8de4625f8dc931fe8d9952318d7cb7618d4c72af8d391bff8d38fc838d2b7cd68d2739828d1a424e8cd964bb8cb75a7a8cb4192a8c8f94688c54985a8c4661908c3f7de58c3351a28bee0bd78bd8e1a98bd3b9018ba4d5568b313f378af0edc38aca0fdb8ac96ee18aa8e5f58a87e84989fc154189f3052f89da4aa78997c97e898c180c8973e9a489717e80895e51238959ec9e89517772890a3ec588f805f588eb1ddf88ddddb188dc4f8288d4e9c988d0d83988816c498876fd14885e78c28850a225884a06e7884634b08822531b880cee8687ef607b87b2204c87acb578
  | 7, 18 => 0x970011f096c5a9eb96c38503969c2ea796908a209675137a966ae86f965eaf39965daa8996319dc49614ba70960ed42695d7360a95aa988195a6eb719575994b95738f3a9555e7ed954ffe07950e31d49506cb2f94b8725694b45690944921389414be2693ff3e4593b4f31693ab894c9331cd6c92addc8092ad7b999274313992581d029254013c9248a43491d10b0191c827d091bbdcff91b934fc91b86f9491abe7fd919a97cf91945fd9914fc5009144f39b9112ac209110daea910cf410910866ae90fb7e4b90faa97290f0952e909689db9045b678903a895d9033c7bb901c17b58fd8cb448f9568fc8f89be728f6d2afa8f52b4578f4736618f203fe4
  | 7, 19 => 0x9e5a14da9e5494c79e3c8ef89e3579fd9df5cf459dbfc3e49d7261319d6834e89d4c36309d1cd3b69d1992669d12b76f9d1299bd9d0baa739cfce74e9cc42ee09cbee8b19cbc98229ca0039b9c96a6b49c8253ef9c6159889c1b8ba89c1267809bdba5659bab27c59b8fb2109b78c7539b4b5a9e9b1fd6049b0e5f319b0d9c679afd2e339a8db0ae9a74c3bf9a71029c9a602d159a5d01ff9a552cae9a1ae87b99ffa31e99f0740999d39a8b99a96ef699a7df6a998ff080998905879980fa6c993a6305991a769d98f4315a98f0df74987ee8d7987b95bc983c5c479832d1d797ed280797b63d41979656a2974ec9019749932f9745dae5973391219709c675
  | 7, 20 => 0xa6c5ca76a6b7216ca6a8f0bfa6971700a65c24f5a647fbd9a638dc61a626a7f1a616e4bfa5f962d5a5ecd2b1a5d3210ea5ca50f5a52edc54a4cde5cda4a1ccdca47572e7a45d8df3a4536275a44f2b4aa4001112a3f43a8ba3ec7e5aa3c6529da39daa41a36da1b9a3120dc9a302407da2feb719a2d7f20ba2d4b0bba2c6791ca2b3a65ca279b444a208601ca1d88848a1d49452a1bba7cca17419bfa12ecd69a113d58ea10b3626a0fc0317a0c97d86a01da0619ff4d8319fc07b8f9fac8b849fa80ac89f8d98769f8324429f5f43ea9f4f3b7b9f3b1ca49f2dd7079f1f18d89f1a58fd9ef6fc089ef5815a9eb763869eb66e449e9673539e7e74ea9e6b8d92
  | 7, 21 => 0xae1e1c33ae0157b3adf88a58adecdff4ade9067cade8777fadc0bf04adadf1bbad7283fcad5428b2ad4d9ebcad3007c6acbd1471ac9d4b7eac910fbfac65e7a8ac5bd2c7ac564c50ac523555ac2ccb35ac2c6002ac16f3faac05a4c8abc4f88baba20c32aba17a17ab951a5aab94945dab8d39dcab88b128ab5dfb1eab40e85fab392a54ab2fb116ab2b35feab122ea8ab05ec51aafa63baaaf7b587aaf3757eaa91324faa1d5a1caa0902ada9d8b1f0a9cc75e1a9b0b1b9a9ac6137a9998792a964a337a93de178a93d05c2a92d2baba8aa1022a8984b13a868787fa83ebefba82e5aaba7c9973aa7a959eca78f31a8a7466edca73eb1aba6f71db0a6d67604
  | 7, 22 => 0xb5c10d88b5b165e7b5a4d64fb5a3bbd3b574d8fab55bb435b5548f5cb54488cab5179399b51290e2b5100330b500b7beb4e0e22ab4acccbbb3d7dd0cb3a34628b34f9867b32dd002b2df2d80b2c13eabb2b73e45b2b0923cb28623cfb2789a5bb275a68cb2754e97b2706b53b26cad1bb25199dbb2115aa0b1e481e1b1cf3eeeb1c24a7fb1a32fb5b17b281db1714e6bb170af62b16bf22fb151df95b134eff2b11cd10cb1144080b0ce5a43b0b93c27b055437ab00e470faff6235bafe89d7eafdf39f1afd04c90afbc9eafafa095e0af7c2f46af778b0baf4ca8e9af4035c7aef18a41aee51bb2aeb9cc74aeb1f0d4ae996afaae536968ae46bcf3ae322b3f
  | 7, 23 => 0xbf96f89dbf7ad17dbf4c849dbf16cc31be44c167be34ffefbe14056cbe1065d6bdd7fd38bdbbbdbbbda6d551bd816734bd67066dbd492427bd3c256ebd34167abce80808bc8cd5b6bc7cbc86bbc864ccbbc40b66bbc3745abbbb3b4dbb887c7fbb77a7e4bb3418a8bb0557aabaee95a9bace1b3bbaa00935ba87f96dba7e2584ba2c5bceba2c554eba1fafb0b9ada751b951b987b9381a76b937000db8f1c043b8ec665fb8e17e1bb8dfe71fb8d43dedb89a4bd5b84bc6d0b7f16464b7d46b43b7abe818b78e6097b777c4cfb754e947b739b4d9b72bcdb7b713d307b710088cb6d16adfb6c19e31b6a35d6db6a0808bb6687e4cb63d3effb6149251b5d99231
  | 7, 24 => 0xc608ab1ac5d810bac5c6048cc5bbbe75c5ba0898c59afce5c5687563c56630fac55a2346c5464492c53d2625c537b917c5321e52c522a6e1c50cc24dc506b13dc5049210c4dc8a9bc4d47b91c4c92326c4bc01dac4aab6ccc4972eefc47e3942c47709d4c403ad38c3fe2697c3d0f86dc3931b8dc3636e54c3376a2fc3246cf4c313fc70c2d5e48fc2a30e25c2931cfdc25f340dc2536500c24e5a2fc2392c1fc220d8d2c1ef4465c1e0a159c1d96180c1b77b09c19d0f9bc1894602c18604b2c17e92afc1609695c15ab574c132c639c1322c55c1031900c0c99b53c0b3447cc0ad224fc05b6139c049af93c047c27ebffec577bff2a1a9bfec3756bf9f4a40
  | 7, 25 => 0xceb75b5dce85770ace592518ce08cc85cdd53e1bcdbd0c68cd88ff95cd886acdcd458b17cd3d5fe9cd2dcdf1cd092c9eccf20270ccebd7fdcca371dacc9c318dcc88d239cc669e25cc660926cc496e56cc446739cc057ca9cbeeca11cbedf5bbcbbac237cb82671bcb7526edcb308965cb214f4fcb03894ccaf61bb6caed72a9caeb4cdeca7fe95aca3efc4eca3e3972ca3cff01c9f1aed5c9dbe0cfc9bcb42bc99c7949c9817139c9815435c945605bc93a00ccc9172d44c90df1b9c909674cc8ca003fc8c84686c8c44279c89102e4c861f688c83e3575c813aa97c7dde41ec7d6f5bac7adb006c79bbfaec73cdfefc7211be5c6f4f36dc67ed741c639282c
  | 7, 26 => 0xd6cee20ad69cffafd6901927d66a4724d6617c80d654ba97d64c5e49d624b7ebd6210114d61d082dd5fe0f03d5dd21aed5b26c0fd5858dc8d5723b89d4fca1f7d4c81b18d475fa2fd46da0e1d4550fcad43ee6d4d40d082cd3c8e790d3aca813d39c40ead3984e2ad31ed56bd263a3ccd240b5b8d1fec058d1c1258dd1bba3cbd1b12bfdd1a91410d17ec85ad17590e0d168923cd1516c83d144a0a0d129873cd10f2d3ad0f9b3c2d0e5cc5ed0e5aa67d0d19668d0ced0ddd0af28cfd0a890fed05c294dd0563805d045cd86d01d4626d0100f4bd008803ecff37eb9cfce2b98cfcce651cf8088dccf64d7cccf57979ecf47edd7cf407144cf007eb0cec931e8
  | 7, 27 => 0xdc198727dc185a64dbb49797dba99926db8b9fa6db8828b0db87ebc1db6cb036db57c61adb2e107ddb2d59dedb19108ddae8fa02dacbd15adab1d0d2daa84752da880b28da78f9f4da4d867dda40abe1da222d67da17b84ad9ec8cf9d9e84218d9cf96d9d9caaaf8d9c529f5d9c18a4bd98405e5d969bdaed92f797bd90c5cb6d9005009d8d29febd8c49050d8c1d1d4d8c02ba6d8b84927d8b3a6c1d896998dd8444f58d83a5d53d823e535d8211faad818a4a0d80a149bd8034276d7c0e84fd7b888aed7b762f6d7af56a9d7a57b10d79fc674d786c149d78591e4d76134f7d755e02bd74fbb92d74b9fccd72631afd723b091d71006a7d70242c1d6e6c563
  | 7, 28 => 0xe3dca0a4e3d48edae3ce679fe3818e94e37b7936e36cade1e36622a8e353a926e330be7de329c42fe2fbba84e2f11c14e2dbfd61e287cdf2e2690cf4e24ea647e2446f84e243d4c0e241f56be2269ec9e2079320e1e899f6e1dce7c6e1db59c8e1db0a1ce1923675e18e4544e1805d51e0f8803fe0d06929e091dd9ee06c77bfe05786c3e02fe6a6e0277a65e004a74bdfe41a30dfdd4bbcdfc005fcdfa25f33df6f9a27df565032df40e43edf2ab0c3df281c36deea97d0de50faa1de1e15cfde1a2cf5de0c226bde096a95ddf24ff3dddf66b8dd6ea5dadd68e438dcf620c1dceecd67dcd3cf97dca10135dc9f5b07dc40dd8fdc3351e5dc232b71dc203b73
  | 7, 29 => 0xec1a55b1ec007132ebea2dceeba62559eba35667eb936030eb50b2f4eb477ce2eb1ba777eae07d5beace742aeab89a10eaa3ed8bea72a264ea4dbb54ea2c7e8aea267ae4ea010cc7e9d2a346e97720d0e95de944e8d3dd55e8bdf12de8b96856e89db55be8975068e8821a09e87e4c4ee878840de856ea32e8439837e8314373e824142ae7f9ecdfe7e61875e7e545a2e7e1bd1ee7d186bee7bf7392e7962871e776c717e74bdd42e74256dbe716cb7ce7014dfae69c1567e64d13a5e63a5bb8e603d098e5eb0704e5e8cc9de5d3c32de5d309aae5abbc3ae592816be570b5f5e53031e4e4d7559fe49fa958e485ba91e47c4251e44b8c35e4069780e3f062c0
  | 7, 30 => 0xf412e784f3f55c56f3ec3de9f3e928d1f3897bc9f3839355f3667e36f359ce90f345da00f335e1abf2a68522f2a5904bf28a515ff2713c5bf2669c4ff264f621f1ee5b8bf1e5d68df19ff405f0f5b7c2f0dc726cf0b3b958f0934123f08ed00df0804fb8f0759afdf05a6807f009cd38f008d9a9f00646fbefc08131ef8f0254ef728f91ef59e4f5ef55f99ceeddb2bbeec41471eebbc534ee9f484bee937b89ee5ea42fee5c41c7ee587d50ee0f2c2aee0badebee08eb95edf84031edc8dd90edc280a3edb5ee6dedb4ffc6edb1d2a7ed8889f2ed784389ed22a832ed145c1aed0991efecea6ecdecc76811ecb0f16ceca30d89eca061deec85960aec268c47
  | 7, 31 => 0xfb1520eafb05dc33fb0291e7fafeb6b5faf8861afaed274afac0a2e2fa9bb945f9f3480af9edf692f9deadd5f9d88315f9c1622cf992519bf977d175f968ac25f9573119f94729aef8e643b8f8d54773f8cd7327f8c94348f8b68fc1f8aa079bf88aecd1f8604d8ef85763bff7fd7f57f7f624edf7f4781ff7cd2e3af7bb82e7f7ba4c32f7b1e8ddf7aedcd5f7ae3510f7a652a3f7a2b9c8f7a0f4e2f785e04af766e720f7610cd8f70fa131f6be1b59f6ba9977f68800fcf64e45d9f5ef30d3f5c84f53f543e80cf5353541f52def05f523895df51b9b1bf4f61812f4cad83af4c4b163f4b52652f48dc47df481db33f47c8197f462c069f427b907f41548be
  | 7, 32 => 0xffe836c7ffcfb59fffb09ff9ffa8cb86ff8ace07ff713fb6ff68985bff0e5f39ff083842feff169ffe8e9fb3fe6a0aaffe3e28e3fd667321fd3d5f87fd0886c5fd01813afc792c06fc6db308fc6a6169fc5978d2fc37d61efc09642efb9fd784fb914d86fb763187fb44f4a7
  | 8, 0 => 0x1134d98b10fb98ac10cf47f7100673930fd78a7a0f6354fd0ebf39420e5087eb0d1f0d050cd5cba30ca67d530c96cc030c8c6ab90c7be21b0c5d09e50c51f0e90b8bc3500b66c6c60b0609310abeb7b10ab35a530aa809520a7b81a90a79ceff0a6e173a0a4627ff0a2c15650a1fa6d609de22d109c00ece095975070958a75709362f25090539cd08ff991c085d45d508132e7707778738072f7f9a06f8520306eb5efe06cf1f810681adb40542e9eb05133d1404c06354048b09aa04782a16040b5797039fa6b5033fbd940335e21d030b9f2e02c61e3b02b2e7c002b1b26b029f3d0302073845019e5401012c952501203cb50028e6e600274461002734cd
  | 8, 1 => 0x212b6303211ed87820d53b2f20d44a15207f55312073dbac20413c611fdcceb81f7a0c981f6c42e51f598dcd1f233dd11f1de2f31ee09f861ec5cdd51df557b81d6cc1251d48f2521d29cf891d12c60c1cf51ab41cb620801c4397801bfa5e071b7a5e6c1afe2ed51ab270b81a8a871e1a69146e1a64ce4919d9378519adf713196f8b13194af0fa19056fde18f6971718d249fc17beeb92179e9253168f19c1166078f415ecdf7b15c9f8f41566e6f214e4c6381472a59a143b447a13f2b34813e03d4013b9b29913a622901398ef5013525e14133beb4813172ba71306919e12d340b412afea60127e084312125046120d0f3e12034bf411f2fca411aa665d
  | 8, 2 => 0x321af59831caa44b31b11721316461b0315b8c383157935130f8a76830be63352fd2b83c2f407caf2efb36e42ee480802ecb0af82e8161812e5ad0f42e1d54c32de250752d9c2f0a2c6412602c54b4db2c07c3d52b7606152b61d0852b57d14a2b1fd4852adb030f2a92cbe42a68cb132a4383fa2a23fcd82a134ad92a03bd0c29cf964b2993b03c29488055292cd5a028f77bf628e43b1e28d33cda28c7ba9328501ec7283e1289279ef9052770017727335ae826e82b0126bb1858267c45fe263c19f42629e4ba2603f20d258b0893252c39f925050bbd24bbdf5924582c8423d4433c23c8f7f122e2f89f22cbe4a5227c5c632276c645224ab5592192b39b
  | 8, 3 => 0x428f55044273a13c4210a9cf41f729fd41dca50e416b83fa4129e34b4123d2d440bb73743fb6052e3f96d4a93f6bf1183f2f8ff33ea9d6383e8e344a3e70b6583dc259163d421e443d156d413cff9faf3c9cdd8f3c82caf53c1a0eb13bef7fd43b6409d33b6203c23ac240543ab9038339a231d33969f3d63958a0f3394fb8b4394f0793392c4c5d391d2efe38fa1ff638b5980337db8c59379bce5137933a5537839df33758d8c136c21e2336703f89362d840b360b263135fd6649357b37053539ee0d351f28e73517af4535099d5034fd8f9434f24128346df1223415ef49340a2dc333fa8a6f33c6600133af252d3380ffa732d3b47832c6f131326090e2
  | 8, 4 => 0x55229a3554faa4b65497707f5398c6f253203740530624a652f4ce4052d9dbb352c7434052877815526dcb4f5259d3f651b693ab5184b15050cbe8454fd860234fd261444fb656414f8361d94f3dc68f4f23b3f54ef8d9b44ee79c974eca5aec4ea4dd984d8b8bdc4d6518eb4d625a1e4c976bcf4c197ce34beff0934ba432784b8cf7014b7de22049d14abc4982a83a4974c04748c49ed04884a17c48812873485d335648262bfc4824f9f147fa03ff47aa8650479eb2bf4747e7a84745eed147311ff74729fcca465611ed462e36a1460f732745c4a49d455d472e4553225e454ab35b451c491b44cc331244a1f912449bf73f446905d64464ac9d431145a4
  | 8, 5 => 0x65a3f96a6589e6d0657e3cb1655ad6176548fcf365386bc5648b31c7642c250c63ce40ab637cf86f630983e062ece9106256236e623d59bb61cbcfb861c4ca0961aab76f619d587e617056346151ec7461437d3a60de9ed75ffebdc45fe8db155faa0f485f42f66a5ee1b02f5ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d7a22bc5d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c5f392f5c5a729c5c09abb45be9bf4c5be0a0df5b77f64b5b4e31865b104e755b0107145aec5f875abc8ed05ab1743c5a659f515a3189ca598a107858d9d41758afec9557fe302e5709eed656bc14ea561f193b55802c59555817c9
  | 8, 6 => 0x7703944876ce8273768084537656ba3b7610422375d9148e75ae762f75a338447506df3b7433b9e77432ac4a74202eff741e585273f2d57473effae773d6544573c806ee739aba4d72ddcc4d723112c271d18b3771219ea5709007b3700d6a296ffb47d66efb5b9c6ecbe70b6e9f6f316e6463096def1a866deb298d6ddf9bf86ddf391b6dc9ac696db8b9526d7021b16d58edfc6ce1db266ccba2d86c9dac1a6c6fb5386c3fb0cc6c2af9786c21c35c6bdfc9916bc50eb06ba5f3e66b6945db6aad1ab56a9e979869a020e96990f250698745fb6905f1de6865a01267d1ec9567c38335679d2e7c66a00faf66963696668492776633c4bb661c891c65a9e554
  | 8, 7 => 0x873a781287229b2986df1b5f86b12f5d86a9c1b5869920c38679d8ee863e8dca85618e77848e7339846c584a84554d61843c13038429fe238379858d8335bccb82af41db82912c538245fc6c81a96b4a81825f16817a4a4980bf2f29808328c380761e00805cdfa18059a2527faddb687f4e6f717ee8f9c37e66cd0b7e5546467e439ce07e29b6107e29734e7e22d36f7dbe67387caee35a7cacc4a47c9d6db97c64df8a7bf5a68f7be7163e7be224367be06ce07b6994847b4f81ea7b0410d47a915ed17a72d5957a4a86af7a0189a879eed83c79eac4a479e4cdcf796de2c7790c87ae78bbf1df7823d80b781bbe88781b5a2d77d546257761408c775fe21d
  | 8, 8 => 0x980b97869749932f973ed5bb971b78fa971576b396bfd52d961097e3960e6f8095f6170295b644f09575775e9535e3b2943c37c093ef512a93b4f316936e5d7d924c0e4492271bc392251e76916cbbed913ca0a890bb5efa904481bd9016997d8ff294fe8feaa4688fd5b8278fb8059a8f7e85b78f76f72b8ebcff4e8e9eb3de8e70a8f48e51afca8e446f9c8e2a5d028d8d8c8c8d7050208d2ca4e58cf9d90f8ca08ee28c39ef2c8c11d1b58bf9ac1f8bf8ef468bd8affb8bd5dd3d8b313f378af699a08af104c38addefd28abc432d8a59084f8a31c07589bf6639897f98c8891d8b73890a1709890870db88895147887fc317887d9a7e878f7c00873abcfc
  | 8, 9 => 0xab8343f3aaf8f363aae6729eaaab0016aa83b7faa9fe99aea8a06769a76ef207a7451c10a7325707a729c84aa707e295a6cad64ca6ca2c42a6c36e48a69ea38aa676e48fa641cd3da6132c8fa53e5d47a51d260fa5131d6fa4f402a5a4c972f6a45d8df3a37e26e0a2dc573ea2bcd0bba2856c09a22ad984a1227608a0580e3aa02f27bea01ea3699fdffdca9f8dc5079f7083209eb0b8559e7fde839e57715f9ddc40279d7dd3be9d74f3089d5b548d9d4e86f59d4346a79d31aa1e9d1ccf2c9c702a6a9bdba5659b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a24df759a1f04419a1ae87b99f3538199563c299953801d992597cc98a02c339856c76d
  | 8, 10 => 0xbca76cc7bc61b383bc2f8825bb73ec4ebb4b2d4bbb314856baf6b536bad4500ebac7e909ba7e2584ba6412eaba5dd02cba193071ba0d321fb9797ea2b94a71c2b917cd8fb91526ddb8a6039ab816bc4ab7f3667ab77b7096b777c4cfb7304f88b6e81122b6b87180b6ad522db574d8fab3a73663b36f1e86b359fd8cb34f9867b3491b5db3294770b2f97e81b2eae545b2d915e7b270e6dfb21132e4b1e4d48fb1b9b89cb1935d20b1835a13b12b8a76b0ba412eb07988ffafe6373aafdf0f0dafb0dd90aed3962eae320383ae0204a9adeac070adb40031acf5c393ac857047ac6a2aeaac0707d9abd6dc81abd1ae2fabb93d63aba938e9aba72f48ab8d39dc
  | 8, 11 => 0xcfe6bf07cfa4cb5dcf83d0f6cf7e006acee80324cee4c0d7cecdbb2dce88a557cdfdc547cd8669b3cd75390ecd3d5fe9cca371dacba16045cb9ed109cb0bf4d2caada87dcaa8a944ca30b375c9d64155c9c2ec3ac9723d2ac95ae30ec93813c2c8f9ad78c8df9adec8ca003fc8056c20c7d6cdfec78ef939c74fc98cc705df31c6fce2b0c6d9260ec6baaf4ac5abd77cc5abd254c57e8c6bc57678aac4c3a943c397ce49c3951c46c35c2706c33e8f23c31a71ffc29e68eec24a4dcbc22f99e2c2054b3fc1c7c6d9c1666d39c1162fb5c0ded9e4c01f313fc007f3c7bf344d4bbe9151c1be3cff8dbda79e73bd919daabd29a123bcfa3e40bceb6dddbcb47917
  | 8, 12 => 0xdffc3c88dff6d8e6dfdf8bdfdfdc66f4dfdbee33df7e4a35df6958f2df632782df333469df3041e7df281c36deea97d0ded08536de635fcdde2863bfde2301cdde1a2cf5dd836026dd2676c2dcdb46dbdb9cc1d4db34880bdacbd15adab1a916da67937eda3bba91d9d7a6ccd980a4dad965f631d96314cbd92f797bd909a4cbd8bf007fd8a058a1d886ad6cd866e599d85153c2d76b586dd7575791d744e4e4d702bf77d6901927d64c5e49d6069045d5e16ecbd54dbb4ed54d50f2d513864bd4f48d21d4950c5cd4029aa7d33a43c5d3261dd9d303e22ad2ef3c3dd271b2e9d220727dd2093797d1bae1c4d18f0176d157a9bfd134612bd0c5d5bfcfe6e6c3
  | 8, 13 => 0xf1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0c94cbff02010b5f00a7f76effe5403ef83ac5cef56e089ef463ff4eee682d4eeddb2bbee9ef714ee5c5056ee43f5cfedaebc5ded87fde6ed235708ec4d3744ec49cb77ec02065ceb9a0147eb96dffceb6e52dfe9ece1f0e9c11186e9ac4e8ae98d012ee955a311e90c618ae8d3dd55e8b74285e8a34a82e8975068e8327a9ee7b46f4be7ab06f8e7ab016fe7a23e5ee6dd75bfe6c9add1e6b6c017e646e807e60659a2e5d309aae5ca1755e5b3348ae59bb07ae59728e6e548998ee5439b84e4fa4eb6e4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae2079320e1b418c1e17f6a1ee1424fc0e02ff8c6
  | 8, 14 => 0xffdd1f43ffdc5800ff42f187ff27f417ff26a433fea82cddfe4a5a22fe1aa226fe02d276fd7c02acfd22c8dffcfd74c7fc481500fbec77adfbd7cab9fbb7c077fba678c4fb8c9ad2fa3b72c5f9305a69f88aecd1f8213c27f81e769cf7e6f7f4f7cd2e3af7705476f6e3b16bf6ba45b7f685e5c2f65a6128f65271f2f5fca222f5d284e5f589f083f4e5aef1f4c26ffbf4abbd70f4a87c20f45aea18f43ab31cf42ebc7ef425906ef412b20ef2d80fa1f2b86089f2806609f2301733
  | 9, 0 => 0xfbec77adf7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eac905a35aa83b7faa4f402a5a11191f4904481bd8e70a8f485e9baae7be7163e6aa615616992b6f763e0daa35e7a48b85c4f4d0e5c19f3644d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd19d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa00fa00fa000000fa00fa00fa000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000fa00fa00fa00fa00f000f000f000f000fcfcfcfcfcfcfcfcccccccccccccccccffff0000ffff00000000000000000000
  | 0, 1 => 0xf000f000f000f000f000f000f000f000cccccccc00000000cccccccc00000000aa00aa00aa00aa00aa00aa00aa00aa00ffffffff000000000000000000000000c800c800c800c800c800c800c800c800cc00cc00cc00cc00cc00cc00cc00cc00fa00fa00fa00fa000000000000000000ffff000000000000ffff000000000000
  | 0, 2 => 0xfa00fa00fa00fa00fa00fa0000000000fa00fa00fa00fa00fa00fa00fa00fa00f0f0f0f000000000f0f0f0f000000000ffff0000ffff0000ffff0000ffff0000f000f000f000f000f000f00000000000aa00aa00aa00aa00aa00aa0000000000ff00ff00ff00ff00ff00ff00ff00ff00fafafafafafafafaf0f0f0f0f0f0f0f0
  | 0, 3 => 0xaa00aa00aa000000aa00aa00aa000000ffffffff00000000fa00fa0000000000f0f0f0f0f0f0f0f00000000000000000fa00fa0000000000fa00fa0000000000fffffffffa00fa000000000000000000fffffa0000000000fffffa0000000000fa000000fa000000fa000000fa000000fffff0f0fffff0f00000000000000000
  | 0, 4 => 0xffff0000ffff0000ffff0000ffffffff0000ff000000ffff0000ff000000ff00ff0000000000ff00ff0000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa33333333333333333333333333333333ffff0000fa000000ffff0000fa000000faf0faf0faf0faf00000000000000000f000f000f0000000f000f000f0000000
  | 0, 5 => 0xff00ff00ff00ff00ff00ff00ff00fffafafafafafafafa0000000000000000faaafaaafaaafaaa000000000000000005ff05ff05ff05ff05ff05ff05ff05ffffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000
  | 0, 6 => 0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc800000000ffffffff00000000ffffffff0000000000000000ffffffffffffffffcccccccccccccccccccccccc00000000ffffffff00000000ff00ff000000000055555555555555555555555555555555ff00ff00ff00ff000000000000000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
  | 0, 7 => 0xaaaaaaaaaaaaaaaa0000000000000000c8c8c8c8fafafafac8c8c8c8fafafafafafafafafafafafafafafafafafafafa33333333000000003333333300000000ccccccccccccccccc800c800c800c800f0f0f0f0fffffffff0f0f0f0ffffffffaa00aa00aa00aa000000000000000000aa00aa00aa00aa00ff00ff00ff00ff00
  | 0, 8 => 0xff00fa00fa00fa00ff00fa00fa00fa00000000ffffffffff000000ffffffffff0000ffff0000ffff0000000000000000ffffff0000000000ffffff0000000000ff000000ff000000ff000000ff000000cccccc0000000000cccccc0000000000ffffffff00000000cccccccc00000000aaaa8888aaaa8888aaaa8888aaaa8888
  | 0, 9 => 0xffffffffff00ff000000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000ffffccccffffccccccccccccccccccccffff0000ffff0000ff000000ff000000ffffccccffff0000cccccccc00000000ffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000faf0faf0faf0faf0faf0faf0faf0faf0
  | 0, 10 => 0xfff0fff0fff0fff00000000000000000ff00ff0000ff00ffff00ff0000ff00ffff00cc00ff00cc00cc00cc00cc00cc00fafafafafafafafafafa0000fafa00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f320032003200320032003200320032000fff0fff0fff0fff0fff0fff0fff0fffffff0000ffff0000f0f00000f0f00000
  | 0, 11 => 0xffff0000fafa0000ffff0000fafa000000000000ffffffffffffffffffffffffcccccccccccc0000cccccccccccc0000fffffffff0f0f0f00000000000000000fffffffffa00fa00fffffffffa00fa00c800c800c800c800c000c000c000c000cdffcdffcdffcdffcdffcdffcdffcdffcc00cc00cc000000cc00cc00cc000000
  | 0, 12 => 0x33003300330033003300330033003300ffff0000ffff0000cccc0000cccc0000ff00aa00aa00aa00ff00aa00aa00aa00cc00cc00ff00ff00cc00cc00ff00ff00ffffff00ffffff000000000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffff0000ffff0000f0000000f0000000ccccccccccccccccc0c0c0c0c0c0c0c0
  | 0, 13 => 0xc8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffffffff0000ffffffffffff0000fffffffffafafafa0000000000000000ff00ff00ff00ff00ff000000ff000000ffffff00ff00ff000000000000000000cc88cc88cc88cc88cc88cc88cc88cc880000ffff0000ffffffffffffffffffff
  | 0, 14 => 0xfffffafa00000000fffffafa00000000ffffffff00000000ffff000000000000f0f0f000f0f0f000f0f0f000f0f0f000fafafafafafafafafafafafa00000000aaaaaaaaaa00aa000000000000000000ff00ff00ff00ff00cc00cc00cc00cc00ffff0000ffff00000000ffff0000fffffffffa00fffffa00fffffa00fffffa00
  | 0, 15 => 0xcccccccccccccccccc00cc00cc00cc00fc00fc00fc00fc00cc00cc00cc00cc00aa00aa00aa00aa00fffffffffffffffff000f000f000f000c000c000c000c000aa00aa00aa00aa008800880088008800cccccccccc00cc00cccccccccc00cc00cccccc00cccccc00cccccc00cccccc00ccccccccccccccccc8c8c8c8c8c8c8c8
  | 1, 0 => 0xff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffff0000ffff0000ffffffffffffffffffffff0000000000ff00ff0000000000ccccccccccccccccc000c000c000c000fffffa00fffffa000000000000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0cc00cc0000000000cc00cc0000000000
  | 1, 1 => 0xfffffafafffffafa000000000000000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ffafac8c8fafac8c8c8c8c8c8c8c8c8c8ccccccccffffffffccccccccffffffffffffffffff0000000000000000000000f0f0f0f0f000f000f0f0f0f0f000f000ffffaa00aa00aa00ffffaa00aa00aa00
  | 1, 2 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ccccc800ccccc800ccccc800ccccc800aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffff0000ff0000000000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000aaaaaaaaaaaa0000aaaaaaaaaaaa0000cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdfafa0000fafa0000fafa0000fafa0000
  | 1, 3 => 0xffffcc00ffffcc00cc00cc00cc00cc00cccccccccccc0000cccccccc00000000ff00ff00ff000000ff00ff0000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0f000f000f000f000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aa00aa00aaaaaaaaaaaaaaaa00ff00ff00ff00ffffffffffffffffff
  | 1, 4 => 0xffffffff00ff00fffffffffff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffffffffffff00000000fa00fa0000000000f000f00000000000ffffffff00000000fafafafa000000000000ffff00ffffff0000ffff00fffffffffffcfc00000000cccccccc00000000fa00fa00fa00fa00ff00ff00ff00ff00
  | 1, 5 => 0xaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0fa00fa00fa00fa00c800c800c800c800ffffffffffffffffffff0000ffff00000f0f0f0f000000000f0f0f0f00000000ff00ff00ff00ff00f000f0000000000005ff05ff05ff05ff0fff0fff0fff0fff00ff00ffffffffff00ff00fffffffffff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 1, 6 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaa00aa00aaaaaaaaaa00aa00ffff0000ffff0000aaaa0000aaaa0000ccffccffccffccffccffccffccffccffc888c888c888c888c888c888c888c888ccccc8c8ccccc8c8ccccc8c8ccccc8c8f0f0f0f0f0f00000f0f0f0f000000000
  | 1, 7 => 0x3232323232323232323232323232323200ff00ff00ff00ff00ff00ffffffffffffff0000ffff0000fafa0000fafa0000ccccccccc0c0c0c0ccccccccc0c0c0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00f000f000f000f000f000f000f000f00ffffccccffffcccc0000000000000000f0f0f000f0f0f000f000f000f000f000
  | 1, 8 => 0xff00ff00fa00fa00ff00ff00fa00fa00ccccccccc8c8c8c8ccccccccc8c8c8c8fafafafa00000000fafafafa00000000ffff0000ffff0000fa000000fa000000aaaaaa00aa00aa00aaaaaa00aa00aa00cccccccc00000000cc00cc00000000000000000000ff00fffffffffffffffffff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 1, 9 => 0xcccccccc88888888cccccccc88888888ff00fc00ff00fc00cc00cc00cc00cc00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffffff00000000f000f00000000000ccccccccc000c000ccccccccc000c000ff00ff00ff00ff0000ff00ff00ff00fffffff0f0fffff0f0fffff0f0fffff0f0faaafaaafaaafaaafaaafaaafaaafaaa
  | 1, 10 => 0xff00ff00ffffff00ff00ff00ffffffffffffff0000000000000000ffffffffffff0000ff000000ffff000000000000fafafafaaaaaaaaa0000000000000000fa00fa00fa00fa00aa00aa00aa00aa00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fcccccc00cccccc00cc00cc00cc00cc00fafafafafafa0000fafafafafafa0000
  | 1, 11 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffffffffffffffffa00fa00fa00fa00aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffffff0000ff000000ff000000ff000000aa00aa00aa00aa00a000a000a000a000aaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 1, 12 => 0xfafffafffafffafffafffafffafffaffccccccccc800c800ccccccccc800c800cc00cc00cc00cc00cc00cc0000000000ffffcccc00000000cccccccc00000000c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0fffffafafafafafa00000000000000000505050505050505ffffffffffffffff050f050f050f050f050f050f050f050f
  | 1, 13 => 0xffffffffffffffffff00ff00ff00ff00ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000aaaa8888aaaa88888888888888888888ffff0000ffff0000ffff5555ffff5555fffffffffffffffff0f0f0f0f0f0f0f0fafafafaaaaaaaaafafafafaaaaaaaaa05050505050505050505050505050505
  | 1, 14 => 0xaaaaaaaaaaaaaaaaa000a000a000a000fffffffff0f0f0f0fffffffff0f0f0f0ffffffaaffffffaa0000000000000000f0f00000f0f00000f0f00000f0f00000ffffffffaaaaaaaaffffffffaaaaaaaafffffffffafafafafffffffffafafafafaf0faf0aa00aa00faf0faf0aa00aa0055005500550055000000000000000000
  | 1, 15 => 0xfffffafaaaaaaaaafffffafaaaaaaaaaffffff00ff00ff00ffffff00ff00ff00ffffffffff00ff00ffffffffff00ff00000000000000fffffffffffffffffffffffffafafffffafafffffafafffffafafafaaaaafafaaaaafafaaaaafafaaaaafff0fff0fff0fff0fff0fff0fff0fff0aa88aa88aa88aa88aa88aa88aa88aa88
  | 2, 0 => 0xffffffffff00ff00ff00ff00ff00ff0055505550555055505550555055505550ccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffff33333333333300003333333333330000aaaaaaaaaaaaaaaaaaaa0000aaaa000055005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaff
  | 2, 1 => 0xffff0000ffff0000ffffffffffff00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffccccffffccccffffccccffffccccaaaaaaaaaaaaaaaa8888888888888888ffffffffffffffff000000000000ffffbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffff00ffffff00ffffff00ffffff00
  | 2, 2 => 0xff00ff00aa00aa00ff00ff00aa00aa0005050505050505050000000000000000ffffffcc00000000ffffffcc000000000f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaa000000000000000000f000f000f000f000f000f000f000f000003333000033333333333333333333aaaaaaaaaaaaaaaaffffffffffffffff
  | 2, 3 => 0xff00ff00ff00ff00ff00cc00ff00cc00ff00ff00f000f000ff00ff00f000f000ffffffff00000000ffffff0000000000aaffaaffaaffaaff00ff00ff00ff00ffffff0000ffff00ffffff0000ffff00ffaaffaaffaaffaaffaaaaaaaaaaaaaaaafffffffffffff0f00000000000000000fa00aa00fa00aa00fa00aa00fa00aa00
  | 2, 4 => 0xf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ff00ff00ff00ff00fa00fa00fa00fa00aaaaaaaaaaaaaaaaffffffffaaaaaaaa00000000ffffffff00000000ccccccccffffaaaaaaaaaaaa00000000000000008888888888888888cccccccccccccccc03030303030303033333333333333333
  | 2, 5 => 0xfe00fe00fe00fe00fe00fe00fe00fe00f0fff0fff0fff0fff0f0f0f0f0f0f0f0ccccccccddddddddccccccccddddddddc8c8c8c888888888c8c8c8c888888888ffffffffffffffffcccccccccccccccc0000ffff0000ff000000ffff0000ff0055554444555544445555444455554444ff00aa00ff00aa00ff00aa00ff00aa00
  | 2, 6 => 0xfafaaaaafafaaaaaf0f00000f0f00000000000000000000000ff00ff00ff00fffffffffff000f000fffffffff000f00033333333333333333030303030303030ccccccccffccffccccccccccffccffccfafafafafafafafaffffffffffffffff000000ff000000ffffffffffffffffff05050505555555550505050555555555
  | 2, 7 => 0xfffffcfc00000000fffffcfc00000000ff00fa00ff00fa00ff00fa00ff00fa00faf0aa00faf0aa00faf0aa00faf0aa0055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500faaafaaafaaafaaaf000f000f000f000ff05ff05ff05ff05ff05ff05ff05ff05
  | 2, 8 => 0xff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaaffffccffccffccffccffccffccffccffccfffff0f000000000fffff0f000000000ffff0000ffff000000ff000000ff0000ff00ff00ff00ffffff00ff00ff00fffffafafafafafafafaaaaaaaaaaaaaaaaa0f0f0f0f0f0f00000f0f0f0f0f0f0000
  | 2, 9 => 0xffffffffffaaffaa0000000000000000aaffaaffaaffaaff0000000000000000aaffaaffaaffaaffffffffffffffffff88888888aaaaaaaa88888888aaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000fffffffffffffffffafafafafafafafa05050505050505050f0f0f0f0f0f0f0f
  | 2, 10 => 0xffffffffffffffff00ff00ff00ff00ffffffffff00000000fffffffffffffffffffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaaccffccffccffccffccccccccccccccccfefefefefefefefefefefefefefefefef0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ccccccccccffccffccccccccccffccff
  | 2, 11 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0fcfcfcfcf0f0f0f0cccccccc0000000000000000ffffffff0000000000000000ff00ff00ff00f000ff00ff00ff00f000ddddddddddddddddcccccccccccccccc55555555555555550000000000000000fcfcfcfc00000000cccccccc00000000fa00fa00aa00aa00fa00fa00aa00aa00
  | 2, 12 => 0xcfcfcccccfcfcccccfcfcccccfcfccccfc00fc00fc00fc00fc00fc00fc00fc00050005000500050005000500050005000000ffff0000ffff0000aaaa0000aaaaff00ff00ff00ff00ffffffffffffffffffffffffffff0000ffffffff00000000ccffccffccccccccccffccffcccccccc33333300333333003333330033333300
  | 2, 13 => 0xf000f000f0f0f0f0f000f000f0f0f0f0fffffffffffffffff000f000f000f000feccfeccfeccfeccfeccfeccfeccfeccffff0000ffff0000ffffff00ffffff00ff00ff00ff00ff00ee00ee00ee00ee00ccffccff00000000ccffccff00000000fafafafafafafafafa00fa00fa00fa00aaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 2, 14 => 0xcc00cc00cccccccccc00cc00ccccccccffaaffaaffaaffaaffaaffaaffaaffaa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affffff00ffff00000000000000000000ffffff00ffffff00ffff0000ffff000055555555555555554444444444444444ffffffffccccccccffffffffccccccccffffffff00000000ffccffcc00000000
  | 2, 15 => 0xffff0000ffff0000fffff0f0fffff0f0aaaaaaaaaaaaaaaaaaaaffffaaaafffff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ccccccffccccccffccccccffccccccff000000000000000000000000ffffffffaaaaaaaaaaaaaaaa00aa00aa00aa00aaccccccccccccccccccffccffccffccffff00ff00ff00ff00aa00aa00aa00aa00
  | 3, 0 => 0xf0f00000f0f00000f0f00000f0fffffaaaaaaaaaaaaffff000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f0000fa00fa00fa00fa00fa00fa00fa00fa00ff00ff00ff00ff00000000000000000000ffff0000ffff0000ff000000ff00
  | 3, 1 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0fff5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0aaaaaa00aaaaaa00aa00aa00aa00aa00ffffffffffffffff0000000000ff00ffffffffffff000000ffffffffff00000055555555555500005555555555550000aaaaaa00aaaaaa000000000000000000ccfcccfcccfcccfcccfcccfcccfcccfc
  | 3, 2 => 0xffffffff000000ffffffffff000000fffaf0faf0faf0faf0aa00aa00aa00aa00ff00ff00ff00ff00ff33ff33ff33ff33f0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffffffffffffff00ff0000000000ffffff00ffffff00ff00ff00ff00ff0033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00
  | 3, 3 => 0xffffffffffffaaaa000000000000000033223322332233223322332233223322ffffffccffffffcc0000000000000000fffffcfcfffffcfccccccccccccccccc0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000ffffffffffffffff000000ff000000ffccccccccfcfcfcfcccccccccfcfcfcfc
  | 3, 4 => 0xfac8fac8fac8fac8fac8fac8fac8fac8aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffaaffaaaaaaffaaaaaaffaaaaaaffaaaacc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaaaaaaaaa00000000ffffffff0f0f0f0fffffffff
  | 3, 5 => 0xaaaaaaaaaaaaaaaafafafafafafafafaff00fc00ff00fc00ff00fc00ff00fc000f0f0f0f0f000f000f0f0f0f0f000f00ff00f000ff00f000ff00f000ff00f000cccccccc00000000c0c0c0c000000000ffff0000ffff0000ffff0f0fffff0f0ff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ff
  | 3, 6 => 0xffffffff00000000aaaaaaaa00000000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff050505050505050555555555555555550000000000000000ffffffff00000000000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333ccffccff00ff00ffccffccff00ff00ff
  | 3, 7 => 0xff00cc00ff00cc00ff00cc00ff00cc00ff00ff00ff00ff00ff00ff00cc00cc000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff0033333333330033003333333333003300fffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000cccccccc00000000cccccccccccccccc
  | 3, 8 => 0xfcf0fcf0fcf0fcf0cc00cc00cc00cc00aaaafafaaaaafafaaaaafafaaaaafafaffffffffffffffff00000000ffffffff0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f0000000000a0a0a0a0a0a0a0a0000000000000000cc00cc00cc00cc00c000c000c000c00000000000ffffffff00000000f0f0f0f0
  | 3, 9 => 0xff000000ff000000ff000000ff0000ffff0000ffff0000f0f00000f0f00a000a000a000a000a000a000a000a00fcfcfcfcfcfcfcfc0000000000000000fcccfcccfcccfcccfcccfcccfcccfcccfafafafafafafafac8c8c8c8c8c8c8c8ffffffffffff0000ffff0000ffff0000cccccccccfcfcfcfcccccccccfcfcfcf
  | 3, 10 => 0x33003300000000003300330000000000cccccccccccccccccfcfcfcfcfcfcfcfff00ff00000000000000000000000000ffffffff00000000eeeeeeee0000000000000000ffffff0000000000ffffff005544554455445544554455445544554455555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafa
  | 3, 11 => 0xfafafafafa00fa00fafafafafa00fa00ffffffff00000000ffffcccc000000000000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccffffffffcccccccc0000000000000000ffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000
  | 3, 12 => 0xffffffaa00000000ffffffaa00000000000f000f000f000f000f000f000f000ff5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ffffffffcc00cc00cc00cc00ccccccccccccccccffffffff00000000ffaaffaa00000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 3, 13 => 0xffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc0000000000005555555555550000555555555555ffffaaaa00000000ffffaaaa0000000005550555055505550555055505550555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffff
  | 3, 14 => 0xffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000fafafa00fafafa00fafafa00fafafa00ffffaaaaffffaaaaffffaaaaffffaaaa05055555050555550505555505055555fffff000fffff000fffff000fffff000
  | 3, 15 => 0x33333333222222223333333322222222ccddccddccddccddccddccddccddccddffffffffffffff000000000000000000fafac8c8fafac8c8fafac8c8fafac8c8ccccccccccccffffccccccccccccffffaabbaabbaabbaabbaabbaabbaabbaabbffffffff00000000ffffffff0f0f0f0fff00ff00ff00aa00ff00ff00ff00aa00
  | 4, 0 => 0xff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00ffffffffaaaaaaaa0000000000000000f0fff0f0f0fff0f0f0fff0f0f0fff0f0aaaaaaaaaaaa0000000000000000000000ff00ff00ff00ff00cc00cc00cc00cc
  | 4, 1 => 0xaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ffff00ff00ff00cc00ff00ff00ff00cc0000000000f0f0f0f000000000f0f0f0f0ccffccccccffccccccffccccccffccccaaaaaaaaaaaaaaaaaaaaaaaaffffffff333333333333333333333333000000000000000000000000ffffff00ffffff00
  | 4, 2 => 0xffffffffff00ff000000ffff0000ffff0000ffff00000000ffccffccffccffcc000000000000000000ff00ff00ff00ff00ff00ff00000000cccccccc00cc00cccccccccc00cc00ccfffafffafffafffafffafffafffafffaffff0000ffff000000000000ffff000000000000000000000000ffff0000ffff
  | 4, 3 => 0xff00ff0000000000ff00ff000000000000ffff0000ffff0000cccc0000cccc33303330333033303330333033303330ffffffff00000000ffffffff33333333aa00aa00aaaaaaaaaa00aa00aaaaaaaaffffffffffffcccc0000000000000000ccffccffffffffffccffccffffffffffaaaaaaaaaaaa0000aaaaaaaa00000000
  | 4, 4 => 0xfffffffffffffffff0f0f0f0000000000000000000000000ffffffffffff0000cccfcccfcccfcccfcccfcccfcccfcccffffffafafafafafafffffafafafafafaffaaffaaffaaffaa0000000000000000ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaaffffffff00ff00ffffffffff00ff00ff
  | 4, 5 => 0xf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f555555500555555005555550055555500aafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00fafafafaaaaaaaaaf0f0f0f000000000
  | 4, 6 => 0x333300003333000033330000333300ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff33ff33ff33ff33fffffffcfcfffffcfc0000000000000000f000f000f000f000f0f0f0f0f0f0f0f0aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff55555555555555555555000055550000
  | 4, 7 => 0x55555555000000005555555500000000000000005555555555555555ffffffccffffffccffffffccffffffccccccccccccccccccffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 4, 8 => 0xffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaa00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccffffffffccccccccccccccccccccccccaaaaaaaaffffffffaaaaaaaaffffffff
  | 4, 9 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffaaaaffffaaaa0000000000000000ffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffeeffeeffeeffeeffeeffeeffeeffeefff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 4, 10 => 0xfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaa0303030303030303030303030303030300000000000000003333333333333333ffffffffffffffffff000000ff000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0
  | 4, 11 => 0x330033003300330033003300330033fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff000f0f0f0f0f0f0f0f0000000000000000fffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffcccc
  | 4, 12 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffccffcc00000000ffccffcc0000000000550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaaffffffffffffffffffaaffaaffaaffaa0f0f00000f0f00000f0f00000f0f0000fff0fff000000000fff0fff000000000
  | 4, 13 => 0xffffffffffffff00ffffffffffffff00ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffccffccffccffcccccccccccccccccc00005555000055550000555500005555fcfcfcfc00000000fcfcfcfc00000000ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffffcccc00000000ffffcccc00000000
  | 4, 14 => 0xffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00fffffff0fffffff0fffffff0fffffff0fffffffff0f00000fffffffff0f00000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffcc
  | 4, 15 => 0xffaaffaa00000000ffaaffaa00000000fff0ff00fff0ff00fff0ff00fff0ff00fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffccffccccccccccffccffccccccccccfffffffffcfcfcfcfffffffffcfcfcfcffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0
  | 5, 0 => 0xffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0x20200141f0114140780601409500c02014000754160180e0300050501c0180506d40303c0500009506819018050114030500201418505017018050314160540503000505013014120314030441000400503c0e0340c0014030180b00009500c060280002540801c06014045
  | 5, 0, 1 => 0x220700601404500c0f0140008540305002004045
  | 6, 0, 0 => 0x3500c140e00f01580000c14058060dc04600006028240d8000c580000c06008050100060003500c0f0140d0018000ac11018340900c6000140cc06014320c580000c14018300b004600003018050bc000b980000c11018050002d600003050060382c0118000502a03c050900c60002b0a8060142403180002029018050902860000303c0d08c27011800098250182408c046
  | 6, 0, 1 => 0x305047018050118000202901805034046000030501603c3001180010c06014241180460000305806014041158001104301842090046000030501603c0e0118000501101841100046000080a406014040fd800050110183e0d8046000140cc3d018050c580000c14058060f004600003050160183b011800050160e8050d80460000305806014000c580000c0f014000c4396
  | 6, 0, 2 => 0x30500f1542401180000c11150060140060000305002014530118000502a018050c80c60000305016018520118000d403050050345160000304406140050b98000502503c050904f6000140a84e0142403180000c160180509c0460003500c140581501580000c1405806134046000031300f014240c58000440612c2403000600014128490142407580000c141200f08c046
  | 6, 0, 3 => 0x30500f1740d01180000c060080509c0460003500c0f0140d09d800044150142417000600035098250180509180000c14058060280460005b0501c0180501180000c140180216804600003050061642c0118000202901858090046000140a83d0180503180000c0f0142400057600014158060142401180000c0f0380d01000600003050200141f011800050330182408c316
  | 6, 0, 4 => 0x3050060080a0118000d4030500f0280d600003050160186201180000c1405815038046000030500f1800d011800020110185d090286000140a8060d02403180005033018050c43960000303c610140d01180000c11140600901d60001403c0d08c3601180000c1403c0501021600003018050b00400180000c5f058060140460005e0502a018050918000d40305016018236
  | 6, 0, 5 => 0x304406038000b980000c1403c0d19c046000080a40617424011800050250f4060144f60000303c0e090000c58000d4030504803c0560000305011040050618000502a0182408c0c600003058060146601180000c140380d144046000030580f0140400180005025018050c84f6000030506503c050118000500f190240d80460000310c0f0142418d80000c14058150c0046
  | 6, 0, 6 => 0x30180a034000c580000c0f18405090316000030180a000310fd8001b4080580601404600014058060143601180000c14058060146c6000030500514c2c01180000c2b03c050340460000303c0e0342701180000c11018300002e6000031ac0f01424001800098250180e090046000030440f014000b580000c1403c050906a60000305016018690118001a0030180a090316
  | 6, 0, 7 => 0x350500f0140d0d980000c140583a014046000140447401805031800050250180513c736000111285001424075800050250182408c4f600003050061c84001180000c11018050907160002b044060382403180005011128050743f6000031c0190180501180000c141200f1bc04600003018050b02701180005011138051b80c600003088160180501180000c1403c050344f6
  | 6, 0, 8 => 0x26094061e82401180011043018790900460004410c06014040fd80000c16054050100060000305016018780118001dc140580601404600003050060282c01180000c1404c0504804600003050110183e01180000c1603c0509c0460007604406038240018000202903c050900460000310c750142418d80000c141200f038046000141280f0140d01180005006008050d8046
  | 6, 0, 9 => 0x3050160180520980000c0f1340d01000600003050162040501180000c140180a01009600026094062002401180000c140580f028046000140cc061fc240c580000c140187e0340460000304410014000758001f4030500f014046000140cc06038240c580000c140147c1ec046000030140d1440400180005033058060140460004410c060140d0118000502a018051b80c6
  | 6, 0, 10 => 0x1404406128050b980002029018050c8046000030500f0d00d0118000440e090530300060001403c0e034360118000982522405090046000032201403c0501180000c160182301000600003050870180509180005011218050900460003500c14058060c180005011054050302e60003500c14058060398002143500c160180560008401805090000c580000c1403c83034046
  | 6, 0, 11 => 0x31200f0140400180000c14044062300460001403c8b0343601180000c160540509c0460000305016018050a18000502a0180e0900c600014018050b03601180000c1403c050346360000301424144000c580000c0f0280d010006000080a43d0180501180000c11018010003f60001403c051040d01180000c140180b0b004600003044060140008580005025018050908a6
  | 6, 0, 12 => 0x304406134000b980000c140582314c0460000305007018050118000501603c050d804600003044900180523d800238140440601424600026094050905301180000c1423405090046000030440514c000b980000c050345109c046000140581e0180501180000c1405c06014046000030500602c0402580000c1403c64090046000030501603c0b01180000c0f13424000316
  | 6, 0, 13 => 0x11138050900c00180000c140280d144046000030580608c2701180000c4c0187f090316000080a4060902301180000c14058062580460004410c060149501180009406014240109460003301805090000c58000201124c0524804600003058061400501180000c4c0580601404600003050160540a01180000c140580624404600003050160187901180000c2605806014046
  | 6, 0, 14 => 0x9d018050900c00180000c0f0280d09c0460000f0140d0d804001800098250180a0900460000304405270000fd80000c140589b0140460000304406028000b980000c1403c9a08c0460000305806014000b98000d40305806014006000030500f01499011800050250180e0904f60009800c060282400180000c1405806014046000030501625c0501180000c0f02824000316
  | 6, 0, 15 => 0x14044062842401180000c1404c0503404600011018340900c00180000c1428006014046000140a813014240318001104303c0509004600003050160540b01180000c49014240001d6000140cc05090530c58000a8060142403000600003050051f00d0118000500f0380d0100c6000030189f090000c58000440627824030006000031200f0142701180000c1408005034046
  | 6, 1, 0 => 0xf014240d8000c580000c14058a601404600003058060380400180005005034510d804600014094061e82413d800050110184b0900c6000a50500f0140d0318000201124c05090286000030180a0c8000c580000c141200f0280460003301805090270c580305006008a40140470003500c140580514d8000501128c060142e60002501805090a201180005016054050d8046
  | 6, 1, 1 => 0x305016014ac011800050330180a090316000080a4930142401180004406014360002e600014094062002413d800050062ac050900c600003050160185d01180000c14018052a80460003500c160180509d80005011054051703f600035020290180509180009806014242a404600003050162a005011800050060142429c316000030f406028000c580000c1601830010006
  | 6, 1, 2 => 0x305016018b1011800050110180e0302e6000112c0050900c00180000c1405806180046000030500f014af01180000c1403c7f0340460003500c1403c05269800094060142413c006000140a8050905303180005016018230d80460000305006014ae01180000cad03c050340060001101805104000fd8000500f038240303160008500c0f0140d01180003c05034270d8046
  | 6, 1, 3 => 0x30500f22c0d01180000c140580e14c0460004410c7501424011800110430f4060140460001403c0a0343601180009825018052d40460000304406014b40b980000c14018050b00460000804406038240a18000a8060142409c0c6000030500f2cc0d01180000c14058062c80460000326c05090000c580005025224050904f60004410c06014320118000d403050160180a6
  | 6, 1, 4 => 0x32e005090000c58001a00303c0503404600025018050904f25180000c160183009c0460000301855090000c58000502a0180a0900c60000303c050340c00180000c2b05806014046000030580603827011800020290180e09004600003044b7014240118002d81101805090046000141200f0143601180000c140580619c04600003050110400101180000c140583014c046
  | 6, 1, 5 => 0x3050160149c0118000d41405806014366000680440603824031800094060142409c4f60003500c140580602d800110430182408c0460004410c060142418d80000c1403c0a2d404600014058150140403180000c140449c090b960000304481014000b980000c1403c0e26804600003050160180513d80000c06028000c4396000030500f1e80d011800050250142414c4f6
  | 6, 1, 6 => 0x1401805090be0318001a00303c0509031600003044bd018050b98001101403c05034046000030580601400025800050250180a0904f6000110180e0340c00180000c1403cbc03404600003050161380501180000c14058bb014046000110180e030000fd8000502a018050480c6000030503803c0501180000c14058052e80460000313006028240c5800050160184a014046
  | 6, 1, 7 => 0x3058c40180501180000c140140d144046000030500f014c301180009825018050103f6000030500f0343c01180005033018c209031600003058061340400180000c0f0140d000316000c1050250180509180000c14058750140460006800c11018050b980000c14058053000460000303c05000310fd8000202908005090046000030580514c0400180000c14058062fc046
  | 6, 1, 8 => 0x30500f1340d01180000c0f1542401000600014058060c03601180000c14058060d004600003018051c8000fd80000cc803c0500031600003050c7018300118001f43500c1403c0560001405806038360118000443d054050300060001404406104242e580000c0f0142400031600026094060140d01180000c14058063180460005f044c50180501180000c0f0140d010456
  | 6, 1, 9 => 0x80a4060141f01180000cc905002014046000140580622c3601180000c140580608c04600003050160180518d80000c160180a0100060001401805090a913d8000501601805104046000030500f0142c01180000c430180a09063600003050150080501180000c11018050002e600035110430180509180000c140580f2c80460001421006014240c580000c0f0149a010006
  | 6, 1, 10 => 0x140cc060140d0c580005033018050c43f60001428c160180501180005025018052d44f600003044600900007580005011314060146c60000305006008230118000d4030500f03423600077044900180501180000c160145309c046000031ac0602824001800020290142414c04600003050060142432980000c140180a0906a6000030500f0140402580000c2603c0a090046
  | 6, 1, 11 => 0x3050063382401180000c160180a09c04600016018050d804001800020290180a0900460000303c051980d01180005033018050903160000305016334050118000500633005090316000030500f32c0d01180000c0f0149a09c046000030580602c0400180000c1403c62034046000030501602853011800110430180e090046000140444e0140c0fd8000cc4c01805090316
  | 6, 1, 12 => 0x14274060142403180000c16018052d00460000305011014243498001b40803c0503404600003018d1090000c58000502a018050303f6000030501624c050118000440f0382403000600014058060380403180000c1403c0a2680460003500c1403c0526580002011340060140460003500c140580601580000c140580633c046000140cc9b014240c580000c14054050b0046
  | 6, 1, 13 => 0x3050160186f01180000c140180a34c046000140580514c360118002600303c05090006000140a8060142403180000c1403c6226804600003050160180506d8000d40305006008056000030500608c2c01180029414058060140c6000030500627c240c580000c140580b14c04600011128050900007580000c50124050901d60000305002014040758000502a018050340c6
  | 6, 1, 14 => 0x14044060142435980000c1405806038046000032b4160180500180000c16204050100060008500c160180501180005806014270d8046000030501603c2301180035425018050900460001409406014241a980000c14058060148f6000260940f014240118000d403050a0018056000030580602c2701180000c1103c050002e600003050061c8242e580000c1101805000d46
  | 6, 1, 15 => 0x2536806014240118000443d0180e0300060000305016018b301180000c5f044060c0046000030500f014d90118000500f0149a0d8046000140cc06014d80c580005025018050344f60000801805090d70118000503303c05034046000110180e0c80c0018000500f3300503404600026094060142413d80000c0a0905300031600014094060144f0fd80000c14058061fc046
  | 6, 2, 0 => 0x32f4160180501180002029018052480460005e0440603824001800068140580601404600003044060140002580000c14018020380460003500c1403c0e03580000c0f01432000316000140444a014dd07580005025018050904f6000850d40303c0503580000c140580622c0460001401805090dc01180000c4c26c050903160000336c0601424011800050160180a0d8046
  | 6, 2, 1 => 0x3050160187a0118000503303c050903160001403ccc014240c58003840304406014006000030500f014e001180000c1403c0a0904f60003500c14018050b18001a003058060140460004410c050905301180000c1437c0201404600003058060140c00180009825018050c804600003044062300400180000c1437806014096000030f40f014000c580000c0f03423010006
  | 6, 2, 2 => 0x30500d08c51011800050160180b0d804600006038240bc0c0018000d4030501603c0560000305011018301b180000c14058061640460000305016054230118000ac11138050900c60000305006008e301180000c1403c05034286000030501101805389800260140cc060142460000304415014000b980000c4301879090636000260943d0180501180000c140449c100046
  | 6, 2, 3 => 0x305016018e601180000c11018230002e6000140a80639424031800110140580601404600003050162240501180000c5003c05034046000030187f090000c580000c4c03c050340460000305016018bc01180004406390240300060004410c060282401180000c1403c79034046000030980f0140d01180000c0f090230003160000305011204050b980000c1601805010006
  | 7, 0, 0 => 0xc14018340902f011c0305006034230bc04700cee01805090ed011c03044060140d00031700c110184d3b004001c033ac110180509004700c14044ea09023075ca50501103c050900c700c14044e90180a011ca50ac11018050900c7050110f4a301805011c3500c1404406014e8700c14044e701805011c140180e0902f0d804700c140440a0c853011c440501101805090047
  | 7, 0, 1 => 0xc140f41601453011c35050110184a01424700c11018050103f115c3500c14044052702473c814044c501805011c03050113c40601404700c14044060902318dc030501101805010f0700c140440f038040fdc03050ef0142414c31700c1101805090270a1c9800c1403c0509004700c140a4060141f011c1404405090510d804700c14044060343c011c1401849014240d8047
  | 7, 0, 2 => 0xc140440f014f7011cf6044150142401000700c140447909053011c030501101805090f5700c140440f014040b9c030501103c0e03404700cc9044f403824011c3500c1404405090ba700c140440601404351c1401805104240bc04700c260440509053011c03050ea014240bc1d700c140941601805011c03050290142414c04700c140443d02853011cf300c14044060c0047
  | 7, 0, 3 => 0xc111400509053011c030444c0142414c04700c14018050902f18dc0304406014240003173f0030501101805091c033ec112400601404705011018052d436011c14044fa018050d80470d403050112ec05091c03050f903c2408c04700c06028240bc04001c03050112ec053e0047050062cc240bc36011c03044060283209c04700c110180503404115c11018050c836010007
  | 7, 0, 4 => 0xc110185509004001c03050110182440c0470440f0142409c36011c140188b0902f0d804700cad0440601502001c030501103c0540404700c140440f01500011c033bc060142409c3173d814044152f024011c033fc14044060140471f43500c1404406015c3500c140444e01424700c1404406134040fdcfe050250180509004700c140444e0146e011cfd050250180e090047
  | 7, 0, 5 => 0x1b4080440601492011c030ac110180e09004700c1403c051c824011c1404406014920d804700c1101850014dd011c03044060149a01000700c110902314c27011c030a4060142409c04700cad0440f01424001c030443d0180a09c04700c14044061340d011c110f4060143601000700c14298050c82f011c8500c1103c0509004700c3d0580601427011c032b41405806014047
  | 7, 0, 6 => 0xc1441c06014240c5c03050113200f038047050110180e0c804031c030501103c3009004700c140440601506011c0305011018050b004700c140440f1fc24011c1404406414240d804700c1404406028240a1c0000c140580514c04600c110180509004115c030500a0905301031700c110187909027011c03050110190409004704406054050900c001c03044b801424010007
  | 7, 0, 7 => 0x50110f40603804031c03050110180e0904f700c14044064283c011c3500d09050110180570d403050111d405091c3500c140443d01805700c140443d018cf011c030142414c2f09c04700c14058ea01805011c3500c110142414c00700c140f4a60142f011c03110430180509004700c140447401805011c3500c140180f0140d74204410c0601424011c030501124c050c8047
  | 7, 0, 8 => 0xc140f4160180a011c140440f028240d8047434140440610424011c03050430580601404700c11018051990c011c03050ef0180a09031700003058060142701180305011018050910b700c143e41601805011c030180a0902701031700c112980509004001c0002029018050900460d4030440613424001ca505011138050900c700c140440f2cc24011c030500612405364047
  | 7, 0, 9 => 0xc142980509112011c03044061742401000700c110182444404001c03050110180501009700c1403c050c8040c5c03044c80180509c04700c110f406014b4011c03050110180e3a0047294140440601432031c03050110580f014047440030501101805011c03098110180a09004700c140440f22c24011c3543c030440601424700c140a40602824011c03044060150e010007
  | 7, 0, 10 => 0xd41404406038240d9c03044060149501000700c140147227024011c03050110142445004700c14044e729805011c03044061400a09004700c1126c0509027011c03050110180501113700c111300602824011c850d411018050903670d40305011018230fdc5e050110180e0900470d4030502a01805091c0305011018303a00474403500c1101805001c030502a018051b8047
  | 7, 0, 11 => 0xc140580601404031c03420430142414c04704406090230d804001c0305011038242e804700c110180536004001c030501134006014047454140440601424011c030503d03c050103170d4030501101834091c3500c1404406034237294140443d01805031c0000c1403c0526804600c140282414c2f011c14044e9018050d8047050110184a03824011c14044050c8530d8047
  | 7, 0, 12 => 0xc110186009004001c14044060150c0d804700c140440526853011c6800c1103c0509004700c140444e03824011c03050110180509119700c1404406014180fdc440501101805254047050110f40514c36011c03050114600601404700003050160180a0118fd050250187a09004700c1445c0f01424011c03050110180501116700c1103c050900c001c3500c14018050bc3f7
  | 7, 0, 13 => 0x178a50501101805091c06014240bc3601000700c142982408c2f011c8500c11018050c804700c14044c80180a011c3500c110180a090007044060143209c36011cf6044150142409c04700c143201601805011ce100c140440601404700c14018054682f011c3500c14018050342f700c140440f0c823011c6d00c1403c050340470d4140440601441091c030500602824000317
  | 7, 0, 14 => 0xc140443d03c23011c030500f014320bc0473f4140940620024011c35050110188b09036700c14018054702f011c030440f014040003f700c140449b02824011c0305011054050102e7294140a80601424031c03050110f4060148f700c140440f1e824011c0305006014720c804700cad0440601432001c030180a0902f09c04700d1b0440601424011c030440600424010007
  | 7, 0, 15 => 0x29414044060d024031c030500633c240bc04700c110382414c04001c032b4110f40601400700c14018051b82f011c030511f0180509004700c110f48101404001c03044060149a09c04700c14478060140d011c8500c110f4060140470d403050f903c05091d1d05011018050900470443d0180509c36011c0304406014660103f700c140180f0380d011c030501124c2408c047
  | 7, 1, 0 => 0xc14044061e82413dc030940601424000317440030501101921011c03044060146603404700c140443d0187f011c0304406090b408c04700c140440609120011c6d0201101805090287050110cc0630824011c0342414044060380470501101805090360a1c03050111d40e09004700c1103c0503404001c030503d018051c80470d40305006014240bdc0305006014f80bc047
  | 7, 1, 1 => 0x4403500c140440514dc030503d0580602c04700c140581901805011c1404406028320d80473d8140441502824011c03050111742414c047490030501101805011c14044060142448c04700c110182419c04001c3500c110142414c2773f4250180509004001c0305093014240bc04700c140f40f0142f011c0305011018b30c804700c140440601404489c140180e0902f0100c7
  | 7, 1, 2 => 0x50ef01805090360c5c03044a60142409c04700c140443d018b3011c03050110149514c04700c1103c0509004001c0305011018054a40473f4140948901424011c030512803c0509004749c030501149805091c030500f0902301031700c140f52501805011c0301805090b40bc047294140440609023031c03050110188b0c804700c110180540804001c03050df03c05034047
  | 7, 1, 3 => 0x1b40804406014040fdc6d02029018050900470d4030501101805265c140442408c530d8047050290180509036011c140443d0180a0d804700c140440f2f024011c03044060150e09c04700c14018051002f011c0305011014d814c0470503d0580601436011c03044c803c0501000700c140a80603824011c03050c70f40601404700d0810c0602824011c0304406014244a8047
  | 7, 1, 4 => 0x444c0180509036011c03050111802414c0474403500c110180509dc440501103c0509004700c14044064b424011c0305011018230102e700c14044e90192c011c03044061742409c047050112100601424011c14044061e4240d804729414018050902f031c03420140580601404700c140443d0188b011c03050110192b090b97098110180509036011c03050061fc24010317
  | 7, 1, 5 => 0xc110f4bd01805011c03050060142435c04705005090530bc36011c0000c140580602c0460d403050110282414dd3100c140440601424700c140440601530011c030512f0180509004700c144b8050902f011c03044060149509c04700c140441605405011c03044060143203000700c140180e0bc040fdc03044060142413c007044061400509036011c6d0201101805034047
  | 7, 1, 6 => 0x214030440609023011c110182408c270d804700c14018050bc040b9c03050060380d0bc04700c1404406014920a1c0304406014d809c04700c14058064ac05011c03050110190108c04700c140440640023011c14018051047209004700c1404405144040fdc03050113a80e0901d700c1404406014040b5c6800c11018050c804700c1401849014040fdc030501607006014047
  | 7, 1, 7 => 0x4d4030500f0140d011c03018501240509004700c14044a602824011c030443d01805030007000140580601436011803050110140d14404705006028240d8040c5c0305011018244d00470d4030500f0140d011c03050061240503404700c14044064cc24011c03050110180e09063700c11018053a004001c032b4110182408c0074c83500c1404406015c0305011224050904f7
  | 7, 1, 8 => 0xc14044064dc05011c0304405270240100070d4110180509036001c030501103c240f004700c14018054042f011c030500f090230bc04700c14018054002f011c03050062cc2f0103f700c1103c05090000c5c6800c110f40601404700c1405806014040c5c03044061802409c04700c1403c05010310e5c0305006014244d8317050110180509036011c0305011018050906c7
  | 7, 1, 9 => 0xc11014242e804001c03050110f4061e80473f4140940509053011d100d403050110180a700c140441003c05011c0305138018053a004700cad018050902f001c9800c110180509000700c143e40f03824011c8500c06014240bc04700c110180109027011c06014240bc270d8047044061280509004001c3500c110180a090277050113200601436011c0309811018052d4047
  | 7, 1, 10 => 0xd403050a6014240bdc030440f014240104573f4030501601805011c03050110150214c04700c140a40601492011c03044bb01424010007178030440601424001c03050060c0240bc0470d4030501103c050c9c03050061240509004700c14044064e405011c030440f014270103f700c140187f0902f011c140449b014240d804700c140442419c53011c03050062cc0d0bc047
  | 7, 1, 11 => 0x50ef0cc06014240c5c35050110180e0900c7000030180a090000c5803050110f41508c04700c1103c0503427011c0304406014000743f700c2b0440509053011c030440e0905309c04700c14044060153c011c2604425018050900470d40305011018053e1c3500c140440633c24700c111380509004001c0305011018054ec0470d40305011018051b9c0305011018054e8047
  | 7, 1, 12 => 0xc140f4150142f011c03044060150209c04700c0603c0503404001c03050114f40601404705006028240bc36011c03044060142413c947050110cc06014040fdc03044060906709c04700c140440f13424011c030501103c0537404700c140440639024011c03050062cc240bc0473f4250180509027011c3500c14044930142470d403050110f40f015c03050110580608c047
  | 7, 1, 13 => 0x420430180509036011c4405011018050c804700c14018050902c011cf200c14044060c004700c111d40509004001c030443d018050100073cc030501601805011c030440f0142409c047044331300601424011c14044330180503404700c14058060142f011c0305011224050c804700c140188b0902f011c03050110142414c4f700c144f80601424011c3500c1101805090b47
  | 7, 1, 14 => 0x1a0030440609023011c0305011014533a004700c145080601424011ca505011018051b80c700c140443d018bc011c14044060149a0d804700c140440650423011c0304406090230300070d4030501101805101c03274060142401000700c113200f01427011c770501101805090047440030501103c05011c0305011014245000474fc140440601424011c030501103c0a0103f7
  | 7, 1, 15 => 0x50110cc0601424011c0305011240060c004705011018cc01424011d44050110180e0900470d403050110180e0fdc44050111d40509004700c110189e09004001c44050110f40601404700c140445401805011c03051380f4060140472143500c11018050fdc03434140187209004700c06014240bd43011c030501103c0a03404700cc9044f402824011c3500c1403c05090317
  | 7, 2, 0 => 0xc11018050c8000c5c03050111200f01404700c1101823010000fdc03050060142451c0471a003018050902f011c030a8060142401000700c140440601546011c030500f014240105772143500c1101805035c140444a0142414c0470d41404405090530d9c0305006015410bc04700c06014240bc0c001c0305145058060140473f4140940602824011c03044060142409c4f7
  | 7, 2, 1 => 0x50112980509036011c140440612805374047050110cc9b01424011c030502a04c0509004700c11018053a027011c140440622d4c0d804752c11018050914a011c1404415014240105c700c2b0440602824011c03051490580601404704406038240d804001c0305011018320f004700c140183208c2f011c0305011018055200470d40305011018050b9c3500c14044060380d7
  | 7, 2, 2 => 0xc110f406014000c5c030501103c0e0c80470d4030501101805405c03018050bc040003f7534030501101805011c3500c140440f0902370d4030501101805401c14044060150e0d804700c14298054002f011c03050113200f02804700c140443d01837011c03050c80580f01404700c110183409004001c03044060342301000700c140187a0902f011c001104301805090046
  | 7, 2, 3 => 0xc140440654024011c6d020110185d0900470d4030500601472091c03044ea014240001d7050110185d09036011c03050a6038240bc04700c14044060142453dc110184a0142409c04700c11018050c804115c03050110f4060f00472143500c1101805091c03050060142f0114e700c110149c09027011c35044060142409c36700c140f40608c2f011c140443d0e8050d8047
  | 7, 2, 4 => 0xc110180509063001c030500654c240bc04700c112ec0509027011c030515205806014047050110180525436011c3500c14044060c024700c11018d109004001c03050110180a0904f70d403050110187f091c03050110184b09004700c060140d0bc04001c0304405090ba09c047294030500f0140d011c11018051042401000700c140455101424011d100d41404406014367
  | 7, 2, 5 => 0x50110cc06014240c5c03324140580601404700c140a406014240a1c03050110184d0c804700c111380509027011c030443d0180501045700c060142455c2f001d560d4140440603824700c140441005405011d55050110180509004700c145501101805011c030501124c0e09004700c0603c05090000c5c03050110f40f03804700c1404406014e0011c3500c1403c050902f7
  | 7, 2, 6 => 0xcf903c0509004001c0304406038242d004700c14298b30902f011c1404406038240115d700c1404406028e8011c030501103c6209004700c145700601424011c0305016018053a004700c140440656c04569c03050110195909004700d090501101453011c110188b0903601000700c140455801805011c03050110f40f0c0047050110180536036011c0305011018050a03f7
  | 7, 2, 7 => 0x50110180109036011c35050110180a09036700c140440f32c24011c03050110f40613404700c140440627c24011c030444d09053010007110140440609023011c03050062ac05090047304030501101805091c1404406180240d804711014044060142418dc03018050902f01000700c140440657824011c0305011018050342870d40305011018b3091c03050112242408c047
  | 7, 2, 8 => 0x30500f034230118030501103c050115a700c140440a090ba011c030500f0382401031700c14224050902f011c030515f03c0509004700c143bc06014310fdca5050110180e0900c700cc90501104005011c3500c140441601805700c1103c0519824011c3500c140440622c24700c14018bc0902f011c030180f0140d09c0470d403050110f415015c14044061280a090047
  | 7, 2, 9 => 0xcef13006014240c5c03050ef0180503431700c2604406014040fdc0305011018050902873f41401805090a9011c03050110182458004700c140442314c040fdc03050e7018050bc04700c140a406014040fdc030502a0142414c04700c140184918024011c4405006014240bc0470501103c050d8040fdc5b00c140580601404700c111d40509027011c030443d0180509c047
  | 7, 2, 10 => 0xc26044060140d011c03044b00142401000700c140443409053011c030444c018050103f700c140440d08c53011c03044060902300031700c140a4060140d011d630d4030500f014247588140440601424031c140440f0140d0d8047324113d00509036011c03050060282403031700c11018053b004001c030501101961090047050110382414c36011c03050111380a090047
  | 7, 2, 11 => 0xc11130060140d011c030501159c2414c04700c140441001823011c1404406090670d804700c14598060140d011c0305011018300102e70d4030501101805505c030500514c2f0103f700c141ac0f01424011c033f81403c0509004700c140440f014040b5c030501103c6909004700c140440601565011c03044060142459004700c1101850014040fdc03050110180e0102e7
  | 7, 2, 12 => 0xc140440603901011c0305005034530bc04700c140180f0280d011c03018050902f00031700c143bc06014240c5c03050110196a09004700c140440603900011c1404406015020d80470d403050110183208dc03050115a406014047050110144109053011c030440608c270103f700c2a0180509027011c0304406140050340471a03500c1101805091c3500d6805011018057
  | 7, 2, 13 => 0xd09050110180a011c03050111d40a0900470d403050110187a091c03050290180509004700c14044050905318dc032b4110180e0900071b4080440f01424011c030503d05806014047214030440603824011c140440f014240d804700c110282414c04001c2b04406014240d804700c140180a010310fdc110180e090270d804700c110182408c04115c03050060903c0bc047
  | 7, 2, 14 => 0x501122c2414c36011c03044051989c09004700c060142f09c040fdc03050110189109004700c140581501424011c03050060280d0103170d40304406014000fdc140442a018050900c7050113200f01436011c03050111201501404700c140196b01424011c0305010018050bc04700c14044ea014dd075c03044060d02409c04700c110180d08c27011c030500f015000bc047
  | 7, 2, 15 => 0xc14044062cd00011c0305005090530bc0470d403044060140d001c030501126c050103f700c5f0443d01805011c11018051042409c04700c141240f01424011c03050114e40f01404700c113a80509027075c3500d6c0440601424700c06014240bc04115c030500f038240bc04700c143bc9b014240c5c3500c140443d0182370d40305006014320bdc140443301805360047
  | 7, 3, 0 => 0x3050160180501180305006134240bc04700c14018053742f011c03050065b80509031700c140a80602824011c030500803c0503404700c111309b01424011c030501126c050340470d4030503d018050bdc03044060142409c63700c1101805000310e5cfd05025018052d404705011018050903613dc030516d0580601404700c060140d0bc27011c3500c1404438018057
  | 7, 3, 1 => 0xc11018051b804001c033e40f0142409c04700c110180519832011d7100c1403c0503404700ca6014240bc04001c03050110f40618804700c140443d0540e011c030501103c052d404705011018053a036011c030500f2cc240bc047051700440601424011c030440f014320100070440622c2409c36011c140456f014240d804700c140a40616024011d1000c140440608c047
  | 7, 3, 2 => 0x50110149c09036011c110180e0900403000744003050060142f011c03050060282f0103f7050760440603824011c0305011058060c004700c1404406014245d1c035cc11018050900073d81404415014040fdc0305011018055c804700c140443d05430011c03018050902f09c0470d4030440601424001c0304406014f801000700c11018cf09004001c030501105806038047
  | 7, 3, 3 => 0xc1113006014240c5c03050110184d3b004700c140444801823011c03050060280d0bc04700d0810c06014040fdc1404405090ba0d804700c110f40601466011c0305011014245d40470d4030501122405091cf6050110540503404700c14044ea02824075c030501103c0524804700c1124c0509004001c030443d03c050100070d40305011018bc091c0304406014240002e7
  | 7, 3, 4 => 0x50061284901424011c140444e014240d804700d0810c060140d011c03050110180e50404700c110180e0900c001c03050110197909004700c140180a09178011c03050110180a09063700c140580609023011c14044065dc240d8047050112ec0509036011c03420430187909004700c145d81601805011c0305011018052d44f70d4440501101805091c03050e7298050bc047
  | 7, 3, 5 => 0xc140443d01869011c03050c50580601404705011094060142413dc3500c140440514c3f700c143e40f02824011c030512f0f40601404700c110180510004001c0305048018050bc04705011018050917b031c03050110185d0902870000305006008050118000d4030500f0140d6050110cc0f01424011c140440f330050900471a0030440603824011c03050060142f5e8047
  | 7, 3, 6 => 0xc140440509184011c3500c140440503453700c140440509183011c03050060142460804700c140a80601412011c03050060282401181700c110180509180011c0303c05090040003170d4035fc1101805091c0305011018055f804700c140457d09023011c0305011040050101d700c14044065f024011ca5044060142403000700c1410c0f02824011c6d02011018050c8047
  | 7, 3, 7 => 0x424140440601436011c6d020110f406014047050111d40509036011c030518604406014047050110f40601436011c03050110185509004700c140443d018051b1c030440a0905309c04700c14044a6014040fdc03050110180561404704405090530d804001c0305006038320bc0470d40305011018240f1c3500c140182408c2f700c110180e010000fdc140180f0140d0d8047
  | 7, 3, 8 => 0xc140a40617424011c3500c140440f03824700c14044a60140d011c3500c110180509c3f700c11018050900015dc03050110180518d89700c14019880902f011c03044f40142461c0472143500c1103c05091c0304406014040002e700c110180e03404001c030501108c5343804700c14044050c851011c030517d014240bc0470d4030501104006015c0305006124050c8047
  | 7, 3, 9 => 0xc140f4060c02f011c030503d018490140470d403044060140d09dc03050051c87c0900470d403050110142414dc0305011014f814c04762c140940601424011c030501133c2414c04700c14044051b853011c11018051046609004700c14044060158a011c3500c110180509045700c140f4060382f011c03050ef03c0503404700c1401805090be011c110184d09036010007
  | 7, 3, 10 => 0x502a0180509036011c03098250180509004700c140440608c04569c03018051c82401000700c110180563404001c0305011018050918c7050110382414c04031c0305006188240bc04700c14018b30c82f011c03050ef0180536031700c14014534382f011c03044060150101000700c143e40f18824011c030440f090230100073c8030501601805011c030440601500010007
  | 7, 3, 11 => 0xc140440609191011c03050110180501021700c1103c050c827011c03051900180509004700c140458f01424011d6300c140180a09004700c110183009004001c14094060142403031700c110187f09004001c0305011298050900470d403050110184d091c140440608c360103f70d4030501101805375c03050110188b53004700c140458e01805011c030501103c05430047
  | 7, 3, 12 => 0xd403044060142409dc03050112240e09004700c11018053e027011c030440633c2409c04700c140443d0e805011c0301805198240bc04700c11018051b827011c14044060d0240d80471b4030501601805011c1404406034230d804700c11014242d053011c03298050902f09c04700c142401601805011c030444c0180536004700c140f4062cc2f011c0303c050902f010007
  | 7, 3, 13 => 0xc140459401424011c1404593018050900c700c140440510053011c03050050905101031700d0d0500f0140d011c110180e090270100c700c144f83d01805011c030516e03c050340474403500c1404406015c0305011018010103f7050060142f0d8040fdc3500c14044060283f7110140440603824011c03050110182444404700d9201805090000c5c03050060142f0115a7
  | 7, 3, 14 => 0x50110cc0601432011c030501101801034047050060140d0bc36011c3500c14044060280d7294140440509053031c1404406660240d804765c140440601424011c030503d018050b004700c140440601596011c030500f0140d01000700c146540601424011c14044ea014240d81d700c11018b309004001c03044930142409c04700c110185018024011c030443d03c0509c047
  | 7, 3, 15 => 0xc110580601404001c0305011038530103f71b4080440609023011c030440622c2401000700c14018690902f011c030443d0540501000705011018050903618dc110180a09036010007000030500f0380d0118030501119406014047050110186409036011c03050110180509199700c140440f014240a1c03050110f4061e004700c1110c060142418dc77050110f406014047
  | 7, 4, 0 => 0x50f903c0509036011c03050a6028240bc0473f41409406014040fdc0305011014530102e700c110180510027011c03050110380d14c04700c110180e090000c5c14044330f4060140470d4030501112006015c030501103c0a0c80472140366c1101805091c03050ea124050901d700c140190008c2f011c03668430180509004700c2b0440601424031c03324113d0050103f7
  | 7, 4, 1 => 0xc140442408c51011c03050de0580601404700c0f0142409c040c5c03050061242408c04700c14044060919e011c6d02006014240bc047294110180509027031c14018050902f0d804700c14044052710c011c0305011018670103f700c140440601424675c3500c140580601424700c140449b014d8011cfd098250180509004700c140440667024011c03324113d005034047
  | 7, 4, 2 => 0xc2b04406014040fdc031d8110180509000700c110180e09c040fdc030502903c0509004700c1404406015a10b9c03050110180d19c04700c140443d03c0a011c030503d0580f01404700003050060142c0118fd05025018050340470501101805091a0011c850d4030440601432700c14044060142467dc03050110400603804700c1437c1601805011c03050ef03c05090317
  | 7, 4, 3 => 0xc110180e09004115c8500c110142414c04700c14045a401424011c110142414c270d804700c14044c8018b2011c03044060154101000700c260440f01424011c0305006015a30bc04700c140440540453011c1404406038240300070d403050110180e0c9c03050110192b10004726003050ef01805091c030501124c0a09004700c140440540053011c1404406688240d8047
  | 7, 4, 4 => 0xc2b044060140d011c03044060380d09c04700da80440601424011c03044060c82301000700c14014241442f011c030501169c0601404700c140443d20405011c030446b0180509000700c140147209053011c03050110180569804700cfb0501601805011c3500c140457d01424700c14045a501424011c032b4110142414c00700c140440f1e424011c0305011018050906a7
  | 7, 4, 5 => 0xc14044df04005011c03420430180525404700c110187a09004001c3500c140443d0180e70503301805090040c5c03050060153b0bc04700c140443009053011c850d4030443d01805700c140447f09053011c036a8110180509004700c111400f01424011c0304406028242d004700c14044fa01823011c03050116a40509004700c111300f01424011c0304406014270102e7
  | 7, 4, 6 => 0x50111380509004031c0305011014246b40470d4030501101862091c030443d0182301000700c06014320bc04001c03044060150109c04700c1103c2408c27011c03044060150009c0470d4030501101453439c0309811018050904f700c14044060144f0fdc3500c140443d01830700c146b00602824011d100d403050110192173f4140940601424011c1404406129ab090047
  | 7, 4, 7 => 0xd403050116bc06015c85440030440601404700c1403c05090000c5c0305011018050344f700c14044b309053011c03050330180509031700c146b80601424011c03018051c82409c04700c14044891e824011c354900305011018057000030501603c050118030500f0282401031700c14018052d42f011c03050fa018050bc047294140440602824031c030516e03c05090317
  | 7, 4, 8 => 0xc140448b09053011c3500c11018051982470501105405091b2011c036c4110180509004700c3d018050bc04001c0305011019b009004700c1404410018e3011c0303c050902f09c047050110282414c36011c3500c1103c0509000700c110183009027011d1000c14044060380470d4030501601805011c0305011120061bc04700c110187f09027011c9800c140180a090047
  | 7, 4, 9 => 0xc1404405270040fdc3505011018050d83f700c14045b601424011c036d4110180509004700c1404406014320a1c0305011018056d004700c700501601805011c03050110180a0102e700db30440601424001c3500c14044060155a7050110cc0609023011c0305016018050102e700c140441601453011cf600c1403c0503404700c14018052482f011c0305011018913a0047
  | 7, 4, 10 => 0x5033018050902f011c03050112ec050103f700c140440602901011c14044061280503404700c140440602900011c03050110149c0340470d414044060140d0d9c030500f0140d09c04700c14044052e8040fdc03044062cc2409c04700c14044060142413dc140982501805090047050110180e091b7011c1404406128050103f700c1404406014000b9cfd00c1403c0a090047
  | 7, 4, 11 => 0xc110580601427011c08044290180509004700c110188b09027011c03050160180e09004700c140444e014040fdc03050110140d2e804700cad0440602824001c030443d0540509c0470d4030501101869091c03044062f024010007214030440602824011c3500c14044066e0247044060282409c36011c03050110f40601428700c14044480180e011c110184a14005090047
  | 7, 4, 12 => 0xc140443208c53011c0305029018050c804700c1403c0a0902f011c0305011138050340470501103c050c836011c6800c110142414c0472143500c110182408dc44044060142401000700c14058060c024011c03050112ec0503404700c143bc06014320c5c03044050905303000700c1404406014e8011c030500f0140d0d804700c112240509004001c8500c1101805090007
  | 7, 4, 13 => 0xc140457d03824011c0305011018246ec047050110184a01424011c0305049014240101d700c110184d0900c001c140a806014240100c70d46d0201101805091c35050110180509036705011018053e036011c140440633c240d804705011018051b836011c030501101805091ba76e4140440601424031c0309811018050c804700c14044e901823011c14298050902f0d8047
  | 7, 4, 14 => 0xc140440f0149a011c6d0201124c050900470501101805091bc011c030440514c040003f70501124c0509036011c140443d03c050d80472143500c06014240bdc0304406140050c804700c1404405090ba011c030444c018050c804705011018051050c011c03050ef0f4060143170000303c05034040018034204303c0509004700c140447a09053011c3500c14018054002f7
  | 7, 4, 15 => 0xd4030500612405091c03050111d47909004700c11018050905c001c03050110f4061e404700c146fc0f01424011c03051be0180509004700c260443d01805011c03050e9018050bc04700c1404475014040fdc03050110f42314c04700c140143214c2f011c03044060154109c047050110183409004031c3500c140180e0902f700c140a43d01805011c0305011014246f4047
  | 7, 5, 0 => 0xc110184d010000fdc030444c0f40601404700c11018240f004001c0305006125c109004704406014242d036011c030182408c2f0100070501101805091c0011c03050110f41502804700c140440e14d0e011c03044050345301000700c110183208c27011c03050110f40624404700c140f41605405011c3500c140440509051700c140a80601424031c7d00c1404406014047
  | 7, 5, 1 => 0xc1103c0e09004001c3500c11018050c800700c110184d03404001c1404406014400d804700c1404405091c4011dc3050110180509004700c14018054302f011c0305011018242fc04700c140440514c04709c03044100180501000700c140f40514c2f011c03044061e82409c04700c140180a0c8040c5c030443d0185001404700c14044160180a011c03050111d405034047
  | 7, 5, 2 => 0xc140440603804569c03044050905301000700c140440671c24011c03050110182408c28700c140f406028040c5c0304406015c609c047000110180e0900c0018030502a018050103f700c06014661c824011c1403c05090360103170d40305011018052d5c1101805091c50d80070d403050113e806015c030443d0182309c04700c06014320bc27011c3500c14018b30902f7
  | 7, 5, 3 => 0xc140440f17424011c030f4060142f09c04700c880501101805011c03050112f02414c0470d4030443d01805001c0000c140581501404600dc90440601424001c030502a0180503404700c142740601424011c3500c1103c0509027700c140440672024011c03050110180a50404700c110180a0900c001c1404406038360103f700c140449b01432011c030502503c05034047
  | 7, 5, 4 => 0xc14044ea0141d0fdc030501124c0524804700c1472c0f0140d011c0305006584240bc04700c140440f01495011c44050110142414c04700c1404406015ca011c030443d018050002e700c14018050902f0a1c03050110180534c04705011018050d8040b9c14044060380d0d804700c110180537404001d100d4030501103c0571a0030440602824011c3500c1404406014927
  | 7, 5, 5 => 0xd4140443301805091c030503d0580608c04705025018050900413dc0304406028040003f70501103c2408c36011cf605011054050c8047050110180540036011c0305011014ba73404700c140440f014d8011c03050ef0182408c3170000305005034510118032b41403c050340470501101805104040fdd0f00c1101805090047294030501601805011c030440601424001cc7
  | 7, 5, 6 => 0x2b4110180509036001c03044060142473804700c11018bc09027011c14044060144103404700c113a85001424075c03098110182408c047214110180509036011c03050113a8050341d700c1103c6101424011c03050290182408c04700c140180a0c82f011c0000c0f0142400031600c140a80601424011c03050110180518c3f7440030440601404001c1404406015010d8047
  | 7, 5, 7 => 0xc143a80f0140d011c0305006014721ec047050110187f09036011c03050065a8240bc04700c14044060140d18dc0305006039000bc04700d0810c0601432011c140440622c360103f700c110180a03404001c03044890142409c04700c140440f18024011c6d020110180e090047050060147209036011c0310c060142473c04700c14044061e42418dc1404406014247155d7
  | 7, 5, 8 => 0xc1404406015d2011c0000c11018050002e600c1426c05090040c5c030502408c530bc04700c1404406015d1011c030503d0180a0bc04700c14094060142413dc03044050905300031700c143e40f014040fdc1403c050902f0d80470d4030501103c0a091c1404406015d00d804700c110185009023011c44044060142409c047050110183009036011c030444c0182408c047
  | 7, 5, 9 => 0xd0810c7501424011c03420430f40601404700c111200601404001c03050110382414404700c140441001453011c0000c0f0140d09c04600c143e40f0140d011c03050061240e0900470501101805091d3011c030503d01805608047000260940601424011803050061e4240bc04700c140440f2c824011c140440622c0d0d804700c26018050902f011c03050110903c14c047
  | 7, 5, 10 => 0xc14044060142418dc3500c14044e90180570d403050110143214dc0000c140580608c04600c110145309c040fdc14044062cc240d804700c140440619024011c0301850014240bc04700c14044160180b011c14044067500509004700c160180509004001c0305011014ba43804700c110184d090000c5c0313006014240bc04700c1410c0f0140d011c03050113200f2c8047
  | 7, 5, 11 => 0x3f4140940f01424011c1404416018050d804700c140180509157605c03044060903c09c047050110188b09036011c030182408c2f09c04700c110180e0c804001c3500c145501101805700c110140d14c27011c03050113200608c047050110f41501436011c3500c110182408c00700c110180509000755c03050ef018050c439700c110142414c04115c03050062cd000bc047
  | 7, 5, 12 => 0xc140440537453011c03051d90180509004700c14018050902f011c030501126c2408c0470d4030501101805431c03044100180509c047110140440602824011c030501101805091d8700c115f40509004001c3500c140443d01453700c1404406091d7011c0305011019d609004700c140440f09067011c0305011298050c804700c140448902824011c03050113e806038047
  | 7, 5, 13 => 0x30500f0280d011814044df0184109004700c140443d29805011c0305011019a2090047050110184a18024011c030500f0140d0100c700c110f40603804001c03050c8018050bc04700c1101805091db001c030ac1103c050900470d403018050902f001c030440f0382409c0470d403044060143209ddda050110180509004700c140440f01502011c03050111342414c047
  | 7, 5, 14 => 0x1a0110180509036011c030501177c060140470d4030443d0180509ddde0501101805090047050110180550436011d1000c140440514c04704406014240d80c001c03044061882401000700c140440a14c040fdc030509b014240bc0473f414094060142413dc030440514d0e01000758c03051dd01805091c1404406770240d804700c110f4060c004001c03044050905309c047
  | 7, 5, 15 => 0x51e10440601424011c14044061e8240d804700c140447501495011c14044330187f09004700c140440f0142413dc0000c141200f014046050110cc0603824011c03050a603c0509004700c140440a03453011c030440602824000317050110183208c36011cf6050110542408c04700c110180537427011c03050110f40617404700c140580678005011c0305006028040c4397
  | 7, 6, 0 => 0x440030440601427011cf605015014240bc0470d403050110180a0c9c0304406028270103f7050117901501424011c11018050d8040003f700c1478c0601424011c3500c1404406788247050110180553036011c030501124c0509028700c110180501000569c03420430182408c04700d0810c060142418dc03050110f4052b004700c14044100180a011c14044a301805090047
  | 7, 6, 1 => 0x501101805091e8011c03050160142414c04700c14044ea018050b9de70501101805090047044840180509004001c0304406028240104576e4140940601424011c0305016018050b004700c140201601805011c030500f0142479804700c140444801453011c030501103c053a004700c14045e501805011c0305011018010c8047050110f40608c36011c14018050c82f0d8047
  | 7, 6, 2 => 0x50111280f01424011c03050a60142f0103f70d4030503d05806015c03050110f4062c40472143500c110180e091c350501103c050903675c4030501601805011c0305011018057b00473cdeb0501101805011c0305011018057a8047110140440610824011c03050110f40618004700c110180a03427011c11018050343601000700c14044064ac24731c0305011018057a4047
  | 7, 6, 3 => 0xc14044e90180e011d3200c140440601404700c14018052682f011c3500c260440601424700c140440e0c853011c037c01403c050340470503d018050bc36011c3500c140442408c537051ef0440601424011c3500c140a4060142470d403050110f406029c0305011018057b8047050117b40601424011c14044060142411804700c110186909004001c03050f903c05268047
  | 7, 6, 4 => 0x4406014240d804001c030ac111380509004700c14044a609023011c03058060142409c0473f4140940601432011c3500c110185001424700c14044060151a011c030501124c050103f70d4030444c01805091c030502924c0509004700c111200601427011c03050a60140d0bc047050110180e0100c0fdc0005033018050903160d4030501101879091c03324113d0050c8047
  | 7, 6, 5 => 0xdf20501601805011c03050160180501009744003050110180a011c030501124c050340473cc14044c501805011c034201403c0503404700c14018051c90c011c03018054002f01000700c140443d03853011c14044060380d0100c700c1403c050900c0c5c3500c140142414c2f700c140400600805011c11094060142403000700c1404406015f1011c03050110183219c047
  | 7, 6, 6 => 0xc1404406015f4011d100d403050110182370003500c140580601583500c140180a0903173f4140943d01805011c1404489014240d80471101110c0601424011c03050111882414c04700c06038240bc04001c030ac11018050c804700c110180e0c827011c0305011018054700470d403044060902309dc14044062f0240d804700c14045f301805011c03050110f43014c047
  | 7, 6, 7 => 0xd4030501132006015ca505011018050303f700c1403d2b0140d011c03050060150e0bc04700c147e00601424011c0305011018050302e700c14044060149518dc030501101805091f7700c110142414404001c3500c140440601424700c14045f601424011c03018490142401000700c115f40509027011c03050110f40619c04700c14298050902f011c03051f501805090047
  | 7, 6, 8 => 0xc14044480180a011c0305011018057e80474403500c14018050bdc000500f0140d0d804600c110146609053011c03050113a8600901d700c141201601805011c03424140440f01404700c140185d0902f011c03051ac0180503404700c2b0443d01805011c030443d0180e09c04700c14044061f824011df905011018050900470d403018050902f09dc030500f014040c43f7
  | 7, 6, 9 => 0xc14018052542f011c03044061882409c04700c11018e409004001c03018b30902f01000705011014530d8040fdc03050160180a09004700c14650050902f011c030500f0140d01031700c110145343827011c3500c140449b01424729414044060140d031c0305011018050c84f700c0804406014240a1c03050110180e09028700c140440514c04569c030443d0183009c047
  | 7, 6, 10 => 0xc140443d0180513dc03050ef0580601404700c14044067f824011c14044060903c0d804700c1404406014247f5c140182408c2f0d8047050110140d14c36011c11018050903600031700c140a80639424011c0305006014d80bc04700c14045fc01805011c030501103c8309004700c14044067ec24011c030440f1342401000700c11018052d404001c030501601805684047
  | 7, 6, 11 => 0xc1464c06014240c5c03050ef0180e09031700c1403c05090040c5c0304406014270115a700c140440f08c040fdc0305006180240bc047294140440601424031c0304406014247140073f4030500f0140d011c030502a03c0509004700c2b0a80601424011c1404410018050d804700c140457d02824011c03044060149201000700c140446909053011c0305011224052d4047
  | 7, 6, 12 => 0xc14808050902f011c032b411018050003f700c140f4160180e011c1404406128050c804700c143bc061fc240c5c0305011018050a20170501103c0e09036011c8500c11018050103f7000140a80601424031803050110149c0c80470d41404406014320d9c353d8140441501424704406014270d8040fdc030500601424800047050110f41501404031c0305011018247fc047
  | 7, 6, 13 => 0xc140f41601830011c030501103c3409004700c148100601424011c030501103c0d08c04700cc9044f409023011c03050114b80509004700c2b044060d024011c03098110180e09004704406014240d804115c03044060142480c00700c080a40601424011c03050290180e09004700c14018051c8040fdc03050c803c0501031700c14018010902f011c3500c140180a0902f7
  | 7, 6, 14 => 0xc1404415014e8011c03050060147203404700c14044bb01432011c030500f0142f0103f700c140150014c2f011c032b411018050340070d4034204301805091c110cc060142401000700c140440a14d0e011c14044060382403031700c140440509205075c8500c1101805034047044060140d09c36011c6d020110142414c047050110142414c36011c0305011014322e8047
  | 7, 6, 15 => 0xc140440609209011c1404406014dd0d804700c11130061fc24011c1441c25018050900470d4030501101805269c0305011138050c8047050110f40612805011c03820140440601424700c1481c0601424011c35050110f40601436700c110186909027011c03044061400e0900473f4140940609023011c0305011018050102e700c111300603824011c030500601424818047
  | 7, 7, 0 => 0xc140440601500011c0305011018b30103f700c2b0440609023011c03050160180501000700c140440f0142418dc03050490142414c04700c1103c0a09004001c03434140580601404700c140443d014ba011c0305011018050908f700c1403c050342f011c03324f4014240bc047050110184d09036011c3500c14044064842470501103c0510424011c030500e090530bc047
  | 7, 7, 1 => 0xc1401849014dd011d1005011018050d804700c148340601424011c140440f22c240d8047050110180a0d8040fdc03018054002f09c047050110e8050920c011c03050113200f08c04700c140182419c2f011c030500682c240bc04700003050160180e011803050110180a0115a7214030440601424011c1101805090270d804700c14044060160a011c030500f014245e0047
  | 7, 7, 2 => 0x50110180a03436011c03050111d4050c804700c140443d018bf011c0305011014b514c04700c1403c050902f011c030ac06014240bc04700c113a40601404001c030180e0902f09c04700c142cc2414c2f011c03050113200603804700c110143214c04001c3500c110180e09000700c14018054082f011c03050110188b0103f700003050160183001180305011018b3034047
  | 7, 7, 3 => 0xc14019b00902f011c030501126c0e0900470d4030501101805439c03050c803c050bc04700c14044060144f1cdc03050110182408c4f700c110142414427011c030500f0142401181700c140440622c0d011c03018490142409c0471a0030440601424031d56050110180e09004758c3500c140180a091c030514503c050340470d4030501129805091c030440612c24010007
  | 7, 7, 4 => 0xc140a84e01424011c03050110149214c04700c110180543004001c03044060142484000700c14044062cc24011c03050110180583c0470d403050110185d091c030443d0145301000700c144940601424011c030501126c7f09004700c110184d0c804001c14094060142483804700c141ac0602824011c033f8140180a09004700c140580602c24011c030519201805090317
  | 7, 7, 5 => 0x14094060142413d8030501124c5d09004700c140457d1a424011c6d020110180a09004700c11018052d427011c14044051049c090047050113a84a01424075c03018b30902f09c0470d4030501101805255c0305006014240bc4f7050160180509036011c03044060140c0003f700c140440608ce8011c03050c701805090047050111200601436011c110180509036844047
  | 7, 7, 6 => 0x50110180e0c836011cf6050110540e0900470d41404406090230d9c03044060140d0300070d4030501101805361c03050110580601404700c140a80601432011c03050111383409004700c140180a4002f011c03050110188b09004700c110f40613404001c03052120580601404700c1437c061c824011c030440627c240100071a00304406014040fdc0305011180240101d7
  | 7, 7, 7 => 0xd4030501101860091c03044060161801000700c140184902824011c03044060149209c047050115f40509036011c0305011090232e804785c030501101805091c03044060142485804700c26044061e824011c0305006014e80bc04700c110180509000855c0305006014248500471a003044060140d011c030500684c240bc047050110cc0509053011c14044061282408c047
  | 7, 7, 8 => 0xc140440677024011c0305005270240bc04700c11018050921e011c3505006014240bc36700c14044060921d011e1c050110180509004758c030500f01424011c03050110f406318047050110180586c36011c033241403c0503404700d0810c0603824011c0305011018050921a700c110180509028001c030502a0f40601404700c140440686424011c030501102824144047
  | 7, 7, 9 => 0xc14014242e82f011c140443d018300d804700c140443d01834011c030440601424030007050110180510432011c03050290800509004700c148880601424011c030501103c057a804705011018050da21011c03050113a8050c81d788014018050921f011c03050111382408c04705006128050902f011c140443d0180e0d804758811018050900c001c3500c1404406004247
  | 7, 7, 10 => 0xc14138050902f011c3500c140440e09053700c140440689424011c850d403044050905373d8030501601805011c03050bb014240bc04700e240501101805011c03050113e80602804700c14044060143218dd9a0201101805090047050110186209036011c030440602832010007044330180509027011c3500c140440f0143f7050110145343836011c030440601424002237
  | 7, 7, 11 => 0xc140580601427011c030a4060142401000700c110f40602804001c03050f903c050c804700c1103c0a09027011c030f41601805010007898030501101805091c1103c050903601000700c14044a601500011c030500603c0d08c047050110f40601441011c140440622c320d804700c140440600805011c033bc06014240003170d4030501103c05035c3500cc9044f4014247
  | 7, 7, 12 => 0xd6c0440601424011c03050112980e0900470d403050110182419dc03044061e4240100070501101a2701424031c1404406014360115a700d090501101823011c03050111d42408c04700c140440601404539c14044060142429c0470d4fd0502501805091c03050111d405090637044060146609036011c03050110f40601463700c117740601424001c030442408c53010007
  | 7, 7, 13 => 0xc14044068a005011c030501103c053e004700c110143214c27011c3500c2b0440601424700c260448901424011c030501103ccf0900470d403044060382409dc030501103c051b804700c2b044060146e011c0305011224050103f700c140580601436011c3500c140440601502700c140443801805011c140443d0188b0d804700c140440543053011c030502a01834090047
  | 7, 7, 14 => 0xc14044060162c011c3500c14044c803c0574403500c1404406039c0342414018050bc04700c110180509157001c14044330180a09004700c14044060922b011c0305075014240bc04700c140f4060142f011c4405011018050103f70522a0180509229011c03044e90180509c047215100d40304406015c030142414c2f0100070d4030501103c05091c030501101953090047
  | 7, 7, 15 => 0x305806014040018030184d0902f01000700c14044060162e011c0305011298b309004700c0602824010000c5c6800c110180509031711014044060140d011c03434140449c09004700c1404549018050b9c0305011018050908a7050110186909036011c03050060140d44804700c14044890140d011c03050060162d0bc0470501103c0e09004031c440501101879090047
  | 7, 8, 0 => 0xc14044060145c0fdc03050110180509234700c113200601404001c3500c140463301424700c1404405090530a1c030440f014242d0047559b30501101805091c0305011018058c8047050110193309036011c0804406014248c404700c110192b014000fdc03044060150c09c04700c140440601630011c030443d0145309c04700c140462f01424011c030502a0182408c047
  | 7, 8, 1 => 0x140444a014240101d700c144e00601424011c03050110183c0103f700c1126c0509004001c030501103c051000472143500c110180a091c030500608c2f0103f700c140180509236011c0304406014000c43f700c140180509235011c14018054002f0d8047
  | 8, 0, 0 => 0xc14020110f4060140483f41404406014240d80480000000c1403c0503404600c14044060142401203800c148e0110180509004800c1404406014248dc04800cad05011018050103f800d7604406014240100085c40305011018050c804800c140440622c0509004800c1101805090040001d800c14044e90180509004800c14044060142471404800c1402011018050c804800c1401805090530bc048000440501101805090047
  | 8, 0, 1 => 0xc14044060142487c04800c14044330180509004800003050110400601404700d0d0501103c0509004800c140456e03c050900480000305011018240f00470000305006090230bc04700c14044ea018050103f800003050110140d14c0470000304406014240003175c403050110f40601404800c14044250180509004800cad050110180503404800c140443d0142414c0480000305011014530103f700cc9050110180a090048
  | 8, 0, 2 => 0x2143500c110180509004800003044060142401045700c1101805090278e404800c1404443018050103f83cc1404406014240d8048000030501103c0e09004700c110f4060142409c04800cad05011018050900480003500c14044060143270000304406014270103f700c143e411018050103f805011018050902f0d804800c14045cb0180509004800c113a8061400509004800c140440f0142401000800c14044ea01805034048
  | 8, 0, 3 => 0x8f00305011018050900483f414044250180509004800c1404406014248400480514504406014240d80488ec03050110180509004800003050110184d09004700c14044ea018050900480003500c140443d01805700c14044430180503404800df2050110f40601404800003044060140d09c0473f40305011018052d404800c143e411018050340480d403050110180e09004800c148e8110180509004800003050110142414c047
  | 8, 0, 4 => 0xd4a500c140440601424800c1404406014248f804800c140443d018056840482940305011018051b80480011000c140440601404700c140443d0180a09004800c145d8110142414c04800003050110180a0103f700c140f4160180509004800c14020110182408c04800c143bc11018050c804800c1404406014040303f800003044060142409c04700e3d050110180509004800c143e4110180509004800c14019e0014240bc048
  | 8, 0, 5 => 0x3050111200601404700c14044a6018050900485c40305006014240bc04800c14044064ac0543004800d76044060142409c04800c1101805090270101d800c14044060142401028800c1402006014240bc04800c143bc110f4060140480d403050110180509053800c14044060142401215800003050110180a03404700c1404406014246c804800c14044060140d0100c80501101815014240d80481b4030440601424010008
  | 8, 0, 6 => 0xc143bc060142401031800003050110180e0c804700c14044060142479804800c14044063d0050340480003500c140440609023700c14044c8018050900483d8030501103c0509004800c14044060143201000800df2050110182408c04800d0d05011018050c804800c14044063d0050103f800c1404406014240122383241404406014240d804800003050160180509004700c1404406014240100c800c1404406014248fc048
  | 8, 0, 7 => 0x3050110f40603804762c03050110180509004849c0305011018050900480003500c14018050902f700c1404406028240101d800c14044069040509004800c143e4110180526804800c140443d0180501000800c140440f0142409c04800c14044060164009004800df205006014240bc04800c14045dd0180509004800c1404406014242b004800d0d050110f40601404800003050115f40509004700c1137c0601424010008
  | 8, 0, 8 => 0xdf0050110180509004800c1401805684240bc0480d4036cc140440601424800c145d8115f40509004800d08050110180503404800c143bc110182408c04800c1404406014240303181b403050110142414c04800d08050110187909004800c14044060142455c04800003050110145343804700d0805011018050103f800003050110f4060c004700c140440f014240d804800c14044066842408c04800c145d8110180a090048
  | 8, 0, 9 => 0xe42050110180509004800c14044064ac0503404800c140440603c05034048050110f406014240d80480001404406014360103f700c143bc06014240bc04800c14044061340509004800c14044060382414c0480d40304406014240100080000305011018050115a70000304406014660900470d40305011019e001424800c14044064ac050103f800c140440603c050103f829403050110180e090048000030440f01424010007
  | 8, 0, 10 => 0x55803050110180509004800c14044ea0186009004800c14044060140d0103180d403050080440601424800c1491c110180509004800e4605011018050900482143500c140440601424800014044060140d0d804700c14044060142491404800e44050110180509004800d08050110180509004800c14848110f40601404800c140440690c050900485880305011018050900481b403044060142409c04800c1404406014040c43f8
  | 8, 0, 11 => 0xc14044060143209c04800c1404406014240103180000305006015000bc04700d0d05006014240bc0483f403050110180503404800c140442a018050900480006d02011018050900470001404406014240d804700c140442503c050900483f40309811018050900483f40305011018050103f83d80305011018050c80480d57100c140440601424800c14044060902301000800c14044df0142414c04800c140944301805090048
  | 8, 0, 12 => 0x305011014241440470d4037c8140440601424800c1404406014320d804800cad0501103c050900480000305006124050900473d803050110540509004800c14045cb03c0509004800c1137c060142409c0484403500c140440601424800cad050110180540804800c145d811018690900480000305006038240bc0470d4030519b044060142481b403050110180a0900483d803050110f40601404800c14018050902f010008
  | 8, 0, 13 => 0xc14044ea03c0509004800c14920110180509004800003044060143201000700c140443d018050d80480d403050110142414c04800c14044060140d0bc04800c14044060142461c04800c14044df0192b0900480517604406014240d804800c1404406014248140483f40305011018050900480501101805090360101d80501101815014240100c80d403050110192601424800c140443d0180509c04800c14044060142f0103f8
  | 8, 0, 14 => 0xc14514110180503404800c1404406014240bc04800c140444303c05090048000030443d01805010007000030440f0142409c04700c143e41103c0509004800c1404406014242e80480d403050110180568424800d9a050110180509004800c1451411018050103f800c14924110180509004800c140440601424010b9800003050113e80601404700003050062cc240bc04700c1404406014245e0048050110180509036528048
  | 8, 0, 15 => 0x29403044060142401000800c1404425018050c804893003050110180509004800c1404406054050340480001404433018050900473d803050110182408c04800c1404406014245ec04800c1101805684242d004892c0305011018050900484403500c140440601404800c1404406054050103f800c14928110180509004800c14020110180e0900480d403050ef0440601424800c1404406014240118180d403044060142409c048
  | 8, 1, 0 => 0xd403050110180a0900480d403434140440601424800c14044250f40601404800c1493c110180509004800c14045490180509004800cc905011018050103f8000030501103c0a090047050113a806128050900483d80305006014240bc04800c14045e40180509004800d08050110180525404800c14044060902309c04800c11018050905301000800c140440f014240100c800c1404406014240124e800c149341101805090048
  | 8, 1, 1 => 0xcad050110f40601404800c14018050902f0d804800003050113a40601404700003050110143214c0470003500c14044060382471b41404406014240d8048000850d4030440601424700c14018050902f09c04858c0305011018050900480d403050110180509000800cc9050110180503404800df2050110180e09004800cad05011018050c804800c1404406090230d804800c1404406014248c404800c14044c803c05090048
  | 8, 1, 2 => 0xc140443d3a80601404800c1404443018050c804800003018050902f01000700003044060143209c04700c143e411018050c804894403050110180509004800d0d050110180510004800c1404406039a109004800c1404406014243a004800cc9050110180509004800003050110f40514c04700c14094060142401031800c11018050902794004800c14045520180509004800c14044ea018050c8048000030440609023010007
  | 8, 1, 3 => 0xd080501103c0509004800c14044250182408c04800003050110180509028700c14044430f406014048000030443d0180509c04700c143e4110f40601404829403050110142414c04800c14018b3014240bc0480501137c06014240d804800c143bc110187f09004800c14044a6014240bc0483f403050250180509004800c14045930180509004800c143bc110180e09004800df00501103c05090048948030501101805090048
  | 8, 1, 4 => 0xd4f600c140440601424800c14044060382401000800c140443d018050100c800c11018050905309c04800c14045ac0180509004800003050ef0180509031700cad050110182408c04800c140440f4ac0509004800c1409406014240bc04829403044060142409c04800003050110180a0c804700c1404406014320100c800c1404406014240104f800c11019e0014240100081b403050110180524804800c140465301805090048
  | 8, 1, 5 => 0xcad05006014240bc04826003050110180509004800c1404406014249540485c40304406014240100080d41404406014240d804800c14044060142495004800c1404406014248e404800c14018050902f87c04800d09050110180509004800003098110180509004700c140440f0142401031800003050110902314c04700003050290180509004700003050110f406028047000030503d05806014047000140440f014240d8047
  | 8, 1, 6 => 0xc143e4110182408c04800c14044061280509004829403050110180a0900483f4030501103c050900480d40305011018050903689600305011018050900481780305011018050900480000305005090530bc04700c14044063d0050c804800c14046570180509004800003044061400509004700c146481101805090048958030501101805090048000030444c0180509004700c14044ea0182408c0480d4030501101805090278
  | 8, 1, 7 => 0x3018050902f09c04700c143e406014240bc04800cee05011018050900480000305011320060140470003500c110180509000700c140452b0149c09004800e59050110180509004800c14044060140d0101d800df2044060142401000800c14044060282414c0480000000c140580601404600003050060282401031700c143a806014240bc04800c14044430182408c04800c1404406014040743f800003044060902309c047
  | 8, 1, 8 => 0xe5c050110180509004800c11018056842401000800c11018050902796c04800c1404406090230100c800c1404405090530125a800deb05011018050900483cc030501103c0509004800c140440f014240bc04800d0805011018050c8048000030501126c0509004700c14044060142473c0483f40305011018050904f800c14045e00142414c0480501101805090360115d800c1410c06014240bc04800c140440601472090048
  | 8, 1, 9 => 0x6e4030501101805090048000f6050110540509004700c145141103c0509004800c14018050902f0100c800cef044060142401000800c1429806014240bc04800c14044060142497c0481b403050110180509028800c140465e0180509004800c11019e00142409c04800c14044064ac050c804800c14974110180509004800c140440603c050c804800d08050111d40509004800d08050110f40601404800c14020110142414c048
  | 8, 1, 10 => 0xc1404405090539840485c403044060142409c04800c140443d0180501031800c14044063d02408c048000140443d018050d804700c14044060382409c04800003420430180509004700c140443d0192b01404800c14980110180509004800c14044060143201031800c14044c5018050900480d40305011094060142480000305006028240bc0470001404406014320d80473d803050110180e0900485c403050110142414c048
  | 8, 1, 11 => 0x3c803050110180509004800c140180f014240103181b403050110180503404800c14044060142401063800c14018f4014240bc04800d0d04406014240100080003500c140440509053700c14988110180509004800c14045170180509004800df2050110142414c04800c14044ea014240101d81b40305011018050103f800c1404406038240d80483f40305011018050c80481b40305029018050900480d4032b41404406014248
  | 8, 1, 12 => 0x8f03500c140440601424800c1404406014320bc04800d08050110182408c04800d08050110180509063800df2044060142409c04898c03050110180509004800c14020110180a0900480501101805090530d804800003050112980509004700c1404406014410900480000304406038240100070d403050113a80601424800cc90501103c050900483f403050110f4060140482941404406014240d804800c1401805091570bc048
  | 8, 1, 13 => 0xc14046670180509004800d0805006014240bc04800c14044069980509004800c14044df018050103f800c143bc110142414c048001100d40305011018057050110192b0144109004800c140440622c240d804800c14514112ec0509004800c1499411018050900481b40305011018050900480d4030501110c0601424800c1404406014249900480003500c11018050902770d403050f90440601424800c14044056842414c048
  | 8, 1, 14 => 0xdf2050110180a09004800c140192b014240bc04800c140180f014240bc04800c14045280180509004800c14044060902301031800c14044250180e09004800c11018056842409c04800c14044df018050340480001404406090230d804700e68050110180509004800c1451411018050c804800c1120406014240100080522a04406014240d80483cc03050110f40601404800c140440603c2408c04800c140443d018050bc048
  | 8, 1, 15 => 0xc1441c110180509004800c14045490f40601404800c140443d03c0509004800cad050110180e090048000030501103c050103f700e6905011018050900483f403050110182408c04800d0d050110142414c04800c14018050902f01031800c1404406054050c804800003050110180109004700014018050902f0d804700c14514110f4060140480003500c140440602824700cef044060142409c0480d40305011018050900c8
  | 8, 2, 0 => 0xc14044ea0180e09004805011019e0014240d80480d403050110180503404800cc905011018050c80483f40305006014240bc04849c3500c14044060142483d803044060142401000800c1404406029a109004800cfb0501101805090048000030501103c0503404700003324113d00509004700003050110382414c0470d40305011774060142480d40305011018050103f89a803050110180509004800c140440509053010008
  | 8, 2, 1 => 0x30501103c05090047000030ac110180509004700003044060382409c04700c143e4110180e0900483cc03050110182408c04800c140466b0180509004800c14045520f40601404800c1404406090230bc04800d44050110180509004800c143bc110180a09004800c1404406014040c439800d0d044060142409c0483d80305011018bc09004800003050110182419c0470d40305011018f4014248000fd0502501805090047
  | 8, 2, 2 => 0x5c41404406014240d804800c1404406014240102e800c14018050902f0118183cc0305006014240bc04800d7305011018050900484d40305011018050900480d403050110180509004800c14044060142483804800c11018050903601000800003050113200f0140470500804406014240d804800c140443d018053a004800c1404406014249b004800d0d050110192b09004800c14044430180e09004800cc9050110f406014048
  | 8, 2, 3 => 0xd403050110180f0142480000305011018053a00475583500c14044060142489bc03050110180509004800c14044060542408c04800c1451406014240bc04800c1404406038240100c800c11018059b82401000888003050110180509004800c14044060282401000800c14044060150009004800c145d81103c050900481b403050110185d0900480d40342014044060142480000305011018050904f700c14044069b405090048
  | 8, 2, 4 => 0xc1101805090270104580000305011014242e80470d403050110180509031800c1401815014240bc0489c803050110180509004800014044061280509004700c1404671018050900483d803050110142414c04800003050110149c09004700035050110180509036700c149c0110180509004800c1404406014240115d82941404406014240100c800c1404425018800900487c81404406014240d80480d403050110192b014248
  | 8, 2, 5 => 0xc1404416018050900480d4fd00c14044060142483d803044060142409c04800c140443d054050900480501101805684240d804800c14044063d00e09004800c14044060142401057800003050111380509004700c1404406004050900480501101805090368300482940305011018050900c800c14044050905309c04800c11094060142401000800cc9050110182408c04805008044250180509004800003050112ec05090047
  | 8, 2, 6 => 0x1b4030501103c0509004800c14044060154109004800c1101805090270d804800003424140440601404729403050110180503404800003050111d40509004700003050110f40601404700c1404406014530103f8000030440509053010007000030500603c0503404700e7305011018050900482940305011018050103f800cad0440601424010008050ef04406014240d804800cc905006014240bc04800c1404405090530d8048
  | 8, 2, 7 => 0xc140451e0180509004800c140192b0147209004800c140440603c0e0900484341404406014240d804829403050110180509004800cf904406014240100083d803050110180a090048000030440613424010007050110e806014240d80480d4f300c140440601424800c14044060140d14c0483cc0305011018cf09004800c113a8060142401000800d08050110180e09004800c1404406014320101d80d40305011018050902f8
  | 8, 2, 8 => 0x3050060142f0103f700c1404406028240d804800003050110180d08c04700c14044060382401031800c140455f0180509004800c14044250142414c0480001404406038240d80470d403051450440601424800c1451411018053e004800c140443d0182408c04800c14044060282409c0480000305011018230103f700c145d8110f40601404800c1404406014244d8048050110180509036010008000030502a01805090047
  | 8, 2, 9 => 0x50ef044330180509004800cfe05011018050900483f403050110180e09004800cad050110142414c04800003044060282401000700c148a8110180509004800003050060140d0bc04700c11018050900403000858c3500c140440601424800014044060144109004700c141d8110180509004800003050113a8050901d70d403050110181501424800c14044df03c0509004800c140f406014240bc04800c140443d31406014048
  | 8, 2, 10 => 0x1b40305011018050c804800cee05006014240bc04800cad044060142409c0483c803050110f40601404800e75050110180509004800c1404406015000bc0480000305006014240bc04700c14044ea0142414c0480d403324140440601424800003050f903c0509004700c149d01101805090048000140440622c240d804752c1404406014240d804800c11094060142409c04800c140446b01805090048000030501101805090637
  | 8, 2, 11 => 0xdb3050110180509004800c14018050902f3b404800c14044250180a09004800c14044060142496c0484d4030501103c0509004800c1402011018050103f800c14044430142414c0480d4030501103c0509004800c14044061240509004800003044050905309c04700c143e4110142414c04800c145d8110182408c04800c14044ea018053740483cc03050110180e09004800c1404406038240bc04800c1404406090230101d8
  | 8, 2, 12 => 0x2140305011018050900480501101805090270d804800cad050110180a09004800c1404406014240125a800c110184d0142401000800cf9044060142409c0485c403050110180503404800c14044062cc240bc0483d81404406014240d804800c145d806014240bc0485c40305011018050103f800c14020110180503404800c14018050902f0101d81b403050110f40601404800c113a8060142409c04800c140443d24006014048
  | 8, 2, 13 => 0xc14044df0f40601404842044050110180509004800c110180f0142401000800c14044ea0180a0900480d403050110f4060142483f403050110187a0900480003500c14044060143f79dc0305011018050900480501101805090368a404800c14044060540e09004800e76050110180509004800003050110282414c04700c14044df018050c804800d08044060142401000800c1404405090530100c8588030440601424010008
  | 8, 2, 14 => 0x44003050110180509004800c149e0110180509004800cfb050110f40601404800c11018050900400031800cc9050110180e09004800c14044430180a09004800c140440689c0509004800c1404406014240105c800003044060282409c04700c143e4110180a09004800011018050903601000700c1101805090270100c80003500c14044060140d700c1404405090532b004800c44050110180509004800c110192b01424010008
  | 8, 2, 15 => 0xc143bc1101805034048000030501124c0509004700003050110f40f0140471b40305006014240bc0480001404406038240100c7050110188b014240d80483f403044060142401000800c1404406014242a40480501101805091c50d804800c143bc11018050103f80d40305011018050c80480003500c140440601424700003050a6014240bc047000030501103c050c80471b403050110182408c04800c140440601679090048
  | 8, 3, 0 => 0x294030ac110180509004800c140440601424011cc80d403051760440601424800c140443d018050102e800c14044060167a09004800d08050110142414c0480d40305011018050901d80000304406014242d00470501109406014240d80483f403050112240509004800c14044060142403000800c143e411018620900480d403050110f40601404800dc9050110180509004800c1404406028240100c800cef0444c01805090048
  | 8, 3, 1 => 0xd08044060142409c04800c14018050902f44804800c140443d0180e09004800d0d050110180503404800003050110180e0103f700c140452b0142414c0482b41404406014240d80489ec03050110180509004800c1404406014040003f8000030500f01424010317000a505011018050900c700d0d05011018050103f83cc03044060142401000800c11018050902f01000800c143bc1101805090048294030501103c05090048
  | 8, 3, 2 => 0x3050110180540004700c14044065b80509004800c110192b0142409c04800c110180f0142409c048050113a806014240d804800d4504406014240100080000305011018050102e700003050110180e03404700c140443a0180509004800c14044050905301031800c140443d0183009004800c1437c06014240bc04800c14044063d00a09004800c14044060140d0100080001404405090530d804700c143bc1126c05090048
  | 8, 3, 3 => 0xd403050110182408c04800c11018050902701031800003050060147209004700c140440601424011d5800c143a80612405090048000032b4110180509000700c1101815014240100080501110c06014240d80483f403050110142414c04800c149f011018050900480008500c11018050900470001101805090270d8047050f904406014240d8048000030501101805404047000030501103c2408c04700c1404406014246dc048
  | 8, 3, 4 => 0xc1404405090530bc04800c140440603c0a09004800cc9044060142401000800c1404406014240101880d46d00c14044060142482940305011138050900483f403044060142409c04800c1404405090532e804800c140440601424011db80d40305006014240bc04800c140456601805090048000030500f014240bc04700c14044290180509004800d08050110180a09004800c140443d0580601404800c143bc1101805090318
  | 8, 3, 5 => 0x3050110580601404700c14044060282401031800c140440f7800509004800003050110188b09004700003050110f4150140472940305011018050c80481b4030501124c050900480001404406028240d804700c14044810180509004800c145d8110180e09004800d4b05011018050900480501101805090360100c83cc03050110142414c04800e7d05011018050900480000305011018b309004700c1404406038240101d8
  | 8, 3, 6 => 0xc1404406014240104583f403050110180a09004800c140201103c0509004800c1404406014270103f83d80305011018050340480501101805900240d80483cc03044060142409c04800c14514110142414c04829403050110f40601404800c11018050902f09c0483d80305011018050103f800c14044060143214c04800c1404406014240003188800305006014240bc04800c14848110180509004800c1401805400240bc048
  | 8, 3, 7 => 0x3d803050110180509004800c143bc110180536004800c149fc110180509004800d45044060142409c04800c14044fa0180509004800003050110183208c04700c1404406014360103f80006800c11018050900475c4030501103c0509004800c14044060140d09c04805011018f4014240d80480d4030501137c0601424800003050110180550404700003044060142403000700c149f811018050900483cc037c81404406014048
  | 8, 3, 8 => 0xcc9050110142414c04800e82050110180509004800c11018150142409c0482940305011018340900483cc03050110180a09004800003050110f40608c0470000305006014320bc04700c110f40601424010008a0403050110180509004800c1404406028240bc0480000304406014040003f70501109406014240100c8a0003050110180509004800c110192b0146609004800c14044060140d0d8048294030502a01805090048
  | 8, 3, 9 => 0xcc9044060142409c04800e830501101805090048050110180f014240d804829403050110182408c04800c14045bf01805090048000030503d018050bc0471b40302011018050900481b403050110180e09004800c1404406014240d80480003500c140440f0142474201404406014240d804800d92044060142401000800c1404406014248a404800003044060140d01000700d08044430180509004800df20501103c05090048
  | 8, 3, 10 => 0xc143bc1103c0509004800c14044250180503404800c14044062cc0509004800003050112240509004700c140443d019e001404805011018050903601031800c14044060540a0900482940305006014240bc04800c14044060166e09004800c1404425018050103f800c140440f015a1090048a1003050110180509004800c14044060902314c048000030440601424010007050110192b014240d8048
  | 9, 0, 0 => 0x3f403050110180509004800c1404406014240103180001404406014240d804700c14044064ac0509004800c140440603c0509004800d08050110180509004800c14044063d00509004800003050110180a09004700c1404406014240100c800c14044430180509004800003044060142409c04700c143e4110180509004800c14044ea0180509004800003050110142414c04700cad050110180509004800c140442501805090048
  | 9, 0, 1 => 0x305011018050c80470d4030501101805090048000030501103c0509004700c14044df018050900481b403050110180509004800c145d8110180509004800c1404406014240101d800003050110180509004700003050110180503404700c140443d018050900480000305011018050103f700cc9050110180509004800c14044060540509004800c1451411018050900483cc03050110180509004800c1404406014240bc048
  | 9, 0, 2 => 0x3d803050110180509004800003050110180e09004700c14044060142401000800d0d050110180509004800c143bc110180509004800c1404406015a10900480003500c140440601424700df205011018050900485c403050110180509004800c14020110180509004800c1404406780050900480000305006014240bc04700003050110182408c04700c14044060142414c04829403050110180509004800003050110f406014047
  | 9, 0, 3 => 0x3044060142401000700c1404406014240d804800c14044060142409c048
  | 10, 0, 0 => 0x30501101805090047
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 74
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
  | 0, 0 => 0x1c00000000000fc800fc7f801fe003fc0ff1e07e1e3fcf83c39c7871e183cf303fe5fffffffffffff8000000000fffff80000000fffffff8003800000000fffe0001e0fcf83ff9c7ff1ff83cf303fe5800003ffffc000000000000
  | 0, 1 => 0x7f8f0000f07e7c1e1c000000001e7981f000700000000199f3200331977ffffc0000000000000000000000000007860c0000c797c0000e0000f0c1e0001cf2c7000000001ffc00000000000000000000007ffff80000
  | 0, 2 => 0x1c000000007fffc800fc0003800000000ffff9001f8ffc03fc000000003c0fc3c600000003ffffc007ffff803fc00000000007f8f0000f00003800000000ccf9900198003fc001f8001fffff003f9ff8e7fe80ffdbfff81f878ff3
  | 0, 3 => 0x1c00000000000cc800cc659fffff00000001f9001f800003fc007f81fe00000000000e000000000007e4007e000fffff800007ff00000000003800000000001ffffff80000000000000003f200001fe007f83ffffffc0000000000
  | 0, 4 => 0xfffff800007ff00000ff80600000fc000001ffffe00ff3fc00000000003ff003f8000e66680ccdb33e659566b2e1f0f18e1e3879f0c33f00680000000000001ffffe00ff073fc007f81ffc000000000000000000000078000783f0
  | 0, 5 => 0xfff81fff800003ff0180039ffa03ff6ffe0000000000733340666dffc00000000071ffffffffc0001bff81c00000007ffff800fffff00001fe000fc000fffff801fc003fc001f8000003ff003f9fe7fffffffffc000000000000
  | 0, 6 => 0xe0f0c71e187860f3c80ff9600000fffffffe0000000ffc0000000000003ffffffffff078738f0e3c3079e607c00fffff80000000ffc00fe001c6665fccc9330669aa65347fc001f8001ffc0000000000078600f0c3c3061e406fcb
  | 0, 7 => 0x1cccd0199b667000000000001e1803ff6ffe187901bffc73ff407fedffff2febf7ff8f878c000000078619f8000e0f0e71e1c7860c0000c79601fe0ffffffffe07e1e3ffc700000000199c0000000000e00000000333ffe007f3ff
  | 0, 8 => 0x1c000000007ffffc00fc7fe01ffffffffffe0000003fffffffe00001ffc0000000007f800000000007ffffff000000007e000000ffc00007f9c0000000000001e7981c003ffffe000000003cf303e000060600ccdb036659506b2e
  | 0, 9 => 0xffffffe0007ff000000000001fe003fc0ff1e07e1e300383c39fffffe183cf303fe5800003ffffc007fe00003fce0f0e7ffff8000f3cc0f801fffff00000001e07e1e3003fc001f8001fffc0003c1f98e7f800ff03fffe5f87efff
  | 0, 10 => 0xffff07ffe07ff0000000001fe00003fff001ff801fc00380001f8001e183c00039e58e7fe80ffdbfffe5fd003fcff00ffe01f8070fc0f0e01838000000000f3e1001e00d3fffffffffe01c3fffc3e06000003ffffc00781f8003f0
  | 0, 11 => 0x1ffb000fffff007f800000ffffffffffffffffff83c39c78700003cf303fe47ffffc0ff03fc0000000000fffff800007fffffffffffe0000000000f0c0000000f0f8fffffffffe183dffc3fe5f00003800000007800073c8
  | 0, 12 => 0x1f0000e000079f0c00f006800000fffff0001e79800f20700000000199fff0033197700003f0003ff87800073ffff0007fffffff0000000001c1e00e3c00f0c1e7801ff2c00001ffffe003c000001f87078738f0e3c3001e000fc3
  | 0, 13 => 0xf0001e007860c3c00df963999a03336ccf996559a003fffffffffe003ffffffffe7ffffc0ffdbff8000000000ff0007e0007ffffc00007f9fe000fc000ffe000000000383031c6061e183cc203de5fffffc00003ffffffffffff
  | 0, 14 => 0x1cffd00000000ffffffd801fffff00000001ffffe000000000007f81fe3c0fc3c1f98e7fe80ffdbfffe5fd7ec001cccd000006670000000001fe000fc000ffe1e0001cf2c00001ffffe00000003fe018e0003fffffffffffffe3ff
  | 0, 15 => 0xe0f0e71e1c7860f0000e797c0000e0000ffc1e0001cf2c700000000199ffffffffff80000000003fc00000003c31c000000006670c0000c615c1e1ce0000f0c1e7981ff2f80001c7871e183cf3039e5f078738f0e3c3061e406fcb
  | 1, 0 => 0xfff81fff800ffc00fe7fe01fe0fc03f00fe07e1e303000001ffffe003fffffffffff800000000007fe007f000e0f0e71e1c786000000078638000fffffffe000000000003fc1ffffffe3c0fc3c7f9f0000000000000780007000
  | 1, 1 => 0x1cffd7fffffff000000000000000fffffffffffffff0000003e0007ffe3c003fc1f98078600ffdbc3061e406fcbe0f0e7fffffff0f3cc0ffffffffffc000000000000000003fc000001fe3c0fc3c7f98e00000000333fffffe632e
  | 1, 2 => 0xff001980660f03f0f1e4400000e3c38f0c1e79818f2c700000666d99f32cab3197000003f000000000000000000ff001fe0000f03f0f1fe03999a03336001996559acb38fc3bff873e183df343fe58000000ffd8007e5fd003fc
  | 1, 3 => 0xe00007fffff860f0000e797c1e1ce3c380001e7981f003fc001f8000003ff003f800007f800ff03fc001e000fc300ff001fe07f8f0000f07e63998003300ccf996419acb8700000000199f32cab3597007ffc0fffc007fffffffff
  | 1, 4 => 0x7fffffff003ff01ffe01fff03fffff1e07ffe3fcffffffffffffffffffffe000e000000000007800078000fffff80000000fcbfafd801fffff03fffffe00001ff00f83ff8000000003cf303e000e000000003ffffe007f3ff
  | 1, 5 => 0x1ccc001980667c0320c16443800000000ffe1800018f2ffffffffffffffffffc01fe7f807c000000007e0787000ff0007e0007fff0000f0001c7ffffffff0001fffe1f03003ffffffffffc00ffc07ff807f800f003c0781f878fc3
  | 1, 6 => 0xff00f81fe0007f03f00e7e00000000000fffffffe0000c733340000199f32cab3597000003ffffc00665950032ce0ffff1ffff860f3ff0ff960181803030f0c186101af2c03c31c7871e183cf3037e5807f800ff0000781f878c00
  | 1, 7 => 0x1c0f1001e3079f0832f006801fff03fff000007fe03ffc00001ffffe003f2fe801fe7078700f003c0079e607fc300f0001e007f8f03c0f1fe7fe000fc00000e1f8001c03383c39fffffe180000000000000000ff03fc78000783f3
  | 1, 8 => 0xff000000007ffffc00fe7ffc1e1c03c30f0c1e7981ff2c73ff400000003f2febf600000003ffffc007e400003fc1c00000000667ccb2acc65dc1e1c000000001e0001c0000000007ffe003fffffffff807f800ff03fc6019060b22
  | 1, 9 => 0xe0f0e018186060f3cc0fe15c0000fc000ffc1e0001cf2c0330007f81983c0fc305f97ffffc00000007800078000e0f0e000007800f3cc0ff87fe000fc000ffe007fe0300003fc1ffffffe3fffffc7ff8e66680ccdbfffe5957ebff
  | 1, 10 => 0xfff81ffffff003ff01807fffff000000000000000ffc00001f8000003ffffc00000e7fe80ccdb3380000000001c000000007ffcc800cc65c01fe003fc0ff01f81e1c03380001c7871e183c00039e58e7fe80ffd8007e5fd7effc
  | 1, 11 => 0xe0ffe71ffc7feff3fcffff7ffffffffffffff9001f8ffc733340666d99f00c830591007ffff0003ff801ff80fff00ffffe000000ffc0001ff800000fc000001ff80000ff0700000000199f0000301910e66680ccdb33e64006632e
  | 1, 12 => 0x1cfff81fffffffcbfffdfffc1e1c00000f0c1e7981ff2f80001c0001e183c00038007078700000000079e607c0000f0c01e18786003c001f8639ffa03ff6ffe00000000038c00bf8012003ffffffffff1807ff00fc0001a0781000
  | 1, 13 => 0xfffffffffffffffc00fe7fe01ffffffff001ffffe03ff00000007ffe00000ffc00000060600ccdb030618406b0a000007ffff800fffff32ffbfffffffffffffe07e1e3fcc73ff40666d99ff2febf797718017f00240001a0281000
  | 1, 14 => 0x1cccd0199b667c0000c0645fffff03fc0ff1ffffffffcfff335fffffffc0000000000000000ff0000781f8003f0fffff8199b667fffffffe5dfffff03ff6ffffffffffffc73fc00000199ff2fc3f797718003f0000cc0000000000
  | 1, 15 => 0x1cffd0199b667ffffffde5dfe000fc000fffffffffcfffffffff8001ffffffffffff80000000003ffffffffffff1cffd7fffffffffffffdffe3999a03ff6ccff97f59affbfffc1fff81ffffffc3ffff8e60600c0c333e658466b2e
  | 2, 0 => 0xffffffe0007ffffc00fe7ffc6660fccc0330669a06534783c39fffffe183cf303ffff078738f0e3c3079e607fff1f0f18e1e3800f0c33f00683999a03336ccf9965400cb38c001f8000660cd000c8688e7ffc0ffff33e65ffe6f2e
  | 2, 1 => 0x7ffff800fffffffff83801a0003600e190141803383c39fffffe1bffffc3fff8e66680ccdb338618406b0afffffffffffff00000000063f9fb03336ccff9e77facb8733340666d99ffffff35977f8003ffffffffffffff3ff
  | 2, 2 => 0xff00000000667ffc00fe65dc6005fc0090000000000003ffc3800000003ffffffe007f807ff00fc0387e07870001cccd01ffb667000000000001fe003fc0000007e0030007c3c6000001e7c30cfc01a0e66680ccdb33ffffffffff
  | 2, 3 => 0xff0007e0007ffffc000e7fffe00000000ff1ff801fcfcfffffe00000003ffffff8000e7ffc0ffff33801ff80c00000007ffff800fffff007f839fff03fffccf996559acbbfffffffffffe00000000000e00000000333fe400663fe
  | 2, 4 => 0xff001fe07f8fffffffffe0000000000001e07e1e3fcffc001f8001ffff2003f1ff8e66680ccdb33ffffffff2e000007fffffff00000007963999a03336cce000000000003030060618183cf303fe58f800c7001c00f8619f8034
  | 2, 5 => 0xfc000700007ffff800fe7fe01fff03fffff1e07e1e3fcf83c39ff9f3e783cf303fed8078600c0c303061e406f0afffffffffffff0f3cc0ff97fffff00000ffe00001ff00f80c09f9992600cd3540a688e0003f000333ffe00663fe
  | 2, 6 => 0x1cccd01ffb667f03f0007e00000000000000007fe03003ffffe00001fe3ffffffff98f878c70f1c3cf801878030e0f0e7fe1c7ff0f3cc0fffe39ffa03ff6ffffffffffffc03ffe00000003ffffffffff18017f3324cc01a02810d1
  | 2, 7 => 0xe0ffe00000000fffffff80038000fc000fffff801f8ffc7000007f8199ff2fc331ff719997f3324cc19a00190d11cfff8199b667ccbffcde5dc6665fc000330669aa65344733340666dfffc0003c1f9ff8017f0027ffffe02ff3ff
  | 2, 8 => 0xfff81fff8000ffff0f8183999a03336ccf997ff9bcbbffc39ff871ffffff33ffff807f8000000007fffff8c00000007ffff800003ff00001fe000fc000fffff801fcffc73ff407fedfff32cab35977f807ff00fc0007e078700c
  | 2, 9 => 0xfffffff99b7ff000000000039fff03fffcce000000000073ffe07fff99ffffffffff8060600ccdb338618406b2e000007ffffffffffff007fe00000fffff0000000000ff3ffffffffffffff2febf7fff18017f00240007e078700c
  | 2, 10 => 0xfffffffffffff003ff01801fffff00000001fffffffffffffc000000003ffffffe000e66680ccdb33fff957fbffe0ffff1ffff860f3cc0ff97f9ffee3ffefffff7fdffffc03fc607f8ffe3c0fcfc7f9f078738ffffc3079e607fcb
  | 2, 11 => 0xffff07ffe07fff03f0f1fe7c1ffc03fc0ff01e7981f00000001fffffffc0000000007f8003f0003fc7fe007f3ffe3f3effe7cf9e0f3cc0ff97c6665fccc9330000000000383ff8000000003cf303e000e00000000333fe4007e32e
  | 2, 12 => 0xe0f0e7fe1ff860ffcf0ff9fc0000e0000ffdfe001fcfef8c001f80000000d00008007ffffc00003ff8000066802ff0007e0007ffffffffffffffffffffff001fffffff00383fffc7871e183cffc3fe58f800070f1c3cf8619f8034
  | 2, 13 => 0x1fe07f8f0000f07e7fffffffffffffe0001e0fcff3c39c7871ffffef33ffff800003ffffc007ffffff3ffff0007e0007ffcf800ce7dfc1fff000000001e7fe1f00073ff407fedffff2003f1ff8e66680ccdb33fffffe6bfe
  | 2, 14 => 0xe000071e1c7860f0000e797ff99aff336fffffe55feffffc035f806c01c3f02838067f8003ffffc000000000000ff0007ffffffffffff007f9c6665fccc93300618805307fffffc7871e1bfffffffe5fffffc00000007ffe67fc00
  | 2, 15 => 0x7ffff800ffffff1ffe3999a03336ccf99655ffcbc0330006601fe3c0c83c5f9f07fff8f0e3c3079e607fcb000000000000000000007fe3999a03336cce006540200383c39c7871e183cffc3fe5ff8003f0003ffe64006632e
  | 3, 0 => 0xff00f80000007000000e0003999a03336ccfffffe0000073ffe0666d99f32cab37977f8003f00fc0387e078700cff00ffe01f8070fc000e01801ffa03ff6000007f40300003ffe07ffe0000000000007ffffc00003ff800007f003
  | 3, 1 => 0xff001fffff8f03f0f1fe7c7fe5fffc9ff1e07e1e3fcc700000666d99f3200331977ffffffffffff8000000000ffffffe000000fffffffff9c6665fccc9000669aa65340700000666d99c000000000707ff38ffe3c3079fe07fcb
  | 3, 2 => 0xfffff80000000fffffff80039fe003fc0fff9900198cbbfc001f8001fffff0cff9ff807ffc0ff03fc781fff8ff3fffffffffffffffc00fe001fe000ffffffffff801fcffc7c3c63878e1e7c3003c01a7f8003f0003ffff8007f3fb
  | 3, 3 => 0xffffffffffe6700000000003e1821c3060f3e1845e00d3ffc39fffffffc000000000707ff3fffffff079e607fcb0000000000000fffff007f9fe000fffff001ffffffcff3ffffffffffffc0000006007078738ffe3ff079e607ffb
  | 3, 4 => 0x1cf0c01e187fffcbc8fdffe3999f0333fccf9965f9acb803fc007f81fe3c0fffc7f9807ffc0ff03fc781f878ff31cccd01fffe67ccbffcd65dc0000fffffffe1e0001cffffffffffffffff32cab3597000003fffffff87e07873ff
  | 3, 5 => 0x1cccd0199b667fcbfafdfffc0000fc000ffdff801fcffffc03ff800001c3f03c3806000003f0003fc7fe00783ffe0f0e00000000003c00180000000fffff001ffffe1cff003fc007f81fe3c3fcfc7fb800003ffffc007ffff80ffc
  | 3, 6 => 0xfffff80000000ccb2acd00001fe003fc0fffe07e1e3fcc00001ffffe003ffffc01fff18017f00240019a6a994d10000000000000fffffff80000000fc03f00e000000003000001ffffe003fffffc1fe707ffc0fffc00079ff87c00
  | 3, 7 => 0xe00007e000786ffc000e7fffe000fc000fffff801fcf2ffc039f807001c3f0303806000003fffffff80000003ff1f0f18e000079f0c33f0069ffffffffc0ffe0000000003ffffff8001fffffffffe007078700000000079e607fcb
  | 3, 8 => 0xe0ff071fe07fe0f0000e79639ffa03336fff99655fbcbfffffffffffffc0000001ffff807ff00fc038780607008fffff80000000ffffff18003801a0003600e000000000380001c0001e180000001e1800003fffffff80000003f3
  | 3, 9 => 0xfff800000000000001801fffff00000ffe00001e300c700000000001c320003006707ff38ffe3ff0000000000e0f0e71e1c7feff3ccffff639ffa03ff6ffe187901bf2ffffffffffe003ffffc01fe707873ff0ffc3879e607fcf
  | 3, 10 => 0x1f00000000000f0c00f0001c1e1ce3c38f0c1ff9e1ff3ffc000000000000000000007ffffc000000067df767c00000007fffffff00000007ffc6604fcc0833066988653478cccbf9992660c0340c2688e66680ffdbffe659566bff
  | 3, 11 => 0x1cffd000007fffcbfafdffffffff00000001ffffe1f0000000000000003ff003f9fff07873fffffff879e607fcbffffff1e1c7860000000001fffff00000001fffffff003fc001f8001fffff003c1ffffff83fffffff8000000000
  | 3, 12 => 0xffccd00000000fffffff0000001f0003f0000001e000038ffc1fff81fe3cdfc3cff9fffffc0ff03fc781f878ff3ff0007e0007ffffc00fe7ffc0000e0000f0c1e7981ff2fffffe00000003ffcabfc007e7e7b8fcfbf3e7df767fef
  | 3, 13 => 0xfffff80000000ffff0ff8003999a03336fff996559acbfffffe00000003fcff3fe00719997f3324cc00000194d11cccd00000000fffffcd001c6665fccc9000069aa05000733340666d99ff3ceff59f000003ffffffff8619f83ff
  | 3, 14 => 0xfffffffe1c7ff000000000001fe003fc0ff1e07e1e3ffffc001f8001fffff03ff9fff19997f3324cc19a6a994001c00001ffb7fffcbfafc7fe3999afffffccffffff9affb8cccbf80126600d014ca00800003ffffffc7fffff83ff
  | 3, 15 => 0x1f0f180183061f0c33f0049c1e7de3cf9f0c1e7ba1ff2fffffffffffffc0000000000078600ffdbc37e5fd06fffe0f0e71e1c7ff0f3cc0ff96399fb033f7ccf996779acbbffffe00000003ffffffe067f8003f000333ffe007f3fe
  | 4, 0 => 0xff0007e0007ffffc00fe7f801fff03fff000007fe0300000000000000003f03c38067f8003f0003ffffe007f32efffff8199b667000000000001fe003fffff1e07ffe3fcc733340666c000000000000007ffc0fffc00001e600c00
  | 4, 1 => 0x1cccd0199b667cff2fcf65c0000003fff0000000000003fc001f8001e1bff003f9ff8000000ff03fc00000003f3e0f0e71ffff860f3ff0ff963999a03336ccf996559affc7c3c63878e1e7c30cfc00000000000000007ffffff3ff
  | 4, 2 => 0xfffffffffffffff00000ffe00001ff003ffc39ff871ffc000000000007ffc0fffc00001ff80c00e0f0e01e1c0000f3cc0f801ffffaffff6fffffff5ffffc00001ffffe0000000001fe0000000000000000007fc03
  | 4, 3 => 0xfff80000000003ff01801fffff00000ffe000001f00c7c3c0387801e7c30c3c01a7ffffc00000007ffffffc341c0000199b667cc800cc65dfffffffffff0c000000000383ffffffffffc3cffc3fff8e66680ccd8006659566800
  | 4, 4 => 0xffffffffffffff03f0f18000000000000001fffffffff383c3fc787fe183cf3c3fe58e7fe80ffdbffffffffefffffccd7f99b7ff0000000001fe000fc000fffff801fcfcc733340666d99c0000001977ffffc0fffc007ffffffc00
  | 4, 5 => 0xff281fe4ff8f03f5f1fe7c6000fccc9330669aa6434473ff407fed99f32feb37970e66680ffff33e659566b2e1f0f1801e0078f0c33f0061fe000ffffffffff801fcffc00001f8001ffc0000001ff8e7fe80ccdb33f81f878c00
  | 4, 6 => 0x1f0f18000007900000f000001fff03fff000007e00300003ffe07ffe003c3fffc61a707ff3fffffff000000000000000000007f8f03f0f1fe63f9fb03336cff99655facb80000000001ffc000000001f19997f3324cc19a6a800d0
  | 4, 7 => 0x7e66499800000001a20000000000000669aa65347ffc39ffffffffffffffffff078738f0e3c37fffffffffffffff1f9f7e7ffffffffdfffffcffff8fffffff9fffffffffe0000000000003fe000e666bfccdb33fff9566bfe
  | 4, 8 => 0xe0f0e7fe1c786fffcc0ffffff99affffffffffffffeffc000003878e1e400000001a7fffffffffffffffffe6bfefffffffffffffcfbeecffdfc1e1ce3c38f0dffffe1ff2ffffffc7871e183cf303fe58e666bfffffffe659566bff
  | 4, 9 => 0xff07ffe07f8ffff0f1ffe3999afffffcce0000000003fffffffffffffffffc00007fffffff0e3ffffffffffffffffffffe07fffffffffffffffe0fffc0fffff801fcffffff3dffe7dffffffbbffffffff800ff03fc7fff87fff3
  | 4, 10 => 0xe0ffe71e1c786ff3fcfff97ffffffffffccffffffffff87c0063800e0040300c0002000000000000078619f8034fffffffffffffffc00007f9fffffffffffffffffffffcfffffffffffffffffffffff807f8000003fc0000078c03
  | 4, 11 => 0xf1801e38000003300001c1e1ce3ff8f0dfe7f81ffefff3340666d99fffcabfd97707ff3fffffff7fffffffffff000000007ff00000fe007fe01ffc03f00e000000000003fc1ffffe003fffffc7fe7ffffffffffc37fffffffff
  | 4, 12 => 0xfffffffffffffff3fcffff7fffffffffffffe07e000fc3ffc3800000003fff33fe0000199403324000006a80400fffffff99b7fffffffffffffffffffffffffffe55feffc00001f807e0003f03c00067fff8000000007fff87fc00
  | 4, 13 => 0xffffffffffffffffffffffe3999afffffccf996559acbbffc39ff871ffc3cf303fe5f1999400000cc0000019401e0ffe00000000ff3fcff801ffffffffffffffffffffcbbfffffffffffffffffc3ffff0787000000007ffff87c00
  | 4, 14 => 0xffffffffffffffffffffff9f9f9effffffcffffff9ffffffffffffffffffffffc7ffffff83f0003ffffff87ffffffff07ffffffffffffffffffffff03fc0001ffffffffc3fc001c0001e1bff003f9e5ffffffffffffffffe67ffff
  | 4, 15 => 0xffccd00000000fff2aff001fe000fffc0ffffffe1fcffc03fc007f81fe3fffffc7f9fff8738f0e3c37ffe67ffcbffffff1ffc7fefffffffff7ff99aff336fff996559acbbffffe0666d99f32cab35977ffffffffffffffff87ffff
  | 5, 0 => 0x7ffffffffffffffffffffcb00ff07ffffff8fffff007f9fffffffffffffffffffcfffffffe07f81fe3ffffffe007fffffffffffc7fffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d55436aa97fffd940ffffe93fe04bfc0ff1ea7e1effcf93c39c7871e197cf317fe5fffffffffffffd575fd42bcfffffc9556d54fffffffa86faaa86d552ffffb281fffffb7ff9d7ff1ffbfcff3fffdc9555fffffd55d575f802bc
  | 0, 1 => 0x4955024aa07f8f5140f7fe7c9e1c82828a08be798bf50cf11104a22599f3240335977ffffe4aab6aa5575fd40006450430a087865d1405ff97c8a08e1410f0cbe280bff2df5550daaa5ffea2002a15e49555e4aab4007ffff80140
  | 0, 2 => 0x7d55436aa97fffd940ffffefaaa86d552ffffb281ffffd27fc005501543d4fc3dea1c9555fffffd55fffff803fc4955024aa07f8f5140f7fe67888825112ccf992019acbbfd551faaa5fffff503ffffbeffe9bffdbfffedfd7ffff
  | 0, 3 => 0x3c44412889667cc900cd65dfffff92aadaa9fffffff50d27fc097f81fe280ac281583eaaa000002aa7eca07fd43fffffffffffffaaebfa8579fffff92aadaa9fffffff50c40000daaa4aaff650001fe6dffdfffffffdd575fd02bc
  | 0, 4 => 0x6d5540000055400000ff80725557fffff557ffffe00ff3fd55120001553ff503fea19e66689ccdb33e659566b2e1b0f18e1e3879a0c33a006925557fffff557ffffe00ff1f7fd0dffa5ffea2ac2a15e24aa8125503fc7a8a07bff3
  | 0, 5 => 0xaab81556800002bf00000fbffa6fff6fff5157550af1f7774deeedffea28aaa15e41555e4aab4000135f8000092aabfffffaabfffff007f9feaa8fd552fffffa81ffffffd551faaa5fffff503fffffffffffffffffd575fd42bc
  | 0, 6 => 0xe4f0c71e187865f3c85ff96000006d5525560000000af00000000000001545015ea1f278738f0e3c32f9e62ffcbfffffc9556d54fffffffa8786665d8cc9330669aa65347fd551faaa5ffeab002a15e3278618f0c3c32e9e42ffcb
  | 0, 7 => 0x3cccd1399b66788a2a88458c9e186fd72f5eba790bfffdf7ff4dffedffff6febffff8d878c40a142850619d0000e4f0e71e1c7865f3cc5ff9693fe06ffd2ff7ea7e1efffcf11104a22599e2200221161e22209444b33eeca06ff6f
  | 0, 8 => 0xff5547eaa97ffffd40ffffe000006d5525560000000af1b55500000155000002a0007ffffe4aab6aa7ffffffd43920007eaa92abffd40007f9c9e1c82828a08be798bf50ffffff2555b553ffffffea19a64689ccdb13e659526b2e
  | 0, 9 => 0xfffffffffffffaaebfa857893fe04bfc0ff1ea7e1effcfdbebffffffebfffffd7fffc9555fffffd55fffff803fcf6fafffffffaffffff5fffffffff92aadaa9fffffff50ffd551faaa5fffff503ffffbeffa1bff4bfffedf87ffff
  | 0, 10 => 0xffff47ffe97ffaaeb0a8579feaa890000aa9ffa81ff50fd9411faaa5ebfff5017fffbeffe9bffdbfffedfd543fcb600fda01f8070ac0f08018320a00c1420f341001400d2daabf6d57e01c2bafc200649555fffffd55fffff803fc
  | 0, 11 => 0x92aabfffffaabfffff007f8000006d552556aa280affff93c39c7871e197cf317fe5ffffff6ffb7fe5575fd42b0ffffffffffffffffffffffec8a0861410f0cba280bff2f9bebfe7d7be197dffd7fe5f2282385043c32f8a02ffcb
  | 0, 12 => 0x1b0500e0a1079a0c00a006925557fffff557ffffe00ff2f91116a22599fff50335b7722823b554bd7af8a02fffffffffffffffffaaebfa8579c9e08e3c10f0cbe780bff2e4aaafffffeaafffffc01fe7278738f0e3c32f9e62ffcb
  | 0, 13 => 0x64f0431e087865d3c05ff967999a27336ccf996559acbbfffffffffffffffffffffffffffffffffffd575fd42bcff5547eaa97ffffd40a87f9fffffffffffff55d7f50af393431c6861e197cd217fe5b6aaa000002aa2a8a07fd43
  | 0, 14 => 0xfffffc9556d54fffffffa87fffff92aadaa9fffff5050127fc097f81fe3d4fc3dff9beffe9bffdbfffedfd7ffff3cccd1399b66788a2a88459feaa8fd552fffffa81ffffe4aaafffffeaaeabafd5f5ffffffffffffffffffffffff
  | 0, 15 => 0xe4f0e71e1c7865f3cc5ff97daaa8e9550ffdfe281fffecf11104a22599f765037fb7a4aa8125503fc7a8a07bff33c44412889667cc900cd65dc9e1ce3c38f0cbe798bff2f93c39c7871e197cf317fe5f278738f0e3c32f9e62ffcb
  | 1, 0 => 0xaab81556800553ff57a8693fe026a92aa7ea7e1ef53e4aaafffffeaafffffd5ffffffffe4aab6aa7ffffffd43e4f0e71e1c7865f3cc5ff97fffffffffffff55d7f50af36ffefffffffeffffffdffff2282200002822f8a02fd43
  | 1, 1 => 0xfffffffffffffaaebfa8578000006d552556aa280afffd2556e92adbfe3d453fdff9ba7d69bffdbd7fedfd2ffffe4f0e77ebd7af5f3cc5fffffffffffffffff55d7f50af127fc097f81fe3d4fc3dff9df777edeeff33fffffe6b6e
  | 1, 2 => 0x49ff001dc0770f53f0f7ec7c9e1ce3c38f0cbe798bff2cf33344e66d99f32cab359749555fffffd55d575f802bc49ff025fe07f8f53f0f7fe67999a27336ccf996559acbb9bc3be7873e197df357fe5885549bffd955fedfd003fc
  | 1, 3 => 0xf6fafffffffaffffff5ffffc9e1ce3c38f0cbe798bff2ffd551faaa5fffff503ffffa4ff812ff03fc7a9f87bff349ff025fe07f8f53f0f7fe67998827312ccf996419acb8f11104a22599f32403359700555c0aab4002a9ffabd43
  | 1, 4 => 0x36aa92ab000000057893ff74bfedff1ea7ffeffcfffffffffffffffffffffffbeaaa000002aa7eca07fd43fffffc9556d54fffffffa86daaa800000aa800001ff00ffffff2555b553ffffffea1beaaa1b554bfffeca07ffff
  | 1, 5 => 0x3ccc413989667ccb20cd65cfaaa86d552ffffb281ffffffffffffffffffffffea1fe5b007e400b4020560784000ff5547eaa97ffffd40fffff0555792aad00004d7e0000002aaedfffeaac00afc015e24ff810fa03e87a9f87bfc3
  | 1, 6 => 0x24aa425fe02acf53f0087e12555792aad001ffffe00500f33344e66d99f32cab359749555fffffd55f77df803bce4faff1f5ef865f3ff5ff96c9a1863430f0cba690bff2f93c39c7871e197cf317fe5a4ff812ff03fc7a9f87bff3
  | 1, 7 => 0x190f1061e3079a0832a00680155702aad0000057e000024aaafffffeaafffffc01fe7278730f0a3c22f9e62ffc349f5025ea07f8f53c0f7fe76c008b401200e1580010033dbebffffffebeabafc215e24ff812ff03fc7a9f87bff3
  | 1, 8 => 0xff5547eaa97ffffd40fffffc9e1ce3c38f0cbe798bff2df7ff405549553f6febfea1c9555fffffd55fffff803fc3cccd1399b667ccb2acd65dc9e1c82828a08be798bf50c0000000000001545015ea1a4ff812ff03fc721d872bb2
  | 1, 9 => 0xe4f0e51c1c7065f3cc5fe97feaa8fd552fffffa81ffffc23b8097f81ba3d4fc315f97ffffe4aab6aa7ffffffd43e4f0e61e147845f3cc5ff87feaa8fd552fff5580150af36ffefffffffeffffffdfffbeeee9bdddbfffedb57ffff
  | 1, 10 => 0xaab81556800002bf00001fffff92aadaa955d7f500024aaafffffeaafffffc01fe3effe89eedbbbd455d5422c7d55436aa97ffec900ed77c93fe04bfc0ff14056140ac393c39c7871e197cf317fe5beffe9bffdbfffedfd7ffff
  | 1, 11 => 0xedffe75ffc7feff3fcffff7ffffffffffffffffffffffcf33344e66d99f32cab359700555dbfffd558015f802bc920007eaa92abffd40007f925557fffff557ffffe00ff0f11104a22599f3240335971e66689ccdb33e659566b2e
  | 1, 12 => 0x7dfffb7fffffffdbfffffffc9e1ce3c38f0cbe798bff2f91411c2821e197c5017fe5fb7d7e4aab6827ffffafd4364f0c31e187865d3c85ff97fffffffffffff55d7f50af20800b200120015d5155ea1c1005e400b4000120780000
  | 1, 13 => 0xfffffffffffffffffffffff25557fffff557ffffe00ff002aae0555a00000afc00001a64689ccdb13e659526b2e92aabfffffaabfffff12ffbffffffffffffffffffffffdf7ff44f76dddff6febffb7c1001640024000120280000
  | 1, 14 => 0x3cccd1399b667ccb2acd65dfffffdbfedff9ffffffffcfffffffffffffeabafea15e0055012ff01547a9f8003f0fffffdbddff77fffffffedfffffffffffffffffffffffdf7fd04f725ddff6fc3ffb7e1888361100cc1120010090
  | 1, 15 => 0xfffffdbddff77fffffffedffffffffffffffffffffffffffffffffffffffffffffff80000000000002a8a02bd43ffffffffffffffffffffffe79dda6fff6ddffb7f59affbfffd1fffa5ffffffc3ffff9e62609c4cb33e658466b2e
  | 2, 0 => 0xfffffffffffffffffffffff86660d8cc0330669a06534793c39dfaf5ebd7cf317ffff278738f0e3c32f9e62ffcb1b0f18e1e3879a0c33a00687999a27336ccf9965510cb30c441b0880660cd100ca689e777c9eeff33e65dfe6b2e
  | 2, 1 => 0x92aabfffffaabfffff57ffe6801a2403600e1101410033dbebffffffebfffffd7fff9e66689ccdb33e659566b2efffffffffffffaaebfa85787f9fb373b7cefd9e77dacbafbbbf6f77f99ffffff35b77ffffffffffffffffffffff
  | 2, 2 => 0xff5545a889777ffd40ffedf04005900090000480a00003fffff2555b553ffffffea1db007ed00fc03856078400c3ceed37ffb6efa8aba885780154002a80000005600000024140000001400000280001e66689ccdb33eedb56ff6f
  | 2, 3 => 0xff5547eaa97ffffd40ffffffeaa8d9540ff9ffa81fffcffffff2555b553ffffffea19e777c9eeff33c455fc422c92aabfffffaabfffff007f879ddf27bbfccf9977f9acbbffffffffffffeabafea15e1e2221b554b77feca066bfe
  | 2, 4 => 0x49ff025fe07f8f53f0f7fe60000000000000aa280af50ffd551faaa5fffff503ffff9e66689ccdb33eedb56ff6f0000036aa92ab00000005797dddfb7bbfccf55d7f108b0930304606181974d217fa589000c5001c008060180004
  | 2, 5 => 0xfd55476aa97ffff940ffffe93ff74bfedff1ea7ffeffcf93c39d78f1e397cf317fedb278608e0c3832e9e42ff4bffffffffffffffffffffffedaaa800000aa800001ff00f08c8bb1992620cd3544a68df2223f554b77ffea066bfe
  | 2, 6 => 0x3ceed37ffb6effdbfa887f800000000000000000000003fffffb7fdbff3ffffffff98d878c70f1c3cd0619d0034e4f0e77ebd7af5f3cc5fffefbffa6fff6ffffb7f5ffffc0000000000001545015ea1c1001761124440120280090
  | 2, 7 => 0xfffffc9556d54fffffffa87feaa8fd552fffffa81ffffcf3b90dffa5bbff6fc335ff61999763324cc19a6a994d13ceef93ddfe67ccbbfcd65d86665d8cc9330669aa65345f7774deeedffff6dabffffffaab7f556fffffea2fffff
  | 2, 8 => 0xaab81556800002bf000007999a27336ccf996559acbbffd79ffaf5ffffff33ffffedffde4aab6a87fffffbd4392aabfffffaabaaebf00579feaa8fd552fffffa81ffffdf7ff4dffedfffb2eebb5df5b007ed00fc03856078400c
  | 2, 9 => 0xfffffffffffffaaebfa857879ddf27bbfccf1157f108b0f3bbe4f77f99f76fff7fb79260609c4cb13a618426b2e92aabfffffaabfffff007f8000006d5525560000000af3ffffffffffffffffffffffc1001640024000120280000
  | 2, 10 => 0xfffffffffffffaaebfa8579fffff92aadaa9fffffff50ffffff2555b553ffffffea19e66689ccdb33eedb56ff6fe4faff1f5ef865f3ff5ff97fbffeefffefffff7fdffffd27fc697f8bfe3d4fcfdff9f278738f0e3c32f9e62ffcb
  | 2, 11 => 0xffff47ffe97ffffff0fffffdbffccbfe8ff9fe7f9fffcc00000daaa4aac00000015e7faaa3f554bffffea07ffffe7f3efde7cf9e7f7dd7ffb786665d8cc93304492a40243b7ff905551553fcff3fea1beaaa09444bbbfeca07ff6f
  | 2, 12 => 0xf6f0ffbe1ff875ffcf5ff9fdaaa8e9550ffdfe281fffee080012000000009000000036aaa000002aa0000076802ff5547eaa97ffffd40ffffffffffffffffffffffffffff93ebfc7d7be197cffd7fe58d878c70f1c3cd0619d0034
  | 2, 13 => 0x4955024aa07f8f5140f7fe7ffffffffffffffffffffffff7d79dfaf5ffffef33ffffc9555fffffd55fffffabfffff5547eaa97ffffd40fffffc9f5f82aada08be7febf50df7ff4dffedffff6febffff9e66689ccdb33eedb566b6e
  | 2, 14 => 0xe450470a087865f1405ff97ffbbaff776fffffed5ffffed80356806c01c2b02820067ffffffffffffd575fd42bcffffffffffffffffffa87f986665d8cc9330669aa65347fffffe7d7bf5bfffffffe5fffffe4aab6aa7ffffffd43
  | 2, 15 => 0x92aabfffffaabfffff57ffe7999a27336ccf99655bfcbd2774096e81fe3d4d83dff9f278738f0e3c32f9e62ffcb000000000000000000000007999a27336ccf11455108b393c39c7871e197cf317fe5ffaaa3f554bfff768076bbe
  | 3, 0 => 0x240040000000400000080017dddfb7bbfccffffff10db0f33344e66d99f32cab35975b007ed00fc03856078400cb600fda01f8070ac0f080180155202aa4000005740000002aae0555a00000afc000036aaa000002aa000007fc03
  | 3, 1 => 0x49ff025fe07f8f53f0f7fe797fe5dbfc9ff1eefebeffccf33344e66d99f32cab35977ffffffffffffd575fd42bcfffffffffffffffffffffff86665d8cc9330669aa65344f33344e66d99e228aa2116727d738fae3c32f9fe2ffcb
  | 3, 2 => 0xfffffc9556d54fffffffa86fbfe86ffd2fffd9761daefbfd551faaa5fffff503ffffa4ffdd2ffb7fc7a9fffbff3fffffffffffffffffffffffffffffffffffffffffffffc6c3c63878e1e6830ce801a7faaa3f554bffffea07ffff
  | 3, 3 => 0xfffffffffffffaaebfa8578361a21c3460f341845400d3ffffffffffffeabafea15e7ffffffffffffffffffffff00000000000005514000281fffffffffffffffffffffffffffffffffffeabafea15e727873af5e3d72f9e62fffb
  | 3, 4 => 0x7df5c37eb97fffdbc8ffffe7999f2733fccf9965f9acb927fc097f81fe3d4fc3dff9a4ff812ff03fc7a9f87bff33ceef93ddfe67ccbbfcd65dc8a08ed552f5ebe280bfffffffffffffffffbbeffb5df000001b55495580000002bc
  | 3, 5 => 0x3cccd1399b667ddb6adfedffeaa8fd552fffffa81ffffed803f6807e01c2b03c20066daa83f554bfdffea07bfffe4f0e414145045f3cc5fa8725557fffff557ffffe00ff127fc097f81fe3d4fc3dff9c9555fffffd55fffff803fc
  | 3, 6 => 0xfffffc9556d54eefbfed20493fe04bfc0ff1ea7e1effce4aaafffffeaafffffc01fe410016400240009a228944100000000000005514057a86000002401200600000000324aaafffffeaafffffc01fe727d7e0aab6822f9ffafd43
  | 3, 7 => 0xf65047eaa97afffd405fffffeaa8fd552fffffa81ffffed80396807401c2b0302006000001b55495580000002bc1b0f18e1e3879a0c33a0069fffffffffffff55d7f50af3fffffffffffffffffffffff278720a0a2822f9e62fd43
  | 3, 8 => 0xedff475fe87feff3f0ffff6fbbba27336eef99655ffcbfffffffffffffeabafea15e5b007ed00fc03856078400cfffffc9556d54fffffffa866801a2403600e110141003391411c2821e197c5017fe5800001b55495580000002bc
  | 3, 9 => 0xdaaa800000aa800001ff00cd00104802401c22000200676fff3affe3ff5515e542b8edf5e75ebc7feff3ccffff6fbffa6fff6ffffb7f5ffffffffffffffffffffffea1fe7278739f0ebc3af9e62ffcf
  | 3, 10 => 0x1b05008000050a0c00a0001c9e1ce3c38f0cbe798bff2ffd55120001552ab002a0007ffffe4aab6aa7ffffffd430000036aa92ab000000057986624d8c4833066988653470cccbb1992660cd354ca689e6669bdddb77e659566bbe
  | 3, 11 => 0x7dffd37ffb7fffdbfaffffffffff92aadaa9fffffff50c0000000000001545015ea1f27873bf5ebd7af9e62ffffffffff9f5efd6aaebfa8511fffff92aadaa9fffffff50ffd551faaa5fffff503fffffffffffffffffd575fd42bc
  | 3, 12 => 0xfffffc9556d54fffffffa86000170002d0000001e000032ffc1b7f81fe3ddfc3dff9ffffff6ffb7fe7ffffffff3ff5547eaa97ffffd40fffffc8a08e1410f0cbe280bff2ffffff2555b553ffffffea1fe7e7b9fcfbf3efdf76ffef
  | 3, 13 => 0xfffffc9556d54fffffffa867999a27336ccf996559acbbfffff2555b553ffffffea1a0888121100cc0000019491beeefc9556c44fffffcd28504445908890000492a00000f33344e66d99f32cab3597000001b55495580000002bc
  | 3, 14 => 0xfffffffffffffaaebfa857893fe04bfc0ff1ea7e1effcffd551faaa5fffff503ffffe1999763324cc19a6a994d17dffd37ffb7fffdbfafffff7dddffffffddffffff9affb0c44b2001244009014ca00edffdfffffffdffffffbfff
  | 3, 15 => 0x1b0f18a1c3871a0c33a0049c9e5de3cb9f0cbe7babff2fffffffffffffeabafea15e3a7d69bffdbd7fedfd2ffffe4f0e71e1c7865f3cc5ff96799db273b7ccf996779acbbfffff2555b553ffffffea1ffaaa3f554bffffea07ffff
  | 4, 0 => 0xff5547eaa97ffffd40ffffe0155702aad0000057e0000000000000000000000000007faaa3f554bffffea07fffffffffdbddff77aaebfa845893ff74bfedff1ea7ffeffccf33344e66d99e228aa211600555c0aab4000015f80000
  | 4, 1 => 0x3cccd1399b667ccb2acd65c00000000000000000000003fd551faaa5fffff503ffff800001255015400000002b0e4faff1f5ef865f3ff5ff967999a27336ccf996559acb86c3c63878e1e6830ce801a00000000000002a8a02bd43
  | 4, 2 => 0x5514057a86daaa800000aa800001ff00fffd79ffaf5ffeaba32a15e00555c0aab4000015f80000e4f0e414145045f3cc5fa87ffffaffff6fffffff5ffffe4aaafffffeaaeabafc015e0000000000000000002bc03
  | 4, 3 => 0xaab81556800002bf00000daaa800000aa800001ff00c6c3c0387841e6830c2801a7ffffe4aab6aa7ffffffd433c44412889667cc900cd65dfffffffffffff55d7f50af393ebfdffffebd7cffd7fff9e66689ccdb33e659566b2e
  | 4, 4 => 0xffffffffffffffffffffffe0000000000000aa280af50f93c3fc787be197cf3d7fe5fffffffffffffffffffffffffddd7fbbb7ffaae2aa8579feaa8fd552fffffa81ffffcf33344e66d99e228aa21167ffffe4aab6aa7ffffffd43
  | 4, 5 => 0x49ff2a5fe4ff8f53f5f7fe786665d8cc9330669aa65344f3bb44f76d99f32eeb35971e66689ccdb33e659566b2e1b0f18c1e2878a0c33a0061feaa8fd552fffffa81ffffc00000daaa4aac00000015e3effe89eedbbbfedfd7ff6f
  | 4, 6 => 0x90500000005000000a00000155702aad0000057e0000002aae0555a00000afc00007ffffffffffffd575fd42bc4955024aa07f8f5140f7fe67b9ba27336cef99655dacb8000000000000000000000061999763324cc19a6a900d0
  | 4, 7 => 0x24220088000000012000000000000002208025107fffffffffffffffffffffff278738f0e3c32f9e62ffcbffffffbfdfff7ffffffffdfffffcffffafffffff9ffffdb55500000155000003fe01df666bfdddb77fffb566bfe
  | 4, 8 => 0xf6f0e7febd7affffcc5ffffffffffffffffffffffffffc00000182840a400000001a7ffffffffffffffffff6bfefffffffffffffffffffffffedf5ff3ebdf0dffffebff2ffffffe7d7bf5bfffffffe59e6669bdddb77e659566bbe
  | 4, 9 => 0xdbff07ffe97fbffff0f7fff7dddffffffddf55d7f10af3fffffffffffffffffea1fe7ffffffffffffffffffffffffffffffffffffffffffffffffe8fffd2ffffffe1ffffffff7dffefdffffffbbffffffffa36ff03fe7fff87fff3
  | 4, 10 => 0xedffe71f5c7d6ff3fcfff97ffffffffffffffffffffffc480062800e0040300c000200000000000000000000000ffffffffffffffffffa87f9fffffffffffffffffffffffffffffffffffffffffffffa4aa8000002a8000007bc03
  | 4, 11 => 0xa1801428000003300001c9f5cebff8f5dfe7f8bffefff7756e66dddfffdabffb7fffffffffffffffffffffff6d5540000055400000ff8076c01fb403f00e1581e100336ffefffffffeffffffdffffffffffffffffffffffffff
  | 4, 12 => 0xfffffffffffffffffffffffffffffffffffffffff50ff3ffd7925051553fff33fea180111402224000004a80000fffffffffffffffffffffffffffffffffffffffffffffe4802f6807e00c2b03c00067fffa24aa02aa7fff87fd43
  | 4, 13 => 0xfffffffffffffffffffffff7dddffffffddfddf7f9aefbffd79ffaf5ffffff33ffffa0888000000880000019401edffe41554554ff3fcffa87ffffffffffffffffffffffffffffffffffffffffffffffb7d7e4aab6827ffffafd43
  | 4, 14 => 0xffffffffffffffffffffffffdfdfffffffdffffffbffffffffffffffffffffffffffffffa3fff4bffffff87ffffffffffffffffffffffffffffffffdbfedff9ffffffffcffd551e2821f5bff503ffe5fffffffffffffffffffffff
  | 4, 15 => 0xffddd49112554fff6affa87fffe8fffd2ffffffe1fffff6ffefb7fdbfe3fffffdff9fffaf3cf0e3eb7ffe67ffcbffffffdffeffefffffffff7ffbbaff776fffdde55daefbfffff6f77fddfbbeffb5977ffffffffffffffffffffff
  | 5, 0 => 0x7ffffffffffffffffffffffdbffbfffffffbfffffa07f9ffffffffffffffffffffffffffffb7fdbff3ffffffff9fffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 91 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 91 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 645 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 645 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 645 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 645 then wireAt i else 0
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
  | 6 => 141
  | 7 => 845
  | 8 => 550
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x6cbff7ea6c9c42da6c71ce686bab9f0668c0ccc0668c08c564fe4508646706a06333b45e62ed7ce962a288d560726b075cb52d155ca5c0405b2875e95a6df30a5a69aca75258d31a4f75fb3b4f2c73cc4c8f0c164a8180af4892c9f4486797c74624709c457ae7c642bfa50e4211d07d41c11710417bd81940c4e22c37f16446378053da368cab0d35b7eedc3462974a30f33ee82fcb057b2e8298612ceb89012cab4d172c5aabf92ba07f7f28d42da226dfc6b12524581a23cb3b3b23022f101f198d261dee77121c1324611bf0b8ef19f772eb19dc344219da1b23175e1cf414e773ed13ee82851119b18410fb50760fcc42d30b7a9a2609b6c202033fbd94
  | 6, 1 => 0xd6c81b53d55433e0d14c40b3d01d4626cec92b14ce2c89c7cd21c2b5ccfc804ecc600834cc5b6996cc4a022fc8d88206c7160065c66b6c2fbee1cd56be8764b1be34ffefbdeaaff3bdbdd455bb97cbddbaaef098b9a3b10eb2a537b4b16bf22fb0ce5a43b05433b3aeed18b3a7f9c59ba7cda855a647fbd9a3ec7e5aa26647de9f395bfc9ee0cf6d9b4b5a9e9938f228974fc63b97226b7590b76cb38d995231893e3516893a0ed38918c46b890a74fc88311a1887bad805875e0c5e8583e3f9834807d080c817527a879e317a392a6879a5fa8e7989735e76b3c686741a191f7324aeaf71d095da71827a677050d2d26e95811f6dfb31fe6d4487bf6cf255a6
  | 6, 2 => 0xfcf167bbfaf919f3faa42cbef6ec31c1f28becc7f2220aaeef8b0171ef4782dfedd6c0a1e34c9d40e091dd9ee04287acdf24dd47
  | 7, 0 => 0x16fee69616db87d51656649f1581e15914fe3c5e14e235671399e5af1336bf78129de70a1288ee5b1281e01312468c3812373fbc12344f22120d0f3e11bef23910b7f35f10b3a9d90fa26a3a0f6354fd0f544ec70f3ad1d20ddfc2d80dcbec5d0d69f8b30cd142340ca67d530c56ccd00c51f0e90b106e100aa809520a6e173a0a52c2c80a4627ff0a448bfe0a27a3d70a04f8520998f6710975d7d209717e6809380fd408ff991c08f199e808d2564307778738072f7f9a06eb5efe0625404d060df97305adbcb6056a15c80562d82e04f27c6e04bc7839048b09aa0469870f03b66013033fbd94032be63502dd72760285c8da0195f83c014b17eb00ddacaa
  | 7, 1 => 0x28370b722822d25f27b7cc6d27b0a806279ef9052795f4ba27848d5326cf67d326bde4b626668a432616ccf425fbf88525ba81a2254d36b023f78d4323f4142323bd7fd6237cdf75231f235d231151c222ee679722e2f89f227c5c6322776461225356d522508b8921a2013421811b9d2133f628212b630320e55250203fc949202c095d1ff036351ec9a6f71ec5cdd51ebb6f221e9c7e4d1e4bb9171e164d8a1cf51ab41cbc460c1cadccc41bb5f8361b69c1021acd78dd1a64ce491a48c7521a4307a919f6988819d2bfb619765125196f8b13195f3bea195e111b195cd32619542f8a193520121931313f18780cfb1815c0da17c643f817bf34b4175808f0
  | 7, 2 => 0x3d49fa513c3132a73c1464d73b801cbc3b56b80b3a5f686b39b5888339a231d3393070e13926d0fb391d2efe391876fc38d6b086389862be36ee023836e9b4de36d2685b36b3e9813539ee0d3506e00b34f43fd5347febe233af252d336609f7335a973e330fd5ca32dee43232607e9c3254bfcc3224facd3202a67731cb1f32315e809330fdb59830f8a76830e893b330cc821c3065364c30166e862fce003c2f9746aa2f2ce4cc2e44bd4a2e2af0ab2e17c79a2dd7bb7d2dcabd7e2d82a3da2d3c4e342cdd6e902cb24ee02b6264c42b57d14a2ae907422a9d14172a5c92ff29ada222291bb89a29019fa528f77bf628ab0abf28a985ec285c4dd9283e1289
  | 7, 3 => 0x537e628e536a91e2533d8a49532dee8452a6a507529265b75246ebc55225c30b51f0fd5b51b27c0b51614c23510ba27b4f794c924f3dc68f4f24f7484e04f6154d6518eb4cafc42b4c9ddf6c4bef3d264bd606374ba432784b5a72b04af02cde4a476bf94a1511f049dd75b749d14abc4982a83a49767a6a4974c047494aa0a1492d725748eba98648d1af47485aadf0483e998a46ec3db946866525461b34f445805f4b455d472e452fd3f844f49c9a449cab7f44904b14444e344d43c02be14386572442e92740413e9ec74128b858406ff8b64062af31403b1c1940383abf3fe2f8b73f8e0aaf3f341a963e87bd2c3e492b2e3e06d4c33da1925e3d79f0be
  | 7, 4 => 0x643200246401096263e0daa363c03f3262ed7ce962ece91062ccf2c4626fbeda6220231a61c4ca0961b8fef361644d1661200dca6101f15c60ad96c65fd8f5d75fb203bb5ef28c9d5ee1b02f5ec9c80b5ea479365e7a70745e7a48b85e73693b5d9fa41b5d81b6995d725f225d2738d75d2251fb5c5f392f5c4423e25c19f3645c16ec3d5c09abb45bf685265beec3b25be0a0df5bc1c96e5bac8a5f5b72c7095b5bdba75b4549cd5a9e3d925a257fa259a76ea1595d752759489bb95852ae1558384a3757bbc0105795859a577cac465756bf3656b5173b5633a51755deb7e255cf1240555b6abc545d04a75432c21154096d6653f4d42853ba1c8253877f18
  | 7, 5 => 0x774daf8576d780d676cf6a3a7655c9c1764d160f75d669737516bf667514a64774d73a4a746f14e67461190d73fad5ba7378819a73631c9173348dae731dec5972f8aabc72d6cc9f72bce2ca72b66a127261ed7972562a0c722f1a6071f1dd7f7187a637709007b3705096567029b86d6f11c6f56ee49ddb6ed607c66e95cbdc6e6463096def1a866dc9ac696c99d2e26c8448876c67603c6c543ca86bfb4b7e6bdbbe3f6bc734426b7f01cc6b72a6146b2186926af397156a7398016a5d6d8d6a367b926a2f348068ca457668c73c9868bb60346889e073687ffb5a679e9220679d2e7c6770f19466ea559366dbb40166991e53655ad61764e7d4c5647e4f74
  | 7, 6 => 0x89a81592896d434e890a1709890870db88e82bac88bb8eed88895147881bae0987e6404787a8c8a68778908f86a9c1b586a6bff6868e905285d5181e85c5752985325e86846c584a846045eb84408b868429fe2383fc51d983fc4f4283e2b03383b60a8a83b5fb2483b3d10982c7909582bdd06b82af60f1829bc4ac8159c9f081123de180761e00804fcc118031dae5800163fe7fefb15a7f7740317f16c98d7f0181c57e5022147e36f1407e1a41d17d573e807ce0a9cc7c35fc257bfd909a7b7562417b4e07a07b3c6fc47b2cdee67af6e92c7abdbb327a94adbc7a71e2597823d80b78005bb377fcaf7477ed71b47780c70b775bb9297756b3d07752afe9
  | 7, 7 => 0x9f0120089ee8402f9edafe179e57715f9dede79d9d693aad9d2c109c9d1ccf2c9c6c5b109c5871cf9c542b6c9b8cf9d09b53d81d9b0f5f309a9a9c9d9a5a1d339a53094c9a3a2cdd9a1f044198f6b6c898e705cf98d142879876011e97acbdb19757991a97457b0a96dbb83896cc2a19969f2afe9661c83b93e0da4193b70d169394e275937bc7e493646bf09334d6a1928f3749918535209172b72491607a00914b90ad9113a2ba90f27a0090274c788ff1716e8feaa4688fcf258e8e70a8f48e51afca8e446f9c8df2c8258deb1aab8da15e9c8d6196138d44168d8d31ab898cc75b0d8befe1b18bd8affb8b7232308b41cc588b05909f8b00c48f8a6c67b3
  | 7, 8 => 0xb12b8a76b07fffe4b03607c1afb0dd90af473628af2f0684aefc269baedcd46baedc33f9ae42d19aada54cd5ad87244facf5c393ac52b293ac013418abb90372aaab4b85aa66fef0a9c19100a9430d46a94040b6a8dc3fafa8b0567ea8994e10a89574a1a86871caa84c7657a7d3d57ba7776998a76ef207a6eb05f3a67bea5ba5efbd1fa5b70c88a5a8c2cda53e5d47a5285e4ba51e3323a5131d6fa50d1fa2a4f402a5a4d55030a48c7509a454e127a3d65963a3cd5518a30438a1a2b7fc6fa28cf627a243637da20951b7a1e27e3aa1b94fa8a1af4b50a13bc272a13221a4a11191f4a0d8e4b1a0b572eaa04373e3a0349ecaa02e964ca00816c69fd08e85
  | 7, 9 => 0xc57678aac4a1cf13c4a11116c490a242c45af3f8c412c2bac3cfae4fc3487105c33e8f23c25b691bc219e298c1e6d52bc1d83ae8c1bd966dc1816788c16ce0f6c11c134cc07bc497c03691f8bfee87bcbfa191c4bf9eb5febebb03bdbeb18fb5be28080dbdbe8c31bdb64b1ebd8f8998bd5c6637bd0f724abc150371bbf8801ebb907953baaa81e8ba9b07fdba48ed3eb9b383c1b9b1511cb966b376b8326cf4b7ae08a2b7a1f54db7a087e6b76678ceb7599c14b71603e4b6b87180b5f12616b5ece8e1b5c738d6b5ae0107b567d13fb55e57c8b44b4698b3a760c3b398956eb2de4f3db2d915e7b2b65ccfb2ab3aa7b21bc137b21132e4b1935d20b17be717
  | 7, 10 => 0xdb126aabda208f12d9b7986dd9541a87d633f60ad63069a2d5c22955d582a74bd4f9c91cd4c3fe82d4a27a0dd466244cd39c51fed39c43abd321735fd2a1eb78d271b2e9d2239776d1d9204fd1b7081dd1adceddd13c0debd02833bad0070b00cffe75a4cfc159bbcfb91ec9cfa4cb5dcf83d0f6cf1008b0cee80324ce860bb7ce4fd9a5ce428ef9ce143b7dcdd1fc9ccd88a925cd6bcaf0cd679067cd0b20feccf611f9ccbd058bcc5b6996cc312688cbc0b069cba16045cb1b72d4cb10e67ecb034330caf4f3c1caaacbaaca5cb037ca299d24ca1b98ddc952a32ec8f9ad78c871f6cbc7f433a2c7d6cdfec6ccbd27c627700cc61e73d1c5ce7ccec57f804c
  | 7, 11 => 0xe9d6bf0ce97b99cce96612c8e9608915e8b7d65ee8327a9ee7ff7344e7ce666ee7ab016fe75ca57ce735b29ae6d02b6de6bc9ed9e69350a7e668c321e6264571e619fd63e5cf861ae5cd9ef2e4cb9d88e43165f4e3d9d697e32ee5ede2e37376e2e25028e2a5312be25f5db5e2134819e1a18727e19c86b9e13c4d92e13c0a65e123dac1e11b01c6e0df838de0cb4e32e02ea024e01c9ac7e0183b01dfdf8bdfdfcc4edcdf7e4a35df6a9961df55726ddf358e02dedfcd84de8b973fde8292f4de7f64e2de635fcdde2ff72ede2863bfdda7b50cdd8c6fafdd34b4b2dd1950dedc3ecb7bdc2f9540dc1e7956dbef145fdbb46fdbdb80ec10db640746db322c43
  | 7, 12 => 0xfc16a82bfbec77adfbb3eaeffbae2ffffb7b65c8fb48ea22fad9257cfaa06856fa51a22ffa01c57bf9ff19d6f9d7a988f926833ff905cab7f8bf6ecff8b0cc1bf8a2bf48f7cb9982f7c38884f6b2e08bf6a942b7f685e5c2f6819ca5f65f197bf55246cef4abbd70f4a87c20f494a606f4737d4cf4668ef8f425906ef3d87f7ff3cf99bdf35e7998f350e6d7f29d48ebf25cf699f2426102f23eb278f180fe26f1710cb0f10d2761f0af8180f0a226bdf01e2c64f01d0f1bf00a7f76effca145eefdf988eee682d4ee667abeed36b700ecfb6a2aecd489f7ecad6d1cec3446d8ebcdba36eb7388ebeb5b6847ead661aceab87239ea86bbdde9fc7404e9e44460
  | 7, 13 => 0xffed5e5cffdf9f6affd52eb8ffa51c9eff27f417fe2600bafdd7a6affdb3b671fd9c6aa0fd3b8b21fcef2995fcb365c7fc38c45c
  | 8, 0 => 0x1dedaf2f1cca14431c4f9d401b5837d81b23c1681aea0a4d1acd78dd19cec221191da0511795e897165c071915d59321158378621526407d13d5d67113a0aeff13753dcd13741cbf12859ef0120700081203cd3d11f56dd8113370610fc3b1df0f597a970f3fa5900f3ad1d20f0eb80d0e5a47ce0e1ba54d0e0815b50dcb36fc0d82bce40c773f860c0d30c80bfe0a830a944c7d0a7c280e0a39349c09d68ccf09b19a3508f35af2089092cb0833f08107db97c807c4f17b069910f8068a0226060e483705dedabf053879fc04d926380455b2390449746d03b7b65302364b0c0225911702211b0c01dbcf08011ae94c00e490f200e34df100ddf2a3000825aa
  | 8, 1 => 0x3bec44403b7a38d33b26574a3a9b4ae03a93fdb63a5d6d8d3a4adc8f39b9f00639b58883393070e138e13390386f3fd6378e462f375cae6737599ab236b8da2f3674907336650291360eea8235758c3a353ad8eb343d60ba330fd5ca32f7a6263281b02f3242a89b31e4c1ee31cd2cc230290db42efa42272ed6cecf2eaf12402eada9342e4d59812dc2dfc42dbc729b2d85324f2d4e2c012d0125432c76797b2b745f432b6edaf12a709c152a2e847a29c14690299e18fb298a64c92946da2728c93b4a281f543527b71d742795f4ba2788a41f26404a90254a64ef24ebbc022417f12f2406283b237cdf752337f35b22a83ace227957f7209f67771f521a9e
  | 8, 2 => 0x586cdc5d5843cc1457071c3856f6dacc56e8bb2356cab36255ca6f1f548865cf547a381d53af9a6d53a138d5536d36bc5288adbf51e8ca485169f3c25146eedb50a4bc874f47666b4ddd2f934d654bd94d1f0d0a4d0926484b8bd0864afeb504490f85aa48729a87475dbbe84732c7a14719203d46710d20455186bb44fac76444bce07c4328eb0143007ac4429afbc4426ce242423154884223348341bedf3841a5e61041579f7d4127055141082a1640fbaa5140656172404f1c0b404bf1993ff68f7c3f3c68383f236fb03f2081f13ef803273ebff62d3e95daab3e050c1e3dd5d1c13d79f0be3d5b38783d4653de3cecc7523cd658e83cc3a4413c5a8742
  | 8, 3 => 0x716e180b712eded37124643070c409cc709f29e0701cc08b6ff842d26fe334a96fdeeb236fc605806fc23a426dbc6b376db13d6a6d9049156c7230226be59fe46ba28d866af34b896aa615616a865dcd69b050426992b6f7696c7d4d68cac957687be4eb686b79bd6820446d67fd978d670c27f96673a3f365b7cff0658d4dec653f837665141a55650d018564fe0ced649c97a1640b0b2163e0daa3638c7ff9632cf89862e4a82462df2e22615fcb716123ef47611f4c9560e2837260b4fdac5f0070025ecd2f0b5e7a48b85d9313835d2251fb5c84385a5c4f4d0e5c2d31435c19f3645b642e405b4549cd5b03cc9f5ad971495a07587a5a04d7e25985c237
  | 8, 4 => 0x8ebfc4d98e6174548dbb17a38d6ad0bf8d6196138cf5db518c564a1f8bfe1f158a80765f8a4c21108a1e349e89e55ab888d6de548870e3ea87d44ae6878bfb7786ca8c49866a8faf85e9baae85096e75847d64f584515c6282fcaaae82bdd06b81c436db80f867438033a9f3800163fe7fd0a08c7f3218677eb1fcf27e6dab6a7e1a41d17df89e587d7af2fe7cd1c3137c5cd0ed7c5b23ec7c5139427c35fc257ba151157b9511f57b71e4607b34b1e67b0689127a7d51517a73dcc57a71e259789c2ad678684b4e76f5200b769239d8767fbeac75835276757c98e975799391755088bc75001a6b749a9120744b2fc673f5bfea722f1a6071ed8a3971d9b716
  | 8, 5 => 0xb5f3d32ab54ee1f2b398956eb2f317fab1c03c6dafb0ccd5aec60e88ae42d19aade1302bad2b887facd12ef0ac905a35ac03c689ab80dad7ab31a285aaa5def9aa913bfaaa8f5ebaaa179779a9dcb0daa9167427a87d0737a854886da8249728a7d86a90a7d6ccb2a7b45779a787170ba624e046a503ab16a4b1058ea4219285a3bc95ada31aba40a2801d8da250b03aa1f93924a11191f49f665d639ea809f79e6b37349e2ebeaa9d99e6009c2db84899e605dd9980045f988a940b975a855b96f806e596d0746a9676bde995a5e4029501a08594ba15be9422854893ed392e93bc194992e0a5cc92b76c1d9222e770920cf37f9193bfe890bdf7528fac9e2b
  | 8, 6 => 0xcdaa8891cd2c68a3cd221a8ccd12eb77cd087d4bccf611f9ccc2315bccaea0ebcc48fdc4cbf8a2e1cbc2a3a1cb644391cb56f0a8cb4cccc0caea6e3dcacc134fca61dc07ca247a61c88e04d1c8200e9bc7b2b977c7a1eb60c749d4ecc6961c3bc665ab70c65c11b6c5d12534c57106b6c56e85b2c541960cc4fea445c401c7bcc3fbbc62c3c94e1ec37a77fbc32161ebc2f82f95c28895cfc2838668c25b793ec1c961a3c1a17268c0b1d38bbffa6377bf932072bf604b5fbf203be4bf043721beaa9bedbe46a967be28080dbe137c31bcb2b5c1bca839f7bc493651bbec2fc5bbe65413ba9b07fdba84f501b8d96746b8acea46b893fc46b873dd03b64c94f2
  | 8, 7 => 0xf0ca0198f0787967efced22eee7ae469eda38237ed4cb68ced407379eb2abf7bea52f08fe9b0e5b2e857eb01e79942e3e7919837e7484ecae682d354e5e6e061e5b9d19ce4f1973be42de242e3693597e2b31bb3e2a438f4e2699555e1daa23be1693461e11b01c6e052c65fe0183b01df752a01dec9a6b6ddcd7784dd82e64bdd4e61d9dcae7700db22e5a3da3e4308d9ce1a0cd98aad38d8a178c2d85ec19bd72c1efbd7202886d70629ebd6d9413cd5a17579d58cc4afd5785759d56e1b5dd4faffb6d4a765cad4a43cbbd33ae6d7d3360f72d2ef6187d2e7ae7fd2cc32a8d292fa8ed2239776d20732cdd170931fd12c9509d0a58c92d0a04b2ccf2bfc21
  | 8, 8 => 0xff4ee851ff1600c5fe2600bafdcbb131fdae81a5fbb07c3ffb7f6cb6fb7dff07fb692170fb443382faea3f8cfad91c3efa8ae9a3fa15893bf98822def83aaf27f7cc7253f7c38884f7984b9cf6b1a46cf649ea54f50052a3f4ea3e47f4d53b27f4985f28f42190f3f4063ffcf3f7ad9df3e99500f3b5d1abf3481209f2d2750bf29d48ebf2721ab8f1c13b9ff110d2ecf0ec9208f0cb414a
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faaa179779a31aba409222e7707b9511f5586cdc5d3f2081f1343d60ba15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x420144010d2108008042100304842004a1a84048410080200421000004010442128400d41508090803100354842004290840016210800a86a10145094202421a8400802108093020901600842008a1a84040021040108011002108020242100400d425080908071000010c101422004000020040c344210021012200
  | 1 => 0x10020000200408000a081000161020012820400500408002a081260152000008220400350400000108100002100001a8204000000040042081000161000001c2000002840000000020000e10200014204000484000000001800061000000c20400000008008a081000000004202a400844108022a4210020084200
  | 2 => 0x54402300a900160152000008020000300408008008000012102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1020902220010d1a4078e1a30102162848610203820c042840608080
  | 6, 1 => 0x1448c90303410f1a5c0800e5820d2410a94041c18b084c20d0a08486
  | 6, 2 => 0xa087801420a8a2a1078d04589810e742821a70d8b023c404342c182
  | 6, 3 => 0x46346804408421407c9081010101140010b18344850808f070408586
  | 6, 4 => 0x121e2068d041030d1234103
  | 7, 0 => 0x12bd72414b54ac54901294cad41854994a948914244e285264c292a4
  | 7, 1 => 0x14a5cb814294b714cc537589192e5291b326a91a2952a57b352c98b0
  | 7, 2 => 0x48f590a64916ad789d6ad509851776c812948294b262a14a46499d2d
  | 7, 3 => 0x490133f669182468c933d56a092948999324ea1bac62f81244cdd229
  | 7, 4 => 0x5a999404cad32d76d14a95a092a64ca533054c97324cb422a52b1f24
  | 7, 5 => 0x64a53bc5b052294891b246e096a406a54ad6abd58d529132614a522d
  | 7, 6 => 0x5ac183264ec10d52c548a48996a64c994c064c14c176292261a99524
  | 7, 7 => 0x7aca0b21ec988a14983394cbd4b252b050264cd58a04959295021e32
  | 7, 8 => 0x769c5396ef20a95c9993364a54b110b45344cc9b3e5ab532962914a6
  | 7, 9 => 0x52e520a14ed22614b148178a56a964b59297cc920214a45244cc9ea4
  | 7, 10 => 0x56a948a7a217a652a592614d533214cdb8504912a9529852650a5aa9
  | 7, 11 => 0x68296b652a5f3f04b54a9529532948999bd4cc920a0ec948a6cf9bb7
  | 7, 12 => 0x650162648a54264c294a45aa53394aad22e5a293a466299296cb59a4
  | 7, 13 => 0x48b452968c93b250a400a5cb98a65ea52267905bad50995b44cd132b
  | 7, 14 => 0x14c94b2522992414f18025ca59a964b1fa95e9192d5c9932d48a9924
  | 7, 15 => 0x80918a9569133160dd832142150a5a91ca51109aa452a533b52fd4a9
  | 7, 16 => 0x58c0fb262dd4b148c94a96705b29602948a48edaa9489920a4e294b6
  | 7, 17 => 0x530d42e83054a9569933180a93025291da61ab54a97e2932648c852d
  | 7, 18 => 0x6ea450a52b56a96aad23249014af5a992c16e9922654cdca614b92b5
  | 7, 19 => 0x60f203b5c914b24ea532d04c52294cd122d6c914bf48c92321690529
  | 7, 20 => 0x26995ad5299e3648f850d4829b266cddb3d5aa54ac5acd8325b019a9
  | 7, 21 => 0x48c1b2d4ec97a5489153664219246c9992964d93a849116a952a52b2
  | 7, 22 => 0x5e994a980f133b48c948264a59bf10914b178f852d489922c5aa1229
  | 7, 23 => 0x7229b2914a58b280be2a4049592964a452852f022952c812950ed22f
  | 7, 24 => 0x48299a67ca54b3642972d48fd93d52a56ad82c592464b522d4cbdfbf
  | 7, 25 => 0x66c948a52906c05a354a964a568d48a53295ad94ad5cdd74054b5b04
  | 7, 26 => 0x2a60a92294ca53325a918ad
  | 8, 0 => 0x52c13404cc9aa95a9132652917ae48a522664994a648999404891429
  | 8, 1 => 0x5291829529133264994a4489993648f194152993247e9922f82dd4a6
  | 8, 2 => 0x48913244ca533d14c95365ec922964913244cc552462a132652a55c1
  | 8, 3 => 0x6ea5b3750a533e4891aa44c91eb548f122448992247e999245299f29
  | 8, 4 => 0x48994b264999b24cc932452297a652c9326489948a48914a64c99ba4
  | 8, 5 => 0x48b132948c92245cc92324ec94af4cad23256a54367ea94a64e994a9
  | 8, 6 => 0x48cde248c9922968f122d72bd22454c52244c9922648a133214fd326
  | 8, 7 => 0x6ac99244c9152948994a45aa593264c922962a573248a52295c914b4
  | 8, 8 => 0x48913307699aa6649192c48994a478ca0264c914a76e993264c914b6
  | 8, 9 => 0x649132648c923264c94a664a55a6489932948905267eb1ba454c1326
  | 8, 10 => 0x649133d4e914a65291e2680914b34c9122648994a666995a482cda41
  | 8, 11 => 0x52c932448b52266c914a95cd932964c932c64f1834489162914a5f27
  | 8, 12 => 0x48a5929649923260bd9294c9922948a122414914b2502992648914a4
  | 8, 13 => 0x14912264c91fa9669922464d14a47eca0264cf992480914a44cf532f
  | 8, 14 => 0x4c9d5a8489122666a52244c914c048c60a4489192648992324cc94ae
  | 8, 15 => 0x4cd94a652b133748c92a44ed53265cc123154916344c9952648c930a
  | 8, 16 => 0x609122464993264ca60a662b9f2664914be4891ea44cd13247a91329
  | 8, 17 => 0x13294c995a6
  | 9, 0 => 0x264c9922648912244c99224
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 576 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))))))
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
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2075 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 2064 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2075 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 z7_1088)) (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 z7_1152))) (range_split (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 z7_1216)) (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 z7_1280)))) (range_split (range_split (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 z7_1344)) (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 z7_1408))) (range_split (range_split (range_split z7_1424 z7_1440) (range_split z7_1456 z7_1472)) (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 z7_1536))))) (range_split (range_split (range_split (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 z7_1600)) (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 z7_1664))) (range_split (range_split (range_split z7_1680 z7_1696) (range_split z7_1712 z7_1728)) (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 z7_1792)))) (range_split (range_split (range_split (range_split z7_1808 z7_1824) (range_split z7_1840 z7_1856)) (range_split (range_split z7_1872 z7_1888) (range_split z7_1904 z7_1920))) (range_split (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 z7_1984)) (range_split (range_split z7_2000 z7_2016) (range_split z7_2032 (range_split z7_2048 z7_2064))))))))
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
private theorem z8_928 : ∀ i, 928 ≤ i → i < 943 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 928 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 943 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448))))) (range_split (range_split (range_split (range_split z8_464 (range_split z8_480 z8_496)) (range_split (range_split z8_512 z8_528) (range_split z8_544 z8_560))) (range_split (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624)) (range_split (range_split z8_640 z8_656) (range_split z8_672 z8_688)))) (range_split (range_split (range_split z8_704 (range_split z8_720 z8_736)) (range_split (range_split z8_752 z8_768) (range_split z8_784 z8_800))) (range_split (range_split (range_split z8_816 z8_832) (range_split z8_848 z8_864)) (range_split (range_split z8_880 z8_896) (range_split z8_912 z8_928))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 51 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 51 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282204739032886719182752196467884032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 6]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [11, 4]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [16, 14]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113704__k11_aux

theorem PEqualNP.Outside.V_meta_113704__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282204739032886719182752196467884032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282204739032886719182752196467884032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113704__k11_aux.upper, PEqualNP.Outside.V_meta_113704__k11_aux.lower⟩
