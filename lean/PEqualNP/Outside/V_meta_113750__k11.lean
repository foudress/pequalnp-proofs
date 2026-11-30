import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113750__k11_aux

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

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0xfcfc8080fcfc80800000000000000000fcfc8080fcfc80800000000000000000
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffcc00cccc0000cc00cc0000000000ffffcc00cccc0000cc00cc0000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffa0a0f0f000000000000000000000ffffa0a0f0f000000000000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff000f0f00000f000f00000000000fffff000f0f00000f000f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfca0fca080808080fc00fc0000000000fca0fca080808080fc00fc0000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffa0a0fcfc80800000000000000000ffffa0a0fcfc80800000000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffff0a0f0f00000f000f00000000000fffff0a0f0f00000f000f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffc00fcfc0000fc00fc0000000000fffffc00fcfc0000fc00fc0000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffca0fcfc8080fc00fc0000000000fffffca0fcfc8080fc00fc0000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_87
def pairsG : List (Nat × Nat) := [(7, 71), (18, 82), (19, 83), (20, 84), (21, 85), (22, 86), (23, 87), (66, 82), (67, 71), (67, 83), (68, 84), (69, 71), (69, 85), (70, 71), (70, 86), (80, 82), (80, 84), (81, 83), (81, 85)]
def r1sG : List Nat := [7, 18, 19, 20, 21, 22, 23, 66, 67, 67, 68, 69, 69, 70, 70, 80, 80, 81, 81]
def r2sG : List Nat := [71, 82, 83, 84, 85, 86, 87, 82, 71, 83, 84, 71, 85, 71, 86, 82, 84, 83, 85]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [89349366961234, 89357923340884]
def xsM : List Nat := roots_87.map (· &&& dom_87)
def goalM : Nat := goal_87 &&& dom_87
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa038f174
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff0000f000f00000000000f000f0cc00cc0000000000cc00ccaa00aa0000000000aa00aaff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 88 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_87 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_87 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_87 == dom_87) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_87 goalM u ys) : RunD dom_87 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_87 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_87 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_87 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_87 roots_87 goal_87 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_87 goal_87 := by
    have h0 : isConstB dom_87 goal_87 = false := by decide +kernel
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

end S_87

theorem low_87 : Lower dom_87 roots_87 goal_87 6 := S_87.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(10, 42), (18, 82), (26, 58), (26, 90), (34, 42), (40, 42), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (66, 82), (74, 90), (74, 106), (80, 82), (80, 112), (88, 90), (88, 120), (96, 112), (98, 106), (98, 114), (104, 106), (104, 120)]
def r1sG : List Nat := [10, 18, 26, 26, 34, 40, 48, 50, 50, 56, 56, 66, 74, 74, 80, 80, 88, 88, 96, 98, 98, 104, 104]
def r2sG : List Nat := [42, 82, 58, 90, 42, 42, 112, 58, 114, 58, 120, 82, 90, 106, 82, 112, 90, 120, 112, 106, 114, 106, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [96869639268946, 96972213201520, 61685804061226]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6b5483e2
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28280000282800002828000028280005050505050505050000000000000000a0a0a0a000000000a0a0a0a0000000140014001400140014001400140014020202020202020202020202020202025050000050500000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3a8c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e3e77ff800f80fe18cd8b4c1ccf83c000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2befe77ffd4afd4febacdaf5cbddfd7dd4a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

def isoMv_117 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_iso isoMv_117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87

def isoMv_124 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122

namespace S_111
def pairsG : List (Nat × Nat) := [(7, 71), (10, 42), (11, 43), (12, 44), (13, 45), (14, 46), (15, 47), (15, 79), (34, 42), (35, 43), (36, 44), (37, 45), (37, 101), (38, 46), (39, 47), (39, 103), (40, 42), (40, 44), (41, 43), (41, 45), (67, 71), (69, 71), (69, 101), (70, 71), (74, 106), (75, 79), (75, 107), (76, 108), (77, 79), (77, 109), (78, 79), (78, 110), (97, 101), (98, 106), (99, 103), (99, 107), (100, 101), (100, 108), (102, 103), (102, 110), (104, 106), (104, 108), (105, 107), (105, 109)]
def r1sG : List Nat := [7, 10, 11, 12, 13, 14, 15, 15, 34, 35, 36, 37, 37, 38, 39, 39, 40, 40, 41, 41, 67, 69, 69, 70, 74, 75, 75, 76, 77, 77, 78, 78, 97, 98, 99, 99, 100, 100, 102, 102, 104, 104, 105, 105]
def r2sG : List Nat := [71, 42, 43, 44, 45, 46, 47, 79, 42, 43, 44, 45, 101, 46, 47, 103, 42, 44, 43, 45, 71, 71, 101, 71, 106, 79, 107, 108, 79, 109, 79, 110, 101, 106, 103, 107, 101, 108, 103, 110, 106, 108, 107, 109]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [115514441935914, 115617890249260]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x11726744
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000ffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x234756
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
  | 0, 0 => 0xc0d367cdad5ffffff00000fff000fff00f00ff0f00fe0f0f8e0fcf90cec790e3e7c0d36700000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc5d76fcdad5ffffff09081fffad4fff7efaaff0f6ffeaf5fafafcf95ced7b5e3e7c5d76f09081
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)]]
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

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc00cc00cc00cc00cc, 69, 71)] (by decide +kernel) (by decide +kernel) low_117

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (20, 84), (21, 85), (28, 60), (28, 92), (29, 61), (29, 93), (36, 44), (37, 45), (37, 101), (40, 44), (41, 45), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (68, 84), (69, 85), (69, 101), (76, 92), (76, 108), (77, 93), (77, 109), (80, 84), (80, 112), (81, 85), (81, 113), (88, 92), (88, 120), (89, 93), (89, 121), (96, 112), (97, 101), (97, 113), (100, 101), (100, 108), (100, 116), (104, 108), (104, 120), (105, 109), (105, 121)]
def r1sG : List Nat := [12, 13, 20, 21, 28, 28, 29, 29, 36, 37, 37, 40, 41, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 68, 69, 69, 76, 76, 77, 77, 80, 80, 81, 81, 88, 88, 89, 89, 96, 97, 97, 100, 100, 100, 104, 104, 105, 105]
def r2sG : List Nat := [44, 45, 84, 85, 60, 92, 61, 93, 44, 45, 101, 44, 45, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 84, 85, 101, 92, 108, 93, 109, 84, 112, 85, 113, 92, 120, 93, 121, 112, 101, 113, 101, 108, 116, 108, 120, 109, 121]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [98189015609428, 62798217894956, 84890520661093, 115832270367856, 61694410839340]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb402c0c8
  | 6, 0 => 0xd61221bdbcaf0a72ab927ca773bf584e5d899d49159f1e9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888888888888b3332222333322223333222233332222cccccccccccccccc00000000000000033333333000000003333333300000000cccc0000cccc0000cccc0000cccc00033003300330033003300330033003300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33332222333322220000000000000000
  | 0, 1 => 0x3333000033330000333300003333cccc0000cccc0000000000000000000000000000000000033333333333333330c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0303030000000003030303000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4217c56042175b60a432176043279564321875704632156
  | 7, 0, 0 => 0x4321756
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 32
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc1b3336656cac1bff37ff6feffffff800000ffc0007fff00003fc07fe0fcf03c3c7818f30e003f8787ffc1bff3000000
  | 0, 1 => 0xffc03f801f03003fc00000000000007ffffff1ffc07878000e0000078700
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc3b3336656caebfff7fff6feffffffd564acffeaaa7fff53a97fd5ffe0fcf43c3c7a9bf35e957faf9fffebfff7d564ac
  | 0, 1 => 0x56802a001f03a97fd5d560ac0000002a9b53a16a805060005e802a2f9f53
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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
  | 5 => 1
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x43bd525e
  | 6, 0 => 0xd89473b4c3e03a50aa938d878b6345505c549113328aca9e20e0c8c4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x190100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1a69
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444444444444444444444, 40, 42)] (by decide +kernel) (by decide +kernel) low_124

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 71), (10, 42), (11, 43), (12, 44), (13, 45), (14, 46), (15, 47), (15, 79), (18, 82), (19, 83), (20, 84), (21, 85), (22, 86), (23, 87), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 42), (35, 43), (36, 44), (37, 45), (37, 101), (38, 46), (39, 47), (39, 103), (40, 42), (40, 44), (41, 43), (41, 45), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (66, 82), (67, 71), (67, 83), (68, 84), (69, 71), (69, 85), (69, 101), (70, 71), (70, 86), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (78, 79), (78, 94), (78, 110), (80, 82), (80, 84), (80, 112), (81, 83), (81, 85), (81, 113), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 112), (97, 101), (97, 113), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (100, 101), (100, 108), (100, 116), (102, 103), (102, 110), (102, 118), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121)]
def r1sG : List Nat := [7, 10, 11, 12, 13, 14, 15, 15, 18, 19, 20, 21, 22, 23, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 36, 37, 37, 38, 39, 39, 40, 40, 41, 41, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 57, 57, 57, 66, 67, 67, 68, 69, 69, 69, 70, 70, 74, 74, 75, 75, 75, 76, 76, 77, 77, 77, 78, 78, 78, 80, 80, 80, 81, 81, 81, 88, 88, 88, 89, 89, 89, 96, 97, 97, 98, 98, 99, 99, 99, 100, 100, 100, 102, 102, 102, 104, 104, 104, 105, 105, 105]
def r2sG : List Nat := [71, 42, 43, 44, 45, 46, 47, 79, 82, 83, 84, 85, 86, 87, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 42, 43, 44, 45, 101, 46, 47, 103, 42, 44, 43, 45, 112, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 58, 60, 120, 59, 61, 121, 82, 71, 83, 84, 71, 85, 101, 71, 86, 90, 106, 79, 91, 107, 92, 108, 79, 93, 109, 79, 94, 110, 82, 84, 112, 83, 85, 113, 90, 92, 120, 91, 93, 121, 112, 101, 113, 106, 114, 103, 107, 115, 101, 108, 116, 103, 110, 118, 106, 108, 120, 107, 109, 121]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [98179953939538, 62910053558828, 98093283551856, 61702797208874, 109235201725552, 96886835981138, 98189016312916, 84898874862181, 97990642510933, 89486907812464, 84986016584263, 98192838841426, 61806244997932, 98188510319188, 109235672197714, 114685513248042, 89486940658770, 84908709008428, 62910053959468, 84796502977095, 96989476236144, 98180426377812, 98179953939568, 109089036653680, 62909682504746, 61702798657322, 98084693617264, 98093283552368, 60711030318378]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 228
  | 7 => 1207
  | 8 => 771
  | 9 => 55
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc0c636a5
  | 5, 0 => 0xf00775abd86ef720c54ae47f653f013d3bce1f8818d7d04b
  | 6, 0 => 0x40d42c363f50df383c6422ce3c1d33f03b85ec9038ef66443701c3713551b0fe34dac2733428e39d33f6a3d83391edd7311e6e9a30d6b87e304cfc812f4399db2eeb65fc2d266f0c2c2635ea2b0f807c2a36ace929473fab2927534328b482ba284bacc623ac06d3239678af2382cb8b233b5fa920fb49d2209f8b411ee0ee531d992a8c1cd9d73d1b02fa7519e53dbf19b9fb2b1993acff17e4f428176b98dc15fbdfd914820ea51464375711ae9f9911402ec80f4255c90f1f2dc00f1a39050e08a2bd0d5b87730c5bef740c0185930b6d376a0b3ffe5f0ad7278f0a7ef3b00a54f5ba0a29735c0941ab60087f6c1e074053eb06fa4a6e0478d71c03493880
  | 6, 1 => 0x8cf978fa8cdb9e198c1bdd998bda503b8b72df238865cc26874f412384b558c683b950347fff0c837dfdc71c7da5933d7d4131497d35ad147cc5a4227b8065917ac6bd9d7a8a871579f5db2078d3608f78cacdd374f4312e735478b67328d775727356a6718d2f6071882c8370936c6c6fb577136f695ff26d50e5576c342e1c6b9505566acffcfb69b4782f68fed83363f959da63b0975262e2ced760207f935fdf7c5b5fa57bb95e0cd01e5bab3b2c5b3a9402591270ca586ed32e57fbd8a157d7ae79555deb835393e09e5192e15850a969a74f3847284ebc65294db3b1f74cb6246d4a219f00483bc90947b12b48473c6783454981f3450bfd8d41f6a6c7
  | 6, 2 => 0xd4f1d992d4813268d46fbfd8d46d1391d469be56d3eb1226d37390a6d12d4ba0cdbe9439cdad8ca9cbc55f27ca024060c94aa189c7e62fc6c730a21bc6c1a9f3c60a40d2c50315ecc49bd631c3f35242c2e8680dc22b1171c20b2509c1855e8dbe2e998dbc7a19bdbb884394b96108cfb8b6a54fb5fcfb75b5a4c796b56fa47ab528f8a2b517805bb2777ec5b21dcc14b1c59835aedfb19fae5895bdad2ea661abf4744aa9b096d1a7fe0acba7b4ab6ca66d0d72a4987dffa378d4749f5106079ea0e8da9d6721199c6ddf389b4511d7997bfcfb9849dac396dfc8f293c62ace92d1ce6f92c7f32791afb482916901ee903a86078ffb0cfa8e0b0c798dc05ec2
  | 6, 3 => 0xfed3f6a6fe95b867fdfbf72cfc3258c9fbd3e309f9e42161f91ef80cf7d3bbd0f7246ff1f60309aef5a878f5f5273ab3f4731587f33c7986f2f67e75f219fef5f152a4f4f05f27dcee73d8c5ea905769ea76b31ee98d3b6de8f7eba8e7cf687be7577508e71b3abde704dad0e69783bde599f633e4d53914e426ba26e1e2ebd7df4548b4d7eea5b3d71ff967d6096e64
  | 7, 0 => 0xd3721ed0cde70a10c902a490c8ce0f50c703de10c6102920c18f2de0bfe21200bfa5d7b0bda75390ba235490b74babf0b66c6c60b37ca880b1365b80aec1de60abe48610a7fb23b0a6e173a0a4627ff0a3ba75e0a3ab76a0a35e04f0a15f3e7092e377c08ff05a5089a90f10891d3ec0814510007b3f6a507a3a9d60752c67506eb86ba067fba650653f5a3064302cb05fab79005f4b6be05d54973059c0ea30587632c0538722e04c274a2045ad5920453a7160439375004116ed603ffb21a03bd6f57039fdf8703688d6502e9ed8102d6b59702af43b60268c7ad02225ac90218019b010daddf0104f32e00e3454100bd3370005a07ef002483ea0009e06e
  | 7, 1 => 0x1b7772ba1b4450571ac91fd31abab8251a8af6b41a7a907b1a303e9419fed26a19c15bb219b9fb2b198a6e3c196927d3190d62d619011df918a5756f1881bb0a1874ded01823ad11180d0108179f56e017842d801724e314170de06516b96edf166030cc163e723d162a77ff15eb2b8c15e1007b15cf7b8815c9631715622a0e152e3375150382cc14e9bf2214ba806414a2713213fc7e5d13f370721385109f137d159a13525e14130d36ff12e3be4f12b1bff2124bebdf124b489e122ff8331216bf8711a24094119b4df51101aadf10cb24df10c2f50510a51db7106f59aa10667ef80fbd46410fa26a3a0f03be340e9ae28d0e586b1a0e150fb00dba1339
  | 7, 2 => 0x28f77bf628e7344628c575b7283e128927e9a6bc27db75e527daf61926fe7c9926bb0ee12692a5a92690bff92665a623265ef0f4265d76572634f4c4261e37b426089d152605cd0d2604191425ddddd2256d331d253c7663251ff9a02514ff3e24dfa62b2490f6362457c9732434e1ee23daaaca238d3dbc236a0c92235ca74e233cdc412304fb0d22e7075722cbbd5722769ef42273fc40224177ba22296db4221a2c9c215ddf9720d44a1520ae554020a3fdbf208cfc25205b4efb2022bf7d2014f6c61fdd55ed1fd811c61eced72e1e54eed61e502afe1e22fe391df2033f1d992a8c1caf01861c748d341c60ea6b1c58d3871c1b4f211bf5e1041bbca634
  | 7, 3 => 0x3652973f3633f71235e429ae35a094a8357a787a3524f82634dbcbf6349b6d7c347febe2347ab70e33f2544533a2557d337af0e83334c9633315346132bf066232b539f6328181fc326cc3e3324a0f4332348153322685853204fa4d31e4095e31980a4b3164e7e8311e6e9a30fc9c9530c187482fff0f0b2f9353762f89bf642f3605002eea13e72edfd7012ea3725f2ea2529b2e6adfe22e5e87332e2d98992dcef4e22da4c5112d457aa52d3b36c72cc663a72c6d3d172c15a8582c0bc31d2bf013192be875e42bdcebf62bbf38c12bba257a2b8feb6f2b6264c42b57f9062adb17f52ad287a52a9b740729cea10f297d8cc3296f9c582931c029290cd3da
  | 7, 4 => 0x46170da54598f8e744ee4044448f31c9448c154e446036eb4424224d43eedd4143dd4b3943d5c85c43a169a24398d6e6434e2aa44336aed8428bfec1426a403242671da64252c4b4424f6c8141fe401641c1df4a417fc09440f764a340bdba3d40ace5ed4062af313fc23a413fb0c2a33f66c3a93f61959f3f0ca2f23e2281c93df6e0883dd92d8d3da1925e3d24bfa33c766e513c763adf3c6422ce3c3bb3923c10a32f3bcf2e143bce382f3bb7bdcc3b8dcaae3b6eb6af3b3596cf3a969e1f3a6dfa2b3a15bdcf39f0b0df39bab40c395d73d2391d2efe3904278738b4604b388cd08738570c3d37e3a95836faf04936c2c61036b4cd4d36ae235836630e69
  | 7, 5 => 0x560b054655e5f96d55d15a34556ef3b3553fd7bd5539e7a654ff352254e40c8854b4e4d1548765b65442c4755428944e5422d80d541dc14053fe502253274ea5529eb812522f72ed51d60f31515f6346510d252c5025c54b50163bdf4ff47d504f8361d94f3dc68f4eddeff44ec9c2a14ec40e8a4ea78b9d4e8f5bf94e50438c4e3b135b4daf738d4d7bbf314d3320ad4cdeec904cd215fd4cd089404cb6246d4c83a5fa4bf6ce9c4ba9c4c84abd17144aa167104a77870c49dc731d49a2a269498c6bec4958754d493bd0c7493727804924aa3548eba98648d1af4748adea2e48977e174884a17c48471d16480faa5d47bc7a9a47690df24723f694464e6ea4
  | 7, 6 => 0x64243833641c574f63e7f16763b3586e6370652b630a18df62f2ad8e62e9a1cf62e09b4262d1bbfe62661149623f3de06236c44d620ddd6a61c56d4a61b2090b5fe8db155fbbd8205f722f0b5f57bf115f24d4995efdb0f25ece81bf5ec9502f5e84028c5e21f32a5e085db15e0501665dfd2e695ddd122b5da6994c5d8215b45d448e255d378f395c6f06355c13b8715b73dee65b5bdba75b2f385c5b1e81915ae63bb05ae54a305a51b0685a3f1ea55a2ee8005a25d20559fde2ca59e6eac659b96e77596704bc593190ac58990b0c5821f3d657d52eec5744d1d6571ac8f0570e5e1756cf2e8f56b3e7e056b38935568325a856650c99563011c7560ede9a
  | 7, 7 => 0x727356a672226be571f9328571ee1d6671cd02fa71bf284e71481eed713b168570f0696570abd6ca709b34bc708c04e0706ad860703d20ac702ed8586feafa706f11c6f56f0d31046e97832e6e94f23d6e93a4626e57fb536e295eb96dfb91876def1a866de78ef06cf2899a6b7c236d6b7b391f6b64cf8e6b644fa86b606f4e6b34f9f16b12ba756b04a4196ad57c626aa62f9b6a061bbb69d744bb6974e566695270b768c920746869cbd068352a2c67fe436467f50e07679287cf673ef015673be84b66f141da66e948406681715a6623482a66131aea6609cdbe66028f3c65a3f96a6566451d6548fcf3651a5e0d6501af0364e4a61b64cfb05664ccd9fd
  | 7, 8 => 0x7ebd748f7e938a6b7e8f65687e8dfc757e8a63617e5bbcb07e1641fe7e0913087e01dd267dc3de7e7d7fd5b67d78da657d5c7fdc7caee35a7c8e66227c5e48357bf6f8de7bf5e21c7bd4fcb57ba4ee717b7aa7d67b6994847b35e3317b2246947b205a2c7ae2c92f7aa2a3257a9af9cf7a7966027a58dc8c7a33cbf27a12264779f31e187996a38a79507ed479269ed078cf450c78af36c178975718782e74fb7829c9997814626177f5cd5477d0a06477c14bf177b1a93777a161877780c70b768628ac7664c19b7655c9c175d861e675ae762f74e2fcc074e09eff74c34c0c73a2ad45738459b9734b237773199b927318b35072e38dfd72d33a1172bfa1e1
  | 7, 9 => 0x8b8c1a448b34b7658a11c3458a0e8f9289ce26c389b5f810898c180c8986d0598973e9a48959ec9e8928276c8900c82c88f3d1a288dc4f8288d4e9c9884a06e7880cee86880498fa87ef607b87e11ea18799327c875bae16874822d087243b5d86e9adc286d2dcde86a6bff6868e9052868ac88b864f6fe98621894385ef033385b558cd85ad787d857af38a85325e868505c93884b558c6847892e4837f849f836a57f883631c42833a2c0c8334e44f82c43cda82649a2082517189824d892a81a81155819bc429817ed132815d8ac980e0b2c680d6296580d3bdb680b06233809451948064937e803dad8d7ffa9d427fb6c9d67f8ef5997f0d5c5f7ecbfb1d
  | 7, 10 => 0x991a769d99003798987b95bc9846992d983c5c4797fff7a597ec0a0897bb0c7997ad9c0c979656a2974862259709c6759708ce5c97014a5796dfc8f296a425cb965f42d8960312b095cb81c5951ba7e494d077fd93e5cbe993dbdd18939971f692ac19a99254013c922e1c5991d10b0191a1805b919a97cf91976bd291945fd9918fb30691462c02913fc5b290fc68cc90fb7e4b90faa97290f0952e90c4692a90c20f4b90b431a19079741d901e67d38fae9acb8f7116658f4736618f156fc48f0ac03a8ebddac68e999fa78e6aefe48e4eecf88e40b9f28dde53a18dc931fe8dc6d0338da15e9c8d5a4e2c8d391bff8d0962348cb4192a8c5bbf9f8ba7fbe1
  | 7, 11 => 0xa64b4ee3a5eb437ea5df2d46a500c3e0a4afd6f8a4a026aea48b8775a45d8df3a40bee79a3f7377ea3c6529da38d4fcea3638401a2feb719a2d4b0bba28ae4e9a279b444a1f52c42a1b31c21a17419bfa0b123dca0801229a024f546a024dd3c9fd08e859fc3045b9f5aee8e9f4f3b7b9f3b1ca49f215fbd9ef5815a9ef1b5419ed069209e85bb699e3c8ef89e1e2fe69d68ba619d1992669cf5409c9ce383e09ca0039b9c9face29c96a6b49c6c5b109c542b6c9c1b8ba89c1267809c0dd3d39c0c158e9bab27c59b9919d19b8ef1369b6fb6219b02a3d69ab0fbdd9a552cae9a3e72399a1ae87b99d39a8b9977445599664168995b9451993a630599283a1e
  | 7, 12 => 0xb5574195b54488cab50cda0bb500b7beb4dfd255b48a66c7b3d7dd0cb3c41276b3acf199b363f10bb2df2d80b2de4f3db2b73e45b2a1d77eb2789a5bb24ac5edb21ad128b2115aa0b1e943d0b028fdf2b0040d53afb0dd90afa095e0af7c2f46af2f93d3af2ac814ae996afaae4a0f47ae322b3fae25113badf88a58adc0bf04adbefb81ad7f21a5ad3a037dacc4bd5cacb0f4eaac9d4b7eac5bd2c7ac564c50ac2c6002ac05a4c8ab90ada9ab88b128ab790feaab5dfb1eab4a57d0ab392a54ab1e6490ab0b0b7baa85986baa0a9491a9e9659da9be5ca7a9998792a94a50bea8f94be6a8a11807a7df69cca7b04a97a7a52599a76b286fa7466edca696b787
  | 7, 13 => 0xc270b2cbc24ebd0cc1ef4465c18604b2c17e92afc1275bc5c10ff2eac1031900c0d112c1c0c99b53c09c8d01c061a8ecc049af93bff543c6bfa50e46bf83f7c1bf6b63e0bf3fd4d6bf16cc31bef15d26be8e421abe001364bdd2b3b4bdc48788bda6d551bd816734bd67066dbd166e26bd0ec8cabd0920ddbce80808bcd86f7ebcb499b3bcab394cbca947c7bc7c18cebc6cb3e9bc6486b8bc5c52a1bbed455bbbc3745abb884394bb3418a8bace1b3bba7e2584ba71b891ba4d14c4b9ef2732b8ec665fb8dfe71fb8d96d0bb8c36772b89a4bd5b84bc6d0b7b5fe2fb754e947b739b4d9b710088cb6fad843b60de1c1b5f12616b5b29e4eb57b861fb55bb435
  | 7, 14 => 0xcf27579bcf007eb0ce85770ace2a00c4ce1efd4ace0d0bd6cd7b9949cd3d5fe9cd2dcdf1ccc34049cc88d239cc669e25cc6544b9cc3a02f7cbc5e90bcb82671bcb8040fecb761153cb40666dcb214f4fcb1b72d4cb034330cab28e00cab00f5dcaaacbaaca6ad993ca64255bca024060c9efa668c9bcc70ec945605bc8ca003fc8c84686c8677298c861f688c83e3575c80aac15c809db61c7f88fc2c7d6f5bac7696402c72e71cbc66a243dc64096a1c5ee990cc5ce5269c5c6048cc5afee9bc57678aac56630fac5464492c52bd675c5248bebc51eeedcc4e64adfc4b22a74c47e3942c45af3f8c3ec82f8c3455f8dc33cdb6cc3246cf4c2d18c7bc28af4dc
  | 7, 15 => 0xd9e84218d9c529f5d98f84e0d969bdaed92f797bd8cbf086d8c02ba6d8b3a6c1d8ab8c6dd8702551d8444f58d83a5d53d8233b4ed7f715ffd7b762f6d7b714d6d7a4dddfd76134f7d750733bd74b9fccd72631afd723b091d6ecf6dfd6cf9d79d66a4724d63f6913d615db57d5fe0f03d5c87293d56132d8d517a3b0d4f474f5d4b8aee9d4ac1b9bd4a27a0dd4820b5bd42cda16d40d082cd3e51f19d3984e2ad323907bd2f06e18d2d081b0d2c7f64fd2c617f7d2b03036d2807de2d17678aed168923cd15ac8aad14c61b5d146d3add130158dd1208d8bd1154594d0f9b3c2d0c77b1ed0af28cfd0aaf3fad06dac55d045cd86d0298d22d0100f4bcfb41cb4
  | 7, 16 => 0xe8001a5ae7cad107e776ca17e7759e87e75d9edee73c13c8e716cb7ce603d098e5f06855e5e8cc9de5d3c32de5abbc3ae599f633e56d3d5be5661d35e52f1afde4d7559fe461b612e440a96de3fe676ce3e115d3e2087bfbe1e899f6e1b677b2e18e4544e144e1cae13c0a65e123dac1e10e2e7de0f8803fe0d92635e0c9e8ece0a04c60e02fe6a6e0103df9df30909bdf281c36deea97d0de50faa1de2b43a6de096a95dddeab97dd749ccbdd2d0bffdd23eededcd3cf97dcc11cffdc9f5b07dc97c0ccdc8abbcedc3e8f5edc2fbf57dc198727dc185a64dbfccd39dbb49797db8b9fa6dae355f5dad2c205daa84752da75dd3cda551fa4da208f12d9ec8cf9
  | 7, 17 => 0xf4a87c20f49db0d0f48dc47df47c8197f425906ef4216b0bf417d57ff41548bef3ff4328f3f55c56f3bf6d37f3baf121f2713c5bf264f621f26323a3f25056e8f2467e6df1ee5b8bf1bd2ebdf12f6228f0f5b7c2f0f52b22f0af8180f008d9a9efd58197ef8f0254ef3ef130ef34c5afef2bee39ef1f004cef1db0c2ef189e53ee330f85ee0f2c2aee0968bcedc55d3dedb4ffc6edb1d2a7ecc85af6ecb0f16cec953893ec80e357ec0b206bebadf6cfeb477ce2eaf18009eae5d354ead19e9beab89a10ea80d8dfea4dbb54e9d2a346e99f33b3e96612c8e95de944e8d515bce8bdf12de8b96856e88dc7cce875cb50e8439837e8321083e83190e8e80631bf
  | 7, 18 => 0xffed5e5cffdf9f6affd52eb8ffa8cb86ff6b44a2ff68985bff56714eff083842fec191f0fe5ff6eafe3e28e3fdfbf72cfde4f555fd1e2335fcdc979dfc792c06fc5978d2fc37d61efc2fd53dfc2ab10dfc09642efb9fd784fb4c067bfb3c0fc5fb160008fabfd209fa824da3fa529814fa4adaeafa0e9511f944ca77f90b2011f8444d2df7f624edf7f4781ff7d05fdbf7aedcd5f7ae3510f771dbe4f766e720f76190cff75ce064f7168a5cf6ea807df6be1b59f665e77af65f52daf6598d22f610d0d1f5dd898ff59feb74f51b9b1bf4f61812f4dc82a0f4c72f4e
  | 8, 0 => 0x15ecdf7b14e4c63814a557e01467593813fb9da313f2b34813e03d4013b9b29913a0aeff1398ef5013525e1413172ba712afea60127e084312125046120d0f3e12034bf411f2fca411aa665d1134d98b10cf47f71081f41a100673930fd78a7a0fc3b1df0f4b63b70f3ad1d20f0eb80d0ebf39420d4b7f020cd5cba30c773f860c5d09e50c51f0e90bec28f30b8bc3500b66c6c60b0609310abeb7b10ab35a530a7b81a90a79ceff0a6e173a0a4627ff0a2c156509c00ece08f35af207c4f17b074f5184072f7f9a072b442106f85203069910f8048b09aa0335e21d030b9f2e02c61e3b02b2e7c002b1b26b029f3d03019e540100cfb35b0028e6e600274461
  | 8, 1 => 0x2adb030f2a92cbe42a7f57d22a709c152a56ef152a4383fa2a2e847a2a23fcd82a134ad92a03bd0c29cf964b29c14690292cd5a028f77bf628e43b1e28d33cda28501ec7283e128927e9a6bc279ef9052770017727335ae8263c19f42629e4ba261184d22603f20d25b8ea7e254a64ef25050bbd24582c8422cbe4a5224ab559224177ba21746136216a7a5e20d53b2f20d44a152073dbac20413c611f598dcd1f3737ef1df557b81d6cc1251d29cf891cf51ab41cca14431bfa5e071b7a5e6c1b2c93f61afe2ed51a8a871e1a69146e1a19358c19dda6c619adf713198c707319056fde18f6971718d249fc1884162217beeb92179e925317842d801634e8be
  | 8, 2 => 0x3f6bf1183ea9d6383e97322d3e8e344a3e70b6583e110dca3dd5d1c13ceb48163c5548163bef7fd43be217903b6409d33b6203c23ac240543ab9038339def1f939a40a0839a231d3394fb8b4392c4c5d391d2efe38b59803379bce5137839df33758d8c136703f8936703943360eea82360b2631357b3705351f28e73517af453415ef49340a2dc333fa8a6f3380ffa7330fd5ca32f7a626326090e2322fe9df321af59831e4095e316461b0311e6e9a30f8a76830be63352fff0f0b2f0cf3a02efb36e42ee480802ecb0af82e8161812e5e87332e5ad0f42de250752da4c5112d8ab2772ca68d6a2c6d94d32c54b4db2c1b908a2b7606152b61d0852b1fd485
  | 8, 3 => 0x55b0691a555817c954c4023054b439e8547a381d52ffcd5b52f4ce4052c743405287781551b693ab4fd860234fb656414f8361d94f3dc68f4f23b3f54ef8d9b44ddd2f934d8b8bdc4c976bcf4c5619084c3413564c197ce34beff0934bb054c54ba432784a91f7fa4982a83a4979bcf248c49ed048be4be24884a17c48812873485d335648262bfc47aa8650479eb2bf4747e7a84729fcca46a7880d462e36a1462a81b7460f732745d30e8d45c4a49d454ab35b451c491b44a1f912449bf73f4464ac9d4424224d431145a442a96605428f55044273a13c4210a9cf41dca50e416b83fa4129e34b4123d2d440cb005240bb7374404f1c0b4005044c3fb6052e
  | 8, 4 => 0x6aa615616a9e979869a020e96990f250698745fb692341af689a8b936820446d67fe436467c38335679d2e7c670c27f966a00faf668492776633c4bb65a3f96a6589e6d06548fcf3648b31c7641f140363ce40ab62df2e226256236e61c4ca0961aab76f61437d3a60de9ed7606bdc575fe8db155f42f66a5f0aed525f0070025efc72495ee1b02f5ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5df314645dd1ec855d7a22bc5d220a4f5d16d8ca5cf92bd15c99a7b05c9213c65c19f3645c09abb45be9bf4c5b104e755b0a368f5abc8ed05a659f515a3189ca596d879458afec95582c6ced57b36da45709eed656fbbfa65627727b561f193b
  | 8, 5 => 0x7cb16c777caee35a7c29ac4f7be7163e7be224367be06ce07b6994847b4f81ea7b0689127b0410d47a915ed17a72d5957a4a86af79eed83c79eac4a4796de2c7781bbe8877e702e177b1a9377761408c770394487656ba3b763302ef7610422375f5044775d9148e75ae762f75a338447433b9e77432ac4a74202eff7404923073f2d57473effae773e2a59b73d6544573c806ee739aba4d72d33a11723112c2722f1a60711957f670c409cc709007b36ff842d26fe72bac6efb5b9c6ecdba586e9f6f316e99fac66e4858996def1a866ddf9bf86dc9ac696d9071996d58edfc6d4e497e6c6fb5386c3fb0cc6c2af9786c21c35c6bd100ab6b6945db6aad1ab5
  | 8, 6 => 0x92251e76916cbbed913ca0a890bff9e9904481bd8ff294fe8f7e85b78e53f6198e51afca8d8d8c8c8d7d2b808d6196138d3fc2168d0962348bf9ac1f8bd5dd3d8b313f378af104c38abc432d8a31c07589bf6639896c6154891d8b73890870db88f3d1a288d9bf08887fc317887d9a7e87b9792f878f7c00873abcfc869920c38679d8ee863e8dca863dcb3485d3cf8785a5fba6852a6cca84554d618379858d836bd5b08338b34d8335bccb8319792382912c5381609163815d8ac980bf2f2980761e008059a252800163fe7fdacc907faddb687f7890767f3218677f19460a7e439ce07e29b6107e29734e7e22d36f7ddf8e827dc3de7e7dbe67387cd1c313
  | 8, 7 => 0xaba72f48ab8d39dcab80dad7aaab0016aa83b7faa9fe99aea9873909a8b166afa86d7689a854886da850758ba7d6ccb2a7a52599a7325707a6cad64ca69ea38aa6132c8fa5e1048ba5b90342a53e5d47a45d8df3a2dc573ea2bcd0bba2856c09a23a47c4a22ad984a1817081a1798e48a1227608a11191f4a0580e3aa01ea3699fe86e8d9fdffdca9f7083209e7fde839e57715f9e3da5289ddc40279d7dd3be9d5b548d9d4e86f59d4346a79cc887c49c702a6a9b2729919ac5a49b9a24df759a1ae87b99f3538199563c299953801d98a02c339856c76d980b9786977ecc11973ed5bb971b78fa971576b39676bde9960e6f809501a08593ef512a924c0e44
  | 8, 8 => 0xc2054b3fc1c961a3c1c7c6d9c1a17268c1162fb5c0ded9e4c01f313fbf45b7d7beb27013be9151c1be3cff8dbda79e73bd343ab3bd29a123bceb6dddbcd86f7ebca947c7bc61b383bb314856bb004d94baf6b536ba7e2584ba6412eaba5dd02cba193071ba0fad65b94a71c2b917cd8fb8a6039ab7f3667ab777c4cfb7304f88b6e81122b6b87180b5c96880b4c678f3b4bc9425b428e0a8b38bd90ab36f1e86b3491b5db2eae545b1e4d48fb1b9b89cb12b8a76b0ba412eb0a24d24afe6373aafb0dd90af79302baf18598aadeac070ade1302badba9d43adb40031ada8e087ad3efc7bac857047ac72f642ac0707d9ac03c689abdc3790abd1ae2faba938e9
  | 8, 9 => 0xd70629ebd702bf77d64c5e49d6069045d5e16ecbd54dbb4ed54d50f2d4f48d21d4950c5cd4029aa7d3261dd9d303e22ad2ef6187d2ef3c3dd292fa8ed271b2e9d134612bd05e2ec6cfe6e6c3cf7e006acf56029bcf304b41cf1e1ca8cecdbb2dce077de0cd8669b3cd75390ecd3d5fe9ccf611f9cbc2a3a1cb9ed109cb56e80ccb206206cb0bf4d2cacc134fcaada87dcaa8a944ca5fb61aca024060c9d64155c95ae30ec93813c2c9317ce4c8ca003fc8281008c8056c20c78ef939c705df31c6baaf4ac65c11b6c61b6dcdc5abd254c57678aac4c3a943c4724e40c401c7bcc3fbbc62c35c2706c31a71ffc29e68eec2938dd3c2797b39c24a4dcbc22f99e2
  | 8, 10 => 0xe8d515bce879b903e815afe5e7b46f4be7a23e5ee75a5974e7489cb8e6666fb2e646e807e60659a2e5b9d19ce5b3348ae59728e6e56d3d5be548998ee5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e3e7eb29e3db6be9e25122e0e24d3f82e18cd7c5e145aa89e144e1cae1063b85e052c65fdffc3c88dff6d8e6df995cf2df80c0bcdf7e4a35df752a01df6958f2df3590d5df333469df281c36deea97d0ded08536deb32517dd836026dd2676c2dcdb46dbdbfc84aadb9cc1d4db6181a4db34880bdb1f1e4fdb194a79dac79d07da3bba91d9ab3204d980a4dad92f797bd90dbaecd909a4cbd8bf007fd8a058a1d8233b4ed76b586dd7575791d744e4e4
  | 8, 11 => 0xfe02d276fd7c02acfcfd74c7fcd07d12fc959272fc481500fbec77adfbd7cab9fbb7c077fba678c4fb7f6cb6fa615c89fa3b72c5f98415fcf9652d57f886cad6f7e43a7df7705476f6e3b16bf6b1a46cf65f52daf5fca222f5d284e5f589f083f4eb2b32f4e5aef1f4a87c20f45aea18f43ab31cf425906ef3f7ad9df3af6996f2d80fa1f2cdd8a2f2b86089f2721ab8f2301733f1b3c92ff16dda4df1551f9cf0fa02bdf0f52b22f0e506c5f0c94cbff0787967f02010b5f00a7f76ef56e089ef463ff4ef3c85c6ee9ef714ee5c5056ee43f5cfee2ab061edc89cd9ed235708ec02065ceb9a0147eb6e52dfeb5d2db6e9ece1f0e98519f3e955a311e93f53c7
  | 8, 12 => 0xfe9888c1fe1aa226fe120a71
  | 9, 0 => 0xfbec77adf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eac905a35aa83b7faa31aba40a11191f49222e770904481bd85e9baae7f7890767be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d593211467593813753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000ffffffa000000000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00fcfcfcfcfcfcccccfcfcfcfcfcfcccccffffa0a0ffffa0a00000000000000000
  | 0, 1 => 0xff00ff0000000000ff00ff0000000000ffffff00ffff0000ff00ff0000000000a0a0a0a0a0a0a0a00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000ffa0ffa0a0a0a0a0ff00ff0000000000ffff0000ffff00000000000000000000ffffccccffffccccffffccccffffccccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 0, 2 => 0xffffffffccccccccffffffffccccccccf0f0f0f0f0f0f0f00000000000000000ffffffaa00000000ff00ff0000000000cccccc88cccccc88cccccc88cccccc88f0f0f0f0f0f0f0f0f0f0f0f000000000ffffaaaaffffaaaa0000000000000000f0f0f0f0f0f0f0f0f000f00000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 3 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffc00fc00fc00fc00fc00fc00fc00fc00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffffffffffffff0000000000000000ffffaaaaffffaaaaffff0000ffff00003333333333333333333333333333333300000000ffffffff00000000ffffffff
  | 0, 4 => 0xffffffff00000000ff00ff0000000000aaaaaaaaaaaaaaaa000000000000000000ff00ff00ff00ff00ff00ff00ff00ffffffffffcccccccc0000000000000000a0a0a0a0a0a0a0a0a0a00000a0a00000ffffaaaacccc8888ffffaaaacccc8888ffffa0a0ffffa0a0a0a0a0a0a0a0a0a00000555500005555ffffffffffffffff
  | 0, 5 => 0xaaaa0000aaaa0000aaaa0000aaaa0000aaaaaaaaaaaaaaaaaa00aa000000000000ff00ffffffffff00ff00ffffffffffffffffff000000000000000000000000cccccccccccccccccccccccc00000000ff00ff00ff00ff00ff00ff0000000000ffaaffaaaaaaaaaaff00ff0000000000ffff0000aaaa0000ffff0000aaaa0000
  | 0, 6 => 0x5555555555555555ffffffffffffffffffffaaaa00000000ffffaaaa00000000cccccccccccc8888cccccccc00000000ffff0000ffff0000aaaa0000aaaa00000000ffff0000ffff0000ffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000ffffa8a8ffffa8a80000000000000000
  | 0, 7 => 0xaa55aa55aa55aa55aa55aa55aa55aa55cccccc88cccccc88cc00cc00cc00cc00aaaaaaaa88888888aaaaaaaa88888888fffffafafffffafaf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a00000000000000000ff00ff00ff000000ff00ff00ff000000ffffffaa00000000ffffffaa00000000fff0ffa0fff0ffa0ff00ff00ff00ff00
  | 0, 8 => 0xffff0000ffff0000ffffffffffffffff0000ffff0000ffffffffffffffffffffff00ff00ff00aa00ff00ff0000000000ffffff0000000000ff00ff0000000000ffff0000ffff00000000ffff0000fffff0f0f0f0f0f0f0f0f000f000f000f000ff00ff00ff00aa00ff00ff00ff00aa00ffff00ffffff00ff00ff00ff00ff00ff
  | 0, 9 => 0xff00ff00aa00aa00ff00ff00aa00aa0000ff00ff0000000000ff00ff00000000ffaaffaaaaaaaaaa0000000000000000ffffff00ffffff00ff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffaaffffffaaff00ff00ff00ff00ff00aa00ff00aa000000000000000000cccccccccccccccccc00cc00cc00cc00
  | 0, 10 => 0xcccccccccccc8888cccccccccccc888855555555555555555555ffff5555fffff0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a000005f5f00005f5fffffffffffffffffff00ff00ffffffffff00ff00ffffffffaaaaaaaa55555555aaaaaaaa55555555f00ff00ff00ff00ff00ff00ff00ff00fffffffffff00ff00ffffffffff00ff00
  | 0, 11 => 0xf0f0f0a0f0f0f0a0f000f000f000f000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00ff000000ff00ff0000000000ffffffffffff0000ffffffffffff00000000ffff0000ffff0000000000000000ff00ff00aa00aa00ff00ff0000000000f0f0f0a0f0f0a0a0f0f0f0a0f0f0a0a0ffffaaa0ffffaaa00000000000000000
  | 0, 12 => 0xffff0000ffff0000cccc0000cccc0000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffff00ff00f000f000ff00ff00f000f000aaaaaaaaaaaaaaaa5555555555555555ffffffaaffffaaaa0000000000000000ffffffffffffaaaaffffffff00000000ffffaaaa000000000000000000000000
  | 0, 13 => 0x5555000055550000ffff0000ffffffffa0a0ffffa0a0ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0000000ff000000ff00ff00ff00ff00fff0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffa0ffffffa0ff00ff00ff00ff00ffffa0a0ffffa0a0ffff0000ffff0000afafafafafafafaf0000000000000000
  | 0, 14 => 0xffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000ff00ff00ff00ff0000ff00ff00ff00ffffff5555ffff5555ffffffffffffffffffaa0000ffaa0000ffaa0000ffaa0000ffffaaaaffff888800000000000000000000ffff0000ffff5555ffff5555fffffcfcfcfcccccccccfcfcfcfccccccccc
  | 0, 15 => 0xfffff0f0ffff0000fffff0f0ffff0000f0f0f0f0f0f0a0a0f0f0f0f000000000ff0000ffff0000ffff0000ffff0000ff0000aaaa0000aaaa0000aaaa0000aaaaffffffff0000000000000000fffffffffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 1, 0 => 0xfffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000ffffaaaaffffaaaaffffaaaaffffaaaaaaaa5555aaaa5555aaaa5555aaaa55550000aaaa0000aaaa0000000000000000ffff5555ffff5555ffff5555ffff5555ffff0000ffff0000ffff000000000000ffffaaaaffffa0a00000000000000000
  | 1, 1 => 0xafafafafafafafafafafafafafafafafffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a00000000000000000ffffffffffffffffa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff5555ffff5555
  | 1, 2 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffaaaaffffaaaaffffaaaaffff0000ffffffffffffffffffff0000ffff0000aaaaaaaaafafafafaaaaaaaaafafafaffafaaaaafafaaaaafafaaaaafafaaaaa5555555555555555555555555555555500005555000055550000555500005555ffffffaaffffffaa0000000000000000
  | 1, 3 => 0x5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fffffffaaffffffaaffffffaaffffffaaff00aa00ff00aa00ff00aa00ff00aa000000000000000000ffffaaaaffffaaaa55505550555055505550555055505550ccccccccccccccccccccccccffffffffffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 1, 4 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffff0000ffff0000ffffffffffff0000ffffeeeeffffeeee0000000000000000aaaaaaaaaaaaaaaa8888888888888888ffccffccffccffccffccffccffccffccffffffaaffffaaaaffffffaaffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 1, 5 => 0xff55ff5555555555ff55ff5555555555aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80f0f0f0f0f0f0f0f0f0f0f0f00000000ffff5050ffff5050ffff5050ffff5050aaaaaaaaaaaaaaaaaaaaaaaa000000000000000000000000aaaaaaaaaaaaaaaa
  | 1, 6 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaafffff0f0fffff0f0fffff0f0fffff0f0fffffffffffff0f00000000000000000fffff0f0fffff0f00000000000000000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000
  | 1, 7 => 0xffffaaaaffffaaaafffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0afafaaaaafafaaaaafafaaaaafafaaaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffffaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffaaaaaaaaaaaa0000000000000000
  | 1, 8 => 0xa0a0a0a0a0a0a0a0ffffffffffffffff55555555505050505555555550505050ffffeeeeffffeeeeffffeeeeffffeeeeffff000000000000ffff000000000000ffffffffcccccccccccccccccccccccc55555555555555550000000000000000ffffa0a0a0a0a0a0ffffa0a0a0a0a0a0ffffffffffffffffff00ff0000000000
  | 1, 9 => 0xccccccccccccccccfcfcfcfcfcfcfcfcffaaffaaffaaffaaffaaffaaffaaffaa55555555555555555500550055005500ffffffffffffaaaa0000000000000000fffffafafffffafafffffafafffffafa0303030303030303030303030303030350505050505050505050505050505050000000000000000000ff00ff00ff00ff
  | 1, 10 => 0xffffffffffffffff0000555500005555ffff0000ffff0000ff00000000000000aaaaaaaa00000000aaaaaaaa00000000ff00ff00ff00ffffff00ff00ff00ffffffffffffaaaaaaaaffffffff0000000000005555000055555555555555555555ff00ff00a000a000ff00ff00a000a000ffff0000ffff0000ffffaaaaffffaaaa
  | 1, 11 => 0x555555005555550055555500555555fafafafafafafafafafafafafafafafaffffffffffff00000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000005555555555555555aa00aa00aa00aa00aa00aa00aa00aa00f0f00000f0f00000f0f00000f0f00000aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 12 => 0xffffa8a8ffffa8a8ffffa8a8ffffa8a8aaaaaaaaaaaaaaaaffffaaaaffffaaaa0000ffff0000ffff0000aaaa0000aaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaffcfca8a8fcfca8a8fcfca8a8fcfca8a800fc00fc00fc00fc00fc00fc00fc00fc
  | 1, 13 => 0x5f5f00005f5f00005f5f00005f5f55555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaa5f5f5f5f5f5f5f5f0000000000000000ffffaaaaffffaaaaffff8888ffff8888ffffaaaaffffa0a0ffffaaaaffffa0a0ffff0000ffff0000ffffff00ffffff00ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0
  | 1, 14 => 0xf0f0f0f0f0f0f0f0f000f000f000f00ffffccccffffcccc00000000000000000000ffff0000ffff0000ff000000ff00ffff0000ffff0000fffff0f0fffff0f0aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffffaaffaaffaaffaaff00ff00ff00ff00ccccccccccccccccccffccffccffccff
  | 1, 15 => 0xff00ff00fff0fff0ff00ff00fff0fff0ffff0000ffff0000a0a00000a0a0000000000000333333330000000033333333f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a033333333333333333300330033003300fff0fff0fff0fff0000000000000000000000f0f00000f0f00000f0f00000f0fffffaaaaaaaaaaaaffff000000000000
  | 2, 0 => 0xaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffaaffaaaaaaffaaaaaaffaaaaaaffaaaafcfcfcfc00000000fcfcfcfc00000000ff00ff00ff55ff55ff00ff00ff55ff5500ff00ff00cc00cc00ff00ff00cc00cc0000000000000000ffff0000ffff0000ffffffff00000000ffffffffffffffff
  | 2, 1 => 0xaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffaaaaaaaafffffafafffffafa000000000000000000ff00ff00aa00aa00ff00ff00aa00aaffff5555ffff5555ffff0000ffff0000ffffeeeeffffeeeeccccccccccccccccffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ff
  | 2, 2 => 0xffffaaaaffffaaaaff00aa00ff00aa00ffff0000ffff0000ffff0000ffffffff00005555000055550000000000000000ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaafff0aaa0fff0aaa0fff0aaa0fff0aaa0
  | 2, 3 => 0xffffff00ffffff000000000000000000fffffffff0f0f0f00000000000000000aaaaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffffff00000000ff00ff000000a0a00000a0a00000a0a00000a0a0ff00ff00ffffffffff00ff00ff00ff00ffffaaaaffff8888ffffaaaaffff8888ffffffffffffffffcccccccccccccccc
  | 2, 4 => 0x55555555555555555050505050505050ffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0afaaafaaafaaafaaafaaafaaafaaafaa000000ff000000ff000000ff000000ff0000ffff0000ffff0000f0f00000f0f0fcfcfcfcfcfcfcfc000000000000000000ff00ff00f000f000ff00ff00f000f0ffff5555ffff55550000000000000000
  | 2, 5 => 0xffff5555ffff55555555555555555555ffffffff00000000ffffffff00ff00fffffffff0fffffff0000000000000000003033333030333330303333303033333aaaaaaaaaaaaaaaaffaaffaaffaaffaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffaaaaffffaaaaffffaaaa0000000000000000555555550000000055555555
  | 2, 6 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffffffaaaaaaffaaaaaaff000000ff000000ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffaaaaffffaaaaffffaa00ffffaa00ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 2, 7 => 0x55555555555555555555555500000000ffffffffffffffff00000f0f00000f0f0055005555555555005500555555555500000f0f00000f0fffffffffffffffffaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0ffffffffffffaaaaffffffffffffaaaa00005555555555550000555555555555ffffaaaaffffaaaacccc8888cccc8888
  | 2, 8 => 0xf0f0f0f0f0f0f0fffffffffaaaaaaaa0000000000000000ff00ff0000000000ff00ff00ff00ff0055555555444444445555555544444444fffffffffcfcfcfc0000000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0fffff0f0fffff0f0ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 2, 9 => 0xababababababababababababababababaaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050ffffaaaaffffaaaaffffa0a0ffffa0a05454545454545454545454545454545433333333333333333333333300000000f0f0f0f0f0f0f0f0f0f00000f0f0000000ff00ff00ff000000ff00ff00ff0000
  | 2, 10 => 0xffff0000ffff0000ffff00000000ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ffffff00ff00ff00ffffff0000ff00ff00ff00ff00ff00ff000000000303030333333333030303033333333300000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaff0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0
  | 2, 11 => 0xff00ff00ff33ff33ff00ff00ff33ff3300550055005500550055005500550055ffaaffaaffaaffaa0000000000000000fffffffff0f00000fffffffff0f00000ffaaaaaaffaaaaaa000000000000000000000000ffffffff00000000000000000000ffff0000ffff0000cccc0000ccccffffffffffffcccc0000000000000000
  | 2, 12 => 0xffff000000000000ffff55555555555555555555000055550000ffffaaa0ffffaaa0ffffaaa0ffffaaa00000000000000000fffff0f0fffff0f0ffffffffffff0000ffffffff00000000ffffccccffffccccccccccccccccccccff00ff00ff0fff0fff00ff00ff0fff0fff03ff03ff03ff03ff03ff03ff03ff03
  | 2, 13 => 0xccccccccccccccccffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff0000000000003333000033330000333300003333ffffaa00ffffaa00ffffaa00ffffaa00fffffcfcfffffcfc00000000000000000000000000000000ffffffff00000000
  | 2, 14 => 0xffeeffeeffeeffeeffeeffeeffeeffee00000000ffff000000000000ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f000000000aaaaaaaa00000000aaaaaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccfffff000fffff000fffff000fffff000ffffffccffffffccffffffccffffffcc
  | 2, 15 => 0xfffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff0000ff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff0000
  | 3, 0 => 0xffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffffff000000ff00000000aa00aa00aa00aa00aa00aa00aa00aafffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefefff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 3, 1 => 0xf0f00000f0f00000f0f00000f0f0000fffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff000f0f0f0f0f0f0f0f0000000000000000ffffffffffffccccffffffffffffccccffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffffffffa0a0a0a0ffffffffa0a0a0a000000000000000003333333333333333
  | 3, 2 => 0xffffaaaaffff0000ffffaaaaffff0000ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa
  | 3, 3 => 0xffffffffffffffffaa00aa00aa00aa00ffffffffffffffffaaaaaaaa00000000fffffff0fffffff0fffffff0fffffff0fcfcfcfcfcfcfcfccccccccccccccccc00000000f0f0f0f000000000f0f0f0f0ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff0000
  | 3, 4 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f0000000000f0f0f0f000000000f0f0f0f00000000ffffffffffffffffffffffffffff000000ff000000ff000000ff000000ff0000fffffffffffffffffffff0f0fffff0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 3, 5 => 0xf000f000f000f000f000f000f000f00fffffffffffffffff000f000f000f000ffaaff00ffaaff00ffaaff00ffaaff0000f000f000f000f000f000f000f000f0fffffffffcfcfcfcfffffffffcfcfcfcffaaffaaffaaffaaaaaaaaaaaaaaaaaa55005500550055005500550055005500ffffffffffff0000ffff0000ffff0000
  | 3, 6 => 0xffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff0000000055555555000000005555555500000000fffffffffffff0f0fffffffffffff0f055550000555500005555000055550000fff0ff00fff0ff00fff0ff00fff0ff00fffafffafffafffafffafffafffafffafffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 3, 7 => 0xffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000ffffffffffffffffaaaa0000aaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x183c0a04000298060e02810140d60000c040c020014000305814080a50000c120204001400070301408005
  | 6, 0, 0 => 0xc34050209414c00078140810120298000301014082305300c4407010200a1b70181c1e050208436e001000c0e020286580003010103e1e053000060202078240a60000c0e1d0e01036c000186804050c8298000701014081800305c060204040141670001c04150281024c000181c04050a04980003038082604093000060208810200a6
  | 6, 0, 1 => 0xc0e050209424c000181c6431020498060707814081b003800060701014083060000c0e020286424c000781408180509980020018080a0417b000060f028105c0a60000c0a04168284cc0003808262b080b180003038080a2b093000060715014081260000c520f0281014c00018a0040502049800200181c0a0412b00004270281014266
  | 6, 0, 2 => 0x80a040c04814c00018103c250509982e07078200a3d0db800061d02810142660000c0e021e01076c0001808321e05099800031d014080a133000720701014081260000c0e380281024c001b80c1e0502029800360383c0a040930000607010146a1260000c1e05020d04cc000101408180503580003010103c33093000060f08810200a6
  | 6, 0, 3 => 0x118060f028104cc0003808081e0c04980003038080a04003000060722814081260003c0a04160284cc00019100a04050998000301014081021b000060707814321260000c0442020284cc170181c040802849c0003039040a04093000060502100142660000c0405020284cc000181c0a041f86d80003038080a3e09300004050207c300a6
  | 6, 0, 4 => 0x880e0f0281036c000181c9e050204980020018080a040530000a0412860142660000c0a04270284cc00018080a040513580003260103c0a13300004050c860142660000c1e05020284cc000380896040806d80046018080a0406b000060725014084960000c0e020292024c002380c04050204980002028106618093000060f028105e126
  | 6, 0, 5 => 0xc0413020284cc000183c0a040513580020018080a0419b000060701014ae126000800607010103cc00018080a042b029800030d008081e053000060701154081260015006070101408c000394c0a040c049800070101408520db0006e03028104a0a60000c0a041a0944cc000181ca2040806d8005007814080a13300006070781408006
  | 6, 0, 6 => 0xc0e5e0281024c170181c04080e06dc0003028105e250930008c03028104a2660000c5405020284cc002300c04050c899800032e814080a133000980502060142660000c0e020207824c002e00c040502001800030101408122db000065a02810142660000c1e05020281ac000181c1e590206d8000303814322509300006070101408586
  | 6, 0, 7 => 0xc04660204036c00328080a040806d80003038080a19003000060732014081260000c0e0202810c6c001001c0405020618001a010140818053000060502094142660000c0e0202810c4c000b81c1e05020498000307814081f053000060f02810240a6000dc064c0281014c003081c0405021818000303808be040930000602028ac14266
  | 6, 0, 8 => 0xb80c0e080e9b436e0001814086c050998000307814320a13305c060204014142670000c0e023581024c000187408100505980007010140818093000060f02810661260000c0e6a0281000c000181ca6050204980003348080a04053000060202078146860000c0e0b0281036c000181c0a0412801800030383c081e093000060202810ce126
  | 6, 0, 9 => 0xce6020281024c000181c0405021c98000707814081809300006020287c320a60000c04050c84814c000181c0a04168498000301014900a133000060202810e22660000c0e023801424c00018080a0437829800070109c0a04093000060502094140d600008081e0c0284cc033703c0a040d829c060f02810421b05380006070781408626
  | 6, 0, 10 => 0xc0e040f09424c00018080a770204980003011d80a0409300006070e81408126018380a04080282ce000181c04190f04980003038e80a0409300c040802840480a70000c0e020401000c000193c0a0405099800200181c040502300006070281020756001d040030101408c0001814081f1282980003028104a12053000060e0281014266
  | 6, 0, 11 => 0xdc04050206014c000101408340c0998000301014080005300006050c894142660001c1e05020b024c003d01c04790204980003048080a04003000060701010207860000c0e022101024c002300c04040f09980003028104a33093000060701014081260000c9805020281ac00018080a191984980074018080a04093000a6050206014266
  | 6, 0, 12 => 0x1c0a041286024c000181c0a04270498000301014080a343000067f01014081260000c0e023f01024c000b83c0a0405099800033e81408100db0000e0202864301260000c0e0f0281024c000181c04040f0018000301014087c093000065e02810142660001c040502040f6c000383c0a0409181800200181c1e05023000061a07814080a6
  | 6, 0, 13 => 0xc0405020b814c000194c0a0405099800170383c106d0db00006820101408126018380a043686c14e00019300a190509980003010a40a04053000060f02078142660000d02020281024c0001014082f0c0498000332014080a1330008c020281030266001400e0f0281024c0001824dc020406d80003038080a0440300006020281066006
  | 6, 0, 14 => 0xc04050221036c00018080a040920d8000202810300a1330006e46018080a046
  | 7, 0, 0 => 0xc880502040360a70000c04050206c4c5b70000c440701014081b70000c340701014081270000c0e8e020403c8d70000c0e05022304a1b70000c0e8b01014081b70022806070101512047001400e0f02810da1b70000d100202810201b70000c340707814081b70000c0e02438403216700219020202810202c70000c0e0202870321b70000c04040f0ccf81b70000d0a0502094360a7
  | 7, 0, 1 => 0xc0476020403c1b70001c049302810301b70003c0a040806c580a70000c0e1d020403c1b7000080a0449060360a70000d040202811221b7001e8047902040360a70000c0405020f4360a70000c0e0202810209070000d020202810da1b70000c0e87020404a1670000c0e3a020403c1b70000c04050223c661b70000c0e050e0104a1b70000c1e0502040142670014006020281014267
  | 7, 0, 2 => 0xc0408021b4661b70000c0405020941426700228060701014089270000c0405020cc362670000c04053b811301b70000c04050225c360a70000c04100c878661b70000c740502040661b70000d2c0701014081b70000d2a02028103e0a70000c0e0202811281b70000d1c0502040668d7000006e0301014080a60022806070104c0810700000060202810682660000c0477020403c1b7
  | 7, 0, 3 => 0xc04050227c661b70000c0e5e02810362670000d0a07010643c1b70000cdc0707814081b70000d0a071d014081b70000c0e0f02a48321b70000d3c074e814081b70000c3a0502040661b70000d0a9c038080a0470000c0e0202811361b700118060f02810201b7000080a0408060141670000c040502040365b70000c0e0202a68201b700264060202810142670000d0a0747014088d7
  | 7, 0, 4 => 0x5c0e0f02810362670000c040502048142670000c04050219d461b7002280e0202810da1870000d0407028104a1b7002180e0209810202c700218060701014081270000d0a07020784a1b70000d440202810142670000c1e050206c142670000c0405020d1241b70000d420701014081b70022806a0038080a0470000d0a070e814081b70000c08100f094661b7002280602020403c0a7
  | 7, 0, 5 => 0x228060701014322670000d540701014081b7002280607150140810700299140301014080a70000c0e2a02811521b70000c040502041500a70000c0e0202810366870001c04050229c301b7002180e0202811242c700298060701014081b7002294a03010140810700228060701014087c70000c0e02028103c1270000d0a070101408a470000d0a0202864661b70b80c0e0202870081b8
  | 7, 0, 6 => 0x228060701014088c70000d0a0701108081b70000c0405022b8360a700228060701014561070000c1e0502040360a70000c04050206c140d70000c0e0f028115a1b70001c1e0408078362c70001c040449078301b70000c0e4c02811241b70000d0a0502094661b70000c0405022b0360a70000c0e0202041561b700228068501014080a70000c044202040661b70011d14020281020187
  | 7, 0, 7 => 0xc0a0408138360a70000c040436878360a70000d680202810142670001c04050228c301b70000c0e020281020b370000c0e0202811642670000c0e0f0223c3c1b700228060701014380470000c0405020403e0a700000060701014321260000c980408078360a70000c040502040240a7002280607028104a2670000d62b0020403c1b70000c0eaf07814081b7000080a100c860360a7
  | 7, 0, 8 => 0x2280607190c4081070001c04b602840301b70000c04050219c36267002140e0f02810362c70000c0e5e028107a1b7001e90a07011e4081b70022806075a8080a0470000c0e640281036267000000607028104a1260000d2a0202811240a70003c0a04080cc362c700014081012860360a70011c060202811241b7000080a04490cc301b7001e8047902040661b70000c0405020f4661b7
  | 7, 0, 9 => 0x1401e0502040360a70001c04050223c301b70000c0e0f02811721b70000c0e020281036b870005c0e0f04014201b70000c0e2a02810da1b70000c0e020281020b270000c0405080d0321b70000c04b702040141670000c04050229c141670022806070281020257002180e02028ac202c70000c0e0214814081b70000c0e05022a44a1b70000c04050225c661b70000c0e0f0207836267
  | 7, 0, 10 => 0xc0a04080d04a1b70022806070781408927002180e0202840322c70000c1e05020cc362670000c04050207c360a7000008c03010140826600299140303808081e70000c04050206c240a70000c0e530281036267000080a04199f0301b70000c0e02022f03c1b70000c0e0202aec08127002280602020403c3370005c0e0f028107a1b7000800685038080a0470000c0e0f0281174267
  | 7, 0, 11 => 0x1c040502060362670001c04100c878301b70000c0e4c02840321b70000c0e020281036c270000c0e0f020403c1b70000d820701014081b70000c0e0202865221b70000c1e0502040365b70000c04c002810200a70181c04050204048168002280682038080a047002fc8e8a018080a047000000602028105e126002f80607012f40810700228068503808081e700170066e01014081b7
  | 7, 0, 12 => 0x228068501014083370001c04050227c301b70000c0e04080789c1b7000080a7702040301b70000c0e0502095221b70005c060701014081270029806070101408a8700008ec0502040301b700299140301014083370000c0e0f02811301b70000d420707814081b70000c0e02020403c1270000d8a0701014081270001c0408021b4301b700171880202810362670181c040802b0c201b8
  | 7, 0, 13 => 0xd2a0202840320a700298060707814081b70011c060202840321b70031c060701014081b7000080a100c8cc301b70000c040553864360a70000c0e05021b44a1b70000c0405022b8661b70000c0e02028118c1b70000c1e0502040661b70000c0405020cc360d700118060202811241b70001c08100f094301b70000c0e4f02811241b70000c980202810142670000c0405022b0661b7
  | 7, 0, 14 => 0x11806020281020167000140810128cc301b70000c0e0204070081b70000c0a0453894360a70000cfe8501014081b700228040502040300a70000c0e0202b24321b70000d0a0701014081270000c0a0408138661b70000c040436878661b70000006020281014266002140e0202864301b70000c0e0502041908d70000d0a0707814081b70000c0e0f02810142670000c04050204066127
  | 7, 0, 15 => 0x22806070101408a970000d0a070101408cc70000c0e05023244a1b70000d960701070081b70000c0e0202078361270000c340701014321b7002140e0502094301b70000c0e02021b5941b70000c0405020bd221b70001c044202040301b70000d0a07028109c1b7001400e0f020403c1b70b80c0e0204040361680000c0e02028114e2670000d2a05020404a0a70011c0605020404a1b7
  | 7, 1, 0 => 0x1c0405020f4301b70001c042702810362670022806070133c0a1070022806075a83c0a047001401e0502040661b70000c040502248360a70000c3407028104a1b70000c0e02028117412700228060707814201970001c1e0502040362470000d9c0202810142670000c0e0202810140d70000d0202020403c1b70001ca60502248301b70000c0e02028119a1b70000c041302040360a7
  | 7, 1, 1 => 0x1300a0408060360a70000c0e0f0281020b27002140405020bc301b70034c060202810142670000c0e0202811a41b7000084e7602810201b700000060701014080060000c0e2907814081b70000c0a0408094142670000c0ed102810da1b70022806020281020347001410a0707814081b70000c04050207c661b70000c0e8e01014081270000c0405020cc361270022806d00101408107
  | 7, 1, 2 => 0xc0e0f028105c1b70000d800f02810200a70000c0e0202811ae9170000c1ed602810201b7002fc060701014081b700228060701014089170000c0e05020b4362670011d140301014082670000cdc0701014321b70022932070101408d5700118060202840321b7000080a0436860360a70000c0ed402810201b7002180e0202811522c70001c04050225c301b70000cba0502040360a7
  | 7, 1, 3 => 0xc0e0f029b4321b70001c042721010201b70b80c0e0204014da1b80001c1e0502060362670000cdc07028104a1b70000c0e05490644a1b700228060701014086d70000c120701014081270000c04050c86c142670000c0e0f0281036c27001180605020404a1b70000c540502040360a70000c0e0202811b01b70000c1e050219c201b7002280e02020403c1870022806072601408107
  | 7, 1, 4 => 0x299140701014081870000c0405020d0da1b70001ca60508064301b70000c0487020401416700170060202810142670000c0e0202811b62670022806076701408da70000c04050e010360a70000c040502248365b70011d140301014081070022804050204066187002280602028114e0a70000c0a041286c142670000d68026c81020b270000c040502230360a70000c040515840360a7
  | 7, 1, 5 => 0x1c040502040301270000d4007010103c1b70000d0a070781408127002180e0202810da2c70001c0405022b8301b70000d6a0202810360a70000c0e0202811ba26700000060f02810142660000c041302040661b70001c040502060360d70022806070101408c970001c0405022b0301b7002290a07010140818700228060701014901070000c0e0f08810201b70000c0e020281164dc7
  | 7, 1, 6 => 0xc0e8e028111a2670000c0e04478784a1b70000c0e5e02811241b70000d0a0701014281b70000c0405021f0365b70000c0e0202811be1b70001c040436878301b70000c0e4c02810da1b70000c0a0408094360a70000c040502248661b70000d0a070104c081b700228061a038080a0470000c643102040360a7000dc060707814081b70000c0e0f6f010da1b70000c0e02478643c1b7
  | 7, 1, 7 => 0xc0e1d0281036267002d004d902040301b7000080a04368cc301b70000c0e0202811c41b70000d040202810360a70000c0e0f49814081b70000d1c7602810208d70000d0a0202078360a70000c1e0502248360a70000c0e0270814081b70000c0e020c878362670000c0e0502041c01b70000c0e3a028103626700000060202810140d60000c0e2a020403c1b70000c04080281014267
  | 7, 1, 8 => 0xc540502040661b700119140301014081070022806e6038080a04700228060727814081070000c0e040f09436267001e8060701014081270000c040502041ca1b70000c04053b810362670005c0e0f02811241b70000c0e0202811c81b70000c0e02158403c1b70000c047602810362670000c0e080e810da1b70000d2a0202810da0a70000c0e020238c3c1b70011c060202810da1b7
  | 7, 1, 9 => 0xc040502230661b70000c0eb5010103c1b70000c040515840661b70000d0a0715014081b70000d380701014081070000c0e05022e84a26700204040502040301b70000c040508064365b70000c0e05022e44a1b70000dce0701014081b700228066e038080a0470001c04050207c301b70000c1e05020401416700228060701015241970000c04050c8cc362670001c04050206036127
  | 7, 1, 10 => 0xc0e04080784a1b700228060707814086d70000c0e020281124b270000c048702040661670022806e901014081070000c0a0408094365b70000c04050e010661b70000d0a0701014561b70000dd00701014081b70000c0e8e21010208d70000c0e02028103012700228060702811242570001c0427028115c1b70000c0a04128cc362670000c980502040142670022806020281014267
  | 7, 1, 11 => 0xc0e02028114e1270011d140307814081070000dd60701014081b70000c0e0202864142670000dd40701014081b700298060701014321b70000d6a0202810661b70000c0e6402811241b7002280e5302810201870000c0e05022604a1b7000000602028103e0a60000c0e0f028114e1b70000c047621010201b700000060202810240a60000c0e020281020a470000d0a070121c08167
  | 7, 1, 12 => 0xc1e0508064360a700118060202810da1b7002980607028104a1b70001c1e050206c582670000c0e4f02810da1b70b80c040802840360a80000c0e0202811de1b70000c0e0202811dc1b70000c0a0408094661b70000c0e02023b43c1b700228060202810200a70000c0e0f022483c1b70000c0405022a4360a70000c643102040661b70000c04050219d241b70000c0e020281036ec7
  | 7, 1, 13 => 0x1c041302040301b70000c0e0202bc0201b70000d0a0202078661b70000c1e0502248661b70000c0e0202810da0070000c340202810142670000c0e5302811241b70000c0e0f02811461b70000c98050206c142670000d62b002810362670000d6a0f02810360a70000c0a04081b0360a70000d0a07028104a1b7002280607010111e1e70000c0e0502094142670000d0a07190c4081b7
  | 7, 1, 14 => 0x264040502354360a70000c040502041ea1b70000c0e0f5b014201b70022806f401014081070000c0e0202811e61b700218040502040580a700171880202811241b7002146c0707814081b70001c040502248301b7002280607010103c2670001c040502041e42c70000c04050206cb68370000de202028101426700184060701014081270000c0e0207814081270000d040202810661b7
  | 7, 1, 15 => 0x607010103c1260000c0405020cc368370000c0e020284032b270000c0ef801014081b70000c340202810200a70000c0e0f028111e1b70181c1e05021b4360a80000808100f060360a70000c0e6402811181b70022806070101408b970000d2a07010140812700228060702840322570001ca605021b4301b70000c0e0202041ee1b70000c040502244360a70000c0e0202811ec267
  | 7, 2, 0 => 0xc0e8e028115c8d70001c0405021f0301b70000c0405022e8682670000c0e05020404ab2700228060701010201e70001c1e0561810201b70000c0e02438140812700228060202810205b700228060202810662670000c04050204014fa70000c1e05020ccf81b7000e50a0701014081b70000c04d902041f21b700080060701014081070000c0405021b4360a70000cdc0701020081b7
  | 7, 2, 1 => 0xc0e0202841f61b70000c0e02028102426700214040502060360a70000c040524040360a70000c0eb5078103c1b70001c04050c86036267002280607010140898700000060202810661260000c0e0f04010da1b70000c0e3201014081270000c0e020286436c270000c0e1d02811581b700218060202810142670000c0e0f02810362670000c0e0f080643c1b70000d9c0502368360a7
  | 7, 2, 2 => 0xc0e0202811b41270001c040502230301b70000c0e050209436c270000c0e0502138362670000c0e0f02bf0081b700228060202810203370000c0a04338404a1b70000c0405022a4661b70001c040515840301b70000c0404080d03c1b70000c0e0f028113e1b70000c0476028115c1b70000c1e053b810201b70000c040502324360a70000c0e0202810364d70000c1e7602810201b7
  | 7, 2, 3 => 0x2180e02020403c2c70000d0a070101408d7700080060701014081b70b80d0a07010200a1b80000d6a0f02810661b70000d0a0720814081b70000c0e05368644a1b70001c048702040301670022806072f01408107002280685038080a0470001c04050e010301b70000c340202810360a70000c1e0508064661b7002991403038080a0470001c0a0412860362670000c0e5302840321b7
  | 7, 2, 4 => 0x1dfe0502040301b70000d0a0701014321270000c0e4c020403c1b70000c0e02028102012700228060f02810200a700000060202864142660000cdc07010140800700171880202840321b70000c0e0202079221b70000c0405021b5fc1b70000c1c0502040360a70000c0e0202810581270000d0a0707814321b70001c1e0502041fa1b70001c042702811241b70b80c0e5e04014201b8
  | 7, 2, 5 => 0x11d140301014089270000c0e020281020cc70000d0a07028104a12700264040502354661b70000c0f0302810201b7000000605020941426600218040502040662c70000c0e020281024607001400e0f02810362670000c0e0502042041b7002282e0707814081070000c0e0f21010201b7002c40e2702810201b70011c07010101408107004000e0f02810201b70000c0405021b4365b7
  | 7, 2, 6 => 0xc0e0283010201b70000c126e01014081b70000d2a02020403c0a70000c040502084360a70011c0602020403c1b70000808100f0cc301b70000c9e0502040360a70000c040453878360a70000c0e05024144a1b7002190a0701014082c7000dc0607028104a1b70000c0ede021b44a1b70000d020202810362670000c0405020cd221b70181c040882010da1b80000c0e05022485a1b7
  | 7, 2, 7 => 0xc0e5e02810da1b70000e160701014081b7002080e0202810301b70000c0e025b810201670000c0e0202c2808127002140e0202078301b70000c0e02240403c1b70001c1e0502248301b70000e120202810201b70000c0e0249814321b70000c0e0f028107a1b70000cdc0202810360a70000c0405021b4661b70000e100202810201b70000c040549064360a70000c0e02028120e1b7
  | 7, 2, 8 => 0xc0e0202810243b70022806070143c0a0470011d4c0301014081b70000c1e05021b4360a70000c040508064141670000d0a02028105e1270000c3407010103c1b70022a1c03038080a0470000c0e0f028112e1b70000d9c0502368661b70000d0a0701014090d70000c0e93028104a1b70000c0e0202810361270000c0a0449094360a70000d0a0f028105e1b70000c0e0502042181b7
  | 7, 2, 9 => 0x14c0a0408060360a700228060707810201e70000c0e0202810371570000e2807010140812700228060202810ce1070001c047902042261b70000e240202810201b70005c0e0f02810da1b700228060701014091170000d620701014081270000c040502324661b70000c0f1001014081b70011c068501014081b7002140405020cc301b70000c040524040661b70022806073201408107
  | 7, 2, 10 => 0xc0e0202a9c321b700228060729814081070000c0e0f02810364d70000c0e0202c60081270000c0e02028c4081270000c0e028b814081b700228060701014da1970000c340202810661b70005c06020281014267002280e0202810302670000c0a0408094141670000e2c0202810201b70000d0a0701014901b70022806070101408c270000d3c0701014081270001c042702840321b7
  | 7, 2, 11 => 0xc0e3a02811241b70000d0a020281014267001180602020403c1b70029914030383c0a0470011d140301014201970031d1403038080a0470000c0e0202810248d700228060702810da2570000c0e4f020403c1b70000c0e8e02811248d70001e340502040301b70011c060202810200a70000e320701014081b700228060f0281020337000000e0202810301260000c040447878360a7
  | 7, 2, 12 => 0x80060701014081270000c047602811241b70000c0e0f028115c1b70000c0e5a02810362670000c0405020ce361b70000c0e1d02811241b70000c0e0f02810360d700228b8c401014081070000c0e050229c4a1b7002280e0202810201870001c0405022a4301b70000c0e0f02811581b70000cdc07010103c1b70022806850383c0a0470000c0e02490643c1b70000c0e0202810dab27
  | 7, 2, 13 => 0xc0e0f021b43c1b70000c04050219cda1b70000c0405020423c0a70001c040502474301b70000c9e0502040661b70000c0e04490784a1b70000c0e0f028102012700140060701014081270001c040502042381b70000c0e6402810da1b70000c04040f06c14267000dd1403038080a04700228060701378086d70011d140302810202570000c04053b811241b70001c1e0508064301b7
  | 7, 2, 14 => 0x228060202811240a70001ca60408078301b70000c04055e810200a70000c0e050228c4a1b70000c0e4a01014081270000c0e0502042421b70000c0e0202810372070b80c040502040141680000c0405022e8142670000d0a0727814081b70000c0405022e4360a7000080a04080d0301b70000c0a100c894360a70000cdc0202810661b70000c040549064661b70000c0e8e02810211f7
  | 7, 2, 15 => 0x64c02810142660001c980502040301b70000c0e0202a3c321b70001c040502244301b70005c060701020da1b70000d680f6c810201b70000c1e05021b4661b70000c040408078360a70000c0e020401020b2700264060701014081270000c0e2a02810362670000c0e5302810da1b70000c0e02028104a1270022806070124c0a0470000c0a0449094661b70000d1c020281014267
  | 7, 3, 0 => 0x2fd1403038080a0470000c120202810142670000d0a0701154081b7002140e5302810301b70000d020f02810201b70000c0e050223c4a1b70000c040502040152270000c0ea201014081270000c0e0f028103e1b70000c0e0f028103612700171880202810da1b70014c0a04080cc301b70001c0405021b4301b70000c04050c8ccf81b70000c040502260360a70000c0eb6028404a1b7
  | 7, 3, 1 => 0xc0e0202811c61b70000c0e02029e4081270000c0e02024943c1b70000c040447878661b70000cbc0502040360a70000d600502042481b700254040502040300a70000c040502042461b70000c04873b810201670011c040502040301b7000080a0453860360a70000c0e02028123e2670001c1e0502248362c700298060202810360a70000c0a04128ccf81b7002280e021381408107
  | 7, 3, 2 => 0x228060702810202d70000cec05020404a1b70005c1e0502040360a70000c0e08021b44a1b70022806070101408a770000c0e0502094362670000c0e100c8784a1b70000c0e02028124e1b7002280607011c00a1070001c040502324301b70000c04053b840321b70000c980502248360a70000c047602840321b70000c0f2601014081b70001c040524040301b70000d62b002811241b7
  | 7, 3, 3 => 0x80a040806014267002280607958080a047002280607950080a04700228060202840320a70000c04b702810142670000e520701014081b70000c040408078365b70000c980502040141670000d680701014081270000d0a0701014ae1b700228060701011241e70001c040502356501b70000c04040f0cc362670000c0e050227c4a1b70000c0a77020404a1b7000680e0202810301b7
  | 7, 3, 4 => 0xc040502040480a7002280605020404a0a70000c0405024bc360a70001c042702810da1b70022806020281124337004b80e0202810201b70000d0a07028644a1b70000c0e0221040321b70022806070101408a370000c0e0202810212d70000c0e0202842581b70000d0a0701014089070000c0405022e866267002280e0f02810201870000c0405022e4661b70000c0a100c894661b7
  | 7, 3, 5 => 0xc0e0202ccc081b70000cd20701014081b70000c0e0f02811241b70000e640701014081b70000c0e0202078142670000c0e020207836687002280607012d80a1070000d0a0202810365b7002980607010103c1b7000004003038080a0460000c0e42020404a1b7004c4060798014081070000c040408078661b700000061a01014080a60000c040502041640a70000c0e0f09810201b7
  | 7, 3, 6 => 0x11d140301014086d70000c0e029a014081b70001c042702920201b7001e8060202810142670000c0e0202811241270001c1e0508064362c7001b80e0202810301b70000cc80502040360a70001c040549064301b7001e80e023c840321b70000c040502260661b70000c0e5e020403c1b70000c120701020da1b7002fc8e0301014081b700118040502040301b70000d0a07010103c1b7
  | 7, 3, 7 => 0xc0e026f014081270005c0e0f020403c1b70000c0e31020426c1b70001c0a0449094301b700298060202810661b70000c0e05020f44a1b700228060202810667c7000080a040c06c142670000c980508064360a70000c0f3502810201b70000c0e05022489c1b70000c040802040141670000c04050206c14c270000c1e0408078360a70000c0e05021b45a1b700228060701014088f7
  | 7, 3, 8 => 0x2280607010140826700228060701040321e70022806071d014081070000d0a072f014081b70000c040502060142670000c0e0f02810f81b7004e8060701014081270000ca60502040360a70000c0e0202812721b70000d0a05020bc4a1b70000c0e0202812701b70000c0e1d02040361670001c1e05021b4301b70000c0e02028126e1b70000cbc0502040661b70000c040536864360a7
  | 7, 3, 9 => 0xd020209810201b700228060701014089f7001400e0f02811241b7002280602029dc081070000d0a0f02810360a70005c1e0502040661b70b80c0e080e814201b80022806023b014081070000c0e0f02864362670022806070e814081070000c0a0436894360a70b80c0e02040143626800228060701020086d70000c0405024ec360a70000c0e050225c4a1b70000c0e020281172b27
  | 7, 3, 10 => 0x4f0060701014081070001c040447878301b70000c04050229c142670022806020284032337000dc060202810360a70000c04de021b4360a70000c0e02020403cb270000c0e0f02811181b70000c0405020d0362670000c0f1a02810201b70005d0a0707814081b700000060701014081260000d0a0202810240a70000c0f2607814081b7002280607020403c257000080a0408060360a7
  | 7, 3, 11 => 0xc6c070101408127002280605020404a337002180e0202810582670000c0e64020403c1b70000c0e0202870081270000c0e020281020d77002280685038080a19700228060701014081070000c0e02a0010201b70000c0e0f43810201670000c0e02028127e1b7002991403038080a1970000c0e0202810213e70000c0e0f02870081b70000c0e02028127a1b70000d020202811241b7
  | 7, 3, 12 => 0x1c04040f0603626700228068503814082570000c0e8e02810da8d70000c0e4c02810362670000c0e0202810214370b81c1e05a1010201b80000c0e02028403212700228060701108081070000c0ece01014081270000c0e020207836c270000e820202810200a70000c04050204066b2700299140303814082570000c0e0502040d81b70000c0404338403c1b70000c0e020281024167
  | 7, 3, 13 => 0xc0e1d02810da1b70000c0e0202810de1b70001c0405022e8302670000c040502348360a70001c0405022e4301b70001c0a100c894301b70000cc80502040661b70000c0e05022b84a1b70000c0e05080649c1b70000c0e02368643c1b70000c0e3a02810da1b70000d0a070101408b270000c0e0202812881b70000c0e0502094360d70000c040f02810142670000c0e05022b04a1b7
  | 7, 3, 14 => 0x2280e0f02810202c70011c060202810362670000c0e020281024497002280e02028112418700228f407011e408107000080a04198603626700228060701014083d70000c0e04368784a1b70000c0405020cc36c270000d0a0732014081b70000c1e0408078661b70000d022a02810201b70000c04053b810da1b70000c047602810da1b70000c0e53020403c1b70000c0e05020404a127
  | 7, 3, 15 => 0x84e0502040360a70000c0e02020428e1670000006020207814266001718802020403c1b70001c040408078301b70000d040707814081b70000d68026c840321b70000d0202028ac201b70000c040536864661b70000d0a07078103c1b7000080a0408060365b70000c0405020428c0a70000c0e0202811221b7002280607a2814081070000d2a0202810142670b80c0e02040147a1b8
  | 7, 4, 0 => 0x118060202810202670000c0a0436894661b70000c0e0202812961b700228060202810da0a70000c0e0202842941b70001c040502260301b70000c048702810142670000c047602920201b700228060701014089770000c0405a4810200a70000ca60502040661b70000c0e0502042901b700228064c02810200a70000d0a07010103c12700228068501014082f70022806b15801408107
  | 7, 4, 1 => 0xc0e050209436127002980e0202810301b70000d0a0202810661270000c640202810142670011c060202810201b7000080a04080cc301b70000c0e02028129c1b70000d0a0f02810661b70000d020202840321b70000c047002840360a70000c0e02028129a1b70000d0a0729814081b70000e980701014081b70000c0e0202810210d70000c0e0202864361270000d68d9020404a1b7
  | 7, 4, 2 => 0xc0e0221120201b70003c0a0408060360a70000c040502540360a70000c0e02028129e1b70000d0a07011ac081b700170060701014081270000d0205020404a1b70000c0e0202811aa1270000c040449078360a7002140e0202810301b7000dc060202810661b70000c04de021b4661b700228060707814082670000c0e050207c4a1b70001c040502060142670000c0a04080b4360a7
  | 7, 4, 3 => 0xc9805021b4360a70000c0e024e814081270000d62b002810da1b70000c0e4f02810362670000c0e0f028127a1b70022806070101408ac70000c0405020b0142670000c0e2a09810201b70000c0e021e014081270000c04050228c360a70000c040502042a40a70000c0e0202812a21b700000060707814081260000c340701014081b7004e86c0701014081b70001c1e05021b4362c7
  | 7, 4, 4 => 0xc0e0502042a81b70000c0e0202810682670001c0427020403c1b7002280e0202840321870b80c0e0f04014201b80000c0405020bc361270022806070101408ae700228060707814081070000c0e2a02811241b70000c0e02098ac201b70000c0e0f02811521b700228060701014080d700118060202810362670000c0e0e02810201b70000c0e0202842a61b70b80c0e0204015581b8
  | 7, 4, 5 => 0xc04050223c360a70000c0e0209840321b70000c1e0502040681b70001c1e0502040375a70000c040502042b21b7002280e05020404a18700228060702810204e70000c0e02028102158700228060701010da1e70181c040802840362480000c0e02040140812700401140707814081070000c040502042ae1b7000dc060701014080a70001eac0502040301b70001eaa0502040301b7
  | 7, 4, 6 => 0xc0f5f02810201b70000c0e13020404a1b70001ca60502060362670000c0e04080785a1b70011d140301010201e70000cdc0701014081b70000c0e050236abc1b7000084e0502040661b70000c0e0202810421b70000c040502040155d70000d96070101408127005700e0f02810201b70000c0e0202810375b70001c04050204030b270000d0a0202810141670000c0e020229c3c1b7
  | 7, 4, 7 => 0xc0e05022484a1b70000c0408021b4360a700228a0070781408107000080a0433840301b70000c04050206c142670000c0f2a010103c1b70000c0f6002810201b70000c04100c878360a70000c047002840661b70000c740502040360a70000c0e0202810200070000c0e0f02811221b70000d1c0502040148d70022806b40136408107002140e0213814081b700228060202810da337
  | 7, 4, 8 => 0xd020202811521b70058c060202810142670001c040536864301b70000c04050227c360a70000c0a04080b4661b700228060701014081f700228060701014081270000c0e0f02810da1b70000d0a07011c00a1b70000c0405b1010142670000c3a0502040360a70000c0e0202811221270001c04050206036c270000d400701014321b70000c0f6102810201b70001c1e0408078301b7
  | 7, 4, 9 => 0x1c0a0436894301b70000d2a0f02810200a70011c060f02810201b70003c0a04080cc301b70000c0e05021b49c1b70000c1e050229c360a70000d680701070081b70000d0a07028105a1b70011d1403428080a0470000c0e0202810da1270011d4c8a018080a0470000c08100f094360a70000d620202810142670000c040449078661b700228068101014081070000ec8070101408107
  | 7, 4, 10 => 0xc0405020291a267002140e0202810301270000c0a0408100360a70000c0e02028102169700000040502060142660000c0e0f02811921b70000c0e0502094f81b7002140e0f02810301b700402d007010140810700310040502042ce1b70000c04058c010142670000c04050229c240a70000d0a0202864360a70000c04050228c661b70000c0e0202812cc1b70000eca0701014081b7
  | 7, 4, 11 => 0xdc0e0202810301b700298060701014082670001c04de021b4301b70000c044202040360a70000c0e0202810360070000c0e050c894362670000c0f010101408267
  | 8, 0, 0 => 0x6070101408b90db80000030381420191286dc008a0181c0405021b4370000181c048702810362680000c04050204124330dc000000303808081e0d899c0003038080a040806e8d0000181e540202810201b80000c0e0202810216b0dc0000695038080a040d89a00003670080a040806c150000b80c0e0202811241b80000c040502040360a0b4000076a038080a040806e0000303b10040502248370000181c0a04080784a1b8
  | 8, 0, 1 => 0xc0f6d0101408100dc00000030380808100f06dc00035a01c0405020416500023a28060202810201b800000060202810201b2db8000602028102033b606e000030380960050206c4d0004c81c040502040301b80000c04de0281020330dc0000695038080a040806e000004500c0e020281124e000000c0405020cc362670000c0e3201014081b134000060243814ee040806e000034281c040502248370000000c0e020281174267
  | 8, 0, 2 => 0xee0070101408100dc0000607190080a040806e000030381576040809437000b780c0e0202810201b80000c0e020281021520dc00006070781408101986e00007510080a040806037000b700c0e0202810201b80000c0e020281174920dc00274034281c04050206e000000181c04050226036e00018080a04080ccf81b80000c0e024381408100dc000f4030383c0a040806e000034281c04de02810370004500c0e0202810202f8
  | 8, 0, 3 => 0x22806070101408100f400006070101408108986e000000181cbc050204036e000000d0a0701014081b700000060701014080a133800b8030101408100d82a0008a4300c0e0202810210000181c040502041b61b80000c040502041aa1b0540010c03038080a045486e000005300c0e020281036e000181d9c02020403c1b80000c0ec40101420190dc0000607470080a044906e00003038080a040d8b04d0000000c040502040661b7
  | 8, 0, 4 => 0xd0a07670080a040dc0000609038080a044906e00003038080a040806ebb0005a01c040502040301b80000d0a0701014081b0b400000170383c0a040806dc0003038080a04084a03700001a146c0701014081b80005c06070281020250dc00006070101630045186e00003670080a04080cc3700001a140e0202870081b80000c040502040661b0b400006070101408100db76000000183c0a040806c14e0001ac40e8e02810201b8
  | 8, 0, 5 => 0x60701014081059380006070101408100505a000860181c0405021b4370005f00c0e0202810201b800001140303814081012b80006070101586040806e00003038c804050225c3700001a140e05020404a1b80000cdc0701014086d0dc00006020401408100d82a0000303a380a040806d1b0000181c0405020426c1b8000011403038080a100cb80006070101408920db0a00003038080a044906c1500001a140e0202840321b8
  | 8, 0, 6 => 0x228060202810201b0540000003038080a040db09c00000181c1e040807836e000000c04050219c201b700228060701015760408400006070101630040d89a00003b881c040502040370000181c0a045d0404a1b80000d2a070781408100dc0011403b401c040502042000000181cc8050204036e00038080a0408248301b80000c0e8e0101420190dc000b8030380808100f06e000035881c04050206c4d0000181c04055d040321b8
  | 8, 0, 7 => 0xe28070101408100dc00006b1038080a040806e000000181c04053686436e00038080a0408062e81b80000c0e0f4381408100dc000060701016e6040806e000030101408103686c15000b180c0e0202810201b80017006020281020330dc000060701014081b4689a00003b901c04050204037000018080a0408354661b80001c04de0281020180dc00000070101408180d899c000303a380a0408094370000181c0405b1010201b8
  | 8, 0, 8 => 0x140060701014081b134000f403038080a044906e0008a0b80c0e0202810210000181c040508064360a800000060702810da250db80006070102008100f06e001000181c040502040370000000c1e0502040661b70000c0e320781408100dc00000030394c0a040806dc005c01a140e0202810370004500c0ec401014081080000d0a070101408d50dc000069e038080a040806e000474500c0e0202810210000181c040502041fa1b8
  | 8, 0, 9 => 0xc04080281020330dc0014c8a0181c040502042000034a81c04050207c370004500c0f010101408108000006e03038080a040db800000303809bc043686dc00030381408101286c1500001a140e024e814081b80000c0e020281124330dc00000034281c040502049c00030481c0a040809437000000000602028101426600000b8c40101408100db80000070101408100c06dc000001a140e0f0281036e000181c1e050204036268
  | 8, 0, 10 => 0xd9685038080a040dc00000030380926050206dc00070101408100c5d8370000181eea0202810201b800000060202811241b05380114030380808100f06e00003038080a04083e43700003b38040502040301b80000c0e020281021470dc0000e020281020180d85a000034281c040802810370004c80c0e020281036268002280607010157a0408400006070101408250d89a0008a01a140e0202810210000181c040502248301b8
  | 8, 0, 11 => 0xc0f7a0101408100dc001140303a3804050204200000018080a04080282ce000181c040502040377980022806020281020330dc000060707815b2040806e000990181c040502040370003d00c0e0202811181b80005c060701014086d0dc0011403038080a045d04200607010200a040806c5920001de00e0202810201b80000c0ea201014081b1340000607bb8080a040806e00003038080a040806ded0000181d880202810da1b8
  | 8, 0, 12 => 0xc0e0202810201b094000008a0181c0405021b5c000303df40405020403700001a140e0202810da1b800218060202810201b05400006070103c0a044906e0017c0181c040502040370000001c042702810201b7001e806070101420190dc00006070101408107906e000030101408ba080d0370004500d0a0701014081b8005ec06070101408100dc000060202810206d1986e000034281c0405022443700053228060701014081b8
  | 8, 0, 13 => 0x4c406070101408100dc0011403038080a040802a000034a81c040502248370000181c040508064301b80000c0e020281021670dc00114030481c040502042000000181c04050229c36e000181f000202810201b80000d62070781408100dc0000607015fc0a040806e000000181c04700284036e0001ad00e020281036268001e806070281020250dc0000607015f80a040806e00003038080a100c8cc37000018080a0408078360a8
  | 8, 0, 14 => 0x6070101408a30db80006b4038080a040806e0000301014081019e08370000001c1e0502040301b70000c0e8e01014086d0dc0000607016040a040806e00003038090e0502248370000000c0f2a01014081b700000060202840321b05380006070781630040806e000000181c04044907836e000181c0405022e8da1b8001700e020281020180dc00000030381408101686dc000023a2806020281020e000181c0a0408094661b8
  | 8, 0, 15 => 0xc0e0202810da1b0540000607016180a040806e0000303dd41e050204037000018240e0202810da1b80000c0e05020404b850dc0000003038096c050806dc00860181c0404080783700003808100502040301b80000c0e8e0101490100dc0000607013000a040806e001840181c040502040370000181c04b002811241b8000000605020404a1b05380000030101408921986dc0003038c804050224837000c180c0e0202810201b8
  | 8, 1, 0 => 0x60701014081b13380000030380820190f06dc00000181c74050204036e00451e806070101408108002180685038080a040dc000060202810201e1986e000000181d1c05020411ae0001a540e0202840321b80026406070781408100dc0010c030101408101986e00003038080a04c39b4370000000c0405020ccf81b70000c0e0202811241b16400007780383c0a040806e000000181c04050223c36e00018080abb02040360a8
  | 8, 1, 1 => 0x624060701014086d0dc000000301014ee040806dc000303930040502040370009d00c0e0202810201b80000006023b01408100db80006070121c0a100c86e0008a0181c0405020406700001a540e05020404a1b80000c0e020281020ca0dc0000003038740a040806dc0017018080a040806c150004501c040502040301b80000d0a0701014081e0dc0000607010140810c406e000035001c040502040370000000c0e0204010da1b7
  | 8, 1, 2 => 0xc0e320281020250dc000008a018080a0408029c00033f81c040502040370000000d0a0701014321b70000d0a0202810201b0540000607670080a040d89a0000303a1c0a0408094370000000c040508064661b70000c0e320101420190dc0011403038080a04080620018b0181c040502040370000181f140202810da1b8000000607020403c250db8000607011c00a040806e000000181c04050227c36e00038080a04081b4301b8
  | 8, 1, 3 => 0xc0ece0101408100dc00006020281174100d82a0000301014081019e34370000181c040508064362c80000c0e02020403c1bc6400006b40383c0a040806e0007a0181c0405021b4370006980c0e0202810362680000006850381408250db80006b1038080a044906e000000181c04420204036e000181c0a0408094362680000c0e020281021240dc0000607012ec08100f06e000070101408100c06eb50000000c0a0408094661b7
  | 8, 1, 4 => 0x22806070103c0a040840000685038080abb0206e000000383c0a040806c58e000001c040502248301b70005c060701010201e0dc000007a03808f2040806dc00000181c0405020f436e0001a38040502040360a80000c0ec00781408100dc0000607012d80a040806e00003010157604080cc370000181c04058c011241b80000c0eb50101408100dc000060701014086d1986e0000303b100404080783700001e380e0202810201b8
  | 8, 1, 5 => 0x14006070101408920dc000b803038e80a040806e0000362a140e0202810370004500d2a0701014081080000c0e02020403d8f0dc0002e030101408101986e00000018080a043686c14e000181c04056c840321b80000006070101408970db80000032601408100d829c000001a140405020bc36e000000d62b002810201b70001c0405020405e180dc001a603038080a040806e00003038080a044906d1b0000181c0405021b4301b8
  | 8, 1, 6 => 0x22806070121c0a04084000060707b780a040806e000000181c1e050206c4ce004301c040502040301b80064406070101408100dc00006070101408100dc7e000170181cbc0502040370000181c0ad9020404a1b80005c0685038080a040dc00006090101408100d82a000004500c0e02020403ce000181f200202810201b80000d0a0701010201e0dc00006070121c08100d85a0005c0181c04050206c4d0000181c1e0502041241b8
  | 8, 1, 7 => 0xb80c0e0202d0808100dc80000a64500c0e0202811c0003038081e05021b4370002e00c0e0202810201b8002280607012c00a040840000607010140810af06e000004500c04050204066e004500c0e3201014081080026406070101408920dc00006070101174100f06e0016f4500c0e0202810210000181c0405022484a1b80000d62070101420190dc00006850101408101986e001920181c04050204037000038080a0408078301b8
  | 8, 1, 8 => 0xe020284032180db8000607510080a044906e000000181c0405022b836e000181c101d02810201b80000c04b702810201b05400000030383c0a040806dc008a0181c040502041b50000000c0e0202810360d70000c0e02ca01408100dc00006b10381408101286e00003038080b9302040370000181c040802810362680000006070101408ac0db800008a01a140e0202811c000303a38040408078370004500c0e020281020268
  | 8, 1, 9 => 0x14006070101420190dc00006090380808100f06e0000303b381e05020403700001a140e8e01014081b80000c0e0243814086d0dc00006070781408100d85a000000381408101286036e0001a38040502040661b800000060702810204e0db800000303808086d0f06dc008a0181c0405020405900001a140e0202811741b80000c0e058c01020250dc0000695038080a043686e000000181c04050204024e00018080a045d040661b8
  | 8, 1, 10 => 0xa0070781408100db8000e0202aec08100c06e000035a01c040502248370005f22806070101408108001e8060202810201b0540000607012c00a043686e000036581c040502040370000000d68026c810201b700000060202810da330db8000607190080a043686e0008a0181c053002810210004500c0e0202810362680000c0eb50781408100dc0032c03038080a040806e000030380808100f06c1500001e540e0202810201b8
  | 8, 1, 11 => 0xc0e05020404a1bbcc00132030381408101286e00003cc01c040502040370000181c0405021b4362c80022806070101408100dc00006020281020180d82a00003038080a040824437000018250a0701014081b80000006810101408100db8013203038080a100c86e00003cb81c040502040370000000c0e02028103e1b7002640607670080a040dc0000003038080a040d849c0003048080a04080cc370004500c0e0202b6408108
  | 8, 1, 12 => 0x114070101408100c38000607cd0080a040806e00003038080a040806eb50004301c040502040362c8002140e020281020180dc0011403038080b18020420008a0181c040518810210002e00c0e0f02810201b8004011403038080a040840033203038080a040806e00003038080a7908064370000181de20202810362680000c04050229c201b054000061a038080a040d89a0008a01ac40e0202810210000b81c040502040301b8
  | 8, 1, 13 => 0xc0e020401408ac0dc000f4030101408101986e000070101408ba08060370000181c04050204036fa80000006070104c08100db8000607788080a040806e00003038080b9c0204037000038080a0408063361b80000c0e02020403c330dc00006020781408100d82a000035a01c04050806437000018680e0202810201b80000c040502040661b2dc0011403038080a04082360015c0181c040502040370003d00c0e02020403c1b8
  | 8, 1, 14 => 0xc04050204066180dc00006070101630043686e00003038080a0408678370000000d400701014081b7000000602020403c1b053800079d038080a040806e000860181c04050206c4d00001a54040502040360a8001e80685038080a040dc0000e8e0101408100c06e000030383c1005020403700001ac40e0202810da1b80000d68070281020250dc0000003038080a044906dc00030380808100f060370004514006070101408108
  | 8, 1, 15 => 0x1c040502040301b0540000003038a80a040806dc00030101408100d8284d0000481c040502040301b80021806070101408100dc00006320101408100d82a000000181c0405021f036e000181c0405021b4368d80000d0a070101408180dc0011403038080a04082a2000033701c040502040370000181d9c0202811241b8000000e0202810da180db80114990181c040502042000030121c0a040806c150004500c0e020281020258
  | 8, 2, 0 => 0x607028104a1b13380c0e02044100a040806e400000181c04050223036e000181c05a002810201b80000c040502041b41b05400006070781408103686e00003038081e0408078370002800c0e0202810da1b80000c0e0202810219f0dc001140303a880405020420000001a1404050206c14e000181c04de02840321b80000c0e050204124250dc00114030383c0a040806e000000181c04050c86c4ce000181c040502041901b8
  | 8, 2, 1 => 0x22806b4038080a040840000003038c862040806dc00034281c040f02810370000000c0eb501014081b700264060701014086d0dc000060701014086d1286e0007a0181cc8050204037000018081e0502040661b80001d1c021381408100dc00006950380808100f06e000030101408100d8b01500098a28060701014081080000006070121c08100b38011403038080a7902042000000181c04050e01036e000181dbc05020404a1b8
  | 8, 2, 2 => 0x6070781408920db8000607028102025d106e0000303b1004050206c4d00001a152a0701014081b80000c0e0258010201e0dc000000301010201e1986dc0003038c8040408078370000181d9c0202840321b80000c0e024381408980dc0000607510080a043686e00003038080a100c86c2d0002e00c0e0202811241b80000d2a020281020330dc00007a1038080a040806e000000181c0a040809436e000181c0487020403c1b8
  | 8, 2, 3 => 0x11c06070101408100dc0011403038080a040824a000070101408101986037000018080a04080cc362680000c0e0202810201bc64000060202d8808100d82a00003190080a04080cc3700001a140e0243814081b80000c0e0f02810202f0dc000f4070101408100c06e0000303b380a0408094370000b80c0e020281036268000000682038080a040db80006070281020250d85a000030121c0a04080cc370000000d0a07010103c1b7
  | 8, 2, 4 => 0xc040518810201b0540000685038080a046d06e000860181c1e0502040370004500c0e026f01408108000011403038080a041338034603038080a040806e000035a01c0405021b437000018080a0408368661b80000d0a0701014081b13400006c5038080a040806e00003038081005022483700001ac4040502040360a80000006850101408330db8000685038c804050206e000030380808100f06c59000b180c040502040360a8
  | 8, 2, 5 => 0xb80c0e0202810201b0b480006070101409a70806e00003038080a045d06c4d0005300c0e0202810201b80000c0fa60101408100dc0000685038080a040d8b2000000000c0e020281024c00018080a040806c148d80000c0e0202e9408100dc00006070101408100dc7a000990181c9e050204037000000080a0408060360a70000c0e0f02810201e0dc00006020281020330d8b2000030380808100f69037000018080b1802040360a8
  | 8, 2, 6 => 0xf50070101408100dc000000303ad41e050206dc000347008ec0502040370002e00c0e05020404a1b80000d68070102008100dc00000030383c0a100c86dc00170181c0405020f4370002800c040502040360a80005c0607010200a100dc0000607470080a040d89a0008a0181c0405022483700000228060701014081070000006070101408a90db8000685038080a040806e0005c0181c040508064370000181c04050204014268
  | 8, 2, 7 => 0x132070101408d50db800060701014081b0509a000004301c04050204058e00018240e02028103626800264060202810201b05400006020281020250d82a0000303a38040502040370004300d020202810201b80000c0e0202810201b914001140303b3804050204200003038080a04d50403700001ac40e02020403c1b80000c0e020281125a90dc0011403038080a040805a00003038080a045d040370000000c040502040681b7
  | 8, 2, 8 => 0xd440202810201b0540000607d68080a040806e0000358a140e0202810370000000c0e0202810da1b70000c0e02020403c1b46c00006070781576040806e00003038200a0408094370000001c040408078301b70000006072601408100db80006074700884040806e00003588080a04080cc370000181c0a0408097581b80000006070101408910db80006070146008100f06e00095038080a040806037000d580c0e0202810201b8
  | 8, 2, 9 => 0xd0a070101630040dc00000034a8080a0408029c00000181d9c050236836e00018080a7902040360a80000d0a070101462040dc000a0030380808100f06e000002380c04050204036e00000080a04080cc301b70001c64020281020180dc00000030101408a70d829c0003038080bae0204037000018080b1802040661b80000c04051881020330dc000069e4281c04050206e000070121c0a04080603700001c510a0701014081b8
  | 8, 2, 10 => 0x21806070104c08100dc0011403038080a040835600050018080a04080cc370000181c04040807b5e1b80000c0e0202810201b12400114030381408101286e000034281c04050206d1b0000000c0e0202811921b70000c0ece01014086d0dc0000607010140810c386e000004281c04050206036e000b80c0e0f02810201b80001c040502040301b1340011403038080a100c86e000030101408101986d1b0000181c04050204036c28
  | 8, 2, 11 => 0x114030383c0a04083800000301014081005099c01890181c040502040370004300c0e0202811241b80000c0e025b81408100dc00006850383c0a040806e0005001a140e020281037000018240e0204014201b800264060701010201e0dc00007b0038080a040806e0000303814081036894370000181c0404080784a1b80000d680202810201b05400000030d01c04050206dc0003038080a040806d650004517006070101408108
  | 8, 2, 12 => 0x2280607010200a0408400000030393c0a040806dc000303ec8040502040370004c80d0a0701014081b80000c0e0202810201b2dc00006070781408ba0806e000034281c040502094370000181c0405020cc362680026406020281020330dc00006075100808100f06e00003010140810128cc370000181c04080204036168001e8060701014081b1340000607c50080a040806e0000303ec40405020403700001a140e020281020128
  | 8, 2, 13 => 0x6d006070101408100dc000b803038080a043686e0000301016300433840370000181c04050224b661b80021806071501408100dc000f403038080a040806e0000303a380405022b83700001a88040502040661b80000d68070101408b90dc00000033701c04050206dc000303a381e0502040370000000c0e0202a48321b70000c040502041241b05400006070101408180d89a000002300c04050204036e00038080ad902040301b8
  | 8, 2, 14 => 0xd0a0701014f2040dc00162070101408100c06e00003260080a040806c150000181c0a04080bc4a1b800000060707814086d0db80006b40380808100f06e00003db81c04050204037000018080a7902040661b80000d0a0701014081b0940010c03038080a2b0806e000000181c0a044909436e0001809bc0502040360a8006d806070101408100dc000000301014081b05099c0003038080a04496d43700001a140ea201014081b8
  | 8, 2, 15 => 0xc0e02028114e100dc00006070103c0a040d89a001ba0181c040502040370000181c040802810da1b8006e406070101408100dc00006070101420190f06e00000018080a040806c14e00038080b1802040301b80000d68020281020330dc0000741038080a040806e0008a0181c040502040db0000181c1e0502040360a80021806070101420190dc00000072981408100c06dc00030481c1e0502040370000181c040502043701b8
  | 8, 3, 0 => 0x303808088f0f06dc00860181c0a04080943700001ad10a0701014081b8
  | 9, 0, 0 => 0x1c040502040301b70181c04058c010201b80181c040518810201b801ac40e0202810201b80181c04056c810201b80181c040502040362c80181c040502041b41b80000d0a0701014081b70181c040502040362680181c04b002810201b80000c040502040661b70181c640202810201b80181c048702810201b80000c0e02020403c1b701a540e0202810201b80181c040f02810201b8
  | 9, 0, 1 => 0xc0e0f02810201b72e00c0e0202810201b80181c040502041aa1b80181d9c0202810201b80181c040502040361680000c0e0202810201b70181c04de02810201b80000c0e0202810362670181c040502041241b801ad00e0202810201b80181c04053c810201b80181d440202810201b84c80c0e0202810201b80181c0405020404a1b82800c0e0202810201b80181c040502040368d8
  | 9, 0, 2 => 0x181d1c0202810201b80181c0405022e8201b8002280607010140810701a140e0202810201b80b80c0e0202810201b80181d880202810201b80181c04055d810201b80000c0e05020404a1b70000c0e0202840321b70181c0405020403c1b84300c0e0202810201b80181c0405020405e1b80000c0e0202811241b70181c040502040da1b84500c0e0202810201b80181c040802810201b8
  | 9, 0, 3 => 0xc040502040360a70181c040502040301b80181c040502040661b83d00c0e0202810201b80181c040502040360a8018240e0202810201b80000c0e0202810da1b7
  | 10, 0, 0 => 0xc0e0202810201b7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 58
  | 6 => 67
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
  | 0, 0 => 0xfff000003ffffc003ffff00fc000000000003f0003c0000000003f00000ff07e00ff003f3fc3cf9038f8000e0fe1c0f0f038fc3f3e7fffff000000003fffffffc000000fc000fc0fff803f0003c03ffc0fe03ff8000e0fe1c0fff03ffffffe700000fff1c01c000000000000000
  | 0, 1 => 0xfc000000000003f0003c00000000fc000fff000003f0003c00000000000000001c01c00000000000000003f000000000000ff003f3fc3c00fc0000001c01c3f0003c0000000000000fff00000000000000000000038f8fffe0fe1fffffc38fffffe703ff8000fffffc0fff03ffffffff
  | 0, 2 => 0xfffff000e0fe1fffffffffc3f3e703f00000ff07e000000000000000fc0e6000000003f0003c00000000000e0000e0f8180f0f030bc3f3e703f00000ff07e00ff003f0000000e00e6fff1ce1d80000000000000003f00000ff07e000000000000000e00e6e381ce1db8cccb36b332ad5
  | 0, 3 => 0xe00e6e381ce1db8ccc8003332a00fc0fffff00f81ff00ffc0c03c30600000000fff80000000003ffc0fe000000001c01c00ff00363fc3cd1fffffffffffffc00000000000000e00e6fff1ce1dbffffc003ffff00fc707fff1f01e3f0f0fc703c0c1800000ffffffffc00000003ffffff
  | 0, 4 => 0xfffff000000003f0003c00000000e00e6e381ce1d80000000000000003fff03f0007fc0fffc3fc003f01fffff000e0fe1c00000000000000000000001c01c00cc00003302800e00e600000e01bfffff36bc3f3c500000fff1c01c00cc003633028d11ff19000e31e27ffffffffffffff
  | 0, 5 => 0xe380000038ccc8003332a00e00e6e381ce1db8000300000000003fffffffffffc0fffc3fffffffffffff00000000000000000000000038f8000e0fe1c0f0f038c000000fc000fc0fff803f0003c00000000fc0e6e381ce1dbf0003c0000000000000e38000003ffffc003332a00
  | 0, 6 => 0x1ff191c7e31e27ffffffffffffffe00e6000000003fffff368000000038f800000e0180f0f038c00000000000fff0000038ccc8003332a00fffff000fffffc00003ffc0000fffff00fc0ffffe3fff03ff3fffcff00000000ff000000000003fc00f8000e0fff1ce1d800000000000000
  | 0, 7 => 0xe3f19e071ce627833370973315d4000e0000e0f81800000003c3c0e6e00e600000e01b8cccb36b0322c5e3fe6fffffe7f80ff003f3fc3cf9000000001c01c000000000000000fc000fc0000003f0003c03ffc000fc0e6000000003ffffff68000000fc000fc0fff9c3f0003c03ffc0fe
  | 0, 8 => 0xfff000003fffffffffffffffffff000fffffffffffffffffffffc000fc01ce003f0003c00000000fc000000000003f0003c0000000000000fff00000000003ffc0000ff03f00000ff07e000000003fc00f8fc000fc01ce003f0003c03ffc0d403ffffff0007fc0fffc3fc003f01
  | 0, 9 => 0xfc000e001ce003f0003c033300d403fff0000000000fffc3fc000000fc0e6e381ce1d800000000000000fc000ffffff803f0003c03ffc0fe03f00fff00f81c0ff003f003c306fc0e6ffffff9dbf0003c03ffc0fee0000fc01ce00000000000000000038f8000e0fe1c00000003c3c0e6
  | 0, 10 => 0x38f800000e0180f0f038fc3f3c51ff191c7e31e2473337ffcccd5ff03f000001c01c00ff003f3fc3cd1fffff000e3fe3ffffffffffffffffc000ffffffffff0003c03ffffffe00e61c7e31e278cccb368ccd52a000ff03fff001c000fc00ffc03f8ffffffc0fff803ffffffffffc0fe
  | 0, 11 => 0xff01c000000003fc00f8fc000000e0f803f0003c03c3c0e6fc000fc0000003f0003c00000000ffffffff000003ffffffffffff00fffff000fffffc00000000000000fc000e001ce003f0003c00000000000000001c01c00ff00363fc3cd1e0000fff1ce1c000000000000000
  | 0, 12 => 0xfff0000000f0f0003c3f300fc0ff00000f81c0ff03c0ffc3c0600000000ffffffffffc0000000fffc000000ff0003f0003c03fc00f8e00e6e381ce1d873334c94ccd52afc0e6fff1ce1d800000000000000ffffffff1ce1dbfffffffc000000e00e600000000000000000000000
  | 0, 13 => 0x1ff19000e31e2400003ffc0000ff00000fff1c01c3ffffc363ffffd1000000001c01c00cc003633028d103fff0000007fc0fffc3fc003f0100000000ff01c00ff00363fc3cf9fc000ffffff9c3f0003c03ffc0fe00000fff1c01c3ffffc003ffff00fc0fffff1cf9dc00000000000000
  | 0, 14 => 0xfff0000000ff00003fc3c0000000fff000003f0000003ffc000fc000fc0fff8000fffc3fc003f011ff19fffe31e27ffffffffffffff00000ff8000003fccc8003ffea00e00e6fff00e01800000000000000fffff000fffffc73337ffcccd5ff03ff8000e0fe1c0fff03ffc3f3e7
  | 0, 15 => 0x3f00fff000003ffffc3f3ffff0003f000001c01c00ff003f000000003ffffc00007fff00003ffffc001e00e60001ce1d8000033680000d5fffff00000000000000003fffffffffff000ff07e3fffffffffc3cf903f000000000000ff003f000000003f00000ff07e3f00ffc0c03c306
  | 1, 0 => 0xfffffffffffffc0ff003f3fc3cf9fffffffffffffffffffffc000000e00e6fff1ce1dbfffff36bffffd51ff19e38e31e278ccc8c97332a2ae00e60001ce1d8000000000000001ff19fffe31e27ffffcc97ffff2a00000fff000003ffffc000000000e00e6fff1c01c000000000000000
  | 1, 1 => 0xfc0fffff1cf9dffccfff6f33ebd7fffffffffffffff0003c03ffc0fefc000fc0fff80000000000000000e00e60001c01c38cccb36b3028d100000fc01c01c3fcc00363ffe8d100000000000003ffffffffffffff000000001c01c00ff003f3fc3cf900000fff000003ffffcc97ffff2a
  | 1, 2 => 0xe0000e001ce1c38cc033633328d5e00e6fff1ce1dbfffff36bffff00ffffffffffffffffffc003ffff00e00e6fff1cf9df8cccb36b33ebd7e00e6e381ce1db8ffcb36bff3ed51ff191c7e31e2473334c94ccd52a1ff19000e31e2400000c9400002afc0e6ffffff9d800000000000000
  | 1, 3 => 0xffffffffe3fe3ff33ffc9ccfd72efc0e6ffffff9dbffffff6bffffffe0000fc01ce003f0003003ffc0d400000000000003fffff36bffffd51ff001c0e31e2073300c90ccd42a038f8000e0fe1c0f0f038ffffffffffffe381ce1dbffffffff332ad5e00e6e381ce1d80cc003633028d1
  | 1, 4 => 0xe00e6fff1ce1db8cccb36b332ad5e00e6e381ce1dbffffffffffffff00000fff000003ffffffffffff00e38feffffcffdc00000000000000e00e6e381ce1d80c0c030b0322c5ff8f8fc0fffe1fff0f3f8ffff3fffc0e6fff1ce1dbffffff6bffffd5e00e6e381ce1dbfffff36b332ad5
  | 1, 5 => 0xfff191c7e31e27f3337c94ccd52ae00e6e381ce1db800030033300d4e00000001c01c38cc033633028d1000e00001ce1d80ccc036b332ad5fc0fffff00f81ff00ffc0c00000003f00fffe30623ffffc093ffff28e00e6e381ce1db8cccb368000000000000000000038cccb36b332ad5
  | 1, 6 => 0x3f00fffff07e00ff003f3fc3cf9038f8000e0fe1c0fff038fffffe7fc0e6e381ce1dbfcccbf6b332ad503f00fffff07e3ffffc3f3fffff9ffffffffff07e00000000000000003f00fffff07e000000000000000fc000ffffff803fffffc03fffffe00000fc0000003f0000003ffc000
  | 1, 7 => 0xe00e6fff1ce1dbffffffffffffff03f00000ff07e3ffffffffffffff000000000000000ff003f3fc3cf9e00e6fff1ce1dbfccff36b33ebd5e38fee38fcffdf8fcfb3eff3fbf7ffffffffffffff8cccb36b332ad500000e381c01c38ccc8363332ad1e00e6e381ce1d800000000000000
  | 1, 8 => 0x1c01c3ffffffffffffff1ff19000e3062073334c94cc1428e38feffffcffdffffff3effffff700000000000003ffffc000000000fffff000e0fe1c0f0f038fc3f3e71ff191c7e31e2400000000000000000000001c01c3ffffc3633028d1fffffffffffffff0003c00000000
  | 1, 9 => 0x38f8000e0fe1c0fff03fffffffffc0e6ff8fff9dbfcccbf6bffeaff1ff191c7e31e2470000c00ccc02affffffff1ce1d800000000000000e3fe6fffffe7fbfffff3fbfffffdfc007fff000003f000fc0000000003f00000e3062003300090cc1428000000000000000fffc3fc003f01
  | 1, 10 => 0xfffffffffffffc00000c9400002a00000fff000003f0000000000000e00e60000000038cccb368000000fc000fc0fffffff0003c03ffc0fffffffe381ce1dbfffffffc0000001ff19000e31e2473334c94ccd52afc0000001c0003f0003c033000d000000fff000003fffff36bffffd5
  | 1, 11 => 0x1ff19007e31e2403334c9400152ae3fe6e38ffe7fb8ffcb3fbff3efdffffffff0000000000000000000000000e381c01c0000000000000000000000000000073334c94ccd52ae0000e001ce003800030033300d4000000000000000ff00003fc3c00e00e6e381ce1db8ffff3ff333fd5
  | 1, 12 => 0xe0fff1ce1dbffffc36bffffd5e00e6e381ce1dbfffff36bffffd5fffff000fffffc000033680000d5e00e6fff1fe1fb8cccb36b3f2eddfc0fffff1cf9df8cccb36b332ad5fc0ffe381cf9df8cccbf6f332ad7000e00001ce1d80fff036bffffd503ff80000007fc0fff03fc003f01
  | 1, 13 => 0xfffff000e3fe3c00003c9c00002e1ff191c7e31e2403030084c0d122fc0ffe381ce1dbfccfff6f332ad5ffffffffe3fe3c00000000000000e00e6fff1ce1dbffffc30bffffc5e00e6fff1c01c3fffff36bffffd100000fff000003fffffc03fffffee00e60001c01c3fffff36bfc3cd1
  | 1, 14 => 0xfc0fffff00f81ff0003c0003c006038f8fffe0fe1c00000000000000fffff000fffffc00003c000000fe00000fff000003ffffc3f3fffff9e00e6e381ce1db8cccbfff332aff0000000000000000000003fffffffc0e6ff8fff9dbf0003c03ffc0fe038f8000e0fe1c0fffc3ffc3ffe7
  | 1, 15 => 0xfc000fc0ffffe3f0003c03fffcff00000fff0000000cc0000330280000000fff1f01e0000000003c0c18000000001c01c00cc003633028d1fc707fff1f01e3f0003c003c0018fff00fc0ffffe000000000000000fc0ff00000f81c00003c0c000006e00e6e381ce1dbffffc000000000
  | 2, 0 => 0xe00ffe3f1ce1df8ccff36f332bd503f00000ff07e00fffc3fffc3ff9e00e6e3f1ce1db8ffff36b333fd503ff80000000000fff03fc000000fc000fc7fffe27f0003c03ffd5fe03fff00000061c0fffc3fc00330100000000000003ffffc003ffff00fffff000000003ffffffffffffff
  | 2, 1 => 0xe00e6e381ce1db8ffcb3fbff3efde00e6e381ce1dbffffffff332ad5e3fe6fffffe7f80000000000000003fff0380001d80fffc3fc002a011ff19fffe31e27ffffc003ffff00e38feffffcffdc0f0f038fc3f3e700000fff000003fffffc0fffff0600000fff000003ffffc3ffffff01
  | 2, 2 => 0xe00e6fff1ce1dbf0003003ffc0d400000fff000003ffffc003ffffff1ff19000e31e2400000000000000fffffffffffffffffff36bffffd500000fff00f81c0000000003c30600000fff000003fffffc73ffff18000000001c01c38cccb36b332ad5e0000fc01ce1c3fff03363fffcd5
  | 2, 3 => 0xfc000ffffff80000000000000000fffff000ff07e000000000000000e00e6fff1ce1db8cccb36bffffd500000ffffffffc00000003ffc0fe000000001c01c0000003600000d1fc000ffffffffff0003c03ffc0fee00e6fff00e01bfffff36bffffc5fffffffffffffc0f0f038fc3f3e7
  | 2, 4 => 0x1ff191c7e31e2403300090cc1428fc0000001c01c3fcc03f633028d1fc0e6ff81cf9dbfcccbf6b33ead703fff0000007fc000003fc000001fffff000fffffc000003f00000f903ff8000fffffc0000000000000003fff0000007e00fffc3fc003c011ff19fffe31e2400000000000000
  | 2, 5 => 0x1ff19fffe31e2473334c94ccd52afffff000000003fffffffc003f01fff00fffffffe000000000000000fc707fff1f01e3f000fc70000018e00e6e381ce1dbfcccbf6bffeaffe00e6ff81ce1dbfcccb36bffead5e00e6fff1ce1dbfffff368000000000001c7e31e2400000000ccd52a
  | 2, 6 => 0xe00e6e381ce1dbfcfcff7b3f2edd000ff03f00001c000fc00c000300fc000fc0fff803f0003c03ffffffe00e6ff81ce1dbf0000003ffc000e00e6fff1ce1d80ff00363fc3cd1e00e6fff1ce1dbfffff003ffffd4fc000fc0fff803ffffffffffffff00000000000003f0003c03ffc0fe
  | 2, 7 => 0x1ff191c7e31e2473334c94000000fffffffffffffc00003c0c00000603f191c7e31e2403334094ccd52afc0ff00000f81fffffffffffffff00000e381c01c00cc003633028d1ffffffff1ce1dbffffffffffffd51ff191c7e31e2400000c94ccd52ae00e6fff1ce1d80f0f030bc3f3c5
  | 2, 8 => 0x3f00ffc0c03c306fffffe381ce1d800000000000000fc000000000003f0003c03ffc0fe1ff19000e01e0473334c94c0d122fffff000fffffc0000000000000003f00000e006000ff003f3c030e103f00fffff07e3ffffc003ffff0003f00000ff07e00ff003f3ffffff
  | 2, 9 => 0xfc0e7fff1ce1dbfcccff6b332ad5e00e6e381ce1db8cccb36bffffff03f001c7e3062073334090ccd528e00e6fff1ce1dbffffc363ffffd103f18000e31e2403330094ccd52afc707fff1f01e3f0f0fc7000000003f00000ff07e00ff00003fc3c0003fff03f0000000fffc3fc003f00
  | 2, 10 => 0xfffff000fffffc00003ffc000000fc000ff8fff9dbf0003c03ffeafffc000ffffff803f0003c03fffffe03fff03f0007fc0fffc3fc000000fc007fff1f01e3f000fc003c0c180000000000000000003ffc0000ffe00e6e381ce1dbfccfff6f33ebd7000000001c01c00cc003633028d1
  | 2, 11 => 0xfc000ffffff9e3f0003c03ffccfe03f1900700062403334094001500fc0e6ff8fff9d800000000000000fffff000000003fffffffffc3c00e00e6ff81ce1d80000000000000000000ffffffffc00000000000000fffff000fffffc0000038c0000e7ffffffffe0fe1c00000000000000
  | 2, 12 => 0xfffffc000000000000ff1ff191c7e31e2473334000ccd500e0000fff1ce1c3fffff363ffffd500000000000003ffffc3f3fffff9ffffffff000003fffffffc000000038f8fffe0fe1c0f0f038fc3f3e7fc000ffffff81ff0003c03ffc3fefc007ffffff803f000fc03ffc0fe
  | 2, 13 => 0x38f8000e0fe1ffffffffffffffffffffe38fcffdffffffffff3fbf7ffff8fc0ffffffffff3ffffffffffffff00000000000003ffc000000fc7070001f01e000003c70000018e0000fff1ce003fffff003ffffd403ff8ffffffffc0000000000000000000000000003fffffffc000000
  | 2, 14 => 0xff8feff8ffffdfffcfbfeffffbff00000fff00000000000003ffff00fff00000ff07e3fff03ff3fc3cf900000e381ce1d800000003332ad5ffffffffffffff8fcfb3eff3fbf7038f8000e0fe1fffffc38fc3f3e700000fffff0003ffffc003fffff8ff8f8ffffffe1fffffff8fffffff
  | 2, 15 => 0xffffffffffffff8ffcb3fbff3efdfffff000ff07e00ff003f3fc3cf9ffffffffffffffffffc000000000ffffffc0fffe1ffffffffffff3ffffffffc0ffffe3fffffffffffcfffff00fc0ffffe3f0003c03ffc0fe03fff03f0007fc00000000000000fc000fff000003fffffc03ffff00
  | 3, 0 => 0xfffffffffffffc0cc003633028d1fffffffffffffff0000003ffc000000e60380001d80ccc8368002a01fffffffffffffffffffffffc3cf9ffffffffffffffffffffffffc0fe03f00000ff07e0000003f00000f9e3ffee38ffffff8fffb3ffffffff03f00fc0ff07e3fff003f3fffcf9
  | 3, 1 => 0xfff000003f00fc00003c30003ff8fffffffffffffc3fffffffffc000000fff80000003c000000fefc0fffff00f81c00000000000000ffffffffe0fe1fffffffffffffe7fc000fc0fff9c3fcc03f63ffe8fffffff0001c01c3ffffffff3028d100000000000003f0f0fc703c0c18
  | 3, 2 => 0xe00e6fff000003fffff36bffff00ffffffffffffffffffffff332ad5ffffffffffffffffffc38fffffe7fffffffffffffc0fff03fffffffffffffffffffffc0ff00003fc3c00fffffff8fff9dbffffffffffeafffffffe38ffe7fbffffffffff3efdfffffffffffffffcccbf6bffeaff
  | 3, 3 => 0xffffffffffffff800030033300d4ffffffffffffff8cccb368000000fff00fffffffe3fffffff3ffffff03ff8000fffffc0f0f038fc3f3e700000000ff07e000000003fc3cf9ffffffffffffffff0f3f8ffff3fffffffffffff803fffffffffffffefc000ffffff803ffffc003ffff00
  | 3, 4 => 0xfffffe381ce1db8cccb36b332ad5fffffffffffffffff03ff3fffcfffffffffffffffc0ff003f0000000fc0ff000000003f00ffc0c000000ffffffffffffffffffffffffff000000003f0000000fffc000003f00ffffffffffffffffffc3f3fffff9fff00fc0ffffe00ff003f3fc3cf9
  | 3, 5 => 0xfc000fc000f803f0003c0003c006fffffffffffffc00000003fc00f8fc000ff8fff803fcccbc03ffeafe03f000000007e00ff003f0003c01fffff000fffffffffffffffffffffc0e6ff8fff9db8cccb36b332ad51c0001c0e3180070000c00ccc02affffffff000003ffffc003ffff00
  | 3, 6 => 0xfffffffffffffffffffc03fffffefffff000ff07e3fffffffc0000001ff1900000000073334c94000000ffffffffff07e3fffffffffffff9000001c700000073334000ccd500fc000fc0fff803fff03c03fffcfefffe6ff8fffffbfffcbffbfffeff03f00000ff07e3ffffc3f3fc3cf9
  | 3, 7 => 0xffffffffffffffffffffffc3f3e7fffffe38000003ffffffff332a00ffffffffffffff8ccc8003332a00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x92495fff494cb7ffffc003ffff00fffff924929103fffffffd55407e4bf22492ff27e92ff02bf3fc3cf9278f8249e4fe5c9f0f178fc3f3e7fffff924929103fffffffd55407efd248fc0fff803f5553dbfffc0fe6fffa6dbfffffdbfff3fffffffffd2db7fff7d6ffe4aaac242aabf81
  | 0, 1 => 0xfd248900929003f5553dbd55407eff6ddfffdbdcb7fffffdbfffff7e409224103c23c8088002422028814bf22492db05a12ff02bf3fc3c78fdb6ad10beb3cbfdd53fff7568ff92495fff494cb64aaac002aabf00b7cfdfffedfeffffffd78fffffe76fffa6dbfffffdbfff3fffffffff
  | 0, 2 => 0xfffffb6df6ff5fffffffffd7f3ff4bf22492ff27e80aa00242a83c81fffff924929103fffffffd55407e278f8249e4fe5c9f0f178fc3f3e74bf22492ff27e92ff02bf3fc3cf9f2df7fff7deffe4aaac242aabf814bf22492ff27e92ff02bf3fc3cf9e09e6e383ce3db8cccb36b332ad5
  | 0, 3 => 0xe09e6e383ce3db8ccc8243332a81b40ddb6d00d816d00fd40c03c3066d2486c0fff801b5553dbfffc0fe42d224927d27e92ff02363fc3cd1fffffffffffffe4aaac242aabf81f2df7fff7defffffffc243ffff81d8707db61b01a360f0e8703c0c18000006db6d6efc00000002aabf81
  | 0, 4 => 0xfffff924929103fffffffd55407ee09e6e383ce3da08888242222a8102db703f0007fc0aaac240003f01fffffb6df6ff5e4aaac24282b381409224103c23c90cc00243302881f2df7b6d74ef5ffffff36bd7f3d5d2db7fff7d6fff4eeae363babfd10d208000821001b5553dbd55407e
  | 0, 5 => 0x80084e380840938ccc8003332a00e09e6e383ce3db8cccb36b332ad502db76ff6d6ffc0aaac242aabf81fffff9249291024aaac240000000278f8249e4fe5c9f0f178fc3f3e7fd248fc0fff803f5553dbfffc0fefdbeef38bef3dbfdddbfff776aff92495f3c084093ffffc003776a00
  | 0, 6 => 0x1f6191c7c31c25f7777dbdddd57ef2df7924108103fffff369554054278f8249e4fe5c9f0f178fc3f3e792495fff494cb7ceeec003bbbf006db6a000b6b34800003ffc0000fffff6afd2ffffebfff53ffffffcff49200480ff2001255029b3fc00f8f2df7fff7deffe4aaac242aabf81
  | 0, 7 => 0xe2451e073ce4278666712b3315d4278f8249e4fe5c9f0f178fc3f3e7e09e6a2834e35b8cccb36b1322d5fbff7fffffefff6ffaebf3febff942d224927d27e80aa00242a83c81fd248fc0dbd803f5553dbfffc07efffff924929103fffffffd55407efff6afd2ffffebfff53ffffffcff
  | 0, 8 => 0x92495fff494cb7fffffdbfffff7e6db6a000b6b349b5553ffd5540fffd248fc0fff803f5553dbfffc0feff6dd924929003fffffdbd55407e92495fff494cb64aaafdbeaabf7e4bf22492ff27e92ff02bf3fc3cf9fd248fc0fff803f5553dbfffc0fe92db7fff494ffe4aaac242aabf01
  | 0, 9 => 0xfd248f00bef003f5553dbf7740fe02db70240001000aaac240000000fdbeef38bef3da48888242222a81ff6ddffffffcb7fffffdbffffffe4bf222499249152ff02bf1568378fffffffffffffffffffffffffffff0040fc07de80240000002aa8080278f8249e4fe5c9f0f178fc3f3e7
  | 0, 10 => 0x278f8249e4fe5c9f0f178fc3f3e71f6191c7c31c2473337dbcccd57e4bf22492ff27e92ff02bf3fc3cf92d248000829001b5553dbd55407efd248fdbfffefff5553dbfffffffe09e68e3518d278cccb369999554492954adff2015255ae9b3fc03f8ffffffe4fff903ffffffffffc0fe
  | 0, 11 => 0x4bf22492ff27e92ff02bf3fc3cf9fd248b40f6f803f5553dbfd7c0fefd248fc0dbd803f5553dbfffc07effffffffdbddb7ffffffffffff7e6db6a000b6b34800000240000081fd248f00bef003f5553dbf7740fe4bf22492ff27e92ff02bf3fc3cf9f2df7fff7deffe4aaac242aabf81
  | 0, 12 => 0x92495fff494cb6dfafc003ebff00264484924994a12ff0140ffc3c069249592424224bffffc001554081fd248d80ffb003f5553dbffd40fee09e6e383ce3da39998ed6666aabfffffffffffffe4aaac242aabf81fffffffffffffffffffffffffffff2df79241081024aaac240000000
  | 0, 13 => 0xd20800082100000003dbc00007ed2db7fff7d6fffffffe363ffffd1409224103c23c90cc023633028d100922000000348000002400000014bf22492ff27e92ff02bf3fc3cf9ffffffffffffffffffffffffffffd2db7fff7d6fffffffc243ffff81f49fff7d3cfbde488ac24222ab81
  | 0, 14 => 0x92495fff494cb76ffac003febf0092495fff494cb7ffffc003ffff00fd248fc0fff80240000002aa80809f69dfffcb5cb7fffffdbfffff7e90084ff8494893fddd8003ffea00f2df7fff7deffe4aaac242aabf816db6a000b6b34831113ffc4440ff6fffa249f6ff5dbfff3fffd7f3ff
  | 0, 15 => 0xdbfb7fffdb4db7ffffebf3ffff784bf22492ff27e92ff02bf3fc3cf990922fc0494b4bf5550243ffc0016096200034a348000033680000d5fffff9249291024aaac240000000fffffdb6ffb7ebfffffffffd7cff4bf220009201012ff02bf15400784bf22492ff27e89aa5164ea97c87
  | 1, 0 => 0xffffffffffffff6ffaebf3febff9fffffffffffffffffffffffffffff2df7fff7deffffffff36bffffd58d28ce388a50938ccc8c97332a2a6096200034a348000002400000819f69dfffcb5cb7ffffcc97ffff2a92495fff494cb7ffffc003ffff00f2df7fff7deffe4aaac242aabf81
  | 1, 1 => 0xf49fff7d3cfbdfdccff76f33ebd7fffffffffffffffffffffffffffffd248fc0fff80240000002aa8080e09e6c303ca3cb8cccb36b3128d5d0922fd07d6bcbfdd52363ffe8d100000000000001b5553dbd55407e409224103c23c92dd02bf37428f992495fff494cb7ffffcc97ffff2a
  | 1, 2 => 0xe0962e103ce3cb8cc4336b3328d5f2df7fff7deffffffff36bffffd5ffffffffffffffffffc243ffff81e09e6e793cebdf8cccb36b33abd5e2de6eba7de7fbaffcb36bff3ed51f6191c7c31c2473334c94ccd52a0d20800082100000000c9400002afffffffffffffe4aaac242aabf81
  | 1, 3 => 0xbf6ddbefc3dc36f33fdc9ccfd72efffffffffffffffffffffffffffff0040fc07de803f555312bffc0d400000000000001b55531295540541f6081c2c31c2073310c94ccd42a278f8249e4fe5c9f0f178fc3f3e7ffffff3cbef3dbffffffff776affe09e6e383ce3db0cc8a363322ad1
  | 1, 4 => 0xf2df7fff7defffceeef36bbbbfd5e09e6e383ce3dbbdddbfff776aff92495fff494cb7fffffdbfffff7ef7dffffffdfffe4aaac242aabf81e09e6e383ce3da8c8c934b232ac5ffaf8fc9fffe5fff5f3fbffff3fffffffffffffffffffffffffffffff2df7f3c3ce3dbfffff36b776ad5
  | 1, 5 => 0xff6599c7d39c27f7777dbdddd57ee09e6e383ce3db8cccb36b332ad5e0962c103ca3cb8cc4336b3128d5609e26183ce3d98ccc336b332ad5b40ddb6d00d816d00fd40c03c3069b695fffcb4cb7ffffc893ffff28e09e6e383ce3db8cccb36b332ad50000000000000184443129110054
  | 1, 6 => 0xdbfb7fffff6fff6ffaebf3febff927cf86dbedfefdbfff178fffffe7fdbeef38bef3dbfdddbfff776affdbfb7fffff6fffffffebf3fffff9fffffffffffffe4aaac242aabf81dbfb7fffff6ffe4aaac242aabf81ff6ddffffffcb7fffffdbffffffe90000fc0494803f5550003ffc000
  | 1, 7 => 0xf2df7fff7defffffffffffffffff4bf22492ff27e9bff53ffffd7cff00000000000001255029b1540078f09f7f7d3cebdfdccff36b33ebd5e79fee79fcffdf9fcfb7eff3fbf7ffffffffffffffceeef36bbbbfd5c09a6e383c63db8ccca363332ad1f2df7f3c3ce3da4aaac242222a81
  | 1, 8 => 0x409224103c23c9bdd53fff7568ff1f619186c3142073334c94cc542af7dffffffdfffffffff7effffff792495924000003ffffc001554000fffffb6df6ff5edfafd7cfc3f3e71f6191c7c31c2442224000889500d2db7d343c23cbffffe3637568d1ffffffffffffffffffffffffffff
  | 1, 9 => 0x278f8249e4fe5dbf5f3fbfd7f3fffdbeeff8fffbdbfdddbfffffeaff1f6191c7c31c2473334c94ccd52afffffffffffffe4aaac242aabf81fbff7fffffeffffffffbfbfffffd900059240000024000c0000000000b600082c3042023300890cc14280000000000000000000000000000
  | 1, 10 => 0xfffffffffffffe4aaaced6aabfab92495fff494cb7ffffc003ffff00e09e68201081038cccb369110054fd248fc0fffa4bf5553dbfffc0ffffffff3cbef3dbffffffff776aff0d20800082100031110c9444402afd248d00beb003f5553dbf7540fe92495fff494cb7fffff12bffff54
  | 1, 11 => 0xf61900782142402224c9400152aebfe6ebaffe7fbaffcbbfbff3efdffffffffdbddb64aaac242aabf00c09a6e383c63da08888242222a810000000000000031110c9444402ae0040e003ce0038444312b3300d4024004924904a12ff00003fc3c00e09e6e383ce3db8cccb36b332ad5
  | 1, 12 => 0xf2df7fff7deffffffff36bffffd5e09e6e383ce3dbbdddb36b776ad56db6a000b6b348000033680000d5e09e6eba3de3fb8cccb36b3b2ed5f49fff7d3cfbdfcccef36b33abd5e49eee383cf3db8cccb76f332ad762df26db7deffdbfff336bffffd502db201b0007fc0aaa0240003f01
  | 1, 13 => 0x2d24800082900000001c9c00002e1f6191c7c31c2453234484c8d522f49fff3c3cf3dbdccff76f336ad7bf6ddbefc3dc36422ac0008a9700f2df7fff7defffffffd34bffffc5f2df7fff7deffffffff36bffffd592495fff494cb7fffffdbfffff7ef2df7db67da7ebfffff36bfd7cd5
  | 1, 14 => 0xb40ddb6d00d816d00fd40c03c306b7cfdfffedfefe4aaac202aabf816db6a000b6b34800003ffc0000ff92495fff494cb7ffffe9b3ffff78e09e6e383ce3db8cccbfff332aff0000000000000000000000000000fdbeeff8fffbdbfdddbfffffeaff278f8249e4fe5c9f0f178fc3f3e7
  | 1, 15 => 0xfd248fd2fffeebf5553dbffffcff92495fff494cb74eeac003babf00000004920900a000000000280c0049b22410be23c92dd02bf37428f9d8707db61b01a360f0e8703c0c18fff6afd2ffffea4aa00242aabc81240480000090000000140c000006f2df7f3c3ce3dbffffc243776a81
  | 2, 0 => 0xe09f7e3d3ce3df8ccef36b332bd54bf22492ff27e92ff02bf3fc3cf9e2df7e3f3ce7ff8eeef36b333fd56fffa000929101bfff3ffd55407efd248fc3fffc27f5553dbfffd5fe02db702d00075c0aaac24000330100000000000001b5550001554000fffff924929103fffffffd55407e
  | 2, 1 => 0xe09e6e383ce3dbaddcbbfb772afde09e6e383ce3dbbdddbfff776afffbff7fffffeffe4aaac242aabf8102db703c0003d80aaac240002a019f69dfffcb5cb7ffffc003ffff00f7dffffffdfffedfafd7cfebffe792495fff494cb7ffffd40fffff0692495fff494cb7ffffc003ffff00
  | 2, 2 => 0xf2df7fff7deffffffff36bffffd592495fff494cb7ffffc003ffff000d20800082100000000000000000fffffffffffffffffff36bffffd5000002490048140000000002830092495fff494cb7ffffe833ffff18409224103c23c98cc4336b3128d5f2d62fd27defebfff5336bfffcd5
  | 2, 3 => 0xff6ddffffffcb64aaac002aabf80fffffdb6ffb7ea4aaac242a83c81e09e6efb7defff8cccb36bbbbfd5000006db6d6efc00000002aabf8140922000342348000023600000d1fd248fdbfffefff5553dbffffffff2df7fff7deffffffff36bffffd5fffffffffffffedfafd7cfebffe7
  | 2, 4 => 0x1f6191c7c31c2463324890cc9528fdb6ad10beb3cbfdd53fff7568fff49eef783cfbdbdccdb76f33ead700922000000348000002400000016db6a000b6b34800002bf00000f96fffa6dbfffffc0aaa0242aabf8102db70360007e80aaac240003c019f69dfffcb5cb64aaac002aabf00
  | 2, 5 => 0x9f69dfffcb5cb67bbbcc96eeff2afffff924929103fffffffd55407efffffffffffffe4aaac242aabf81d83079241201024000e870000018e09e6e383ce3dbbdddbfff776afff09e6ff87debdbfdddb36bffead5f2df7fff7deffffffff36bffffd5000000c3410c2400000000889500
  | 2, 6 => 0xe09e6e383ce3dbacdcbb7b372add0009502d000014000ac000000300fd248fc0fff803f5553dbfffc0fef09e6ff87debdbfddd8243ffea81f2df7fff7defff6ffae363febfd1f2df7fff7deffffffff36bffffd5fd248fc0fff803f5553dbfffc0fe00000000000001b5553dbd55407e
  | 2, 7 => 0x1f6191c7c31c2473334c94ccd52afffffffffffffe4aaad64eaabf87024110c7410c240222400088950024048000009001b5553dbd55407ec09a6e383c63db0cc8a363322ad1ffffffffffffffffffffffffffff0d2080c3c31c2400000c9488952af2df7fff7deffedfafd34bebffc5
  | 2, 8 => 0x9005140c014006ffffff3cbef3da4aaac242222a81fd248900929003f5553dbd55407e1f619145c21c0473334c94c4d12afffffffffffffe4aaac242aabf814bf22000f627492ff02bf3d430f9dbfb7fffff6fffffffc243ffff814bf22492ff27e92ff02bf3fc3cf9
  | 2, 9 => 0xf09e7f3c3ce3dbccccf36b332ad5e09e6e383ce3db8cccb36b332ad51b6111c7c30c2473334890ccd528f2df7fff7defffffffe363ffffd10f6180c3c31c2433330c94ccd52ad8707db61b01a360f0e8703c0c184bf22492ff27e92ff00243fc3c8102db703f0005b40aaac240003f00
  | 2, 10 => 0x6db6a000b6b34800003ffc0000fffd248fd8fffadbf5553dbfffeafffd248fdbfffcb7f5553dbffffffe02db703f0007fc0aaac240003f0190005db60900a24000c000280c000000000000000000003dbc00007ee09e6e383ce3db9ccdb76f336ad742d224927d27e90ee02363b83cd1
  | 2, 11 => 0xfd248fd2fff8a3f5553dbfffccfe0241100700042402224000001500fdbeeff8fffbda48888242aaaa81fffffdb6db95a3fffffffffd7c7ef09e6ff87debda48888242aaaa81000006db6d6efc00000002aabf816db6a000b6b348000017cc0000e7fffffffffffffe4aaac242aabf81
  | 2, 12 => 0x242248000000000000811f6191c7c31c2473334000ccd500f2df7fff7deffffffff36bffffd500000000000001b55529b1554078ffffffffdbddb7ffffffffffff7eb7cfdfffedfefedfafd78febffe7fd248fc9fff817f5553dbfffc3fefd24dfe4fff803f555fdbfffc0fe
  | 2, 13 => 0x278f8249e4fe5dbf5f3fbfd7f3ffffffff7dfeffdffffffffff7fbffffffafdbffffffffff3fffffffff6db6a00092910000003ffc00007e4830200012010000002870000018f24d5fff7decb7fffff12bffffd4fffffffffffffe4aaac242aabf8100000000000001b5553dbd55407e
  | 2, 14 => 0xffbfeff9ffffdfffdfbffffffbff000006db494cb400000002aabf00fff6ad92ffb7ebfff53ffffd7cff000006182c62d800000002222a81ffffffffffffffdfeff7effbfff7b7cfdb6de4fe5fffffd78fd7f3e7db695fffff6cb7ffffe9b3fffff8ffefdffffffeffffffffbfffffff
  | 2, 15 => 0xffffffffffffffeffefbfbffbffdfffffdb6ffb7eb6ffaebf3fc3cf9ffffffffffffffffffc243ffff81ffffffedffff5ffffffffffff3fffffffff6ffffebfffffffffffcfffff6afd2ffffebfff53ffffffcff02db703f0007fc0aaac240003f01ff6ddfffdbdcb7fffffdbfffff7e
  | 3, 0 => 0xffffffffffffff4eeae363babfd1ffffffffffffffffffc243ffff81009a60380003d808888240002a01ffffffffffffffffffffffffffffffffffffffffffffffffffffffff49b22000b6234800002bf00000f9efffeefbffffffbfffbfffffffffdbf22fd2ff6febfff52bf3fffcf9
  | 3, 1 => 0x90095b6d004816d00fc00003c300ffffffffffffffffffffffffffff6d248000b6b00000003dbc0000feb40ddb6d00d816400ac000028300fffffffffffffffffffffffffffffdb6afd0fffbcbfdd53fffffe8fffffffd34beb3cbffffffff7568ff0000000000000120502830140018
  | 3, 2 => 0xf2df7fff59cdb7fffff36bffff54ffffffffffffffffffffffffffffffffffffffffffffffd7cfffffe7ffffffffffffffffffffffffffffffffffffffffff6ffac243febf81fffffffcfffbdbffffffffffeaffffffffbefff7fbffffffffff7effffffffffffffffffffffffffffff
  | 3, 3 => 0xffffffffffffffceeef36bbbbfd5ffffffffffffffceeef36bbbbfd5ffffffffffffffffffffffffffff6fffa6dbfffffc9faf17cfebffe7000004926d26e800000002a83c81fffffffffffffffffffffffffffffffffffffffdb7fffffffffffffeff6ddffffffcb7ffffc003ffff80
  | 3, 4 => 0xffffff3cbef3dbceeef36b332ad5ffffffffffffffffffffffffffffffffffffffffff6ffaebf3febff9b40dd924009002d00fd40c014006ffffffffffffffffffffffffffff0249503f0004b40aaac000003f00ffffffffffffffffffebf3fffff9fff6afd2ffffeb6ff02bf3febcf9
  | 3, 5 => 0xb4048b4000d802d005140c03c006ffffffffffffff6ffaebf3febff9fd2ccff8fff893fdddbdbfffeafe02d220120007e80aa00240003c01fffffffffffffffffffffffffffffdbeeff8fffbdbccccb36bbbaad51d2081c0c3180071110c94ccc02affffffffdbddb7ffffc243ffff00
  | 3, 6 => 0xfffffffffffffffffffffffffffffffffdb6ffb7ebfffffffffd7cff1f61910482100073334c9444402affffffffffffffffffffffffffff124111c7410c2473334000ccd500ff648fd2fffca3fff53dbffffcfefffeeffafffffbfffdbffffffeffdbfb7db6ff27ebffffebf3fd7cf9
  | 3, 7 => 0xffffffffffffffffffffffffffffffffff3c9ad193ffffffff776a7effffffffffffffceeec243bbbf81
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 443 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 443 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 443 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 443 then wireAt i else 0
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
  | 6 => 85
  | 7 => 766
  | 8 => 605
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xca2c70dec5b118f6c430696fba71b891b0856746b014c01cae8fc05aa64b4ee3a48026daa3d57c0b9a6956ac98c0d362971a0d259444500c8f2c8d618dd883318d18ba4983f6057780d62965804afccb79dbecd3782e74fb761707ee7616abbf75b9ee2071497d0765e5f14e62661149620ddd6a61af1aad61959c34604680885d1250c05aa4260f5a38cecb5988255d57cc0bcb575b64a156841912562be533541dc14053d1aa1f47bef45347bae54846f2989c46928b4a41db43964188c3bd3b07406038d4a83d389318a631489f182f9e98da2e310bf326b83c0e26a3039d265ef0f4253c7663181f711916f05b461310a2840942a9520814510007a3a9d6
  | 6, 1 => 0xfee587c9fd262a8ffc8ed786fc610582fbfeb414f7d0388df2f0831ef25617c2ef29d698e09eb70ede998c3cda6c9583d98f84e0d932fda8d7e3b02fd792f192d73abdb3d6b16d70d5e837ffced0073acb02d202
  | 7, 0 => 0x1677a176160187df15cc623d159bd474157da31b153e33c31538356614cb53df149b4fdf149189b6146ac20b1467593813fb9da3130cb9c812b0971f1288ee5b12373fbc120d0f3e117e74511038fd36101631ce0f9bb3750f682ec40f3ad1d20f352e630f00ef090e657e930d69f8b30cebf57e0c5e15e80c56ccd00c51f0e90b790ba90a3b0473097dd11a093c1ffd09380fd4091783d608d25643085d631f0819a56c07c4f17b077c0398076ca8b5074f5184072f7f9a06e007f306702c4b05f27b2704bc7839048b09aa047e33be03b2246a03864bf002df34f902dd727602a5da070285c8da01d9bbc601c0a2e7017af4b1012c01f600e3bcc900ddacaa
  | 7, 1 => 0x2a7f57d22a5c92ff29e34875298ce1052919955229018c1128c747de28a985ec28727a4428124cda279ef905278a8ea8278a5c5027658a05274327e326eb0ba526cf67d326bde4b626668a432650a4c825fbf88525b8ea7e25aa7054254d36b0252993fe24d1ae5b23f4142323981680231f235d231151c222ee679722c1d5fb228d49a222776461220049b5219fd68b2116864820e5525020cdd00120b3af6f2015e991200418631ff036351fa1abf61e61d3371e4bb9171df8bd821d63285b1cf51ab41cbc460c1cadccc41c71e4881bf9dfd31bd03fd31aa030a619f6988819dda6c6193520121931313f19147db7188ddd571815c0da17bf34b4175808f0
  | 7, 2 => 0x41ebe01041dca50e41c9edef4192d6134128b85840b9507d407c8821402224163ef440913ed82e5f3ea6761b3e97322d3e0c274e3dab0aa53d7fd1de3d6d90453d49fa513c1464d73bf15eaf3a13611739a231d3398eef703976f41c386169bc383173ce378e14053757743e36e9b4de36d04aee35d2ac5935b978e234b1ebf2343e2e1c335a973e3329e308330fd5ca32cf4bf5329222e132607e9c30f8a76830e893b330cc821c30be633530166e862fa1bc442f2ce4cc2e8bd2fe2e51cea52e44bd4a2dc2b55f2db8c1c32d9f33e42d3c4e342cd3970b2ca68d6a2c76e7bc2c5edd722bb7946e2b46e2812b41ce8e2b03cfe62ae907422aaf75172a9d1417
  | 7, 3 => 0x585f81d55801c42a57f23d1557b36da457896fd0577cac4657070c4f56b5173b567659595627727b54ab2a7e5476faa353e2c52953e00560536a91e2532dee8452ffcd5b52fd198e529265b751f84f4f51b27c0b50495e424fbbe0534f7b1cf74f794c924e4f973e4e04f6154deb8f024d51dbb64d23f2344cc975b84cafc42b4c905d3b4c6437ef4c5619084c350c634c30b8a94bd606374bb054c54ba432784b49022a4b38e61c49dd75b74982a83a49632c64495a9597494aa0a148d2a5ec48be4be2485aadf046a7880d468b8dc1460049f445d30e8d45553f884543405244eb0c7343c02be1434ed34742c0e66d42b5b8a0429614b64238d4a8421dfd19
  | 7, 4 => 0x6bc734426bb1d24d6ba0e55a6b7f01cc6af397156ac345166a5d6d8d699561916927007e6889e073679e9220679d2e7c67480a98672b96f9672a9d2f665459e06602c52a65f1c36365a550f965375fbf64e7d4c564b2fce3645d12ab641f140363e0daa363d7187c63d02d0762ccf2c46261d50e61d1e1fc61c4ca09616ac46060fd27c85fe2f2035fd6473d5fc444005fa9889b5f607b675f0aed525ef28c9d5ee1b02f5ec9c80b5e7a70745e542e935dfc1d035d81b6995d745ae15d2738d75c9213c65c8581a55c4423e25c19f3645c09abb45be9bf4c5bc1c96e5b0ba4045a9e3d925a659f5159cf9d9459b50b9859a76ea15913636a58d2fcee588dd5fc
  | 7, 5 => 0x825fce0d81d5aa2681a40185816145a28159c9f08146080f8141899c8114bdd581123de1809d161e80761e008030abf1800163fe7fefb15a7fa2c0f47f7890767f7740317f19460a7f16c98d7e36f1407e09bf007d7f39fa7c8b92417bd969347bc7e97e7b4e07a07b2df68d7a4dbe1a79cdee2c79a807f878a704ad787d4dbb786ac26e7827639377fcaf7477ccf2b17756b3d077552b70762969c7758fe13d7570a5497567283f75213c8c746f70fc72bce2ca72ba791d72b66a1272562a0c722f1a60722a8c64721be5d9718e1014711957f670c409cc709007b370584e37705096566f32ed236e9a90b96e4858996dc9ac696d33b51a6cd6c8606c844887
  | 7, 6 => 0x9916efcd98c5d583987606ad97acbdb197457b0a96908a20967fcae3961507249598196695738f3a940676a0937bc7e49334d6a1928f3749913362cd9113a2ba90eacf4990e176189035c38c903084ac9004c8ca8ff1716e8f58542e8eac1c1c8e51afca8e2cdb3d8e112fb38d98777c8d6196138d44168d8c9120fe8b5110288b4205528b02c9b08abe55c88a6c67b389fc154189aeb17089a81592899439818961623c89287dec8919c843890870db88db1f0e889abdb487e640478739ef878698f6258534539584e0a4b3848f9194846045eb84554d61842ce84783bdb7d78395fa12837e504a836bd5b08338b34d8303c5de82f8317e82c7909582af60f1
  | 7, 7 => 0xadc054a7ad89a750ac72f642ac65e7a8ac52b293ac49ce91abd1ae2faba17a17ab8d39dcab468195ab2b35feaafa63baaa1d5a1ca9fa1bdaa9873909a964a337a890d603a7776998a76d6ab2a70bae03a67bea5ba668c145a616e4bfa5efafb7a5b70c88a541e7aea53e5d47a4d55030a4cde5cda4a9a228a454e127a355d875a30438a1a20951b7a18c6aafa17cfcbda13bc272a11191f4a0d8e4b1a0b572eaa090fe0ba02542769f6208409f473ef19ee8402f9e9ddfd89e57715f9e2165459dbfc3e49d94ea5e9d693aad9d4ee79a9d3bb7589c6c15489c4501d19b680f909ad5a06a9a9a9c9d9a5ec6779a5d01ff9a46114299a3ea32998be1649969f8b9
  | 7, 8 => 0xc506b13dc4e86bb0c47709d4c412c2bac3f6374ac3487105c2938dd3c2931cfdc244f79fc227d23ec1e6d52bc1609695c0d6131ac07bc497c047c27ec03691f8bf96f89dbf6f9b69bf602095bf2df6e9befef43fbe31eb63be08d541bdbe8c31bd7512f2bd482c64bd343ab3bcb9d0f1bc9dbe19bc40f28bbc1a0e58bb8b5491ba28122bb9012b50b7ae08a2b7abe818b7a8b42ab7a1f54db777c4cfb76678ceb7599c14b73af671b6b87180b69bac16b678c9cab60c7992b5a4d64fb57df491b5386053b4c678f3b46dded8b398956eb1bad7c1b17be717b12b8a76b0a24d24b061e6a8b03607c1b032b5edafc067caaf18598aaef18a41aec2a81dae42d19a
  | 7, 9 => 0xdb640746db57c61adb38df51db321b75db12c36ddb126aabdaf1cd85daeafa2fdae8fa02dac79d07da1725a7d9b7986dd9541a87d90dbaecd8c49050d892f6ead83d9c09d825779ad7c9d0fdd79fc674d70629ebd6cee20ad64c5e49d633f60ad4f9c91cd4740a49d466244cd41a7bfbd3a750bdd39c51fed2d12ce0d271b2e9d1adceddd05e2ec6d02833bacfb91ec9cf304b41ced100d5ce860bb7ce143b7dcdd53e1bcd97494dcd8b460ccd88a925cd679067cd2b12f3ccf611f9ccb0796dcc8c7c48cc63f5ddc9e68fbfc9da876dc952a32ec90df1b9c8ee1036c807e7f0c7f433a2c6ccbd27c6c5b6d5c639282cc5ce7ccec55a2346c5321e52c50e4af4
  | 7, 10 => 0xed438186ec3446d8ebcdba36ebc13645eb7388ebeb5b6847eb31f22aeb0b6a65eab87239ea86bbddea43a18ae879b903e7ce666ee7084873e6e9c486e69c1567e668c321e619fd63e6054f28e58bbf71e55f3bdfe4cb9d88e4b06ecde485ba91e43165f4e42b15fce3d9d697e3bbf1cfe3236232e3132718e2a5312be2989782e270f368e24d3f82e2134819e182e072e17f25fde11b01c6e10faff6e0f0d7fce0d56411e02ea024e0277a65e01c9ac7dfc332e7dfc005fcdf7e4a35df752a01df358e02dedfcd84debad3e1deb32517dea7fa4ede83f0e0de495e59ddf1c139ddba3b5ddda7b50cdd1950dedc3ecb7bdc16dd87dbef145fdb8828b0db80ec10
  | 7, 11 => 0xffef333fffa51c9eff8e117afed01455fe9888c1fdfcc605fd9c6aa0fd5d2f32fd3b8b21fd0dbf9cfcef2995fcd4e632fcb2b799fc7bcbd9fc16a82bfbeca637fbec77adfbb3eaeffb7b65c8fb762a92fb70e3a1fb48ea22fb44f4a7faa06856f9ff19d6f9dc8960f98415fcf93ef3d4f905cab7f8d54773f8ac6ee8f6819ca5f64e45d9f5fe56ccf5ef30d3f55246cef4d3bca8f4b52652f494a606f494334ef477ebd1f3e928d1f3e0c51df29ddfbef2967310f1e4141cf1864521f180fe26f1710cb0f16413b5f0efa983f0c94cbff09c7637f00a7f76efb6ebeeef3c85c6ef393e75eefdf988ee9f484bee5c41c7ee4424d3eda1b045
  | 8, 0 => 0x166637bb165c071915d5932115c9f8f41526407d151fd8b1143b447a13ed5e2f13d5d671137f559c137eadc713753dcd13741cbf134c04e312859ef01203cd3d11f56dd811984aaf1133706110fb98ac0f3fa5900e0eabe20e0815b50dd52f760dcb36fc0d82bce40d3268a60c0d30c80bfe0a830a944c7d0a7c280e0a39349c0a1fa6d609de22d109d68ccf09cffd8209b19a3509362f25090539cd089092cb0833f08107db97c8078c2302068a0226060e483705dedabf0542e9eb053879fc04d9263804c063540455b2390449746d03b7b653039fa6b5025d084f02364b0c0207384501dbcf08012c952501203cb5011ae94c00e490f200e34df100ddf2a3
  | 8, 1 => 0x367490733665029135758c3a3570ed58353ad8eb351a71ab34fa3e9534f24128343d60ba31e4c1ee31cd2cc231caa44b316d48f4315793512efa42272eaf12402eada9342e4d59812e1d54c32dc2dfc42dbc729b2d85324f2ccb26342c76797b2c07c3d52b6edaf129d9da5e299e18fb298a64c9294fefd22946da2728c93b4a281f543527b71d7426e82b0124ebbc02247c3e7f2406283b23c8f7f123771c992337f35b22a83ace227957f7211ed87820fe59dd209f67771f6c42e51f233dd11f1de2f31dedaf2f1cb620801c4f9d401b5837d81b23c1681aea0a4d1ab270b81a017ca419d9378519cec221194af0fa191da0511795e89717483212168f19c1
  | 8, 2 => 0x5169f3c25146eedb50a5f51e4fd5168d4f47666b4ea4dd984d654bd94d625a1e4d1f0d0a4b8bd0864b7de2204afeb5044a46c8134999d4f848729a8747b97a1f475dbbe84732c7a14719203d46710d20466ebc01455186bb4518904744fac76444bce07c43ef3faf4328eb0143007ac4429afbc4426ce2424223348341bedf3841a5e61041579f7d4127055140fbaa5140c7e707404bf1993ff68f7c3f96d4a93f3c68383f2081f13ef803273e95daab3d5b38783d4653de3d421e443cecc7523c82caf53c5a87423c1a0eb13b7a38d33b26574a3a93fdb63a909cad3a5d6d8d3958a0f338e13390378e462f375cae6737599ab236c21e2336b8da2f3681c020
  | 8, 3 => 0x6905f1de68fd01ac68cac957687be4eb686b79bd67fd978d6673a3f3661c891c65a9e554658d4dec657e3cb1653f837665141a55650d018564fe0ced640b0b2163e0daa36379968f632cf89862f571bb62e4a82462c0d36d623d59bb61cbcfb8619d587e615fcb71611f4c9560e2837260b4fdac5ffebdc45faa0f485ec0a0d45dfdfb1f5d9313835cd9d4965ccd19515c4f4d0e5b8e454f5b642e405b03cc9f5ab837c45ab1743c5a9e160e58d9d417586cdc5d5843cc1457071c3856f6dacc56cab36256bc14ea5628883b55eec6f455ca6f1f54faa4b6548865cf53f686ff53af9a6d53a138d5536d36bc53064a7252d9dbb35288adbf5259d3f651e8ca48
  | 8, 4 => 0x84515c628245fc6c81a96b4a81825f1680f86743805cdfa17fd0a08c7f4e6f717eb1fcf27e66cd0b7df89e587d8efbe07d7af2fe7c5b23ec7c5139427bf5a68f7ba151157b9511f57b71e4607b34b1e67a7d51517a73dcc579413ee278bbf1df789c2ad678684b4e77cb5356775fe21d76f5200b769239d875835276757c98e9757993917506df3b748f851c744b2fc673f5bfea73ce2ab6737eae2a72973ea371d9b716716e180b712eded371246430709f29e0706ee5426ffb47d66ffad12e6fe334a96fdeeb236ecbe70b6ddf391b6dbc6b376db13d6a6d7021b16ce1db266ccba2d86c7230226be59fe46bdfc9916ba28d866af34b896992b6f7696c7d4d
  | 8, 5 => 0x9ea809f79e6b37349e2ebeaa9d99e6009d74f3089c2db8489b53d3019af4a6149a6fb15599e605dd99a889eb9980045f99601a5b988a940b975a855b972cc7c896d0746a96bfd52d95f6170295cf9faa95beaa3695a5e4029575775e9422854893ed392e93bc1949936e5d7d92e93b1e92e0a5cc92b76c1d92271bc39222e7709193bfe890bdf75290bb5efa9016997d8fd5b8278f50254b8e6174548dbb17a38d7050208d4cfa1f8cf9d90f8cf5db518cbc55858ca08ee28c564a1f8bfe1f158a80765f8a5c00318a59084f88d6de5487d44ae6878bfb77873a781286ca8c4985e9baae85618e778552cf1785096e7584cb225e848e733984833e2e847d64f5
  | 8, 6 => 0xbbec2fc5bbe65413bb8c1028bb73ec4ebac7e909ba84f501b91526ddb8d96746b8c5c946b893fc46b873dd03b6c6f64cb6ad522db64c94f2b6074455b5f3d32ab54ee1f2b5416367b3a73663b398956eb359fd8cb3294770b2f317fab2840b19b270e6dfb1c03c6db1835a13afb0ccd5aedf1bd4aec60e88ae42d19aad5b52d7ad2b887facd12ef0ac905a35ac36fad4ab8343f3ab2c30bbab24231eaa913bfaaa8f5ebaaa179779aa0ea173a9dcb0daa9167427a87d0737a8249728a7b45779a787170ba7451c10a6c36e48a641cd3da595d4a4a570bcdca4c972f6a4219285a3bc95ada31aba40a250b03aa1f93924a02f27be9fa8003b9f665d639ed6f20d
  | 8, 7 => 0xd6d9413cd5a17579d5785759d56e1b5dd3360f72d2ffd68cd2e7ae7fd2cc32a8d220727dd20732cdd170931fd12c9509d0cad57cd0a58c92d0a04b2ccf539ec1cf2bfc21cee4c0d7ce8acdcdce88a557cdfdc547cd087d4bccaea0ebcc48fdc4cbf8a2e1cb56f0a8cb4cccc0caea6e3dcad798a1ca247a61c88e04d1c7b2b977c74fc98cc749d4ecc6961c3bc665ab70c5d12534c5af4d4cc56e85b2c541960cc4fea445c3c94e1ec397ce49c37a77fbc30c1d85c2f82f95c28895cfc2838668c25b793ec1905420c0b1d38bc0acaabbc05ae385bffa6377bf932072bf203be4bf043721beaa9bedbe46a967be447e4cbe33af47be137c31bca76cc7bc493651
  | 8, 8 => 0xf3481209f2d2750bf27bd459f1c13b9ff1585dc2f11ca230f110d2ecf0fd7c3cf0cb414af0ca0198f08bbb4af023cf4befced22eefa70086ef602a22ed4cb68ced407379ec49cb77ea6b2033ea52f08fea205b2ae9c11186e9b0e5b2e98d012ee90c618ae8a0331ee79942e3e7919837e77765bde7484ecae6c9add1e6c5ad87e6b6c017e682d354e4c3df4fe39c45fae2b31bb3e2a438f4e2699555e1daa23be1b418c1e11b01c6e079795be04b7191e02ff8c6dfdc66f4df632782df3041e7def13f23dec9a6b6de8fe568de2301cdddcd7784dd4e61d9dcae7700dbe4cf51db22e5a3da67937eda3e4308d9ce1a0cd8a178c2d85ec19bd72c1efbd7202886
  | 8, 9 => 0xff4ee851ff42f187ff1600c5fea82cddfdcbb131fdae81a5fbb07c3ffb8c9ad2fb741cc7fb443382faea3f8cfad91c3efac7f7bafa8ae9a3fa551912fa15893bf98822def9305a69f83aaf27f8213c27f7e6f7f4f6ba45b7f65a6128f50052a3f4ea3e47f4d53b27f412b20ef3e99500f3b5d1ab
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faaa1797793f2081f1343d60ba
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4088180100103000042060005040c0042081800401030002c2060001840c0084081801401030001c2060035040c00090818000a1030000000c0030440c00000018000000700000002000000080000002650c12030000000a00500405a80a1018000000000028202002404000048082000d4102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x7084c30100518845108651906300c4210400
  | 6, 1 => 0x40463108634046018c48188a220cc11080018002
  | 6, 2 => 0x22892318c8340102004c318440
  | 7, 0 => 0x2d638a88c1a884541e77a88702d4d734ec2ad2a
  | 7, 1 => 0x5100f2108a1398b1a9f29ac885916a52de449644
  | 7, 2 => 0x54d4b5a94b3bf59c25ebbd92f22c8ca90887ae89
  | 7, 3 => 0xc2de21bdf32124a229ec52564d30044b88a5aec9
  | 7, 4 => 0x5110a7bdab8b5ed7a54a229446b1e46289572def
  | 7, 5 => 0x23d4b8b58c3ad8223d4f5d98a5ad4f0bd4a11007
  | 7, 6 => 0x79de47ad92611645556062d64511e61b6a00914a
  | 7, 7 => 0x626ab2252b7916c62d6b581646bc8c68d6c531f3
  | 7, 8 => 0x5108a401495ad6acb1eac134ab32e35b04a5908a
  | 7, 9 => 0x23c8bd9d75128846088c23c8bdaaae6bc8a7a26f
  | 7, 10 => 0x7ad639148a391ec92b4b561e45a9802118f2355a
  | 7, 11 => 0x9ec8288a5ae25512ac229a4c3c441414d1306a
  | 7, 12 => 0x5108a7a94b78d2b60c8b6298f53f84791e422d29
  | 7, 13 => 0x790ea210f56bd4b59177128645c16a5a98252d41
  | 7, 14 => 0x5ac4cda9aa58d6c5608a651437ac8713d0f2b08f
  | 7, 15 => 0xae56f7e347611e43bd44529604ad8fba16b2608c
  | 7, 16 => 0x513640418b529845bd825b1ed56c84210845112d
  | 7, 17 => 0x231ea52d6f58d2f7a4ea7816f0286b7f1440b1e4
  | 7, 18 => 0x5b2c9aa57066164bbd4429087210ac92ca493df5
  | 7, 19 => 0x531a42ab0a3a90b4ad8c72d47531f6562425ad6b
  | 7, 20 => 0x5108f5b5ec4c5971bd6a5914b411cc05d2a64c84
  | 7, 21 => 0x5296a4ab0b6cd405898c5ad8c6588f212eb3816a
  | 7, 22 => 0x1908a3b16f8a94423def5c97856d8b1b1846108d
  | 7, 23 => 0x8a5a4825b52a528e3909642288a3c48b7a48f
  | 8, 0 => 0x79d384bded69130d118a6916d23fad7ac8f8a944
  | 8, 1 => 0x52d476d5e9591eabf1846adac6a88d6912d8b57b
  | 8, 2 => 0x5348a711846916fc41ec790972114453d6c5b6af
  | 8, 3 => 0x55d4f5252f6ad4c631ac56d8d536ba3b30b5108b
  | 8, 4 => 0x6ada4535845b5442358d6358b5916466daad3f6c
  | 8, 5 => 0x22d558118c811f2629ed236cd791a4561ac5ae4b
  | 8, 6 => 0x629ef232cbab1cc54da45bd8a69c8b5ad6a659eb
  | 8, 7 => 0x7b16a2114c6258c95d4d6b92fba8e47b26a53c87
  | 8, 8 => 0xb314d6a9785ed6b6e1ea2288f525ec3ad645ac8c
  | 8, 9 => 0x531879be2f69d4e6b7675a9736b32fbad4c8b544
  | 8, 10 => 0x935ef7ad4d7a8eb53d4b5a9eb835ea6b1442108a
  | 8, 11 => 0x691f77b54f644842124f51d8d635846c8ed6c08a
  | 8, 12 => 0x5108e66b0b5b5d35dd3323c8422c965ab5661c84
  | 8, 13 => 0x611ac62d8d5108f7a7045aded63daf7a9e94a9aa
  | 8, 14 => 0x7ad51255ba691eb5adaa5ad6f211aa228844b5e4
  | 8, 15 => 0x2359122d6d7a96d22c8a7beac7b4926ad246ae2d
  | 8, 16 => 0x7b5cc7aa696348a631e752def6b6ca83c8a53644
  | 8, 17 => 0x6a55a7b5445b55b239336bd4a6116c655366edea
  | 8, 18 => 0xd611ed835ec4ada76b1ad62def631ab53f4d
  | 9, 0 => 0x35ad6b5ad
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 5 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 6 => checkCutEntry dom_87 roots_87 6 s ws hint
  | 7 => checkCutEntry dom_119 roots_119 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 228 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 228 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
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
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1207 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 1200 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1207 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592)))))) (range_split (range_split (range_split (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736)))) (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))) (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))))) (range_split (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040)))) (range_split (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 (range_split z7_1184 z7_1200)))))))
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
private theorem z8_768 : ∀ i, 768 ≤ i → i < 771 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 768 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 771 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368))))) (range_split (range_split (range_split (range_split z8_384 (range_split z8_400 z8_416)) (range_split z8_432 (range_split z8_448 z8_464))) (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split z8_528 (range_split z8_544 z8_560)))) (range_split (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))) (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 55 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 55 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282298546101529762760610004363902976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113750__k11_aux

theorem PEqualNP.Outside.V_meta_113750__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282298546101529762760610004363902976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282298546101529762760610004363902976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113750__k11_aux.upper, PEqualNP.Outside.V_meta_113750__k11_aux.lower⟩
