import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113377__k11_aux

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

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfcccf000c000c000c0c0000000000000fcccf000c000c000c0c0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfeeefa00c000c000c0c0000000000000feeefa00c000c000c0c0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 78), (22, 54), (30, 62), (30, 94), (38, 54), (44, 108), (46, 62), (46, 110), (50, 54), (50, 114), (52, 54), (58, 62), (58, 122), (60, 62), (60, 124), (70, 78), (74, 78), (76, 78), (76, 108), (82, 114), (86, 94), (86, 118), (90, 94), (90, 122), (92, 94), (92, 124), (98, 114), (100, 108), (102, 110), (102, 118), (104, 108), (106, 110), (106, 122), (112, 114), (116, 118), (116, 124), (120, 122), (120, 124)]
def r1sG : List Nat := [14, 22, 30, 30, 38, 44, 46, 46, 50, 50, 52, 58, 58, 60, 60, 70, 74, 76, 76, 82, 86, 86, 90, 90, 92, 92, 98, 100, 102, 102, 104, 106, 106, 112, 116, 116, 120, 120]
def r2sG : List Nat := [78, 54, 62, 94, 54, 108, 62, 110, 54, 114, 54, 62, 122, 62, 124, 78, 78, 78, 108, 114, 94, 118, 94, 122, 94, 124, 114, 108, 110, 118, 108, 110, 122, 114, 118, 124, 122, 124]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [63971028782646, 66101097287222, 55346466541110, 101284932499022, 101353146693228]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xef1d8f744900c2cb3960d27e14e06d24
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab54015401540154000000000000000002aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0x5555000055550000555500005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5321806754321654210665432106
  | 7, 0, 0 => 0x5432106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ffff1c3c70000fff001ffc3e03f87f0ec70f1de3b4c3b36e4ff06d3e66f7ffffff8000
  | 0, 1 => 0x1fc0780f1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb55b9dbd7d0a9fffab1ffdbf27f87f5ee76f5fe3b6cfb77edff5ed7eeff7ffffffd2a9
  | 0, 1 => 0xd80780a1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (22, 54), (23, 55), (30, 62), (30, 94), (31, 63), (31, 95), (38, 54), (39, 55), (41, 105), (43, 107), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (52, 54), (53, 55), (53, 117), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 62), (60, 124), (61, 63), (61, 125), (70, 78), (71, 79), (73, 105), (74, 78), (75, 79), (75, 107), (76, 78), (76, 108), (77, 79), (77, 109), (81, 113), (82, 114), (83, 115), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (92, 94), (92, 124), (93, 95), (93, 125), (97, 105), (97, 113), (98, 114), (99, 107), (99, 115), (100, 108), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (104, 105), (104, 108), (106, 107), (106, 110), (106, 122), (112, 113), (112, 114), (116, 117), (116, 118), (116, 124), (120, 121), (120, 122), (120, 124)]
def r1sG : List Nat := [14, 15, 22, 23, 30, 30, 31, 31, 38, 39, 41, 43, 44, 45, 46, 46, 47, 47, 49, 50, 50, 51, 51, 52, 53, 53, 57, 58, 58, 59, 59, 60, 60, 61, 61, 70, 71, 73, 74, 75, 75, 76, 76, 77, 77, 81, 82, 83, 85, 86, 86, 87, 87, 89, 90, 90, 91, 91, 92, 92, 93, 93, 97, 97, 98, 99, 99, 100, 101, 101, 102, 102, 103, 103, 104, 104, 106, 106, 106, 112, 112, 116, 116, 116, 120, 120, 120]
def r2sG : List Nat := [78, 79, 54, 55, 62, 94, 63, 95, 54, 55, 105, 107, 108, 109, 62, 110, 63, 111, 113, 54, 114, 55, 115, 54, 55, 117, 121, 62, 122, 63, 123, 62, 124, 63, 125, 78, 79, 105, 78, 79, 107, 78, 108, 79, 109, 113, 114, 115, 117, 94, 118, 95, 119, 121, 94, 122, 95, 123, 94, 124, 95, 125, 105, 113, 114, 107, 115, 108, 109, 117, 110, 118, 111, 119, 105, 108, 107, 110, 122, 113, 114, 117, 118, 124, 121, 122, 124]
def mpG : Nat := 0x7fffffffffffffffffffff
def pool6G : List Nat := [127987516336497, 65005864242742, 102630196786766, 116992567766121, 102388755674702, 56519261048374, 100309486417513, 67204921253430, 100189698864718, 67325633129526, 63902055360822, 113503896155761, 58649345609270, 113642004428393, 102517099607657, 66101112170806, 56209771154998, 55346482204214, 56175410892342]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 128
  | 7 => 937
  | 8 => 583
  | 9 => 31
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3cd9ace9
  | 6, 0 => 0x441ee503432f195640fa576a3f73bf143db60dca3ce114f33a7f17023a6464d239a3bab1386e5ce637e1ea7f351a2db433354f0432de056a2f6632172da262152d7d67b82c9620a62c81572b2a7904972a0fd5f32a0d106829867f2028351231222ae81c21b7d7221f16a6551e0f05271e08f3a11db701da1d633a601ce117df1c8bfb3f19ecb57819e9efed19d7d27917f6bf5a17c62adf175fd78d14820ea5133958aa13204c45123f87e11182fb251156800d10b4e7a610459ded0dfdc9e40cf95e9b09baf7d2097332c709336b030863b3ff07f83b8f077eb0bd0750ceff04c1f8bd047c4d100453b61d03f2e4e903eb20ac0239c64c01c6b552000f378b
  | 6, 1 => 0xf87b6af0e7ac0757e704dad0df9f2beadf4548b4d325d30bd26ab654cc8fb5c4cbdd043fca2017aec9439cb4c405e489bf778c79adf4fb33acc0c69daca7f892aba05800a895137ea3bad1d9a142d6ed9d3a01dc9a584fad9a289d4d95932e6091ff551c9133ce5f9120ba9f907e80cf8cdb9e19890e09fe8770d2e98756b368841bc98f82e3f6ce82c45cdc8246d5287f54d1e87ec42bae7e60ab3a76e082726cfcd79569d8073f6986089d62297c7e613e27725eb85c765e882f585c2a9eb35bbe0abb594311d4591270ca58cd11035855fc755403170e53450ba95229badd511ca3c05017abc24c3c2fcf4c1573b74a722e714a219f004648437e45ee4968
  | 7, 0 => 0xb4507a70b37ca880a91bd830a5779500a3ba75e0a35e04f0a0c35e009e8b8d709c70349099ff0cc099bbbfc08ff05a5089a90f10891d3ec087b95a0081c9ca1080ed2800800c97f07b3f6a507986884079798d6076ca8b5076b65200752c675072f7f9a06f3af7a06e6a5af06e68293069311150679547206702c4b0630f1ee059368410587632c056c0a58052a474c04e6a7b704d04f7504c4662904c274a20409a9b203ec7ec803e6db6103d14905039d8bc8037b8987034602490307533202d6b59702af43b6029d95b70285c8da0273eb4802451e7e01db182601d9bbc601c0a2e701b4c169016e3773014b17eb00e3454100bd3370008f734a002734cd
  | 7, 1 => 0x1515822c15104eee14e9bf2214c0bcb214bc4ede14a557e014a27132146ac20b13f7d32513db80c413cca60e13a885501399e5af138e489613870ab2137d159a13525e14128de270127d7552124a94ac12373fbc12244500120d0f3e11f6069911ed677b11ec4a0911eb65c0119b4df51195832f1184775f116fd0db10fa400110c2f5051090d49310820ec2105286ac1019c3b4101631ce0fef18ff0efe9d130eb4685e0e9bbe830e6fa2b50e393a150e34febe0e150fb00dfabeab0deb65410dcbec5d0d69f8b30d5176070cfb183d0ce706bd0cde70a10cd661dd0cd142340c7697f70c52c6710c51f0e90c1b80000be626c50b5aefaf0b54e87e0b4e8696
  | 7, 2 => 0x1e6bce7c1df2033f1d524b421d3c2d0e1d1043301cf51ab41ceaccc41cbc460c1caf01861cadccc41c9b82401c8e841f1c71e4881c5e9a9f1c2a888e1c1b4f211c0f84c21bf5e1041bdec9bd1bbca6341aefe2661ad7126d1ad303bf1abfa9ea1aad67fe1a9197481a8af6b41a609bfb19f6988819edad7f19a37236195e111b1956f5151931313f191cc7be1919e216190d62d619011df918e9778d1874ded01815c0da17e67a6017bf34b4179f56e01720c06617115e69170a38e216e0664516d9da4616aee9a816a92634166030cc16592a2a16550e64163d2d17161db57d160187df15e7beba15e1007b1565edc3156458fb155cd01c152e33751525feb9
  | 7, 3 => 0x27eb5c7527c75fc527b71d74278b7ca52757fe68274327e3270a0803268b5817267858ab26653d7e265d76572616ccf42604191425fbf88525d0e70c25c8bcd825b8ea7e259602d125615580251ff9a0250cd90024e08d7224b20196246cacb82465667b2460f186244f18fe244f0573243de989242877e823f4142323dd783523daaaca23d66c0123b1005b238c1e28231151c222ebc6ca22bed46022853e742281b2db227764612271615e222d056d2220601b21833ea1214ee9ae214d435820e0c95520d44a1520c57e8d2095c482208e2214208cfc252086e9f02081c225207389802014f6c6200418632003596b1fd811c61f3c79491ebb6f221ea2837a
  | 7, 4 => 0x30c1874830be6335305d900f30166e862fd2bb572fce003c2fc86d672fa7ad192fa77c282fa1bc442f9746aa2f89be502f4f3ae72f43b5982f3605002efc0c8a2ea2529b2e2d98992e2af0ab2e17c79a2dcef4e22dcd83092dc2dfc42d9b49592d920e5c2d8fa4172d65b05f2d5ac06b2d4018832d36a8552cc663a72c8ff57a2c6d3bcb2c5edd722c4f33532c46766c2bef5f272beb03792bbf38c12bb31bf82ba9d5592ba14e5f2b895bc02b527f732b41ce8e2b2ee6b12ae907422adb17f52aafe87f2a90604b2a7cf7832a3acd562a23f4e029e3487529689b07293cc1c12931c02929118cb728e734462899f5ac2879f2b528727a44283a70bf280bd418
  | 7, 5 => 0x3eb17d2b3e4b1ee13e2400eb3e02b9c43df1af803d6d90453d6446dd3d57ec1e3d0b30453ce114f33cc2683a3c58ab683c1464d73bdd40a63bdc7b463b8dcaae3b56b80b3af7f12a3ac8ab9f3abcb91e3a6dfa2b3a268ca03a12801f39cae2fd3927368d38e8bcf2388c8e9338474df5381e1c9037e546ce377d400337235dc336e0461736c2c61036b2d44936ae235836a54b323698b3b83652973f364a855435d2ac5935758123352a871634fe00be34fd8f9434ee810e34d99d89348dc0ab3406302833b1eab8335a973e3315346132f29769328181fc327dfa0532607e9c32385ea93233e70f310737b930fdb59830f8a76830ed730b30ea050630e893b3
  | 7, 6 => 0x4be803844bd606374bc22b444ba1a81c4b07a82c4af7ca634ab3b23d49dd75b7498c6bec497785d2496f69e7496638ed495d7fa1493c112548a6f85548a0f85a485aadf0484b38dc48471d1647f4ffc147dec64c47c2e0ae478b1c1647555d4e4747644a472c79c2472b46ac4654d3a645d80220458ce6a845553f88454df6fc44e90a154482dbe7446036eb43eeb5a243c3903843c02be14361a93f434e2aa442e5da05428bfec1424d1e51422a4e4241bfbb2641b09e93419026f0416c2cd9416478b3415977994128b858411d361940cb0ceb407c8821406ff8b6406732c9403878c83fd7371e3fcdf0de3fa462ac3f61959f3f3f760b3f0028873eccffca
  | 7, 7 => 0x5821f3d657fffcde57efe95c57896fd0578368f4575a4205571ac8f056cf2e8f56b5173b56b3e7e055e8acb955e5f96d55e3890655699f645521301e54c5c3a1549851f05476faa3546dc7935462dc165442c4755430fa395410e65d5403170e53fe502253f1ac0b53da855c53be1ef953b74a9a53a43993533f520a532dee845302960f52f635d452bede4352b0354c529eb812528d876d5265983251d60f3151b27c0b516870d5510e3f3a508cb8124fdeef984f9b58fd4f95f2914f56601e4f3cc8c04f29e0d14f2366ae4eec50ff4edfaee24e04f6154deb8f024da79e4e4d5727714cdeec904cafc42b4caa79dd4c6c56834c62234b4c5066e54c30b8a9
  | 7, 8 => 0x67886c836770f19467019dd066fc8cd366f00f7066dbb4016694eb3d6689ded7667384c46602c52a65f834e665a3f96a65a07173656b2810655ad61764e7d4c564e4a61b64db244e647e4f7464456bb1640b0b2163e67dd563e1f5156380c29a62e9a1cf62c5915b629bae8561ba7c1961b8fef36134f11b608021b6601628c45fe8db155fd8f5d75f57bf115e7eeda35e1180a65ddd22a35ddd122b5d81b6995d448e255d2251fb5cec0e675cc839fb5cb7b4485c8581a55c7829765c6f06355c4423e25c10f28a5c09abb45bff5dc45bc1c96e5b72c7095b71ce475b50d13e5acaf7bb5aa9b1995a9e3d925a3f1ea559fde2ca59c7dc1a59b96e775973576b
  | 7, 9 => 0x775bb9297756b3d076f2570575e24ff775d6697375b5bd0575ae762f7570a54975517b82746f70fc744b2fc673fad5ba73a2ad45731e70dd7318b35072bce2ca728c1df77261ed79722e46e571f0a601719899b9713c407e711e87ac7116ec2970e2a209709007b3708c04e0705d82bc7016c77e7001187e6fc496ce6fbe69386f2616a76ed9ebf36ed76ed46e93a4626e6c0d696e295eb96de78ef06d49040e6d0372a86cfe579d6cf2899a6c8448876c269d1a6bf5dc346bc734426b91a0936b7f01cc6af397156ac05b686a7750716a5e80fa69d17f0b69944ca76983ba136937a9b768f7627768c9207468c831296884795d6810395f67ba188f67a36444
  | 7, 10 => 0x86a83d238698f625865fd64586388b1485c8c0fd85a16367859960f1857a9b80845ae46884408b86842f58ea841b1ca483d28e6d83af9dc38395fa1283631c42826b17d78266625e82649a2082483f678246d5288141899c8139b63e812d36fe812ca25780a4b7f0806c44227fd7b1b17e738c597e36f1407e0913087d9d1b4f7d4e079d7d2177ed7d0df1417c8e66227c674eb07c615ab67bfd909a7bf5e21c7bd4fcb57ba893367b87862a7b7453dc7b6994847b35e3317af6e92c7ae5581c7a7d51517a6026a379fca58d79f6d08479a807f8793b1da07918179b7907e91678af36c1786ac26e78273e6277f5cd5477f22b8a77ed71b4776d562d775bdef5
  | 7, 11 => 0x9d4c36309d1ccf2c9d1aef3e9d1992669d1829b39ce7d7389cb6e0b29bdb3efb9b0e5f319a8dcbac9a53094c9a1f04419a1ae87b99a96ef6999572f6993a63059902a4ba9886f9ef96c5a9eb969ef432958b1c459575994b955296eb944ae95793e0da4193da54a193c53f1393b4f3169334d6a192cbdb9a9254013c92165aca91d10b01919a97cf9196f6059181ceca9148ac6d90fb7e4b90f0952e90df7dc990dcb83e8fd40b988f8c83fd8f212ce38f156fc48e51afca8e1d882c8dc931fe8d32f1478d2739828c484c108c3351a28c10a0628b74f7bb8b313f378ac96ee18973e9a48951777288db1f0e888c16d2884e307c88100a5d87ef607b876543ae
  | 7, 12 => 0xb7abe818b78e6097b72d5cdeb5efae6cb50cab5eb3269d65b2df2d80b28d93d6b2789a5bb17be717b137b57db128a6f7b11cd10cb0fcf396aff6235baf7c2f46af476e04ae996afaadc0bf04ad7a464aac9d4b7eac65e7a8ac5bd2c7ac523555ac2a7b54ac16f3faac013418ac004ad6abe1d302aa1d5a1ca9fd05ada9e43a3ca9c19100a964a337a84c7657a7ac2d15a71bd314a6971700a67bea5ba669eeeca5112a3ca4a0ebcba49e2640a47ea962a4291be7a3c6529da39e92f7a39daa41a36dbfe0a2d4b0bba22880fea1d49452a1bba7cca17cfcbda13bc272a112ac66a0c97d86a0a2db3ba0801229a07618059ef185e49e57715f9e5494c79e1e2fe6
  | 7, 13 => 0xd6cee20ad64c5e49d63069a2d5fe0f03d582a74bd4fa2533d3984e2ad16d7dc2d127e10ed0ecd712d06cba6bd045cd86cffc8818cfb91ec9cf0cfdf0cec1974acd1e72efcc88d239cc669e25cbeeca11cb82671bcb241b8dcadd409eca2017aeca17557cc952a32ec951df9bc8ec387fc8c84686c8958e33c83e3575c7846e85c75b8179c73b82e2c723e170c719b769c639b204c5f95e5cc5bbbe75c55a2346c5321e52c3a53f24c31e1ff9c313fc70c304c84fc26d2e4dc25696b2c1609695c11c134cbf7ad17dbe455becbdcde662bd816734bd67066dbba7e2a8bb623642bb45d26aba815dacb9b809ecb9b416a7b89a4bd5b8160f6db7c8b347b7ae08a2
  | 7, 14 => 0xfb0291e7f6b7773af65f197bf64e45d9f481db33ee5ea42fee587d50ed853575eab89a10ea2a57a9e8e503bbe8b96856e8314373e48c223be485ba91e3f062c0e3a2571ce37b7936e293de15e1d46842e1c74f9de0f8803fdfdf8bdfdfc005fcde50faa1dd47f4a6dd1f7e3fdd1950dedc48edbadc2f9540db8828b0db2656a1d9c529f5d95c77e4d8b3a6c1d899d53fd7b762f6d74b9fccd739dc77d72631afd6ecf6df
  | 8, 0 => 0xce9471e0c96cc030c7ea7a60c5d09e50c5937bf0c51f0e90c3965cf0bfe0a830b179fc80b0609310adca4e30abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a7084620a6e173a0a4627ff0a39349c0a332f510a318f150a2c15650a1fa6d609de22d109d68ccf09c00ece09b19a3509362f25090539cd089092cb0833f08107db97c807b290a5074f616d072f7f9a06f852030632ec640630f1ee05dedabf0542e9eb04d9263804c06354048b09aa0449746d03ec7ec803b7b653039fa6b50335e21d030b9f2e02c61e3b02b2e7c0029f3d0302364b0c0223e0970207384501dbcf08012c952501203cb5011ae94c0028e6e600274461002734cd
  | 8, 1 => 0x1cf51ab41cb620801bfa5e071b5837d81b458e0c1b23c1681afe2ed51ac0a6871ab270b81ab26ac11a8a871e1a69146e1a64ce4919d9378519cec221194af0fa191da05119056fde18f6971718d249fc17beeb921795e897168f19c1165c071915ecdf7b15c9f8f4155cd01c1527ed7e1526407d14e4c63814a557e0143b447a13e213d413e03d4013d5d67113b9b2991398ef5013741cbf13525e1413172ba712d340b412afea6012859ef0127e084312125046120d0f3e1203cd3d12034bf411f56dd811f2fca411a74fbc1134d98b1133706110fb98ac10cf47f7100673930fd78a7a0fccaf800f3fa5900ebf39420ebc67fb0e0815b50dadfa5a0d8df5e5
  | 8, 2 => 0x2dc2dfc42d9c2f0a2d8fa4172d85324f2d616a342c76797b2c54b4db2c07c3d52bef5f272b7606152b6edaf12b61d0852b1fd4852adb030f2a92cbe42a4383fa2a23fcd829cf964b29bd37e2299e18fb2946da2728f77bf628e43b1e28d33cda28c93b4a283e1289283a70bf27b71d742770017727335ae826e916e926c984a326bddde32651bd6226404a90263c19f42629e4ba2617efd52603f20d25ece7b725b8ea7e24bbdf5924582c8423d66c0123d4433c23c8f7f123511c7e2337f35b22cbe4a522a83ace227957f7224ab55922406769211ed87820e76f1520e0c95520d44a15209f67772073dbac1f6c42e51f233dd11f1de2f31d6cc1251d4bb7dd
  | 8, 3 => 0x3f3c68383f22939f3f2081f13eeef4383ea9d6383e95daab3e8e344a3e70b6583d4653de3d421e443d09ae7a3c7335f03c1a0eb13b7a38d33b6409d33b6203c23ac240543ab903833a4da21a39d339623958a0f3394fb8b4394f079338e1339038b59803379bce51378e462f37599ab236b8da2f36703f8936650291360b263135a63ddb357b3705351f28e73517af4534fd8f9434f2412834ee810e3415ef49340a2dc333b1eab83380ffa7326090e2321af5983211bcff31e4c1ee31caa44b316461b03157935130f8a76830ef0df930be633530290db42fd2bb572f636d592f407caf2efb36e42efa42272ee480802ecb0af82eaf12402e8161812e5ad0f4
  | 8, 4 => 0x52c7434052993f325288adbf5259d3f651e8ca48518776db5169f3c24fd860234fd5168d4fb656414f47666b4f3dc68f4ef8d9b44ecd20774ea4dd984d625a1e4d0926484c976bcf4c197ce34b68370a4a3e12424982a83a497785d24942a33448812873485d335648262bfc47fcc98a47aa86504747e7a84729fcca4719203d467d24f346710d2045c4a49d4553225e455186bb454ab35b44fac76444cc331244a1f9124464ac9d43cfec724328eb01431145a4426ce242422334834210a9cf41bedf3841a8ab9b41a7931141a5e610416b83fa41579f7d4129e34b4127055140fbaa5140bb73744073ed75404bf1993ff68f7c3fb6052e3f96d4a93f6bf118
  | 8, 5 => 0x698745fb68cac95767c383356718f76466a00faf6696369666849277661c891c65a9e55465a3f96a65a07173659bd6d46589e6d0657e3cb1655ad61765386bc5650d0185648b31c7640b0b2163e1f5156256236e62407f8b623d59bb61f8a7b861ea5a3f61aab76f619d587e615fcb716123ef4760de9ed75ffebdc45fe8db155faa0f485ec4e5225e76f40d5e10b92b5dfdfb1f5df314645d2251fb5d220a4f5ccd19515c99a7b05c83f2055c09abb45c0969285b104e755ab1743c5aa50f235a3189ca5a079d6d59e10fc758d9d41758afec955843cc14583fe4dd5709eed657071c3856cab36256bc14ea55802c5954faa4b653af9a6d536d36bc52f4ce40
  | 8, 6 => 0x7c5cd0ed7c5139427bf5a68f7be7163e7be224367be06ce07b6994847b4f81ea7b0410d47ae5581c7a915ed17a7d51517a4a86af7a0189a879fca58d79eed83c78bbf1df789c2ad6781bbe88775fe21d76f5200b7656ba3b7610422375c248c775ae762f757c98e9757993917506df3b74b531aa744b2fc67433b9e774211ddd73f5bfea73c806ee738e4b2472f0848b72b23c177265fc277261ed79724be98d723112c271246430709007b36fe334a96f96aa0c6f18262b6e9f6f316e99fac66dedef186db13d6a6d7021b16caaddd26c6fb5386c3fb0cc6c21c35c6be756ea6be59fe46bdfc9916ba28d866b6945db6a98c82a69a020e96992b6f76990f250
  | 8, 7 => 0x9953801d98a02c33988a940b9856c76d97f29c19973ed5bb971b78fa971576b396bfd52d95aafc0f958b1c4593ef512a93b4f316936e5d7d92e0a5cc92b76c1d92239134913ca0a89117501e904481bd8fd5b8278f7d2c1b8f532f108f07ff298ed83cbc8e51afca8d7050208cf9d90f8b485b348b44b64e8b313f378af104c38a80765f8a59084f8a31c075888c16d287eccaff87d44ae6878f7c00878bfb77873ff224873a78128679d8ee85e9baae85096e7583f51b858379858d8335bccb82912c5380f8674380bf2f29805cdfa18059a2527ee18e567eb1fcf27e7070f57e439ce07e29b6107e29734e7e22d36f7dbe67387cacc4a47c6652a27c64df8a
  | 8, 8 => 0xdcdb46dbdb1011a3d7202886d64c5e49d57b2f68d4f48d21ce88a557cd8669b3cb0bf4d2ca6f605dca247a61c9eba3e0c749d4ecc665ab70c4fea445c35c2706c31a71ffc28895cfbdadf2e6bc493651bbec2fc5ba193071b8d96746b87c35b6b5fea94eb38bd90ab270e6dfb1b9b89cacd12ef0ac905a35ac004ad6aae93829aa8f5ebaaa83b7faa920f00ca7b45779a787170ba69ea38aa61d6b52a6132c8fa609bc34a54897d8a22ad984a1f93924a1227608a0580e3aa01ea3699f7083209ef185e49ea809f79e57715f9ddc40279d9b0b2d9d99e6009d88b8ae9d4346a79d31aa1e9d1ccf2c9af4a6149ac5a49b9a1f04419a1ae87b99f3538199563c29
  | 8, 9 => 0xff26a433fbb07c3ff02010b5e7b46f4be4fa4eb6dfdf8bdfdf3041e7
  | 9, 0 => 0xfbb07c3fac905a35ac004ad6aa83b7faa11191f4904481bd85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e5c19f3644328eb013f2081f13dd5d1c13d421e4431caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccc0c0c0c0c0c0c0c0ff00ff00ff00ff000000000000000000aaaaaaaaaaaaaaaa0000000000000000ffffffff00000000ffffffff00000000fa00fa00fa00fa00fa00fa00fa00fa00eeee0000eeee0000eeee0000eeee0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffffffffffff0000000000000000
  | 0, 1 => 0xcc33cc33cc33cc33cc33cc33cc33cc33ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 2 => 0xff00ff00ff00ff00ff00ff00ff00ff00cccccccccccccccccccccccc00000000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff00000000000000000000ffffffff00000000cccccccc0000000000ff00ff00ff00ff00ff00ff00ff00ffcccccccccccccccc0000000000000000
  | 0, 3 => 0xeeeeaaaaeeeeaaaa000000000000000033333333cccccccc33333333cccccccccccccccccc00cc00cccccccc00000000ffffffff00000000ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f00000000055555555555555555555555555555555fcfcfcfc00000000fcfcfcfc00000000aaaaaaaa00000000aaaaaaaa00000000
  | 0, 4 => 0xff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f00000000000000000ffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000cccc0000cccc0000cccc0000cccc0000ffffccccffffcccc00000000000000000000ffffffffffff0000ffffffffffff
  | 0, 5 => 0xaaaaaaaa0000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff0cccccccc00000000cccccccc00000000ffffffffcccccccc0000000000000000f0f0f0f0f0f0f0f0c0c0c0c000000000ffff000000000000cccc00000000000000000000ffffffffffffffffffffffffffffffff00000000f0f0f0f000000000
  | 0, 6 => 0xff00ff0000000000ff00ff0000000000cccccccccc00cc00cccccccccc00cc00aaaaaaaaaa00aa00aaaaaaaaaa00aa00ccccccccc0c0c0c0ccccccccc0c0c0c0ffff000000000000ffff000000000000ffffffffc0c0c0c0000000000000000033333333333333333333333333333333ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 7 => 0xffff0000ffff0000f0f00000f0f00000aaaaaaaaaaaaaaaaaaaaaaaa00000000cccccccccccccccccccc000000000000ff00ff00ff00ff00ff00000000000000ff00ff00cc00cc00ff00ff00cc00cc0000000000ffffffff0f0f0f0ffffffffffefefefefefefefe0000000000000000ff00ff00f000f000ff00ff00f000f000
  | 0, 8 => 0xffff000000000000f0f0000000000000333333333333333333333333ffffffffff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000ffffff00ffffff000000000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0aaaaaaaa88888888aaaaaaaa888888880f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
  | 0, 9 => 0xffff0000ff000000ffff0000ff000000f0f0f0f0f000f000f0f0f0f0f000f00000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffccffcc00000000ffccffcc00000000cc00cc00cc00cc00cc00cc00cc00cc00ffffffff00000000ff00ff0000000000cccccccccccccccccccc0000cccc0000
  | 0, 10 => 0xffff0000ffff0000ffff0000ffffffffffffcc00cc00000000000000000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffff00ff00ff000000000000000000cccccc00cc00cc00cccccc00cc00cc0033333333ffffffff33333333ffffffff
  | 0, 11 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaa8888888888888888fafafafafafafafafafafafafafafafaffffffffff00ff000000000000000000000000000f0f0f0fffffffffffffffffaaaaaaaa000000008888888800000000aaaaaaaa00000000a0a0a0a000000000f0f0f0f0c0c0c0c0f0f0f0f000000000
  | 0, 12 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cccccc00cccccc00cccc0000cccc0000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffff0000ffff0000c0c00000c0c000003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cffff00000000ffffffff00000000fffffffffffff000f0000000000000000000ffffff0000000000ffffff0000000000
  | 0, 13 => 0xff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffffffffff0000000000000000ffffffff3333333333333333ffffffffffffffffffffffff00000000c0c0c0c00000000033cc33cc33cc33cc33cc33cc33cc33cc00ffff0000ffff0000ffff0000ffff00cccccccc33333333cccccccc33333333
  | 0, 14 => 0xcccccccccccccccccccccc00cccccc00f0c0f0c0f000f000f0c0f0c0f000f000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffff0000cccc0000ffff000000000000fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff0000000000000000ffffffff00000000ffffffff
  | 0, 15 => 0xcccccc00cccccc00cccccc00cccccc00ffffffaaffffffaa0000000000000000ffff000033330000ffff000033330000ffff0000ffffffffffff0000ffffffff0000000000000000ffffffffffffffffff00ff00ff00ff00aa00aa00aa00aa00ffffffffffffffffff00ff00ff00ff00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 1, 0 => 0xffffff00ff00ff00ffffff00ff00ff00ffffcc00ffffcc00ffffcc00ffffcc00ffffffffff00ff00ffffffffff00ff00faaafaaaf000f000faaafaaaf000f000ffffffff00000000ffffffff0000fffff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000
  | 1, 1 => 0xfcfcfcfcfcfcfcfc0000000000000000cccc0000cccccccccccc0000ccccccccffffffffffffffffffff0000ffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaafafafafaaaaaaaaafafafaf00ff00ff00ff00ff0000000000000000aaaaaaaaffffffffaaaaaaaafffffffffffffffff0f0f0f0fffffffff0f0f0f0
  | 1, 2 => 0xffffffffffffffffcccccccc00000000ffffffffff00ff00ff00ff00ff00ff000000ffff0000cccc0000ffff0000cccc11115555111155551111555511115555ccccccccccccccccccccccccffffffffffffffffffff0000ffffffffffff0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 1, 3 => 0xaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3feeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaafaaafaaafaaafaaafaaafaaafaaafaaa0f0f0f0f0f0f0f0fffffffffffffffffff00ff00ff00ff00ffccffccffccffccffffff00ffffff00ffffff00ffffff00fffffffff000f000fffffffff000f000
  | 1, 4 => 0xffff0000ffff0000cccc0000cccc0000ffff0000f0000000ffff0000f0000000eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaafffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffccffccccccccccffccffccccccccccffffaaaaffffaaaaffffaaaaffffaaaa
  | 1, 5 => 0xf0f0f000f000f000f0f0f000f000f00000ff00ff00ff00ff00aa00aa00aa00aaaaaaaaaaaaaaaaaaffffffffffffffffffff0000aaaa0000ffff0000aaaa0000ff00ff00ff00ff00fffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a00000ffff000000000000ffff00000000
  | 1, 6 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0000000000000f0f000000000000000ff00ff00ff00fffffffffffffffffffff0fff000000000fff0fff000000000ffff0000ffffff00ffff0000ffffff00f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 1, 7 => 0xffffffcc00000000ffffffcc00000000ffffffffffffffffccccccccccccccccfefefefe00000000fefefefe00000000aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeecccccccccccccccccccc8888cccc8888ff00ff00ff00ff00cc00cc00cc00cc0000ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 1, 8 => 0xfffffffffffff0f00000000000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa0000ffffff00ffffff00ffffff00ffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffffffffffffff000000000000
  | 1, 9 => 0xffff0000fafa0000ffff0000fafa0000ff00ff00ff00ff000000ff000000ff000000000000000000fffffffff0f0f0f0ffccffccffccffccffccffccffccffcc33333333333333333333ffff3333ffffffff0000ffff00ffffff0000ffff00ffffff0000cccc0000ffff0000cccc0000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
  | 1, 10 => 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0fffff0f0fffff0f00000000000000000fffffffffffffffff0f00000f0f00000ff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000ffffffffcccccccccccccccccccccccc
  | 1, 11 => 0xaaaaaaaaaaaaaaaaffffffffaaaaaaaa00ff00ff00ff00ff55ff55ff55ff55ff1111ffff1111ffff1111ffff1111ffffaaaaaaaaaa00aa00aaaaaaaa00000000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0fafafafa00000000fafafafa00000000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0
  | 1, 12 => 0xffff0000ff000000ffff0000ff00aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ccccccccc000c000ccccccccc000c000fffff0f000000000fffff0f000000000aaaaaaaaaaaaaaaafafafafafafafafaffffffffffffffffc0c0c0c0c0c0c0c0
  | 1, 13 => 0xffffffffccccccccffffffffccccccccffff0000ffff0000fff00000fff00000ffffffffffffffffcc00cc00cc00cc00fefefefefefefefefefefefefefefefe33333030333330303333303033333030f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffccccffffccccffffccccffffcccc
  | 1, 14 => 0x55555555505050505555555550505050faaafaaafaaafaaa0000000000000000000000ff000000fffffffffffffffffffe00fe00fe00fe00fe00fe00fe00fe00f0fff0fff0fff0fff0f0f0f0f0f0f0f0aaaaaaaa00000000ffffffff0000000033ff33ff33ff33ff33ff33ff33ff33ff0f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 1, 15 => 0xccccccccccccccccccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc00000000000000000000000000ff00ff00ff00fffffffffffafafafa0000000000000000ccccccc0ccccccc0ccccccc0ccccccc0ffff0000000000000000000000000000333333333333333330303030303030300f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f
  | 2, 0 => 0xfffff0f0fffff0f0ffff0000ffff0000555555555555555555005500550055005555555555005500555555555500550000000000ffffffff0000fffffffffffffaaafaaafaaafaaaf000f000f000f000fffff000fffff000ffff0000ffff0000ff00000000000000ff00000000000000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0
  | 2, 1 => 0xfcfcfcfcccccccccfcfcfcfccccccccc03030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00ccff0000ccff0000ccff0000ccff0000ccccccccccccccccccccffffccccffffccccc000ccccc000ccccc000ccccc000aaaaaaaaaaaaaaaa0000aaaa0000aaaaff00ff00ff00ff00fff0fff0fff0fff0
  | 2, 2 => 0xffffffff0000000000ff00ff0fff0fff00ff00ff0fff0fffffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000ff0fff00ff0fff00ff0fff00ff0fff003333333333ff33ff3333333333ff33fffaeafaeafaeafaeafaeafaeafaeafaeafffffafa00000000fffffafa00000000
  | 2, 3 => 0xffff000000000000ffff0000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaaaaaaaaa00000000fffffffffffffffff0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c000ff00ff00ff00ff0fff0fff0fff0fffccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffff0f0fffff0000ffff0f0f
  | 2, 4 => 0xffff0000ffff0000ffff0000aaaa0000ffffffffffffffffcccc0000cccc00005555555500000000555555550000000055555555000000000000000000000000cccccfcfcccccfcfcccccfcfcccccfcfffff0000cccc0000cccc0000cccc0000aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0afa00fa00fa00fa000000000000000000
  | 2, 5 => 0xfffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc0000ffff1111ffff1111ffff1111ffff1111ffffffff00ff00ffffffffff00ff00ffffffffff0000ffffffffffff0000ffffccccccccccffccffccccccccccffccffffffffffffaaffaa0000000000000000
  | 2, 6 => 0xffff0000ffff0000ccccccccccccccccc0c00000c0c00000ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f00000003333000033330000333300003333eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaffffffffffffffff0000ffff0000ffffffffffff00000000ffffffffffffffff
  | 2, 7 => 0x33333300333333003333330033333300ffff000000000000ffff0000ffff0000aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeccccc0c0c0c0c0c0ccccc0c0c0c0c0c0fff0fff0fff0fff0f0f0f0f0f0f0f0f0cccccccccccccccccccccccc88888888ccccffffccccccccccccffffccccccccff00ff00ff00ff00ff55ff55ff55ff55
  | 2, 8 => 0xffff0000ffff0000f0f0000000000000ffff0000ffff0000cccc0000000000000000ffff0000ffffffffffffffffffffaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000aaaaaa0000000000aaaaaa0000000000ffccff00ff00ff00ffccff00ff00ff0000ff00ffffffffff00ff00ffffffffff
  | 2, 9 => 0xffffffffccccccccffffffff00000000aaaaaaaaa0a0a0a0000000000000000000000000000000003333333333333333fff0fff0ff00ff00fff0fff0ff00ff00aaaaaaaa22222222aaaaaaaa22222222ffeeffee00000000ffeeffee00000000ff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300
  | 2, 10 => 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000fffffffffffffffff000f000f000f000fffff000fffff000fffff000fffff000ffffffffeeeeeeee0000000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a00fff0fff0fff0fff0fff0fff0fff0fff
  | 2, 11 => 0xfffffffffffffffff0f0f0f000000000ffff0000ffff0000ffff0000ff000000f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffff0000eeee0000ffff0000eeee0000aaaaaaaa0000aaaaaaaaaaaa0000aaaacccccccccccccc00cccccccccccccc00f000f000f000f0000000000000000000ccccccccc0c0c0c0c0c0c0c0c0c0c0c0
  | 2, 12 => 0xffffff0000000000ffff00000000000055555555555555550000000000000000ff00ff00ff00ff00330033003300330000fa00fa00fa00fa00fa00fa00fa00faaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffff
  | 2, 13 => 0x33333333333333333333000033330000f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c000ff00ff00ff00ff00ff00ffffffffff0f0f0fff0f0f0fff0f0f0fff0f0f0fff00000f0f00000f0f00000f0f00000f0fffffccccffffccccccccccccccccccccf0f0f000f0f0f000f0f00000f0f00000aaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 2, 14 => 0xffff0000f0f00000f0f00000f0f00000ff00ff00ff00ff00f0000000f0000000ff00ff00ff00ff00ffffffffff00ff00ffffffff33333333ffffffff3333333333333333000000003333333300000000ff00ff00ff00ff00fc00fc00fc00fc000000ffff0000f0f00000ffff0000f0f03f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f
  | 2, 15 => 0xff00ff00cc00cc00ff00ff00cc00ccffff0000ffff0000ffffffffffffffffaaaaaa00aa00aa00aaaaaa00aa00aa00ffff0000c0c00000ffff0000c0c00000ffffffff000000ffffffffff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000ffff0000ffff3333ffff0000ffff3333fcfcfcfcfcfcfcfccccccccccccccccc
  | 3, 0 => 0xffff0000ffff0000ffff0f0fffff0f0ff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff00ff00ee00ee00ff00ff00ee00ee00ffffffffaaaaaaaa0000000000000000ff00ff00ff00ff00cc00cc0000000000ffffffffffffffff00000000ffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeec8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
  | 3, 1 => 0xffff00000f0f0000ffff00000f0f00000000000000000000ffffffffccccccccf000f000f000f000f0f0f0f0f0f0f0f0ffffffffffffffff000000000f0f0f0fffff0000ffff0000eeee0000eeee0000ffffffffffffffff0000000033333333ffff0000ffff0000ffff0000ffffffffffff0000ffff0000ffff3333ffff3333
  | 3, 2 => 0xaaaaaaaaffffaaaaaaaaaaaaffffaaaaffffffffff00ff00ffffffff00000000ff00ff00000000000000000000000000ffffffffffff00000000000000000000eaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaafffffffffff0fff00000000000000000ff00ff00cc00cc000000000000000000ff00ff00ff000000ff00ff00ff000000
  | 3, 3 => 0xffaaffaa00000000ffaaffaa00000000ffffffffc0c0c0c0ffffffffc0c0c0c0ff00ff00f000f0000000000000000000faaafaaafaaafaaaaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f00000000000ff00ff33ff33ff00ff00ff33ff33ff00ff00ff00f000f000ff00ff00f000f0
  | 3, 4 => 0xffff0000ffffffffffff0000ffff0000ff00ff00ff00ff00ff00f000ff00f00000000000ffffff0000000000ffffff0055555555555555555050505050505050000000ff000000ff000000ff000000ff00000000ffffffff0000000000000000ccccccccc8c8c8c8ccccccccc8c8c8c8ccccccccccc0ccc0ccccccccccc0ccc0
  | 3, 5 => 0xffff3300ffff3300ffff3300ffff3300ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000ffffffff00000000fff0fff000000000ffffffff00000000fcfcfcfc0000000000000000ffffffff33333333ffffffffccccccccccccccccccccc0c0ccccc0c0eaeaeaeaeaeaeaea0000000000000000
  | 3, 6 => 0xf0f0f0f0f0f0f0fffffff00ffffff00ffff0000ffff0000ffffffffffffffffff00ff0000000000ffffffffff000000ffffffffff000000eeee0000aaaa0000eeee0000aaaa0000ff00ff00ff00ff0000000000ff00ff001515151515151515151515151515151555555555555555555555555500000000
  | 3, 7 => 0xff00ff0000000000ff00ffffffff00ffffff00ff00ff00ff00ff00aaaaaaaaaa00aa000000000000000000aaaaaaaafafafafaaaaaaaaafafafafaf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffffffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 3, 8 => 0xaaaaffffaaaaffffaaaaffffaaaafffffafafafaaaaaaaaafafafafaaaaaaaaa55555500555555005555550055555500aaaaaaaaaaaaaaaa00000000aaaaaaaa00ff00ff0000000000ff00ff0000000000ff00ff00ff00ff00ff00ff000000000000ffff0f0fffff0000ffff0f0ffffff000ff00f000ff00f000ff00f000ff00
  | 3, 9 => 0xcccccccc00000000ccccccccf0f0f0f0f0f0f0f0f000f000f000f000cc00cc00cc00cc000000000000000000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffaaaaaaffaaaaaaffaaaaaaffaaaaaacccc000000000000cccc000000000000ccccccccffffffffccccccccffffffff
  | 3, 10 => 0xcccccccccccccccc3333ffff3333ffff3333ffff3333fffffffcfffcfffcfffcfffcfffcfffcfffcffffffffaaaaaaaaffffffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafcccfcccfcccfcccfcccfcccfcccfccce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eeeeeeee00000000eeeeeeee00000000
  | 3, 11 => 0xffaaffaaffaaffaaffaaffaaffaaffaaffffffccffffffccffffffccffffffccffffffffffffffff3333333333333333fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ccccccccccccccccffffffffffffffffcc00cc0000000000cc00cc000000000000000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeee
  | 3, 12 => 0xff0fff0fff0fff0fff0fff0fff0fff0fffaaffaaffaaffaaaaaaaaaaaaaaaaaaffccffccff00ff00ffccffccff00ff00ffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ffccffccffccffcc0000000000000000000000000f0f0f0f000000000f0f0f0f00000000000000005555555555555555
  | 3, 13 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000ffffccccccccccccffffccccccccccccff00ffffff00ffffff00ffffff00fffffcfc0000fcfc0000fcfc0000fcfc0000ffffffffffffffff00ff00ff00ff00fff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00000000000000000ff00ff00ff00ff00
  | 3, 14 => 0xffeeffeeffeeffeeffeeffeeffeeffeecc000000cc000000cc000000cc000000ffaa0000ffaa0000ffaa0000ffaa0000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaff000000ff000000000000000000000000000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaa
  | 3, 15 => 0xffffffffffccffccffffffffffccffccffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff0f000f00000000000f000f00000000000fff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f000f0fffff0f0fffff0f0fffff0f0fffffffffff00ffff0000ffffff00ffff0000
  | 4, 0 => 0xffffffffffffffffffffffffff00ff0005050505050505050505050505050505ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0000000000000ffff000000000000ffffffffccccffffccccffff0000ffff0000cc88cc88cc88cc88cc88cc88cc88cc88f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffaaaaffffaaaa0000000000000000
  | 4, 1 => 0xfffff0f0ffff0000fffff0f0ffff0000ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaff00f000ff00f000ff00f000ff00f000ccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0
  | 4, 2 => 0xcccc8888cccc8888cccc8888cccc88880f0f00000f0f00000f0f00000f0f0000f0f0f0f0f0f00000f0f0f0f0f0f00000eeeeeeeeeeeeeeee0000000000000000fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaa0000ff000000ff000000ff000000ff000f0f0f0f0f0f0f0f0000000000000000
  | 4, 3 => 0xfff00000fff00000fff00000fff00000ffffffffffffffffffffffffaaaaaaaa00cc00cc00cc00cc00cc00cc00cc00cc0000cccc0000cccc0000cccc0000ccccffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfc00550055005500550055005500550055ff00ff00aa00aa00ff00ff00aa00aa00
  | 4, 4 => 0xc000c000c000c000c000c000c000c000ff00ff00ffffffffff00ff00ffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffcccccccccccccccccceeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 4, 5 => 0xffffffffcccc0000ffffffffcccc0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaa33333333333333330000000000000000ffffeeeeffffeeeeffffeeeeffffeeeec0c0c0c000000000c0c0c0c000000000f0f0f0f0000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x400c02004005
  | 6, 0, 0 => 0x94170900c02c236010080880b0840660200c02c20028066010090200c0181f6024170200b078006024170201d02c0a6070080300b04c0660241706c0c0680a60241706401060006038170201602c0a6010150500c02c136024080480b044106010090200f02c006038080300b0280660380d0200c02c0a60100902007018056
  | 6, 0, 1 => 0x24170903402c2360cc170200c02c326024170202d02c3260241706c0b0c40a6024300200c02c006024080a00c0180560241706c0c0282f60241706c1602c0a6010090300b0b8006024170202d0682c60241b0300b028066024170302b02c0a605c080482a02c10602417020120601060a40905c1b0300b60242809c0c02c266
  | 6, 0, 2 => 0xcc3c0200c02c0a60cc170201202c106094380900c02c0060241706c0c0600a60cc3b0200c0600060243b0202d060006024080b40b0442c6024170300b0e8266024080580b0280660240d0201602c0a60100905c0102c396024080b40b0b00660cc380900c02c0060241b0300b0440a60100905c0709805602437020360d4006
  | 6, 0, 3 => 0x24380900c02c2360cc490200c02c066010081200b04c06605c2811c0c02c266024170200b1180a6024170a00c02c266010451100c02c43602417020160600a6024171082d104006024170300b10000605c280fc0c02c266024170a00c0980560241706c0c0f80a6010170500c04c056024170203d02c0a6024080580b0440a6
  | 6, 0, 4 => 0x24170a00702c2661540905c080300b6010091500c02c006024170480b14c1060cc370200c02c5260cc080300b0280660cc370205102c0060cc170202d02c2c6024170200b1402c6024080740b0280660cc080300a01805613c371380c02c00601009134080300b6024171300c02c0060244b0204a0600060cc3b0202d02c006
  | 6, 0, 5 => 0x5c080b40b15c2c60100905c5f178106010140300b04c066024170900c02c236070170204802c1360101717402004006024170b40b14c2c6024370203602c5c616c0905c240300b60241702012168106024170a00c1642660cc4b0204a02c006024171600c02c0a6010030200203000605c080480b15c106024170202d02c566
  | 6, 0, 6 => 0xcc170203d02c0a602417020120400560cc0802c310280660cc080300a0182f6024170a00c06026602417020121781060a4330200c02c066180450200c02c436010080306402c0660cc080301a0280660100905c5f0400560100905c0b18c006188170200c02c006070150200c02c136024170900c02c616180451100c02c006
  | 6, 0, 7 => 0x24080480b018106024080300b1bc0060106e0200c02c006024170202d1042c6024170200c02c6d61b00905c080480b60103f09c0c02c266024170206b02c106010090200b1a80060241706c0c02c0a6010080300b1a4006024170206802c006024170900c0682360100905c6702c006010081980b04c066010170fc0c194266
  | 7, 0, 0 => 0x10091e40c02c53019c0402408030780440070100c02c5315c00019c04024170207702c0070cc370200c02c00019c04024171d80c02c0070240809c0c02c70001c04024080580b044007010750200c02c74001c040cc3c0200c02c0070107305c080300b001c0905c080480b0c40070100905c7202c31099c71038170200c02c0a70cc080300b04470001c60024170200c02c007
  | 7, 0, 1 => 0x100905c7f02c53001c04024170200c02c7e70100905c4403018001c090200c0480b0440070cc370200c1280b001c0413c170300b14c0070107d05c0802c31001c04024720300b0442670100905c280300b099c041f0170200c02c0070103305c080300b149c7b02417020280300b70100905c080f40b001c7b0100905c0c17c0b7010090200b1e831001c04024170200b0c4437
  | 7, 0, 2 => 0x2200905c240d00b001c0405c020300b14c0071ec040241706c0c02dc87024370200c02c0070108605c080880b001c040241706c0c0f8007214330dc080300b001c0405c3f0300b14c007010090200b0c411001c04024172100803000720c0905c080300b001c04024080300b044437024170200c0d470001c7b0100905c820300b7010092048002c31001c04024170200c02c237
  | 7, 0, 3 => 0x100905c0803094001c04024170209302c0072483305c0803091001c0905c08030911c0007010170203f03065001c0405c0b0c45315c0070cc170dc0802c31001c0905c08030901c00070100905c080308f015c7c05c082380b1c00070103305c080308c001c04234170200c2301370100905c080308b001c041e4080300b15c067010090200b0c400229c041f0170200c224007
  | 7, 0, 4 => 0x100905c9c03053001c9b0100905c720300b70cc170200c06070001c7b01009268080300b7010170200c1900b001c040243b0200c00005726460114080300b001c98024170900c02c0070100905c0825c0b041c04024960200c02c0670100905c0c02c53001c3305c080301a0000a7010090340803018001c04024170200c02c617010170200c02c95001c0405c081fc0b15c007
  | 7, 0, 5 => 0x1c40905c1b0300b029c042901728ca202c0070100905c0c22453001c04024a10204a02c0072200905c240300b08dc0428017020020300070103305c080300b171c04024170309f14c0070100905c0c02c9e001c0402417020160600071ec04024171100c02dc04024170200c274007010090dc080d80b001c040300b14c1115c0071f0170200c06870001c330dc080300b044007
  | 7, 0, 6 => 0x2b404024170200c001c170200c0482a02c0071ec042b0170200c02dcab010090200b0c4007010172a80102c57001c04024172a40c02c007010170200c02c57001c04024030300102c0070100905c0802c46001c0905c08030120600070cc170200c02ca8001c0405c08030a71780070cc170200c02c0a099c04024171c80c060267010a605c080300b001c0402417020a5030007
  | 7, 0, 7 => 0x10090200c0f800019c290cc170200c02c0071ec040240d0200c02dc04024b42000c02c0072cc170200c02c70001c040243b0200c02c00701009034080303e001c04024b20300b2c40070100905cb00040b001c09070170200c230007010170500c02c57001c04024170200c0604370100905caf0300b001c04024080300b2b8007010172700803057001c71024170200c0680a7
  | 7, 0, 8 => 0x100905c082ec0b001c3305c080a00c02c007010170200c0880b10dc0905c0c068531c00070103305c0c17c0b001c7b0cc170200c02c707010170200c22457001c040240c2e85f02c0070100905c0c10453001c04024080300b2e40070100905c0c02cb8001c042dc172d80c02c0072d404024080301a001c7b010090200c02c0671ec040241702031015c0912c170200c060007
  | 7, 0, 9 => 0x103305c820300b001c04024173040c02c007010090200c06000229c04024170200c0b00571ec040240803011015c04264450300b14c0071f0080300b1c000019c7b0100905c08030787010c005c080300b04dcbf024170200c02c0070100905c082f85e041c7b0100905c080580b7024172f4080300b001c04024812000c0600070cc080300b0000a019c04024170200c2f0007
  | 7, 0, 10 => 0x100905c0812000015c8805c240300b15c00701009270030200c001c0405c080304115c0071ec0905c080301202dc0405c0c0605315c0070100905cc803053001c04024371380c02c0070cc170dc0803018001c040cc1706c0c02c0070100905c080300b31dc60024170200c318007010990200c02cc5001c85024370203602c0070100905cc402cc3001c04024170300b308007
  | 7, 0, 11 => 0x1c4090200c02c0a019c04024380200c000057010080300b15cce001ccd0100905c080300b7010090200c2e81a001c7b0100905c0802c3171ec04024080300b1e9c04024cc1280b14c0070108d05c080301a04dc04024170203e0c40070100905c0802ccb001c04328170200c02c0070a471024170200c02dc04324170300b14c0070cc170200c0000a0bdc170200c068571c0007
  | 7, 0, 12 => 0x100905c080300b0b1c7b010090200c02c1170101728c0c02c00355c04024173500c02c26701017020c803057001c04024080303e0440070100934c080300b001c7c05c0802c311c0007010330200c00006015c7b01009204800300b73480905c080300b001cd1024170200c02c0a7010170200c29c00015c0402417020d002c107010cf05c080300b001c3305c0802c310000a7
  | 7, 0, 13 => 0x1ec0405c0c02c5315dc04024170204802c0071ec3305c370200c02dc71024170200c0282f7010173640c02cd8001cab010090200c0600070100905cd703053001c0905c080900c02c2370cc080300b04400029c04330081280b15c0070100905c080d80b171c0402417020d60300071ec04024080300b229c042dc1728c0c02c0070240c02c531c000019c040cc171100c02c007
  | 7, 0, 14 => 0x10090e0080300b001c04024170504802c0070100905ce10200c001cad1ec04024170305370ccb405c080300b001c0402417020e002c107010c90ec080300b001cdf0100905c08030007010090200c02cde001c7c0200c02c111c0007010170200c02cdd001c04024080740b000067010090200c37000019cab1ec04024080300570100905cdb0300b001c3305cda0200c02c007
  | 7, 0, 15 => 0x2d4040240802c31001c040cc0d0200c02c007010e805c080880b001c09070170200c068007010170200c02ce7001c091e4080300b1c00670200c02c571c000019c0402417030c614c007214090dc4e0300b001ce60100905c0803000739404024173900c02dc0402417020e302c0071c40905c0802c31029c0402417020be0400573880905c0803018001c04024150200c000057
  | 7, 1, 0 => 0x10090200c3b40b019c04024170200c1042c70103305c080580b001c04024173b00102c0070100905c0802ceb001c71024080300b0440a70100905cea0300b001c4f05c080300b1c00072483305c0803000015c0405c420300b15c0070241702c3114c70001c0402417020a206800701017020d703057001c0402417030e914c007010330200c02c00019c040cc1702031000057
  | 7, 1, 1 => 0x5c080080c02c70001c04024f40200c02c007010093cc0c02c11001c0405c08030c615c0072ac7b010090200c02dc040cc080301100005705c080fc0c02c70001c7b010f2024170200c7010090ec420300b001c04024cc0200b3c40070100905c0c02cf0001c040cc170200c1e00073bc090ec080b40b001c040241701c0b14c007010ee05c080300b001cad1ec0405c08030577
  | 7, 1, 2 => 0x5c0802c3115c70001c0405c08030e915c0070100905c0c02cf8001c0402417020071940070100905c08030f7001c3305c080301202c0070100905c082f80b041c04024f30300b0008a702408030122e80b001c04024150200c02c0070103305c720300b099c040cc170200c0002f70100905c08030003d9c040240809c0c0000570240c02c5304470001cf50100905c080300b7
  | 7, 1, 3 => 0x10090200c02cfd019c0905c080300b1c00070100905c080300b3f1c0402417020fb02c0070103305c0802c31001c040241702036068007010330200c02c7a001c04024080300b3e80670100905c0802cf9001c88024380900c02c00701009020ba02c31001c040cc170200c02c43701009054140300b001c3305c08030180000a70108d05c0802c3104dc04024171380c02c5c7
  | 7, 1, 4 => 0x1087404080300b001c040cc080300b0440070100905d000300b001c04234080300b04413701033204800300b001c080300b044571c0007024170500c02c70001c0402417020ff02c007024172700803070001c0413c170200c0d40070cc4b05c080300b001c0402417020fe02c0072483305c080300b001c04324170200c02c2c7010170200702c57001c0905caa0040b1c0007
  | 7, 1, 5 => 0x24330200c02c0a019c04038170300b14c007010250200c02c00019c04024170200c4180071c40905c0803018029c4f05c370200c02c0071ec04024170200c0f9c04024170200c4140070100905c0c23053001c04024171600c02c007024170200c02d04001c040cc080300b0008a701009020270300b001c0905c08030891c00070100905c0840c0c001c04408170200c02c007
  | 7, 1, 6 => 0x100905c080d01a001c04024170210b02c0070100905c084280b001c04024080d80b000067024170200c10470001c7b1f0170200c02c7070241c05c0802c31001c04094170200c1e0007010170200c15d09001c0402408068310000672d4040240803018001c7b0cc170200c02c0a71ec04025080200c02dc04024171080c02c2c73bc0905c080b40b0b1c0441c1728c0c02c007
  | 7, 1, 7 => 0x100905d110200c001c04094170200b0c4007010e805c0835c22001d10024170200c02c0070241c0200c02c11001c99114080300b1c00070100905d0f0040b001c60024170200c0680070100905c0803090001c00024170a00c02c2660107c05c082380b001c04024171380c0680070100905c0102d0e001c040250d0200c02c007010084300c02c11001c0405c080308c15c007
  | 7, 1, 8 => 0x100905c240d00b001c60024171100c02c007024cc0204a02c70001c041f0170200c068007324170200c02c70001c04024080300b4580070111505c080300b001c0905c080300b450007010090200c2e818001c04234170200c0601370100944c080300b001c04024170200b4480071c40905c080303e029c0905c083200c1c000701009020a202c11001cab010330200c02c007
  | 7, 1, 9 => 0x100905c084780c001d1d1ec04024170200c7010090201a0c411001c04024174700c02c007010090200c02d1b001c04024170211a02c0070100905c080301a08dc04024170200c464007024170a00c02c53001c7b024170300b14c7070111805c080300b001c04094080300b04400701117024080300b019c7b0103305c080300572d47b010090200c02dc040243b0202202c007
  | 7, 1, 10 => 0x112705c080300b001c0405c0c17c0b15c0071ec170200c02c571c1c0405c080312602c137010b305c080300b001c0905c420300b1c0007010090200c49400019c04024170200c001247010091380c02c00019c04024170212302c00702417020d703070001c0405c080312202c0070100905c0c48453001c04024080300b0012071f0170200c02d1f001c0905c240300b000237
  | 7, 1, 11 => 0x10094b8170200c001c0405d2d0200c02c0070100905c0828818001c044b0170200c02c0074ac3305c080300b001c0905c08030c61c00070241c05c0803018001d2a05c080300b2a00072b47b024170200c1c1c7b0103305c080300b70100905c240300b08dc04024170212902c0070100905c080d078001c7b010090200c2e80b70100905c080300b4a1c17020280300b15c007
  | 7, 1, 12 => 0x10094dc080300b019c04024170213602c0070100905c0849431001c04094170200c0600070100905c4e02c31001c044d4170200c02c007010094d0080300b001c04024170202202c2c70100905c081208c001c0905c08030e91c0007010170202202d33001c040240c14c000180570100905c084c80c001c040200c02d3115c0674c07b0cc170200c02dd2f024170200c02c007
  | 7, 1, 13 => 0x10090200c49411001c040241702036060007010091380c02c11001c040253b2000c02c007010091e40803006015c7b010090200c068067010080305700006015c040243b0200c0680070100905c084e80b001c04024170200c1e02370100905c084e40b001c6c0100905c082f80b71800905c0802c31001c0905c0801c0b1c00071800905c080300b10dc04025380200c02c007
  | 7, 1, 14 => 0x104f05c0803000015c85024080300b5000072d4040cc080300b001c04024170200b4fc0070100905c3114c00015c7b0113e05c080300b71ec04024170213d031c000cc080300b028066010090340c02c53001c040cc170213c02c007010090202701c0b001c60024080300b0440071ec09070170200c02dc041f0170200b0c4007010171100c02c57001c0405c083500c02c137
  | 7, 1, 15 => 0x10090305304400015d45010090200c02c0671ec04094170200c02dc04024170307814c0070107c0200c02c11001c040240803065000067010170203f03000015c04024170200c5100070114305c080300b001c04024170580b14c0070100905c0802c3108dca405ca30300b1c00071800905c0803142001c3305c0c02c531c000701033504080300b001c7b0100905c082880b7
  | 7, 2, 0 => 0x100905caa00400015c0402408060310000670100905c0b0c453001c040240c02c7a14c0070100905c0802d4d041c040254c2000c02c0072b4040240803000019c04024170214b0c40070254a05c080300b001c04025490200b52000701017021470300b001c0905c080308c1c0007010170203115c00015c04024080300b0442370100d0200c02c57001c0405c080314602c007
  | 7, 2, 1 => 0x10090300b14c11001c040241717551030007010171c80c02c57099c0402417020340600070100905c080301a0b1c0405c0c29c5f02c007010080301115c00015c04024810300b540007010170200c1e057001c04024170207f02c0070100905c9c03001001c3305c080900c06000753c0905c080300b029c04024171c80c1942670100905c0803023539c0405c080580b15c007
  | 7, 2, 2 => 0x10812000c02c57001c04024170200c02c3270100905d570300b001c041f0170200c0600070100905caa0040b001c04558170200b554007010090200c02c13019c6005c080302202c007010090e0080301a001c3305c370300b14c00701009021540300b019c040200c02c7a15c0070115305ca30300b001c040240c02c530008a71800905c0803018001c04024170200c02d527
  | 7, 2, 3 => 0x1009020180c411001c04024170215a02c007010094ec0c02c00565c0905c0c17c0b1c0007010080300b15c00229c04024170215802c0070703305c080300b001c04024170200c06023701017020470300b001c88024170900c0000572341c05c080300b04dc040200c02c1115c0070100905c140300b001c040cc080301a0000670100905c9c0200c001c043a01702022068007
  | 7, 2, 4 => 0x115e05c080300b001c0402417020be06810701009054080301a001c0402408030bc044007024170201b0300b029c04264450207f02c007024170208e02c70001c7b1800905c080300b70100905d5d0300b001c04024380900c02c007010991140803000015c7b0100905c080312571ec04024171380c02dc04570170200c02c007010170200c56c57001c040cc17020a202c007
  | 7, 2, 5 => 0x10090200c02cce001c09300170200c02c0a70103305c080d80b001c04024170200c58c0070100905c085880b001c920cc170200c0680071ec040241703053015c7b0107c05c080300b70103305c0806831001c0905c08031611c0007024170200c02d60029c04024cc0204a000057010c905c0803000015c04024081200b0000670100905d5f0300b099c04024170640102c007
  | 7, 2, 6 => 0x100905caa32001001c0402417020c803000701009020270301a001c0905c440300b1c00070100905d690300b001c04024170200c5a00070256705c080300b001c090200c1c000018057010330200c06811001c04264450200c02c0071ec040240802c31045c040240803000019667010090200c02d65001c04024080300b59000705c370200c02c20001c040200c29c0b000067
  | 7, 2, 7 => 0x100905c081fcc6001c0405c0829c0b0c40070100905c0802d6f001c04024082f80b0181070100905c0c5b80b001c7b010090200c0600671ec04024170300b14dc04024380200b0c400705c080301229c0b001c04024080300b5b400701009330081280b001c04024170300b5b00071ec0405c0803057015c04024171080c0000570101728c0c02d6b001c0405c085a82202c007
  | 7, 2, 8 => 0x3bc0905c080b40b001c040cc170203402c007010170200c02ca8001d74024170200b5cc007010095c8080300b001c7c05c0c02c531c0007248330200c02c00019c0405c080300b5c400702417020311c000015c09034080300b1c00070100905caa02d70001c040241702031001667010330200b0c400019c040241744482030007010090204802c11001c3305c0c02c530000a7
  | 7, 2, 9 => 0x1ec0402417020180c5c0e05c080300b0000a702408030891c000019c090200c044700000570117905c080300b001c600cc170200c02c0070100905d780040b001c0905c08030781c0007010090200c04400599c0405c085dc0c02c00701009021760300b001d75010090200c02c0071ec0405c080300b15dc040200c29c0b0440070100905c0801c00015c04024171080c02c007
  | 7, 2, 10 => 0x103305c080300b08dc1c05c080300b0001375f8044dc170200c02dc040247209c0c02c2670000905c240300b08d8042901728c0c0000570100905c08030180b1c7b010090200c0601170103305c080317d001cb5010090300b14c0070117c05c080300b001c040cc170203d02c0075ec0905c080300b001c04024175e80c02c007024171c80c02c70099c04324170200c104007
  | 7, 2, 11 => 0x1ec040cc170200c069cb5010091e4080300b72d4040200c02c57001c04024080300b608067024170200c02c3a001c090200c02c700008a7010090200c24400019c040243c0200c02c00705c080300b08000029c0402417021816000070100905c0812018001c04024170200c0001f721c330dc080300b001c8513c370200c02c007024812000c02c70001c04024080300b5fc007
  | 7, 2, 12 => 0x1ec04024170204802dc0905c1b0300b0000a72ac7b010090200c061c0413c170200c02c5c7010091c80803006015c040cc170200c194007214090dc080300b001c04264450200c3180070118705c080300b001c04024176180c02c00701009614080300b001c040cc170300b14c007010090200c02d84019c043a017020220600070108d05c0c02c5304dc04024080318302c007
  | 7, 2, 13 => 0x118905c080300b001c7b0100905c080316671ec040cc080300b019cef024171082d02c0070100905c1b0300b029c7b010170200c29c0b70118805c080300b001c040cc3b0200c02c007010090ec080b40b001c040cc172bc0c02c0072b4040cc170200c001c04024170500c2300071ec04024380200c02dc04038170200c02c00701009124080300b019c7b37c04024170200c7
  | 7, 2, 14 => 0x10090200c02c2c645c1c05c080300b15c0070cc17640080300b001c040cc030200c02c007010170200c02c20001c17020280fc0c02c0070118f05c0c02c53001d8e0100905c080300b70100905d8d0300b001c04024172880b14c0070100905c080300b631c04024170200c02c5c7010170218b0300b001c09070170300b14c0071ec0905c0803070015c04024170200c02d8a7
  | 7, 2, 15 => 0x100905c4403000015c04024172080c02c0070103305c080300b0b1c040240c068530440070100905c080b40b0b1d96024080300b001957010090200c02d94019c7c0cc170200c02c0070100905c3602c53001c0402417021930300070100905c081fc1a001c04024170305f02c0071ec0905c080300b1c1c04024170200c02d92701017020a202c57001c04024170683114c007
  | 7, 3, 0 => 0x10090200c02c00675c040200c0681115c007010090200c67000019c04024170300b66c0076680905c080300b001c04024080300b6640070100905caa0041a001c04024080301a04c067010170203602c57001c0405c5d02002030007010090200c02d98001c04024170203402c237010090200c02c0a019c040241706c0c02c0070100905c441fc0b001c0905c08031971c0007
  | 7, 3, 1 => 0x1009020be2e80b041c04024171c80c0980570100905c086800b001c04024171082202c0070100905c080300b159c04024170d00b14c0070100905c0805800015c3367c170200c02c0072d4090200c02c70001d9e0cc170200c02c0076780905c080b40b001c0413c080300b0000670100902c3114c00019c040240d0200c00005701009268080300b001c040200c29cba02c007
  | 7, 3, 2 => 0x10170200202c31001c0405c080fc0b0c400701099114080301a001c040249c0200c000067010450200c02da3001c0905c080300b609a27234170200c02c7004dc0405c080d00b15c007010092a80102c00019c0413c170200b0c40070100905c086840b001c04024080300b000067010330200c02cfa019c04024790200b0c40670103305c082f80b041c040200b0c457000067
  | 7, 3, 3 => 0x100905c0c19453001c04025a60200c02c007010170200c068a8001c040cc170200c0d40070107d05c080300b001c04020020300b0440071ec04024170301a14dc3305c370200c000057010080fc0c02c11001c04024cc0204a06800701033020270300b001c3305c08030891c0007024170200c02da5001c0402408030000148a70104f0200c02c11001c04024170200c690007
  | 7, 3, 4 => 0x100905c086a40b001c0905c080d80b1c00070100905c08030006a1c7b010090300b14c0672200905c2402c31001c0405c080306515c007010090200c22411001da705c080300b1c0007024080900c02c0a019c04024083200c000067010095a40c02c00019c040cc170200c2440071ec0405c080301a15dc04024171080c0680070100905c0822431001cef024170202d068007
  | 7, 3, 5 => 0x5c080300b080a8001c040200c0880b04c0670cc170200c0000a015c0905c080a00c164007010090200c31800019c04024170500c0600071ec0413c170200c02dc096b0170200c02c007024176ac080300b001c04324170200b0c40070100902080030c6001c0905c080300b6a8007010091080c02c00019c040240835c0c000067010f2024170200c001c88024240300b044007
  | 7, 3, 6 => 0x100905c08031b1001c04024170200c6c00072b47b0100905c080c5c6005c450200c02c0070100e05c080301a001c046bc170200b0c4007010090200702c00019c000241706c0c02c0a60103305c080305e001dae024170300b6b40070100905c0c02c530b1c7b01017020020300b70100e05c1b0300b001c090200b0c4700000671ec0405c080fc0c02dc04324080300b044007
  | 7, 3, 7 => 0x10096d4080300b019c71024170200c02c0a76d03305c080300b001c040380d0200c02c00702417020d00b40b001c7c05c08030891c0007010090200c3a411001c7b0100905c08030897010a428c0c02c00019c0405c086cc0c02c0072d4040240803000015cad1ec0402408030117010090200c02db2001c0402417020e90c4007010170200c02c570b1c04025080200c02c007
  | 7, 3, 8 => 0x100905c5d60401001c0905c080a00c02c2670100905c0823031001c046e0170202202c0070100905c080740b001c040241706c0c06800747404024170200c001c04024170300b6dc2670103305c081fc0b001c04038170201602c007024170900c02c0a099c04234170200c04c0571ec0905c080301a1c1c046d8450200c02c0071ec88024170900c02dc7b0100905c08030417
  | 7, 3, 9 => 0x10170200c02dc1001c040cc170301814c0070100905c1b0580b001c040241701c0b00026701009021c00300b001c090dc080300b6fc007010096f8080300b019c0402417020a20000570100905c080305c6f5c09070170200c0000570100905c08031bc001d96024080300b028067010090200c23011001c0402408030ba02c007024176ec0c02dba001c04024170200c6e4007
  | 7, 3, 10 => 0x4024170200c7140073bc3305c080b40b001c0402417020340000570100905c0c17853001c04024171100c02c437024170200c1c1c4001d2b024080300b70c00701009054081200b001c04024080300b708007
  | 8, 0, 0 => 0x2140905c080300b1c00080100905c080300b00184801009728170200c02c0080100905c080300b4cc0080108d024170200c0000583bc04024170200c0680080100905c08031c902c0080103305caa0200c02c0080100905c087200c02c008010170200c71c0b15c0080100905dc60200c02c0080100905c080300b608008024170200c1280b1c0008010090cc170200c068008010090200c02c5304400800060024170200c02c007
  | 8, 0, 1 => 0x1009524170200b0c40080100905c087380c02c008010090200c02c00019cd80100905c08031cc02c008000040240802c310440070100905c720200c00005801009021810300b00006800004024170200c02c2370100905c080500c02c0080100905c370200c02c0080100905c08030a202c0080100905c5d0300b14c0080000402417030530000570100905caa0200102c008000041f0170200c02c0070100905c0872c0c02c008
  | 8, 0, 2 => 0x108d024170200c02c0080100905c08030220600080007b0100905c080301a70000405c08030570000570100905c080301a0c40080100905c0874c0c02c0080100905c083200c00400801009204170200c000058024170200c02c111c00080100905dd20200c02c0080100905c087440c02c008010171c8080fc0c02c0080100905c087400c02c0080100905c080300b70c0080100905c490200c02c0080100905c080300b73c008
  | 8, 0, 3 => 0x100905c080301814c00821404024170200c0d40081ec040cc170200c02c00801009754170200c02c00800004024080301800006700004024170300b14c0070108d024170500c02c008024170200c02c70000108010090cc080300b000068010170200c02c572a00081c404024170200c0600080100905c450200c0000587500905c080300b1c0008010e8024170202202c0080100905c08030a702c00801017174080300b15c008
  | 8, 0, 4 => 0x100905c0802ddd0c400801009204170200c02c0080100905ddc0200c02c00876c04024170200c02c0080100905c08031da02c0082140905c370200c02c0080100905c080300b764008024cc05c080300b1c000876004024170200c02c0080100905c080300b5c00080100905c08031d702c0080100905c720200c02c0080100905c080300b7580082200905c080900c02c0080100905c080309702c0083bc04024080300b000068
  | 8, 0, 5 => 0x10a0024080300b0000681ec710100905c080300b8248090cc170200c02c0080100905c080300b7800081c404024170200c0f80081ec04024170200c0880b8000ad0100905c080300070100977c170300b14c00801009174030200c02c008010090cc170200b0c40080100905c450200c02c008010091e4170200c0680080100905c08030000280580000405c080300b15c0070100905c0c02c53000268011de024170200c02c008
  | 8, 0, 6 => 0x100905c080300b4c40083bc04024080300b0440080100905c082f80c178008011df05c080300b15c008010170200c02c570002680100905c080303402c008010090cc080300b0440080100905c082d80c02c0081ec04024170200c02c5380100905c080300b001e280007b010090200c02c067010090200c02c310000683bc04024170200b0c40080100905c080300b784008000040243b0200c02c00702417020240300b1c0008
  | 8, 0, 7 => 0x7b0100905c0802c3170100905c9c0200c02c0080100905c080301a0001380100979c170200c02c008010090200c7980b0000680100905c081080c02c008010e8024170200c06800801009794170200c02c0080100905c0828c0c000058010090200c7900b0000680100905c080300b001e382900905c080300b1c000800004024030200c02c0070100905c080300b0000a801017364080300b15c0080100905cb20200c02c008
  | 8, 0, 8 => 0x1099024170200c0000580100905c087a40c02c0080100905c0828c0c02c0080100905c087900b0c4008010090200c7900b1e80086d004024170200c02c0080100905c080300b5cc00800004024170200c02c2c70007b010090200c02c117010090200c02c310440080100905c083400c02c0080100905c080308902c0080100905de80200c02c0080100905c080300b6b4008010091e4080300b000068000040cc170200c068007
  | 8, 0, 9 => 0x1c4040cc170200c02c0080103305c080302202c0080100905c800300102c00801153024170200c02c008010090200c7900b0440080100905c08030e002c0081ec0445c0905c080300b8010e8024080300b00006800004024380200c02c0070100905c080300b02806824804024170300b14c00800004024170204802c00701099024170207f02c0080100905c080300b7a8008010090cc170200c06000801156024170200b0c4008
  | 8, 0, 10 => 0x7b804024170200c02c008011ed024170200c02c0080100905c083200c02c008011ec05c080300b15c008010a405c0828c0c02c0080000905c0803070000057010091e4080300b0440080100905c085a80c02c0080100905deb0200c02c00800004024170200c001667000040cc080300b000067000043a0170202202c0071ec0402417021810300b80100905c082f80c000058010090200c02c0004c0680103305c080300b000fa8
  | 8, 0, 11 => 0x402417020be02c1070100905c720200702c00800004024150200c02c007010e8024170200b0c40080100905c08030180c40080100905c080304a0000581ec040243305c080300b8010097d0170200c02c008000ab1ec04024080300b7011f3024170200c02c0080100905c080300b001f285f87b0100905c080300b80100905c080300b7c4008011f0024170200c02c00801099024170200c02c0080100905c087bc0c02c008
  | 8, 0, 12 => 0x10e8024080300b0440080100905c0d0200c02c008000920cc170200c02c00753c04024170200c02c0080000905c080300b1c00070100905c9c02080030008000040cc170200b0c4007010870cc170200c02c0082140413c170200c02c00821404024170200c0000580100905c082f80c02c00822004024170200c0680081ecef0100905c080300b80100905c082000c02c0080100905c0802c310001380100905caa0300b14c008
  | 8, 0, 13 => 0x10091e4170200c0600080100905c08030110000581ec042800905c080300b80100905c080301a1c0008000040240809c0c02c00722004024170900c02c0080000905c08030891c0007010172a8080300b15c0082b47b0100905c080300b8000040cc080300b0440071ec040253705c080300b8010090200c02c110001380100905c080301a15c0080100905c080300b028108010097d4170200c02c0080100905c080300b000068
  | 8, 0, 14 => 0x10097dc170200c02c0080100905c080300b0002180103305c086040c02c00822004024080300b0000680100905c080300b1e8008024170200c02c7047c0080100905c722000c02c0080100905c08030010680081ec04024170300b14c0080100905c080300b5ac0080100905c08031f602c0080100905c08030000400580100905c080302d068008024170200c02c700002681ec04024170200c02c3181ec0402417020e40300b8
  | 8, 0, 15 => 0x100913c170200c02c0080100905c08030180001380100905c080300b0001080100905c240300102c0081ec040247905c080300b80100905c0806c0c02c0080100905c080300b0008a81ec0405c080300b15c0080100905c080304802c0080100905c080300b044008010090200c02c570000680100905c086040102c0080100905c080300b7e80080100905c080300b7e4008011f8024170200c02c00801009330170200c000058
  | 8, 1, 0 => 0x100905c080fc0c02c0083bc040cc170200c02c008010090200c0b40b0000683bc04024170202d02c00822004024170200b0c40080100905dfe0200c02c0080100905c080300b580008010e805c080302202c0080100905cc40300b14c0087f404024170200c02c008000040cc170200c0600070100905c0802c315540080100905c087f00c02c0082b47b0100905c080300080100905c080900c000058010097ec170200c02c008
  | 8, 1, 1 => 0x1203024170200c02c0080100905c080320202c008010a4024170200c000058024171c8080a00c02c0080100905c081100c02c00822004024080300b0440080100905c080300b80400801099024170200c3180080100905c0802c3115c0080100905c080300b002008010090200c0040b00006801009330170200c02c00801009300170200c02c0080100905c080080c02c008010170200c0880b0001387fc04024170200c02c008
  | 8, 1, 2 => 0x100905ca32000c02c008010170200c02c573600080100905cec0200c02c0080100905c080040b0c400801009814170200c02c00800004024170301a14c0070007b0103305c080300b70103305c080300b0c4008010090200c02c1115c0082ac04024170200c02c0081ec04024170200c02c138010a00cc170200c02c0080108d024170200c0680080100905c080300b8100081ec043a00905c080300b80100905c0c02c5330c008
  | 8, 1, 3 => 0x24172a8080300b1c00080108d024080300b0000680100905c0c0880b14c00821404024370200c02c00801017022090300b15c008010331e4170200c02c0080100905c720200c02c26882004024170200c02c008010090dc080304a02c0080100905c450200c068008010090200c0040b0440080000405c080301a15c00781c04024170200c02c0080103305c08031e402c0080100905c080300b818008010090dc080300b000068
  | 8, 1, 4 => 0x108d024170200b0c4008010e80cc170200c02c0080100905c080302d060008010090dc080300b0440081c40405c080300b15c008010170200c0880b15c0080100905c08030181c00080100905c080301a0000a80100905c087300b0c400801009324170200c02c0080100905c080300b0005c824804024170200c2440080100905c370200b0c40080100905c08031c702c00801099024450200c02c0081c404024170300b14c008
  | 8, 1, 5 => 0x100905c0828c0c06800883004024170200c02c0080100905c720200b0c40080108d024080300b0440082d404024170200c02c0080100905c080300b43800800004024170207f02c0071ec0905c080300b1c0008010090200c02c1170c0080120b024170200c02c0080100905c080300b028268000040241702c3114c0070100905c08030010600081ec880100905c080300b80100905e0a0200c02c00801009114080300b000068
  | 8, 1, 6 => 0x1ec04024170200c0040b80120f024170200c02c00800004024172a80102c00700004024080300b04c067010091c8080300b044008010b70cc170200c02c0080100905c450200b0c4008010090200c02c000280681b004024170200c02c00801009204170200b0c40080100905c080a00c02c0080100905c088380c02c0080100905c0c0040b00026883404024170200c02c0080a404024170200c02c008000040240c02c53044007
  | 8, 1, 7 => 0x100905c0c02c530021080100905c080300b1d000801099024170200c0680080100905c08030000282f80100905c080300b68c00821404024170200c02c5c80100905d810300b14c00801009114080300b0440080100905c08030ba02c008000040200c02c1115c00700004024170500c02c0070100905c370200c06000801009204080300b04400801075024170200c02c0080000402417270080300070100905cbe0305f02c008
  | 8, 1, 8 => 0x220040cc170200c02c0080100905c080300b002148010090200c02c110000a800004024170301814c0070100905e130200c02c00801017021810300b15c00801009848170200c02c0080100905c080880b000108010a40241728c0c02c0080100905c082000c0680080100905cd90200c02c008010090cc170300b14c00801009020a30300b000068010170200c02c578440080100905c080300b0002680100905c0802c310000a8
  | 8, 1, 9 => 0x100905c080321702c0080100905c0c02c53858008010090200c02c00019f280100905c080312602c00801099024080300b0000680000405c080301815c0070000402417020c803000701009204170200c0600080100905c0828c0b0c40080103305c080300b15c00800004264450200c02c0070100905c088540c02c00801099024082000c02c0080100905c720200c0600081ec04024170dc080300b8010a00241702181030008
  | 8, 1, 10 => 0x100905c080301202c0081ec04024170200c75c0b81ec04024171c8080300b8010090200c02dea044008024170200c0880b1c00080100905c080300b00043801009020a30300b0440080103305c080302d02c0080007b0100905c0c02c5376b804024170200c02c0080100905c0c02c3114c0080100905e180200c02c0080100905c080300b14000800004024cc0204a02c007010a0024170300b14c0080103305c080300b1c0008
  | 8, 1, 11 => 0x10090200c1280b0000680100905c080301a0001080100912c170200c02c00824804024170200c02c0081ec0402417114080300b80100905c080300b8640080007b010170200c02c5771ec040248105c080300b80100905c0c7900b14c00800004024171080c02c00776c7b0100905c080300b8000ef024170202d02c00701099024170200b0c400801099024170200c02c4380000405c080300b2a0007010a005c080300b15c008
  | 8, 1, 12 => 0x1009020be0300b044008010170200c02c57870008010170200c7900b15c0080121b024170200c02c00801009330170200c06800821404024080300b0000680100905c082f80b0c40080103305c08031c902c0080100905e1a0200c02c00801099024080300b0440080100905c083500c02c0080100905caa0200c000058010091e4170300b14c00802417020be0301202c00822004094170200c02c00801009330172080c02c008
  | 8, 1, 13 => 0x100987c170200c02c00821404024080300b0440083947b0100905c080300b8000040cc170300b14c0070100905ca30300b000268010090200c1280b04400887804024170200c02c0080100905c080300b874008010090200c02c0001810801009258170200c02c00821404024170200b0c40080100905caa0200c02c0080100905c080300b2c40080100905c081280b0c40080107905c080300b15c0081ec04024170200c02c0a8
  | 8, 1, 14 => 0x100905c0803018000068011b6024170200c02c0080000905c08030181c00071ec04024170200c02c0080243305c080300b1c000801009020240300b0000680100905c082f80c0600080100905c082000c0600080100905c0802c3100010800004038170200c02c0070100905c190200c02c0080100905c0802c3104400801009330080300b0000680100905c088800c02c00800085024370200c02c00702417021810300b1c0008
  | 8, 1, 15 => 0x1c40905c080300b0000a82800905c080300b1c00080100905c083100c02c0081ec0402417020be0300b80107c05c080300b1c00084c07b0100905c080300b888804024170200c02c0080100905c080900b0c400801009330080300b044008010a4024080300b0000680000405c080300b0800071ec042640905c080300b800004024170200c02c5c70100905c088840c02c00801009330170200b0c4008010090200c02c11000108
  | 8, 2, 0 => 0x4024080300b0280670100905c080300b30c008000040241706c0c02c0070100905c085e00c02c0080100905c08030180440081ec04024170200c1280b85d004024170200c02c008010a4024170200b0c40080243305c370200c02c00800004024172080c02c00701009020240300b04400889004024170200c02c00800004024170305f02c0070007b024170200c02c7070100988c170200c02c0080100905c080300b001a28
  | 8, 2, 1 => 0x100905c080300b000fa81c404024170200c02c008000042b0170200c02c007010170200c0b40b15c0080100905c0c02e2514c0081ec04024170200c02c1182d404024080300b000068010170200c02c571c0008011ed0cc170200c02c0080100905c080300b5200080247905c080300b1c00080100905c0c0b40b14c008010a4024080300b0440080100905c0c02c531c00081ec850100905c080300b8024170200c7900b1c0008
  | 8, 2, 2 => 0x100905caa0200c0680080100905c080322902c00801086024170200c02c0080100905c080300b0022880100905c080300b3140080100905c720200c1940080100905c080322702c00801009524170200c02c00865804024080300b00006822004024380200c02c00801009898170200c02c0082ac7b0100905c080300b80100905c240300b0002680100905c080300b14c00800004024080300b0000670103305c082000c02c008
  | 8, 2, 3 => 0x1017020800300b15c0088b404024170200c02c0080100905c800300b14c00800071024170200c02c0a73bc04324170200c02c0081c404038170200c02c0080100905c080300b500008010091e4170200c0000580100905c080322c02c0080108d024170204802c008010094dc170200c02c0080100905c0803018000268010170200c02d3115c008024170200c0b40b1c00080100905c0802c310022b80122a024170200c02c008
  | 8, 2, 4 => 0x100905c5d021810300080100905c080300102c0080100905c08030700000581c404024170200c0680081c4040241706c0c02c0080000402408030ba02c00701009284170200c02c008
  | 9, 0, 0 => 0x75004024170200c02c0080100905c080300b0440080100905c080300b0000680000905c080300b1c00070100905c082f80c02c0080100905c082000c02c00801099024170200c02c0080100905c0828c0c02c0080100905c080300b0000a80100905c450200c02c0080000405c080300b15c00701009204170200c02c0080100905c720200c02c00800004024170300b14c0070108d024170200c02c0080100905c370200c02c008
  | 9, 0, 1 => 0x100905c080300102c0080100905c080300b14c00800004024080300b0000671c404024170200c02c00800004024170200c0680071ec04024170200c02c0080100905caa0200c02c00824804024170200c02c0080100977c170200c02c0080100905c080300b00026800004024170200c02c0070100905c5d0200c02c00800004024170200c00005701009330170200c02c0080100905c080300b000108
  | 10, 0, 0 => 0x4024170200c02c007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe78e07bd83b0000787ffc1f000ff807f80000000000019b799cdcd8000000007fffffc0000007ffffff000000007e403f4fc807f9e6000000cfff8019fdf003f0001e0000f000c0001e1fffffffffffffff800000000
  | 0, 1 => 0x1fe07187824380f70f91e7fe0000ffff801ffff0000383e001ff00ff3fe01fe000073c703dec1d8787bcbff00066de673736ccece5d95ffffff0000000000000003fc0001ffff003fffe007e0e03f83c1f1e1f8383f3ff
  | 0, 2 => 0xe0f8007fc03fcff807f9e601cf1c0f7b0761e1ef2c0383e001ff00ff3fe0000780e03f83c1f1e1f838000fcff00007fffc00000000001ffffff00000001e1ef2c007c1ffe00ff00c01fe01860073c703dec1d800000000
  | 0, 3 => 0x66de7fff36000000001fe30e30f7b077e1e10d3fc039e381e000e03c3de5807fffffc0000007fffc00001c07f0783e3c3f0707e601fff32433191926626344d4739ff80000003fdfdfd80000336c000000667672e00
  | 0, 4 => 0xe0f8007fc03fcf0007e1e6380fe0f07c786000000003fc0001e0f8003fffe007e0e03f8000000078383f300fffffff83e3c30000000000000000f7b0001e1e003f3ff9e39ffff0ec00000000007ffffffffff80003ffff
  | 0, 5 => 0x66d8000000000000001f9ffe00ffc07e1fe003c30039e3800000003c3de5807fffffc3dec1d8000000001c07f0783e3c3000078601fe000000000001e1e00000000001fffffffffffffffffffffc00000078383f300
  | 0, 6 => 0xe0f8000000000ff807f80001cf1c0f000701e1ef2fcc0019b79900cd333b397610073c7001e0018787bcbffff00000000000ffff80001ffffff0078006000000003fc61c7e109f13c3c21a00707c00001fe01ffc03fc0c
  | 0, 7 => 0xff00007fffc00f070001f8000cdbcce6e6d99d9cb800039e381ef60ec3c3c0000707c003fe01fe7fc000000e0f8000780038ff807f9e6000000ffffffe1f1f033fc739fffffffffc00000000707c003c001e07fc03fcf3
  | 0, 8 => 0xff00000000000f07000001fe30e3f084f89e1e10d3ff800001ff00003fe0000780e00003c1f1e078383f0fffff8007fffffc000000000380fe00078007e0e0fcffc0019b618c40cb33b3976571fc07fc1f1e187c7c0cff
  | 0, 9 => 0xff00007fc0000ffff801e0380fe0f000781e0e0fcfcc7c1ffe00ff00ffe01fe798e03f803e0e1e78383f300e0ff8e0000000ff8f7fe0001c0000f000701e00f23cffffffe0000003fe01fe000073c703dec1d8787800fc
  | 0, 10 => 0xffff80003ff00007fe07ffffff0f00070000000000000001fffffffffffff80018007fc00fe07807ff0f3e3f80f87c1c3c0f8f81801fff000ff807f80000000000380001e000e03c3de479ff8c38ffffffff878434ff
  | 0, 11 => 0x1c07f0783e3c30000787fe000cdbcce6e6c1818c2b28701ff7f9fdfdff3f3ffffffffffffe01fe00000000000000007c1c3cffffffffe000cdb00000001818c28000019b60000003018191000e03f8001e001f8383f300
  | 0, 12 => 0xe31f81807c4070080f8ffe01c0000f7b0701e1e003f00019b799cdcdb018191657f80003fffe000000000fc1ce07e7f83bf8ff7f07001fe000000007ffffff0000fffffffe000f00000000007ffc0000000007fffffc00
  | 0, 13 => 0x1f07ffffc03fc007f807e7c00fffff80007ff0000fc3fffffe00000000000007fff8c38fc213e27ffffffffffffff8000000000078601c03f1cf0fb78fe11e0dc307fe00000ffff001fffe078073c73c213e20787bcb00
  | 0, 14 => 0xe78e07bd83b0f0f791fe000f00f000781e000fcfcffc1fffffff00ffffe01fe0f8000001fe00003fc000cff000007bd800ffff80001fffffffffffffe0e0fcffffffffffffffffffffff800000003ffffff8000000ff
  | 0, 15 => 0xe00007bd8380f0f791fffffcdbffffffc000000003fc0001e109003fffe00007f80003ffffffffffc00ff0000000000000fffffffffc1f000ff807f99900cb30bffffffffffffffe01fe79800336f019181667672eca
  | 1, 0 => 0xfff8007fc03fcffffff9e7ffc000ffff871fffff23ffffffffff00ff3fffffff9800336fc001e07e767fef3ffffff8000000ffffffe06000f00f078787e000fcffff3ffc1fff8fffffc1ffff8000003c001e078003f0f3
  | 1, 1 => 0x1ce7fe7fbfbfb0000000000000000f7b0761e1e003ffffffffffffffffffe007e000336f339b9b6676400c800066de7f3f3eccece5d943e0fff007f8060000000000019b7fffffff33b3977ffffffffc1f1e1fffffffff
  | 1, 2 => 0xfffffffffffff0f0f79601ffffffff807f9ff00ff3cc03fffe00000ec0001ff81fffcc90c0006498080d10100e78e07bd83b0f0f797ffffffffffff801ffffffff00019b799cd00333b39764000336fff9bff667672efb
  | 1, 3 => 0x66d8641434ccece5c01c7f01fff87ff81f1f030000019b79fffcdb33b39765000336ff39bfb7e767fefbe3f80f87c1c3cfffffffffc1f000ff807f9ff1efffffffe001ffffff3fffffe7ffffffffc001e07fffffff3
  | 1, 4 => 0xff00007fffc000f0f001f9fe0000f000001ffff003c00019b79fcdcdb3fb3977d7f83f83ffffe1ffffff3ff1c0000783e000f070001f8000f000f7b0061e1ef0fff83fe381ef60effe3dffffff8336fffff9b7ffff2efe
  | 1, 5 => 0x1c000078003c0f0707e1e63e0fff007f80600d9008200019b799cdcdbffffffffff80003339a007fffc00c8e0f8007fc03fcffffffffe39cffcff7f7f7fefefeffc701fc1e0f8f0fc1c1917f007fffc00000000003ff00
  | 1, 6 => 0xff07f0783e3c3fffffe7fe3800000000001e0e0000007c1ffe00ff00ffffffffffe7ff800000007ff83ff00ff00007fffffcffff801fe3e0ffff07ff87e0fffcffc701fc000f800c01c001860e03f83fdfde1ffbfbf3ff
  | 1, 7 => 0xffff8e0000000ffffffe01ffffffffffffe1e1ef2ffc739ffe0000003ffffff800003f7f33ff9be677f2fce00e78e07bd83b0f0f615fdc1f000ff807f81e00f23cc7c1ffe00ff00c01ffff87f1fc07c3e0e1e07c7c0c00
  | 1, 8 => 0xfffffffffffc3000000000000000cce6e6999d9cb3287ffffe00ffffc01ffff87f1ffc7c3fee1f87c7fcfff00e00e07818380f0f01001c7f01f0f83879ffff0f000701fc1e0f8f0fc1c1f9fe7ffffffffffffffffc0000
  | 1, 9 => 0xff00007e7f400ffff801f9c1f000ff807f80000ff00c0000000000003fffffffff07fc73ffedffffc7bffffff1871f8427c4f0f0ffe07fe0000ffff807ffff003f3fc00001ef6003fffe007e0003f6f33fb9be6767efff
  | 1, 10 => 0x66de7fff36cfefe5dfc000fdb007800799d9fbffffc1fc1fffff0c000000007fffffffffffff838000fce0f8007fc03fcff80791e7ffffff0000001ffffff003ffffffe0f8f0fffffff807fffffc3dec1d8787bcbff
  | 1, 11 => 0x66de673736fffffff943e0fff007f80666ff34cf7fffffe6000ffcc041ff81800336f32019a667672e001c07f0783e003f0707e7fe380ffb0000001f9f9ffc0073ffffe0f8fffc1c1ffff8003f800001e180003f303
  | 1, 12 => 0xffff80003fc00007fe06000cdbfffffffffffffffc701fc1e0f8f0fffffffff800000000000078383f3ff00e78e00000000f0f797e7fe0fe00000001fffffcc000019b799cdcdbf3f3fffffffffffffffff80003c3ff
  | 1, 13 => 0xffffff87bd83bffffffffffe0000ffff801ffe0003f3ffffffffffffc3c01e4798e73ffffffffffffffffffff007078427c0f0f086000380fe0c07c607e0e0fcffc0019b799cdcdb320196617ff3c73fffe1dfffffcbff
  | 1, 14 => 0xfff992180c0c133131a26a000cdbfce6fec000000000001ffe000000fffffffff8070003fe01fe7fc03fcf31f07fff83ffc3f0707e7fe000cdb0000001ffffffc03fc7fffe1fff1fc3fe1b8671fc07c3e0e1e07c7c0000
  | 1, 15 => 0xe78e07bd83b0f0f797fe01cf1c00780061e1ef2c00000000000000001fe01867fffffff3fbfb80000000000e78007bd83b0f0f797fffe00000000000000000003fc61c7e109f13c1c018007ffc3fc3e1e1e07ffc0c00
  | 2, 0 => 0xff07f07ffffc3ffff801f9fff32433191926600340c7ffe6486600320cc4c68988000003ffffff80003ffff00066dfe737f6f0007e1e7fe0000fffff81ffff003f38000000000003fe0000000e03303c1f1e178383f2ff
  | 2, 1 => 0x1ce7fe07bd83bff7f7f7ffc630030080808010101003800001ff00fd3fe01fe798f800003dfe0007bfc00fc00e78e07bd83b0f0f7fffe0000000f7b0001e1ef03fc0019b799cdcd800019701707c003fe01fe7ff83ffff
  | 2, 2 => 0xffffffe003e0fff0fff87e00ff00c33fc0001ffcd003fffe007c0000003ffffff8000000fce3f8007fc1ffcff8fff9e7fe30e3f0fff8fe1e10d030001fb7f9fdfdff3b3ffffff83fec0000007ffffff00
  | 2, 3 => 0x7fffc000000001f8000cdbcce6e6d9fdfcbb280019b60000003ffffffff8003c0001e001f8003f3ff1f07ff803fc030fff81e1801cf1c0f7b0061e1ef2ffc0019b799cdcdb33ff97e77f80003fffe1e7fffc00fc
  | 2, 4 => 0xff00007fffc00ffff80191ffffffffffffe1e1e003f3ffe6480000000cc4c68807ffcc9000000000000000000ff8f87bd83f0f0f79ffffe00000f7b0001e1e003f000003799cd0d333b206640000003f201fa000000000
  | 2, 5 => 0xfffff00000000ffffffe00000cdbcce6e6dffd9ffbeffc0001ffff003fdfc007e7f8c083fffe607fffc10fcffffff803fc03ffffffe19ffffff00007ffffffffc0c039e381eff0ec3c3de5fffffffffff9bff000000000
  | 2, 6 => 0xffff801f801cf1c0f7b0760000003f3fc0001ffff003fffe007e707c003fe01e07fc03fcf300187180003c4000006800000cdbccfee6d99d9cbbfbffffffffffffc0001ff81ffffffc0000007ffffffff
  | 2, 7 => 0xff180078427c4f0f086801fe00000000001ffff003f00019b799cdcdb3fbff7ff8003c0001e0018787bc3fffcfff07ffe3fff0707e7fe01cf1c0f7b0761e1ef2f2803fffe1ef60ec3c3dfffff07c003fe01fe7fc9bfdf7
  | 2, 8 => 0xff00007fffc00f07000001fe0000ffff8001e1e0000003fffe0000fffffffffff800336ff39bfb667672ecaff00007fffc00ffff801f8000000000000199d9cb00383e001ff00ff3fe3dfe798f83fffffffff803fc03ff
  | 2, 9 => 0xffffff87bd83bffffffe00000cdbc0646040000000000000000000003c3c21a007e7ff83fe01fe7ff83fff300066de042704ccece5c01c1ffdf0000001ffdfffc03ffe1c7ff09ff3ffc3fe79f00c003c201e2784003400
  | 2, 10 => 0x7e0783e3c3f0607e7fffe30e3fffff89ffff0d3f3fc0001e109003c3c200007fffffffffffff8003f0f3ff00007ffffc0fffffe1ffffffffcfffe7e000000000001981e0c8f0bc181f97dffffffc3ffe1f87ffc0f0c
  | 2, 11 => 0xffffffffffffff0707e601fe0000ffff801ffff003c0701fc1e1f9f1fc1c1f9ffff800033ffe007fffc00fc00066d8000336ccece5c0401cf1c0f7b0701e1ef2ffc000001e000f00000000000073c7001e00180003c3ff
  | 2, 12 => 0xfff8000000000ffff80001fff324331919200000000383e001ff00ff3c2001a000e03fec01fa01803e4030c00066de673736ccecfff9601cfff0f7b0761e1ef2ffc0019b79fffcff33b3977f80000000000000000000ff
  | 2, 13 => 0xff1871f8427c4f0f080000000f00f0787860000f0ffc7c1ffe00ff00c01fe01fff1ffffc3e0e1f87c7c0f0000f80f800003c000001801ffcf1cffff8761e1ef2ffc700001e0f8f03c1c0007e0003fff339b9be67672fca
  | 2, 14 => 0xff0000783e000f070001f9c1f000ff807f9e000003c383e001ff00ff3fffffff9fffffffc213e27ffffff00ff18718000000f0f086801c1f000ff807f9fe00fe3cc03fffe0000f0c0001ff81fffc3fffe1ffe7fffc3c00
  | 2, 15 => 0x1f07ff803d803007f80619fe0000ffff801ffffffffc0000019900cd333b396617f8000001e0007fffc00fcffffff8000003ffffffe00380fe0f07c787e0e0fcfcffc0001fffff13fffe007e0e73ff3fdfdfd8787bcbff
  | 3, 0 => 0xff00007fffc00ffff819f8380fe0f07c787e1e1fdfff83e0019f00cf3fe01fe79fffffff339b9b000000000e0f8007fc03fc0f0079001ffffffffffffe0000003fc039fbf9fffcff3fbff7ff8003c6031e81986063cbff
  | 3, 1 => 0xff000007c1c00ffff800000000000000001ffffffffc000001e000f03c1c1f9fffffffffffffff800000000ff00007fffc00cfef801f9ffffffffffffe000000003fc0001ffff003fffe007fff80003fffe007fffc34fc
  | 3, 2 => 0x66dfffff36ccece5dfdffffffff807f9ffffffc0383e0000000000000000007fffffffffe000000000000007ede673736ccecfdf95fffffffffc7fe00000000383e0001e000e000000000707c003fe00007fc03fcf0
  | 3, 3 => 0xe0fe6d8000000ffecffc01ffffff0078007fffffffff83e001e000f0000000000000336ff39bfb667672ecae3f80f87c1c3c0f0f01001ffffff0000001fffffcc007c1fffe1fff1c01fe01860f83ffc01f001803fc030c
  | 3, 4 => 0xff00007ffffffffff801f9c1f000ff807f9ff00fc3cc000001ffffff00000007ffffcc90cc646498080d1350007ff8000003000000600000000ffffffe000000000039e3818f40cc3c3de5ff8073c703de01d8787bcbff
  | 3, 5 => 0xff18007ffffc4ffff869f9ffffff0f83879ffffffc038fe03e00000003e3e06007fffffc0000007ff83ff00ffffff8000000ff7f7f600000000fffffffe1e10d3fc039e381ef60ec3c3de1ff8003f6f33fb9b800000000
  | 3, 6 => 0xf8f81801fff000ffffff9ffff003f3ffffffffffffffe01fe007fffffffe00007fffffff00000006673400cfef80191c1f000ff807f80000003cfffe0486602320cc4c08007ffcc90cc646499898d100
  | 3, 7 => 0x3fc03000000019fff000ffffff9ff00ff3cc0019b79900cd000000000000336ff3fbfbe67672eff1c07f07fffffff0707e7fe000000f07c7860000003fc0019b799cdcdb33b3977fff83c03fffe01fffffc3ff
  | 3, 8 => 0xffffe6737ffccecfff96380ffbcce6e6df9f9fff2bffe0006632320cc4c681a800336f339b9b0000000ca1f07ff8000000007f806003e0fff007f80600ff00c0003fffe1f07ffc0001ff81807c003c001fe78003fcf3
  | 3, 9 => 0x7bd83b0000001fe380fe0f07c787e000fc3cc0380001e000e0000000007f8f3eff39bfb7e7e73eca1c07f06032302f0707e795c00cdbffe6e6dffd9cbbe800000000000003c3c00000073c73ffffff8787bcbff
  | 3, 10 => 0xf0f797fffffffff084fffe1e1ffc0ff3fff9fffeffffffdfffffffffff339b9b7ffffffca00e7efe673736cfeffdf9401cf1cff7b7f7fe1efeffc001f8180f8c0f0181f1ff8073f7c00000067f7fef00
  | 3, 11 => 0xe0fe6dfff37feffecffdf7ffff1cfffffffffffffffffffffffffffffc3c21a000e73ff3fdfdfdf8383f3ff00e78e07bd83bffffffffe01c00000000001e00f200000000000000000001ff81fffffff3fff9ffffffffff
  | 3, 12 => 0xe3f80fffc1ffcff8fff9e7c1fcdbffe6ffd99d9cbb2b83fe39ff00ff3fe3dfff9fffffffffffffe67672ecae0fe6dfff37fe000000001c1ff1cfffb7fe0000000000000001f070f000000000000000000000019898d135
  | 3, 13 => 0xfffffffffffffcfeffdfffffffffffff801ffffffc03ff9e381ef60efffffe5fff07fffffe01ffffc03fff31c00007fbf800ff7f001f9ffffffffffffe00ff00c30701e01e0f800fc1c1e1ff80000000000007fc03fcf3
  | 3, 14 => 0xe0ffeffffffffffefffffe0000000f000001e00003c3800001ffcd003ffb2007c7073c73ffec1dffc7bcbfffffe6dffffffeffffffdffc00000ff80000000000000000001e109f10000000007fffffffffffffffff2efe
  | 3, 15 => 0xfffffffffdbffffffffffffe0000ffff801ff00003c3fffffffff8fffffffffff800000000000078003f000fcfff07ffe3ffff807f9e7c1f0000f800781f00030038ffffe1f07ffc3e3fff81fffc003fffe007fffffcfc
  | 4, 0 => 0xffffffffffffffffffffe7c7f004030101006060000383fe01fff0ffffe01ffff80000000001ff800000003ffe78e7fffc3bffff801f801cc180f620741e18f2bec701fc1e0f8f0f018191657f8336fffff9b000000000
  | 4, 1 => 0xff07f07fffc00fffffe7f801c000cf806799f00fb3cfffffffffff0effffffffffffffffffff9b7fffffffeff066de673736ffffe5d95c00000ff80781ff00fc3cc03fffe1ef6ffc3c3dffffffffffffffffffffffffff
  | 4, 2 => 0x60c07bd8320f0f615fdc600000f838001f1f00000701fc1e0f8003c1c1f9fe0073f7f3fff9f8000000001ce78e7fbf83bff7f797ffc1fcdbcce6e6dffd9ffb2803e0000000ff00001fe01f1fc07c3e0e1e000000000
  | 4, 3 => 0xfc00007ffe000fff0001f9ffffffffffffffffffff28001e3800f600c003c01860073c7000001d80003cb03ffe78e0000000fffff9601ffffffffffffffefefeffc7c06480032004004c0082707c00332019a7fc03fcc2
  | 4, 4 => 0x781e7c1f000fffffffff00ff3ffffffffffffffc3e3e06007ffffffc1f0007fffffffcfffffffffffffff8f7ffffffffffffffff9fffffffff83fe39fff6ffc3c3de5ff807336f3f9b9f67f67eefb
  | 4, 5 => 0x3fffffe1ef6003fffffffe7ffffff339b9b667672ecaff1871f8427c4000000001ffcfdfffffe7ffffffbffc001e0000000000001e1800e03f80000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4ae78e2fbd97b5f3f797ffe1f569ffa87ff5500af28c94b9b799cdcda232316417fffffeab5f527ffffff5cb07ab4fed43fffd807f9e6df0a96dfff801bfff50ff0211e00aaf056d54d5e1fffffffffffffffd5656bca3
  | 0, 1 => 0x45e2c52f9657b5f40f91e7ff0a96ffff801ffff50ff3c3ead3ff50ffffe01fe79a573c717decbdaf9fbcbff252e6de673736ccece5d95ffffffaad7d495595af003fe152dffff003fffea1fe4e2bf83d5f1edfababf3ff
  | 0, 2 => 0xf0fab4ffd43ffff807f9e695cf1c5f7b2f6be7ef2fffc3ead3ff50ffffe01fe79ce2bf83d5f1edfababf3ffff854b7fffc00aaca80141ffffffaad7d49ffffffd703c152c00af00001fe01862573c717decbd8505288a3
  | 0, 3 => 0x6faf6feffff368acac59456a30e3f5acfbf41810d28d2b9e38bef65ed7cfde5ffffffffeab5f527ffffff5c9c57f07abe3dbf5757e7ffb5a32433191926626344d77bdff954aea83fdfdfdae129736e231b12667672e48
  | 0, 4 => 0xf0fab4ffd43ffff807f9e738afe0f57c7b74080ac28ffe152dffff003fffea1fe4e2bf828151407ababf35cfffffffffffffaacad7946950a145f7b000be7e50ff3ff9f3dffff5eeab2b4451803d5a554a1ff80002bca3
  | 0, 5 => 0x252e6dc46362488c8c5800d95a890ad404815ea03c312b9e3814a60817cfde5ae7ffffffffffffd5656bca39c57f07abe3dbf5757e7ffff0a96aad7801ffff50d70000000aa5056d54d4a1ffffffffeab5f527ffffff5c
  | 0, 6 => 0xf0fab4d5402a4ff807f8a095cf1c5f7b2f6be7ef2ffc94b9b799cdcdb33b397652573c717decbdaf9fbcbffff854b556bc00ffffa86b9fffffffffffff5595af28ed461c74109a1283021a00787d5a6aa01527fc03fc50
  | 0, 7 => 0xff854b7fffc00ffffa87f84a5cdbcce6e6d99d9cbb292b9e38bef65ed7cfde5fff87d5a7fea1ffffc03fcf3f0fab4ffd43ffff807f9e600000055282b600000028fffffffffffffeab2b5e51f87d5a7fea1ffffc03fcf3
  | 0, 8 => 0xff854b556bc00ffffa86b96a30e3a084d0941810d003c20001ff50003fe00a0784e2bf83d5f1edfababf3fffffffffffffffaacad794738afe0f57c7b7eaeafcffc94b9b799cdcdb33b3976531d407d7eaebf854540ca3
  | 0, 9 => 0xff854b7fffc00ffffa87f938afe0f57c7b7eaeafcffc3c152c00af001552aa0284e2bf828151407ababf35cfaffbed569aa4ffbf7feb881c5085f282f6be00f23cfffffff55afa93ff2bfe282573c717decbdaf9fbcbff
  | 0, 10 => 0x7ab480003ff000057807fffffffffffff5595af28c000000aa5056d54d4a1ffc9a95dbd4afedfa857f0f363a80f8541c240a8a81801fffffffffffff5595af28d2b9e38bef65ed7cfde5ffda8c38fd6b3efd060434a3
  | 0, 11 => 0x9c57f07abe3dbf5757e7fe4a5cdbcce6e6d99d9cbb2af5fff7fbfdffff7f7fffffffffffffffffd5656bca300000000000005535286b84a5cdb88c6c4999d9cb92094b9b7118d89333b397244e2bf83d5f1edfababf3ff
  | 0, 12 => 0x294f81aafc55f55b5f8ffe95cf1c5f7b2f6be7ef2ffc94b9b799cdcdb33b397657fc2a5bfffe007fffd43fcd6b07e5503aa0aa4a07001ff0a96aad7ab7ffff50d7fffffffffffffeab2b5e51ffffffeab5f527ffffff5c
  | 0, 13 => 0xf054b2abfd5b007f8075fe10000ffa8001ff00503c3ffffff55afa92ab2b5e005a8c38e8213427afad775cffffffd56bea4ffffffeb9743a75a0d3509417e0dc303dfffe00afffc01ff5f87a573c70294c102f9fbcb5c
  | 0, 14 => 0x4ae78e2fbd97b5f3f797ff30af60f5787b7ea6afcffffe152dffff003fffea1fe0782a58015e00003fc030cff854b7fffc00ffffa87f9fffffffffffffffffffffffffffffffffffffffffff800000154a0ad8000000a3
  | 0, 15 => 0x4ae78e2fbd97b5f3f797fffffffffffffff5595af28ffe152d55af003fffea1ae7fc2a5bfffeadffffd43ff00000000000005535286b9e1f569ffa87ffdd00ef38ffffffffffffffff2bfe79929736f339b9b667672eca
  | 1, 0 => 0xffffffffffffffffffffffffcf9effffaf7fffff2ffffffffffffffffffffffffdabf7eff7bbfffef67fefbffffffd56bea4ffffffeb930af60f5787b7ea6afcffff3ffd3fff8fffffd5ffffc829583d4a1edfa803f0f3
  | 1, 1 => 0xdef7fe7fbfbfbaa4a57146950a145f7b2b6be7e50ffffffffffffffffffffffff929736f339b9b667672eca252e6de673736ccece5d941e0a96005780000950000094b9b7bbdddff33b39775ffffffffffffffffffffff
  | 1, 2 => 0xfffffffffffffffffffffffffffffffffffff95ff3cc01ead20000ffc00015e01c8284808000649000090014ae78e2fbd97b5f3f797ffffffffffffd49ffffffff094b9b799cd89333b39764129736f77bbbfe67672eeb
  | 1, 3 => 0x252e6dc463624ccece5c90c7501f0a83848151503001bebdbfbfffcdb3bbb97755abf7eff7bbfffef67fefb63a80f8541c245fbfa9eb9e1f569ffa87ffff6affffffffffffffffffffffffffffffffffffffffffffffff
  | 1, 4 => 0xff854b7fffc00ffffa87f9ff0a96ffff801ffff50ff196b9b7bfddcdb7fb3b77d7febfdbffffedffffff3ff9c05407abe000f575287f8958f145f7b2b6be7ef0fffebfefbfff6ffffefdffffffd7b7fffff9b7ffff6ffe
  | 1, 5 => 0x9c57f07abe3dbf5757e7fe1e0a96005780000dd0082094b9b799cdcdb77f7b7ef7fc2a5bbbde007fffd43dcf0fab4ffd43ffffb57ffffbdeffcff7f7f7fefefeffe715fc1eaf8f6fd5d5f9ff803d5a400015200002bc00
  | 1, 6 => 0xffd7fb7ffffdbfffffe7ff380a80a054001eaea50d703c152c00af00155fea1ae7e7ffa6ab51527ffabff5cff854b7fffd5bffffa87ff3eaff6f57ffb7eafffcffc30150000a800001d401866f6bfd3fdfdedffbfbf3ff
  | 1, 7 => 0xffffffd56bea4ffffffeb9ffffffffffffffffffffffffffff55afa93ffffffae1797b7f33df9b667ff2fce4ae78e2fbd97b5f3f797ffe1f569ffa87ffff00ff3cc3c152c00af00001fe018631d407c2a0e12054540c00
  | 1, 8 => 0xfffffffffffffaacad79464a5cdbcce6e6d99d9cbb283dfffe00afffc01ff5f87b5f7c7d7feebfafdffcfff42a00e05018200a0a01000c7501f0a83848151503002715fc1eaf8f6fd5d5f9ffffffffffffffffffffffff
  | 1, 9 => 0xff854b7fffc00ffffa87f9e1f569ffa87ff5500af28c000000000000154d4a1ae7d7fdf7ffedffffdfbffffb51871d042684a0c086801ff0a96ffff801ffff50ff3fe152dffff003fffea1fe16b7f6f77fbbfeefefefff
  | 1, 10 => 0x6faf6feffff36dfffedffc5adfdbddfeeffbbfbfbfffff5fedfffff6eab2b5851fffffffffffffffffffffff0fab4ffd43ffff807f9e7ffffffaad7d49ffffffd73fffffffffffffffffffffffffffffffffffffffffff
  | 1, 11 => 0x252e6de673736ddfdedfbc1e0a96005780022ff10c7241ead24000ffc80015e01929736f339b9b667672eca9c57f07abe3dbf5757e7ff7afffba8d6d49fbfbffd7271ffd3eaf8fffd5d5ffff80295800001ed80002b003
  | 1, 12 => 0x7ab480003ff0000578064a5cdbddeeeffbbfbdbffe715fc1eaf8f6fd5d5f9ff80000000000002a9a9435c4ae78e2fbd97b5f3f797ffffaff6aad7d01fffffcd7094b9b799cdcdb77f7b7ef7fffffffffffffffffffff
  | 1, 13 => 0xffffffffffffffffffffffff0a96ffff801ffff50ff3fffffffffffffff2bfe79ffffffffffffffffffffffb510715042680a0c08600138afe0f57c7b7eaeafcffc94b9b799cdcdb332396617ff3e7bfffebdfffffcbff
  | 1, 14 => 0xdad192198c8c933131a26b6afdfbfdeefff5191af28c000000000000154d4a1ae787d5a7fea1ffffc03fcf39f57fb7abffdbf57ffe7fe4a5cdb88c6c49bbfbdbd72fc75ef41afa1283fe1b8631d407c2a0e12054540c00
  | 1, 15 => 0x4ae78e2fbd97b5f3f797fe95cf1c5f7b2f6be7ef2ffc000000000000000d401867ffffffffffffd5656bca34ae78e2fbd97b5f3f797ffff0a96aad7801559500002d461c74109a1283021a0033d427c2a1e12056540c00
  | 2, 0 => 0xffd7fb7ffffdbfffffe7ffb5a32433191926604340c76b46486632324cc4c689a800000154a0ad8000000a3b57efdfef77fffdc8ff9e7ffaff6fffffb7fffffcfffc200015500003fe00a0284e2bf83d5f1edfababf3ff
  | 2, 1 => 0xdef7fe7fbfbfbff7f7f7fe4210030080808010101003c3ead3ff50ffffe01fe79a7c2a597dfe002fbfd43fc4ae78e2fbd97b5f3f797fe958f145f7b2b6be7ef0ffc94b9b799cdcda23231641787d5a7fea1ffffdabffff
  | 2, 2 => 0x5535286b81e0a96005780000ff00c33fe152dffff003fffea1fe000000154a0ad8000000a3f3fabfffd5fffff8aff9e76a30e3a084d0941810d002f5fff7fbfdffff7f7ffffffffffeab5f527ffffff5c
  | 2, 3 => 0x2a94000000000140df5edfcef7e6dbfffdbf7894b9b7118d89377f7b7ae4c2bd83d5e1edfa9abf3ff0f054b002bc00007f8061895cf1c5f7b2f6be7ef2ffc94b9b799cdcdb33f797e77fc2a5bfffe007fffd43fc
  | 2, 4 => 0xff854b7fffc00ffffa87f9ffffffffffffffffffffff6b46484422200cc4c688a6d68c908844401101090004aef8eafbd97f5f3f79fffff0a96ffff801ffff50ff094b13799cd09333b28764583d5a7f6a1ffd4402bca3
  | 2, 5 => 0xffffffd56bea4ffffffeb84a5cdbcce6e6dbbd9dbb6bfe152dffff003fffea1fe7fcaadbfffe407fffd53fcffffffd56bea4ffffffeb9ffffffaad7fffffffffd7d2b9e38bef65ed7cfde5fffffffffffffffd5656bca3
  | 2, 6 => 0x5535286b895cf1c5f7b2f6be7ef2ffffe152dffff003fffea1fe787d5a7fea1ffffc03fcf300183080002840000068005a5edbddfee6dbbfbdbffbffffffffffffeab2b5e51ffffffeab5f527ffffff5c
  | 2, 7 => 0xb51871d042684a0c086801ff0a96aad7801ffff50d7094b9b799cdcdb77f7b7ef2563c517decadaf9fbc3fffcfff4fffe3fffff57fffe95cf1c5f7b2f6be7ef2ffd2bfefabef6ffd7cfdfffff87d5a7fea1ffffc8bfdf7
  | 2, 8 => 0xff854b7fffc00ffffa87f9ff0a96ffff801ffff50ff001ead20000ffd54d5ffaf929736f339b9b667672ecaff854b7fffc00ffffa87f84a5cdb88c6c4999d9cb923ebfefbfff6ffffefdffff8782a5955fead803fc03af
  | 2, 9 => 0xfffffffffffffffffffffe4a5cdbcce6e6d11918b2080000000000000000000007e7ffa7fff1fffffabffff252e6dc463624ccece5c91ffffffaad7d49ffffffd73d7ebd7ff59fffff03fe79d80c186820142504003400
  | 2, 10 => 0x9c57f07abe3dbf5757e7ffff3af7ffffd09ffff5dff2d401054109002830200007ffffffffffffffe57fcf3ffd7fb7ffffdbfffffe7fffffffffffffff5595af28e515bc1ead8f6fd591f97db7d6a7c2b5e12057fc0f0c
  | 2, 11 => 0xffffffffffffffffffffffff0a96ffff801ffff50ff2715fc1eaf8f6fd5d5f9ffffc2a5bfffe007fffd43fc252e6dc463736ccece5c9495cf1c5f7b2f6be7ef2ffe414ac1ea50f6e80015851a573c717decbdaf9fbcbff
  | 2, 12 => 0xffffffd56bea4ffffffeb9b5a3243319192440424087c3ead3ff50ffeaa015e518682a48015a00003ec030c252e6de673736ccece5d9495cf1c5f7b2f6be7ef2ffc94b9b7bbdddff33b397758000000000000000000000
  | 2, 13 => 0xb51871d042684a0c08680130af60f5787b7ea6afcffc3c152c00af00001fe018631d407c2a0e12054540c000028048000024000001801ffcf9effffaf7fffff2ffe715fc1eaf8f6fd5d5f9ff929736f339b9b667672eca
  | 2, 14 => 0xff854b7fffc00ffffa87f9e1f569ffa87ffff00ff3cfc3ead3ff50ffffed5ffffffffffeab5f527ffffff5cb51871d042684a0c086801e1f569ffa87ffff00ff3cc01ead20000ffc00015e01fbdc3feaa1f52556543c00
  | 2, 15 => 0xf054b002bc00007f80619ff0a96ffff801ffff50ff094b9b799cdcdb33b397657fc2a5bfffe007fffd43fcffffffd56bea4ffffffeb938afe0f57c7b7eaeafcffffe152dffff003fffea1fe6f7bff3fdfdfdffbfbfbff
  | 3, 0 => 0xff854b7fffc00ffffa87f938afe0f57c7b7eaeafcfffc3ead3ff50ffffe01fe79fffffffbbdfdb55656bc82f0fab4ffd43ffff807f9e7fffffffffffff5595af28dbfbfbfbfffdff7ffff7ff8433c6175e8bdae9ebcbff
  | 3, 1 => 0xff854b556bc00ffffa86b80000000000000aa6a50d72414ac1ea50f6fd4d5f9fffffffffffffffd5656bca3ff854b7fffc00ffffa87f9fffffffffffff5595af28ffe152dffff003fffea1fe7fc2a5bfffe007fffd43fc
  | 3, 2 => 0x252e6deef7736ccece5dd5ffffffffffffffffffffffc3ead35500a92aa015e007ffffffffff5255656bca02d6fede67b736ddfdfdfbdfffffffffffff5595af28fc3ead3ff50ffeaa015e51f87d5a7fea1527fc03fcf0
  | 3, 3 => 0xf5fefdd5636a4ffecffcb1ffffffffffffffffffffffc3ead3ff50ffeaa015e51dabf7eff7bbfff6767beeb63a80f8541c240a8a81801ffffffaad7d49ffffffd703c152c00af00001fe01860782a58015e00003fc030c
  | 3, 4 => 0xff854b7fffd5bffffa87ffe1f569ffa87ffff00ff3cc000000aa5056c00000051ed68c90cc646499898d135000000000000000000000000000055282b600000028d2b9e38bef65ed7cfde5ffa573c717decbdaf9fbcbff
  | 3, 5 => 0xff9d7bffffe84ffffaeff9ffffffaad7d49ffffffd718ea03e15070902a2a06007fffffeab5f527ffffff5cffffffd56bea4ffffffeb800000055282b600000028d2b9e38bef65ed7cfde5ff96b7f6f77fbbfc4646aca3
  | 3, 6 => 0x1fffffffffffffffffffffffffffffffffffff2bfe79fffffffffff527fffffffc6f854b677bc00dfffa87b9e1f569ffa87ff5500af28f4a40484402200880808006d68c90cc646499898d135
  | 3, 7 => 0x1fffffffffffffff95ff3cc94b9b799cdcda23231641129736f77bbbfe67672eeb9c57f07abe3dbf5757e7fe00000055282b600000028c94b9b799cdcdb33b397657fe3e5bfffeadfffffc3ff
  | 3, 8 => 0x257efde6737ffccecf7d977afffbecf6f6dfbfbfff7b6b46486632324cc4c689a929736f339b9b446462c820f054b002bc00007f806181e0a96005780000ff00c3001ead20000ffc00015e01c83d5a7d4a1fffa803fcf3
  | 3, 9 => 0x2a9415b00000014738afe0f57c7b7ea80fc3cd038a10be505ec28014451da9f3efb39bdb767673eca9c57f0723a392f5757e7bdeb5cdbffeee6dffd9dbbe92a142814a60017cfca1ae2573c717decbdaf9fbcbff
  | 3, 10 => 0x5535286b96af5eba084fff4181af00ffbfffbfffeffffffdfffffffffffbbdfdb7ffffffde6fefefe77bf36dffffdfbdb5ef7cff7b7f7fe7efeffc311f81aaf8d6f55d5f1ffb7f7f7e2b5f126ffffef5c
  | 3, 11 => 0xf5fefdfff77ffffecffdf7ffffffffffffffffffffffffffffffffffeab2b5e51ef7bff3fdfdfdffbfbfbff4ae78e2fbd97b5f3f797fe81c5080a00040be00f21400000000000000000000007fffffffffffffffffffff
  | 3, 12 => 0xf3fabfffd5fffff8aff9e7ebfdfbffeefffddd9efbafebfefbfff6ffffefdffffffffffffffffff7777beebf5fefdfff77ffaac8d7947f5ff7dfffb7ff5514af28c0000000000000000000000000000000000088884114
  | 3, 13 => 0xffffffffffffffffffffffffffffffffd49ffffffff3ff9f3dffff5efffffe5fff87d5a7fea1ffffc03fcf3de854a7fbf800ff7f287f9fffffffffffff55ffafebe711f01eaf856fd5d5e1ff80000000000002a8014050
  | 3, 14 => 0xfffffffffffffffffffffe8100005f28000be00503c3d61125ffdd003ffb2a17c7d73c73ffecbdffdfbcbffffffffffffffffffffffffe10000ffa80015500002800000000000000000000007fffffffffffffffffffff
  | 3, 15 => 0xffffffffffffffffffffffff0a96ffff801ff95503c3fffffffffffffffffffffc8295828001407a803f050fcfff4fffe3ffffc07f9e6c150090a800481500030018feafe1507ffc2a2b5e01fffffffffff527fffffffc
  | 4, 0 => 0xfffffffffffffffffffffe8500040201000040400003e3fed3fff0ffffed5ffff80000000000ad800000003ffe7cf7fffd7bfffff97fe81cd185f6a2f6be58f2bee715fc1eaf8f6f9191d975ffd7b7fffff9b556562ca2
  | 4, 1 => 0xffd7fb7fffe80fffffe7f8c1d549dfa86ffbf00fb3cfffffffffffffffffffffffffffffffffdb7fffffffeffaf6ff77bf36ffffedfbde1a560ffa87b7ff00fc3cd2bfefabef6ffd7cfdffffffffffffffffffffffffff
  | 4, 2 => 0x4aa70e2fbd9325f3f697fcc700160a83800151500002715fc1eaf8a03d5d5f9fe37f7f7f7fffbfc5656aca3dee7ce7fbf97bff7f797ffebfdfbeee6f6dffd9ffb6801ead20000ffc00015e01b1d407c2a0e12054540c00
  | 4, 3 => 0xfc85407ffe000fff5287f9fffffffffffffffffffffc28142800a600000fc018600314200000bd800028803ffe7cf556bc20fffff96b9fffffffffffffffffffffc2804080022000004c0082787d5a7ba81db7fc03fcd2
  | 4, 4 => 0x42802a9415b5500781e7e1f569ffa87ffff00ff3cfffffffffffffeab2b5e51fffffffffff527fffffffcffffffffffffffffffffffffffffffffffffffffffffebfefbfff6ffffefdffffb2f776f7fbbbfeff67eefb
  | 4, 5 => 0x3ffffffffffa93fffffffe7ffffffbbdfdb77777becab51871d042684a0c086801ffdfdfffffefffffffbffc211e0000a000154d5e1ae4e2bf8281514050202b000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 87 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 87 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 558 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 558 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 558 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 558 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 7 => 116
  | 8 => 107
  | 9 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 7, 0 => 0x4ddd2f934c76b6584982a83a48eba9864073ed754062af313f22e9563da1925e3d79f0be3d0d0d8239b5888338095fd836e9b4de347febe2343e2e1c330fd5ca2fab20bf2e51cea52b6264c42a9d141728f77bf6283e1289279faeed26cf67d326bde4b6254d36b0249f76b323bd7fd621811b9d20e552501f259a1e1dd37b561d5ce7251d4bb7dd1c463f541a7d1fc81a64ce491935201218780cfb14c20e4a13e7346713a9910b129de70a12344f22122108600fd0eae90f3ad1d20e0758090d4662230c5937bf0b9916730b20270b0a6e173a0a4627ff0979dcf509380fd404f27c6e04bc783904b784ae048b09aa0286d2bd019b0ddb00ddacaa00d8554d
  | 7, 1 => 0xf7eea49cf0efa983e651a75de13c0a65db80ec10ccf611f9cbc0b069bd0f724abbacd4a2b89c9b0fb7599c14b678c9cab14d27d4b1209a82af49fbb3ac52b293a920f00ca8a488f4a5b70c88a11191f49a3a2cdd918535209117501e8ff1716e8da15e9c8a6c67b387e64047868e90528479f77582af60f17e1a41d17b171659784311967265fc276d0f56f16caaddd26889e073668d86cd65cee4de63e0daa35d2738d75c19f3645baf4fea5b5bdba75a29214e5991bd9f57c8cbfa5795859a577cac4653d69f4a4fe461ae4f3dc68f
  | 8, 0 => 0x5c19f3645b94ae005b642e40586cdc5d55ca6f1f53a138d55146eedb4ddd2f934b8bd08648729a8744bce07c3ef803273dd5d1c13d79f0be39b58883375cae673674907335758c3a353ad8eb330fd5ca32f7a62632ebe77731cd2cc22f2d3de32eada9342e4d59812dbc729b2c1b908a2b0034712a709c1529c14690298a64c9281f5435254a64ef24ebbc022406283b1f54e0291e6c691a1cca14431c4f9d401aea0a4d15d5932113753dcd12dcf8020fc3b1df0f3ad1d20f3808bd0f1efb710f0eb80d0e5d0d590dd52f760c773f8608f35af207c4f17b069910f8068a02260674480d0611f02b060e4837053879fc02aad2c500e490f200e34df100ddf2a3
  | 8, 1 => 0xea52f08fe052c65fd8a178c2d2ef6187ccf611f9c401c7bcc3fbbc62c319c056c1a17268be46a967bbe65413b8acea46b64c94f2b1209a82ad2b887fa11191f4a08c4c909e2ebeaa9980045f9676bde992e93b1e9222e770920fb90a90bdf7528faf63b68e617454847d64f584515c627fd0a08c7e1a41d17df89e587b42f7367583527673d8428570c409cc6ff842d26aa61561687be4eb64fe0ced63e0daa3611f4c9560b4fdac5c4f4d0e
  | 9, 0 => 0x9222e770586cdc5d15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc0100a4080210401282001610007080430400242000a100030803404000000002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 21 (i % 32)
def CV : Nat → Nat → Nat
  | 7, 0 => 0x1268a318b0a111122911876511431210
  | 7, 1 => 0x11382815111c17111184512103111191
  | 7, 2 => 0x1a5471349019571311111124c7ca0397
  | 7, 3 => 0x11673111151711652181
  | 8, 0 => 0x151321181111111172181174c1110113
  | 8, 1 => 0x19311171351111111111111211112571
  | 8, 2 => 0x11111911111202111511111151111711
  | 8, 3 => 0x15111711733
  | 9, 0 => 0x1111
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
private theorem z7_928 : ∀ i, 928 ≤ i → i < 937 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 928 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 937 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448))))) (range_split (range_split (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560))) (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)))) (range_split (range_split (range_split z7_704 (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800))) (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)) (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928))))))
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
private theorem z8_576 : ∀ i, 576 ≤ i → i < 583 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 576 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 583 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 31 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 31 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (338864748243522862204715303668233011200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [13, 4]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113377__k11_aux

theorem PEqualNP.Outside.V_meta_113377__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338864748243522862204715303668233011200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338864748243522862204715303668233011200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113377__k11_aux.upper, PEqualNP.Outside.V_meta_113377__k11_aux.lower⟩
