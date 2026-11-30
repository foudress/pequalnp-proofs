import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111942__k12_aux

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

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_104 : Nat := 0x101000001010000010100000101
def goal_104 : Nat := 0xffffffffff00ff00ff00ff0000000000ffffffffff00ff00ff00ff0000000000
def roots_104 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xfffff0f0c0c00000fffff0f0c0c00000fffff0f0c0c00000fffff0f0c0c00000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffffff0ff000000fffffff0ff000000fffffff0ff000000fffffff0ff000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_86 : Nat := 0x5500550000000000550055
def goal_86 : Nat := 0xfcfcccccfcfcccccc0c00000c0c00000fcfcccccfcfcccccc0c00000c0c00000
def roots_86 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_116 : Nat := 0x110011001100110011001100110011
def goal_116 : Nat := 0xfffffffff0f00000fffff0f000000000fffffffff0f00000fffff0f000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffff00ff00ffffff00ff000000ffffffffff00ff00ffffff00ff000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_92 : Nat := 0x111111110000000011111111
def goal_92 : Nat := 0xfff0ff00fff0ff00ff000000ff000000fff0ff00fff0ff00ff000000ff000000
def roots_92 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_105 : Nat := 0x303000003030000030300000303
def goal_105 : Nat := 0xffffffffffaaffaaff00ff0000000000ffffffffffaaffaaff00ff0000000000
def roots_105 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_106 : Nat := 0x505000005050000050500000505
def goal_106 : Nat := 0xffffffffffccffccff00ff0000000000ffffffffffccffccff00ff0000000000
def roots_106 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xffffffffff00ff00fff0fff000000000ffffffffff00ff00fff0fff000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfffffff0ffc00000fffffff0ffc00000fffffff0ffc00000fffffff0ffc00000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfffcffccfffcffccffc00000ffc00000fffcffccfffcffccffc00000ffc00000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xffffffffffaaffaafff0fff000000000ffffffffffaaffaafff0fff000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffffffcfcccccfffff0f0c0c00000fffffffffcfcccccfffff0f0c0c00000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffaaffaaffffff00ff000000ffffffffffaaffaaffffff00ff000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff0ff00fffffff0ff000000fffffffffff0ff00fffffff0ff000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffffccffccfff0fff000000000ffffffffffccffccfff0fff000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffffccffccffffff00ff000000ffffffffffccffccffffff00ff000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffffcffccfffffff0ffc00000fffffffffffcffccfffffff0ffc00000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffeffeefffffff0ffc00000fffffffffffeffeefffffff0ffc00000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_56
def pairsG : List (Nat × Nat) := [(8, 24), (8, 40), (16, 24), (16, 48), (32, 40), (32, 48)]
def r1sG : List Nat := [8, 8, 16, 16, 32, 32]
def r2sG : List Nat := [24, 40, 24, 48, 40, 48]
def mpG : Nat := 0x3f
def pool6G : List Nat := [17627085809688]
def xsM : List Nat := roots_56.map (· &&& dom_56)
def goalM : Nat := goal_56 &&& dom_56
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6b68f5ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4040404000000020200000202000100010001000100
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 57 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30303
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ab57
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_56 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_56 == dom_56) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_56 goalM u ys) : RunD dom_56 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_56 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_56 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_56 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_56 roots_56 goal_56 4 := by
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

theorem low_56 : Lower dom_56 roots_56 goal_56 4 := S_56.noCircuit

def isoMv_104 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]
theorem low_104 : Lower dom_104 roots_104 goal_104 4 :=
  lower_iso isoMv_104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56

namespace S_54
def pairsG : List (Nat × Nat) := [(4, 36), (6, 22), (6, 38), (16, 48), (18, 22), (18, 50), (20, 22), (20, 52), (32, 36), (32, 48), (34, 38), (34, 50)]
def r1sG : List Nat := [4, 6, 6, 16, 18, 18, 20, 20, 32, 32, 34, 34]
def r2sG : List Nat := [36, 22, 38, 48, 22, 50, 22, 52, 36, 48, 38, 50]
def mpG : Nat := 0xfff
def pool6G : List Nat := [37409468592164, 37460806870064]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa0000000154000001540002800280028002844004400440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000f80c7c36
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfadafa5d7c76
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 5 := S_54.noCircuit

theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 32, 36)] (by decide +kernel) (by decide +kernel) low_56

namespace S_86
def pairsG : List (Nat × Nat) := [(2, 66), (6, 22), (6, 70), (18, 22), (18, 82), (20, 22), (20, 84), (64, 66), (68, 70), (68, 84), (80, 82), (80, 84)]
def r1sG : List Nat := [2, 6, 6, 18, 18, 20, 20, 64, 68, 68, 80, 80]
def r2sG : List Nat := [66, 22, 70, 22, 82, 22, 84, 66, 70, 84, 82, 84]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74792901547586]
def xsM : List Nat := roots_86.map (· &&& dom_86)
def goalM : Nat := goal_86 &&& dom_86
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6fe49fc9
  | 4, 0 => 0x34ee9362
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5500000000000000550000a000a00000000000a000a140000000000000014000022002200000000002200225500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 87 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7836606001ff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7ab6ea6a5bffd5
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_86 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_86 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_86 == dom_86) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_86 goalM u ys) : RunD dom_86 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_86 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_86 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_86 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_86 roots_86 goal_86 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_86 goal_86 := by
    have h0 : isConstB dom_86 goal_86 = false := by decide +kernel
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

end S_86

theorem low_86 : Lower dom_86 roots_86 goal_86 5 := S_86.noCircuit

namespace S_116
def pairsG : List (Nat × Nat) := [(4, 36), (16, 48), (20, 52), (20, 84), (32, 36), (32, 48), (32, 96), (64, 96), (68, 84), (68, 100), (80, 84), (80, 112)]
def r1sG : List Nat := [4, 16, 20, 20, 32, 32, 32, 64, 68, 68, 80, 80]
def r2sG : List Nat := [36, 48, 52, 84, 36, 48, 96, 96, 84, 100, 84, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [35271619141668, 35271417799728, 35476770923616, 35477777559588, 35271417815088]
def xsM : List Nat := roots_116.map (· &&& dom_116)
def goalM : Nat := goal_116 &&& dom_116
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xab8d1cb6aa8f48d20883907f
  | 5, 0 => 0xaa8f48d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x220022000000000022002310000001100000011000000110000880088000000000088008800000004000400040004000400040004000400002200000022000000220000002310011001100110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8a8471046884
  | 5, 0, 0 => 0x7104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 117 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8fc0e07030d3f1f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x508d2eaf771d2d1fc8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_116 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_116 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_116 == dom_116) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_116 goalM u ys) : RunD dom_116 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_116 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_116 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_116 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_116 roots_116 goal_116 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_116 goal_116 := by
    have h0 : isConstB dom_116 goal_116 = false := by decide +kernel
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

end S_116

theorem low_116 : Lower dom_116 roots_116 goal_116 6 := S_116.noCircuit

theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010000010100000101000001010000, 8, 24)] (by decide +kernel) (by decide +kernel) low_104

def isoMv_92 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_92 : Lower dom_92 roots_92 goal_92 5 :=
  lower_iso isoMv_92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54

def isoMv_105 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_105 : Lower dom_105 roots_105 goal_105 5 :=
  lower_iso isoMv_105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60

def isoMv_106 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_106 : Lower dom_106 roots_106 goal_106 5 :=
  lower_iso isoMv_106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60

def isoMv_108 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]
theorem low_108 : Lower dom_108 roots_108 goal_108 5 :=
  lower_iso isoMv_108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60

namespace S_62
def pairsG : List (Nat × Nat) := [(4, 36), (6, 22), (6, 38), (8, 24), (8, 40), (10, 26), (10, 42), (12, 28), (12, 44), (14, 30), (14, 46), (16, 24), (16, 48), (18, 22), (18, 26), (18, 50), (20, 22), (20, 28), (20, 52), (32, 36), (32, 40), (32, 48), (34, 38), (34, 42), (34, 50)]
def r1sG : List Nat := [4, 6, 6, 8, 8, 10, 10, 12, 12, 14, 14, 16, 16, 18, 18, 18, 20, 20, 20, 32, 32, 32, 34, 34, 34]
def r2sG : List Nat := [36, 22, 38, 24, 40, 26, 42, 28, 44, 30, 46, 24, 48, 22, 26, 50, 22, 28, 52, 36, 40, 48, 38, 42, 50]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [19834732554264, 37443828330532, 37443862796328, 22042345875992, 37460942002224, 19851912422422, 37469598134308]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb88e7d9f85d3f3cd55efed5e
  | 6, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaab11111111111111100002aaa80002aaad555555544444444aaaaaaaa000000015554000155540002a802a802a802a805050505050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x88dd591aac6885
  | 6, 0, 0 => 0x34465
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fffff03999bf00ffff8e666fc000001fe000000ff0070787
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1b5557079999b00aabfdf777fe4aaac9feaa9249ff04f2787
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 4 => 1
  | 5 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x54e17f71
  | 5, 0 => 0xa92b75249e7b792b7d4cefea516275354e683ff41c67ee0b1a3d9d910c99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x15a9
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 7 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 7 := S_62.noCircuit

namespace S_94
def pairsG : List (Nat × Nat) := [(2, 66), (6, 22), (6, 70), (8, 24), (8, 72), (10, 26), (10, 74), (12, 28), (12, 76), (14, 30), (14, 78), (16, 24), (18, 22), (18, 26), (18, 82), (20, 22), (20, 28), (20, 84), (64, 66), (64, 72), (68, 70), (68, 76), (68, 84), (80, 82), (80, 84), (80, 88)]
def r1sG : List Nat := [2, 6, 6, 8, 8, 10, 10, 12, 12, 14, 14, 16, 18, 18, 18, 20, 20, 20, 64, 64, 68, 68, 68, 80, 80, 80]
def r2sG : List Nat := [66, 22, 70, 24, 72, 26, 74, 28, 76, 30, 78, 24, 22, 26, 82, 22, 28, 84, 66, 72, 70, 76, 84, 82, 84, 88]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [74844441155138, 19835305348120, 74827226552392, 88022206138392, 74852929247316]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd186dd75a3ca71e92e160aa01a75e0b1
  | 6, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000a0a0a0a000155540000000000015556aaaaaaa8000000000000000000000000000000055555555aaaa000000000000aaaa000154015400000000015401540282828280000000028282828444444440000000044444444
  | 0, 1 => 0x505000000000000050500000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x328055320755210655432105
  | 6, 0, 0 => 0x321055
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe31e1e47c07ffff0000003ffffe0fe0000007f81ce1e18007667
  | 0, 1 => 0x38000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa31a1e43c0555ff9155401baaaf0feaaa292ff85ce5e1894f667
  | 0, 1 => 0x1439282
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf8c7819bf609eea8e73071bd7b1311cf1aa9a8a3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_86 roots_86 5 s ws hint
  | 1 => checkCutEntry dom_92 roots_92 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_86 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_94 goal_94 := by
    have h0 : isConstB dom_94 goal_94 = false := by decide +kernel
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

end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 7 := S_94.noCircuit

theorem low_109 : Lower dom_109 roots_109 goal_109 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222000022220000222200002222, 64, 65)] (by decide +kernel) (by decide +kernel) low_108

namespace S_118
def pairsG : List (Nat × Nat) := [(2, 66), (4, 36), (6, 22), (6, 38), (6, 70), (16, 48), (18, 22), (18, 50), (18, 82), (20, 22), (20, 52), (20, 84), (32, 36), (32, 48), (32, 96), (34, 38), (34, 50), (34, 98), (64, 66), (64, 96), (68, 70), (68, 84), (68, 100), (80, 82), (80, 84), (80, 112)]
def r1sG : List Nat := [2, 4, 6, 6, 6, 16, 18, 18, 18, 20, 20, 20, 32, 32, 32, 34, 34, 34, 64, 64, 68, 68, 68, 80, 80, 80]
def r2sG : List Nat := [66, 36, 22, 38, 70, 48, 22, 50, 82, 22, 52, 84, 36, 48, 96, 38, 50, 98, 66, 96, 70, 84, 100, 82, 84, 112]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [88038580688450, 37460806870064, 22017148731926, 74912924574816, 74914167271460, 88047133016660, 35270576707108, 74792901547586, 88253561578580, 74913125904480, 74913160635488, 22068889666070, 37409468592164, 74852792156756, 37461851136048, 70515114120770, 22068889666096, 37470642384932, 22017148731940]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 3 => 4
  | 4 => 19
  | 5 => 126
  | 6 => 166
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9b31b973714e8dd1498cf5230a517616
  | 4, 0 => 0xfac03778d9f21e30d901b34acb3f9937b2215d1ca85674b8a68c2ef7a3220a0b7aad070b532a36a04842c80c39fbb685273143ca26ba44092503adaa19bbb21618f452b913afef500e210249
  | 5, 0 => 0x5c0ecbc756fde7385673e2bd55ff082e55059e4f527a96ce51732b445004e8774d79e0f64ca5b3854ac4e7394ac1f6b847d6fcb74455002e4430666b4228720241bdde4841415fb040897d743d27bc2a3c424c2c3b4fabc43b00daa439ffb5a039064bc138b08c7b385e80a2367b4440360024cc34636934342b6e63334a21fa31d861b32b1de0302a9a62fd28d4802d2866678b2783382c24d75cea21a1eca12137a5962033a9d41f0188161da8a2531ce52c6c1c4b854418f410c117599aaa15f77a1a13fd6b4f13dc049e11954d8f112af6b50fcb6f2c0e4519d60d4067ab083fb1d308235367074aac56062c426706066488041eb0b203c303bd02391c9f
  | 5, 1 => 0xf8ccd276f4527f06f3cc1c9eeef344a6eac991cde5b2508ee30642d6e2602c84dee19cd5d7bc4afed648f44ed5feb6d1d45aa23ad32c5b2ed0fe00f9cf393566ceb3b3d8c2e434e9c04fc629bf789a3dbcfd9f8ab5822bbeb55c81b6b30fdd31b2ca4180abe59833a74e62eaa5ec94eca324ad77a1c3eaeca0ebdf149fa604ef9f9a64d69e23f79f9db8b05e9c62f16b9b526cc29b509034956293648ffc25db8804df2e87255ae98606b5e5850d4c0682824485811b680d7ef6b7687edce76c7b0148da7a9702367884511d7532512174817413744146e97204ed9a6ece50516c42fea36b08885b6a73b015684449fb667641175c151127
  | 6, 0 => 0x43047c4b429b865942517e41415f40f93fd31ce33d21d33c3cce5d723c27e7c73bb0675c3ab83f4837e6b333360024cc334a21fa333be66c3232af79312d75652c9c91de2b9ce9a32b7e9bc8293002ca27f7838727b4e79f27a1e27e279c8cfb26017aac2436ab32242f4cf2234eeeac234bf11421726cd22153abaa1ec8a4291e4e38d41dc4bb3e1d05013e1c1dd3c31b39b3bd1b07f7531992cc421961498319038e1a181c1abe16d6420216d49ca414d7d97d13d630a21139b39a0fcb6f2c0e77fa5b0d4067ab0d30b03c0c38fc210acab9540a02281e083fb1d3074f9c1e074c9e8605f8afdb05797c13053153bc022b4bb00125c7ae00d7b3b700a27137
  | 6, 1 => 0x9c64f3a29b7ec5d99a5a62059a30d1d799e64598995a9f15944b5c8e92dd1820922bbe8490c487ae8d74c6ce8c5a7e058bc3d1d689ac90398928d38188ec33508867583d883f25c18653860485b94398851a4e6b82348fff80b88dc07e79ef497ddfed4d7d480c787add373e78b0aa3474e882d773db8b8d731038b87245ff5b71141b4b700efc7b6ea1ff916bf4264a687edea067df1bf86724f2eb66ab691065738a61642d5c9e63856a5f61a2551d5f0f74565ea9f4d85e7e83015d5787fc597c2cc15937b081592125ca5829c757567781825567e84354206ff250fe525650e07f425004e8774d79e0f64b25a05d4ac1f6b84ac0422f4ab3ab3647405517
  | 6, 2 => 0xfdb0f840fc94e427f851bde0f6157ca1f5069d24f3cc1c9ee91dec8ae661624ae0959199df5d300bddb91b74dc67f4ebd9561ee0d6415785d0fe00f9d032a6a6cf2b6477cdd39facca16168fc7a1805ac5fd51cac4ee3d16c0fc9bf2c0cc3565bc28bababb5c80c6b983c7edb9163ed3b65bcaeeb659b493b41588fbb158febba8f8de10a7c32464a3e5b2849ee4fcac9e23f79f9d16ec45
  | 7, 0 => 0xf7942e4fd7cad21bb41588fbb158febba7c32464a2c26e8c9a2300e88bc3d1d667df1bf862243d1354206ff23fe01f4833767b112ad4cd58242f4cf22100c4d41e4e38d41e4b3b3c0acab954083fb1d3
  | 8, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a000a000a000a000a1540140014000000154014001400002a802a802a802a8000000000000000550055005000000055005500500000880088008800880088008800880089540154011001100154015401100112a802a802a802a802a802800000000500000005000000050000000500000
  | 0, 1 => 0xaa000000aa000000aa000000aa000154015401100110014001400100010280028002800280000000000000000550055005500550055000000550000aa00aa0000000000aa00aa00000001540154000000000154014000000002a802a802a8000002a802a80000000550055004400440055000000440000
  | 0, 2 => 0xaa00aa000000000000000000aa00ab540000015400000000015400000156a802800000000002a802800000000550000000000550055000000000055a000a000a000a000a000a000800081540154011001100000000000000002a802a802a802a802a802a80000000550055005500440055000000550000
  | 0, 3 => 0xa0000a00a0000a00a0000a00a0000b540140015401400154014001540142a802a802a802a802a800000000000050050000500500005005000050050aa000000a0000000aa000000a0000154015400000000014001400000000280028002000200028002800200020550055005400540000000000000000
  | 0, 4 => 0xaa00aa00a000a000aa00aa000000015401540154015401400140014001408800880088008800880088008800885000500050005000500050005000500000000aa00aa0000000000aa00aa0000000044004400440044004400440000000000000002a802a802a802ad50050005500000055005000550000
  | 0, 5 => 0xaa00aa00a000a000a000a000a000a1500150015001500150015001500152a802800280028002a8028002800280000550000005000000055000000508800880088008800800080008000800000000000015400000154000001540002a8000002a8000002a8000002ad50055005500550050005000000000
  | 0, 6 => 0xaa00aa00aa000000aa00aa00aa0001540000000000000154000000000002a802a802a002a002a802a802a002a500050005000000050005000500000a000a000a000a000a000a000a000000000000044004400000000004400468002a8028002a8028002a8028002a800050000000500000005000000050
  | 0, 7 => 0xaa00aa00ab400140014001000140014001400102a802a8000002a8000002a8000002ad50055005500440000000000000000000022002200220000002200220022440044004400440040004000400042a802a800000000000000000000000550000005500000055000000000000
  | 0, 8 => 0xa800a80088008800a800a800880088140014001401540014001400140156a802a802200220022002200220022000000000500050000000000050005aa00aa000a000a00aa00aa000a000a14001400000000001400140000000000000000000000002800280028002d00050000000000050005000000000
  | 0, 9 => 0x8800aa00880088008800aa0088008954015401540154014001400140000000002800000028000000280000002d000550050005500500050005000500a00aa000a00aa000a00aa000a00ab100110011001100110015401100156a802a802a8000002a8000002a8000550044004400440055004400440044
  | 0, 10 => 0xaa00aa00aa00aa000a000a000a000a140014001400140000000000000002a802a802a802a802a8028002a8028550000005500050055000000550005000000008800880000000000880089540000015400000000000000000002a8000002a8000002a800000220000000000000000000000000000550055
  | 0, 11 => 0xaa008800aa008800880088008800895401540140014001540154014001428002a8000002a8028002a8000002a8000050000005500000005000000558800880088008800aa00aa008800895401540154015401540154011001100000000000000002a802a80000000550055005500550050000000500000
  | 0, 12 => 0xa0000000a0000000a0000000a0001100110011001100110000001100002a802a802a802a8000002a8000002ad500550055005500540054005400540000000000000000a000a000a000a15401540154015401100110011001100002a800000000000002a80000000550005005500050055000500550005
  | 0, 13 => 0xa000a000a000a00080008000800081540154000001540154015400000156a8022002a8022002a8022002a8022550055005500550055005500500050a000a000a000a000a000a00000000000000000000000004400440044004400000002a800000000000002a8000440055004400550044005500440055
  | 0, 14 => 0x20002000200020002000200020003540150015401500154015001540152a800000220000002a800000220000550055005500500055005500550050aa00a000aa00a000a000a000a000a15000000150000001500000015000000000000000000002a8000002a8000550000005500000050000000500000
  | 0, 15 => 0x2a0022002a0022002a0022002a0022000000005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x122039820c14c201066080803
  | 4, 0, 0 => 0x8743834160ce05436681854163cc984223c38e4161818541e1c1974161c196408541854281c1854163c992404448074163c70d4042460741604003414001854
  | 4, 0, 1 => 0x4540054167c18540808f054
  | 5, 0, 0 => 0x2c7ae3215400b5a0d4855002c3835815400b1ead2055002c38354154021042c7875002cf1b06154002161d4855002c3835215400b1ea01a45009c58f4c0d402116780035003d2a44615400b2a001855002c7874415402116803835
  | 5, 0, 1 => 0x2c3ab521540111e1d2b95002c6380e0d40211e1d2a35002c3a806a5458c4c001856000888f0e4940376cd0185500d458f32154021163da035006c3834615400b680d4855002c7b30615400f0e8d9055002d8836015400b5e0d4855
  | 5, 0, 2 => 0x2d69b061540376c1d2855002c7880e15400b1ef81855002c3837a1540111e0d2395000859b0e15400f4c0d18d50084783488d4002163c3bc5002c7877615400348a51855002cd8706154021163c3ab5002c7877415400b1e1d9055
  | 5, 0, 3 => 0x2c7c74815400b1e0e3055002c7c548154002163d30d5008410b1e9140021691485500ddb0348154021163c1a45002c1a45215400f800e2055010c78384154002223c3855002c783823540041f001855002c78706fd4002163df055
  | 5, 0, 4 => 0x2c0039a154021163e3875002e6035215400b1e9958d5002c7a46415400b40001855000888c1e1d40216ed8383508087870615800216403855002cf039615400b361d2855002c7879415400b921d2855002e40f481541111e1c0056
  | 5, 0, 5 => 0x2e8870615400f0e0e8395000938f0e15400b3c001855002c3cf5215410b1e640056008458f0ec942111e1c1856002ce87000d4002223d2055163e7340615801e000d1855002c7a64a354021163d2a45002d2a45215400b36981855
  | 5, 0, 6 => 0x3c1a44615400b401d28550084787474d400b1e929855167ac000615800b1e0ebd65002ea8006154021160d2295003c3ab4615400ba81c185500841111e1d400f488e9855002c79d0e95400217443855000859e0015400b180d2525
  | 5, 0, 7 => 0x8410f0e8d40021e1e80550084787068d4004043c3855002ee8706154021163c3d35002c383b8154004167818550086d8b1e1d405a163c39250044787641540021e91185500841591e1d400b3c012855
  | 6, 0, 0 => 0x2c7c0000c2b0000085875215400f4c1c1a30ac000376c1c1855000108b1e1c1a801e1c1a30b498000161c1a90aa0078706911856003c3e2068c2b00161c1a9c215800bc03c3830ac0058f0f7c1856008458f0e0d1b00bc0858f0e15800b1eb93030ac0058f0e0e2056
  | 6, 0, 1 => 0x2c78706902b00422c7ae0e0d8000163d2a40aa0108b1e1c0036002d70706a42b00163c3838215800b0e001a90ac0108b3c3c3836002c383caa42b00163f2070615800b3c1c1a90ac0000b1f1c3855008458f0f8c1b00043c38346158000163c3c50aa00021042c7875
  | 6, 0, 2 => 0x8458f0e942b001e1c1a3d215800b1e1d2a90ac0010b1e983856002c787d00c2b00163c3a50a35800b1e0d2670ac0058c1e1f3056000858f0e169300163cd870615800b1e983830ac0010b1e1d2056000858f0f882b00172478706158021163078706c0058c0e0d4856
  | 6, 0, 3 => 0x1b058f0e0c2b00163c383d215800b1e1f5830ac02f0b1e0d2056000108b1e1d2a80223c38346158021163c1a40ac0858f0e001857002c78348a42b0b183d3070615c00b1e0d2051ac0000b361c1855000058f0ec82a80002e4870615400b1e1c1ea0ac02f0b1e1d2856
  | 6, 0, 4 => 0x2c787075c2b00163d3074a158002222c7870ac0058706a428d6010c58f0e0c2b00dc2c38352158011163c3830ac0000b1e9818d500dc787068c2b00008458f06914000160d2290aa0368f0e0d185600001111e1c2a8016307870749800bc03c1a40ac02f0b1e981856
  | 6, 0, 5 => 0x2c7834816b300042c78348158002163c38524c0058fe21c1856002c78780942b006e2c7870615800217b47870ac0000f0e8e9855222c787000c2b80437858f0e0d800b1f881a40ac02f0b0e0d4856002c79d0e0c2b00163c3f006158021163c38352c0058f0e0f7856
  | 6, 0, 6 => 0x2d00f0e0c2b006e2cf0706158021163c3e206c02d02163c3856002c7834815cb00163c3839615805a163c3830ac02f0f0f001856004458c1e1c1b006e2c7b40615800b1fcc3830ac0058f800d2056002c7874a15cb00163c3836015800b1fc83830ac0000b1e743835
  | 6, 0, 7 => 0x1d058f0e0c2b00422c787800d801e1e1c1a30ac0000b401c1855002c7c70e0c2b00222c7834815800b1e1e2830ac01082163c3836002c78707342b0000087874615400b0fa01a90ac0059e1e0018560000787068c2a80169838352158011163c3a50ac0058f6c0d2056
  | 6, 0, 8 => 0xd458f0e0c2b00003c3a546154021222c78706c0010b1e1d9056002fb0f0e0c2b00042c7870015800b1e1c1b20ac0010b3c3c3856002c787000c2b00167878706158027163c3830ac00002163c3855000858fea1c2b00163fa870615800016780030aa00787000d1856
  | 6, 0, 9 => 0x2c78700942b0016787874a1580211e1c1a30ac0058f0691185600845d91e1c1b0016303800615800f0e0d185f0c2c787b00018570000783488c2a8017547870615800b1e1d2a30ac001111e1c1856002c78707dc2b0017b438352158035042c7870ac0058f0f601856
  | 6, 0, 10 => 0xb1e1c1d00ac01082163c3856001058f0e0c2b00004478706e5400b1fe43830ac000211e1c1a35
  | 7, 0, 0 => 0x858f0e15400b1e1c1855163c3834615800f0e0d18556e2c787061585ed1e1c1856222c7870615858f0e0c2b96163c3c00615810b1e1c1856163d3070615858f0e0c2d26163c3834815858f0f881856008458f0e0d400b0e0d4855
  | 7, 0, 1 => 0x422c7870615800b1e1d2855163c3800615859e1e1c1856
  | 8, 0, 0 => 0xb1e1c1855
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 46
  | 6 => 53
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c03878000e00ff0000003fe0000e077403f1ddff00000000e00
  | 0, 1 => 0xe003f8000001c1c00003fc0fe000fc000000000e0fc0000001c0
  | 0, 2 => 0x3fff83f01f00000007c001f1c00070000000fffc003800fe0
  | 0, 3 => 0x3ff807f00ffeff00003f001fe00038000000000000070700000
  | 0, 4 => 0x1cfc003fc0e1eff1f88b8ff1e1ff03ffffc7e2200fffff800fe0
  | 0, 5 => 0x1c03878738fdf1c0387873f01e00000707ff01f1ffc07ffc0000
  | 0, 6 => 0xe0fff800000001cfff7c000e001c03803fc0e221fff87c70001e
  | 0, 7 => 0xffffc000e1c1ffc07f800000ff1f88bfc0e020000003800000
  | 0, 8 => 0xe0777fff1ff00e07778c01e1e3fc78403f00000fc784000000
  | 0, 9 => 0xfc777fc0e0003fc0047c0e1efffc7fc03f1dfe003f800381dd
  | 0, 10 => 0xfffc7878c0000ff03ffb8c0fe10000777800000e000700000fff
  | 0, 11 => 0xe0e077473fe1e1ffc07c7ff01f00fc777fff1dd00fc003fc0e00
  | 0, 12 => 0xe0007800001c0fffc07fff8fdf000387bff81dd00fc0038fffe1
  | 0, 13 => 0x1c000707ff01fe0e3ff7fffe1e1c00000007e22e003f807ff1df
  | 0, 14 => 0xe31c083f38fff0000703f3fffefc03878000fc00003f83800e00
  | 0, 15 => 0xe3f77fc0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5c2797b61beeeff924476bfeee25e0f76dff7ffffff6ed200e44
  | 0, 1 => 0xe84bf92ded75f5c02043ff6ff592fd2aa4bf4aafaff6aadf67f5
  | 0, 2 => 0x9290913a0990a906d2aa1524b15c2797ade4111ffff6efff6ff5
  | 0, 3 => 0x4b93917f1bffeffdb6c6d1b1bac84bb924ad40a142597bfe4911
  | 0, 4 => 0xdeff2ebfedf5fda1f08a8f61a16d02d55203c22006dbbbe1bfee
  | 0, 5 => 0xdeb7979f79fdfdc6fbf85ad01a25a0d7414901b17b406ffedd1b
  | 0, 6 => 0xfafffba0124a0ffffffd609e4e5c279792008005fb797c50901a
  | 0, 7 => 0x24939709e5e97b406ffe49115a1600b685c029290003a12da0
  | 0, 8 => 0x35e5f7e9f61b1b7f0f74840101b3fd6ae0b60a0004828040940a
  | 0, 9 => 0x37f4f7ffedf5f03900057ede5fb7fc6ec9793dffadbf9297a7fd
  | 0, 10 => 0xffda6c68e4101fffffffa52fe52500d57a00900e84bf90000244
  | 0, 11 => 0xede2f777bfefe17b506c1e401125edfffffffff006d2abfe4f55
  | 0, 12 => 0xa0486809703d5ffb646fffdfdf002593bffcbdd12b402baf6fe5
  | 0, 13 => 0x5c229725ff4bbedebff7ffffff5c270680034226802d10dfd3df
  | 0, 14 => 0x8218083f7bfffa049f93fbfffefc27d79a10fc40049b93a00f44
  | 0, 15 => 0x6de3f75b40911
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 122 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 122 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 122 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 122 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 92
  | 6 => 111
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x6185f50d
  | 5, 0 => 0x874466fe85664f0e84e9dfc7833235217f5c16327daa05c67a5b605a7941fe6277dcfa857746b5337670e3ce754ef87a7245ff5b7045ca487019076a6e8bd8fa6e7b61c26c5257726c2bc2066b5d389d6ae46e47684f09dc66ab6910648cc1af5b4762a5538ba0bb51f1c9d150fe5256492c2661466b0237444b60824167275d3fd31ce3383c9c4433afd6a3333be66c2f9aa50a2c0590e12a7b0a9c2190fb99215609651fd6a7121d05013e1c3d49b61c14d84e19e4a22b17f6b59d16d49ca416c12a89151847511207044f1139b39a1139b1f911139aa50ffee6080df53e940c38fc210acab9540a3d753e085df0bd052f657804cfb9e200f796b800ce2ca3
  | 5, 1 => 0xfb163279fa3b16e4f75d3580f6157ca1ef4cb1c6ea32365ed7cad21bcf1bd247ce339d69cc7e9621c0cc3565bc8a5a89b5dc14ccb43885eeab9d1f79a9038531a7c32464a2c26e8c9f3187af9a30d1d797ba430b91551dd390c487ae8c7e944e8bc3d1d68ab29f898a12df6d88cf03d4
  | 6, 0 => 0x84427c08837ef77d810163947daa05c67a1a771575b0d0ac750a98226ccf7eb869a149b9659ff66c64867e3762243d13609f40945fdd30e75d8b6f1b5adc7b0f5ab4ced859c988af5779e8f353539ecb51f403c34f6cc7604efa081f4ea6aa474cf34deb49a0a3de44e0d52043ddde594394d4b13fe01f483f5e73813dc7c7513abd537638f91e44387730e938645e8d35f4b13533767b1131ca88b52bd9ec282ae4de5c2ad4cd5828e182922573518823445e2722c621af217f24092100c4d41e4b3b3c1e4729b01c77de5b1bb927d31a982b331753b7ce14aefaf21491207f133594fc12122c4d11139aa50e74b4d209a785730474abb30130d31400bbaeba
  | 6, 1 => 0xfb9fc552fa83da2bf7942e4ff5832453f054bb96edfa480feb874245ea665a99e9bd1204e2def19cde84879ddd1572dfd9852a1bd7cad21bd79216a3d3dd8214d30af0f9c8a78b5cc6a67da5c61c83dbc2e4c5d7bf46f0b5bc0c5443b63edee8b4fb98b3aff449b4aeb8dfc1ae7656dcae576456ab33eca7a7e86a10a788a929a771bc01a5d96fb7a2c26e8ca07b6c94a016aa329f723c5c9f23b6c09ab3970d9a2300e8972ca0a293977a8a922d7d0e8a6ee4c288739fa6874466fe
  | 7, 0 => 0xf5832453609f40945adc7b0f4cf34deb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa101061010e1010000000002000010210184100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xb1c91b8cc8e4b548a48e28d1
  | 5, 1 => 0x5144939239d192313c8f3862
  | 5, 2 => 0x914bd787b4ea4a4ea7921
  | 6, 0 => 0x322f138a44934e391e8d4512
  | 6, 1 => 0x49a7226924aa7224a25e7513
  | 6, 2 => 0x92ad5475a51388a864513322
  | 6, 3 => 0xd34d55df714
  | 7, 0 => 0x492
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_86 roots_86 5 s ws hint
  | 1 => checkCutEntry dom_116 roots_116 6 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_86 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 126 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 126 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 166 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 166 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 9 := S_118.noCircuit

namespace S_121
def pairsG : List (Nat × Nat) := [(1, 65), (8, 24), (8, 40), (8, 72), (9, 25), (9, 41), (9, 73), (16, 24), (16, 48), (17, 25), (17, 49), (17, 81), (32, 40), (32, 48), (32, 96), (33, 41), (33, 49), (33, 97), (64, 65), (64, 72), (64, 96), (80, 81), (80, 88), (80, 112)]
def r1sG : List Nat := [1, 8, 8, 8, 9, 9, 9, 16, 16, 17, 17, 17, 32, 32, 32, 33, 33, 33, 64, 64, 64, 80, 80, 80]
def r2sG : List Nat := [65, 24, 40, 72, 25, 41, 73, 24, 48, 25, 49, 81, 40, 48, 96, 41, 49, 97, 65, 72, 96, 81, 88, 112]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [18730909181976, 87999874406472, 36323886909480, 9140247275800, 36357051783216]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdf4587d1805f607445c27d02
  | 6, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c000c000c0c0c0c0c000c03030303000000000303030300000000c080c080c080c080c080c080c080c0b030000030300000303000003030000c000c000c000c000c000c000c000c0202020202020202020202020202020200000000c0c0c0c000000000c0c0c0f030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x3e8d061a561446885
  | 6, 0, 0 => 0x68d05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 22
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f07e03f000038e7fe00f8000007e038e71fc0ffffc0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdbf7fe93f5246f9effe12f924892fe278e716c0adbfe4849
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
  | 5 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe05f77b2d5ba44c877281e436966c9c160bb30050d96fa97
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x199
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_105 roots_105 5 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_56 roots_56 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_105 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 7 := by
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

theorem low_121 : Lower dom_121 roots_121 goal_121 7 := S_121.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(4, 36), (8, 24), (8, 40), (8, 72), (12, 28), (12, 44), (12, 76), (16, 24), (16, 48), (20, 28), (20, 52), (20, 84), (32, 36), (32, 40), (32, 48), (32, 96), (64, 72), (64, 96), (68, 76), (68, 84), (68, 100), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [4, 8, 8, 8, 12, 12, 12, 16, 16, 20, 20, 20, 32, 32, 32, 32, 64, 64, 68, 68, 68, 80, 80, 80]
def r2sG : List Nat := [36, 24, 40, 72, 28, 44, 76, 24, 48, 28, 52, 84, 36, 40, 48, 96, 72, 96, 76, 84, 100, 84, 88, 112]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [35477777559588, 22042918537240, 35236249606184, 35271619129380]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 3
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3b4c05e610e5fbaf10d8fe70
  | 6, 0 => 0xbdca865cb2968124966cf63a883076ed820f187f4b9781ec
  | 7, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888000000000000000444400004444000044440000444400000000000222222220000000022222222000000000000000111111111111111188888888000000008888888800000004400440044004400440044004400440202020202020202020202020202020200001111000011110000111100001111
  | 0, 1 => 0x88888888808080808888888880808084444444444444444444400004444000222222222222222222222222000000001010101010101010101010101010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x628575462155432105
  | 6, 0, 0 => 0xb3621760362875062157504362153a621769362176
  | 7, 0, 0 => 0x362175
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0000e00f80ff0fff00ffff00f00000007e1c0e711ff07f
  | 0, 1 => 0x1cfe71ff0f80fff000e3f18e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff8848e84f926d0ada0077b792f5254522fe3c1e7117b06d
  | 0, 1 => 0xbeff75ffcfdafffd6dc3e18e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 12
  | 6 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf1fc3f26e3bfbfd9d9ade5e4d92a86cfcaee0782b732ac36a29de3aa89c9ce7c47b3476d2d0f86990e25ca100db77178
  | 6, 0 => 0xd90ba31bc5d17dfbb36ca8eda51672b59b6b585d7c1450977b4358bf7a0aec7f6946ba645ad908d95075020d4ba4db764a5870143c439862320eceb031c9f37f17e96d680db77178
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x50004a100e10000010002000321000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x654651343210
  | 6, 0 => 0x7303030208704000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_116 roots_116 6 s ws hint
  | 1 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 2 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 3 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 4 => checkCutEntry dom_92 roots_92 5 s ws hint
  | 5 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 8 := by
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

theorem low_124 : Lower dom_124 roots_124 goal_124 8 := S_124.noCircuit

def isoMv_110 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109

def isoMv_122 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_122 : Lower dom_122 roots_122 goal_122 7 :=
  lower_iso isoMv_122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121

namespace S_126
def pairsG : List (Nat × Nat) := [(2, 66), (4, 36), (6, 22), (6, 38), (6, 70), (8, 24), (8, 40), (8, 72), (10, 26), (10, 42), (10, 74), (12, 28), (12, 44), (12, 76), (14, 30), (14, 46), (14, 78), (16, 24), (16, 48), (18, 22), (18, 26), (18, 50), (18, 82), (20, 22), (20, 28), (20, 52), (20, 84), (32, 36), (32, 40), (32, 48), (32, 96), (34, 38), (34, 42), (34, 50), (34, 98), (64, 66), (64, 72), (64, 96), (68, 70), (68, 76), (68, 84), (68, 100), (80, 82), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [2, 4, 6, 6, 6, 8, 8, 8, 10, 10, 10, 12, 12, 12, 14, 14, 14, 16, 16, 18, 18, 18, 18, 20, 20, 20, 20, 32, 32, 32, 32, 34, 34, 34, 34, 64, 64, 64, 68, 68, 68, 68, 80, 80, 80, 80]
def r2sG : List Nat := [66, 36, 22, 38, 70, 24, 40, 72, 26, 42, 74, 28, 44, 76, 30, 46, 78, 24, 48, 22, 26, 50, 82, 22, 28, 52, 84, 36, 40, 48, 96, 38, 42, 50, 98, 66, 72, 96, 70, 76, 84, 100, 82, 84, 88, 112]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [22068889670166, 19834732554264, 74827261286472, 37443828330532, 37444670465064, 22051508470294, 74844441155138, 74914167271460, 88021366085704, 88047133016660, 37460942002224, 37444872593444, 74827261285954, 88022206138392, 37469598134308, 37443830028328, 88108105475120, 22042345875992, 19851912422422, 37470642384932, 74913058792544, 37426682405928, 74852929247316, 74827494991944, 19869864046616, 88253561578580, 19852484420632, 35236216968740, 88107265437792, 88021400819778, 37460941087792, 37443862796328, 37469531022384, 37469533902896, 37444871401512]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 15
  | 5 => 176
  | 6 => 621
  | 7 => 1149
  | 8 => 344
  | 9 => 26
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf50bd016ec15a533e4377ebbadbc0d2dabbbc9d2a99b1d758cc5d18d88b92c6886cb3d177fbed2b36f7e858a4e0950e028b335e30b8ec922018eb11d
  | 5, 0 => 0x6194353260757d7d5ed15ce35e995c095c7120645c67763e5bd115bd59d4d627592aa39858f9cbe756738961553985eb54cd42045441c49c537ce58a52e199c15219c190503f66354f0799c74e45de394e2741fc470060e841fe765a3fbf77703ede92fd3e5c24233990ff0d37548861373f4b16361b5ab83566991033cb797533b8fd44325bb1f63151a6d230e725ad30d77948302c9f91302ac8152fb0aea02f8c73612e5a2eac2c0dfa9929b73a282988427a257b197c24167fc5208a649b1c33f3711a7ea8cd1846354316f28da3129c1c791276d9d7124c0333107a8c3d0f23c6780d23831d0d0d7c190a2ff46e08a094670687e51204c8e05102aabd94
  | 5, 1 => 0xc014fb05be8d6e5fbc919d77bbc881d4bae0c2b5ba2a251bb9bca37bb6528996b3fa43dcb337affcb14b9df7b0b7efd9b0832e2ab04cc117ad452ebaaab4ebdfaa4ed6b5a7f38d1da6211fcca46557eea38f9b4ba32cc51da065d5a5a0124e289f0eac4a9d4a46c49c8948d49b475d97961a9cd596168f9d9382a93893273d0892d2dab48fef3bf58f7d1d8c8f3c289d8f32cb938d5a041b8d0222ad8aa9b3af8a1aef2e87f14eb887883dfd86a6e3688610217e85abe70c84bcddfa83621dfb8233fe1481a844e17836e89676f510ea73cc2e907389d3e870d805636e321ef16b40b01369f1fcf06929f11d68f4e41f68afc8f26719561a65b4438664c379d6
  | 5, 2 => 0xff477041fca4acd9fbc53c3ffa4908fcf9ff9c5cf912e69cf7943966f71791ccf706203af6cde22cf6b329b7f6a488fcf5da5d01f51ae8b5f30566a0f2d99657f2413c24f04d6046ee2d8ad8eb0bef0deab7ae8de89ea0d5e895cefde0e75e5fdf336092ddcbcbc3dd5b2548db8b7838da316556da06a19ed837b694d6efbcb0d57d7f95d45d87e5d117b295d0e63ed5d0d84441d0998e5ed025ca9ecd345bc0cc91e7b9cbe5a89dcb97e625c78ab445c559e806c0eb7a6fc08d07b6c086c993
  | 6, 0 => 0x1de1ecaa1ca283ec1c76938b1c1794ae1c12b8951bcd34881b9d3ab11b7d1e521aab07281a6bff2c19d5f987196b54cd17505c081740fcf616e954f0168cadb81676866016527bdd163c2289161d0fdc15b4b213148d4f701274766d1167267e107a8c3d0fd9c1ee0fb3ff750f31313c0e2826210cfe520c0c4e88520c2da2dc0b4c788d0b4ba44f0b18a7580b0d6cbf0b0c7c5d0a3bc9a7099842060970562108f3d5f208e8f54007e29c2107da6ec407d2a26f0796ff5c079527e006f2af1d0679e93d0616076b057fbf3d0570a96604293cb4040ee547039e0b8203689dfd03606c520286e6ca022ddf5d0218789d013a145400fabc8800d47871001b2518
  | 6, 1 => 0x368015c23572d9bd35423f6134f4ce1834f36b3934a4d7df34808185346e1dfb34098ce133e772a2323ffd8c31dc029b311673f930cf5a0d309be6d2308c72f230730d0c301ca2452fc167a82f6f06ba2eb6b3a22eb124c42e9759092e5aa88f2e4fb6032e4c80392e4407492d9c1a3c2d42e87d2cf2f8db2c5527d62b3d99f02aeeaeec2a706a382a61962529f3b62729929afc292d75f728a13af52800ecfd276c1ff42745eec12743800125aa8f8d2594915124df018e24110cc623a778f12332886f22f512d52291246b22678a89225333ba21beff1621b7e326219386082160bc8f212056cb1f959eff1f7841e41f29a6121ec1441a1e6ac0b31e6abaea
  | 6, 2 => 0x54035cc153d371be53acd88d539b77325278ee09522c1b0f517aca0d50f3c1b45003f4344f9be5134f58621f4e897b1a4dc225c74d16205a4cc3da274ca4798e4c86bd644a93b66a49e2b99049ccbad649b8b1b44781dcc6477217fd46d993a54556d5e4454ef0a5453d3180451e17a544db633e44b9108744611af0441692ef424b62454231ee61421e0531421bf025421180ba4171fcdc40867e163ff17cf73feffc4f3f64a4af3ed7cc503ed41e933e78ce803e1879853e0912f33df3b7663cb5efd83c459b5a3bb755033ba07cb03b9d7ea63b21398f393032dd392e5b6138ed7deb389a17693879a0643839b78737f27f8737bb674437ad3dbf37762c33
  | 6, 3 => 0x6eb7d6d26eb056fe6eafbbbf6e3a15f26e0166cf6d9b3f316d33755b6d28ca586ce99e826c6468e26b2cf9706afe70576a7e00236a63ddcd6a3e1085695df0fd694185a36929f11d68b762806893bfb66868f32d6857ff746849ddb4683554246743788667404b8465df27116582552064c463e664acc89964964758648763c9641efcfe6360a7e66345777662d17a6b624fcc446225a67361f639f66185f930617a32b361785b3760239e195ee34d655ededa4a5da49ade5d9fc8cc5d3909e35c79301c5c1112b45b5ed6bf5a9b2a97595047d859284145581ae30257ee2238572ba23d568ee9165657429c564f50a2564e429d55b3dbaf556700ce545afb26
  | 6, 4 => 0x8849da788837f1c98798897686c1491f86b6127685fb5a4485f24d5d85ee98f584ff78a384d99f1d843726908418db8e83cdfa7581ed93f781b5201f814aede08054f2cc7f5de6f27ec126977ebb78e17e24d9e67d39c3b47c1e2eec7bcfb7b97b95062b7b907ec17b4c876d7b4355ea7a96a4b77a901fb47a89e70a7a81049679ff3c0f793b9a1078a4777178936ea4785a8ac67855bcff784df40a7839af8e781579f77785e63c76f826337626103e75b3bbb07541ef0174c21e2e741b6ac174159bc57408bbe973b3bc7e72c07a0572499b147207bc2d7200ca2571f73a4871bcfc5c71adda59713ef8f87128fcdd6f7c69696f6fc83e6f31d8f66f2863af
  | 6, 5 => 0xa0b69d47a0a5d8afa03d323ea005a4189f5f450c9f3de5219ebe96959db653ca9d968ba29cb7ee9a9ad691fd9a5d2cfa99ed3ee999e62b3499a5063a99a03ee8999a47129941411898fc945198f1947f98a7046197d80bdc96dc4b8a96ce636d965d976795771bb3953f471994c3ba9894975a0c943f019593b74b36939e69149376dc3192fc76369278fc50926506db918731d69172707a91595f8a91065ff390a34ab6904e543c902b91788f9c8d948f0424278ed6bba08eca80a68ec4a19f8de253828d75b3e48c920c5c8bda415e8b7723dc8ac174c68a6fa64989df0539895fcba1893a25a6892e70c988f0125b88e769ff88c800c58894581b885fa276
  | 6, 6 => 0xbd1ac3f2bcb3d28abca8fea2bc935309bc770f3dbc2cd122bc100cc6bbf47225bb203ddcba8a79e1ba7c12eab9365169b9295d29b73cc414b7354e2ab6a0c8f2b6862906b6633e8cb4f96e43b4f5a943b45872fdb444f2cab3e9f353b3c514bab3643c4ab356c2bab30b749cb17594dfb0f8ed45b0f8a04bb0b7efd9af73570faf2bb409af1fd3dcaf035f48af005190ae2b635aad68eb3aacba1016aca6a6dfab4d51e7aafdd783aa61c19da959fb9ea8d5bc19a8854866a8481dfaa8024530a76b2291a61dcbf1a5cc0197a5a5d78ca5693e25a4990a06a48376f7a4106988a4089a21a3fc4784a3b644aea365a889a2316abfa1e3aab5a1a0c299a15efd8f
  | 6, 7 => 0xd5b2eb10d5957b05d5030b20d4f8eb42d4eebcf4d4df5ac7d4b425b2d46c82acd43dd1f9d3ab2ef5d2b1dbbed27f9de2d1b9bec9d17ba953d1767113d10e523bd017c3aecf96ef07cf73139bce3b8b54cdd8c85dcdd6f0e1cd88ec9dcd8541b5cd804c19cd065d90cbda6d9fcb44da80caf540bcc9fd65afc9d50a9fc9c34131c95f9cc0c952fb95c91a04c6c862da9ec7853657c6e1913cc6ad8f48c628b355c5cd8672c5a1b09ac5950e8dc57dc023c4f47b09c4ab3dcbc489869dc461337ac4287a6bc3abafd6c2dc0144c219d782c11235d0c0c0782ac0767f55c0200aaabf631c98bf041ec8bee8f46dbea7973dbe412923bd94db35bd52826cbd1cdb1e
  | 6, 8 => 0xf2c6be0bf1a8864df19dbb02f09dac95f099d253f084ab31f02872ecf013e5e3effcb631eeb0a216ee5ad369edfb77edec391b2bebc58086eb9b4fc4eb4a6b4aeaff1300ea12f0a6e8eff748e8adb3fde7d34d16e7c42d41e78cf527e782efade77cf6bce6b3c3d8e684e7b2e64fe566e4f0eb3ce4ac89b4e40406d3e3bf0b94e3b3074fe3ad7871e2be90f2e25630b9e254593de1d9b451e1b02a8ee19f773be16d9fc5e1329c9fe0fa7bdfdfed02cbdf77bb07df3d29bede966d0dde7731bfde6a2bccde4bc154de27cf5ade200499dd4305eddc7d92b7dc56b704db93a9cedae001b9da26598ad85cca35d7122432d655b37ad6396eeed623a37fd60f9ec7
  | 6, 9 => 0xff4a3046fead346bfe79d88cfe66aa4efe3b5c4ffdebcd78fddf7adbfda2f5c0fcce7319fc6c7cc7fc52b765fc31c043fbfc4c9efbdfd1d3fb782162fb6665e1fb6657f4fb4230e6fb405d45faeb6917fab19aa4faa7e03bfa770362fa20296af9e8d76ff9807577f929f210f83796ebf82647e0f8226e33f7921076f665b8aaf63dca13f5e8a84ef517a939f4f5d871f4c0c2d1f46396eff45162e1f3d07240f383723ff34bca4df319b209f301fc93f2f73970
  | 7, 0 => 0xeed2b190ebefa120ea209080e685fd70e01e8100df1c49d0dbef8080da32e0f0d9711430d8d3eb20d4157280d1a09870b8729600b818f3d0b66acdb0b3c132a0b1c0be90b148c150ab5e4590a6ea2c209ba501e09b420b809a43fa6099bc99c096bb44c091376d308b280ec0896b876086ad693082545b3081fc4be07a381400796ff5c078dee47074f533b07307d750700e3e806a6308e06a5538706965ae0066d568d05c0abf605974d3f053b8317050ace0d04f29e9504cd2844047511e30467fc2604594abd03f0935902f5447b024070670216e5f60208c4fa01f02d8d01dd683101be7394017d477d0105249400b5ad9a008df7e4000e03ef00010df3
  | 7, 1 => 0x1b8bbdee1affc4db1ae89c8a1a7ec07d1a3c22f21a3b5e2c1a38a85b19c750ec19a8cd4819414a0518d96c7e1891c43d188b3182186667bd1842cd831840a006181de00117f94cf617e7838817cb182e16fb581a16e539ad16bdb19c165efefa1658262b15d6c393159410c2152df74a14e1f5d914ac9dc914abd484148e0c28141db11913c2cd27134f0c4c130ab2a212f48f8c12e22a1d12ba58f71293e6fe1283cce3127d2676127c66c2126d4dbd1249384111f7693e11ea3a7111be821f11ae9a2211ac106c1170eec511347aa8112e9afe11053b8c10ed7f101098bae010591900104436451014268d0f9537280f6925280f65cef20f485c470f34b193
  | 7, 2 => 0x2bc128642b8f58582b5bb1432b5685e02afdbdc62a55ef4529e7e366299ac18c292b7bad290e51b9286ba90a27f0bd0d27da73ff27b6c6dd27ad06fd27a595fe27982f6f2714d0d426f5e6bf26348427260b4d3125dc59e425b33a2525adab582593822c2578a1af256347c92558ca4d2524436f25077f82243d9e3524304b7b23d3f9ea23214273231a478d230cfcc7230b4c9622b3e74e22ac086b21ecec352183ee222173fddf2124d3ff211f9b85211d241e20b78b1f201ab925200ee9bd1ff6d5f21fe3071a1fd021fa1f67f0b41f08cca71efceac11eaedb481e86ad541e0058771daf4c9a1d4aaf2f1c9cc2c81c5e80031c369b2a1c2f3a0a1bedd035
  | 7, 3 => 0x36be057336ac6bc0368cf9be365e9daf362e4db33618324335b0e682352de2e634d6c2d734b98ef63496b63d3484eccf347f52ac346b4283343fecb4342b3d8734085c8533e7572d33b4a04c3374fb1633696c6b333778b433329884323be63f3203ead031f0808c31ef439e31e8a4dc311fca4530d981ac30d0b53630a614be30507c182ffea7572fd576242fba60a42f4582502f0b8bc72f04454d2f03c5962efb1ec12eec23092edebade2eb6b3a22eb124c42e0ff7622df6f73e2dd787192d8bcd102d59dd0c2d31283a2d2b77172d1865d22d17f8bf2d1230eb2d0af9722cfccf092cc035df2cb7dc8f2cb58ccd2cb289532c7164592c5938902befbad9
  | 7, 4 => 0x44131ca6437c83ec435f16914341271a431b811f42ed7a3c424f656b4240ddc142194d4241c925e341bde48441bb3aac41a4e8c9419f4ea6418b15a9415a921e4121995a411fe47940e7ac0e40d435b940a40b1040852d3f407545423fdcb5bd3fd1e0213f7cf1953f11eba13f0ae1653ee9b0353e8ef8693e89be513e62a0fc3e3e07e63e37d6be3e1882093dfb5cb33d95e3e03d1ea3513cc893303cac32a03c69d92f3c5e70de3c43218a3c23bda03c07602d3be0b4a73bc5febf3ba21a383b9fcd9d3af0d4fa3a85bb8f3a20fa05396a342e3952379c38a362bf3883fa013856c4ae383e870837fb279a37e476a637d8a2b63779a4e636d36d0336bec5b3
  | 7, 5 => 0x4fe559ba4fcabca74f5d97f74f5578ac4ea516114e7666d14e6418a54e635e0e4de8d7974dcd3e504d971c684d5d1f0b4d575cbc4d175dc24cebe4264cdb71054cc703974cc21fe74c9ee4254c8551344c44b3424c3fe6554be8686c4b7f0fe24b53cbf34b488cfa4b1ba7fd4b1693e84aee79fb4aca5d324a6b14df497e6cd8496a56a14968244248ffe98648b612ad489ece9e4881872d486ee61b4850cc0d481a39304793f3a0478eae2e4781dcc6477ac0d64770291a4743009b46f74ab246e138f746c5cc1a467367d546619e6746390d8b4631e5f645b1d502458e0a2b455b87c8454aafab45259133451b446944ec83c244bfc8714435675844347c34
  | 7, 6 => 0x5ef586565e58a6a95e48e99d5e44b1345e4298b05db9775b5db2ce295dae6cc35d96e2235d8a920f5d66dc2f5d3909e35d12dc305c81a3635c7f676a5c7cc0bc5c3826fb5c290c9a5bfa194d5b4202d85b35b76d5aed71ad5ab7abc859e6ff9159d9351159c1fddb599dbbe75973278a58f7882058616cac579ee04b5795122356af34ba56a083d5565eda8f564f50a255ede16355b24be3553f75fa55268c1054fb2f4754a7ebf9549ddec6544c5a6a542cf1ac54103c6b53f2bb1753819a6153229c915304495552f6e43f52d4296e5299fc1352786ca3523d9dac5236a596520104825172b38b5171723650eb1bb8509c7fe6509b33db502473d54ff6b5de
  | 7, 7 => 0x6bc1506b6b8e51656b6bfecd6b2c74e56b2045866b1d8f7a6b0d8d5b6afe70576a9e40ee6a994b526a7bee376a2d8af1697635fb6942280f68ee810668a517d0682e48df680e3ff5675f53e0674aa52167439807671d6fce671664e866c1f0af669b165e6688025866180a0665fa13c365d8200d65c6569f65acdf9c656a5cb76564c294653c24eb65352a21652184ff64cdbf15649e359064644844638641ab637efcf3637ed689634ee7a3632ff05462ea753c62ae0dc6628f23c2627bce696229797361f943a4617a32b36162ab4d615accad60e4173f608963e5608886de60798e375fff276a5fe675655fc28fd75fad5d105f56aa0e5f33aa905f316068
  | 7, 8 => 0x79ddf098797ed347796fb63d795e54e278e4d60078ca4fe6785e9d2a784517f87822849c77f1acca77c8f6a077785187774531ac7735913b772cfc4076fe369776fcc3ae769304ab7661aef3762bea5b75cf185d75ba39e275a7e4177559c5ba7528a0ce74b5667274af5cd374a46d65747c20f1746bd55a7461f3d474191c1c73ec3c53731f572572e6529972582c6572499b147207d23a7207bc2d71fe741071ec55cc71e574e071b219fa718581e5717132cb711e1f8d7067847f7059d6157047d2f0700f640c6f9e3acf6f91f8466f44b6946f112aa16edd1a436e4889a96d919ab06d1e18a36cfbf5bb6cebf46e6cdc851c6c9413636c3bd98b6bedde65
  | 7, 9 => 0x88d4189988c7104e88bf5ac988a4ed668891e555884e296c87baba7087b2caef879072f48773e471876a481686e7b9098624e5e285b3cf578575dfda856a5dd984d69c3584c9f52f84a23044849778b18434e952839dc3bc839a38038315195c82f39ccc82e4c30082cd55f9829cd96c824ef17b81bd8f5f819ccf4b808eeac18088d448808791da8011ad8880034a0e7fa4bf137f88e97b7f5f1b9c7f467b207f2783d17ef48cc67eeb1ef57eeab2d97e55cdfa7dfca6267df8f2b67d498c0e7d2a191a7c7424567c724cda7c1a204c7bde08e27bbe1daf7bb9a12b7b7d4bd87b76b95f7b50b40c7b0a594c7b0974917ab5f6857a3a82897a1dd8d679e03679
  | 7, 10 => 0x98d0b1de982d1ccd97ba17f897af337c97a1548e978dde859783b007977917379701d6a896abc687965eee30960c823895858ed0958300f4954f1fd1953f47199532a5ee9514d79994eb415f94d2c6e994067a6593d08d929347e5ad9300b92b929f62cc929a8025926bef91924f20889245a813922fb2b791aa3d5791a2d6dc9195124a915408ce9133b3cd9079eb44906dde349040ddd39011810a9010af998f7c37f48f4f31fe8f4039578eb9f62e8e7f2c158e1c1e3c8df6078d8df1268f8de7af6c8dd885b78dd3dcd38d9daa6a8d438cb78d24fec78ca022838c519f788c02bf528b6837f28b57cc8c8b18eeb08aedae3f8ac0c46d89da8ace88de5218
  | 7, 11 => 0xa8742d75a839211ca82591a3a7cfd963a7cf6b75a74e735ea72c39c0a710822da6b857eaa69ffebea57cab3da56997eca54cef95a4e06e79a4c2a695a48749c3a486de77a4840447a46b6d0ba4685274a4664912a42070daa3972e5aa2f1ce8ba200279da1929569a14a344ea11ed785a0e2b579a0c61f9fa065f036a055fac8a04b27efa04a9891a043e2469ff8a7fe9f3ebb1f9f1f1a949f0e3dbc9e6a628b9e69d3d99dd7d5c19d9462c89d8b2e4a9d4d82d69d3b2f379d327b6d9c7a64f89bc37bbc9b881c209b8281fd9b7699609b1ca36a9b04ccb19aeb7e7e9abe5f199aa147b59a13b10099ff576299de591f99c77c6099a88691996196e198eb981f
  | 7, 12 => 0xb876edacb7db4ec8b7a4fd38b797bfb6b74ba194b74a0f86b72ef6a6b698db32b63412deb630ac32b6131bbcb61131ecb5febe54b5b4d7e9b5ad9f08b48d5e56b4893bb4b3ed5cbab3ca32e8b3a72afbb36c9f80b336d630b2ad8d78b219af17b1fbc84bb1d76094b17e076bb0ee3622b0a85925b02398d4af22a951aede629eaea341b4ae9e3b4bae89edfeae4d4541ae2f8dc1ae0d2640adb4e7dcadb15df9ad64cdb8ad5350a4ad2d25c6ac8949fbac78f026ac4a3075ac20d103abf1603babe437d9abcde848abc5a380aacd1c3caabd343faabb52ceaa7fb33daa5a5661aa01b3eda9dbb93ea9b9b3f1a974c6c7a946a215a940cb4ea93a21b5a8f59ae7
  | 7, 13 => 0xc6aaedcfc6a5b698c67746bac63fc257c62fe3cbc61cb8efc6018f39c5c881c8c584b0e9c57184bcc56cf167c522d8f0c4cf194ac4918782c449ac14c41d2520c36844f1c3596952c35599adc33a5f15c2d5316bc2117c36c1b05a98c0af17a3c0a50611c0a06d2ac04b87a8c030b22ac01ab3eebfb01c99bfa908e4bf631c98bf402605bf041ec8beafa4bebe874763bdf040c0bddd4169bd6209e0bd41c7cbbd3a6ee4bcfeb4b7bcb23afcbc91411dbc5ef91bbc4592a9bc42a54bbbf9d416bbf3903cbbf27b2fbbecec51bb991e96bb6df228bab73567ba6043cfba188038b9bb8325b9b40351b996ff4ab98ab380b93cb267b917dad9b9115c35b8b7ce58
  | 7, 14 => 0xd4fe4c80d4e2b18cd4c63cf8d44d5aa5d3f773c4d3f5952ad3e7343ed3a899b9d34df4e3d3262dd9d2f9ca0bd2ee63efd2d24a38d26ef45ed2440129d23d09add2284b4fd1f5b1c4d1b9bec9d1102f97d10071dbd0b84b79d00f1db2cffe6b55cffc1888cfabf808cfa098dfcf798dd6cecc9a1fce05663fcdbe4f26cdb4fc18cd0616e3ccde8621ccda66e1ccc985f0cbf9268dcbeb0591cb68b53ccb06f661cae7652bcab2f0a7ca90646fca5be7b6ca5a6adeca4ec740ca492d1dca4654a7ca3f0ceaca2b3024ca2439ceca1c9af4ca187a4bca048542c9e34e8ac9cb77d1c863677cc826d00cc81f43e8c7e4eeaac78491d3c774ce07c7442218c6d99ec3
  | 7, 15 => 0xe27b3d87e271e81ae25630b9e2380cf6e2192d0be1d20fc0e1726bb0e16561ebe16484e4e1558c3de14d7b6de14b068be117a7fde04fef07dffdce46dfdb5de8dfb1cff2df4aed9adf34ef5ede7aac08de535af5de2261e2de15f541de0afaf8dd32b502dd134efcdd0ab7b2dcd6d023dcd61753dcd50bc4dcc07e40dcbae41ddc9c998edc5976c3dc2b78d8dbd9a9d5dbcc7b08dba0c2b6db9fe032db74e181db52008fdb421808db10db95db0b6283daed7598dae77c23da3e3043da07d07ad9d8f5e9d9a188e0d98a0ae5d972dbefd90b018bd8f9b3e0d8704501d83a38c8d78b32c0d7856ea6d767612cd73c96eed68781f1d683df65d637f1a7d5b316a2
  | 7, 16 => 0xf13a9439f10976daf0d82756f0d4f4d0f0acdcb3efed28a7efde31b5ef87234aef75c2c3eed171d9eeb5fa40ee798edaee6f2441ee021d63edf2d1f1ed9ea96fecdd090eecb69a9beca46eecec6b52a6ec0a213aec057e5cebd29752ebc939dfebb8155deb57ec3deb425ddceb11b551eb09506beafd38e3eafc5451ea546885ea419174e9c895c9e96d802ce930f337e8df2b58e8077934e7f7067ce7f37355e7918d31e6dc7631e6d6dc0ee6d51380e68355dae662a6dfe640c09ae6347086e5e5f2a9e5d010cce5c0b401e5b46de4e4fc2207e4e20572e47e4e70e42ae5a9e41b7efde41ae8f2e3ca9dbee38b182fe2cef43de2aa43a5e28820bde282966e
  | 7, 17 => 0xffe9373affcad339ffc6b0dfff932719ff8562a1ff78c635ff38315dfed5c8d2fe78f6d4fe4b85cbfe448f75fe39ea51fe1fa7e5fdaab939fd25ff68fd1d1c06fd19b94bfccc0163fc602acafc5d81c0fc4ca9c9fc4bb852fbfc4c9efb903110fb1be2cbfb020adcfaecd8b3fac60c3ffa770362fa676b7dfa2f605cf984ff9ff9765ee6f8c0fb75f7ef7468f7da087bf7a6446ff77c25d4f70cc0daf641407ef63b7927f6387357f5d40d4ef57198eff54a0782f53df1daf4f6e9fcf452574ff4382fdcf4191d1df3ec3f7df3ca23fdf3912ba1f37c2073f3670d40f34bca4df3342a6bf325991af2cffa65f2c853d2f18bb191
  | 8, 0 => 0x33602ec0330f01aa314a071031448dfe31446ced311f799e2f5ea74c2f2e91fc2d59dd0c2cc3c1982c74e4b02c690e3e2c6831372c5938902ab57c452a2ba17d29a4d08a27d9c3a627a045e125e4f7d625384db0233de51b228edf1320b6c2f5200c9c051ffeeb661fa7b2181ed68e981d7d4d931d77b37019c7d0de18f7081b172837531697d280155e1731154a00fa144e90741361871f12c0e350123e93b411c85c0c117af30d11053b8c10cc2e1b101e681e0f20d1730ecb19330e49a9f70d139c8a0b6188e209e8c07108f8487a0845741e083e1b370794ed700781c4910463a45a04366f07039b252302d62cac02835bf0027dc1cd019c87850114de3f
  | 8, 1 => 0x64cb427864ac8de5649cae4764594a596358c19062e18101628b70e061e818836162ab4d60a341a260815a375ea4020e5dbe054a5d49b1635d33b3275bf12b635b2436e05a99a0875a43188859cb3a355886f16157d034a0574f33b854bdfc715482a32e53b1da6b539a64c952cdd7225204903b50a99f885081da9d4fa6d0ce4ebeb7634cd177624bf761d74b6aaefa4b2625794aca5d324929366749224acd48c618c146ea03a5460d42924602a9c244a21fe643d157234374b74441c687ee41397013407aab9e40419e2d3eaddb6c3e37d6be3e29456d3e1793ed3dcc00253c273cf53af0d4fa37da4e2f37ba46ee36f75858365b9890355814d833c4c5c0
  | 8, 2 => 0x90c14e078f985f828f3913ab8f2c88e98df1268f8d33755c8cf730ee8c8ec1fc8a3b3c2b89ed5c888941b4398870eb7688224fa4871daa5d85f82a9184b8640684aa8c6a843022b9842a889683fdf66d8359bfd3834d6fbf8329b9df8165ed4c8133e82b7fa9dd417d36f5267b8278817b0253aa7abe0cf77a86618a7a0f381a79efcf5c79b598c77944781178f2a90e78e57a4178b9c1ef7829dace78007b5c77041e40765f5d96752075a7749e6ddf72174bb970b157ab7066f41c6f414a886e4464dd6c2ad2486c1001726b1e6578691225c6690404ca6767c67967622c56672fb70066fc4dc366f1537a66e4770a66be9ff565d2bbb4653fcf4565265694
  | 8, 3 => 0xbdd1eed2bce92133bc6a5989bc3a39a2bc21cbe0ba95a499b995001db797bfb6b62d13cbb6213bcdb5718c89b3d6b0d5b357ba5fb1c59d02b0dbcc60b0b08befaffb2956aed84575ae89edfeae67cb16adb1ba19ad2d25c6abe7c392abbb0841aa5a5661a8b67a7ca8a02899a89a8e76a7806d0fa6cd1ff1a65cc789a4eaabe4a419e321a3d39a0da36518ffa180fb5fa173e4229ef6676a9e4103199e07f5a89cefd9f09beec80b9b91f60d9a3efea19a32b884992070d898a93049981b0a1597caafea96dd368b96d79c6895d9faae94e9c0ff94e44f0493b3b39293a27af19354786092a56066928a98289256f11391cba28291512f1590e7c59b90e32336
  | 8, 4 => 0xf056f02ef01d488eee8bb2c4ee664848ee60ae25eb478e99eaf9ccd7e9e002d0e8980f1be7841418e5e53039e5441916e50303b5e2ac0ff5e20582fbe1b66dece17e9c26e107f742e09f46c9e07a1317e0513c72ded439e5de739157ddef4ac0dd9e2c78dd8e447bdd0b6dd9dc23e09edb4de54cdb145becd9e19269d9a86772d982d868d8f9b3e0d80624bfd66b36d5d3d7c4eccf097fc5ce8d2ffdcde86f53cda428a0cd3067c5ccd35fddcc1cc4cfcb650cfaca4a2773ca2b3024c98a6392c81ea05bc718de5dc6e1b535c6de297cc688fd4fc60e059fc5e2d0f0c4f60e7bc4c48fe3c2f5591dc2ec6b33c23d42a8c1c77ce0bee03320beae75cfbe389abe
  | 8, 5 => 0xff4c78b7ff4916c4ff1242ddfecddf3bfdfd1678fda43548fd5ddf65fcff749efb9c9625facbcd62fa6688b8f9fb173af995bff5f9749dabf910d293f77c9c79f64b34a8f5a851abf57a6be5f4a38e06f377d9c8f2142e80f1f511aef1bc043d
  | 9, 0 => 0xffa47019ef1d8f74dd5a9d66d37497c9ce630649ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38ade52d549eb586be9629d1cc91edaff88ed503768a8e20287d93125077c76deb63fab46e4900c2cb45cf79b544996c48407e18383b20f4e134e3af2317d70c30
  | 10, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaa0000000155555555554155415541554155415542aaaaaaaaaa22aa22aa22aa22aa22aa200005555000055550000555500005555aaaaaaaaaaaa0000aaaaaaaaaaaa0001555555415541554155555541554155400000008800880088000000880088008d5555555555555550000000000000000
  | 0, 1 => 0x2200220022002200220023555400015554000155540001555400000000000000280028002800280028002d5555550555000005555555055500000aaaaaaaaaa88aa88aaa0aaa0aa80aa8141414141414141414141414141414142aaaaaa82aa82a802aaaaaa82aa82a8055555544554455445555554455445544
  | 0, 2 => 0xaa00aa00aa000000aa00aa00aa0000000000000001555555555555555400000000008800880028002800a800a800000000000555500000000000055550000000a000a000a0000000a000a000a00000000000000000000000155555556aaaaaaaaaa800002aaaaaaaaaa8000055555555555455545550555055505550
  | 0, 3 => 0xa0a00000a0a00000a0a00a0aa0a00a0b55555555540154015555540154015402222222222222222222222222222222205050505050505050505050505050505aaaaaaaa88888888aaaaaaaa888888895401540154015401540154015401540000000000000088880002aaa80002aaa91111111111111111111111111111111
  | 0, 4 => 0xaaaaaaaaaa00aa00aa00aa00aa00aa0155555555414141415555555400000002aaaaaaaaaaaaaaaa82828282828282855555500550055005555550055005500a0a0a0a0a0a0a0a00a0a0a0a0a0a0a0b55555555515151515555555551515152aa82aa82aa02aa02aa82aa82aa02aa055555555000000005555555500000000
  | 0, 5 => 0xaaaaaaaaaaaaaaaaaaaaaa00aa00aa0155555555111111115555555501010102aaaaaa82a802a802aaaaaa82a802a8055545554555455545550555055505550aa88aa88aa88aa88aa80aa80aa80aa8000000000015401540154015401540156aaa800000002aaaaaaa800000002aaad5550000555500000000555500005555
  | 0, 6 => 0xa0a0a0a0a0a00000a0a0a0a0a0a000155555555555555555555555555540002aaa80002aaa8000000000000000000000000000111111110000000011111111aaaaaaaaaaaa0000aaaaaaaa00000001555555555555555555540001555400000000000008080808000000000808080d5555555554455445500550055005500
  | 0, 7 => 0xaaaaaaaaaaaa8888aaaaaaaa0000000155540001111044455554000111104446aaaaaaaa22222222aaaa2222222222255550505555505055555000055550000a0a0a0a0a0a00000a0a0a0a0a0a0000155540001554000015554000155400002aaaaaaaa82800002aaaaaaaa828000000000505000005050000050500000505
  | 0, 8 => 0x88888888888888888888000088880001414141414141414000000000000000028280282a8280282a8280282a8280282d5555555545454545050505050505050a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a155415541554155015541554155015500008800880088008800a800a800a800a80000000555555550000000055555555
  | 0, 9 => 0xaaaa00000000aaaaaaab41414140141414154141414014141416aaaaaaaaaaaa2222aaa80002aaa800055555555444444445050505040404040aaaaaaaa88888888aaaa00008888000155554141414155555555414141415556aaaa8282aaaa8282aaaa8282aaaa82800000000050555550000000005055555
  | 0, 10 => 0xa0a00000a0a00000a0a00000a0a0000141414141414155554141414141415556828282820a0a0a0a828282820a0a0a0c444444444444444444455554444555500000000020202020a0a0a0a0a0a0a0b55555555540154015541554154015402aaaaaaaa82828282aaaa8282828282800050005001500150005000500150015
  | 0, 11 => 0xaaaaaaaa88888888000000002222222355555554000000000000000155555556aaaaaaaa22222222aaaaaaaa22200000000000000110011005500550055005500000000000000000a0a0a0a0a0a0a0b41414141414101014141414141410102aaa80002aaa80002aaa80000000000055555555555555555555505055555050
  | 0, 12 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a2a2a2a341415555414155554141555541415554000282800002828000028280000282844444444444444445555555544444444000000000a0a0a0a00000000aaaaaaaa00000000000000000001555400015556aaaaaaaaaaa8000000000000000000055555555545454545555555500000000
  | 0, 13 => 0x2222222222222222222200002222000111111111111111111515151515151516aaaaaaa888880002aaaaaaa8888800055555050505050505555505050505050aaaaaaaaaaaa8888aaaaaaaaaaaa888955540001111000015554000111100002828282800000000282828280000000000000000050505050000000005050505
  | 0, 14 => 0xaaaa0000a0a00000aaaa0000a0a0000155555555555511100000000000000002aaaaaaa80000000222222220000000005050505050505050505050505050000aaaaaaaaa0a0a0a00000000000000001555541400000000155554140000000022222aaaa222222222222aaaa222222205050505050515150505050505051515
  | 0, 15 => 0xa0a0a0a0a0a0a0a000000000000000000000001111111100000000111111112aaaaaaa80000000282828280000000050505050505050505050505050500000aaaaaaaaaaaaaaaa8888888888888889555555551111111000000000000000022222222222222222222222222222aaad0505050505040405050505040404040
  | 1, 0 => 0xaaaaaaaaaaaaaaaaa0a0a0a08080808155555555414141414141414141414142aaaa222222222222aaaa22222222222000055550000555500005050000050500a0a0a0a0a0a08080a0a0a0a0a0a080955555554444444455555555440404042aaaaaaaaaaa80002aaa80000000000000000000000000005555555500000000
  | 1, 1 => 0xa0a0a0aaaaaaaab41414141414141414141414000000002aaaaaaa80000000000000000000000044444444444444444040404040404040aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a1414141414141454541414141414145468282828282828282828282828282aaad5555555555555555555000044440000
  | 1, 2 => 0x8a8a8a8a888888888a8a8a8a8888888941414141414141414141414101010100888888888888888880808080808080855550000000000005555000000000000000000000a0a0a0a0a0a0a0a0a0a0a0b555511115555111000000000000000000000000000008888000000000000888d5555555111111115555555500000000
  | 1, 3 => 0x8888888888888888888888888a8a8a8b555555541414000155555554141400002828282800000000282828280000000555555555050555550505050505050500a0a0a0a0a0a0a0a0a0a0a0a2a2a2a2b55555554000000015554000000000002aaaaaaaa2222aaa80002aaa80002aaad5555555454545450505050505050505
  | 1, 4 => 0xaaaaaaaaaaaaaaaaaaaaaaaa88888889555555551111555555555555111155540002aaa8000222200002aaa80002222000500050055005500050005005500550000000022222222222222222222222355515551551155115551555155115512aaaaaaaaaaaaaaaaaa82aa82a802a8054545555444444445454555544444444
  | 1, 5 => 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a155551111555511115555111155551112aaaaaaa880808082aaaaaaa8808080810101010111111111010101011111111a8a8a8a8a8a8a8a80000000000000001414141410101010141414141010101022222aaa8000000022222aaa8000000055555555444444444444555544444444
  | 1, 6 => 0xaaaaaaaa88888888888888888888888955555555555554015555540155555402aaaa222000000002aaaa22200000000555555555050505055555555505000000000000022222222000000002222000155555555555555554140000141400000282828282828282828282828202020250505050505050505050505050504040
  | 1, 7 => 0xaaaa0000aaaa000000000000000155415541540154015541554154015400000000000000000000000000888888880000000000000000000555555555555aaaaaaaa0a0a0a0aaaaaaaaa0000000155555555555555555555555541414140888888888888888888888080888880855555555555500005555555550500000
  | 1, 8 => 0xaaaaaaaaaaaaaaaaaaaaaaaaa0a0000141415555414155540000000000000002222222222222222222222a2a22222a2911100001111111111110000111111118888aaaa8888aaaa8888aaaa8888aaaa00001414000155540000141400015556aaaaaaa80002aaaaaaaaaaa8000000055555555555555550000555500005555
  | 1, 9 => 0xaa00aa00aa00aa00aa00aa00aa00aaaa141414141415555414141414141555540000000000000000000028280000282d454555554545555505050505050505022222222222222220000000022222223555555551111111155555554000000000000888888888888000088888888888d4545454444444445454545444444444
  | 1, 10 => 0xaaaaaaaa88888888a8a8a8a88888888955540000000000015555555555555556aaaaaaaa22222222aaaaaaaa2222aaad0505555000055555050555500005555000000000000aaaa0000aaaa0000aaaa444444444444444444444444444400002828000028280000282828282828282d5555454444444445555545444444444
  | 1, 11 => 0xaaaaaaaaa8a8a8a80000000000000000000014141414141400001414141414168282828000000002aaaaaaaaaaaaaaad55555555555505055555555000000000002000200220022000200020022002355555554444444455555555444440002aaaaaaa80002aaaaaaaaaaa80002aaa80005555000000000000555500000000
  | 1, 12 => 0x88888888a8a8a8a888888888a8a8a8a8141414141414141414141414000000028282020282820202828202028282020000050500000505000005555000055552222222222222222222222222020202151515151515151515151515151515152aaa8282aaaa80002aaa8282aaaa800005050000050500000505000005050000
  | 1, 13 => 0xaaaaaaaaa0a0a0a000004444000044440000444400004446aaaaaaaaaaaaaaaaaaaa8282aaa800044444444444444444444444444440000aaaaaaaaaaaaaaaaaaaa00000000000155555555555555555555111155551112828282828282828282800002828000055555555555555555454545454545454
  | 1, 14 => 0xaaaa000000000000aaaa000155555555414141415554000141400002aaaaaaa8000000000002aaa8000000055555555555555555555444444444444aaaaaaa0aaaaaa00aaaaaaa0aaaaaa0155555555555541415555555555540002aaaaaaaaaaa80002aaa80002aaa800050505050555550505050505055555050
  | 1, 15 => 0xa0a0a0a0a0a0a0a0a0a0a0a0aaaaaaab414141414141414101010101010101000000000000000002aaa80002aaa800001010101010101010101010101010101aaaaa0a0aaaa0000aaaaa0a0aaaa000155555555515111115555555551511112aaaaa2a2aaaaa2a2aaaaa2a2aaaaa2a05050505050505050505000005050000
  | 2, 0 => 0xaaaaaaaa000000000000000000015554000141400001555400014142aaaaaaaaaaa80002aaaaaaaa222000055555555000055550000555500005555aaaaaaaaaaaaaaaaaaaaa0a0a0a0a0a141415555414141414141555541414142aaaaaaaaaaaaaaa800000002aaa800055554444555544444444444444444444
  | 2, 1 => 0xaaaaa0a000000000aaaaa0a155555555555555540001555400000002aaa80002aaa8000222200002222000000005555000055550000444400004444aaaaaaaaaaaa8888aaaaaaaa88888888000000000000000044444444444444440000000000000000000088880000888d5555555000000005555555500005555
  | 2, 2 => 0xaaaaaaaaaaaa8888aaaa8888aaaa888911111111111111111111111101010100000000000000000282828282828282800000000505050500000000050505050aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a15554000151500001555400015150000222222222aaaa222222222222aaaa22255555555555555555555555554545454
  | 2, 3 => 0x222200000000000022220001555555555555555541414140000000002828282820202020282828282020202000055550000555500005555000000000000000000000000aaaaaaaa8888888955555555555555555555555555554142aaaaaaaaa2a2a2a2aaaaaaaa222222255555555555555550505050500000000
  | 2, 4 => 0xaaaaaaaa0000aaaa00000000000000000000000000000001555541415555414000000002aaaaaaa800000002222222255550000555555555555000055550000aaaaaaaaaaaaa0a0aaaaaaaaa0a0a0a0000000015555555400000001414141422222aaaa2222aaaa22222222222222254545454545454544444444444444444
  | 2, 5 => 0x888888888a8a8a8a888888888a8a8a8a040404044444444404040404444444462222aaaa2222aaa80000000000000005555000055555050555500005555505000000000aaaaaaaa00000000aaaa000111111111111111115555111155551110000000008080808000000000808080855555555000000005555555550505050
  | 2, 6 => 0xaaaaaaaaaaaaa0a0aaaaa0a0aaaaa0a155555555555555540000000000015554000000008888888800000000000000000000000545454540000000054545454a8a80000a8a80000a8a80000a8a8000155540001555400015555555555540002a2a22222a2a22222a2a22222a2a222255555555555554545555555555555454
  | 2, 7 => 0xaaaaa0a0a8a8a0a0aaaaa0a0a8a8a0a1555555555555555555555555555511100000000000000002aaaaaaaaaaa800055555555555555555555545455555454aaaaaaaaaaaaaaaa000000000a0a0a0b5555414155554140000000000000000222222222aaaaaaaa22222222222222250505555000000005050555500000000
  | 2, 8 => 0xaaaa0000aaaa0000aaaa0000888800015555555555555554141400001414000000000002aaaa222000000002aaaa2225555555500005050555555550000505088888888888888888888808088888080000000000000141400000000000014168282828282828282aaaa8282aaaa82855555555555555555050505050500000
  | 2, 9 => 0xaaaaaaaaaaaaaaaaaaaa0000a0a0000000000000000000015555111155551112aaaaaaaaa2a00002aaaaaaaaa2a000044444444444455554444444444445555aaaaaaaa00000000aaaaaaaaaaaa000155540001555400014140000141400002aaaa8282aaaa8282aaa80002aaa800055555050555540405555505055554040
  | 2, 10 => 0xaaaa0000aaaa0000aaaa0000aaaaaaab5555555555555554000000014141414282828282828282828282aaaa8282aaa80000000000000000000000005050505aaaa0000aaaa0a0aaaaa0000aaaa0a0b4141414141414141555555554141414282828282aaaaaaaa82828282828282855555555555555550000505000005050
  | 2, 11 => 0x15556222222222222222222222222aaaaaaad5550000555500005555505055555050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xb00c040840702c14124038381415401020280040182026004070180a124088081000403838200b4038380c0f4038380a0d401830100040382c140440182410004038180a0440180802004
  | 5, 0, 0 => 0x10068141814281c1c1d0e0a940e051382808a290d07438005100683a1c14281c0c270e811406020403800a1b1303834255010903a1400280c481d09801436200706846a16110801c215100683e1d00280c3c1d0e001436070d02832a03050602e005
  | 5, 0, 1 => 0x38781c1d0e285806081202940007070180a80a0e85c280051b078141d1aa8cc641a050d14661e190283aa2007084620050d81c1c300e28801c0506801406081782800a2e1303834255168283a14002858400e160ad40e0e0506054a290d02830005
  | 5, 0, 2 => 0x100f8340a00280c10241d801436071906876a200d0744604501808101d0028cc7a320d029436071e06838a070507454045018901401002878141d0a00142c03120ec3aa20070401600510008103a0028e4361a1c0014400e0303c00a03120746e005
  | 5, 0, 3 => 0x70ac4a40232858401a228754480a0c05000a1b07068881250d81c3443022838561c20001436200710800a0e180283a1250b0801c0a20a81c3c0a0e81142c03010903aa240e870280050d81c600a022838582b200014363f1906814a16100ac14045
  | 5, 0, 4 => 0xd81c1c1a21a8ac14042000142c03050742ea2001020080050001c1c0b0520384e0a0c04942c03168283aa0e0d028981250712c340a0928384e1d0e0494721b2486800a4a148683a0050d924344800281c1c0602829436331906838a200d0288e285
  | 5, 0, 5 => 0x1003814150028981c1a128d1436070704060a1a2287480005138283a040928cca2320d075436071e06814a2210038a000501824481d002838144120001440080704c00a070709c3a0d50d8c8340a27a858061e0507541c1a2706000a1b2686814125
  | 5, 0, 6 => 0x14868ac1d00281c1c4b0d07142c031202830a331912c340a501878761d0028880e0e108014344e0e81000a2007068aa005100681454142858721b2486942c031207438a1b0383834535018ec3a17002858521a0507540e0e138281ea0e290283a125
  | 5, 0, 7 => 0xd81c9a1a0e281c1c0602875472072c0683aa07180283a0450d8981c1a2da8800c05020014360719068b4a0e0289c1412514868761d00280c10240e0014721b2c06800a1b198c8340a5070184e1d09288840210200146c59138283aa1b0396034575
  | 5, 0, 8 => 0x389c1418022858480a0e8514400e0d028bea03060903a0050b0800408072838341d0e17940e1a0513008a0725868140452e8cc641a05281c4e1d0e0114402c1581000a1b03838145c50d8803445002800060204001036070d11008a1a0507450405
  | 5, 0, 9 => 0x120ec3a140028d8480a0e985422021207400a0812028280050d89834250228e4921a1a001448560e85000a030109030005100384a41232838141d15049440020700400a16070ac144050706814182f28801c1c2080143660070684aa0e0d07446405
  | 5, 0, 10 => 0x100288204002880160a02001406242b07400a16070689c1d5130801c2b12a80c3a1c0b8014360e0d094c6a1b19868146250f038141d09281c1c0613861406020402800a1b10068142850d0283a042f281ca40a0e81140e0e0289c38a1b070c014125
  | 6, 0, 0 => 0x6cda0e0d02800c000b080d80e0d0618003c0d0283a400030000003120ec3a005001ac406a0d16800c000d838340a278018001b19880641a053000362018028080060006c0e320706838c0001890640a0e8018001a348740868003000363319038340a60006c400e0d19c00c000b08034660e9958006410068140400300036200d028c4356
  | 6, 0, 1 => 0x801c1a0e9d000c001003834540e001800000d81c9a1a052800401a12874087360006c401a2181000c000d81c341c0200180072070683a68003000400e0d1c4380060006c661a0501000c0003880641a1d8758001b1003834700030004008178381400600080641a051bc6ac001006814041a001800200f0283a04003000401a051b808006
  | 6, 0, 2 => 0x58400e0d07068c000388034430e81185c2019038340a00386c0e0e3b86814007000801c060282800c003581cd41a050018001b10038345b233000721b0706876006000003626070684aa000d880641a051d980016320801c1a0e30002c490d15c3a4060005840081203814c00018801c2b050018001b0d028ea0400300034250e81080466
  | 6, 0, 3 => 0x6c400e0d1f000c000d8c8340a200d5800200d028f6043d3000360707068880a600080341d0e1886ac001003834560c0018000007068141d2f28005c07070684a0a600080480e0500400c000186cb21a0500180020070681479003000362007068f00060006c40320d028c2c0014868141d0a001800000389c141d022800d603120283a006
  | 6, 0, 4 => 0x16034570e90000c00100c9021a0507580020248683a4800300000200702c140050000006021207400a000b080d81a0e8118002015894140400300036800d028080060006c0e0e0d070fec001906814403f0d580033100c8341d0e30002c0e0d0603840600058361a0501080c0000080560a02001400201e86814040030000e1a051f43a046
  | 6, 0, 5 => 0x6c0e0e0d0290ec00018a4340a0e801800161006814470230004002040383a0060008034860c01000c0019880641a050618001b038c8340a023000400e128288200600058360e0d02824c000b0810a0e0d071800200d1983a84003000401a05060c435600080b21a05074c4c000d8801c1a418018008210038340a0030002c1a05010807e6
  | 6, 0, 6 => 0x5836800706838c000b0801c1a051bd8001a33074ca40003001161b070691c0060006c660e0d02800c00100681471020018001603838340a1a30001c1a0e870248d6000581c1a0523080c004586c1c1a1d8018001b10038343700300036200706914006000981c1a1287480c001003834890e80180000100688a1d002800360707220340a6
  | 6, 0, 7 => 0xd281a0e8dc00c00100683a9302001800200709c3a0d0030002c64100681404600080340a0e98924c00101a8340a488018000e0d1683a40003001200e0d028680060005836200706876c00070688e1c200018001610008480e0eb000401a050751e0460006c0e0e0d070f4c000d8801c1a21801800200d10c3004003000401a0515008006
  | 6, 0, 8 => 0xc5c0e0d02800c000b00d281a1d875800161006814041a30000e0e0d0283a5e60006c403c0d02800c000b0683a1c02101800201906814341ab000401e190283a356000580624070283ac00190683a1c200d5800160d8801c1a4b30000007070184e1d500038340a0c0491ac000d81c1c1a2d0018000e0d0292a40003000401a2b07408006
  | 6, 0, 9 => 0x6c401a128108cc00190681418200d5800200709c140f00300064590d0283a4060001c640e2586814c0007268340a0e8498001b10068149900300040320d0283a4f60000c4c0e0d0943ac000d8801c1a4c001800390706814340030002c200706814976000981c1a050d000c000d8801c101800180000038380a27052800363319068141d6
  | 6, 0, 10 => 0x5840850d02808c1b03838b21a12829c001b100383453003000362007028a0006000801c1a0527c00c000b080d80e0d0758008b070689c1d0030013c0e0d0753a0060006c0e322c86814c000b06c40490d15d8000e0d0708034003000401a4e074080060006c401a2d01000c000b0681418021018001b10038349b0030000003050742e005
  | 6, 0, 11 => 0x58400e050742ec001003834181b801800200d074b604233000340a0e810248d6000801ca25082800c00070684a8e0e901800320d0283a40493000069a0d07438006000807a320d0286ac0001820480e05001800200d2801404003000068b0d924340060022c3607070684ac001b00c480a0e801800261003834254630002c2016838141d6
  | 6, 0, 12 => 0x6c0e4d0706814c000b03834690e9a18000e0d0283a123d30014c200d0294a0060006c40580d15c00c000d0288e04200018000301090141d003001281a0e87028006000587220248683ac0010038961a0e0018001b0386814043d3000400e0d028a8006000801c0a0c29000c000b06d001a050118001b038383425473000401a0528c08006
  | 6, 0, 13 => 0x5836070706838c000d898400e0d0958001601890141d0030002c200d028e20460006c0e0e1082800c00100c8340a2a0d58000014868141d002801281a050602800600058400e0d02868c000b0803c0e050758006b0d81c641a0530001c1a051bc8000600080340a5401000c00538801c1a4b1e98000010068141d142800400e0d1583a006
  | 6, 0, 14 => 0x3834250e90156c00000e436490d00140003120283a14003000440707069540060000006240e87000a000d880641a2d001800070709c141d023000400e0d19c3a0060006c340a5481000c000d8383496200018001b10068cc650030000007070283a2a500080a21a0e81000c000b080340a2a011800071016034570eb0000e20070ac14006
  | 6, 0, 15 => 0x6c40320d0706ac000d8809a1a0e001800070712c340a003000401a0511cc43560001c1c06138283ac00039241c2705075800030d9dc340a003000400e030143a0060000c480a3d87400c000d81c1c1a051fd8003910160341d003000401a4307408006000681404200d000c00100c0141d020018005d038c81c1a053000441b0383834256
  | 6, 1, 0 => 0x6c921a2b90000c00000801c1a0e88d40003010901c1d0030001c1a05048680060005840850706814c0010068861d0200180000018901418002800400a0ea9008006000cc40320d0288ec001b164340a0ea35800160d880341c02300036ad070681400600080341d1b81000c000d880420a020018002007069581c00300036200d11008006
  | 6, 1, 1 => 0x6c400e0d2c400c000b08034570e8e1800000b0801c2b052800921a2b900fc0060006c0e580706814c000b080480e0e87180016100f41c1a053000362019164340a60006c400e0d2c000c005780c480a0e8018001b03ab8641a053000362007028b800600088401a5501000c000b080343b0e8118002610038341d2db0006c1e070283a006
  | 6, 1, 2 => 0x2d0360e0d02800c0010038343b1a001800200d0289804003000ba2007068380060001c1c9a0d07438c0039068141d0a0018002e10038341c003000404b0d02808006000801c1a052cc00c000b1ac406a0d0298001b03838340a5930006c9a0d0283a356000cc649a0d0283ac000006c0e0e180294001b070684a0a09300040270e87008006
  | 6, 1, 3 => 0x6c400e0d0951cc005c06c1c1a050018001b100c8340a493000366007068140060008034b70e01000c000d81c1c1a1295d80039248683a40003000da0e0d028680060001c1c59138283ac0003ad81c2705075800160dad41c1a05300040270506008006000801c1a4b0d000c000b080480e0506180007070684a0a1a30005c20070684a466
  | 6, 1, 4 => 0x5840493b8683ac00018bc480a0e801800390d8383425003000400e0d075060060000c10240507400c00190681447200d58001610038340a2a3000400e0d07438bc60005836070d02808c000daec1c1a0e001800ba038384e0a0eb0004c20070684a186000801c1a052e400c004d068141d0a0018001610038340a38b0001c1a1d86080006
  | 6, 1, 5 => 0x801c1a0506178c00458801c2b128018001610068141d6130002c20571a8340a600059161a3487408c000db04340a02001800161003834560eb0017420070ac1400600080921a2b8d000c00038683a1c022358000e0d1f43a680030001c1a051b8800060008010240707000c000d0283ac0202fd80020512f81404003000400e0d0297a7a6
  | 6, 1, 6 => 0x80340a61a9400c000d898340a020018008b198c8340a0eb0002c8b39038341d60008004241d07400c001c81c1c1a128758005d03838340a0030002c200d0603804600080a2320d0746ac0001838141d0b80180020070683a3700300036070706814626000801c1a4507400c001701c1c1a050018000e0d0943a4039b0004032070ac14006
  | 6, 1, 7 => 0x80340a6201000c0001878640a0e80180000120283a14002800361a0e010800060006c400e0d09556c000b00d281a0e871800160d8801c1a2d30003626070684a1d60005840240507408c000008004080700140003120283a0030b00034560e810800060008034970e01000c0003868141802235800490d15c3040003000721b0d02808006
  | 6, 1, 8 => 0x1c2b0510000a000d838340a31801800c70d838340a0030002c200d02918046000801c061386000c001308034250e8118001a0e010807e003000401a1287408c6600068761d0210000c002e880340a0200180020290283a040030000e9a0d0283a046000801c1a0531400c0010160ee1a0e80180020070144e1c0030005c200d02808006
  | 6, 1, 9 => 0x38348c0e10000c0010068141d5e011800200d0292a04003000400e0d0283a286000cc1c1a050d000c00100c8961a050d58002019068141d143000360707068145b600058401a6402808c0010068761d310018000e158941440003000921a1d874800060005806940d02830c00100681454310d58001b07068381200300034570e8e080006
  | 6, 1, 10 => 0x6c0e320d028aec00018904a0a0e8018001b48038340a003000000e138283a125000383425461008cc0010020480a020018000e0d0283a5e0930002c200706814c960006c401a0506400c00070a4340a0e80180016070681447203000400e0d0943a636000cc401a05074c4c0010038346f0e001800000d8cc641a0528000e0e0d07068006
  | 6, 1, 11 => 0x8034cc0e81000c0010008480e0c001800493b8683a40003000401a0e0106800600038340a3e87424c00538801c1a0e1e9800390d880921a0030002c200706814cb60029c0e0e138283ac001c86c920e0d0018003c0d07438400030001c1a05150800060006d940e0d07000c000d81c1c1a128718001b60838340a0030000eae0709c141d6
  | 6, 1, 12 => 0x80341d6881000c000b081a00e0d029800200733c141d0030001c1a0eb3880006000800c270e81000c000b080340a021f9800200d15c3acd0030001c1a2b07480006000e4360e0d02800c000d8981c1a050018001b0706814480030002c2028838341d60006c0e1a050117ec00101601c2b05001800070d0283a043d3000721b1906814006
  | 6, 1, 13 => 0x58400e0d0746ec000b06c400e108298002007074382a003000720719068141d6000c8343b0e90000c00100144e0a020018001b19038340a093000000e0d1383a0050022c400e1582800c0045868fa1d020018001a0c0700840003000061b038c8340a60006c401a053017ec0010068141d3118580016019c8340a0eb0002c0e0d02880346
  | 6, 1, 14 => 0x58069a0d0283ac000b088400e0d2a98000e0d094807e2330001c1a4b074800060001c640e0d02868c0003878640e050758001b0d0280812003000360e0d16880006000cc641a0507480c000d81c1c1a1d8018001610038141d5230000e0e0289c141d60006c1c1a129008cc000d0283a62200d58001b10038342539b00036070706814736
  | 6, 1, 15 => 0x58400e2586814c002e880641a050d58001610069a80a0eb0000e0e138283a12600068861d0210000c00100383a1c0b801800070d0280834003000340a46010800060006d760e0d02800c00100683a1c698018002007028302a0030004002040381400600080340a5b81000c000d8fc1c1a050018001b038383496003000400e0d029a4006
  | 6, 2, 0 => 0x6d941a0501000c000d81c921a2b8018001b10038601c00300036200d15c7000600080340a0c34c00c000d81c3425050118000e0d074b640233000c820070683800600354400e0d02800c000d880343b0200180020010903a040030002c940d0283a146000d80e0e138283ac0010068146f02001800200d1103a0400300000221003842005
  | 6, 2, 1 => 0x6c660e0d07000c0010068e21c02001800166c868141d6c3000400e0d07068006000803c0e0e87000c0010069ae0a02001800d610068141d023000722024868300060029c401a05010f4c0019068141d2018580020070683ab10030000020070180a0050006c40490d0ec00c000d81c1c1a051d98001b100692c04003000400e050602e006
  | 6, 2, 2 => 0x6c0e0e0d1f000c0010038345a1a00180020120383a130030002c20072897c0a60006db80e0d02800c0007068f81d20001800000b00c480a0ea800400e0d09468466000801cbe0536c00c000d81c1c1a051858000e0d1a43068003000001b038383444500080340a4b81000c00038f4640e0d0298001b03838340a5fb001b4200706814006
  | 6, 2, 3 => 0x6c40493b86800c000001c1c270e87140024070283a140030015a0e0d028680060006c403c0d07000c00070684a18201198003903924341d0030002c205f0283a046000e4401a0e8e000c006e880340a0e81180020050745404003000069a0d0ec3a00600038344e0e9a000c00038801c2b12829800360d964340a003001281a2b07428006
  | 6, 2, 4 => 0x22cba0e0d02800c1b03b28640e0d029c00390d924341d003000362007068ac006000000e0e0d02898a001003834aa18801800940d0ec3a140030002c20070683ade60006c1c1a05048f4c0010038582b12801800161003834970e30002c390d838340a60006c1c1a0504800c0010068141d14189800364a068141d30b00000070712c340a5
  | 6, 2, 5 => 0x1c403c0d07438c000d8801c1a12b7d80020708683ae000300036070706814df6000585c200706814c000001c1c27050614001640038340a1a30001c1a2187480006002e8360e0d23800c0003838340a1a001800200507408170030002c1b070683840600000400e1587000a00100f41c1a0e0018001b1003834ce0030001c1a0e8dc80006
  | 6, 2, 6 => 0x401a0e871c800600000400e158948ca0001a5034560e801800160706838403f300000030409014005000581c1a1d87480c000b174400e0d0298001b100c8343b003000400e0d029c6006001ac406a0d07000c000da001c1a0e0018001b0383834e212b000400e0d028de006
  | 7, 0, 0 => 0x3834e80507480007000003620070692c0060006c0e0e0d0291c00700038340a7387480007000003607070684a0a60006c40ae0d0280800700058360710038340a70036440320d0283a00700058340a0e81080007000801c1a0e871cc00700080640e0d028fc0070006c400e0d029ca00700038340a4707480007000d8400e0d0ec3a00700038340a0e100fc0070006c400e0d19814007
  | 7, 0, 1 => 0x401a0501068006000d8400e0d029d800700068141d0210028007000014e2007068147a600000341d0e0108000600081d61a050740800700081d41a05074080070029c36200d0280800700080b00e0d3a43a00700298362007068140070006c400e0d028009270000c64940d0283a0070000c40580d0283a0070006c401a05010007a7000000624070283a006038801c590d094141d8
  | 7, 0, 2 => 0x6c403207068143570006c404d0706814007000815c0e0d2183a007003bc400e0d0283a0070022c400e0d0603800700038340a0ebb8800070000c401a0e871c00070000c401a1d874080070022c36200d0280800700081da0e0d0283a00700058368007068141d70006c400e0d070680070000d1620248683a0070000006940d0ec3a006000801c1a12874d00070022c0e20070684a1d7
  | 7, 0, 3 => 0xc40490d0ec3a007001ac3620190681400700038340a6187480007000803466128740800700058401a0507438047003c8400e0d0283a0070022c400e0d074b60070005836200706814047000815cf10d0283a0070003834f0050748000700038340a0e98880007000595e2007068141d70006814570e8108000700068147b0e81080007000801c1a050746200703880640e0d094141d8
  | 7, 0, 4 => 0x58400e0d0283ae0700080b00e0d15c3a007000d81c1a050748000700080341d0e010007f700000362024868ae006001ac362007068140070006c400e350683800700000340a0c0108000600080b00e0d0291800700058401a050740865700038340a0e900240070005840800d0283a0470001c4032070681447700080b0320d15c3a0070001c400e0d0951c1d700058062019068141d7
  | 7, 0, 5 => 0x400e05074540060006c1c1a12828800070006c0e0e0d0282400700080340a0e811ea00700058362024838340a700038ee1a0507480007000583620070683800700059b2200d0283a047000801c1a2b0742800700081e80e0d0283a00700080340a2b874c400700081e60e5f0283a007000e4362007068140070006c401a05010003570006c4c20070681400700058362007069c40a7
  | 7, 0, 6 => 0x801c1a0507068007000883620070684a007000883607070681400700038340a0e90000ab70022c660e0d0283a007000801c270507408007003e41c1a0507480007002e8400e0d0743800700080d80e0d0943a007000002c20072f8141d6000801c1a05075f000700080340a0e810d000700080641a05075ee007000881c1a0507480007000d836070706814007000801cf60d0283a007
  | 7, 0, 7 => 0x2e8400e0d0943a4670006c400e0d028007f7000801c1a050757a0070000c340a0e8108000700058400e7e8683a1c7000d8400e0d0283a6170006c400e0d029f80070000c40fb0d0ec3a007003e8400e0d0283a007001ac06940d0283a00700174403207068140070022c400e0d02918007000801c1a0e871b00070000040850d028080060001c640e4d068141d700038342505100fc007
  | 7, 0, 8 => 0x2e8400e0d0283000700000400e050742e0060000c921a0507480007000801c1a05076020070001c1c1a128283a4070006c401a0530c0800700000401a05075a6006000d8400e0d1f03a007000580e20070683a1c70006c400e0d02a00007000801c1a7f8283a007000801c06138283a0070006c400e0d1ec3800700080920e138283a007000801c1a1d874280070006c400e0d029fc007
  | 7, 0, 9 => 0x58400e7e8681418700414400e0d0283a007000801c1a052dc0800700000401a0507608006000007220248683a006002bc40770d0283a00700058401a05075800470022c400e0d0943000700082060e75868141d70000c401a05074c400700080340a548740800700038340a0c0708000700080350205074080070006c0e0e0d0286800700080640e0d11c3800700089160e0d1a43a007
  | 7, 0, 10 => 0x580e2007068141870000c40770d0283a0070006c4058070681400700058401a128283a04700038340a7487480007000595c0e0d0283a4070000c400e0d1583a00700038341d0e100010770006c40ae190681400700000400e0d0ec300060022c401a0e8700800700080340a0e8120c00700038340a0e96c800070008836200d02808007000583620070683a1c70006c0eca0706814007
  | 7, 0, 11 => 0x1a2c0e0e0d0283a0080006c400e0d071c00070000c3620070683800700420400e0d0283a007002bc400e0d0ec3a0070022c362024838340070006c400e0d0296400700058400e0d07438047000003620070c0140060006c0e0e350681400700080920e0d0296e007000001c1a34874d00060000040320d0288e3560006c0e0e0d029540070000c400e0d0759c0070022c401a0e810ca007
  | 7, 0, 12 => 0x58400e0d0283a9d700000400e0d0286800600059160e0d0283a40700080340a0e812180070000c40320d0ec3a0070042c400e0d0283a00700038340a0e9002800700080340a0ec2808007001ac400e0d07438007000801c9a0d07438007000801c1a050761200700000400e0d028dc0060001c1c1a05074088d7001241c1a2b874800070029c3620070681400700000401a0507580bf6
  | 7, 0, 13 => 0x801c1a1282868007000003607070683800600038340a0e9021e0070003834250e8708000700038340a0c1000107700038341d0e101ee00700080340a0e8121c007000c8340a2b874800070022c401a0506008007000584049070683a1c70006c400e0d02a1a007000003633070681400600000401a051c408006000801c1a050758062700080921a2b874800070006c401a0501068007
  | 7, 0, 14 => 0x58401a054543a047000800424070283a00700038340a0c10228007000816c0e138283a007000002c207d868141d60006c400e0d44c1400700058400e0d028300470001c405807068141d70001c920e0d0283a8d7000001c1a12874804660006c400e890681400700038340a888748000700058362019038340a70001c40ae19068141d700080640e5f0283a0070044036200706814007
  | 7, 0, 15 => 0x40490d15c30006000822e0e0d0296e00700080340a0e811080070000c400e0d029d80070006c406a0d0280800700080920e0d074d00070006c400e0d028760070001c400e0d029641d70006c401a052a808007001ac400e0d1683a0070006c400e0d094ae0070006c0e0e0d028ae0070006c0e0e0d028f6007000801c1a128283a1270022c400e0d02a2c007000801c1a330943a007
  | 7, 1, 0 => 0x2e8401a0507408007000801c1a05074d00070006c400e0d3a0140070006c400e0d0292c00700464400e0d0283a007000383425050608000700038340a0c101ee007000584049070681418700059b22007068141d700081d4320d0283a3570005836200d02808007000801c1a0e87230007000e4400e0d0283000700098400e0d028300070006c400e0d0291c00700068141d0210000bf7
  | 7, 1, 1 => 0x801c1a0c0708000700080641a05074080070005840b507068141d70000c641a05074800070022c401a12874080070000036200d0700800600068141d0e010800070000000070709c141d50006c1c1a050108000700058360707068141d7002bc40490d15c3a00700468400e0d0283a0070001c400e0d0288e007002bc1c1a050748000700081e885070681400700058060e4a068141d7
  | 7, 1, 2 => 0x401a1d87408006000810a0e0d0941400700038340a02100fc007000801c880d0283a0070000c40490d15c3a0070006c1c1a710288000700038340a0eb80800070001c400e0d094ae1d70006c400e0d029dc0070005840fd0d0283a047000584024070283a00700068141d021948000700080341d0e010008d700059de2007068141d70001c400e0d094148c70005a362007068141d7
  | 7, 1, 3 => 0xc81c1a05074810770000c360707068140070006c400e0d028c4007000580e200d0283a047002ec400e0d0743800700080b00e0d074380070003834250e9022800700038340a0e90000737002e0400e0d0283a007000801ca25f0283a00700001160e0d1a4300060006c920e0d028800070006c401a0515c080070006c401a051ec08007000815c320d0743800700364340a0e81080007
  | 7, 1, 4 => 0x58400e0d0283a3870000c40320d0283a617000e4400e0d0943a007000e40e0e0d0283a007001241c1a05100fc0070006c400e0d0282400700000400e0d02a3c1860006c400e0d0723a00700080641a0511c0800700080340a0e8123800700058d61b10038340a700000401a2b87470006000002c1b07068144060006c400e0d029860070000040240707438006000581c1a0507480127
  | 7, 1, 5 => 0x2c0e0d028807e60001c1c590d0283a8d70006c400e3b8681400700080480e051ec3a0070000040f10d0743800600080340a0c010008d700058400e0d0283ac070029c400e0d0743800700080b00e0d0943a467000801c1a050d23e007000d836200706814007000002c2036038341d600000400e158941400600000d6203506814006002bd160e0d1a43a0070006c40320d0283a357
  | 7, 1, 6 => 0x1c1c1a0e87080007000801c1a05075cc007000e4360e0d0283a00700080b00e0d0283000700000400e0d230380060006c4c0e0d0283a00700080340a9087408007000cc1c1a050748000700304401a050740800700058400e0d0283af77000801c1a050760c00700080640e0d028de00700068141d0210001077000883620070681400700038340a90074800070005836200d0283a047
  | 7, 1, 7 => 0x22c40490706830007000d806940d0283a00700068141d021022800700000400e0d218300060001c400e0d0283a62700038340a0e9024400700000360719038340a600081f6320d0283a0070006c400e0d02800ab70000040240702830006002e80e0e0d0283a8d70001c400e0d028680070000c400e0d1f03a007000584032070683a1c7000801c1a4b874380070006c40f90706814007
  | 7, 1, 8 => 0x98401a05074080070006c1c1a0e8708000700058401a710283a04700038341d0e100d000700080340a0e81000c67004901c1a0507480007001ac401a05074080070000040f10d0283000600081341a050740800700068141d600108000700000400e0d095184660000c400e0d060380070000c36200d02808007000801c1a0507578007000002c2007068144760048c400e0d0283a007
  | 7, 1, 9 => 0x584032070681418700058412607068141d70001c1c1a050608000700000400e0d028a80060000c3620248681400700038340a0e9024a0070000036070d028080060006c0e20070684a0a7000684a0a0e810800070000c401a05075c00070006c401a050114a00700068141d02101ee0070005840490d0283a047000822e0e0d0283a00700058401a0e87008007000e4401a0507408007
  | 7, 1, 10 => 0x80340a0e810007f70006c400e0d029d200700058362057038340a70006c400e0d028b600700000400e0d075260060008064590d0283a007000002c6410038340a600080341d0e010800070005a502007068141d70000040493b8683a00600124340a0e901ee00700080340a0e81001277000801c1a050106800700038341d0e0108000700000400e0d0283a8f600000403c0d07438006
  | 7, 1, 11 => 0x80340a5b8740800700000401a050758400600080920e0d028680070000040ae35068140060022c400e0d074700070000c400e0d0746e007001241c1a0e8708000700058412a07068141d700080347b0e8700800700058401a050600800700001161a348740800600000400e0d1583a006000801c1a710286800700038340a0e90000bf7000801c1a050d2520070003834e20e87080007
  | 7, 1, 12 => 0x801c1a0e8702400700038340a0c01080007000002c200706814346002e8400e0d0283a00700000401a054783a046000002c0e0d0743840600058400e75868141d70005840ea07068141d7000594e1b10038340a7000801c1a05074c60070006c640e0d028800070000c400e0d029180070031c400e0d0283a007000801c1a0e870c400700038340a0e9025600700038340a0e90000617
  | 7, 1, 13 => 0x581c1a051ec3a407000815c0e138283a007000801c1a05075220070006c40320d028ae00700038340a0e994800070000040320d0ec3a006000c81c1a05100fc007000d8400e0d0743800700058062007068761d700080340a0c0108000700059161b10038340a70006c400e0d02828007004b01c1a050748000700000401a0c070080060006c404907068ae00700080d832070683a007
  | 7, 1, 14 => 0x80b01a0507408007000003620070684a46600000400e0d070fc006001241c1a0506080007000801024070283a007003641c1a050748000700000401a05074c435600088400e0d07438007003641c1a05074280070001c400e0d0283a5b700080340a0e810012d70005806940d0283a0070006c400e0d094380070006c0e0e0d0283800700000400e758683a1c6000581c1a0515c3a407
  | 7, 1, 15 => 0x801c1a05060240070022c40490d074080070000d281a05074280070001c640e0d0283a40700080340a59074080070000006940d07438006000801c1a050763800700000401a430740800600000362007068b400600000662019068141d6000002c0e0d02830406000801ceb0d028f61d70000040240507408006000805e24070283a007000801c1a05060c400700000400e0d02a5c006
  | 7, 2, 0 => 0x1241c1a0e90228007000801c1a05075a60070000d281a051ec3a007000801c1a0e8706800700000400e758681418600058400e0d0283a68700081c20e0d0743800700038353105074800070029c401a0507408007000d8400e0d02830007000801c1a0c0713a007004c0362007068140070006c401a0501000bf70000c401a0e87008007000801c1a054bc3a00700080340a0e810007a7
  | 7, 2, 1 => 0x1ac360e0d0288000700038340a0e902680070006c401a05070080070005840320d0283a047000002c2042838340a60001c340a0e8108000700000401a2187408006002bc3620070681400700058401a0507408d870000c40490d07438007000383533050748000700000401a0523008006000815c0e0d0296e0070001c400e0d0943a1c70001c40320d028ae1d70005a642007068141d7
  | 7, 2, 2 => 0x826e0e0d2183a0070006c400e0d029c0007000801c1a050766c0070000c401a05060080070008034252b87408007001ac40320d0283a00700038340a0e8e08000700058401a330283a0470006c401a05010ca0070000006940d028300060003834e212874800070006c400e0d028013570008034250523008007000e44049070683a00700058060e0d0283a4070000c36201906814007
  | 7, 2, 3 => 0x826ef10d0283a0070006c1c1a051000046700000400e0d074b6466000001c1a05074248d600038340a9c87480007000801c1a05074900070006c400e0d028007370006c340a0e810800070001c401a0507408bf70005840ae070683a1c7000c8340a0e901ee0070006db2200d02808007000803538050740800700038340a0eb008000700000401a6402808006000e440320d0283a007
  | 7, 2, 4 => 0x801c770d0943a00700080640e0d02868007000803c32070283a00700000360707068147a6000c81c1a0e870800070008034e8050740800700038340a0e900013a70000c40490d02830007000002c1b40038340a600081da0e0d02a3c1d700058400e4a0683a1c70001d5c0e0d0283a8d70001c400e0d09414187002bc06940d0283a00700000400e0d02946006000801c05138283a007
  | 7, 2, 5 => 0x6c400e0d02a400070006c1c1a0507424007000801c1a051c408007000801c1a0e8706e00700000400e0d029920060029c0e0e0d0283a8d70000c0e2019068141d7000591620070683a1c7000801c1a0e8702800700088400e0d0943a007000001c1a0511c8000600058441b10038340a7000801ca15f0283a00700038340a201f8004670006c0e0e0d0941400700058406c07068141d7
  | 7, 2, 6 => 0x801c1a12874804670005840fb07068141d700058400e4a0681418700080340a0e810c400700082066c070683a00700000641a050748035600080649a0d0283a35700082780e0d0283a00700124340a0e810800070006c0e2007068380070029c3620070692c007000801c1a050767600700038340a0e9020200700069c40a0e810800070006c6620070681400700080640e0d0283a127
  | 7, 2, 7 => 0x80341d0e01000bf7000d8401a0507408007000801c1a050602800700080341d0e2740800700038340a8a874800070006c413f070681400700058362007068143470001c1c1a05074680070006c401a0530008007004f83620070681400700080340a0e810240070001c400e0d0ec3a007000002c1a050740840600082060e0d0283a007000c81c1a0506080007004f4400e0d0283a007
  | 7, 2, 8 => 0x1c400e0d029d80070006c400e0d028007670005840ae7e868141d700000400e0d09430466000810a3207068140070006c400e0d0ec3a00700000401a05010fc006000801c1a0ea75c000700088401a05074080070000c401a05075800070001c400e0d2583a0070006c401a12828080070000040eb0d0283a0460006d5c0e0d028800070000c401a05074700070005916200706814187
  | 7, 2, 9 => 0x6c400e0d2583a00700058400e2c868141d703880640e0d0291c1d8001ac400e0d02868007018801c1a055003a008000001c1a0510068006000583620071a8340a70000c40320d074380070006c0e0e0d094141d7003a81c1a05074800070029c360e0d028800070005836200706814aa70006c400e0d07008007000801c1a050759a007002bc400e0d0743800700080b00e0d0283a007
  | 7, 2, 10 => 0x3620070841400600080b00e0d0288e007000003620070688800600080340a0e8106800700039fa1a05074800070006c40490706838007000807a320706814007000801c1a2b0283a0070006c400e0d02800bf70006c400e0d3883800700080340a0c01000bf700080640e0d02a860070000c1c1a1d8748000700080480e128283a007000801c1a050768400700058414107068141d7
  | 7, 2, 11 => 0x1ac400e35068140070001c40490d15c3a00700000400e050754800600058400e0d0283ad8700440400e0d0283a007002bc400e0d028300070000c400e0d0943a467000591620070684a1d7000002c1b10038341c6000581c1a05074384070001c401a128283a047000801c1a050d00046700510401a050740800700059742007068141d70006c400e0d0280061700000400e0d0746e006
  | 7, 2, 12 => 0x38340a0e9028a007000583620070681457700058362007068147b7000004420070695400600058400e0d198141d7000002c2007068761d60006c400e0d028ca007000d80e0e0d0283a8d70006c1c1a05100003570000c400e0d1683a00700081e20e0d0743800700038341d0e100007f700080b0320d0283a3570000c40320d028300070001c1c1a05074248d700058401a051a43a047
  | 7, 2, 13 => 0x5840940d0283a04700000400e5f0283000600000400e138743800600278400e0d07438007000584032070681447700038340a201f80035700038340a0c100004670006c40490d15c3a007000801c1a0e8728c00700038340a0e900d0007000cc400e0d074380070000d281a05074006170022c400e0d0288e0070006db22007068140070005840ae0d0283a04700080340a0e96c08007
  | 7, 2, 14 => 0x80641a05075dc00700000400e0d028980060006c400e0d0286200700080340a0e810280070006c400e0d4c41400700068cc0a0e8108000700081e20e0d0283000700001281a05074280060022c40320d0283a35700000400e25868140060006c0e2019038340a7000c8340a0e8108000700000401a6a0283a00600080348605074080070006c400e0d028b400700058407207068141d7
  | 7, 2, 15 => 0x1c400e0d060380070000c40fd0d0283a0070006c0e200d028080070006c400e0d4cc140070008034430507408007000815c0e0d02868007000cc400e0d028300070008034250e87008007002b81c1a0e870800070006c0e0e0d02808007000d840590d0283a00700080640e0d028a80070005916200706a2a1d70001c400e0d1f03a0070000d161b07068140070005916200d0283a047
  | 7, 3, 0 => 0x58400e4d068141d70029c400e0d028680070006c400e0d028700070006c400e0d3884a007000801c1a12875c00070006c0e0e0d3881400700058061b10038340a7000801c1a05074c40070006c400e0d02800df700000400e138283000600080921a050742800700080641a0530c3a00700000401a1287408466000581c1a05074811470022c1c1a34874d000700080780e0d07438007
  | 7, 3, 1 => 0x22c400e0d0286800700001b21a05075b0006000d8400e0d0283a00700081e80e75868141d7000581c1a0507480f770022c1c1a0e870800070008064770d0283a00700088360e0d0288000700058722007068141d70006c400e0d02980007000801c1a0507424007000801c1a0e8723a00700000400e0d2dc38006000002c2024868ae1d600058d62007068141d70006c0e490706814007
  | 7, 3, 2 => 0x2e8400e0d2383a0070006c400e0d0297a00700058400e0d07438407000801ceb0d094141d7000000003120283a005002bc401a0507408007003e8362007068140070022c400e0d0943a7370006c403207068380070006c400e0d028013a7000801c1a0511cc40070006c400ea3868140070008034250506008007002e8400e0d0283a737000002c1b03838340a6000581c1a128283a407
  | 7, 3, 3 => 0x801c1a05074c43570006c401a71028080070022c1c1a05060800070000c401a05074080070001c400e0d02918007000002c8b07068d21d6000801c1a050d00035700038341d0e1000035700081000e0d0743800700080641a05074c43570001c400e0d3884a1d7000000e0e0d074388d600080640e0d0ec3a00700038340a0ec2880007000d8400e0d0288e00700000400e512f814006
  | 7, 3, 4 => 0x40be05074080060006c660e0d0283a00700080340a388740800700080340a0e8114a007005241c1a050748000700068141d0210000467000d840320d0283a35700058401a0530c3a0470000036201906814356000003620268681400600080340a0e810007370005a7a2007068141d70006c414807068140070000d281a128283a0070006c40490d0280800700058401a0507408627
  | 7, 3, 5 => 0x81e21a050740800700000362607068140060006c400e0d02a2a007000d81c9a0d0283a007000801c1a050749e0070000040fb0d0283000600058400e0d028304070001c4032070683a1c70006c0e0e0d0743800700080640e0d029d8007000581c1a054543a407000002c2007068301c6000801c1a430740800700080b00e0d02a86007000002c1b1006814046000cc403207068141d7
  | 7, 3, 6 => 0x801c1a2187408007000002c2012038141d60006c0e0e2c8681400700058406c070683a007000cc401a050740800700058405807068141d700080920e0d2183a0070005840ae19068141d700058360e0d0288000700000400e0d075bc0060000040580d15c3a00600038340a0c1000035700038b21a050748000700000400e0d25c38006000000e0e0d028308d600000721b0706814006
  | 7, 3, 7 => 0x58400e0d07438e070052c400e0d0283a007000580620070683a1c70022c1c1a128748000700080340a0e9d4080070042c36200706814007001ac3620070683800700000360e0d07080006000004027050740800600059162024838341d70006c40ea0706814007000581c1a05100fc00700038340aa5074800070008092f10d0283a007002e81c1a05074800070001c401a0e87008007
  | 7, 3, 8 => 0x88400e0d02868007000801c1a05074280070006c400e7e868140070006c0e320706814007000b8400e0d09414007001ac400e0d0ec3a0070003834660507480007000001c1a1d874800060000c36200706876007000581cfd0d0283a4070006c400e0d02a3e00700080641a0507428007002e836070706814007000594e2007068141d70008092320d15c3a0070001c40320706814187
  | 7, 3, 9 => 0x80340a3e8740800700080d80e0d1ec3a00700000401a33074ca00600058362007068141c7002b8340a0e81080007000580e0e0d0283a407000002c2007068148c6000801c1a050746e00700038340a72874800070006c400e0d11014007000801c1a0e871f0007000004c20070684a1d60006c401a0e870080070006c1c1a0515c800070006c1c1a051ec80007000001c1a0e100fc006
  | 7, 3, 10 => 0x58360e0d0283a40700000406c070683000600000401a052dc08006000002c2007069900a600000400e0d11c380060186c0e0e0d0283a0080005806200706814187038801c770d0283a0080006c400e0d070007f7002e9160e0d1a43a0070000c41490d0283a00700038340a0e9000092700038340a2b900fc007000c81c1a0511c80007001ac362007068b40070001c401a0506008007
  | 7, 3, 11 => 0xc81c1a050748035700000400e0d0283abc600000400e0d0292a0060000c40590d0283a00700080640e0d1f03a0070006c400e0d028d0007004c0400e0d0283a00700080340a0ea74080070022c340a0e8108000700534400e0d0283a0070001c400e0d02a2c007000815c1a05074c4007000822ef10d0283a00700464362007068140070022c640e0d1a43a007000801c1a055303a007
  | 7, 3, 12 => 0x6c400e440681400700080a232070683a0070006c400e0d0290e0070022c4058070683a00700058401a0507408407002bc400e0d0283a00700058414e07068141d7000002c200d0743804600080640e0d06038007000581c1a050740840700058371b10038340a70006c40320d0280800700080340a0e8100061700080641a050748035700080640e0d02a3c1d70000040320d07438356
  | 7, 3, 13 => 0x581c1a0e870800070005806207e868141d7000e41c1a050748000700068141d0210000357000981c1a0507480007000581c1a710283a4070006c0e3207068141d700081001a0507408007000000e1a05074088d60001c400e0d074387f700000921a2b874800060022c40493b8683a00700058400e0d0283aee7001ac1c1a05074800070006c401a33028080070000040081203814006
  | 7, 3, 14 => 0x6c400e0d070007a70000040320d028303560000040322c868141d600058400e0d0283a627000804832070283a007001ac360707068140070000c401a330283a00701880641a128283a00800058400e0d0286800700080340a8f074080070006c400e0d02a5200700058920e0d0283a4070006c40ae0706838007000801d4f0d0283a00700058401a0515c3a04700058401a051ec3a047
  | 7, 3, 15 => 0x6c0e1a0507408007018801c1aa00ec3a00800000400e0d070680060000c40320d0288e007000801c1a05076a8007000002c200d0283004600082a60e0d0283a007000801ceb0d0743800700081d40e0d074380070029c3620070683800700058400e0d0283a1270005aa42007068141d7000383551050748000700080340a0e812a00070029836200d0280800700058400e0d029861d7
  | 7, 4, 0 => 0x58442007068141d700038340a0ebf8800070022c400e0d095180070022c400e0d44c3a007000583620070684a0a700038340a0e900007f70000c400e0d0288e0070022c3620070683800700058400e3b868141d700038340a0ebf080007002e8400e0d02918007000801c1a051503a007000801c1aaa8283a007000586c2007068141d700058400e0d074389d70001c40320d0283a047
  | 7, 4, 1 => 0x2c034a068141d60029c400e0d2583a007000801c1a050768c0070000c40320d0283a3570006814c30e8108000700080340a0e810010770005840f907068141d700058c82007068141d700038340a8007480007000801c1a0515c68007000801c1a051ec6800700000400e0309c3a006000002c2007068147e600080640e0d0291800700038347b0e87080007000581c1a0506080007
  | 7, 4, 2 => 0x38340a0e902ac0070006c400e0d0700035700000400e0289c14006000801ceb0d0283abc700080640e0d320140070008034e212874080070006c400e0d02a14007000801c1a05150c40070005806200d0283a047000001c1a0c07080006001ac36200d028080070000c649a0d0283a00700000361a0501080006000801ceb0d0283000700278400e0d0283a007000584080070683a1c7
  | 7, 4, 3 => 0x80b0490d15c3a00700058062024868141d7001601c1a05074800070006c401a050100046700080640e2586814007000801c1a0e870d000700038340a2b8608000700000340a02100fc006002b8641a050748000700081e21a05075a600700058400e0d0283a3470000c4c0e0d0283a007004f8400e0d0283a00700058408507068140070000c400e0d0ec3000700000406c0d07408006
  | 7, 4, 4 => 0xc1c1a0e870800070006c0eae070681400700039281a05074280070022c920e0d07480007000801c1a050d001357000584080070681418700038340a590748000700058415807068141d700081dafb0d0283a00700082ae0e0d0283a00700000360e0d0282400600080641a0e870080070000040850706838006000583620070681515700080341d0e011b00070006c41490706814007
  | 7, 4, 5 => 0x2e836200706814007000001c1a0523080006000801c1a05060d00070029c3607070681400700038340a0ec348000700038342505074810770006c400e0d1683a007000810a0e0d028f6007000801c1a055643a00700058400e35068141d700000401a0511c080060029c1c1a05074800070006c400e2c868140070000c400e0d0286800700038341d0e380800070006c400e0d0943a467
  | 7, 4, 6 => 0x58404907068ae1d70003834250523080007000801c1a05076b4007000383513050748000700080641a050600800700080340a0c011b00070022c3620070684a007000801c1a05076560070022c3607070681400700000400e0d028de0060006c1c1a0507080007000826e0e0d0283a00700058640e0d0283a4070006c400e0d02a940070005a962007068141d7000000e0e0d02868006
  | 7, 4, 7 => 0x3620070687600600080640e75868141d7000883620070683800700038340a1d8748000700058408507068141d7002e8400e0d02a2c0070001c40322c868141d70000c1c1a05060800070003834252b8748000700058400e0d0283a147000583620073f4340a70006c400e0d02922007000004002120383a006
  | 8, 0, 0 => 0x18801c1a710283a008000801c1a988283a00757880920e0d0283a008018801c1a05074080080001c403207068141d70006c0e0e0d0283a007000002c2007068141860000c1c940d0283a00700080920e0d0283000700364400e0d0283a0070186c400e0d0283a008000801c1a054783a00700058400e0d028ae1d700058400e0d028f61d700038340a0e90000357000000e0e0d0283a8d6
  | 8, 0, 1 => 0x801c1a05075ee0070006c400e0d028004670006c401a0507408007000001c1a05100fc006000801c1a050758000700000406c070683a006000801c1a0507470007100c81c1a053a43a008000801c1a710943a00700058062007068141d7001ac3620070681400700000360e0d02880006458815c0e0d0283a0080001c401a0507408007000801c1a998283a00701880920e0d0283a008
  | 8, 0, 2 => 0x102b81c1a05074008d80006c40ae0706814007000581c1a05074800070d8801c1a050743800810038340a0e81000bf8000002c200d0283a04600080640e0d028300070000040320d0283a35600080921a0507408007458801c1a0507400358038801c1a05074380080008034e20507408007100c81c1a0515c3a008100c81c1a051ec3a008100c81c1a050748000800080640e0d07438007
  | 8, 0, 3 => 0x10038340a0e900004681122c400e0d0283a00800038340a2b87480007458801c770d0283a00800038340a3d87480007000801cfd0d0283a0070000c400e0d0ec3a0070022c3620070681400700000400e0d02868006000001c1a0e8708000601880640e0d0283a008000801ceb0d0283a00700081d40e0d0283a0070029c362007068140070006c400e0d028007a7000801c1a640283a007
  | 8, 0, 4 => 0x80346605074080073580c400e0d0283a0080000c1c1a05074800070b0815c0e0d0283a00800080641a050740800700000408507068140060d8801c1a128283a00800080340a0e811b0007000801c1a0506000467000801c1a05074d0007038801c1a128283a0080006c400e0d02800357000801c1a0e870007f7000001c1a050608000600058408007068141d700058400e0d0283a1c7
  | 8, 0, 5 => 0x100c81c1a0507438008538801c1a051ec3a00800058400e0d094141d710039281a051ec3a0080022c400e0d07438007000883620070681400700080d80e0d0283a007000801c1a051a430007101241c1a128283a008000801c940d07438007018801c1a05074004680b22c400e0d0283a008102b81c1a0507480008000815c0e0d0743800710038342505074080080b0801c940d0283a008
  | 8, 0, 6 => 0xd81c400e0d0283a0080006c400e0d0295400757a2c400e0d0283a00800058400e0d02a2a1d700082920e0d0283a00700080340a0e81000467018815c0e0d0283a0080022c400e0d0283000710038340a0e90000358000801c1a0e870003570006c400e0d02868007000801c1a050761400700000340a0e8108000600081f60e0d0283a007000801c940d02830007458801c1a051ec3a008
  | 8, 0, 7 => 0x80340a3487408007000801c1a0e870008d7038801c1a710283a0085d0801c1a128283a0080022c400e0d0943a007000003620070683800600038340a0e87080007000801c1a055283a007002e8400e0d0283a007458801c1a0507400738038801c1a050740800801a2c400e0d0283a0080005836200706814007000801c1a0506000357000801c590d0283a0070006c400e3506814007
  | 8, 0, 8 => 0x801c1a05060008d700081281a05074080070d880920e0d0283a00800080640e0d0288e007000815c1a0507408007000580e2007068141d70006c400e0d028ae0070006c400e0d028f6007018801c1a0507400358000801c1a330283a007100c81c1a128283a00800000400e0d0ec3a0060d8801c1a050740800803880920e0d0283a00800058400e7e868141d7018801c1a050ec3a008
  | 8, 0, 9 => 0x58404907068141d700058400e0d07438007000e4400e0d0283a00700080340a0e8100035700098400e0d0283a00700058400e0d388141d70000040490d15c3a006001ac400e0d0283a0071b00c400e0d0283a0080000c3620070681400700038340a0e9022800700058400e0d0283a04700080640e0d0283a35700038340a0e900010770022c401a050740800700058362007068141d7
  | 8, 0, 10 => 0x801c1a054003a00710038340a2b8748000810038340a3d8748000803880640e0d0283a008000801c1a3d8743800700058400e0d0283000700001160e0d1a43a0065d01c400e0d0283a008000801c1a05075f8007000801c1a0e87080007038801c590d0283a008103a8640e0d0283a008000003607070681400600038342505074800070b0801c1a050748000800038340a0e901ee007
  | 8, 0, 11 => 0x400e0d2183a006100c81c1a0507408008000004024070283a00610038340a0e811b000800080b00e0d0283a0070b00c400e0d0283a008000801c1a0515c30007000815c320d0283a0070d880640e0d0283a00800080340a0e810008d7000801c1a050608000700000400e0d060380060000036200d0280800600000400e0d02a3c1d600080340a6187408007000801c1a052dc3a007
  | 8, 0, 12 => 0x1c1c1a0507480007018801c1a0515c3a008018801c1a051ec3a008000801c1a050761a00710124640e0d0283a00810039281a128283a008100c81c1a710283a0080000040f10d0283a0060029c400e0d0283a007018801c1a0507428008000801c1a0e871c00070000c400e0d07438007102b81c1a128283a0080022c4049070683a007101601c1a128283a008000801c1a052c83a007
  | 8, 0, 13 => 0x401a0e870080060d8801c1a050740046800038340a0e81080007000801c1a740283a0075780c400e0d0283a00800058401a05074080073586c400e0d0283a0080006c1c1a050748000700000400e0d320140060000c400e0d02830007000801c1a1295c3a007000801c1a1282918007000801c1a898283a007458801c1a128283a0080006c400e0d0283800700058403207068141d7
  | 8, 0, 14 => 0x801c770d0283a007038815c0e0d0283a008000d8400e0d0283a007000801c1a0e8713a00700000401a0506008006000801c1a0507424007000002c0e0d0283a406000801c1a0530c3a007000801c1a05074c4007001241c1a050748000700080340a2b8740800700080340a3d874080070003834e20507480007000801c1a05075dc007103a95c0e0d0283a00800080340a0e81080007
  | 8, 0, 15 => 0x38801c1a052383a0080000c40490d0283a0074586c400e0d0283a008458801c1a05074d00080001c400e0d094141d7000801c1a05074680075386c400e0d0283a0080000c401a05074080074581c400e0d0283a0080000006940d0283a00610038340a0e8708000800081f20e0d0283a0075381c400e0d0283a00800088400e0d0283a0070006c400e0d0941400700000400e75868141d6
  | 8, 1, 0 => 0x18801c1a050743800845880920e0d0283a008000c81c1a0507480007100c81c9a0d0283a008000801c1a430283a00700058400e4a068141d7458801c1a710283a0080d8801c1a0507400358018801c1a05074006180005840ae07068141d7000801c6a0d0283a007000801c1a05074b6007458801c1a050740800810160920e0d0283a00800058400e0d028d21d7000801c1a0506038007
  | 8, 1, 1 => 0x6c400e0d02808007002bc400e0d0283a0071106c400e0d0283a008000801c1a128283000700080340a0e81000bf700000400e0d0943a4661b01c400e0d0283a0080006c0e2007068140071003834250507480008038801c1a0507424008000801c1a128743800700080641a0515c3a007000810a0e0d0283a00700059162007068141d7000801c1a050742800700080920e0d15c3a007
  | 8, 1, 2 => 0x110801c1a710283a008100c81c940d0283a008101241c1a05074008d800038340a0e90000467018801c1a128283a0080006c4049070681400700364401a0507408007102b8640e0d0283a0080006c400e0d38814007000801c1a05075c000710160640e0d0283a00800080340a0e810ca00710038340a0e810008d80000c40320d0283a00700080340a0e87008007100c81c1a051a43a008
  | 8, 1, 3 => 0xb0801c1a05074080080006c400e0d0743800700080340a0eb0008007038801c1a0515c3a008038801c1a051ec3a00800000400e138283a0060b06c400e0d0283a0080001c400e0d07438007000cc400e0d0283a007000801c1a054803a007103a81c1a051ec3a00845880640e0d0283a00800081e20e0d0283a0075d22c400e0d0283a008000002c1b10038340a600000400e5f0283a006
  | 8, 1, 4 => 0x101241c1a050748000800080920e0d074380071003834e2050748000810038340a3d87408008000801c1a7107438007100c81c1a05074c40080022c1c1a050748000700000400e0d0296e00610038340a0e810800080b080920e0d0283a008000801c1a0e870080070d8801c1a0515c3a0080001c400e0d028300070008034250507408007358815c0e0d0283a008002b81c1a0507480007
  | 8, 1, 5 => 0x101241c1a051ec3a0080000040fb0d0283a006000801c1a050600800700058400e0d0283a407000002c20070683a1c61b080640e0d0283a0080181c400e0d0283a0080006c40320706814007
  | 9, 0, 0 => 0x6c400e0d02800c2007068141d000d5d162007068141d0038801c940d0283a007102b81c1a0507400e200706814690e801c400e0d0283a002338001c1a0507480006100c81c1a0507400e000b0801c1a050758404907068141d0038801c1a710283a00710038340a0e81000e1b10038340a0e801c0e2007068141d0038801c1a128283a007
  | 9, 0, 1 => 0x400e0d0283a1c003800401a0507408006018801c1a0507400e0010038340a0c0018400e0d028ae1d0038801c1a051ec3a00710038340a0e90000e0010038341d0e00182c2007068141d0038801c1a05074008d7
  | 10, 0, 0 => 0x400e0d0283a006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffe00000003c00781fffe001e01e7fff43fff801fffff01ffff800003c00781fffeffe1fe18000bff800000000
  | 0, 1 => 0xffe1fe18000bc0007fe0000f0ffe1f800040000780000000000007fff03c00781f81e00001e07ff800078079fffd
  | 0, 2 => 0xfffffff8007c007fffffffffffffff8000c3f80001fffff0ffe1f8000400007ffffff001ffe0000003c00781fffe
  | 0, 3 => 0x1ffe001f840000001ffe0001e01e71c77c3ff87e07e1001fe1e71c740000001ffe00fffe007ffffff87f8638e2
  | 0, 4 => 0x7ff803c7f8000000ffe01e07e0780000001ffe00f1fe1f81f843c7fff9ff1f00000007fff0007f8000000
  | 0, 5 => 0xffe00007ff80007f801c01c00000007ff803c00781fffe00000007fff3ffffffe001f0fe00007ffffc07f801ffff
  | 0, 6 => 0xf01fe1f80003ffffffe0000f00000000003ff8078638e2f01fe0000003ff807fe0000f0e0001803800000001ffe0
  | 0, 7 => 0xf01fe00000003f8007838e2001e01e71c77c3807fe000000001e00000000007800000001ffe00000003ff80007e1
  | 0, 8 => 0x1e000003c00000000000fffe001f843c00781f81e0fe01e07e0780000001fffcfffffff8000fff807ffffff
  | 0, 9 => 0xfe01fffffffc38007e07e1f0001ff800000000001c01c000001e000003f80781ffffff001fffe07bff8007fffff
  | 0, 10 => 0x1e0000003f80781fffff0e0001f03f0007f879fffff0ffe1f81f840000001ffe00f001e07e07bffffffe0003
  | 0, 11 => 0x1e18e38800007ffffff001fe1e00003ffffffe001f001fe1f81f840000781c01cf00000000003ff807fff81e
  | 0, 12 => 0xf001e1fe3f83ffff81ffff0f000007e078007f879c71df0e01ffffffc007f801fffff000000000003c7f8000000
  | 0, 13 => 0xffe01e180000007f87fc7fdf01ffe1800003c00781f81ef01fffff1c7400000780000000000000003c38007e07e1
  | 0, 14 => 0x1e000003c0000000000001e00000003c3ff87e00000f000000000000000000000001fe1e71c77ffff87e3fe3
  | 0, 15 => 0xf0e0000000000000079c71d0000000000003c007800000fffe01e71c7400000000000001e01e7fffc0000001c01c
  | 1, 0 => 0xffe0000700703c00781f81e001e01e71c743f80001f81ef01fe1f81c07fffff803802f00000000000007f8000000
  | 1, 1 => 0x1ffffffffc3c0000000000000000000000000001c01c0f1ffe07e0783f80781f8fe0f001e07ffffff800780000
  | 1, 2 => 0x1fe1e71c743c00001c01cffe01e00e00800000000000f0ffe1f81f87c00000000000fe00000e38bffff8000000
  | 1, 3 => 0x1e01ff1ff7c07f87e0000001fe00000003f80781f81ef0fffff8ff8c000000000000fffe007ffffc3ff87e07e1
  | 1, 4 => 0xffffe1e71c743fff879ffff001fe0071c77ffffffe001fffe1fe18e3880078079fffdffe00007ff80007f879c71d
  | 1, 5 => 0xff1fffffe07bc0787ffc71d0f1ffe00e00bff8078638e20f00000000000000001c01c001fe0000000007f879c71d
  | 1, 6 => 0x1e01e71c77c0007ffffe0001e000000003c7ff800000ffe01e180003ff807800000f0ffe1e01c043c00781c01c
  | 1, 7 => 0xfe0000000000000001ffe000001e18e388007fffffffff0ffe0000003fffff81f81effe01e18e00bc07ff800000
  | 1, 8 => 0xfffffe0000003f800000000001fe1e71ff7ff8078638e20fffe1e7fffc3fff801ffff0fffe0000003ffff801ffff
  | 1, 9 => 0x7ffffffff87fffff001fe0001f843f80781f81effe01e18e388007f8000000ffe1fe18e3880078079c71d
  | 1, 10 => 0x1e01e71c74007ffffffff001fe1e7fffc3fff801ffff0fffe007ffffff87f860000f01fe1f81f840078079c71d
  | 1, 11 => 0xf0000000003c3ff87e07e1001ffffffffffc7f8000000ffe1fe18000bfffff8600000fffe007fffc007f8000000
  | 1, 12 => 0xf1e1fe7fc7fc3ff800000000001e0700703c7f801ffffffe1fe00e0083c787f9ff1ff01ffff80003c00007e0000
  | 1, 13 => 0x1ffe07e0783f8780038e2ffe01ff8000000780780000ffe000000003fff87ffc71d0f001e000003fff87f9ff1f
  | 1, 14 => 0xf0001ff800003c007800000001fe0000003fff8079c71df0001fffff83fc7fffe0000f0001ff80003fc007fff81e
  | 1, 15 => 0xf001ffffffc3c00001c01c00001ff80003c38780600e0f0001ff80000007fff9c71dff1e1ffffc7fc38007e0000
  | 2, 0 => 0xffe0000000003c7f801f81ef01fe1e000003fff801ffffffe01e07e0783c7ff81f81effe01ff80003c078079c71d
  | 2, 1 => 0xff001fffe07bffff8000000f00001e000003ff8001c71df01fe1e71c740007f8638e20001e000e388007f801ffff
  | 2, 2 => 0xf01e1fff1c740078001c01c00001e07e0783c00781f81eff001e07e07800007f80000f01e1fff1c77ffffff9ff1f
  | 2, 3 => 0xf0001e180003ff800000000001fe1e01c043fff8000000001fe1e71c77ffffffff81e0f1fe1e71c77ffff8000000
  | 2, 4 => 0xfe00000000000007fff81effe001e71c77ff807fe0000ff1ffe07e07bff80781f81e0ffe01e71c743c78079c71d
  | 2, 5 => 0xf0fe01ff1ff7ff87f8638e20fe000000003fc007fff81effe01ff8000000787ffc71d0f001e00e008007ff81f81e
  | 2, 6 => 0xff001fffe07bff80001ffffffe0000000003c007f9ff1f00001fe00003c07fffe0000001e1fe71c77fc7ffffff1f
  | 2, 7 => 0xf001fe7e07bfffffffc71d001ffff80003fff87ffff1fffe001f81f87fc000000000fffe01e71c74007f8000000
  | 2, 8 => 0xf00001e00003ff8007e0000f0001fff1c743c7f801f81e000001e70070038000007e10f001fffe07bff807800000
  | 2, 9 => 0xffe01e00000000787ffc71d001fffe000003ff8079ffff001ffff80003c0007800000ff001ff80003c0007ffc01c
  | 2, 10 => 0xf0001fffffffff80781f81e0f1ffe07fffc000007e07e1f0e01ff81f843c7ff81f81effe01e07e07bff80001f81e
  | 2, 11 => 0x1ffff001e1fffffffc0007fff81e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff996db6fbf5df9bfffedbff47effff42fdd801b6dbfc9ffffb6dbbbd3bfbffffe2c813000000bffc44412491
  | 0, 1 => 0x2400b810000bd0227fe4924102881900007b03bfbedb6edbf76f6ffffcbc08f89f81eee4efeffffbb4dfb3fffffd
  | 0, 2 => 0x3db33320007c003bbbedb6e2408909000000d80001249110b101000004000019a4924ec9ffefb6dbbffddfdbffff
  | 0, 3 => 0x24045e2129132b77337ffe0113e03e71c7743f707607e199bfebf75d7d0911113ffe002466002cb2bbb07f0638e2
  | 0, 4 => 0xcad5444fff82be7fe25b25afff33f27f27f0933337ffe02f0cd0dc8dc2feffffdff5f4b466e6ffffa227fa24924a
  | 0, 5 => 0xfffddddfffc666ffaedd65fca4eecdfffa9fdd9fdbffff5376476ffff4d4aaeec001f836888949247d019c40924a
  | 0, 6 => 0xd09dc1d80d83ffffffffffff40011000001990050228a0fc9ff992492bffe67ff6db54040000802836fd5153fff1
  | 0, 7 => 0xfdbff996596e49222fc618499bf8bf71c77d3e67fe4da52c023e23603b90227be4924ac9ffeb3693803d500006c1
  | 0, 8 => 0x113803e51454bc00401201024f55e213b16feccfc9fc1f2ff33e27f27dbd19f9bfffeac89b8900009dd805db6db5
  | 0, 9 => 0x360066db6d56188a5295abfdb99ffd34d666ccac9d41f99b98bf51456bdaafadfc9fff0abfffe4f94d8005325b1
  | 0, 10 => 0x24001e212010bd88f89fc9f49422a2f42f844f98f9d75f404cc0d80f832b5db13ffeaaf9bbeb7e07ad2e64640001
  | 0, 11 => 0x99b1050c30c6224419a492499bfebf75d7c902aeac000e000cc0d80d80b408f89d81ef40899900003ffeeffffdbf
  | 0, 12 => 0x2f023e2fe0f8bfddf89fedf0b022006c06844fbafdd75f5060076936940019800924afc9111000002feffe65b65b
  | 0, 13 => 0xeec19c18a28044fb0ffc77dec9ffc9a69aabc2afadf81efdbfffff7dfe40222fc4104080228024029418005205a1
  | 0, 14 => 0xa4089eb12013f6c44410411889f0082082343f707607e1af9110048042202aa24900a19bf63e75d7f4bf707627e1
  | 0, 15 => 0xd0f10100120444800d94515889328024028bc08f89f81effff13e79e7666c40410411113e03e71c74b408e89d01e
  | 1, 0 => 0xfff33b27d27ebe4cf89f81e913e8bf71c742fcc801b49bd0bdc1d81d87bb7ff24bacafc9999900000003ba24924a
  | 1, 1 => 0xcc6f92d90bc08e01b01a88910000000044c80c9c41daf9ffeb7e978bd08f89f89e2f023e27e07bffe66fd6595
  | 1, 2 => 0x91bfc3f71d74bc08e89f01eeec13c00e20a00222240000506cc1d81f87d4c04410411024000008203bb7fe24b2ca
  | 1, 3 => 0x113e03ef1cf7627fa76936a809dc0900902bfccf89fc9fd0fdc5d83f86226622400009bf76106db6f67f707707f1
  | 1, 4 => 0xfffffbf7df7e6fffafdf7df09b76006596ed6e64ec00156640fc18e3896df9bfbfffffff77d4fffec66fdaf9d75f
  | 1, 5 => 0xff9fffffedfbd4fa7ffcf3dae9ffc92e929b900f0238a23f30110490442408a89d01e089f6082492a66fd8f9d75f
  | 1, 6 => 0x99bf03e71c77fb777ffffe4801e88920822be7ffadfa5e66401408a283ffc47c96c95d0fdc1d01f04bc08f89f81e
  | 1, 7 => 0xbf1000492452919b13ffea000004082080001999adb6ed8ffe9925b2ffffffedfedfeec1bc18e28bf27ffecda4e
  | 1, 8 => 0xffffffb7fb7cbfc44012491113e43e71d77990270628a01bff63e7df7c0fd500126d18bffe896db6fffddc41b6db
  | 1, 9 => 0x4244444fff834ff707727f1000440000900ffccfc9fc9feec11408a28266ffa65965b6ec17408e38864f8af9d71f
  | 1, 10 => 0x99bf2be75c7e003bbbedb6e99bfebf75d7c2fdda01b6db03666006db6fbb07f0638e2d00cc1d80d8264faafdd71f
  | 1, 11 => 0xbfb11104904543d505207e1080eeefb6dbbfe7fe65b25aa48190100003bb7ff26baea8bffe896db6c225d800924a
  | 1, 12 => 0x373e17e7bc7743f706406c125021e2720702c19801b25aeec1fc10e308fcf8ff9ff1ff49ddff92d9340220760120
  | 1, 13 => 0xeeeb369382b0580030c2fffbbffff6fc44f80f9c71dfff999949247fffe7ffefbd2f001e25a053fffcff9ff9f
  | 1, 14 => 0x740017692492be667ad681488976002492bfffe6fde79dfe4effffffbbfe7fffffb7efc999ff92491fc08fdbf93e
  | 1, 15 => 0x2f023e6fe4f8bc08489e01c00088ef92493030700600e0fc0abffb64baf6ffffddf5fff3ebffffcff43e607605a1
  | 2, 0 => 0x7760110492442e5d801b25afc9ffbf34d3a2fdd801b6dbfffbbfb7f27cbe5df89fa5efff1176db6d7d4f84f9c71d
  | 2, 1 => 0x7700176da4d3ffddc41b6dbf40813e104102fdc001a699fdbffbf75d7c0003b06186200006000410a227fa24924a
  | 2, 2 => 0xfdbf9fff3cf444f80e9c61d00022e2360389c005896814ff023f27e07ad0227fc4904753e17ef3cf7ffffffdffdf
  | 2, 3 => 0x640014082083ffcce41b49b90bdc1d01d042fdd801b6db000eeaf34d3bfffffffffffbfbffbf7dd7ffff746526d1
  | 2, 4 => 0x8bf100049244002abbed92e776013659657dda27ff6db5ff9fffb7e979dd805c96c951bff03e79e74fcf84f9e71d
  | 2, 5 => 0x517e03ef1ef79b0750628e01bf101049247dc227ff69347760176db6d444fa3ffcf3d26001400a002227fbacda4e
  | 2, 6 => 0xff9bbfffe4fbffc44412491664010008200dc805d96d1534081fe12413d03bffedb6e353e1fe73c77fefffffff7f
  | 2, 7 => 0xbf0abff7e47bfffffffffff000eeefb6dbbfffefffffbffff1114c96c7fc004412010777e13e79e74225da00924a
  | 2, 8 => 0xf4089bf10413ffe647725b17520176d34d62e7fa25b25a113a03e71474018000004812f0abeffe4fbffccfc9fc9f
  | 2, 9 => 0xfff99fb5b254003a3becb2cbc9ffff36d384df80f9e79d889feefb6dbbd0007c84804ff089ffda4d3f42afffd93e
  | 2, 10 => 0xf4089ff92493ffc45c96c952f067e27e97800000120120f4689ff93694bc3bfadfa5e7f623f27f27fffccc41b49b
  | 2, 11 => 0x113e07ef3cf7d02affed92e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 347 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 347 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 347 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 347 then wireAt i else 0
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
  | 4 => 7
  | 5 => 194
  | 6 => 1702
  | 7 => 4059
  | 8 => 947
  | 9 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf787186dc6f2bef7b436e7dc86ab99892f3c58ee28c8823d12068ab4
  | 5, 0 => 0x5be9ab3e5a2a7e9358af426f57fc00a6579506945687e0305552806d505a779b4f4bb3c74ea06cba4c129422490f38b54817fca0452a7068448421ca445024d143c18b7642d40392416a5dae412d8bc53d2711293cdeccdc3cac32a03c46957f399697da38f69f8e37d14b4935d491f13546f58234a5dd0f34609f283386329e33333eb4329ce68e30b892e52da0cb1e26fd1dd223695ed6220dd6601f75de051ee8ceee1e8fa18c1c846f271ba69a131b8b46fe1b0842f018be04441436cf33140d587213d196181387195912a928561276ea8012565c180c709fc90b18a758095c88f70719633004b6bee4025b960601e3629601befd5b010fbfe001040b2a
  | 5, 1 => 0xac5f9701ac4db5f8ac4a75ffaae4fbfbaa0042c4a9136ae3a8e42093a72425c3a6227466a5a9fe23a2730a009ff5a04a9cf3ee9797e2176797aab23196d9b28396882bb095b032e99320500992e41daa91bb1cdb90e970ab90ab8d408ee54fbe8e27c8058dd8dd018c757a788b836fad8a8d571088115afc872cfe8386ce661b85e05aa1854e8b5084af11798437c27b81945373803a44437ec3c95d7e0bdf287bcf01cf7b30dc047b2ab23e79a3922b74c74eca740416f073d14d407025b31a6de93fe96de8d7f46d95b2216d21f0896cc3d0dc6a10e0ee683327c466df3573661a82d065c4951e62d3ea59620f6a8e610fda076073ff155d5de58b5d0628e4
  | 5, 2 => 0xfec60f6dfe806396fdbf0917fd9b4927fb9b5bcafa04cf6cf69c4ee7f5e8a84ef53c4ac2f3d1a2b8f2f73970f27d1218f13a6a02efef3c4eefd9f82aef84b0dfeae9527bea269e13e678fccfe64fe566e5c4f073e2bd63f6e1a09134ddd7b4e7dceebc59dc0a6af8db20b097dac24d88da452590d918fc1ad8ea56bbd8141c20d76d854dd763de36d6dbd170d59f4bb5d3bdaaf6d3bd97c7d2c3a333d099d324cc71a810cba0a5e3c7737902c7624ffdc6b24a39c63fc97cc539fa59c4783bf6c404d40bc06502adbc51bf31ba90508ab9a3e602b6c15f03b60d4a6bb36c9f80b2fd2729b2cd6e85b143839db03cb0f2afbb9224ad474188ad0a2921aca8f1f6
  | 5, 3 => 0xff9eef61fee49f58
  | 6, 0 => 0x8c22515089252c008878af6083aa79f08388f49082e068807ed6e5a079c92010794ed700775459c076b050e0732f94307307d75070d720906fec31906edae4506ce7a41069edc7306975c9f066cc7ce06639ae3064b18e8064735c9063ad8f20630628d061d18730608f5ae05da147005b9d6650591ac500520c78205132496050d18b60507257c04ef5cea04df364604d09df20479963004594abd04224faa0413b7b90403308703e5969e03c9b64003c45c2d03af6f0e0359c9a603319958032ae30d02c991fd02c1c33f02bc5eb7028e0bc2027af62b01e9a12d01bbdb1c013ac1270114de3f010b906900fed0600092ffde007c50770073a564000f13b6
  | 6, 1 => 0x134104e11329407812ff537212d74f7712abdb161274150b12631512125966ad1217cec512117d8311fb032611a1061c1122aedb10cc2e1b10a200831085853d10108b910fe14b4f0fc3314d0fb3cf610fab36000fa0cca60f9d7b720f99738c0f5ff0ed0f5697910f4ff8cf0f4930070f416de20f2c02340f253c160e9c271e0e93e54c0e50ee690e27d0fb0e127fb70dfd6d3b0dfc36a90cc2ba050c9b33f80c861fe40c4675e60be778160bd74e0f0ba184dd0b9a64590b5f45770b5d29430ad8943a0ab3c8ec0a8507370a21520309b6f7f509859cce0966c2bd095ef6c9092ebf71092d0f400925fe9909242f75091e30fd08e7143108e6929f08d82351
  | 6, 2 => 0x1cdfc81d1cd95e1c1cd900041c9b04181c29300b1c1f44ac1c041e2e1bfb06d41bd7b3351ba8ef721b7501d51b5f2cd51af569271a85382919e1c35619c9e212198e4e27198bbd4f198b2f15196ac4ba1937c12d19145901190fb0b518ed8fcb18ac3ce7186667bd185a924c185628801812433617745f1d17697644171f0be6170097a316d272751657205a16330af016293cc816206a0115dd88d315ac6ddd157a916c154b8205154a00fa152e72fa14f2119614e06d2414d8764c14d2e76e14ab7da014a755a61496862214892c351466a1ce145ff11714241ad31414b8e713e0928513cec72b13978cb6138a69bd137b9fb6136464721361871f1354fa56
  | 6, 3 => 0x26406a19263f9f03263f2e27261dfb2325eb8cba25ca49ae258982552578a1af2534d1d224df62e024d88ac924bc1d75249d8e372457515124410a412405826e2404391923f26e6f23bc961323876df1238655e02365697d23515002234065fb233de51b23326035231b308c230cfcc7230b4c9622e0c11a22ac8a4222971d60227771ec226ca9392268129f21fe35f621aab2092165916d213fd4c720c4c49320c4423020b6c2f520b1206520af432120249cf920226a8d1feef7521fe4d7061fce76351f84e3f11f7ef04d1f64843f1f37dcf01f03c6ec1eeb5bb81eda91031e7289a81dc701601da16b7d1d71fb8e1d5bba181d4a75121d31e95e1cecd14e
  | 6, 4 => 0x308b03fe302faf6c3019001c2faa779d2f8c194b2f1a2c832f03545d2ec091482e64fe182e5e77512dfcc0cc2df6387c2dd936022daf9da82da39f702d91ebc42d7643e42d67f1b02d618b4f2d6135d22d59dd0c2d4ffef42d2e8cca2d1e2cd82cc3c1982cb58ccd2ca73b212c7072282c2f14162c294fed2c268e242be1217a2bd397ac2bcda61e2bae94862b9cf2202b5e450a2b3d07132b0e466c2a53f3392a3cdcf72a359e0229c60e3729c0702729b1ba1f296df12628d5c66328b018cb2886ea09286f471b286bb1b0283eee24280a60a027f0bd0d27dfa72e27ca336d277a68ea277035952759f34627435c0426d2877226b36776269756212681d592
  | 6, 5 => 0x3a25f09739ec4c4339e775a9396ff90b3948a2763936010f3928b309391a91a238e9efa338892e3e38586840384d5f23384848333803e0e237ed3aa137eca9b937c9b25337ba14a8379334e0374e78f93722f47d36f4b1a836e377e136be4f54366969d2365b9890364fe0833646367f35f0e2b335d41d2935773b563556cb10352b664b350c0db734fc2e3734e990fe34e7140734dcb28b34d33fb934a112c034a0bf903485db4f347bb69a3474e3b333f7305e33d6595b33af576633696c6b3366cd2c3347ef8533187e6032e117dd32ad281b3296b5373289e0a2326675ec321d7a31321583f831c2fac031935556316e1dfc3124351330bed82830bdb32c
  | 6, 6 => 0x436c5d99435acc8d4334d93e42f8490b42e5374b42e23a2042b37a19425b2c0341f39d7441ed73de41e6f6fb41c12350419c7630417f79a341577a174121995a40d96e7240cabcbf408182744079c9e040422db7402f239b402794fc3ffefe1a3fea01ec3fe959fb3fe3c0853fd086863f63f94a3f597c523f46e9393f0e61283ee5244d3ec1ed563e6eb8263e6b16b13e67a1033e5919783e29456d3e16a3ef3ddd34bf3dc0a2f53db6d4cd3d8bff773d41b91a3d24ab813cfd46ac3ceed1413cee21983ce642ec3cdfc67d3cc4185b3c71134c3c19fe0a3bf68ebb3beb0fe63bd666593b89e9c73b6dd7ec3b6138a43b3858ae3ab9bff43a8d09733a7310d0
  | 6, 7 => 0x4bfc590a4beaa1a84bd0f8cc4bcea2464b8f4a904b80918e4b7c570d4b75355b4b0093b64acacc244abff83a4a773bd24a2ef99b49ff9b3e49d9d6ea49bc144749b54c1f49a095a84981d8e4496a56a14962264c490f594248ee64b448cfd07048cec3f748c7248348c0a403489ece9e48853899483e06c0483c10ff48218fbd47ebe51d47a2fb7b479bf55d477c8f574770291a475e23bc475663b8473aff2c4725bd554705d9e946423b8545ff463545fcff1245f1ef0845dd551945b1d5024591acdd456584a345656b9c454a7cde4541cdfd4537779f448ea1f644888e16447a6953446673de442d9e6343ff9bef43c2e7f843889ed943790c3c4371571f
  | 6, 8 => 0x54f8506c54a554255474027454455a1c540ae87d539f45f453983dd7538f01b0533ff53d5318e82552cf30ef52ae6094525814c05236a596522447055204903b51ec2d9d51da62a3516fe2b95167a9b6514d20aa513f5224513ca40b512ebdbf51239136512177f851203301511823ce510ca20150c0039850bb0dfc509f13ad509db0e15085aa365069a769504ef0d7504ecfb64fc576574f8b6fb34f564f764f5578ac4f23c9b54f15f21c4f0b2f0f4efd5b9b4ec6da7a4ea6050e4e90fc434e5aa8a54e581af24e30029f4e2d6f954e2678ee4dde1fdb4d81168a4d4f9f474d3827924d3273c14d0d3d764ccc90884cbc8fb84cb66ba54c9a327e4c9a0739
  | 6, 9 => 0x5dfec3015df6eb105d78599d5d4ebeea5d4bd1545d31fac75d2522715d20ec605cfc7a525cf6a2225cec95415c9048375c772bd75c6f79145c608cfb5c5e29825bfa84375bf3a2875bb314c25afaf2fa5ae911f15ad7291c5ac60a235ab7abc85ab028835a903d885a8b98ac5a639d405a5f83ce5a4d0a765a329dea5a18de8859ea260759e1e16359c1fddb59a52d5a5998f756598057f4592a7283589b9ebd58953155586b5dbe5843e959583e5a7b58297ed757a7448f579512235788fba85732e172572d526e56e712c356d1322a5656fae55642c284560c99e15601b4dd55feb9f355df0926558234f1557cf0905566793e555e537c5552d1885546ec3e
  | 6, 10 => 0x67bb4146679fcee567939953675f53e0674e0ae0671664e866e4770a6631bba965e3506765ca37f965c681bd65acdf9c653e8b03650ce19f64fa0a4964f3bd0264c406db649e3590649a37fb64843e75647b756c645e4be964155ca263fe1eaa63bc8b9963af86c9639a8ef8632b164f632034576301645462e1810162d7094962d03801629ada4662736132626abe4d623be2f66230178b622d4669621f93ac620867b561987c09618192c3617e3087615accad615878f36106a8ac60d5e274605f739e604667b4603f9b805ffa8e975fc7cd695f9178e75f80178c5f76e01e5f32d6bb5f1a4eca5ed80ceb5ead16e85e8971195e6a4b7e5e11f44c5e0423ae
  | 6, 11 => 0x729948ba728e6ac6724e0c19721aa79c71ad0cb971abe26b71a12a9d7189cfcf71119d95710f70e970fd5ed170efe3e9704a4e6e6feed41e6f710cfe6f45d61a6f44b6946f3f0ab96f12596d6e8811026e79b9796e6e7aa26e0828146de771bc6de46d6d6dcc80bb6dc746286d61b88d6d61089c6d434ce66d3265f06d3229656d1f9aad6cef38a56ca28b3f6c8c12d46c6531c46c46a88c6bc983876bc1e69a6b7b8a906b76d1c16b548a8d6b3931176ae4e4896ade5b1a6ab1c3e96ab1bb066a9e40ee6a994b526a9108626a8b4b816a83304b6a177e3c69de955669cf709969bf8666698c7e186989b203686fc380685517926851314e67f2dbb967daccba
  | 6, 12 => 0x7b6109c37b5537087b4d68847b1de63d7b0d04097b0253aa7aacd8007a93507e7a87bae17a65b6ba7a327e317a2a386e79e91b9b79bac33e79b1a98c799a1f937996167c7984eccf796223a4795e54e2792d316978dce25578bdc45a78b88163786511a87829dace7803687e77f14e5c77c546c277552ee5772cfc407704b1e076f8df9476db23de76d501be7662a07d7653c25d764887e6763ccdaf763b8f91760ed4fb75de3a2b758fbf7a755b15d275394f6375212d2974a55c91745f70457456c0bf743463587400727573f04d4573bf6d1473ae8b927336806d730e465f730ba02772f78c5872e1d7c472da4f6772d9951672c1e52d72baccdb72ae3c21
  | 6, 13 => 0x84dd2c7a84694e7a8444e17f843aa7ae8420104e83dcedc883a1b934837cd0b08375ce53834651a48337b9b38329b9df83246fdb830400a182f099ee82d5e1e482ca07e182c411fa82c35fbf82bccc81827dec3a8276cbce8265f1148206a05d81e4f61a81985c0a8195dc0f817865aa815eff2c812c160281268f5b81236da080ba6ad080b0978d8066949d806508e9803300fd8022d25a7fdc86597fd9d3b07f4d8bd87f3497cf7f2d1caf7efb1f7c7eeb21cb7edfb24d7eccabb17ec722cb7e4327dd7e249bca7dbc56c87daefe047d568f597d2399527d1ec6127ce200a57cc2a8a97cbf24457c5aa5437c1a204c7bc3db4d7b9b167d7b9a0cf07b76b95f
  | 6, 14 => 0x8eadf4238e94a7b18e415b678d5677038d4bd2f58d33aa5c8d32c77a8d0656368ca022838c7853618c330e8c8c127c748c0bd4ba8c00dd848bf87fce8bba66fa8bb567ca8b8a18528b88064f8b6e91868b1fd3308b07686a8aedae3f8ae802648aa5c6f18aa0f4f28a8741968a7b2e9d8a4d6ae98a3e7ba48a01fc9f89c290a589b9883989ad33078962f2e089262eee8916a5a589139135890a048e88fae4ee887c24d28870eb768848316f88224fa487e8f64987e5dc6087d1e6eb87bcb0de87b45813871daa5d871b29ff87104b138704782386d8a97b86d129a786a3699f86941d7e8656fb3d860c834485f3fd8e8582015c856f4ce2856d7651852cf7a8
  | 6, 15 => 0x974cca8597485f959745d7e39724681596fcae98968f319c965cc4b596506d3296102a5995e832c395c9799095ab021695446bfb94eb415f94ccbd7294c0727d94bffdf594909fe5948961b9946f83ff946667c3944741479431430b94268109940923ee93cf7f9a93a27af193532c6292a1d73f929ab2d092841b89926bf31f9251c62e92324d8791cfdd1091aaf2a09198258b918bcd299158bfef9144d5e69138c38791338a629131696d90ffa19490ef2e9c90c14e0790bc7e7a90b3824b90a39a9f9085feb39040ddd3903bed2d9019a6e48faf4dfa8f8b5a2f8f6864bf8f560d148f39fe678f3913ab8f000fb08eef4f998edfba148ed96b418ec99b54
  | 6, 16 => 0xa17824c3a172e886a12a05e3a1104634a0e4a17da0e2b579a0cf7a6fa0c0d50ca0ba31f79fdd45cf9fd5c5fb9fd5225f9f74e0349f489ef39f2af9279f1ec5fe9ef1a0659ed6e51f9e9513c59e7554239e46cb409e4686279e429c299e30a2759e0e9f379dc91a039d6bd2309d4b20539d2380e79cefd9f09cec22839cc56d779c32f4969bf3afc09bd6d0cb9ba329c79b7fa9879b7699609b529d2a9b4771f39b12b79c9b0f697c9b04ccb19add8f7a9ac62bfb9a64b5cb9a46c2c09a2dfa4699c3cdcd99ab50c09991ad70992adef199292ec098d1ec4b98be8b3798ad614198714239985dd5f1984dd6f49811b3c99810e9c997ca99dd97720f0b976980c1
  | 6, 17 => 0xaa5729e1aa4c7cbea9f8b8efa9da5c09a9874e95a96116aba94b4521a931f4caa92ca8bfa91e4f7ea8e646fca8c62fc1a8b3d6e7a8a02b65a898d5c9a88b3ba7a87854aca8210cc3a80e62b6a781bde6a77f2c83a71c681fa6c22fd4a67e46e8a66d4a52a62811d4a61bda05a5e10019a5d1df43a5cacb8ea5a75603a584df42a58309a4a525e172a5207202a503ef16a4dbe198a49e6f0ea4840447a419e321a3ff0413a3f5647ea3de99b8a3ab0e8da3978aa8a3901cf3a32095aba31eb566a31b1f11a310abe7a2f1ce8ba2eb8a99a2b303c7a298be76a2786709a26cfeb1a26467f5a2359bc6a222cf48a20d9d03a204c314a1dd4b42a1b2b926a1929569
  | 6, 18 => 0xb41a39e4b3fb21bdb3f239d6b3a16138b357a3f3b3521addb3383ce0b2fc298bb2f6880cb27864acb2630033b23c7973b2386c64b1f3aae4b1b92204b18b1d77b18a77e6b18615bab16a76d2b157003eb141a96cb0f6f1ffb0b43f17b0b08befb07daa60b0681751b00029d9afed3a7bafbcf715afb21b99af9f6723af37d55faedb83c3aed9e792ae742825ae580643ae577448ae4ad331ae3e2e7dae25df93ade52d54add944edadce8059adb1ba19adab1525ad616b66ad2af973ad227149ad1bbf8facdc820dac87966fac78f026ac6def47ac66474fac32d414abea4472abe7c392abd6a30eab85cf65ab5ff82eab3d942baaa0e232aa824704aa68dd8d
  | 6, 19 => 0xbe5bfb72be395604be2ffff3be1cb834be00a987bdee2fe4bddd4169bdca1f9ebd9fbef0bd9eac8fbd97294abd8642edbd44ecd7bc6f5bebbc43cb89bc127e15bc11bcf7bbd4d94cbb4f0ed6bb392693bb047436bae7ffa2ba85e112ba754d69ba096c63b9ddc1eeb9ce138ab9c97bf1b9c19542b9b40351b8fd8221b8e7c74ab86870c9b8245fc6b817746eb7e75705b7db8173b7d43cf9b7b39b78b7aaad72b7897eb8b7819a3cb77f0b36b73f7b84b731f241b7245648b7223485b70edc8fb66d07c5b62d583ab6213bcdb5eb33cab5ac6358b57cb743b54adc18b51da65db502807cb4f19943b4b03aceb47ae3f6b47acd0ab4614fcab4456a71b4342171
  | 6, 20 => 0xc8f0f701c893e063c888c83bc877f363c85a12adc81d9bd2c7f3d26ac7ef7e2ac7e88277c7c2d098c79e876ac78f02c4c78b8c95c76f38b2c721db3fc6de4ba2c6cb1370c6b97058c6a9dc37c6958b0bc61188afc60732e3c601a3afc5cf855ac59a724fc56cb044c556b208c4e6e5cec4e1a3aec4d7bd8cc4c82fdec499c2cfc46e7ed8c441cd74c403dbcac3fd37f5c3a1435bc36152e9c34d4af7c341b9fbc3362f1fc3296514c2f99af8c2d22b2cc1f47fdec1d1a5a1c1900397c176ccaac173c339c13fa770c1329e3fc12bb1fbc122aee0c0f57d3dc0606e3fc05eb376c04b87a8bfe87753bfd747a2bfb01c99bf9a7484bebfdba5bebcb0c8be9b8444
  | 6, 21 => 0xd1f5b1c4d19980bed187bff0d179aee7d1539997d1426f95d1351076d12fa817d12b1315d1102f97d0cb6e34d0a93259d063541ed04fa5bed04c3743cfe83811cfdfe005cfa41968cf8b80a1cf72f2d1cf533f44cf1c2e08cf097fc5cf021cb0ce9aabb5ce8c13c4ce7f348fce3b1437ce1139fecdf519cfcde5711ecdcced57cdbcc275cdb2f44dcd988dbecd763b5dcd62bb6acd2afd85cca51884cc7f0442cc6e2c9bcc5d36c2cc3aa6d4cc313f70cb8c1897cb772c6bcb5da79ccb4e5f25cb39a124cb35aab3cb1fcb20cad31740ca6feb30ca5be7b6ca4654a7ca26a2f7c9d7ce48c9d34738c9cb77d1c9bf2534c9823c98c96cbedfc90b9706c8fd799a
  | 6, 22 => 0xdd36cf61dd344712dd3258cadd04d99ddcd6c7acdcc6871adcbe543edcbb6115dc630328dc49246bdc17a1c3dbeae656dbcedb1fdbcac1c6dbae26e5db59ca28db3b81d4db3680e7db26aa9ddb1e8764dada468ddabc17bada84411ada5785ddda13fd07d9dd1794d9bc7e99d96d8cf7d948f224d9475bc4d8afdf08d8a459eed866a274d8535b2fd847c193d82b7102d823af66d8095074d807cf21d8002ad0d778aed7d76efa2bd701f969d6d74e0cd60d993dd5a96edad5a8e5f4d5309bdbd4c63cf8d4a7ab39d47b43fad47688d3d4743bddd46aee38d46437edd44da3cbd41a51f8d3c06c19d384be59d356ec0dd29f5fbdd288cdf9d22bb75bd21b01d1
  | 6, 23 => 0xe5e5e6fbe5d7c0fbe5cfdb02e5bce2abe5b36d65e5a684d7e580c5f3e57648fbe5763601e566b217e5405761e491e78ee45bac11e3e52ff6e348b8dce341782ae3413908e33bcd58e32d6659e3259ea4e30aee41e28bbfdae26d3adce256b7d6e21e0f48e215ff3ce20582fbe1ce9aade1b66dece1b1e07ae1a38ecee1a1276ce13f0fcce13b71a4e13ad76fe11c5281e1189809e111ecc8e100c89ee0ec0e86e0b72d7ce0b45b4ee09945cde098c60ce097a72ce0869cf6e0512306dfe406b2df66c3b2df4a3b06df34ef5edf10b9c7df0a4a94df037ccadf0297ccdeb8b0fcde31c59dde1a940dde0c12d5ddfc0ee5dde12cc3ddb3ca3bddac3ca8dd3a2788
  | 6, 24 => 0xeff9ce2fef8d9867ef87234aef7c370cef647514ef638064ef0e0cf9ee9ff3c2ee47085dee369180ee31d09bee31c5a4edd4af06edd458f8edb8c206ed9ea96fed9ab01ded8cc3bded52401fed3f90e3ed22a692ece98e4eec76ffdfebcc4df1ebc26d22eba4dd00eba12368eb971380eb478e99eaab145bea83e57eea7b0d67ea6eeffcea51e0daea3a6373ea04ab24e9f46902e97427e2e94c697be9363e9be8f0524fe8da1ef6e8c2ab6fe891547fe888a1e9e865c018e8623311e8361f66e831f3d3e8259e57e8176cd2e774e266e76a7720e72538cce716ddb3e715fad1e71429f5e70db9afe6d378d6e68355dae65e5e12e658a068e63c0d72e60af9e4
  | 6, 25 => 0xfa5f8cddfa3e21aaf9bba5e6f9a50690f9947f69f95cc1e6f929ec47f9021992f8df475af852580ef8312cebf8215ef9f82062aff81aeb75f819a6b5f7d24226f77c9c79f77afab9f776b1aef7730e3ef7606ea5f75d66d9f7505da8f735c4e8f71a69b3f6ba7d8af6aa6536f6aa2503f6897bb8f6816546f66b9c5ff648a203f641407ef62ecbc5f5f35dd6f5d6e317f53f35c5f5128540f4f5eaf3f4c6bdd5f4abaf8cf46bdd4ff43a779df420b038f3b0c6ccf3a84ecef3a0385cf33529f8f325991af324746ff2eb80caf2d95c61f2303d7ef1fd9710f1e0f74ef18d5fe1f129a4a6f0cfe465f0ae884bf0a3a07bf07a6fc7f04d0909f047f0c8f005b9a7
  | 6, 26 => 0xffe9373affd6dab7ffb5c3ffff99da5bff8cf6e9ff80771dff7532beff6ae09eff492054ff4916c4ff3c91b2feb19fccfe882a67fe6fe743fe5d9a27fe5372affe399df1fdfd1678fdd5ff08fdd0b7f3fdccbebdfd5debdffd023442fc8ab74afc771483fc502684fc42c80cfc06029ffc04ccd6fc003316fbe6812ffbd7a8aefb8ed004fb46f480faae28affaadf01bfaa118bffa9d654e
  | 7, 0 => 0x4813e99046e87f60468c3cd04669a8b0437a77104366f07042d097c042aed3104180719040fef06040f08b9040b7d4b03ea5a4f03dc1bd103b1bf1a037941f8036ec820036d0b2f0365686603100e1f030a502603042a0702d62cac02aca42602a2c07b02a21629029489e60286e997026581c802526dec0245f87f023fb5d002386ecf0213d74202031e4e01fef46801f12dff01eecfe801e7ea9701e6be4e01d9915001b9afeb01b4441e018e7a34018456f40181326d016fa3d40156c02f0152e7f00137bf31012c14d2012a363e011240af010a099500f3b584008b74e70085544000620527003d1a76003ad900002396fe001a638d000f942f000b3eb2
  | 7, 1 => 0x8670f050861ced308616f9c081d2baf0800c70e07faf11307f81a9307f6f5a907caba3f07ca2acf07bd610c07b84c020773083e076f113f076130060759a063072b622f071b7a320716387c070ec0dc0701056006ff967606df303106d8859f06c8212306bca78c06b088a306ad2e2506a375af06945714067b62b2066f010b065a84dc0652bb29062e5eaf061603500602de8c05f34d9205eadef505ce3d6b05b4d32c05b1165505a5f33505a27f1c057e2e4a057100da0561ed07055690d4053a6551052f9278052ae6c80522beaa050d18b6050a7ace04f8514204f1c6e204e6c6af04d76d4404cd33a804c748c404a191a3049e3d7a049967360496b77e
  | 7, 2 => 0xcde47980ccc884d0ca272a30c8a7ede0c84d7b90c7f70ba0c715bd30c7131860c46567f0c26e6820c0d3fea0c02c88b0bf7dcd80bd542150bd06d2b0bbae7270ba5f0f30b93d6920b92b8b20b7ac5ea0b7a5e6b0b6f856d0b6188e20b5c9bee0b4ad0980b43a3a30b3ca8910b3926ab0b17f1880b077acc0ad8943a0ac4d2760a8b8c7c0a424b550a3c7db00a302b2f0a24d2bf0a2435ee0a0748ce09f82c6209c05d1b09b617db09a165ed098a5ed209725a8a0961ade3095fa7c50959cf4709562cb90955e7d90951e25009502df5094d5fa40937aaef092da9fd091b47680911da75090455da08f74d9508b0a1bd08a87a52089489c9088cdd9f0874d33d
  | 7, 3 => 0x10f2c3f710f0f9e910ec6cfd10e29f7710d918ba10d88add10d73eef10c8a26210afbdc510a4afed10a0feb810953ae410827853107451dc106df20b10509aae104d64271038565e10159665100bea0c100570ee0fe516160fc345fd0fadd9720f95f4340f95aa670f811a1f0f7c2eb60f7aeb7f0f3dca2d0f0ed3230ecffa3f0ecb19330ec78de20ec5bdc90ec4e1a40e976bf60e90396c0e6329620e38ec3f0e33eaba0e2535d70e12a62a0e1017820dfb86500de892140dce90db0dca56e40dc2088b0dbbfe3f0db848160db01cf80da962760d83450e0d60d2290d5419000d524cfd0d4e22970d18806e0d1695b70d069f180cfed3790cfd4b9b0ce086a0
  | 7, 4 => 0x1458fbbc1455a269144e907414462ed11444b03c1425d7d21416552c1414789e13f4a35413bc77b413978cb6139400fd138ad7bb137d45f7137b9fb6137a32a11361871f1313f84a12f9a7e212f933d412e5844212bf364612b0040212a57a7d12a308b6129d8cf412997e94128f248d128ad0e81289f3e1127afb3a126a6395125807f9124b1130124ae2c212460510123d3994123974e01235e090123006d4122544d21219e9f3120ab2af11f3355d11f0b03911e744be11c6d05411bf719a11bb905011afd83711881656116f6d10116b095d116201c71157cc8a1154a83d114ecbdd11463d7b113cf5e711397afa1126a392111149cf1109fa0d10fcf3bd
  | 7, 5 => 0x18878aaf185f64da185d2e691852fa80182186a61818e87b17f37dff17e975f217d8468917d70c3017a3a0dc179edd891791cb291780b10e177fde78176bc9ba17662f971764c5b51748a90117413c481728375317201e7f171b1c06170ab54e16e4704216e46c3016bd4f0016bb30d616ae2c0616a557461693d71b1690687d168f75761678757b1674017b16645f451652c6be16425b66163d4d771633c9c9162ad780162982231613810415fca8b515f84b9515d5f2f715d4fe0015d220be15acb30315993be9158069f6157620cc15659f79155054a6154b8e4e154a00fa1524b1d015144994150c4df914ebdf9914e46d3f14e06d24149a68be14737fc6
  | 7, 6 => 0x1bfd14861bfc91281bf8a1701be89dc51bcb08171bc7ddcc1ba469bf1ba164371b98bfa81b9642321b7d80831b79d7821b4939f41b48ec751b24ab2b1b20d8b61b15a55f1b1455301b088e0e1b008dbd1af6e06a1ae9e1251ada75331ad971f71acbc8a11aa1d1051a9667a11a8b3eb41a8643211a6be3671a3c86e51a37c54b1a321ef11a258da31a1d47951a178b7b19fd1cc419f7b7d819e93eec19e6886a19df119b19dbea1019c7962519a23feb199c5c8a1982fb291973a47c1963311b192446d51923595c1918a24e1914707c190e2d45190de8e01900229018fe08c518f9e9f118e2280a18d4225b18d2a06418cb8b2f18ae9d7118a6aa1b189c3a11
  | 7, 7 => 0x20226a8d201317221fde2f131fab57fc1f9eefc81f947fad1f8a376e1f89dc0e1f7ef04d1f77e8301f76e88c1f67e4401f4c58c31f1f9f961f15fde01efabd3a1ee365461ed45ca61ed3e0f91ebe0ac31eb870a01ea094f11e7576fe1e4476111e393e981e2f48391e24986e1e23c70f1e0e79731e03ec3b1df9e87e1deda2611de2ed221ddc09981dd28bf81dcb0e0f1dbd24361d9e4f391d90e2421d8681721d7ca5601d77948b1d7448371d67700b1d2c70501d191b021d09d69b1d050f7f1d0315481ceb021b1ce9834b1cbd6ba21cb864c21cb1937a1c9d52581c9ae7791c7d5b3a1c641a261c62a2211c53a5f31c461be81c2e7a0f1c112b241c0ea1e2
  | 7, 8 => 0x247be11e24599968244b0817243e6133242d7331241138be24106cac23edc2cf23d7a9ec23d275c823bd0a6b23ad62012392e058238115e42373c790236ca7d8236658b7235f6d1d234b07f02340b88a23375ec3232a97e72327f82b22f21cb822f1b49422bc45f8229e084a229609e22291c0e922802e2e226fb23b2248ff9f2242be39223a138e2223087a2205a5bc2201fff321ed777121d8ea6b21b9b5a021ab317b21a6bc5921957696218ee0bc218996b0214d15632131f8ce212c3d92212725f5211297a42109d23020fc9cad20fbee1d20f6332120e7258a20c8c5ab20bedc4120a76e4c20962f2a207c43282078388b2070a1792067102f2061760c
  | 7, 9 => 0x27d4db1427ca336d27c88cc827b6c3f427b59c2727a6506b27a045e127761849276718ea2766b9bb275b32bd275565fc27359b9d2727c40127186d0e27139f6626e94a3a26e8cc3a26d2877226ce6e1926c4f38a26b7e66d26b4cf0a26b0727726978ed2268caa55266631b6266360d7265e3ef32645c45b2624097b26190b80260d9cec2609209425ee110c25d36bfa25d28bab25aae48e259d72e22590786825899e81258951b32584f4f82560fcaa255e6f99254cb156254521b925415d8f2539e5dc250cc990250aa58e250303df24ff246424f6574f24ef1e5624ec530324d1898f24bd40ea24bad22024b319b224a7d0282494a02324922e7c2485ad40
  | 7, 10 => 0x2c6831372c6362632c5796852c3ff3182c3f1df72c1a865f2c1091a72c0af7842bfc03152bedfcc82bd84e142bb793332b9cf2202b9aa2d22b94a4c12b911b1b2b79c4052b78ad9c2b61195c2b3e93512b29bd3c2afcf5d92af270282ae6c1d82adb2ba02ad7527d2ac9cfc62abefced2aa522412aa213f62a8185c62a56b3392a4806972a1cc9542a08e0bf29f492ff29f319cd29d6956929ca5a2929c60e3729a62f5f298e171c296ffe162955f6bf2932bc37292c1bbb291013eb290c498d28f75ede28f5066628ed486228d64c7b28cbc05828b260ed289f7894288e64b7285b14f2283dd3db281b12c62802b2c427fb4c7f27f19a6f27e3e34427e37f2c
  | 7, 11 => 0x2ffff6952ff26ead2fe329172fddbe332f9761cc2f672e0a2f5ea74c2f51de4b2f4af9112f4843be2f440d772f42f3fc2f228d292f1a83b82f1514a72f0215e82efaab5e2eead1e12ee8dc492ee10ead2ece5cf62ecb2d752ec0a8262e9320ed2e7248052e5cdae12e4c0dc12e4a68a62e42763f2e40cbbe2e3bf2872e39564b2e3853602e381c382e370f902e2ffbd62df0da112deefcbb2de1cdee2dded83b2dd5752d2dc3a4be2dbdcec32dbaf8432db6159c2db5a1e02db549a42d86601e2d782e892d7105322d4993372d3cb7302d38234c2d2388862d0bc64f2d053fe82cd9162c2cb994b12cb351ce2ca73b212c902bec2c7b20352c699b6e2c690e3e
  | 7, 12 => 0x33bd338e33b0ff9c338be241338af46d337b7b0c3372f7c3337068bc3364c91e335e5c6a334104ab333f876d330e8ce23307035d330533d4330291d532fe529132e6cc4a32c413b132a2c6f132466d21323fae0a32340f3632250fa1321924813213a34c3211660231f9f09731d5eeda31d2a9d531cb50ee31c9b43b31bfcbd431b22a7631a6d9d031a14340316871c53147e82331222327311f799e310efa483106be7230feefe230ec1fdc30d04a6f30cf701a30cddd6330ca9cda30c87ed930b386c330ad852f30ab765e30957822308284a83081c0863079e254306ab548306395fe3038235530351dd6301d6b4f3015d21f30071b483005d0f230049b41
  | 7, 13 => 0x38584eea3849c36c382652e537ed3aa137da4d3737bfa70437a2c057379db2413786d3b33776af333770d577376aa075375f26c1374dec94371780cb370fb4c13701f45936f7585836f6825336cb623236bd8e5a36aaf7d736a39d47369af8433694a6013684524236580cd7364ac8b036365ef036303bd8362f3c46362d3ba036295ee93614db1236138400361056b0360713f535fb7bc535e57e9035e212d535c6419635bcdd2c35acb8ac35aba70c358aff073589478e35740574355814d8354d42f93542ca38352f542835108494350c0db7350b58b734eebe9934e3af2334cc57f9346d961f345c29ba344fa1c63413d9aa340b93e733ff7b8833c4c5c0
  | 7, 14 => 0x3c4e19073c3819cd3c2be7c93c253ad33c2341903c19fe0a3c0b13af3c05c0f43bf373613bd288063baf91253ba28c383b95ed133b9395613b8a88b73b618b333b3d77583b28a65e3b20f4e13b13af5a3b0828c43af47e3e3aed81a63adfbf1b3ad91f0d3a9271433a91f3063a8c5cf13a85a5893a7597c03a7581093a61d5e33a5963d23a5128d93a3629563a253be23a23bc743a0612b13a042dd339edea7939d5994639d528d339d39d1539bc277339b4b7b339a6e01739a20edc398b7d96394db56b39133b47390a4d5d38ef99cc38ef8ff238dc7af538cd905238c8ee7d38b70d2538b6553238ae072a38a87e4438927af6389069ec3863b7e8385b24d2
  | 7, 15 => 0x4049124e4039ab1740324f9940250837400176813ff655673ff4520a3ff1e7bc3fecfcdf3fd940e03fc812d03facb20a3fa845bc3f9fc3da3f9e6ce63f81de893f6b5b0d3f59ba2d3f4e9aff3f3697873f2a0d8f3f244d8f3eff32333eeb4ce83ed736b13eb3fc353eaa9d083ea8b40b3ea505ba3e9d74ec3e5c39113e4aa9f33e4a685f3e3ab8943e31a70b3e29456d3e14f0fe3e0c59d23e077be03df1f74a3def6c143decf4fb3de2bb833ddbc62b3dd8a2953dd60b6b3dcc00253d5e17163d5471fe3d4c16ec3d3786ae3d3255c33d27ad1d3d19152c3d00a1dc3cff975f3ceac6cd3ce29e023cb2167d3ca6df793ca6b8e13ca594583ca4bb383c60cd5c
  | 7, 16 => 0x436b740d435575d1434c8eab4344bade4342df244342bb3b433eb70f4334d93e431e97c8431a864342f8011e42f1420742eb6eda42db48ee42d4f16342c4129d42ab83e0426d3ef342695fac424a59a842453a0b4244a5eb4243f117423d86b4423aa6f94239713b422a51ee4212ee0d41f3849b41edea7841eaac8b41e7192141e0b4ec41d176e841cf66a74182ef2441769c50416d77ca415a67fa413970134135b0f1411eb319410b52eb4107d49f40fa97de40ed222740e8bc7940e6b1d340bb633140ba04f440b8976040b56d0a40a04382409cbddf409aa95f409a25fd408f2f50407e1838406be5054068099d4066ac2640605b67405244884049ceeb
  | 7, 17 => 0x46e78afc46e58b1d46d0e03d46cfaf5f46bde29b46b790a646ad0fc2469ef1a94696e3c3468e6a77467fb4c2467db5294672fad74672c771466a4bfc4659ca87463701c44635a153462b784a46146a05460e13dc46000bee45ffaae445f99e2645f82c8545e8b1b345df76e345cf79b545b054dc45974cf545949fd3458367624582576e455f3c3845596f494558f243454fca344541cdfd453f209b452a4fb4452923c4452761ef4506301b4503001e44ed2cc944e1088844dff29c44c353d544ab865244a53519449d6eb344996c4844982bbc448c5536445093b0444c9ce5444240b044300eaf442d989a4405f78243dfc7f443c0204543b31d74437b52e7
  | 7, 18 => 0x4a7e88cb4a7e0a224a6913184a43f8ac4a43e72c4a3e4d094a2ceb5449f5a71649eb564b49e2cdec49cd08aa49b730f949b54c1f49ad2f3749a44d234999d1bc497a843a496f9761492cfd50492936674919a9a7490343ab49033205490321f44900c2cb48fe161748bbacd048b4fa6848ad338a48aae54b4863c44f48612eeb4859cc7e483a4f9c48386d0948319220482851c3481c33be4809db2d4803938847ecf41a47ea047c47e8eac347cc3ed047c9f46947c97e0347b4932647b080de47a1c9424792364f478c383e47846df747750fc5476c8b46475663b84748bd3a47350d1d472437a6470ff313470efdd5470bb4e246f90e1646f64a4646e7b1af
  | 7, 19 => 0x4f1de1f94f17960a4f17640c4f14ce464f02f4984ee87f184ed9c2424ecf273d4ec226ac4eaaa7db4e62d7ef4e5b2acd4e57f1904e57e20c4e50e28e4e4e69874e2e8f604ddad1664dc618714da9bdf34da329b54d8989234d83ef004d6873ae4d57f73d4d4c33534d43728e4d2514164d1f79f34d1e106d4d157c054d0639b44cf32abf4cf2f60b4ce4d0714ccb1ad24cc8b1e64cc7e6674cc3214a4ca7e78d4c8fd8164c7a18254c546e094c1c14ca4c16c2994c027cb34be54fff4bbd1d524ba3ea214b8e17104b8d275e4b8059034b78f6b24b6191ef4b22eca14b1ec1ab4b1908f64aed05224ae0fd0d4ad64e5b4ace508f4acacc244ab828274aafcb1d
  | 7, 20 => 0x53bc8a1153b8d73453ac26a5539a64c953933441535b4b43534f07f15332cb2452fc117652ee54c752cb008052bd0dff52bcf66052bcf49e526de65c524c94f25241c2c8520342c951f6295751f15a9851ec2d9d51e8a30551d58a5c51a879ff51a5cf8651a160da516e4b70516b98f15166f95d515d778b514d20aa5140282251323e16512d7b9851240f36511ec2cd510ca20150d0dee250b97c3f50a99f88507f185d5079cc1c50708d15506fc2195052e46d5032075f502f25895016d0e94fffbaa74fff74934ffcd1044fe556d14f97da9f4f91dfec4f774ddb4f6886544f3b53c44f3b524e4f33e8704f2f0c314f2c579f4f29f46f4f25fbfd4f25c774
  | 7, 21 => 0x57b343ed57b335ff578d65ed57821c34577d529f576420f05759f0725744ab3457321e2d572eb426571e7ad457132525570a82de56e712c356d4197e56d31a5556d19e0956d1817856c52db556c1f1a5569e4ec15697f5415688b6c6567d4f0c56727315566cd8f2565405a1562dbcd35628d7aa5621c2c65611ef1d5605deac55f643f555f62d0955f566ee55e66e4755aff55a55a74bb155a36a4a557e90f155779e6455630d32555e39f2552964065524aec2552174855509b38354f6987f54f4447754d4480c54d3c820549ad10d549173815491319c548e0b25548af063546e255354662787545b4b655442b1fc5407a5f05400efe553fa33c553e64f5f
  | 7, 22 => 0x5bd1b6cd5bc9739e5bc3a0d45bbcc1815bab043e5baa0e005b98e7375b78eb4d5b710a7b5b4238515b4050f75b3abddd5b38e9cc5b30468e5b20e5df5b19a8c05b0b615c5b094b405b036fe95ad73cc75ad1a2a45acff26e5ac030895abf646d5aacaf555aa230855a962d765a6ea83e5a639d405a60cdad5a4066c15a2620b25a07333259f0353159cd9ee859cd5efa59cb3a3559c8a2cd59b3872c5985ce775975486b593b7e49592b7d4e592b43035922f006590f73fd58f7ba2458d2fbde58ce74df58c6e32958bbc7b358b99cba58b3c94b58a9a9fa58a47cc95886f161587e18dc58390e63583413fc5804757e57fc72a457f2cb6f57d2f4ad57cc393b
  | 7, 23 => 0x5f4c23215f49db245f492fc85f47e5275f32d6bb5f3179515f2dd3545f146bb85f12c5cf5f073ceb5eff2ce35ee7aeba5ee54a8f5ede3b1b5edb84995ed5d1ec5ecde26b5ecc527b5ec3b0c05eb5f1455eade1645eaba23d5e9dfbc35e72f88b5e4bf7245e4b9d785e3c39685e2c876c5e223e065e01a2ad5df3225d5de894da5dc59f925dbe054a5db86c555daf87695da1f6425d9c7c465d8fcf515d8281355d5ffb155d51fb775d44d9d55d33b3275d2632555d25310b5d1fb0fc5d0dd9a15cfdbab05cf04d7e5cbf2d035cb855cd5c9c204d5c8120405c62d7785c5278305c4fd76e5c1cab335c0c80985c0438eb5c0135fd5bf12b635bed17245bea7183
  | 7, 24 => 0x641217ee640dcc6363fab46e63c702a763b249c4638eddd56382179a637cbdfc637b2bce637275ae636575e0634905ee6330c95d62ffd294628b70e0626091a9625c482e625a03626257b1e76241707f623bd8296230178b6223ab0c620e61a161e8188361de88cc61a903996197836e6180fba9617af68c6156198561477ca561241654610477b660f96bd360f5419d60e6f86560dfcfa160b75bee609fa4c36069c33e60547dfd6030fac4602f41a56028e3ef60256a6860152604601192065ffde4fa5fe8ce475fdeca7b5fd75b715fcb3bf75fc7314f5fc593cb5fb1169f5faf29f35fa1d7095f9fee385f9e44b15f8dbd7f5f7372525f663abb5f56f97b
  | 7, 25 => 0x6879f8f86854d16d683ade616838cfc1683210aa683162b568301ca36817f2e86800646467fbbbf067f3275067d9e66767d848e567c50c7567b82fd467b67b24675935dc6755aad56734533e672eb91b672a630866fc4dc366e9d26f66e4770a66df86ce66dabefd66c51b6666ab9a29669cb37d6697f9b7667da85f66568e8b66446024663d80bd663b2ab8662780766624dab1661497b465cb9feb65bfa38865bd2d7365ba22ea65b472ac6589244a6584ee1c657157c9656a0a3265614a9665450ffc653fcf45650631cc64f77d0364d13ed864ac29b064a994ee64a8bdf564a801fd648aaef3647e0ab16469cd2a6434b0e8642770ef641fb107641ebff8
  | 7, 26 => 0x6bf464816be599586be400ff6bdfff356bdfc04c6bda9c956bd479696bca78156bb4ccb86bafa0406ba835e76b984e0f6b8b87866b8255ba6b7b63066b548a8d6b4ee27f6b28494c6b1adb686b17adff6b1575766afd9c976adf27826ada26b06ad3bcff6ad399066acc4f146acb7df56ac6a5ca6ab6bf1c6aabec436a6b1e576a4f32e66a4c4b956a3e20c16a3325146a04227869fd394369e06b1469db161669d6f1e469ced3e469c6f08169bfbc0c69940a746983f9f5697b827d696f3269695a7928694b7c89691c11fa69139db26900eee868df3dc468d3048268cad8f368c8ecd468c8bcec68c2c19a68c0865a68ad408668a4c85c689629a368885f98
  | 7, 27 => 0x703d473b7035900c7032dbee7021131a70171cfe70124c48700f1f326fb3a21f6fa93cff6fa3d4f26f6376e36f33c4a26f2eb4bd6f28686f6f1851fe6f1495b86f1187116f0dd74d6f079a236ef7ff9c6ef12c236eedede86ed137116eaea3326eaaf68c6ea9d5766e9785556e92ae206e8f53fb6e8a02336e44124e6e1415a96de46d6d6de244916db0b0d76da6a4ac6da1fd8e6d92637f6d3f6d076d2a4f7d6d13fc826d077b0d6ce69ded6cdf2d296cd304f26ccf86036cce92926ccd06e16cc7ba786cbbebc66ca5dba36c928d0f6c90f3416c898bdd6c86b5276c85b4bb6c715f996c36ee496c35a5216c2e16196c2590726c19ed3b6c05beb26bfd1d4a
  | 7, 28 => 0x7507077a75040c0d74f6c9c874f49cac74f3251b74ebc16574bd1cf474bcebf474aad99674a4a246749ee5f9749e6ddf7489df4d74762d21746fdad4746d858b745792e9744ceb6a7423e5cf741af8a27412e93974007aec73f661fe73f04d4573bf1d6773be6fa673aac97c7386986e737bd67f7318f3987308ebd072c5085c72bcc13272b66c1e72b0f95672b084a672af8084726adb7a726abe06723c9f547215e2c971e1ad5271c0aa7271bae6c871b4a6ee716ee967716ada317150520a71300acc712c99ee71261ea2711f796770f8194a70ecd52170e9af8c70df791170d870f470b157ab70a57cd9709f902a708cfe0670888a9d7059c7a77047929c
  | 7, 29 => 0x78c6012178ac5ad278a13e1a789ba3f778995a977893b3ca7878b3bd785cd9c378331036783072f47820a017780bcf2378007b5c77e8bee077d0e0c877c76deb77c3e23277bdf57f77ba69af779d40537798d593778ca0c2778593cc7772f1bf774ea5fd773c7282773996557732c069772bb1037727da0b772424347704e5e076f623d476e948a276e310b1769134047683de70768085af767e1ad07673161b764887e67630da8e761336eb760a50fa75e7c8ae75ae84ee7597e4a775891a767584978e757021b77566f8ee75616449755fe085755c78667559b272755975717530e70475262574752075a7751ca8337516c1427514b522750c83b375078476
  | 7, 30 => 0x7d2315747cf5bf227cd5500f7cc2ead77cbcb1127c880b657c863b007c70a0d57c6655497c5b0cd97c5659987c54982a7c3aaa1f7c1c0e0e7c142c4b7c11eb4a7bfbbd587bdfad0f7bd6deb97bb3011a7b91c5f27b8550fc7b8384857b73a0627b6e8b767b5ce0047b47bd517b46ad4f7b40c3457b39fb477b2079da7b0c6d6e7ae2f3b17ae1133e7ad6d8b67abb2e1c7a96a5d07a60bc767a5451317a47dc587a36d53f7a0f381a7a0f105479fd16a079f9362a79cbcff679ca83a079c43d9b79b598c7799c1a08798e764779763b0a796223a47958906979447811793dad16793c91de793afcc3792abc317929cf3e78fb2d2778f40ed678e5b5bd78e57a41
  | 7, 31 => 0x811afeef8119187c810a424180fd586d80d16d4d80c9ede980bfa71b80927b6c806160a78060c14b805a776380547b2e804559a5802d6227802422ab80231be9800ba7f4800aed137fe3d2f27fe2ff287fd6ec0c7fab0de37fa9dd417fa248627f8c40fb7f760c327f36053a7f21687a7f0e6d8b7eedd8e57ee7933c7ee409477ed98aa67ecaf2f37eaceb507e9ede727e9e05777e667de67e6356487e5bfd617e580f057e4b9bd87e4b32287e4333c07e3cccbf7e2597177e10d8167e106d4e7e07c3e57e01fee47df04c297dec72947dea789d7ddd46137dbadd437daff5b87d9fa6bb7d95d25d7d9312507d7a0bfc7d5f95757d50439d7d42a0747d279a80
  | 7, 32 => 0x849da03c848dbd20848538f184804b128470bf14846ea1f7844c4ec98445f992842d292e8429b8528426d63e83f00f2683e6545583c7015e83b811f983a49caa839a73408398ee7d83887a698387acad837d080b8369fcb083586fec834d6fbf832b8a8d8321f68583119c9a830400a182ee20b382e9100582e8ffc482c8f28c82933e928292ca1a826e13118264e19882644af0825e42e7823a0987821c6e2e821427188213072b82108ab581fb04ab81dd8a3a81da6b1881d5d3d681c72a5681b8770f81b3b8b781b2ebc181a52f97818ab901818983c2818095d8817f6b0c81753235815d6a578151e1bd8151b613814f7dcf81419193812de5c7811f73cf
  | 7, 33 => 0x89cc1dbf89a10b438998492a8986dba9897f69498977946a897264798971a9e28955b526894dc3658941b439891e305e890f3a23890e0bde88fd3fc388dec57a88ae60cc888d5de08845dc628825a996881e8e3787fedc9287e63e3687d2301287c20b9287b3dce587a2be098798d537876be149876b27e9874b3b018739217e8726ede3871daa5d8714cff2870f6d0f86ee2cc986dd4a4586d6e71a86c0e8de86911689868363968633f661862058eb86175bad86154459860b565485f82a9185d1301f85c9909a85bd6c47857e611a853eb39d85233cca851d27f485182a1484f781ab84e8fb5d84dd2c7a84d9459984d91e9184d89a3d84b819d784aa8c6a
  | 7, 34 => 0x8e32d51d8e2594188e13d3258e108ad88dfbad718df0b4168de8e39e8de596ff8dc0cd2a8da9ed1f8da22fb98d9c7d0c8d84966b8d5677038d562b1a8d561d718d46197d8d4345ad8d1e122e8d12a2448d0da05a8ceee29b8cc9ffa18cbc4bec8cb9cd7d8caec20b8ca747088ca6471a8c8f40aa8c7d8b1e8c40436a8c18a6978bfd68748bf5344e8bf08a478bdae7b68bd8ac7a8bcdb4c38bb445268b955dcd8b8476978b7bf95b8b754e3a8b678a828b4648be8b2b8b4b8b0c6e8e8af5f2288aefe1048ab9a0538ab0ef748a8e20288a7b2e9d8a7754148a6c729e8a62ab5c8a3ba5cb8a384ba68a2132ca8a1449698a031dee89f9379f89f4f7b589e76e68
  | 7, 35 => 0x9275ae4d92703799924c698d9221f854921592c39209863c92050adf91edaff891dccaeb91bd808e91b516c091b22e3c91b1d13291b0bc15918f45e291866533916a070a9168d1099159e28a91440eb59139af71913533249120344b90fd66b590fb823790f4fc3090f213cf90ef620d90e3233690e1580890c14e079091b67e9089837a9080e23b907e8931907c190b906ec9f3906930f69056441990533c2e90296d0b900be4cd8ff80e698feecd448fedf57b8fe820bc8fc016f38f924e498f89ad238f7369fc8f500f058f40af6f8f3e974c8f2139b78f14ea458ed83d268ed503768ecd04fc8ec1eb438ebc51208eb8e7878eab7c6f8e6541478e58782f
  | 7, 36 => 0x95d0515695c04b6995b807ff95b07d8f9576c8b8957666c49573aa9195708372954f7570954c9afb953782fe9533eaae95339330952d6de8952c26cb950873a194f470c294f176a794dd83bb94d7696b94d0b4fd94badd4c94b23c4d94abb0a894ab9b2f94aaebc794a4002d94898dc094877a5a94743e28946c4502945c1547945943fd945630a794548ea1944fcf6a94304e7d94240860941af7be94086f3993d37cc393c1ae9993b7ed1393b2730693ae919e93a27af19393b9349390daf7936fe50493547860934ee8709344c83d933405ff932e8b77931b7a19930fd6309301e5e792f84f8592e65c2792c5986a929f5b7d92913a81928a98289282221e
  | 7, 37 => 0x998fe5619985cc73995bc745994bb493994189ff99402aa7993c2c4399116102990d40e6990b40f498ea836e98e3f34598ce803f98cce38c98bb4e6d98a9304998a09e5c987f9ee29875bd0e9874ee389873d7069860c4f3984dd6f4983f159f982251d2981debeb9810e9c997ff703497f8245597e75fac97d3839b97d29f6b97d19a9497adb680979913b697838a5c975d7894975473819723fde29713b443970af10f96fd8f0a96fc24a896d4a51f96d24e9996b2c199969d762e969919fd969365a29688c7af967bcd2d96732754966de853966475f9963e33cc962a7e2f9629d1cc961cec0096086e2a9604b37195f8fd3c95f8b48095d9faae95d0c861
  | 7, 38 => 0x9d7acecf9d7798c79d616eba9d36a0b99d298d839d27ee359d2703289d267c399d080f5c9d07bbfc9cefd9f09ccbdcf79cac26529c8067c59c68a8ae9c50724a9c42fe779c2b54e89c226f209c20ba0b9c0d85459c0c0f6c9c0698879c00a9319bf76e079be267309bdaecdc9bd202a79bb3e4be9bad119c9ba481709b776ab39b748ee49b54058e9b529d2a9b3907119b336cee9b294c1c9b2897519b206b459b20668f9b1884eb9afed2cb9af4c1399ac9e9199ac3c86a9ab80b439aab59479a98ee209a65e4d89a47d61d9a4530589a418e8b9a3e8d629a3c7f619a32b8849a2ef66e9a21d90d9a199e6f9a18e3d899f8737f99f429d399ec2b6b99c543d2
  | 7, 39 => 0xa1fa594da1ec1f14a1ad26b9a18db113a1207bb2a11c39d5a114ab09a1104634a10c774ba0fe9fafa0f8da6ea0ef1528a0ec4a79a0e53ec2a0d6c568a0cfff94a0cabe53a0b76743a0b300eca0b2e2b6a0951f51a08684c1a0823d44a08191e8a07dbe17a077ecd0a0707db3a0663574a04983a7a021e1e1a01a351ba010bd219fec934d9fe678fc9fe2de3b9fe0f2439fdce5ca9fd32eeb9f7294189f5334059f4f35bd9f3a04cd9f2cd67b9f1d3c9a9effba819ef6676a9ee8985c9ed04dd79eb586be9eadab5e9e2ba3969df82e969dee079f9de5624c9ddea4409dd5ef3d9dd4826d9dceacd39dc405c99dbe280b9db982609d9ea6299d8a1a3d9d7e2a6c
  | 7, 40 => 0xa57c8976a5709e29a5602802a55c7f10a5002e93a4eaabe4a4d70be6a4d1ad52a4d14b3ba4d03879a4ca27bea4c48d9ba4ac64fea48f8961a45a5d68a44fef5aa44b42aea43b26dea42d2410a3e874c7a3e7797aa3cab72da3c785e2a3a2eeb0a39c6dd1a392f64ea3880671a382b5bca37d0513a3791504a36b9f3ca368e77ca36518ffa351e35ca3470b85a32cfbdea30ae3dda3079010a3045d56a2fcec92a2f0c45ba2e1a3c2a2d1f08ea2d1adc8a2cfe58ea2c7260ca2ada96ea286f068a2861361a285c887a27fdec5a272aff8a271749ca26d2ac5a264ba84a25747d6a246f7a6a2438e8aa235ca80a21d984ea217a692a21775daa20c17a6a1fd7fb5
  | 7, 41 => 0xa969c4d5a95d50f0a93ec7f1a926ab39a9171f6fa9171bc7a91443bca913f41fa90e2ddda909ce2ba8fa9763a8e2d541a8d8f196a8d484b1a8cbb26fa8c8062da8c0e044a8b1c743a86eed6ca8682558a862c528a85f0552a845c498a83415e5a828cec4a7da1ef4a7c54840a7a83d28a78cf14aa77cf9d5a77aa353a776cf4aa7738cd8a767e93aa7624f17a75d3cd1a755746fa74dca35a744f8eba73d5bc8a73c9411a720ec5ca6eb58c4a6e99af2a6e2517fa6dbea99a68d68e9a64a1466a63ac0b9a6373036a61b55e7a6183ebda6090e55a5fbca9ea5eaaf47a5df01e5a5c94e4da5bef3c7a5a5dcd8a5a22f4aa59434d6a58f3f0ea5863879a5827ee1
  | 7, 42 => 0xad64ef9bad64b097ad5e321aad49b8e9ad459974ad3e3707ad1fdd69ad1c631fad153a82ad12feb5ad05cfe8ad0377dfad02da35acfcde42acf20734ace9014bacdaa576acaabff9ac9e31c0ac88ccbeac818863ac66474fac2fc849ac10372eac094b94ac009b88abea22bbabe99750abbb0841aba666e7aba20d2eab8fc2beab75f702ab59ebfcab3842ecab22869fab0e6ce1aac11de2aaa63debaaa4b911aaa15e98aaa028cfaa9caf96aa9c7e18aa9bfc41aa8fe3c4aa8c0612aa7bb80faa736de9aa671fe0aa54741aaa36d31aaa309e2eaa2a2bfdaa081e55aa078862a9f8e87aa9e84793a9e2a7eaa9db29a8a9d1046ca9ce8bc3a9a41415a96a419c
  | 7, 43 => 0xb0f99b7bb0ef69c4b0e19f1fb0c49006b0b8cfd8b0b08befb0aae014b0a97cc3b0a7a10cb088a46bb08635f1b06ea09fb06bf381b06bea1db0502ee2b04cf7d8b04cf2ceb042ac17b02cf783b0235182affb2956aff458daafc4da4fafc453b2afb92f6dafb03a38afac263cafa539f8af977365af856048af84bd7eaf76d8ddaf6975a2af61c448af5a50eeaf4b2f1baf416d49af3c55aaaf376585af21eebaaf130d96af0047f5aef1b74eaec764f3aeb17333ae96f649ae7c4351ae70efa8ae67cb16ae4599bdae37c221ae315433ae198bd1ae02a2a9ae01262cadf47329ade52d54adcd7f17adb48405ada902dbada035c6ad7dab02ad667839ad65b4cf
  | 7, 44 => 0xb538dd0cb52f5acab52ec41eb52b426fb5163b8cb5163334b4ef6c2db4e41767b4d019e4b4b303dcb4ade145b4a255c8b497db3fb475b9c0b455b8e8b44b1fc7b44585a4b4456a71b43fcc8ab41fbe4db418c670b40e968ab40a35a6b40a31fdb4074692b4073289b3e9e24fb3d6f871b3c1bedbb3b391c6b3a874afb3a5bcf0b390a04fb37a923fb368db64b32ec332b2f6880cb2f5a52ab2f52287b2e2b903b2cee9f0b2bd6e6ab2bb5571b2b4693cb2b1bae6b280f297b26d8e20b2630033b2440993b23e8779b1c59d02b1af855bb1af6c92b186cfa4b17fcd32b15e82aeb15d1f38b159753ab157bab0b146b34eb12967bbb1197b1db10eb724b0ff359e
  | 7, 45 => 0xb9b832a9b99cd2adb99a12a0b98eb0a6b97ae584b95ff807b93fb5eeb932c2b4b92a7bcdb90fe7d1b90281bab8d8b9adb8cbafe9b8cae211b8ca6730b8c615c6b8aae48eb88bcd3cb874d4a2b864b4efb846f939b82ecd41b829ea9ab81ddbbfb80fcaa1b80cb6eeb80baf89b7ffa20eb7e9983cb7e346f4b7d28059b7cb66cbb7be4ea7b7b75a81b7b67cf0b782702ab77faf9db77e5c46b77a157ab757523db74be034b71ed226b7125cf6b70965acb701d5c4b6f5e563b6ec54b6b6e7ad52b6d6a981b6cb0a01b6c17c96b688b6b2b68466a5b6816590b65f8057b641e214b63cc3d5b61bf7b3b5ed2718b5cf2a48b5799b68b56178b7b5599f3fb5543dd2
  | 7, 46 => 0xbe6e083cbe517186be4ba9b3be389abebe27d5dcbe2658c5be0e64f5be0db22fbe03ab23bdf51332bdf1f38abddcc9dbbdc160eabd9170d2bd8ff7a7bd88e752bd80a14ebd628365bd5bed20bd55a905bd4f5fc4bd42abf7bd2fb0a8bd07e5cfbcf9fecdbcf9803dbcf31befbcf161f1bce89c2fbce1ae17bcaf8ebebc9dba30bc954224bc8cf97fbc7e183ebc4d3d1abc2e9284bc2915bdbc24a3d6bc1cd63abc19755ebb9d3695bb90aac1bb8c36f0bb5f8806bb368841bb341702bb0f78abbaef8101bae02bd9bade8a46bad6bebfbad35d63baa4dbc2ba977764ba91dd41ba74b951ba7058edba645366ba5c08edb9f98796b9f1545ab9ef394db9e302ae
  | 7, 47 => 0xc1d274e1c1c13668c1b7211dc1b35342c1a83fccc197574ec194e057c19324e7c182ff15c176c26ec16a5751c1583d87c157e5a1c14407a3c142aa2cc1408e01c13c596dc1361e96c1178695c1173313c111ec72c0fb52d9c0ee4f52c0cf2bacc0a901c2c0a244a0c0842baec07ae8f3c07a4d2bc05ddc8fc059538ec05137d8c04de839c042dde5c028203cc0208daac0186175c0035513bff6ccbbbfe61ae9bfdd6806bfd49acdbfcbe9d6bfba879dbfa49b12bf907125bf72aa15bf673065bf54d4fdbf471891bf1b768abefbf0d3bef7b274bef4a727bef4800fbef2ec43bef212cfbee857d8bed82c2abed71a17bed61e51bebeb989be8f5d07be7047f6
  | 7, 48 => 0xc5b14c56c57bfdc2c56dce6ec5666c1dc54f72cfc53215d6c51e3eb6c51db78ac50378ddc4fce27dc4f5fc8fc4e1a3aec4b9451ac4afa9aac4ad2c7cc499c2cfc4955401c48f1f9ac44c57bcc43d73d8c4029391c3fed97ac3fe2e1ec3f9cd00c3f48906c3e755cfc3cd7b4ac3cc3458c3c76ce0c3bfef22c3bfee3bc3b00725c397601dc36559b2c3610516c35b7a15c3591595c3582564c342b6e4c34226b4c3363b68c33061adc3244c6ac3213336c310c9e8c2ec6b33c2eb818cc2e60aa9c2e4223fc2cf1a59c2ca99acc2c6aa91c2b9f244c284131ac25ab6efc24f10d1c245a348c2366600c21c0318c2168236c2154401c205523cc1ed77bfc1e05644
  | 7, 49 => 0xc9cfbc95c99db43ac98f0e81c97f5557c94ae421c935ca84c92ea38fc929ca8cc9288639c92275c8c8ebb94cc8db32f3c8c8d542c8b01e2cc892c33ec88d8504c889d9c8c8839d21c87b50dec8569081c851d88bc8376c26c829aa20c82745a5c8227265c7ffc18bc7fe5f07c7ee3a87c7e5acf8c7d3ec06c7d31d26c7c34706c7c2d098c7bd36fdc7ba6592c7b2433fc79b821bc7952b5fc7938eacc76022a3c747a90dc735c88dc7107581c6e4970bc6d245dcc6c781b2c6becf75c6b63849c6b03a38c6a6dc7bc6a17925c69bd5c1c68b32a5c688fd4fc67d0fa7c675de9cc662900bc6451af4c63ba052c6209712c615ef36c5d111bcc5c2f3a3c5ba67df
  | 7, 50 => 0xce19e4d5ce0d2392ce09fbb9cdee16cacddee681cddac69ecdcef411cda9dce7cda5d6c2cd61dfa6cd5f43d8cd4f4e2dcd29f485cd201a81cd1dae68ccf24eb6ccee755dcce42044ccdd34aacccdbfedcca8d914cc80608dcc7a70e1cc5e8189cc44708bcc42a779cc2a6995cc248b00cc1ef3decc1cc4cfcc197d34cbee9955cb94414dcb94262dcb7f00a6cb7dce3bcb650cfacb55d218cb4881f7cb24c65fcb2305b2cb1fd088cb0e3116cb0951f9cada8124cad9d907cad43065cac48c04cab16ccccaad8994ca8bbc00ca82c381ca77fdccca6d8ed3ca63f17fca47fd74ca469dc7ca1f7ccaca0b673bc9fa5055c9f5b387c9de591ac9de0c76c9dcc0d1
  | 7, 51 => 0xd1d13a9ed1bb0027d1a6bb8cd19980bed189e186d181c2d0d1608897d1550df5d13e48a8d13774d0d12c26f4d12b65a4d10da2c6d0efb084d0e187d3d0cd9f85d0cc7bf9d0b3cdeed0b1bec3d092c93ad07c2446d079118fd070a0cbd05c86b1d05a5f55d05a55a8d0579fcfd0243d5ed00f5a6ed001c57acfe91c5fcfb24bb4cfac249ccfab2543cf971c36cf848a1ecf7f12cbcf48ecf8cf1e5e24cf1ca5e8cf16e797cf11d30fcf0958cbcf01a415cf003bf5cefaa23bcef9ac11cee0e03bcec6fffcceb9d1c5ceb8e2fccea79fe9cea4d38bce96a107ce8ef0d0ce880fbbce77e19bce630649ce5f5448ce5d6c26ce5cd508ce530e2bce4b11e8ce20ce0a
  | 7, 52 => 0xd6247dccd60b918ed605620cd5bc61f8d5afc626d5a15106d59aac0ad58c5385d586b753d5811d30d574f949d56cf526d551c604d551becdd5483df8d54504a0d529e0a6d508efb2d505a8f2d4fb2f6fd4c9107ed4ad756ed4abf0a7d4922b45d4648965d45fdf31d453dc39d43ce2ddd41a51f8d40925d7d3f241d6d3e78c18d3d7c4ecd3d2e245d37497c9d35a5a74d357629ad3519551d340dc37d34075d9d32013a0d30ad2e1d2ed9c8fd2ed1c62d2e72960d2e2bb19d2cda17cd2a1dd42d29f5fbdd2866817d27d958ad27710add26dbc1cd263297cd243b033d2397591d22d5e50d2286824d227c42dd221b1d9d209ac46d1ef027ad1d685d4d1d3f349
  | 7, 53 => 0xda3be65fda395c1ada33c1f7da126251da0e503fd9e87696d9e19269d9dd1794d9c6327fd9af28c2d99d2c1ed9999c72d997f26fd9885f0dd987eeccd982d868d9807acfd976a3bad9635ab6d95a16e2d9465e5dd93e4440d9247de1d91d964cd907a579d8f91281d8f1a0e2d8b5a1c4d8aeec4cd8a9530ad89078a6d88f3405d86a2937d835f12ad820a93ad81723b5d805faadd7fa4ff4d7f67019d7ddc6e7d7d69297d7cdabf4d7cca741d7bcdc04d7a2a6d1d7925d8fd7808d77d77bffb4d771225cd766cb09d73eefd0d70c61a4d7087fb1d6f113acd6efc017d6eded23d6e9b7ded6e72525d6d0c055d6ba5b7dd6a61e2ed69f5151d6539c6ad63f0b38
  | 7, 54 => 0xde286f68de190748de069364de00ab47ddf163a4ddcd6953ddc4313cddb66448ddb61558dd9e5f23dd8e447bdd8ce6e8dd862412dd7bdf4add6ab93ddd68d034dd63e68cdd603b62dd5a9d66dd1a2feddd1530e6dd025934dc922a0edc914039dc8de5bbdc8a1186dc61c38adc588022dc532b99dc4e3703dc2d2359dc23e09edc10d005dbfedf7edbfa08f7dbdbb761dbcfe76edbc98555dbb988d1db9fad35db9c2e8fdb7d9278db65db1bdb5db16fdb545335db52d2b9db4aa644db2fa328db25667adb11f29fdb11191edb0905dddae924a2dae77d3adaca700fdaaae2f9daa88553da8cd59eda88d9b9da728199da690217da5738a9da3dc1a6da3daaba
  | 7, 55 => 0xe29f47cce2783b71e25076d8e248b472e247d5bbe2409f6ee22df697e21f7c9ee21bff57e211dfbde2101acae2025b6be1f45c37e1d569d9e1c9b9bae1bee6e1e1b908bde1b88032e1afa57be19f9880e175421be15bfc46e12c1bdfe124f56de0ed900ce0d90d5ce0c7d67ee07617b2e0698b13e060844ce0280145e020fa7ce0119b11e00a163bdfeec3d5dfea71e2dfdb9551dfb7829fdfae7184df7b7c80df7b1059df726d23df6a1416df6864a4df5cc94adf59dcfadf589893df496c62df479d1edf3e4fb4df32953ddf3007f0df27f52adf21e6f4df0e515ddecf2063dead39c3dea0c6aade9a01e1de90dca2de808491de739157de548a64de51d54e
  | 7, 56 => 0xe6c7f79fe69d8832e684d646e68378cfe67d2810e67656eae6728f5ce6652250e651cda1e6465abde61bcd4be60b7b7ce6006678e5da3af1e5af0197e59eab32e58c8997e5781057e56ad96ee568c76fe55f2cb2e54a6f13e5340587e50303b5e4fbaf0de4efa1e5e4e27d3ce4c5a6aae4ad0cf8e46d7f4be46bc948e4500af4e43f0f33e43cbf76e4354eb2e4244889e422da50e41ed922e40bff37e40a71cde3ff882ce3f1b9dee3f1808ee3d2436ee3c6c244e3c4f2d4e3bdf52fe3b4f8d6e3b10d94e3827000e36e9bb2e3520cc4e34f4c9fe349209de333633de331ab84e326f97ce3213748e315601ce2fdad5ae2f1eddae2cee737e2bcc23be2ba2270
  | 7, 57 => 0xeb3e57d1eb18667beb11dce6eaff97f2eafc5bdceaf70572eaeb4ef6eaddc874eacb0611eabc5009eab59aa8ea856704ea6a0510ea5f0d59ea5831b1ea52e210ea397770ea331ad6ea2545c0ea0d19b9ea04ab24ea00afdee9fa5b95e9f5cfb8e9ae5fb8e99a1021e9846cbbe9602168e9506233e9083b83e902e019e8f7ef56e8f06f8be8e4afd6e8bfcc22e8bd5472e8a7d51ce8a51e9ae89f8477e8980f1be8862c55e87b451ae849ede1e83bab86e8352de3e82ddbb2e7c8ca56e7c6026be7c5d075e7be4a2fe7b9203fe7b75d8ee7b0556fe79f64cde799cfd8e77734a3e754ddb0e753f263e736a0e9e71f82f4e710485ee7091202e6fe8fe9e6cf39d5
  | 7, 58 => 0xef451a48ef1d8f74ef108b38ef0cc1c4ef035c6beee98188eedd89b0eed7a419eed15eedeec86f80ee93c946ee8bb2c4ee7dfb94ee769927ee6736c8ee5fdde1ee5b2d56ee599d00ee47bcf8ee3e2da5ee2634b5ee1e5d86ee0aacdfedd15fcfedc77751edc1c4e5edb6b01aeda3873bed7d4342ed57f6cbed391aaeed11beceed0a141fed0672aaecffba18ecfe05a0eceaf180ecdaaf44ecd91b50ecd45d4fecb31e86ecaa690beca6761bec8e8394ec828ed4ec79a0eaec769730ec651713ec51f968ec35437cec34655febfd4fe5ebfa03a8ebf2c17bebd8e134ebca785febc4815feb956193eb8f660aeb8e6504eb8078c1eb6d40d1eb6cdb9deb648e4a
  | 7, 59 => 0xf3d75d2af3cf5ec2f3c8eeccf3c7faa4f3b865dbf3a84ecef36b78edf34e4cf8f34e0eddf346bc0cf3173fa6f314fccef30fc2b4f300a551f2f75ff0f2cb4b1cf2c8f493f296e4cef2901cd0f28ebd34f28bdc82f258f065f2201472f21e7120f2184947f1e3c98af1e0c32cf1be5ceaf1b23604f1ae6a2af1aacd5ff1a5b7d8f18fdbfff1834b8cf16559a3f12390a2f10d0a28f0f03785f0dbef21f0b990a4f0b006aef0a96c24f0959883f06eeaecf04e154ff02d1a44f026cf2ff0163306f00db186effcf948eff30357eff08efeefe9d553efe12d12efd89792efd37af1efd04f89efb3a443efa4f10def9b3b56ef99b3b0ef625a3bef56dde8ef49693c
  | 7, 60 => 0xf6dea225f6b6bb20f6a899edf6897bb8f685effff670f248f6681c72f65d984ff64bdc05f64103c5f63bef3ff635c3c0f623b4fbf623a664f61336f0f5e0df5df5d9523bf5d7ea34f5c7bf6bf5b535fef5af4fe0f5a9fa86f5971815f58b82fdf57a6be5f576e558f56de1fff566f718f558206df542941df5379c5df53738e5f5371da2f52eeaa8f528388cf51aa5f3f516d731f5126690f50bcaa8f4f242b1f4ecdbddf4ebf3e6f4e9366df4df2f9bf4dc78f2f4d3c587f4c558c1f4c4667df4ad1c70f49caa0bf49b1b6df4985b0bf497bcdcf483eab5f47fd63bf46e64ecf44ef174f4322c0ef43069dbf42c90e0f41bb078f40d7a7ef3f8c0f6f3f661dd
  | 7, 61 => 0xfa65709bfa64c53ffa5b3341fa4dbfb6fa4968cbfa3e21aafa371673fa1bed87fa051538fa041e27f9e05993f9cffd19f9abdb84f99aa29cf986a9e4f98349c9f977a1fdf973f333f9733f76f96b7769f953fad1f9496ea1f9479c09f90a6e3cf903d1f2f903b9e7f8e2a5faf8dffe03f8df6efbf87811f5f861babef850139ff83099ccf8200f72f813cfddf80f967ef7ebb8d7f7ea1eb6f7e360bcf7d2a29bf7cbf501f7bf5b14f7b7b5c4f7abde92f7a1de13f79cb5b7f78cf64ef77c9c79f77a4434f779cce6f7796b3cf775a50af762807cf75a18d6f7546122f751ca55f744b326f744a211f72f3baef726fe36f71c1bdbf6fa8df2f6edf0c5f6e7984a
  | 7, 62 => 0xfe97be67fe96db49fe95177efe8ac776fe258a14fe1e9e7afdf1ab6ffdd003ebfdd002a8fdbf25aefdb98dd9fdb14e15fd64faa3fd6177ddfd613092fd49f9fdfd3b8c87fd256bf2fd1ec729fd1e5031fd0291e7fd025674fcfaa09cfce43b30fcde9304fcdc8edefcd65917fcd3f7b2fccb5d61fcb9952afcb318e5fc939e05fc84e2a3fc807e21fc55201dfc4a5fa1fc44beeffc2ebbc6fc160cbbfbe0b30cfb956917fb946b0dfb919dfdfb7fd9dbfb72a3d6fb6d3238fb6bc3a4fb5d0edffb4630affb2034fafb14a462fb0eea6dfb03af09fafc5f9bfad64630fac86e94faa952f6faa72ad9fa8869d1fa82e5b2fa7fb6bcfa78180efa733b85fa70531e
  | 7, 63 => 0xfffec40ffff88c56fff86c8cffe806deffe5ab7dffd6dab7ffcd9ab8ffc9d6ebffa47019ffa07cd4ff7a037dff77e10bff56460bff4916c4ff2d8d9cff18cac5ff1242ddfefc71fffefa2eaefeded20ffecddf3bfec46722fec14972feaff1b4feaf5b56fe9ae585fe98a151
  | 8, 0 => 0x133646c7129d8cf412973aff124c098e123974e0120baa2510e395ed1089374c1021eb090f8e0a410f20f6490f1d5d8d0f051f370e7fa6040e490a050dca56e40d8a8f400d3a12530c4ad6240c47b3f60c46567f0c4005c00be67e560be2464a0bd784d00b2dd97a0a6890500a5b279509ff9d2609f82c6209ec042b09e7263909c265dc0907577608f8bf8508a6f017080b922207bba56e079b62fc07682bea0758076a071d21b106e7d31d060e6f2505e3d82c05df011204f2e5a004d12f0d0482b67a04436241043bce24032d96ed02fe19d0029b0f250216094901f0010901e6be4e01c528e901c1bd2e018c6305014070280137bf3100ac025200aad2bb
  | 8, 1 => 0x2324558d2277851c21f19976215748bd2142b78b210bbe8121090e5f20cffb6720c1b64320b37279205264ea203af5be1feec6e61f88311a1f06b7fd1e16cdd31de2ed221d3d21e41d255e2c1ce007f61cda6dd31c8918191c1643161c041e2e1bc2c9921bb2a5121b30b5e71b1afe1d1b177a071b0571cd1ad372131aaed1961a8836711a72e4d01a32f87b1a2d5e58197fa02a192a8b4118fd969418d2a06418c71ebc18c1849918aac52b18aa1d101899f8901862df641859c27e1852fa8017a40256176448cd167d7bc615acb3031511a20714e06d2414d368e814b6b346146339c2145315421440d944143976d714235e8313d38c6413943d7f133714a0
  | 8, 2 => 0x33b8d253332e1e9332c97cc832c7113632a580e7328f65fd32060a5b31b23c413168cea33130017630f99ee030b07eaf30937caa2fff5b602fd69e6d2fd41a1b2f5d6f3d2f2285752ea664d52e7248052dcb47272dbdcec32db7eb482db251252d8469622d6bea462cd9162c2cbd7d0c2bf13c5f2bd79f132b911b1b2b421b2d2af270282abb2ef22aa269a12a7ea5a52a5c44e62a026e9329d2ccb62931a5d0292a8f9828de19dc287a7bd82824c9bd27beb5d9277ac62e2722ed22269fdae2266647cd264e529725e71a2b25ce1c6225aae48e255ded3c24c13b3624bba11324842722245dc335240e2a192407d21e23fe064b23e8a7e92392e058234d9b4b
  | 8, 3 => 0x47f315ff47bacc6847900b54478b489846765029464c7caa457bc461454d151e4541cdfd4480e873447b4e504428d20d4410b94d440b1f2a43d7c1ef43c8c9e143afefe14353bff242603008425dc529421bcc0841ab3229416441e740e5be9b40e3b66640cb6bbe407e1838405b3c983ffaa2fb3fec3b883fe025453fdaea2d3fb9ac9e3f9ec7c03f8a73d53e8418573e7a9e983e4a685f3e2426123d9a91213cca6a8b3caf82653c6834f63c660f073bc3361c3b7d8aca3aed81a63ad727443a66f81e39d8cd56398553d23981a7e739752f523864de483841757c383d58da380dc07237df47b137dcc7a337aa226e376d47343715ab7537101152341dfafa
  | 8, 4 => 0x5931dcef58a9a9fa588b99675885ff44587daa755877132a58381fe3583285c05827fb635822614057750826576420f0574105bd573dfcda56b43d0b5602a50655ef699854fc24f254d61cb2548e0b2554727eae540553ef53faf9e853a1b5eb53787f905325b1ad5320871e5308506a51b0da785036b9444fe506ff4fb223da4fac6af14f56f9b04ee1d8384ebedf344e8e5eb44e7e3a344e7841c34e7274734e2171c64dc88e564d692e1b4ce341604c7350274c5a6c824bf6ee3c4b74624b4b70491d4acd833e4ac202144ab934ff4a7dafd04a65bc5b4a1c77184a08888c49c1acf5499a879c4929236c48b4fa6848724fce48579c9b4852027848456190
  | 8, 5 => 0x67ed2f9e67e38a4b6783308467545e25671f928066540ddd657d56a8656f8fba653b719e64eceb3f64deb78f64c6bb6864ae2a9863fd964463d7ceae63cf378263b4d4fa63b249c463a6fe62638eddd562dbf2dc62db9e1e62d603fb62c95f1562687208623b24a361b389e66158ca636156731161172d576100550860b05f56609dee6c605dfe3a60586417604f3aa1604706c15fe819925faaa9c65f89122e5f67e0ff5f2621695ef955185e749c595e70e4da5e5558a65de930955dcf0bf25d9d2ae75d398ce35ca881855c98fe855c0da6605bf019505bd7b8c25ba85c405b4c8cef5afdfa615a67e03a5a5948495a127f7659c88df75940150a5935d573
  | 8, 6 => 0x7c947bb97c4b94767bfa46ab7b416ea17b2117a279df64a37999066b7946229278e2848e7883dfb0782a6a7a780f72a277f2e11b77ed46f877c3e2327743dede772bf12f76a24de3767c59ef75c25243758878d97552231d74f6c9c874f6c62074da41bc74d5ba7374ab5cc8743d64667413c03e736c9ba3728df882726d28b5726ac53d723e9cd7722fe43e7213fb3d71d3353b71ac25e1716d24c970c44cf770afe2d27037175c6f5caf6c6f5595576e491fec6e35411d6e26a1ff6dabc8736d735e8e6cbf07a06caa68ac6c928d0f6c35a5216bf9df746bc288946ad9f4056ad0c53d6a0b4def6932d35d692d393a6907988e6857154568301ca368006464
  | 8, 7 => 0x90695e7a903aabc590339228902dfc07902715f48fc700288efd84bb8efb19e58ec3cc988e7159428e3a024b8dfbad718df4ee5a8de7c9df8d87ea258d84bf348cf196cb8c4e0a6a8bea5e268b41e4108b2155c98b018c078ae230ab8a6f076089cd0337899df68e897989b3896965338941f0838935535e88044e2f87e0054b876be14986f0e71386ea783886da727b86175bad85850d5484d749688400d84383ecc2b4839627498360b0d0835f59f682e9100581fb04ab81867e848118876580edd4c180ecbc0780b3a1558089b15c7fd2d0c97f94d93d7f47c7967ec929257e93520b7e3bde3f7e36441c7dd5e47f7d8f16eb7cf8f2777ccd608e7cb1b2ed
  | 8, 8 => 0xa3ad564da28db265a285c887a20f3075a1ff9f4ea1ac25caa19c014aa17c9ceba154a3a2a1316926a1098aff9fd954819fd2fd379f5ef7b89dceacd39d96544f9d35b99d9d24b1b29cac26529c6f45449c2daea29b01d9119af7a1359ae903249a75d9e09a743d2d9997f71a99837b8398ad6a4698618707977dc478976e426197485f959731b83696e8fc5296dc4d2596626dda95d1fce29592a48d954759af94d0b4fd94badd4c944c7b6294389422941d07ee9406effe93d4b6c09390cdd29364db3e9327b9d693166df59299f8d79295e2a2928fe4919276241f924c698d922ead2d91b0bc1591a29dfc919f6be7919f680a917f29ce9111c02f906ec9f3
  | 8, 9 => 0xb41b55dfb3a874afb356c633b309e3efb2a6d944b277b61bb2630033b1f0f1f7b1b367f7b15d2033b13ed70bb1109727b1091de9b0f84683b0ece74fb0cf4c3eb0cea7e5b00501ddaffe837bafcaa6a0af7d480fae821ee1ae5ecce1ae44d5ecae296409adf18a16ad4c1174acbc24afac4fa405abfc8c8babc8e009ab2916bbab01914daadb07c4aad25016aa916227aa730c10aa317fa7a9ed4235a9e65900a9d20421a9a3782da9765112a93fe5bba9344aeba930bd64a8d16b41a8b03387a855a7caa830f0c1a7204807a6f0c377a6d495b3a61d5513a614c735a5a5dcd8a56fc07da55c94dfa5245eb4a4d14b3ba495496da4779a6ba4695039a3ee5147
  | 8, 10 => 0xc4b9451ac3977354c397601dc38f1deec37ef122c37c6010c34f996dc3244c6ac2dcbc89c257d3adc22b865ec1b1e13dc1a6af1cc194e057c176c26ec166e702c139968dc116e33ec105976dc0eb7501c08cc6c9c066e803c00ab3cdbfc41007bfb70783bfaf091bbf1ea4f5bf0c4241beb8c8bdbea8a43dbe8e029abdc06d85bd8b5b0cbbed5bdfbb7d2cb9bb7ae5afbb368841bab74e72ba72ae8aba58e95bba471f4cb9965a73b983fb75b927093eb9216f1bb8f16927b890b6cfb862392db82e37b5b80de30cb7f52b40b7f143d2b7750becb6f810d4b6b518fbb69bfa62b62bcb3cb61921c9b5580385b5158b33b4ea0a77b4e41767b484c8f3b47f2ed0
  | 8, 11 => 0xd2ac94b7d2791029d1bcb000d1b715ddd159a555d1540b32d139fa83d01751cacff80cd3cfbbc62acfb37c37cfa4934fcf998cb6cf946ecfcf916973cf2ca285cec1ff66ce6e85e2ce5e6162ce25a2d8ce07334bcd366a88cd201a81cd1becd2ccf553c3ccad599acc1013fdcbfa0de6caaf589ccaad8994caa9be79caa6ab56ca7eaeefca5331d2ca430d52c98b6a49c9630482c95c46f8c8b3a20bc892c33ec8524770c842bc75c82bd276c812eed1c8069150c7f72ac3c7c677d3c7c05d65c7afe426c7afcc75c6f9dbe7c6e35962c6dea714c657528cc6451af4c6446f98c636793bc6291324c5e4bf91c54987ffc533e1b4c4fce27dc4e5e9fbc4e42207
  | 8, 12 => 0xe1f9c3fee1f4fab6e1dc530ee1981f6de12e515ee10a9fbee105059be0f85194e0ec5515e0d62c56e0b4471de08dea3fe06ab1a5e0379701df87b9d1df69395cdf5cf050df59dcfade94752bde7389f5de37b252ddbda22add795aa0dd552309dd520523dce7f74fdcb8d757dcb8c313dc845a46dc51c86bdc1b6f07dafbbabcdaf1a1cedaa4f5a8da77164fda48118ada189698d9a6efb9d93d6fefd9391be9d912041dd90b21d5d7ca71a6d772630bd760de8fd758b355d71c52ead6dc58cdd6a47ccfd6946439d65e6d9fd65e125ad60fd588d5f0c1f5d583bc84d55edbfcd53f521ed4f6b00dd4f2389bd3f1473dd32955e9d2df40cfd2d5dc65d2c5b7e5
  | 8, 13 => 0xf2909d9df277392bf2422ebdf1ed4745f14294f7f0ee1151f0e2ae38f0744a7cf00236dbef5f5487ee467ad1ee29e875ee29471aee23478cede55015edcfce08edbfa988ed7520efed32886bed23e11fec8806b9ebf2c17beb742a06eb69e1c7eaeb67c8eab0cb93ea8578f0ea3923b0ea24543bea0df30ae9e30527e9317b00e92cf2f0e92be0dde9199f31e84be4e5e83e365ae8389c37e7d56814e7045584e6872361e6629886e65cfe63e61c313ee5c632c3e57bfe4be5534ed5e54720e5e5333863e4c5bd66e4bc8719e4b0cfb3e4ab3588e4a6d379e49d168be488b9a5e42f7a5ee3d08fdfe3b7f0e2e3b1d6b0e38faff9e3834b35e2ad1bd1e2581fd4
  | 8, 14 => 0xffa47019ff5212dafedc76f8feca8182fe2d3be5fe1c056dfe166b4afe0a6bbdfdf8cedafd01cd80fccb5d61fc622f01fc4a5fa1fbf0c26cfb802c6afac886a2faa05524fa664f8bfa16b9e9fa1452abfa00b15df9b51f86f99aa29cf96b7769f91d3824f8734c43f85a2d05f84945c7f829121df7f03c00f7eaa1ddf7c5be97f787a8a2f735cd77f63bef3ff5f5ac5ff5bf939ff57eb6cbf56be430f55a2fa3f513bbabf50bcaa8f4ebf3e6f4d4b0bff49df3e3f472443ef43abf4bf41784cff3b0f47af340c554f2c8f493
  | 9, 0 => 0xfb022fcebe7047f6a95904f9a6db65159f0900429ea5623e8afe4f4e743552236b3ea211635d6ed160b05f565f4485973e6da2db2faee1db2ebb9d352cdfff6127880699183a16db14e06d24112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x132a220260ec135485211003b26402c64a00001801440e300000aa689a0613d50689124100000a0992641800001a344d0300ec9880b18a8009934550305000000028068904800000000000c000004a88040e000000000002da2ca18228a00345943049140000000000000105934550305000000010242903800002048520300024a0988601d921016215000000d2826218000000000000040000000000006000005540081baa0d1a268200000000000000a000000000000ad1615503050000000000000008000000000002
  | 1 => 0x18220c000000000840c000000003081800000000e10300000649904000030416344c00006a8a228180001913200a300000006880441200000110388240000122051048000000081103001a22a9a06120061550304c0000c49a2681800018550051300000000020220e0034550304c0000c098805180000c8058c93000028aa2182600000014440481daa4898248200000000000000700192a299061200644c9320c0000000000000480000000c4103000000000000c00514c9320c25aa28982282007541a14450400
  | 2 => 0x1826a90860000354c1140c0000c219201180000120080a300003286480c60000064d4018c0000000000108300085210023000032a051a06000035485210c000009182051800000004402209000000501c4120034416304c0000488044818000000000911060000000024206000000030041c00a002448980000120080e30000000090144120000806038c0000489824818000099540c1300000342a9a06000016416324c00000000007083800000010010600122a41a2600003440a340c00000d12a68180000000080a209
  | 3 => 0x32262004600001440e140c0000ca98805180000c134406300000140a01c6000000141310800000000000000000d530490300000326a014600003040a038c00006298801180000000004c10300024649906000065002038c00000d28a641800001905851300001820301c600000000003841800000aa60104801515400a300000000000001a0004944324c00000702c60980000140480e300000000001420c00604c8018c000000022081048000024402209001880b18a6000054412324c0000c0122481800000000012106
  | 4 => 0x3002880c6000021016214c000009182071800001a24490300000000901c41200610c9028c0000c0a9809180000003440a20900328488046000025402340c00006a9a80518000000544c8209001a2031a06000030406028c00000901407180000060280e30000024429086000015402340c0000000004088380091038903000000c0a01c6000060091028c0000288142818000000254d020900000091904120024544324c0000c01220718000000154d0209000000000c20c000000021441c00000220510480012254c4300
  | 5 => 0x1b24881c6000006416244c0000609a205180000000080e209003026401460000000d1340800000000020883000c8510c930000000a00a24000061491210c00000101407180000020180a300000b2a801460000344c1244c0000002a005104801803549130000000489204120000140324824000502c60980000000000a103002a2a81826000060051140c00000012a60104800120500e3000012a031a06000000012008824000928a6418000149520c130000024629886000034402340c0000a8a8864980000d130451300
  | 6 => 0xa2608a060000000d4008824000a00c07180000c1510c9300001220312060000644c8018c00000d2a2641800018435491300000000010a206000000002841c000902c60980001913100a3000019264004600003054c048c00000000001083800120180e30000000689a041200000d0028824000d12a6218000081520c130000000a099041200314c4028c00002a8a805180001853200230000322640046000030549344c0000c21920718000085520c530000000091884000006941320c00000d2a2621800009954006300
  | 7 => 0x32a60922600000015030480000609aa48980000140280e30000000a602441200354d1210c00000028268100000000000610700000a29a040000000c93208240028804281800001a054d030000034288a06000030485210c0000c299005180000003440e20900000051a04120000000344424000028a64104800000489120900024a099060000650c1144c0000001a805104800c93200630000308a89826000021484038c00002a8146818000184524c1300001aa489206000060051028c00000302c60980000120180a300
  | 8 => 0x1aaa0122600000014532080000001880110000000054d020900000a21824000000090038824000a8146818000000544c0209003126881460000000c130082400ca0a201180001400485130000000409004120000010038824006c92201180000000000e1090002a031a060000264c4008c0000090040318000000058c8200001b24880c600000009103882400c01220318000000048112090032860922600000000010041c00001a2091048000000012107000246080c6000016550304c00000012209104800d130412300
  | 9 => 0x6892240000000d101880000000820510000000304d12000000064922400000000030042400000040510000000254512000000000014212000001220482400002a205100000000180a200000006a90840000000c102880000001024890000000254c4200000006a90a4000000000008424000002407100000001540a200000004290840000000d100880000000a8051000000004806200000006a814400000014c048800000002c64900000000280e2000000000024212000000a340800006c92248180000003100a200
  | 10 => 0xb18240000000c531080000001820710000000000c8100000004a02240000000c101880000000246090000000304912000000000100212000000031040000000244010480000054d020000000070a04000000000320424000012a681000000035411200000000901440000000d11448000000004071000000024402200000006480c40000000c1214800000018a429000000030441200000004a00c400000015132080000002a24210000000154d0200000004892040000000c1140800000002203100000002140a200
  | 11 => 0x6280c4000000148048800000028264100000002440620000000a21924000000006240800000008203100000002500e200000000301c400000009504480000002a260900000000485120000000001202120000054038800000000403100000003549020000000001822120000000204424000002a2810000000544c4200000002a9204000000000340424000018262900000002140620000000010a040000000123248000000024489000000014484200000006090240000000d103880000002a00710000000000c9109
  | 12 => 0xa29824000000015028800000018a011000000000011109000000b1224000000002240800000010a07100000000440a200000006a00c40000000c1240800000008207100000003440a20000000288a0400000001620480000001800510480000058c520000000288144000000081038800000029062900000002100a200000000012221200001500188000000024011000000014406200000006081c41200000c9038824000010a011000000034484200000002881c4000000055044800000010807100000000440e200
  | 13 => 0x208a24000000150038824000002468900000003145120000000609084000000148304800000019205100000000549020000000a801440000000c80188000000024421000000004811200000004a0a2400000000e240800000012a209000000020406200000006a88240000000c1324800000002807100000003240e20000000a202440000000940088240000182091000000035491200000004881440000000d40288000000102051000000014402200000000b1a240000000c8008800000028048900000003140e200
  | 14 => 0x4a01c41200000c8008824000010801100000003200a200000006082240000000c900880000000006808000000018d0200000006a8a2400000001210480000002906890000000008d0200000000918a40000000951408000000122421000000002850200000004881c40000000c5028800000002c4290000000048c820000000a4982400000000a2408000000024689048000052012209000004001c4120000012204800000002c089000000005851200000004a0824000000141210800000019242900000002040e209
  | 15 => 0x91824120000012324824000001c081048000002890209000000a814412000000234082400002a2051048000054002209000000a01c4120000002240824000010005104800002040a20900000a89924000000014028824000018205104800003240a209000004080441200000c802882400001822890000000048c02090000000020212000000e2408240000182011048000032402209000000b08240000001400488240000122289000000004885200000006a8a040000000d502882400001aa409000000002810209
  | 16 => 0x244400000000042880000000004110000000000042000000000210400000000068880000000009010000000000a22000000000314400000000009080000000001110000000000a0200000000032440000000004088000000000c1100000000000c200000000002840000000000708000000524d1200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1004010040200400
  | 5, 0 => 0x380104c010480400c110000f0400f00c0301c0e0340c02c08028090200301c0100c030180501003
  | 5, 1 => 0x3c2000c1600c0107c130780000401074050701b0680c00c0800c190601703c03030080041605414
  | 5, 2 => 0xc030980c06c01088070940601c010482400c0400c070100f00c030100f03c0308c2203c1408403
  | 5, 3 => 0x42a05c0100c0108c0f004110280100c220002900003004030140700c0f020000a01d00c2306827
  | 5, 4 => 0x10c00f068120bc07038000b80000c000000c04803004080b4000782c03c0608c010102b03401
  | 5, 5 => 0xc100102902003084030c00f00c070580100c010482000003020010cc3200c110c4030a4100481d
  | 5, 6 => 0x301b
  | 6, 0 => 0x1c0010c42104030fc3d1003c00c3c010120fc3e0f41200c2f00c3c0ec3a0e4180e0370d83501034
  | 6, 1 => 0x10c500104f1384d0ac071303c00c010bc4b01c3d128491200011c460a02400c000f4450044400412
  | 6, 2 => 0x1646519063188610f8600f05f1783f00c5d1705b08c5a03c59004001603e15c561545414c5200451
  | 6, 3 => 0x10030bc701bc2313c6e1b46c1ac081a8690bc3e1a0000100403c3e000010f4281803c0f06702066
  | 6, 4 => 0x1f40719c010047c00c0003c641ec7a010791e077198031d8011d4030107403c7301c4f1c8041c467
  | 6, 5 => 0x160860e80300c042141202c8420c03208081c4010f8812007300c7b0b03f00c6b1fc081f83418028
  | 6, 6 => 0x2400323c8e220010008d0f88c22c280dc07048012280114c891ac8821c3c010001640814c3c0fc12
  | 6, 7 => 0x13c98094041806725c5909496164950d894048591483c0703d24c0314092244010fc6b08c000fc3d
  | 6, 8 => 0x1fca00482827c9e2740819c0401c6b0480700c9c1c09b0f0010206e1d407010010949a0a00426412
  | 6, 9 => 0x2a88401ca92a001194a7204a61b44e0101b294a4004a308c081a43b0f0a22400101c2f24c67164a1
  | 6, 10 => 0xbc0701cb32c83e0f4120f0b200c0613cb10940109401020b0094071ac9f1b8af010ae090ad2b0ab
  | 6, 11 => 0x2d4bb0f0040f40300cba050082582f2e40101c7613c3d2a8b82dc85094712d8b50fc4d0fc53238b4
  | 6, 12 => 0x12c3c1f03e010073086e0f0c13003f1ac4c094341a004050bf2f8230f0601b83e140bd010bc0bc4f
  | 6, 13 => 0x8c46094c929812004c82ecc703c230480311c672640419c3901c3a1acc6010c53105030c6000c04
  | 6, 14 => 0x103c354d400cd3348d10a0d00fc2533c7b00c0001004338540948c0f404334cc01c0432cca16c00
  | 6, 15 => 0x13c5936cda00cb220c7c36423218650fc6b360d701c25020680103e03cb400c420a001010d610408
  | 6, 16 => 0x1303c0a0e113c4f0d0a000ca00f40800c090f00108ce037c080f8de3745a2706b2f0dc26c8315c25
  | 6, 17 => 0xf0221dcea38c4b13c3e1a824114943a40300c9008c451086108ce839ce60a034394af01ce438ce2
  | 6, 18 => 0x158081ac3d0040108c03248eb1e0772cce2140010f0451c804000700f40001c6700c6c31c0110c59
  | 6, 19 => 0xca60bc2d0bc252f0f008880004353bc253b84f13c07020010a8d30042f0a0ed00c073b02308c03
  | 6, 20 => 0x90ed0a0010b80701c070bcd208c350104f35c011ccf53d05301cf30600808c04004010f0673c8f1
  | 6, 21 => 0x27c0419c8b09045314140046e308040f085010033d85013c0100c0129c503c4bd010500bc9b3842f
  | 6, 22 => 0x6b1e80000491020012f08108c030000103c6e0fc2803c811500308c3c2300f2e4523dc2300012
  | 6, 23 => 0x2e80314cfb000bc0043e0043829067010fa100230207f094f9274cf0004f0940303c0f3e03d02045
  | 6, 24 => 0x3443e0a06940007020ff3f8012b46e35c340043f0f03f0fc253d4ed0f886300a83f404164fc0102b
  | 6, 25 => 0x16c490f0264085201001048130940008c08134083e02326c4f0fc6b13d0101ce608cb208c14010ac
  | 6, 26 => 0x4af08c0100d052f8d7000124100813c012f4072e0b40940413d032407c00cf83402f258011e02f
  | 6, 27 => 0x8c072640f1806b00d063444f12c6300c2303cdd2b03f01c600902f14cc53d02b0f0f60bcc11a8da
  | 6, 28 => 0x410251ad0a0f42c4240106c4a420ad0bccd3300341cd40bc1b1f42f0bc3c3a0d11803c000140044f
  | 6, 29 => 0x8c0100023404080f0071ec3d0bc033d8000206b3e0030100835cd51acd43a80001c070000324801
  | 6, 30 => 0x28809274030f0080040119c3e00c080d0e50fc042710e1c8840940701c893e10d430040040142c0f
  | 6, 31 => 0x36c1c2b8d72b0070204f0f83b02007400031046b254b7020ec0f412010e3130eb104011150f0f08f
  | 6, 32 => 0x24c813ac3e0043f1c8b23886b1800400c603a06e1640118057158c70043d4449901c01440b300025
  | 6, 33 => 0x38c3c090071446b0fc000b449120a80050500c450fc450000308c3b34c0418c0828c230042d08c01
  | 6, 34 => 0x105e00cd201cc800c904382434cf40041213d0600c240f0184345003c0f155122f46c0505918003
  | 6, 35 => 0xc0400c3c200032f0c20046d4280413c030f913214671f86b4283d1c4002d84500c4b168a20b85f
  | 6, 36 => 0x13c451b9150f08a344e409400094b514003230ac41c3c00c010b8070206f244040f404048074504f
  | 6, 37 => 0x45c59209160fc03050c9095033f03e08c510f06b450030bc3c410030f8380e48b1b8c525c9100c6b
  | 6, 38 => 0x2b0dc320a5464080f0250bce44609a02c604243613cfc0b00839c080bc3e010df00c381700308c24
  | 6, 39 => 0x380081ac3d1283c000dd2944f41067020010f51a0f0db0f49e3651513c230f49b1a40423403004ac
  | 6, 40 => 0x4203c220010f80833c07428040f1020b40701c601083c398034703d2e025140000bc3f3b51b29c4f
  | 6, 41 => 0x3e03d01ce13483f1710f004280d09b04801094ae00c12050030c414048040045110c3e0a02f00c07
  | 6, 42 => 0x304c02f0030100f1a02c13c3c0f09b0f8f03ec1543c0141c601f42337403474281b825010590bc2e
  | 6, 43 => 0x202324c4a11cf808c341d80100c031cc0100c253106700cd5004151f88e0f853004223a8440f094
  | 6, 44 => 0x180250109544c044346b3502a340030951c1ec4f00453100cd0f4013e02f01cf13284608cd10f82c
  | 6, 45 => 0x1e49c01c3e0483d2f8602289b01c073e0da47860190011683f344864104b0f07900c3a0706640001
  | 6, 46 => 0x1bce8358e508c9447c0438c033e0520484f070611e83c1ac231ac3c000cb08c7a0f8d10005d0943d
  | 6, 47 => 0x308671548b48401480670f4d10103f01103124b5120ac010123f03e0900f25d1b35502480010f408
  | 6, 48 => 0x241e40701061000a217c0013c5e06c602802203cb31ac45438010504f1b801060a80f80806cdc
  | 6, 49 => 0x50f33f018050030f8012e02f0f0450f02f2b46b01c042ac072403d4243e00c0701c3f488e5020e7
  | 6, 50 => 0x20011810813c234506e00c010f436380070f8360102f21053094010040136c9b13c4f4640f2bc03
  | 6, 51 => 0xf0bc230451909a00408004040005d13cbc00c03464230a00f0bc3c3c80108cb51dc0901c3e0f02f
  | 6, 52 => 0x114650fccd0883d2ecd900d151a4d001c22384004580400403245000bc3d0a00100d19164012b00b
  | 6, 53 => 0xfc07048231ac3d
  | 7, 0 => 0x4b1101e46b3d92b4a92900c07090120f0253e12849d260942304925005243d807004ee08d2304922
  | 7, 1 => 0x1acba0493a4a06b09407001394e0284dd364b5354d1333e13208c2308d314c0673792f4b92b4b423
  | 7, 2 => 0xa0075008401c121ac3c0952908c230486b4fd3e01c3c4f08401d394f46b01c2f08d3c4ec3b11428
  | 7, 3 => 0x8c08528ae49c3c1140708c01049040a14908c03521470f1465146051143000cf5094101cbc09407
  | 7, 4 => 0x4034e44f4ad5454d525440748c3d5412a53cba34403010071654e020015314d0f54c51d2e01d4b
  | 7, 5 => 0x4674ac280043b4b9375710a0105056d3708c7919d5a5640408d5855c6b01d564b4231b8d108d55
  | 7, 6 => 0x55c6049d2e5995101d6501c075911058d6201d614b5600a15a57c2308c0457956574234e4044f008
  | 7, 7 => 0x11344b96c48c6e3f80701d280014701cae5116b1e8005a823518250951e0fd105a5544f0125a167
  | 7, 8 => 0x5d16a4c8125cd725c4045c04501d3b4c13208d6f0bd6401c234d5235a8ee0f56c094455b96d4a028
  | 7, 9 => 0x5ac081ac3f5e15d4e0230a0ba01c074dd2357c2801c07004255dc6b08c2301c7a5c43e519765d479
  | 7, 10 => 0x1d6609412505685517d010235f128164af01c075c43f5ec3b4c1695e9105794f5e4075687941028
  | 7, 11 => 0xf0011e4281ad356106b2998353d8201c1401d816017f4c17e5e012048f8048040051e4f0670fc67
  | 7, 12 => 0x20074c8a901c236212861c5319c28585244a0042a4285b0ba1ac256195c4f86b5e4282983d61425
  | 7, 13 => 0x3d900106b474080a18f01d6c001266398d48d8c0018b490014c544628654f1890a0255117162534
  | 7, 14 => 0x4b9961e55101d95651934402808d510f58a5a92a50d925c4070a024645325343f03d1e0a00701007
  | 7, 15 => 0x1c1408d4c56d8953d7d4dc075c02801d7b64c01669990118c661970940408d3f094280492e0046b
  | 7, 16 => 0x5815d00d2d67c076791301d7713c1208d3501007011905519d0952e3b8254f9246700866c3f08c01
  | 7, 17 => 0xda75f4071e40750da66949b5b0280fda4575730101268c0108da26843c4b544681774a8044b967
  | 7, 18 => 0x6251e00003181ab5440801daa0043c0a11061116510236504f114676a4240040169d236a1233b997
  | 7, 19 => 0x64c076b83f55d374b4285f19d4b007004121e804005540a146011ad1e84553d584c9ac01c280218d
  | 7, 20 => 0x6846e01db16c12e5740757c0801c035646e5dc4b6a04f01130574034e55f4b407544011e5ad411af
  | 7, 21 => 0x62d6c095670ec6d6d5b43ed986cd4a0a110529441b97f4794d6c87901c040bc1200c08020ba5212a
  | 7, 22 => 0xbc3c180cb6140408d3448d2751828005b901c6d6e0036b4cb01db76d93c01d160fc0708d7b48c07
  | 7, 23 => 0x4c19a0f0006f1bb5ed8b47801475ba1406b0102350c7a5651000c3c0203d5455701c234d0235f86b
  | 7, 24 => 0x4dc0119c7a5fd890a03b6fd4c67c2801c0101dbe57d180206b5642801c28010236f577021044b83b
  | 7, 25 => 0x6a14362c59021370200750c075c42370513005771000470007538250957454c0701da64fd3c3e003
  | 7, 26 => 0x21340012d0042853d231b9044b484004600bc4f01c7908d9d01dba709a330d7c5ed400940001d28
  | 7, 27 => 0x70c01490074e40700425021391ac0755d232107a2e8230053008c3b688255802f00d4f48d2e08d37
  | 7, 28 => 0x5751c01d326340372513165c85e95f0041201dc74ddc66e9c508c0801ced0a143650074d0076a5c4
  | 7, 29 => 0x734087306b164234ac6b08c791950441198440d153c5957c3d598044e59d519cb2bdca1ad7d51828
  | 7, 30 => 0x1d945dc074f44b30dd00f0044b5356c82f0f1ac5816e08c8813c4b569cf01c0809544005ce01c6b
  | 7, 31 => 0x494790954257c6b0a0086ac884b9394ad104dc015dc250940763d3f1ad326b40701dd21add14b807
  | 7, 32 => 0x5a93a00d7d010255646b0fd835595f021d41ad2846c287157808c23004280512408dd313d2d1e43b
  | 7, 33 => 0x669d55a937094255cc25440120f5880040701c795183c180f66702544008744284e5ba1652e0a03f
  | 7, 34 => 0x48c0757c0f08c256b1285199301d1001c070a1770f80101d950953701079759a701c236a54b0a028
  | 7, 35 => 0x4901200c081804f004bc0a0074e86b08c04490014dd44004284b859651540040108d9908d3000423
  | 7, 36 => 0x599776703b4403b6cc255c0077418b0014d30d37020bc5a1d74943d01c3d440011e44f1ac6b0fc07
  | 7, 37 => 0x6242308d43004281e5b7441582982301ca908d406f007004070115a534074b4121ac075dc234f4a6
  | 7, 38 => 0x482833d4f005d9115a70f9281ad4c010254b82501c1208c0733d7e62c042a52002004760070bc4f
  | 7, 39 => 0x952f4ddab0f93401c4b6246b0054d470074900101d544c040005bb76c23769765bc010a12c00d7b
  | 7, 40 => 0x4ed2d6141201d7d738235480701c1208cba0a00708d340952e01cba0057b4a001694041e42801dbd
  | 7, 41 => 0x47a51d5f1ad10165a35c81408dab01c07629dc4a4600fc0708cee0a023011a1440f858dc608da1
  | 7, 42 => 0x519895d97501d307486726d59491591e53c08ddd0a14d53c2349cb1440035cdd44a0fe1ad6d0a025
  | 7, 43 => 0x1c4f1acbc01d563d96508c07670251155f08d6119d544c84501d537380108c0150c3d5f425625de
  | 7, 44 => 0x1c253e06b1806b020040940709423411595482364c125a4045692e4202313d4300d5200c9b14c67
  | 7, 45 => 0x2b81278025048011e42304972000280a11054571090fe345816002353c235f8001b92d01ddf25001
  | 7, 46 => 0x32d591b95d5b46752404441285486b011b1499511b80767079441ae000070040705104051ba6d94d
  | 7, 47 => 0x5943f575b008ccb569ca13de300408499bf7582f0a00701d70788ee4c1100052b190077842f625cb
  | 7, 48 => 0x4f19313c0761183010b72e83c5e0284dd2e671e44f94d19d28410790f8f65f4017752e01c794cc79
  | 7, 49 => 0x8de573dad575a664d7550924344075ec235ddb65f8230ed32050071ac281ad1e19c3f5bc2301d96
  | 7, 50 => 0x8d7b5694f0bd105dde601c0159c606882301d373b97e01c0401d244d51048c79640071ad0462407
  | 7, 51 => 0xc076843c63d426b59c55c230f18e549a71b97d699e7021375746b6242367c4f1646b5fc2801c07
  | 7, 52 => 0x4dc285ec6b4903c00023005ac1ad1e0a007505890a15e568236e56f048f001d5b01c2508c3d57408
  | 7, 53 => 0x7a4000fc2514c2f735596b5786b53401025558234dc252bcf87a0230f55401d576e0234b0070f14f
  | 7, 54 => 0x941200c2812c235b0076b43e7a80714dc31ad400106b01d7301c3c2bc590f52601da950d9e3b84f
  | 7, 55 => 0x4a4070f55d1ac08489790946b535436817a010070004b0946708d6f3a40408c0776971020ba4c807
  | 7, 56 => 0x4d11e1ad314756e13c3e7ac234dd4f5702f0a18b1b8234dc230a0075a13701c070118c094605bcd1
  | 7, 57 => 0x4a1b54c0941e92d58c28698796b54f01d2b0106b67c28049284e1596582526d18181a86b9dd65467
  | 7, 58 => 0x72c0451023005ec5643d01d6e6d804298d108d5a5d1d94c1e508c230958b00d371b8287ac0476414
  | 7, 59 => 0x1d476d5b4194bc52c280a15e08c04580046712401d106c8283f99b165494f1ed004ba5e0bc01d45
  | 7, 60 => 0x19d5a0f40753c0349c794c178688043e0ee1ad514a14f6855048cb708c125d40801d101416c0fc23
  | 7, 61 => 0x1c0713c534b93201c6b005c501d3908c040116956d5a57c07490014ac790f1ae005ee5dd0408c28
  | 7, 62 => 0x1815a44189594014fd3c56828675715952c1e42301d7700162100237192e0ec5354c280f06b0055f
  | 7, 63 => 0x48504dc2f0046e2b823048b74e56b03c12639d850c3e6b41201da25dd7501d5e0a161115bd00d7b
  | 7, 64 => 0x8d4f114030a007094f8748287698a5780762910001642b95444123549c21e5d0004280115477004
  | 7, 65 => 0x6597700c4f0953201c2808d5d46d5d6dd1e57c284903b0056f0d56c6ad890a1771e823755eb0bde3
  | 7, 66 => 0x1642308c0348c4f669d508d5e1ac237655473d9e6d045095ba650790054f01dc308c591ad4d7bd73
  | 7, 67 => 0x1c7900524479544f13064c075340401d306bdcd13d520a128021526fcf84a0236096608c366a444
  | 7, 68 => 0x58154114287600734523181326cc011b4ee4919e75d460052001d6c4d46b4d06b180230055209407
  | 7, 69 => 0x7914d0492301d3748c3c59d3c654030fc2348c085e10457c07511922986b5355f0a17d4cd3b00577
  | 7, 70 => 0x4b0287959b478077c0234ad454a1515e8f801c070114b01c2f440125f1996397e631980957101d20
  | 7, 71 => 0x4a0075502f01d2d44ddc679894b83c0016a005473442562530095f119c010a1bb03ddb08d7101c03
  | 7, 72 => 0x4b8015806e67012511594e5300a18b08c07051f2010ee68d9c620670fcba4f1135346b695bd51c04
  | 7, 73 => 0x4b8047714d6d06e0f1d4094045952e0a0074a0284f4283b8846242308da8684070f9975f56000d8b
  | 7, 74 => 0x7519f608070954b210070a1ed545435182308c2801dd3011ad03c046e9406418d0051001c255ccee
  | 7, 75 => 0x6259a53c011ac071e8085d1da1ac00564f81ad5a04934048231ad9301c4f0a1bd44161759af08c4f
  | 7, 76 => 0x11dc57c230055e12d770a1714c55d4c8070480801c0153c2f0fd6101c280fc0401c076c5ce4d16c
  | 7, 77 => 0xa0230106b1ad230011e01c0808da408c2314c4f0ec0702001624231e52e01dac01c040f02350c07
  | 7, 78 => 0x6b8236f42801c046b5451b8450956c1ad4f095416c97253d16050280a03f14c231ad2d6e4254797d
  | 7, 79 => 0x111808de14c82301c075a9734600176804748254b55f0f0280a00719d2457d375c5341e93248c28
  | 7, 80 => 0x4900700c077043e094074dd770953319d5d08d465d910729e31b807345f37594e08c0708d3901d37
  | 7, 81 => 0x5ed2e49d1e08d24095040a0c3004287ad3c5c40860c3d4ad2c5c5811ac125e04e01007791541ad44
  | 7, 82 => 0x4d181600450a03f6b57e004075ed71010040a1515893700deb0a02f1403d5b8014e8085242f01c07
  | 7, 83 => 0x7412404948181c63b5a46e92e48d8b2a5ba4a0255116009425491c462d2d4411e004452991b0059b
  | 7, 84 => 0x498013e06b095e7010cf6a42f74d1c1ac4f095430943e4d01201c03298ed7d0404a0140f52400407
  | 7, 85 => 0x181cf01c074b9ae02067628450a1cf53d4600423625441b82863807730070f82801c014dda85451c
  | 7, 86 => 0x62c60411c24b4071800108c790a0044b8011ac8808d546e0073e02351deb57d4b589041b88853c25
  | 7, 87 => 0xa13c7d4071e4075b1160a06b08dbc021d34403c4942501d331ac04569e3011224ac6b1e99e0483e
  | 7, 88 => 0x1d220f845094076202353407010ae50c030edad1add15bd321817d5b15a00d240bc0100d2264001
  | 7, 89 => 0x53d43729932bc071e9eb344285c8076000169dbb76c2308d5a08c125193c0a1e56980701c2501c07
  | 7, 90 => 0x4e80753d5f181380052c0a15f4b81401d375dc3f08d3a4d177774036b1633e1310042301d7b00401
  | 7, 91 => 0x4c8234dd1e0ec125680408c0708c2808c2866c011642f63c2801c144b808478235e0030107908c6b
  | 7, 92 => 0x6e5a40119e00558565104d1a32f0601657d000234e8370506b08c23004284dd4501d106dc016c007
  | 7, 93 => 0x5cd1008d710946b094450f4400a03c5f8ee6e42500c074ad2d3f97b545b66a19901ccb5815044028
  | 7, 94 => 0x4070114d01d3401c077dcd100c6b4c93401d5b57d1e4bdf600d2d048230484000d10049774b425
  | 7, 95 => 0x57c1200c075953b4e95f01007004045897f0f5605dd3b0042548c794a42808c6753400004234e423
  | 7, 96 => 0x534590bc010a1466b8016c80708d372e952048085995d0200179c2300d524a55a13d445d0241ac07
  | 7, 97 => 0x4e5da01cee681235e42800523528284b4f86702849c4f0a1803b45073d1362d2d0a0b7001485ad47
  | 7, 98 => 0xa0047e43c0f95d0f5f84942346d623b9306549b7912b5bd535bc071e8075f82319d2a0202826c28
  | 7, 99 => 0x5e82801d3c0114b01c0801c23714600ed4608c0455d4f4754d5f4120f959490281ad7d4f18300c07
  | 7, 100 => 0x1b83f251235499308d511e43c609230f828534034dd24251b51e43f010002bd3c0201455d971e577
  | 7, 101 => 0x1c23095d008c79010075b40155cf8418280a1240106b1644b08c6b08c1413c284e4040a05003d10
  | 7, 102 => 0xa04008dfa0104b19c075cc3c48c0800c044591044170570017497801d2b491810058013c284403b
  | 7, 103 => 0xd395782301d184f0120fc077043e654f601c0000407579531ac450959c4419232d7d08d3e6ac01
  | 7, 104 => 0x1141253445005d5010010940346137440087697d01d37094257ed93665b06311d661d85c00109425
  | 7, 105 => 0x1c01568084d0015b197000254b43f73c4f6780721c044c86d6993500c0708c7919c1201c074dd9b
  | 7, 106 => 0xa18f5f1a86cd6008d8e08ca60f4015197775c0700c144e58519c0700571440d10f1a326d322f15a
  | 7, 107 => 0x1ac6b0a00100dbb4d079005713b52a0a18d57932151bc6803d01c2509407010070a06b0a1770043f
  | 7, 108 => 0x441370040754524750284d04500d7e511af5dc234716f730ed480287600701dd10958b7b53c51989
  | 7, 109 => 0x1b951220087852b01d355715451deb1816c4dc046c4ec4952c1e57b08d1c08d4701d3c4dc6b49067
  | 7, 110 => 0x5a8070f4280a1790ec6e4c88801c2357c283e1234e544681a508dbd19d711941201c254c86b0fd59
  | 7, 111 => 0x58c0750ddc6dc0101d5109460679561143d01c6b1e54c0fc0408c030a1b95a0125ec6e049231ac98
  | 7, 112 => 0x1fc0212057d2868c6b490244b93c0bc040fc2f01d580f41201c23181cb0f9580a1230f8450a03d
  | 7, 113 => 0x50d507383c491c15b0230a06e011c446c12538085682f4c1a85643b4e4075c52d5355e08dfd49c08
  | 7, 114 => 0x344654e86e591b56d02819c23620c350c2313dd75c5b25487a1ac075ed322dd3a2e9440119308d61
  | 7, 115 => 0x5c9ff08d3762d10574230954f76d8501d3d49c6e7f9d90f82301d5101c0301c084ec0308c6b49d6c
  | 7, 116 => 0x5683e01c045f4673e03c01c0156825719ba010010f86b0a0ee01d6a005c401c4f004145483e1e807
  | 7, 117 => 0x8d247282878d4601dd64b53f0a06b101b94fd3c004004ac284f1e11ad201ac256243b0940705060
  | 7, 118 => 0x51c21ac595ec2560c0401d7b635cf5b17808d447905900404100744412808c08001cc01d3313c04
  | 7, 119 => 0x74d28551c149407588ee1e83d5292d0114e5441401d34114231e40101c0833d2353c0308d2e6b028
  | 7, 120 => 0x1ac083e123411a948d7d70d3701004568283bd2e564252f16a00d3508c28440790102308c2544007
  | 7, 121 => 0x94046480701cd10100126c790a0040116f140004ac3c5dc010a1d113c014d199094234d194531cc
  | 7, 122 => 0x94671e407011bf4402f5cd8b26c6b1b96600c07694250a13c4895a0a1e708c010bdcb3b84557425
  | 7, 123 => 0x1812d76ca94a12e1815856428801104adb71e51e5042808d9765981578791ac23734075ec6b4dd3e
  | 7, 124 => 0x1b4940a0281e939679234c0531b5324d1696b57b4c8252511056459551b80a0040217e0fd340a135
  | 7, 125 => 0x8db04bd37010597b5100f1ed4983d6dda72e9785b0791e4121e93c164230f948611235b14218007
  | 7, 126 => 0x6b08da40102301c084f9770057c7750408d465f1394dc280212d55c81095730f000
  | 8, 0 => 0x804074dc235720701c2881e02819d9096038142304a0408c2580c230960108e02096010a0075596e
  | 8, 1 => 0x8242301e0308e0708d231e607809237642808c2862e040520a01e018240808e0808c07094074dc79
  | 8, 2 => 0x952e55c254ba018142855c25808088142880c2880c074412e4407983156011564ba0682c2855807
  | 8, 3 => 0x1e60183d1081201812050220282a03828075595208e057660e82156570251ad5c82e038260d82025
  | 8, 4 => 0x1e1082a0b0a20183e035820c8320a5819c7ae02572013b9d908c0783a0809407824285715c01e05
  | 8, 5 => 0x81a0c83c23670230a19c08e0d01e0c08e0f82c6b08e090a0070480783a080102801c078460601c04
  | 8, 6 => 0x5bc2508c00810075720280a0608c14825524de09005d90a137764255be0d8120701e04810230a13a
  | 8, 7 => 0x840070060d8093780a090960e821d908c01808070120d09604845d982e1083a018080780c6b81210
  | 8, 8 => 0x8c14824ee0a20901e0280e040960d0a20901d2e1ae0d0a023848238492e010798440701c0809573
  | 8, 9 => 0x8252e83a0880a111ac2883a0809423842068260309425804078060301e0381a02810071e423838ee
  | 8, 10 => 0x5ba0e8220c84a045b8280960180c25836038061183e0f806101e42580e094dc0101d37844255a825
  | 8, 11 => 0x83e0b81a1281a0b01e0f80a0b0060c810798412381c076700748e0e820238299c08c07822128260f
  | 8, 12 => 0x84a1208e02819d901123558128460648e0b84207094231e42801c258342583602004280942301c23
  | 8, 13 => 0x8e0a848238060704a028082301d5c55c2501c0782e121e6030482308e050942880d108052e82428
  | 8, 14 => 0x8c255815601c258320d022028342308c280960208e073b82301d563b98b580010a18b08c280a004
  | 8, 15 => 0x96075ba0955e01096028192e5700782d5684823095378260d816114de0180e040120355a0181001
  | 8, 16 => 0x9605096021e5d981d5c48c238460d80e045ce1048c078406b4407982807814284416e80e0409407
  | 8, 17 => 0x95564420c82c2882e05804070942380a0908c285580408c288460c840258100184a0a4ddeb825eb
  | 8, 18 => 0x836098180780e045700782c2501c254b804828258242381c798160f0a0070513a84428570014ea10
  | 8, 19 => 0x5580708dd90a212094070a20c8102808d6f0020101d6f80d8b0042362e048282308d5282dd954825
  | 8, 20 => 0x1ae1108d5c01e100221208e0f5cc23004235ce0501d3a7640301c2583202010255a82501c2883a08
  | 8, 21 => 0x82407442058460684823011d9440280482301d9c08d5c824258102382412828798260d0a20d09602
  | 8, 22 => 0x5a86b8096a7ae0d0942308e0c0a20901deb01c250a1d9804798342308e0101e03812040042881023
  | 8, 23 => 0x1e0283a0808c01006038442501c0481211804798401284201806030a20401c2881c2583a0182202
  | 8, 24 => 0x1e42581a1184a067642584156846048246b804790961081d3a01c070a00080a024ea07824230a209
  | 8, 25 => 0x5bc0880c2382e0e82028558038196f5702548c010942848cee1e55282601816078242580d5280609
  | 8, 26 => 0xc255cd5c55c2500c250220e8220f80d1080c23814120a0254ba0a0011008c284ba0a0487980479
  | 8, 27 => 0x48e0208e0f5700701c258196e82605096128042884807832048280783e0208c075cdeb8313755957
  | 8, 28 => 0x5a86b0942801c288498b0956083a088281258028848018291081a0c48d3701c250060101e0708c07
  | 8, 29 => 0x20308c230a1d908c258320b83c238102880d6a8100483823
  | 9, 0 => 0x1e4251e4791e4791e4791e479094251e425094791e4791e479
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 9 s ws hint
  | 1 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 2 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 3 => checkCutEntry dom_94 roots_94 7 s ws hint
  | 4 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 5 => checkCutEntry dom_92 roots_92 5 s ws hint
  | 6 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 7 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 8 => checkCutEntry dom_86 roots_86 5 s ws hint
  | 9 => checkCutEntry dom_124 roots_124 8 s ws hint
  | 10 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 11 => checkCutEntry dom_104 roots_104 4 s ws hint
  | 12 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 13 => checkCutEntry dom_110 roots_110 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_86 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_104 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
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
private theorem z5 : ∀ i, 0 ≤ i → i < 176 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_608 : ∀ i, 608 ≤ i → i < 621 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 608 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 621 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 (range_split z6_352 z6_368))) (range_split (range_split z6_384 z6_400) (range_split z6_416 (range_split z6_432 z6_448)))) (range_split (range_split (range_split z6_464 z6_480) (range_split z6_496 (range_split z6_512 z6_528))) (range_split (range_split z6_544 z6_560) (range_split z6_576 (range_split z6_592 z6_608))))))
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
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1149 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 1136 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1149 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560)))))) (range_split (range_split (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))))) (range_split (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992)))) (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056)) (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136)))))))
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
private theorem z8_336 : ∀ i, 336 ≤ i → i < 344 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 344 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 26 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 26 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 11 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 11 := S_126.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 12 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 64, 65)] (by decide +kernel) (by decide +kernel) low_126

def target (x : Fin 7 → Bool) : Bool := (340282366920937254223960343485102424064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [8, 17]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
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
  show 12 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_111942__k12_aux

theorem PEqualNP.Outside.V_meta_111942__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937254223960343485102424064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937254223960343485102424064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111942__k12_aux.upper, PEqualNP.Outside.V_meta_111942__k12_aux.lower⟩
