import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113086__k12_aux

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

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xfff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xffff8888cccc0000ffff8888cccc0000ffff8888cccc0000ffff8888cccc0000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffffff0f000f000fffffff0f000f000fffffff0f000f000fffffff0f000f000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_77 : Nat := 0x33330000000000003333
def goal_77 : Nat := 0xffa0ffa0ffa0ffa0f000f000f000f000ffa0ffa0ffa0ffa0f000f000f000f000
def roots_77 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_90 : Nat := 0x50505050000000005050505
def goal_90 : Nat := 0xffffffccffffffcccccc0000cccc0000ffffffccffffffcccccc0000cccc0000
def roots_90 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xfff0fff0ff00ff00fff0fff0f000f000fff0fff0ff00ff00fff0fff0f000f000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffccccffffccccffff0000cccc0000ffffccccffffccccffff0000cccc0000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfff8fff8f000f000fff8fff8f000f000fff8fff8f000f000fff8fff8f000f000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfffff8f8cccc0000fffff8f8cccc0000fffff8f8cccc0000fffff8f8cccc0000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfffffff0fcccf000fffffff0fcccf000fffffff0fcccf000fffffff0fcccf000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xfcfcfcfcececececf8f8f8f800000000fcfcfcfcececececf8f8f8f800000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xfff0fff0ffa0ffa0fff0fff0f000f000fff0fff0ffa0ffa0fff0fff0f000f000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffccffffffccffffff00cccc0000ffffffccffffffccffffff00cccc0000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffffff88cccc0000ffffff88cccc0000ffffff88cccc0000ffffff88cccc0000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0xffecffecffecffecf000f000f000f000ffecffecffecffecf000f000f000f000
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xffffffa0ffffffa0f000f000f000f000ffffffa0ffffffa0f000f000f000f000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffffffccffffffccfcccf000fcccf000ffffffccffffffccfcccf000fcccf000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfffcfffcffccffccfff0fff0f000f000fffcfffcffccffccfff0fff0f000f000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffccccffffccccffff8888cccc0000ffffccccffffccccffff8888cccc0000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffcfcffffccccfffff0f0cccc0000fffffcfcffffccccfffff0f0cccc0000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffff0ffffff00fffffff0f000f000fffffff0ffffff00fffffff0f000f000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffffff8fcccf000fffffff8fcccf000fffffff8fcccf000fffffff8fcccf000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfffcfffcffecffecfff8fff8f000f000fffcfffcffecffecfff8fff8f000f000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffccffffffccffffff88cccc0000ffffffccffffffccffffff88cccc0000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffcffffffccfffffff0fcccf000fffffffcffffffccfffffff0fcccf000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffffffecffffffecfcccf000fcccf000ffffffecffffffecfcccf000fcccf000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffcfcffffececfffff8f8cccc0000fffffcfcffffececfffff8f8cccc0000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffff0ffffffa0fffffff0f000f000fffffff0ffffffa0fffffff0f000f000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffcffffffecfffffff8fcccf000fffffffcffffffecfffffff8fcccf000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_44
def pairsG : List (Nat × Nat) := [(4, 12), (4, 36), (8, 12), (8, 40), (32, 36), (32, 40)]
def r1sG : List Nat := [4, 4, 8, 8, 32, 32]
def r2sG : List Nat := [12, 36, 12, 40, 36, 40]
def mpG : Nat := 0x3f
def pool6G : List Nat := [8813812392972]
def xsM : List Nat := roots_44.map (· &&& dom_44)
def goalM : Nat := goal_44 &&& dom_44
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x85c1e5a4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444000000022000000220101000001010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 45 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_44 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_44 == dom_44) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_44 goalM u ys) : RunD dom_44 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_44 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_44 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_44 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_44 roots_44 goal_44 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_44 goal_44 := by
    have h0 : isConstB dom_44 goal_44 = false := by decide +kernel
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

end S_44

theorem low_44 : Lower dom_44 roots_44 goal_44 4 := S_44.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(2, 18), (3, 19), (3, 35), (16, 18), (16, 48), (17, 19), (17, 49), (32, 48), (33, 35), (33, 49), (34, 35), (34, 50)]
def r1sG : List Nat := [2, 3, 3, 16, 16, 17, 17, 32, 33, 33, 34, 34]
def r2sG : List Nat := [18, 19, 35, 18, 48, 19, 49, 48, 35, 49, 35, 50]
def mpG : Nat := 0xfff
def pool6G : List Nat := [18705138528274, 36356950790704]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000f0000000f0000c000c000c000ca000a000a000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80078c07366
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd4afbd2f766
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 5 := S_51.noCircuit

theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1111000011110000, 32, 48)] (by decide +kernel) (by decide +kernel) low_44

def isoMv_77 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_77 : Lower dom_77 roots_77 goal_77 5 :=
  lower_iso isoMv_77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51

def isoMv_90 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_90 : Lower dom_90 roots_90 goal_90 5 :=
  lower_iso isoMv_90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60

def isoMv_108 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_108 : Lower dom_108 roots_108 goal_108 5 :=
  lower_iso isoMv_108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60

def isoMv_114 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_114 : Lower dom_114 roots_114 goal_114 5 :=
  lower_iso isoMv_114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 34, 35), (0xcccc0000cccc, 33, 35)] (by decide +kernel) (by decide +kernel) low_44

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f0, 32, 36)] (by decide +kernel) (by decide +kernel) low_51

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 18), (4, 12), (4, 36), (6, 14), (6, 22), (6, 38), (8, 12), (8, 40), (10, 14), (10, 26), (10, 42), (16, 18), (16, 48), (20, 22), (20, 28), (20, 52), (24, 26), (24, 28), (24, 56), (32, 36), (32, 40), (32, 48), (34, 38), (34, 42), (34, 50)]
def r1sG : List Nat := [2, 4, 4, 6, 6, 6, 8, 8, 10, 10, 10, 16, 16, 20, 20, 20, 24, 24, 24, 32, 32, 32, 34, 34, 34]
def r2sG : List Nat := [18, 12, 36, 14, 22, 38, 12, 40, 14, 26, 42, 18, 48, 22, 28, 52, 26, 28, 56, 36, 40, 48, 38, 42, 50]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [11021459137548, 37469397717552, 37426683710504, 26474751600140, 37409335544868, 37486644957744]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb88e7d9f55efed5e1a3d9d91
  | 6, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaab5555555511111112a802a802a802a805555555500000000aaaa0000aaaa000141414141414141422222222222222220055005500550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xea3d74752c6885
  | 6, 0, 0 => 0x47515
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
  | 0, 0 => 0x3fffffe01ce40e0f81f8000003fc0000380fb800e73f8f83f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1b5adff6fef52e8f95fc94a493fd0892b85fb825e7368b835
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
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf935d43c
  | 5, 0 => 0x9e7b792b85d3f3cd516275350c99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xb
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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

namespace S_103
def pairsG : List (Nat × Nat) := [(2, 66), (3, 35), (3, 67), (4, 36), (5, 37), (5, 69), (6, 38), (6, 70), (7, 39), (7, 71), (32, 36), (33, 35), (33, 37), (34, 35), (34, 38), (34, 98), (64, 66), (65, 67), (65, 69), (68, 69), (68, 70), (68, 100), (96, 98), (96, 100), (97, 99), (97, 101)]
def r1sG : List Nat := [2, 3, 3, 4, 5, 5, 6, 6, 7, 7, 32, 33, 33, 34, 34, 34, 64, 65, 65, 68, 68, 68, 96, 96, 97, 97]
def r2sG : List Nat := [66, 35, 67, 36, 37, 69, 38, 70, 39, 71, 36, 35, 37, 35, 38, 98, 66, 67, 69, 69, 70, 100, 98, 100, 99, 101]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [106683837850659, 106683267425349, 37526274654755, 37397425628195]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe6b51cbd57a150e646a842c9
  | 6, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55000000550000005500000055ff00000000000000ff00000000f0000000f0000000f0000000f0cc000000cc000000cc000000ccaa000000aa000000aa000000aa00000000ff00000000000000ffff000000ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x163c16c682c6885
  | 6, 0, 0 => 0x58d05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 104 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf9e4c9f03f0003803f80038f1f061b360fc0fffff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf1c4c9f83f56abc57f854faf1f0e3b3607c0a97ff82a5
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_103 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_103 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_103 == dom_103) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_103 goalM u ys) : RunD dom_103 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_103 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_103 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_103 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_103 roots_103 goal_103 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_103 goal_103 := by
    have h0 : isConstB dom_103 goal_103 = false := by decide +kernel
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

end S_103

theorem low_103 : Lower dom_103 roots_103 goal_103 7 := S_103.noCircuit

namespace S_109
def pairsG : List (Nat × Nat) := [(4, 12), (4, 36), (5, 13), (5, 37), (5, 69), (8, 12), (8, 40), (8, 72), (9, 13), (9, 41), (9, 73), (32, 36), (32, 40), (33, 37), (33, 41), (64, 72), (65, 69), (65, 73), (68, 69), (68, 76), (68, 100), (96, 100), (96, 104), (97, 101), (97, 105)]
def r1sG : List Nat := [4, 4, 5, 5, 5, 8, 8, 8, 9, 9, 9, 32, 32, 33, 33, 64, 65, 65, 68, 68, 68, 96, 96, 97, 97]
def r2sG : List Nat := [12, 36, 13, 37, 69, 12, 40, 72, 13, 41, 73, 36, 40, 37, 41, 72, 69, 73, 69, 76, 100, 100, 104, 101, 105]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [9918709507084, 74805533805640, 10313362056232, 9089780884748, 5914325683269]
def xsM : List Nat := roots_109.map (· &&& dom_109)
def goalM : Nat := goal_109 &&& dom_109
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd806ef5d74434ece47e98452
  | 6, 0 => 0xce061594
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00000c0c00000c0e22200002222000022220000222200cc000000cc000000cc000000cf333000000000000333300000000cc880000cc880000cc880000cc8b300000033000000330000003300c0c00000c0c00000c0c00000c0c3333000033330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x116e161d42c6885
  | 6, 0, 0 => 0x44705
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 110 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf1fff060d9c73fff03fe07800c1b3fe0001f8038003fff8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa16b6061d9c716a5035f07a4ae7fbfed2b5f957a527fff8490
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
  | 4, 0 => 0x48299554
  | 5, 0 => 0xce061594bab1f136acbe75807abcb1bf6f2d88bc5959fb8925001bc807152492
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x8696
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 1 => checkCutEntry dom_77 roots_77 5 s ws hint
  | 2 => checkCutEntry dom_108 roots_108 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_109 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_77 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_109 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_109 goalM u ys) : RunD dom_109 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_109 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_109 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_109 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_109 roots_109 goal_109 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_109 goal_109 := by
    have h0 : isConstB dom_109 goal_109 = false := by decide +kernel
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

end S_109

theorem low_109 : Lower dom_109 roots_109 goal_109 7 := S_109.noCircuit

theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000500050005000500, 32, 40)] (by decide +kernel) (by decide +kernel) low_114

def isoMv_59 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_iso isoMv_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

def isoMv_79 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_79 : Lower dom_79 roots_79 goal_79 6 :=
  lower_iso isoMv_79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

def isoMv_93 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_93 : Lower dom_93 roots_93 goal_93 6 :=
  lower_iso isoMv_93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

def isoMv_94 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_94 : Lower dom_94 roots_94 goal_94 7 :=
  lower_iso isoMv_94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62

def isoMv_110 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_110 : Lower dom_110 roots_110 goal_110 7 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62

def isoMv_115 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_115 : Lower dom_115 roots_115 goal_115 7 :=
  lower_iso isoMv_115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109

def isoMv_118 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_118 : Lower dom_118 roots_118 goal_118 7 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62

def isoMv_124 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 18), (3, 19), (3, 35), (4, 12), (4, 36), (5, 13), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 12), (8, 40), (9, 13), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (16, 18), (16, 48), (17, 19), (17, 49), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (24, 26), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (34, 38), (34, 42), (34, 50)]
def r1sG : List Nat := [2, 3, 3, 4, 4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 17, 17, 20, 20, 20, 21, 21, 21, 24, 24, 24, 25, 25, 25, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34]
def r2sG : List Nat := [18, 19, 35, 12, 36, 13, 37, 14, 22, 38, 15, 23, 39, 12, 40, 13, 41, 14, 26, 42, 15, 27, 43, 18, 48, 19, 49, 22, 28, 52, 23, 29, 53, 26, 28, 56, 27, 29, 57, 36, 40, 48, 35, 37, 41, 49, 35, 38, 42, 50]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [36314135661604, 23120364908562, 12125265732620, 36331550413347, 37474145611794, 36391445074480, 12125248759820, 36314303173155]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 3
  | 6 => 16
  | 7 => 12
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x964678907c6e39e2138fc5dd
  | 6, 0 => 0xed652011cd95c2e0b3bd8432a737f87271e7969558bcfd2341f538a13bd5fbc93bcc4b8e38f6b3ae34bd92e321f40ce01ae5543511c4020c0c19eec0022dc36b
  | 7, 0 => 0xee12c54deab44034d43a869fbc1d1430b749d50ab40748eeb03b1c5fa4234630608d2adc5d017f5149134c5c46d95771
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000cccc8888cccc88880f0f0f0f0f0f0f0fffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f088888888cccccccc00000000ffffffff
  | 0, 1 => 0xfffffafafffffafa0505050505050505aaaaaaaaaaaaaaaa0000ffff0000fffffafafafa00000000ccccccccccccccccfafafafafafafafa3333333333333333
  | 0, 2 => 0xffccffccffccffccffffffffffff0000ffffffffff00ff00ffffff00ffffff00ffffffffccccccccffffaaaaffffaaaaffaaffaaffaaffaaaaaaaaaaffffffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10623014e4198aa4188205
  | 6, 0, 0 => 0x39062541a441894063c8835158f11894c620c4a801883534a063bc831298e41894e620c4d4018834894061894d6018e41b505638d4d2b180720c4653906b1298e41a4486
  | 7, 0, 0 => 0x10625340c725c62535c0720d4d2b58e41894d701c831350d539062535c071894d631e841894d701c911894d339062535c0791062531c83129a07
  | 8, 0, 0 => 0xe41894d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe0000000000000000701c06ffff81fff801c007fff800000001f801ff80000001f8001ff80000001f87e1c007fffffffff
  | 0, 1 => 0xf1ffffc67ffbc38e018e60010f1c719c6719bff80007fffff0f00000000003c000007e1f870f1c7f9c67ff83fffff81e078
  | 0, 2 => 0xf01f801fffe1fffffff800000ffff801ff8000007fffffe000ffe0001f87e1c3c7ffff19c660f1ff19fff1983c7fffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff249525495244124af41d07ddd681fb5001e227fffa40903445fa41ff92a088a5f812bff8110492bd8761c0036dab6adab
  | 0, 1 => 0xbfbffffdeffff030a018c40011f1c719c67199dd80005bf6fc3f30491044953c4124afe1f873f3d7f9cefff83bedb501e078
  | 0, 2 => 0xf55fb6bfffebfffffffed5b57ffffed5ffdbf3337fffffedabfff6dbffd7f5e7e7ffff59d675f5ff59fff3b87c77def7bdef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | 6 => 40
  | 7 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd3cc45828f0d4f59586ecfa22da948f2
  | 6, 0 => 0xfdf4a2a0f80adb2cf79c521eedf6a642ddc41370d41e6794cc5e2823c2d474bfc0d361dbc060a091bd22ccf9b9c4a930b9653685b1869559b01efd54acd99b96a8fc3611a065672c9e626cf096ccd29d902d5b0c8fbe19f28c0b847c84fccbd18000379c69904ec960c081b740fa38423da4f02a38d4e1af333c76582eb1aa0b23f30f821f1e75001c44782919524156178028050ae213d909213d85082a043d
  | 7, 0 => 0xf9554771c708d5a6c68acfd0c43bc065ba47a138a0e187958302b3d677cbd1827319db9a69904ec969742fbe62a89ff74e31041e44efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc12102808810184080000202102070810000101420400003000010000140820200000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 21 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10
  | 6, 0 => 0x84074b79a70209876366034324354302
  | 6, 1 => 0x29ccaa2c
  | 7, 0 => 0x9d433036333034323433339d9
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 4 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 5 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 6 => checkCutEntry dom_55 roots_55 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 12 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 9 := S_63.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(2, 66), (3, 35), (3, 67), (4, 12), (4, 36), (5, 13), (5, 37), (5, 69), (6, 14), (6, 38), (6, 70), (7, 15), (7, 39), (7, 71), (8, 12), (8, 40), (8, 72), (9, 13), (9, 41), (9, 73), (10, 14), (10, 42), (10, 74), (11, 15), (11, 43), (11, 75), (32, 36), (32, 40), (33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (34, 42), (34, 98), (64, 66), (64, 72), (65, 67), (65, 69), (65, 73), (68, 69), (68, 70), (68, 76), (68, 100), (96, 98), (96, 100), (96, 104), (97, 99), (97, 101), (97, 105)]
def r1sG : List Nat := [2, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 32, 32, 33, 33, 33, 34, 34, 34, 34, 64, 64, 65, 65, 65, 68, 68, 68, 68, 96, 96, 96, 97, 97, 97]
def r2sG : List Nat := [66, 35, 67, 12, 36, 13, 37, 69, 14, 38, 70, 15, 39, 71, 12, 40, 72, 13, 41, 73, 14, 42, 74, 15, 43, 75, 36, 40, 35, 37, 41, 35, 38, 42, 98, 66, 72, 67, 69, 73, 69, 70, 76, 100, 98, 100, 104, 99, 101, 105]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [36314135661604, 37801152561699, 106699994303560, 12125265732620, 106682881936453, 37431785366563, 106683837850659, 37426464754984, 9918709507084, 106700447295560, 74814157294664, 106699992337448, 37414605497379, 9089780884748, 9918711416844]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 4 => 3
  | 5 => 30
  | 6 => 195
  | 7 => 265
  | 8 => 30
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x882cf2db4ed9519947659ce8
  | 5, 0 => 0xf63714e4e7d7ca0ee1fe85a0df2d9c3adbc719f1d9115284d0a5eab7ccf3cc85bbcc07edb33255efa942a127a77486a1a234f7379d27b1a090396af38f26c0788ef5fea1828a01cd79b8c7e5748910a561d5cf4e6105d69d3523bc003182869d28b094ac23b88b54236b20ff1fa75bab16fef5730fc2cc32
  | 6, 0 => 0x50ff926e4f0d1e364e3bffd74b41e53a49ad324546faa635459cbce7458f181742fc6e194283ac4142413390410aa0794072ff163d226d743c6fc3853c3c1d11398c0cca38f9958d36c288a735ddfeba34ff19f134624ef933a130a333938bd331b62dec2de7ea482c81c7b32b9b3b23296aad9f2790808626ea8b1d2356e316215ae4571f3d9da91f1e16401ecfca9c1e841f651c63f2e21c60a2381c24d8d41b62ca5e1a971b4c1a0ef0ef1a0b4a36199faedf187f959e17a532c11759cfe01754cd91174632f914906b8c13940318130d662310ced974105342c50f084b7b0ced3c020a6515f4099bd55f081290a0078384d106bd348405de4fbb05052e5e
  | 6, 1 => 0xaf7a5c17af1f3471af077a76ae93be78a951aecaa8a5cbb2a878d14ba6baa12ba4f1979ea4039b97a369abfaa1728c12a13c0eea9c9832349c07747399e4558395a54ee292f60b5a92080f5391bbf3468f76ffce8f390ac68eb776278e5fe9698deb77ee8d76fd838cb6f4a08b2895688a1dbba58a0be82f8902441286f887ba86b3ee4d862537ad837f061c814bc9b47f17e54b7db9fbfd792d092475a31b0e741a7b8471493c2a705b9235704ded656d1c59076c254b306bbe6fb96b4c6ce46add2ad46a224f8b6946768369045fda68fea23f6718118f6605b826644ae21863a69e9c63635ec35c19360e571bcbb056daee37565a107155b03d9254f27e0a
  | 6, 2 => 0xf8746261f86fb650f77ff80ef775282df708d3d6f69c0f09f6950699f5bd2a40f5974766f4b3f91af45f40f2f3c6245af0b615e7ece5d4fee84e90d5e7c1f580e60c105ce5602d44e2384583e0b47bc3e0951b23dd04b1f8dbbe64cddb496424daf0270dda91fb97d95293c6d83603afd7ed8898d3ccde7ad1e8f50ad05052ffcec270e5cda8a6b9cd2445adcc316160cb9d3f52caa5d980ca6a8519c9ad1f73c945f353c8fef6fbc7e72ddbc6c649c1c286b81fc052773abeb4e3f3be59d4fcbd032032bcfbebaebb4d3b0ebaa157f6baa01639b9a1b30eb93bc7c9b512bd19b50e7490b472e5c5b2a97a21b1e24f75b05bcbb6b03151bfb00829adaf993bb4
  | 6, 3 => 0xfb16c977faa3f735f9e347a7
  | 7, 0 => 0x3ab889e33a53c3583951551839377bff38c5596238a442973788608736eead7036b1472f3663178b34b80a8733f37b6932f77e973263a58030ca9b993008e6782e43133b2d92a31a2d88960c2d307a7f2b0c708c282ead802721e01d26c61a8624c60fe224b4619c2496e50c242388ec23410e882262f29d20ea1eee20711bf1201ada101e0692c41ba4410a1b8d09c81b85cc151a971b4c1a4657bc19547b5519309b1818c304951700baa212f4f34712a563a2129b58c81228ea0f12074c4511d6fcd1106ec0b9105f8f23102117ad0ff9b4950e35a79f0a16b1c908a35eb508a0a0b605052e5e043fea3203fb30e203679b1702d3cdcc00e81c42004d9b3e
  | 7, 1 => 0x73b6edf4718813607154bb156fe168016cca85bd6cadb89e6bd497416a3d10aa69af616d6826258e68066dc163e2df9763d8d4bd62da60b362d8cb9862b949e861beef946100b84560978fb5608a39f95f6d6c005f3f1f335e0732795d57eb305cb348a25c8c93235c40c8025bef9ff45b9bf0185b2ea9d559de1cab58476b5a57e5484657c5aaaa57b4c290574581d05656d942552177dd52bdae9a51ff4f2450766a3a4f55ba5a4f50bfb54f1df9b84c6159624c4df27c4b6feba84a9106df4a46292549b47f7549aa4ec749a1e6a349331d91492308e0491947da48294e4045e9bc024215bd7d41bf8ff03f8f8aef3e7addf63da9bb873d226d743c1c5396
  | 7, 2 => 0xb5b0760bb2565e3eb0aae7f5acb924e5a96eb818a9652137a964ad3ea810cecaa806c3f0a6f79e53a696218ea4e85830a4e7c4d3a3f1d657a2812212a0580b8b9f69f52c9e0c0bde9d91cd3d9c001ead9bf613d39bce82d49a7099869a62f4b69a3ac6af99c6e77a9943fbbc9905ae52972737f796d678d893699379920b2eab91fb5bc1906796b89036e6108fb859eb8e5fe9698e5d05eb8c99db0189325b808758e35c87486f7885fa483985ed7f23851b637084daec9483bd7a228365f29582a41d9480de59d27f46fa5b7ec354807e3b59cc7dedb8257d0298687cbee2737bf2181e7b353f8879dccf06796ac1ab77acca0577165ca475ab82c87436d5ab
  | 7, 3 => 0xf49e9df4f408d5b8f3a74a00f3399440f26ad79df1b1807ff0f641c7f0d84188f0c6f6c7f08213fbefc9b1d7edcd642cedc7f09debaa5577ea361d2ee9a23a5fe8df8e8ee8c8270be7fa000ae686acf6e55c0a5be28b1831e1a2b9c2e1202df0dffc7207decb6a83dd0625d6dcb31078dbdc0a97db78501fdb55272ad98114e4d885eb6dd818a50dd7cd27cad6186889d5e46428d51a4ddcd3ebc1ead3a983ccd2e60cf7d28dd89cd145e89dcf78d5c1cf44770dccf92b43c8360da8c7ac024fc78588a0c70509efc5c33eadc5b4aa86c5476c58c4275413c402d10ac30584a6c2bf08d7c1954e26c0eb6e1abea0ed2ebe94dbc8baf5bb5eb86aa1a3b6e3e474
  | 7, 4 => 0xfdfe2851fa933e0bf9f58c4ef8d77836f882393af5d92105f5674a89f4d8d728f4bae0d1
  | 8, 0 => 0xee17d85bebaa5577e50ac2afc63cd4e3b1606fc2b0028674acb924e5a54a46d9a3f1d657825c72ab8166842f7974cc85796ac1ab6f7009996bd4974164cd913457a7aa6b57517cde552177dd4ec968ed4d5615d9459ad3663cb3cd0b39b575da2e54f1832c92a79027bad6fd1c7fdeee1a971b4c0bb7c113
  | 9, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffa0000f0a00000fffa0000f0a0fff00000ff000000fff00000ff00ffaa0000f0a00000ffaa0000f0a0ffff0000ffff0000000000000000ffff0000ffff0000ffaa00000000ff000000ff000000ff000000ff00f0f00000f0a00000f0f00000f0a0cccc0000cccc0000cccc0000cccc
  | 0, 1 => 0xffff0000ffcc0000ffff00000000ffcc0000ffcc0000ffcc0000ffccffff0000ffff0000ff000000ff00f0f00000f0f00000f0f00000f0f0f0f000000f0f0000f0f000000f0fffff0000f0f00000ffff0000f0f0fffc0000ffcc0000fffc0000ffccaaaa0000aaaa0000aaaa0000aaaa
  | 0, 2 => 0xfffc0000fffc0000f0f00000f0f0ffff0000ffff0000ffff00000000ffff0000ffaa0000ffaa0000ffaa000000000f0f0000000000000f0faaaa0000a0a00000aaaa0000a0a0ffcc0000ffcc0000ffcc00000000ffff000000000000ffff00000000ffaa0000ffaa0000ffaa0000ff00
  | 0, 3 => 0xf0f00000f0f00000f0f00000f0fffcc0000ffcc0000ffcc0000ff00fff00000fff00000ff000000ff00ffff0000ffff0000f0f00000f0f0f0f00000f0f000000f0f00000f0fffaa0000ffaa0000ffaa0000ffaaffff0000ffaa0000ffff00000000ffff0000ffff0000ffaa0000ffaa
  | 0, 4 => 0xffffffff00000000000000000000fffffffa000000000000fffa00000000f0a00000f0a00000f0a00000f0a0ffaa000000000000ffaa00000000f0f0000000000000f0f00000000000ff000000ff000000ff000000ffffff0000aaaa0000aaaa0000aaaa
  | 0, 5 => 0x333300003333000033330000333300000000ffff000000000000ffff000f000000ff0000000f000000ff5555000055550000555500005555ffff0000ff000000ff000000ff00ffff0000ffaa0000ffff0000ffaa0000000000000000ffff0000fffffffa0000ffaa0000fffa0000ffaa
  | 0, 6 => 0xaaaa0000aaaa00000a0a00000a0a0033000000330000003300000033fafa0000fafa0000fafa0000fafacccc0000cccc0000cccc00000000fffc0000fffc00000000000000000055000000550000005500000055ffee0000ffee0000000000000000f0f00000f0f00000000000000000
  | 0, 7 => 0xf0f00000f0f00000f0f000000000faea0000faea0000faea0000faea0505000055550000050500005555aaaa0000aaaa0000aaaa0000fffffafa0000aaaa0000fafa0000aaaaaaaa0000aaaa0000fafa0000fafaaaaa0000aaaa0000888800008888fcec0000fcec0000fcec0000fcec
  | 0, 8 => 0xffff0000aaaa0000ffff0000aaaaffff0000ffff0000aaaa0000aaaaf0f00000f0f00000f0000000f000ffaa0000ffaa0000000000000000fffc000000000000fffc00000000ffff00000f0f0000ffff00000000ffff0000ffff0000f0f0000000005454000054540000545400005454
  | 0, 9 => 0xfcfc0000fccc0000fcfc0000fcccfff00000ffa00000fff00000ffa000000000000000000f0f0000ffffffaa0000ffaa0000ffaa00000000fcfc0000ecec0000fcfc0000ececfcfc0000fcfc0000fcfc0000fcfcf0c00000f0c00000f0c00000f0c0fcfc0000cccc0000fcfc0000cccc
  | 0, 10 => 0xffff0000ffff00000f0f00000f0f0f0f00000f0f0000000000000000cccc0000cccc00000c0c00000c0caaa80000aaa80000aaa80000aaa8fffc0000fffc0000fffc0000fffc000000000000000000ff000000ffffff00000f0f0000ffff00000f0f0f0f0000000000000f0f00000000
  | 0, 11 => 0xfafa0000faaa0000fafa0000faaacccc0000cccc0000888800008888aaaa0000aaaa0000aaaa00000000ffff0000ffcc0000ffff0000ffccffcc000000000000ffcc00000000ffff0000ff000000ffff0000ff00fff00000fff00000fff00000fff0ffff0000ffff0000f0f00000f000
  | 0, 12 => 0xffcc0000ffcc0000000000000000f0f00000f0f00000f0f00000f000cccc0000cccc0000cc880000cc88f0f00000a0a00000f0f00000a0a0a8a80000a8a80000a8a80000a8a8cccc0000cccc0000fcfc0000fcfcffff000000000000000000000000f0f00000f0000000f0f00000f000
  | 0, 13 => 0xafaf0000afaf0000aaaa0000aaaa5555000055550000555500000000ffee0000ffee0000aaaa0000aaaacccc0000cccc0000cccc0000ffffffff0000ffff0000ffcc0000ffcc55550000505000005555000050503333000033330000333300000000aaaa0000aaaa0000aa880000aa88
  | 0, 14 => 0xffff0000fafa0000ffff0000fafaffee0000ffee0000ffee0000ffee000f0000000f0000000f0000000ffffa0000fffa0000fffa0000fffafca80000fca80000fca80000fca8abab0000abab0000abab0000abab00000000000000000f0f00000f0faaaa0000afaf0000aaaa0000afaf
  | 0, 15 => 0xffff0000ffff0000ffff0000aaaaffff0000fcfc0000ffff0000fcfceeee0000eeee0000eeee0000eeee0000000055550000000000005555afaf0000afaf0000afaf0000afafffff0000f0f00000f0f00000f0f0ffff0000cccc0000ffff0000ccccffff0000f0f00000ffff00000000
  | 1, 0 => 0xffff0000ffff0000ffff0000ccccffff0000ffff0000fff00000fff0ffff0000ffff0000ffff0000f0f0fefe0000fefe0000fefe0000fefeff0f0000ff0f0000ff0f0000ff0fcfcf0000cfcf0000cfcf0000cfcf0000000000000000ffff00000000ffff0000eeee0000ffff0000eeee
  | 1, 1 => 0xf0f0000000000000f0f00000000000000000f0f00000f0f00000000000ff00000000000000ff00000000ffff0000000000000000ffff0000fff00000ffff0000fff0ffff0000ffff0000cccc0000ccccffff0000ffff0000fcfc0000fcfc0505000005050000050500000505
  | 1, 2 => 0xffff0000ffff0000ffff0000ff000303000003030000030300000303ffff0000ffff0000fafa0000fafa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x70600044060500044030201004
  | 5, 0, 0 => 0x160200201f50a060e08045111e1a0c045111a1d1c005110200081b50a061a000451918020c005110e0d170851615020c005060008140450a06001304511120d0c085110e100c0450f0e0d0c085020b00080450a090608045
  | 5, 0, 1 => 0xa00082d0450a06002c045160e2b0c0852a03020c005290a06000850a280600045020c0020275160e020c205020c0008265250224000452302010004505022200045160c0020215110e1d1c085
  | 6, 0, 0 => 0x110d0c0836046002911060c00086001128060c00046000f0e020c080460029110e02081f6000a060200080460029110e0d0c086001105020c0004600110235240004600110234081f04600110e020c083360011020c2f3204600110e020c0831600111a021c0030600111a022f1f046000200081f2e046
  | 6, 0, 1 => 0x110e021c083060011020c003d04600110e022c1f04600111d021c000860011020c003c04600110e0d0c2c04600110c34082104600111a1d0c00046002911023b0c00600110200081f046001102081f36046002911023a0c00600110200391f046001102380c08046001112020c08046001102001f37046
  | 6, 0, 2 => 0x290c0008212e600420200081f04600110e1d0c0804600021c00082e3060002082f1f2e04600290a0222000860002002c1f2e0460011024100081f600110c00082d0460011020c004004600111a020c3404600110c0039210460011021c3f0008600290200081f2e600110e023e0c0460011060c002c046
  | 6, 0, 3 => 0x11023e0c00046001102480c2c046001115020c00046001109060c0804600291a020c002e6000c082f212e046000c002c212e04600110c41000821600291102480c086004716020c004660011021c4500086002a23020c00046000a0222002c0460029110200081f6001118020c0044600430e020c08046
  | 6, 0, 4 => 0x20c00392e0460016023b0c000460051020008500460011024f0c08046114e020c00080470011020c00084d60016060c000804600290e020c082e600162b020c0008600114c020c000460011024b0c08046001a020c2f2e0460011024a490804600110e020c3904600111a020c4100600110e021708046
  | 6, 0, 5 => 0x1102000857566001102081f5504600111a03020c006000a022200130460029110c082f2160029110c002c2160011022c2f1f04600110e020c54046001153024908046001102001f32046000e020c2c2e04600110e020c4108600291102082f1f600110e0c085204600291102002c1f600020c08362e046
  | 6, 0, 6 => 0x11025f0c00046001102085e1f0460011023b001f046001602480c08046001102005d1f0460029111a020c2f600110e0d1c0c0860029020c00082e600110600081f046005c5b020c08046005a0a59000804600110c2c2f2104600022200081404600110200131f0460011020c580008600110e0d081f046
  | 6, 0, 7 => 0x11020c2c3604600111a020c6504600110235640004600160c00082161600110200201f04600110200631f0460029110e020c2c6001102620c0804600110c085e2104600113b0c0021046002911020c0836600110c005d21046001128020c0004600160200081f61600110c001321046001159600008046
  | 6, 0, 8 => 0xa220008210460029020c002c2e600110c00202104600110c0063210460011020c006a04600110248081f04600000a06000804500111a020c5e0460011020c086904600110e020c6804600110e0d0c0867600111a02010004600251a020c000460000081f212e0460011061a0c00046001102660008046
  | 6, 0, 9 => 0x110e023b0c0460016110e0d0c086000a1a02220004600110e020c5d0460011480c08210460011060e0c0804600020c2c2f2e04600116b020c0867600291102620c0860011020c41002c600191a020c0004600110e020c1304600020c00322e046001a02001f2e04600161a020c006160029020c082f2e6
  | 6, 0, 10 => 0x110e020c2004600110e020c630460011020c007004600020c005d2e046001102006f1f04600020c00082761600111a02480c04600020c00132e046000e02081f2e0460011020c006e04600160e020c08616000e0d0c082e046001109020c0804600111a02380c04600110e020c6d0460011020c6c08046
  | 6, 0, 11 => 0xa026000080460029111a02001f60011023a0c00046001174022400046000016020c0020500111c0008213060011020100080460011082f1f21046001102730c000460011020c00720460011002c1f21046000a060c000804600110200087130600111a020c0031600291100081f216000a0e022208046
  | 6, 0, 12 => 0x110e2b0c08046002911020c0032600020c00632e046
  | 7, 0, 0 => 0xa02220008046111a020c001f047110d021c0c000870011020c0020046110c0008212e047291611020c00087111a02350c00047111a020c2200047110d0200081f047000200081f2e04629110e020c0804711020c0008750470016020c0008616110c00460821047111a024a0c00047110c00081f21047
  | 7, 0, 1 => 0x111a020c002e04711761a020c000471611020c082f04747110200081f047110e024a0c0804700110200081f0461611020c002c04711181a020c0004711020c64000804729020c00082e047000c0008212e046111a020c004604711590200081f0470a110200081f0475a020c00082e047110e020c4908047
  | 7, 0, 2 => 0x297911020c00087110e020c460804747110c0008210475c110e020c08047110e020c081f0477811020c0008047001a020c002e0465a0a020c000804711020c410008047110e02350c080470a110c0008210471a020c00082e047110e020c220804711020008571f0477711020c0008047001102480c08046
  | 7, 0, 3 => 0x110e020c082e0477911020c002c0471174020c000804702350c00082e04711530e020c0804711760e020c080471611020c00460870a115902000804711020c00087c04711024a1c00080470a111a020c0004711020c6000080471102007b081f047111a020c240004711027a0c0008047024a0c00082e047
  | 7, 0, 4 => 0x295a11020c00087291181020c000872a111a020c00047116b0e020c08047001102002c1f0468011020c00080477f11020c00080477e11020c000804711021c00081f047020c0046082e047000e020c082e046020c00081f2e04711027d00081f04747111a020c000470029110200081f611020c490008047
  | 7, 0, 5 => 0x111c0c00082104711020c8200080475a11020c082f0475c11020c00080475a11020c002c04711020c00081f047471102350c0004711020c000871047110c7d0008210470a110e020c0804716110d020c000870029110c00082160a020c2200080471106020c00080470011021c0008306001102082f1f046
  | 7, 0, 6 => 0x1102840c00080477911024a0c08047111a020c7d000471611020c005d047110e0200081f0470029111a020c0061118020c000804751110200081f047110e0d0c000804700110c082f2104629111a020c0008711830200081f0474711020c004604700110c002c210460d020c00082e04747110e020c08047
  | 7, 0, 7 => 0x116b020c00080471186020c0008047291102350c000872911020c220008747020c00082e04700111a020c2f04600020c00082e0461159021c0008047111a020c082f0472911024a0c00087111a021c0c0004759020c00082e0470a020c00082e0471153020c00080478511020c00080471176020c0008047
  | 7, 0, 8 => 0x110e021c0c080470011020c083604611020c0008880471102350c082f047110200081f043078711020c00080477916020c0008047112b020c000804711020c22002c047110e020c7d080470029110e020c0860a11020c00080472911020c00081f711020c2400080471102350c7d0004711024a0c002c047
  | 7, 0, 9 => 0x29110d020c00087111a020c0032047110c00082104307020c7d00082e0470029020c00082e62a11020c00080471611021c0c0008711020c0008570472911020c00082e711028a00081f04711021c0c000830700110e020c2c04611020c082f1f04716110200081f04711020c002c1f0471102890c0008047
  | 7, 0, 10 => 0x110d020c082f047110d020c002c04711020c00088d047291159020c00087290a11020c0008700020c082f2e04600020c002c2e0460011020c4100086020c00082e048c711020c007b08047110c8a0008210475a16020c0008047021c0c00082e04716110c00082104711020c002c2e0478b11020c0008047
  | 7, 0, 11 => 0x110200081f046174711020c082f0470e020c00082e04711021c0c00080471159020c082f047111a020c8a000470a11020c082f0471159020c002c0470a11020c002c04716111a020c00047110e020c080467779110200081f047294711020c00087002911020c00086111a020c0004447111a020c0004307
  | 7, 0, 12 => 0x29110200081f04779111a020c00047001100081f21046110e020c083604711020c0008270475111020c0008047110e020c8a0804711020c3f00080471183020c000804716110e020c080475a110200081f04716020c22000804711020c8e0008047110e020c0804307111d020c000804779110c000821047
  | 7, 0, 13 => 0x20c8a00082e0470011020c0032046111a020c000461716020c00082e04700111a02001f04611020c000832047002911020c082f611024a0c0063047111a0200081f047002911020c002c61102900c0008047020c00082e043072911021c0c00087020c00082e8f0475a11590c0008047110c00082104617
  | 7, 0, 14 => 0xa11020c001304729110e020c0008711023500081f04711022200081f047111a23020c0004711020c00088f04779110e020c080472911020c8e000870011020c2c2f04611024a00081f047110200081f0456711021c0c082f04711020c4500080471611020c340804711021c0c002c04729110c000821047
  | 7, 0, 15 => 0x11741a020c000479211020c00080474716020c0008047110200081f50047110e020c080461711020c00081404711028200081f04711020046081f047114a0c00082104700110e02081f04611020c00083604711020c00085204700110e0d0c080461611020c000804711020c00089104729111a020c00047
  | 7, 1, 0 => 0x110200081f2e04711024a0c7d0804711350c0008210470011023b0c00046110c2200082104711023b0c0008047110e5b020c08047110e020c002c0470011060c0008046
  | 8, 0, 0 => 0x20c00082e04611020c00082e04711020c00460804700110e020c0804611020c00081f0471102350c000804711020c22000804711024a0c000804700111a020c00046111a020c00080472911020c000804700110c0008210465a11020c000804711020c00080461700110200081f0467911020c0008047
  | 8, 0, 1 => 0x11020c8a00080471611020c000804711020c000804307110e020c00080470011020c082f0460011020c002c04611021c0c000804711020c7d0008047002911020c000864711020c00080470011020c00080461159020c00080470a11020c0008047110d020c0008047
  | 9, 0, 0 => 0x11020c0008046
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 60
  | 7 => 60
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0001c000e380000003ffc000e0001c000e383fff800000000fffe1c0000000000003ffc000000000000e380000783f03f07
  | 0, 1 => 0xfc01ff0000000000783ffff07fffe00fff00000f0000003ff8003e00fff001fff07fc003ff80001e0ffffc1f80e0738e38e6
  | 0, 2 => 0x3c000000ffe3fffffc000000fc381cfffe39800f803ffc007e0001c000e380000780000000fc01ff000000380e073ffc000
  | 0, 3 => 0xfc3ffffff001c000783ffc00003c000fff0003fff800003ff803c1fffff001f80e073fff8e6fc39ff0000003fff873fff8e6
  | 0, 4 => 0xffffffff00003ffffffe0001c00000000000000038e0e0001c0000000000000000000ffffff000fffff0e0738e38e6
  | 0, 5 => 0xfffe1f03f03e00ff803ffffffffffff000fffc7f1f8c71c719fc0000fff0003f0e7fffff8e60001fffffffff80e073fff8e6
  | 0, 6 => 0xe0381ce38001bfff87c0000f8e3f81ce38fff800078000000003c00000000007f1f8c000719e0380000000000f0000000000
  | 0, 7 => 0x3c000000000380e0738e3fe61fc7e31c71c6780e073ffffffe0381ce38e39b80e0738e3ffee03800e00e018000783f03fe7
  | 0, 8 => 0xfc39ffe38e39bfff8738e38e603c000000000380e0000000000001e00000003f0fffc000000fffe0000000000f0780700719
  | 0, 9 => 0x1e0fc0fc1c000003fff8e00001fffffffff80e0700000000001e0fc0ff9c0f0783f03fff000000000fc00000783f03f07
  | 0, 10 => 0xfffffffff001ff0f8000000000001e0fc0001c0000038e38e603c1e0ffffffc0007fc003ffffc3ffffff001ff007fc000000
  | 0, 11 => 0xe0381ce38e398000003803806e0381c0000003f007ffffff070001e00000003f007ffffc00003c000fffffe3fff800000000
  | 0, 12 => 0xf0000000000000000fc0e0180000000038e0000000e00e398000783f03ffffc00000000000000000000000
  | 0, 13 => 0xfc3e1ce38e3987f1f8c000000e0381ce38e398000783ffffffffffe0ffffc1c7f078c000718fffe1f000000380e0038e3806
  | 0, 14 => 0xfff9ffe38fffb80e7f3ffffe7fc3fff000001f8fe073fffffe000000fc0e39bf0f87f8ff8e60001fffff001f80f873fff8e7
  | 0, 15 => 0xffffffe38e39bff07fff03fffe039fcff8ff9c0f180071c719fc3ffffffe39fff0000003ff8fc01fffc0fc1fff07fc000000
  | 1, 0 => 0xfffffffc0fc1ffff803fffff8ffffff000ffe38fe7f3fe3ffffc3ffffff001ff0ffffffff070001ff0000003f0e7fffe3fe7
  | 1, 1 => 0x3c000000ffe0000000003ff803fe00000fffc0ff800000000ffc1fffffffe3ffff83f03f07ffffe0fc0fffc701f8c71c001
  | 1, 2 => 0x3ffffffffc000fc3e1f03f0003fff8738e3ffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfb50ff6dbefeb6c936fffdb78f150be6dbe7abfffc02492485ffffbedb6d31e44924bffc9284b5049249efe0922f93f03f07
  | 0, 1 => 0xffafffdb6d95ed6bfdbffff2fffff92fffb6b52f4124927ff84a2e499244957ff47fdb6fffaffafffffffdff81e0f38e38e6
  | 0, 2 => 0xffff49b6dfff7ffffff6db6d7ff7dbefffe7b800b802490005e0503c618e38ad6bfdb6db607fe01ff492494bc5f2fbfff9ee
  | 0, 3 => 0xb42fb6db6001ed6bfdbffff2fdbf492fffb6a3fffd26db7ffd4bd0b6492920bc5f2fbfff9eeff7dffdb6cb5bfffefbfffdef
  | 0, 4 => 0x24924a3f80400924928fa00ff49249490540209279e8f000be49241092801240012506edb6d000db5ff9e4f38e38e6
  | 0, 5 => 0xdb741b03f03e007f802db6dad24db24000921c7e1f0c71c719ff2592fff24a3fdf7fffffbfe0000ff6db6debedf3fffffbfe
  | 0, 6 => 0xe07834c3082192940240000d0ebf87de79fff8922f93603607ffff0092492143a0d04000611f5ff0092492152f4000002480
  | 0, 7 => 0x4bd049000db4387e1f39e7fee1587821c7142781e0f39e79eeea787de38ebdb81e1f79e7bfee07824e20e219976fb3f27fef
  | 0, 8 => 0xfe79ffebaebdbfffcf3cf3ce74bd000249b6a3c5f002492084fe01ff492494bf8bfff6d9257ffff49924db543e0f04704719
  | 0, 9 => 0x6f8bedfc9fdff6dd36ffffbf80000b66db24abc5f2fb6db0c66edbedfc8ffddbf6fb7f27fff018040249fca1ba2fb7f03f57
  | 0, 10 => 0xffffb6db6921ed0bc02490005248ba4d80901f81e0f38e38e6ffffffffffffc0001b4001252fe2fffdb6495ed006d9248002
  | 0, 11 => 0xeb787de79eff8922c93c03c07e0783cc30c31bfebfffffff7fb401f6492480bfc97ffffdb7adbf4dbfffffe3fffd26db7ffd
  | 0, 12 => 0xb5af0092490152f4124927ff8248ba4fc0f41d294124823af060582ce08e398922fb7f27f7ffe010000000012c0124925b78
  | 0, 13 => 0xf47f3cf3ce39c7e1f0c618611f5ff3cf3cf39c922f93f27f2ffffff6ffffebc7e070c30c718db741b036034381e0d38e38a6
  | 0, 14 => 0xfff9ffefbfffbd7fffbffffef240b24000001feff3fffffffe6158acfc9e7bbc1f0fb8fb8e60000b6492000b81f8f3cf38e7
  | 0, 15 => 0xfffffffbefbdfff6ffff6ffffe4fbfcff8ff9c061800514509f47fbefbee39fff4524927ff8fe8bfffd2fd5fff47fd24b6d2
  | 1, 0 => 0xffffffff6ff5fffff6ffffffdfffffffffffffbfeff7fe7fffb52fb6fff24bed2bfdbfdbf070000ff492494bfbeffffebff7
  | 1, 1 => 0x1d000249b6a0000124925b7800da00000921407f802492485fff5fffffffebffff93f93f87ffffedfedfffc501e08618001
  | 1, 2 => 0x3ffffffffffff9024120360003fffdf7df7fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 147 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 147 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 147 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 147 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 18
  | 6 => 283
  | 7 => 395
  | 8 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf7a0886a
  | 5, 0 => 0xfb9bb2e3f708d3d6e935b35ce6d6ce7ee4a17613e480db5dd82e0549d6654941d23a7ca1c67b8e71ba69e9c8b93bc7c95d94ff79347e1e952702bf692451530c204bd1e41dd77fd9
  | 6, 0 => 0x350a0d3933c0eaf733b0dcb0336186aa32ac69d53246096832039d5c320086bd31988c223119a284308b223c3008b2782f6821fb2de64d882c92a7902c0a7d332ad36d5829acdf9c28d163c92721e01d264054442624da072508f26724b4cc64247a721f242ae82a23695f4a21ff72ab20d53ca520711bf11f221fd51e60aaa11b6d42a218d1bad918bf3bf41883290d17d9dbff1700baa216bc4ebf15f3aea215a199231587eb001495c5541366a33a12b75d48129f96ce11d6fcd110bca32b10acc08e102117ad0da3eced0b67a0b80adf2f030a6b429404b53d6303679b17035754150327783a028cc1c80287c42f026911f801ef1ff701d1085a006d3b21
  | 6, 1 => 0x7a86a7017a0beded79dccf0679200b2078477f997436a1ab74236060740568d572eb32f672b38f7971347ed76f277c5a6debe8ed6bd497416825f18e6651246264571da264023ae563ef3c0d6054e9d65f3f1f335f22689a5e02a3605d1644d55c3355645ba291e95a7191c859c631205832961457517cde530aa44152b290a15206aea150f7e02a4f1df9b84cb532884b6feba84a9248104a9106df49f0618449eca21449331d914828cd20460f413045fef78d440e09da426967eb422473c1420d514241e93cc641d0e86441bf8ff0410f17fd401b03403cb3cd0b3c2ba2ae3b7ee8953a9c0e0939ee477039b2ec4536caecd936103b7735f52bdc352a17e2
  | 6, 2 => 0xb234c1bcb1606fc2b0e19493b0028674af6e9e0eae039dbcadd21091abcf5cd7aa01f75aa8ca2dcca7a661e9a63634aca5e0c257a571a5aea482d909a3f1d657a2355c1fa0e0cdbba099ebe39fd0811c9fb8225f9bce82d49bae375c9b1fb7149a9010299a7099869a62f4b69a4b67f2987228ec96c28d1d96330ec695aad8c993bfd0ff92dfb0e192222e9590a02fbd8eb5bd3f8ea6a1288db241bc8d6193b48d194a698a7c6a028a677d3f8a1bba4f8947f0d88878e64787f5406c87a799ac8722f79f8621bb71852b597384fe66ec84d107c88344c86e816bef028166842f8110878980e4249d7f2a5a2c7e2938c37dc9798f7ca7cc0b7b69d73b7abbc92d
  | 6, 3 => 0xe8e8ac89e8d86763e7c134a0e77219c9e6e2ea56e6146359e5d0901de433874fe3458b48e3198abbe0f4ec75df93d248df28f3e3decb3683de9f0fa9de87ed16de2aa606dcbe8172db6169acda529b35d9a62a59d7d86c73d5e46428d57fdcdbd4e75e12d3ebc1ead2b03e24d28dd89cd24e037ed221a092d146ba30d067d621d015f9eacefb1d98ce9122dccd3242d1ca8a3f6dca838ab4ca69d308ca5ce049c97f56cac93c7a14c8c51579c5c33eadc46d9f3ac2c8eaacc28f18a9c03f0e69bd9e862fbd3c68d3bd1ba602bbfe3f10bb4ab70db8c21547b8038724b7d64c6cb7c7490db64cfb42b52cb802b3e8010fb39815aeb2f71d13b29492feb251b6af
  | 6, 4 => 0xfe435d3afdb9b9eafd0cd8ccfb4c14f3fa8f2abff95aa735f8d77836f746a3f8f7040fd1f64668b1f50e82daf4bae0d1f40a7ca5f3d1eb95f33595bff0db5112f08213fbf026324af001cdc9ef5b7809ef325f00ee7c5eaaed49f718ecf4a090ecebb351ec5d3309ec0aa8f2
  | 7, 0 => 0x2a0ec17f29a2c9bd2841782f27c16f8927bad6fd27292d4d2697e8a62633e43024a0efe6224204df21442fbb204bc7c71f7c51da1f2faccf1e11c3ee1da2b6a41d9cdd2c1d8849071d5650581cfe01c51cb3daa01c7fdeee1b42de9d1a9c2cfa1a221b5f19f66f3e194ff85a1823a1bd181f381417d5617b177ea1cc1762f54816e06d6c1504ae4214918c821456a03413a6c4f4135336fc129ec5ba10a32a83102f2ef80ff5fcaa0fa06e890f7534950d22c07c0cc115580c76dd640c7364380bb7c1130acff6c40ab9dad909e0560f08826cc10856e82b084ab293079614d706edf20005b0f1af04a94a9804607c1303ead5ab027da03f01ef1ff700fc745e
  | 7, 1 => 0x51b67574506d2f9c4f5fc5344ee7ca0c4eda5bcd4ec968ed4d5615d94ca7f7804c79ca814c36993b4b5e4d3f4b276fc64b1be1334aa3da7b49c3c06048aa7723485095ef480f588746f94c454634c66045c4f617459ad366459a9f66455b024844fa0ee944ca930944034ea043d58eb942d719ef41fbb7b841b9e6ce41954ff93fefe83d3f7302173f0b31163ef92e303e91feef3d8cd4ba3cb3cd0b3c29d5943bb6c6f53bb1aca63a40537c39b575da39a9fcf539698aa8382f707437c428eb36d61ca9368bf29c3613cc4334c2156134b780b2349f360f32cfe69132814ed23207c25c2f99c3b52e54f1832c92a7902c4e637b2bcfa11f2b405cec2abd5275
  | 7, 2 => 0x78e3b47977716025776d4a3d7626cced75ef633875e6d6c47594bef97380095b7317019972de74f772ce2dd57216a8ac7168f84471347ed770b83143705cde3b6f7009996f5d1fae6f3349a86ec223ee6e93cc4d6db2c1ee6d5098dc6d2add816c54ef556c5425476b35c94b6b2672546ad6ebab6a80805f69611db26938672e68b0cc426851781f6755e53166d0083c66528660652e3e1f652bf8a464cd913462ee45c261e9316a61847d1760734f7f5e4edd165cf0f3c85b550c985b2644555b2595195a10b1ea5a08fd2359fa84fe59b6febb59616ed158307e02583052a457fb54d957a7aa6b57517cde54fcfda854de034f5424741b5292c41151ed51d9
  | 7, 3 => 0xa225af67a1ca6833a17e5cc8a1058be4a0d77ad3a0d4638fa03bd43ea03b3b769e3edea99d2db1119d08d79e9ce335269b63f2e89a9053da98d72b3f980f6e2a9791fca99772425596692c9895d4f1c49533b35894c77cc794bcbbec94483efc9285b16a919be29a90f792c08fb62fa98f91f3ba8f5c73f68dcab6438db1c47c8d034d1387a195fe87514838864e4d4d8643acb08551c2428425b93b83a12ed683453e5182ef27f28290013e825c72ab818a1dbf8166842f80d73faa806f17c27fe6e1fa7fb667f57ef30aa07ea564857e89c4467e7a39bc7e4e0aaf7d71be577d70c0917d656b327d50016c7ac02b0d7a32fc937a0006cc798664307974cc85
  | 7, 4 => 0xcb77eb28cb57d374cb49e30bcb434586cabea4f0c9d0e61cc8d116d2c89fd233c8986371c853e5fac7d59901c742b862c6ea5468c63cd4e3c619e221c5052eddc4c709e0c4547d8ec3c54f01c224757bc1df7fefc0aa727bbf6e874ebf34c05cbb627d67b97c5ee4b8f47ec0b8d61784b7f1a383b7c7490db5d0eae6b5c5e686b5765e35b4bb0b98b485f76bb41fa4ceb3e566eeb2c1f90cb2c1bb80b1cf1177b1b0cb74b1606fc2b0f874f0b0713355b0028674afd1632bafccb39daf8e9f3baf44eff1aeecf633ad8f0ce5ad042f43acaebcb4ac92888dab3a726caaa21efaa92693c7a8349c16a7de80e0a7d07e08a6b10b63a54a46d9a4e029afa310a4af
  | 7, 5 => 0xf6e1774af6b11bdcf64668b1f636c076f625d425f5debaa7f4424e84f430fc97f3481180f2236585f21e610ef132a566f0db5112ef5143ffeed62b88ee17d85beddcf9e1ed206beeec60ad9beadf3822e9de054be9ce0a8ae7dff06ce7b38d80e78dd3d7e733d936e7126db9e64e1250e5f9c30fe5e0f559e5673058e50ac2afe4e1993be4b5364fe4afc7a3e3bd063be364f421e30b8310e3081fd9e25509ffe01fd6dcdf171427dcfe1ad6db9910a3d9e66a7cd72ffdb8d5d306d4d544326cd4bb51d0d49d4136d3e6491ed2e6fa5ed28f5356d0ab28dfd006b3c6d0069a79cf8f816bcdb44bc3cd85be64cd79e86fcd799622ccdd20b9ccb05985cb94bb10
  | 7, 6 => 0xfeb0f725fda5cfacfca45aa7fc71bca4fc60950afac9505ffa72af9dfa640fbcf9c5743df86b4b7df6efe83f
  | 8, 0 => 0xfca45aa7d9e66a7cc853e5fac742b862c224757bad042f439ce3352698d72b3f96692c988d034d138425b93b7ef30aa036d61ca9204bc7c70ff5fcaa
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xd11050008020a000084100009082000811050000c20a000184100000003000021050001c2080004841400050828000e1020000000e00048408000308100002102000142080020441000000028000e10500014205502048100000000d40812050000000600000008000000200000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x4518c66000000948018041
  | 6, 0 => 0x482216c1cd53d80288a2294422b9a562d2052507
  | 6, 1 => 0x2daa3a9400ab2889a84d294707a1c3934a279425
  | 6, 2 => 0xbd9c5ac2e915842a5661a9470b0c2d096422d56e
  | 6, 3 => 0xc81d7053094d5313c245744f075ab598c550a561
  | 6, 4 => 0x2cafc55472a4492db49284b32b2a13d8e150c15
  | 6, 5 => 0x2a4a10b2a7a84e26ed959d44f0a0f714ca270022
  | 6, 6 => 0x48442d0b23104670a622563374884108a0b28842
  | 6, 7 => 0xa7548bc032a5202de01b56591e8e2bcb1984d30
  | 6, 8 => 0x47011585760252812309d651242e4c10e
  | 7, 0 => 0x13503c4048841028254950d655352944008925
  | 7, 1 => 0x2a6a91167610a692c9224a4f5014a208927486c9
  | 7, 2 => 0x68aa1608414a44188d65082c210aaeb5ea211682
  | 7, 3 => 0xc2454104a11a4a2024350ac56025220a575904b1
  | 7, 4 => 0x4865a2a0a550ef7002c5a88a11642b0844110449
  | 7, 5 => 0x14c6a089313d541124a21272a839752a6b512601
  | 7, 6 => 0x8269080589ab011050112441054210846901522
  | 7, 7 => 0xd25d50a4254a4210842a0cd3710c2209c3528eb5
  | 7, 8 => 0x4852d0a1894242208ab90b58114ca93f03170429
  | 7, 9 => 0x8884210b492a409aa5342c02111720cde49c0430
  | 7, 10 => 0x10721094424d758102a9160224d6c0c89222e8a2
  | 7, 11 => 0x2d4291d1220874b08449080b20c8412d50510af5
  | 7, 12 => 0x449715f582454
  | 8, 0 => 0x2449484210a42210522
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 1 => checkCutEntry dom_79 roots_79 6 s ws hint
  | 2 => checkCutEntry dom_103 roots_103 7 s ws hint
  | 3 => checkCutEntry dom_77 roots_77 5 s ws hint
  | 4 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 5 => checkCutEntry dom_109 roots_109 7 s ws hint
  | 6 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 7 => checkCutEntry dom_108 roots_108 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_77 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 30 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 30 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 195 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 195 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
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
private theorem z7_256 : ∀ i, 256 ≤ i → i < 265 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 256 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 265 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 30 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 30 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 10 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 10 := S_111.noCircuit

theorem low_123 : Lower dom_123 roots_123 goal_123 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f00, 32, 40)] (by decide +kernel) (by decide +kernel) low_115

namespace S_126
def pairsG : List (Nat × Nat) := [(2, 18), (2, 66), (4, 12), (4, 36), (6, 14), (6, 22), (6, 38), (6, 70), (8, 12), (8, 40), (8, 72), (10, 14), (10, 26), (10, 42), (10, 74), (16, 18), (16, 48), (16, 80), (20, 22), (20, 28), (20, 52), (20, 84), (24, 26), (24, 28), (24, 56), (24, 88), (32, 36), (32, 40), (32, 48), (34, 38), (34, 42), (34, 50), (34, 98), (64, 66), (64, 72), (64, 80), (68, 70), (68, 76), (68, 84), (68, 100), (96, 98), (96, 100), (96, 104), (96, 112)]
def r1sG : List Nat := [2, 2, 4, 4, 6, 6, 6, 6, 8, 8, 8, 10, 10, 10, 10, 16, 16, 16, 20, 20, 20, 20, 24, 24, 24, 24, 32, 32, 32, 34, 34, 34, 34, 64, 64, 64, 68, 68, 68, 68, 96, 96, 96, 96]
def r2sG : List Nat := [18, 66, 12, 36, 14, 22, 38, 70, 12, 40, 72, 14, 26, 42, 74, 18, 48, 80, 22, 28, 52, 84, 26, 28, 56, 88, 36, 40, 48, 38, 42, 50, 98, 66, 72, 80, 70, 76, 84, 100, 98, 100, 104, 112]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [11021459268620, 22017148469778]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | 7 => 2
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x8870eb76
  | 7, 0 => 0xc9dcc0d144996c48
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a111111111111111111111111111111112aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa00444444444444444444444444444444442828282828282828282828282828282d5555555555555550000000000000000
  | 0, 1 => 0x54545454545454545454545454545454
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5432106
  | 7, 0, 0 => 0x543610654387607
  | 8, 0, 0 => 0x5437606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 32
  | 8 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0003c00fc001e00078f3f01fc00000000003ff800000003c07f00ffe1fff870cf0fffc3ff03ffe00000000
  | 0, 1 => 0xf1e03c78ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2f024bc09fc113e044f8f3f81fd11224884893ff90214244bc87f14eec1fbb070cd0fdb43f603fff02224482
  | 0, 1 => 0x3f3e4fcf9ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 4
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xcbfa0de6365b989014e06d240794ed70
  | 7, 0 => 0xa6db65159f0900429eb586be743552236b3ea21163fab46e60b05f565f4485974900c2cb34e3af232cdfff612788069917d70c3014e06d24112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40000002000e1000006102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 14 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x688
  | 7, 0 => 0x4e273729309
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 7 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 7 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 4 => checkCutEntry dom_110 roots_110 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 2 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 0 = true)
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

def isoMv_95 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_95 : Lower dom_95 roots_95 goal_95 9 :=
  lower_iso isoMv_95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63

def isoMv_119 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_119 : Lower dom_119 roots_119 goal_119 10 :=
  lower_iso isoMv_119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111

def isoMv_125 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_125 : Lower dom_125 roots_125 goal_125 8 :=
  lower_iso isoMv_125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123

namespace S_127
def pairsG : List (Nat × Nat) := [(2, 18), (2, 66), (3, 19), (3, 35), (3, 67), (4, 12), (4, 36), (5, 13), (5, 37), (5, 69), (6, 14), (6, 22), (6, 38), (6, 70), (7, 15), (7, 23), (7, 39), (7, 71), (8, 12), (8, 40), (8, 72), (9, 13), (9, 41), (9, 73), (10, 14), (10, 26), (10, 42), (10, 74), (11, 15), (11, 27), (11, 43), (11, 75), (16, 18), (16, 48), (16, 80), (17, 19), (17, 49), (17, 81), (20, 22), (20, 28), (20, 52), (20, 84), (21, 23), (21, 29), (21, 53), (21, 85), (24, 26), (24, 28), (24, 56), (24, 88), (25, 27), (25, 29), (25, 57), (25, 89), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (34, 38), (34, 42), (34, 50), (34, 98), (64, 66), (64, 72), (64, 80), (65, 67), (65, 69), (65, 73), (65, 81), (68, 69), (68, 70), (68, 76), (68, 84), (68, 100), (96, 98), (96, 100), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113)]
def r1sG : List Nat := [2, 2, 3, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 16, 16, 16, 17, 17, 17, 20, 20, 20, 20, 21, 21, 21, 21, 24, 24, 24, 24, 25, 25, 25, 25, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34, 34, 64, 64, 64, 65, 65, 65, 65, 68, 68, 68, 68, 68, 96, 96, 96, 96, 97, 97, 97, 97]
def r2sG : List Nat := [18, 66, 19, 35, 67, 12, 36, 13, 37, 69, 14, 22, 38, 70, 15, 23, 39, 71, 12, 40, 72, 13, 41, 73, 14, 26, 42, 74, 15, 27, 43, 75, 18, 48, 80, 19, 49, 81, 22, 28, 52, 84, 23, 29, 53, 85, 26, 28, 56, 88, 27, 29, 57, 89, 36, 40, 48, 35, 37, 41, 49, 35, 38, 42, 50, 98, 66, 72, 80, 67, 69, 73, 81, 69, 70, 76, 84, 100, 98, 100, 104, 112, 99, 101, 105, 113]
def mpG : Nat := 0x3fffffffffffffffffffff
def pool6G : List Nat := [12125265863692, 23120955326994, 106760189252144, 75183975244869, 27579619238924, 37426464820264, 106683050234434, 26432859349778, 106742944174672, 11021459137548, 106699992271912, 23121439572498, 37413647289380, 37801152561699]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 6
  | 7 => 46
  | 8 => 172
  | 9 => 92
  | 10 => 11
  | 11 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xeb25b284c7f3af126320b499588292622e1287fc17518079
  | 7, 0 => 0xe42897eae3fe676cde50faa1dc68bfdcdc3e8f5edc27387dd5e668f5cffddb3ec51ee30abc31f1a0b4199c5aadf4fb33a89bfb51a80734f49a4518f9951a99f79243b98c8fad2a0e79451c2876085f9371f716376a7272f05b87aa0058524bbc561318b654b2a6205498030f5482cc394d5aecb24845f958460600a4459b14a439261e7533b6223732e017ce2e08b56c2bf64a292af99b7627035a97251c46a01c408d041b87e11a0e73a58208f1ed690296e84b015788d2
  | 8, 0 => 0x4247da4540a16a2a3f3f760b3efdfabf3c1464d73afc68823acc0b0b3a2e2c183978cc513908820a376c2a163764032635fea2d233b8ccb3320b0aeb31ea8a1730e893b3300092462dcef4e22cc00b152c76f7452b547c9f2afb0e742afa62812ad09cf629d6b4632901201628e734462723133826b4b3262650a4c824f3d7f824a7b265227c63cb1ddb67f91cadccc418f7057518cd7925188b06cf1751ebd2166030cc15638d1f149c0fbe14759c3514256b8413f6a8cf132baf9012f8898e12ecfbb912d22cca0d07d5240b3835310a567011099612180944f3d3089a90f1086ba68406e80a5306642aaa06074777056a421704366153038164bb03428b23
  | 8, 1 => 0x9b1735ec9b0fdf0a9a92b2a7993a630598cf1ed0984250bf97b7563a95c72df295ac450a92895ae690e19e168f51d3128f4ac5418ca302e18710938c8219859b7fb5fb2a7e82c5c37e6dcd5e7e5a9a9c7e128bbf7e09bf007c8e556778e4906b77f1c843767894267023cfbd6fe60f9e6f09a3396e1ce89a68a91fdc689309b76883297968508bd66612ac1d65c1309f64f3a0f86350aa1b61de32695f8f45455e1d44e25df3146458ebdfe7587ec8435821e31b57896fd056e9fb57561be57554781e1f53f645aa531d96cc5256f7ce50eab27c4fa36d4d4ede5efe4cb52f924c43ad61485984d347e19966475f6bbe454129cf44e4620e428bfec142571c23
  | 8, 2 => 0xfe476f69fc2d9345f9060d36f64e45d9f0c3f4d7eefef204e3fe676ce212af90e060198edf62afe6de50faa1de10a12ddc3e8f5ed8a77333d74b9fccd03455aacd1e72efcc88d239c9259d92c6bb4f13bc23c886bb9a0349b904cad0b61f69c7b2df2d80b19fce07b075a583adfe05a0ac2e1778aaade878aa9a1d1daa8863e0aa3f1aa1a647cd5ca5275724a448e0ffa2e7c0c8a2ac890ba13bc2729f901aee9bd137ae9ba7ab5e9b59b1d59b23cbb5
  | 9, 0 => 0x6e225cee68f1dad066849277650d0185640b0b215fdeb1cc5e8b1fd65e76f40d5df314645c09abb45b104e755adb6bd7562eb61152f4ce4052c743404fd860234ea4dd984c197ce34982a83a495d04644719203d44e8ce4a4487ef4e43a0521e42535996416b83fa4129e34b3e7de59238e13390366502913420a59d30c8194d2ee480802ecb0af82e5ad0f42b1fd4852a4383fa29bd37e22921fb7f277001772768b4922617efd5224ab5591cf51ab41b427a2018f6971715ecdf7b15b7fcdd1526407d14e4c63813bca93a13ab5aa21398ef500fd78a7a0e5596ce0e1e05440a6e173a0a39349c08ef3945072dabad06c2fbc304c0635404b65988029f3d03
  | 9, 1 => 0xff26a433f52ca743e7b46f4bce325957cc8c9805c816dc4bc31a71ffbccd30b3a04c7ceb9fe86e8d9f7083209a1ae87b9089b0019087ed368af104c387ccc0a2878f7c007ffbf46f7eb1fcf27e582d197e439ce07b0410d475ae762f75799391756a51b37261ed7971653589704ce451
  | 10, 0 => 0xfbb07c3fac905a35aa83b7faa11191f485e9baae5c4f4d0e3dd5d1c130be63352efa42270ebf39420c51f0e9
  | 11, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xababababababababababababababababffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffffffffffffffffaaaaaaaaaaaaaaaa3333333333333333333333333333333355555555555555555555555555555555a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffffffccccccccffffffffccccccccfcfcfcfcfcfcfcfcfcfcfcfc00000000fffffffffffffffff0f0f0f0f0f0f0f0ebebebebebebebebebebebebebebebeb
  | 0, 2 => 0x55555555555555554444444444444444c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00303030303030303030303030303030300000000ffffffff00000000ffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffffffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 3 => 0xaaaaaaaaaaaaaaaa888888888888888855555555555555555454545454545454aaaaaaaaaaaaaaaaaaaaaaaaffffffff5454545454545454545454545454545455555555555555555555555544444444fffffffffffffffffafafafafafafafa55555555555555555555555500000000cccccccccccccccccccccccccccccccc
  | 0, 4 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0aaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaababababaaaaaaaaababababff00ff00ff00ff00ff00ff00ff0fff0f000000000000000000000000ffffffff
  | 0, 5 => 0x3232323232323232323232323232323200000000111111110000000011111111303030303030303030303030303030300000000000000000333333333333333300000000000000000f0f0f0f0f0f0f0ffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 0, 6 => 0x30303030000000003030303fffffffffffffffffcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8fafafafafafafafafafafafafafafafaffffffffffffffffccccccccccccccccfffffffffcfcfcfcfffffffffcfcfcfc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0caaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8
  | 0, 7 => 0xffffffffffffffffffffffffaaaaaaaa55555555505050505555555550505050ffffffff03030303ffffffff03030303ffffffffffffffffffffffffeeeeeeeeccccccccccccccccccccccccffffffffaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefefefefefefefefefefefefefefefefe
  | 0, 8 => 0x11111111111111111111111111111111ffffffff30303030ffffffff30303030ffffffffeeeeeeeeffffffffeeeeeeeecccccccccccccccccccccccc0000000033333333333333333333333300000000ffffffffffffffffffffffffcccccccc00000000333333330000000033333333fffffffffffffffffffffffffcfcfcfc
  | 0, 9 => 0xfffffffffefefefefffffffffefefefe0000000000000000000000000f0f0f0ffffffffffffffffffffffffff0f0f0f033333333333333333030303030303030ffffffffffffffffffffffffc0c0c0c033333333303030303333333330303030ffffffffc0c0c0c0ffffffffc0c0c0c0aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
  | 0, 10 => 0xf0f0f0f000000000f0f0f0f00000000000000000000000055555555ffffffffffffffff30303030303030300101010101010101010101010101010115151515151515151515151515151515fffffffffafafafafffffffffafafafa0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0
  | 0, 11 => 0x5050505050505050505050505050505ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffc0c0c0c0c0c0c0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x80c1011a19820304046066160c10a1201820304200866080c1010e19828406080806
  | 7, 0, 0 => 0x80c11f1c4c3385080c1103071c2030440c1e0ce10182201c706706088182e503384060881d1c19c2030440e0e0ce101822060d8670a0c1101a38a392220c11a2061c2030440c8e0ce2c18214400067080c1182e4c338304580152819c284060868e26e48883044078e7
  | 7, 0, 1 => 0xa0c1262c00a38b220c1261201c283040071328e1420304606137080c1161a543384060860e2619c284060881848e0c1103e38a067080c1250054338406088241c19c20304586150ce1018220611867080c1103088338406848180019c28406088180ee4818220607a07
  | 7, 0, 2 => 0x2030498b070ce1018220603867080c1103074338406093163819c2030440c1c0ce101820e389867080c1095200738406093010019c20304a07130ce101822c1ca8670a0c1103030a380080c10100198283044139828e101820200a867
  | 8, 0, 0 => 0x608d103000a068080c1262034706824441822000706816101824c406868080c11000397868080c110300170680a101824c40c0c8001018220612067080c10900396868080c10900389868080c118004ca868080c12620603868080c11800b09868060881800aca0680aa8203046001380a0c11030007148
  | 8, 0, 1 => 0x80c1107660006864101822061d068080c139303c9868001018220a070670609c103000a06806084903034a068080c1103001b868080c1362061a868000c1181a4ca0670a10182684000e8080c1333034986864101822060686822101824c24c0080608c0026c4a06822101822060c868080c12620618068
  | 8, 0, 2 => 0xc1262c00a0677e101823000986800101822061f06716441821240c0080a101824c40c0d806084900038a0687a101822060006878101822060006806088180054a068060881800b0a068080c10920600208000c1001c4ca067080c13300389868080c1363000986800101823030986722101822060e868
  | 8, 0, 3 => 0x608839303ca0680ac82030440c008000c1104e60a0670a101824c4000e800101822c00a867080c1101a396868221018212600138841018220606868080c1101a38986806088333034a0682210182203470680a2c20304988008241018200389868080c126200208688010182206000680a0c11030580148
  | 8, 0, 4 => 0x80c13400389868240c110300100680a10182206069381610182203470688a101826840c0680a4820304600138080c13420e47068841018220007068080c1384c580068080c126303098680608c0f004ca068841018221100068080c110003a18682410182203c70680014182300099470608c001c4ca068
  | 8, 0, 5 => 0xa101826841c988080c11030360868841018220614068244418230009868961018220600068221018220a07068080c110003a50688a1018220007068080c1262c00a868080c1103000a8680b242030440c008080c11890009868080c118011c9868001018230e898678c1018220007068080c1001c4ca868
  | 8, 0, 6 => 0x6410182300098680a2c203044000e8080c1364c580068080c11030350068080c1260038986800101824c5860670608818011ca0680609a100038a068080c1103030a86816101824c009868080c11888009868080c1262060f8689244182206000680a101826860013824101823440c068080c1093000a868
  | 8, 0, 7 => 0x80c110300270689a101822061d068080c10a2060006800101821a389867080c110003a6068080c136206060680a101824c600138080c11a20007068080c110307400680a0c13420600148080c110003900688a4418220600068164418221100068541018220e87068080c11000395868164418220606868
  | 8, 0, 8 => 0x9a101822062806822101824c580068220c11030020868080c12612606068080c11030a100680aa82030440c3a824441821240c0080609998004ca0689e101822060006822101820038986800101824c5868679a1018220007068080c13820007068080c10920347068080c110301c0068080c1103034a868
  | 8, 0, 9 => 0x101822060e06716101824c240068001418220606947080c1103002a06800101822062986700101822060c86706088001c4ca068a410182200070680a0c12620600148080c110307500682210182209cc068080c1103002886800142030460693700488830440c0f70a1018230009b18164418220614068
  | 8, 0, 10 => 0x80c1262060e068080c1103002b068221018220e4c0f80010182307c9867080c13420623868080c126206140680010182206038672210182124000e80b482030440c008080c110003aa86800101822060e867080c110301ca868
  | 9, 0, 0 => 0x2c203044000e0d0002030440c00ae1a1504060931030003491080c1103000706900442030440c280d0022840608818001a088406088188800348b080c11030009869000028406088181ae002030440c0d1c1a09040608833300034840609a0920600069080c11072600130d20020304d0c00261a0884060883930003480161018220606868
  | 9, 0, 1 => 0xa82030440c0d0d00028b080c110300200040609318004c3400080c1103002086800101822164c000d0002030441398001a020304d8490300034800a1018220e4c008080c13420ccc000d2002030440c58001a0004060880f003834000014203044000e7080c110303c0130d20020304419983e1a0005080c11030009c04060881800389869
  | 9, 0, 2 => 0x10182206005a0d00020304e0818001a0000080c1181a4c33840609b1066600069001018230009b10d0005910608818001a020304e1a10300034c222101822060006922101822060b000d20150406088001c1a00040608818008034040608d342060006900101822060b0d0d0002840608818003a058406088181e003484060930920600069
  | 9, 0, 3 => 0x80c1384c40c000d2101821241c98001a40040609c98004c34000a101822060b00800002030498b000ce482030498818001a610b080c11030003480080c10920007068001018220600150d000004060800e2619c00554101822060042a080c1103000706900442030440c0f010008840608c00261a00030498818005034009a1018220600068
  | 9, 0, 4 => 0x101824c24c000d02c2030441998001a40030441c9800503411080c1103001006900fc2030440c000d0101824c40c002a1a400406088330038340406093342060006900101826c40c000d0002030460780261a00000a1018230009b80080c11800389868001018220e4c0f0d00000406088273019e28b080c1103000348b080c10920600069
  | 9, 0, 5 => 0x101826841c980d00090406088181e1a0011080c1103034343f22101822060006922101824c40c000d3082030441998001a400406093103034342a080c11066600069080c1364c40c000d2002030498818181a00030440c0f00503400001418220600147
  | 10, 0, 0 => 0x80c11030580068080c11030009868221018220600068001018220606867080c12620600068080c13420600068241018220600068000c1103000a067080c11066600068080c10920600068001018230009867
  | 11, 0, 0 => 0x1018220600067
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 67
  | 10 => 60
  | 11 => 53
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff07f07ffff0ffc3ff0e73ffffc000000000000000000000ffffffffffffffffffc003ffc000000000000000000000fffffc0000000000000003fc000fffc0000ff07f07fff00fc03fff003c01e01e3c3c38f0e3c39c
  | 0, 1 => 0xfffff078f0f0e3c38f0e73ffffc1fffffff00fc03e00ff87f870f0f1c3c70f18c0000000003c00f003c39cff000fff000003fc0ff07c03e03e000000000000000fffff00000ff00000fff83fc1fc1ffffc3ff0ffff9c
  | 0, 2 => 0xff87f800000003c00f00c00000000000000003fc00ff07f07fff00fc03f0000003ffc003fffffffffffffff07ffffff00fffff0007ffc1e3fffc3c38f0e3c39cffffffff0000000000000003e0000003fc00003ffe0
  | 0, 3 => 0xf0078000000003c00f00703fe1fe00003c00f003c63f0078078fffffffffffffc03e03e00003c00f003c630ff87f870000003c00f00fffffc1e3c3ff8f0e3fffc0ff87f870000000000000000003e0000000ff03fc1f
  | 0, 4 => 0xf0078078f0f0e3c38ffe7003e03e0003fc0ff03ffff00000000000000000ff003c01fc1e3ffc3fffffc39ff0078078fff0ffffff0e7fc01fc1e3ffc3ff0ffc39c00000000ff00fffff0007c00000003fffffffffffff
  | 0, 5 => 0xf0ff8078f0ffe003800f8003e1c0003c3c7001c006000f8000000ff0000000f80000001fffffff00fc03e000000fffff00fffff0007fffe03ffc03fc00003ffe000f8000000000000000003c01e01e00000000000000
  | 0, 6 => 0x7f000ff00fc03f00003fffffe0003fc0ff03fffff007800000f003c00f0e73c3fe01e3c3ff8f0e3fffcffffff80000003fc0ff07fffe03ffc03fc0ff03ffff00000f80000003fc00007fc00001e003c00f003c39c
  | 0, 7 => 0xfffffffff0f0e3c38f0e703fe03e1c003c000003c60ff07ffffff00fc03f00003ffffffffc3c38ffe3ff9f00000f80ffffffffffffffc00001e003c000003c380f0078ff8f0f0e3ff8ffe7fc3fe3fe3c3ff8ffe3ffff
  | 0, 8 => 0xff870070f0f1c00700183ffe03ffc03fc0000003e0ff078ffff0f0e3ff8ffe7c00003e000000000000000fffff07f00000000000003fffffffc00000ff03fc1f00fff000fffffc03f00f83fffffffc03fc0ff03ffff
  | 0, 9 => 0xffff8ffff0ffe3ff8ffffc00000003fc03ffffc001fffffffff00ff00000fff83ffffc00003fc0000003e0ffffffff000000000ff003ffe001fc03fc0000003e0ff000fff000000000ff003c01e3fe3c3c38ffe3c39f
  | 0, 10 => 0x7f000ff00fffff0007c000000003c3c70f1c3c63fffff00000ff0000000f803c01c01c3c007001c00000ff87f870f0f1c3c70018ffffe3fffc3ff8f0e3fffcff07ffff00000000000003c01e01e003c000003c380
  | 0, 11 => 0x3c01fe1c3c0070f1c0003fffffff8f0f0e3ff8ffe7fffffc000000000003fc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0fe0fefcf0fbc3ef0e73ffffe0022222488922212000007ff77776dddb777b7fe003ffd111124449114888444444fffffc880220151088888bfc880fffc44a0cc166166cc11d8476ff003c03e03e3c3c38f0e3c39c
  | 0, 1 => 0xfffff8f8f8f8f3e3cf8e7bbbbd81dfbbbb600fc03e00ff07f070f0f1c3c70f18cc0260260c3c08f023c39cff909fff55556ffd2ff57ccfe67e6403300cc03335afffff911aaff9266dfffcbf07f87fbf3c7ef1fbff9c
  | 0, 2 => 0xff07f000909143c40f00c00400400004401103fc00cc066066cc00d80360000001ffc002eeeedbbb6eeb7dd06feeedd00ffbb60007ffe3e3fffd3d3af4ebd3dcffffffffccccdb336ccd688be404448bfc01127ffe0
  | 0, 3 => 0xf00f80889090a3c20f08703fc1fc042c3c50f143c63f00f80f8f3f3e7cf9f3ef40fc07c040c3c10f043c630ff07f070d0d1c3c60f10fffffe7e7ebffcf9f7fffe0ff07f070c0c183060c10844427e2044449ff03fc1f
  | 0, 4 => 0xf01f81f8f0f1e3c78ffe70cfe67e64cffc9ff27ffff22900111005500440ff503c03fc3e3e7c3dfaf3c39ff00f80f8f1f0e7cb8f0e77c03f83e3e3c3cf0f3c39c44222222ff2227fff1129400000000cccc93324cca5
  | 0, 5 => 0xe2ef0071e2eec003900f8001818000282840014002022e9001122ee0000900f80000001dd99992006c01e0000006ee55006d99200037ffe43ffd9bfd2556fffe822f9011100cc00000ccd03c03e03e303030c0c30318
  | 0, 6 => 0x6600088009002400003fffffe66effedffb7fffff00f8098b0f0a3c28f0e73cbfe07e7cbff8f1e7fffcffffff889999b7fe4ff87fffe67ffddffdbff6fffff11009e88110027b800007fc02603e1c3c18f063c39c
  | 0, 7 => 0xfffffffffcfcfbf3efcf783fc03c1c183c2050c3c60ff866fffcc44d913644523fffffffff7f7ffffbffdf11109f88333327fc9ff2ffc02403e183c105063c388f11f9ff8f1f1e7ff8ffe7fcffe7fe7cfff9ffe7ffff
  | 0, 8 => 0xee060070e0e1800700183ffa43ffd9bb92446d13e8ff9f9ffff5f5efffafff7c44427e2000000cc03301aeeef6077ccccd803600d03ffffffff7777fffdbff5f006f6000aaaa9002d00a83fffffffffffffffffffff
  | 0, 9 => 0xffff9ffff7ffefffbffffc000000004400922000005ffffffffeeffdb77ffffebbbbd8046abba400b403e0ffffffffccdddb776ffd6bbba401dd9bb92006c03e0ff900fff445549552ff523c43e7be3c7c39fee3c39f
  | 0, 10 => 0x6f0009900b6aa40005c000000000c0c103040c21fffff811aaee9222d88fc83001801830006001800000fe07e070f0e1c3870018ffffe3fffdbffaf5effffcdd06feeecc00db3360006bc03e03e383c30d0e3c398
  | 0, 11 => 0x3401f818340070e180003fffffff8f9f9f7ffcffe7fffffe402226649993fe12
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 86 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 86 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 91 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 91 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 91 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 91 then wireAt i else 0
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
  | 6 => 11
  | 7 => 262
  | 8 => 1308
  | 9 => 564
  | 10 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe6940faa907e80cf66c9fc7e5e7b79c84abfc1e6457f60e11fdb8bf8198710d809dfaec8022849fb018be55f
  | 7, 0 => 0x24ec99f5245a34d82406bda1239f0cd323935cda225db096212e337921122656210a8de820fe7a9320b55d1b201fbc651fe8e8251e86fb091cf51ab41cd62dba1cd180bc1ca890f01b68deb61ad303bf18fd1b26176cfe461725c24416f5e14616cd84bf16bb5720168a1df715639fe014d0214f1456e900142ec3d71407d0cb13c380611364ad5b12dc27bf129ff49b12378f80113dbf7d0f60c3ac0de8fa4f0c5907ad0c39e4e50be17b710a9847b80a72075e0a6e173a0a11fd3809e7d6880970494308b8e61b089a90f1085206a006f16fa4067617ac05b5a46b05984f1d0536b8330432dfb40356607602f898e2029405ff0172928c00f2aa6a00bc30e3
  | 7, 1 => 0x49e53005498b256a4982a83a4904c23c48cc283347ad7fe7476697a0473d509645c49ccf45b523374504c6f444c77f5a44398135442fa69c4384788b433b05c34244b0d141b8fe7b40a7644e3f69a6893f3f760b3ef455df3ed5f1183ebe3ff03e5703163e466f023e22f9643e13fc923d698d723d5a24d63c1464d739d6c732393c939b3795519837754f5e37013d3e36f3ce93367af83536269e4a35e5577f3282d98b32699c3931e7e4cd313c53e22fd5798a2f555ceb2ede79aa2dee259d2dcef4e22cb1a1cc2c80f23a2c35f39b2bcfff9c2b762d8a2ae289f82aafee822a238024297ce4c02915df07289f52002864327226ddec7a26839d0825375d2a
  | 7, 2 => 0x8303c5de81d7a2ad811927697dee0efc7ddf8e827d1390537b93c50279e78ef478273e6277c203d97788d4177781b299770341b975ecaf8f75dddc2a75ae762f7504f17b739265957328120d727402d57261ed796f68f8906be59aa66a7bc3096931b3fe68a7a83e682c999b681a1f2766d4638c640b0b2163e0daa3636865346334d065618b890e60542a025fd1c26c5faacb1f5e41b0e45c317b1d5c09abb45be1c1aa5b4136935b0f7aae5a4c2ec958e5f24757b47fa156d4298754b00bbd5266fe815162d3aa50bc7e475051823b503098184f67f70d4e2822ce4e0760114ddd2f934ca6e4604bc11ef94b9635e44b77a9914af4ffa04ae747924a9577ad
  | 7, 3 => 0xe762a998e4cd711fdec3ad85d6768ec7d607c0f0d165cfbcd023d12dcf5f1482cf2efafccf01d63fce752f5acd204277ccf611f9cc88d239cacad26aca6d2251c8fe126bc6819588c62dc337c54d5725c120a13bb9997968b8c9b743b7dacf63b5ba4a07b557f5b3b3281ff6b1bd1f40b1bad7c1b1a9261ab0c857d6aec4d780ae5936bdadbcbc31ad12cd49aa2340eba8ceb9729d71a71e9b7ed38f9a876a2d9a1ae87b99cdbb1997105e919622e8ed92b4b7d09225f24191f5ef169069f72f8fab4f038f19506a8ea9bbf68e4c9b228d77f3598c4aecdd8c48603d8b7e552c8b22f7b489eaa75a894bd48e88338a9e85d89f3b8589389384c5d6bb842f8905
  | 7, 4 => 0xf4a21c4ff477ebd1f4442fd4f119da01eed9949deadbddc0
  | 8, 0 => 0x69fcbed069a3fdd0668cb1306680aca06624be70653c13a0636298505f4218605e3ba4505bebc2205ab8df505932095056d1a6905069cbd04e370c804dded1304d82b350488472a046f4f08045aeaac0408bbd103fc77b603e71a2803d7180a03d200c103cc369b037b4cd50372146c036b511d035ef12e034dc1d50347b70102e8aec302dc89a502a2a0100268b773022f5b960218617d0207384501fcb17901f4609401e8bcfc01e7195101989e2b0177f73801717367015aa3b1015a22bb014f0657012102db01203cb500fa056f00f377db00e7b65500e3454100ddf2a300c8859a00bcae8200b3358d0099f8e80071fbf9005edeb8005e88390034dc05
  | 8, 1 => 0xc1f48ff0c1578280bef4fc60be3a7270bb27d0e0b9e0ede0b96cd0a0b5e2c040b55be6a0b2e7c980b25606c0ade4ed90ac739b40ac0f6cb0aae70010aa3ff7d0a7fa3d40a39349c0a35e04f0a318f150a1bcdb50a19d1db0a0e6ec409d68ccf09d0e1b709c8d0a809b4938009b48c0709a9c25d098bad0409761303095a2f14094fb51d094afb180948487c093c831009380fd40900e51908f7974308ecbd1808cf885a08cd08660887a7f908574190081b258e080935b408048f3d07f5809107d9609507b7d6e207ab214507a9443d079fc8e6078b43f007718648074f616d073af61f0735fb6806e53df406dd620906da590406d96f4f06b7d9d306b534a6
  | 8, 2 => 0x12afcf6e129ed2ae1273f83f123b413312373fbc1226779e1202089611fbae6c11dec2d211d84ff611c5c3ad11a74fbc11a33e3011811c6e117f81a41134d98b10cdea8010b0efe110a1a15610778df21034997b1009b9be0ff6dffe0fd78a7a0fccaf800fb21e420f86dd0f0efd72a20ee969c00ee4ba390ed7f6af0ebf39420eaf769a0ea578830ea51d1e0ea4db010ea14a700e7992f90e657e930e5d4c5a0e57aba60e490c8c0e2a78f80e1afb9a0e076bdd0dfe64320de3c5190dd932e30d7faa660d7e17cb0d297a2b0cf148be0cecdc840cebf57e0cea98b80cdc48880cb268330ca328a80c902a490c873a630c86b9ec0c7658fa0c51f0e90c4791a6
  | 8, 3 => 0x190d521b18fae1d518efce8d18a80b08189f6bc1187a8f691874ded018695918183ffc3217ffdbee17bf34b41795e8971773c5cd17707bac176c71e2176a74421746b404173cfd51171b9ad417108577170b110c16fcff3816b15c2b168fbf4b16880dc51680cbdc16574584164dd706162253b0161bbaa4160d6be215ffc39f15ecdf7b15a5918b1593801a158f78ec154858aa1535fa4115263eaa1515c2a914dfc93914b0c712149189b614880ee214828340147b640e146f92a91450dfd714354051141050331407855c13c3fcc113b0aa69139f6e4b1399eb75138108e9137d159a134f8914133936201321082f131e30fb1313e1d112bc1b3612b93585
  | 8, 4 => 0x20740f7a2073dbac207280b6202ee0c51fd256d21fc973cb1f74aa8e1f6636511f519e111f5058701f0dbd661efbdddb1ee524bc1ec8eb421ec1e5c21e9c7ba21e661a8d1e48284c1e477c541e144e8a1e107f421df82f071df4b2581dca79751db7ffc01db580121d72c8f31d716e351d404c181d2cf3d91d03bba91cb5e8b51ca812061c93ded31c63ebba1c47450f1c429a3b1c1b4f211c0bd0931c013c871b9dfbc21b7c610c1b6223891b4af59f1b3048661b25e74a1b23c1681b1cc1b31b0eab731afe9a501ad303bf1aa229081a83ce1a1a572e131a532d1e1a2d31d41a07b3881a03680319df2e5119a37236199ff519198721701942bc8019104026
  | 8, 5 => 0x266551af265bbdc4264220532634f4c42631522f2604191426001226255acdfd254d36b0254a64ef25447f7a252fc8e32525d628250b65ce250909c1250812ec24c24f8824bbb5d32459c27d2456a5f724533a7c244cc7272412675b23daaaca23d50e5023cb3ce523c641da23c0983023bc36f623ba557223a5c82c2396864e238a1d5923779f582342d547231d4a98230c3ea32302751722edca3d22e3ebdb22d1545222bb9cf522b87eed22a7f7b122a71c52227452d5225bdaea225af69c2235ec8c21fc0c0b21f650a321d8bafc21ce7ebf21bbdc48219e680c2165ee612118a27a210d411c2106b1c620ccfd4b20b12cd1209d74f9208e2214208cd4ce
  | 8, 6 => 0x2d152e5e2cff897f2cde318d2cc663a72cc272a82cc011f22cb8ac4c2ca95ed72c8eb1fa2c8797da2bf4e2982bf0acc52be51b152be00bae2bd174ca2b8a8f692b5545fe2b37dcf92b244c1f2b06b2292b0242992adbcf102abcfc622a712aca29f5fdd329f4615c29f3755c29e90e2229e7686029cdd186298fe0be2956e8bd2954bec529385fa52930456f28f36bc828cab89828bded21289969d0287aa0d2285a4a5b2847b24b2841b6d22840a05b27edd70727e2462227d5667027bf85b727a32ead279a1762278a12dd275a100927553f2c2728b387270f125c26d7e35126d548c226bfba6426bde4b626aed5392690fc072690bff926740128266d1776
  | 8, 7 => 0x363a8e1f35bbb09b35b0d85c356aef55356509693549024f354225a23517af4534fb564f34b375ee34a9520634a10bc7346f355b3446f3833446ab2f3442dfc233b7c479335400c53333f458332d597333135a1332876de6326ad67e323109f4320321f931f4d4c9318ea1b93141e72831419a26313912be3136e0b9312f1c91311bf6c030fc9c9530fa6acd30f0d95d30eb7e7f30c7f0cd30be6335307effd73078c95a306e5e9e300a812a3008c6f22ffc5a792ff9ab6e2f3ba28f2f387b872f33ac002f2daa7a2f2472a52f0a37092f0158eb2efa42272eb335402ea2529b2e8840012e7ed7252e3d54032dfab8e92ddabc982dd8e0992dc4ee1f2d25d364
  | 8, 8 => 0x4062af31404bb7214035c682402dcc93400e680b3f61959f3f47156c3f0e9b543efe79023ef94af63e4ba09d3e488be83e140b213e0f8e883e00023f3dd5d1c13d6c4ec23d57fbb23d3025163cdcbdd63cb839353c87d0b13c60ba0e3c6067703c5e4f743c4ebbbd3c4be6cd3c46b8163c0186423bd8e42e3bb9c1273b8f21fd3b51bc123b4de8633b4b59773b1154f33abd248a3a9d2f413a9832093a8ec5fc3a891a4f3a1e3d1d3a0aab5a39ddd23339bddd39399419c339924644394a2f0e3913deba390d5ddc38e313ed38bd522338b59803389216273855100c3841461d3815fa9537e80d71378aa3473749530236d0167f366502913664ce8d36535f4e
  | 8, 9 => 0x498dc136492ec1d448c3916f48bfacc848a7e7ea48a3f6d748a03e04487ed9a74851141048471d164825a2014814ccd448123a7847b517e247acdf5f4767bfc347505e27473ca4c74719203d46f580c14693f4c846727551464c7f794620df3b45f9cef445f94da845eeea0445e6094e45d96e9045d30e8d4587507a4564a7d2452c917644f9471a44cade5544b1eb38449ece8e446036eb44490a1f44416be443e11cda43d8bd6b43af6868439ac84e432644cd42e1735a42e0c79b42c7ef294280c0d6426469c7423fbd274229d5834224720c41f11aa541c4da3641c49663417a2bbe411034dc40eb757040a58f8040872960407cadcc40742a90406d017d
  | 8, 10 => 0x51d0c5c351a9fdd75164015951629b5d5110f49150c59eb350c1cad35095ad6e50945ef3508ac211506f2861504566704ff701b54fd860234fcbbfcf4fb632564f945e644f34848e4f2625294e5fe7a84e4464c74e14a3284e0b01864ddb1ba34da194c74d9cb7bb4d41f8674d372ae44d35a1864d2432bb4d0841cb4cfd66d14cf8cb404cf69e914c56e4974c197ce34c0fa0f94c016d844bd066794bc682554bb40c424b84c85f4b44559d4b38cd064b2bdf924b27c4eb4b07293f4aed68684ae9b4d14abf00cb4abd17144aaff7444aab5e0a4aa167104a90d7094a6c84724a6842c04a587b9049d14abc49c5ad05499fd4284999d4f84994a27f4993e1a0
  | 8, 11 => 0x5c547fbd5c4f4d0e5c4e9a445c3494e75c2efa515bce9ffe5bc1c96e5b910ee45ac11f155a6b151e5a333c745a3152b359f6b82959c3a94859c131e9598e479a596268c5592b577458b365cf58970cdb5876ab9a58574d80585478b957d485a057b8d59c5799cbbf577cac465776bca056cc60e756b5173b569cf8bf56850cac5636272f55fb140555844cb455601229555e8ba2555d4ba9551d7c9e55070d475500863154f6868d54c69fe854b2c9bb547acd1754757e09546d0492542a53a9541aa9ed5418458e540ed00153f45a3953af75d553a814db537ce3df5376a955536f711e531c165c52ed9ce852bd8e5f52b22857527d549252668b0252157d89
  | 8, 12 => 0x661830c265c0970e6595a403655c842364e9201864c5b39564a0b8c8649030d26476962c6435a18463e0daa363716d64636e74a6636233c16338ff4f6334a95e632bd78a631e3fe362cee6726252f1c86243cf7a6200f11861e764d261bebd5061bb880861ab4a426188e3d56162212860ed9aee60ccd9bc60647cc0604285a860374b6a5fc6c3b05f846a4b5f5927685f57efbf5f417acf5f3cd05c5f387d575f04a4555ead7d015e892c895e6b3fb45e29bfcf5e1826665ddd01705dd01ec85dbff8385dbfd0805da2f8f55d818f235d7a29cb5d5432e35d3a77af5d3527515d2738d75d220a4f5d2153c45d20b1e85d1256f15cdae2b95c8d866e5c797d8c
  | 8, 13 => 0x71a92a08718a0afb70ff1b1770abe6b3709575b3708c04e06f68f86d6f0732816f0101fa6e884aa26e2423e56e1bffe56dd698ee6da569fa6d4aa8ac6d34bf896d143b996d0cb0506cf2899a6cd0c5446ccf13506c8d81436c81cf0e6c666edc6c5f0b096c5118ad6c4aacc26c08e48f6bb56ed46bb218d26b7c4ef46b2263e86b14f0976b0ff2a36af49cae6af397156ad05fe46ad045df6ab5e9a06aaec9536a3a77e96a38dd1f6a25b55d698745fb6965b1de69529c8a690b40da6905324768fb187068c2aa5568ae51e2689287d667dbee986791522a67743b4b674da362672fd97c6707a2576702680766fb455766edef3366c8fd36669fba1066214661
  | 8, 14 => 0x7b06eba37af7bb8d7ad78f507a89c4da7a7fb75d7a31c10e7a03934179fe588e79e1a96579aeda01799de356799a837d7974f2ad7962f8d9792ce5ef792934c6792728377914836678aeb3a578a110107896c5f57880f61578273e627763f1237755d71d7727bc427714236176df422a76d9f1cc76ba396c7680700576725f56766edb8d764e00ed763250e975e64f5475e19f8575df99a275cfaaa075a0a6557581e02a757c98e975799391753210ff751d55c574a6efdb74a25937741091d6740fe74f740afc3673d806ef73cdc43773a0f6da7395b9e2738e145b7371f635733d2995733312157319bf8a728c1df7728302977261ed7972160f2a71b4a5ae
  | 8, 15 => 0x8657900385e9baae85978d088571197f85516595853c0507851873d6850a06d484f293b684d6e3b284d0ef0c84bbf83884b4bd1e84a9fbf38479bd5884408b868421b92b83c1e88e830a7c5982d15bbc82af60f1828c0f0c8262ca548261f5248248fb69822c6a848219648981f1bb2081c8f6388184e78d80ee9b8480e08d5680e0778480c5724280c520ae8029c00f7fc86dd77fa8b1d47f4161207eef96897ed69d617ec2980f7eb6beb17e8dfc757e816c277e439ce07e34fb4d7e0913087e05144c7dfddaf57dec2ac57ddf31a37dc4c1497d54220e7d159a2d7d0622a27cf574967cee2a3b7cc3bfcc7c73b0ed7c33b27b7c1146bc7c0c6fa67bfd7b61
  | 8, 16 => 0x95b189bf9597e0079591295b9579637c955c388094c0cd7794855135946acd8493fb6ab3935f6d629319bd2893136b9c92fad02e922b5c079225c09092078a27914a750790bdf75290b3651c9093d3a090823242906eb23b8fb965108f74751b8f47bffc8f1b3b9f8ef3e99a8ea6ea358e9aab138e4841488db4b1ca8d9a809e8c9478a18c781dbc8c5ab3118c59016f8bfdc4768bd594e98bd1c97c8ba73a9f8b2081948aefc2ed8ad7cbe78a6829148a4bb8818a43f45b8a15285889f14279894a34348898ee5b886d52ce87f4a7d887f1d70287d43dc887cb637987a589c987a5719b876ec993874a347587419b7c873b58be872fc67b86c2c916866c493f
  | 8, 17 => 0xa6b7fd4ca68bb86ca5b70c88a57693f7a47c9662a440209aa4226d76a4083100a3f082fca3d2751ca3b549c8a3a393bea36f4a4fa32a895ea25ebe95a20bc3bca17294eea11191f4a0b55e07a0a3fa46a0580e3aa02ead7aa01398049fe16abc9fccbe899fb0670f9f86dabf9f6e110c9f4250789edb6ec09ea809f79e4ec66e9de832519ddc40279d88b8ae9d72748f9d7168e99d308aae9d2092a89d1d0d659d1992669cee38279ccc4bc99c86315c9c338b2d9b836d389b4925e79ae506729ab00a699a9628919a6ccaa79a52c1a099a65d53997da6ea9944a810993c958f988a940b97c7f6cf97a9dec7978631d697556e1c96d0db08968310929638cb9c
  | 8, 18 => 0xbb116d0bbb0e8bd5bafdeca6b99e7c86b934e569b90397c4b8e8a438b8b3ebb9b89a4bd5b880393bb834c825b80e1f22b7d59cf0b7c21622b7ae08a2b5eb7f86b5cce227b54c75d9b4ce202bb425d75cb39566f1b2ed3e54b2ad503ab29c62efb222b07bb14e9273b1321fd9b130b85ab0a506c7b09015fdb04ef5c7af6bf86daf66a5c9aedf1bd4aeb82acdae76be92adfe7e58ada99042acce9395acb0e69cac905a35ac631c26abd02682abb73828aa83b7faaa7a3ecaaa74499baa62c1cdaa582f97aa03ff54a9a876dfa999fce1a98bff92a8be96eda8a488f4a899fd2ca882ce95a84af3eca84639aea7e26694a78e7d68a76f03ffa71bcb9aa6c1a9a1
  | 8, 19 => 0xdf29f075de3f2dbadd5a9455dca88119dca13a71dbd8c148dbb5d9e0daa866d0da96cdcbd9c529f5d8d5463ed8377de2d72631afd6f277c7d684376ed650db8ed62d88e1d61ae3e1d5bb4b5cd58e1352d5877ebed4099ffbd2e1b25bd250d5e9d1c7ff03d126fcffd0ca9118cfd02939cf062a3ccd04ccf3cb8e4cb3cb4641d3caee3522ca9a7e74ca2d75ceca2a9060c9a27f6fc8d7d31cc85cf548c6735e10c66d849dc655b117c4fea445c4c03351c4826bd9c4191416c3ea6715c3aa903fc394d7aec2da2ab4c2bc3d74c2b2c64dc1dddb35c153693cc114d3f3c0e6999ec0759acbbfc1e3a4bd816734bd77901ebc515386bc3392a6bbe2b443bb9f9e02
  | 8, 20 => 0xff1abd2afbb07c3ff9faffa6f85db518f8553e54f715f3def706fb2cf5aced07f4787cfef3d94d50f14353b7f0efa983f0a4b356f027118feeea6fedeeaea81fee462fa3ed23017eeb75aa67eb2d15c7eaddf888ea276c20e8aaf4b7e5f1def1e3cf5adbe34749eae3389ba1e1c4e51a
  | 9, 0 => 0xe44058c0e4252850e3257d80e0815b50d25b9880cd5cba30cb7f9e60c7bb71d0c773f860c5d09e50c425ce80c1163090bfe0a830be3b0380bbf9b690ba7af270ba542880b66869a0af4115b0ab35a530a7c280e0a7b81a90a616f0f0a39e9750a318f150a1fa6d609e36e6309d68ccf09c5af4709ba04ca09b19a35099b0cec0968008108a9e30908a4095e085b85c80833f08107c4f17b074f616d072f7f9a06b05b5605a526050576d511053879fc04d682d404a8654f0487c302044a39070449746d03b7b653034b3afc0335e21d030285c302e8416a02aad2c50275b6fd01db85a701625893011ae94c00ddf2a300d5075b00d286c10028e6e600274461
  | 9, 1 => 0x21a537e52152b30620e76f1520d44a15209f67771ff5d5fc1f1de2f31e6c691a1e1770491dfcd0841db95c4a1d8ec8941d2ad1231d1de21f1cca14431ca7503e1c92f1f71c726da01c4f9d401c1abaa21bfa5e071bf02e491b9102e91b5837d81b23c1681afe2ed51ae7ca621a69146e19efd7ff1935d7e51915790f19056fde18a4f3601795e897173b990e1737156216f31e52164c2c8e1584740014d876071480c309147223331471159613e03d4013b9b29913b6b7da13741cbf1364b391133f3a2113172ba712afea60128c14af127e08431277236c126580f81247a9f01203cd3d11f56dd811ccda2b10b71541100673930fccaf800fc3b1df0e703a80
  | 9, 2 => 0x357e1dd8353ad8eb351f28e73517af4534f2412834ea464934ac1e7b348e7efb3415ef49340a2dc333fbdcaf3380ffa732f7a6263261d37b321af59831cd2cc23157935130eda8cc30c34cd82f7ff2802f30908e2e96285a2e8161812e65e9f02e4d59812dc2dfc42dbc729b2d85324f2cc59c1c2cabd3252c82af0a2c54b4db2c1fd23d2b6555b52b61d0852adb030f2ab8dcba2a709c152a2ee96629f2890c28c93b4a2814235928129355278082fa27792648273b1ed926c574dd267cf716267370942629e4ba2603f20d25f5452f256c840d254a64ef24ebbc022485daa4247054db24582c842406283b240101dd238643e12337f35b23013e4f21fceae3
  | 9, 3 => 0x47aa86504729fcca470c16e747007dc246f51a2c46ae797945f9fe47454ab35b44fac76444a1f91244823802445ffbd143ff70dd43d559634387ae15426ce2424237a2704210a9cf41e7391541bedf3841a5e610411db98440fbaa5140c6068640bb737440967786405751c5404bf199402b00353fcc2e533f5b22933e95daab3e89d54b3e74f39a3d99bdd93ca7db383c1a0eb13be217903bba9d363b975d6c3b8d1b9e3b22e05c3b20111c3aea5bdc3ac240543aaac2cc3a74c38c3a6348c13958a0f33956327f394fb8b438fc484438b9dc4038b598033856a68637ea860537de732c378ef45c36b8da2f36703f8936703943360b263135bf7ce535b090af
  | 9, 4 => 0x5e11e0ef5dd176995d3e274e5d220a4f5c7870785c24bd5f5bbbe13e5b642e405b5de9415b351e825b0a368f5ac7d1315a58376b5a3189ca5a181b2459bbd97659287c4758e90c7558afec95586cdc5d582b812f5743b8f65709eed657071c3856cab3625677e95656323c7655e31dcd55ca6f1f558a091354faa4b654f5f61853dfbbc253d3845653bac46c5341743e53294e915288adbf5219998251b288475169f3c2511cac5650f88b6650db4ec850cb1e2150b7f24b50a908e24fb656414f47666b4f3dc68f4ef8d9b44df918df4ddd2f934d7bc6a14cd521b84c9babef4c7f976f4bc1e32f4b8bd0864b68370a4b1a6c944a3e12424979bcf247f1495e
  | 9, 5 => 0x7506df3b7433b9e7741349ff740fc38073f509d673c806ee73a171a77380a7b373424b76723112c271747ada7135a93b700834af6ff842d26f7206b36e9f6f316e99fac66e3421c46dd68e346db13d6a6da7df5b6c9c95426c3fb0cc6c259e326c077a0e6bdfc9916ba066106b6945db6b28d7896a629c2a6990f250698745fb691c354e67cd628567c38335673a597666d094fa669917df65f3163365a9e55465a647a86531cb0c650cbb0564092e5d63e43bc363e0daa362d1c51962afc5866288b7176256236e623d59bb61aab76f619d587e6184731e615fcb71612961fc610e9a9c60de9ed7607c14dc5fe8db155faa0f485f758b795ec4e5225e292997
  | 9, 6 => 0x8cf9d90f8cb9dfe38caef56c8cad7f948c2076f38bfd45d98bd86a938a31c07589cbc85889836acb892ce3b588e1b3ce888b577087d00183875efc3d8679d8ee85c35f4884515c62840c8e978407030683f51b858319792382912c53826bd284818bfdde8137bedb80bf2f2980a51c8f8059a252802baf917fd0a08c7efd35c97e64327c7df89e587ddf8e827dc3de7e7dbe67387d8efbe07d71592d7d0fb15e7cece04c7c9ce0757c5139427be224367b6994847b66e2947b4f81ea7a915ed17a7d51517a7cac547a75bc687a4a86af78bbf1df789c2ad6781bbe8877fa70a876f5200b76a1024076994852759d1920758707e3757c98e97551ef977530fefd
  | 9, 7 => 0xac87f1acabf43e2fab618a65aa55408ca8eb66f7a7ac2611a79c511ca787170ba69ea38aa5b79abfa5743e0ea54897d8a4b69610a466817da2ef80a5a2c55693a249709ba22ad984a1f93924a11c5befa0ae2d00a0588d7ca0580e3aa01ea3699fc5eb309f0fb9b49ecfc9539ea809f79e2ebeaa9deff6499dac62129d99e6009d88b8ae9d4346a79ced26b399f353819980045f9953801d98a02c33989d9a29988a940b9856c76d984fc9329808734f97d6b4e89774bfd2973ed5bb971576b396dc0b25963b0b6e95cb0bc993ef512a9315d87792e93b1e92e0a5cc90bdf752904481bd900d3b7a8f76f72b8ed83cbc8e6174548e158a828e1197198d705020
  | 9, 8 => 0xfb4a8a18f03c7df9ec9d3dd7ea77234bea52f08fea4731e0e052c65fdaf88c9dd8c5c4c7d7202886d6f0238dd64c5e49d37d19fcd2ef6187d1dbef12d051e180ce993a40cdbbc35dccf611f9caf439b9c4fea445c4a18a62c4950cafc431160cc3c55885c35c2706c2bc3d74c28895cfc2626d80c2104f46c18cd97ec003a5cbbe539c6cbe46a967bbe65413ba48f993b8d96746b89f86c5b87c35b6b865ba70b681ee9cb4c19312b42bc77bb3ace74fb1b9b89cb1a8d921b04c4683af79302baf424810af1936ebad2b887fac905a35
  | 10, 0 => 0x9222e770904481bd7be7163e6aa615616992b6f763e0daa3586cdc5d4328eb013f2081f13d421e4431caa44b2eaf12402a92cbe4227957f719d9378515d593211467593813753dcd12859ef0120d0f3e11f2fca40a79ceff0542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1d06855307000000000000a000001040a20500016008063020000021484205001150541130700000155402050000020006200000000000000c00016008063070000010006205000160080a302001c04240a307000000000000900115054113020000002806205001c02140a307000000000000b000000000000e0000054402206000000001210100000054812050000000000001000000541620087448068494070000000105104000004540620600000504062000000000000005000000000000000000000000038748406885402
  | 1 => 0x18962151302000000580620500000600492000000005806200001d824402307001d821402302000000081220600000000000040000041406206001c04540a3070000005880200001c0124063020001e60484302001d845402302000000000000d00000000021010004812416302000000000000800000524802000001d068553020000002816200000160180a3020000005802200001d8154023070000000000006000000080a2050000006406205000005100a205000120080630200000054062050000000012104001c01540a307
  | 2 => 0x2000005140a20500000064162000000202806307000001240a205000001044020600000014022060000025402200000005000a20000000560022000000000015100001c95440630200000214162050000000806205001d8244023020000000006101001596009130200006058123020001d0688530200000154162050000056002205000120080a3070001d0691530200016604843020000010416205000120080a3020004860049307001c954402302000000001610100002058123020001660484307000000180a205
  | 3 => 0x1c04240a3020000001812206000481241630700000124162000000000806206000160180a3070000051544200001c02140a3020001260448302000002554020000000124062050000004816206000005040a205000842141230200000008062000000000115108000001000a2050001d068493070001d068913020001202806302001c05440630700189601513020000000002108001c024406302001c054406302000491200230700000058062060000000140101001c0514063070000012402200001c056491302001c01540a302
  | 4 => 0x564912070000004816207000001004120600000000021040000060484200000005000a2050000021484200000005001620000000160022050000001802206000160080a307000000180a200001c04540a302001d8154023020008521002302001c024406307000020180a302000005240a2000000000816200001c94540a302000000540620600000000401010000a048163020001d06951307000005000620000000018162060000000051104000000580a2000008406885302000000011510600000000161080000056006200
  | 5 => 0x54406202000000080a2070000000006108000000281620500000124482020000050406207000001048120700000055152070000000002100000000685520200000144162020000060448207000000181220700000068412020000000016106000000180a2070000000140100000001041220600000544022070000000055105000000000000700000008062070000001816202000004540a202000004540a207000002141220700000000161050000000006105000000080a202000000081220200000144062020000001816200
  | 6 => 0x21484207000005240620200000028062070000060484202000000180a202000002540a2000000000004106000001040a2020000000080100000002600620200000654842070000020416202000004140a2070000024416207000000001210600000000511060000002812202000004240a202000000080620200000254022020000000141105000005240620700000104122020000000002106000004040a207000000001610000000028162070000001816207000002540a202000002540220500000604482000000005412202
  | 7 => 0x60448202000000014510000000018122020000012016207000002140a207000001040620700000001451050000012448207000000001210e00000214022050000020441200000000081620600000000111060000006895202000000000a100000002440220700000120022070000000006100000001540a2020000000012108000001600a202000002148420200000124022070000002806202000004549520700000068492070000040481202000000004810000000000411050000006855207000001600a2000000054451202
  | 8 => 0x1440620700000260062070000016491202000000081620700000154022070000014402202000006048420700000254062050000000149100000002141220200000504412020000002812207000000004010500000124512070000002806200000002040a20000000210122020000021495202000002140220200000008162020000000041106000005140220600000044152070000002816202000002100220500000000551060000024416202000001040a2070000000812207000005440620700000600952050000005812207
  | 9 => 0x14010500000254122020000000011101000000540a20700000544512070000000041100000000015110600000600852020000000081105000001240620200000254122070000006915207000002040a2070000060491207000000688520200000504412070000000006106000004040a202000001201620200000000401060000046455207000001540220500000164912070000006891202000000000a1050000060151202000001240620700000144022070000000040108000000540a20200000124512020000060091207
  | 10 => 0x1600a207000000440620700000454022020000024402202000002040a20500000001441000000021495207000000600620600000204062020000065484202000004549520200000605512070000062551202000004140a202000000009510000000154122020000015402202000000441520200000048162020000000049100000001540a20700000600552070000006841207000000000210500000601512070000040481207000000080a20000000514062070000010416207000002044120700000000851050000012016200
  | 11 => 0x141100000001541220700000104812020000046455202000002100220200000604842050000005412207000002600620000000244062020000012416202000000005510000000564912020000000816205000000541120200000058122020000060091202000002040a2020000020412207000004240a2070000060115202000000691520200000604552070000000151101000005048120500000624412070000060049207000000008110000000018162050000064448207000000009510500000644482020000004416202
  | 12 => 0x2140a202000002140a20500000068512070000006851202000001041620200000204162070000050406202000005240a20500000154062060000000084100000000001510800000204122020000060055202000000689520700000045512020000004551207000005140620200000000841050000000015106000000000210e0000005515202000002540a2070000010012206000006045120200000210122070000020416205000000001510500000104062020000060515202000000004910500000204062070000004416207
  | 13 => 0x851020000000051107000000001110200000000411070000000006102000000008110700000000841020000000055102000000001210200000000851070000000002107000000000a102000000008510000000604512070000014416206000004540220700000044062020000060491202000001040a2000000061481202000004649520200000604952020000012416207000000695120700000000061040000005812206000000441620600000124482000000024406207000006049520700000144162070000025402207
  | 14 => 0x5106000000015110200000000841070000000091102000000004910200000000411020000000011107000000009510700000001151070000000015102000000001610200000001151020000000012107000000004910700000000951020000000051102000000004810700000000551070000000002102000000001510700000000161070000000006107000000008110200000000911070000000151107000000000a107
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 52 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x141208038180a04018080200
  | 7, 0 => 0x138984a031208c44211007c261e0e870361a0c8602e160a8502612088401e0e06830160a
  | 7, 1 => 0x1d0e470371b0d46805148bc6632090c45430178b8062e1500c5a26018b0582b150a4500e
  | 7, 2 => 0x271343a4c0f078064b2503092081d1208e461c0484a452210c8441191007e3e1e8f07603
  | 7, 3 => 0x300f08c5f2f174b82228004165b2d164b0022b8c4620b00958aa122a14c4e5227144a04f
  | 7, 4 => 0x38830e03d379b8da6c239608a0d359a8d21134008ba6728198ca64300c4c662139842e50
  | 7, 5 => 0x31200fe7d3c1f8fa78049f02e38139e8622a3d9e8f2783b9d8ea2e3a0483c73241c8be04
  | 7, 6 => 0x870be8d2d10c188a44805188945a29128841a1d0c851c21066830290408051889d0481
  | 7, 7 => 0x2ea6d34994c00404974b2552831338e10a1449a384e023aa4922310f0c12031139f91e8e
  | 7, 8 => 0x13a274e0c48427
  | 8, 0 => 0x52ac560af292b8049e56ab102ab552a412a851a9c04a35329548a3510084ea15027d3c2e
  | 8, 1 => 0x6230d84c11380980bf5f05d7abc5dae862310182572b85b80d6cad13ad54e095a2cd4cb2
  | 8, 2 => 0x6989caad268b419ece552957ccd5f3043c506632d942764ac4fcc80bb1c8602630e18ab8
  | 8, 3 => 0x732ddcae41c1eda4e315addc4e161b81b6df6f335badc6d825b4d96c35c56d66ab500209
  | 8, 4 => 0x2f97d52f17839804ef173b802ed6336c72ec7120566eb21aa804de01329baea7497dd0e7
  | 8, 5 => 0x752dd48c87c05d28d52abddec037abd16603202a98c2e51b2012f304ac102ca170dd90f2
  | 8, 6 => 0x84049f90706be60cd482c11f10313c0a02a31729600ff01169fcdb5bbf5f8027dbe956f9
  | 8, 7 => 0xf46631178b4541b14188ba26e489039460988c421f088243a1aee8642da30a0ec2548ea
  | 8, 8 => 0x90289460313c0da6a28f97d8d1e85c75c91c582905cb06446d491a04a65462e53bcda911
  | 8, 9 => 0x7f8081209788042f14932064af18929248ee69c8d4b2201025c627083b803211714a0117
  | 8, 10 => 0x2fcbc4e032ac9d90a35b36e50d166c725cd096c3258a995a8e42d19549db90d94ca16927
  | 8, 11 => 0x9cce012c59bbb9ba0997a899132774da6a03134d024dc841d666c5994c4050868aa5bb30
  | 8, 12 => 0x414da78f8518359f3b4d808fc0d6300c04cf8445264170189d66db76805911d64472742e
  | 8, 13 => 0xa351688cf0285e863855c0e8541a02c67f3c172ad3d3e76c75d4303dc51b73d04c2c3cc5
  | 8, 14 => 0xf2cd6908158c69b3a1853072f013b1a5f449f00c134ba52d956b37ed2593480251d5508
  | 8, 15 => 0x4d525cdb2d452a6a262315e8a263b165edba94daa2be28541facda7baa665fa73c44f13
  | 8, 16 => 0x7400abb2f78d72b6477e569912eac80957586e55dfca2842b6acc6aa52d4c10aaaa5780d
  | 8, 17 => 0x58b7162c84e2bc12b3b15854506af4802f607528dfec4ae09c250878d7e18697728abce7
  | 8, 18 => 0x792945c0307336d031b2d9d9086b0b9ea566603b6caaab24bdf6f134a94d31473c225963
  | 8, 19 => 0x86dcee57104dc2df6eb6a7a82c859bba36c8515b0a01eb5d72d40d2805de2f1b480812cd
  | 8, 20 => 0xbb0082f0bb8940136504c79fab758a7de0ab175c07175b6a7812b37502c0409b109c5d74
  | 8, 21 => 0x18b704ed6a42184e7bbe026f62ebcc5e82f10689860fdaad9aa32bbd5e6f0a26b5dde630
  | 8, 22 => 0x8d5b8a009c0534033985c20622e90aaeff6f014524ece58b46497e4e450457d6a0e1e417
  | 8, 23 => 0xbf3528ad26247149741c3bb02be06b322e31528ad3c5a9cdbc2427c040d90090baac862e
  | 8, 24 => 0xa4e2412c5766230f51c32a30a2e019c692cd9e3b9563195ac57b8413d35598358e0b022e
  | 8, 25 => 0x85ce1878aa68c562a1a3878bf8cc400d868d620c5b62ea200f1602200b97d842fdc714e6
  | 8, 26 => 0x6b6e5f48173a95450434531f274e3cc0202416383d1ca64bf1a09b6079e20296414065f
  | 8, 27 => 0xcc05dd843a52a5fd97c65759196c82f72aa710e518d2968e4d905f54e49bccfc8aab2009
  | 8, 28 => 0x7889f3426cc8081203ab3c5d0749be15b8ab6e87b34e2b987887399783986092a8244f99
  | 8, 29 => 0xcdce9dd9c0f0364e03b6d58048204dc57a436e61d6827ca49412c6788782481cde1e0727
  | 8, 30 => 0x1704b24d78a68635a05b8e339121c5056aa5644beb8f1cfb725f9e9fd9b2908893e1899d
  | 8, 31 => 0x9045a97290117f2d2f2cb126a02843b86209bd29042ec64078aab500de44f9f139ed9002
  | 8, 32 => 0x625ec045e68cbdb6a465bcb46b43da803c17858c081a2a5b3e52099f5ed02cf7ead1e551
  | 8, 33 => 0x28342d3aad05ade609922083c5a18b3753a8773217b6bb806d7d8ed082f4fa6a46958ba4
  | 8, 34 => 0x7980ddda97409c1d1d518ba4f4c536b2db4c7580ad973d56ad3f8517451633e06941d6c6
  | 8, 35 => 0x132a163086932299064329e5e0dba0b950ab29a8e4ed967d55a2cfd4eb198cdba335d6c6
  | 8, 36 => 0x709c72b86222d60a46dada1946b5c1560f440df989376789c4ebe0109caa09798f4fc71
  | 8, 37 => 0x170e1ca17b13a85c2e8e4325e27c15216eeea45233f036352cd2a0d6cdea202742d85d37
  | 8, 38 => 0x58eb9a0cdd7b3ce8c5d729148821c31548cd17452b5a47ead105020153ddc1293b8c3c09
  | 8, 39 => 0xa2e40032f688c6bd0dba49f02a9632c16f4497ec8d202a46a4fc2762bb217b17eb3e83b0
  | 8, 40 => 0x595eefe82d9cbc5ccda51424027412c618b20149e58f182286e35586581cf55
  | 9, 0 => 0x687037bb8dd89c13bb04efc3c270befb7bbc170ba0c03ddee991b9dc63b6f2f13edb6bb4
  | 9, 1 => 0xe1ee37a0213ee81351e2eff88025289f7bc0df707860255eeb860304edc622e93f0805c1
  | 9, 2 => 0xe402413bde66fb97ca79f00060306f278ad9e26d389c8e3dd78365938278dbddb8244fbb
  | 9, 3 => 0x1380805cfddb400427b16d013bcde6f44fcfe5eed62c8daf3a99b4176d775cda600f0bca
  | 9, 4 => 0xe20278bc69634792d955e383dd3e0027a5c0837418dbce8b444fbee8f025fc6c6f1387d0
  | 9, 5 => 0x8589f8ab70171007bfe600fabc51389f6a272ff0b71d4e182789bf1380c4fc413f0f6dc5
  | 9, 6 => 0x16ef81c42fecc3dc3e080f85c9ea0378c2e2ff5b9bbce9c9c05c2dfcdd6ea5e600f71c3
  | 9, 7 => 0xdaf141dc8e263775d617713982ee85d70aab78f2baeab017585cd0eb3c77dc4015977c2e
  | 9, 8 => 0xdeefe7402e070275c801f447027e175773c7dced79dd213f18abbfe36ff8009dcee44fc4
  | 9, 9 => 0xe241812a5e74bf692f01ed383c97271105c4e773b83c7e942d6e0955ef85c091389f77d2
  | 9, 10 => 0xe0bc78f65e5157a65fe5eff70319d17fa4ee78f2f77bb010e0bf41776f805b4daf53a7cb
  | 9, 11 => 0x2ff0395bae870389cada7120dceea7342fcfde723a40313f0b79d4df71f85c0e0079dd27
  | 9, 12 => 0xdc09c4fc5da71007d3da32291cfe280b9e03014be17bb0100c07cee6f4bafd7e58bbb1c8
  | 9, 13 => 0xddf277e01e57536803e70b83dd42ac9c13bb0189fa7beddf1b700ddd7438dd0e3f2da3bb
  | 9, 14 => 0x4f13a7b81380b9bc31700f9427ddf5006eee470395cfeb09f76c8e7bc790a413f479002
  | 9, 15 => 0x13f404fb901008122ee7f4fa05fe5547a151ebedde32f56759e3cfeb20b940913f3007cf
  | 9, 16 => 0x525d7adba71ef00602dcf5813c8836d25fc92ff1f77d613837b20de7e5b854cdeefb8fb4
  | 9, 17 => 0x644b3a4e31389da3b99ced31c020171c058d1770c4e82
  | 10, 0 => 0x9c06ab2f80cbe272f80cbe5f2f97d56022faac4e5f5597d565f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 10 s ws hint
  | 3 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 4 => checkCutEntry dom_94 roots_94 7 s ws hint
  | 5 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 6 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 7 => checkCutEntry dom_111 roots_111 10 s ws hint
  | 8 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 9 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 10 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 11 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 12 => checkCutEntry dom_90 roots_90 5 s ws hint
  | 13 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 14 => checkCutEntry dom_62 roots_62 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 46 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 46 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
private theorem z8_160 : ∀ i, 160 ≤ i → i < 172 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 160 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 172 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 64 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_64 : ∀ i, 64 ≤ i → i < 80 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_80 : ∀ i, 80 ≤ i → i < 92 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 80 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 92 → Z 9 i = true := (range_split (range_split z9_0 (range_split z9_16 z9_32)) (range_split z9_48 (range_split z9_64 z9_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 11 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z11 : ∀ i, 0 ≤ i → i < 1 → Z 11 i = true := span_ok (by decide +kernel : span (Z 11) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 11) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z11 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 11) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 12 := by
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

theorem low_127 : Lower dom_127 roots_127 goal_127 12 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282366683253975570093457220536430592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [15, 1]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [16, 17]⟩], 18⟩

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

end PEqualNP.Outside.V_meta_113086__k12_aux

theorem PEqualNP.Outside.V_meta_113086__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253975570093457220536430592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253975570093457220536430592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113086__k12_aux.upper, PEqualNP.Outside.V_meta_113086__k12_aux.lower⟩
