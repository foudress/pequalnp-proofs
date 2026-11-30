import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112093__k12_aux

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

def dom_98 : Nat := 0x5000000050000000500000005
def goal_98 : Nat := 0xffffffffcccccccccccccccc00000000ffffffffcccccccccccccccc00000000
def roots_98 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xffa0f000ffa0f000ffa0f000ffa0f000ffa0f000ffa0f000ffa0f000ffa0f000
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xaaaaa0a0a0a00000aaaaa0a0a0a00000aaaaa0a0a0a00000aaaaa0a0a0a00000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_85 : Nat := 0x3300330000000000330033
def goal_85 : Nat := 0xffffa0a0ffffa0a0a0a00000a0a00000ffffa0a0ffffa0a0a0a00000a0a00000
def roots_85 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffffffffffcccccccccccc00000000ffffffffffffcccccccccccc00000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_101 : Nat := 0x33000000330000003300000033
def goal_101 : Nat := 0xffffffffa0a0a0a0a0a0a0a000000000ffffffffa0a0a0a0a0a0a0a000000000
def roots_101 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_113 : Nat := 0x30003000300030003000300030003
def goal_113 : Nat := 0xffffffffffff0000aaaa000000000000ffffffffffff0000aaaa000000000000
def roots_113 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xeeeeececa0a00000eeeeececa0a00000eeeeececa0a00000eeeeececa0a00000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffaaf0a0ffa0f000ffaaf0a0ffa0f000ffaaf0a0ffa0f000ffaaf0a0ffa0f000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0xffffececffffececa0a00000a0a00000ffffececffffececa0a00000a0a00000
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xfffff0a0fffff0a0ffa0f000ffa0f000fffff0a0fffff0a0ffa0f000ffa0f000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xffffffffecececececececec00000000ffffffffecececececececec00000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xfffffffff0a0f0a0f0a0f0a0f000f000fffffffff0a0f0a0f0a0f0a0f000f000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfffffffffcccfcccfcccfcccf000f000fffffffffcccfcccfcccfcccf000f000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffffffcccceeeecccc00000000ffffffffffffcccceeeecccc00000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffffffffffa0a0aaaaa0a0a0a00000ffffffffffffa0a0aaaaa0a0a0a00000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffff0000ffaa0000ff000000ffffffffffff0000ffaa0000ff000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffffffccccffccccccff000000ffffffffffffccccffccccccff000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffeefcecffa0f000ffeefcecffa0f000ffeefcecffa0f000ffeefcecffa0f000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfffffcecfffffcecffa0f000ffa0f000fffffcecfffffcecffa0f000ffa0f000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfffffffffcecfcecfcecfcecf000f000fffffffffcecfcecfcecfcecf000f000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffffffececeeeeececa0a00000ffffffffffffececeeeeececa0a00000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffffccccffeeccccff000000ffffffffffffccccffeeccccff000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffffff0a0ffaaf0a0ffa0f000fffffffffffff0a0ffaaf0a0ffa0f000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffffffcccffccfcccff00f000fffffffffffffcccffccfcccff00f000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffffcecffeefcecffa0f000fffffffffffffcecffeefcecffa0f000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_98
def pairsG : List (Nat × Nat) := [(2, 34), (2, 66), (32, 34), (32, 96), (64, 66), (64, 96)]
def r1sG : List Nat := [2, 2, 32, 32, 64, 64]
def r2sG : List Nat := [34, 66, 34, 96, 66, 96]
def mpG : Nat := 0x3f
def pool6G : List Nat := [35194042073634]
def xsM : List Nat := roots_98.map (· &&& dom_98)
def goalM : Nat := goal_98 &&& dom_98
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x11dd981e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x140000000000000014000000020000000200000002000000025000000050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 99 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc0f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2d5fa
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_98 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_98 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_98 == dom_98) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_98 goalM u ys) : RunD dom_98 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_98 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_98 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_98 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_98 roots_98 goal_98 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_98 goal_98 := by
    have h0 : isConstB dom_98 goal_98 = false := by decide +kernel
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

end S_98

theorem low_98 : Lower dom_98 roots_98 goal_98 4 := S_98.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(4, 12), (5, 13), (5, 21), (8, 12), (8, 24), (9, 13), (9, 25), (16, 24), (17, 21), (17, 25), (20, 21), (20, 28)]
def r1sG : List Nat := [4, 5, 5, 8, 8, 9, 9, 16, 17, 17, 20, 20]
def r2sG : List Nat := [12, 13, 21, 12, 24, 13, 25, 24, 21, 25, 21, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [9917366081548, 18730437643288]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc00033003300c0c0c0c22222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 5 := by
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

theorem low_29 : Lower dom_29 roots_29 goal_29 5 := S_29.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(5, 21), (5, 37), (17, 21), (17, 49), (20, 21), (33, 37), (33, 49), (36, 37), (48, 49), (52, 53)]
def r1sG : List Nat := [5, 5, 17, 17, 20, 33, 33, 36, 48, 52]
def r2sG : List Nat := [21, 37, 21, 49, 21, 37, 49, 37, 49, 53]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [18713729377557]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc000000033000000330000c000c000c000c22002200220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf831ca4c6f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfab5dadfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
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

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 5 := S_53.noCircuit

namespace S_85
def pairsG : List (Nat × Nat) := [(5, 21), (5, 69), (16, 80), (17, 21), (17, 81), (20, 21), (20, 84), (64, 80), (65, 69), (65, 81), (68, 69), (68, 84)]
def r1sG : List Nat := [5, 5, 16, 17, 17, 20, 20, 64, 65, 65, 68, 68]
def r2sG : List Nat := [21, 69, 80, 21, 81, 21, 84, 80, 69, 81, 69, 84]
def mpG : Nat := 0xfff
def pool6G : List Nat := [71541358662992]
def xsM : List Nat := roots_85.map (· &&& dom_85)
def goalM : Nat := goal_85 &&& dom_85
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6161a71c
  | 4, 0 => 0x7112451e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3000300000000000300030880088000000000088008b3000000000000003300008000800000000000800083300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 86 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_85 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_85 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_85 == dom_85) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_85 goalM u ys) : RunD dom_85 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_85 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_85 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_85 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_85 roots_85 goal_85 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_85 goal_85 := by
    have h0 : isConstB dom_85 goal_85 = false := by decide +kernel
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

end S_85

theorem low_85 : Lower dom_85 roots_85 goal_85 5 := S_85.noCircuit

theorem low_114 : Lower dom_114 roots_114 goal_114 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50000000500000005000000050000, 64, 80)] (by decide +kernel) (by decide +kernel) low_98

def isoMv_101 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_101 : Lower dom_101 roots_101 goal_101 5 :=
  lower_iso isoMv_101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_85

def isoMv_113 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_113 : Lower dom_113 roots_113 goal_113 5 :=
  lower_iso isoMv_113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

namespace S_55
def pairsG : List (Nat × Nat) := [(2, 34), (3, 35), (5, 21), (5, 37), (6, 38), (7, 23), (7, 39), (17, 21), (17, 49), (18, 50), (19, 23), (19, 51), (20, 21), (22, 23), (22, 54), (32, 34), (33, 35), (33, 37), (33, 49), (36, 37), (36, 38), (48, 49), (48, 50), (52, 53), (52, 54)]
def r1sG : List Nat := [2, 3, 5, 5, 6, 7, 7, 17, 17, 18, 19, 19, 20, 22, 22, 32, 33, 33, 33, 36, 36, 48, 48, 52, 52]
def r2sG : List Nat := [34, 35, 21, 37, 38, 23, 39, 21, 49, 50, 23, 51, 21, 23, 54, 34, 35, 37, 49, 37, 38, 49, 50, 53, 54]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [18713729377557, 57205039899173, 36365606920753, 36314268639781, 57256579506737]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf699e346
  | 5, 0 => 0xfc6186b527b801ee2352f7d61fde185d
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000ff000000fff000f000f000f0aa00aa00aa00aaff00ff00000000cc00cc00cc00ccaa000000aa0000a000a000a000a0
  | 0, 1 => 0x55005500550055ff000000ff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x385295852475352465352415
  | 6, 0, 0 => 0x385245
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fff87e01ff30e0f8070deeffc000001b9cc001b0000006c
  | 0, 1 => 0x3f1e423e07f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1a5206e016f34e9f8af3deeffe5add47b9cd487b488a34ec
  | 0, 1 => 0x2a18423e47fa4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa5e2e6eb2cc02b6011927a61
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S_55.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300330033003300, 4, 12)] (by decide +kernel) (by decide +kernel) low_53

theorem low_87 : Lower dom_87 roots_87 goal_87 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc0000000000cc00cc, 64, 66)] (by decide +kernel) (by decide +kernel) low_85

namespace S_93
def pairsG : List (Nat × Nat) := [(4, 12), (5, 13), (5, 21), (5, 69), (8, 12), (8, 24), (9, 13), (9, 25), (16, 24), (16, 80), (17, 21), (17, 25), (17, 81), (20, 21), (20, 28), (20, 84), (64, 80), (65, 69), (65, 81), (68, 69), (68, 76), (68, 84), (72, 76), (72, 88), (73, 77), (73, 89)]
def r1sG : List Nat := [4, 5, 5, 5, 8, 8, 9, 9, 16, 16, 17, 17, 17, 20, 20, 20, 64, 65, 65, 68, 68, 68, 72, 72, 73, 73]
def r2sG : List Nat := [12, 13, 21, 69, 12, 24, 13, 25, 24, 80, 21, 25, 81, 21, 28, 84, 80, 69, 81, 69, 76, 84, 76, 88, 77, 89]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [74839893546320, 79251023402252, 19006376381464, 18714398821397]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd90b74ad827520843711957c24422100
  | 6, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888800000000888888883030303000000000303030344444444000000004444444733300000000000033330000cc00cc0000000000cc00cc030303030000000003030303080808080000000008080808333333330000000000000000
  | 0, 1 => 0x33330000000000003333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x327805437605432505432105
  | 6, 0, 0 => 0x432705
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc18733bc71ff03e78cc400ff00f0003c038e00f000003bff0000
  | 0, 1 => 0x3ff00ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc38f33a851ba03c70cc6a5ffa4f4127cd7ae45f428913bff9208
  | 0, 1 => 0x15a005b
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
  | 5, 0 => 0xdcc6ccf193d72c425d05abd81e233b2e0e553cb9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_85 roots_85 5 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_85 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 7 := S_93.noCircuit

theorem low_103 : Lower dom_103 roots_103 goal_103 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa000000aa000000aa, 36, 37), (0xf0000000f0000000f0000000f0, 33, 37)] (by decide +kernel) (by decide +kernel) low_98

theorem low_109 : Lower dom_109 roots_109 goal_109 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300000033000000330000003300, 4, 12)] (by decide +kernel) (by decide +kernel) low_101

theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050000050500000505000005050, 8, 12), (0x5500000055000000550000005500, 4, 12)] (by decide +kernel) (by decide +kernel) low_98

namespace S_115
def pairsG : List (Nat × Nat) := [(2, 34), (2, 66), (3, 35), (3, 67), (16, 80), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (32, 34), (32, 96), (33, 35), (33, 49), (33, 97), (48, 49), (48, 50), (48, 112), (64, 66), (64, 80), (64, 96), (65, 67), (65, 81), (65, 97)]
def r1sG : List Nat := [2, 2, 3, 3, 16, 17, 17, 18, 18, 19, 19, 32, 32, 33, 33, 33, 48, 48, 48, 64, 64, 64, 65, 65, 65]
def r2sG : List Nat := [34, 66, 35, 67, 80, 49, 81, 50, 82, 51, 83, 34, 96, 35, 49, 97, 49, 50, 112, 66, 80, 96, 67, 81, 97]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [36297865445922, 71550417068112, 71550670742082, 52854964437794, 36366584926257, 71674971119696, 71610312827488]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc3829f77796922926065c04b
  | 6, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000fa000a000a000a000a000a000a000a00000000f000f00000000000f000ff000f00000000000f000f00000000f0000000f0000000f0000000f0000c000c000c000c000c000c000c000cf000f000f000f000a000a000a000af000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1e3595ad42c6885
  | 6, 0, 0 => 0x46b05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fffff0399b3f00ffe07f8000383f80001e3ff1ccd9f80000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1b552f0799b1b00ab527faa54ba3f8128be3ffbeefdfc955a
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
  | 4, 0 => 0x9f7199b0
  | 5, 0 => 0xfeab89dedb51fd8ed568ac5aca06959d6f441b57673f6bb03e6b038713bb5656
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x9869
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_98 roots_98 4 s ws hint
  | 1 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 2 => checkCutEntry dom_114 roots_114 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_98 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 7 := by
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

theorem low_115 : Lower dom_115 roots_115 goal_115 7 := S_115.noCircuit

namespace S_117
def pairsG : List (Nat × Nat) := [(5, 21), (5, 37), (5, 69), (16, 80), (17, 21), (17, 49), (17, 81), (20, 21), (20, 84), (32, 96), (33, 37), (33, 49), (33, 97), (36, 37), (36, 100), (48, 49), (48, 112), (52, 53), (52, 116), (64, 80), (64, 96), (65, 69), (65, 81), (65, 97), (68, 69), (68, 84), (68, 100)]
def r1sG : List Nat := [5, 5, 5, 16, 17, 17, 17, 20, 20, 32, 33, 33, 33, 36, 36, 48, 48, 52, 52, 64, 64, 65, 65, 65, 68, 68, 68]
def r2sG : List Nat := [21, 37, 69, 80, 21, 49, 81, 21, 84, 96, 37, 49, 97, 37, 100, 49, 112, 53, 116, 80, 96, 69, 81, 97, 69, 84, 100]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [36356984476977, 74990217401680, 71691882549344, 71490017251397, 74990217405792, 18713729377557]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 4 => 1
  | 5 => 17
  | 6 => 14
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1c59093a
  | 5, 0 => 0xe222c12bdb015e47adad75f7a01235819c7d0af0930e42f98ae4e44b8ae39479873da5637b60c6c858b6bacc53986d14438969963bb5b22f34054c13268860f917044376
  | 6, 0 => 0xdb2c2706b71c3deeb04743a8adad75f790ac6d5a6f364a7166b4c4ec622582c34cf8318d422dbc5a4167af913d74140a3355ce9f1d53bf89
  | 7, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000cc00cc00000000000000033003300330033cc00cc0000000000cc00cc0000000220022002200220022002200220022cc000000cc000000cc000000cc00033003300000000002200220000000080008000800080008000800080008330033003300330000000000000000
  | 0, 1 => 0xc400c400c400c400c400c400c400c730033003300000033003300330000cc00cc00cc00cc00cc00cc00000000000330000003300000033000000338800880080008000880088008000803000300030003000300030003000344004400440044004400440044004700030003000300030003000300030
  | 0, 2 => 0x330033003300330030003000300030cc00c000cc00c000cc00c000cc00c320032003200320032003200320032cc00cc0088008800cc00cc0088008b30033003300330033000000330000cc00cc00cc00cc008800880088008820002000200020002000200020002
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x14648014051a12050148a6014051bc8050146f481408230e057346820180628d095014816014051a540501468581403424e05018a32294051852050186821d40628c815
  | 5, 0, 1 => 0x51c4205
  | 6, 0, 0 => 0x28ec82018051a08052d4682018051a1205018a34114a341120628e8820180519140500d043816651a08062c868201805190205714682018a3444806
  | 7, 0, 0 => 0x51a0805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff003fe01ffffc03ff000e01c7700f03f00007000000003ff80000
  | 0, 1 => 0xe3fc71e01fffe3ffff007f87e07000380e3e679e38ff1c47066187
  | 0, 2 => 0x1ff9861f83f0fffe67df71cffcefffe07e3fc0e3b8e01c70
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d003ba00ab2ce4bff111e2bcf749f13f325ff88891124bffd534c
  | 0, 1 => 0xe7ecf3fb7fffefffffb75b07606345796e36669a30ea1847266597
  | 0, 2 => 0x1ffddf7fb7f6fffe6fdf7beffdeffff6ff7ffffff8c09860
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 17
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd7f50ac9d1f09649b71c3deea6a9375790ac6d5a8c660bf276c8ac70622582c3578a07984cf8318d4a1bf9ca3d74140a388af4282b83c68e2a2e0a781aca24dc13cda894
  | 6, 0 => 0x94b8ef20772516f54efea6f23a6c35e6296cafcc26aed65f257f6b9621db681c1fdb404704bb4113
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x30000400004000040102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x26916948d2488
  | 6, 0 => 0x1a6526ca
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 1 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 2 => checkCutEntry dom_101 roots_101 5 s ws hint
  | 3 => checkCutEntry dom_85 roots_85 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_101 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_85 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 14 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 0 = true)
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
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 8 := S_117.noCircuit

theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000300030003000300030003000300, 16, 24)] (by decide +kernel) (by decide +kernel) low_113

namespace S_122
def pairsG : List (Nat × Nat) := [(2, 34), (2, 66), (8, 24), (10, 26), (10, 42), (10, 74), (16, 24), (16, 80), (18, 26), (18, 50), (18, 82), (32, 34), (32, 96), (40, 42), (40, 56), (40, 104), (48, 50), (48, 56), (48, 112), (64, 66), (64, 80), (64, 96), (72, 74), (72, 88), (72, 104)]
def r1sG : List Nat := [2, 2, 8, 10, 10, 10, 16, 16, 18, 18, 18, 32, 32, 40, 40, 40, 48, 48, 48, 64, 64, 64, 72, 72, 72]
def r2sG : List Nat := [34, 66, 24, 26, 42, 74, 24, 80, 26, 50, 82, 34, 96, 42, 56, 104, 50, 56, 112, 66, 80, 96, 74, 88, 104]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [44024629051938, 79242318714960, 79371673016400, 52855082338850, 79336807998048, 79208464261698]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc9392bdf94313c4031759021
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a000a000a000a0000000000000000014141414141414160202020202020202020202020202025050505000000000505050500000000a0a00000a0a00000a0a00000a0a00014001400140014001400140014001400808080808080808080808080808080d050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x11fa1746aac6885
  | 6, 0, 0 => 0x46a85
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc701e01ffffc000e7607f8000383e070380f3fff189f80000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff7aff00dad74925e7727fa114ba3e670b85f36da189fc94a2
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
  | 4, 0 => 0xb175f93a
  | 5, 0 => 0xefd8dc5f89219d1853eefe4324ac2c94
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
  | 0 => checkCutEntry dom_98 roots_98 4 s ws hint
  | 1 => checkCutEntry dom_114 roots_114 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_98 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 7 := by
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

theorem low_122 : Lower dom_122 roots_122 goal_122 7 := S_122.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 4, 12)] (by decide +kernel) (by decide +kernel) low_55

namespace S_95
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 12), (5, 13), (5, 21), (5, 69), (6, 14), (6, 70), (7, 15), (7, 23), (7, 71), (8, 12), (8, 24), (9, 13), (9, 25), (10, 14), (10, 26), (10, 74), (11, 15), (11, 27), (11, 75), (16, 24), (16, 80), (17, 21), (17, 25), (17, 81), (18, 26), (18, 82), (19, 23), (19, 27), (19, 83), (20, 21), (20, 28), (20, 84), (22, 23), (22, 30), (22, 86), (64, 66), (64, 80), (65, 67), (65, 69), (65, 81), (68, 69), (68, 70), (68, 76), (68, 84), (72, 74), (72, 76), (72, 88), (73, 75), (73, 77), (73, 89)]
def r1sG : List Nat := [2, 3, 4, 5, 5, 5, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 17, 17, 17, 18, 18, 19, 19, 19, 20, 20, 20, 22, 22, 22, 64, 64, 65, 65, 65, 68, 68, 68, 68, 72, 72, 72, 73, 73, 73]
def r2sG : List Nat := [66, 67, 12, 13, 21, 69, 14, 70, 15, 23, 71, 12, 24, 13, 25, 14, 26, 74, 15, 27, 75, 24, 80, 21, 25, 81, 26, 82, 23, 27, 83, 21, 28, 84, 23, 30, 86, 66, 80, 67, 69, 81, 69, 70, 76, 84, 74, 76, 88, 75, 77, 89]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [20938084387864, 74797225951813, 80346142087248, 5811410901004, 24220465975317, 74861401806160, 80359158519052, 80347099302936, 20920971824149, 19005349236248]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 8
  | 6 => 52
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc83e09ddc1daddf6b6b4d30f8a77bc0789e317ba56e107561c1bb2d71914ee30
  | 6, 0 => 0xfdef5360fb1bb63ceac10c24e02364a0dfa85286dd0ee147dc60e246d9afdd26d4a329f0d0ea866ac9a4b8f2c819a5d8c48d2bb7c2d2e44eb9a2527caf0d6034aecea15aacf86ec9aae9e4fca8bf9914a1a1198c9de8760696a2a88e9329c6308f0f263d89ec98d288e45153882b553273da725172f21ec06f939ce36db588ec68b3f3bd632321875eaae2525a855e08525fead350338ef64a22ccc041e9521b3ff00e5c3e11ed763a5949f033137c783178bb002d5891902d2343dc1d317e921bccd0bd0c9af02c0974d91a08e24ca6
  | 7, 0 => 0xf9cd726af614cee4f37fab4af0660ed2efc707c4eecf016cde7714cdde02a806dbe94161bf6890afb6d73b30abd398e198d50eed981c673a91cea01a8d056f3f83d52acc7fb0708f755dd77059870de039b48ded315bc6452045feb61a9ed4b0
  | 8, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00ffffffff00000000ff00ff00f0a0f0a000000000f0a0f0a0ffff000000000000ffff0000ff00f00000000000ff00f000cccccccc00000000cccccccca0a0a0a000000000a0a0a0a0ffffffff0000000000000000
  | 0, 1 => 0xffaaffaa00000000ffaaffaaf0f0f0f000000000f0f0f0f00f5f0f5f000000000f5f0f5fffffcccc00000000ffffccccfcecfcec00000000fcecfcecfffff0a000000000fffff0a00000ffff000000000000ffff0000000000000000ffffffff
  | 0, 2 => 0xf0f0000000000000f0f000000f0f0f0f000000000f0f0f0f555555550000000055555555000033330000000000003333fcfccccc00000000fcfcccccaaaaaaaa00000000aaaaaaaa00ff00ff0000000000ff00ffaaa0aaa000000000aaa0aaa0
  | 0, 3 => 0x5f5f5f5f000000005f5f5f5fffffaaaa00000000ffffaaaaaaaa000000000000aaaa0000afafafaf00000000afafafafaaaaa0a000000000aaaaa0a0aaaaaaaa00000000a0a0a0a0ffffffff00000000ffff0000fffff0f000000000fffff0f0
  | 0, 4 => 0x505050500000000050505050ffffa0a000000000ffffa0a0005500550000000000550055eeeecccc00000000eeeeccccffa0ffa000000000ffa0ffa0fafafafa00000000fafafafaff55ff5500000000ff55ff55aaaaaaaa00000000aaaa0000
  | 0, 5 => 0xffffff0000000000ffffff00ffffffff00000000f0f0f0f0fff0fff000000000fff0fff0ffffffff00000000aaaaaaaaecececec00000000ecececec
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x41c2340500c10714050041cb14052841c508060071422405008107142500418508050040c20405
  | 6, 0, 0 => 0x41ce09a0180382491240664418738249c06075c24806008107382558010708158060043c709601803041d25806004382551018010739250060041d3392018020438249160041ce14201803041ce04060041ce09001803043c73806
  | 6, 0, 1 => 0x810738205802043c738260083041ce498010e08144060041e208101803191ce4806004847382018030439244060041ce0a001801ce09524060041ce09f018078738274060041ce09c018010f18e08060081ce09225801073826c06
  | 6, 0, 2 => 0x41ce0a701a610738204070041c25560180107382940600738204901803c7382240600c1ce48901802041c249660041ce912018010f1c5080600409259101800041c508050048c7382018010709c580600c10739501801071424806
  | 6, 0, 3 => 0x41cea0101801c2496240601810708101801073a84806
  | 7, 0, 0 => 0x1061ce09201c41ce09224070073824890184a873824807107382a5201c0107382540610738249501c41ce09258070081073824999107382480700438249101841ce5c248076041ce09201c41ce09274070041c2496019e1073824807
  | 7, 0, 1 => 0x41ce081018010f1ce080610738248101ec107382480710f1ce09201c03041ce4806107ace09201c41e23824807
  | 8, 0, 0 => 0x1073824806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc000001ff800fffe0001ff80000000000007380001fffe0000000000000000000001c7c1f87c30000000000738fffe000000000
  | 0, 1 => 0xfc380739fff3a03c1f800007fcffffffffff8c70001fffff87c30001c7c1f87fb0001fffe00738fffe0001fffff0001fffffffff
  | 0, 2 => 0x1f80000000fc3e07ffff8031fc7f8c6398c5fffe00000783c0001ffc1f87c3e0380739c673a03fffffe007ffe0000001c6738
  | 0, 3 => 0xffffffffff8c7e039ffffc673a0000073800000fc3e07fffff3b0000073800738e038000000738fffffffe0000003c1fffe007fc
  | 0, 4 => 0x3c1f800000c40001fffe0073803c7f8c6000c50001c7f9f87c3fc000001fff38e3f9ff39c67feffc7f8c7ff8c5e038073800000
  | 0, 5 => 0xfc01ffffff800fffff800007fcffc1f801ffffcfffe0739c673a0001c7c1f87fb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd009253ff94cffffb6f7ffdef4950d9084af7c9225fffe95210d9009252df94c248bc7c1f87c34050490842738ffff24a5204a3
  | 0, 1 => 0xfd78df7bfff7e4bd1f9084affcb6af26f7b5083b6affffffd7d36ddbdfc9fafffdb75fffedff7c6dda00016adef0000db5adfb5c
  | 0, 2 => 0x201f90800210b42e06f7b50031f87b0c6398c5495000000282c268bffc9f87d3e0784f39c673a02ff6dac006b3e0504b19c6738
  | 0, 3 => 0xbfafb6f7bd8c7f27dffffd773a80204f3884210f47e4ffff773bc0704f38c6738e0784d294273affffffffb56b3dbf5fffedfffc
  | 0, 4 => 0xb81b000088c4d275fffed77380287208400081a4abcff9fc7d3fd50db5bfff7cebf9ff39ceffeff87b2d7ff9cde0784f3984632
  | 0, 5 => 0xff25ffffffb5cfffffdad6afffffd1fb5bffffcffff6fbde67bb64dbcfc9fa7fb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 45 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 45 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 45 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 45 then wireAt i else 0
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
  | 4 => 1
  | 5 => 8
  | 6 => 34
  | 7 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x3cc0f82b
  | 5, 0 => 0xd19ca1eecd5c32deaf0d603483c866db4869b3fa377b0c662d3fea4b0528070e
  | 6, 0 => 0xfc8e86b5ee370e14e5580a5dddbb6f1fdc54c348dc0183aad9667ceacb787e4aca612a65c797b46bbaaba8f4ab346f02a6646c86a0e9219097ed192a901bf6448f7122aa83ab731980d06db97660a59070c4773168086ff95fd5ebf551b368b94fe819444c2f75be42d540703d43f70530ab72601dd6fe441c5cb42418a4109e0cf1e20a0b8129e6
  | 7, 0 => 0xfe90c564fa27f0cbec0b32d9e63e0d27dd0337f1dc0183aad89c0bcfd6cbe2acd309f04ab94a8c52b146d476a3407d8c937eb994681b177264d78d5f635a9ce34bba7375321c2a84305b944b263adc020ab1a8840837428402700567
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x9110000000021000000012100000000a1000000006100000000000100000401000000081100000000e1000000080101002049120000000081010000000000000000000200510812009151081300
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x16654321
  | 6, 0 => 0x32a37ca2e6d3c2aa3b3aa298b23a9877
  | 6, 1 => 0xfe
  | 7, 0 => 0x3a2a23a3323333333333aa2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_93 roots_93 7 s ws hint
  | 1 => checkCutEntry dom_87 roots_87 6 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 52 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 52 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 9 := S_95.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(2, 34), (2, 66), (3, 35), (3, 67), (4, 12), (5, 13), (5, 37), (5, 69), (6, 14), (6, 38), (6, 70), (7, 15), (7, 39), (7, 71), (8, 12), (9, 13), (10, 14), (10, 42), (10, 74), (11, 15), (11, 43), (11, 75), (32, 34), (32, 96), (33, 35), (33, 37), (33, 97), (36, 37), (36, 38), (36, 44), (36, 100), (40, 42), (40, 44), (40, 104), (41, 43), (41, 45), (41, 105), (64, 66), (64, 96), (65, 67), (65, 69), (65, 97), (68, 69), (68, 70), (68, 76), (68, 100), (72, 74), (72, 76), (72, 104), (73, 75), (73, 77), (73, 105)]
def r1sG : List Nat := [2, 2, 3, 3, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 9, 10, 10, 10, 11, 11, 11, 32, 32, 33, 33, 33, 36, 36, 36, 36, 40, 40, 40, 41, 41, 41, 64, 64, 65, 65, 65, 68, 68, 68, 68, 72, 72, 72, 73, 73, 73]
def r2sG : List Nat := [34, 66, 35, 67, 12, 13, 37, 69, 14, 38, 70, 15, 39, 71, 12, 13, 14, 42, 74, 15, 43, 75, 34, 96, 35, 37, 97, 37, 38, 44, 100, 42, 44, 104, 43, 45, 105, 66, 96, 67, 69, 97, 69, 70, 76, 100, 74, 76, 104, 75, 77, 105]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [45128452424226, 45110228290597, 80440564458848, 39609419514658, 36315180059170, 45111188668962]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 2
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xebaa55776bd49741
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff00000000ffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaa00000000ffff000000000000ffffffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x3eb1a0e2c6886
  | 7, 0, 0 => 0x358d06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 25
  | 7 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffc000000001fffc00000fc01f803fc00003c0078003ff000000003f3f0fe039c0738b8ecfffe0003ffffffffe000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffff636cf9225fffd21245fd01fa03fc9304bd097a09fff0248a4917f3f0fe079c0f38b8ec6dda0002dedbaffff244a4248a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc522ccacb862eaffb1606fc2b0028674a8489e0a8166842f3cb3cd0b2c92a7901a971b4c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xd13e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 1 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 2 => checkCutEntry dom_98 roots_98 4 s ws hint
  | 3 => checkCutEntry dom_103 roots_103 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_98 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 2 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 0 = true)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(2, 34), (2, 66), (3, 35), (3, 67), (5, 21), (5, 37), (5, 69), (6, 38), (6, 70), (7, 23), (7, 39), (7, 71), (16, 80), (17, 21), (17, 49), (17, 81), (18, 50), (18, 82), (19, 23), (19, 51), (19, 83), (20, 21), (20, 84), (22, 23), (22, 54), (22, 86), (32, 34), (32, 96), (33, 35), (33, 37), (33, 49), (33, 97), (36, 37), (36, 38), (36, 100), (48, 49), (48, 50), (48, 112), (52, 53), (52, 54), (52, 116), (64, 66), (64, 80), (64, 96), (65, 67), (65, 69), (65, 81), (65, 97), (68, 69), (68, 70), (68, 84), (68, 100)]
def r1sG : List Nat := [2, 2, 3, 3, 5, 5, 5, 6, 6, 7, 7, 7, 16, 17, 17, 17, 18, 18, 19, 19, 19, 20, 20, 22, 22, 22, 32, 32, 33, 33, 33, 33, 36, 36, 36, 48, 48, 48, 52, 52, 52, 64, 64, 64, 65, 65, 65, 65, 68, 68, 68, 68]
def r2sG : List Nat := [34, 66, 35, 67, 21, 37, 69, 38, 70, 23, 39, 71, 80, 21, 49, 81, 50, 82, 23, 51, 83, 21, 84, 23, 54, 86, 34, 96, 35, 37, 49, 97, 37, 38, 100, 49, 50, 112, 53, 54, 116, 66, 80, 96, 67, 69, 81, 97, 69, 70, 84, 100]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [57270241083938, 71498640740421, 24220465975317, 71550738114114, 20921342567701, 57256579506737, 71692150988880, 71691716076896, 36315045315106, 71549982152016, 36314268639781, 20921880764437, 36366584922658, 71691916100192, 74990250762848]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 1
  | 5 => 11
  | 6 => 79
  | 7 => 121
  | 8 => 22
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xce56de84
  | 5, 0 => 0xfad7f650c11b7dcda7781bad99d16b927c045b96505410b5463ead1741b773cb368eaafc1b7a85540fca0eb2
  | 6, 0 => 0xc9280266c42f9138c1b372a8bd778bc4bcc91d47badff4ebb64d76e8b42dc0f4b108bcccaa6a2b7fa96f5360a3b791bca2688a769743571391c740e3907088b48c3a6bd588a324bd8398d695832aa3f97aa582137a2154667801db2a74aa8f97749def687436f08573f78bf8711ccc376edf92f76d249bbe69d370dc6675947060e01c5a5cedb5825c38fcaf5ad889af59a83bb5589ca26358937a20551a2d3e4cb02eb74c230f384aa412ed4a0f9c5b4707b8a1436653dc3fe2d5fc3f228a953c4b267e3716f14a33aec3b530dead34300070502d4252e82cb666f329a0ee232672d471263092752322f4cd1b576a57132ff78e0dbb863f028eadfb00c0af2c
  | 6, 1 => 0xfaf3eeacf2de94dcf1a108e0f0acae85e8302801e7ce72d8e6fb4973e6b46197e3c3a5a3e1a7c663e11e1fa5d5bb52b7d537ec96d4a55aa4c973a65d
  | 7, 0 => 0x8f515e738b82cc8985c3903d858fe93484d9840a82ee0ddf816f4423812c6ba27f8dc6797f53fc8979e044d476a8a104713a240b6ff6a3d76fe382a46bfe2a846b141e5168a04e1866990cf965c860c0658e96d06129d14d5e23572d5ac75c0b5abe33c85951a0b458f7489f5741ccb954986e0952c9d9b74edae85f4e4c53e14dc4f04c4c387a28493272493d4f26e03885bb83345aed4d3273146f2fa4386f2f6d0c902b18e4bf2a28527428fba00527019c242536d5d1235584152341eca7231af6911b88201e1737ab2816ab1cc4169bafda122985dc0e9b0d340df5a29a0b853ec70ae6d68b0a9b3294095f2c0505a2c16602b7c1cb005894860013884a
  | 7, 1 => 0xfcb86c3dfb74ec09fa45480bf7c9cf59f5a0f122f342635bf0626435f01f12d2ee87c6cbee61fca2edbd8510ecd007a7ebdd5badeb787581eae2838eea34f54de7ff289fe2026c9fdf952a18de51a9e4d89513fbd69cfe7cd61f2136d329a4ced2c7d15dd20785f6d203d257d1b30fc8d06f8f94cef420d3cccef40dcaa14f55ca119da5c5275a09c3d3c782c0274e49bee3ce15bcffe740bc85e984bb948494bb690351b6b14567b56abc26b00cc024acc9939eacac4225ac74a098aa68b99aa42974bba156926e9b34a9dc9a0fd29196475a6b91bc6254917c1da590e8e64b90cdca03
  | 8, 0 => 0xfee325e5fdf919b2f8ad5c21f8739231eda32f29e1bfe3c0d3ddc970c5580fd0c25207f1b81bd1329c3a8c3992f883ab87baa2dc7fb503087ec2570e7364ddb36981f9dd64980b2963548af55b220247292c55cc14543f84
  | 9, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff0000000000000000f000f000f000f000f000f000f000f0aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff000000ff00ff00ff0000ff00ff00ff00ff00ff00ff00000000cc00cc00cc00cc00cc00cc00cc00ccff00ff00ff00ff00aa000000aa0000a000a000a000a000a000a000a000a0
  | 0, 1 => 0xaa00a000a000a000aa00a000a000a000000000ff00ff0000000000ff00ffff0000000000ff00ff0000000000ff0000000000000000ff00ff00ff00ffff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000ee00cc00ee00cc00ee00cc00ee00ccaa000000aa000000aa000000aa0000
  | 0, 2 => 0x550055005000500055005500500050ff00ff00ff00ff00f000f000f000f0aa00a000aa00a000aa00a000aa00a0ff00ff00ff00ff00ff0000000000005500550055005500550055005500550f000f000f000f000f000f000f000fff000000ff000000aa000000aa0000aa00aa0055005500aa00aa00550055
  | 0, 3 => 0xf500f500f500f500f500f500f500f5ff00000000000000ff0000000000000f000f000a000a000f000f000a000a550055000000000055005500000000f000a000f000a000f000a000f000a00000ff000000ff000000aa000000aa0000ff000000ff000000ff000000ffaa00aa00af00af00aa00aa00af00af
  | 0, 4 => 0xff000000ff000000ff005500ff0055aa00aa0000000000aa00aa00000000000000005500550000000000550055f000f000a000a000f000f000a000a0ff00aa00ff00aa00ff00aa00ff00aaff00ff00ff00ff00aa00aa00aa00aaaa00aa00a000a000aa00aa00a000a00f000f000f000f000a000a000a000a
  | 0, 5 => 0xff00f000f000f000ff00f000f000f0ff00ff00f000f000ff00ff00f000f0ff00ff0000000000aa00aa000000000a000a000a000a000a000a000a000aff00ff00aa00aa00ff00ff00aa00aa000000000000000055005500550055f000f000f000f000a000a000a000a0cc00cc00ff00cc00cc00cc00ff00cc
  | 0, 6 => 0xff00ff00ff00ff00ff00ff00f000f0f000f000f500f500f000f000f500f5000000000000ff00000000000000ffff005500ff000000ff005500ff0000f500f500f000f000f500f500f000f0cc00cc00cc00cc00cc00cc00ff00fff000f000f000f000f500f500f500f5ff00ff00ff00ff00aa00aa00000000
  | 0, 7 => 0xf000f000f000fff00ff00ff00ff00ff000000ff000000000000aa00aa0000000000aa00aaff00ff00aa000000ff00ff00aa0000ff00f000ff00f000ff00f000ff00f0ff00ff00fa00fa00ff00ff00fa00fa000000000000000000000000ff00ff00000000ff00000000000000ff0000
  | 0, 8 => 0xff00ff00ff00f000ff00ff00ff00f0000000000f000f00000000000f000fff00ff00ff00ff00ff00ff00ff00000000ff00000000000000ff00000000ff00ff00ff00aa00ff00ff00ff00aaff00ff00ff00ff00fa00fa00fa00fafa00fa00fa00fa00fa00fa00fa00faff00ff00ff00ff00ff00f000ff00f0
  | 0, 9 => 0xff00ff00ff00ff00ff00aa00ff00aa00000000000000000000ff000000ffff000000ff000000ff000000000000ff00ff00ff00ff00ff00ff00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x406080805
  | 5, 0, 0 => 0x2220070750010589001d400a0c088075003058a043d418b1408080600284801c1d400d0c082875082c101001d800c16284805080c108001d82030c082816
  | 6, 0, 0 => 0x1810522383b0016281053a1d800b140801c0ec0060b146c1056002c3020a683b00182c10500658000162810f0ea0060b14084006002c50604603b040628105001dc00b14181170ec0058a2c08a876001058604543b0008503020a1d800416184850ec0050226487076
  | 6, 0, 1 => 0x3058a48082b040618105101dc00b146c1220ec0060b461810860028f820a383b001609100321d800c0c082991cc0060b141812160030586044ccb001628105401d800a360828e0ec0058a04040076000828032383b0014084001c1d800c1628f820ac006043c181056
  | 6, 0, 2 => 0x2c52404883b00182c506045580020a48c8e0ec105860414087700292020a383b001628100541d800c16283090ac005020aa47076008c30210383b0014194051c1d800016088800ea005a70c082876002830242383b0014181264a1d800c160829232c0030226647076
  | 6, 0, 3 => 0x62c50210003b8014080131c1d800c16bc5020ac0c58a0c08281700b858a04543b00182c51f044d800c14082801cc0020b04200076002810558383b00182c502004d800b04888800ec0058a04b4007600283022a383b00182c5020ab1800a0c2428e0ec0062b14181266
  | 6, 0, 4 => 0x1629b020a1d800c14082921cc00f060415a876002da06044c3b001629982261d800b14581210ec0060b14089926002c50664143b00182c5024c01800a048800e0ec0058a620828760030506044c73001628130001d800a3e0898e0ec0000b14240075
  | 7, 0, 0 => 0x2830244147077000058a0c08a876002c50604889877002c50604158077002c5060415c87700ac5860414c8770028b0604147077002c506044c7077000c58a04149077000058a0c242876062c5060414407800283020a39c07700283020a4c7077002c5160c08987700dc58a0c082877003058a0c0828e7
  | 7, 0, 1 => 0x58a3e08987600ec5060414707700005020a007076000058a0400987600f058a0c082877002c5024414907700305bb1418105700e858a0c082877000060b14082806002c5020a487077000058a0415607600b858a2c08287700b85860414c877003058a0c082a67000158a0c093076002c50244154877
  | 7, 0, 2 => 0x3058a0c0828870000506044c707600b85bb14082877003058a8218105700305a31418105700105860414c877002c50604152877000058a04880076000060a0c0828e6002e00a0c082877002df060414c877002c5060415f87700005af1408287600105be0c082877000060b1418113600283020a39e877
  | 7, 0, 3 => 0xac58a0c089877002c5060414087700005020a487076002cb060414c87700283020a207077002c5060415a877003158b14181057002c5420c082877002a08604147077008c50604147077000058a044c9076000058a04980076000c5860414c877080c58a0c08287800ac58a04140077000060b14082926
  | 7, 0, 4 => 0x2df0a0414007700005860414887600b85060414707700ac58a0c091077011458a0c08287700ac58a0414907700b858a0c09087700b858a0c08987700ac58a4808287700ac50604147077002c3024414c877003170b14181057002c3020a662077010c58a0c082877002d18a0c091077002c3020a647077
  | 7, 0, 5 => 0x21e0c082876062c5490c082878000060b0c082996003020b14181057000c58a04140077012058a0c082877001018a0c082877011c58a0c082877002dd8a2c082877002c5060416307700005820a00c876001058a0414007700105bb0c082877000058a04200076002c50604155077002c5140c082877
  | 7, 0, 6 => 0xc58a0c08987700005a30c084076003058a3c181057003058a0c08293700003020a647076002c30244148877001050604147077000058a0c09087600f8506041470770000586044cc876001058a0c089877002e58a0c082877003058a0c082997002df0a0c089877002c50604165077000058a3e082876
  | 7, 0, 7 => 0x5820a48c876001058a04149077000c50604147077002c50244140077001058604144077002df0a0414907700283020a647077002c506044ce077002c5020a007077
  | 8, 0, 0 => 0x3058a0c082b0b76283020a1dc00b14082800ec2c50604153077162830244143b8b14181051c1dc58a2c181050ee2c51e0c08287716283020a4c3b8316283020a1dc58a0c082990ee005860414c876082c50604143b8b7c283020a1dd70b14181050eeac58a0c082877
  | 8, 0, 1 => 0xb14082920ec2c50604144077162a08604143b8b46283020a1dc00a0c0828e0ec0058a0c089876
  | 9, 0, 0 => 0x58a0c082876
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 60
  | 8 => 53
  | 9 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe0000000000f01c703e00ff00f000f01cee7c001fffffff000ffffffc00000000000039f0f8fffe00001ce0000000000000e70
  | 0, 1 => 0xe70ffe0003ffffffffff800000fff001ffffffffff001fffc000000001f803fff00000000039fef8f00000001ce000
  | 0, 2 => 0xf01ff0fe00180fffc703e00ff000000001cee70ffff800000000f0fff0fe311830fe38fc1ff00f00000001ce000f0e00f3e31183
  | 0, 3 => 0xf0fff0fe31ff3001f8000000000f038fc1ce00c001ff0c000000001c003e00e70ffe00f0000e7cffe07fc000fff0fe00f01ffe7f
  | 0, 4 => 0x1ff0ffff18300000f0000000f0e0003e31183001c700000e700f1f8f3fffe7cffe00f01cee7c00000f0000e700fe00f01ce00c
  | 0, 5 => 0xf01ff03e00ff0f01ffffe00ff000000f00000000f000f01ce00c0f1fffc1cee7c001ff0fe31183f000000000e700000003ffff8f
  | 0, 6 => 0xfffffffe00ff0f0fc703e31ff3ffe0000000fff001ff0ffff000f01ff0fe00ff00000003fffffff01ff0fe31ff3ffe00f0000000
  | 0, 7 => 0x38fc1ff00fffff803fff0000f000001cee7c001fffc1ce000f01ff03fffff0ff1fffffceffc0000003ffffff0000003fff000
  | 0, 8 => 0xf01fffffffff00fe00001ff00fffffffffff00000007fc0000000f1fffffffe7cfffc7f3fceffcff1c7f3fceffcfffff03fffff0
  | 0, 9 => 0xffff8f3fffe7c00007fc000fff001f800000000ffffffc1cee7c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff248a52994af21c723e42ff01f049f0bcee7cccdfffffff6b5fffffff5bddef21292179f0f8ffff6ccafefb5a1204120a42e70
  | 0, 1 => 0x1204960ac6e707760002f6bb5a333f84109494a000db75ad66b5889fffd0944a5445f843fff210252da57bfef9f0404840bce210
  | 0, 2 => 0xe09b60f410181fffe7abf6bffa1604960bcee70ffffccb5bd94ae0fb60f4311830de38dc1bd00f4456842fef21068649f24a5526
  | 0, 3 => 0xf2ff72fe73ff3001f8410940000d838dc19c00d809b60d010081521c123e42e70bba05b8000d6ebba07bc000def1f649f0befe7e
  | 0, 4 => 0x445fa47fff29108049f00844246060002421102921c721a42ef05f5f9f3fffe7cfff6dfafeff7e1a049f0ac6e740de28d81ad00e
  | 0, 5 => 0xf21ff63ed6ff0fa9ffffed6ff58896df80844240d008d018c00c9f9fffdbdeefd0009205010081f214522e42f706569217ffbf9f
  | 0, 6 => 0xffffffffffffff27c723e63ff2332000000094ac4dfe4ffff291f29f72fe52ff12129217bf2f9ff21d727e52ff1fff6dfa5add6e
  | 0, 7 => 0x1854094005ffffccbfffb5a1700000b4aa588c9fffdbde6b5f65ff63fffff0ff9fffffdeffd0000000a422104440002f6b210
  | 0, 8 => 0xfedfffffffff5056000012900afffffffffffff88807bc0004a5dfdfffffffefdfffeffbfefffeff1cff3fceffcfffffebfffffa
  | 0, 9 => 0xffffdfbffff7e00003340004a5445f8435bd000fffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 76 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 76 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 76 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 76 then wireAt i else 0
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
  | 5 => 21
  | 6 => 225
  | 7 => 382
  | 8 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe1129097d6f8d77fc748ecb5b6f9091bb396d14ba6396926921935028644a30175692c9c73f78bf86e04af49627e85065937335955a3105846b621f83c9d1a9d2cb666f32a8bad4b245e3e6311f60e5402498e35
  | 6, 0 => 0x3e1a964b3ce8a7ed3c721c943bb4a3fd3b246d383aef37c039d8156a38e512ec37f7dcbc341a8fc0333a3b97330497ad30e187d03067db152f624bdf2eb1b2792e7219aa2d96c9162d1f97cc2b1bc8ba2a28527428c0a7d1287bc52227fd98cc27ed42b526fae95e26938e8c262c1269256bdfcc251a6c0124fbe4c424d05068246613ac24553092236ceab0228ece412285c0c5228162f2212aca6d1dbf32ff1a491c77195d6676186c07ad17b43c631616f97214acb3f1149f48a213861b091356cb8612d0c5a211d800ee10f9ff460f83da8f0f67f9d50e8f9ec40bac6b580aa0adf30a96f67108bc1ce308952b7605f4b5850328cb6c01739f5200c7c77f
  | 6, 1 => 0x8050a403801f89b37ee4c7357d45deef7d0865c87c92ecb078ffda1778e17aac77b58b2c7717633e7538bfd3747de75c7403e8607300348c726e89b3723b9db86eeb37416ec236aa6cf8e69f6b248c2f6b03379e6a27e70a68c7442e67c37bdf672ebfe566c2c4d1667619ab64980b29638b1c1561616e5c60a9fb3e5f1fec355e6a00f95d9af1555be848655ac75c0b59ace45854986e09526db461513dd1e5507a9e87506474cd502177a0500958d84f6d35054ddff5794dc4f04c4d8b1d3a4d04a4e54c4045794bdb9bd34b9a36a44abe68d4495f799747d9d74e443e2c3743bcbe63438e6bbf422bb5b94007036c3ffddb293fb93b743f4e2fa93e50acaa
  | 6, 2 => 0xcf958cf8cd3ed000ccbd73b5c9b8da41c8628c63c7e260aac7b7d32fc71653a0c60b70d0c4d4d179c25207f1c1f036ecbfdd2f2ebf7da8b3bbad0a07bb75e529ba5b2fdcb9aa1e27b8cc334eb877a9f3b80778beb7472d57b6f2b729b66b7334b60ceb83b56abc26b3a88132b27d3501b186e922b057d6ffafc0815dab7c5535ab0a9576aa191638a8354b76a736aee5a566f5aaa5598a5ba5257163a4fc1e0ea307379fa1c590e5a04ef4179f2e440e9dc8d92e9aaa63879a3c5e7998ef20db97c1836996cab83e96bd71d695201fca91e196ca90bdb93b8e5913108c33ef6c8b6396a88b356b3388ccdcee8829522685e3f57a85dde624852b782981fb001a
  | 6, 3 => 0xff8766a7fee325e5fe6ad9e9fe43e3d3fdf47394fd890b5cfd7a16edf89fa856f8129b35f6a91da3f4dfdb66f3d950f7f19a5e13eda32f29ed1ec731eb9f6b97ea9c3a2fe8136cc6e5dee34be5d46ef7e1f8139ee1bfe3c0e1549609db78d861dadadad4d40f73d3d3ddc970d2fd2c71d2f2bc9bd2c7d15dd255aca2d0b81ce2d09d17b5
  | 7, 0 => 0x2aa7e5e52aa67eca2a62c7212a4069c22a17b6c529884206293808ff28fea5e828380d792695ba4b257209f420f6098b20e752f020a1dd3e200bb9b71ffb6b321fdb03f01e8278851de1000f1ba2468b18fe605718b39ffb187ba7b11845e2d518117ee517d5641c1786905f16e2b8221647796015bd263b152ac2281527dec914edab8d1465ecc9143049bc13c64c3813c3225a13ab1452135bf4211187bfca0f9c58b10ef2b9110e6bfd2d0e3e04a80cf6b7060cc8c6bb0c4fb6220b103a8b0a624fcf0a1a663709e4a63d095590d807cdee1a07af6d8806956d6005cfc8b405538514048f0312043a100c02f4351c01e1997601a25af100e57b520047c90e
  | 7, 1 => 0x627bab78616e68df60f10ad15f1461785e77bab25d9190a25d7870e45c3860665a4922ca5a23422659885cd258a4851457d2d3e557d1f6e055a81a3d558b1d76557475f554f94b375443f5d0543c9f415402d551538c39cc5210d32251bbe01c5095a062503c32464ec1a13e4db40bfd4d0a88404cd9988549efdc9049d7b28a4987d4fa48943256480baa0646d28cc846ab842b457bec7f407be960406f2f054061a9a840552ebf3f67a3c23efc3b8a3eed471b3d6536cd3b0fcc943847de3e361d41a7356b8d6f354c812534989df733d6a4d63318f021327905b431ad259a3129b62e2f1626492ed23a712e91f75f2d0c838f2c6492d52c4f2fda2b62c2a7
  | 7, 2 => 0x83bda2bb8397e527827ec1ad821882568214be53817a339a81572bcf806400387fe9432a7ec2570e7e15d51a7d8a49607ca8b65d7c979d667befefdd7bc552117a1d6b1d79911df5796b0cea792a648478f638a178382b0c7775ecea7763797b775cda78773ca50e75c7342a75c101db7521f3e373da1a3673aa7b107370b120735c244572f9bb8972ae5f9b71af608e6eed841e6e6f25296d8aac406d82d35e6d1d52026cfa4a3d6b9ea1516a5b061b6a4a91dd6a09b2ea69eef5506981f9dd68a91a60684070ad67c41b29679ea30566c2c4d166ab7b956679b060664d908b66137aa1652e58d164f4aa6964d18cb46401fe6f63b5424963039f2962d82733
  | 7, 3 => 0xae8b2317ae6c16cdac60696faa97b731a96de1b4a8a1f013a84d4061a791af52a7844403a6ec240fa69ad0dea4fe4c43a42fc0f9a288bc4ba26f9808a21d2b6ca19abde69fe837d69fdecaaf9f13d1c49d85a9549d5b78939d1b52099d145ff69cce465a9c681b3f9c21a01e9b19da839b08d8a697d134d696b4601a967cc30996197ac695af7606955ada2293e71bfc9340e5b992fbfafd92f883ab92efca3d91f0a4e391b1098590eafaf190e0653390cdbd359093f3459045f97e8e085d598d9bb81d8d26be568c9ed8f18b4bf2108af796968ad2a9c58abff85e8a741f4989778eb98968f9af894d077c88413b2f870c7ed48574695e85019bed84bb98ec
  | 7, 4 => 0xdded0382ddb33992ddae7d56dcc891a5dca4222adb444628dab96939daaa1e49da519a2eda118067d934b397d9258256d86344dfd862bfc5d7eed8a7d6f174aad5e3262ad4f6a1d6d44c9dbcd33b58dbd2e2d68ad2a961d6d230e969d21de57acff66a26cfef6917ce8958bbce785c3dcc4da295cb91f9bccb3cd026c9410d48c8acd7d5c8aad897c83d06e6c7a8f218c76be989c6ff8b21c67f8057c6631728c561b975c5113cfdc3c3a895c32d5628c2d49882c236661cc14cb6e0c057f763beae3d26bb4b8d6aba768e7eba54aadab91d70d1b88a936cb770c560b73a2bf3b655fd5eb62eca5ab5f1178ab5b2a4c9b5383a19b3aecde6afe2f2f3af3cba3e
  | 7, 5 => 0xfe7f0466fd203a35fc69455efc1593c9fbce600afab221f7f9eada21f9d1b0d3f99e83bdf993e6e5f7dcab5ef68df75ef682a279f648d889f5dc4082f4e4e7b9f4d5a77bf4647da5f3f0652ff3c517bbf3036102f2fa1950f2a773c4f22c7303f1b43e60f0c74dc6f09cea16f001b95bef9ab1c5ee094dc8edca253fecec2e1cec97a388ec7dc5a4ec0aa32aebe34b33eb7e2df2eac7639aeaaaabf5e9eca95fe9d46dc5e9577184e7d17529e78ebad1e716cde7e69cb4a2e6826355e5d0f2f7e590e7f5e52ac1eae4f83ccfe4ec3c67e47f18cce422cd46e371475ae349e5fce338c113e24e8f19e14fe21be07fe252dfffffcadf112897
  | 8, 0 => 0xfe93ff06e37a9bc3dcd4d7f1da8dfe87b99b7f08b16773e6ae8b2317ab989b5c85e85c638381e57779675eb66fad8d066c19aef86ad3d40866c2c4d16502e0db5fbc4a4a4c026c32200bb9b715eddc020e7a6fca0c0f5fe5
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x192689030004002881800000000000034440206000000888180040008818000018020200250112060000001080800121008180000000006000000e103000000508080014018818000018020600000121030000000002000c13008180000004206000000a10300000000008014021481800000000049804440306000aa401018000010041c004a022406000000000500000400820000020040300a299060c0030080201
  | 1 => 0x308300000008418000001c20c000180a2060010240103000d1028818000101440c00324c8206000240510300080100818000000000e0000080103000000708080000200404000301c40c000280e206001a20310300002018818000900c40c003440e2060000407103000d1008818000888040c000480e206000000908080140314818000000000c00514c8206001802010300012008818002a80440c001000e206
  | 2 => 0x4088300000104418000018220c00000c010600000288830000032041800001a220c00000c9106000004888300000214418000010020c0000012106000006288300000100418000001420c0000011106
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x120c282121c48900102080e182840608080
  | 6, 0 => 0x2840d9a3234498082478f2e588092a08a092648791204078e1a3058a
  | 6, 1 => 0x2898489129520c46889a12a2448f4024f842a44f092a2ce9d123c79c
  | 6, 2 => 0x4a5519b1e3c7ad167560f00ac2091274209086822a3244a29506c8a7
  | 6, 3 => 0x1a4420f167528912d19892a2c8046410104622420b069423008bc1ae
  | 6, 4 => 0x523c20b3c3020b08d8e9536613b32c10b851ec8b94662c6350811a11
  | 6, 5 => 0x1298e8408c87ba32e50141e75b040644e8342e1b991a65a0d4010493
  | 6, 6 => 0x62c9384040da10642c10960d84871e104bc56d0ebb16a1db2082d809
  | 6, 7 => 0x34
  | 7, 0 => 0x2a2d2c418105bf2a5618484f59bd7aca08b7e54ebe2b01fbf1625f3d
  | 7, 1 => 0x3b0879d165c4c21e344952a95f842b1063f3a40e8b1a247841655915
  | 7, 2 => 0x7f22190265538b8e2421d1f18abd849ce971610a252a2cec54af8204
  | 7, 3 => 0x90f52841b04a958ec82492af863e123ce95122c59320120c72a56241
  | 7, 4 => 0x9255fc1089c7c1172d2942aca0c1822c5c24a54ec5163e53e7cf478c
  | 7, 5 => 0x82547ce170209590fa18f9a24d9d125e64408f648b3b045893a94209
  | 7, 6 => 0x81139d0895ebd7b246992a24a8b12420c92af82412e5424d7c9c215
  | 7, 7 => 0x88759c6183c7c22a509847f08a8f3a94e8b2b312952854a8b1a44994
  | 7, 8 => 0x2a745c208f8ac21e24a891694a842b0848f8811995129449d16105c1
  | 7, 9 => 0x9d3da449625f41081224a825620f9309fbf7a3c590123cb8b6612125
  | 7, 10 => 0x2a947c02a522047c552897a2df3d88fa79d2a544bf2a56284182c6c2
  | 7, 11 => 0x1f45663c7891e2e5cd7ef44892a745be085623d1e3dea5883d28b
  | 8, 0 => 0x5954a945a516552a54a952a54a552a52a545a5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_87 roots_87 6 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 2 => checkCutEntry dom_98 roots_98 4 s ws hint
  | 3 => checkCutEntry dom_115 roots_115 7 s ws hint
  | 4 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 5 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 6 => checkCutEntry dom_117 roots_117 8 s ws hint
  | 7 => checkCutEntry dom_101 roots_101 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_98 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_101 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 79 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 79 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_112 : ∀ i, 112 ≤ i → i < 121 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 112 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 121 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 22 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 22 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 10 := S_119.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(2, 34), (2, 66), (3, 35), (3, 67), (8, 24), (9, 25), (10, 26), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (16, 24), (16, 80), (17, 25), (17, 49), (17, 81), (18, 26), (18, 50), (18, 82), (19, 27), (19, 51), (19, 83), (32, 34), (32, 96), (33, 35), (33, 49), (33, 97), (40, 42), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (48, 49), (48, 50), (48, 56), (48, 112), (64, 66), (64, 80), (64, 96), (65, 67), (65, 81), (65, 97), (72, 74), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105)]
def r1sG : List Nat := [2, 2, 3, 3, 8, 9, 10, 10, 10, 11, 11, 11, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 32, 32, 33, 33, 33, 40, 40, 40, 41, 41, 41, 48, 48, 48, 48, 64, 64, 64, 65, 65, 65, 72, 72, 72, 73, 73, 73]
def r2sG : List Nat := [34, 66, 35, 67, 24, 25, 26, 42, 74, 27, 43, 75, 24, 80, 25, 49, 81, 26, 50, 82, 27, 51, 83, 34, 96, 35, 49, 97, 42, 56, 104, 43, 57, 105, 49, 50, 56, 112, 66, 80, 96, 67, 81, 97, 74, 88, 104, 75, 89, 105]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [80312287633986, 80346142087248, 45161767901233, 53090413847136, 53090781847632, 36366719666722, 45162812166193, 80346763764290, 80440631370336, 80440764482144, 53090784909392, 44024645894946, 45128452489762]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 6
  | 6 => 40
  | 7 => 16
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe5f78e20e56fd1585de7dd435571a5de39d29aed31777dfa
  | 6, 0 => 0xff3c51d0fe6b19b2f481ae9ced05e3afe245c790d0eb77b7ccdeb539c8727329c2e0e9d6bc9bb3cbb71ac66cb12d60a5ab794d3ba70d0b2ba6ce0d6aa17b81d89662dc6191f69a518c6510fe87ed1f4e877533537f14f5127dcc8791791afcc271f115866687b75048ee38f04810444f435caf9d4045ac4d3fe839863ef06d8d3dd727942afd8774280d80ab24ea1f082139159a15e7169a0868e5150006692b
  | 7, 0 => 0xdaef8eb2da6193ead717d1f4d2ab8fe4cd1a0691c8bc1351b313b80c92263c097d4e94aa569c0c2d3f074be33536a42f344d270623b408a92020335511d9147d
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0e0e0e0e00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0fe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef0f0f0f000000000e0e0e0e00000000f0e0f0e0f000f000f0e0f0e0f000f00f0f0f0f0f000f000f0a0f0a0f000f00f0f00000f0f00000f0a00000f0a0000f0f0f0f0f0f0f0f0f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 0, 2 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000000f0f00000f0f00000f0f00000f0fa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0ff0f0f0f000000000a0a0a0a00000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a303030303030303030303030303030300000000f0f0f0f000000000f0f0f0f
  | 0, 3 => 0xf0f0f0f0f0f00000f0f00000f0f0000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0ef0f0f0f0f000f000f000f000f000f00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c000000000000000000f000f000f000ff0f0f0f0f0f00000f0f0f0f0f0f00000000000000000000505050505050505
  | 0, 4 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c1010101010101010101010101010101e0e0e0e000000000e0e0e0e00000000f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40cd040500510c040500510b040500528904050081031c651440c20406
  | 6, 0, 0 => 0x64810304601c014424e040600f1440c14d801440c1540600f14304659801440c160060055c4241198014305358060040c15500180109046400600510305401881440c14c070051122410180103191400600f1440ce05801440c71806
  | 6, 0, 1 => 0x304659001801440c18406008103046818015f0c1180600f14424119801442414c060051037810180149046580600f1440c645801440d344060050c64560180103381400620510904601c0144741180615c1036c601c01440466806
  | 6, 0, 2 => 0x510306301801433815806005109191019915c0c11807005103881018015c103380600f10304641801030534006
  | 7, 0, 0 => 0x64510304601c57040c1180700f1440c119801440c14c060050c119601855c40c1180720510304601c01440ce04061440c118081c010304640061440db04601c014424118063c510304601e41440c1180700510319101851030464007
  | 8, 0, 0 => 0x1440c11806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f83f3f8e038e71ce2c000fffe000000003c007ff000fc00fc0003fc3ffc38e0000000000001f83f3fffc000000000
  | 0, 1 => 0xffffffffff8e038e7fcfef0000e38000003f003fe000ff0fc00ff8003fc000000071c000fff0fc0003fc3ffffff800000
  | 0, 2 => 0xffff001ffc003ffc3ff800ffffff0e39fffffc00038e000000fff0e39c738b3ffc3fe71cffcffffffe07c0c3ffc0007fffff
  | 0, 3 => 0xf001ffc003ffc38e7fcfeffc00fc0003fc0003c007fffcffff0001f83f3c003c0ffff00f000ffffffc000003c718e31d3
  | 0, 4 => 0x3ffffe0fcf1c7f1c600c04000038e000000e380e39c738b0000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb6dab6ff83f3f8e078e71ce2c924fffe92121524bd247ff270fc04fc0497fc3ffefdfedad8f249224bf83f3fffe24949290a
  | 0, 1 => 0x76dadb5bd79e4f9effcfef924bf7e921217f81ffeb6dff5fe4dffccb7fd124b5247bf270fffcfe56dffebffffffedad8f
  | 0, 2 => 0xffffdb5ffedeadb42db800d8fefb1e39effdfa4927cf208404fff9f3de7bcbbfff7ff7bfffedb6ddb407c0c1b6c0005b7b7a
  | 0, 3 => 0xdb6fdb5ffc9c3ffefdfffefeffe4cfe4497fc1b6fdb6fffffffffab6ffcbf3c000c06a48005db6ffffffdbd40018308610d1
  | 0, 4 => 0x2db7ffffe8fcf186c18400c042080f9ea48485f3c9f3dc738b2492249000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 37 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 37 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 37 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 37 then wireAt i else 0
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
  | 5 => 5
  | 6 => 58
  | 7 => 34
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf9fba5baa10259398f128e9e8577b91b623b32a7
  | 6, 0 => 0xf9f77045f7412531f7097839f6470184f60c7005f3ef82caefe1089ee9f1b767e23c39c9dd4895a6d4e19986d1a44cfacfdda2e9cb7160d9cb1180a7bfcb28acbf23abbdbad819c4b82792ccb3bb50bcb243ab8cb1f9aa30ae38c3d0ae29c769a82368bca500a0ada43af86d97c4dd638aec0cfe86be00be7fc9c6f976c2c74b7373bd037335fce171a78fe46d4c21456cc4fbe86bb14eda60d528e8520e5505517146764f61dd224d73d5954cd79a534819b5bd3cf7e42b37abcd052dbcfe092c3c2ef52adad744289f2e8322ac80111ff75add1af4975a18e6044a06d6224f06381e05012ff42d
  | 7, 0 => 0xe388f41bce6c705ec8901368b25c8577acf257f6a097e2039c90aff190717f2f8dcd670d8048d7967dacd9be60d528e860128e285f6186d85ae762a9599af9dd4e9cd5044b992bdd41e4e9c0418bafcc3a0d165439f6e67137f61ac434901c9631d42deb2a4cf9df2748436a1a1e1dce17019fdc0d8d18330d6fd83d05e26ce301e4172800801e3f
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa1000007081001044000024200000a1020042880001444080022200000e1000000001800084080024204000610000000010000000000000030485200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 29 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x118820
  | 6, 0 => 0x805ca195ee3358b1a8e8124e6420e62842320c64
  | 6, 1 => 0x4413ca51302150da9199c76a4276c1e1
  | 7, 0 => 0x8c6310c6318c673884310c22104421884210ce3
  | 7, 1 => 0xe3
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 7 s ws hint
  | 1 => checkCutEntry dom_98 roots_98 4 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 3 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_98 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 40 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 40 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(4, 12), (5, 13), (5, 21), (5, 37), (5, 69), (8, 12), (8, 24), (9, 13), (9, 25), (16, 24), (16, 80), (17, 21), (17, 25), (17, 49), (17, 81), (20, 21), (20, 28), (20, 84), (32, 96), (33, 37), (33, 49), (33, 97), (36, 37), (36, 44), (36, 100), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (48, 49), (48, 56), (48, 112), (52, 53), (52, 60), (52, 116), (64, 80), (64, 96), (65, 69), (65, 81), (65, 97), (68, 69), (68, 76), (68, 84), (68, 100), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105)]
def r1sG : List Nat := [4, 5, 5, 5, 5, 8, 8, 9, 9, 16, 16, 17, 17, 17, 17, 20, 20, 20, 32, 33, 33, 33, 36, 36, 36, 40, 40, 40, 41, 41, 41, 48, 48, 48, 52, 52, 52, 64, 64, 65, 65, 65, 68, 68, 68, 68, 72, 72, 72, 73, 73, 73]
def r2sG : List Nat := [12, 13, 21, 37, 69, 12, 24, 13, 25, 24, 80, 21, 25, 49, 81, 21, 28, 84, 96, 37, 49, 97, 37, 44, 100, 44, 56, 104, 45, 57, 105, 49, 56, 112, 53, 60, 116, 80, 96, 69, 81, 97, 69, 76, 84, 100, 76, 88, 104, 77, 89, 105]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [80440530904416, 80488833223704, 44204090266892, 74789139337285, 18869022365745, 18713862016277, 80487975571552, 19005315550232, 5722041831445, 74990217401680, 9917366081548, 18916181368881, 5674882829349, 80488381290576, 80488832520241]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 12
  | 6 => 87
  | 7 => 183
  | 8 => 25
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xff8f85b5da70015a7bda55e8777de8756ff0b99b6de019af61684f5151c54ff54d655a2f4cce5e2244b76b053a1209a2
  | 6, 0 => 0xbd7bbb92bbd4fee4bb13a2edb6360cc6afc45375af3439aea9a2ce8ba5d5cf1ea309b4fba0e0154c9ed08ebe96cded5093c0977e93979aea92cebc57922acba79029a52b88dbec3a87a97dd87e59f2337d0a250c7bb36f4c799dcde97520c8866e333f776dae20e16da382126d3b8a5165aa001565138f836390a1975b5ea1665912e9a1589bc52552630d3a5092578f4ef5177b48f8c5c94750051c4686cdda4674f0283e978a1d3747ee9d35b222c6353df95733a05d3d2e93448b2c6ef4622c2398a02a359b21247572651e874fc41d666c5c1c1167041bebdadc1b92a4551888d635156cea5f12d50326101e933b0b3484ef0a338e90061d477e061b776c
  | 6, 1 => 0xfedf7f81fbe402a5f9b01c77f6c02032f49bd009f2e6c746f2bdbf03f2a4aaaaeca24e0ce7536270e3515eb3e0d879d5dcf8bdc8dc60e88bd35f5957d1a3772eccb3eccbcb71fff2ca1c2af3c95033d4c7fcc984c4e8b9cec156b1d7
  | 7, 0 => 0x53725a684c664e5c4bcd93aa4babda644a77c03f46e1023446d7477244bcb20b43757492414804d04046b8073f6e2f593e96aa093ced43f43cc3300e3c5a03943bcef5e838084f4435cafff134e0e0f3345f24ad3308732532ddb055312a586c30c9d1053033b5572f27c4da2e9917952ccffc602cafd34f2c9d045f2c6628232ba31bcc260fbb082516073024d67a632406641822cc9a6b22ad81822204f54921e213ef1d38d5c21a3d0cf519e891f217c1540014d085281344dcd812a49be6123dccb80ee265060e06cfa60d3a29250d2944ea0b3484ef0a2338b607a5bda20656eec80567ecaf04f667ef029385fc0250574a01cda44e00a5407c00352aeb
  | 7, 1 => 0xb5cae217b5c523d7b4a579f5b34f2922b231e0b9adcba1daadaa8fd5a8248345a7c0dacea6fa8b67a6f7c949a5a4b668a2a39e80a040bc8da037d4b89f7461539c87305e9c27200d9a3d2acf99ead6d89770e71e96a7afdc953079c49443ae4b92be174f91f154db917a8e4990c906098b457ec189810c4c8948a54185f13fbb8457beb8834234f4817b45b77df7bdbe7b76b6a1788a667c743d9ae073cd11c072bbb4f26f6b31c26ea831c66cfde3586cd7a97c6af4774b6ab0d4ae699571c567bab61e67ba8cf766fae93365fbfa136287f45a616f10d05f0c2edd5cc76fa45be6e2555b719aa559d819a258f5e1b057a09246563e29805624733655cced1d
  | 7, 2 => 0xfd5a369bfcfce5f2fa9a03fff9ff35f9f941849bf7626ed9f6637fb9f5ff2f27f5269f2ff233fbf9f1a922a5edf3372aed51842eed3dd7f7eae78709ea2146efe9f134d7e95910f5e859e6d3e7cb92bee6ce3142e3b87cece37c50ace269e89ce0d06799e04a872ddee8a7e5ddd5fee4dbd48d29da76c2d9d9ec177fd813e0e6d7ca5fdad5fe3846d1e9be63d1700e36d1078b2ad0245b7ecf2a72ebce42b3a6ca7d32f1c82ad981c7cb7863c6d76162c4335effbf8f4a80bf009d3bbdc46414bb48ab1fb9e7005eb94e6a10b8fd3be8b84f7af0b80cf6ebb71e4c67
  | 8, 0 => 0xf2c48082f0619e8fd61221bdd19c27b9ce189fc0bdf27411bcf88b7eab927ca7a916c3b2a3933c6a9b78a86887b8ef6b82fe92577f48a6dc73bf584e7225d74b62c57de85588ceb150560ced4962669d3979f2f7328aca9e2b929a811a9e14f30fb02c82
  | 9, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000cccc0000cccc00022222222222222222222222222222222c0c0c0c0c0c0c0c00c0c0c0c0c0c0c0f3333333303000003333333330300000ccccc0c0ccccc0c0ccccc0c0ccccc0c33003300330033003300330033003300888880808888808088888080888880833333333333333330000000000000000
  | 0, 1 => 0xc0ccccc000000000c0ccccd1111111111111111111111111111111cccccccccccc0000cccccccccccc00022222222202020202222222220202020888844448888444488884444888844470303030303030303030303030303030888888888888888844444444444444473333333000000003333333300000000
  | 0, 2 => 0xcccccc00cccccc00cc00cc00cc00cc003030303030303030303030303030303cc88cc88cc88cc88cc00cc00cc00cc0303003033030030330300303303003030000000000000000cccccccccccccccc0000303000003030000030300000303848484848484848484848484848484873330000333300000000333300003333
  | 0, 3 => 0xcccccccccccccccc88888888888888880003333000033330000333300003333888888888888888800000000000000000000000333333330000000033333333000044440000444444444444444444473333333202020203333333320202020cccccccc0000000088888888000000020202020202020202020202020202020
  | 0, 4 => 0x888888888888808088888888888880811111111131313131111111113131313888888888888888888888080888880833332222333322222222222222222222c0c00000c0c00000c0c00000c0c000000000303000003030303030303030303c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c50101010101010101010101010101010
  | 0, 5 => 0x444440404444404044444040444440433332222333322223333222233332222888800008888000088880000888800033333333333333333333000033330000cccc0000cccc000000000000000000033333333333333333030303030303030c0c0c0c0c0c0c0c000000000000000023232323232323232222222222222222
  | 0, 6 => 0x444444444444444400000000000000000000000000000000303030303030303cccc4444cccc4444cccc4444cccc4445111000011110000111100001111000044444c4c44444c4c44444c4c44444c4e2222323222223232222232322222323cccc4444cccc444444444444444444473333333333300003333333300000000
  | 0, 7 => 0xcccccccc000000008888888b2323232323232323232323232323232444444444040404044444444404040422222222222222222222222222220000000000000000000044444444444444473333333303030303333333330303030888888888c8c8c8c888888888c8c8c8f3333333333333331111111111111111
  | 0, 8 => 0xcccccccc00000000cccccccc444444473332020333320203333202033332020cccccccc44440000cccccccc444400022222222222222222222222220202020040404040404040404040404040404073333030333330303030303030303030cc0ccc0ccc0ccc0ccc00cc00cc00cc000000000000000000000333300003333
  | 0, 9 => 0xccccc0c0ccccc0c0cccc0000cccc000333333333333333333333333000000000c0c0c0c0c0c0c0c00000000000000033333333222222223333333322222222cc00cc0ccc00cc0ccc00cc0ccc00cc0f1313030313130303131303031313030000044440000444400004444000044472323030323230303232303032323030
  | 0, 10 => 0xc0c00000c0c00000c0c00000c0c33333333333333333030000030300000cccccccccccccccccccccccc8888888b3333333111111113333333311111111ccccccccccccccccccccccccc0c0c0c33333333333333332222000022220000c8c88888c8c88888c8c88888c8c8888b3333333333333333333303033333030
  | 0, 11 => 0x88888888888888880000000111111110000000011111111ccccc8c8ccccc8c8ccccc8c8ccccc8c800000000000000030303030303030300808080808080808080808080808080b3333333333333333232323232323232cccccccccccc8888cccccccccccc888b3333333333333333333222233332222
  | 0, 12 => 0x888888888888000088888888888800000002222000022220000222200002222cccccccccccccccc808080808080808333333333232323233333333323232320000000000000000cccc0000cccc00022222222222222222020202020202020000000000c0c0c0c000000000c0c0c0f2323232323232323030303030303030
  | 0, 13 => 0xcccc0000cccc00000000000000032323232323232322222222222222222cccccccc88880000cccccccc888800033332222333322223333000033330000ccccccccccccc0c0ccccccccccccc0c333333333333333333333333333300000c0c00000c0c00000c0c00000c0c00000000000000033330000000000003333
  | 0, 14 => 0x22222222222222222222000022220000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1008a0600a4c203041942020c4802880e088805100850620a0c1061e0142030438028d06086005100850b00a203821425440704182a8406080805
  | 6, 0, 0 => 0x2038214980300101c10a4a0180130e0850e38c004070490b006002010a027803002620182461980080e0832200c0040704850006002010a3e78eb000e08501380180080e0851b00c34d07042830070020382140403000e08519300180080e5c31600c004072a287006
  | 6, 0, 1 => 0x2010a18780300081c10a1c0180300e0850e00c0040704297806000850e3c7003001a1c10a180180080e5431600c0042e04b4b006002160214395b0006091863801800804a831e52c0010a0c64f006002038250580300101c10a4e018013101c10a18c00988042871e6
  | 6, 0, 2 => 0x83163c700300101c10a76758008580831656c009885c0852d60035d0304180300100c123020180080e0853900c004070429c37600203820cd94b0010d410a6801801310083163cc0040704299806004c3820c58e3000e085061e0180080e0853200c0040704298806
  | 6, 0, 3 => 0x201230c480300101e0862c0180080e0809600c00407047cb1d6001040304180300100850680ad80082a2831e00c003821419f8060020182463803005c0852d38018013101c13e30c004070429e806002038254394b00601c1062c0180080e0853c00c0038214647006
  | 6, 0, 4 => 0x20382906003000e08716380180470e0850600c0044604296806011438214380300101c10a88018008061c10c00c003820c64b006004c20704283300101c118860180080e0a10e00c009880e087166002013e3078030026085063c7180080e5c50e00c003827c60e006
  | 6, 0, 5 => 0x101e58a0c0180080e0a50e00c0040214b6480600203821858030010087163c018013101c10a02c0000406083005
  | 7, 0, 0 => 0x2018704287007002038214e0700700684070428300700227870428300700e840704a8300700004070428080600203821438029700e84030e08300700004070428f9d601384070418b00700217021418f00700216021418f007004c40704f8506700203821419d80700203820c5804d701304070418b007
  | 7, 0, 1 => 0x4c407042870070020382141a9007000040704a83296001c13e1418e007002038214186007003442c042830070020382a228300700e84070418b007002010a0c38f00700201870418c00700009880e0850e6001c10a0c38e007002038254287007002280704283007004c4070429186700203820c58f007
  | 7, 0, 2 => 0x203821439a007004e6080e085067001c10a4618e007002010a0c7ab8070000403048c300600203821558300700344070418b0070154407042830070150407042830070020382141a180700203823e18b00701304070428f807002013e1418f00700203821418900700203821438b007014c40704283007
  | 7, 0, 3 => 0x201870418b00700203820c5ad807002038214903007002010a0c7801d7004c407042831e70000407042860061a203821418c00800004021438f0060020382b4283007016440704283007002038214b47007002230704283007002018704a830070021a870428700700003821438e0060022c0704283007
  | 7, 0, 4 => 0x1384021418f0070022e8704283007004c4070428f8670020382147cc00701304021418f007002170704287007002160704287007000040705083006004c407042ae06700009880e083166004dd080e08506700203825418b00700367070428300700004072e2830060020382902830070020382141a4807
  | 7, 0, 5 => 0xe84021418f0070020382141af80700203820cb4b00700003820c58e0060020382422830070020382141b08070035d07042830070021702141968070020382c0283007004c40704283187000040704292006001c10a0c78e007004c4070418b007004c407042835f7004c6880e0850670020382141af007
  | 7, 0, 6 => 0x20382141ad807004c407c60850670020382148c7007002010a0c60f00700004072a283006000042e0429680600344021418f00700203827c18c0070020382141b1007001c10a0c60e007002010a3e18f007004c40704a85067004c4030e085067001c10a3e18e00700203827c28700700004020c58f006
  | 7, 0, 7 => 0x987042831c600201821418f0070020382141b3007001c12a1418e0070020382141b2807000c3821418e007002010a0c7802970020382143801d7019040704283007002038284283007001040704283007004c4070428316700217070418b00700216070418b00700203821419c007015040704287007
  | 7, 0, 8 => 0x21a870428300700203827c18b007001c10a0c58e0070020382141a0007002010a0c7b300701384070428700700203820c38b0070130407042870070000988042831e6002012a1418f0070020382141b4007004c407042832d70020382141b3807002038214b4c0070020382143802b7000040704f8c006
  | 7, 0, 9 => 0x4070438b00600e840704287007000010a0c78e006001c10a3e18c80701ac40704283007001c10a0cb4e007004c42e0e08506701a840704283007004c42c0e085067000042c042832b600344030428300700203820c5b480700203821438f00700217070428f807002010a0c58f007004c4021418f007
  | 7, 0, 10 => 0x203821438037700e84070428600700203821419b0070034407042870070020382147c7007002010a0c7806f7002038215b8300700201870428080700203824228700700002070428300600203820c5801d700203821418080701b4407042830070023607042830070001807042830060020382147c31d7
  | 7, 0, 11 => 0x20382141b800700b83821418e00700b03821418e00700203821439000700203820c5802b7004c407042830e7002038214607007
  | 8, 0, 0 => 0x100c382141803880e0850600a5c407042831800e3440704283007101c10a3e180380101c1062c019d080e0850600e203821418f0079c20382141803cc101c10a0c01c407042830056e20382141801d70020382143803080e085230c01c40704f850600e2038214187007
  | 8, 0, 1 => 0x217070428300710b03821418038010085063c018407042832d00e003821418e006101c10a0c580393101c10a0c01c013101c10a0cc2038254283007
  | 9, 0, 0 => 0x40704283006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 53
  | 7 => 60
  | 8 => 53
  | 9 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f8003fe00e03807038799e03c03fe3c7fe00001fffff800003c1f81c3fe1ffc0007e0001e0000000000781efffe000000000
  | 0, 1 => 0xfffe000007fff1fc7f8fc786610001ffffffe00000007038001e1fc600fc4786103c1c01c3801fe039f8fc786610001ffffc0000
  | 0, 2 => 0xfc0007e0001e0fc3e3fe3c7fe0fc3807e0001e0fc3fc7e3f81e00001ffffffffffc3e07e3c01e01c0638e04067e000007ffc01ff
  | 0, 3 => 0xfffe07038799efffe07ffc01ffe038000000000fffe00003ffff1fc7f8fc786610001ffffc001e0000070380000000000000001e
  | 0, 4 => 0x7038781efffff8fc7ffe1e03800000781ee03807038799e0001c00038000fc3e3fe3c7fe01fc7f8fc7867f03c1c01c38001
  | 0, 5 => 0x3c1f81c38601e039ff03bff9e0000000007800fffff8003fe000000000000000ffffc01c3801f03c0000000000fc3e07038799e
  | 0, 6 => 0x1fc600000000000003fe3c7fe01fc7f8fc7fe610001f80038600fffffffff87e1fc3e07e3c79fe1fc7f8fc786610001ffffc0000
  | 0, 7 => 0xfffe00000799ee3f9c71fbf99f03c1f8fc78001e0380703878000001f8fc7866103c1fffff801ffc3e070387ffefffff8fc78661
  | 0, 8 => 0x1fffff86610001f8003fe1e0001fffff8600e03807038001e1c0638e04066003c1c01c3801ffc3e07e0001e0000007ffc01ff
  | 0, 9 => 0x3c1f8003fe00ffffffffc0000fc3e000000000e039ffffc799efc3e07e3c01e003c1f81c3861f1fc600fc4006103c1c01c3f81f
  | 0, 10 => 0x3c0001c0001fffffc00038000ffffffffc799e1fc7fffff8661fffffffff801ffffe000007800e039c703bf99efffff81c3fe1f
  | 0, 11 => 0x7038799e1fc6000038661e3f9ff1fbff9f0001c01c3801fe038070387980ffffc71fbf99fe039fffffff9effffff03bff9e
  | 0, 12 => 0x70387800e03807038019efffe00000001ee3f9ffffff99f0001f8003fe00e03800000001efc3e000007fe0e3f9c01c3801f
  | 0, 13 => 0xfffe000000000e3f807038799e0001ffffc7800e039f8003fe0003c1ffffffe1fffffffffffe000000380007e00fffe0000001ff
  | 0, 14 => 0xe038000007800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4913fa413ff44e0784f078f99e27c91a51233509325fffffa80c6fdbfb7dbfffffc8097e8113e360584b058f99effff249264410
  | 0, 1 => 0x6cda0000057f31f87b0f870661db37fffffff4ca0684f078a89e56944ab94f92527c9c13cb88bfe078946a142719225ffffc2008
  | 0, 2 => 0xfd93b7e8357e3d8363ec347740fcf897ea153f39125c482788040000db6d9bbef9024048240000384e71c4c8ede4913212ca44ab
  | 0, 3 => 0xffff6f97efd9eb6ec05bec00bbe0780402040106dda00003dff7168490f850261b26dffffca89e92256f97c2008204841048889e
  | 0, 4 => 0xe0784f078f99e5f97b0f875761e0784f078f99ee97b6f07afd9e0101c0003880490241ec3433403fcff1fcf8eff0781803830021
  | 0, 5 => 0xf83b07830661e97bff47bffde40104a010f904fffffed37ff544913200024400ffffe5befccbf27c9001020010f87e6f87cfd9e
  | 0, 6 => 0x1f8720906040000001a41033405f97faf97ff650903b040306409fa7b4fa70661f07c4f87cf99e5f97b0f874661db37ffffe6408
  | 0, 7 => 0x6dda00002dd96e7f9cf3fbf9bf1785b0f870021e0784f078f91c0000906810261b7edfffffa8bfe87a4f078ffdeffffb4fa74671
  | 0, 8 => 0x9225ffffd2269695bfb45bffde9b27fffff2648e0784f078e89e180630c0406406fdbe13cbccbffcb6b7ea557e30000012c800ab
  | 0, 9 => 0x6fdbfa513ff54ffffffffe6418d836248244400f27dffffcf99efca497ea513e32fcbf17cb8eff168400b84002167d9cb3dbf9bf
  | 0, 10 => 0x26c8013c800bbffffe4927cc14ffffffffefd9e9fa7fffff2669fffffffffecbfffff6e936fd14e179cf07bf99efffffffffffff
  | 0, 11 => 0x4b058b98e0d82000030661effbff7fbffff0000c12c988afc0300e0307100ffffefbfffdbffb7ffffffffdeffffffd7fffde
  | 0, 12 => 0xc0304f078f90ca06805068009affff6596ecc9ef7fdffffff9bf0000da411bb44e07845068c89e4812000005740e7f9c53ebc8bf
  | 0, 13 => 0xb6ec049240010e7f94f17af99ed235ffffcf90ce97bfe433ff54ffffffffffffffffffffffff5c48123a410774024c80000000b3
  | 0, 14 => 0xe0784e030f914
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 113 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 113 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 113 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 113 then wireAt i else 0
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
  | 5 => 6
  | 6 => 166
  | 7 => 331
  | 8 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf2bdbf03ba40ca03abe27e2c9a481287950bd3024fbe4d77
  | 6, 0 => 0x5cac0bfa5c0c24cb5a701f3458c7740357b659d6565a741d53796477531cd02b511967a4501f4dc44dedc5e64d744abb4cf5200549cc69fc46f1c34b46e10234457ac8be4479b1fb40e8b6e640b90b60406b388d3f4ec6513e39c7203df06bd73d4b15a13cf0dac63bf23eb63beb15943aad16a53936a9f93930de73362b3cc634caee4e328cd7d5328aca9e310a5c232f4e6ca02e2099fb26856cb7252a8831244a7aa422f4a5a51fa76b981ecd71f51d168e6c1b49abd21ac4f2881a62a6141835ab3a17e10d0e16c7717c161aa18d1599ecbc12cb708b108f54380e640d340c3fbd0b0b327db00afa194004f44c3a04d6916604463b0e0371b48802e4268e
  | 6, 1 => 0xcb6abf43c85752c8c3e03a50bfc34640b9c7fe18b885eb7db8722919b6438f6fb39d8d62b2bed873b1743fd7ad0a3efaab927ca7ab3b87eca9ecf39ca933450aa7cd922da23b896ba1a94c8ea11eeb199f4d6ada9d23f1969ab2700199d052d59780e0d5915fb3219073636a8c6f82c58b4133b6879651f385476f1483e0a10a8386850082925750821695a480da193380016df87f711b2e7f2329757ea157677d9c75417d4ded1778e09736769a701275b3f1c675a2f34473bf584e73401a5d71597ee870b1952e6f6b2d546ef957116ea831c66a284f0a69f8d11b687010ed66ffd51465f6efd165f3be5460768ef05fa184b15f3dd8dd5e2abadc5cc76fa4
  | 6, 2 => 0xfd2b4aa3fc231c44fbe22fadfb78328bf7a2a276f5f5bc70f5ea6459f5706f09f4717592f39e8331f378f694ec991230ec47cc66ec2f96c5e9f134d7e510272ce3b87cece2f1ce2fe202c54ae1c017f5dbe97831dbe6fdb1daf84c32dad52ea2da151e22d9e79b96d9561893d8f20f72d833a3efd61221bdd4e613ddd3fef3e9d36beef8d34cc6ded2d0ac12d2b78fefce189fc0cdd9f9c8
  | 7, 0 => 0x308eb735306a1fcd2e9cb62d2d51bdb92d1008de2cd722012ca630a72ca26dcb2c2e18562c07dfb32b73aa482b5f4e662b192e342acd28b42a4888e8285450cb283dd1f7262edfa524bbcbf024349659242801fc23803b59235b0c072342180122b07b8222aef986220aa065213f522f212c354e20d1c98f206afde71d0bd9b11af3028519f919f219830eaa18ab0c9917d917ed17c4e74e17bcfd9f16d6ef7a1614bbcd13941bc21130180710e5719d103812150fb02c820e7dbb0a0d68bb470d0a9fc50cc2a079089344dd08930b1b08822e42083e90180617522605944d0f053c00c104958a0f0309039201ae73400151682a0122d05000fcfdf70093cade
  | 7, 1 => 0x5b66dde15aa0b1305a8e725d5a45f7895948480c57d162cf55571df15472ff415410a2e253dd7257539acc0d533f9a9f51a3950850c6227e508e6499507e30f25039929b4fd7e0d24fc50ef64f8a7d514f3bfa6b4ef1d2ea4ee9cfaa4ec8a5d24eaa13d34d622d034cabef044b57c6664b1d8fee4a819d5749592d4e48e3b8c246cbb1dc453bdfa043b258674368eb0742448c64412ef61b412064d34097f3e7407e5c774020f5e03e51f3523dc481ee3d6dee8a3d3b11083d0fbf4d3cff10213c7cb3ee3bd6bdb43b8fb4ae3b7592d33b48106f3b42634e3afe523039ef598b39a8e24b37980d6936d3393f367c16073312b031327093363127b7293114a8f4
  | 7, 2 => 0x8c062ebe8b54a5ab8b1f343288a6c137889328f587549ed985757f11847b967e83a055fe832aeabf82a78886814c560f7e9240707e417bfd7db1419e7da4e1fe7caa20837c5e3cbb7b948c4a7b7bc0b97afdd6087ae4a4077929b8e9786b184077f41a39779ea36776ae1e17763d05bb7631f954751ee19774349ffe73a9e20d731587a772d1768972aaf2ed7272a328726799d3713036ec7099ceb2702cd9806fbb84b66f4922f36cc0bcea6cb0baf66c77def66b6a8dd46b16476a693aa939663b838f659fbbe9647dbc0564138c6a632e031062fbb36862ecfa2a62c57de8628f42a76235f7ab620cf5f05fc134215f81ac735de85f745bcfeda75b944e0a
  | 7, 3 => 0xc3e03a50c3dc1636c357c13dc2887bd5c19c1e81c11280d8bfc60c5cbdf27411bcf88b7eba478b82b87262dbb8614c40b7e4a98fb58465f7b5000b69b47d44dcb474ddb6b44a0bb0b3247227b2f56c25b2895d25b280bda9ae218885ade548a6ad569b61acd24b09a863200fa71b8175a662f511a63c8972a5b10dd8a34183a0a2eabd56a28e3183a273bf4fa22aad33a0bf115ea0b63a239ebd35459e38162b9e2987239d952cbd9d511b9f9b8d29699af13b599a7a3d52998b3e85991f32b997a5e6b5967a816b959baac094ac037893a40df693a1ca41914146d58ff8c5c68f158e358e8bd9858e582f7d8e1f30568e0f634b8e01b7738d7fbf248d36f7c7
  | 7, 4 => 0xf578a7cdf53e36f2f474e2d0f42a5e13f315a581f2eedfbaf13fcd1befa7721feccbf35dea28c15be9306eb1e90e7425e7af6194e5f1db91e5b86cffe55ac7d8e4b97ddfe3ce0f26e3630c99e347c2abe30c4f85e2499bf1e2211ff3e0dfed03e086cfcbe0040b0ddfff20cbdff1c2f5defce9f2dd147859dc5f0624dc493550dbc055cddb71b87fdb3e6c64db1f9cc1db14a7f9da733c72d8d8a453d8895e7cd80a8910d7767ee9d7333782d70367f5d6db3336d6168a69d5a261cad28f9980d0bfe6c2cf61a3ebcf41a2fdcf2665bfcf1d97a7ce652effcda41de8cd24659acc342d97c9db4ee7c7dabe12c7cda8d5c732e02dc730f0eec4e216eec4a94bc9
  | 7, 5 => 0xff636637feec6830fd9acb12fc77b7d3fbaf3a8ffaa23004fa0dd59ef9c9c480f8e25a5ef87936dcf57e9960
  | 8, 0 => 0xfe062aa8f36265a2f0d71c25cdd223a0cccb0285c3e03a5090b8d5e99041d7e28bf79fb68b6345508b1f343268cbee9b66f7d17c5d899d49459f7b623012a4f720e0c8c419fc30e913fcf838
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21020020480201002148420100048852010000012102000180a2010035484201000180e20100324912010035490201000280e201000004010200054902010024490201000000000100154902010004806201000000000600000000030021406201000480a201000000e102000480e20100500c520100000000050000006102000080e201000080a201000000000400000000000000000002d521484301
  | 1 => 0x501010000084101000008110100000801010000040101000001110100000d110100000c1101000000610100000c9101000009010100000021010000091101000000e1010000051101000000a10100000c510100000121010000085101000001010100214402010021402201000480220100044102010000000007005008520100324d1201000080620100144502010010440201002140a201002140e201
  | 2 => 0x41101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1000200080
  | 6, 0 => 0x24442830e18082203c08e1a30583020c5060624388081c3010214203
  | 6, 1 => 0x474103043409c2808d9a1a08c943034b96024450d2a08a011a08413
  | 6, 2 => 0x1a0d1831a0c6a242243871a80c1f060c683060c1830e1cd870234f03
  | 6, 3 => 0x1a348a7203478d3e98c8212592252a043a42428f823e745132250583
  | 6, 4 => 0x6356261c8cd8304ac19a0ea4e86300550d1aa40953e081810298aa8
  | 6, 5 => 0x6833a14182
  | 7, 0 => 0x6eb808670b86b76c040b560d19861a3412e02c98b05e0452e040962d
  | 7, 1 => 0x209e2e22046b36005b82640d81106c1db20e0418104081ba1ab48b9
  | 7, 2 => 0x746c3826005bb766dc883021da0368186b402dc30d5e0810d600c08d
  | 7, 3 => 0x2c808362c01ae04343be043419b1ac9e9f76b41015ccc3825ad9c3c
  | 7, 4 => 0x5c6ca0704c989114097340645683021c1915cfc0b05e05a013e04083
  | 7, 5 => 0x22099347c35bae0235a110405b826e05b91144582e5d0193f222811b
  | 7, 6 => 0x60358030e19a3014c050264c88bc6ab190106ec88368f5b110244181
  | 7, 7 => 0x22dc682020d8375cf410666b812e06d069172d80b770440b96b003b7
  | 7, 8 => 0x60810d5c4561b647da326005a026e341af04d06833edc082621c8b0
  | 7, 9 => 0x60c6837c05a0122086811a35701760c181060e00102c1b3760046ba
  | 7, 10 => 0xd1a325ab8fb43e6dfb7
  | 8, 0 => 0x448812244891220488102440912244891
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 8 s ws hint
  | 2 => checkCutEntry dom_93 roots_93 7 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 4 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 5 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 6 => checkCutEntry dom_101 roots_101 5 s ws hint
  | 7 => checkCutEntry dom_53 roots_53 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_101 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 87 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 87 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_176 : ∀ i, 176 ≤ i → i < 183 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 176 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 183 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 25 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 25 → Z 8 i = true := (range_split z8_0 z8_16)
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050505050505050505050505050, 8, 12)] (by decide +kernel) (by decide +kernel) low_122

namespace S_127
def pairsG : List (Nat × Nat) := [(2, 34), (2, 66), (3, 35), (3, 67), (4, 12), (5, 13), (5, 21), (5, 37), (5, 69), (6, 14), (6, 38), (6, 70), (7, 15), (7, 23), (7, 39), (7, 71), (8, 12), (8, 24), (9, 13), (9, 25), (10, 14), (10, 26), (10, 42), (10, 74), (11, 15), (11, 27), (11, 43), (11, 75), (16, 24), (16, 80), (17, 21), (17, 25), (17, 49), (17, 81), (18, 26), (18, 50), (18, 82), (19, 23), (19, 27), (19, 51), (19, 83), (20, 21), (20, 28), (20, 84), (22, 23), (22, 30), (22, 54), (22, 86), (32, 34), (32, 96), (33, 35), (33, 37), (33, 49), (33, 97), (36, 37), (36, 38), (36, 44), (36, 100), (40, 42), (40, 44), (40, 56), (40, 104), (41, 43), (41, 45), (41, 57), (41, 105), (48, 49), (48, 50), (48, 56), (48, 112), (52, 53), (52, 54), (52, 60), (52, 116), (64, 66), (64, 80), (64, 96), (65, 67), (65, 69), (65, 81), (65, 97), (68, 69), (68, 70), (68, 76), (68, 84), (68, 100), (72, 74), (72, 76), (72, 88), (72, 104), (73, 75), (73, 77), (73, 89), (73, 105)]
def r1sG : List Nat := [2, 2, 3, 3, 4, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 8, 8, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 16, 16, 17, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 20, 20, 20, 22, 22, 22, 22, 32, 32, 33, 33, 33, 33, 36, 36, 36, 36, 40, 40, 40, 40, 41, 41, 41, 41, 48, 48, 48, 48, 52, 52, 52, 52, 64, 64, 64, 65, 65, 65, 65, 68, 68, 68, 68, 68, 72, 72, 72, 72, 73, 73, 73, 73]
def r2sG : List Nat := [34, 66, 35, 67, 12, 13, 21, 37, 69, 14, 38, 70, 15, 23, 39, 71, 12, 24, 13, 25, 14, 26, 42, 74, 15, 27, 43, 75, 24, 80, 21, 25, 49, 81, 26, 50, 82, 23, 27, 51, 83, 21, 28, 84, 23, 30, 54, 86, 34, 96, 35, 37, 49, 97, 37, 38, 44, 100, 42, 44, 56, 104, 43, 45, 57, 105, 49, 50, 56, 112, 53, 54, 60, 116, 66, 80, 96, 67, 69, 81, 97, 69, 70, 76, 84, 100, 74, 76, 88, 104, 75, 77, 89, 105]
def mpG : Nat := 0x3fffffffffffffffffffffff
def pool6G : List Nat := [80312287633986, 11021206492428, 57205039899173, 80347099302936, 57256579506737, 24220465975317, 45128450531362, 80488376655952, 80440564458848, 80295291265602, 12125012826124, 44135404214796, 39609419514658, 12142561990668, 80346830873154]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 10
  | 7 => 123
  | 8 => 481
  | 9 => 213
  | 10 => 21
  | 11 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xdf72d9b7cbb17f3874327ac2711de8cf6b62ca7a68307bec585067b5399f13be03df4c0300226b85
  | 7, 0 => 0x82ceaea882590eb1823dedb2814fee5b7fbcb6127c82cf5d79db1856753936f8752b80ae71f71637709ed6f668b977f267c502246403119b62fe599d61e126bd610b621b5c08662859870d6c57b7162b5583ed23557b0c8c54cce90d54b7ed8d54b2a620517214f54fd5ba104e5c59c44e019e92486881d946d12211462f111445445bad43af44c143291a7f422982cf3d895f5c3b4bb719396a86c038ac4dd63701c3712faa7b562bff91712a944ad329fc8ea12993173e28d86db8259649a5247a768923047a7e22f5fd97224c7c451ed80b651ea8aeca197194e0160c40da15c9321811aa7d62114270680953f6e3089a90f10443fed8015d747400f8fbde
  | 7, 1 => 0xfed3f6a6fa24ff0ef907ce63f7bdfaa8f717de21f3c8ecf9f0b8335cedab5893ec54b6c4e98c8a18e72b52a2e708b3fce4d0f1a7e3f030c5e3a17371e31bfacfe07995eddd9ab7cddbfb297ddaf7efcfda40b172d3482271d12e0585cc29780ac9f086b7c7134787c6a1136bc48c6567c0c44c18befd1bdcbecb78f9bbf626e5b963ff23b93a1794b6c6c58cb4aac20bb3a8e0ceb2b14bbfaeefa3b6aa902810aa52255da8c55ef9a6fe17a4a5b1ca66a15c31499ff6ac119ddc71289cfb0ebb973ff066972b7a28937d08e08e44d9738b72df238b6e9c97894d6a598577d46784b1f3d583aa4f5683924c04
  | 8, 0 => 0x23d50e50227452d5220288e02158cc30214febc0209c7f2b202627e31fcb2d161fca25501f84bb8b1f558d1f1eab67381e9de8ad1e84c90b1e1360471d73cd281caf01861c476a8b1c1b4f21192b9da318cd79251874ded017f36915166030cc163e723d161bbaa414880ee2146f92a914415da413b9b2991385109f1302fdba12ecfbb911d5ebdf119a690e113db02710cf47f7108cdb150e9c67ca0cf119bd0bd58bb90b6c7e5f0b4e3eea0b37ca880b03acfb0a114cba0965e720093c831008cd0866089a90f10735fb6806d96f4f06b7d9d30668cb130657b5ca05932095047956e3043661530361a3e2022ee10601fcb17901f46094012102db005e8839
  | 8, 1 => 0x46d55b3946cc60ce462fd39845f8548944f9471a44e140b044cc3fc9428bfec1423bc3a44111427940b3dcd74066996e406118d53e0f8e883da1925e3d5faff43cf05f373c766e513acd18653a655e203a2200df398475d338921627385dfb3d38087fa737be323836535f4e35bbb09b34f1c5a6347febe23479a59833b2f89e3390d60c32870d803145adbe31055c0f3079874e3059716d3008c6f2300092462fe010492e202e892dcef4e22dc00c042c5b0ae52b8a8f692b74ad202b7392d82b244c1f2adb030f2a1691352932bdad2930456f285801d82647f32326230f4f25eeeecb25305391252fc8e3252a4d5a250909c124ed5e0123daaaca23d582fe
  | 8, 2 => 0x694db2fc691dbd7668aa0c3968384aec680bba606754b4296744022a66e0a978661f9b1565f217b865b043c8651445bd64d6c91f64bde41c63dd61a661e3501c6188e3d56164ac65611719e0601c451f5fa994fa5e892c895e510e255e31c06d5d448e255d1f060f5c5c0e495c3494e75be5181f5bce9ffe5b61dd5b5a56880358db07025799cbbf56cc60e75680bd0855fb140555b14de6556ef3b3555e8ba254cf49a4545bbe7f5418458e532c56bb52d1bdce52157d895110f49150ea69ea4ff701b54fa36d4d4ebae5014e21428e4e1569d84dffff484df22edb4d9cb7bb4ca0b7e54c940c4e4b27c4eb499fd42848eba98648471d1647e19966478b3d69
  | 8, 3 => 0x8d0917748c6cb78989f1427989c8f66f88ffe9fb8861bc8f87f4a7d887ef607b87d78600875bae168657900385838c2c84d0ef0c84948c6384789ef983c599b4830a7c5982932c3a822c6a84821eebf9817ed13280c520ae80799b187fc86dd77fc0b91f7e5a9a9c7e414b7e7d8a99147d83b9e07d1637df7cd392e27cc8d8be7c9303807c50e0867c2286597c0fdb0a7c0960437ba16da97a529d457a2bcd3d79203725786b3d537850c86d778502757764485d75e64f54753210ff7489901273d806ef72efddde724fe03870b1b6f870abd6ca6ff5963e6f3e7a466d5138c16d34bf896cc4dae36c5118ad6ba8144b6b3167026a38dd1f69a61056698bc236
  | 8, 4 => 0xaf6bf86dae1965c2ade845e0ac5bd2c7ac2e1778ac0389cfaba6f863ab1b647eaa7ff31da98d9371a8ff60d7a7c1c2cca67872a1a647cd5ca5eb437ea587ebbaa48a69d4a47c9662a404fa8ba3d2751ca358dbdea272a34ea104443ca0f85397a02c1f6a9ea3d5cd9e6e78879d9dbd899d3643899d27b0e69d0706a39bf59c739b777ade9b1735ec9b0fdf0a9ae779929acaf66d9a52c1a099d79e08996bdb559944a810993c958f984105c697258909970202f396b50c15966d7f7d966906039646868295e0a3e6955c388094731ca294378855936fd01f9290bcfa92895ae692078a27902585918f337b598ea6ea358e7efafa8dc5918d8db4b1ca8d548dc1
  | 8, 5 => 0xcb30362ecaf648decaee3522cae05b08ca3f08b8c8c3d13ec8954909c8216a68c7da2baec79a654fc6c23040c69f804ec6658d8fc5d29a8fc5cac6eec5645368c4c03351c445a3e3c440312ec310fad3c21f0d59c20c71dbc1e5e734c1880675c114d3f3c0c4d288c0a0095bc00fa899bff5db5abfe54fbfbf52089fbf4fa34abf1d2429befb7c92bdefe67abdd78b4fbc515386bc2ac8dfbba1e36eba46ef30b99e7c86b98ec9afb9734153b9405e3db934e569b89a4bd5b7d46b43b79dc971b766e723b6df7e9bb66da00ab5f12616b57b861fb57a3f1fb54c75d9b47fc6f0b302b20ab2fb21edb2f43c06b2df2d80b16216b8b1070b96b0a46ceeafb7142c
  | 8, 6 => 0xeb4f3653eb177cb1eb073c67ea21c9ddea1bb46fe9a79cd5e99af991e9584c1be94c45b7e8d7e699e84e357ae813f1d7e758e456e6e1cc9ee5d3c32de5850d5ce550d445e4630e58e460961ae3eadce8e34b5d82e15e37fae0973b2be060198ee0434ee2de8e87fdddacd089dd903f2ddd749ccbdd10b51bdca13a71dc97f503dc40dd8fdbf215eddbec409fdbe7d667db7c00a4da208f12d9a0e1bbd954c818d90737aad84855ffd7590a3bd74b9fccd5d0e384d536c39ed4a27a0dd47a7699d430d68fd42cda16d42bd6f3d376998ad34c1955d295131ed2937ef2d284611fd1f19456d17a8ce9d10f450ad104cc95cebf19e7ce0f3a6ecdcde9d1cc0f5ea1
  | 8, 7 => 0xfef87e2afe0494befd7804f4fc2d9345fb99f810fa1c252ef95ac3e0f8db0afdf884a177f7b88ba1f7aedcd5f620d038f5d6baebf55aa45bf5241dcbf43ba7c2f418c873f3277159f27a10b9f228776ef1aa5169f0ec0146f0ce56a5f02bd93ef01b9c96efb8fdeeefa6ab3bef5617e6ef189e53ed1c730cec75fe69ec17f4b2ec111db4
  | 9, 0 => 0x4f3dc68f4beff0934982a83a47aa86504763d5124747e7a846a7880d460f73274129e34b3fa2db913e70b6583ceb48163bef7fd43b8d1b9e3b20111c3a74c38c38b9dc4038b59803379bce513758d8c1351f28e73380ffa7321af5982fa4cdee2ee480802b7b79682adb030f2a23fcd82a134ad9292cd5a0278082fa26c574dd254a64ef24582c84240101dd22800a9a214de5611e1770491cca14431bfa5e071a69146e19adf7131935d7e518734bb314e4c63813e03d4013b9b299126580f810cf47f70fc3b1df0f6354fd0f0eb80d0cdb76c20c773f860b66869a0ade4b3c0a7b81a90a6e173a08f35af207c4f17b074f5184069910f804d682d402e8416a
  | 9, 1 => 0x984cbd8b967b3d7a942e693392bccc0d8f7e85b78abc432d891d8b7388b2f428878f7c00873abcfc84d083778319792382bd2cd382b4986e826bd28480bf2f2980aafe2d7d71592d7b6994847b0689127b0410d479ef32f679eed83c792beeea781bbe887703944876cb20bd76a1024075ae762f745588a97433b9e773d65445725b97fd70c409cc707317f86ff842d26fe72bac6def1a866c9c95426b5c9d9f6a3978db65f316336591c777639c5e3262fb681962d1c5196184731e6065e91a5f4e23435f4381ab5ec4e5225e8c5ad65e46c38d5d220a4f5b104e755995922d58afec95582b812f570b024e5562169952f4ce40511cac5650f88b664fd86023
  | 9, 2 => 0xea993629e9bd9797e8b43060e7b46f4be7a23e5ee646e807e5439b84e46ec61de3c8df3ce2373760e052c65fdf7e4a35deea97d0ddab4eafdd2ad93bdcc9e4dedc82c0dadb9cc1d4d92f797bd90dbaecd7575791d173f76bcf7e615acedf3565ce325957cd75390ec6a6ae20c5abd254c4c3a943c1c961a3c1c7c6d9c1a17268bceb6dddbc3dabc7ba7e2584b917cd8fb8be9dd4b8a6039ab7f3667ab7683c53b6e81122b5582d9eb4c19312b2eae545af18598aac87f1acaba72f48a854886da84abd58a7325707a5b79abfa2f22a65a2b7b4c4a19e17b39fdffdca9fc89ce69f7083209f0fb9b49d5b548d9cc887c49c702a6a9a1ae87b998d22fa98a02c33
  | 9, 3 => 0xff05d0b9fe02d276fc959272fc53be82fbb7c077fb615ed6fab6bec2f886cad6f8264abbf6419bebf52ca743f4248038f3c280c9f3a2ee31f2d80fa1f2721ab8f0fa02bdf0edd1c6ec9d3dd7ec02065ceb55d4d8
  | 10, 0 => 0xf4ea3e47f1b3c92fdec9a6b6d292fa8ecd3d5fe9cbc2a3a1aa83b7faa31aba40a11191f4904481bd7be7163e5c4f4d0e586cdc5d4d8b8bdc3dd5d1c130be633513753dcd120d0f3e0ebf39420c51f0e90a79ceff
  | 11, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff00000000ffff0000ffff00000000ffffffff00000000ffffffffffffffffffffffffffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffcccccccccccccccccccc55555555555555555555555555555555
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000ffffffffffffffffaaaa5555aaaa5555aaaa5555aaaa5555ffffffff00000000ffffffff00000000aaaaaaaaaaaaaaaa55555555555555550000ffff0000ffff0000ffff0000ffffccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 2 => 0xffffffffffff0000000000000000000000005555000055555555555555555555aaaaaaaaafafafafaaaaaaaaafafafaff5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0aaaa0000aaaa0000aaaa0000aaaa000000005555000055550000555500005555ff00ff00ff00ff00ff00ff0fff00ff0fffffffffffffffff0000000000000000
  | 0, 3 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a000000000000000000000ffff0000ffffffffccccffffccccccccccccccccccccffffffffffff0000fffffffff0f0000000000000000000005555555555555555aaaaaaaaaaaaaaaa0000000000000000fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000f0f00000f0f00000
  | 0, 4 => 0xeeeecccceeeecccceeeecccceeeeccccaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0ccccccccccccccccccccccccdddddddd5555555555555555555550505555505000003333000033333333333333333333ffff0000ffff00000000000000000000aaaaaaaaaaaaafafaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaaafaf
  | 0, 5 => 0x11113333111133331111333311113333cccccccccccccccccccccccccfcfcfcffffffffffffff0f0f0f0f0f0f0f0f0f000000000000000000f0f0f0f0f0f0f0ffffffffff0f0f0f00000000000000000ffffffffaaaaaaaa0000000000000000aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffffffffffaaffaaff00ff00ff00ff00
  | 0, 6 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000aaaa0000aaaa0000ffffff00ffffff00ff00ff00ff00ff00fffffffffffffffff0f0f0f0f0f0f0f0ccccccccccccccccccccccccffffffff5555505055555050555550505555505055555555555555555555555555550000
  | 0, 7 => 0xffffffffffffff00ff00ff00ff00ff00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000ffffffffffff0000fffff0f0fffff0f00000000000000000ffffffffffffffffffff0000ffff0000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0aaaaaaaaaaaaaaaaaaaaaaaaafafafaf
  | 0, 8 => 0xffffccccffffcccceeeecccceeeeccccffffffffffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaff00ff0fff00ff0fff00ff0fff00ff0fffffaaaaffffaaaa0000000000000000000000000000ffff00000000ffffffff5555555555555050555555555555505000000f0f00000f0f0f0f0f0f0f0f0f0f
  | 0, 9 => 0xa0a0a0a0a0a0a0a0aaaaa0a0aaaaa0a0ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffff0000ffff0000ffff000000000000000000000000ffff000000000000ffffffff0000f0f00000ffff0000f0f0000055555555505050505555555550505050ffaaffaaffaaffaaff00ff00ff00ff00aaaaaaaaaaaaaaaaaaaaafafaaaaafaf
  | 0, 10 => 0xffffffffffffffffffffffffffff00000000000000000000ffff0000ffff000055555555555555555555555550505050aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ffff5555ffff55555555555555555555ffffffffffff0000f0f0f0f0f0f00000ff00ff00ff00ff0fff00ff00ff00ff0fccccccccccccccccccccccccccccffff
  | 0, 11 => 0x505050505050505aaaaaaaaaaaaaaaaffffaaaaffffaaaa0000000000000000aaaaaaaaaaaaaaaaffffffffffff0000ffffffff000000000000ffff0000f0f00000ffff0000f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffffffffaaaaffffffffffffaaaa00000f0f00000f0f00000f0f00000f0f
  | 0, 12 => 0x55550000555500005555000055550000ffffffffaaaaaaaaffffffff00000000ffff0000ffff0000ffffaaaaffffaaaa000000000000555500000000000055550000ffff0000aaaa0000ffff0000aaaafffffffffffffffffafafafafafafafaffffffffffff0000aaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 0, 13 => 0xfffffffffafafafafffffffffafafafaffff0000ffff0f0fffff0000ffff0f0f0000000000000000fffff0f0fffff0f0fffffffffffffafafffffffffffffafafffffffffffffffffffff0f0fffff0f0ffffffffaaaaaaaaffffffffaaaaaaaa0000000000000000ffffffffffff0000000000000f0f0f0f000000000f0f0f0f
  | 0, 14 => 0xffffffffaaaaaaaa0000aaaa0000aaaa0000aaaa0000aaaa555555555555000055555555555500000000ffff0000ffff0000000000000000ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffaaaaffffaaaaf0f0f0f0f0f0f0f0fffff0f0fffff0f0aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 0, 15 => 0xffffffff00000000ffffffffffff00000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000aaaa0000aaaaaaaaaaaaaaaa0000aaaaaaaaaaaa0000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5000000000000000000000f0f00000f0ff0f0f0f0f0f0fffff0f0f0f0f0f0fffffffffffffffff0f0fffffffffffff0f0
  | 1, 0 => 0xfffffafafffffafafffffafafffffafaaaaaffffaaaaffffaaaaaaaaaaaaaaaaffffffffeeeeccccffffffffeeeeccccfffffffff0f0f0f0aaaaaaaaa0a0a0a0fffffffffffff0f0fffffffff0f0f0f0fffffffffffffffffffffffffffff0f00000000000000000fffffffff0f0f0f0ffffffffffffffff0000aaaa0000aaaa
  | 1, 1 => 0xffff0000ffff0000ffff0f0fffff0f0fffffeeeeffffeeeeeeeeeeeeeeeeeeeeffffaaaaffffaaaaffff0000ffff0000ffffffffaaaa0000ffffffffaaaa0000ffffffffffffffffaaaa0000aaaa0000ffffffff00000000ffffffffaaaaaaaaf0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000f0f0f0f
  | 1, 2 => 0xfffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff000000005555ffff000000005555ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000f0f00000fafafafafafafafafafafafafafafafaffffffff0000aaaaffffffff0000aaaa
  | 1, 3 => 0x55555555555555550000000000000000fffffffffffffffffffffffff0f0f0f000000000050505050000000005050505fffffffffffffffffffffafafffffafa0000000000000000ffffaaaaffffaaaa00000000555555550000000055555555ffffffffaaaaaaaaffff0000aaaa0000ffff5555ffff5555ffff0000ffff0000
  | 1, 4 => 0xffff0000aaaa0000ffff0000aaaa0000ffffffffffffffff0000000055555555aaaaaaaaaaaaaaaaafafafafafafafaf0000000000000000000000000f0f0f0f00000000000000005555ffff5555ffffffffffffffffffff5555000055550000ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5
  | 1, 5 => 0xffff0000ffff5555ffff0000ffff555555555555555555555555555500000000fffffffffffffffffffffffffafafafaffffffffffffffffffffffffffffaaaa55555555555555555555000055550000ffffffffffffffffffffffffaaaa00000000000000000000000000000000ffffffffffff55550000ffffffff55550000
  | 1, 6 => 0xfffffcfcfffffcfcfcfcfcfcfcfcfcfcffffffffffffffff000000000000ffff0000000000000f0f0000000000000f0fffffffff00000000ffffffff0000ffffffffffffffffaaaaffffffffaaaaaaaaffffffff55555555ffffffff00000000ffffffff0000ffffffffffff00000000fffffffff0f0f0f0ffff0000f0f00000
  | 1, 7 => 0x5555555500000000000000000000555500005555ffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffffffffffffaaaaffffffffffff0000ffff0000ffff0000ffff5555ffff5555ffffffff00000000ffffffff55555555ffffffffffffffffeeeecccceeeecccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xc0309080f0760302090d061060c0302090007605030201080a605040301080f60e0c0302090d6040302090b0660c0302090b0a603020908070660504030201006
  | 7, 0, 0 => 0xc040308230f107000c030209001e227000c040302092110700040302092006107000e0c0302091f0a7000c030209081e177000403021d00061071c05040302090810800040302091b061a7000e0c190318090870005040302090017700040302091606107000c0403020915107000e0c0403140900700030209131206107000c0411020908107
  | 7, 0, 1 => 0xe0c040302082f7000c0403020100107000c0403022e08107000c032d09080a107000e040302091f067000c040302090b1b7000c040309082c2b7000c040302091b2a700000c0302090807600040302092906107000c042802090010700040314090806107000e0403022708067000e0c04030209267000c0403022508107000c0403020924107
  | 7, 0, 2 => 0xe0c0309000f0a7000c040333093e2b7000c040302093d1073c050403020926108000c3a03020900177000c040309082c3b7003a0309080f06227000e0c04030209397000c0403020938107000403370900061070036030209350610700043409080f06107000c04033309002b7000c0403023200107000e0c04030209317000c0403020930107
  | 7, 0, 3 => 0x30209450a061a7000302091f0a061070005030209080a177000e0c04440209087000e040309000f0670005040309080f177000c040302091b4370004030209004210700190318090806107000e0c04030209157000c0403020941107000c3f0209080a1070004031409000610700040309084006107000c043f09080f107000e0c190403093e7
  | 7, 0, 4 => 0xc030209450a2a7000e0c194b0309087000c040309450f2a7000e0c03020913127000c280209080a107000c042809080f107000e0c040302094a700490209080a06107000c0309080f1e22700000c040302090b6000c0403020948107000c030209460a107000e030209000a0670004031d080f06107000e0c04030247087000c040309460f107
  | 7, 0, 5 => 0x309000f0a06107000c3a0309080f177000c033309080a2b7000e0c04030209207000403094e0f06107000c030232080a107000c0403020023107000c030209150a107000c030201080a107000c040332080f10700030209081e06227000c040301080f107004d030209084c1070004030209310610700040302082f06107000e3603020913067
  | 7, 0, 6 => 0xc190352090810700044402090806107000c03020908071e7000c04510209081070004340209000610700040309080f42107000c3a03020908077000c0302094a0a107003c0504030201087000c0403025008107003c0c3a3f0209087000c04032d0900107000e0c04030209297000e0c040302094f7000e0c04031409087000e0c0302093e0a7
  | 7, 0, 7 => 0xc0302090d106000c04030209450b7000c0403020955107000c043f020900107000c0302091b0a1a7000e0c04030209547000e0309080f0a06700040302095306107000e0c36030209357003a030209000622700040302470806107
  | 8, 0, 0 => 0xe04030209450806800000c040302091510700590c040309080f10800050c0403020926108000e0c040309080f0a8000c0403020900102b8000c19033309080a108000e040309080f0610800040302090858061080004030209082c06108003c0c0403020939108003c051903020908108000e36040302090806800570c040302090010800050c0309080f0a108000e045603020908068
  | 8, 0, 1 => 0x4036202090806108000c0403020908611080004030209086006108000c04030209085f108000c04030209081e108000e0c5e04030209088000403021809080610800590c030209080a1080004030209085d0610800005c040309080f107000e030209080a0610800000c0403023208107000c3a030209084c108000c030209080a5b108000c3a0403020929108000e5a0c030209080a8
  | 8, 0, 2 => 0xc3a03020900227000e0c3a040309080f80000030209000a06107000c040302090864108000403330209000610800000e0c040302093e700000c04440209081070000040309000f0610700000c043402090010700590c0403020945108003a040302090006108000c040302093e102b80000040337090806107000c04030209081b1080000040302094e06107000c030209080a63108
  | 8, 0, 3 => 0x6c0c0403020908108000e3c0c04030209008000e0c3a030209080a8006a0c0403370908108000e0c6b04030209088006a0c040302094e108000e0c0403022708108003c0c04030209451a8000e690c04030209088000c040333090868108003c0c040302091f108000e0c0403020908358000e0c0403020908678003c0c040302010810800660c030209080a108000e0c6504030209088
  | 8, 0, 4 => 0xe04030209080a068000c720403020908108000e0c7104030209088006a0c030209000a108000c030945080f0a108000e0c030209080a1e8000e0c03330209080a8003c0c190302091f108000c040302097008108005a0c0403090858108006f0c030209080a108000c6e04030209081080019040333090806108005a0c040309082c10800000e0c0309080f0a7000e0c6d04030209088
  | 8, 0, 5 => 0xc6b3a03020908228000c040379020908108000c36030209450a108000c3a0403020954108003c0c0449020908108003c0c3a0302090817800780c040302090010800730c040309080f10800770c0403020908108000e570c0403020908800000c040302094a1070004030209087606108000c040302090875108000c36040309450f108000c04030209001074800730c04030209451a8
  | 8, 0, 6 => 0x6a5c040302090810800000c0403020916107000e0c044b03020908800050c0403022708108000c04030209087d108005a0c0403330900108003c05040302090010800590c040302097c1080000040302090842107000c723603020913108006a0c040302091b10800730c030209080a108000c04037b02090810800000c0302091312107000c04030209087a108000e0c040302091f108
  | 8, 0, 7 => 0xc0403020945121080036030209080a06108000c030209080a80108003c0c030209081e108000e040333020908068000c0309080f0a10748000e7f0c0403020908800000e040309080f067000c0403330908581080036040309080f06108000e3a0403020908068000c0403020900102a800570c3a0302090822800780c040302093e1080000360302091306107000c030209080a7e108
  | 8, 0, 8 => 0x36040302094506108000e6a0c040309080f800850c0403022708108000c040302090884108000c19030209084c108000c04030209001e10800050c040302091f1080003020945080a0610800830c040337090810800000c0403021d0010700820c0403020908108000e810c0403020908800000c040302091b1a700000e030209080a0670004030945080f06108005a0c040333093e108
  | 8, 0, 9 => 0xe0c36040302095d80019040302090006108000c040302090888108000e0c030209085d0a80087040302090806108000c3a040302093e10800000c0403020920107000e6a0c030209080a8000c040302090010178000c72040302096010800040309080f0610228000c190333180908108000c03020986080a108000c040302090068108000e050c04030209008000c04030209001b108
  | 8, 0, 10 => 0x3c0c040309000f108000e8a0c04030209088000c3a0309080f0a108000c040302093e68108000c03890209080a108000e6a0c04030209458000c190403090868108000e0c04030209087c800000c0302093e0a10700000e0c040302270870004030209081206108000e780c04030209088000c04030209085b108000e0c0403020900678000c6b040302091f108000e0c19040302091f8
  | 8, 0, 11 => 0x30209080a061074800830c0403020908108000e3c0c5603020908800835c0403020908108000c720403020900108005c0c0403020900108003c0c030209000a108005a0c0434020908108000c6b030209080a108000e8c0c04030209088000e5a0c04033309088000e0c19030209080a8000c040302090863108000e3c050403020908800730c04030209082a8000e0c04030209088b8
  | 8, 0, 12 => 0xe0c03910209080a800570c030209080a108000e0c3604030209008000e0c045603020900800000e0c040302091f7000e0c03020908000a800900c030209080a108005a0c3a0302090822800570c040309080f108003c0c0302090858108000c8f040302090810800590c3603020913108000c0403028e1d0810800040309080f0a06108008d040302090806108000c040302090075108
  | 8, 0, 13 => 0xc040302099408108000c030209080a9310800050c04030209088b8008c05040302090810800000c0403020823107000e0c030209000a10800780c0403020939108000e0c04030209081e8000e0c0403020945008000e0c030209080a768005a0c1904030900108050c049203020908109000c030209080a102b8000e0c040309000f108000e04030209085d068000c04030209002c108
  | 8, 0, 14 => 0xe0c04030209089a8000c0499030209081080004030209083506108000403020908670610800000c043409080f107000c19040309082c108000c040302520908108003a040309080f06108000c980403020900108000c040302090097108000e0c040302090868800780c4b03020908108000c040396020908108000e0c04030209081b8003c0c3a03020900108000c040302090895108
  | 8, 0, 15 => 0x9e0c0403020900108000c3a030209081e228000c04030209089d1080003330209080a06108000c040302474508108050c040302180908109000c9c040302090810800000c3a0309080f227000e0c9b0403020908800000309080f0a06107005a0c190403093e108003a030209080a06108006b04030209080610800000c0403370900107000c04030209004c108000e190403020908068
  | 8, 1, 0 => 0x780c040302091f10800050c030209000a108000c190403330900108006a0c0309080f0a108000e0c7204030209088000e3c0c030209080a8000c0403a0020908108000e040391020908068003c04030209089710800050c040309000f108000c04030209087e108000e04030209080006800030209080a06101a8000c030209080a109f8000e3c0c040309080f8003c0c1903330908108
  | 8, 1, 1 => 0xe0c04030209000a8000c0403020908a4108009e0c040302093e10800000c0403140900107000c0403020908a3108000e040302090006108000c0403020900a2108000c720302090835108009e0c1904030908108000e770c04030209088000e5a0c0403020900800000c04030908401070004560302090806108000c040309080f10748005a0c040302091510800a10c0403020908108
  | 8, 1, 2 => 0xa80c0403020900108000e5a0c1904030908800590ca703020908108003c05040309080f108006a0c030209450a108003c0c040302095410800780c030209080a108000e0c040302090858800005c0403020900107005a0c04033309082b8000c0403020908a6108006a0c040309450f108005a0c0403021d08108000e0c3603020913108000c04030209a50810800590c0403020900108
  | 8, 1, 3 => 0xe0c0403620209088000e0c0403020908608000c3a040302091f10800003a0302090806227009e0c0403020926108003c0c04032d0908108000c040309080f102a8000e0c0403021809088005a0c033309080a108003c05030209080a108000e3c0c3a030209088000c0403020908a9108000c723a03020908228000e5a0c040302093e80000043402090806107005a0c6b04030908108
  | 8, 1, 4 => 0x50c3603020913108000c6b040302092910800690c040302090810800000c030209450a1a700000c0302091f0a10700570c0403020908178000e0c04033302090080004033702090806108006a0c0434020908108000c0403020908ab108000c6b030218090810800000e0c040309000f7000c030209080a102a8000e0c3a04030209008000e0c04030209084c800aa0c0403020908108
  | 8, 1, 5 => 0x3c053a03020908108000c030209080a1e108000c03020945000a1080019040302091f06108000e050c040309080f8000c040309081b0f108005a0c040302094a108000e0c04030209001b8000c04030209156810800ac0c0403020908108006a0c3a03020908228000c040309080f1e108000e9e0c0403020908800000e0c030209000a700000c04031d080f107000c04030209451b1a8
  | 8, 1, 6 => 0x730c0403020900108000caf0403020908108000c36040302091b108000c030209080a68108000c040309080f9a108000e050c030209080a8000c030209081b0a108000e0c1904033309088000c0403020900ae108003c6604030209081080000040302270806107000c040309080f10178000c040302091508108003c0c190302090010800ad0c04030209081080004030209006706108
  | 8, 1, 7 => 0xb10c030209080a108000c030209000a109f8000e6a0c040302095d800040302094e0806108000e0c0403020908768006a0c04280209081080019030209080a06108000e590c04030209088000c030209080a9a108000c04b003020908108000504030209084c10800000c490209080a107000c030209450a76108005a0c194b030908108000c030209080a101780004030209088b06108
  | 8, 1, 8 => 0xc0403020908b61080000040302091f06107000c0403020908b51080003020908000a06108000c72040309080f108005c0c040309080f108003c0c043f020908108003c0c0309080f0a108003c0c8d03020908108006a0c04030209452a800050c0403020954108000c04030209459a108000c7204030209451a800b40c040302090810800b30c040302094e10800b20c0403020900108
  | 8, 1, 9 => 0x403021d0806107000e0c04560309080f800030209080a760610800000c040302082f107000e0c040302093e10800000e0c36030209137000c030209000a10748000e040302090813068000c72030209080a108000c0403b7021d081080003910209080a0610800000e04030209000670036040302090006108005a0c040337090810800000403020945061a7005a0c040302094e108
  | 8, 1, 10 => 0x44902090806107000e6a0c04030209008000e0c04030945080f8000cba0403020908108000e0c36030209080a800b90c04030209081080004030209081b06108000e6f0c0403020908800810c0403020908108005a0c190403091f1080004030209081e06108000e0c36040309080f800000c0403020931107005a0c030209000a1080004030209450006108000c040302b82708108
  | 8, 1, 11 => 0x570c0403020954108005a0c0302093e0a10800b30c040302090810800b35c0403020908108000e0c03020945080a800040302090006109f8000c040309080f97108006a0c0403021d08108005a0c190309080a1080004030209000610228000c030209080a7d108003c0c3a0309080f1083c9e050403020908109000e0c0309080f0a10800000c030209081e227000c030209082c0a108
  | 8, 1, 12 => 0x3c0c0403020946108000e0c8704030209088009e0c04030209082b8000c360302094535108000e730c04030209088005a5c0403020908108000c0403020900ab108000c3a040309000f108000c040309080f4c10800bb0c0403020908108000c030209080a9710800000c0403094e0f107003c0c6b03020908108000e0c3604030209458003c050403020908178000e3c0c19030209088
  | 8, 1, 13 => 0x9e0c030209080a10800780c0403330908108000c0403020908be108000c19040333091f108000c03330209000a108000c0403020908bd108000e0c040302090812800000c190403093e107007204030209080610800000c0309000f0a107000c040302bc0908108000c3a030209000a108000e0c04a7030209088000c6b0403020900108000c03620209080a108000e0c1904030209008
  | 8, 1, 14 => 0x4030209000a06108
  | 9, 0, 0 => 0xc04030209081e108000c04030209450010800000c0403021d08107000c030209080a761083c0c04030209087c109000e0c040302090813857050c0403020908109783c0c0403020908109000c03910209080a10800000e0c04030209007000c36040302090010800000c04030209451a700000c040302091f107000c03020908000a1086f5a0c04030209081090c3a040391020908109
  | 9, 0, 1 => 0x4030209080006108003c0c040309080f1080c040302094508351093c0c3a04030209081090e0c04030209080a1090e5a0c0403020908109000c0403020900109f8000c0403020900102280019040302090806108000c04030209089a108050c04030209450810900000c0449020908107000c040302090868108000e050c04030209088000c04030209081b108050c360403020908109
  | 9, 0, 2 => 0x596a0c0403020908109000e0c040309080f108000c040302090858108000c04030209082c108000e0c3604030209088000e0c0456030209088000c04030209000a1083c0c040302090810179005a0c04030209001083c0c0403020908101a9000c720403020908108005c0c0403020908108003c0c030209080a10800040391020908061086a0c1904030209081093c0c040333020908109
  | 9, 0, 3 => 0xc030209000a107000c04033302090010800000c040309000f107000c3a040302090010800000c0403370908107000c04030209084c10800000c040302094e107000c040362020908108000c040302090897108003c0c3a03020908108000e0c030209080a108005a0c040302093e108000e0c0403020945088050c04030209080a109005a0c19040309081080c36040302094508109
  | 9, 0, 4 => 0x3c0c04030209084c1095a0c044b0302090810900590c04030209081080c6b3a0403020908109000e0c04030209080a8000e040302090806108000e5a0c040302090885a0c36040302090810900050c030209080a108000c1904033309081085a0c0403020908102b9050c04033302090810900050c040309080f108050c3a04030209081096f6a0c0403020908109009e0c0403020908108
  | 9, 0, 5 => 0xc363a040302090810900000c36030209131073c0c040302090800109000403020908130610800660c040302090810800000403020900061075a0c040302090810229570c3a04030209081090e6a0c04030209081096a0c04a7030209081093c0c1904030209081090c0403020945080a10900005c04030209081070c6b040333020908109736a0c04030209081095a0c040302094508109
  | 9, 0, 6 => 0x785a0c04030209081090c0403330209450810900000e0c030209080a7006a0c0403020900108000c04030945080f1080e0c190403020908109000c36030209080a1080c3a040302094508109000e0c0403330209088006f0c0403020908108593c0c04030209081090c3604033302090810900000e0c040309080f73c0c040391020908109000c36040309080f108000e0c3a04030209088
  | 9, 0, 7 => 0x5a0c3a04030209081099e050c0403020908109050c1904030209081090c72360403020908109000c040302090812108000c190403020900108000c8704030209081080e0c04039102090810900730c0403020908108000c040309080f102280e0c040302090800109000c3604030209451085a0c04030209080a109003c0c19030209081080c0403020945081b109000c03020945080a108
  | 9, 0, 8 => 0xe3c0c0403020908109000e6a0c040302090886a0c360403020908109050c0403910209081095a0c0403020908681090c6b190403020908109005a0c030209080a1080c0403330209080a1090004030209450806108050c040302090800109000c040309080f0a108000c8d0403020908108000c030209080a1074800000e04030209080670c720403020945081090036040302090806108
  | 9, 0, 9 => 0xc03330209080a1080c1904030209450810900000c0309080f0a107003c0c04030209001086a0c040302090810229000c3a030209080a108000c6b04030209081080c3a04030209081e109000e0c19040302090880c3a0403330209081090c04036202094508109000c3a040309080f10800000c040302093e1076a0c0403020945081090004030209080610228000e0c04030209085d8
  | 9, 0, 10 => 0x780c19040302090810900040333020908061080000040309080f0610700000c0434020908107003a0403020908061080c723a04030209081090e0c0403020908131096a0c04030209080a10973050c0403020908109000e0c0403020900108590c360403020908109000e0c040391020908800570c0403020908108000e0c04030209080080004030209080a06108000c030209080a101a8
  | 9, 0, 11 => 0x3c0c040302094508109050c0403020908131096a0c04033302090810900050c0403020900108000c040337020908108006a0c040309080f108000e3c0c040302090886a0c3a04030209081093c0c3604030209081090c0403330209082c10900040302090806101a800000c3a030209082270000030209080a061079e5a0c04030209081096a0c0403020908102a9573c0c0403020908109
  | 9, 0, 12 => 0x3c0504030209081089e0c040333020908109000c04030209088b1080e0c360403020908109730c040302094508109006a0c04030209451080c193a040302090810900000c04030227081076a0c04030209089a10900780c0403020908108000c040302090067108000c19040302091f1080c040362330209081090c04033302180908109006a0c030209080a1080c3a040302090860109
  | 9, 0, 13 => 0xc3a040302090800109000c040302094e08108008c0c0403020908108005a0c0403330908108000c19030209080a108
  | 10, 0, 0 => 0xc360403020908108050c04030209081080c040302090813108000c04030209001070e0c04030209081083c0c04030209081080c0403910209081080c0403020908001080c1904030209081086a0c0403020908108000403020908061070c0403020908101a8000c030209080a1070c040333020908108000c040309080f1070c3a0403020908108
  | 10, 0, 1 => 0xc04030209080a1085a0c04030209081080c0403020908102280c040302094508108000e0c04030209087
  | 11, 0, 0 => 0xc0403020908107
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 52
  | 7 => 68
  | 8 => 76
  | 9 => 76
  | 10 => 68
  | 11 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffc00003fffffffffffc000000fffffffffffffffffffffffc00000000000000003fc0000fffff0000000ff00000ff00000003ffc000003e03c003c0fe000000fff0000000000003c7f03fc3f83c3fe1ffc3fc3fe1c30f30e13
  | 0, 1 => 0xff07f0fff0fc07fffffc003c00003ffffffffffffffffff0ff87000ff0c078f03cc384c00003ffffff000000000000f0078ff0ff0ff870c3cc384fffffc03ffff00000fffffff000000000003c7f03fc3f83fc01e003c03c01e3cf0cf1ec
  | 0, 2 => 0x3fe1ffc3fc3fe1c30f30e13ff07f00f00f007ffffffc7bc03e03fc03c0fe1c3000fff0000000000000078f000000003fe1c003fc3000000f30e13ff00000ff0fc00003ffc003fffffc000000000000000000
  | 0, 3 => 0x78f0003c7800000003ffff00000fffffff000000000003c7f03fc3f83c00003fffffffe000000000000000ff0ff0ff870c3cc384fc01e000000000000000000000f80ff00f03ffffc003ffc000003c00000fe0000000000
  | 0, 4 => 0x3c7ff3fc3f83fc01e003c03c00000000f1e0000000000003fff0ffcff87c3fe1ffc03c0fe1c30000e10fffffffffffc380fc03c07c000000000000000000000000ff07f00f00f0078f3fffc7bffc1fc03fc3f01e3cffff1ef
  | 0, 5 => 0xfffffffffffc3800c03c07c000000000000f1fffffffe0f00f80f000f03f8000003ffc0000003ffc3f01ffffff000f00f800000000000000000003c01e0000000000000000000f00780000000078f0003c783fc1e003fc0000000fff0000
  | 0, 6 => 0xf80f000f03f8000003ffc3c01e3ffc03cffffff0cf1ec000000000000078f00000003fc00003fc0000000fff0000ffffff000f03f8000003ffc000000000000ffffffffffff00f80ff00f03f870c00038403fe1ffc3fc3fe1c30000000
  | 0, 7 => 0xff00000ff00000003ffc00000000003c03c00000000f1e0f007800f00f0078f3ffffffc00003fffffffffff000000000f800000000000000000003ffffffc0000fffff00000000000000f00f0078f0003c783c01e003c03c01fffffff1ef
  | 0, 8 => 0x3c7ff3fc3f83fc01e003c03c01e3cf0cf1ecfffff00f00f0078f3c33c7b3fc1fc03fc3f00000fff000ff00780000000000000000003ffffc000000ffffffffffff00f80ff0ff0ff870c0003843fc1fc3ffc3f01ffffff000f
  | 0, 9 => 0x78f0003c783c01e003c03c01e3cf0cf1ec00000ff00000000000000003ffffc00000000000fffffff00000ff00003f8000000000003e03fc3fc3fe0000000e10ff07800ff00000003ffc0003c01e003fc3f01e3cffff1ef
  | 0, 10 => 0xffffffffffffffffc000000000003fc0000fffff00000000ff87ff0ff0ff80000003843c01e003c03c01e3c00000000ff87ff0ff0ff870c3cc384c00003c003c0fe0000000000ff07f00ff00000003ffc003c00000000000f1fc0fffffff
  | 0, 11 => 0xf0f00c0070c3cc000fc01e3ffc03cffffff0cf1ec0000000f00f0078f3c33c7b000003ffffff00000000000000f8000ffffc00000003ffc003e03fffffffe000000fff0f0078ffffffffffffc33c7b3fc1fc03fc3f00000fff000f
  | 0, 12 => 0xff00003f870c0000003c01e3ffffff00000000000000000fff00f3fffffc33c7b03fe1c000000000000f30e13f007800ffffc00003c33c7b3fffffc3c3fcffe3cf0cfffc0000000f00f0078f00000003c01e000000001e3c0000000
  | 0, 13 => 0xf0ff8fffffffff8f3c33fff3fc1fffc0000ffffffff000f00000ff00f03ffffc003ffc3c3fe3ffffffffffff0cfffcfffffff00f03ffffc003ffc3c01e3ffffff01e3cf0cf1ec00000fffffffffffc0000003fc1fc00000001ffffff000f
  | 0, 14 => 0xffffffc078f3c33c7b3c01e003c03c00000f0cf1ec00000ff0ff0ff870c0000003ffffc000000000000000000fffffffffffc078f3c33c7b3fffffffc03cffffff0cf1ec00f80ff00f03ffffc003ffc3c01e003ffff01e3cfffffff
  | 0, 15 => 0xfffffffffffc0000003ffffc0003c000000000fff0fffff00f00f000003c33c7b00000003c03c01e3c000000000f80ff0ff0ff870c3cfffcc0000003fc3f00000fff000fffffff000f03f8003ffffffc03e03fffffffffff000fff0
  | 1, 0 => 0xf0ff8fff0ff3fffffc33fff3ffffc03c03c01e3cf0cf1ec00000fffffffc7ff3fc3f83c03e0003c03c00000000f1e000f80ffffffff8000003ffc3ffffffffffffffff000fff000000ffffffff8000003ffc3ffffc03c03c00000f0cf1ec
  | 1, 1 => 0xffff0fffffffffc003fc01e003c03cf1ffcffcffeff0078ff00003ffffc000000000003ffffff01e3c0000000fffff0000000078f0000000000003ffffff01e3cf0cf1ecffffff000f03f8000003ffc3ffffc00000001ffffff000f
  | 1, 2 => 0x3fffffffffffc03e03c3fffffe000ffffffffffff0000003f870ffffffffffffc03c03c01e3cffffffffffff00ffffc00000000000000003fc0000fe0000000000f0ff8f0f0ff3ff8f3c33fff3c01e3ffffff00000f0cf1ec
  | 1, 3 => 0xff870000000000000000003ffffffffffffe000000fff00f00700000000070c3cc000ffffffffc3fcffffff0cfffc00000fff00f3fffffc33c7b03fe1c000000fe1c30f30e13f0078ff00000078f000000003fe1ffc0000fffff0000000
  | 1, 4 => 0xff00000078f00000003ffffc000000fe1c30f30e13f00780fff0fc07ffffffc7bc0000000000001ffffff000f00000ffffffff870ffffffffffffffc0000fe1c3000000000000ffffffc07fffffc003c3fe1fc003c0fe1c30f3fff3
  | 1, 5 => 0xff87ff00003ffffc3cc384c3fe1ffc3fc3000000000000ffffffffffffff8f3c33fff3fffffffffffffffff0cf1ec0ff87ff00003f870c0000003fffffffffff01e3c000000000000000000000003ffffffc00003fffffffe1c30000000
  | 1, 6 => 0xf80f000f03fff03fc3ffffffffc00000000000fffffffff07f000000000003ffc003c00003ffffff00000ffffffff0078ffffffc078f3c33c7b03fe1fffffff000000000000fffffffffffc00000000000003e03fc0000fe0000000000
  | 1, 7 => 0xfe1c30f30e1300000000ff0c000003cc384fc01e3c003c000000000f1e0f0078fffffffffffc000000000003fc3fc3fffff0f30e1300000ffffffff870c3cc384fffffc000000f1ffcff0fe0f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x444228833736244895555ad5ddeec000000bf76fbbfbb7affffffffffff266cb303363d1108bfd1010fffff22a2040ff20044ff40091127ffc48c08be43c08bc8fe204115fff0ddd6faa99a9fe7f8bfc3f83c3fc1fb83f83ec1c30f30e13
  | 0, 1 => 0xdd06f0fdd0dc077efba8003c00001dddddd76edd77f76f54bb25114be4c4f8f0b64b94e22113ffffff408904404485f00f86687685943861ce1c66eef7402efef00000dd5dfbf111092211217c7f03fc3f83fc03e047c07c13e3cf0cf1ec
  | 0, 2 => 0xccc66888888a2448800000002ec15983f83640c10f30e13f50fb11f01f04fdffebbc7b89be4bf89bc8fe3c7137fff04002011400404f8f082081002ec14002f83000000d10e13ff20044ff41491127ffc48d7ffffe22222289122880890a
  | 0, 3 => 0x600b011601604f8f0c33c7800000000cdcd0000055556b55552baa11217e7f8bfc3f83f3319bffffffffbb644064c5000006607605903041cc1847c03e002002001020800810866fb2ff66f63ffffccffffc11108be00000ff3260002040
  | 0, 4 => 0x511293351257cfff3fe3f93fc03e047c07c13a34d04f1ec111092211217d7f07fcff87c3fc1fb83b82ec1c30b30e12aaad455eede81807403c07c11108a200000891220000000f10f911f01f04f8f3e33c7bbe43f447e47f13e3cfccf1ef
  | 0, 5 => 0xaeed6ccaeda83000c01c06c044424884485f1fc9ffafe0feeff6f8aafabfcc98457ffc0000001d541500cd966a0005aafd4888888a200000022403e23f2222222010208008108f00f811e01e04f8f2c33c7a3febf333ff2225469fff9338
  | 0, 6 => 0x66fb2f822f23fcc98457ffc3d13ebffd07cffffff2ef1ec4442299400426fcf88208103fd88b33fd00ad56bfff1230ffffff8aafabfcc9a657ffe844424884485f7fcdffffe7f06f02ee06e03b070c0cc38403fc1fb83f83ec1c30e20c03
  | 0, 7 => 0xffe66ccffc8ab55afffc48c28034047c07c12a14504f1e4f00f811f01f04f8f3c77cff33319bfffffffffff66a64c566fb28800802244880022403fffffff3232fffffaaaa94ae00f011f01f04f8f1c33c793c03e047c07c13e7df2ef1ec
  | 0, 8 => 0x5552bbb51257efffbfe3f93ff33fa67e27e9bf3ef0cf1ecfffff99f89fa6fcfbe33e7bbfc93513fd2724449fff123ff44fa88800822448a0020420cce640000003664dbbfbb7a0ef06ee0fe0fb070c1cc3846641341f743700cd9eea000f
  | 0, 9 => 0x2009011601604b870c33c783d13ea67c07c9bf3ef0cf1ec44422ff44043266c80000000cce64000000000009959b3a00400ff44043faa5000081002bc13b83f83ec0800510e11ff2f844ff480951a7ffe4ce3c03e047c47d13e3cf4cf1ed
  | 0, 10 => 0xfffffffffffffffffbabb73c00001dd101076edd22a20400ff07ee0fe0fb0608344384fc03e047c07c13e3ce08e1cc4ff27ee0fe0fb478c3cc384f3319be2abeaff32600064c0ff20944ff40091127ffc48e844424884485f1fc0ff5fe3f
  | 0, 11 => 0x605004003041880007c03e1dfd07c77efdf2ef1ec0000011701704b871c31c3933319bffffffc99b24404485aabd400bbfbc000015577ed6abf53fffffffea94555fff5fccfeffffffffffffdbbd7b66413402642700000cc0000f
  | 0, 12 => 0x4402ee04003b070c0880003e23f3ffffff418b0c40c58d44422ff74173ffffdcb9c3900cc04000000000000910a12b88dc00bbfbc0000351356b7fffffe7ebfefff3ef9dfffeccc6699f89fa6fcf98218313c03e047003013e3ca08a148
  | 0, 13 => 0xfaffcfffffffffaf3d77fff5550affd1010fffffaaa204a000007766761dbb74cfddbc3fbffbffffffffffff7ffffdfffffffeefebffffeeffffebe23f3ffffff53ebcf4cf5ed000007777775dbb759a99315540ac0000000156baaa000a
  | 0, 14 => 0x77777754ba71d31d396c036002c06c00000d04d1ac0cc06ee0fe0fb070c1881006eef7402222200000880890affffffffffff6fefbf33f7bfffffffff27effffffaef9ee22f90f766f63fbb74cffffc3c03e047cdfd13e3cf5df7fd
  | 0, 15 => 0x88844ffffffddbb759a99316eef7402abea00000995dfbabbbdd00b89b80000361366bb0018047c07c13e3c60860c422f90f627f27f8b145dfffc40000000440500000440000533f99f022f23f8812657ffebbbfdbfffffffffff77ffff5
  | 1, 0 => 0xf6ffafff6ff3fffffcfffff3eeff447e27e13e3cf8cf9eed996dfffffffcfff3fe3fb3eabf5267e27e9aa14504f9e4eeff6ffffffffeed9557ffd7fffffffffffffffffffffff000007777775daa51555dbd7ffffe22e26e89122d84d9ae
  | 1, 1 => 0x44422ff55057ffffd9a88117d57eeefc4fdfbffeffcffeff44faffc40c3ffffe8aa852322193ffffff53ebc64864c5fffff99c88ca6fcfaa22a52a22113ffffff52e9c74c74e5bbfddf0aafabf8812657ffebffffe2222228956baaa890a
  | 1, 2 => 0xd9934cfcc9c08be43c0cfcdfe204555fff53779b0000002b050e6de6cebccfe447c07c13e3cf9dfbfebbbdd00bbfbc00003303363d1108bfd1010ffbb60002040f2ff8f1f2ff3ff8f3c77fff2e2373ffffff40890d44d5ad
  | 1, 3 => 0xff07880880a20408200200bfffffffffffffbb6dd5ffff0500300000000050c288000bffffffffbfeffffffbffffe000007774171dbb75cb9c3901dc0c000000ac1430b30a12f88fcffcc8c94faf282285213fc9ffd3212fffff2aa2842
  | 1, 4 => 0x40020ff440414faf08208103ffffe222222ad1638b38b1af00f817f51f44fbf7dbbc7b4000000000000044922a0000000006637735903055dd5ad7fffffba3222ed1e38a2890a88844ffffffd033659a912149fe4fc08bc8fe3471b7fff2
  | 1, 5 => 0x47723ff44043ffffcaeca9483fc1fb83f83c81820c00c03ffffffffffffffefbf77fffffffffffffffffffffeefdef0ff07ee0c80bb070c288200bfffffffffffdbfbeec8edcf0000000000000000045448c23311bffffffec9d34624485
  | 1, 6 => 0x77fbbfa33f37fff9bfd7ffffffffe222222891229959b3a11009000000000002200002a22113ffffff4089055556b5fccfefffffff6fefbd33d7b63fd1fffffffc89924c04c87bbbddffffffd02243303363eabf53ff3232fea94000a940
  | 1, 7 => 0x240410330210000000003604000001441847e23f3e2abea53224904f5e8fccfeffffffffffff9ab97351108bfd1d91fffff27b265188844ffffffd923451cd1a57ffffeef66b7fbffeff8ff4f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 94 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 94 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 191 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 191 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 191 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 191 then wireAt i else 0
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
  | 6 => 12
  | 7 => 645
  | 8 => 3150
  | 9 => 1211
  | 10 => 37
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf5d78a13e6c9c847df09c94fdb2a99eea7450cec9aa0f1cd8a98ad9d86b97e3c866bb3c6526ae0d24e8bb17133e3f569
  | 7, 0 => 0x194c26c3191ced1019188db818734bb316f5e146169a74ff16573b19160970a3156c3f1515639fe01456e90014415da41436f387141dad4a13f2a12d13a304de1385109f128362b71143ff4911279cb410f9275f10cd094f10be62fc104fd1a11009f9b00f6354fd0f47c8c40f3cd1a60efb85ab0e3a65150d5a44730c3136010b6c7e5f0b6b556f0b4b3aaa0b21289f0a9888ef0a6e173a09a2d9e50988a4b0098810420912704b08bac938085206a007c4f17b07a4c16a077dea8b074f5184073e5b98067617ac0609d74505b5a46b05a8e0e10591e8dd05901c55053340ea0529d59004e01c7b03d0379f039b284e0296e84b00820e4f0031fbf500147546
  | 7, 1 => 0x343cf65733a943f23371dad5332bd02932dd7df932c0c0fe32a2159e322ec47a310b86f73042c8c32ffc05942fd7c7bb2fab05cd2f95ad722f7ec0932dee259d2dcef4e22db7793e2dadae092da374cc2d2c57962ce9a92a2c3547a32baacde42b87e9732b6947c42b51c6bc2ae289f82ad5b0662ab5c91c2a71a1ba2a3594de2a2216b729d849dd296039b5295a2b282839643927e9298a27c3c44227035a9726b72d6c255b9ee9252aec07251c799f245a34d8244539d323e494e122818b96225db09622145910220fee782188b310213618ea2130f08920eae5dd20420f2a1fe18bec1fd54f101dbb99f81c6904a91c600df71c3ad4831bc98efc1b1ebe35
  | 7, 2 => 0x51b1487b50cef854509059d34ff0d7f44f4814944f4222b24f3dc68f4ead598b4e5854054d6581644c4d99e04c330a344c1b8ba34bbc6efd4b45c7014a80600749c811354982a83a4913ae2d48eba98648e6e8d5489d35b0488bdbec483c5c42476697a04763d51246b4139446a7880d46a574ba459d62d54551bda445331a3a42c642f442af887f423aca494204966941c2cdc93ff63be23fced2d33fc525963f9967fe3f26de0d3ed0591e3e0dd6433d5a24d63d3552b53d044dff3cabcc2d3b07424d3acd21f1398a3023396aad5938989c4e37d1be0637b7c6a83786cbbf36357d9a35b45fc035a2446a358b7df8353db38235088f1034bac49a346b61f6
  | 7, 3 => 0x69111fa1682c999b67d847d067ab23e0672d5feb671bfacb66c136876655e1cb662e046f6617eb9766009fde65f62d0865ea16e865ba953265b5fe186510a3ba6422011f63fd8bfb63f9186f63e7e4bd63e0daa363ab4df9633ccb6a62fb681961f429686138b3fe61151af9610a83d85f680d605f03688b5eceb4b45e623c5c5dec9c655db6c2415cede22c5cb489375c317b1d5b7d9c765b4f65835b24392a5b00a3765afcd7785ad66eb45aa1badd5a9ad3e45926985558ed5c9f5875239958524bbc57de4d2157b3b7685784347856ffca5a567af644556ef3b355608d3a5552590e5524206654d00e31541778195414f77f530a146a52ce98cb52a3997d
  | 7, 4 => 0x82d337da8291a5588288a4458257ad088165df0e7f9af7837f708b5d7df655d07d9de2ea7d97fd837d86afad7d1390537d0d2faf7ce195e57c9df05c7c0d68447b9030967b74575e7b6994847b2df68d79e0c46e79bad52a7978a74b789aa36877cca6d977a34a1b779eb096777194f675ae762f75306354752224f674c903a574944fce740efcab73926595737ccfeb73449b1f72975d6170c409cc7045ebb26fdb05586fb2394d6f9135ed6f1096946ecc3df66ea7310a6e62c6936e3e5aa86def1a866dd475796dd17aba6c66bc516c0bc8fc6bd309ec6afeedd76ab7e4686ab60de56a8bd0496a8397266a12245e6a02353869f71af8698ae19b6931b3fe
  | 7, 5 => 0x97713e0296c848689622e8ed95d36d02951419b49417c3e993fd4e3493e49f3193d378ed93846ed69329887f9316b0be929b53f9925e3a919243b98c91f5ef1691dbe1cf91563d8791387c8a90ff6f3d90328487900d587d8fdecd368f502d0c8f2280318ee3335c8eb778808eb635f18dc1ea8b8dbfe1498d594d298cf49bc68ce7087c8c2e291c8ba0d1668b9f69d38b1c46538a6d122a8a6c67b38a140b02897d16068934eb1d88e0572c8816d60e87f15e9087c03a7287a5101c87a06cec87726ffc8709edf186d445be85e5b31185655d8a8552664a84948c63846be9298458ecad8437a6ad843794918356525c83372aea82f8a7a782f586fb82ecc116
  | 7, 6 => 0xb2c917e0b2756e63b1ea8f84b111bd77b10ba737b0db7851b0c05a58b0b5f03bb0040d53af24759caf18598aae32e700ae016353ad7e9e3aacfc48f0ac88f664ab985c73ab3a4608aa2340eba905dddfa8390283a72bc10ea6b0d612a6a614e3a6a2b287a60d80e6a5d2f397a539c5eca526ae7ea4ca8f18a2f09f09a171b655a16504eda0e2a35fa09bdcb6a079da90a02c1f6aa02af67a9ffca2e29e94e0589e8235099e0f7d969d44d2ee9d0715b49ca7a9c79c8876629c8293b29c6b3f939c2281349bde07429bbd03e29bb3f8209af1cdb99a887f329a4fbd609a1ae87b999fbd8699879ce299230de998e4a6d498a3645197fed7e197cd7e6a97b10d6b
  | 7, 7 => 0xd4671e49d456405ad44c472ed405c873d39c51fed3965a35d340c7e6d1368bfdd04fe3eed02840a6cfa04a6fcf2843b2ce9dd242ce2b60c3cd833884cc57ed5fcb735098caed049eca79f332ca6d2251c956bd9cc89a7097c8317be0c7f4e82cc61f9db0c601d81fc5cb8b7bc5622a09c53a0050c53154c8c52017ccc49a3e7ac46aa6d8c4619208c442c0f6c26d923fc1dcdf04c1b1453ac1a94a35c0e5f516c0829002c0647f5bc0639195c0106d26bf955171bf427eb3bef4f17ebedeba0fbeaf8883be31e0e8bc21c0afbbee2be0bb39ca59bb2600c3bb0f0151ba89245aba7e2584b998b2fab873350cb7ba143bb7481448b67a78b8b5f09194b33a0389
  | 7, 8 => 0xe7c04e5ee753f896e6e094e6e6dd43d4e68f795ee634b442e612a8a4e5d3c32de58b1878e58611ece584f286e57eaf6de565e589e5526762e533a0b0e4ee50a3e4e78497e48a7bd3e3729734e32f8d72e2f68cb2e294e3ece20e9720e2053009e1b216eee1257691e08cb337df7e4a35def55aaadeea97d0debad3e1de6a6256dd749ccbdcf10228dc753896dc5963afdc322859dc198727db864aa7db6e22e4db2135bedb0da1a8daf29842d9f1caf6d98e995fd92f797bd90dbaecd8ed8686d82b768fd815531ad7a71b46d785e3ffd776dbbbd75950d0d74a8469d71368e1d6e4b45ed6c59e6bd6400b28d63d7c6cd5781983d5661ca6d4dcbe40d4ce5eaa
  | 7, 9 => 0xfd7e1a96fd1c40c4fd0db9d0fcd7eb59fccf51d1fc3b2686fc17c39dfc138d92fc125a75fbc5c31cfbc444fafac040e9faac7d74fa572eb8fa239251f9d044c5f9bef59ff9a07c4ef954704ef8951d00f83fed56f790816af5a2fe49f59692e3f59009adf5052294f4d3bca8f4bf17e8f45c5ab1f3f424f1f3c30996f3c280c9f20c61cef1ef709bf165ce45f15cbfccf15a05e3f0759f12f04a31b4f03d36b4f0155eb6efe3da35ef3161bfef189e53eed9949dee8ee3ccee7e63beedf111a9ed6f8c67ed5f27e3ed591960ec6fd4a8ec31e6b9eb0a8804eb049104eae4a350eadb5678ead24bf3eabc7335eaa2a2ecea9f345de9671bfbe9366737e8d3c577
  | 7, 10 => 0xfff2bcf3ffdeb0a6fe43fe4afde009f9fdd0c0ac
  | 8, 0 => 0x5ccafb005bebc22058ae94e058a3d8e057aa48b057162060569f9ff054aeadc05400561053e164d05362371052b4e8305251eed04e370c804d82b3504ca271d04bfb08a047a8c3d045d776104285a16041afb8f03ef56b7039056cc038164bb0373a4860369d105036139780352190503428b230339cb680335e21d03050f310304ebd102e8aec302dc89a502beadd402af43b602a2a010026100ef0254d59a024e340702369055021dfcec01b7c1bc01989e2b01872a400152bae0014ac1e101327f0d01203cb500fa056f00f377db00f0aa7a00e7b65500ddf2a300dcbcf700c8859a00bcae8200b4e25a00b3358d00a5aff2008cde570077fe400046f3ef
  | 8, 1 => 0xb875eca0b76b81b0b55be6a0b501e910b2e7c980b0609310ae5c21d0ad022ad0acff33a0a7efb4e0a79ceff0a6aac070a4c41fc0a35e04f0a23dc700a000f8909e815d909df583c09c8d0a809c4372009b4938009a383c109945c75099062db098bad04098b792c0978c19b095399b8094fb51d09295a320900e51908dda8d708cf885a0893ab68085dbe65084e4133080ff3ef080c6d43080656c307fd99ae07de5fce07d9609507d1c76807c7bc7a07ab214507a43e71078b43f0075d56cf075531b2074fc7b907492aa706dd620906da5904069fcbed069910f80690d5aa0681cf71066b520706624be7065d6dbd065201770636298506250d0a05fc5266
  | 8, 2 => 0x110d8a1a110b62bd1102b90a10e39c5110e1be1e10d0e74110b83bef10a6049910a1a15610825809107ed0121048d6141034997b101ff38e101865d0100264280ffce9f90febe2800fc98d190f86dd0f0f6fb1d50f5416c50f25a03a0f0eb80d0f0ad3720ebf39420ea4db010ea1f0780ea14a700e94c3770e2fae7c0e1b91960e15c6530e150fb00e076bdd0de5a3730dd9c6b80dd932e30dd643e30dc057020dab51630da56f990d8513a30d59794e0d2ca49d0d191af30d012dd80cff4d6d0cca3e1c0caeb7bb0ca328a80c8064230c5ffbc30c555e320c54798e0c51f0e90c3cedc60c38dc840c2ff1960c1578280bf2cb5a0bc8bc640ba0ec6e0b8a50a6
  | 8, 3 => 0x161ae8d815efb7d015ecdf7b15df4cf515863de615638d1f15604bcf155eb1051559d1bb154d9eba153abbe815385c94151637211515c2a9151531511503b48e14f0209714dfc93914b0c712149fd88e149c0fbe149151b5147b640e14759c351462a0c5145ff956145fb46d142d99981425703a1414f1311407855c13f6a8cf13cb428413b0aa69137d159a13753dcd13571c9c1339362012cf99f712bc1b36129ed2ae128fcb43127d3c961272f96d12320caf122619141217d2181211372f120d0f3e11f618d911d84ff611c0ef9111a02c66119418ff11811c6e117f81a4117708241175bfaa11592d331142352f113351f81131b72e11279cb41110dcbf
  | 8, 4 => 0x1b6223891b53b91e1b1cc1b31b14eb7d1ae6ecc41adfdf591adcdb0c1aa358a11a572e131a4518921a283d2d1a1597cf1a0bfe2c19df2e51199ff51919957a761988cb8d19874f1c1974f461196ace5a1967694e1942bc8019352012191da051190d537418f7057518f3c4fb18d94f501886e83a18855bd018695918185a936f185841f2185335d218479a89183ffc32183958f4182293ce17ffa5d917c05b2917b37a96179f56e0179e9253176c71e2175d1aeb175cfe28173226791728b7d217212ef417108577170c807617040e2416fa228816b91fc916b91e5316a819861697ae58168c1e4616880dc516775d8a165745841629cc2816288fbb16249a98
  | 8, 5 => 0x20237b9220127f0d2008cbae1fe3d3041fddaa611fd256d21fb098431f9a4ca61f83d1e61f74aa8e1f6c42e51f6636511f5b136e1f546d0f1f545e271f5058701f4477c21f3b4ad11f3886711ef4d3541ee4d0121ed62bcd1ecd97fe1ec652da1ea42c081e7b00ba1e58041c1e477c541e2705c91e2528071e24776d1e1ed4c81e144e8a1e0f69441dde14ec1ddb67f91dca79751da9d8221d837db01d7c26651d77f5811d2cf3d91d2790371d03bba91cf81ba61cf4f1851ccba3cc1cca14431cb682d21cb5e8b51ca812061c93ded31c66d6301c63ebba1c4d5a531c37f0451c0bd0931c013c871bf5e1041bf2ba631ba2686b1b89f81e1b82662a1b709089
  | 8, 6 => 0x25d233fd258d75272584a922254a64ef2542d9592541d9a7252154a624fd1af024d2f5af24d0719424c24f8824a7b265249a642a24533a7c24246e4f241c84b423e2faa623cf6cdf23bc36f623b38aa523af871123a5c82c239fab71239816802396864e23779f58233313d62302751722e3ebdb22cc4f8622bbb9b722a37c60227c63cb227950df225fee82225ee0e5225bdaea225af69c22320cb422224e8c2221f485221f0a0f22048d9621fc0c0b21f43b8921e72f5b21bd3a7e21bbdc4821aa74892193e56d210d411c210c233a20d53b2f20d40f9120cdd00120c518b3209d74f920940fe1208d22ff208cd4ce2084cfd920814fc3207ec16720439628
  | 8, 7 => 0x2ae6ab8e2ae0b6572a7d6ddd2a66d3252a2469522a1a81902a0e58d12a01259d29cdd18629ad595a29a39c6f29a36ba3297db64e297bb685297a82c829697d89296719d32958318f2929e761292031ea2904f66b28f9a69e28e7344628cab89828c575b728bd936c289f0a30289969d02841b6d2283ccd23282dc9c7281ff8432816f93f2807213327f67f2527f1b50f27ee514627edd70727e8d18527bf85b727a32ead279bd784279a1762278efcce276990982751a6b02744e97d273e012e272b5a0727178c4f270f125c26c85f7126c7538426c147e626bc66ae26b72d6c26abe5702669b49e264fe52d262cce4c2629b6d92621278c2603f20d25ef986b
  | 8, 8 => 0x2fa165372f9e5bff2f72a18f2f3ba28f2f3605002f33ac002f224df42f0a37092ef76d1e2ee83a8a2eb0efaf2ea2529b2e90878c2e85d6ed2e5488252e14cf9d2dfcd5272dfbf89b2de250752dc99fb62dc27bdb2da1c63a2d999d292d89c0352d7aa40c2d5e4d022d25d3642d20c9a52cf4538f2ce16d0d2cdc46562cc663a72cc5dba52cc272a82cb8ac4c2c8797da2c76f7452c76e7bc2c6fd17b2c340df82c24d2f32bef05de2bea9bd32be65a9e2be13e342be00bae2bdcb1e72bb7946e2bb59cf32ba773292ba6d3112ba26db42b7530822b6264c42b547c9f2b37dcf92b25aeb42b1ef6092b06b2292afdf7ae2afdd83b2afbcbaa2afa62812aee41bd
  | 8, 9 => 0x3445d30c341b1e5934052e8a33e9b08b33d7f59c33adc846338852d83380ffa7337f03b233621b093357ee30334d2ecc33405c7a3333f458332d597333153461330c89e533033c3632fc606632eae60d32e7a79e32bf879132bd375632baa7d432b0ce5b329499083283b8b4328181fc327d90fd32607e9c321af59832166642320b0aeb3205f27831ea8a1731db957f318ea1b93161f166315b4f9031419a26313912be310f3ebd310e864b30fda2ab30f3381a30f0d95d30eb7e7f30e689bc30e531c130e2251e30be633530bda6f830a65a32305239463049c22330347021302783053010db45300f05c3300a812a2ff9ab6e2ff2a1812fd59fe52fbcb6b4
  | 8, 10 => 0x39ddd23339c649c339b0ebc3399419c3391d395e3918b88c3908820a38e877c838da85b038c3287638bd522338b5980338b4604b38b0240738801618385df5103859353e38420dc93841461d38250fde381af6dd37ffac0337ef9bfd3796403b378aa347376c2a163763f255375a4a8d3759f9293749c00e372f2ce9370c2eb336d28a9a36c4d66236abf7b236a9fed3369185793681b64d367da97b3664ce8d360b263135fea2d235dcab9935cbf99a35b7822735b0d85c35915e513566f197355528273551f3783549024f3517af4534fb564f34f6c0e434eaa42634db201f34d424ce34c5555e34ad8bd934a10bc7346f355b346ac265345809143446ab2f
  | 8, 11 => 0x3f172a5d3f15fa783f0c86593ef803273ee7f2e93ecaa0a33eb5e49c3eadd3743e70b6583e4ba09d3e43a00d3e3b0f673e2e27473e16fa483e0d74483dd5d1c13daaba523da561ca3d58ba0c3ceb48163cdef4923cd859c03cc4b43e3cc205373ca9a4993c9294b83c8da8ef3c8353973c7f9fa23c72005b3c6067703c5cabba3c4be6cd3c4433c53c28b7ee3c26f2b63c23d0d13c0043673befd6cc3bee47303be15f083bdd71503bdd40a63bd8e42e3bc6fc173bb9c1273ba831e43b9241693b6bf6b13b4de8633b4b59773b39288a3b3389c73b25e2de3accc37d3aa90e6b3a9d2f413a9b65fb3a7c2bbe3a537be73a2e2c183a2bf10f3a2a53b03a0211d8
  | 8, 12 => 0x440934a74402c45e43eaded143e11cda43d8bd6b43d2189d43a54d4c439ac84e43993ab243983fd7432c711e432a9f52431e76db431145a4430f9210428fca6c4280c0d6426a40324260db0842571c234247da45424378774241fff642355d944234ee1a4229d5834221bc00421dfd19421b85c542124b394209dd894205ef9a41fdfe0841c7b21c41c4966341bedf38416d0dae414bb2e0414802cd41208fe3411034dc410bf54440fbc27a40ef83ea40e86da440d3487c40c8126440c7e70740c7ddb340b1bd8840ac9e9c40a58f8040a16a2a4062af314053505e4043284a4035c6824021bd2e401d3ae43fd2477d3fafec013f98f0883f8c8f403f4c353e
  | 8, 13 => 0x48a3f6d7489b101b488fb9af487ed9a74857b33548511410484f6cf2483fcfc7483e85a14836c082482d0a7c48123a7847f0bb2b47e411a447d4be8647bfdad747ac38fa47822d6e477fb4b8477f8713476ee7634763d5124760133347596af547505e2746e7fb2646d8bfdd46b5588046a7880d469fd4f04693f4c8468931214682fc084678495e46727551466ef9cd46671d78464c7f79464ace1f4637cc21460f7327460afc46460904e445e6094e45c7f05645c355cd45b849d64587507a4581aaee4579b368456f8706456b0a564547ad954545d3e045399e0a44fe7e3444ebb4a344e4620e44d6f2cd44bfa1c544bce07c4490ece9447ba3954464ac9d
  | 8, 14 => 0x4cb64edd4ca619524c976bcf4c77a3fd4c705ce14c69d9c34c5af3454c5964614c4d4d3d4c3f6f5e4c2dabf34c1db5024c14aa044c0fa0f94c0b794d4c03b11a4bff82c74bd066794bc7e6684bc61a9b4bbeec6c4bbdaed74baa08594ba127a34b9b40d94b6f7b424b5b8a524b3d93f44b38cd064b2bdf924b21b0cc4b2125724b1919a14b109e074afde1c14af6824f4af4bc5f4af238c84ad6eb374ad626ea4ad57ee54acb4f2b4ab900ea4aa16cc64a9befca4a7a313b4a59ece34a254d6d4a09ae2c49fa531d49af4ba549a8ea6949a7f6d74993e1a049535e2c493c28fb4935cffe492ec1d44926744d48f5e23848c3916f48bfacc848b49a5148a5ecdd
  | 8, 15 => 0x51878a6d5160c6c05147dbc651088bd951068dc250ff5f6d50fec3a450ee1d7d50e72bcd50c59eb350c1cad350a4d410508ac211507a68d25074710d50570e1f50382cb0502c7c9e50273b6750256dbf500c1a2a4ffed1164feaa8ae4fdf589a4fd88c8e4fd860234fbc3e6e4f9abcb74f9221004f4eaaa34f4b22ac4f31ddbe4f0fb9d04ef849024ea51ed44e9d349a4e86f3dc4e851e114e8442d54e67ced24e6590dc4e5b5c594e4ad8044e46ace34e306a204e290fd04e1f6d584e0980844dfbae514df522574deb8f024de7aa3d4dd5efd54dba8d414d8b8bdc4d860e5a4d6cc2cb4d372ae44d23fe404d2135054d15b1664d0841cb4cdd30af4cd61f6c
  | 8, 16 => 0x57c60bde57c47ed257ad2b5057a07b1557896fd0578769d3577cac465776bca057376122572ce4f25729a9a2570f490757070c4f56ff797256deae6456b3e7e056a93bd25650cbc3564e57a2560632545603014d55f5e25955e5f96d55b34ba655a650bd55a40304559c9ec5557150ab556b899e555d4ba954f6868d54efa2e354dbc5f654cad82554c69fe854b87ef454b2c9bb54ab2a7e546f2f21546d04925467d9075440eb11541f5d46540ed00153f686ff53c7a57953af9a6d53af75d553a814db539f97905376a955531d96cc531c165c530096695300750052fa57cd52d9d5bb52cb008a52b2285752668b0251fbbf7051eef5fe51b27c0b5199bca2
  | 8, 17 => 0x5e126bd55e05f2805e0501665dbff8385dbd1dd75d9d4a655d6738935d5c4e825d5432e35d3a81815d3013be5d2a7b8b5d220a4f5d20b1e85d0258915ccac4635c99a7b05c8a451e5c6f06355c53f5225c4f4d0e5c2efa515c184ca95be12fdb5be034cc5bd3171b5bcb13d25ba449c75b69da845b5bdba75b57bd1a5b1e66805b0713f05ae63bb05abc8ed05ab1a4e25a942b195a7927765a60cb7b5a333c745a3152b35a2ffb245a2acee25a25d20559f6b82959f4705959e8409059e571fe59d363e359c131e959af788e59805491593f949c5932f8ca5921303958fa710958d734b158c00c0d58b365cf58ab15bd586cdc5d58419ff558233e315812d48f
  | 8, 18 => 0x62a5a239629c32c86279aef96274a0b4626cbf36620042e161d36afe61c150cf6191afdc61863227617dc16d615096ef615039c061437d3a6139e25f6122cb4561221f8f611c7ee16119f17661109d0b60e2837260ccd9bc60c8612360c23245609c619f60918447608702c260647cc06039384c600e29b25fec71085fe5ed375faf8eae5f7b6caa5f6a10ad5f5b4d405f5927685f57efbf5f57bf115f387b215f2f0a2b5f180c645f16290a5f04a4555ef96d095ee675c95ecd45525ec672d85ec4e5225eb6f3cf5eb6d4835eadc3a85eaa08895e9c005b5e90800d5e8ee9c55e8144375e78a8625e6b3fb45e5bbf5f5e46c38d5e4234375e2754f35e13fa7f
  | 8, 19 => 0x675f57bc6755c1ed6753f0c867509cc5670b581566fb455766f1fde166dc466d66ced04c66cbbb6066c8fd3666a90c0b669fba106686127d667affaf667791786666a676665d8cf16659fa0d6658baf56628a4d26603f42b66032e7b65f1ca9d65d5608765c7e1fc65a7ae4f655c84236541c92965344fff652ef7186518830d6510b66c64f32ae764e9201864a0b8c8649c8103648b31c764663223644eb68d6446c4d2643efa5d6435a184642007c563e5029463e0daa363de4fc56397f80b637de564637b168d63716d64636193bc635a9c0b634a2d95633fadf0633b0a0e6334a95e6323a2ee62fd67f962fb681962fa3f2962d1f61d62cd677e62ccf2c4
  | 8, 20 => 0x6c68b0dc6c666edc6c3381ad6c08e48f6bfce85a6bfbc2496be5b1306bd822206bcd3d4c6bb218d26ba28d866b58b3f76b50c2586b48bfc66b38544e6b2263e86b1b2dba6b14f0976b1307c66afa8b596af49cae6ad3a1626acc8f846aa9432d6a8cf58b6a776e926a7661856a3a77e96a3999a66a20cf396a171e906a1288ae6a016a6669d304c369c0a2d769af3f1569856c2c696cb51d6965b1de69529c8a6922e9d16917e768690b40da6900a5a468f41da468e43c8b68dcfc9368b0681868ad446d68a6bd66689f9242689287d6687bb064682b067e680f8d8f6804b2236803ddb967dd3c0867a153666791522a6785890a67785b006777276c67743b4b
  | 8, 21 => 0x71f5f23b71f582b971e13c1671c402e471885ba1716ff4777146a69a713ae514712eded370ec942370dd5c8870afbb0370a44e2d709a1e3f7076f42c707682667060fe6f7059ebe370496c4970491dae70317fda7023cfbd6fdcb9b96fbaeb326fb9dfd06fa6ba796f9148336f6d8d3a6f62f49b6f5bb43b6f3b60056eb503276eab4cdc6e9105656e884aa26e8718206e7aa9ef6e79c58f6e66c5696e423b7a6e35ab7e6e295eb96e1ce89a6dfffe9a6dd414336db0d6de6daf1daa6d6c373d6d4c707f6d4aa8ac6d44e13f6d143b996d13d83d6d0cb0506d0987646cf2899a6cd6d0886cd0c5446ccf13506cbe009b6cbd865c6c9267636c81cf0e6c72de02
  | 8, 22 => 0x7755d71d774debd177451dfb773ab2ac7728ba8876e198e976ba396c76b0b6d9769c06ac768eedec76895844768070057675e620766edb8d765b3165765403917633e3787601716f75e9210775deee1275ca4acb75bb2dd475b14dbe75a5e1df757c98e975611d68755a8fc9754d10087525927075021fba74e994da74e0c6b674cc85a274c250d674b4554474ae3a0a74ab520d748f851c7469b9277469a1c074649f9d74628e777438db52740fe74f740fe41c740fdf9973f756c873c77c2c73c21cd973a0f6da7395b9e273846786737c2c1c735a592c733d2995733bdd82731ebec37318b35073179f48730b2f2772a5ed41729590a77222f87972160f2a
  | 8, 23 => 0x7c73b0ed7c6e997a7c53095c7c29f9e27c28ba787bf5e21c7be7163e7bda8d897bd2543d7bc691fc7ba4c1897b800f237b6a785a7b6077cd7b58c4c57b5196c07b3d48ee7b2df68d7b01a3b47aec57e37adb71a37adad5867ab2fc887aaf9f6b7aa6dc157a92bdda7a770b2f7a44f3647a3514227a31c10e7a24d77c7a0911117a06e3fc7a0393417a00f6c279e6912779dbb7a379cb05a479a04208799a837d798ded2d797d3b2e796de2c77962f8d979340fc0792e56d3790aa74579035bf378f847ea78e4906b78e14f1b78d9dd1878d4dddf78bfda4378bbc7d37896c5f5785591a87850aefc77ef16b07791dc61778aa0a577847ab377649afb7763f123
  | 8, 24 => 0x81f99d0a81ed97cd81e4888a81d2b06381cfd0f981b18e5c81ae02be819aee5b81956f55819563ee817c4a518162440d813bee65813016c5812abce8811b9622811b70d88113e31a80fb179980f26ddd80ec660e80e0597d80d8ef1380cfcb4c805514b18037861e8029c00f801fe71d7fa6af487f9cc7ba7f776e1e7f7740317f74dfa17f4d95737f1c6b457efda63e7eef96897ebd748f7e9dc4ff7e9c3b4b7e97412e7e71ed3b7e2c61a27e29734e7e1574e87e0913087decf1bd7dec2ac57ddf31a37dc0bfdd7dbae7047db230e47daa35057d9f1e477d7fd35c7d4629a07d335b237d325bb77d10f5727d0419317d0223327cea88a37ce552a57cc3bfcc
  | 8, 25 => 0x8710938c8705bea686eaf69c86d8abab86c7deff86c2c916869db4af86941813866c56b3866c493f86554a72862699898618a5d085f5562185e167aa85c1109285bcac0c85b1dfc485978d08858deaa7857d0f578571197f8556e34d8552cf178539646a85325e86850575d78504482484d6e3b284cbe46d84a388948489193c847892e4845ab41b84515c628449d78e84429bbd840dd81a83eef8c883ec198b83e41ca2839e6bd9839a4ff8835e01ea835dd7bb83402a788338ba72832b476783134f6282f8317e82eaeffc82d15bbc827b6aac827a259782649a208262ca54823f6690823f305282381d97822ecf42822b7eb58219859b820718a582047dff
  | 8, 26 => 0x8c4f36688c4c822f8c2991058c16898a8c0766048bffbc748bfe1f158bfdc4768bf2f25b8ba73a9f8b88247f8b6f54928b5970298b32b87d8b2b27258b27fd078b2431f98b2081948b00c48f8aefc2ed8adaab9b8ad7cbe78aa074fd8a8a01718a8051c98a6c67b38a5ca8d48a5800d88a4ef6df8a4c21108a3365108a27bb618a252f078a15d92e8a02164f89dfc20289dbf18889c8232089bb63f8894ff1de891e3f2c88ca456788c3dca588b7106f88b6131388a21e16888935ee88799d2b886d52ce886a77a38867ef2c885174e0881f8858880948ff87d43dc887cc167e87c89e1a87a5719b878f7c008753891c874a34758739ef8787256b9e8717e9d3
  | 8, 27 => 0x91516695913d74e691273e5091142daa90faa97290f85cca90e19e1690e051be90df504e90a6d6b09093d3a09088512390823242904481bd9039af98901354a48ff7fa918fe04d5c8fb965108f866a008f6c668d8f5f0f338f5a965c8f57079f8f3901d08f2a29b78f1981998f0ccbe68f098f0b8f0617ce8ef3e99a8ee2d3d18ed95d818eb6fb488ea5ce448e9f353f8e9aab138e97aea38e8c9a738e716d788e6ddcb28e6d472f8e670f518e6069e88e4f370b8e3919328e2871238e06b2698dfb607c8ddaa6ad8d9a91e88d906c368d8f5c1d8d7d2b808d62ad818d5f69048d4a65648d386c178d2153be8cfcb9d18cde44e38cd3465b8ca302e18c77aa6a
  | 8, 28 => 0x96cdc56796b6e9f696b1d7fd96af3cf796761269965f42d89638cb9c9600ba9c95ce72f995c72df295bdccd295b9c56495ac450a9597e0079579637c95748365952490119522401095201e9894f0267e94e5376f94d28b5b94d1b5c894d0950e94c0cd7794bae1bd94af07ef948452a5946bd93d945bd19094275d7e9426e78d93df692593cd215b93a009409380821e9374ce299373a4cd935c17c6935a22fa934440fa9339c5bd931f7e45931dcbd692fa9e4192e604df92d1b06a92cce9d792b7599292a35f6d92953acf92947de39270ccae925fe89492470a119244f82c921783b49207a0849202e12891db760891a131d5917bd97b917302b391666d57
  | 8, 29 => 0x9c58e5ac9c55bddb9c542b6c9c33970f9c3127539c08cbb29bcb0ecc9bb9cf149bb69c149ba7ab5e9b7ba5ef9b5e21fb9b556ed59b4925e79b41707c9b3b78c49afabf3e9ae330fe9aded1d49abcd35a9ab418979a7600129a5b75259a552cae9a3e72399a3d83229a3d2a3a9a3a571a9a2d53839a0a8be799c635e299b43e5999a65d53998c297d996b1903993a630598da706698d62b7398ce551f98c30ac3989754ce988ffbe2987f252a9858b52898555962983ce4f9981f317698158f5c97ed82d397ed462197e22b8d97e1bd6097a9dec797a99be197a63840978b310f978631d69781d7ac9762411b971b8fdd9718f7e19718daeb96ffa27396f03274
  | 8, 30 => 0xa0e02339a0da299ba0cb9a18a0b55e07a09e4f53a0962949a092526da06cb8a1a0580e3aa0155f75a01398049fe16abc9fdaf16b9fd680909fd627479fccea199fccc4cf9fc537119fbfac2d9faac7539fa9bb3a9f9493179f901aee9f86dabf9f6ce9979f48d6cb9f4250789f2637589f1f17e89f1ef3209ef5815a9ece0fcf9eb7efe59ea9ead19ea0df689e74348b9e5003e69e4ec66e9e439b2b9e2b75d69e2165459e0f56289de8fb2a9dbdc28a9d8c5ebd9d8315249d72748f9d6c39b69d5b548d9d56c5379d46516d9d25e3019d230ff69d1992669cfc76399cf699bf9ccc4bc99cc887c49cc1679e9cbf309a9cb7309c9c702a6a9c68c3e39c61b4e0
  | 8, 31 => 0xa6b14405a6aba29ea6a2d924a68bb86ca67b2a04a673e8bca6463a3fa636a92fa6132c8fa5c16c6aa5bedcffa5b90342a5b73947a59c8911a59c310ea57f0154a56e8b0da565115fa55bb9bca538b964a52e4edea5112f6ca506a8b8a4dddfcfa470ac6ca448e0ffa428d6bda4272270a4083100a3feb980a3b6c9cea39609f4a381105ba36f4a4fa369724ea3647c0ca35b55d2a356e3f3a31aba40a311e38ca3016fc2a2e7c0c8a2d4b0bba2ced354a2b6b2b0a2b52639a2ac890ba2ac3dfaa2759a12a2674516a25ebe95a24a37fea23db8d6a23547b6a223e238a1eeb564a1d4a2caa1c4a359a19676a0a13911d0a11191f4a10f323ca10eac76a0f7e11c
  | 8, 32 => 0xab98ac8bab29a962ab105349ab0e13dfaafa63baaadba774aac80940aac1c70daac12804aab912fdaa866891aa83b7faaa7a3ecaaa582f97aa4ce54eaa4c81d2aa246c4daa17f8baaa03ff54a9baddaba9b8cf6da9aba151a99e4570a98bff92a97caf57a972b355a970681da93224efa92700c3a9165735a90d496ba90b2c87a90550d9a8f18021a8f11380a8dae501a8d344d7a8b160cca899fd2ca86cb7efa867a760a854886da84df81ca8479d19a84639aea8386962a835331ca81dc911a819dceaa800802ba7fca6e1a7f25ff1a7e33bfaa7deb5cfa7ddd206a7bffe97a7957184a71bcb9aa7194323a70c4a83a6ec1f51a6d0d83aa6b7fd4ca6b2ff71
  | 8, 33 => 0xb1517f01b126773bb0f8be3fb0d8281cb0cb719eb0c56445b0c18ebcb0c05a58b0b8f47bb0aef73fb08b77bab075a583b0687515b042ed4fb03607c1b0040d53afdfebe0afdad04cafcf2ab5afc067caaf7e4ac2af5449b0af4e96abaf471de7af459e10af0a273eaee0e034aedc11e5aec8413aaea738a1ae89510bae7c9fedae75158dae5f9624ae5de5d7ae574caaae551b81ae455390ae2ed577ae1a93eeadfe7e58add229e8adc131e3adb64ce9adb0b3e2ad5b1ee5ad28fa23ad2669fdad17e2fdad13ebfaacd9c51aacd46178ac8bfaa4ac8a0dd1ac796904ac76e584ac6b1cfbac51b869ac46d6c1ac2f0711ac265140abd02682abc26b5babaae7ab
  | 8, 34 => 0xb678c9cab669b5c8b6332ba3b615f4fdb5fea268b5fc4959b5f415d1b5f3f115b5d7137cb5cce227b58f1668b5760229b56c17f5b5617385b559a7f8b54ee1f2b5416367b4e855ccb4e73fc1b4ca35deb491f7ddb485ddb6b46f20c9b44d623ab4344b99b425d75cb40b0f5ab3771f77b3247099b30c7f63b3055ad3b2f65a3eb2ec97efb2de4f3db2d64238b2d3ef95b2b322e4b2aa4ae2b2a3501ab290bd1cb28f4b54b2887d3bb265586eb262ae4cb2624d9db25f8db5b25bcf4eb25afe1db24736ceb237968cb22db023b2262220b2212416b20da570b1ffbb22b1e3eaeeb1de153eb1ddadb9b1b9464eb1b5e320b168ad89b1660003b1647138b163639b
  | 8, 35 => 0xbc57628bbc46ecb7bc3db2b4bc344a50bc23c886bc1c6422bc016411bbe53305bbe006abbbc22d55bbaad62bbba93db1bb745431bb679a5cbb454f8ebb217e61bb0e8bd5baef1e89baa37421ba8cb79fba78fdb8ba74720aba43262bba41b39cba2a3f1eba027a64b9e398bab9b2fd4ab9a5efd1b973895eb96f9a8bb94f7c96b926617ab9234f80b912db87b9012b50b8e3c370b8df8eeeb8df8dd6b8d04b61b8a29bb1b880393bb87789d9b8656937b8555efab84bdb71b848a0c0b834c825b8246e54b813fe5cb80162deb7f3667ab7c21622b7b0bbd6b78e6097b77fce53b748a8c5b7307921b71f8f8db71b7bf5b69e9a18b6925245b69109beb6847fc6
  | 8, 36 => 0xc0de42fdc0b0db24c0aa3cdec0a38c74c09424eec07bc497c072ce3fc066741cc0649bf6c05a500ec03691f8c0336d28c003f51dbffa6377bff70f82bfefdc66bfe8f615bfd658c7bfb59833bfaffd9dbfaeeca8bf9ee677bf753fb0bf623327bf610e26bf5cba8ebf511c01bf4b4c3abf349c72bf0c400fbef7b827beda229bbed93edbbec65a93beb5bed5bea604dfbe90b866be8c4c3fbe32a82ebe291e94be15043abe08194abe03bf15bdfa2ac2bda8c9dcbda6d551bd8f8998bd7576febd6bda2bbd6943dcbd55dc7ebd500127bd47ae66bd2e09a7bd0c1fb3bd0157ddbcfdbe1bbcf6358bbcbadb7bbc9f8d74bc8a9c31bc854e38bc7f26c2bc62cfb8
  | 8, 37 => 0xc5711bf5c56630fac55bb1dfc53b2a89c5311d1ec5186684c5056ea5c4d07c50c4c3a943c4c0b386c4bbc9d7c4891328c477d02fc46b744dc45af3f8c4191416c40df982c3eb74b2c3dbd6acc3c9d814c39daa3cc38f2cfec38e0f10c3820d91c37e15d8c36f451bc351aa52c340449ac33fec3fc32b360ac30144a4c2fb2b7ac2da2ab4c2b86c25c2b2f523c2b00d77c2671641c251a4d5c24ca125c24a8202c244f79fc243e3c9c23b132fc212bd0bc20c85afc20a2fd5c2054b3fc1ed07ecc1cd8299c1c99b74c1c961a3c1c7c6d9c1ac4a71c1a79a1bc1a0515ac1905420c18eb697c18604b2c18213b3c17805c4c1580d7bc15071f3c1436042c0e461f9
  | 8, 38 => 0xcad86003cad384d9cabe43ddcabbcb9fcaada87dca9a7e74ca906d7fca7bd1dbca6e0129ca3b241dca2692a2ca247a61c9d14633c9a69307c9731b04c95ae30ec958c891c945605bc931c611c931c153c9314714c92ed666c92afe57c92a6370c928fb6ec906948ec8da6c16c8cbf27dc8cb93fdc8b0f236c8a0fa37c85cf548c821bc14c807aeddc7fc18bec7f1fb18c7d37953c7caa413c7b6a4d0c7945417c785aeddc77cd861c77ca7b8c76d3e71c76277c6c72e5ffcc71f4e04c71e9525c6f6fddec6f5f05bc6cc90dcc6bb4f13c6a3c449c66d849dc65d6ecfc64e42c4c639282cc63659dcc62a941bc61cc642c5e7ced8c5c21d32c5b07a68c59f71d2
  | 8, 39 => 0xd1a2d6e2d19debe6d17c2d57d15a1cd3d1445320d134612bd1213995d120087bd0a5c260d0906a7bd076e9f4d03f562fd0298d22d0291f7ed0106868cfe117bdcfd02939cfca2135cfab4e32cf964087cf904a01cf5378c9cf1cf82ecf016fcacf007eb0cedca299cecb66abcebad0b4ceb9579aceaae93fce9d733ece9afb00ce7a8efbce76e2bcce750853ce6ba895ce5a9233ce279ad2ce24abebce0142c5cdfbd251cdbb7b35cdba6752cdb777e7cd99bca6cd85c268cd75390ecd4f726ccd3d5fe9cd23c46accb55108ccaf3d08cc57ed5fcc2c70e3cc230ac1cc19e3cacbcf7944cbc2a3a1cbb2a8b4cb214f4fcb20c6e0cb0bf4d2caf9ddc4cadd3117
  | 8, 40 => 0xd64b829ad61ae3e1d615463ed5ab7567d59c3612d5877ebed54fe8c7d542252ad53c4ed7d5391b2cd520b993d5061980d4ff12ccd4cec4f5d4c5cb21d46f8d0cd46d501ad467de68d46118dad4561955d44c304bd43a5276d43026a8d411b917d40a4befd4099ffbd3e71c5bd3dff137d3d80915d3d2e6cbd3b5e877d39c51fed39adee2d320e588d31f1a50d2fca62fd2ee4ba9d2e7ae7fd2e3cb41d2e1b25bd2d69b53d2d133eed2bc6351d2b49a40d2932918d292fa8ed26c5339d268b908d2627724d251b4dbd250d5e9d24e8868d24e5e02d2325cd6d21e88c3d21d8921d20f2f41d2009e85d1f172f7d1ea346ad1c7ff03d1b6aecad1ad8804d1aad801
  | 8, 41 => 0xdaae8b0fdaada55edaa634fbdaa5aa59da8c0bdeda8bfb29da8b6419da80e976da7cbc81da7583f3da73fdf8da67937eda58a74bda318c9ada309504da1ffa8ada0ff138d9f93f15d9ebac74d9c8a997d9c529f5d9a23ab0d9909a82d98e0520d969bdaed960a301d95e6f99d9575674d943b0f2d93fb9efd92a0cd6d8e5a23fd8d5463ed8a81123d89cd0b0d8877bc8d87afbf4d86fb895d86d38b6d857e0e2d8503173d8286c51d8217792d7ecbca0d7b0ebb1d7abd79bd79ec0c0d7919bc4d75596c6d74736cbd73f620ed73c213ed72631afd716bd2ed70bc907d6f96c55d6f277c7d6be6fc7d6b0634fd6a4ad51d6986624d684376ed6724d8dd65366bb
  | 8, 42 => 0xdf40d15cdf36a7dbdf364082df3376aedf2f56a6df29f075deffbd8adee8760cded618d7dec9a6b6dec6d6f9debf9740debad3e1deb9f428de98d7abde7729a9de636481de575580de532d59de12621dddec0a62dde4342cdd921888dd88c58bdd7e35bedd6d3202dd5a6657dd524530dd4f5abadd4d1ea5dd3edd3bdd3cb7cbdd248c34dd1afcb2dd0b1d4ddcf73f93dce804fadce2c400dcdac534dcb4759fdc7bcc54dc7b4409dc798e1cdc541d2edc51711bdc4ed048dc1d2e22dc0e8510dbe8a736dbd70607dbbe7d8edb9bee85db8ef99bdb69f263db5a57a6db5964e5db3ada73db26662cdb0a4532dae5a1f1dad1a728daca9d51dabd6beedab2b808
  | 8, 43 => 0xe548998ee51dffc8e5140c2ce5032ddfe4fdd65be4e50ecae4ce69a6e4b7ce5ce4b65f18e4a0c50ee49c7424e491372ce475d361e458c1c9e44bb7eee443bf41e4375acce3eb4f19e3cf5adbe39f1353e38cb337e35a78a3e34749eae343e3e0e31e75c3e3156fe3e2ccdb97e2ca680de2bdaf2de28ef8d2e244987de236625ee230801be1e4da37e1c9b739e1c77197e1c24ecae1c0cefae1b9e899e1ad3442e145aa89e14448a2e126351ce123dac1e117a116e0ed4cfee0bdc5d2e0b09525e08d0a92e05e07a1e058e76fe051a551e00d0e8fe00ce497dff73f89dff4b439dfcf2be1dfc9ef07dfb6235adf995cf2df83c7ecdf7629b7df6ff3fcdf5b90d5
  | 8, 44 => 0xea54ec89ea28e390e9f389ffe9d2a346e9c11186e9b62798e99bd44ce984d8d0e92d25d2e8dede3ce8c5e45ae8c4989ee8b3fb44e8b2787ce8aaf4b7e880d330e857e6fee84e8283e80a1c88e8099755e8024d78e7df2e0ae7dbb767e7c0160be7a02226e784d58ee77bed4fe769196de755239ee7538bcde7261b4ae71aec7ee70d682be70d01d9e6ed3d90e6ea1babe6e433e7e6df0536e6c9add1e6b14935e6afc4f6e6ac66a5e6ac4ab3e69761e2e68fe069e68b7fa5e6795de7e6570436e6472b78e64384f3e63b7ddde60bc69ce5fb28e3e5eb8f4ee5e71d67e5c802ece5be2d3ce5b76a24e5afd28ee5adbe88e589de55e5853fbee584a7ebe55c5e5c
  | 8, 45 => 0xeee7a80feeda7375eec90903eeb41164eeaf545dee80896dee788928ee5c41c7ee573222ee43f5cfee08300cedfcc96eedeaf87feddfc374eddfc22bedb2c3c1edb1d2a7edade1a8eda5a187ed91ee78ed7cb137ed59e490ed407c69ed2df6c2ed2437c2ed130f58ed0e53e8ed0877cdeced5662ecd60ad3ecd5c2e3ecc544e2ecc4d9d2ecc20f46ec80428fec72e51eec525c9cec48ca24ec480256ec37165fec327819ec30f334ec27e535ec00c663ebef1f77ebdb364bebda1abfebb09d95ebae5cc3eb839a84eb7388ebeb728879eb610345eb5b6847eb41d2c0eb2d15c7eb05f090eae4b782eacc32c9eac12a38eab87239eaa3013eea706860ea6b2033
  | 8, 46 => 0xf44d8a09f404cbbdf3f7ad9df3d1b8baf3bad892f3b2f301f3a67c16f376e7f6f372087bf364b1e3f33876cef326fbfff31502e5f3076d4cf2e91517f2e03642f2d80fa1f2bd344ff290e138f27f9943f2721ab8f26842d1f264f621f24233b1f21768ecf1e997d2f1b3c92ff185e6acf1720f80f16fa2b4f1696a56f14e659cf135b516f113f687f1121bbaf0fc4a45f0fa02bdf0f23eb9f0ef642cf0d7edb4f0ce499cf0c1f23ef0a4b356f09fd5d7f0974242f08ab4ddf05f71f0f027118ff00faab4f0071496eff5a609efeb13d3efe88ee1efc6b4fbef9b1310ef97b895ef7e81bcef49ee1fef347e6aef283debef27deecef1d95d8eef41ba2eeea6fed
  | 8, 47 => 0xf9588d90f9472a79f9253858f91d29b3f90e0636f8eb268ff8ce76acf8a4a39ff8a2b054f89c408bf88933b6f886cad6f8718d19f8538ea7f84c6383f8497669f83f5917f8276c87f80c4338f7f8a05af7e426bcf7ce67cdf7c7d91cf7c60993f7be78c2f7bdf99af7ba90c6f7a5f18df78595cbf78485d0f76fc6e1f769effaf7328187f7210c8cf701856af6f8383cf6f0d36bf6ea11d2f6bac2daf69c475cf68967f1f67ba18df6526097f63beb37f62462b9f60fdacbf608995ff5fd1428f5bb36e1f5b0c56cf59009adf575f713f5741c43f5563165f54f1660f54c4c5af54554d8f5435f11f4fcdcc7f4ea3e47f4d53b27f4d3bca8f4b9aa0ef46106d9
  | 8, 48 => 0xff236e5dff1b2f7cff1600c5ff026948fed3100dfed229b9fed01455fecdbb72fe96f858fe90be62fe658d87fe4ba1dcfe3dd6a6fe1feb1dfe02d276fde28adcfdc4a432fd9c6aa0fd5c31f4fd4fe890fd4334cafd250e4ffd0b7e07fcd11233fcc0e167fcaf72d9fc9fe4effc679d45fc5a9863fc5978d2fc20b0b3fc13b5fefc124f1bfc080552fbf02cf8fbeb7299fbc28351fbc20912fbbb821ffba678c4fb83a109fb5eea13fb3064dbfb2ae213fb169af7fb111f9dfaea3f8cfacda5fdfacb09b5fac94133fab4cb48faa106b5fa99fb2dfa8d77a8fa87bb87fa59e08efa55450efa45b17ef9faffa6f9f41b03f9e63547f9d82418f9b80521f9745d1d
  | 8, 49 => 0xffd9e8f8ffd52eb8ffa4205eff96285dff8c308fff8200d1ff7d5876ff7b051cff5b772bff4d86f3ff42641cff3e1974ff360290ff311466
  | 9, 0 => 0x113f09bd1134d98b10b71541102bab53100673930fed338f0fd78a7a0f3fa5900e65393f0e5596ce0e44058c0e3257d80e0815b50dd52f760d3268a60d0bb3830cf079e20c9e75990c7bb71d0c7b48040c425ce80c2409300c1163090bfe0a830be3b0380bbf9b690b2d4dd00b0609310afc833e0af4115b0ab35a530a6194db0a616f0f0a39349c0a311e9e0a1fa6d609ba04ca099b0cec0968008108ef394508a4095e08013f87072dabad0711a0aa067efe5e05dedabf04d9263804c0635404b6598804a8654f0487c30203b7b6530383e8be034b3afc0335e21d029f3d0302320f3201dbcf0801b0f80c011ae94c00ddf2a300d5075b00d286c10028e6e6
  | 9, 1 => 0x21467f8a20d53b2f20d44a15206ccf5c1ff5d5fc1f7b8ed61f598dcd1f233dd11f1ecd9e1e0386531dedaf2f1de811f31d4925861d1de21f1d0757211cf51ab41ca7503e1c4f9d401bf02e491b7a5e6c1b7555841b427a201b2c93f61afe2ed51ae7ca621ad4e0f81a58fdec1a3a788b1a017ca419cec22119271a21191da0511915790f1907f9a918d249fc18c9b76418a4f3601859c3791810481517db585f17beeb92179e92531795e89717371562170559b116f31e5215ecdf7b158474001487308f1472233314711596143d7d1d13d5d67113bca93a13b6b7da13ab5aa213741cbf13172ba712f68416127e08431247a9f011f9607711ccda2b118e5e79
  | 9, 2 => 0x2f30908e2ecb0af82e8161812e4d59812e33970b2de250752ddbe40d2ddbcebc2dbc729b2d504eb02d32151f2cd39c3a2cc59c1c2cabd3252c82af0a2c54b4db2b7606152b6edaf12b61d0852b4e1fdd2b3df0042b29751f2ad9f8932a8bda8b2a709c152a4383fa2a3916b629f9383f29c14690299e18fb2946da272921fb7f28d33cda28cb332a28c96274281f54352814235927792648277001772768b492271d84ab26eccf7d267370942656a6052629e4ba2603f20d25f5452f25ebc9f825782acd256c840d2517b5a02500638c247054db244a9f0e2406283b238643e1233b13fa232c4b1423013e4f224ab559222e065121fceae321a537e52152b306
  | 9, 3 => 0x3d99bdd93d9880a53d4653de3d2f19f03d01460f3be9bda23bcf720f3bba9d363ba34caa3b975d6c3b22e05c3b20fb1d3aea5bdc3aaac2cc3a7f93923a6348c13958a0f33956327f394fb8b438fc484438e1339038c2027b38bbdbcc3856a68637ea860537c0aa7337b4ecbb378ef45c37839df33720d79136dd761936b8da2f3674907336703f89366502913644442c360b263135b090af357e1dd83553e8c13517af4534f2412834ea464934c5f95134241de43420a59d3415ef49340a2dc333ac83ab32fc606632f7a6263261d37b326090e231df732031ce1ffe31aa4f8031a6910531604e143157935131086d2130f8a76830eda8cc30c8194d2f749ad8
  | 9, 4 => 0x4b86e4eb49d0dfe649b3ae9c4999d4f84979bcf248c49ed048812873485d335648262bfc47f1495e4729fcca4719203d47135003470c16e747007dc246b54ddb46ab6fb4463cde9f45f9fe4745f2116545af4082454ab35b4518904744fac76444e8ce4a44bce07c44a1f912449b0c7f4487ef4e447cc9884464ac9d445c257544542e9c43ff70dd43fc7b9e43a0521e4387ae154299077f4273a13c4253599642393a3b42178d9641bedf3841b74a9a416b83fa411db98440fbaa5140c7e70740c6068640bb7374405751c5404f1c0b402b00353fd8e4e73fcc2e533ef803273ee9460a3ea9d6383e95daab3e89d54b3e7de5923e56a3be3e25d6b23de0fba8
  | 9, 5 => 0x5895d9fb586cdc5d5843cc14581c4e6f576eb8d45726bd8c5709eed656f672fe5677e95655eec6f455dc0d5c558a0913554859df550f72be54f5f61854b6e61f5457cbee5450c69a5401933953f686ff53dfbbc253af9a6d53a138d55341743e533d683053294e9153064a7252c7434052af1d6a5288adbf51e8ca4851bf7e8d5169f3c25146eedb512cdc4150db4ec850cb1e2150b08bd550a5f51e50361d054fb656414f23b3f54f1cdfd54efbd6594ef8d9b44edcff114ec859be4ea4dd984df918df4dd208524dd07a924d7bc6a14d38e2494cd521b84c976bcf4c7f976f4c7d4ff24c6c48434c5ceaee4c439c554c197ce34be66abd4be5c7424b8bd086
  | 9, 6 => 0x6486d2e863e0daa363d5964c6392453d632cf8986325c53d63203f7e631487cc62e4a82462df2e22628b0a7162877b246256236e6201296261c4ca0961b33794619d587e6176ff936169ebdc61437d3a611f4c9560e2837260de9ed760a107d4607c14dc5fe8db155fdeb1cc5fc8c0f25faa0f485f63f7835f32171b5f0070025ed814615e76f40d5e2e4b655e2929975e1eb8b15e11e0ef5e10b92b5dd176995cd9d4965ccc07455c7870785c24bd5f5c09abb45bbbe13e5b642e405b5f44915b5de9415b2f269c5b12b95a5adb6bd75abc8ed05ab1743c5a45f78f5a3189ca5a181b2459f2f1e859e3bf5459abfaa3598c0c5659287c475913172258b64397
  | 9, 7 => 0x71246430710483e8704ce451702113af6ffad12e6fef46af6fe334a96fd30a5a6f946be76f8c921b6f7206b36efb5b9c6ed6db286ecbe70b6e9f6f316e3421c46de8f1dd6ddf9bf86dd68e346dc9ac696da7df5b6d24b2e96c3fb0cc6c2af9786c17de8e6c077a0e6be59fe46bdfc9916bb40d5d6ba28d866ba066106b84290b6b6945db6b5baa416aad1ab56a629c2a69ccab8169a5c55e69a020e9699123f1698745fb691c354e691b86d66905f1de68f1dad0687be4eb686b79bd683a42c967fd978d67c38335673a5976670c27f9669917df668492776673a3f36656b4966633c4bb65a647a865a3f96a653fc32e6517d370650d018564fe0ced64ac708d
  | 9, 8 => 0x7cd1c3137c9ce0757c7bfde17c5139427be6454e7be224367bcd98a97ba151157b71e4607b5706cb7b4f81ea7b34b1e67ae03e117a915ed17a75bc687a72d5957a6767ee7a37b46479eac4a479ded0d179d4c5a2796de2c778eb9e8978e4da72789c2ad6786d81a277fa70a877e6dbea7761408c76f5200b76994852764b401b75fbfdc075a33844759d1f7e758707e37583527675799391756a51b37551ef977506df3b7502e8dc74c0da70748f851c7470eef17432ac4a740fc3807403846073f5bfea73f509d673f2d57473c806ee73c1630273a171a7739aba4d737e3fee7377405772cfc40772c83cac728c92bf71747ada716e180b7135a93b712eded3
  | 9, 9 => 0x89cbc85889a8055589836acb89627d36890870db88f05b9888abd623888b5770887fc31787e9704487ccc0a2879fc4ff875b116a86ca8c4986aee92a869920c386979b8586855153863e8dca85c35f4885b9e68085629b128552cf178538b80284e1b41c848e73398487b30c84833e2e8478af1884666be084554d6184526fe484515c62840c8e9783e4fb9b8379858d8335bccb82ac50fc8262ca9e82275db881bb008381a96b4a8198f292818bfdde8137bedb80f8674380a51c8f80761e008059a252802bb5fe802baf918028538a7fd0a08c7f4e6f717f4d59737f3218677e5a618e7e582d197e439ce07df89e587dbe67387db75c1f7d64fb7a7d0fb15e
  | 9, 10 => 0x99e605dd99ac6d4999a889eb9980045f9953801d9944ebcf98f5a3e5989d9a299856c76d980b97869808734f97a6bbfa973ed5bb971b78fa9709bc7b96dc0b259690db3e964c4d8f963b0b6e95f65e1195beaa3695a5e402959bb70b9528a69194c2039893ef512a93c248b2939b4d909357cf139315d877927494e292271bc3916cbbed912b77e290be5f349089b001904481bd8e6174548e5e09e08e348ba58e00993f8d8d8c8c8d6e6b038d61daae8d3fc2168cf5db518ce80f188cdbc8b78cc56b798cb9dfe38ca08ee28c8708778bfe1f158bf9ac1f8bf3a3308bd5dd3d8af104c38a958e2e8a9186828a9159db8a5b20f58a4c21108a4aabf08a31c075
  | 9, 11 => 0xa68edadea657a704a6132c8fa57b97f7a5743e0ea568d723a523e742a50cc8eba4fecca0a47ea171a466817da437ec8aa3bc95ada3bc08eda3a881ada38f0294a2fc6048a2ef80a5a2dc573ea2c55693a28609e4a2856c09a249709ba22ad984a1f93924a1893cd7a1482c59a1227608a11c5befa07cc436a0588d7ca0580e3aa02f27bea021173aa01ea3699fc5eb309f637cd09ef48d4c9ea3e7219ea399339e7fec509e6b37349e3da5289e2ebeaa9deff6499dac62129d99e6009d7dd3be9d74f3089d62240a9d61322b9d4346a79cf57c319ced26b39c9dc9339c9227ce9c6b79419c2db8489c1f29b89b892cab9b8332a39b2729919a24df7599ff835d
  | 9, 12 => 0xb12b8a76b0ba412eb04c4683b035944eb021488aafe6373aaf424810af3f84e6af262ccdaf21b495af1936ebaec60e88ae42d19aadd2a1dcadb40031adac1f9dad2b887facb3705eaca2e0ceac905a35ac857047ac77cf1bac46759bac0707d9ac03c689abf43e2fabdbde47abb93d63ab8343f3ab618a65ab52f806ab44df69ab0ab3ffaae29b29aaab0016aa8f5ebaaa29230baa2703f5a9e30e3aa9dff4fea9dcb0daa9cd6521a997de53a91c8608a9167427a8cc9694a87d0737a8554d26a8249728a80ac0dea7f8b90fa7d6ccb2a7be2d6aa7b45779a7ac2611a787170ba77f19b4a77b5b1ea7451c10a7024aefa6fd7469a6def6c5a6c36e48a69ea38a
  | 9, 13 => 0xbf9d92d7bf203be4bef8022bbeaa9bedbe91cc00be9151c1be868e8abe539c6cbe46a967be11b714bddcf81dbd6992a0bd63fd8fbd248dbdbcd15b43bccd30b3bca76cc7bc8200ccbc6e877dbbe65413bb9c2f88bb73ec4ebb66a200bb20f5dbbaf6b536bacef192bac7e909ba0e3229ba094e04b9fa876cb91e934cb8df237ab8c5c946b89f86c5b88bf100b865ba70b82aea57b7d1bc2ab7c26ea2b784314fb7304f88b6c6f64cb6b32e84b681ee9cb60fdbd3b5f3d32ab56d54dab54ee1f2b5416367b4d74d15b3ace74fb3a73663b382bb9bb36f1e86b359fd8cb29f7debb295fdaab24d61c8b1db0aecb1c03c6db1b9b89cb1aaea36b1835a13b148f2b8
  | 9, 14 => 0xcba8c04dcb9ed109cb510693cb150cd0cb016cf9caf95395caf439b9cacc134fcaada87dcaa8a944ca247a61c9d952acc96d9aafc93813c2c9124c53c88e04d1c87457efc807aeddc8056c20c7cb81c7c7b2b977c78ef939c77828bdc749d4ecc71efc48c6961c3bc576efb6c569f64bc546c45ec5239a4bc4b79624c49695d0c4950cafc431160cc401c7bcc3c94e1ec3bd1dcbc397ce49c35c2706c31a71ffc2d407efc289f395c2838668c25b793ec24ca125c24a4dcbc24687fbc237ef4cc21dd314c21a021ac2104f46c2054b3fc1947f05c1905420c1875fcec0b3f1c0c0b1d38bc077ca72c0722be1c05ae385c04ea55bc01f313fc003a5cbbfb875e4
  | 9, 15 => 0xd9c0e074d98d70dfd958354cd8f4014fd8c5c4c7d8bf007fd8a178c2d8671f8cd86398a7d844d6e2d76b586dd744e4e4d7381921d70629ebd6e75f14d6d9413cd67b3e93d64c5e49d63be9efd619b7ccd5a5735dd5933683d5712a83d56e1b5dd548069cd530aa74d4e71ac7d4324ea5d4255eacd4029aa7d37d19fcd355a870d3360f72d303e22ad2ef6187d2ef3c3dd2e7ae7fd2cc32a8d287de5fd259793ed20dbb21d1dbef12d1747ff5d170931fd15cc70dd12bc040d0fbd98dd0e7badcd0a58c92d029e595cfdf608bcf7e006acf539ec1cef34ac7cee4c0d7ce8e6200ce4b81e8cdfdc547cdbbc35dcd57b696ccf3707dccaea0ebcc8c9805cbf8a2e1
  | 9, 16 => 0xe63fcae9e608f39de5b9764de5b3348ae5a8a3eae58ee174e55b2d78e548998ee517bd04e50eb8e6e4f1973be4ee52bee4b8fe11e48b24f7e47b830ae455582fe3df483ae3db6be9e3db12a0e3d1c3e4e376daf3e332d417e2b31bb3e2699555e1c4157ce1b418c1e1a07cc2e191a92de15f0775e0ad28e6e04b7191dffc3c88dff6d8e6dfae7212df995cf2df632782df56bf14df37e109df333469df1bbf59ded08536de94ef80de8ea551de43756ade2301cddde4342cddacad71dd74c14ddd5b127fdd2676c2dcdb46dbdcae7700dca902eadbd788e8db8f2f5ddb5e7a68db1f1e4fdafe6b30dad65516da3e4308da3bba91da272f0ed9d8a0c6d9ce1a0c
  | 9, 17 => 0xf2bd4e2bf284aa95f23c1a87f22cf797f1f69549f1ebe716f1d22cccf1551f9cf11ca230f0ff5471f0cb414af0c94cbff0ba74d0f08bbb4af0556a5ff03c7df9f023cf4befca8a3fef602a22ef5bd6afef56e089ef463ff4eeed9b24eeb4e51bee83d771ee68f259ee43f5cfee142498ee0749a0edffee25edf6b044ede3383aedcb83aced6a34ebed58b0b2ed538c8ded4cb68cecd6816eec7a960eec72f9aeec49cb77ebe7f3c2ebca39d2eb9a0147eb6e52dfea77234bea6b2033ea52f08fea4731e0ea223b9ae9fee090e9cc8198e9c1df5de9c11186e98b3448e9764001e955a311e9517716e90b13e1e8207ce3e7919837e7484ecae682d354e656814d
  | 9, 18 => 0xff80445aff4ee851fef6a1a8fea82cddfe1aa226fdb15c56fd6c77f0fd4d5bcefd1fef06fcfd74c7fcabf12afc6e4f15fc305029fbd7cab9fbaf7905fb9dadddfb8c9ad2fb7f6cb6fb443382faea3f8cfad91c3efa9c1a9bfa3b72c5fa04b06ef9eda84ff9ceeba5f9ba545cf995f551f96c2465f9124805f87903edf869ea7bf8213c27f7e6f7f4f7705476f765a583f7604eb5f7114f97f6f21f12f6cfe251f6b1a46cf688217bf67dde08f5fca222f5d3b31ff5d284e5f589f083f4ea3e47f4e5aef1f4d53b27f4a87c20f49bda99f446927ff41eeeaaf3f7ad9df3ce2ea3f3478ea9f333378cf2d2750b
  | 10, 0 => 0xfbb07c3ff98822def7e6f7f4ddcd7784d54d50f2cd087d4bc56e85b2c2f82f95be137c31b777c4cfb398956eb34acaf8b2f317faac905a35aa1797799222e77085e9baae7b9511f56aa615616992b6f763e0daa3475dbbe84328eb013f2081f13d421e4436c21e23343d60ba31caa44b2efa42272eaf12402a92cbe4227957f719d9378515d5932112859ef011f2fca40542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21090001503814304001c03240e304000dd20412304000160080e3020001504814302000000000000c001c03141230200059028d4304000160080a304000004000e2060001503814302000000000000a001c03140e3020000026514207001150180e302000000000e100000000640e2060001600806302000000000a1090000000002103000000000000800000000000038641e054144048641e05414402000000000a10100000000000008641e354d44028641e354d4404874c0068c1404874c0068c14020000000012101
  | 1 => 0x5802207000000481620700000164d420600000058c0206000000000210000099048143020000000816206000000080a2070009903814302000000381420400000054022070000002816207000000580220600016600c930400000434022060000006412206001c0464d5302001c9630163040005d3001230400000048d42020000000016109000020280e30400000000121000000025416207000000000210b000160080e304000000000000500000000161030001632412304001c06151530200016008123020000000000001
  | 2 => 0x1c9354d43040000060149207001d8324023040000000012109000000000a103000020281230400016304c03040000042480207001d8314023020000002812207000000381220600059048d430400000450022070001e164c030400016008123040000000006103000002001220700016304c030200015048143040011d35402302001c03241230400019028d4304000000000000900000434c02060000005900206000c960109304000000001210300195058c93040000045514207000000001610000000000000070000005909207
  | 3 => 0x20381230200000000000040000036514207000000580e20600019048d43040000201812302000c560105302000020180e30200059048d430200019048d43020000000000006000000580a20700016601093040000040500207000000590d2060000000006109000000000000200019018d4302001d842402304000000441020700000068c92040000000812207000004240220700000460022060005d30012306000002541220700000009142070001e354d43020001e354d43040000004814204000d5008d43040000203812304
  | 4 => 0x109600c9304000dd2540e304000000581220700059008d430400099048d43040001e464d4302000003641420700000424122070000004802207000003000e2060005d3600230200000454022070001d069093040011d6500e302000000280220700119018d430200195600c930400119028d43040005d06915304000000080e2060001d0690530200000454162070000060115207000006010920700000354d42060001645402302001950590d30200000250122070001e164c030600115600c530200000064d4206000c903812304
  | 5 => 0x36002206000dd254123040000000002101000c0068c1302000000651420700095600c9304000000008010300000165142070019560105302001d8414023020000005416207000003001220600016324023040001603812302000000000a10b0001601812302000000000e10b0000016416207000160180e302000160280e304000c13001230200000054142070011d154023020000045514206000d5008d43020000005812206000000000e10100016601053020009d068c53020011d354d4302000001650020700099008d4302
  | 6 => 0x1c04140e30200016164c0304000002540a20700000008162070001d068c930400016364813040001d068c530200000029142070001e0541430400099008d43040019505905302001150080e3020018d60109304001cd4540e3020001e054143020001603812304000004500a2070011500806302000000001210b0011d3540630200000008122060001602812304000c13001230400000435152060001e064d4304001c145402302001c0464553020001e064d43020011d32402304000c0068c13040001e464d4304001c04240e304
  | 7 => 0x40012206000000691520200099048d4302000d5018d4302000d5028d43040000a03812304000004240a207001c0464c9304001c06351530200059008d430200016164c0306000002548020700099018d43020001e164d4304000004540a207000164540e30200000254022070000005012207000004340e206000002640e20600016600c53020001645406302000000500a207000c1454c03020019505901302000060381230200119008d430400016464c9304001c0364953040009d3600230400000240162070010d600c9304
  | 8 => 0x812204000000180e2020000030402202000000590d2040011d0540e3020000060151207001cd4240e304000d5048d430400000260022070011d05406302000004350c2060011d05414302000dd25402304000003001220200119600c9304000002009420700119008d4302000163240e30400000048d42060000064016207000004541220700000054122070001e164d43020001e264d4304000000588020700000464d420600000264d42060000025002207000000540a2070011d1540e302000d5048d4302000c900812304
  | 9 => 0x28d420400000058c5202000000080e202000003249520400000304c0202000000541220400000000d4106000000081220200000600c9204000000585520200000000d51060000045402202000000000210600000464d4204000000001610600000435152020000000016107000000481420600000058122020000000014107000006550d20200000601092040000035406202000003540a20400000354d4202000000000000b00000058c9204000000080e204000000080a204000000381220200000054022020000000806202
  | 10 => 0x580e20200000000c01060000043402204000001540e2020000000115107000002540e2040000001812202000000581220400000058062020000000002107000000001210700000058d52020000006901204000004641420200000354122020000036002204000000280e2040000000080107000006500220600000058812040000043406202000003240e2040000043402202000003540e20200000464c0204000003540e204000004249520400000001091070000025402204000003645520200000464c12040000036495204
  | 11 => 0x580a2040000004814207000003040e20600000164d420400000454c120200000001001070000005841202000000590920400000464d5202000004140220200000464d52040000004814202000000000e10600000304c02040000032402204000000541220600000064d42020000005802202000004040a207000000381420200000058022040000003812204000000010d106000006010520200000164d42020000063515202000004340e2020000015412202000000000a10700000600c520200000264d420400000064d4204
  | 12 => 0x151060000000101106000003041520600000264d42020000060016206000000001410400000424c92040000046455202000000001210600000264142060000046002207000000540a2040000005406202000000600e202000004040a20400000204122070000045415202000000580e20400000058d52040000000095107000003040620200000000c010200000454c9204000000591520700000054142040000010412202000003140e202000000590020700000059152020000000114107000004041220700000000c1106
  | 13 => 0x464d420200000008d4206000000601220700000058c120200000048d42040000065501202000000010110700000254122040000046415202000003040a2040000005414202000000008110700000654c9204000000281220400000324122040000005402204000003641420200000354122040000000006100000003041520400000434d52020000005895204000000540e2040000040402202000000540e202000004040e2040000000115106000003040e20200000164c0206000004140e20200000069092040000030402204
  | 14 => 0x3140220200000058c0204000004040220600000304122020000005905202000004540e20200000068d52040000060016202000000690120200000008d42020000065002207000004040e2020000045402204000000001510700000424022040000026414202000003141220200000001511070000040406202000004340e2040000005815202000000590d2020000030412206000006500220400000008d42040000000100106000003540220400000464c92040000040415204000004340a204000003040e20400000354d4204
  | 15 => 0x454d520200000068d520200000304c0206000000690d204000000600e2060000006895204000000540220600000054142060000030412204000002040e20400000464c0202000004145520200000434d52040000063016202000006500e204000004351520400000000d41040000005901202000004649520400000654c020200000654c020400000058152070000006915204000003641520200000404152020000036441202000003241520400000164c0204000003540220600000464c520200000054122020000036002202
  | 16 => 0x4540220600000324d52040000063016204000003041520200000354022020000036415204000006151520200000000c5100000006500e206000003145520200000654c020600000058d5206000000590120600000204122040000065002202000006250d2040000006905202000000681520200000059152040000006815204000003648120400000068c5202000000600e20400000624d5204000004641520400000058c0202000001040e202000004240e2040000045455202000006500e20200000414c52020000045406202
  | 17 => 0x3540e206000004040e206000006001620700000404c920400000464c1202000000581520600000650122070000046414204000004540e204000000591520600000018d420200000454412020000040402207000003001220400000304022060000046441202000004540a20400000434c52020000015402202000006051520200000454c5202000001641520200000264152040000000141106000004040220400000434c92040000005815204000000681520600000000d4102000000685520200000058c1204000000690d202
  | 18 => 0x115102000000010110400000000021020000000016104000000001210200000454d5204000000001010700000001411070000063016206000000540e20600000454c0202000004540e20600000000091070000060016204000000381420600000068c120400000059012040000063509204000000010c1060000005881207000000011410600000354122060000005901207000000001110700000058c12060000036414204000000589520700000068c12020000046481204000000014910700000655052020000040415206
  | 19 => 0x61020000000109104000000001410200000000d5102000000005510200000000411020000000015104000000010d104000000011510400000000c11040000000014106000000001510200000000c5102000000000e102000000009510400000000c010400000000c91040000000105102000000000a10400000000c1102000000010d10200000000d5104000000000e10400000000811040000000016102000000001210400000001011020000000002104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 52 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2405020070180500c0400c0200400
  | 7, 0 => 0x941709023088210801f0781d0701b068190001805c160281505013000120441003c0e0340c02c0a
  | 7, 1 => 0xf43c0ec3a0e4380dc360d4340cc130b4320283104c300bc090280b0b81f0b42c0ac2a0a42809c26
  | 7, 2 => 0x13c4e028061344c12c210244a124480680a0602911c46094450800c1104310824104400283f02c3e
  | 7, 3 => 0x1846016c5f0800b1783d174051705416c331485a080591605615c561545414c25148510300a02850
  | 7, 4 => 0x1d04a024731c8551c4701bc551b80f1b46c1246b1080b1a863028691a067198301946418c3a1885d
  | 7, 5 => 0x20841204800002b1fc2b02c7e0187d1180a0a87c1ec7a02c4204c2504c791e077028761d42b16c4b
  | 7, 6 => 0x258951bc9424c92244900908f2388d0288c0740c22c4522889028880948706425218452148420c43
  | 7, 7 => 0x294a426ca30547b014a22847a16ca027c9e2745b270401dc1f1bc9b1d89a264980449724c8e23406
  | 7, 8 => 0x2b8432b4052b00a2ac612a8602a40611405028a81fc41104a71cc7f2941316c4303c251085a118a6
  | 7, 9 => 0x104002e0051b41f1045c0acb72d8a52d42b2d05b030b32c80512088014b11d46f12cac2c00a2bc0c
  | 7, 10 => 0x3cc4094c130c450145011429228c21f09a1f4253045b300bf1d47c028be2f4bc2ec45028692e8b9
  | 7, 11 => 0x24cf3283c10806124ce33405330cb028252c0ca02c2432458320c711441114c621cc5294412ac42
  | 7, 12 => 0xacd8028450289c0ac050148816ccd0ac8c35c0b358d03544921cb1108b23500a34cd2344b2124d0
  | 7, 13 => 0x294e2090410c0c0124de124e137c0a154e037cde0a4dd370db2ec7e028252985b07cda364562d425
  | 7, 14 => 0x2c0f0c8453b8451a8473b4ec3acea07ca6334310940a3a43832ce839c113985b220e5390e307c6f
  | 7, 15 => 0x220253d8f5024b83d0f3094263c80c028cb0a4493c8bb114160902402cf13b0983c0583bc4109420
  | 7, 16 => 0x80061f0463fcfe3ec0a124253e824170e63f427358ae3f03f024fb094e6104fa1a0f90c0f82a8f7
  | 7, 17 => 0x4280f029094204529424264411040a1c10741824094000387241425411030c82540901400e60140a
  | 7, 18 => 0x14130a0004442903c694410f31c251449d3881f1c8db0290e434714310b0300a4200b2548722074
  | 7, 19 => 0x1085b2a91a4184146501285180ac0b45ca64580b04d152d0290ac153f51402425025131f89839512
  | 7, 20 => 0x11846c5803829
  | 8, 0 => 0x90a60012b4a92910528499270800902527499254904148d224842b4800547c41478050151d47042
  | 8, 1 => 0x171384dd360244901456205351a84101534124724cc0b4c86f03c0a1d5314c12f1f92e4b4094b033
  | 8, 2 => 0x5253b52147519454dd4407d430947c509414bd40029054fc412993e4f53c4a13b014414953a12539
  | 8, 3 => 0x560a155c055595555153015255440a5491e5455053c335394d1d0410251e5314a0142052d210814a
  | 8, 4 => 0x5854f4bc25125592308708029105601555f578050955d5715b2a95a49959519250153807c0950140
  | 8, 5 => 0x4c83602531014495a5684bd5a1d56748c3302c204f46f199312755e5980f5956458c250280553962
  | 8, 6 => 0x1441559745cd5f448094e04959c24585725c54f489125c16f4c8a15b9225b5605b0135ad6a0255f
  | 8, 7 => 0x1d52455c0a5e9795ad6a01561560360814c0f42b4c97847806481605dd764d555555755553c4b559
  | 8, 8 => 0x804902568015845a5675cd836092302c09604456017f5816f014491257e5cc255ad385c17d5f17b
  | 8, 9 => 0x4bc351080b09588025444f5610153b4912009456581871553261d4c0800960186609851bd3229575
  | 8, 10 => 0x650ed55993015920a4496456e4912f6418f638056358c0291f62d231bd8a4791f5cc41081892946b
  | 8, 11 => 0xfc205811f67d631253d1059e105590259d1d5316719b669995757265d220140a661974919611595
  | 8, 12 => 0x5a02509573644206943f6912468d6b5cd6f415236890655d6b4c445015616840a115314a9a011405
  | 8, 13 => 0x4d555593803009488090958e480fe6ad7f6a84153da9559a80d91e4c40569c206995748c2903d67
  | 8, 14 => 0x698001255e4952f109b25fc05155b1025b01bc49124b85455f6bdae1c84959dad124436b0494bd6f
  | 8, 15 => 0x7d394f5b7205b66380a6d532014c81718e5591e6d1620947e5a1b3565206715f491b2565b121d9c
  | 8, 16 => 0x59c206f0cb5b95e5712a03d8d53c051f8426e4056edba1d1b912449590095a4256e05c025326ddae
  | 8, 17 => 0x4d4415112049db801529701c01bd2249d3d5a9bf489be4bd3265c7e109bd5a98e5fc4356049105b2
  | 8, 18 => 0x660054b4b46009d599c365d83024410157f4c4414c80948975090091bdaa265c2221744bc0070462
  | 8, 19 => 0x5812f6a8626bcbf71c2403d596fdc66718c4cdc0541c5629c4631b416c8c104491f96a0286f4f534
  | 8, 20 => 0x58c05638050817c5a9974c5cd4c9cc015915785b72d5665d387293d025c9125484711f0951e72133
  | 8, 21 => 0x6440549c41489474e0254719747d57124331145c5c8094b47d02c09095c473d340952f59c2573961
  | 8, 22 => 0x5ac2457c751f93c029807553b1f91f125d4015726984174d6102820261d27459c740094d1730247c
  | 8, 23 => 0x7642502dd86e52d5717257d38495bf6e54b015d70283d1f9681051f4b19c0153155441759a35fd32
  | 8, 24 => 0x7780558d390a40f6713b65d2706409775dc6080555d620159776d2f018410cc0a51025031a6709da
  | 8, 25 => 0x75c2b491b4799655c9317957f790425384178de24e84918959785bf7119c5cde061c056394277c41
  | 8, 26 => 0x57d06745c46fde84dd8e67d5754163105307486f6fd2d1ac5c73041081d24c5e7125680153777849
  | 8, 27 => 0x4a8495fca5029735a87e7b06a561227ad562304901809555ea4b409025e447d6866596025637a55e
  | 8, 28 => 0x4c11c5a40c029f2044297c5f0015e06c9ef571727b9290ad24109ed638fe1d5384c44970d5812527
  | 8, 29 => 0x7b0095cc205b836554817d40f479eb67d587d13b51c6f0255f57945155555dd857cd5b4cdd852964
  | 8, 30 => 0x5fdf0124097dc09158495b9f66380912561720206d58a1f97f4896f73d62581381d57a4e5a879c09
  | 8, 31 => 0x16ca50294a559f9125571d4000156e1bd2a7e16a105475251e4ed5e515ee1bda5630755114a1d441
  | 8, 32 => 0x7fd8e5d8491d409511d27f9fd1240c67042025314e07e54433565fc3619c285fb531fa4ed821bd60
  | 8, 33 => 0x12535014497180a6d46f5cd2c1142b5880b55a0057d3d02c494917365d734bc0548d550255855c8c
  | 8, 34 => 0x801374795f2fd6e64a056b5245fd6e718f1109f6115a58116e7180a80e02488752991d4e20165c3d
  | 8, 35 => 0x7d81f5ac254a8415912f0fc6f1bd2a4b6077c849105a07696b61a0658dde53d774a0050958749133
  | 8, 36 => 0x42d21025314c5975cdc563411124a51d47c5f1926e52c71809741696947e026091d4bb57d8382106
  | 8, 37 => 0x8251f124055013755425015464bc254a12d1d5961f92682d2364958015da828757f935765de03d8e
  | 8, 38 => 0x5386a5616e83c75765a1090055e57353c6f7118350c09838056c20d024090fe0c678095f0055a005
  | 8, 39 => 0x125551060c518411a8aa491245e07d124cb4a933220a560d40025d60161002409809730912d79074
  | 8, 40 => 0x16db14c86f0fd6775db553d5359049568415896f419a071c1f685d0555581d59a559ad7414883521
  | 8, 41 => 0x21c7e6a1b21d56e029f462dd65cc75568550906f1882007c7e6b49d16da37c52d03000559cf02406
  | 8, 42 => 0x257174c062e088544754f9564c5b103dc66281303d9f54e131f6120812f019e25594a554498454f
  | 8, 43 => 0x1d54f7f56a691c04f41f609b56700f58522588567207502544172006d45b6c40571e150adb98519c
  | 8, 44 => 0x940647c131d40564c7e65c9d4d54b0292f0a449708cb5b8435618203033031735f049740254cc05
  | 8, 45 => 0x565270240a8612f4887567a066c1567f5634b02503c051c9da4a97385d391d5b74b61649d38205fd
  | 8, 46 => 0x559317412a6fd65025a54c9cc5652d7b820026191718647c5c568494de124dc0970805264414c52f
  | 8, 47 => 0x5fc6f729550154e8816b1061f1061e1d52316e1d47805025270287c87182685e886e1a1056869d1f
  | 8, 48 => 0x5a1405815e029630a5765621a4807512597015d1564054c8057315b230131252f4890c4a96056e12
  | 8, 49 => 0x4a8056313d125b51d5d00800a21d735894f631241f009125db679c04ed7c015ae71809024094c563
  | 8, 50 => 0x5556e4b1208699704c4904c204883c498207c824528098759774424125d25285b2e58e7e5342a849
  | 8, 51 => 0x8886b67c49105fa025035a58c16c1f5e956024496b9244796b47da207d5606555231bf6f0094c621
  | 8, 52 => 0x708096e19a0808c5ce237340929425884494152a55d7353d6a5fc416c820285b874a0a4c4090161d
  | 8, 53 => 0x4297f74c5c028755e8294a9cb295b18946b024196c99e025fa47a018919955405125686962365d99
  | 8, 54 => 0x751990246f4cd265c944116261d5680157357c490258e59dc05a8411d14f124a55856a5bd565a041
  | 8, 55 => 0x5dd0602c0a65c423f80b5a9b27a6264a92d771394e1cc48225094496ac81114454f5f34e47d7342b
  | 8, 56 => 0x53d2f72c49094a5126286d5f30149d6399f1053b53d3171a274c1d01256f5cd8e1055b56c4270005
  | 8, 57 => 0x585d07f20f59d6f4bc200262a4796f04c208a53d7915e0155b0a621125837a5637517a4dc4111425
  | 8, 58 => 0x8a4a6579206e5e1029c603d715ccb98b1c3014098ac8c5c4205b82b4142b6e1f686d671084988049
  | 8, 59 => 0x1087e4c42032dc72a87502e2d125ec2216971425584207f125835550252f580754e6194c46a47969
  | 8, 60 => 0x3c090803f4f5314a005015498986b5b05557db547a000806f69523791624c4056e5f1510090e00a
  | 8, 61 => 0x5616f0253102c0a58c095656e65db2125f08b91f298457bdd2489b5661437d53d7b42516d624f4ef
  | 8, 62 => 0x7aded2e15616c05449da02a3049134016258012f5bde48bd715b8091a809791b159db34e0755a420
  | 8, 63 => 0x8d0295522f0442508233488092ec417916a4ce3280099014758c4bb0804149d595cd9c0814632c20
  | 8, 64 => 0x815675a45c02d370e1977684202562749d85bd978dc058ca36859fe77e354f1976c9c07ad244cc09
  | 8, 65 => 0x811da4807e4cc0976c094dd454bcfe5e15716dc010978488a15a87c12559029264f5bf61d3302475
  | 8, 66 => 0x8180a1263a1a983505d057c7e124096380a0a639014314b56a5623826413014058dc096656b4f106
  | 8, 67 => 0x7611d4cd734f57c1bc495617659d57025d008049081275bd5e1bde481922024061263c125780263b
  | 8, 68 => 0x5cd568e9b06fd20125b2105a54c875025c0505a310627578134bdbf1263e8f58e6d46f6c80908133
  | 8, 69 => 0x25878484988c094dc7c61d6e589794c53712409780005a1c6558755659c081388fc5658c416156e
  | 8, 70 => 0x26225adc649d55701614916b5653d8356a7342008160001355b9571f8060a59702a2732d32839ef
  | 8, 71 => 0x15635d1734b4095b157845ab1f8728b54b57c139012309049095e41d449488421053555dfd1d475
  | 8, 72 => 0x7d5275a009790054893d1257c75138435380257c57c2965c0f221bf091380919f01409415d747d6b
  | 8, 73 => 0x12544490095bd3b4b03f6dc0a01641498755114465950511125bd520823257e0f8e04276449125a0
  | 8, 74 => 0x65c091bdae0255559c410264208182025d21257a6fc415b9227907e57d6f16d1f014055f16753c20
  | 8, 75 => 0x1bd572e0207f17f1d55d56d57495bf080255c87c4958b1fa1b6da32551558e1201258d0801f02487
  | 8, 76 => 0x4e1d01040b4d9b66197f6a80b8258d07de70954e1d52671a30792437e0204cc9d0255b579a25ad73
  | 8, 77 => 0x5598e6a193126437c95f651ca02df21a5a45e8757057f5a53c6300a0153d024331264412424028a6
  | 8, 78 => 0xf5871d0990f1b504d370f4a58b405029c15b98e4b5e45780a1242c6fd73839dc6a95f4984191409
  | 8, 79 => 0x66197096478d4415a16b575ad69d3b499a98895700049694204bc206685c63952919b41140989d94
  | 8, 80 => 0x1064b1258e1f8094c5635261c9299361de18b9629253b0158a1f8568993753c208b2484c5cf12409
  | 8, 81 => 0x89a3b5f18057d6e015315ad3783020091371d01f56d32001a957409274490293e6d93f1240c1f809
  | 8, 82 => 0x7992a5560b68da70256b0264c6d425025624c55b4cdb768d574c53865a078d5206b13f029561d40c
  | 8, 83 => 0x32cbb61d560946f04c9d88dc077d977e17c4de1d448054ee2f4c5c14d45c58c418b56b1247102565
  | 8, 84 => 0x4c53559d5f6fdc476e0b67c0c4f44159d6f4b45c03d8c9388c3f8111264d4aa070947e4fd6e01574
  | 8, 85 => 0x1255591167025208965055c2c72d050161b0256f93e205c52d109bf1243810409719bc5ad7c66187
  | 8, 86 => 0x5c9f4651d265d63014241d40561d731053d4bd374b0204c12d5c573845b20253107e118dc050191f
  | 8, 87 => 0x4e4050156b0013d6393360a511555f559d0510051f0755ade07404193c6a5ce506b0a6109625f05c
  | 8, 88 => 0x4f5b51d597584b4104059484111562125567c08102dc088c0511405015737e9295a96e4e4425c9c6
  | 8, 89 => 0x57e530812d4816e015584b5f85857c7453956013770057dd605ca524e0654d9a955420109555dd7f
  | 8, 90 => 0x8a6546bc058247502df791805809586680f7c620095ef4d148124057e16388523579e01bc0509005
  | 8, 91 => 0x8113a018941099f5a533106027cc090cc001242b56013105d295600024200291e0159e8998e0954f
  | 8, 92 => 0x58c099411c5894f105565fc7d04d24031c59196e125f1550091253455da20160404de14784903d6b
  | 8, 93 => 0x4b4095580a899d095e0455449002567693a0283d5a47e0280a014054c4494981383c495a02008005
  | 8, 94 => 0x10de160849555ee4aa4f6396a0904965dc5584405382c025615555f5a160478050a5225e80958133
  | 8, 95 => 0x5847501449024051bd246fd6008005105f76eda50ad237614366da57193d9492f67e56124097222f
  | 8, 96 => 0x16d3365a525c556124751242c12538671bb5562a6fe4f748410a47e7911e50e05960094d83f16da3
  | 8, 97 => 0x9656b1d5ca5cc0f5a137081c42e0136c5370252482c09045241263756c065a4092ec5b90d5516c05
  | 8, 98 => 0xa5971257302e5a02c385880974dbb07c13
  | 9, 0 => 0x9925d98e621044110661978051d660980751bc7597d8a97875510201265d5e8099725b0819f88d56
  | 9, 1 => 0x99a639793596c419846f55a5f992611d46f6293902555632656287597e5b0165e125550166410660
  | 9, 2 => 0x98405996709be6b4b26c5cc491be5e4ce6e4c66d9b1801d66b1066a99e5f98e6999e606d26801667
  | 9, 3 => 0x94499726b1d4059c87e980091d66f9d26162a63972639ce689ad9f9ca5d1d6689b19a578099c409
  | 9, 4 => 0x88e6f9740598d3998e769926b632609d52f9a2636084966a2397d2f58e5d981739927056e759c19e
  | 9, 5 => 0x9926388e5d7bc4988e74016689e26f9c2769e12f9c87e126609a12c6e6741067099274556651d677
  | 9, 6 => 0x1d59798c204c6649e405558759a26e026709b849974051d4057bc41981d29726b1f875104209dd73
  | 9, 7 => 0x5ce631be721d5330167098e761266e62a705a4751fa7a106239758a4d4419a805976769897a1265d
  | 9, 8 => 0x996759ba5f67a749825f97020026719aa7a9ec059aa7a88d7397c491d4059725c1d4410825c97582
  | 9, 9 => 0x972740265d67c419965c1262398e7b0827799e740252f1d58a9a27a1bc7597c059ba5e9da6c1266b
  | 9, 10 => 0x1d4099b00510678015ef982609ba5e9cd319d0200819a02449125d25ce709958a016679da6a9cc20
  | 9, 11 => 0x9ce5d9b95b1d66755a5c9b805104419d26c9dc099be6b55409978090266a1d5359825b0167b9ba6c
  | 9, 12 => 0x7be779726d4ce6e99a77104099ce719ee699ee6b98e679726a5cc7e126781266699a799e2735ea23
  | 9, 13 => 0x9806f9ba689e65c9ea6498d9a026799b4759b95e106659a12f9b80599e6310669985b94cd6998197
  | 9, 14 => 0x58c499be709b25c9955b1d5a5014419dc411d6701d6606d19a74a7b016651066d995449aa631d678
  | 9, 15 => 0x5566c9dd56980051d4099be63082609b8419718a9b27b630759e6729ba5d67a781d6604e4099aa63
  | 9, 16 => 0x9b27597e6d1fa7b9c2731fa799700588c75081b41be75980754c6789ba6a629820952c0825d9cc09
  | 9, 17 => 0x126799b25d99a5c1d409994059726e97e63976609ca23978059c9970266798e739ce771065b88d44
  | 9, 18 => 0x16619ce654be74628056e47e5a4209d66e9d65b975ef9b66296e620265c62a769dc059a6729cc05
  | 9, 19 => 0x97c499a8051d5559ddd29716904e749aa5d4ce785799e9ee5f10409015a5669339d420106789898a
  | 9, 20 => 0x9799f7be7798c4112533696617be7997809985ef0266e1066b0266e0253196c209b8756000998049
  | 9, 21 => 0x96e721d420106759c26498e5c9840512674972689ca651d5311f86f9cc0560a5c9bc419ca7a9c849
  | 9, 22 => 0x1fa789727a986799ca5d56c756684199e7098d97105399d66f9ac419bc759986f9a0050265c1d405
  | 9, 23 => 0x9ddef555ef9d66a9c8091d40a9dd5e9ba239ea65996709ad8c9d8499e2629ee780826b4ce759e963
  | 9, 24 => 0x9a15596c415a40988e6c9b8057be790255e98c20976754be609be6e104759752c10668986654ce5c
  | 9, 25 => 0x1d5311d5a59b6649798088e749bc411be709a667981ef5127b98d3502a769827599a641fa7655a79
  | 9, 26 => 0x55a6099a7a7bc13985561d4419be7667c75094090259a67c415ce651fa5d97e639c005971ef10673
  | 9, 27 => 0x9e8059ac059ac414c4499a6239da799b66d9b66a1067a998209947e6d0099a57a1f84988e5d99a66
  | 9, 28 => 0x9e82099669016629a25d9944101409025634e44199d9a9a8499740966a6d9966156c20016659ba65
  | 9, 29 => 0x106679d27a0826704c491266d026604b0494d65b02405556651bc759bc09014059d99a9b98a63169
  | 9, 30 => 0x1d669981310246f9ca5d9c4416000957a669a9b95ce6e602744cc2596e7a99441990759a87597c6f
  | 9, 31 => 0x7be6d9d531696651f9739999f9ee6a094411253398c419da67986789b65b998751fa6e0165c9840a
  | 9, 32 => 0x9965c1266298e5e9a677988099e59a1040967a6799a6e9967b9b6681d4759b0419e0759a59a9dc05
  | 9, 33 => 0x82719e269975ef9bc49016674be65026694e6759e25c99a796e66f98a6e9907e9b54466a6101663
  | 9, 34 => 0x9a005096749b99a979561065e57a7b9966301475748759de619e1339c80a9918a4be6d9ee5d1bd9a
  | 9, 35 => 0x9e66c1d58a9d80998e6e1bc251d65d97c056d25d9765e9e52f65e639ae799bc491265d9dd7a4d555
  | 9, 36 => 0x97e634c67a1d44196e621d40a126710266c125821d667999739ba5f016609c0209d956106766958a
  | 9, 37 => 0x26b1bc4998a739927a6282097c0967a6b96e659ae624c65d0246f5ce5f6027398274
  | 10, 0 => 0x1bc6f1046f1f86f1f86f1d46f1d46f1047e1d46f1d46f1bc7e1f86f1f86f1f87e1d4411f87e1f87e
  | 10, 1 => 0x6f1bc411bc7e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 10 s ws hint
  | 3 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 10 s ws hint
  | 5 => checkCutEntry dom_98 roots_98 4 s ws hint
  | 6 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 7 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 8 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 9 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 10 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 11 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 12 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_98 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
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
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
private theorem z7_112 : ∀ i, 112 ≤ i → i < 123 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 112 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 123 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112)))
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
private theorem z8_480 : ∀ i, 480 ≤ i → i < 481 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 480 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 481 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split (range_split z8_240 z8_256) (range_split z8_272 z8_288)) (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352))) (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)) (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)))))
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
private theorem z9_80 : ∀ i, 80 ≤ i → i < 96 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_96 : ∀ i, 96 ≤ i → i < 112 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_112 : ∀ i, 112 ≤ i → i < 128 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_128 : ∀ i, 128 ≤ i → i < 144 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_144 : ∀ i, 144 ≤ i → i < 160 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_160 : ∀ i, 160 ≤ i → i < 176 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_176 : ∀ i, 176 ≤ i → i < 192 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_192 : ∀ i, 192 ≤ i → i < 208 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_208 : ∀ i, 208 ≤ i → i < 213 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 208 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 213 → Z 9 i = true := (range_split (range_split (range_split z9_0 (range_split z9_16 z9_32)) (range_split (range_split z9_48 z9_64) (range_split z9_80 z9_96))) (range_split (range_split z9_112 (range_split z9_128 z9_144)) (range_split (range_split z9_160 z9_176) (range_split z9_192 z9_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 16 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_16 : ∀ i, 16 ≤ i → i < 21 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 5 16 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 21 → Z 10 i = true := (range_split z10_0 z10_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938448945782232967601516544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [17, 16]⟩], 18⟩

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

end PEqualNP.Outside.V_meta_112093__k12_aux

theorem PEqualNP.Outside.V_meta_112093__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938448945782232967601516544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938448945782232967601516544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112093__k12_aux.upper, PEqualNP.Outside.V_meta_112093__k12_aux.lower⟩
