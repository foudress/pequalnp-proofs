import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105811__k11_aux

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

def dom_116 : Nat := 0x110011001100110011001100110011
def goal_116 : Nat := 0xfffffffff0f00000ffff000000000000fffffffff0f00000ffff000000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffffffffff00ff008800880000000000ffffffffff00ff008800880000000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffffc0ffc0c000c00000000000ffffffffffc0ffc0c000c00000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffffff0f0c0c0ffff000000000000fffffffff0f0c0c0ffff000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff0ff00ffff000000000000fffffffffff0ff00ffff000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffffc0ffc0c800c80000000000ffffffffffc0ffc0c800c80000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffff00ff00ffff880000000000ffffffffff00ff00ffff880000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffff0ffc0ffffc00000000000fffffffffff0ffc0ffffc00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffff0ffc0ffffc80000000000fffffffffff0ffc0ffffc80000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_116
def pairsG : List (Nat × Nat) := [(16, 48), (20, 52), (20, 84), (32, 48), (32, 96), (36, 52), (36, 100), (64, 96), (68, 84), (68, 100), (80, 84), (80, 112)]
def r1sG : List Nat := [16, 20, 20, 32, 32, 36, 36, 64, 68, 68, 80, 80]
def r2sG : List Nat := [48, 52, 84, 48, 96, 52, 100, 96, 84, 100, 84, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [39669464326192, 74921750573152]
def xsM : List Nat := roots_116.map (· &&& dom_116)
def goalM : Nat := goal_116 &&& dom_116
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaa8f48d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x880088000000000088008800000004400000044000000440000004400020002000200020002000200020002110011001100110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 117 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x78c07366f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafbd2f766fd4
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_116 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_116 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_116 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_116 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_116 roots_116 goal_116 5 := by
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

theorem low_116 : Lower dom_116 roots_116 goal_116 5 := S_116.noCircuit

namespace S_107
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 43), (11, 75), (32, 96), (33, 97), (34, 98), (35, 43), (35, 99), (40, 104), (41, 43), (41, 105), (42, 43), (42, 106), (64, 72), (64, 96), (65, 73), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99)]
def r1sG : List Nat := [8, 9, 10, 11, 11, 32, 33, 34, 35, 35, 40, 41, 41, 42, 42, 64, 64, 65, 65, 66, 66, 67, 67]
def r2sG : List Nat := [72, 73, 74, 43, 75, 96, 97, 98, 43, 99, 104, 43, 105, 43, 106, 72, 96, 73, 97, 74, 98, 75, 99]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [73715113746504, 73817790302304]
def xsM : List Nat := roots_107.map (· &&& dom_107)
def goalM : Nat := goal_107 &&& dom_107
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xede960cf
  | 5, 0 => 0xd9cde658
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00000c0c00000c0ca0a00000a0a00000a0a00000a0af0f0000000000000f0f00000000f0000000f0000000f0000000f00808000008080000080800000808f0f00000f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 108 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c31ce661b5a00ffc001f07f0018c7f8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c35ce663b5aaaffd0abf47f0158c7fd6f7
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_107 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_107 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_107 == dom_107) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_107 goalM u ys) : RunD dom_107 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_107 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_107 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_107 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_107 roots_107 goal_107 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_107 goal_107 := by
    have h0 : isConstB dom_107 goal_107 = false := by decide +kernel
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

end S_107

theorem low_107 : Lower dom_107 roots_107 goal_107 6 := S_107.noCircuit

namespace S_110
def pairsG : List (Nat × Nat) := [(6, 70), (8, 72), (10, 74), (12, 76), (14, 46), (14, 78), (32, 96), (34, 98), (36, 100), (38, 46), (38, 102), (40, 104), (42, 46), (42, 106), (44, 46), (44, 108), (64, 72), (64, 96), (66, 70), (66, 74), (66, 98), (68, 70), (68, 76), (68, 100)]
def r1sG : List Nat := [6, 8, 10, 12, 14, 14, 32, 34, 36, 38, 38, 40, 42, 42, 44, 44, 64, 64, 66, 66, 66, 68, 68, 68]
def r2sG : List Nat := [70, 72, 74, 76, 46, 78, 96, 98, 100, 46, 102, 104, 46, 106, 46, 108, 72, 96, 70, 74, 98, 70, 76, 100]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [74827560804428]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa67ecfbd
  | 5, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28280000282800002828000028284444000044440000444400004444aaaa000000000000aaaa0000000154000001540000015400000154020200000202000002020000020205555000055550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0c7391c36b500ffc000f83e000631ff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe4d7393c76b592ffd049fa3e245631ffadef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 6 := S_110.noCircuit

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x440044004400440044004400440044, 68, 70)] (by decide +kernel) (by decide +kernel) low_116

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11001100110011001100110011001100, 64, 72)] (by decide +kernel) (by decide +kernel) low_116

namespace S_111
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (8, 72), (9, 73), (10, 74), (11, 43), (11, 75), (12, 76), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (32, 96), (33, 97), (34, 98), (35, 43), (35, 99), (36, 100), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 104), (41, 43), (41, 105), (42, 43), (42, 46), (42, 106), (44, 46), (44, 108), (45, 47), (45, 109), (64, 72), (64, 96), (65, 73), (65, 97), (66, 70), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 70), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101)]
def r1sG : List Nat := [6, 7, 8, 9, 10, 11, 11, 12, 13, 14, 14, 15, 15, 32, 33, 34, 35, 35, 36, 37, 38, 38, 39, 39, 40, 41, 41, 42, 42, 42, 44, 44, 45, 45, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69]
def r2sG : List Nat := [70, 71, 72, 73, 74, 43, 75, 76, 77, 46, 78, 47, 79, 96, 97, 98, 43, 99, 100, 101, 46, 102, 47, 103, 104, 43, 105, 43, 46, 106, 46, 108, 47, 109, 72, 96, 73, 97, 70, 74, 98, 71, 75, 99, 70, 76, 100, 71, 77, 101]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [76034060535904, 73732411246662, 76034496743494, 73732360724809, 75931484840006, 42946541930539, 73848324841544, 42946508376110, 73861714823211, 46245039785518, 74827678042438, 73732411252806]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 4 => 6
  | 5 => 28
  | 6 => 82
  | 7 => 29
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcc41538dae9e4129990af5c37be0a4263c879087106a248a
  | 5, 0 => 0xda0cb5fdcebd8968c567b248be490e3eb7f918dd8455184e6ba3ed4369ac182b5cca2a67575e5aa1523739a44f0565ae4917e885452417444099ea163d77455539383ee535a588b230cad832309f8bb22f3639ec28692ef31f0c93fb1846fab90cf5e987093924f703721dc801e05fa4
  | 6, 0 => 0xb1606fc2ac323740a933e00fa7424183a3f1d6579b597b839a4b67f295cabbe4956dc6b58e9527448a9fed2f8a4f9f698a333fd28245518c81c1abb17d3153c47a87edc179951bfe74531246735bf56272de74f77231a0d971c8a30e71347ed76d4621776baf237369ce5f6d68314e7a61c9c6265c8c93235c5fc6025b2ea9d55aa6019c5307b9714f1df9b84d4472194a9106df49331d91459a9f6644b83dff3d226d743cd0106b3c35d3303bb6c6f53b2dc7a53912237434254caa2ecdf8502c92a79029323b61244286ec2086a0381cf4c66f1b1d8f4519dec49d1700baa212e1a3be11ac3caa102117ad0f41a1090da3eced05d224fd05052e5e03679b17
  | 6, 1 => 0xf3d698b9f213e9a9f0b6005bf08cb4a5ef186d2ce4a5503edffc7207d4bb51d0d4443fced3ebc1ead28dd89cd0b51e2bcff82346c03f0e69bffb8fd7bfdffa3dbf1e8199b28cf66c
  | 7, 0 => 0xee17d85bc853e5fac219fe16b1606fc2b0028674acb924e5a54a46d9a3f1d65796692c989001a4448166842f7ef30aa0796ac1ab6f70099964cd91345aa6019c57a7aa6b51c7c01e4ec968ed459ad36639d473da39b575da2e54f1832c92a79027bad6fd204bc7c71c7fdeee1a971b4c0bb7c113
  | 8, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ffc0c00000c0c00000c8c80000c8c8ccc00000ccc00000c8c00000c8c0ffff0000ffff00000000000000000000000000000000ffff0000ffffffff000000000000ffff00000000ff000000ff000000ff000000ff00c8c80000c0c00000c8c80000c0c0
  | 0, 1 => 0xc0c00000c0c00000c0c00000c0c08888000088880000888800008888ffff0000f0f00000ffff0000f0f0fafa000000000000fafa00000000f0f00000f0f00000fafa0000fafacccc0000cccc0000cccc0000cccc373700003f3f0000373700003f3fc8c00000c8c00000c8c00000c8c0
  | 0, 2 => 0xfff00000fff00000faf00000faf0050500000f0f0000050500000f0feaea0000c0c00000eaea0000c0c0fafa0000fafa0000fafa0000fafacccc0000c0c00000cccc0000c0c0f0f00000f0f00000f0f00000f0f0ffff0000ffff00008888000088888888000000000000888800000000
  | 0, 3 => 0xc8c80000c8c80000c8c80000c8c8aaaa0000aaaa0000888800008888ffff000000000000fafa00000000ffff000000000000cccc00000000faf00000faf00000faf00000faf0cccc0000cccc0000888800008888cccc0000cccc0000cc0000000000aaaa0000aaaa0000aaaa0000aaaa
  | 0, 4 => 0xf0f00000f0f00000f0f00000f0f00000000ffff000000000000ffffffff0000ffff0000ffff00000000ffff00000000000000000000000037370000373700003737000037373333000033330000333300003333cccc0000cccc0000c8c80000c8c8fafa0000f0f00000fafa0000f0f0
  | 0, 5 => 0xbbbb0000bbbb0000bbbb0000bbbbaaff0000aaff0000aaff0000aaff0000000000000000555500005555f8f80000f8f80000f8f80000f8f80c0c00000c0c00000c0c00000c0cffff0000aaaa0000aaaa0000aaaaffff0000ff000000ffff00000000ffff0000ffff0000aaaa0000aaaa
  | 0, 6 => 0xcc000000cc000000cc000000cc00ffff0000ffff0000aaaa00000000ffff0000ffff0000cccc0000cccccccc0000cccc0000000000000000aaaa000000000000aaaa00000000ccc00000ccc00000ccc00000ccc0ffff000000000000aaaa00000000aa000000aa000000aa000000aa00
  | 0, 7 => 0x505000005050000050500000505ffff0000ff0000000000000000000000000000000000aaaa0000aaaacccc0000cccc0000cccc00000000cccc000000000000cccc0000000055000000550000005500000055005555000055550000555500005555ffcc0000ffcc0000ffcc0000ffcc
  | 0, 8 => 0xffff0000ffff0000fafa0000fafaffcc0000ffcc0000cccc0000ccccf3f30000f3f30000f3f30000f3f3ffff000000000000ff0000000000fff00000fff00000f0f00000f0f0ffff0000ffff0000ff0000000000eeee0000eeee0000aaaa0000aaaa4444000044440000444400004444
  | 0, 9 => 0xffff0000ffff0000f0f00000f0f0eeee0000eeee0000eeee0000eeeeffff0000ffff0000ff000000ff00fcfc0000fcfc0000fcfc0000fcfcffaa0000ffaa0000ffaa0000ffaaffff0000cccc0000ffff0000ccccffff0000ff000000ffff0000ff00ff00000000000000ff0000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40448440420384404003844060808640404284406080804
  | 5, 0, 0 => 0x4e9214114001383cc0450008d8a0e114002023cd045040491930118002025c5045000808a2c1140020254504500080942611400202480045000808f22114002023c8045000878e0e11400d02305045000010110110003040458a5
  | 5, 0, 1 => 0x809246114003040491f5000809b4411400202490845000c10136294003040478e5000900a0e11400d0404f845000808a00114002247c3845000808f3c114002026c4045
  | 6, 0, 0 => 0x890a301c2300040450e4e118001242982608c0010124bd1046000890a5c1c2300040490a3e118002024852d08c0090a301d304600080ac24282300040451856118002024852a08c006820250504600a40921460230004485280e11800114613a608c012812428c246
  | 6, 0, 1 => 0x809214a02300040490a7411800304485180ec00101242888460008098449c230004045394e1180027049b9808c0010118485046000c10114613b00040490a6c118001284852608c0010124d4c346000890a1c1c230004045334e118002024991808c0010124298846
  | 6, 0, 2 => 0x808a1ec023000404a123e1180030404a1214c000921470c046040490a3011f380060809214f58002024852e08c0010124f0c046000850f301c2300040490a34118002024982208c00101763cc04600001011e3822800448c220e118003040490a60c0011214e43846
  | 6, 0, 3 => 0x80923088230000080923e1140020248f9808c000c42428c046000c1012428c300040450f50118002030c51808c080c22428c047000010136282280040490a82118002024942208c0009214cd3046000809215002300040490a7e118002025092208c0018202485286
  | 6, 0, 4 => 0x808a1ee42300040490a5e1180020314c2208c0018202287986000809272882300932090a30118002031c90a08c001820248c226000c1012429cb00040450f1c118002026c90a08c001012518c04600080921c8823000405a8f30118002031451808c00182024850e6
  | 6, 0, 5 => 0x2022942708c001011e611046
  | 7, 0, 0 => 0x5340921460238202485184c11c002024852808c0809214a0c047000809424282302025090a3011c101984851808e0010124298046052c09214602383040490a3011c0022428c0708d241012428c047040490a3088238202485180891c0020228c2708d281012428c047
  | 7, 0, 1 => 0x80926a28c047040490a3011a380040450f301180020248c2208c001012429c846040679214602382024a70a3011c003040490a30c0809214ecc047000809214382300040490a30118101904851808e341012428c047
  | 8, 0, 0 => 0x1012428c046
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff003ff800c000000f31e630000003c0798ffffc000000000000ffffffffc0003ffffe0000000ffc007ff0000000f31e03
  | 0, 1 => 0x3c0780c0e0000c31862fc00ffffffe0c0003c6ff4000fc00f1bfd7fac0fc038f39e73ffffffc3387f0000000f01e63
  | 0, 2 => 0xfc00f1bf07fac0ffc3900a07c0000c1bed780ffe33c6ff5feb00000e3ce780ff003c0fc1f83ffff0030c6188000000c30000
  | 0, 3 => 0x380003cc798f8e3000c318620000f1bfd0000000038f38000fc00f1bf07fac0fc000c3186203f00e00000038e3306cb596a
  | 0, 4 => 0x3ff0fc0f81f3fffc00001ffffffffffff8000000000000000fc7fffc338673f03fc70c618c03f0003cc798ff003c6ff5f83
  | 0, 5 => 0xff8ff1f3de7bbffff06fff96b00003e4d29a57fe03c0ff1fe303f00e00e01c38e3306cb596a0000fffff8003ffff06cb596a
  | 0, 6 => 0xe00079c3ffff06cb4000ffff0e3ce79cc0fc0000000000000c1b2d0000000038f01e730000c1b2d0000000306001968
  | 0, 7 => 0x730e40280500000000000000000c1b2d65a80fc038f3800000000e3ce00000000f90006941c733e4d29a540fc3fff39fff
  | 0, 8 => 0xfffff1bfd7fac0fc038f39e73fc0ff1ff1fe3c0003ff000000fc00f03f07e0fffffff000000e3fcc1b2d65a801c038308611
  | 0, 9 => 0xfffff03f07e0f8ff33efbdf7bffffffc007ff3ffc3f8ff9ff3e38cfff2d7ff80fc3fffffe730000ffffffff00003ff000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb6da002bb800c92415af11e2325b05ebc479cffffea5aef5df0000569442882492bffffea204925ffd447ff09a415af31e23
  | 0, 1 => 0x2490543c0780c8e010ac31862fedaffffffe8e4823deff4a20fc90f6bf47e8c9fc17af39e73d96fa9433877096415af11e63
  | 0, 2 => 0xfdb5ffff47ffc059c2100a05ca698d7bed788ffe73deff5feb26d05ebce788ff243d0fc1f83ffffebfbff7fc08010ac30820
  | 0, 3 => 0x279056bcc798f8e330ecb596a924afffffa882492bffffea20fd94f7bf47fac9fc12ae39c7327f05ebce79cf8e330ecb596a
  | 0, 4 => 0x36f0bc0f81f1b6d4000015dfffffffffffffe492aa5aee000d86fa94338673603e850c618c27f05ebce79cffa63deff5fa3
  | 0, 5 => 0xfb8fe3f3de7bbdf7b0eeff96b0000140400803fe43daff1fe303600a80e01c3cf3bafeff96adb6fffffffff3ffffafeffdff
  | 0, 6 => 0x1205e94479c3ffffafeffdffffffffffffffc9fc020a294538208c3b2d208096c17af11e73924aebfbfa08104130e411968
  | 0, 7 => 0x630840280536dbea5aef5dc00004290420809fc17af39e7302405ebce28802084f11006941c733c4d29a55bfd7fff39fff
  | 0, 8 => 0xffffffffffffdbfd7fff39ffffc9ff57f1fe3e492bffffea20fdb5fd7f07f7fffffffffffffe7fccbbaf75ec11c070308611
  | 0, 9 => 0xfffffd7fbff7f9ff37efbdf7bfffffffffffffffc3faff9ff3ebadfff6d7ffadfebfffffe73db6fffffffff00003ff510a20
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 80 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 80 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 80 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 80 then wireAt i else 0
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
  | 4 => 1
  | 5 => 9
  | 6 => 40
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x3721dc8
  | 5, 0 => 0xfc184c89ece5b127e4a9c5a0d54c192fb265cbfbac323740956dc6b55e5746ac4562ce5d
  | 6, 0 => 0xf24f9b30eaf8573be7b38d80e6bb5d6cc219fe16c03ef3cebea77e9cb0028674a523cb599c5422b79a9053da927b3a059001a444891d6084887b281584aa63cb8166842f806f17c27ae1a20d78edba695ecb6ef557fb54d956d004d551c7c01e4fa64eb14b6feba84add5f2f467ed8d744fa0ee939d473da2e5cd9ea2a502aa71a971b4c1a7cf8fd1762f54811d6fcd10f75349506e92cdc037c64930191f705
  | 7, 0 => 0xfca45aa7e50ac2afc224757bad042f4398d72b3f8d034d13552177dd36d61ca90ff5fcaa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x4010008203004042080c01008020200002008084101
  | 6, 0 => 0x1004040000000010000000000000080001000000000000008000080200000000000000010000000004000000000000000000000000000000002000040000800010000000000000080001
  | 6, 1 => 0x40000000000000200004000080000
  | 7, 0 => 0x100002000000000000000000000004000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 1 => checkCutEntry dom_107 roots_107 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 28 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 82 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 82 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 29 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 29 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 9 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 9 := S_111.noCircuit

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000f0f00000f0f0000, 32, 48)] (by decide +kernel) (by decide +kernel) low_107

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (8, 72), (10, 74), (12, 76), (14, 46), (14, 78), (16, 48), (18, 50), (20, 52), (20, 84), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 48), (32, 96), (34, 50), (34, 98), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (64, 72), (64, 96), (66, 70), (66, 74), (66, 98), (68, 70), (68, 76), (68, 84), (68, 100), (80, 84), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114)]
def r1sG : List Nat := [6, 8, 10, 12, 14, 14, 16, 18, 20, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 32, 34, 34, 36, 36, 38, 38, 38, 40, 40, 42, 42, 42, 44, 44, 44, 64, 64, 66, 66, 66, 68, 68, 68, 68, 80, 80, 80, 82, 82, 82]
def r2sG : List Nat := [70, 72, 74, 76, 46, 78, 48, 50, 52, 84, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 48, 96, 50, 98, 52, 100, 46, 54, 102, 56, 104, 46, 58, 106, 46, 60, 108, 72, 96, 70, 74, 98, 70, 76, 84, 100, 84, 88, 112, 86, 90, 114]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [90323670282336, 74956409816648, 46309717717038, 72628604651590, 41911438300212, 41911671337006, 74896283545684, 90324308615216]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 6
  | 6 => 47
  | 7 => 29
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe5fb4230d91d4336bd2de56aa2b6ac158b1eb03907e3ee56
  | 6, 0 => 0xff52fa6ffdfd1678f77c9c79eb478e99e7bafe93e399ed5fdac49cd7d53f521ecf097fc5c9dcc0d1b6958f96affe837badb1ba19ac45e05aabe7c392a4fced8fa419e32193a27af190c14e0790a725958ea3d2b88870eb76870511b78329b9df77c76deb6806fd8b64803cb05de930955204903b4f1910f24d2160bd4900c2cb45a37942365b989035b9919034efbed13238b51c2f2285752cc3c198233de51b1ef183e11d8a736a199158640794ed70062913b104f3b3ee0114de3f
  | 7, 0 => 0xffa47019fb022fceef1d8f74dd5a9d66d37497c9d208be0ace5d6c26caad8994c9dcc0d1c4b9451aafb03a389f0900429ea5623e9629d1cc8ed503768a8e20287d93125077c76deb7435522363fab46e635d6ed14900c2cb45cf79b544996c483b20f4e134e3af2317d70c3014e06d2401993be9
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa00015555555400000001555555540000000002a802a802a802a802a802a802a802ad5550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa014141010141410101414101014141010000000002aaaaaaa800000002aaaaaaad5555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaaaaaaaaaaa0000000141414141414141414141414141414142222222222222222222222222222222255555555000000000000000000000000aaaa0000a0a00000aaaa0000a0a00001010101010101010101010101010101000000000000000002aaaaaaaaaaaaaaa85051515050515150505151505051515
  | 0, 2 => 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a141414141414141414141414141414140002aaa80002aaa80002aaa80002aaad5554444555544445555444455554444aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0000044440000444400004444000044448888888888888888888888888888888d0505050505050500000000000000000
  | 0, 3 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a155555555555400015554000155540002aaaaaaaa8282828282828282828282855554040555540405555404055554040a0a0a0a000000000a0a0a0a00000000141414141414141414141414000000000808080808080808080808080808080850505050505050504040404040404040
  | 0, 4 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa155555401555554015555540155555402aaaa8282aaaa8282aaaa8282aaaa82854545454545454545454545454545454aaaaaaaa88888888aaaaaaaa8888888955555555111111111111111111111112aaaaaaaaa802a802a802a802a802a8050505050505050505000500050005000
  | 0, 5 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa000155555555555555551111111111111112aaaaaaaaaaaaaaaaa802a802a802a8055555555550055005555555555005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x18b0ca01491840c251840c801461c3080518408501440c20405
  | 6, 0, 0 => 0x24610338d61840d7580610339104062465040ce610338a04061840c2340624610e345610335604062460ce355619410308064c610328061840ce4806246103391624610338a61840ca01063c40ce34c6
  | 6, 0, 1 => 0x61030805183356540619e0ce34061840dd34061840ce5c0619c10338061840d158061840ca58064c40db340610338d04061840da34065040ce040610e34504060ce35504061840ce64061840cd6006
  | 6, 0, 2 => 0x1941c3380624610335661840ce880618484e340619410e14061840e034061840ce080618e34554061840df35061840cd580619410358061843561406183391540618338a54062440ce3416
  | 7, 0, 0 => 0x4c610338d01c65040ce34071840ce6cd01c610338d01070040ce34101861270ce340718710338d01c69840ce34070091840ce35869440ce34071840e438d01e31840ce34073c610338d01c61037ce340700610338d01801941033806
  | 7, 0, 1 => 0x610338d580700610e345018018338d5406ac610338d01c01840ce440600610338a01861033aa34071840ce34101c01840cd580624610338d01c610338d00c7184a4338d01e81840ce3407
  | 8, 0, 0 => 0x1840ce3406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffe0000fffc00001ffff00000fffe01ff00fc1fc000000fffc00001fe00ff03e000001c0f0f31fffe0000ffffffffe000000000
  | 0, 1 => 0xffffffff0000003c1c1f0f0f39e03839cccccb5000000000000000000000f0f00000001c0c0c310001ffffffffffffffe3f0f0ce
  | 0, 2 => 0xfc3e3fcfcfcf7fc3e3e0f0f0c603ffffff0003ffc3839ccffff503c1fffff0f3903c7c6330000a1fc7c6333334a03c0000000000
  | 0, 3 => 0xffffc1f0f0f39fc000000fffc003c1c1f0f0f39fc0001c0ffff10001c1f00000003c1c1f00000003c1c0303030803c001c0c0c31
  | 0, 4 => 0x3c1fff0fff3ffc01fe00ffffeffc1c1f0ffff9e3f9f9fcfcfbde039ffffcccb5e03839cccccb50001fe00ff03e03c1c000f0038
  | 0, 5 => 0xfc01fffffffc0fffe39cccccb5fffffe00ff03e0001ffffff03e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffb7bffffef9225ffff555d0b76c01bf00fc1fd009295fffc04893fe40ff03e2548c9d0f0f316dda0000aaa2fffff252aaaa2f
  | 0, 1 => 0xfffffffffffff27c9c9f0f0f39e07879cccccb59225252a00000b5009295f5fc0204849c0c0c310000dad5555d0dab7362f0f0ce
  | 0, 2 => 0xf87e7fcfcfcf7d836360f0f0c602ff6d6a0003ffd78fbddffff5b7edfffff5ff9028704220000a1f8786333334a27c90120a0a29
  | 0, 3 => 0xffffedfafaf3fff25b7bffffc0b7ededfaf0f39fd48dbd5ffff10201c9f05051027c9c9f0f0f39078180303030827c949e0e0e39
  | 0, 4 => 0x6fdbfff0fff3ffd93fed5ffffeffc9dbf5ffff9e7f9f9fcfcfbdf27dffffdddf5f27d7deecccb5dab7ff6aff03e27c9c960f0a39
  | 0, 5 => 0xff25fffffffd0ffff7deeeeebfffffff6affa3fdab7ffffff5fe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 44 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 44 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 44 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 44 then wireAt i else 0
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
  | 5 => 4
  | 6 => 37
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd0a9a79fc0fe33d1a4fced8f7f3a0fdf
  | 6, 0 => 0xfb95f3c1fb022fceef1d8f74e0379701dbd65e39d37497c9d208be0acbfa0de6b9965a73b82a80b4b6213bcdae5a0ed7ac59e2bfa83d884c97485f958eac80a878a8109f7829dace74da41bc721a0e6b67b02c595e9aa09259c88df755c3a7e747d0e34d427ffe9d321fc6b12d45f5f92c0bc92f29bc494720b6c2f51fd30ae51f376cbd1d37a65c14e06d240bd32a6301993be9
  | 7, 0 => 0xce630649be7047f6a95904f9a6db65159eb586be91edaff86b3ea21160b05f565f448597407e18382faee1db2ebb9d352cdfff6127880699183a16db112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x820100402008004100
  | 6, 0 => 0x400008000100003000060000000008000100004000080001000020000000008000080000000000000a008000001000040000400000000200004000000000800010000400008000000000
  | 6, 1 => 0x30000200000000100000
  | 7, 0 => 0x8000080001000000000000008000200004000000001000020000200004000180002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_116 roots_116 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 47 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 47 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 29 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 29 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (8, 72), (9, 73), (10, 74), (11, 43), (11, 75), (12, 76), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 48), (17, 49), (18, 50), (19, 51), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (42, 43), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (64, 72), (64, 96), (65, 73), (65, 97), (66, 70), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 70), (68, 76), (68, 84), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101), (80, 84), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115)]
def r1sG : List Nat := [6, 7, 8, 9, 10, 11, 11, 12, 13, 14, 14, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 41, 41, 41, 42, 42, 42, 42, 44, 44, 44, 45, 45, 45, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 68, 69, 69, 69, 69, 80, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83]
def r2sG : List Nat := [70, 71, 72, 73, 74, 43, 75, 76, 77, 46, 78, 47, 79, 48, 49, 50, 51, 52, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 48, 96, 49, 97, 50, 98, 43, 51, 99, 52, 100, 53, 101, 46, 54, 102, 47, 55, 103, 56, 104, 43, 57, 105, 43, 46, 58, 106, 46, 60, 108, 47, 61, 109, 72, 96, 73, 97, 70, 74, 98, 71, 75, 99, 70, 76, 84, 100, 71, 77, 85, 101, 84, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [40773287698480, 76034496743494, 46314029461550, 91453395787848, 76000105214037, 74896397519174, 49646689208363, 90323687125344, 38840553460784, 91393316768326, 46292321785136, 46348389206062, 76000106917973, 43015494709291, 49612329476139, 76000137005126, 34218527698992, 90324325458224, 75965777266758]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 113
  | 7 => 575
  | 8 => 369
  | 9 => 32
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf893aee7bf9814ff
  | 6, 0 => 0x9b5e3a689abe448d97316cc196d9e7ed94060d6193485a838deccfc78c4a72b680fef47e7c140f7a7b1f974e7af7979c7821b33a74400f9a6eb06af06b3959646b0aef2466aa197d655a9721648480b463b7707f6262a080604c13966047f7d05c5ee5925b64e6e1594311d4591270ca58b976ee538912ec4a825cb64a219f0048599ce04739126946c3e1384480493d431875923f400a783dbac5273c0e5eb43be3069c3bdb85843bb224683ad36c413a7e2dac37f9f45e3379d9a73173774f316b9a392f1ca0a02dca3dd12d9447ee2c2f7c8b29840ade28c96f6a2615ea6a1b696cbb1a29592517f6bf5a1129a4fe0aa8067804bf2b3f010d8a2c00366d33
  | 6, 1 => 0xffef50eefd6a1e74fab2700df8dde246f68ef135f5d88517f0080fa0ef26b9cbec1efd62ebc75e12ea75ff58ea70d219e974c754e704d5bee701596ae691a2b8e47ff7cae318472ce0637710dfe2ef7bdf4548b4dbd353eada39c1dbd645fdc1d481b5a8d3f63a2dd12d4ba0c9a2192ac79d2df2c7870dcfc46e848cc405e489c36c79c7c01b0696bacf0d93b96108cfb8118c6bb4844177b1c02771b020667eae225242adf4fb33a5e1659aa13e27f39fa5b3659f6409e89f5c88d09e5631099c796d9e
  | 7, 0 => 0x1a42a17d17bbf6e517a26f38179f56e0175f864b17496375173fb09716aed34e161db57d15e1007b1549759114e9bf2214d1eced14bc4ede13feeb2a13608136134c178f132f3bae13093ac912468c3811ca90d311bc74d3111c0f17111ba5e110d0e74110c2f50510820ec2105b5a67101329a21010e1a310037fff0e3a65150df55ab60d1c85c60c3c827c0c110c300b37ca880b0786ce0a731c6f0a33387009e8b8d70929abb70909518d09085715089a90f1080ed28007b3f6a507392e7e0728576d0703f3cf06d02214065ea586061c45b5058c07d804cf7e7604c274a203afe778037b8987036ac18802d6b597027f762501701e9d00e3454100a61875
  | 7, 1 => 0x361f61a73601a23235eac76034f8f660347ab70e33a2557d33754981323d584732385ea931d426d33189e8f931554b223112571530e893b330c18748307d7e7c305015182f6a5a242f54374e2e31ebd12e1f0a0f2dd4e77b2d475e712d054bb12ccdadfc2cc663a72c6000622ba205482b067f2b2a6e6cd02a57f20129e34875293bf0c228e734462831dca627fd4f11274327e3265d7657264359e6260419142525f79c252081eb2378220f22ee6797226f8be6222e29c820f2b3e120cd21e820ae55402014f6c61fa8382e1f051b731ef403fe1e1458bc1df8bd821ce40faa1cd19f961cbc460c1c71e4881c2ac9171c2440a01baa94c31b61e0a31af6cb6c
  | 7, 2 => 0x56719112563011c755ae46e15596417f54adaf9553fe502252ef5b575230629b5175d9c35171bdfd5127d9684f8217a04f27baa24edadf1c4ebf7f264e47505d4da9bc984d974eeb4d6c88044cc6422d4c16ca034b4d97c54afd6da54afb74aa4a77870c493c11254842a79c483633aa481ce81548171bd14800f8fb4776b23b46dbfe3246c0e4b8434e2aa4428bfec1428814b94286ca784283469f427d6d00426d23c9424d1e514234e40241ee1c4e4128b8583f549d393f3f760b3f3928bc3e9e3d9f3e5292743e0eeced3d30a39d3c338dad3c1464d73bdd2c653bac22e337e1a2ad37ccf38237754f5e3765cffc37253f0437185139365c1b0336269e4a
  | 7, 3 => 0x708c04e070607915703d20ac6ed607c66e0f47026d9f73646cfe579d6cf2899a6cc13a4b6c895a616c30ddd46b5c883c6b34f9f16b12ba756acca3e36a0cd2786a09992e694baf0068da22de68825ff867828600674943776747949566fc8cd365b647216599a71c6490077764271bc16403b65764010962637cb3906368653462e40f5e61eaee6b61e7721761824b9e60c2b5c85ff672b95fe1b2e85fab53705f6610775e21f32a5e0d79de5e0842b65dfe5fd95ded0e415dca229c5c34b5515be1c1aa5bc1c96e5b91b1505a9addfb5a5319465a1f30785a0cd13059e265be58542b185843081a57b3b76857a5037156d087e556cf2e8f56b3e7e056ab2ee3
  | 7, 4 => 0x8ef38f198ec594d28ebddac68e8f709d8da333cb8cd964bb8be6761c8bd8e1a98b9b950789f3052f898c180c8951777288856b3a8850a225884a06e7880cee86880948ff87efcf6b86ab8a5a868b433b861c2e0f852758b685056fa584de186f84a63bd9844e25348395fa12834dc40282a48f0e80ea67357fa543ec7f570ff07f19fcc57ebd748f7e1cc0b37e1af66f7e0913087df9ddbe7dadb6747da4d4247d967b3d7d0d2faf7ca54b707c48adfe7b3cfa317b205a2c7a5ea19079f31e1879751757796f777578c3b678786ac26e7708dc6a767f722f7613468f75421adf73dba24373c3faf37332ee947263c02c71f2eda571bb686170dd3c9570b0c74f
  | 7, 5 => 0xaf82b266af750a15aeb1f0d4ae3a189dadf88a58adbefb81acda571bacbd1471ac76ca47ac65e7a8ac1622fbaaf7b587a9e134e3a92d2baba8f144dda868787fa6971700a641fffca5ecd2b1a5ae07a4a586cc79a51d4be4a50521e2a4dddfcfa4b31deca49337c9a1d49452a0fc03179fe3b1b99ecd7db69eb763869e4b06549e2701e89d6834e89d1cd3b69c87e1739c8707669b7a60479b78c7539b0d9c6799a96ef69989058798dce2479871d7489736616196d9e7ed96c8486896c5f825950f71d294b95f9b936a6f3e9258c13691d10b0191bbdcff917a4b4e9144f39b91109a7f910cf41090faa97290864efd90243caa901b65d28fd751e68f815d00
  | 7, 6 => 0xcb03894ccaf4f3c1caed72a9c945605bc813aa97c646d81fc61e73d1c5687563c56630fac5445557c5032ca6c43be9b6c42598aac3246cf4c22a4911c1ef4465c1a9f9e5c19019f2c1894602c1609695c0c99b53c0979772bf9b2b24bf6cea24be86551cbe5ac951be140749bdfe8e3fbd816734bd0e6ebebcafb1cdbc8cd5b6bc21c0afbbe8989fbbc40b66bba7e2a8bb907953bb34bab4bb3418a8bb144307bb119da2bace1b3bb9509c4ab9279b05b8c6f41fb7e0d884b7c8b347b77241e9b754e947b6d3c395b6c19e31b690892eb5b984eeb5b165e7b57cd63cb55e57c8b4c5affbb32dd002b30ac071b2d23b4ab2ab907ab13fee63aff5525cafa095e0
  | 7, 7 => 0xe241f56be24042b0e190322ae17ae10ae08e32fbe040afcee02ea024e01c9ac7e00646dadfc005fcde6be389de50faa1dddc8d23dda7b50cdd5f9754dd48b92ddc198727dc08d4c8dbfed891dbbe72bfdb2e107ddad3b4f7da89dfb6da222d67da010b13d9c529f5d8b3461ad84cc917d82b1f97d8200bf9d7a4e8f7d744fe3fd72631afd71006a7d6686295d64aff8ed633f60ad4ec4897d44bf036d40d082cd3e17c61d3462c4fd28a48fcd2868156d280a71fd27f003ed25b286bd16d7dc2d144a0a0d0f9b3c2d0a2f2eccff07d63cf8fac33cf6c9496cf38cdaaceb75b5dce675148ce4da72fcd679067cd2dcdf1ccfc7b30cc446739cbedf5bbcb321656
  | 7, 8 => 0xfe8e9fb3fcef2d78fcbd0637fc792c06fc6a6169fbe50d2bfaa06856f9f3480af9b12052f992519bf9573119f8b68fc1f874c9fbf8652d4af860be5ef85763bff810ae04f7481018f6eb728af55daa45f527517cf4959a9af48dc47df4279bc6f3a53ff6f2cf0fadf1ee5b8bf19ff405f05a6807ef7299a1ef59e4f5ef55f99cee0f2c2aedbdd211edb5ee6dedb1d2a7ed8889f2ed145c1aeca061deec484955ebeee81beb59dbd0eae07d5beab89a10e9d6bf0ce9d2a346e8b96856e8a85c02e87e4c4ee7d97a98e7c9cc5ee7014dfae61f7211e618b202e603d098e5f107d1e519b546e4d7559fe485ba91e3fe676ce3d9d697e35afae6e24b12ea
  | 8, 0 => 0x34f2412834ee810e32c6f13131b1172130ef0df92ecb0af82e5ad0f42de250752dc2dfc42cfa0dc62b1fd4852a68cb132a0de9f828e43b1e26c7b7642617efd52603f20d25050bbd237cdf75227c5c6322643afd20e98c7920e76f1520d53b2f20d44a152073dbac1f1de2f31d6cc1251d29cf891cf51ab41c92f1f71c4397801bcad37019056fde166078f415ecdf7b1526407d14e4c638149d5878143b447a13e03d4013b0aa6911a74fbc1134d98b100673930e5087eb0e1ba54d0dadfa5a0dac57240c5d09e50bfe0a830a6775ad0a1fa6d609362f25090539cd072f7f9a0703f3cf0681adb4039fa6b50207384501701e9d01203cb5011ae94c00274461
  | 8, 1 => 0x62e4a8246256236e61da8d7c61aab76f619d587e61437d3a5ffebdc45fe8db155f42f66a5e76f40d5df314645d220a4f5cf92bd15ccd19515c5e68305c09abb45b104e755aec5f875ad63cb15a659f5156bc14ea5531749d530624a652f4ce4052c74340528778155259d3f651b693ab4ff417044fd860234fd261444ef8d9b44d6518eb4b7de22049d14abc485d3356479eb2bf479b573f4719203d465611ed454ab35b451c491b437dd1d54210a9cf41a5e610416b83fa4129e34b40bb73743f6bf1183ee651823ea9d6383e8e344a3d4090303c73fa773bec44403a9b4ae03992875d392c4c5d38fa1ff638b598033758d8c136703f8936650291360b2631
  | 8, 2 => 0x873a781287229b298679d8ee8494356b845f52cd84554d61843c1303834f78638335bccb82912c5381fd568a81544ac580761e008033a9f37f4e6f717eb1fcf27e5546467e439ce07dbe67387cc55b347c5b23ec7b560a617b4f81ea7a915ed17a7d515179fe75a0796de2c778bbf1df789c2ad6781bbe8877d546257761408c7718055975ae762f75799391755088bc7546e97a744b2fc67432ac4a72ddcc4d7261ed7971d18b37709f29e0700d6a296ffb47d66ece9a516e9f6f316ddf9bf86ddf391b6dc9ac696d7021b16aef6af06990f250698745fb6810f87c679d2e7c6633c4bb6589e6d0655ad61765386bc5650d0185640b0b2163e72fb7639ff5ea
  | 8, 3 => 0xb0def860b0ba412eafdf0f0daf3dcd76ae5f719fae42d19aadeac070adb40031ad59fbe6ac857047aba938e9ab8d39dcaaf8f363a90a9eb1a87d0737a7451c10a6b6a45ca69ea38aa5979a20a4dddfcfa44f8f04a22ad984a1f93924a0580e3aa01ea3699fabd1cf9e7fde839e57715f9ddc40279d99e6009d7dd3be9d74f3089b2729919af4a6149a24df759a1f04419a1ae87b99f3538199e605dd99563c299953801d9856c76d980b97869749932f973ed5bb971576b39579d74f928887e5924c0e4492251e7690bb5efa9016997d8fb8059a8f0439188eb428be8d7050208d2ca4e58ca426748bf8ef468b313f378a59084f8a31c075887fc3178836d176
  | 8, 4 => 0xdffc3c88dfdf8bdfdf333469ded08536de1a2cf5dd836026dcae7700db9cc1d4da67937eda3bba91d980a4dad92f797bd909a4cbd8a058a1d76b586dd744e4e4d64c5e49d5a17579d56e1b5dd4950c5cd46d5c29d33a43c5d2ef3c3dd220727dd18f0176d157a9bfd1300d07cee4c0d7cdfdc547cb10881bcaa8a944c9a9074bc95ae30ec949d226c93813c2c88e04d1c78ef939c6fce2b0c665ab70c6160ec4c4fea445c3a8c66bc397ce49c24a4dcbc1162fb5be9151c1bd29a123bcfc50b1bca76cc7bc99bf6dba6412eab94a71c2b816bc4ab7709ca2b7687b7fb7304f88b6b87180b6ad522db63c66bbb30751c1b2c7bb5ab270e6dfb1b9b89cb12b8a76
  | 8, 5 => 0xfeb4916afea82cddfe2600bafe1aa226fdcbb131fd6648a9fcfd74c7fc53be82fc519ce6fc481500fc1715cdfbd7cab9fb8c9ad2fa7fc083fa3b72c5f88aecd1f6775773f4e5aef1f4d26aa8f4abbd70f498f3c6f43ab31cf2301733f0ca0198f0af7675ef8f5aa1ef463ff4eee682d4ee573222ee18f3a5eb9a0147eb96dffceb94363ce945017fe92179cde8d3dd55e81538b7e7919837e6b6c017e65117a9e605e7c2e5b3348ae4fa4eb6e48b24f7e3e7eb29e3db6be9e19a597ce1424fc0e11b01c6
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fd54d50f2cd3d5fe9cd087d4bc56e85b2b777c4cfb398956eac905a35aa83b7faa4f402a5904481bd85e9baae6992b6f7475dbbe84328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12401b37b02519d9378511f2fca40ebf39420c51f0e90542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffffffff0f0f0f0fafafafaf0f0f0f0fa00fa00fa00fa00fa00fa00fa00fa00ccccccccccccccccccccccccccccccccffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8fffffffffff0fff00000000000000000
  | 0, 1 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ccccccccc8c8c8c8c8c8c8c8c8c8c8c8fff0fff0fff0fff0fff0fff0fff0fff000000000ffffffff00000000fffffffffafafafa00000000fafafafa00000000000000000f0f0f0f000000000f0f0f0fffffffffffffffff00000000000000000000000000000000ffffffffffffffff
  | 0, 2 => 0xff00ff00ff00ff00ff00ff00ff00fffffffffff0f0f0f0fffffffff0f0f0f0ff00ff00ff00ff00fa00fa00fa00fa00fffffffff0f0f0f0ffffffff00000000ff00ff0000ff00ffff00ff0000ff00ffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fafafafac8c8c8c8c8c8c8c8c8c8c8c8
  | 0, 3 => 0xccccccccccccccccc8c8c8c8c8c8c8c8f0f0f0f0f0f0f0f0f000f000f000f00033333333333333333333333333333333f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000fafafafafafafafafaf0faf0fff0fff0faf0faf0fff0fff0fff0fff0fff0fff0faf0faf0faf0faf00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 4 => 0xfcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8fafafafaf0f0f0f0fafafafa00000000fafafafafafafafafafafafafafafafa37373737373737373737373737373737f0f0f0f0f0f0f0f00000000000000000fafffafff0f0f0f0fafffafff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0cccccccccccccccc8888888888888888
  | 0, 5 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffffffffffffffffff00000000ffffffffffff0000ffff0000ffff0000ffffffffff00ff00ff00ff00ff00ff0005050505ffffffff05050505ffffffff000f000f000f000f000f000f000f000ffa00fa00ff00ff00fa00fa00ff00ff00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 6 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffff00ff00ffffffffff00ff0000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0
  | 0, 7 => 0xccccccccc0c0c0c0c8c8c8c8c0c0c0c0ffffffff000000000000000000000000fbfbfbfbf0f0f0f0fbfbfbfbf0f0f0f0f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ff00ff00ff00ff00aa00aa00aa00aa00c8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0fffffffffffffffff0f0f0f0f0f0f0f0ccccccccc0c0c0c0ccccccccc0c0c0c0
  | 0, 8 => 0xf0f0f0f000000000f0f0f0f0faf0faf0faf0faf0fa00fa00fa00fa00ff00ff00ff00ff0000ff00ff00ff00fff000f000f000f000f000f000f000f000fff0fff0fff0fff0aaa0aaa0aaa0aaa0cccccccccccccccc3333333333333333fffffffffff0fff0fafafafafaf0faf0c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 0, 9 => 0xf0f0f0f0f0f0f0f0000000000000000ffffffff0000000000000000ffffffffc8c8c8c8ccccccccc8c8c8c8ccccccccffffffffc8c8c8c8c8c8c8c8c8c8c8c8f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f000f000f000f000f050f050f050f050ffff0fff0fff0fff00000000000000000cccccccc33333333cccccccc33333333
  | 0, 10 => 0xff00ff00ffffffff00000000fffffffffffffffffafafafafffffffffafafafaffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00000000000000000005050505050505050505050505050505ffffffff00000000fafafafa00000000fffffffff0f0f0f00000000000000000000000000f0f0f0f050505050f0f0f0f
  | 0, 11 => 0xaaaaaaaaafafafafaaaaaaaaafafafaff0f0f0f000000000f0f0f0f000000000fffffffffafafafafafafafafafafafaffffffffcccccccccccccccccccccccccccccccccccccccccc88cc88cc88cc88fafafafac8c8c8c8fafafafac8c8c8c8ffffffffffffffffaaaaaaaaaaaaaaaa00000000000000005555555555555555
  | 0, 12 => 0xffffccccffffccccffff0000ffff0000ccccccccccccccccccccccccffffffffffffffffffffaaaaffffaaaaffffaaaaaaffaaff00000000aaffaaff00000000aaaaaaaaffaaffaaaaaaaaaaffaaffaafffafffafffafffaaaaaaaaaaaaaaaaacccccccccccccccccccccccc88888888bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
  | 0, 13 => 0xfefefefefefefefefefefefefefefefebbbbbbbb00000000bbbbbbbb00000000ffffffff00000000aaaaaaaa00000000aaaaaaaaffffffffaaaaaaaaffffffffffffffffff00ff00ffffffff00000000ffffffffffffffffffaaffaaffaaffaafafafafafafafafafafafafa00000000fffffffffffffffffafafafafafafafa
  | 0, 14 => 0xff00ff00ff00ff00cc00cc00cc00cc000f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffffffffffffccccccccccccccccff00ff00ff00ff00ff00ff0000000000ffff0000ffffff00ffff0000ffffff00ff00ff00ff00ff00ee00ee00ee00ee00ffffffffff00ff000000000000000000cc00cc00ff00ff00cc00cc00ff00ff00
  | 0, 15 => 0xcc00cc00cc00cc00cc00cc00cc00cc0000000000fffffffffffffffffffffffffcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0aaffaaffaaffaaffaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffff00ffffff00ffff0000ffff0000cccccccccccccccccccccccc00000000fafafafaaaaaaaaafafafafaaaaaaaaa
  | 1, 0 => 0xc0c0c0c0c0c0c0c0ccccccccccccccccffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000ffccffccffccffcccccccccccccccccccccccccccccccccccc00cc00cc00cc00f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0fefefefefefefefefafafafafafafafaffccffccffccffccffccffccffccffcc
  | 1, 1 => 0xfaaafaaafaaafaaafaaafaaafaaafaaa000000000000000000ff00ff00ff00fffffffffffffffffffaaafaaafaaafaaa05050505555555550505050555555555ffffffffc8c8c8c8ffffffffc8c8c8c8cfcfcfcfcfcfcfcfcccccccccccccccc0000000000000000f0f0f0f0f0f0f0f0fffffffffff0fff0f0f0f0f0f0f0f0f0
  | 1, 2 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaffffffffeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafa0000000000003333000033330000ffff0000ffffff00ff0000000000ff00ff0000000000fffffffffafafafaaaaaaaaaaaaaaaaafffafffafffafffafafafafafafafafa
  | 1, 3 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffff0000ffff0f0fffff0000ffff0f0f000000000f0f0f0f0f0f0f0f0f0f0f0feaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafafafafafafafafaaaaaaaaaaaaaaaaababababababababababababababababa03030303030303030303030303030303
  | 1, 4 => 0xff00ff00ff00ff00ff00ffffffffffaaaaaaaafafafafaaaaaaaaaffffffccffffffccffffccccffffcccc0000000055555555555555555555555500000000ffffffff55555555ffffffff000000000000ffff0000ffff0000ffffaaffaaffaaffaaffaaffaaffaaffaaffccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8
  | 1, 5 => 0xaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0f0fffff0f0fffff0000ffff0000afafafafafafafafaaaaaaaaaaaaaaaaccffccffccccccccccffccffccccccccffffffffaaaaaaaaaaaaaaaaaaaaaaaafafafafafffffffffafafafafffffffffff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffffc8c8c8c8c8c8c8c8
  | 1, 6 => 0xffffffffffaaffaaaaaaaaaaaaaaaaaaf000f000f0f0f0f0f000f000f0f0f0f000000000000000003333333333333333cccccccccccccccc0000000000000000000f000f000f000f0f0f0f0f0f0f0f0ffafafafafafafafafa00fa00fa00fa0000000000000000000505050505050505fafafafafafafafa0000000000000000
  | 1, 7 => 0xffffffffffffffffffffffffaaaaaaaaffffffffbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaff33ff33ff00ff00ff33ff33ff00ff00ccccccccccccccccccffccffccffccffcc00cc00cccccccccc00cc00ccccccccffffeeeeffffeeeeffffaaaaffffaaaaccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 1, 8 => 0xf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffffccccffff0000ffff00003333333333333333330033003300330000f000f000f000f000f000f000f000f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffffffffccffccffffffffffccffcc0f0f0f0f0f0f0f0f0f000f000f000f00aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
  | 1, 9 => 0xaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffffff00000000f0f0f0f000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffffffff0505050505050505ffffffffffffffffffffffffaaaaaaaaff00ff00ff00ff00ff33ff33ff33ff33f0fff0fff0f0f0f0f0fff0fff0f0f0f0
  | 1, 10 => 0xcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdff00ff00ff00ff00ff00ff00aa00aa00ffffffffff00ff00aaaaaaaaaa00aa00ffffffff00000000ff00ff0000000000ffffffffccccccccaaaaaaaa88888888aaaaaaaaaaaaaaaafafafafafafafafaffffffaaffffffaaffffaaaaffffaaaaf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3
  | 1, 11 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffffffffffffff00ff000000000000000000000000005555555500000000fffffffff0f0f0f0aaaaaaaaa0a0a0a00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affff0000ffff0000ffff0000ffffffff0505050505050505555555555555555505050505000000000505050500000000
  | 1, 12 => 0xfffafffafffafffafffafffafffafffaaaaaaaaafafafafaaaaaaaaafafafafafffffffffffffffffafafafaaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000fafafafafafafafac8c8c8c8c8c8c8c8cccccccccfcfcfcfcccccccccfcfcfcff0f0f0f0fff0fff0f0f0f0f0fff0fff0
  | 1, 13 => 0xff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00000000ff000000ff0000ffff0000ffffffffffffffccffccccccccccccccccccfafafafa00000000aaaaaaaa00000000fcfcfcfcfcfcfcfcf8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a00000000000ff00ff00000000ffffffff
  | 1, 14 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffffffccccffffccccffffccccffffffffffffffffeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00ff00ffffffffaa00aa00ff00ff00aa00aa00ff00ff00ffff0000ffffccccffff0000ffffccccffffffffffffffffeaeaeaeaeaeaeaeafafafafafa00fa00fafafafafa00fa00
  | 1, 15 => 0xffffffffffffff00ffff0000ffff0000ffffffffcccccccc0000000000000000c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0fffffffffffffffffa00fa00fa00fa00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccaaaaaaaaffffffffaaaaaaaaaaaaaaaa
  | 2, 0 => 0xccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000fff0fff0f0f0f0f0fff0fff0f0f0f0f000000000000000000f0f0f0f0f0f0f0f88888888cccccccc88888888cccccccc00ff00ff00ff00ff00cc00cc00cc00cc
  | 2, 1 => 0xccccccccc8c8c8c8ccccccccc8c8c8c800ff00ff00ff00ff00ff00ff00000000000000003333333333333333333333330000000000ff00ff0000000000ff00ffabababababababababababababababab3232323232323232323232323232323200000000333333330000000033333333ccccccccccccccccffffffffffffffff
  | 2, 2 => 0xaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00cccfcccfcccfcccfcccfcccfcccfcccffefefefefefefefeaaaaaaaaaaaaaaaa33303330333033303330333033303330
  | 2, 3 => 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffc00ff00ff0000000000ff00ff00000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ccccccccffccffccccccccccffccffccffffffff00000000cccccccc00000000
  | 2, 4 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00ff00ff00ff00ff0000000000000000ffffffffccccccccffffffff00000000ffffffffffffffffc0c0c0c0c0c0c0c0333333330000000033333333000000000f0f0f0f000000000f0f0f0f00000000
  | 2, 5 => 0xffffffffffffffffffccffccffccffccfffffffff000f000fffffffff000f000fcfcfcfc00000000fcfcfcfc00000000ffffffffcc00cc00ffffffffcc00cc00fffffffffffffffffcfcfcfcfcfcfcfc33333333333333330000000000000000fff0fff000000000fff0fff000000000fcfcfcfcccccccccfcfcfcfccccccccc
  | 2, 6 => 0xfffffffffffffffff000f000f000f000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000fff0fff0ff00ff00fff0fff0ff00ff00ffffffffffffffffcc00cc00cc00cc00fcfcfcfcfcfcfcfccccccccccccccccc
  | 2, 7 => 0x30303030303030303030303030303030ffffffffffffffffffffffffccccccccffffffffc0c0c0c0ffffffffc0c0c0c00f000f000f000f000f000f000f000f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x8030301400a040180802005
  | 6, 0, 0 => 0x1006021088012c000200c041f0c02580004018083c0104b0002c030102c3a0960007008030106c0ac0001808340506025800080200c041902b0000803008602e0960005808030a81412c000a01006020082580003098440a1204b000080301044200960001006020783812c0001834040106025800030102c0a0a04b0001004018080e056
  | 6, 0, 1 => 0xb85a2c0881424c00040580602058158001c0200c040104b0002c030101456096000100602008a812c00018a422050602580003068180a0c04b0000803010a04e0960002008030104448c000401006020086180004018084c0504b000080301004140960001006021281400c000200c04240488d80004018880a1704b0002c03058142e096
  | 6, 0, 2 => 0x1006020780412c001b01006020082580004018d4040104b0000803010d0020960000c04070283012c330200c04010488dc000401808022104b000100301044020c60000c04010602446c000b00c040b0082580032018082205093000080318814240960001006021808012c0001808221f0602580003088042e0c04b00006021781424096
  | 6, 0, 3 => 0x1981006060282446e000200c043d02825800080200c2a1102b00008030101c0a09600010063c028ec12c000200c2a050488d800160200c043a04b00006020c81418096000202c040180802c000200c0c05150258000401854720511b00008030109030096000580602058e012c000b01006020f82580004018540a3704b0002c04018042e096
  | 6, 0, 4 => 0x5808030109012c000200c04460282580004018440a1222b00008032201486096000105a020880412c000200c0411091098001c04010060200b0000803011040a0960001006022004812c000200c04071f825800080200c1a0200b0006c04018180a0960000c04111203012c000180802180602580004018d40c0504b0005c0301044023e6
  | 6, 0, 5 => 0x1006010b82446c000a00c040b028258000401808440504b000060208814244e60000c04112683012c0004010060d0301580004018540a1804b000080301044980960001006021c87c46c000200c04050912d80004018080a4a04b000080316044020960001006020f8dc12c000200c0401049258000301044901204b0000602008308e096
  | 6, 0, 6 => 0x1006060282492c0001854220506025800080200c040111b0000803010048e0960005806022901412c000401006020887d8000401808020928b00008030107c12236000b85a020781424c000200c043d0e825800040181c0a1704b000080301014a0096000100602008249ec000401006110085d80004018080e1d04b0002c030100418096
  | 6, 0, 7 => 0x8030f01476096
  | 7, 0, 0 => 0x100602058443a09700010060208970240970001006020896cb209700010060d128142e0970001006022d0440a09700010060203814b20970001006020296030097000100639028482e2370000c041102848ae0970002008030101442127001580602058440a097000100655028483054700010060d010943a09700010062c08814240970001006021c8483a237000200803010440a537
  | 7, 0, 1 => 0x10066a0881476097000100602348440a097000100602340440209700010ce020284830097000100602089982409700010060b088142e09700010ca2d010440a09700010060208814c80970000c04110298c1809700010060208814c409700010060208984b209700020080301044c01d700010060208814be0970005806022f0e024097000200803010d00a1270001006022e8440a097
  | 7, 0, 2 => 0x1006020881486097000b8060208814247170000c22053804818097000100602378440209700010060208814dc09700010065508814b254700010060203814da09700010060d030440a0970001006021c81424517000b806021a014243e7000100602029b0300970000c0411028041809700020d603010440a12700058080301094020970001006680a8440a0970002008030103c0a127
  | 7, 0, 3 => 0xc0425028601809700020087a010440a127000002c04018080209600020080301044f2127000b80602128440a3e7000b8060207814243e70001006052c8602e0970000c047808814180970001006053b8842409700010060202848ec09700010ce02089d4240970002008033a0440a12700010060208804a6097001cc0411028481809700010061139014b20970001006022c87430097
  | 7, 0, 4 => 0xb80602089e4243e7000200803069100a127000100602410483a097000100602408440a0970001006020f014b20970001006020881456097000b8067408814243e700010060205814122370000c041102980180970001006803f84830097001f85c03010440a1270001006023e8940a097000200803068084a057000100611029f02e0970001006023d8a0b209700010ce0208814b2097
  | 7, 0, 5 => 0xc041102960180970000c04120e8601809700010060208a2824097002180803089dc240970000caa110284818547000700803012240a1270001006250a8440a097000b80602088483a3e700010060244014240970005806022f014b2097000200803010450e12700218060242848300970001006024204830097000100602128450609700010062508814ee0970002008030102c22057
  | 7, 0, 6 => 0x10060d0109402097000105a02128440a097000105a020781424097000cc080308a0c240970001006020c814b20970000008030a8440a096000100602468440a09700020080301014b218700058080301094700970000c0a120c05c180970001006020881518097000100680089fcb2097000701004018084a057000100602028ec300970022c08030104402097000b80611028482e3e7
  | 7, 0, 7 => 0x1006024a0440a0970001004110284926097000cc0803030440a09700010060205844020970000c041e0284818097000cc069202848300970001006020881522097000100602480440a0970000c048f088141809700218060208a14b20970001006021c8443e09700010060208a10b209700058080301014020970000c047b1404818097000100611028491c5470019c04110284818097
  | 7, 0, 8 => 0x10060208a683a0970000c0425028308e097000105a02088483a097001580803010440209700010060208a643a09700010060214049300970002008030106c220570000c22052c85c1809700000080306808020960000c04112c8741809700010060202a5c30097000580803011e00a0970001006023401430097000100602038440a097000100602088152c097000100602088152a097
  | 7, 0, 9 => 0xc041142048180970001006021284540097000100602088153e09700020060202848300c7000cc069208814b209700010060208a783a09700010062c128440a09700010061102a682e09700010062c0781424097000113a0208814240970001006020284938097000105a11028482e0970000d00113f8481809700010060212814124970000c04114d814180970001006021284470097
  | 7, 0, 10 => 0x1006020881550097000100611028494e097000100602530440a097000114a7a01044240970001006023d84402097000100602088154809700010060208815460970001004110284944097000200803010450612700020080308814ee127000100625088742e0970001006022e83c0a097000100602300743009700010060212844b80970001006020797024097000200803010440aa17
  | 7, 0, 11 => 0x200803010440209700010060202ab4300970001006021a014b209700010060208ab024097000100602078155609700010067402848300970005808030123c0a097000200803010182205700010060202884b209700020060208814b20c700010062c088483a0970000c04aa0881418097001ac060202848300970000c0411028ec1809700010060212aa40a0970001006020301412237
  | 7, 0, 12 => 0xc041102a5c18097000100602088496ab470000c046808814180970001006112e0482e09700010060202849660970001006021287412237000100602590440a09700010060208815620970001006020880412b07000200803010440a9a700020082d010440a12700010060d011e00a09700010f4020284830097000100602088155e0970001006023c84830097000115c020284830097
  | 7, 0, 13 => 0x10067408814b209700010060212814124f7000200803128440a177000100602089b83a097000b85a0208814243e70005808030126c0a09700010060205814300970001006020c8440a09700058060212814180970001006550f01424547001ac060208814b209700020080301094221d70001006250285c12237000100602088144e097000100611029902e09700010060207814b2097
  | 7, 0, 14 => 0xc04115d0481809700010060d128180a097000100602340443e0970001006021c814b22370002008030104470127000117267010440a09700010061102aac2e0970000c0405108481809700010f40208814b2097000100602089e4b209700010060212845700970000c04110294c18097000100602088156e0970001006023a88424b470000c04b6028481809700010060208aac3a097
  | 7, 0, 15 => 0x200803088483a17700020080301044b8127000100602028498209700010060212844eab4700010060d22014b209700010065508814760970000c041102b00180970000c0411028497e3e70000c041102af8180970000c04113007418097000100602088157a0970001006bc08814240970000c0434028481809700010060208aec24097000200803160440a1270001006021281412517
  | 7, 1, 0 => 0x1006250285d88097000b8060208970243e700010060218014b20970000ce8110284818097000200803012a40a127000100602089b43a097000100625088042e097000100602618940a097000b8062c08814243e7000200803010940a237003080803089fc2409700010060d0109570097000b8082d010440a1270000c040f0284818097000000803068180a096000b808030104402097
  | 7, 1, 1 => 0x100602128443e097000b8060202848303e70001006c90881424097000580602058440a0970000c04390284818237000200803010440a2070001006026401424097000000803088042e096000100602638440a097000200803010440aab7000118c020881424097000580803011a00a097001e8041102848180970000c04113c84818097000100611029b42e097000100602088498a097
  | 7, 1, 2 => 0x58060266814240970001006021280412237000000803010443e09600010060202a8430097000b8060208815563e7000200803010440acc7000100602088159609700058080301014a60970000c041136074180970000c040b08814180970000c1a44028481809700328060208814da097000100602550440a097000b8062c08814240970000c1a0212814180970001006550881424717
  | 7, 1, 3 => 0xcc06d4088142409700010060208815a6097000200803013482205700011a27a010440a097000b8060208814b23e70002008030104570127000105a2c08814240970002008030109422017002180803010440209700010061102a582e097000100602418483009700010060268014240970000c22053605c180970001006053b84830097000100602088159e0970001006026701424097
  | 7, 1, 4 => 0x500803010940a09700010060202861b60970000010040180822016001ac0655088142409700011b402088142409700010060208815b2097000105a020897024097000100602030143009700010060208815b009700010060208b5ca60970000c045e02848140970000c04052c86018097000200803010440a6d70001006d608814b209700010060208815aa0970000008030100412236
  | 7, 1, 5 => 0x105a020881556097000100678088142e097000100602128743009700010060d011a00a09700010061508814b20970001006550104402097000100655128440a547000200803088154217700010060208814240070001006023c0443a09700010060208815ba09700010060208a0cb2097000100611029dcb20970000008030101c0a096000105a02028483009700010060208815b8097
  | 7, 1, 6 => 0x1006021c04830097000b8060208814da09700010060208b8424097000105a0208814b20970000c04e0028481809700010060d01014a60970005808030102c0a097000100602078142409700010ce02128440a09700010062c089702409700010060202849be097000100625028602e097000100602088157c0971981006de088142409800010060212845ae09700020060208814d80c7
  | 7, 1, 7 => 0x1006e701044020970001006022e048300970000c041102b9818097000115c0208814240970000c04114184818097000100602088155a097000200803010440a0170000c22053b84818097000100602728440a0970000c041102849c8e37000100602089603a0970000c041102a841809700010062c0284830097000100611560482e097000100602028041223700010060208815c4097
  | 7, 1, 8 => 0x1006020f0483a0970001006020897156097000200803010940a18700010060208815d609700010060212814140970000c04060881418097000100602088e0b209700010068012844fe097000100602750440a097000200803011e0220570001006021e014b209700010060274814b20970000c041102849d009700010062c0881556097000100611029602e0970001006120e8602e097
  | 7, 1, 9 => 0x10060202aac3009700010060208af43a0970000c041102a6818097000100611029b02e097002180602128450a097000b40411028481809700010061e028482e0970001006bc088483a0970001006021284508097003bc0803770440a127000200803010440a60700010041102849da09700010062c08814b20970005808030104402097000100602089b03a09700010060208bb024097
  | 7, 1, 10 => 0x700803010940a09700010060208bd4400970000c0425088741809700058065e028482e0970001006f408814240970000c041102bcc18097003c804110284818097000000803010640a0960001006112c8742e09700010060208970b2097000100602088041809700010060212814540970005806022f0483a097000100602028803009700010060208bc40a097000100602780440a097
  | 7, 1, 11 => 0xc04111c0481809700010060212844480970001006021280430097000200803028483017700010060208814f8097000100602089d4400970000c04117d049f20970000c4a110285c18097000200803010483a18700010060d0102c0a09700010060254814b209700010060202b30300970000c041102be01809700010060208815ee09700011ec2d01044240970001006440284854097
  | 7, 1, 12 => 0x1006c8028482e097000200803010780a12700010060245048300970001006024101424097000100602340146e097000100602290440a097000100602029b4300970002008030123c220570001006027e0440a0970000c58110284818097000200803011ec501270001006027d81424097000200867010440a127000cc0692128440a0970001006025c0483009700010060208aa002097
  | 7, 1, 13 => 0x202c03011780a1270001006110284a00097000580803010180a0970005806021282c0a0970001006023a84830b470001006021c8440209700020080301044b21d70000c22120e85c180970000c04112e0481809700011fe020881424097000100602089d424fe700000080301044480960001006020d8440a09700000080301004300960000c04057e84818097000200803010440a6c7
  | 7, 1, 14 => 0x1006020884a08097000100602482a40a097000100602340e40a2370002008030104536057000200602128440a0c700010060208ae0b20970000c04a90284818097000100605508602e097000100703010940a0970001006020284a042370001006151c8440a0970000c041102c041809700020080308814b217700010060d0104402097000cc06de08814240970000c04250283012237
  | 7, 1, 15 => 0x1006021284614097000580803010943a097000d80803010940a0970000c041102880180970000c041102aac18097000100635010940a0970000c04114284a12097004200803010460e12700010060208804123e70000c0506028488e097000100602340443a097000100602088160a097000002c030102c0a09600020080340044fe1270000c040536060180971981006021281412238
  | 7, 2, 0 => 0xc041102b30180970001006e7030440a0970001006020884a1a097001ac0602128440a09700010060208874a6097000580803128142e0970001006021c814244970001006741a014240970001006021283c0a097000100602089d4b2b470001006020f20c240970000d24110284a180970001006020881616097000210c03010450a1270002008030104508127000100668088142e097
  | 7, 2, 1 => 0x10060212844f20970001006021a0483a0970001006020881622097000100605108482e097000200611028482e0c70001006020884a20097000100602128461e097000100674128440a09700010060208815b60970001006020280430097000200803010440a3b70001006110294c2e0970001006110284a1c097000100602108483a097000200602088483a0c70001006021a1e424097
  | 7, 2, 2 => 0xe28110284a26097000200803011a02205700010060208815f009700000060208804180960001006020887cb2097000100602089d402097000100602078483a097000206603490440a12700010060234014122370000c0411029b418097000100602088153c097000100634028482e09700010060208c48240970000c04115c0481809700010f402128440a0970000c04250880418097
  | 7, 2, 3 => 0xc22055085c18097000cc080301044020970001006020294c122370046e3403010440a1270000c04118c84818097000202c04018084a0570000c04113a84818b47000100602340440ab0700218060208c602409700010061102c5c2e097000100602088162c0970001006020884a2a09700010060f028482e0970001006020298030097000200803010440a977
  | 8, 0, 0 => 0x803012a40a1204b80008038e80822050902600003010440a12060256900000010060212814122370000c0411028482e0c04c0000803010440a128e0260000401809a8110284813000000100611090742e09700000080301044b81204b8010c04018084a11028260003301808220509030130000200c04117d01424098000000803160440a1204b8000803010440a127202600003010440a7f09030130000200c2205090602e098
  | 8, 0, 1 => 0x803010440acc04b8010c04018440a120b826000040195404250881413000040100602088142418800218080301044241d04c0000803010440a1205026000000200c04110288012e0001808225e0284818098000205c04018082205094000000401808220555825c00040180a3e11028481300084010060208814240980000d000208814240c04c00000080200c042508815c0004018084a1102874130000200c041102c7824098
  | 8, 0, 2 => 0x20091a01808220509400008032a80822120e826000000200c04115c04812e000001006021284402097000cc08032a8440a1204c0000803010440a590488e0000401808220509484130000e01006020881424098000001004018440a120bb800080301044b805090260000401808220509480130000200caa11028481254800010060208814242a04c00000080200c041109075c000401834043902848130000b01006022201424098
  | 8, 0, 3 => 0x580803011780a1204c0000003010440a6c06025c00160200c0425088141300000010061102a842e0970048c0803010440a1204c00010860200c04110284a0000401808f60509060130008d8100602088142409800000080301044ea125a380008033500822052c8260000401808220509424130000200dce02128440a09800000000401808220104b00008032a8440a120b826000000200c0411029b412e000200c041102c8824098
  | 8, 0, 4 => 0x100635010440a1204c00194040180822052c826000080200caa0208814250000200c041102848132480001006023d8440a5904c0cc0803010440a120488e40004018084a1102804130000200c0425088150a098000100602340e4220504c00008038180822050902600004018084a110283013000040100602028483009800010060208814250204c000060208814240c0488e000080200c0411028483b00004010060208a240a128
  | 8, 0, 5 => 0x803010940a1804b800080308814241706026000000200c04780881412e007781006020881424098000100602088483a0c04c00010040180822052c82600004018080a120c494130000200c0492128440a09800058080308814241704c00008030103c220509026000000200c04110280412e006101006020881424098002180803010450a1204c0002c040180822120e82600004018082205092fc130001b01006020881424098
  | 8, 0, 6 => 0x202c040180822050940000803010942205048fa00004018081e05090247d000000100655088142454700010060208814240938c000080306808bc050902600004018340425088141300017010060202848300980000c047b08814240c04c00008032a808228309026000330200d241102848130000200c04de0881424098000000803010440a6004b8024e040180822050902600004018084a3908814130009301006020881424098
  | 8, 0, 7 => 0x200803010440a8509400008031c8440a120b8260002e0200c041102964130000200c1a02088483a09800010060208b340a1204c0001004018082205090320007e0200c04110284813000000100605090602e097000100602940440a1204c0000803010e422120e8260000401808220509260130000400c041102848180980001006020881424b504c00008030881424178e026000000200c04110296012e000001006020907430097
  | 8, 0, 8 => 0x1ac0803010440a1204c000001601808bc0509025c0004018440a120b8247d000000100602089643a097000100602088483a091f400008030101424180493e000000200c0411029b012e000001006020f014240970000c041102848180971c0000803068440a120b826000000200c048f0881412e000200c04750288424098000200803010440a28094000000401808f62809025c00040180822052c8601300000010ce020881424097
  | 8, 0, 9 => 0x218080301044ea1204c00000080200c040509061c0004018080a120e860130000200c042508814fe098000100602088142409954000000401a00227f09025c000401808720509024470000200c0425088141254800000080301045360504b800000301094220506025c00040180822120ec84130000200c0425089d40a098000100729010440a1204c0000004018440a590b825c00080200c049208814250004301006020284830098
  | 8, 0, 10 => 0x100602128440a1704c0000803014ac22050902600004019540405090601300043010060208814b209800218080301044fe1204c0000803011f4220509026000080200c1a020881425000840200803010440a128000010c03010450a1204b800000401808228409025c0003010440a120c030130000200c041102c6024098000200803010440b0709400010040180872110284a000330200c042508814130001700c04110284818098
  | 8, 0, 11 => 0x10062c010440a1204c0000803011a04a1102826000330200c04110907413000000200803010440a59700010060208814b21d04c000000308814241706025c000401a00042508814130000200c04110296440098000200803010440a121f40000803089d40a120b826000000200c0411028ec12e00198100611029fc24098000000602088483a0c04b800080301094220504ad2000038a008220509030130000200c04113a8483a098
  | 8, 0, 12 => 0x218060208814240c04c000080308814241704c920012e0200c041102848130000200c04110284a18098000100602128440a5304c00000040180822054b825c00000200c04680881412e000200c052d088142409800010060237894220504c00008032a80822052c826000160200c04111c04813000000cc06920881424097000cc080308814241704c00038080200c04110284a000080200c04ee08814250009601006020881424098
  | 8, 0, 13 => 0x200803010440a122a40000803089780a120b826000160200c040509060130000001006020288424097000001003010440a1206380008039780822050902600003010440a120e830130000200c04110284812e38000b806020881424091f400010040180822750284a000080200c0411220142500000010060208814a60970046c1004018082205094000080301044bc120e826000040180822052c9b413000000580803010940a097
  | 8, 0, 14 => 0xd603010440a1204b80010040180822050905e0000401808220598848130000001006020781424097000105a020881424091f40000655010440a120602600004018080a8509060130000200c0405090601809800020660401808220509400000040180822600e825c000401808220509024930000001006021a0142409700010060208cc00a1204c00010040180822053f84a00003010440a120611c1300017010060208814243e8
  | 8, 0, 15 => 0x100602088150a5904c000100401808225e0284a00004018084a0b08814130000200c0411029641809800000087a010440a1204b800000401808227909025c000401809521102848130000200c04920284830098000100602089d4501204c000100401a0004110284a00004018082205092381300000010067408814240970001006113a814ee1204c0002c040180822052c826000080200c041102849690000180a0c110284818098
  | 8, 1, 0 => 0x123403010440a1204c00008030124822052c8260000401834040509060130000200c0411090741223800158080301094220504c000000401808161102825c0004018b02205090247d0000200c04390284830098000000803069100a1204b800080399008220509026000331700c041102848130000200c0411028a0b2098000000803068084a0504b80008038a008220509026000ef04010060208814250000001006021c81424237
  | 8, 1, 1 => 0x10060208ccc0a1204c00008030680822052c8260000401808220509024a3000018082205140481809800010060202848312004c0000803011ec4a110282600003010440a8509030130000200c043908814b2098000100602088483a099540000004018080a590c025c0003010440a120644c130000200c040509060123e800010060208814240927c0002c03010440a120602600004018440a120b824470000200c04112e048123e8
  | 8, 1, 2 => 0x5c03010440a121f38000803011ec22120e82600003010440a12063e4130000200c04110284813358000100602618440a1204c000080301094220504ac2000080200c04110284847000018092411028481809800010060d01045701204c0001004018084a1102826000040180822052c8247d0000180822fa02848180980000c041102849c80c04c0000803010440a592c0260000401cd0041102848130000200c041102aac123e8
  | 8, 1, 3 => 0x20080301044241d04c0000004018440a7709025c00330200c040509060130000183404110284818098000000803010440aa104b8000803010466e050902600004018080a7f09060130000180872110284818098000100602830440a1204c00008030101424180495200004019ec22050905c130000000c04050906018097000100655010780a1204c0000803088142417620260000401808ea0509060130009b01006020881424098
  | 8, 1, 4 => 0x58080301014501204c0000803010440a5904952000000200c04060881412e000000c041102964180970001006020284830095a4000060208814240c048fa0000401808227502964130000200c041122014b209800010060202848301704c0005c040180868050902600004018080a120c4e0130000200c04110284812fe800020080308814241704c000080301045ea052c82600004018084a06088141300000010060208a0c24097
  | 8, 1, 5 => 0xb8080301044f21204c000080340008227509026000000200c04250887412e000200c0411029642e098000500803010440a1204c0005c04019d02205090260000401808227509025690000200c04110296476098004e40803010440a1204c000100401808f6110284a000000200c041102a6812e00000105a020881424097000cc0803010440a5904c0000803400080a120c0260002e0200c042508814130000200c0411029fcb2098
  | 8, 1, 6 => 0xc04110284818092a4000000401808223809025c002e0200c22050905c130000200c04110907676098000100602340440a5904c002740401808220509026000160200c043902848130000200c0411029646e098000100602088483a1804c0000803010440a6c060260000301044ea0509030130000180822440284818098000100680010440a5904c0005c040180822120e826000000200c4a110285c12e000200c04110296412b48
  | 8, 1, 7 => 0x200c04112f014b2098
  | 9, 0, 0 => 0x200c04112f014240980200d000208814240980200c04110284812b480200c0411028482e09819810060208814240980200c0411029fc240980200c041102848125480000c041102848180970200c04113a814240980200c0411220142409800010060208814b20970200c041102848123e80200c1a0208814240980200c0439088142409800010060202848300970200c04920881424098
  | 9, 0, 1 => 0x200c0411028a0240980200c041102a14240980200c041102848180980b010060208814240980200caa020881424098000200803010440a1270200c0411028483a0984301006020881424098000100611028482e097000100602088483a0970200c041102848300981701006020881424098000100602128440a09704010060208814240980200c047b08814240980200c04110284812238
  | 10, 0, 0 => 0x1006020881424097
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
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
  | 0, 0 => 0xff003f0e7ffccff00ff0fc180000001f87000007fe60007fa3f0003f003c1f87c3c3c3c33ce600000007fffffffe0000000000fff0000000000000fffffff00000000001fffc00007fff8007ff380003800001f8703c303c23cc6001fe000000000000000000000
  | 0, 1 => 0xff003f007fe00ff00ff0fc1f00007000003f0e07860784798c003fc00ffffff803fffffc3ffffffffff800000001ffffffffff00000003f0e7ffcc00000000007ff807fe00000000007f80781f3fffffff000000000000000000000000007ffffffffffffffffff
  | 0, 2 => 0xfffffffc0007ffff0000fff0018007f801ffffffffff807f87e0c0000000fc3800003ff30003fd0001fe007fffffffe0000000000fffffffffff800000000fff001f1c78719c0738ce6666666565a8003fc00fc01ff803fc03fc3f07c0001c00000fc381e181e11e63
  | 0, 3 => 0xfc000fc00007e1c0f0c0f08f318007f801f80000007f800007e000fffc0ffc3e0783c3c3c3cc318001fe007ffffffffffffffffff00000003f0e7ffccffccffaff58007f801f873ff007fffff87ffc003fc00fc39ff803ff33fc3fd7ffe01ff81ff003fe01fe01e07c
  | 0, 4 => 0xfc0fffc3800719c0ccc0cc8cb10007f801f873ffe6000000000038e3ff8cfc39fff33ff33febfd63fffe3fffff03c7e1e7e1ee19c000ff0000000000000000000000007f801f873ffffff807f87e0c003fc000001f8003c003c03c07f8001f80000e03818181811862
  | 0, 5 => 0xfff00ffff007fe0000ff00f03e7fffffffffffffff80000000003ffc0000000000003ffffffc00000000007fff00001fffe001ffcfffffffc0f180033fffffffffffff807fe000000ff800000780000000000fc3800003fffc003ff800000000000fc001e001e01e03
  | 0, 6 => 0xff00380071800cc00cc0c810007f801ffffffffffffff87ffc003fc00fffe00003fffc003ff8001fe007e00ffc00000000000000000003ffffffffffff000ffe7fffffffffffffff80000000003ffc03fffc00007fffc0003ff00001fe007000ff001f801f81f03
  | 0, 7 => 0x7e1c0f000f00f01800000000000000000000000000003fc00fc3ffff3ffc03fc3f06001fe007e00e3001fe01981f820000000380e00000cccc000cb4000000000003f0e07800780780fffffffffc01ff803fc03fc3f06000000001e0fc3e1e001e01e03
  | 0, 8 => 0xff00000000000ff00ff0fc18007f801f87000007fe60007fa000000000001ffffc0003ffc00600000007e0000001fe00001f80000ff00380e71800cccccc0cb57e0007e1f87c0f0787878798630003fc00fc39fff33ff33fc3fd607e0007801ffc01fe01fe07e0f
  | 0, 9 => 0xfff00ffc00000000000000000000000000000000007fffffffffff0003f00001f8703c3c3c33ce7c0001c00000fc381e181e11e63000ff0000ff801ff00ff00f03e7ff807fe078c00ff80198078050003fc00000000000000000000007ffe0781e0fc3e01e1e1e618c
  | 0, 10 => 0xfffffffc00000000fffffffffff1c7ff19ffffffffffe67fd7fafffffffffffe00003fffc003ff8000000000000000000000000001c7001cc0f180033003300500a00000001f873ffe600000000000003fc000000000000000000001ffe01ff81e30006601fe01e07c
  | 0, 11 => 0xffff0fff80e719ccccffccfcbf00000001f803ff00000000000038e3ff8cfc39fff33ff33febfd7f8001f801e0fc3e1e1e1e19e73fc000fc00f0701c0f0f0c08f3970000701f873ffe67860784798ffffffffe039c6733333332b2d400000000fe31cc66666666a695
  | 0, 12 => 0xfff00fc000000000fffffff0007e0007e00783f0f87fffffffffffffc38ce039c6733fffffff2d40000000701cffffe0000000000e38f0e3380e719ccffffccafff71c7ff19c0738ce6666666565abf0003f003c1f87c303030230c5c7fffc7fe1fe3f9f9f9f9f79ee
  | 0, 13 => 0xff8ffff3ffe7fffcfffcffeffd80000001f87f8fe7800000000000000000e039c67300000000001ffffffff01ce3399ffffffffff00000003ffffffff00000000007fffffffffff8ce67fffe657ffb8e3ff8cfc39fff300000000001ffffffffe1cfff99ff99ff5feb
  | 0, 14 => 0xf000000f0f0000f387ff807fe07fc00ff80000000003fffffff03c1f87c3c3c3c33ce600000007fff000000000000000fff0000000000000fffffffffe00000001c7f000007e7e0007de000000000000000000000000000000000001e000001fffe001ffc
  | 0, 15 => 0xf000000f0f0000f387fffffffffffffffffffffffffc003fc00ffc1ff803ffc3fc3fe7ffffffff01ce3399999999596afc0fffc3ff07fff0fff0ffcff9fff80000000000007ffffff8003f0003f003c1f87c00000000001c71e1c67e1cfff99999999596a
  | 1, 0 => 0xf07e1f0f0f0f0cf39fe0007e1fffffffff87878679cc000000003c1f87c00000000001f8001f801e0fc3e1e1e1e19e73fc000fc00f000000f0f0000f380007f801f87fff07ff807f87e0ffe3fffcfc39fff33ff33febfd7f8001f87ffffc3e1ffffe19fff
  | 1, 1 => 0xe38f0e33f0e719ccffccccaff5000000000003ffff80007ff800fffffffffc39c6733ff3332bfd438e1e3981e300066666666a695e0000e03fffffffff0c0f08f31fff807fe0783f0f8787878679cc0000000fc01ff803fc03fc3f06001fe007e00ffc01fe01fe1f83
  | 1, 2 => 0xff8f0ff380e719ccccccccacb571c78719c073ffffe66666565abfe3c3fce039c6733333332b2d5ffffffffe1cfff980000000000000ff03fffffffff0000000fff80000001fffc0000000000000038e3ff8ce039c6733333332b2d5c71ffc67e1cfff99ff99ff5feb
  | 1, 3 => 0xe38f0e3380e7ffffccccfffcb5f1ffff1fc0738ce6666666565abffc03ff000000003ffffffc0f9ffe01ff81ff003fe01fe01e07ce38f0e3380e7f9ccfcccfcafb5f1c7ff19c0738ce6666666565ab8e3ff8cfc39c7f333f333eb3d407e0007801f0001e001e00600c
  | 1, 4 => 0xfffffffc0007ffff0000fff001f1c78719f873ffe6666666565abffc03f003c1f87c3fffffffce638e1e398fe31cc66666666a695fffffffc7f18e633ffffffffff8007ffffffffffff80000007ffffffffffe039fffff3333fff2d7c0001c001e0fc381e1e1e11e73
  | 1, 5 => 0xe3fffe3f80e719cccfcfcfbcf77ff807fe000000007ffffff8003fffc3ffe039c6733333332b2d5f8001f801e0fffffe1e1e19e73e38f0e3380e719ccccccccacb57ffffffff873ffe67fffffffffc003fc00fc01ff803fc03fc3f07fffffff8000fc381e181e11e63
  | 1, 6 => 0xe38f0e3380e719ccccccccacb50007f801f80000007f807f87e0c0000000fc3e0783c3c3c3cc319f8001f80000000000000000000fff00ffc0ff801ff00ff00f03e71c7ff19f87000007fe60007fa0000000003c6000cc00cc014029c71ffc60000000000000000000
  | 1, 7 => 0xffffffffffffffffffc0738ce67ffffffffff8e3c38cfc3fc7f3f333332b2d400000007fff03c1ffffe001ffcfc000fc00f07fffff0f0ffff39fe0007e007800000787878679cffffc3fce039c6733fffffff2d4000000001e0fc001e1e1e01e73
  | 1, 8 => 0xff003ff1ffe33ff33ff5fcbfff807e0000000007ffffff80000fffc0ffc3e000003c3c000318001fe000000ffc000001fe0003000ff003ff07fff0ff00ff0fc1fe0007e1fffffffffffff867fffffc03ff03fe0000003fc0000f9ff1e1fe701ce3399f9f9f9df7b
  | 1, 9 => 0xffff0fff80e719ffccccccfcb50007f801f803ffffff807fffe0c0000000fc01ff8000000000001c71e1c6701ce3399999999596afffffffc0f180033003300500a7fffffffffffffffe66666565a80000000fffe0783ffffc3cfff8001fe007e00ffffffe01fe1f83
  | 1, 10 => 0xfc700fcc0f1fe1f3f0f3f0df3b80000001fffc0000666600065a00000000e039c673333300032d000000007fff000000000000000fc000fc380e719ccc0c0c08c3171c78719f873ffe67fe67fd7faffffc38ce039c6733fffffff2d4001fe007e1fffc1ffe1ffe7f8f
  | 1, 11 => 0xfff00ffc0f0001f000f000c0387ffffffffffc00000000000000000000001fc6398cc0000000000001fe00701ce33999801981902fff00ffc00e001cc00cc00a0347ff80000000000007fffffffffc71c00731fc6398cccccccd4d2a000000001e3000660000000000
  | 1, 12 => 0xe38ffe33ffffffccffffffaffff1c7ff19c0738ce67fe67fd7fafffffffffc39fff33333332b2d5fffffff800000001fffffffffffffffffc00000000000000000071c7ff180003f0e07860784798fffc03ff03c1f87c3c3ffc3fcfe001fe007e00ffc01fffffe1fff
  | 1, 13 => 0x3ffffffffffffffffff80000001fffc00007fff8007ff0003ffffffffffffc0000003ffff8001f801e0fc3e1e1e1e19e730000000380e719cc00000000007e07ffe1f803ffe07fe07fc7f8c003fc00fc01ff8033003303205fffffff800000001ffffffffff
  | 1, 14 => 0xe38f0e33f0ff1fcfcfcfcfbcf77ff807e00783f0f87fffffff9cffffffffe3f9fe7f3f3f3f3bef600000007fff00001ffffffffff0000000380e00000ffff000ffe7ff807e0000000007fffffff9cffffffffe039fe733f333f2bed600000007e1cfff99ff98001fe8
  | 1, 15 => 0xfff0000000000000fffffff0007e0007e00000000000000000000003fc000001f8003fc03fc3f07ffffffffe1c00001ff98001fe8000ff003f007fe00fffffffffffffffffe0783f0f87fffffffffff0003f0000000003c3c3c33ce7ffffffff01ce3399999999596a
  | 2, 0 => 0xf07e1f0f0f0f0cf39fffffffff803ff007ffffffffff8e3c38ce039c6733fffffffffe07ffe07fe1f03c1e0000000000000ff003fffffe00ff00ff0fc18000000007fc00ff807f80781f3f0003f00001c0703c3c3c33ce7fffffff8000fc3e00001e18003
  | 2, 1 => 0xe0000e000f07e1f0f0c0f08f31fffffffe0003ffff800000000000fffc0ffc3e0783c3c3c3cc319fffffff8000000000001ffe003e3ff0e3f80ff19cfcccfccbcb701c7f819f8700f06078607906200fffc0f0000000003c3c3cc319f8001f87ffffffffffffffffff
  | 2, 2 => 0xe38ffe3380e7ffccccccffacb5ffffffffc0738ce666667ffe5ac003fc00fc3e0783c3c003c0301fffffffffff00001ffffffffff0000000000000000ffff000ffe7ff807fe0783f0fff878787f9cffe3fffce039c6733333332b2d4001fe007e1f03c001e1e1e018c
  | 2, 3 => 0xfc0fffc3f007fe00ff00ff0fc1fffffffe0783f0f800000000003f03fff0fffffffc3ffffff3ffe00000000000ffffe000000000000000003ffffffffffffffffff80000001ffffffff80000000003f0003f003c1f87c3ffffc33ffe000000001e0fc3e00000000000
  | 2, 4 => 0xffffffffffffffffff00ff0fc1ffffffffffffffffffff8007ff3f0003f003c0007c003c00300e1fffffff8000000000000000000fc000fc3ffffffff00000000007ffffffe0003f0007800780780c0000000fc3e0783c0000000000000000001ff003fe0000000000
  | 2, 5 => 0xffffffffffffe1f0fffff0cfff80000001ffffffffff800007e000000000ffc1fffc0000000000000000007ffffffffe1e0001e70ffffffffff07fff0fff0ffcff981fff81e00000000000000000000000000ffffff8000000000001f8001f87fe0fffe1e1e1e19e73
  | 2, 6 => 0xfffffffff0000000ff00000fc07e07ffe1fffffffffff87fe7fcff03fff00000000000000000001fffffffffffffc01fffffe1ffffffffffff007fe00000000000000000001ffffff007fff8007ff3fffffff03c000003c3c0003ce1f81fff801e0fc3e1e1e1e19e73
  | 2, 7 => 0xff003f0001e000f000f00c07ffffffffffffffff87878679cc0000000fffffffffc003c03c06000000001ff0000001fe00007c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb6dffb6bfbf7ffeeff44ffafd1a0811209f9f090207fe60007fa3f0047f027c9f87c3c3c3c33ce724911257fffffffeaaaaabea20fff44001244a4a95fffffff0002491124bfffc90207fff8007ff3900479024c9f8703c303c23cc7fffffffc91292a5555555415df
  | 0, 1 => 0xb6dffb6bfa97ff2aff00ff0fc1fa008fa04d93f0f07860784798db6ffdb5ffffff903fffffc3ffedb6eeda80000000155555415df82088823f3e7ffcc554455a5102490024a0000000000550000173fffffff9225254aaaaaaa82bbe000000036ed6d5aaaaaaabea20
  | 0, 2 => 0xb6dddb680006dfbf0000fff001db6ffdb5ffffffffffaaffffe8d2488925fefc48103ffb8003ff96dbff6d7fffffffffeabffffa324955243fff920405555aa0511f1c78719c0f38ce6666666565a8927fc90fc81ff803fc03fc3f07cc133cc5a74feb91e181e11e63
  | 0, 3 => 0xfc011fc09b27e1e0f0e0f08f39924ff921f902da007f805507e0c0ffb80fd8360783c3c3c3cc318493fe487eedffdabfeabffffa300000001b3636ac4554455a51036dffb6bf9f3ff207ff77f87ffdb6ffdb5fefdff903ffbbfc3fffb6c01b781bf003fe01fe01e07c
  | 0, 4 => 0xfc9fffc3c9279de0eee0ee8ef9d34ffd31f9f3ffe67fa27fd7e8f9e7ff9cfcf9fff33ff33febfd637fdc37ed9b03c7e1e7e1ee19c249ff24240049400aa00aa0ac1db6ffdb5f9f3ffffffa27fffe8c927fc90b481fd003e803e83f07f8023f81124f03c1c1c1c11c73
  | 0, 5 => 0x49288497f207fe0055aa55052e7fffffffffffffffffffffffffffff324adb37b7effffffffc001b6d55b7ffffb6ad5fffe001ffc7df777dc0c180033aabbaa5aefc9200494000000df800000780012488925fcf848103ffb8003ff848022481240fc001e001e01e03
  | 0, 6 => 0x249ff243c0079c00ee00ee0ec1ffffffffffffffffffffffffffdb6ffdb5ffff6d103fffea83ffe493fe487e40ffc01fe01fe1f83db6aadbfffffffffffff55fffe36dbbb6adbb5b56affffffffffe4908a4afc80486fffc0003ff00493fe487a40ff801fc01fc1f83
  | 0, 7 => 0xb4011b409b27e1e0f040f08f11c9244495244a4a95000000000029b7fe9afcfffff3ffd17feff46493fe487e40f7801fe01dc1f8349222497c9f10040eeee000efe52008d204993f0e07820784788fffffffffea5ffcabfeabfc3fbf680236813e4fc3e1e0a1e19e23
  | 0, 8 => 0x2497724000000000aa00aa0ac1b2cffb29f9f2da207fe65507fad2488925922492a56aaa957ebb800044007e4024001fe00001f806dbff6d7c9f79c40eeeeee0efffe008fe094264592d2d2d29d14fffffffffefdfffbbffbbfebffe4ec224f925bfc01fe01fe07e0f
  | 0, 9 => 0xdb600dbc0890012a00aa00002e49244495244a4a9500000000003b0047b024c9f8703c383c23ce7ec933ed5b76febd5e181e11e63249ff242456c94d5aa55aafad1c9200494020400df80088078001b6ffdb5922525002aaaaa82bbf236cd2293e4fc3e0b4b4b58bac
  | 0, 10 => 0x6db776d648900000aaaaaa0aeffbefffbdffffffffffeefffffaffffffffffff6d5abfffea83ffe9244492c9120000155540015dc1860018c0c180033003300500a49244495fdfbfff72aa22ad2882db7feda9225254aaa802a82b069240092808100022017600a05c
  | 0, 11 => 0xebaf0eb781e719cccceeccacbf00044001f903ff002a802a82803df7ffdefefdfffbbff33febfd7fc933fd5bf6febf5e1e1e19e73fc011fc09f27a1e0f0f0e08f39f304cf31f9f3ffe67ae27ad798fffffffff27de77bbbbbbbabbfe000000006c10c422222222a200
  | 0, 12 => 0xfff55fc12c4ecbb5fffffffa29fe008fe04f93f0f8787878679cfffff3cefb7ff7ffffffffff2d52491125703cfbffe8888abe820ebaf2eb781e719cceeeeccaeff77dfff7be4fbcee6777777577fff0047f027c9f87c3c3c3c33ce7c7ffdc7fc3fe3f9f9f9f9f79ee
  | 0, 13 => 0xff9ffff3ffe7fffcfffcffeffdc1244415f0ff8fe7a2a2a2da082492224af27de77b91111129041df7efdef03ce3399dddddd5dffdb6aadbfffffffffffff55fffe7fffffffffffdef77ffff757fff9e7ff9cfcf9fff33ff33febfd7fffffffff7efffddffddff5fff
  | 0, 14 => 0x49222496dfb12040fafa000ffe6db006de06fc00ff807f80781f3fffffffb7edfd7ebebebeb3ffe9244492ffff24081fffe001ffcfff66495244a4a95fffffffaee2491124beff890207f7f0007ff36daab6f9225254aaaaa8002bb8924449293e424081f5f4001ffc
  | 0, 15 => 0x480004809f212040f0f0000f3836dbbb6adbb5b56affffffffffdb27fdb0ffc9ff903ffc3fc3fe7efbfbef703cf3bdd9999dd596bfc9fffc3ff27fff0fff0ffcff9fffb324bb66d254afffffffd773f0047f027c9f87c3c3c3c33ce7c71f1c67e7cfff99bb99bb5b6a
  | 1, 0 => 0x240112409727e0d0f050f0cf11ff24cff5fffffffffafafaff9ce400024027c9f87c14141431441fa467fadbf6fc3e1f5f5e19ffffc011fc09f25a160f0f0a00f39936ff935f96fff07ff82ff9fe0ffe7fffcfef9fffb3ffb3febff7fa467fafffffc3e1ffffe19fff
  | 1, 1 => 0xe38f2e33f3e739ccffccccaff5000000000001254a80002af8003ffffffffefdef7bbffbbbabffe38e0e39818300066446644a495f6499f6bfffffffff5d5f5ff31ffb08ffe4fdbf0fd787d78679fc00000006c80da8015401541401fffffffff52ffe55ff55fe1fdf
  | 1, 2 => 0xff8f1ff389e799ececececaebdf9e7c79dc0f3efffe6666efe5abff3e7fef27de77bbb3b3b2baf7fffffffff7efffddffddff5fff000aa03ed3b1344a00000005d600000001fffc90202aaa8002883df7ffdef27de77bbbb33babbd7df7ffdeff7efff99ffddff5fff
  | 1, 3 => 0xe38f0e3381e75bddccccddfcb571fff71fe0fb8ee7676767567bbffd1125491292a57ffffffc0b8924009280ad001aa01fe01e07ce78f1e7393e7f9ccfcccfcafb5f3cfff39e0f3cee6776677577af8e7fb8cf879c7f333f333eb3d406c0007801b0001e001e00600c
  | 1, 4 => 0x2495524000024a950000fff001f9e7c79dfdfbfff76ee66ed6dabffddff5fffffafd7fffffffffe1860e1886c10c422666666a6956db776d436086211bbbbbb5bef80019b6a4990902000000007fffdf7f7dee079f7fff3333fff2d7d8023d813e4fc381e1e1e11e73
  | 1, 5 => 0xe3bf6e3781e719cccececeacf77ffa26de966d25dffffffff8173efbc3efe27dc67bb33bb32b2fdfc933fd13e4fffffe1e1ebfe73f3cf8f3bc9f79deeccccccacb577dfff7bf9f3ffe67ff77fd7ffdb6ffdb5fea5ff803feabfc3fbffffffffdb76febd5f5d5f51fff
  | 1, 6 => 0xfbefafbfc9f79deeeeeeccaeff124bb921f90090007f805507e0c0000000481202814141414c001f8023f8010090241414140145392400928056801ff005500f01073cfff39f9f2daa47fe65507fac00000000102000440044014001cf3ffce481092a1155115415cb
  | 1, 7 => 0x7fffffffe4fbcef7777777577ff8f3e38ef87fc7f3f373736f2d496d5497ffff27c9ffffe0a7ffcfc011fc09f27ebf5f0f0f5ff39b6008b604f909020787850079cffffd7fceb7bf6ff7fffffffaf6d8022d813e4fc081e1e1e01e73
  | 1, 8 => 0x249ff243f60ffe11ff11ff5fc1fffeeff5b66f6fdffffffffd14c0ffb80fd836050283c3c280318493ba480000dbc000001fe0003b49ffb43ff27fff0ff50ffcfd1ffb5dffffffffffffffffafffff6d8036f037e005a803fc0000f9df1e3de703ce3399d9d9d95d7b
  | 1, 9 => 0xf3cf0f3b81e719ffccccccfcb5124ff921f903ff4aff807fffe0e492224afea5ffca95401541401d75e5d6f93ee3399dddd995dfefffffffe4c9c953baabbaa5aefffffffffffffffffffffffffffd2488925fffe4a917fffc14fff96dbff6d7e40fff7ffe01ffff83
  | 1, 10 => 0xfc611fcc9f3fe1f3f0f3f0df3ba491124bfffc90207fff8007ff36daab6ff27de77bbbbb912bbf924911257fffb6ad4aaaa000a20fe499febc9f79deee4e4e4ae39f1c78719d9f3bde66ee66ed6dabfffdbadfb7fd6f77fffffffbfc493fe487e49ffc0bfe0bfe7f83
  | 1, 11 => 0xdb600dbc0db001fa00fa00c03e7ffffffffffedab57fffd507ffc00000000d821884444444544016dbff6d793ef3bdddc89dd5da3db600dbc09f001ee00ee00a03e7ffa20009225254afffffff800061800630f86188cc44cc4544282080021018300066002200a000
  | 1, 12 => 0xefbffef7ffffffccffffffaffff3cfbf39c0f38ce6776677577afffffffffefdfffbbffbbfebffffffffffc91292a5555555415df6db776d400000000aaaaaa0aeff3cfff3969d3fae47d647d47faff4847f527c9f87c3c3ebc33cfedb7fedafe40ffc01ff55fe1fdf
  | 1, 13 => 0x49222497fffb6ad5ffff55fffe00000000dbb490202aaa800288000266da24c96d5a80000001447fed77ffdbf6febf5f5f5e19fff82088823c1e79dcc444444a4107e4fffe1fd93fff07ff07fc7fcc927fc90fc81ff803fc03fc3f06492aa480000000000001540003
  | 1, 14 => 0xe38f0e33a1ef1bcdcdcdcdbcb57ffeeff5ffffffffffffffff9cfffffffff7fdff7fbfbfbfbbffe9244492ffff24081fffe001ffc4922249781e10040eeee000efe7ffaab609225254afffffffd14fffffffff6fdff7bbfbbbfabfff86155867e7cfff99ff98ab5fe8
  | 1, 15 => 0xfffeedbf6cdedfbffffffffaee7f24cff5244a4a955050500514c925dc902481f8003e803e83f07fffffffff7eb6ad5ffdd541fff249ff243f207fe00ff00ff0fc1fedbbfea4f93f0f87d7d7d67ffdb0045b000000000282828028a7df7efdef03ce3399dddddd5dff
  | 2, 0 => 0x972360d0505050c51036dffb6bf903ff007fd57f87f7f8e3c38ce079c6733333332b2d407fdc07ec1b03c1e1e1e1e618c249ff243fffffe40ff55ff0fd18000000002b4006a802a8078083b0047b02049c070383838238e76dbbb6d0000dab740001f58003
  | 2, 1 => 0xf4011f409f27e1f0f0d0f0cf31db6eedb400036fdf80007ff800c06d98054812028143c3c3cc318492aa480000000000001540003e3ef0e3f81ff19cfcccfccbcb701cf7019b0600f060786079062006d98050000000002828280319f8023f837edfd7ebebebebfe73
  | 2, 2 => 0xe79fde7381e7dfccccccffacb5f3cfaf39c0f38ce6666677565ac0b7b80ad8360783c3c143cc300db6eedaffff24081ffff541fff4922249400000000aaaa000aee7f208ff44f93f0fff878787f9cffe7fffcf279e77b3bbb3babbf6037dc02ec1b03c001e1e1e018c
  | 2, 3 => 0xfc9fffc3fa07ff20ffa0ff0fe9ffffffff6fdbfafd7d7d7d67ffff6ffff5fffffffc3ffffff3fff24911250000dbf7e0000abe0009248892bffffffff555555f51000000000dbb5b56aaaaaaafa883f48cff527c9f87c3ebebc33fff24911255bf6febf4a0a0a18a20
  | 2, 4 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffff60003600348007c003c00300e16dbbb6d000092a540001540003fe499febfffffffff5f5f5ff39ffffffff6d4bfa957d557d07f7c092200ad8360783c141414c001248012501bf003fe00aa01e020
  | 2, 5 => 0xfffffffffffff5fafffffacfffc9255495ffffffffffaaaaffe824022240ffc9fffc15541571441b4911b57ffffffffebeaabfe70ffffffffffb7fffafffaffcfff81ff701f20480a05050505006300022000ffffff9015555541441f8133f87fe4fffe1ebe1eb9e73
  | 2, 6 => 0xfffffffffa95b52affaaaa0fefff6ffff5fffffffffffafffffcff27fff0920125482aa82a82ba7fffffffffffffed5fffffe1ffffffffffffa97ff2affaaff0fefa495524bffffff207fffaa87ff3fffffffb7ed6d5abebeaa83ffff93fff85be4febe1f5e1f59ff3
  | 2, 7 => 0x9ee00360001e000f000f00c07fffffffffffffffffffffffffed9266dafffffffffd557d7fc46924009281bf0008001fe00007c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 316 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 316 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 316 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 316 then wireAt i else 0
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
  | 5 => 1
  | 6 => 141
  | 7 => 880
  | 8 => 683
  | 9 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8acc6aae
  | 6, 0 => 0x726281e671ba49316dabdd016d991ebf6ce3b3b1688f1696633ea0965f1af26657937d60562ac7fe547ebf1f5422418b537f9fa7529ea088515e4e8c50392f4d4fdd63bb4c725a35460eaa5945061c884196a3d94146dde14130bf0640bc41653e5ca6713e5942273dad919b3d825a823ba8a0303abb3ab0396dfba538cd269934d7bef533f6bbbe310289dc30794167303c72332dd4e77b2bd108bf2a0de9f829cd053f29ad48e3261d6b822542272d2268b97e20e86e152092aea61fe99f281f0971301e1b2ff21c9378fc17a26f38136adfdf1303d4500f7c8c130f24a4ef0ef5cb580cd500610b9d5cb207fae19b077d83d40470c84c015ef9e1005481f0
  | 6, 1 => 0xe05a3a0bdf514411dddc8d23dd508f0fdc4085addc011c16daf4056fda427486d85a4185d7a063fcd3d96679d2868156d159f199d026fa46ccc80bf3c9ab014cc8e8dc92c62ebf49c5cea3d3c4af5021c094f760c043bb34bf6cea24bbe5a1e7bb8d0de7ba05959cb7a344d7b4c0736bab5d4139a60c9b34a5df4d99a517a725a254f8aba144b06aa0584a879e26720a9b6b3ef299c4b34c95aa9ec0947f430f93be97b9936a6f3e9336d28b92e7006e8f815d008f11dd5b8e519c7f8c08c1be8b788cd989e9ee9488c32a7986ab8a5a84904e9680b2b5f180ab34d97d8ca2467ce580d57cc76525796d243878c93a79775899cb772c21d7748c80f474850c17
  | 6, 2 => 0xfe8efeaafa5c0232f89974faf7569cf1f6eb728af6b97b85f3f4aba0ee659653ebbfcb3de7cb6f04e60dd748e4e87e77e28da70d
  | 7, 0 => 0x137d159a1344705e12f79db51268610c124f981e12373fbc1221086011ed677b11a83f7a1184775f106f59aa0eb85e880e9bbe830e150fb00dcbec5d0dac57240da73adf0d8acb3d0d69f8b30d65691d0d1f9b0c0cd2b54b0cbe7aec0c902a490c7697f70c51f0e90c09eee00bffd62a0be626c50bb538790b6f40850aec1de60a8a9ccb0a6775ad0a448bfe0a35e04f0955fa560891d3ec0845c539076ca8b507335960070f91450693111506702c4b05809f57057d9fd9055a94d3054d91460536ccb80508f76c046c56c70469870f0435a42204311bd2036f2d990313303702bc342702af43b60247ab3101f65bcb01d9bbc6019d61e400bd337000a4a32e
  | 7, 1 => 0x24257b6f23e6a35b23daaaca237cdf75236cd5f922e8322522e2f89f22861e72227764612179fbd520e55250208e2214208cfc25202c095d1ffdbfd21ef4430f1e502afe1e4bb9171e164d8a1dd37b561d5ce7251d5aa8681d3b11581d1043301cfaceec1cadccc41c0c404f1bf5e1041bf0ceec1b6db82a1b69c1021b37b0251ad303bf1abab8251aa030a61a8c94241a1cd7b019a37236196f8b13195e111b191b9f8b18fa93691874ded0182d10ee1823ad1117ed51a617bf34b4178e88c9175808f01735268417115e69166030cc1651579f163d2d17160187df15c9631714e84c7414a27132149d5878149189b6146ac20b13f42cec13b89b3113870ab2
  | 7, 2 => 0x3735b41236c9134d36c2c61036a54b32367e9fd23652973f360e644d3548663335179ab534fe19b334ee810e34dbcbf634b1ebf2341521d83347b6d532c06a06328181fc32607e9c31fa49f931d5f72f31d1db6931cb1f3231b1172130fdb59830fc9c9530f34d8830cc821c30be6335306c487630298b25300dcf042fbfc64c2fa68c182f9746aa2f547a8d2ea2529b2e44bd4a2e0e63d32dd1e7c02d81fb0b2d3c4e342c8f927f2ba14e5f2b87e9732b03cfe62aafe87f2a84f4352a0de9f8293a71f928fb3b4428a985ec28727a44285c4dd9282aaa3b27658a05274343c826e44d4726cf67d326c7b7642650a4c82634f4c425de2d2b25592b3624d1ae5b
  | 7, 3 => 0x495d7fa14950925948e27d644891edbb484b38dc48471d16483e998a47d0da87474f6aeb46ec3db946d50fe2462bb2374616648d45c9e80e45a8854c4575c7ca44b6d06644902830446036eb4434ab204410d9a143f0fb04437dd1d543442cca42d14849422a4e424214259341ce606a4195e4594173eeaf40b572d740b4bc8040b0f8cf405d4138405c40e3403878c83fbaa9753f61959f3f0ca2f23ea0d5ee3e96e1f93e6d974a3e4b1ee13d7fd1de3d6b85a73d306db33ce05d593c94d2bd3c6ac7813c3132a73bb7bdcc3b8d52153b56b80b3b5279633b1ec6503a6dfa2b3a67699539c157c739ac2e7f39886664395d73d2393070e1388b982037b3f192
  | 7, 4 => 0x5fce97245fc444005f57bf115ec9502f5ea479365e7eeda35e7a48b85e3f459e5e3963ff5e0501665d81b6995d6411ef5d2738d75c6f06355c240b335c13b8715b2f385c5a9eb6445a82492a5a25d20559b96e7759775ad45907a1d558e63e395890981757efe95c57e3f66c57896fd057542c31573d22f156b5173b56a319c955645e6454e2d8f7547a41505476faa3543b8d5a53ba1c82530a146a51faa84251bceae651518a8a508cb8124ff417044f6337d84f4a9ac84eddeff44eb01f0b4e93eef04e6f646e4e04f6154dd8066a4d5c95d24cdeec904c999c884c83a5fa4c76b6584add0e754abd17144aa582d64aa167104a1e2fb049ff594849b89073
  | 7, 5 => 0x7567283f751a0d7c7516bf667497e3b5746f70fc742d5f6d7378819a732e8ecc72d5e80772bd698a729ab36a728c1df771d4fb06719f9432717509e27167263570e66c6970833a4e706e7105705096567047e4447044a6ce6fe36aab6f61bd9c6ecd3cef6e290c286e05440d6e0351376df22b9e6d0f56f16bc734426b828e3b6b7f01cc6af397156ae42ab16a58b33e697ec2f168631a7e683442a46810f87c679d2e7c678c0c90678a283067886c83675ce0b8673ef01566a5e3ea665c3713659cd13d64e74fd264e4a61b6455134363e0daa363abe7b7638adff9628166f962369c9161ecd3a161c90b8661b2090b614341506105ed1760f3eff560ad96c6
  | 7, 6 => 0x88d88a2d88816c49879cb8be876543ae875bae1687446c6886edd94586e56b8786d2dcde8698f625860e251085966c7e847892e4846045eb842ce847841b593183fff40483d5cc5e83bdb7d783b60a8a83a36f5381fd568a81eee4a581bdfde08168d1ec8159c9f08150ff19812d36fe809a22398035a62e8031dae57ffcc4f07fefb15a7f16c98d7f0181c57eeebb767e36f1407e09bf007ddc08ac7d4e079d7d2fe58a7cd8d37e7c4788747bfd909a7bf5e21c7b35cfc17b0f8c157a33575079fe75a079f6d08479a807f8793121c778ea442b78273e6277967ecd7713c9a176ea53cb769cb79f768628ac7679e2cb76547652763e52c0761b0032759330d2
  | 7, 7 => 0x9e57715f9dede79d9dbfc3e49d950c5d9d94ea5e9d693aad9d3b690a9d2c109c9d1992669d12b76f9a1f044199ffa31e99d39a8b996a544a9966806a993a63059927118b98f0df74979656a29787e5309757991a97457b0a9714bc0197047a5c970011f0969f2afe96416d52956b361294e4b07494b8725694b4569093b70d1693358ca092fd1237928f3749922dcc2591a1805b91607a00913362cd9126458f9117501e90d4b8d690c31ddf90c20f4b90a5c82490660a748faa386b8f97414e8f4736618eb428be8e1bccad8e0bc07a8d4c72af8c4661908c3f7de58adf24788ab5742a89b5f81089aeb17089791292896d434e896c9c9e8955c37589253eea
  | 7, 8 => 0xb2df2d80b28eac9cb23348afb1f69d32b17be717b0d92a91b070cc08b013b2c7af9c5338af44bdc4aedcd46baec5fbf8aeac7f4fae457934ae42d19aae0157b3ade1cdefad29ffa9ac523555abc4f88bab8d39dcab51ddd3aafa63baaa7b3ef3aa4dffc0aa1d5a1ca9c19100a8f8dfb4a8dc3fafa8b0567ea84c7657a7c9973aa6b7216ca6b6a45ca6a4e888a6238d14a5ea3998a5b7b460a5634a12a51e3323a4fdc4b4a4f6b60ba4f402a5a4e4364da4cde5cda49e2640a46037bda3fa86d9a38b0130a3120dc9a2d7f20ba1af4b50a17419bfa1501271a13bc272a13492f3a0d0ad3ba01b72379fabd1cf9f774de49ef1634f9ee8402f9ebae6bd9e9fc99c
  | 7, 9 => 0xc2c98d13c2a9caabc28dedf6c24e5a2fc219a844c1e6d52bc1dd8b94c1dcdf04c18604b2c153693cc1275bc5c0ad224fc0659019c041c7fec03691f8bfb53233bf9eb5febf56c64abe32d5b9bdd6c696bda6d551bd482c64bd3a3532bd0f724abcdb1d34bc7cbc86bc62989dbc2cf68ebbed647ebbe5a1e7bbd88bbfbbacd4a2bb70eca8bb174d9cbae25455babe8c3aba1b9cc9b9012b50b8f1c043b89c9b0fb893aa48b88b3d03b8326cf4b7b5fe2fb7ae08a2b7a1f54db78a7264b777c4cfb7709ca2b7599c14b745e89db739b4d9b736e016b72f2cf1b5a4d64fb57f6ee2b55bb435b530286ab51290e2b4ac0da2b4541452b39f40f0b398956eb357b0b5
  | 7, 10 => 0xd2dea27dd2a1eb78d24e403bd230cccfd1b51155d1a91410d17678aed15ac8aad0e5cc5ed0a890fed0a6de54d0995d6fcfb91ec9cf64d7cccf4b4f55cf007eb0ce46616dce229952ce143b7dce08cc85cdbe22e3cdb5eb8acd97494dcd955fcccd88a925cd7b9949cd654347cd3d5fe9cd1e72efcceb452acc8f832ccc493475cc3ce952cb89f6b2cb6ff940cb214f4fcace491fca299d24c9f7080bc9dbe0cfc952a32ec8c84686c8a1fef6c88dad80c8844109c861f688c819e380c7f61b65c716a2d2c70134b2c6d0ae4fc62dc337c5f8d7a5c5d78b1bc5c6048cc5baed76c506b13dc463f80ac439c78cc41caaeec403ad38c3f8e2d3c3377371c2e4ee56
  | 7, 11 => 0xe3e75bade3d1af63e3ce679fe3540c96e3342eb0e31ab5a9e29b2344e27a0b8ee26fa990e2269ec9e20e9720e1e899f6e11b01c6e0cf0ae9e0a2eb0ae059d6cadfdf8bdfdfdd4bbcdfd75648df95f9bfdf6a9961dedfcd84debbf3e3de635fcdde495e59de1a2cf5de096a95dd8c6fafdd7de9dadcdc3decdc1e7956dbef145fdbb46fdbdb8b9fa6db8828b0db354156db33a2eadb322c43db126aabdae8fa02dad63e3ada576289d8b3a6c1d8b2ae45d83a1e93d7d56081d79fc674d7547389d74fbb92d74b9fccd73a597fd7377236d6ecf6dfd6cee20ad65b3f0fd62b2b33d6076318d5fe0f03d59440b6d4f3ebffd4a41cafd4035e0ad3c8e790d3984e2a
  | 7, 12 => 0xf5ef30d3f5e3b212f5aa601df510cbeff4dc2195f406f4ecf3e928d1f3cf99bdf3c09ea2f3ba0ee0f3b2c976f3af5326f342bbfbf3053ce9f2d47587f2426102f23eb278f21c923ff1aa0670f148d0fef0f93e04f0efa983f0ec4dbef0dd1ef9f0bfdb39f05630cdefea4737efc08131ef80ee1cef30ddc2eefdf988ee9f484bee630395ee5db8d9ee5c41c7ee587d50ee232b98ed1e88abed0991efec3446d8ebf66933ebadf43beb9028f0eb8a2c20eb7388ebeac5bc45e9608915e95de944e8f0a037e8d3dd55e8bdf12de8a6674ce804970ae7da129de79e3c28e73c13c8e6249c66e5fdd998e5ba54d6e510ea6fe4d20265e4ae3a4ae43165f4e406020b
  | 7, 13 => 0xffb18372ff6babe3ff54216afeff169ffed42663fed01455feb05e48fe2600bafe204b9ffe172c6afd7a852bfd3b8b21fcef2995fcd4e632fc098cb2fb97cd91fb914d86fb762a92fb56e8d8fb44f4a7fb2378b5faebec65fa9bb945fa979d7ffa82cad5fa77f12afa73d564fa6a700ffa4d8e88fa479e7df906bdb1f905cab7f8bf6ecff87c35dcf7fd7f57f7f7b3a0f7cb9982f7c7322ff7c64833f7ae3510f79fce03f72cb833f71e18f8f6a7960af6819ca5f66e5f27f64e45d9f5fd26dc
  | 8, 0 => 0x17beeb921795e897168f19c1165c071915c9f8f41472a59a13f182571398ef50137c4e3813741cbf13172ba712afea60127e08431203cd3d12034bf411f56dd811aa665d1133706110fb98ac0fd78a7a0fccaf800f3fa5900e0815b50dd52f760dcb36fc0d82bce40d0d0f390ce9471e0c96cc030c8c6ab90c773f860c0d30c80b006cfe0adca4e30ab35a530a7c280e0a6e173a0a39349c0a332f510a318f1509de22d1098434f40958a757089092cb0833f08107db97c8074f616d06eb5efe068a02260570b7a9053879fc04f0cf2c04e2615e04c063540449746d040b579702aad2c5029f3d0302364b0c0149a9e5012c952500e490f200e34df100ddf2a3
  | 8, 1 => 0x31cd2cc2316461b0315b8c38315793513152d1b930290db42ee480802ed6cecf2e8161812dba14ed2d964cd22d85324f2d616a342d4e2c012c6412602c54b4db2b6edaf12b61d0852b57d14a2a709c152a4383fa29bd37e22993b03c298a64c929488055292cd5a028c93b4a27fb74ab27700177263c19f42629e4ba25eb3ab625c7729b254a64ef24ebbc0224582c842406283b23c8f7f12337f35b22e2f89f224ab559209f677720413c611fdcceb81f6c42e51f598dcd1f233dd11ee09f861dedaf2f1da0ad9c1cb620801c4f9d401b7a5e6c1b5837d81b23c1681aea0a4d1ac0a6871a69146e1a19358c1a0a9047194af0fa18f6971717f479d317d0b1b8
  | 8, 2 => 0x48c49ed04881287348729a8748262bfc47e83f484732c7a14729fcca467d24f3465f8381460f732744a1f91244474d2343007ac44273a13c423aaae841f729fd41bedf3841579f7d41063c8740fbaa5140cb0052404bf1993ff68f7c3f3c68383ef803273edf9d383e95daab3e70b6583dc259163d5b38783d421e443cecc7523ceb48163cc3a4413c82caf53c1a0eb13bef7fd43b6409d33b20111c3ac240543a93fdb63a5d6d8d39b9f00639b58883394fb8b438e1339037db8c59378e462f37839df3375cae6736b8da2f367490733670394335fd664935ca05f635a63ddb353ad8eb351f28e73517af453415ef49340a2dc33380ffa7333debc0326090e2
  | 8, 3 => 0x648b31c7642c250c641f140363e0daa3638ebfe4638c7ff9632cf898623d59bb61ea5a3f61c4ca09616e6cfb6123ef4760de9ed75f0070025e46c38d5e10b92b5dfdfb1f5d9313835d2578a05d16d8ca5c2d31435c0969285b642e405b5f44915b0a368f5abc8ed05a3189ca5a04d7e259e10fc758d9d41758afec955863acf8583fe4dd5709eed657071c3856f6dacc56cab36254faa4b6547a381d5398c6f25320374052da947052d9dbb35288adbf52307e33520cb6185169f3c24f47666b4f2eb7bd4f23b3f54ddd2f934d654bd94d625a1e4d1f0d0a4c197ce34beff0934b8cf7014b8bd0864b68370a4b4f885c4a3e124249e3d24e4982a83a493fdda9
  | 8, 4 => 0x775fe21d7703944876f5200b7610422375f5044775a3384475835276757c98e974b531aa74a06e047433b9e7741b9d7c73f2d57473d6544573c806ee739aba4d737fb8a672b23c17726fb1a8724be98d723112c2722f1a60716e180b712eded36ff842d26fdeeb236fc23a426f3bee466f18262b6efb5b9c6def1a866d9071996d0443e06ce1db266ccea5ed6ccba2d86caaddd26ca5b7746c7230226c2af9786c21c35c6bdfc9916ba5f3e66b6945db6aad1ab56a43e0666a2305c3696c7d4d68cac957687be4eb686b79bd67fe4364670c27f9668492776673a3f3661c891c65bf9eef65a9e55465a3f96a659bd6d4658d4dec657e3cb164f452d764bf7039
  | 8, 5 => 0x8e9eb3de8e51afca8e158a828dbb17a38d8d8c8c8cf9d90f8bd5dd3d8b44b64e8af104c38addefd28a80765f896abc1d8870e3ea87d44ae6879cb8be878f7c00878bfb77873abcfc869920c3863e8dca85d3cf8785618e7785096e7584a4eb09848e7339847d64f584515c6283f51b858379858d8245fc6c81825f16808328c38059a252800163fe7fd0a08c7f3218677e66cd0b7e29b6107ddf8e827dc3de7e7d8efbe07d7af2fe7cd1c3137c6652a27c5cd0ed7c5139427c493b477bf5a68f7be224367bb465297b6994847b34b1e67b0410d47a73dcc57a72d5957a71e2597a55ec897a4f05177a4a86af7a32246e79f7875079eac4a477e7dc9d77a9b5ef
  | 8, 6 => 0xa6132c8fa54897d8a51d260fa4219285a408e3d7a3a5a005a390573ea381d7eaa2dc573ea23a47c4a12276089fe86e8d9fdffdca9f9d36f59f796eda9f7083209f665d639ea809f79dbed3489d9b0b2d9d88b8ae9d5b548d9d4346a79cf9dcd99c2db8489a6fb15598a02c33988a940b973ed327971b78fa971b0b0c96bfd52d96207c3895f6170295cf9faa9575775e95244d0694ba15be94964da39422854893ef512a93ed392e936e5d7d93676f2d92e93b1e92e0a5cc92b76c1d925f47ca9247594f92239134916cbbed913f15cc913ca0a8913b18399117501e90bdf752904481bd8fd5b8278f9deae28f76f72b8f532f108f2bc7448f07ff298ed83cbc
  | 8, 7 => 0xbcfa3e40bceb6dddbcd86f7ebcb47917bc61b383bc493651bbe65413bb57e24fbaf6b536bac7e909ba7e2584ba5dd02cba1050b3b91bb9acb91526ddb8d96746b87c35b6b873dd03b7f3667ab77b7096b6e81122b5f3d32ab5c96880b4005fd8b3a73663b36f1e86b2fefee4b2eae545b29d1a79b21132e4b1902a73afe6373aaf18598aae320383ae13f666acd12ef0ac905a35ac6a2aeaac4113c9ac36fad4ac0707d9ac03c689abdbde47aba72f48ab8343f3ab5143c1aaab0016aaa5def9aa8f5ebaaa0ea173a9dcb0daa9a9ef92a86d7689a854886da8249728a7da70eca7b6a8d1a7b45779a787170ba7325707a729c84aa6c36e48a6762c30a641cd3d
  | 8, 8 => 0xd303e22ad1c2410ad170931fd134612bd12c9509d0a04b2ccfe6bf07cf7e006acf2bfc21cf1e1ca8ce88a557ce791111cd75390ecd221a8ccd087d4bccf611f9ccaea0ebcbf453a8cb9ed109cb56f0a8cb4cccc0cb0bf4d2caea6e3dcad798a1caada87dca5fb61aca30b375ca247a61ca0f6bfbc9eba3e0c9dc7472c9819739c963e4c0c8755623c8056c20c7d6cdfec7b2b977c7a1eb60c6b13515c6961c3bc666052ec5d12534c5abd254c4c3a943c3c94e1ec32161ebc31a71ffc28895cfc2797b39c23db30dc2054b3fc1d0a481c1c961a3c1c7c6d9c1c2c016c01f313fc007f3c7bffa6377bf932072bf604b5fbf45b7d7be46a967be3cff8dbdadf2e6
  | 8, 9 => 0xeda38237ed4cb68ced407379ec4d3744ec49cb77eb937f53eb6e52dfeb2abf7be9c11186e9b49d18e9b0e5b2e98d012ee955a311e90c618ae7b46f4be7489cb8e6c9add1e6666fb2e646e807e642a797e5b9d19ce5439b84e4f1973be4ee52bee4c3df4fe3d8d44fe39c45fae2b31bb3e2699555e25122e0e231d891e1e9a166e1daa23be144e1cae052c65fe02ff8c6dff6d8e6dfdc66f4df80c0bcdf632782df3590d5df3041e7df14aed6deea97d0de745541dd5b127fdd4e61d9dd2676c2dcdb46dbdb9620ccdb22e5a3dadfddefda3e4308d9d02d79d85ec19bd7575791d7202886d6d774dfd5785759d4f91132d4f48d21d4029aa7d3803890d3261dd9
  | 8, 10 => 0xffdc5800ff4ee851ff42f187ff1600c5fdae81a5fba678c4fb7f6cb6fa8ae9a3fa15893bf9cf5244f7e6f7f4f7e43a7df7705476f6ba45b7f6b1a46cf649ea54f60d202bf5fca222f5d284e5f589f083f50052a3f4a87c20f4985f28f42190f3f3af6996f3481209f2d80fa1f2d2750bf2806609f16dda4df1551f9cf110d2ecf0f93e04f0cb414af0c94cbff0c136c1f09d6ea6f09436ceefced22eefa70086ef56e089ee936416edc89cd9
  | 9, 0 => 0xfb97cd91f4ea3e47dec9a6b6ddcd7784d292fa8ecbc2a3a1c45d8fa7c439c78cc2f82f95be137c31b2f317faaa179779a31aba40a11191f49222e7707be7163e7b9511f56aa6156163e0daa35e7a48b85c4f4d0e586cdc5d4d8b8bdc3dd5d1c12a92cbe4227957f715d593211467593813753dcd12859ef0120d0f3e0a79ceff
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x7818420509400
  | 6, 0 => 0x3884c82a600000000001041400000000000200000000000040000000000008000000000000c00e210207180000000000000200000000000040061081424c000000000000020000005904201000002010a40200000000000040000000000020009d36015300001926c102600000000000000800000000000100000414402010000000000002000000000000c00000148290080000000000040000000000004000000000000c00000048290080000000000040000000000008000000000000c0000000000020009d36015300
  | 6, 1 => 0x600000000000100000000000008009d3601530000000000000080047081424c0000649b04098000000000000040000000000004000018041480400c222a4098000016610813000000000000006000000000000c000000000002001c42049430000000000000040000000000008000010a091008009d460153000002cc210260000000000104140000000000010000000000003003884081c6000047081424c0000e21024a1800001e61081300000000000000600000000000040000080821008000060085201
  | 6, 2 => 0x38840a1260000000000000080000000000010000000000004000000000820a000000000000800000000000180000000000040000000000006000001610080400c201440980000000000000200000200a84020000000000008006e1320a9800011c205093000000000000008000000000000c000002482900800000000000200000000000040007984204c0000c2014409800000000000004000000000820a0000185058804000000000002001c4204c9300000000000820a00000000000100000000000020000000000003
  | 6, 3 => 0x80000000000008000020a82100800000000000400000000000040037099054c0000000000000180000000000040038840a12600000000000000c0000000000020000000000002001926c10260000000000000100000014429008000000000002000000110a402000000000001000e210284980000000000000200000000000080000000000004000000000001800000000000100000000000040071099054c0000e210209180001c42050930000000000000080000000000010000000000001801c420412300
  | 6, 4 => 0x400000000000040071081324c00004ea300a9800000004840201000002010a4020000000000010000000000002000000000410500000000000080071081324c0000c2232409800000005884201
  | 7, 0 => 0xd02a40000000001504040000000050808000002806200000000000000800000d535080000000b24a1008000061115201000008c9a840000001192508040000212091008000000000004000008220a402000000000001400001328a1000000000000002000002ca284020000000000008000000000002000000000000100000c2102400000000000000c000000000002000000000000300000c012a402000000a41480400000b26a10000000000000030000000000008000001945080400002288a9000000000000003
  | 7, 1 => 0x8a22a40200000813248000000000000008000000000001000000000000600000852108000000000000008000000000002000004a9284000000055150804000001407100000003649420100000c022a402000000a0388000000000000028000000000003000000301c400000000001041400000000000280000018162010000000000004000000000000c00000000000080000028062000000000000004000000602880400003188a900000004200620100000c422a402000000000000c00000000000100000354d4200
  | 7, 2 => 0xa0000015048804000000c429008000000000002000000000000200000000000140000000000008000000000005000000302a4000000000000014000002c82900800000081220100000c41aa4000000118204800000002a0a100800000081620100000c022a40200000c83248000000108429008000001812201000000000000a000001904880000002020310080000620d52000000000000004000018845480400000000a08080000214842000000000000006000001901880000003084090000000604c8200
  | 7, 3 => 0x502a400000008020480400000140b1000000000000002000000302c40000001084248040000000030808000000000002000006218a40000000062048000000000000008000060484200000008a81440200000000000040000102091000000046494201000008421240000001802548040000300429008000000000001000000000000200001180548000000102849000000026015201000000702a40000001150088040000014091008000042109200000000502a400000000a0588040000130031008000000000001
  | 7, 4 => 0x40a12400000000000001000003100b1008000001812200000000000000a000001904880000000000000200000000000020000000000004000001a05480000000000000100000365142010000082a08400000000000000c00000b26a100000000004010100000000000080000189058804000020a821000000025406201000000a8284020000059350800000000000000800000008510100000c2212400000000000000400000008a0808000001841201000000502c400000000000001400001020710000000310c5200
  | 7, 5 => 0x409284000000114454800000022a051000000045115201000000b102402000011505880400003088a900800006550c200000000000000200000000000080000000090808000003812200000000000000800000000000080000000000008000005815200000000702440000000000000080000000050808000016015201000000b024402000018021480400000000508080000000000020000003024400000000000000c0000000000010000000812201000008402440200000d8054800000000c0b1008000000004105
  | 7, 6 => 0x102c402000001205480000001b02a9000000026015201000000000c2020000114454804000010a091008000026514201000000c81c4000000119250804000000c8490000000000000010000000000004000001915080000001320a900000001651420100000000000060000000000014000021886900000006241620000000c020a402000000000000800001020b1000000040412201000000000000600000000000040000014091000000001812201000008621a40000000000000040000000000020000016514200
  | 7, 7 => 0xc020a40200000d820480000000aa2a1008000004815200000004c0aa40000000160488000000000000000000005900201000000302440200000000000100000080091008000000000003000006c928402000001a204800000022a0a900000000688120000000c2192400000000a0588040000004051008000006514201000000c9a8400000000000000c00000002008080000621152010000000000006000000e424800000030840900000006108120000000c010a40200001802548040000000000020000020509200
  | 7, 8 => 0x4ca284000000119350800000002c0910080000000000030000000000006000000000001400001328a1000000000000000000000000000800000000000100000000000010000000002101000000c928400000018420480000003108a9000000036514201000004c9a840000000842148040000000000000000006406200000000000000600000950488040000300829008000062115200000000000000200000592508040000082091008000026055200000000b024400000000000000c0000000000010000000105101
  | 7, 9 => 0x8c9024000000000000004000012a4a1000000061115200000002088040200001804148040000000000008000000000004000006c828402000000a0588040000000000028000000000004000000000000200001844548000000000000008000063115200000008a8244000000099450804000001403100800000081620100000c622a40000000000000080000102071000000000000002000000000000400000164248000000000000018000001905201000000000000600001193508000000000000000000001802201
  | 7, 10 => 0x1505080400001024a1000000006494200000000000000400001044148040000000000020000000012101000000000000a000004041480400000322a100000000080a201000000ca2840200000c83248000000000000028000000000004000008c1024000000000000004000019064900000000000000200000000000020000019018800000000000001000000280620000000c212a40200000d945080000001328a1008000025494200000000000000600001084248040000102649000000060085201
  | 7, 11 => 0x8a80c4020000058054800000020280100800000649420100000000000060000019450800000000000002800000000000300000000000040000000010414000000c011008000000000005000000502a400000000000000400000000000280000018152000000003024402000000000000c0000000000010000000000005000000302c402000018420480000003108a9008000000000003000004082c400000009935080000000b24a1008000045115201000000000000a00000000000040000000000028000000000004
  | 7, 12 => 0xa00000000000080000000000010000002812201000000000000a00000411008040000000000010000000816201000006c02a400000008005880400000326a1000000000000005000000920a402000000000001400000040910080000028812000000000000006000000000000800000000000180000000000010000000000004000000000001400001300a900800000000000400000c21aa400000000000000c000012a4a100800000180a2010000000000008000000005840400003020b1008000001881201
  | 7, 13 => 0xc22124000000000000010000000000000800000000000300000050244000000118054800000000c091000000001900201000008a22a400000000000000c00001b28a1008000000002101000008a22a400000000000000400002028010080000160152010000000000008000018021480400003084a9008000000006101000000c81c4000000000250404000003003100800006108120000000000000080000000000010000001c0b1000000002816201000000000000600000000000100000000000010000006514200
  | 7, 14 => 0x40000000000008000000000002800000640e20000000c21aa40000000000000040000000000000000000000001000000002420200000000000080000000000008000061416201000002c02a40000000d8154800000000000000800000000000200000c21aa4000000000154404000002a0a100800003605520000000052124020000019038800000000c0b1008000042109201000000000000a000000a0488000000000000008000000002101000008480440200000000000040000000000008000061081200
  | 7, 15 => 0xa00000000000100000000000018000000000003000000a80440200000000000040000000000018000000000002000000301440200000192508000000000000028000004881201000008a82440200000060588040000000000008000001802201000004ca284020000184454804000012a4a1008000000000003000000000000a00000000000140000000000020000002909200000006c102400000000000001400000240a900000000641220000000000000060000058054804000002c091008000000000005
  | 7, 16 => 0x4081c400000000000000c0000000000010000006406200000008482a400000000000000c00000b24a100800000000000500000000000040000184204800000000000000800000000000300000c212a4020000000000008000000000001000006108120000000000000080000109058804000000c409000000000000004000000a81440200001192508040000082201008000000000003000006c8284020000000000008000000001080800001651420100000c0a10400000000000000400000328a1008000020412200
  | 7, 17 => 0x302c4020000000000008000032a861000000036514200000004010240200000000000100000032031000000046081200000006ca284000000000000014000000000002800000000000200000c221240000000c8324800000000000001000002601520100000051024000000184454800000030884900000001545420100000000000060000100048804000020882900800000000000200000c0a104000000000000010000000000002000003649420100000c022a40200000000000140000000000010000000000003
  | 7, 18 => 0x9212400000018420480000001aa6a10000000254942010000000000004000010441480400000000000180000000121010000040928400000000a058804000000000002800000180e2000000080a00402000000000001000000b28a100000000180a201000000020820200000000000040000000000018000005416201000000000000800000192508040000000000018000000084101000000301c400000005945080000000000000200000058022010000000000002000000000000c0000004051008000000000002
  | 7, 19 => 0x2c02a40000000000000080000230031008000000000003000000000000400000022148040000000200808000006514200000000502440200001812108000000202051008000006412201000000501c400000000602880400000000000080000000000020000000000002000008142480000001326a1000000005812201000000102440200001010088040000000000010000000000001000000d02a4000000081058800000000c0110080000000000050000003100402000000000000400001326a1000000000000001
  | 7, 20 => 0xa88040200000000000080000000000020000001816200000000000000a000000201880400000326a1000000026015201000000000000a00001884548000000000000010000006412200000000000000a000010842480400003106a9000000061095201000000702a400000000000000c0000000820808000000000001000000000000800001813208000000014429008000000016101000004210a40200000411008040000000000008000000054100000000000000600000d9050804000000c0a9000000036015200
  | 7, 21 => 0xc090840000000000000040000102091000000000000000000000000000800001843248000000082051008000003816200000008a22a40200001842048000000308409000000026415200000004a8044020000115204800000001c0a900000000381620000000842124000000104414804000000000002000000180a201000000c92840200000000000080000082011008000000000003000000000000a00000060588000000308409000000000816201000000000000400001080588040000000000018000000012101
  | 7, 22 => 0xc012a402000001621480400003088a9008000036081200000000502c402000000000001400000000000080000000000040000080a00402000001925080400003088a900000006108120000000c210240000000000000140000000000020000000816201000002c02a40200000160488040000032071000000060115201000008082c402000000000000c0000000000020000002816200000000302c402000018c454800000000000001800004601520000000401024020000184324800000000c09100800002540a201
  | 7, 23 => 0x8c9284020000000000004000000c0b100800001001620100000c2102400000001904880000000000000200000360152000000000080202000010901880400000b28a100800004540e2000000000000004000000204880400000328a10080000200122010000000000006000001903880000000000000100000204c9200000000000000a00000000000140000000000010000000000001000002a8a84000000000028404000022a031000000020081201000000000000400000160548000000000000008000015454200
  | 7, 24 => 0x6000000000000400000aa2a10080000000000030000000000004000000000000800001320910080000000000010000000000004000010c43480000001b24a100800004210920100000c022a40200001842048000000000000028000025416201000006ca28402000000021040400003108a90080000610812000000000000002000000000000800002326a10000000104162010000042212400000000000000800000000000280000058152000000007024400000000a0488040000000000028000000000002
  | 7, 25 => 0x800000000000040000000000010000040500201000000000820a000000000000400001084290080000000000010000003004402000000000000c00000000000180000204c9200000000000000800000814248000000000000018000000000005000000000000a00000952508040000308409000000000000003000000002c2020000000000004000000000002000006001620100000c210240000000000000000000000200808000001812201000000c8a840000000990548000000000000028000000000003
  | 7, 26 => 0x5102400000000000000400001b20a10080000000000040000003102400000001904880000001302a900000000581220000000c802c4020000058054804000002c0910080000000000020000000000006000000000000800003220b100800000000000500000c020a40200001084248000000302841000000000000004000000000000a000000000000c0000034409000000045416200000000301440200000000000080000302641000000000000003000000000000a0000000000010000002a031008000000000003
  | 7, 27 => 0x8c82a400000000000000400003084a900800000000000300000c422a400000000241480400003088a9008000000000002000000c80c400000000000001000000000000100000600952010000000000002000000000000400001328a1008000000000001
  | 8, 0 => 0x22a20000000004544040000000090808000000000000000000002c202000000000840400000008008080000000000050000000000008000000000001000000002a8808000000000002000000000000400000000000140000000010808000000006101000000001420200000002044000000000000008000000108101000000002a20000000000184040000000000028000000081100000000000420200000004044040000000000000000000054101000000020820200000000000040000000000008000000006101
  | 8, 1 => 0x12820000000000000080000000070800000000000000000000000000800000004504040000000010808000000115101000000000000200000000584000000000030808000000006100000000012a20200000000000140000000628800000000000002000000001420200000000000080000000000018000000101101000000000000a000000000000800000000000280000000000010000000004202000000001840400000000508000000000061010000000212202000000021440400000000b0808000000000002
  | 8, 2 => 0x2022020000000048404000000000000800000000a100000000000c202000000000000c0000000030800000000006101000000000420200000000000100000000428808000000081100000000002420200000000284040000000000018000000081100000000000000a000000010440400000004208080000000161010000000004202000000000001400000000000280000000000010000000000008000000004840000000004a080000000008410000000000000060000000054404000000007080000000000a101
  | 8, 3 => 0x200000000384000000000848808000000000003000000008020200000000000140000000828808000000080101000000000c200000000005840000000000b08080000000061000000000004202000000000001400000004a0808000000016100000000000000000000000584000000000090808000000012101000000002a202000000010040400000000a8808000000000001000000010820200000000484040000000000000000000016101000000002c20200000003204000000000050808000000105100
  | 8, 4 => 0x20a20200000000000140000000000018000000000003000000002c20200000004304000000000848800000000081101000000000c202000000000001400000000a0808000000000001000000002420000000001004040000000050808000000000000000000002420200000000000040000000800808000000000001000000010a200000000020440000000006a8800000000095101000000000000200000000584040000000090808000000085100000000002c202000000005840000000000a880000000000e100
  | 8, 5 => 0x24200000000003840000000000908080000000161000000000000006000000000000800000000b0800000000054100000000002820200000001544040000000030800000000006101000000000000a000000042040400000008a8808000000104101000000000000000000000000000000000000008000000000005000000002c20000000000184000000000000028000000000000000000000000200000000000080000000000028000000016100000000010220200000000000140000000050808000000000002
  | 8, 6 => 0x242020000000450404000000001080800000000000500000000000000000000000010000000005080800000008110000000001022000000000324400000000000001800000000a100000000021220000000004144040000000000028000000000004000000001420200000002144040000000000008000000000000000000000000600000000000100000000208808000000055101000000010220000000000184040000000000010000000002101000000000000800000004144040000000030808000000000002
  | 8, 7 => 0x210200000000015040400000000308000000000000010000000000002000000020440000000000108080000000061000000000000004000000001840000000000a8800000000000005000000020a200000000004840400000000b080000000000e10000000000000060000000000004000000080880800000000a1000000000108200000000010040400000000308080000000c9100000000022a200000000002840000000000308000000001041000000000200202000000000000c00000008a8800000000012100
  | 8, 8 => 0x12a202000000000000c0000000050800000000000004000000000c2020000000054400000000000000000000001510100000002102020000000210404000000040880000000000a100000000010a2000000000000008000000042880800000000a10100000000000000000000000004000000005080000000000e10000000000142020000000018404000000000000800000000e1000000000218200000000000000c00000000708000000001081010000000004202000000003840000000000b0808000000002101
  | 8, 9 => 0x60000000414404000000009080000000000e100000000020a200000000025440400000000000080000000000050000000000004000000000000c0000000030808000000100101000000021220200000000584000000000050800000000105100000000002a20000000003504000000000648800000000085101000000000c2000000000000004000000040080800000000000000000000242020000000000004000000000002800000009510000000000aa20200000002504040000000090808000000000001
  | 8, 10 => 0x10220200000000000040000000090808000000016101000000000000800000000384000000000000008000000016100000000000c200000000000000800000000b0808000000109100000000000000600000000504040000000000018000000000004000000002c200000000005440000000000b0800000000006100000000000c2020000000000000000000005080800000000000100000002282000000000054400000000003080000000011410100000000802020000000424404000000000001000000010d100
  | 8, 11 => 0x102200000000000000000000008a88000000000000020000000004202000000000001000000000b0800000000080101000000002420200000000584040000000000000000000105101000000000000a000000000000c00000000000080000001151010000000000004000000002840000000002a880000000000a10000000001aa200000000000000c000000000002800000000000400000002082020000000000004000000000000800000000000200000001aa200000000000000c0000000000020000000041101
  | 8, 12 => 0x2a200000000000000c000000000000800000000a101000000002a20000000003104000000000400808000000000005000000002c2000000000000008000000000002000000004010100000000000020000000000010000000000002000000008410000000001a82000000000250404000000005080800000010010100000001a820000000000484000000000090808000000002101000000002c20200000000484000000000090808000000055100000000002a20200000003204000000000420808000000000002
  | 8, 13 => 0x24200000000000000c00000008a8808000000000005000000000c202000000031440000000000000100000000811010000000192200000000042440000000000708000000000411010000000212200000000015040000000000a0808000000012101000000000000a0000000000008000000007080000000000a1010000000000004000000002840000000000308000000001081010000000000004000000000000c0000000090808000000000005000000021a20000000004344000000000848808000000000004
  | 8, 14 => 0x200000000084040000000000028000000000005000000000c202000000020440400000000a8800000000084100000000000420200000000284040000000860800000000012100000000000000600000004104000000000090800000000000005000000000000000000004104000000000420800000000085101000000002420000000000584040000000010808000000108100000000020820200000004104000000000000028000000016101000000000c202000000015040400000002a8808000000054101
  | 8, 15 => 0x10220000000002544000000000050800000000081100000000001c200000000000001400000000308080000000000020000000014200000000000000c0000000050800000000002101000000000c200000000000000800000000708000000000000050000000000004000000000001400000004a8800000000000003000000002c200000000001840400000008608000000000161010000000024200000000043040000000004a080000000000a1000000000000004000000002840400000008a080800000000a101
  | 8, 16 => 0x2a200000000004840400000008a08000000000161010000000000004000000000840400000000a88080000000000010000000108202000000000001400000000b0808000000115100000000000000a000000001840400000002088080000000000050000000192200000000000000800000000b0800000000015100000000002c202000000004840000000002a08080000000c9100000000020220200000000284000000000000010000000000004000000012a200000000001840400000000508080000000c4100
  | 8, 17 => 0x14200000000020440000000000000000000001141000000000000000000000000001400000004a880800000000e100000000001420200000004044040000000000018000000109101000000002c20200000000000040000000010808000000000001000000000000a00000002004040000000030800000000000000000000000420200000004504040000000050800000000000001000000002c202000000045040000000004088000000000000000000000128200000000015040400000000a8800000000094101
  | 8, 18 => 0x42020000000048400000000009080800000000000300000001a8200000000000000c00000002a88000000000121000000000190200000000000001000000008208080000000121000000000000002000000043440000000000000100000000551000000000190200000000000000c0000000000020000000081101000000000c20200000000544000000000000028000000012100000000000000a0000000050404000000000002800000000a101000000022a20000000000584040000000030800000000094101
  | 8, 19 => 0xa00000001504000000000000010000000105101000000002420200000000000080000000070800000000081100000000000c202000000000000c0000000000000000000000003000000010a202000000002840400000008a880800000010d1000000000024200000000021440000000000308080000000411010000000014202000000005840000000000b080800000010d1000000000188200000000020040400000000000180000000121010000000188200000000035040000000000a8800000000015100
  | 8, 20 => 0x2102000000000048400000000000001800000000a1010000000080202000000000000800000000508000000000d51000000000210200000000000001000000000508080000000000050000000200202000000031440000000000000100000001091000000000004202000000004840400000004a88080000000c5100000000000000200000000584040000000000000000000002101000000002c2000000000058404000000000000000000000000500000000a82000000000048400000000000000000000000e100
  | 8, 21 => 0x4204040000000000000000000000003000000000000a000000003840000000004a08000000000161010000000000004000000000000c0000000030800000000012101
  | 9, 0 => 0x200000000000000000000000000000000000000000000000000200000000000040000000000000000000000001000000000000000000000000040000000000008000000000000000000000000200000000000040000000000008000000000000000000000000200000000000040000000000008000000000001000000000000200000000000040000000000000000000000001000000000000000000000000000000000000008000000000000000000000000200000000000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_111 roots_111 9 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 4 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 5 => checkCutEntry dom_123 roots_123 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 113 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 113 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 575 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 560 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 575 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))))))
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
private theorem z8_368 : ∀ i, 368 ≤ i → i < 369 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 368 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 369 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 32 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920920328413935449777794711552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105811__k11_aux

theorem PEqualNP.Outside.V_meta_105811__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920328413935449777794711552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920328413935449777794711552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105811__k11_aux.upper, PEqualNP.Outside.V_meta_105811__k11_aux.lower⟩
