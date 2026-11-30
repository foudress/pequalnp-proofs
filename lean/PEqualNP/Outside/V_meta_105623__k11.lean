import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105623__k11_aux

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

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffffffcfc0000c0c0000000000000fffffffffcfc0000c0c0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffaa000000ff00000000000000ffffffffaa000000ff00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffcccc0000ff00000000000000ffffffffcccc0000ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffff0f00000ff00000000000000fffffffff0f00000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffeecc0000ff00000000000000ffffffffeecc0000ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffcfc0000ffc0000000000000fffffffffcfc0000ffc0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffaf00000ff00000000000000fffffffffaf00000ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffefc0000ffc0000000000000fffffffffefc0000ffc0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_118
def pairsG : List (Nat × Nat) := [(18, 82), (20, 84), (22, 54), (22, 86), (32, 96), (34, 98), (36, 100), (38, 54), (38, 102), (48, 112), (50, 54), (50, 114), (52, 54), (52, 116), (64, 96), (66, 82), (66, 98), (68, 84), (68, 100), (70, 86), (70, 102), (80, 82), (80, 84), (80, 112)]
def r1sG : List Nat := [18, 20, 22, 22, 32, 34, 36, 38, 38, 48, 50, 50, 52, 52, 64, 66, 66, 68, 68, 70, 70, 80, 80, 80]
def r2sG : List Nat := [82, 84, 54, 86, 96, 98, 100, 54, 102, 112, 54, 114, 54, 116, 96, 82, 98, 84, 100, 86, 102, 82, 84, 112]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [77129395360352]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055005500000000aa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0e03e0f1e31ce198dadffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x957ff4eabe8f5e35ce399dadffeb7b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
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

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

namespace S_121
def pairsG : List (Nat × Nat) := [(24, 56), (25, 57), (25, 89), (32, 96), (33, 97), (40, 56), (40, 104), (41, 57), (41, 105), (48, 56), (48, 112), (49, 57), (49, 113), (64, 96), (65, 97), (72, 104), (73, 89), (73, 105), (80, 112), (81, 89), (81, 113), (88, 89), (88, 120)]
def r1sG : List Nat := [24, 25, 25, 32, 33, 40, 40, 41, 41, 48, 48, 49, 49, 64, 65, 72, 73, 73, 80, 81, 81, 88, 88]
def r2sG : List Nat := [56, 57, 89, 96, 97, 56, 104, 57, 105, 56, 112, 57, 113, 96, 97, 104, 89, 105, 112, 89, 113, 89, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [80440867764320, 45188581515320]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa775c67d
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00000c0c00000c0c0003000300030003000300030003000300c0c0c0c000000000c0c0c0c00000003000000030000000300000003000000808080808080808080808080808080b030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f03e381e7003ff180001cdaccb7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8f53eb8be7adfff7a42a9ddaccb7ff55c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 6 := by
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

theorem low_121 : Lower dom_121 roots_121 goal_121 6 := S_121.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(18, 82), (24, 56), (26, 58), (26, 90), (32, 96), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (48, 56), (48, 112), (50, 58), (50, 114), (64, 96), (66, 82), (66, 98), (72, 104), (74, 90), (74, 106), (80, 82), (80, 112), (88, 90), (88, 120)]
def r1sG : List Nat := [18, 24, 26, 26, 32, 34, 40, 40, 42, 42, 48, 48, 50, 50, 64, 66, 66, 72, 74, 74, 80, 80, 88, 88]
def r2sG : List Nat := [82, 56, 58, 90, 96, 98, 56, 104, 58, 106, 56, 112, 58, 114, 96, 82, 98, 104, 90, 106, 82, 112, 90, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [81544690677856, 46292404428856, 81476237942866]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505000000000505050500000000a0a00000a0a00000a0a00000a0a000140014001400140014001400140014020202020202020202020202020202025050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3ff0f03c0fce03ce0db32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xab7ff6f4bd4fce17ce5db32dffeab9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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

def isoMv_124 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122

namespace S_123
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (24, 56), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (64, 96), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 82), (80, 112), (81, 83), (81, 89), (81, 113), (88, 89), (88, 90), (88, 120)]
def r1sG : List Nat := [18, 19, 24, 25, 25, 26, 26, 27, 27, 32, 33, 34, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 49, 49, 50, 50, 51, 51, 64, 65, 66, 66, 67, 67, 72, 73, 73, 74, 74, 75, 75, 80, 80, 81, 81, 81, 88, 88, 88]
def r2sG : List Nat := [82, 83, 56, 57, 89, 58, 90, 59, 91, 96, 97, 98, 99, 56, 104, 57, 105, 58, 106, 59, 107, 56, 112, 57, 113, 58, 114, 59, 115, 96, 97, 82, 98, 83, 99, 104, 89, 105, 90, 106, 91, 107, 82, 112, 83, 89, 113, 89, 90, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [82648514050144, 56192421945400, 89177266993241, 96942970527800, 81544707520864, 80440899293792, 82580061315154]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x847dbaec
  | 6, 0 => 0xe8ecd955d717d1f4cd1a0691739f5dad599af9dd569c0c2d41e4e9c0
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00f000f000f000f000f000f000f000ff0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000a000a000f000f000a000a00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0000000000000000f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0ff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af0000000f0000000f0000000f000000f000f000f000f000f000f000f000f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0xd438606c4381664816b06a438106439160638167064316506
  | 7, 0, 0 => 0x4381606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff800007fc73365999959a1f01fff80780c00001ffffe00ff0007f8007fc0330001fe19800f1e7878678fffffe0000000
  | 0, 1 => 0xf1e7fffff8c00001fffffff00fff807ff80073365fffff9ae0000000007f383f8001fe1fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d54a0000054cf3365999959a1701fd500780e4aad7ffffeacff54a7faa87fea3b80abfe1bc45f1e7878678ffffff5555f53
  | 0, 1 => 0xd7fbfffffffbc00000aaaa0ac00ab580557802fbbf7fffffbee85402aaa87f3a3f80abfe1fc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x3a117fb7
  | 6, 0 => 0xdf0605d7c71ce7d4b25c8577a8c1c4c792263c097dacd9be60d528e8595bf14b20203355
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x84100
  | 6, 0 => 0x10000000001000000000000001000010000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
def pairsG : List (Nat × Nat) := [(18, 82), (20, 84), (22, 54), (22, 86), (24, 56), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 98), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (52, 54), (52, 60), (52, 116), (64, 96), (66, 82), (66, 98), (68, 84), (68, 100), (70, 86), (70, 102), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 82), (80, 84), (80, 112), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [18, 20, 22, 22, 24, 26, 26, 28, 28, 30, 30, 32, 34, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 50, 52, 52, 52, 64, 66, 66, 68, 68, 70, 70, 72, 74, 74, 76, 76, 78, 78, 80, 80, 80, 88, 88, 88]
def r2sG : List Nat := [82, 84, 54, 86, 56, 58, 90, 60, 92, 62, 94, 96, 98, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 112, 54, 58, 114, 54, 60, 116, 96, 82, 98, 84, 100, 86, 102, 104, 90, 106, 92, 108, 94, 110, 82, 84, 112, 90, 92, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [57390834930230, 85959984167008, 85891531432020, 50707698444344, 77129531930720, 85891531432018, 96972280313952, 85959982339168]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 5
  | 6 => 61
  | 7 => 27
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe199d510d804597fc3ac09e059587bb924d01230
  | 6, 0 => 0xf4708304f275b117f161cca3ef1d8f74eed5a2e6eb478e99e1ee29ceda62362dd7e49649d53f521ed13923f7d0123176b6213bcdb4ef6a46affe837babe7c392ab9b8b0da91deb29a419e321a14b8656941b813093cf48ab93a27af19151a8c790e8d0e190c14e07897f43f48870eb768091dd5277c76deb6d2b30af6554d6105e502c745de93095575783cb572f81a65204903b51b857b64f3ab7d24900c2cb476852ff4165668437d45d542f2285752e716b0e2cc3c1982c77891329f9e92f24ddc689233de51b2227845c20b6c2f51e7f40b417564313149880960bd32a630b71c0cb0b71a2b90794ed7005da323f0114de3f
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66caad8994c9dcc0d1c4b9451aafb03a389f0900429eb586be9ea5623e91edaff877c76deb777b356674fd95826d2b30af63fab46e635d6ed14900c2cb45cf79b544996c48407e18383b20f4e134e3af2331348069183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142aaaaaaaaaaa8000000000000000000055555555000000005555555500000000aaaa0000aaaa0000aa000000aa00000141400001414000014140000141400002222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa0000aaaa000155555554000000015554000000000002aaa80002aaa8000000000000000000055550000555500005555000000000000aaaaaaaa00000000000000000000000154000001540000015400000154000002222000022220000222200002222000055550000000000005555000000000000
  | 0, 2 => 0xaa00aa00aa00aa00aa00aa00aa00ab540155555401555554015555540155568282aaaa8282aaaa8282aaaa8282aaa800055550000555500005555000055550000000000000000aaaaaaaaaaaaaaaa44444444444444444444444444444446aaaaaaaaaaaaaaaaa802a800000000055555555555555555555555500000000
  | 0, 3 => 0xaa00aa00aa00ab5555540155555401540154015401540000000002aaaaaaa800000002aaaaaaad5005500000000005500550000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa0014141414141414141414141414141416aaaaaaaaaaaaaaaaaaa80002aaa800044445555444455554444555544445555
  | 0, 4 => 0xaa000000aa000000aa000000aa000155555555555400015555555555540002aaaaaaaaaaa80002aaa80002aaa800011110000111100001111000011110000aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a000000000000000015401540154015402a802a802aaaaaaaaa802a802aaaaaaad5555555555555555500000055000000
  | 0, 5 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a151515151515151515151515151515152aaaaaaaa22222222aaaaaaaa222222255445544554455445544554455445544aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a001540154000000000154015400000002aaaaaaaaa802a802a802a802a802a8055555555000000005500550000000000
  | 0, 6 => 0x2aaaaaaaaa802a802aaaaaaaaa802a8055555500555555005555550055555500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xe1c604d53071812d44282240520718115440c20405
  | 6, 0, 0 => 0x3c705a740610f701680610f28168063ce1c604064c41c6054610f6c168061191c604d610f1c6600610f1895c0610f586040610c1c60406107541500610718950064c43c7192610f446040640f1c604b6
  | 6, 0, 1 => 0x3c7181740610f6c604064c43c718964c43e218163c605774063e1181740610f1c248061c6054740611c181500610a18150064c43c7181611b181500610f806040610f1817c064c43c6057610f7860406
  | 6, 0, 2 => 0x10f1c2240610f05a5c064cf1c605d64c43dc18164c43ca181610705a50064c43db18163c7189740610f70624061251c6040610f286240610f1c6900610f1e3040610f6c6240610f1d2680610f1c60456
  | 6, 0, 3 => 0x10f846040610f0c6040610f181a8061071815006116181500610fa46040610fa0604063dc18174063ca1817406106057500610f1819c063db18174069881c60406
  | 7, 0, 0 => 0xf1c605d018010f70604060043ca181018010f6c604061193c718101c4c0f1c6040701310f1c60584bcf1c6040710f1ee18101c43c71815007b443c718101d010f1c604070043c718901843ec1c6040710f1eb18101c010f1c60406
  | 7, 0, 1 => 0x10f1815c060041c605401a610f1c6040710f1c605d01c010f1c168064c43c718101c43c718100b710f6c718101c43c718100d7c443c718101c43c81c60407
  | 8, 0, 0 => 0x10f1c60406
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
  | 0, 0 => 0xe3f8000ff07f003c78e0f0e78efc0000000000000000fffff800fc000000007f000000e000078e033661cccd66dfffff00000000
  | 0, 1 => 0xfc000ff0007ff00000ff000000fc00000000000fc000ff0000000000000000000e0000000007f0000001c00066d00000ff000000
  | 0, 2 => 0x1c07fff00f80fe3fff00fffff003fffe0ffff8e03fff00fff80000000fffffffffcc99e3332992fffff00ff0000ffffffffff800
  | 0, 3 => 0xff00f80ffff8000ff07f0fffff000007ff0000000ff0000fffff00ff07f0fc3871f0f1871fffffff0007ff03fff1cfffe6d
  | 0, 4 => 0x1c000ff00000ffc000fffffffffc000ff0007fffc000e300019203c78e0f0e78e0000000ff07f0fffff00ff07fffffff000007f0
  | 0, 5 => 0xffc78fff0e7ff03f7efcfcf7ef03366fffffe6de3fe61cffd7fdfffffe0f0e78e00000ff00f800e3f8000ff07f00000000ff0000
  | 0, 6 => 0xe3f80fffffff0fff80ffff07ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe3f8049ff07f04bc78e4f0e78efffff92aabd4b92ad5fffffab4fd52adb5507fb49428e450478e273663cccd66dfffff92aabd4b
  | 0, 1 => 0xfd52aff5547ff92ad5fffffab4fd52a9200054bfd52aff5547ff92ad592aab800e1500495507f0251223c44466d90000ff5542b4
  | 0, 2 => 0x1c07fb600f80fe3fd549ffbff04befde4faff8e02ad500aab800000006d5542b4d8c99c3332992fffffdbffbffbfffffffffffff
  | 0, 3 => 0x24004004fffaadbff07fb6d52a0000054b82a8049ff02b0fffffdbffbffbb43871b0f1871fffffffffffff27bf73ceefe6d
  | 0, 4 => 0x1c02ab600400fffffffffffffffffffffffffffd8408c3110192dbefdf6faff8e00000495502b0effaa49ff07fbfffffdbffbffb
  | 0, 5 => 0xffd7afff5e7ff6ff7efcfcf7efb7bf7fffffefde7fe67dffd7fdffffff6faffcf10055b600f804f3fd5dbffbff092ad5dbffbab0
  | 0, 6 => 0xf3fd5fffffff4fffaaffff47ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 50 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 50 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 50 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 50 then wireAt i else 0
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
  | 6 => 32
  | 7 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb022fcef14685faf09684d3e6641d04cf097fc5cbfa0de6c9dcc0d1b07a5041ae5a0ed7a44baa9186a2d2a2777b35667512f3e474fd958274da41bc721a0e6b6806fd8b59c88df74d2160bd47d0e34d449e8a5c4463441e3238b51c321fc6b1313480692a2fd6cd28dd5a3c1f376cbd1c041e2e17bcb80914e06d240242f662
  | 7, 0 => 0xbe7047f6a95904f9a6db65156b3ea21160b05f565f4485972faee1db2ebb9d352cdfff61112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x5489655189591211
  | 7, 0 => 0x15004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 61 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 61 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 27 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 27 → Z 7 i = true := (range_split z7_0 z7_16)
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

def isoMv_125 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_125 : Lower dom_125 roots_125 goal_125 8 :=
  lower_iso isoMv_125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123

namespace S_127
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (20, 84), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 96), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (68, 84), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (80, 84), (80, 112), (81, 83), (81, 85), (81, 89), (81, 113), (88, 89), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [18, 19, 20, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 35, 36, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 50, 51, 51, 51, 52, 52, 52, 53, 53, 53, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 80, 81, 81, 81, 81, 88, 88, 88, 88]
def r2sG : List Nat := [82, 83, 84, 85, 54, 86, 55, 87, 56, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 98, 99, 100, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 57, 113, 54, 58, 114, 55, 59, 115, 54, 60, 116, 55, 61, 117, 96, 97, 82, 98, 83, 99, 84, 100, 85, 101, 86, 102, 87, 103, 104, 89, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 82, 84, 112, 83, 85, 89, 113, 89, 90, 92, 120]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [58494524084790, 87063807539296, 96977431388216, 96886765081938, 89194445037653, 51811521751096, 56415187656786, 89194446862425, 56209718917174, 58408742041654, 55105795219768, 96955922604344, 86995354673746, 81544772736096, 85960001010016]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 4
  | 5 => 25
  | 6 => 192
  | 7 => 789
  | 8 => 426
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd993562e7de872ba3f87a3d31c148cf4
  | 5, 0 => 0xe57650d4dda96263d10fa801c7704a75c6c4fcdda87d7605a52388459f6420e89e00eac4935fa144912641fd8e1ab6d38672344e861bf36c81f54d88801109836bc567015869c14c4e9339534d00cd4146f0b86a41a284f933d9212833545c4023cf9b27
  | 6, 0 => 0x3ce68ea43c324d7c3adc59eb39a0d22d370a17743701c37135c52ac3356af22832c248e132836c813208b01f3122b2b530adb5223056b0cf300a0c6e2f1d73d62d072a8c2c42ae5e2c027adf2a0480132897d139280315b1278c056f26475c8a25b2dcc52318d7f721fe232b21cdf9e11f1c749d1f0971301c5b0eaa196156481898c842185bf24017f6bf5a17f60dea17d72e371798ac2813b507eb1392437d12f62ab61155ad921063bff30f16fb550db140450d1b89030d19269c0c7943250be045820a2f024c09ec2e1109d210e409a901a9086c641c07139a4104fca8a704f9082204865a17047c4d100467840001c6b55201b1e6520072688c003fdc58
  | 6, 1 => 0x9283665a909a4ac58f4a540a8cdb9e19890e09fe8878f9e38734beba8302245e7fac09407f7f2b077f54d1e87c3185dc7bd3094279f0eaeb78de4089788468ff753edb05728e76ad7257d21971ec3d347009635a6e1b49356d8ff43f6d4d492d6d00910669ea25df6978631e67d3090c62f87f28628ac884625210845e5b84b95e4d0e8a5d6cf1945d3febd55d3d6f455cf1ad3e5c079ff759add9375960bc74594311d457d284f057a99a1356be3125566a323c54767eba540ea5b5536ed55a51739cd850365cdf4f69f53e4c7c47d04b06844d4abc29ab4ab3ced649aed6e94955ad224953b4ad48ec213a428bb7f84268dc253ebb9d9d3dcdc8943dbac527
  | 6, 2 => 0xf8342c27f5e29a80f5d78a13f2af167ef210cc6dedf2998ceab5c206e839ab62e732cb8ae704dad0e451d096e39726c3e2f4c0f1e29fba3be27c3b7fe1f8ed3fdf4548b4ddb95492dcb402ced8746a21d845ffb3d60f79f9d1f42a7bd16454ccce56ddd9cdff7a90cc046e0fca63a686c6b3c6a7c6798274c26e164cc25792dcc1dc8805bf97d4abbf5f408abf446e33bf191d62be5b260ebbdce0baba1a5619b96108cfb8eec056b75e2602b37eaaefb37d4853b3444b07b2eaf88ab23af6d1ab24afabaa4cbf03a8b1c270a7c82e7da72a4ddaa61e0ed0a55a897ca2f0284ea03c5d079e6590489e5d5d379cb158b59c305a4c94f379a4945f835d9426f9b2
  | 7, 0 => 0xb37ca880ae101ee0ac3c2f00ac27edd0a35e04f0a15f3e709ecdd2d09cbe13e09ab03ee09a901a9098f4acd0935c21c0931f16708b4d95c0891d3ec087b508f0858b50d07f0224907dca6b807c502a807b3f6a50792a6530703f3cf06e6a5af06d8467d06d3820c06cb4f9006a874ac065ea58605f64e7405b0d54a059a1c9705566afd05356f3f04bec3ef047e33be045ad59203d7999b03bc41f303a63c32037b89870313334202ff5ee202faa2e102d6b59702c3a51a02c0323a0298add0027f7625024a68570217f6ea020f2afd0209e45301d9bbc601cb171101adefc0018444850173efe301701e9d0169a9a5015a83ea00ed565700bd337000a61875
  | 7, 1 => 0x1a3cd7d119a027c119011df918d90b4118b8204618b177761885cd54185e48ea185335d2184137a0183776f31815c0da17f3691517dcf0d81779615f175f864b175e0d311749637517319cfa17294bbb16f4d72516af967415e1007b159ab24e158ea45c14e9bf221471dec91443a93314019ef313fdc17713cca60e13675ed81361064e133f340b1335302c11bc4585113ef7131139a35a1129b4bb10f0ded710d0e74110c2f505107ee1450fdd602f0fc21ad20e9ae28d0e6fa2b50e3a65150e3120a60e262e370e150fb00e02eb100dd129210d683f020d634f9d0d3044cc0cf472090cb1462a0c774c3c0c4572430c451f2e0bb16cc90b57091d0b4e8696
  | 7, 2 => 0x2a838c252a6230c02a23f4e029ffda8d29e3487529c92c4f299da0842904cf2529018c1128e7344628c747de2839bed827e6ad5c27af3d69274327e3272ca48627081a1826041914258993a2255e07d72559c8a32551c1ca252dcab1251ff9a0246cacb8245a8f77241397e42409cb5223daaaca233f98fe233bb58922cbbd5722a1d94421af3d442192358f218bec962174f911212fed4420917237200418631ffdbfd21fca32a51fb278471f83d1e61efb0e661e6a2cb51e5468921e40eba91e22fe391e15127d1e01f7391df8bd821dd839741d8628481cd5ccc51c98c68b1c71e4881c67affa1c2440a01c135e181bd7173a1baa94c31b1bdf051a8af6b4
  | 7, 3 => 0x3e0eeced3dff59f23df1af803d6d90453cf23fa03cd70c963cabcc2d3c8b15413c2cc8ec3c09677a3b4f2ebc3b175ce43af7f12a3ae77a163a12801f395d73d2393dcc74390150a3388b98203878e26b372af2c336c2c61036bab2ed365c1b03352a87163504a78034c0a98033a2557d337549813352c39633153461330d7fb432c545dc32b82aad328181fc327dfa05320abe7131ac721c312906ef30ea050630c187483096061d303046832fde5ea72fa77c282f6a5a242f54374e2f4f3ae72f40cafe2f3605002f3496002ea2529b2e1b004c2e08965c2dd1e7c02da28bf22cfe0c6a2cc663a72b895bc02b6ded562b5535152ae907422adb17f52abb391d
  | 7, 4 => 0x4db234114daf738d4d974eeb4d7ce0cc4d6c88044d4045134cb0d6d94ca12d4d4ca055284c83a5fa4c5cf5284c44d5cc4c37c6724bec6c984be9b81f4b4d97c54b0bb0284b03f5024afb74aa4a3d53c249dd75b7498c6bec494dc8ea491384b7485b9b8f48471d16483633aa4800f8fb47b536f44776b23b472c79c2471a17ac46eb99b446ab16ab467018b645f57de645cf858c4575c7ca455f45b645553f8844c5664a436df6ca434e2aa44320f68d42ea6715428bfec14283469f426d23c9426384a34234e402421a610e41ee1c4e4119932240d2088b4080d437406732c9404389863f8ec7693f66c3a93f2e5e1d3f0028873ec585cf3e64f3fa3e43a00d
  | 7, 5 => 0x5d8126cb5d557ca95d39c2345d2df83f5cf3b5ca5c6f7e7f5bb272975b8fdcba5b2f385c5b128f205a9addfb5a965afb5a18f8a059ea1b6859d3124059b96e7759418e1e593190ac58bb830558b34ed45830b5a357ef206b57df5c5557cb3d6257c6087657b3b768572a366256d2f673563b4f6555eca327556ef3b354c5c3a154adaf955497707f54907275547bea585462dc1653fe502253f2f23453d021ab53b74a9a539ee2765392541d536a91e2530a146a5300cffb523ac7af51faa8425127d968510e3f3a50e9c05a507963dd502950cc500b2b29500047f24fe776f84f9b58fd4f52bb704f475a144e6491014e04f6154decb0a84deb255e4dce6082
  | 7, 6 => 0x721be5d9720bcf6a71bb686171b223f2713c407e70f0400270ec57cc70dd3c9570b14818708c04e0705255ab6ed9ebf36ea2cc196e93a4626e6c0d696e3b7b5f6e3170506dd475796da1d0876cf2899a6cec92016cae71b66bd7c96d6b7f01cc6b34f9f16af45aa56acca3e36a5d6d8d6a34abbc69d17f0b69a3cd4069944ca769837526694e60a86931d896692ad35568da98a768d99ab168c8a28a6897b12f6747949566e9484065f834e665cb6ba36482279c6444e27764271bc163d7187c63686534630a18df62f2ad8e6275014361f330ba61e77217619bbb0c618ded4661534d4360f3eff560c2b5c860171ebd5ffe7fcf5fa1511e5f0410315e8b0b64
  | 7, 7 => 0x84961446848f9194847892e4845e76be83fe0d7283779b3f83337b9382cf09478266625e82649a2081a401858168d1ec8156aae98142ead880e6c36080b0623380acc0b280379128801ede117fe70c397fbbfeb07fa543ec7f570ff07ea358697e8418b47e836c017dd646447d71db577d475ee27d2177ed7d0d2faf7cff4c067cd4847c7c327ac27c2e1b827c24a0287c09507f7c06d0a07bfaa2187bdf4c367b643d287b32b7c17ad042277ac958e87a43d35478c7fc7178bfb359786ac26e77f2e21577be71ec776d562d7734fe5277311d3476e2099a76d654197533679174d11cd374b5028c74871450743ee0ce73dba243735aef7772f1848772562a0c
  | 7, 8 => 0x9e69d8349e2701e89e176ecb9e0341399d833d0d9d53e71c9cfce74e9cf785229bd8e9f99b92527f9b78c7539b7673659b0d9c679b08f7629aabf60f9a552cae9a383f6a99c3a88c996ee66c9886f9ef96f8904f96ec295d9667385795ffada995f6876295aa988195a69de2946084ed937bc7e49329b4689248a43491d10b01912ca47d908f69028ef38f198eea1bbb8eb62a0d8e8f31768e51afca8dc931fe8d32f1478cadea3e8c4661908c0fcc978be6761c8b2d17828a9f34e18a891d648a4cadd089f3052f89517772884a06e7883da61f880948ff8798f62886e9adc286cc72ee8687d5498645f255861c2e0f85fcbcd385d9911b8550838c84e4168c
  | 7, 9 => 0xb4098ec8b3ec02b1b3dd09e5b32718a8b2ca0770b27258d5b13fee63b0eb5c7fb0b93c27afddf874afa095e0af9c5338af78afc3af750a15aecd5a69ae41a896adcaebecace65a85acabc3d2ac9d4b7eac82173dac65e7a8ac5bd2c7ab983b43aaf7b587aa9420a4aa5056b2a9f31830a9db4af4a98b533fa96babe1a94db1aca92d13a9a8a6c1d8a8472532a82e5aaba79f75eda6eefa16a638dc61a60106a0a5894e32a56f79faa5577d20a51d4be4a51066fda44f2b4aa443ff5ca401d783a3d3bf86a3b43106a30fcab5a2af6169a23c6f93a1d567b1a1bba7cca1805d3ea13dc0a3a0c698b29ffc2c029f7e5b969f73db939f7181e09ecfa8da9e986030
  | 7, 10 => 0xd387fbd7d3208cfbd2ba8ec5d275bea4d25b286bd2514c02d19b7059d0d19668d045cd86cf765337cf007eb0ce5f712dce4da72fce26e691ce18c81fcdaf0638ccb0237dcbe758aecbaf31f0cb37e1d1c9e74de4c94813a0c8ea9f01c8c84686c813aa97c7a59af4c731dc37c66d6c3bc5d810bac5b4b80ac56630fac5464492c537b917c53154c8c52ebadcc47e3942c398714fc3246cf4c2f55353c285137dc22dd38ec1dcdf04c17e92afc16f202fc0f11e14c0c99b53c0026716bf5f408abdfe8e3fbd989d52bcb49530bb878fc6bb34bab4bace1b3bbaae640cbaa380d7ba1a5619b94cd0e8b874fc83b72c1aa2b5e996d6b56f331db54488cab5371cfa
  | 7, 11 => 0xf4c4b163f48dc47df3667e36f254c6eff2366f09f1cff767f11a2739f06eead0efeb3a30efd50b66eefe3d26ee858cb8ee573222ee082296edd9983fedb1d2a7edae57cded4a3ecaeca9b022ec8630b2eb8c765feb477ce2eab89a10eab07953ea5ac554e8551ca6e668c321e60d6ff8e603d098e5d3c32de49b19a4e485ba91e44e0aebe4205b86e326e885e3006fe2e1e899f6e08e32fbe062fcdbe03e6615e02fe6a6dfdd4bbcdf8e9053df358e02df0dc7fedeb3bb0dde7a2fb9de50faa1dc4734e7dc05a8dadbbbd8b2dba22632daa84752da4cc548d9ec8cf9d7dc2e7cd7bd0ddcd73642d7d654ba97d5fe0f03d43ee6d4d3cb426fd39f0defd39c51fe
  | 7, 12 => 0xff26c921fedb5971fe932c9efe8e9fb3fe1ab7c0fd9c6aa0fd7d3f84fc792c06fc67ec09fc5978d2fb5e3d05fa6d2ca9fa06cc4ff99bf9e2f9573119f8e60afef8d54773f85763bff7cd3092f7ae3510f4feff73
  | 8, 0 => 0x239cfdf322643afd211ed87820d44a1520c162cc2073dbac1fdcceb81ee09f861ebe6d631e7a9e281dc4a91f1d6cc1251d29cf891cf51ab41b5611741a8e34071a80a4a91a69146e19cec221191da05119056fde179e92531783eafc168f19c1166078f416410bfc15c9f8f414e4c638144d75e413e03d4013d5d67113b0aa6913525e141344524f12afea6012034bf411d6327b1134d98b10cf47f7100673930e5087eb0c5d09e50c3965cf0b907baf0b0609310a7c280e0a1fa6d609362f25090539cd07a4118e072f7f9a0703f3cf06a7e25c0681adb40455b239040b5797039fa6b502c61e3b021425eb0207384501701e9d0163536b01203cb500672439
  | 8, 1 => 0x3b860e3b3b6409d33ae77a163acd677c3ab90383394fb8b4392c4c5d3918c5e238fa1ff638b598033878e26b38334b8d37e13b5d3799a41a37933a553758d8c13621d65035fd6649352c5bc1351f4ba534a6bbf3348ca9593415ef493380ffa7335439d7331bd8e23271372f326090e231b11721316461b03158e5f730f8a76830dfb2f8306723462f929ca02eeb9d9e2ecb0af82ecb07db2e8161812de250752d9c2f0a2d8fa4172d8ab2772d5db3a82d137bb42c54b4db2c07c3d52b61d0852b18875c2a68cb132a23fcd82a134ad929cf964b299e18fb28e43b1e28d3e30728d33cda27dc96a02603f20d25cf8ed2251245d025050bbd24582c8423d4433c
  | 8, 2 => 0x5aec5f875ad63cb15a659f515a4f1bf45a3189ca5998ce0d595bcad858afec95587c401156cab36256bc14ea555817c9551c322b54faa4b654e22ead5497707f546451005398c6f2536d36bc53580fea5320374052f4ce4052c743405259d3f651b693ab5024b8534fd860234f18773d4ef8d9b44d7b386b4d5b0f1f4d2c78994bda97b44bc1e32f4b8cf7014b7de2204a80849f49f9435048ecdfec48c49ed048812873485d335648262bfc479eb2bf4747e7a84729fcca465611ed44a1f912431145a442b3a25d416b83fa41579f7d4129e34b40bb7374405751c53fb6052e3fa2db913f3c68383eb9d19d3ea9d6383e8e344a3e70b6583c72e43a3c47a3c8
  | 8, 3 => 0x7caee35a7be224367b71e4607b6994847b4f81ea7a915ed17a5260d57a4a86af78684b4e781bbe8877d546257761408c771805597656ba3b73effae773d65445739aba4d736600f472ddcc4d71d18b37712eded371246430709007b3700d6a296ffb47d66e9f6f316ddf391b6d7021b16c9dac1a6c7230226ba5f3e66ba28d866b70b38d6aad1ab569a020e96990f25068cac95766a00faf6633c4bb66337e2b65a3f96a6589e6d06256236e6252acaa623d59bb61c4ca0961aab76f619d587e61437d3a60de9ed75ffebdc45fdbcaf95f9c88fb5ed814615e76f40d5e46c38d5e10b92b5d220a4f5cd9d4965ccd19515c09abb45be9bf4c5b9c324c5b03cc9f
  | 8, 4 => 0xa4d49b60a4c18116a44f8f04a3d3bf86a2856c09a22ad984a01ea3699e80c2f39d74f3089c8471599c702a6a9c5450049b2729919a412a469a1ae87b99f3538199563c299953801d98ede31197a08bf09749932f973ed5bb971b78fa94be327a943c37c093ef512a936e5d7d924c0e4492251e76913ca0a890f3b9b09016997d8fd5b8278e51afca8d2ca4e58cf9d90f8cf5db518bf9ac1f8b46ae338b313f378b1197d98a80765f8a59084f8a4cadd0887fc317873a781287229b2986b0ee8f869920c38679d8ee863e8dca84554d61843c13038379858d8335bccb81825f16815e91d780761e00805cdfa17f4e6f717e5546467e439ce07e3282a17e29b610
  | 8, 5 => 0xd4f48d21d4a2d4acd4289873d35e22d2d2e7ae7fd220727dd1bae1c4d134612bcf7e006acdfdc547cd1d64afca247a61c9a9074bc93813c2c8ddcc02c8056c20c74fc98cc749d4ecc4c3a943c397ce49c25b793ec2054b3fc1c7c6d9c0b1d38bc01f313fbe91cc00bdab94d2bceb6dddbca76cc7bc61b383b91eec95b8a6039ab7687b7fb655f301b4c678f3b3a73663b36f1e86b3294770b2de2e72b2c7bb5ab2aee19fb270e6dfb1c7f7b8b1b9b89cb1835a13af54f230af29480eaf01c3a4aec42586ae9e95c5ae97cbcaaba938e9aba72f48ab8d39dcab155983aa8f5ebaaa2928b5aa048108a9167427a8836763a7451c10a69ea38aa6132c8fa53e5d47
  | 8, 6 => 0xfea82cddfe27bbcafe1aa226faea3f8cf8213c27f7e6fda7f7705476f617cac1f5d284e5f5a78aebf2301733efd70c9eef463ff4ee573222ee43f5cfebd29a6deb9773f1eb6e52dfea5ac554e6c9add1e6b6c017e591dc4ae5439b84e4fa4eb6e4ee52bee3db6be9e3006fe2e152439ddff6d8e6df7e4a35df632782deea97d0de1a2cf5db9cc1d4da117184d980a4dad8bf007fd7575791d744e4e4d64c5e49d5d1d8d7d513ef94
  | 9, 0 => 0xf7e6f7f4f4ea3e47dec9a6b6d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfaa83b7fa904481bd8cbb457b867a875885e9baae823aeeab7be7163e4d8b8bdc3d421e4436c21e2331caa44b30be63352a92cbe419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff00000faf00000fff00000faf00000ffccff00eeccaa00ffccff00eeccaa00fff00000fff00000fff00000fff00000fecc0000fecc0000fecc0000fecc0000ffffffff00000000ffffffff00000000ffcc0000ffcc0000ffcc0000ffcc0000fef0ee00fef0ee00fef0ee00fef0ee00ffffffffffffffff0000000000000000
  | 0, 1 => 0xff00ff00aa00aa00ff00ff00aa00aa00f0f00000f0f00000f0f00000f0f00000fa00fa00fa00fa00fa00fa00fa00fa00cccc0000cccc0000cccc0000cccc0000ffff0000ffff0000ffff0000ffff0000feccfeccfeccfeccfeccfeccfeccfecc000f000f000f000f000f000f000f000fffcc0000eecc0000ffcc0000eecc0000
  | 0, 2 => 0xffffffff00000000ffff000000000000ff00ff00aa00aa00ff00aa00aa00aa00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffff0000ffff000000000000000000000000000000000000fffffffffffffffffff0fff0faf0faf0fff0fff0faf0faf0ffccffcceecceeccffccffcceecceecc
  | 0, 3 => 0xffffffff0000000000000000000000000000ffff0000ffff0000ffff0000ffffff000000aa000000ff000000aa000000fff0fff0fff0fff0fff0fff0fff0fff0fef00000fef00000fef00000fef00000ffccffccffccffccffccffccffccffcc00330033113311330033003311331133ffccffcceecceeccffc0ffc0eac0eac0
  | 0, 4 => 0xff00ff00ff00ff00ff00ff00ff00ff0000000000ffffffff00000000ffffffffffff000000000000ffff000000000000ff00aa00aa00aa00ff00aa00aa00aa00ffffffffffff00000000000000000000faf0faf0faf0faf0fff0fff0fff0fff0eecceecceecceeccffccffccffccffccffff0000ffff0000ffff000000000000
  | 0, 5 => 0xee00ee00ee00ee00ff00ff00ff00ff00cccccccccccccccccccccccc00000000ff00ff00ff00ff00ff00ff0000000000ff00ff00ff000000ff00ff00ff000000fafafafafafafafafafafafafafafafa00000000ffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa010f010f010f010f010f010f010f010f
  | 0, 6 => 0xccccffffccccffffccccffffccccffffcccccc00cccc8800cccccc00cccc880000000000ffffffff0000ffffffffffff33333333333333333333333333333333ee00ee00ee00ee00ee00ee00ee00ee00aa00aa00aa00aa00ff00ff00ff00ff00faf0fff0faf0fff0faf0fff0faf0fff0ffffffffffff0000ffffffffffff0000
  | 0, 7 => 0xffffffffaaaaaaaaffffffffaaaaaaaaff000000ff000000ff000000ff00000000330033003300330033003300330033ffff0000aaaa0000ffff0000aaaa0000ffffffffffffaaaa0000000000000000ff000000ff000000ff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 8 => 0xff000055ff000000ff000055ff0000ffffffffaaaaaaaaffffaaaaaaaaaaaa00ff00ff55ff55ff00ff00ff55ff55ffcccccccccccccccccccccccc88888888cccccccccccc0000cccccccccccc0000ffff0000ffff0000ffff0000aaaa0000ff00ff0000ff00ffff00ff0000ff00fff0f0f000f0f0f000f0f0f000f0f0f000
  | 0, 9 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000ff00ff00ee00ee00ff00ff00ee00ee00f0f0f0f0f0f0f0f0f0f00000f0f00000fafa0000fafa0000fafa0000fafa0000ffff0000ffff00000000ffff0000ffffff00ffffaa00aaaaff00ffffaa00aaaacccccc00cccccc00cccccc00cccccc00fefe0000fefe0000fefe0000fefe0000
  | 0, 10 => 0xccccccccccccccccc0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0000f000f050f050f000f000f050f050fff00ff00aa00ff00ff00ff00aa00ff00ffffaaaaaaaaaaaaffffaaaaaaaaaaaafef0fef0fef0fef0fef0fef0fef0fef0f0f0fffff0f0fffff0f0fffff0f0ffffff00ffffaa00ffffff00ffffaa00ffff
  | 0, 11 => 0xffffffffffffffffff00ff00ff00ff0001330133013301330133013301330133ffffffffcccccccccccccccccccccccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeff00ff00fa00fa00ff00ff00fa00fa0000000000ffffffffffffffff00000000ffffffffaa00aa00ff00ff00aa00aa00ffffffffff00ff00ff00ff00ff00ff00
  | 0, 12 => 0xff00ff00ff00ff00ff000000ff000000cccccccccccccccccccc0000cccc0000fff0fff0f0f0f0f0fff0fff0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000ffffffff00000000ffffffff0000ffffffffaaaaaaaa0000000000000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 13 => 0xffffffffffffffffffffffff00000000ffffffffffff0000ffff000000000000aa00aa00aa00aa00ff00aa00ff00aa00ffffffffaaaaaaaaffff0000aaaa000000ffffff00ffffff00ffffff00fffffff0f00000f0f00000f0f0000000000000ffff0000fafa0000ffff0000fafa0000ffff00000000ffffffff00000000ffff
  | 0, 14 => 0xffffffffffff0000ffff0000ffff00000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffff000000000000ffffffffffffffffffffff00ff00ff00ff0000ff00ff00ff00ffffffffffffffffffffff0000ffff00000000ffff0000ffffffffffffffffffff33330000333300003333000033330000
  | 0, 15 => 0xff0000ffff0000ffff0000ffff0000fffefefefefefefefefefefefefefefefeffffffff0000000000000000ffffffff55ff55ff55ff55ff00ff00ff00ff00ffffffffffffffffffff00ff00aa00aa00f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0aa000000aa000000ff000000ff000000fffffffffefefefe0000000000000000
  | 1, 0 => 0xffffffffeeeeeeeeeeeeeeeeeeeeeeee00ff000000ff000000ff000000ff0000ffffffffeeeeeeeeffffffffeeeeeeee05050505050505050505050505050505ffff0000fefe0000ffff0000fefe00000000ffff0000ffffffff0000ffff0000aa00aa00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00ff00ff00
  | 1, 1 => 0xaaaaffffaaaaffffaaaaffffaaaafffffafafafafafafafa0000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffffffffffffccccccccccccccccff00ff00ff00ff000000000000000000ffffff00ffffaa00ffffff00ffffaa00fafafffffafafffffafafffffafaffffff00f000ff00f000ff00f000ff00f000
  | 1, 2 => 0xcccccccccccc0000cccc0000cccc000033333333333300003333333333330000fffffafaaaaaaaaafffffafaaaaaaaaaccccffccccccffccccccffccccccffccffffffff00000000ffffffff0000ffffffccffccccccccccffccffccccccccccaaaa0000aaaa0000ffff0000ffff0000ffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 1, 3 => 0xfefefefefefefefef0f0f0f0f0f0f0f0ffffcccceeeeccccffffcccceeeeccccff00ffffff00ffffff00ffffff00ffffccccccccccccccccccccccccffffffffaaffaaffaaffaaffaaffaaffaaffaaff00000000555555550000000055555555ffffffffff00ff00ffffffffff00ff00eeeeeeeeeeeeeeee0000000000000000
  | 1, 4 => 0xf0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000fffffffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffff0000cccc0000cccc0000cccc00000000000055555555ffffffffffffffffccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 1, 5 => 0xffffffffeeeeeeeeccccccccccccccccff00ffffff00ffffff00ff00ff00ff00111111111111111111111111111111110f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaffffff00ffffff00ffffff00ffffff00fffffffffafafafafffffffffafafafafefeccccfefeccccfefeccccfefecccc
  | 1, 6 => 0xff00cc00ff00cc00ff00cc00ff00cc00aaffaaffaaffaaffaaaaaaaaaaaaaaaafffffffffffff0f00000000000000000ffffffffaaaaaaaaffaaffaaaaaaaaaa0505050505050505000000000000000001010101010101010101010101010101ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 1, 7 => 0xeeeeffffeeeeffffeeeeffffeeeeffffffffaaaaaaaaaaaa0000000000000000fffff0f0fffff0f0fffff0f0fffff0f0ffffffff00000000ffffff0000000000ff00ee00ff00ee00ff00ee00ff00ee00f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a00000ffff5555ffff0000ffff5555ffffffccffccffccffcccccccccccccccccc
  | 1, 8 => 0xfafafafafafafafaffffffffffffffffff00ff0000000000ff00ff00000000000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff0000033333030333330303333303033333030fffafffafafafafafffafffafafafafaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 1, 9 => 0xaaffaaffaaaaaaaaaaffaaffaaaaaaaaffffffffeeeeeeeeffffffff00000000fffffffffafafafaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaffffffffccccccccffffffffccccccccffffffffffffaaaaffffffffffffaaaa000000000000000000ff00ff00ff00ff33333333333333333030303030303030
  | 1, 10 => 0xff00ff00ff00ffffff00ff00ff00ffffffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffccffccffccffcc0000000000000000ffffaaaaeeeeaaaaffffaaaaeeeeaaaa00ff00f000ff00f000ff00f000ff00f0fffffffffafafafa0000000000000000ccccccccccccccccccccffffccccffffeeee0000eeee0000eeee0000eeee0000
  | 1, 11 => 0xffffffaaaaaaaaaaffffffaaaaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000f0f0f0f0f0f0f0f0f0f0f0fff000000ff00ff00ff000000ff00ff00aaaaffffaaaaffff000000000000000000000000ffffffff00000000ffff0000
  | 1, 12 => 0x555555555555555555555555fff0ff00f0f00000fff0ff00f0f00000000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000aaffaaffaaffaaff0000000000000000fffffffffafafafafafafafafafafafacccccfcfcccccfcfcccccfcfcccccfcf
  | 1, 13 => 0xffffffffffccffccff00ff00ff00ff000f0f00000f0f00000f0f00000f0f00000000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaaffff0000aaaa0000aaaa0000aaaa0000fefefefefefefefe0000000000000000ccccffffccccffffcccccccccccccccc
  | 1, 14 => 0xffffff00aaaaaa00ffffff00aaaaaa000000000011111111000000001111111100000000ffff0000ffff0000ffff0000ccccffffccccccccccccffffccccccccffff0000ffff0000cccc0000cccc0000ffffffffee00ee00ffffffffee00ee00ffff0000ffff0000ffff0000f0f00000ffffffffffaaffaaffffffffffaaffaa
  | 1, 15 => 0xffeeffeeaaaaaaaaffeeffeeaaaaaaaaffffffffffffffffffffffffaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc000033333300333333003333330033333300
  | 2, 0 => 0xffff0000ffff0000ffff0000ff0000000000ff000000ff000000ff000000ff00ffffeeeeeeeeeeeeffffeeeeeeeeeeeecccc0000cccccccccccc0000ccccccccf0f0f0f0f0f0f0f0fff0fff0fff0fff0fffffffff0f00000f0f00000f0f00000ffffffff00000000ffccffcc00000000ffffffff0000ffff0000ffff0000ffff
  | 2, 1 => 0xffffffffccccccccffccffccccccccccaaaaaaffaaaaaaffaaaaaaffaaaaaafffffffffff0f0f0f0fffffffff0f0f0f0aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000aaaa00000000000000000000000000000000000000000000ffffffff
  | 2, 2 => 0xffffffffaaaaffffffffffffaaaaffffffffffffff00ff000000000000000000ffff0000ffff0000ff000000ff000000ffffffffff000000ff000000ff000000ffffffffaaaaaaaaff00ff00aa00aa0000000000fafafafa00000000fafafafa0033003333333333003300333333333305050000050500000505000005050000
  | 2, 3 => 0xff00ffffff00ff00ff00ffffff00ff00ccccccccddddddddccccccccddddddddf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3aaafaaafaaafaaafaaafaaafaaafaaafffffffff00000000f0f0f0f000000000ff00ff00ff55ff55ff00ff00ff55ff55ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000
  | 2, 4 => 0xaaaaffffaaaaffffaaaaaaaaaaaaaaaafff0fff000000000fff0fff000000000ff00ff00ff000000ff000000ff000000f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffffffffffff00000000ff00ff0000000000ffccffccaa88aa88ffccffccaa88aa88
  | 2, 5 => 0xffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0ffffffffeeee0000ffffffffeeee000000000000555555550000000000000000ffffccccaaaa8888ffffccccaaaa8888ffffffff00000000fffff0f000000000aaff0000aaff0000aaff0000aaff0000
  | 2, 6 => 0xff00ff00ff00ff00ff00ffffff00ffffffccccccffccccccffccccccffccccccaaaaaaaaaaaaaaaaffaaffaaffaaffaafffffffffcfcfcfcf0f0f0f0f0f0f0f00000000055550000000000005555000000ff00ff00aa00aa00ff00ff00aa00aa000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff
  | 2, 7 => 0xaa00ff00aa00ff00aa00ff00aa00ff00aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00005555555555550000555555555555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbff00ff00ff00ff00ff00ff00ffffffffff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 2, 8 => 0xff00ff0000000000ff00ffaaaaaaaaaaaaaaaaaaaaaaaaffffffff00ff00ff00ff000000ff00ff00ff0000ffffffffffffff000000000000000000fff00000f0f00000fff00000f0f0000000ff00ff00ff00ff00ff000000ff0000c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0aaaaffffaaaaffffffffffffffffffff
  | 2, 9 => 0xffffffffffff0000ffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00aa00ff00ff00ff00aa00ffff0000ff000000ff000000ff000000fffffffffefefefefffffffffefefefe0000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff0000000000000000000000000000ffff0000ffff
  | 2, 10 => 0xffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffffff00ff00ff00ff00ff00ff00aa00aa00aaaaaaaaaaffaaffaaaaaaaaaaffaaffff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00
  | 2, 11 => 0xccccccccccccccccfffffffffffffffffffcfffcfffcfffcfffcfffcfffcfffc00ff00ff0000000000ff00ff0000000000003333000033330000333300003333ccccccccffffffffccccccccffffffffffffccccffffccccffffccccffffccccff000000ff000000ff00ff00ff00ff00ffffffffffffffff0000ffff0000ffff
  | 2, 12 => 0xffffccccffffcccc000000000000000000000000000000000f0f0f0f0f0f0f0ffffafffafffafffafffafffafffafffaffffccccccccccccffffccccccccccccffffccccffffccccccccccccccccccccffffffffff000000ffffffffff000000000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffcc
  | 2, 13 => 0xffffffffffffffffff000000ff000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fffffffffff0fff0fffffffffff0fff0ffff0000ff000000ffff0000ff00000000ff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff0000
  | 2, 14 => 0xfffffffffffffffffcfcfcfcfcfcfcfcffffff00ffffff000000000000000000ffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfcffffeeeeffffeeeeffffeeeeffffeeeeffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00ffff0000cccc0000ffff0000cccc0000
  | 2, 15 => 0xffff0000000000000000000000000000f0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff0000fffffffffffffffffafafafafafafafaffffffffffffffffffffccccffffccccffffcccc00000000ffffcccc00000000
  | 3, 0 => 0xffffffffffffffffffffff00ffffff00fffffffffcfcfcfcfffffffffcfcfcfcffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffff00ff00ff00ffffff00ff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x181c100040181c0c00401814080040180802004
  | 5, 0, 0 => 0xb83c2a1409a80c1605050014400f0a8503ea03088403c005018741c0c002848060b0e0294060b0d06c00a03058440c0050182c340100280c16110c8014060b0c05400a170b054281350900c161108280c100f07001406050683000a030582812005
  | 5, 0, 1 => 0xb0e0284c0051283c2a1411a80c161a140014060b0882000a030e0283c005018204e0e00282c22101300144a240a85046a120182c44215
  | 6, 0, 0 => 0x182c1e151b00184e150a0a46a1360900c162113855840270a8a4681f61289c2a141488d8060b0d038660060900c16320a83180627188503c006180941e150a00182403058bc2a1461009c2a2e1487d8060f070503c006100b42a141487d84a2c0a850522360b89c56150a04d854201385428296
  | 6, 0, 1 => 0xc161c050014060b1380428006059042a14148018060b1203828006018f8800c1480187e031f038180060182c2a331e8018063c13854283b60b85428291c84d8060b0309c2a006100e82a141487d82e270a8a4681361005428291c87d8060b0383c280060182c1e0c1c0018060f0a8dc3c006
  | 6, 0, 2 => 0x182c28382280187e251385428236018404e150f00182403058c82a3460182c1e150a08d84a2707050522360182c200f070018060b0809c700060182c1e15220018160f070504c0061289c2a431488d8060b138102a006018c82a140f0018061c068503c006019081e150a0018060b1905070006
  | 6, 0, 3 => 0x18f04e0e060018060b0e838280060900c164e0a8518060b0793428006018f8981506001806270a850524b60183c2a340f0018060b25054280060185428450f00184a3e0a850522360182c380a0a0018060b0785492006018f890150a0018060b0a8508e0060182c1e341c00188c171385428136
  | 6, 0, 4 => 0x58542845130018060b07854860060900c1e150a079806540a8503c006298944e150a08d84a271585428236058404e1513001824030583c283860900c1627290518060b12054680060189c98510a001806500a8503c006018f89e0c1480180627050543c006058c82a14130018161c068504c006
  | 6, 0, 5 => 0x182c1e151b80181627050544c0061285428291c88d840270a974521f61009c2a5c0a07d8060b2d854180060182c1e150a0ed84a270a8a4682362d02c4e150a0a58060b2c85428006101602a141487d8060b07854ae0060182c1e560a0018160f0a8d04c0060182c4e142a80182403058682a336
  | 6, 0, 6 => 0x18144e2b0600182403058401e1560182c1e630a001816170b05428006138542829310018240b07854282660182c3a151a0018064213854286160182c10270a801840270a850c01f60182c205f0a8018060b0883c680060900c16240a8518060b13854bc006018801e150a001824031f03818296
  | 6, 0, 7 => 0x182c34331c0018060b01054660060182c640e0a0018d0270a850520060b99c2a141484d8240319054281e60900c161d0a8518060b0783818006019382a140f0018060b07854320060b89c2a661484d8060b2f8282a0060182cca1a2e0018060b27050700060182c1e640a0018060b088402a006
  | 6, 0, 8 => 0x182c1e15380018de0b07854281f63709c2a141487d806240a8503c0060902c64150a0998060b0e0402a0060900c166d0a8518060b070508a006019b04e150a04d8060e060a4d6006059382a14130018060b0303c2a0060182c2027070018402735050521f60182ca0150a001806691385418006
  | 6, 0, 9 => 0x1f038182913001824030583c1c1460b89c2a141484d84e150a0a4ec1f61385428293a88d8161707854280063a0944e150a0a5840270a850521f60182c2a14149cd8063e0705052236018401e150f0018067207854281363885c4e150a0a580620138542861607854281e1300187e030584420006
  | 6, 0, 10 => 0x589c2a14149f582e2707050521361f8804e150a07d8402707050521f60000c16110800141610078544c0060900c16150a1f18060b081ec2a0060900c1621190558060b079e828006018742a140f00182403059e42a1461809448150a001816240a8504c0060182c4e150a1e1806770785428006
  | 6, 0, 11 => 0xb89c2a141488d80683138542800601a084e150a0a58240305a042a1460900c16800a851824030585428456058742a141300182e3e0a850521360900c1610138558067f0a85052006018f88049148018064a0a8503c006100f82a141487d8060b0e068fc006018f04e150a08d87e171385428136
  | 7, 0, 0 => 0x182c3827158d000e120182cca270a0a5c7e033909c2a1409b80d140b0785428007058f828291c09800e03058545c291c801c062744854281e00380c16880a830520071f89c2a140f09800e030589c2a870a001c060b2c054282900380c163c13854180070182c1c1414a1800e850182c4e141c001cde201385428290fb848060b1385428847
  | 7, 0, 1 => 0x138546e290f09800e120182d22270a851c000b07854282600300c169013854680070182c5814148e000e030589ca21447801c060b13854286109b80c163e0a850008e70900c16270a23452e6f0589c2a0c1487dc16150a0a4d62600380c160f0aa30280070182cbe14148e116e031385428290f08dc060b2e050703900380c160e060a472007
  | 7, 0, 2 => 0x19c87c150a0a426e034a82c4e150a001c06270aa50521e0038f82a14148784c0070900c16273185052e030589c2a0c00239c060b13854ba29003a4c16270a850520071f80c1615060e400e0305a484e2b0a801ce8030589c2a1414ba1406270a8503c0070182c382b0a0e400e0b13830523813001c24030589c2a1447b8fc060b0a8510c007
  | 7, 0, 3 => 0x182c4e154e0a400e030589c2a0c4d801c060b13850709a003a64060b07854280070189c52341c07800e031605428290f001c060b0a85072004c38c0063c1385428007019dc4e154b8a400e001289c2a141488d8060b1385452960038fc060b2d854280070000c16100785400c0b0b89c1c1414801c065f0a850521e45b80c2a5c0a0e43c007
  | 7, 0, 4 => 0x90fc060b1383828ea10182c4e150a001c0614148e0721e0038fc060b13855400070182c4e9f0a85000e034f02c4e150a001c060b1383c2a34003848069d0a850521e71f82c2e270a85000e033b89c1c1414801c060b138aca21400380c161c0d0ac28007019c84e15060a426e270a830521e13001c069d28850521e00380c4e15248a43c007
  | 7, 0, 5 => 0x900c16270a8cc28ea90182c2a141c801c16171f054282900380c162754054280070182c4ea70a0a400e03059ec1e150a001c060b1385428295338fc067713854280070182c4ea50a0a548e6f0589cc6141487dc06270a8503c9a00380c16a31f0ac280070182c4e15510a400e120194c16270a851c24030589c801414b848060b1399028297
  | 7, 0, 6 => 0x13854288f0f09800e6f0589cc8141487dc06771f054282900380c161a078542800701ab82a141487800e030589c1c1456801c060b1385052ac00380c162706854180070189c2a145587800e120182c5a150a0a5c2403058f81c1414b80c163e0aa80520070182d3a0e0a0a400e030589c98151a001c062726850521e00380d543e0a97028007
  | 7, 0, 7 => 0x182d68270a85000e030589c2a14002cdc06aa1f050523800380c16270a851640070589c2a1413000c2e121f80c163e0a851c24030589cb8141c3848060b1383818297019c84e150a0a446e3f0182d3a150a001c060b138ac2a7000380d62270a850521370182d60150a0a400e03059302a141c801c060b138555e140039bc162715854281f7
  | 7, 0, 8 => 0x900c16901385428e3f0182c4eba0a001c060b1385428b90039bc162d0a850521f70000c161d0a85000c03058f856151a001c060b13854b8b80038fc060b139e828007151bc16270a85052e0313944b8140f001c2403058704e2b0a380c169d0a8dc520070182d6e14148e000e030585428b61c801c060b13944523400380c16270a85052b57
  | 7, 0, 9 => 0x182c200f0a85000e301289c2a141488dc06b70a850521e00380d7a0b07854280070589c2a141489846e03058f82a1456801c0672138ac2a1409baf016270a85052007138ac2a140f09800e03059601c1414801c24030589c2a144c38c02e270a850520070182ca214148e400e0305aec2a5c0a001d0a03058684e1500384806270a970281e7
  | 7, 0, 10 => 0x900c16270785428e6f0589c2a291a07dc060b070a4683900380c162707174520074282c4e150a09800e03058ac2a0c1c801c0602138382829003b0424030589c283876000c16270a85000e03058f04e151a001c060b1585428860038fc060b2c054280070900c4e14148e03ce030589c2abf1b801c060b27850523900380c16270a85000be7
  | 7, 0, 11 => 0x182c4e151a0011ce031385486290f001c060b1385452c300382c4e15248a44c0073782c2a14148e43ee3f0182c2a341c801c7e030589c2a5d00384952030589c2a1471809458150a0a400e0b138a4683813001c162c0a850522600380c163c0a850720070182d84270a85000e030596c56150a001c165f0a850522645b82c2a5c0a0e44c007
  | 7, 0, 12 => 0xc165b0a85000c033909c2a291a04dd8e120182c4e150a389c2a291a0784c0070182d3a150a23c00e9905b182a5c0a001c060b138553634003848060b139302a1470182c22270a85000e0b0a0a4703913001c060b1385052c500382c2e2715854280070182c0a271585000e036209c2a1414801d82120189c2a140f380c1615149c072007
  | 7, 0, 13 => 0x6500c160f0a85000e0305854523443001c2a14148e43c2600382c4e4d0a0a44c0070182c4e0e0a18000ec10182c4e0e0a001c062013854b81400380c4e152b8a43c0070182c2a1414b2516e031395828290f001c7e030583c1c1400380c163e0a974520070182c4e1514b2000e033b89c56150a001c067713990282900380c16672685052007
  | 7, 0, 14 => 0x189c2ad00a07800e120182c4e4f0a0a5c060b138342a3400380c4e151b8a43c0070900c163e1585428e031009c28291c001c060b4e8ac2a1400380c16270a8519e0070589c2a14148d400ece0182c4e150a001c24030589ca21414ba6416c60a0a4700070182c4e150a33400e030589c2a1466001c06720a850523909bb2c060b2705428007
  | 7, 0, 15 => 0x19dc4e15148d000e120182c78270a851c16170a8505239003aa87c150a0a44c0070902c4e152e0504ce036a02c4e150a001c060b0a85052d300380c163e0a850c00076080c163e0a85000e030589c2a1400349c24030589c1c291a3848060b138ac2a0c70182c4e15688a400e031f05428290f001c1617138545234003a658c150a0a43c007
  | 7, 1, 0 => 0x5480c165b0a85000e030589c28296d801c16da0a850522600380cee150a0a47200760848060b1905428e030589c2a1400365c24030589c2a2938382c4e150a0a5b000705adc2a141489800e121f80c16270a8d1c060b6b8542829003848060b07050523970182c2aa0148e400e030589c2ad60a001c060b2f85428296ab848060b4405428297
  | 7, 1, 1 => 0x1b7c16270a85000e034e854b8140f001c7e030589c2a6600380c163c0e854280070900c163e0a8a468e031385428840f001c060b4e8545234003b784e150a0a5ba0070182c4e14478e000e121f80c16150a0e5c060b1385428dc00380c7c0e0a0a4001370189cfc150a07800e120589c28291c099c060b2c0ac2a1400380c16583205052007
  | 7, 1, 2 => 0x182dcc270a0a400ea90182c1e150a001c06270a85052e500380c166913854280077209c2a1414b8c00ec10902c4e150a099c602513854862900382c4e15218a44c0070182c2a141c801c4e121385428290f099c060b13b84c81400380c162732174520070182c4e642e05000e120182c4e150a26dc060b13855c02900380cca270a0a43c007
  | 7, 1, 3 => 0x1f80c16270a3b800e032982c4e141c001c060b0a85052ed003bb024030589c2a1470182c4eeb0a85000e030589c2a1475001c060b1f054cc2900380c16270a85000e970182c58150a0a446e031398c28290f001c240305854282943380d3a14148e03c0070189c2ae81487800e030585428ad1c801c060b33838282900380c16270a851ce007
  | 7, 1, 4 => 0x182cb015148d000e030589c2af414801c060b0d09c2ad000380c7c150a3cc520071f80c16670a85000e0305838289b1c801de4030589c2a140038c0060b07854280070589c2a571489800e301289c1c1414801c16272b050522600380c162d0a9702800701bc44e150a0a400e03058f81c5c0a001de0030583c2a1400380c16ef0a85052007
  | 7, 1, 5 => 0x182c4e640a18000e030589c2a141488dc06f913854282900380c160e0a0a4d60070182c4e1514be000e03058b428291c001c060b1f05052ee00380dee0b13854280070902c2e270a85052e030589d12150a001c603f1289c2a1400380ca6270a8503c0070189cc8141487800e3f0189c1c140f001c060b1385428f600380dea270a85052007
  | 7, 1, 6 => 0x18f81c141487800e1201bf016270a851c7e0305854286b00380c162512054280070189c2a330a07800e0b13855a01413001c060b1383052ee0038fc060b0809c2a0071f80c163e0a0e000e12019dc4e150a0a5c16270a8dc522600380c4e0e1b8a43c0070000c160f0705000cfb0589c2a141487dc060b1385428fa003848060b1385540297
  | 7, 1, 7 => 0x1f80c7c150a07800e031397028380f001c060b0a851368600380c4e0e060a43c0070182d84651385000e0305a202aa014801c7e030589c1838003bf8060b07854280071009c2a141489800e3f0189c2a370f001c060b0a974523900380c161a139f82a0072302c2e270a85000e030583dfa150a001c60251f054282900380c5a150a0a43c007
  | 7, 1, 8 => 0x182c4e15300d000ec10182c4e151a001c069013854281e00380c4e150a0a6000070182c7c0c148e000e120182c56150a0e5c16273f05428260038fc060b0785468007018f82a371487800e030e09c56140f001cde771385428290fb848060b138c82a1470182c780f0a85000e0305bfc4e150a001c240305a742a1414b8fc060b0a8508a007
  | 7, 1, 9 => 0x900c17031385052e0313a24a2140f001c16270a8511e2600380c402735050520070189c1c144787800e030589e041414801c060b57054282900380c169213854b80070182c2a14300e400ec10182c2a141c801ce41713854282909b82cca270a0a44c0070189c2a140f00130e120182c1e150a001c16270a851082600382e02270a85052007
  | 7, 1, 10 => 0x182d2427148e000e030589e141414801c060b13854280084b82c4e150a0a6101f70182c4e15218a446e031e09c2a140004dc062707854281e00380e0e270a850520070589cc6141489800e3f019084e150a001c2403059602a1414b80d3a150a0a60c0070182c4e0e0a000c2e03550f82a4914801c07050589c2a1400382c4e15820a44c007
  | 7, 1, 11 => 0x2982c4e150a09800e301289c56150a001c16273205052260038fc1627070504c0070182c4e150a43800e000182c64150a001806270a8dd1e1e003800060b0e034280064e85428290f09800e120182c2a291a0e5e1a030589cae2900382d62270a850521f70182cce2b0a85000e030589c2a1486001c060b13856162900380c16272897028007
  | 7, 1, 12 => 0x58f81c141489800e0305a202a5c0a001c060b0a998523900380c162b0a850d60071f80c16270a85046e0b13854661413001d0a030589c1c1400380c16270a852200073b85c4e150a0a400e03058f82a1400185c060b8789c2a2900380c162c0a90c520073782cb0150a0a43ee031f054288f0f001c060b13838282911b8c0a6251385428007
  | 7, 1, 13 => 0x189e2a0e0a0a400e3f058f82a1413001c060b0d09c2a004c380c17140a850520070182c4f130a85000e0b13970283813001c063e15854281e00382c4e0e060a44c0070589c2a141344800e121f80c160f0a851c060b138a468ee00380c4e3e07030520070182c580e0a0a400e030589c2a2988801c060b2f838282945b82c5a150a0a44c007
  | 7, 1, 14 => 0x182c4e0e0a26800e030589ca4150a001c0627070a4681e00380c4e2b0a8303c0071f80c16270a92400e0b0e09c561413001c060b2f85428298b38fc060b138d0700073780c160f0a85000e3f0182c58150a001c0003058404e1500300c163e0a850522370182cce15148d000e201385428290007dc24030589c2a143038fc060b2f854288b7
  | 7, 1, 15 => 0xc16150a11400c301285428291c801cde270a850521e0fb8fc06270a8d03c0070183828291c87800e0305c682a144d001c16270a8504c004c380c78270a8503c0070b89c2a141480026f1901c604e150a0a5c169013854282600380c16154d8d0720074280c163e0a85000e031009c2a141487de2e0313854281e0038c04a270a8a468007
  | 7, 2, 0 => 0x182c4e151b8a400e030585428cf1c801c060b13c74282900380c16270a852380071f80c2a141c87800f0d0589e361414801c00030583c2a3400300c16150a330720071289c2a141487c26e030b89c2a141484dcee251385428290039bc16270a850c01f70182c7c15248a400e0305854523435801c06270a8a4e01e00380c163e148d070007
  | 7, 2, 1 => 0x185428294307800e000182c4e0a0a8019320b90854282900380d543e07050520070182e40270a85000e038f85428290f001c062013854282900384980030589c2a1470900c16270a99852e030589c2b1e0a001c06270a851361e00380c2a37148e43c007019dcb0150a0a400e03058f82a144d001c063e0a8a4681e00382c4e0f0a8504c007
  | 7, 2, 2 => 0x189c2a8f1a07800e120189c1c1414879d96030583c2a1400385c4e150a0a43c0070182c4a0f0a85000e120182cce150a0a5e1a0b9309c28290038fc060b5b85428007019de4a150a0a400e030589c56150a08dc060b2f8546614003848060b13c90282970189c2a14149d800e3f01aa87c150a001c060b13c8c282900380e44270a85052007
  | 7, 2, 3 => 0x182c385f1585000e033b89c2a1430001c06150a23c721e0038487e0313854281e70182c4e150a4a000e120182c64150a001c060b160ac2a1400382c40270a850521f70182d22270a85000e030589c2a3400185c060b2f8ac2a1445b80c4e150a49c3c0070900c16150a26c72ec10900c162707051c163e15854282600384860251385428297
  | 7, 2, 4 => 0x1a742a141487800e039502c4e150a001c7e0b13854682600382c1c14148e44c0070585c4e150a0a426e120189c2a3714879e520b13854282900382c78270a8504c00700048060b0785428c030589c28ad1c001c0627288dc521e003848060b0a850526b7019c84e15330a426e0305854283900185c7e030589c2a4300382c4e2b0a8304c007
  | 7, 2, 5 => 0x19c8ce150a0a426e030589c1c3714801c7e030589c2a141db80c16150a0a4722371f80c171a0a85000e3f05854283913001c067713854282909bcb0060b138542800760848060b1f05428e030589c2a14004adc7e030589c2a5700380c161c13851080070182c7c15218a400e030589c2a291a08dc24031f05428290f382c4e15149c04c007
  | 7, 2, 6 => 0x4c8fc16c60a85000e3f0182c4e151b801c062013838282900380c7c150a0a6620077f00c16270a850c2e0b138542829984bdce4270a850522609b80c163e0a95c520070589c2a144d89800e0313854292e0f001c161713854cc2900380c4f2d0a0a43c0070182c4e152e17400e9905b181c1414801c060b13839a01400380c165f0785428007
  | 7, 2, 7 => 0x585cce150a0a400e03058f82ad00a001c240313854288f0f380c163e0a8dc520070182c1e150a00026e030585428cc43001c060b2c05428600038fc062013854280070182c2a49148e400e0b0a850528613001c060b148d0703900380cb0150a0a43c0070182c4f340a0a400e030589cba291c001c060b1385429330038fc060b0a85264007
  | 7, 2, 8 => 0x182c4e2b0a02400e03058f8fc150a001c243f0589c2a141338fc060b3289c280073b89c2a141489800f390182e70150a0a5c060b13838288f00380c4e2b288503c007000804e150a0a43ec0305cdc2a1414801c240b13838282913380c403e0a850520070182c2a141ca6800e0305cd84e152e001c240305cd44e150a3848060b1385428617
  | 7, 2, 9 => 0x182c4e150a4f800e030589c2a149e801c060b1f054288f00380c16270a852780070194c16270705000e030589c2a149d801c240b1f054282913382d3a150a0a44c00701a741c141487800e031385428600f001d820313854281e00380d3a3e0a850520071f80c16273185000e0305ce82a1414801c7e0307854281e0038002e270a85052136
  | 7, 2, 10 => 0x1289c2a141480046e030583c2a1413001c24030589c2a144d380c166c13854280070182c5a0e0a0a400e031394452340f001c060b07854281e00380c402731850520070182c4e150a2d800e0313854293f0f001c060b1f18c28290038fc069d0a8503c0076380c16270a85000e03059944e0c14801c24030589c52341c3848060b1605428297
  | 7, 2, 11 => 0x182e86270a0a400e0305a404e0e0a001e2e030589c2a1400380c16150a0a6840070589c29411489800f400182c4e150a001c7e030589c1c0c00380c4a270a8505223760848060b0a85072e6f0182c4e150a185c24030a85052390f380c161c630ac28007059602a141489800e3f0182c5a150a001c0653058f82a140038fc060b1f03828007
  | 7, 2, 12 => 0x1a742a144787800e030589c1e0e0a001c06670a850521e00380c161c1f0ac280070182c2a1414d1400e000900c16320a85182403550f82a1414b80c163e07030520076080c16320a85000e030583c2a1400185c060b0a95c523900380c402d0a850520070182c4e150a0a688e030587034fd14801c06460589c2a140039c406721385428297
  | 7, 2, 13 => 0x185428293587800eec0182c4e150a001c7e03058401e1500380c16150a0a50c007018802a14148e400e0b13854286013001c060b8f85428290038c0063e07050520076082c4e150a09800e030a85136390f001c060b0e09c560c003bec4a270a85052007019dc4e150a0a446e3f0583c2a1413001c06720583c2a1400380c16270a8528c007
  | 7, 2, 14 => 0x182c1e150a26800e030589c2a1493801d94031e09c2a1400382c4a270a85052237a580c16270a85000e03138542829a5001c060b0a850534900380c162724054280070585c4e150a0a400e03059f82a141c801c60270a8505275003800060f0a8503c0060182c5a630a0a400e03138542829a404dc06201d054282900382d8c150a0a68e007
  | 7, 2, 15 => 0x182c4e150a001c4e124c82d8c150a0a5e9e030589c2a1414b80ca60b12054280070182e9c150a0a400e030589ca23714801c060b0a85250390038fc060ba6854280070182c2a14478e400e037e02c4e150a001c06270a8503c006cb80c174c0a85052007019dc4e150a0a400e0305871241514801c060b0785428000fb84816150a0a472267
  | 7, 3, 0 => 0x189c2a1414d62aee03058f07c150a001ead550589c2a1414b80c16270a8525c0071289c2a1414d5000e3f0182ea6150a001c16670a850522600380c4e150a078006170000c16240a85000c030589c2a14a9001c7e6f0589c2a140fb80ca60b0a8507200705d442a1414d4000e3f0182c3a150a001c24031009c2a1414b800063e0703052006
  | 7, 3, 1 => 0x1bc163e0a850521f70900c17590a85052e035502c1e150a001c16150a26c7226003848060b139f82a147
  | 8, 0, 0 => 0xc1627908542829004000060b1f05428290004e000000182c2a291a0e400e000000c16270a974520070000eb40b1f054282900400196030589c56150a002000032982c4a270a850010000182c4a2715854280080026416270a8505226004000060b138542829ae002000030597c4e15060a4010000182c4e15ad8505200800000060b2c05428290038007e030589c2a140004e000030589c2a1414cc0010001f80eb40b1385428008
  | 8, 0, 1 => 0x182030589c2a14003800060b1383828290f00200003058944e15148d00100001d8016270a85052008000007e030583c2a14003802be030589c2a1414802000030589c2a1414d2001000058684e150a0a44c0080000024030589c56150a3800060baf09c2a1414802000033902c4e4d0a0a4010000182c4e15060a4001380000c4e150a0a43ce3004000060b1385428f3148020000b1385428291c898010000182c4e150a0a6ba008
  | 8, 0, 2 => 0xfc060b1385428260040017a0b1385428291300200003139442a1414878010000182c4e150a0a6b00080032c060b0a8505239004000060b1385428290008e0003f0182c4e150a078010000182c4a150a0a4720080000c165f138ac2a14004000060b13838282913002000030589c2a1414801ab0000182c4e150a0a6c2008004347e030589c2a14004000246f0182c4e150a0a600030058944e150a0a4010000000c16270a850c0007
  | 8, 0, 3 => 0xc162763038282900400132030597c2a1414802001620182c4e150a0a40100000048060b0a850523970000c163e0a8505226004000060b13854ba1414802000030589c56150a0002700001d6816271585428008000c0060b13854b8140040021a030589c2a0c1480200003058f82a1414878010000182cbe150a0a4008b80000c16270a850520900400000120182c4e15148d1c00030589c2a3714878010008680c163e0a85052008
  | 8, 0, 4 => 0x60b1385052ee003800060bb289c56150a002000fb0182c4e150a0a4010001800c4e150a0a43c0080000ec80b138542829004000069d1385428290f002000030597c2a14148e401000019c8162707050520080000c16270ad8c28290040007e030589d8c150a0020001201d5416270a850530001f80c16270a8500061800000060b13838b814003800060b2f89c2a291a002000300182c4e14148e00100001aa816270a92452008
  | 8, 0, 5 => 0xc16271f038282900400000031383828290f001c00000182c7c152e05000e00000fc060b13850700070004996030589c2a1414c000060b0d17c2a1414802000030589c2a291a00027000ab00c16270a850520080000c162752854ae2900400000030599c2a1414801c0003058718c150a0a4010000182c4e150a23c3c008000fc06720589c2a140040002403058944e150a0a60000305cd84e150a0a4010008c848060b1385428298
  | 8, 0, 6 => 0x60b0a850526b003800060b138ac2a140f002000000182c7c14148e000e001f80c16271f05428008000007e0313854281e0038007e03058704e150a0020000313bf42a1414878010000900c171813854282980000ce40b1f054282900400024030589c2a5c0a002000851f80c16270a850010000182c2a14148e40013800000060b0a8513639003800075a0585428291c8020003f0182c4ea50a85001000000c04a270a85052007
  | 8, 0, 7 => 0xc162752854182900400007680589c2a141480200000018f82a141487800e000182c383e0a850520080000c16270a8505200b3c00016270a85052266e80200003059944e150a0a4010000000c1627060a4700070000c162715854282600400024030589c28291c002000000189c2a371487800e000182c4e0e0a0a4001f80000000030583c2a14003000060b1f2942a1414802000030589dfa15460a4010000182c4e150a0a6cc008
  | 8, 0, 8 => 0xc16b1138542829004000060b1f05428290007e0010d0182c4e15148d0010000182c4f150a850520080000c16270a8505308004002d6030589c2a1414802196030589c2a14148002720060848060b1385428008000c00672138542829004000060bb509c2a141480200003058704e15060a4010000900c165f13854282980000c16270a8505200b4c00024031385428290f0020003f0182c4e150a0003f0001f80c16270a85134008
  | 8, 0, 9 => 0x60b13854280030b800060b0d09dfa1514802000033902c4e2b0a850010000182c2a14148e44c0080000006270a8511e1e003802c403058f82a1414802000035502c4e0e0a0a4010001802c4e150a0a44c0080000c16150a0a4721e00400272030589c2a1414802000120182c4e150a0a4270000182c4e15148d04c0080000c16270a85053540040002403ad02c4e150a0a6000030589d8c2b0a850010000182c4e15148d03c008
  | 8, 0, 10 => 0xfc060b13854280045c000060b138f856150a002000035502c7c150a0a401000000fc16270a8504c00700000062715854281e003800de030589c28291c0020000b13bf42a1414898010004c80c16c60a850520080000c1627b70542829004000060b1383828290022e0016d0182c4e150a0a4010000002c4e0e0a0a44c007005b0060b138542829004001530d0182c4e150a0020006f0182c4e152e050010001f80d540b1385428008
  | 8, 0, 11 => 0xc16271585428000fc000060b1399028290007e000000182cbe150a0a516e000000c16152e050720070000ce40b138545234004000000b1f054282913001c00991f80c16270a850010003780c4e150a0a43c008000010a030589c2a14003800060bb809c2a1414802000030589c2a14148022d0000182c4f6f0a8505200800264060b138382829004000060b13b182a291a0020000305cd87c150a0a4010000000c16270a85052237
  | 8, 0, 12 => 0x48060b138542829134002e4030589c2a14148020002a0182c4e150a0a4010001f80c16270a8507200800264060b1f0542829004000060bb889c2a1414802000030589d4a15148d0010000900c16270a850521e80000ce40b0a8505239004000240b13854282913002000030589c2a1414b8c010000182c2a14148e6ba00800000060b138a468380038000003058b02a1414801c00030589c1c14148e401000018944e150a0a400138
  | 8, 0, 13 => 0xc161c0d054282900400007740589c2a1414802000031385428290f418010000182c4e15148d0001f80000c16270a8505286004000060b138542829988020000b138542829130025f00001dcc16270a970280080000006150a0a4721e003800060b0e05428291c8020000305a942a14148e4010000000c16270a851340070000c16271f054523400400000031385452340f001c0003058704e15148d0010000182c4e158d85052008
  | 8, 0, 14 => 0x32c06270a850521e004000000305adc2a1414801c00030589c56150a001170000002c4e2b0a8504c0070000c162013854282900400006251385428290f0020000001aa87c150a0a400e000182c4e2b0aa30280080000c172613854282900400024030589d8c150a0a6001750182c4e150a0a4010000182c2a14148e4001f8000c0060b13854282911c000060b1385428296e802000035502c4e2b0a850010000182c4e510a85052008
  | 8, 0, 15 => 0x182120182c4e150a380024030589c7c150a0a60000305a744e150a0a4010000004806270a850521e700048060b0e09c2a1414c002be120182c4e150a0a6000035e82c4e15060a40100001aa816270a8a4680080000c16270a850527500400024030589d4a150a0a6000990182c4e2b0a850010003782c4e150a0a44c0080032c060b138551829004000060b138542829005da000300182c58150a0a4010000900ce40b1385428298
  | 8, 1, 0 => 0xef20b13854282900400132030589c2a291a00200003ad02c4e14148e0010000002c2a14148e44c0070000c161a138ac2a14004000065f1385428290f002000120182c4e150a0a43f0000182c4e15148d0008b8003287e030589c2a14004000000b13854523413001c0003bc02c4e150a0a40100005d444e150a0a44c0080000c1627158542839004000060b13ddc2a14148020000305dbc7c150a0a40100001aa816150a0a472008
  | 8, 1, 1 => 0x2c4a270a850522600400000031009c2a1414801c00030589cfc2b0a850010000182c4e15148d0720080000c4e150a0a43c0009c000075a1385428290f002000cb0182c34270a8a4010000026416c60a8505200700000060b13855a014003800060b0289c2a1414802000990182c2a14148e4010000000c16270a8dc5200700048060b13ce02a1414c000060b2c09c2a1414802000030589ef42b0a850010000182d3a150a0a43c008
  | 8, 1, 2 => 0xc16270a850520097c000de0b1385428290007e000000182cca270a0a400e001f80c1627078542800800000060b138542884003802ac120182c4e150a0a60017c0182c4e150a0a4010000000c16273f05428007000c0060b13854862900400024035502c4e150a0a6000030589c2ab80a0a4010006582c4e150a0a44c0080000c16150a0a47200b4c000077b0589c2a1414802000720585c4e150a0a4010000182c4e150a0a68e008
  | 8, 1, 3 => 0x7e030589c1c140038006003058f82a1414802000033b89c2a14148003f0000000d3a150a0a43c0070000ce4270a850520009c000165f13854282913002000124c80c16270a85053000180fc060b1385428008001bc060b1385428290fc001e03f0182c4e150a002000031385428290f002af0000000c16270a8511e00700048060b13854282945c00060030589c1c1414802000000902c4e150a0a44ce000182efa270a85052008
  | 8, 1, 4 => 0xc163e7e854282900400024030589c1c14148020003f0182c78270a850010000182c4e150a0a5920080002c4e150a0a44c0009c0000003058b42a1414801c00000182c7c0e0a0a400e000182c4e150a0a4017f8003f87e030589c2a1400400000030589c2a330a001c00e40189c2a1414878010001f80c16277e854280080002c4f7e0a850522600400024030589c2a14148e6000031385428290f098010000000ca60b1385428007
  | 8, 1, 5 => 0xc16580a85052000fc00000030589c2a1400261c00000182d20270a85000e006f02c4e150a0a44c0080000c4ec60a850521e00400007800589c2a1414802000121f80c16270a850010000000c161c138ac2800700214060b13854b814004000060ba889c2a14148020000b1289c2a14148003f0009c848060b13854282980000c1617138542829004000003f0182c7c150a001c00000182c4e5c0a0e000e000000c16270703052007
  | 8, 1, 6 => 0xf040b13854282900400006270a85053580f002001810182c4e150a0a4010000589c2a141489aa00080000ce40b13854282909c00232030589c2a14148020000b1385428290f098010000189c7c150a0a43c0080000c38270a850521e00400006bd05a202a1414802000000182c4e0f0a85000e000189d4a150a0a43c0080000eaa0b138542829004000060b0a850523943002000120182c7c150a0a401000019c84e150a0a43c008
  | 8, 1, 7 => 0x1bc06201385428290040000003058f04e150a001c00033902cce150a0a4010003780c163e0a85052008001c4060b138542829004000162763054282913002000030589c2a141487c27000019dc16270a85052008000c0060b0a850523900400016270a8505330130020003f3780c16270a850010000182e30270a850520080000c16270a850c0000fc000060b138542829002920006f0182c4e0e0a0a4010000189c2a1414878001f8
  | 8, 1, 8 => 0x60b0a8505286003800060b1289c1c1414802000031385428290f001170000000ce4270a850521370002c4e3e0a850522600400000270a850521e13001c00000182c4e150a26c00e000589d4a150a0a44c008000007e03058542839003800060b7e85428291c802000035509c2a1414878010003902c4e150a0a44c0080060c060b138542829004000006f0589c2a141487dc00000182c1c14148e400e0001af416270aa8052008
  | 8, 1, 9 => 0x1bc060b16854282900400000121f80c16270a851c00120182c4efd0a850530000000cee270a850520070000c16270a8505200abc000060b128f82a1414802000000900c16270705052e000189c2a14148e43c00800000161713854282900380006de0589c2a14148020000b138542829130003f0001f80c162513854280080004860030589c2a1414c000de030589cc61414802000990189c2a1414878010000900c16150a0a472008
  | 8, 1, 10 => 0xb13854282913001170000182cbe3e0a85052008001bc060b0a8505239004001c8030589c2a141480200030018944e150a0a4010001f80c165f1385428008002a816270a850522600400000120182c7c150a0a5c0003c202c4e150a0a4010000000c169d0a85052007
  | 9, 0, 0 => 0x1800c16270a8505200801af416270a850520080182c4e150a0a4720084c80c16270a850520080182c4e150a0a4008b80002c4e150a0a44c00701aa816270a850520080182c4e150a0a4001f80182c4e3e0a850520080000c4e150a0a43c0070182c38270a850520080182c4ea50a850520080000c16270a0a470007019c816270a850520080000c16270a970280070182c4ec60a85052008
  | 9, 0, 1 => 0x182c4e150a0a44c0080182c4e150a0a43c0080182c4e150a0a4001380182cbe270a8505200800048060b13854282976580c16270a850520080182c4a270a850520080000c16150a0a4720073780c16270a850520080900c16270a850520080000c163e0a85052007000fc060b13854280070182c4efd0a850520080000c16270705052007
  | 10, 0, 0 => 0xc16270a85052007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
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
  | 0, 0 => 0xfc000000003ff37e000cccc00001f87fff801f9fbcfc000000003f000000000fffff8000000000007e00000007ffef30000000000ffffffffffc00000780000000001f80000001ffffcc007e7e0003f003f3f000fffdf9fffffffffe0000000000000000
  | 0, 1 => 0x199980000000ffff0033330000000000007e000000001fe03f0007fe600000003ff3000ffcc00000000000007e00000007878f3ffe0000000ffff0000003fffff800fffde1e01f87ffe799fffbcc3f800000fc0ffc00000f000006000000000007e00000007e7ef3
  | 0, 2 => 0xffff000000000000000cccc00000006666001999800007f80ff03f003fc03f0ff01f8003c3c787807e1e1e1e67878f3ffe0000000000000000000000000000000007fffffffffffffffc007fe6ff03f003fffff0ffcdf8003f3f787807e1ffffe67e7ef3
  | 0, 3 => 0xfffffff80007fffffe00000000000000000000000000cccc01e03fffff81f801fffff87ffffc0000000000fc000000003fff7e780ffffe1e01f87ffff99ffffcfff81810f0ff03c000033030218003f3f78780001ffffe07e66f0
  | 0, 4 => 0xf01fffc0000000ffff003fff807fffffffff80000000001fffffc0000000003fffc00000000000000333300000001999800666600ffe00000000000000000000000000ffcdfe07e007ffffe1fffff0007e7ef0f00fc3ffffccffffe7ffc0000001fffe000000000000
  | 0, 5 => 0x1f9f80000000ffff003fff80000f0f1e1e01f87878798000003c07fff00000003fffc00000001e0000000000001fffe007fff000f1ff9bff2ff8cffccfebff37f7fffffffffffffffffffffffffc3c6666cccb8e3333332acccd95ffc000807e07fe000607800103
  | 0, 6 => 0x1fffffff03f0fffffffc3c79800c0c000001f87878001e1e3cffffffffffc0003ffffffffffffffc3c38787f81e1e1e1987870c001f9f80000000fcfc003f3f00000cccc00000007fff801fffc00007fffff03f003fffff0ffcdf9ffc0000001ffffffffffffffff
  | 0, 7 => 0xf1999b332fffffffffff33365780000000000000000001fffc003f80000f0ff03c0000330000181e00000001fffe0000006666cafff999b33200000000000000007800000000000000000000000003f8000fffffffc0003ff0001ffffc03f807e07fe01fe07807f03
  | 0, 8 => 0xffe0000000ffff0000000cccff878cccd9997fffe666655999b2bff9999fffffffc0003ff3333fe003c3c787807e1e1e1e66060c2000000000003f0f0f0f33c3c79fff00000007fff8000001999b283f8000fffc0003fffc000001fe003fc00001f801fe00007f80fc
  | 0, 9 => 0xfc00ff00fc3fc07e000fcfc00000007fff801f9f800007f80ff03f000000000ff01f81e00000001ff180000007fe6feffe00000000000ffffffc00000000cccd99900007ffffff99980000787800000fc3c3c000f0f1e61e00000001fff80000007ffeff
  | 0, 10 => 0x1e1e3c3c0000f000f03c0078000f001e007e007800781fe03f3ff801900fc0ffc00000f003206003fff80000001fffe006666000f1999b332ffffcccccab33365000fffdfe07e007ffe7e1fffbf0007ffffffff003ffffffff01f8003ffffffe0001ffffffe66600
  | 0, 11 => 0xffffffffff0000ffff003fff807ff00021e1fe078001866000430007878f0f00fc3c3c3ccf0f1e61e3f3f7e7dc7f9f9f9f77e7efb001ff980000000ffff003ff3007fffffffffffffffffffe00000000666600000003fffc00cccc01e03fff80000001fffe007fff00
  | 0, 12 => 0xf01fffc00000000000003fff80000f0f1e1e01f80000001e1e3cc007f80ff03f003fffff0ff01f8003fc07f81f801fe01f87f80fc001fe03fc0fc00ff00fc0000007ff000000000007fffffffffffc3c6666ccc800000000000000001e33336665c7199999956666ca
  | 0, 13 => 0xffffffffffffffffffffc000007ff00000007fff800000000000000666600000003333000fffe001e33336665fffe0000006666ca0fffffffffffffffffffc0007f80000000007e0000000000000003c00000003fffc000000ffcdfc003ffffffffffe000000000000
  | 0, 14 => 0xffe0000000ffff0000003fffff800fffffff80007fffffffffffffffffffffc0003fffffffffffe003ffffffffffffffffffffffff01fffc000ffff0000ffc0007fffffffffffffff8000001fffffc007fffffffffffffffffffffffffc0000001f81e00000007870c
  | 0, 15 => 0xf000003fff00000000ffffff80078fffdfff7ffe7ffe7fdfffbfc00000000000000000000ffffffffccccfffffffe0001ff8000ffffffffffff0000ffff00333300000cc019807e007f807e1fe03f000000000000000000000fffe001e3fff7ffc0000000000000000
  | 1, 0 => 0xf1f9fbf3ee3fcfcfcfbbf3f7d87f00000007fff80000000003fc3c7e7efcfbfffffffffffcfdf7e1c00c801a00e60066028019010f00000000ffff0000003fff7f800fffffffffff8000001fffffc00666600000003fffc00cccc0000333300000001fffe007fff00
  | 1, 1 => 0xf1fffffffe38cfffffff33365078ffcdff900000000000000000007f80ff000003c003c0f001e1fffffffffe07e1e1e1e67878f3f01fffc00000000000000000007ffcccc0007fffffff801fffffc3c7ffffffffe33ffffffffcdfde03fc000000001fe00007fff00
  | 1, 2 => 0x3f00000003c3c79fff00000007e0787878661e1c303c6666cccbffffff33facccd94003ffff87807e1ffffe67878f30000000000ffffffffffc00000000f0f1e1e01f87ffff99e1e3cc3c00000003fffc000000fffffe1e33336665c719ffff956666ca
  | 1, 3 => 0xf1fffbffefc00ff00fc3fc07e078f0f1e1e7ffff878799f9fbefc07ffffffc0003fffffffffe00003c3c787807e1e1e1e67fffff0ff999bfffffffccccfff3337ff873332666800000000006664d7c07fff0003fffffffffffffe001e3f3f7e7c0000000000000000
  | 1, 4 => 0x1ffffffffc00ff00fc3fc07e7fffffffff80000000000000003fffffffffff003fc03f0ff01f8003fc07f800000000000000000f01fe03fc0fc00ff00fc3ffffe000000000001f80000001e1e3cfc399993337fffffffffffffffe003c00780007e1e001e07878f3
  | 1, 5 => 0xf1f9fbf3e03f0f0f0f33c3c79f80fffffff80007fff801fffc03c381810304700c0c0c11030209ffc03f807e07fe01fe078000000f1ffff332e38cffffcab333657fffffe0007fffffff801fffffc3c7fe6ffcbffffffffffffcdfc1e3c3c7879fff9e1e1e67ffeff
  | 1, 6 => 0xf01e1e00000000f0f0003fff8007fcccdffff1c66666655999b2bffff80ff0000000000000000001e33336665c719ffff956666caf0e006400d0000000000000000787000200080018001802000403fffffffffffffc000000000001e03fff807e0001fffe07ffff00
  | 1, 7 => 0xf1fffffffe3fcffffffff3f7d878cccd99900000000000000003ffff80ff03fffffc03f0fffffe0000000001fffffffe00000000f01f9f80000000fcfc003fff80000ff01fe07e007f807e1980323c3fffffffc0003ffffff33326be03ffff87807e1e1e1e67878f3
  | 1, 8 => 0xf1ff9bff2ffffffffffffffff800000000000007fff800000003ff807f00fc0ffc00000000fe07ffc0000001f8000000007ffffcffe1e003c0fc0f0f000c03c386078ffcdff97fc67fffff5ff9bf83c6666cccbfffffffffffffffe1e33336665ffffffffffe666ca
  | 1, 9 => 0xf1999b332ffffccccfff33365078fcfdf9f7fffffffffe0000003c7fe6ffcb8e3333332acccd941ff3336665ffff9999956666ff001e1e3c3cfffffffffffc3c79fffcccd9997fffffffffffffffc0000000003fffc0003ff0001ffffc3c38787f8001e001807800c
  | 1, 10 => 0xf01fffffff0000ffff003fff80078cccd9997e007f807e1980323c07ffff0f000000000000000001e33336665ffff9999957e7efb0fe0003fc0ffff0000fc00007f878ffcdff900000000000000000007878f0f00fc3fffffff0f1e61e00000001c7f80000007e7efb
  | 1, 11 => 0xf1999b332ffffffffcab333657fffffffffffff8000001ffffffff800000000000000000fffffe1e33336665ffff9999ffe666ffffe01fc03f03ff00ff03c03f81f80fffe00000000000001fffc003c7ffffffc0000000000000001fffffffffe00000000007fffff
  | 1, 12 => 0xf0e6664ccd1c733333354ccc9a80000000007e007fff801fe03f0007ffffffc0003ffffff000000003fffffffffffffffff80000000000000000000ffffffc0000007fcccdfff800000000000000003c7fe6ffcbfe33ff33faffcdfc003c3ff87e07e1e1ffe7f878f3
  | 1, 13 => 0xf01ffffc3c0000ffff003fff807ff000000001ff800000001fc0c3f8000fffffffc0003ff0001fe1e33336665ffffffffffffffff0f1999b332ff8cffccfeb33365078000000071c60000001999b283c7ffefff80000000000000000003ffffffe07e1e1e1e67878f3
  | 1, 14 => 0xf19998000ffffffff00333365787030206080000000000060413ff80000003fffc000000fffffe003c3c787807e1fffffff878f3ffe000000003f00000003c3c79800fcfc0007fffffffffff9f803ff80000003fffc000000ff01f9fe3fffe665ffffffffffffffca
  | 1, 15 => 0xf1999b332e3fcfffffbb333657ffffffffffffffffffff999b28007ff8fff3ffc3ffc3fcfff1fe1e33336665ffff9999957fffffffe0000000ffffffffffc00000078ccff99ff1c6667fe5f999b2bc000000003ffc0000000ffffffffc3c38001f81e1e1e0007870c
  | 2, 0 => 0xffe0000000ffff0000003fff80000fffe00000007fff8000000003c7e7efcfbfffff3f3eefcfdf6003c3c787807e00000007878f3001fe03fc0fc00fffffc3ffffe00000000007e000000001fe03f000000000000fc3ffffcc000000003ffffffe0001ffffff800000
  | 2, 1 => 0x1e1e3c3c03f0fffff33c3c79878cccdffff1c666667ff999b28007f80ff03ffffffffffff01f81e33336665c719ffffffe666ca001e1e3fff03f0f0f0fffc3c79800ff01fe07e007f807e1fe03f03c000000000000000000000000000000000000000000007fffff
  | 2, 2 => 0xf1ffffffffffffffffff33365780fffe00000000000000000003ff800000000000000000fffe01e00000000000000000007fff000f1999b3320000ffff00333300078ffcdff900000000001ff9bfbff87870f0ff03c0000330f0e19e1c000000000e6000000001901
  | 2, 3 => 0xf01fffc0000000ffffffffff80787f3f3e7e81f87878799e7e7dc007f80ff03f03ffc3ff3ff0ff81ff333667fc7ff999997e666cb0000000000fc00ff00fc000000787fffe66680007fff801fffcd7ff80000003fffffffffffffffe0000000001fffe0000007fffff
  | 2, 4 => 0xf1fffffffe38ccccccab3336500000000007e007ffffe0000003c0000000000000000000fffe000000000001f801fe01f87f80fc001ffffffffc00ff00fc3fc07e7ff00000007fff8000001fffffc00000000000003fffc00000000003333606007e1ffffe66666c2
  | 2, 5 => 0xffffffffff0000000000000000078cccd99971c67ffffff999b28007f80ff03f003ffffffff01f81e00000001fffffffffffe7efbf0e6664ccd0000000000000000078c0c18187ffff878799999b280000000003fffffc03f00000001fc0000001fffe0000006666ff
  | 2, 6 => 0xf01fffc0000000ffffffffff80780f0f1e1e01f87878799ffffcc3c6666cccb8e33ffff2affff94003ffc7ff9f801fe01f87f80fcf0e000000000000000000ccc9a87800019997fff80007fe000328000000fffc00000003ff000001fffffffffe00000000007fffff
  | 2, 7 => 0x1fffc0000000ffff00333300078ffffffff1c66666655999b283c6666cccb8e3333332acccd95e1cccc999a000066666a9999350f1999b332ff8fcfcfcef3f3e7780fffe00000007fff801ffffffc07fff0003fffffffffffffffe00000000000001fffe007fff00
  | 2, 8 => 0xfe0003fff000000000000007f878cccd99971c66666655fffffc3f80000003fffc0003ff0001ffffffff800000000000000000000000000000fc000000003fc07e07f0001fffffff80000000003fc007f80ff000003c003c0ff01f81e3fffffffffffffffffffffff
  | 2, 9 => 0xfffffffffffffffff80fffe00000007fff801fffc03c0666600000003fffc00fffe01e00000000000000000007fff000f1fffbffeffffffffffffff7f800fffffff80007fffffe0000003f8000fffffffc0003ff00000000000000000001ffffff800000
  | 2, 10 => 0x1fffffff000000000000000000000000007fffffffffffffffc0000000003ffffffffff000000003ffffffe0000000000000000f01fffc0000000ffff0033330007fcccdffff1c66666655999bfffffffffffc0003fffc00ffffffe03fff800000000000007fff00
  | 2, 11 => 0x1e1e3c3cfffffffffffffffff80ffffffe7ff87fffff9fffffc0000000003fffc0003ff0000000003c3878600001e1e19800000ffffffffff03f0f0f0f33fffffffff0f1e1e7ffff878799ffffffc0000000000003fffc00fffe01fffffffffe0001ffffff800000
  | 2, 12 => 0xfffe1e3c3c0000000000000000000000000001ff807f81e01fc0ffc7fffffcbfe33fffffafffffc003c3c7879ffffe1e1e67878f3fffe1e3c3c03f0f0f0f33c3c79f8000000007fffffffffffffc03ff807f00fc000000000000fe07fffffff879ffffffffe67fffff
  | 2, 13 => 0xffffffffff00000000003fff807fffffffff80007fff800000003ffffffffffffffffffffff01f9ffffffffffffffffffffffff00f01fffffc0fffffffffffffffe78000000007fff8000001fffc003f8000fffc0000000000000001ffc0000001fffffffe007fffff
  | 2, 14 => 0xfffffffffffff0fff0ff3ffc7fffffffe00000000000000000003c07fff0003ffffffffff000001fffffc7ff9ffffffe1fe7fffffffff9fbf3efffffcfcfbbfffffffff0f1e1e7ffffffffffffffffffffff00000003fffc00fffe000000000001fffe0000007878f3
  | 2, 15 => 0x7ffffffffffe007f807e1fffffffffffffffc0fc3ffffccffffe7ffffff8001ffffffffffffffffffffffc000ffff0000003fffffffffffffffffc67fe67f5ff9bfbffffffffffffffc3c3ccfffffe0000000001ffffe1e1e6000000
  | 3, 0 => 0x1fffffffffffffffffe007fffff001ffe3ffcfffffffffffffc7f80000000007fffffff800000003ffffffffffffffffffffffffffe03fff8001fffffffe007fff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd64aa89540fdb55555503ff7fe5a9fefea0a37faffffa81fbffcfd92aaa5503f6d5555540fffff8ea55552828dfe8aaa8a07ffef38895556aabffffffffffd555a87a95554a0a37faaaaaa81ffffcdd97efe5503f6d3f7f140fffdf9ffffffffff249555555fd554af
  | 0, 1 => 0x941dddc0004925ffff003777802125500aa07e482a80281fe03f1507fe600012413ff3000ffcc0042541428284fe0a0a0a07878f3ffeaaa9554ffff5555503fffffba9fffde1e37fa7ffe799fffbcc26800000fc092800000f0000076a55152828dfeaaaaaa07efff3
  | 0, 2 => 0x8895556aabffffffffffd555a84a0eeee0002492ffff801bbbc01097f80ff03f243fc03f0ff01f8427c3c78784fe1e1e1e67878f3ffeaaa9554924a0000002aaa57800000000036daaaaaa80aaad43597ff7ff03f6d7fffff0ffdff96a7fbff878dfebffffe67efff3
  | 0, 3 => 0x8895556aab924aaaaaafc00000000aaab5558000555557e00000250222200012495555400ddde01ecbfffff81fb6bfffff87ffffc764aaa9540fdb45554503fff7e7a9ffffe1e37fafffff99ffffcd2b00800f0e40280000330200196a7fbff878dfebffffe67efff3
  | 0, 4 => 0xf41fffc0004925ffff003fff803bb5554aaa000000000015552be2200000003fffd5555405556a12833330000924bbbba006eef00ffffffffff924aaaaaafeaaa57ab2ffcdfe07edaffeefe1ffbff0d4fe7ef0f1bfd7f7f7ccfdffe7ffd5552aa9fffeaaaaa07fffff
  | 0, 5 => 0x341f9f80004925fdfd003f7f80109f0f1e1e13f87878799e1e3cfd07fff00012497fffc00fffe01e83fff8000924bfffe007fff005f5ff9bff2ff9cffccfebff37f3bb5554aaa36daaaaaa81fffffc7c6666cccb8e3333332acccd95134000807e0496000607800103
  | 0, 6 => 0x213f5f7ebf27f0fafafffc3c79909f0f0a0a13f87878281e1e3cdddaaaa55500000000000aaa95fbd83c38787b01e1e1e1987870c341f9f80004124fcfc003f3f000a0cccc0002492eeee801bbbc01597ff7ff03f653ffbbf0ffcdf9ffffffffffffffffffffffffff
  | 0, 7 => 0x9f9dddfbbbfffffffffff777ed7a055540002492aaaa801fffc002b00000f0e40280000330000193f11112221fffeaaaaa06eefdaffffffffff924aaaaaafeaaa57fa055540002492aaaa801fffc002f8000fffedb680003ff0001ff7b403f807e06de01fe07807f03
  | 0, 8 => 0x6be2221554b6da00005008887fcfceeefdddfffffffffffbbbf69af8888fffedb680003ff2221fe427c3c78784fe1e1e1e67878f3213e1e3c3c27f0f0f0f33c3c79fff5554aaa7fffaaaaa81fffffe0dd55555512497fffc0055575e84bfc02a81f921fe00a07f80fc
  | 0, 9 => 0x425fe03fc0fc90ff00fc3fc07e5a0fefe0002492ffff801fbfc01097f80ff03f243fc03f0ff01f8be95512aa1ff38aa88a07fe6feffeaaa9554924a0000002aaa57ca0eeef555a492ffffd7fbbbc0084f87850509fc3c3c140f0f1e6fed5552aa9fff8aaa8a07ffeff
  | 0, 10 => 0x213e1e3c3c26d0f0a0f33c2879a12f501ea07e487a80781fe03f0a6800800fc092800000f002007283bbb8000924bfffe006eef009f9999b332ffffdddddab777ed3b2fffdfe07eda7ffe7e1fffbf1097fd5ffaff243feabffff01f9283bbbd556924bffff5feeef00
  | 0, 11 => 0xffffffffffdb6fffffafffffd7c5600021e1c8058001866000432a6fd7dfafedfebebebfff0f1e67e7f3f7e7dcff9f9f9f77e7efbd41ffdc0004925ffff003ff7803bb5554aaa36daaaaaa81fffffe727777aaaf6dbffffebfddde01f93fffd557b6dfffff5fffff00
  | 0, 12 => 0xf41fffc0004925ffff003fff80109f0f1e1e13f87878799e1e3cf097fd5ff03f6d7fffff0ff57f995bfeaffd7fdb5ff55ffff80fc425fe03fc0fc90ff00fc3fc07e3bbfffffff8000555557f5552be7e7777eeee492aaaaabf8889153f3bbbf777e79ddddddfe666ca
  | 0, 13 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffc50666600012497777400ddde013f3bbbf777ffffffffffeeefda0bf5557fffb6daaaaaffc0007fa125500aa07e482a80281fe03f37f2aa25543fffd555540ffdffd1100000001fffeaaaaa02aab50
  | 0, 14 => 0xffffffffffffffffffffffffff800aaab5558000555557e000001ddfffffffc0002aaaabfaaa95e0000000000db6aaaaaa02aab50f41fffc0002490aaaa502aaa287fffffffffffffffffffffffffc005555aaadb6d7ffffff5556a1bd81410281b01e0a0a0007870c
  | 0, 15 => 0xf40aaaaaab49255555afffff803fbfffdfff7ffe7ffe7fdfffbfe225555aaae492aaaaabf000001d7ccccffff6db44445ff9110ffffffffffffdb6fffffafffffd7a12ff01fe07e487f807e1fe03f050222200012495555400ddde01ffffffffff249555555fd554af
  | 1, 0 => 0xbfbfdfffbff7fefefeffff3f7d85f0000aaa5b6d00002800003fefeff7ffefffffffffffffdfff741400c801a00c6006602801901ffeaaa9554ffff5555503fffff800aaab555b6daffffffeaaad4050666600012497777400ddde01283bbb8000924bfffe006eef00
  | 1, 1 => 0x1f1dddfbbbe38ceeeeeff333652faffcdff9490455445755512b9097f80ff02d243e803f0fa01f9ffffffffff6ff5f5f5fffd7cfff41fffc0000000aaaa002aaa007fffffeaaa7fffffffa81fffffd7d7ff7ffeffe73ffbbffffcdfde83fd50000924bfeaa007fff00
  | 1, 2 => 0x213e1e3c3c27f0f0f0f33c3c79ef60f0e1e1ec0787878661e1c327e7766eecbffffff77fadddfb4427ebef8784fe1f5f5e67878f38895556aabffffffffffd555a8509fafbe1e37fafffff99ebefcc7c22224443bef5555540dddfb53e3bbbe665d75bffff956eefca
  | 1, 3 => 0x7f7fffbffefed8ffa8ffbfea7fdfdf4f5e9e7ffffafaf99fbffefd07fffaaad2497fffebffffe00427c3c78784fe1e1e1e67878f31ff999bffff7deccccfff3337fb03111022200000000000444097f27fffaaaffffffffffffffea07e7f3f7e7d04915151575454ab
  | 1, 4 => 0x425ff57febfc90ffaaffffc07e7fffffffffc925555557f5552bffffffffffffb6bfeabffffa9ff95bfeaffd7249555555fd500acf65feabfc0fdb5ff55fc3ffffe54d5050a0a5bfd2828281e1e3cd8188881111b6d55555407776ea427c1478284fe1e0a1e07878f3
  | 1, 5 => 0xbfbfdfffbfb7fafafafffe3e7dfa0ffff555a492ffffd7ffffc030301810304600c0c0c110302097b403f807e06de01fe07807f031f1dddf332e38ceeeecab333657fffffeaaa7fffffffa81ffffff7f7ff7ffefffffffffffffdffcfefd7d7af9fff9ebe9e67ffeff
  | 1, 6 => 0xf41ebe80004925f5f5003fff800ffcccdffff9e7666677f999bbffffffffffe492aaaaabfaaa95f3f3bbbf777f7dfffffdfeeefcaa0a006400d0042002201400800c04000200080018001802000403ffffffffffffffffffffffffffe83fff8056924bfffe07ffff00
  | 1, 7 => 0x3f3fdfffbfe7fcfefeffff3f7dcfccccd9994925444445511122bffffaaff53fffffd57f0ffffff112aaad557ffffffffffaaab50f41fbf80004925fdfd003fff80212ff01fe07e487f807e1fe03f181ddddbbbc0002aaaabf22204bea7ffff8784fe1f5f5e67d7cf3
  | 1, 8 => 0x5f5ff9bff2ffbdffddfebff7ff400aaaa0002492ffff800aaac02f6807f00fc0dbc03fc0f00fe07ffd5552aa9fffeaaaaa07fffffdec1e083c0d80f0f050c03c3866faffefff97fdeffffff5ffbff87c6666cccbbef777776adddfb43e33336665df7bbbbbb56eefda
  | 1, 9 => 0x1f9999bbbbf7deccccfff3336d5fdfefffdfffffffffffffbffef7f7ff7ffefcf3bbbbbbfeecddc3ff3336eedefbd9999b56666ffa9bf5f7ebffffffffffffd7df9ffffffffffffffffffffffffffc000000000092400001400000a1bd83c38787b0141e141987840c
  | 1, 10 => 0xf41fffc0004925ffff003fff804fceeefdddff6d7fd57ffbb136bd4fffff0f00902aaaa8caaa9477f77376e6dffffbbbbb57efffb0be0003fd4b6da0000fc00007fefeffefffdc925555557f5512b884f878f0f09fc3c3c3ccf0f1e67e55152a29cff8a8a8a07e7efb
  | 1, 11 => 0x9f9dddf332ffffffffdab777ed7ff5554aaa7fffaaaaa81fffffdddaaaa55500000000000aaa95e3e33336665cf399999b56666da35200a80140125005500003f81fa055540002492aaaa801fffc007c7777eeee0822aaaabf888914eed5552aa800000000005554af
  | 1, 12 => 0x60622204440c311111100ccc9ae12ffaaaa07edaffffa81feaff000000000000000000000000001112aaad557ffffffffffaaab500015556aab0000aaaaafc000000ffcccdfffc925444457f1112bf7f7ff7ffefff7bffbbffffcdfc427c3ef87e4fe1e1f5e7f878f3
  | 1, 13 => 0xfdbffffebfdb6fffffafffffd1ded005400a01b7802a80001fc0c0d8000555092400001400001ff3f3bbbf777ffffffffffeeefda9f9dddfbbbffdeffeefff7736d4fc444488879e72222201999b29fdfffefffa4922aaa2beaaa95e427ebefd7e4fe1f5f5fff878f3
  | 1, 14 => 0x9f9dddd110ffffffff503777ed202010002000000000000040011ddaaaa5551b6d5555540fffffe427ebefd7e4fe1f5f5fff878f3ffeaaa9554b7fa5050503ebe7fde4feff555ffffffffffffbfd43ffaaaa5553fffd555540ffffffff3ffff777ffffffffffffffda
  | 1, 15 => 0x9f1dddfb3aeffdfffffbb777ed7fffffffffffffffffffffffffd8dfff8fff3ffc3ffc3fcfff1fe3e33336665df7bbbbbb56eefdaffffffffffffffffffffffffff8f8ccef99df1c6667765f999b2bddaaaa5553ffd5555540ffffffbd83c38281b01e1e1e0007870c
  | 2, 0 => 0xffeaaa9554ffff5555503fffff800aaaa00000005555000000002fefe7efcfbfffff7f7eefdfff642541428284fe0a0a0a07878f3425fe03fc0fdb5ff55fc3fd5fe656ffabff5ff6d7fd57fffe03f2225555aaafffffffffff5556a1112aaad557249555555f800000
  | 2, 1 => 0xa9bf5f7ebffffffffffffd7df98f8cccddddf1c6666677f999b2b2b7fd5ffafffffffffffff57f83e33336665c7199999956666ca213e1e3ebf27f0f0f0fffc3c79e56ff01fe07f6d7f807e1fe03f27e22224442492800000088891400000000000000000000000000
  | 2, 2 => 0x9f9dddfbbbfffffffffff777ed7e4ffff555c925555557f555003ffaaaa55536dbd555400ffff5ff93fffd557b6dfffff5fffff009f9dddfbbbdb6fffffaff777c52ba5544aa8000000000015512b97b02820f0e40280000330a0819414004000800c6002200001901
  | 2, 3 => 0xf41fffeaab4925ffffafffff8030bf1f1e3e13f87878799e5e3dd097f80ff03f257fc17f0ff07f83f7333667fc79d999997e666cb8895556aabfedaffaaffd540287a3fffe2222492ffff801fffc97ffaaaa5553fffd555540fffffe0000000000db6aaaaaa02aab50
  | 2, 4 => 0x1f1dddfbbbe38ceeeeeff33365400aaab5407edafffffe0aaad43d07fff00012497fffc00fffe008495402a81f920aa00a07f80fc425fe03fc0fc90ff00fc3fc07e7ff5554aaa7fffaaaaa81fffffe225555aaaf6dbffffebf5556012a3bbbf070dfebffffe66eefd2
  | 2, 5 => 0x776aaa955400000000002aaa578f8eeefdddf1c6777777f999b29097fd5ffaff243feabffff01f97f7fbfff7ffffffffffffefffb60622204440000000000088812cfce4e5c9c7ffffafaf99bbbf6a225555aaafffffffffff5556a03fd1112aa9efbc8888a06666ff
  | 2, 6 => 0xf41fffc0004925ffff003fff807a9f5f5e1e37fafafaf99ffffcc7c6666cccbaeb777772adddf95d7fffefffffdb5ff55ffffd0ff6062220444000000000008881285c0001ddddb6d00007fe000368000000aaac00000002bf000001ffffffffff249555555fd554af
  | 2, 7 => 0x141dddc0004104eeee003333000f8cccd99971c66666655999b2a7e6666cccbcf3b33332acccd94c0cccc999a000044444a9110251f1999b332eb8dcdcdcab373e57a0fffe0002492ffff801fffc03d07fff0001b6d7fffd40fffea00000000000924aaaaa002aab00
  | 2, 8 => 0x36000155400000000000000578f8cccd99971c66666655999b282f8000fffedb680003ff0001ffffffffffff249555555fd554afc24aa01540fdb55555503fd5fe05f0001fffdb6d00007fe0003fd097a80f5009243c003c0fa01f83e3bbbf777df7bffffffeeefda
  | 2, 9 => 0x6db55555501555a87e4fffe0006db7ffff801fffc03d07fff00012497fffc00fffe01f915550001b6deaaaa007fff00ffffffffffffffffffffffffff800aaab5558000555557e0000002f8000fffedb680003ff0001fe00000000000000000000000000
  | 2, 10 => 0x15556aab0000aaaaafc00000444aaab555ffffffffffeaaad400000000001b6d55555405556a000000000000000000000000000f41fffc0004925ffff003fff800fbcccdbbb71c66666655999bbfddffff55512497fffc00ffff5ee8155500000000000000555400
  | 2, 11 => 0x213e1e3c3c6ff5f5f5f33d7df9fbbffffffe7ffaffffff9fffffc220000aaaedb680003ff0000a000028285060000141419800000777ebebd7c27f0f0f0f33ebe7fffff5f5ebe7ffffafaf99ffffffd02aaa00012495555400fffe01ffffffffff249555555fd554af
  | 2, 12 => 0xfffebebd7c924aa0a0a32aaa5780000000000092802a80000ac03fd7fffffcbfef7fffffafffffd537c3c7879ffffebebe67afbf3fffebebd7cb7faf0f0f33ebe7ffe4ffff555ffffffffffffffd40d4802a0050000000000000a807fffffffaf9ffffffffe67fffff
  | 2, 13 => 0xffffffffffdb6fffffafffffd7ffffffffffedb7ffffd7ffffebffffffffffffffffffffffffffffffffffffffffffffffffffffffedfffffebfffffffffffffffe7e455540007fffaaaaa81fffd402f8000fffe49280002bf00015fffffffaaa9fffffffea07fffff
  | 2, 14 => 0xfffffffffffffafffafffffe7fffffffeaaa492555550015552bff27fffaaaffffffffffffffea1fffffd7ff9ffffffebfe7fffffffffbfbf7efffffdfdfbbffffffffffffffffffffffffffffffffffffff55536dbffffc00ffff5f5354142829fffeaaaaa07afbf3
  | 2, 15 => 0x8880000000924a0000000000003bbff55fea7e487f807e1ff53ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd554ffffffff503fffffffffffffffffef7ff77ffffdbffffffffffffffffffffffffffff1128285051ffffebebe62aab50
  | 3, 0 => 0x1ffffffffffffffffffffffffffebffff7ffffffffffffffffdffc44aaaa0007fffffffa80aaad43fffffffffffffffffffffffffff93fff8001fffffffea07fff50
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 389 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 389 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 389 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 389 then wireAt i else 0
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
  | 6 => 131
  | 7 => 746
  | 8 => 478
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x1898c842
  | 6, 0 => 0x5d08d1955b58b23556f0ba8456500f76563b4f6555e6ca50551b04c45258a68f4fc08e324d9adf06473dd5be46d9b8fa42d40d4a42760d6341f8eb4d41ca0d233d2ad4bf3d1483b33bfe04363adbbb8a3976dec539299cc4380b6bdb37e13b5d37df90b13612277535c244b2353f287233901208335f540c322fb6c42fb0e2a72f40cafe2e8a85c52cce47af2ac8d84c275d5662232f8d6f22630d9621378f7020cf87b720c048191dd839741d85e7b61c8b9ca21c6843bb1b25702110dd6d6e108acb890f7adde20dffe04f0cbffcd50c9a5cf30b6be2ea0931f16708d392b40528fa0b04bec3ef04426fbe039e794e01e21a6a01c3407e0061137b00105a0d
  | 6, 1 => 0xf12b7a0df05f9828ef986d88ef28ef7eed381834ebfa8e0ceb725283e96c044be8dffbfae60d6ff8e38292ace38078dce34217c4dbb7a62eda4cc548d4388bead16d3070c8e8dc92c86872e6be787421b9f8ae9fb798594bb4b3c42eb2645329b2536edaac271ed5a6b0b11ca5187692a46f6906a13dc0a3a01d76029e9868df9e6321b79e501335996dfc1797ec637e95c8a7cb918796dd908f69028f00fe1c8c9852738b3e888a8a57dae88952913888b447278798f6288619a6fa849614468179bb437df1358a7dd646447cdd94a7799b9cfb71b7a37870f040026f3c30416cee43cb6bae78226897a53564fa5893614f9573610721405f9b5b945dc6a348
  | 6, 2 => 0xfc8ff7dbf74b0d6af3a51567
  | 7, 0 => 0xf944e600f2360c70e6ee7500ddfc2d80d1c85c60ce84b330c51f0e90c33e2950bb538790b802fe30a91bd830a606dbb0a5779500a448bfe0a16b86a0975d7d2091053d108ff991c08ff05a50894db8b0877c898085d631f0854b334076ca8b5072df15d06f497cd06b831c806a588730693111506702c4b06287a76060dadcc05cb050505b5f86d05936841057d9fd904f27c6e04c274a204bc7839049c212e049854cd0488472a046b9328044f8bc2039d8bc8038237f1036ac188034829b80313303702f1115b02af72fa0285c8da027d3c05023d17c10230888001dfd2d501c8edaf01c0a2e7019d61e4016eee0900e3454100ddacaa00a4a32e005c8f53
  | 7, 1 => 0x1e42d59d1e26eaf61caf01861cadccc41c2ddfdb1c1b4f211bf5e1041bd8fca61b8667f21b6db82a1b5e1ca21b4ae3291ae869901ad32a771abab8251a6f1cbb1a42a17d19f6988819a3b79719796659196f8b13195744361931313f190d62d618fa936917f82e6017e62cd3178e88c916fe21c316f9ee2416e500d9166030cc165ad6cc163044fe1609011a15fa42c915e7beba152e337514a271321455064213fbf5b413db80c413a69426137d159a13525e141320e2ab130fd46b1305d1781302902812f79db512468c3812373fbc12344f22122b43041217d218120d0f3e11cfb3ee11ae482d11427efe10f36abf10b7f35f10a1038e1090d49310711859
  | 7, 2 => 0x2d8fa4172d84f1f12d6574822d3c4e342cf997152cd3970b2cbc75032caa9bf32c46766c2bdfc8002bb254ba2b92157d2b87e9732b18875c2b03ffa72b00915b29ab40a12931c02928fb3b4428c82b4228a03c072891e9e228727a44283e3326283e1289278b7ca527848d53273ffb7f26cf67d3268b5817265d765725fa37ad25c8bcd825c134f625b1f571259602d1259527902557a55d251c576524d9ce6d23f4142323bd7fd623aa1506236221852351a01d22ee6797228314d122776461222105b121f97daf21811b9d2141864720e5525020cc784520b904b8208cfc252086e9f020784d89205b4efb20312733202c095d2014f6c61f5c86281e9c7e4d
  | 7, 3 => 0x3f61959f3f0ca2f23eb9fe2e3ea0d5ee3e60d2653e5784fc3e402fca3d53b7463d2f48c03c6ac7813c01a6cb3b8dcaae3a98b8af3a13611739c351b3393070e13927368d38153caa37e13b5d373c43c536e9b4de36e058d836c0f0bc36b87602367e9fd2365fa8203652973f3642a9183621d65035d2ac5935ad2d643582d5673580e82b343fe18a3416267d33b233f7338ca333336bcf1033488212332092d73312508032f3eeb732d8423c32607e9c31fa49f931b117213151dea330e893b330cb4cad30be633530b1fb2c306723463029bc5c30166e862fc5c9d62f30353c2efe3e0c2eecde952e5aef112e30869a2e2d98992e17c79a2df55b692dc2b55f
  | 7, 4 => 0x56a319c9569d4a9c562a450e55e5f96d55d71e3d55cf1240554d3e565476faa35463fdb55442c475543b8d5a54323c225422d80d5402e19b53f4d42852fb25a8529eb81251d91ac951d1e6ce511a28bf50ffbcde5091884c505c8c794fd0fd9e4fa9cd984f85a9594f30de944ea8df604deb8f024dd2f6ac4d5727714cdeec904cd089404cafc42b4c1cf3cc4bf7bf074bda97b44b4d3a7b4af7ca634a80849f4a50ca294a1e2fb049b1e5524968042248e36a4a47ea749447518ffe46ef871d4611317c453a4809446036eb4444f1a24434ab204417dafc42bf322f425cbab842308009412ec884412de94d4128b85840cce3ab402224163fbaa9753fa04261
  | 7, 5 => 0x6df22b9e6d97da976cb71cf26c85ab036c543ca86b9f19b56adf05166ac05b6868c920746889e073687aad396876799a6819602568195819675cdf6966c92d0466545b96648a54eb6451957a6444381b6401096263e0daa362d1bbfe628ff35b6105ed176101f15c60a4d645603d677f5fd8ab745f57bf115f02e4255ef28c9d5e7a48b85e2af37d5e0501665ddd122b5dd1373a5db06e0b5d2a089a5d2738d75cc5affb5cbea7345c5e381e5c5971995c19f3645bfa40e15be9bf4c5bd404c65bc1c96e5a9eb6445a3f1ea55a25d20559fde2ca59d13eaa598fc8a5594ce299587c4011582e95fb5821f3d6580f9c8b574a2e1a57105f8757070c4f56b3e7e0
  | 7, 6 => 0x823aeeab816145a280d6b0b3809a22398090baef7f6653577eeebb767e36f1407e17f8337e0913087e0543c57df65ff57dd44e6d7d86201f7d58310d7cfa965e7caee35a7c8e66227b7c66037b4e07a07b3c6fc47b2246947b0f8c157a33cbf278af36c178975718785591a878183167775bb929768628ac763f83c37635c7567609b9cf7603029975fda0f175a999bc759330d2758df98c753cd87c74ca009b746f70fc7415c86473a2ad4573760925736600f473528da1731551ac729ab36a727c228272395a88722a8a6e719f9432719899b9717cb6c0717a4b487168e67070fde9246fe36aab6fdca9896f18b6bf6edfc3786ec677196e843f0f6e295eb9
  | 7, 7 => 0x97acbdb1979656a2975ea9e796e4dc7b96c9855e96a4174195bc18de957ed42b94b456909387512692a543ce9254013c91f26ddc91c827d0919a97cf916f65b49144f39b9126fbd29113a2ba9110daea90faa97290da2e519063591e8f1371988f0e14ce8efc4adc8eec82708ed7b53c8e4095808e112fb38dc6d0338d4c72af8d31ab898cf3120a8ce575f98cbb457b8c492e8e8bcf54e98b05909f8afb01f28ac96ee18aa2b39f8a6c67b389a81592896d434e894eb3d188eb1ddf88816c49878ee18486a4b7d68698f625868ac88b867a8758857a9b808543150a84e61be584c31ad4846045eb8422344c83b60a8a836a57f88327345182b9ab558285c691
  | 7, 8 => 0xb3184682aec80526ae86b496adc0bf04ac124d99abbbaa1bab933007ab8d39dca9ca24e7a99b31b9a9430d46a8dbced6a8b2df49a73adc65a71f7285a6f4aca9a6d67604a6b39975a640357ba637c91aa616e4bfa5aec798a5475634a4d3afe8a3c6529da3a292e9a34e7244a3120dc9a2d4b0bba1d88848a0fc0317a0b572eaa02cd5ed9fd19a899ef5ef599ef5815a9e6d2d9b9e5b78069e5494c79e103f359dede79d9dbfc3e49dbd96649d693aad9d1cd3b69d16f8909cb6c4159c7455d99c5450049c0cd8479befbc849b3bcf879b0985389a90102d9a3a2cdd99eba47299d853fc99d4205d99d39a8b993a6305991a769d98ede31198d76559986c1293
  | 7, 9 => 0xce85770ace0af198cdf784aecd679067cd3d5fe9ccddb61dcc7cfdc1cbc5e90bcbc0b069cb82671bcb1e4658ca272c69c861f688c6db6c58c6ac3bd8c685a84bc61e73d1c57678aac491dd22c473b8cdc31497b5c2c60f4ac24e5a2fc1c84de9c18604b2c1816788c1609695c11c134cc0b38eddc03e47a5bf9eb5febf40bc43be6838b1be006b84bdb05b7abdab94d2bd67066dbd0f724abc9c0c5fba83340eba2a447db9b17a84b9a197a3b908a40ab9042b79b8d73c9cb89a4bd5b88be143b845b87ab7d86cd2b7a1f54db7a087e6b777c4cfb6c19e31b63c00ebb626b41db5a4d64fb56e394bb5663557b5582c3eb4acccbbb3a760c3b37d1e77b378ead8
  | 7, 10 => 0xe7f9ecdfe7e1bd1ee776c717e6d02b6de6904ae3e685ffaae630e206e6264571e4f43369e3e840e8e3d08cb2e3c85480e36e83d1e31cc7fae293de15e2443485e1776341e10476d7e0f8803fe0c3e70ddfcc4edcde635fcdde1a2cf5dda0e3cbdd99ddf7dd191330dc821c15dc7605b3dc71d6f2dc1e7956dc16dd87db57c61adb3988a3db17a115db126aabda706628da17b84ad98405e5d9434aa5d7b762f6d786c149d74b9fccd739dc77d72631afd723b091d6f70c71d6cee20ad4f9c91cd4a2d4acd4149cced40fa247d3a72901d3984e2ad31ed56bd2f411f7d1b12bfdd0e5cc5ed09f043ed06b46ecd02833bacfb0dcf9cf7262f4cf1233f2cebd5b67
  | 7, 11 => 0xffdf9f6afde618fefdd433f4fd4ed7b7fcef2995fc098cb2facdec7ef9fde3c6f9ceb346f9a9375ef8b10098f86e9ce7f84ccdccf84907b6f8489a2df766e720f6be1b59f6ba9977f5d07cd1f5a78aebf41d8411f0b138d6f040f900ef505835ee5ea42fee587d50ee50e382ee23b6ebede0a3aced828e9eed0991efec327af5ebbf6fd7eba62559eb502601eb345697e95de944e8f0a037e8bdf12de8b96856e87e4c4ee84610d4
  | 8, 0 => 0x11aa665d1133706110fb98ac1088948f100ddd370fd78a7a0f5790440f3fa5900f3ad1d20f2555520f0eb80d0e1ba54d0e0815b50dc84fe20d1f0d050cf90b1c0ca67d530c96cc030c8c6ab90c773f860c6a0e1c0c0d30c80bfe0a830abeb7b10ab35a530a944c7d0a7b81a90a6e173a0a4627ff0a2c15650a1983df0958a757091c8009089092cb0833f08107db97c807d6e69c074f518406f8520306eb5efe069910f8068a022605dedabf053879fc05133d1404f8aa7204d92638048b09aa0449746d0437229603c5ab72030b9f2e02b2e7c0029f3d0302364b0c02211b0c01dbcf08017be39a0177affb011ae94c00e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x2d194d4a2c6412602be60a062b7606152b6edaf12b57d14a2adb030f2a709c152a4383fa2a03bd0c29c14690298a64c92946da27292cd5a028f77bf628c93b4a28c111d327b71d74277001772629e4ba254a64ef252c39f924ebbc02248ae7172406283b23d66c0123c8f7f12337f35b22e2f89f22cbe4a52272cfa322628db6224ab55921462e5920413c611f6c42e51f598dcd1f233dd11e4a28f41dedaf2f1c4f9d401c21cf931bfa5e071b7a5e6c1afe2ed51aea0a4d194af0fa18f6971718d249fc182316f117e236e617beeb921795e89715ecdf7b1526407d1499daaf1472a59a143b447a1398ef5013741cbf13172ba7127e08431212504611f56dd8
  | 8, 2 => 0x4824f9f147aa86504732c7a14719203d45c4a49d455186bb451304ac44cc331244bce07c43ce3f7143007ac44273a13c40fbaa51404f1c0b404bf1993f565a033ef803273eaffdf93e95daab3d79f0be3d421e443cecc7523cc3a4413c82caf53c4fa8a53bef7fd43bec44403b833cf43b772aa23ac240543a9b4ae03a5d6d8d3a4ff2593a3de66b39b5888337db8c59378e462f37839df3375cae67360b2631357b370535758c3a353ad8eb351f28e73517af4534f24128342fa729340a2dc333fa8a6f337f06c132c6f13132624d2e321af59831cf51d5316d48f4315b8c3831579351304d10ac2efd20052efb36e42e5ad0f42e1d54c32dc2dfc42d85324f
  | 8, 3 => 0x63e0daa3632cf89862e4a824629d57ab61ba2ea660e283726068b1075f0070025ec4e5225dfdfb1f5df314645d9313835d7a95f95d2be6265d2251fb5c99a7b05c2fe5c95b642e405abc8ed05ab1743c5aa50f2358d9d4175843cc1457fc45db57897d185709eed657071c3856f6dacc5628883b55802c59551bf51d547a381d544945c953af9a6d530624a652d9dbb3529774c25288adbf528823fa5148bef55146eedb4fd261444fb656414f47666b4f402cf04f3dc68f4f23b3f54ee79c974d654bd94d6518eb4d625a1e4d4d1ae64d1f0d0a4ceeee9e4c976bcf4c197ce34beff0934b8bd0864b53c2cf4ad6c4c94a2099314a1c65924982a83a48729a87
  | 8, 4 => 0x80bf2f2980a4cea9808328c3800163fe7fc58d287f3218677eb1fcf27e66cd0b7e22d36f7e1a41d17cd45cc07cd1c3137cc8d37b7c35fc257a74076c7a72d5957a11fe8b79eed83c79eac4a4796de2c7775fe21d76f5200b76c6f06576808453763fb6b17610422375a338447583527675799391755088bc744b2fc67432ac4a74202eff73f2d574731551ac722f1a6071df6540709f29e06ff842d26fe334a96fdfd4706fc23a426efb5b9c6def1a866dc9ac696c21c35c6a2305c3698745fb696c7d4d687be4eb67faecc967c38335670c27f966b03c9966a83bea66849277661c891c65ac0cb865a9e554658d4dec657e3cb1650d018564551b28640b0b21
  | 8, 5 => 0xaec60e88ac905a35ac88f15aac03c689aaa5def9a9dcb0daa87d0737a854886da7b45779a7325707a637c91aa51d260fa46f7ccda443ceb6a2bcd0bba1b7ccb99f7083209e6b37349e57715f9d7dd3be9d5b9bb69c8387569b3bcf879a6fb1559a64342499ef25fd99eba47299d191d898a02c33980b9786971576b3969dce7695f617029575775e9380803992e0a5cc92b76c1d92586433916cbbed90bdf752904481bd8d8d8c8c8d7050208d6196138d217f1f8c564a1f8c11d1b58addefd2891d8b738916220789002969887d9a7e8870e3ea878f7c008754b39085618e778529b7e685096e7584f45e3c84515c6282bdd06b8269d1828245fc6c81474735
  | 8, 6 => 0xe39c45fae2b31bb3e1b418c1e052c65fe02ff8c6dfdc66f4dcdb46dbd9ce1a0cd96314cbd9572f2ed8a178c2d8a058a1d702bf77d56ac50dd4950c5cd4029aa7d3261dd9cfeaf2a6cfe6bf07cf2bfc21cf2a06eace88a557cd8669b3cd75390eccf611f9cbf52518cb0bf4d2caada87dc9ebfcccc88e04d1c7d6cdfec57678aac550af1cc520b378c401c7bcc31a71ffc1c961a3c1a17268c174ce48c007f3c7bf6ba5fcbee9bc69bea0b357be3cff8dbe28080dbda79e73bd919daabcb47917bc493651bbec2fc5bb73ec4ebb314856bafd5248b9a9397fb94a71c2b917cd8fb91526ddb89cf869b77b7096b6c71285b359fd8cb2716118b21132e4afb0dd90
  | 8, 7 => 0xffdc5800fe02d276fd7c02acfb6d6566f7e6f7f4f6ba45b7f6b1a46cf65a6128f4ea3e47f4d53b27f4a87c20f49d0e79f2806609f16dda4df110d2ecf0ed0e96f0cb414af02010b5ef86a911ef83ac5ced235708ec49cb77ec02065cea1cb7a9e98d012ee90c618ae7b46f4be4f1973be4c69a9de48b24f7
  | 9, 0 => 0xfbb07c3febbf6fd7d292fa8ecbc2a3a1ac905a35a31aba40a11191f49222e7707b9511f56aa6156163e0daa35e7a48b85c4f4d0e5c19f364586cdc5d475dbbe83f2081f13dd5d1c12eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x8000000000400000000060000000001001080710173115450c08004092a40400621012030031080901800000000040000000002000000000400000000010000000000400000000060000000004000000000000000000004006418840a00164802030000000000800c831080c00c0a10404000000000100000000008010804880a18ca21a604000488120286328869810018840480c0000000002c036095302
  | 6, 1 => 0x3108090280000000010000000000200320c420300188841010000000000400401884040042081202001886410280188404816306a1aa6050c6510d302000000000100000000007988aa28604006210120500188641028000000000400000000020000000001000b2401018018840481400c420240600000000010000000000800c43208140000000000000000000100000000008000000000590601886040016480203
  | 6, 2 => 0x8000000000400c0a1040400320c42050000000000e510c434c080000000000006210120586328869810000000000400408144040000000001000000000080108008808000000000200000000010000000000c60d4354c080000000002c8300c4302e622a8a1810000000000400c402c40400621012050030a84101001853208080000000002000000000100000000008000000000400641024040000000001
  | 6, 3 => 0x8000000000590601886040000000001641806218100000000004000000000200000000018c1a86a981001080388080084212404000000000186328869810000000000400c402c404000000000100000000008008400880800c420240600000000018c1a86a981460d4354c0b988aa28604c8300c4302e622a8a1810000000000400000000020000000001000000000080016420808000b1024040000000001
  | 6, 4 => 0x460d4354c0b988aa286040000000004
  | 7, 0 => 0x80000000004000000000c00000000050000000001000000284140000000004000000e103000000b0828000000000c0000000002000000000100000000018000020040c0000000000000580e20200000000008018142080800c420240a00000000030000000002800c800880800c421a4040000000002000140110100000000004000ca28404001640e20200000030828000000000800000000020000012103
  | 7, 1 => 0x2c09101000c4008808006418840600250022020000000000000c82548080003014404000480a202000000000000000000004008621a404000000000100024869010000002840800c09904040000000005000000000080000000008006a1aa404001640e2020000000003000000000040009004404006111520200000400828000000000400000000040000000000000248490100000018414000001c20a0000014103
  | 7, 2 => 0x70818018c454808000010220400000c810500000000008001600880800c422a404003600220200000000000011835480800001882060045514202000000b0810018840480c008421240400000061050018805101000000000080000082206000000e10300000000010001903880800c418a404000380a20200000000010000000000400000000020000000003000000000280000104414000018820a0000016103
  | 7, 3 => 0x310629010000032040c006a1aa4040000915202000000000300012038808000001c20a000000000000024031010001602880800c420240a000000000400000000008000032040c000902a404000010810200000090828000000000400640044040000000001000000000100000000004000000000a000580a20200000000028000000000000002022060005802202001900910100095048808000001420a0004806202
  | 7, 4 => 0x3106a90100000000010006c00c404000000000600000000018009542480800000042060000012105000000000280000000008000000000c0000000002001b0031010000001840c008400c404000000e1030000060081800120588080000000004000480e2020000000001001854208080005102404000291520200000000008001a254808000710a404003600a202000000000100000058414000000000c0000000002
  | 7, 5 => 0x800d8008808006400c4040000000003000040510100000000004002ca284040000016105001920710100000104414004c81c404004310d202001b28a10100000000014000000000a003100e20200000000020010c43480800c482c40400058c42020018807101000c1028808004a80c404004200e202000000000100118354808000b12840400264122020000000001000c9018808000002c20a0000000001
  | 7, 6 => 0x190071010000020040800629804040030006202000000000080188454808006402c404003200e2020003207101000c8310808004c81c4040000000003000000508100000028408006000c4040000012103000000000300012028808000c81c404000000e10500190629010000000000c006400c4040000012102000000000080000000008000d190404006510d2020012a071010018015480800641924040000000002
  | 7, 7 => 0x22a8a10100012214808000000000a0026514202000000000200016304808000008220a0000000002000002088280000000004002a98040400038d5202000000000180000000008000000000a00000000020032a07101000c8154808000021020400000c81030000000001000c0310808000000000400000c81050002c409010000010440c000b22a4040000000000000000000080006354808000020220a006210d202
  | 7, 8 => 0x328869010000003840c00001882060036514202000008a081000c83508080009192404000000e1020000080881800000000040009188404000000e1050000005081800000000180009188404004201220200000620818000000000800010144040000000004000328a10100000000010000b004404000380620200000000030000000001800000000000000012103001a86210100000420408000000c20400320c4202
  | 7, 9 => 0x4031010000032040c00000000040000012105000000000100180434808008421240400000000010001c091010000201880800000000020032012202003108690100000104414000000000400000411030012a4a1010000031040c00640244040000000003000b2091010000032040c0000202206000000000400180031010000001840c00ca21a404000480620200000000008018c45480800c01aa4040025412202
  | 7, 10 => 0x100115450808000b014404000380a2020012a42901000c402880800001902060000000002003106290100000000014000700440400000c81030000000001000000000100000000002003110d202000000b0818009945080800091aa40400058022020001c01101000c4008808000008220a00000000010000080881000000000040003014404003110920200000000008018835480800628044040000000006
  | 7, 11 => 0x2800c4038808000018020a0000000002001280710100188304808006c01440400620d5202001906490100000000008006418840400254c4202000008088280000048414006a1aa404000480e20200190869010000002840c0064004404000000000600000a208180000000008002a814404003210920200210849010000000001400c4202406000380a202000000000080000038414006c0044040015402202
  | 7, 12 => 0x1a80510100016038808004c024404000640e2020000c4090100000000004000000000200000c4103000000000080188354808000b01c40400058c420200000640818001a32080800000242040000806202000000000300118354808006a0044040000000002000000000280000000008000001c20a0000000003001900110100188454808000000000200001011030013207101000002104180000000000004310d202
  | 7, 13 => 0x246210100000000004000019020a000000000100310809028000000000400090144040000000005003108090180000048414008c0144040032016202002304a90100099038808000019020a0000000003000000b08100012028808000000000c000000a10300000000010000e4548080009004404000000000100024011010001615480800c418a404003200e202003006490100095250808000019020a0036514202
  | 7, 14 => 0x4869010019532080800001902060000000001000246210100016350808000912840400000000020019064901000c80588080000000004000000000200004849010009945080800c622a40400000000000001c011010000040440c000000000200631152020000000001000000000040000202206000640e202000006208280000000008000000000400000061020021084901000c1038808000000000a000640e202
  | 7, 15 => 0x1000952508080000000002000010110300190091010000032041400000000020000000001000240b1010018542080800001882060005812202000008088280194434808000002c20400048c4202000004008280185420808000002c206000290d202000000908280000000014000020220a0000000002000040510100000000004000000000400600c5202000000000180000000004008410a4040002909202
  | 7, 16 => 0x6408180194048808006010a4040003802202001320710100095310808000000000c00350d5202000000508180000000004000000c2060000000002000000308280059450808000000000600324c4202000000708100099038808006402440400000000050019042901000000000180000000004000000e102001900110100095008808000922a4040000806202003108690100000000004000018820600420c4202
  | 7, 17 => 0x2088280000000004000000000000320c92020000007081000c4354808000001420a00000000010012a4a101000c0310808000000000600320952020002c05101000c0310808000001c20a00320c92020002c8690100000000014000900440400000000020000000000800c831080800000000060005802202003108a90100000000004006418840400059092020001c0510100012304808000001420a0000000002
  | 7, 18 => 0xa0818001a32080800000000020000108102000aa071010000000000800000242040062101203000000000080000000010000000000a000000000100000000010010c434808000b01c40400000000020018807101000003004080000014206000000000200004051010000005841400641aa4040036095202000000000080188354808000020a20600000000060012a4a10100000000008006402c4040005895202
  | 7, 19 => 0x22a8a101000c402880800000000040000016103000240b101000000000000000000002000000000100000000010018c454808000000000c00654c82020021084901000d904880800090144040065508202000000908180000058408006202440400000000030023264101000c803880800000000020000000001000240510100000000008000001420a000000000300132071010000000000400000000040000101105
  | 7, 20 => 0x1b0051010000000000c00000000040000000001001a86a90100012038808000021020400350d52020032886901000120588080000000002000001610500024071010001231080800000000020000000002000008608100000000004000000000400264d42020012a05101000000000000000000004003240a2020022a8a101000d4038808006201440400000061030031080901800c803880800640244040036012202
  | 7, 21 => 0x30000e424808000b1924040000000002001b28a10100000000004000b1884040000000005002306a90100002018808000b188404006210d2020002c841010000005040c008c1aa4040025494202001900910100099038808006a814404000000000200000000010000000000800000142040000000001001b00510100099038808004a188404006510d202000240b1010000000000800000000020000000001
  | 7, 22 => 0x7081000c8324808006401c40400634162020012a071010018c454808000b1aa4040000000001001908a90100099038808004c82440400320162020013207101000d404880800ca82440400000000010002c64101000c8048808004c81c404000380a2020013209101000c03108080000000004000390d202001888a90100000000004000b12a4040036514202003108a90100000000018000000000000320c4202
  | 7, 23 => 0x2c20400000000020032a64101001880588080000000004002651420200000000008000000000800090144040026514202
  | 8, 0 => 0x808818000000000c0000000006000000000500000000018000000000800000aa2040000006102000000708100000028408000000000a0000000002000006a8810000000000c00000000060000006102000000000180000000010000021a20400000c8102000006a8810000040440800000000060000000003000000708100000320408000012a20400000121030000000001000000184080000218204000000a105
  | 8, 1 => 0x50810000000000c0000000002000000000400000000028000040440800001882040000000003000000000100000000014000001c204000004110300000000028000010440800001902040000000005000000708100000424408000010a204000001610200000208828000000000c000002420600000c810200000090810000000000c000001c204000001610200000070810000021440800001882040000055102
  | 8, 2 => 0x108100000000008000010a204000001210200000050810000000000400002022060000000005000000b0810000040440c00001a82040000002102000006088100000000008000000000200000151020000007081000000584080000188206000000e105000000000180000058414000000000600000c8102000008a08100000048414000022a204000001610300000030810000025440800002282040000000003
  | 8, 3 => 0x280000250408000019020400000c910200000000008000004840800001aa2040000012102000000a88100000250408000001c20400000000020000000002800000484080000024204000000000600000000018000000000c000002c204000000a102000000908100000324408000000000400000c810300000030810000000000c00000000020000000003000000308100000324408000000000400000c8103
  | 8, 4 => 0x800000484080000000004000000a102000000000180000048408000000000400000161050000005081000000000080000000004000001610200000090810000000001400001882040000016102000006a8810000000000c000000000a0000115102000000708100000310408000021020400001091020000000000800000000140000000006000010910200000000028000000000400000000060000000003
  | 8, 5 => 0x628810000035440800000000060000006103000006288100000000014000020220a00000c910200000000010000000000c000000000a00001081020000000002800000384080000000006000000a102000000000100000320408000000000a000000000200000050810000000000c000008220600000000050000064081000000584080000082206000000000300000010810000020440800000822060000000005
  | 8, 6 => 0x80000038408000000000a000000000100000620818000001840c000000000800001011050000007081000000000140000190204000000a103000006208280000038408000010a20400000c11020000000000800000000140000000002000010110200000050818000000000c000001c20a0000041102000002a88100000018408000019020a000010c102000006408100000254408000000c2040000012102
  | 8, 7 => 0x100000008408000002c206000000000300000808818000000000800001902060000012102000008688100000000004000000000c00000000020000062081800002544080000000006000010c102000006208100000018408000001c20a0000000001000000000080000000004000001c206000000000500000640828000045040800000042040000000005000000000080000434408000002c204000000a102
  | 8, 8 => 0x86881000004244080000024204000000000200000600810000000000c0000024204000000000500000000018000000001400001282040000012102000000000280000420408000010a2040000000005000000508100000000008000019020600000c910200000050810000032040800001a820400000061020000000000800003044080000000002000000210200000000008000005840c00000000060000000003
  | 8, 9 => 0x70810000000000c00000822040000000002000000908100000058408000000000600000061050000020881000000000080000188204000001610200000070810000000000c0000188204000000a1020000084081000000384080000212204000001210500000000008000004840c0000188204000010d102000000000080000028414000012a204000000000200000030818000010440c00000000060000000005
  | 8, 10 => 0x800000284080000190204000000000300000050818000035440800000142040000002102000000b08100000008408000000000c000000000200000840810000000000800001282040000016102000006288100000300408000018820400000161020000000002800004544080000190204000000000100000640810000000001400001902040000000002000000000180000000014000001420a00000c8102
  | 8, 11 => 0x1000000184080000000008000000a10200000000028000003840c000002c206000001610200000070818000005840800000000040000115102000006408100000000014000022a2040000114102000000908100000000014000000000a0000012105000006a08100000000014000000000a0000000001000006408100000310408000001c2040000085102000000908100000058414000000c20a0000055102
  | 8, 12 => 0x2088280000028408000001c2040000041102000000b08100000038408000018820400001011020000062081000003004080000212204000000a102000000000100000404408000021820400000000000000000002800000000040000000002000010c102000006408100000250408000000c20a000010d102000000000080000048408000000000200000000060000000000800003244080000014204000000a102
  | 8, 13 => 0x30000004840800000000020000012102000000000080000000004000001c20a0000000002000006a081000003104140000000004000000a105000006a08100000320414000000000c0000016102000004a08100000320408000012a204000000a102000008088280000000004000012a20400000161020000000001000003204080000228204000001610200000640810000004840c000002c2040000016102
  | 8, 14 => 0x21020400000d410200000840810000032040800000242040000000001000000508100000000004000001c204000000000200000050810000032040800000242040000095102000000000100000310408000000000a0000012102000006208180000038408000001c20400000121020000007081000003104080000000002000000a102000008a8810000005840800000000020000000005
  | 9, 0 => 0x60000000002000000000100000000008000000000a000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000140000000006000000000200000000028000000001400000000040000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 5 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 6 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 25 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 25 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 192 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7_784 : ∀ i, 784 ≤ i → i < 789 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 784 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 789 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split z7_544 (range_split z7_560 z7_576)))) (range_split (range_split (range_split z7_592 (range_split z7_608 z7_624)) (range_split z7_640 (range_split z7_656 z7_672))) (range_split (range_split z7_688 (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 426 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 426 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 30 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 30 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920624142768703533521544675328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [7, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105623__k11_aux

theorem PEqualNP.Outside.V_meta_105623__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920624142768703533521544675328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920624142768703533521544675328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105623__k11_aux.upper, PEqualNP.Outside.V_meta_105623__k11_aux.lower⟩
