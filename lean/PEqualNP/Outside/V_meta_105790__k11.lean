import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105790__k11_aux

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

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffff000000ffff000000000000ffffffffff000000ffff000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfff0f0f0fff0f0f0c0000000c0000000fff0f0f0fff0f0f0c0000000c0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffff00aa00ffff000000000000ffffffffff00aa00ffff000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff0f0f0ffff000000000000fffffffffff0f0f0ffff000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfff0faf0fff0faf0c8008800c8008800fff0faf0fff0faf0c8008800c8008800
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffff00aa00ffff880088008800ffffffffff00aa00ffff880088008800
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffff0faf0ffff000000000000fffffffffff0faf0ffff000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffff0f0f0ffff0000c0000000fffffffffff0f0f0ffff0000c0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffff0faf0ffff8800c8008800fffffffffff0faf0ffff8800c8008800
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(16, 48), (24, 56), (24, 88), (32, 48), (32, 96), (40, 56), (40, 104), (64, 96), (72, 88), (72, 104), (80, 88), (80, 112)]
def r1sG : List Nat := [16, 24, 24, 32, 32, 40, 40, 64, 72, 72, 80, 80]
def r2sG : List Nat := [48, 56, 88, 48, 96, 56, 104, 96, 88, 104, 88, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [44084758077488, 79337044324448]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808000000000808080800000004040000040400000404000004040002000200020002000200020002000201010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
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

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_94
def pairsG : List (Nat × Nat) := [(4, 68), (6, 70), (12, 76), (14, 30), (14, 78), (20, 84), (22, 30), (22, 86), (24, 88), (26, 30), (26, 90), (28, 30), (28, 92), (64, 68), (66, 70), (72, 76), (72, 88), (74, 78), (74, 90), (80, 84), (80, 88), (82, 86), (82, 90)]
def r1sG : List Nat := [4, 6, 12, 14, 14, 20, 22, 22, 24, 26, 26, 28, 28, 64, 66, 72, 72, 74, 74, 80, 80, 82, 82]
def r2sG : List Nat := [68, 70, 76, 30, 78, 84, 30, 86, 88, 30, 90, 30, 92, 68, 70, 76, 88, 78, 90, 84, 88, 86, 90]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [81424428193860, 81475766469720]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x61458db6
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaa8000000000002aaa8000550055000000000055005500aa00000000000000aa00000141414140000000014141414222222220000000022222222555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x58885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0ff0079f1c003e000063ff3236d7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8ff4579f5caa3e90abebff3276d7ff5b7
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 6 := by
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

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2020202020202020202020202020202, 72, 73)] (by decide +kernel) (by decide +kernel) low_120

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 64, 68)] (by decide +kernel) (by decide +kernel) low_120

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 11), (4, 68), (5, 69), (6, 70), (7, 15), (7, 71), (9, 11), (9, 73), (10, 11), (12, 76), (13, 15), (13, 77), (14, 15), (14, 30), (14, 78), (19, 27), (20, 84), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 88), (25, 27), (25, 89), (26, 27), (26, 30), (26, 90), (28, 30), (28, 92), (29, 31), (29, 93), (64, 68), (65, 69), (65, 73), (66, 70), (67, 71), (67, 75), (72, 73), (72, 76), (72, 88), (74, 75), (74, 78), (74, 90), (80, 84), (80, 88), (81, 85), (81, 89), (82, 86), (82, 90), (83, 87), (83, 91)]
def r1sG : List Nat := [3, 4, 5, 6, 7, 7, 9, 9, 10, 12, 13, 13, 14, 14, 14, 19, 20, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 26, 28, 28, 29, 29, 64, 65, 65, 66, 67, 67, 72, 72, 72, 74, 74, 74, 80, 80, 81, 81, 82, 82, 83, 83]
def r2sG : List Nat := [11, 68, 69, 70, 15, 71, 11, 73, 11, 76, 15, 77, 15, 30, 78, 27, 84, 85, 30, 86, 31, 87, 88, 27, 89, 27, 30, 90, 30, 92, 31, 93, 68, 69, 73, 70, 71, 75, 73, 76, 88, 75, 78, 90, 84, 88, 85, 89, 86, 90, 87, 91]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [81424428193860, 91384405771337, 28687479817246, 89185438015044, 81488856484681]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x96192683
  | 6, 0 => 0xfe90c564beaae4bbb6d73b3083d52acc755dd7702045feb60c971c4e02205305
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00ff00000000000000ff000000cccccccc00000000ccccccccffff000000000000ffff0000f0f0f0f000000000f0f0f0f0ff00ff0000000000cc00cc00aaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | 0, 1 => 0x333333330000000033333333ffffffff00000000cccccccc0000ffff000000000000ffff0000000000000000ffffffff00ff00ff0000000000ff00ff0f0f0f0f000000000f0f0f0fcc00cc0000000000cc00cc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4731e06473d1067351c06b4735164351a06475190647381067635106
  | 7, 0, 0 => 0x4735106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0ffc07fc000000ffc00000f0e380e3cf139ff000ffff800000000f03f7e3e00fc00e007100cc036c1b28cf5fffff00000000
  | 0, 1 => 0xf1c7f1c30ec6fffff0e3cf13900fff00007fff00000ffffffffff03f003f803ffffff0fc081c100e000e007100
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaafe4ffd4ffd1aa900ffd4a000f0e385ebcf579ff900ffffa0005549bf43f7e3eaafe4ffd4ffd1cc276c3b29df5fffffa96b4aae
  | 0, 1 => 0xf1c7a1430a86fffffffffffff006ff00005fff000005694b5515501b002b002eaab640bc081c1a0e205e94f551
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x722f3736
  | 6, 0 => 0xdee9d2efdc0183aa981c673a120d7f31
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc8100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(3, 11), (9, 11), (9, 73), (10, 11), (16, 48), (17, 49), (18, 50), (19, 27), (19, 51), (24, 56), (24, 88), (25, 27), (25, 57), (25, 89), (26, 27), (26, 58), (26, 90), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (42, 43), (42, 58), (42, 106), (64, 96), (65, 73), (65, 97), (66, 98), (67, 75), (67, 99), (72, 73), (72, 88), (72, 104), (74, 75), (74, 90), (74, 106), (80, 88), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115)]
def r1sG : List Nat := [3, 9, 9, 10, 16, 17, 18, 19, 19, 24, 24, 25, 25, 25, 26, 26, 26, 32, 32, 33, 33, 34, 34, 35, 35, 35, 40, 40, 41, 41, 41, 42, 42, 42, 64, 65, 65, 66, 67, 67, 72, 72, 72, 74, 74, 74, 80, 80, 81, 81, 82, 82, 83, 83]
def r2sG : List Nat := [11, 11, 73, 11, 48, 49, 50, 27, 51, 56, 88, 27, 57, 89, 27, 58, 90, 48, 96, 49, 97, 50, 98, 43, 51, 99, 56, 104, 43, 57, 105, 43, 58, 106, 96, 73, 97, 98, 75, 99, 73, 88, 104, 75, 90, 106, 88, 112, 89, 113, 90, 114, 91, 115]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [46292404822064, 81471676615497, 38839813484640, 38840636563504, 45188598358576]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3301f9ec
  | 6, 0 => 0xd717d1f4cd1a0691569c0c2d41e4e9c004401c8f
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000ff000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cf0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000c000c000c000c00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0f00000000f0f0f0f000000000f0f0f0fc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0xb4368164681a06368190643817064365106
  | 7, 0, 0 => 0x4368106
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
  | 0, 0 => 0xff03f00ff807c403f03fc01fe0efffffe0f87072400003fffe0000ff00000007ffc003f038001c008cc0361ce60e69fffffc00000000
  | 0, 1 => 0xffffffffc03ffffffe000ffffff00007ffffc38e383e1c1c9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa02d00df805c157f4bfc81fe8fffffff6fd7b73eaa4b7fffe9370ff480494afffc157f4bd881ec8fcc2763ce61e6bfffffe4a552404
  | 0, 1 => 0x6d6ab6fec02dfedad4000f556d200005b23fc38e393e1c9cb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 5 => 1
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x78b7af8e
  | 6, 0 => 0x7dacd9be61c9809d60d528e8595bf14b530637b920203355
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 72, 73)] (by decide +kernel) (by decide +kernel) low_124

namespace S_126
def pairsG : List (Nat × Nat) := [(4, 68), (6, 70), (12, 76), (14, 30), (14, 78), (16, 48), (18, 50), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (32, 48), (32, 96), (34, 50), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (64, 68), (64, 96), (66, 70), (66, 98), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (80, 84), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114)]
def r1sG : List Nat := [4, 6, 12, 14, 14, 16, 18, 20, 20, 22, 22, 22, 24, 24, 26, 26, 26, 28, 28, 28, 32, 32, 34, 34, 36, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 64, 64, 66, 66, 72, 72, 72, 74, 74, 74, 80, 80, 80, 82, 82, 82]
def r2sG : List Nat := [68, 70, 76, 30, 78, 48, 50, 52, 84, 30, 54, 86, 56, 88, 30, 58, 90, 30, 60, 92, 48, 96, 50, 98, 52, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 68, 96, 70, 98, 76, 88, 104, 78, 90, 106, 84, 88, 112, 86, 90, 114]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [81458787932228, 48500018143792, 81561802518624, 41877179488304, 90358769279024, 81476305825880]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x92974358
  | 6, 0 => 0xfb022fceef1d8f7474fd95824900c2cb4121a499
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888888888888954015401540154015401540154015402aaaaaaaaaaaaaaaa22222222222222255555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000141414141414141414141414141414142a802a802a802a80220022002200220055555555555555550000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aa00015554000155540001555400015556a8000002a8000002a8000002a80000000000000000000005555555555555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4327b064627a06439270684362764362506
  | 7, 0, 0 => 0x4362706
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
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
  | 0, 0 => 0xe38ccccc1ce5a03f0ff00ff01cffffcccc1ce5a0000ffff00000fc000000fffe00000f0f0e0f9f03f0cc001c018ffff000000000
  | 0, 1 => 0xfc0f00ff00fe303ffffff0001f00000000ff0000000fffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe38ccccc3ce5a4bf0ff00ff21cffffeeeebef5f924affff494e0fd205555fffe82495f0f0e4f9f4bf0ee00be21cffffaaaa92917
  | 0, 1 => 0xb40f00ff00de302dfaaaa0001749205500ff208000055556d6e8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 5 => 1
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbfe59930
  | 6, 0 => 0xd37497c9d208be0ac9dcc0d1ade52d5483f0f7ea77c76deb6cc792ab606222843134806914e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xa195a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
def pairsG : List (Nat × Nat) := [(3, 11), (4, 68), (5, 69), (6, 70), (7, 15), (7, 71), (9, 11), (9, 73), (10, 11), (12, 76), (13, 15), (13, 77), (14, 15), (14, 30), (14, 78), (16, 48), (17, 49), (18, 50), (19, 27), (19, 51), (20, 52), (20, 84), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 56), (24, 88), (25, 27), (25, 57), (25, 89), (26, 27), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (42, 43), (42, 58), (42, 106), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (46, 47), (46, 62), (46, 110), (64, 68), (64, 96), (65, 69), (65, 73), (65, 97), (66, 70), (66, 98), (67, 71), (67, 75), (67, 99), (72, 73), (72, 76), (72, 88), (72, 104), (74, 75), (74, 78), (74, 90), (74, 106), (80, 84), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115)]
def r1sG : List Nat := [3, 4, 5, 6, 7, 7, 9, 9, 10, 12, 13, 13, 14, 14, 14, 16, 17, 18, 19, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 26, 26, 26, 26, 28, 28, 28, 29, 29, 29, 32, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 39, 40, 40, 41, 41, 41, 42, 42, 42, 44, 44, 45, 45, 45, 46, 46, 46, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 72, 72, 72, 72, 74, 74, 74, 74, 80, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83]
def r2sG : List Nat := [11, 68, 69, 70, 15, 71, 11, 73, 11, 76, 15, 77, 15, 30, 78, 48, 49, 50, 27, 51, 52, 84, 53, 85, 30, 54, 86, 31, 55, 87, 56, 88, 27, 57, 89, 27, 30, 58, 90, 30, 60, 92, 31, 61, 93, 48, 96, 49, 97, 50, 98, 43, 51, 99, 52, 100, 53, 101, 54, 102, 47, 55, 103, 56, 104, 43, 57, 105, 43, 58, 106, 60, 108, 47, 61, 109, 47, 62, 110, 68, 96, 69, 73, 97, 70, 98, 71, 75, 99, 73, 76, 88, 104, 75, 78, 90, 106, 84, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [91358687549524, 50702844637214, 91427359174752, 90358769279024, 89185386367817, 81488856484681, 28687479817246, 91457471797316, 28944172467288, 81557906474057, 40773373024816, 91358687549509, 91427460165728, 28756053352496, 38565758656560, 89185438015044, 48500018143792, 28944171222104, 50676974170142, 91453229641824]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 160
  | 7 => 842
  | 8 => 626
  | 9 => 43
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1e40202d
  | 5, 0 => 0xf7d42facf2282764f170c83251e75f0a3c4124d2
  | 6, 0 => 0x5feabc175f7df2f45e982d8d5910660458fcb65058dd0f38518cc2e7514490d84eebb4084e70b7f34ce98eb34be4c6ed4b2f7d184a9360694a722e71446364a842bda471420d13944179612f40f2292c40a8f6543ed12ad83d7357763d02861c3c26d5b63bbe42da3a8ad31539de84f13788f9e63701c37136317141337e71da319ed20f2fcc29482fb0e3eb2b7b6e892af16f382a65975d2894f5c02741844e25cf664125b3365323fbaa5522bfe61321ef744820e6089a1e572e2b1e51f2171d60ae881d0ceee31bcd58601a2f514519e8657319c87e3818d7a5ef18cdfd4a161cb837114000a20bd96eb70849adbb070383b404635db103eb20ac03a05b53
  | 6, 1 => 0xcacbb3bbca2bf7dbc98b5632c9439cb4c891589bc82f3ad2c7c31b20c60db050c56d6e61c20c212ac1091217bfb60236bf6c353dbf668119beee028ebe425b80b9b116e8b96108cfb943e09ab86038fbb728d673b4042942b3b0fa96b26cb754b1cc8feeb1c02771ae9d9757ac117199aada023ba936516c9f7bcd7d9e007e329c4451e2984f72d39563bd0993bb635d9398bb97934d2c948f88bf558e0045088de69aa9881aec0982d7cd768225f5167df53ada7d4981847cf42be7799f6415789afcba7647516f75e6843375012768749bd89d6f3546b26ee0ba486e4c30f76cfce099697a285d674b4198660a52e663562bd462305ddd616ef868612d65e9
  | 6, 2 => 0xfed485e2fdedf51cfca9b1daf7473bb5f65b6556f5d78a13f134e093f0ce46e8f08a0314ebe040d1e704dad0e6aa2290e65e68b6e58f2ec2e3cf22c7e2902d5de0a90b30e0289cd7dfb69aa7de1d8934ddf85de3ddc49920d83d3f8ed73bda96d735264bd4bde3bfd407f69ad323b402d07de3e5cf8b83b2cbbc36e3cacf9974
  | 7, 0 => 0x154ba2b414edb80913cca60e1385109f134bd769122a507611925abc11523d8b114000a211191dab111164b510d0e7411066cc861055792e104b6eaa0ff2c9fb0fe8f2f00f6354fd0f01e3c30ed0b87e0e7231730e68cf550e51954f0e205fcc0e150fb00e08b8d60d5877940d1281590ca660d80c0f1ef80bda75390b5dff560b4e86960ae66ab50ac52ba20a899ff40a634d600a61ec200a3cd9290a35e04f09fcc31208b20ca80891d3ec085e96e20826637f07c28202079d593f072f7f9a06e6a5af067e8d7006477c68062a64c90585680904e5ae1d04d04f75046c56c703a05b53037b898702fb6c3202d6b597020c792f01c8edaf01c0a2e700e74636
  | 7, 1 => 0x275bfc032757fe682757f5d6274327e3273beb0a26fe7916264fdc9325ba81a224dbb8c0248692a7245d917e23daaaca23d89a072378220f234373e32303c0fb22d2918722776461226f8be62239875a2156300d2109cec120d44a1520cf6a4720b904b820a7634620a245902086e9f0205b4efb1f989a2d1f459c611f3a81811ec9a6f71e78be8a1d1043301cf51ab41caf01861c9097a41c8e841f1c1b4f211baa94c31b6db82a1b5765041ae187861a95aa831a5bc94b1a4307a919f6988819d173c11946ae231917860919011df918a60c7a185335d217ac0ee3178e88c9174d79111749f11a16d5794f166030cc165ad6cc161db57d1610978315c96317
  | 7, 2 => 0x35c4d8d835aeeea33580e82b3521c3ed35001e8d34b1ebf23498c889347ab70e3449c641343c0d4d340361eb338ca333337549813352c3963315346132c0a69f328181fc327dfa05325632be3233e70f31fa49f931b1172131aae3a5311dc93430e7574830c1874830bb446530a9c6a93065364c2fcc29482fca71a22fc6405a2fc5c9d62fc3c1782f9746aa2f96fda92f3605002ea2529b2e516d002e31ebd12e2d98992e1b1a982dd1e7c02d8598e42d13142b2cc663a72c9b14692c46766c2c09cb8b2b92fb262b895bc02b51879f2ad8a0572aafe87f29ffda8d295b6156293a71f928fb3b4428e73446282aaa3b2829122c27fd4f11277ca5ed2763609f
  | 7, 3 => 0x4ab6d73b4a77870c4a6d35bf4966a7df496638ed493c1125484b38dc48471d16483e998a481a5d4d47fa249147bfe5134776b23b46ec3db946dbfe3246d36b8c46a7880d4661f1fd463433174592b56e4519501c446036eb438943f4434e2aa4428bfec1415870154128b858406ff8b6406732c9405c40e3404f96db3fb540213e4151ca3e22b2093df1af803db910c83d6d90453cf239d73cd24bcf3c766e513bdd40a63b997b553b801cbc3b41eb9b3afaf7193a53e6de3a4da10b3a4c2dc13a12801f3a04e49639fa21cc39ce82b73969f3d638fe333738b4604b37ffac0337dc1a5137d2b05a36ae2358367e9fd2364a85543636526735fecd0835d31eca
  | 7, 4 => 0x5f8c3e265f723d795f2c42f95e6694185e248cf35e21f32a5e0501665dc52a045d8657255d3ab26a5ca815a85c5e381e5bf9ce315bf8e8495bc1c96e5a82492a5a659f515a25d20559c5b10e59bd675e59053ad558b6388d577907a657646403575afe7a56f9ffcb56f8a74456b5c9b656b5173b56832d61561e39fc556ff94e54ff0d665462dc165442928e54323c225402490953b74a9a537e13f953387eaa531d996652f9014652f4068051ea0e22510786b5508fed5950816e50504b4d284f69438b4f594f494f2f8ef04e4c144e4e04f6154d2560234cc0c8394cafc42b4c940c4e4c39fd774c37c6724bc468224b96cca04b526d134b1078e34ac5b9a7
  | 7, 5 => 0x714e02a1713c407e70e4d452709007b3708c04e070833a4e7047e444703d20ac6fc74e8e6fb0790f6facc9a36f3fcb016ee0ba486e6c0d696e6463096dff6f096d71e4736d0af16d6d08985e6cf2dada6c7b64d06c27a52b6b7f01cc6b5988376b47c2456b2975c86b12ba756aab71546a9942516a7ae5b86a7750716a5d6d8d69d17f0b6921447669031bbb68fe19c468fdd11e68f9e0c368e334806795d3cc6792fae066fc8cd366028f3c65f834e665a3f96a658f6031653b971b63bab28b637fdd1c62fa3f2962ece910627dd0fd6279d81662551a03620cfb826204a61d61dfb50661d7e58461c4ca09606f4e126062c174603d677f600c5bfc5faad75a
  | 7, 6 => 0x83fff40483b3d10983ad5b2582f8317e82e3420f829928228278271582649a20821844638168d1ec8159c9f080b9fb4580b9885780980f6f804fcc117f570ff07f1d90c67f1bdd167eeebb767ee6df907ed6bbf57ecb9a337ec36c387e1cc0b37d1f84c27cfc958b7c0960437b92d5907b8560767b6994847b4e4f277b4e07a07b0f8c157ac5a42979fe75a079f31e1879c76d9279bc378379a807f879804da5797f781b796d353b795538f878bfda437713c9a1769aab27768628ac7603029975ab53c27514684f74e938d074cdec9b749bd89d7497e3b57481c603733fbfc67332ee947316609d72dac8d271e3825271ddb83971be8363718f5416716ac3be
  | 7, 7 => 0x960ed42695eded1895e0fb9795d7360a954ffe079506cb2f94b4569094916fd694596daa944b299c93ff3e45934d2c9492cbdb9a926503fb91efb2f691890b869127c9dc9113a2ba90941777901c17b5900cdf748fc3ac9c8f9568fc8f4736618f203fe48e441ff08e0bc07a8d4c72af8d2195438cd964bb8cd24d598c8f94688c4661908c27b2438c22799b8bd8affb8bbf66068b00c48f8ad8f9228ac96ee1896ab4c88951777288f93b3988b9864e8850a225884a06e7881bae09880cee8687ef607b87de59af87dc46b587bd0df2878a31d4875bae16873df43686e9adc286d4761386c120588698f625868b433b86721e1085ab3a868496e31e8429fe23
  | 7, 8 => 0xab951a5aab40e85faaf7b587aa393c06aa1d5a1caa0b4670a9c19100a871e4ffa82b1c4ca7f7c580a6f4aca9a651fbc7a5bae45ca5b7b460a5151a39a450281ba40f914fa3fbf24ea37ca761a3120dc9a2d4b0bba2ccd645a2c6791ca225a5faa1d49452a1af4b50a17419bfa147638ea0c97d86a0a7792fa0649b20a01da0619fd0e7a39fa5b8249f5f6e149f017de09f0120089ef5815a9e6d2d9b9e0b91d79dede79d9dbfc3e49d46d0fb9d1992669c5cfa4a9c0444fb9bc688c39b0d9c679a8db0ae9a3e723999a96ef69995b958998ff0809950e7829886f9ef979acf54979656a297202e20970a5a1796cc2a19966ae86f96625070965f42d8965daa89
  | 7, 9 => 0xbede166dbecc7e94be4ffcfabda6d551bd8f8998bc464da1bc1796e1bb3418a8bace1b3bb9375b9fb89a4bd5b894dea5b7d46b43b777c4cfb77241e9b739b4d9b72f2cf1b68e32b8b665f7e0b6225a98b5a4d64fb59682bdb56b533eb55bb435b525092eb5179399b4817b03b46f7acfb40b7cd8b4042942b3a34628b335e757b2df2d80b2cbb00fb2c32d25b2b0923cb1d7143db14b1425b0b93c27b0a89646b06bf8f2b05ddf64b01a553bb0040d53aff6235bafdf39f1afa095e0af5c0aa0aea2c1f7ae98a93cae46bcf3ae1cc239ae0157b3adf88a58adc0bf04adb2e3d5ad88917cace5c93aacde8e7dacbd1471ac9d4b7eac71c6afac5bd2c7ac16f3fa
  | 7, 10 => 0xd1b12bfdd1a91410d14ba1afd140e82ed12e4dcfd0f9b3c2d0c6a752d0563805cfa22348cf8264a8cf8088dccf007eb0cefdb9a1cefcf6b9ceb9c2d7ceaf8706cdd53e1bcdbe22e3cd955fcccd89e1dacd74111fcd34dec0cd12cf75cc6437cccc496e56cbf7e50dcbaeb235cb891690cb214f4fc9dbe0cfc9b8d592c9586994c945605bc909674cc8f9ad78c8bc9a67c83d4718c813aa97c7c73524c71ad989c7185bc7c67ed741c66fa402c5c6048cc5bbbe75c56630fac490a242c45e17b7c3e25d53c3b68ee5c3931b8dc3246cf4c2ad4645c244f79fc1d7e97bc18604b2c15ab574c138de42c1091217c0b3447cc047c27ebfb81cb6bf9ad728bf87f530
  | 7, 11 => 0xe36442f3e35afae6e35a96c8e2dbfd61e2446f84e23d0160e1db0a1ce19c86b9e13de105e0d2663fe06c77bfe01c9ac7dfdf8bdfdfdd4bbcdfbe9c6fdf7e4a35df6f9a27df565032df0d0535dedefa8ade75df9dde5dd1ffde1a2cf5de02e232dda7b50cdd99ddf7dd4c2fc8dd455094dd191330dd0150f1dc713916dc40dd8fdc3351e5dbef145fdb8b9fa6db2d59dedb2135bedb089521da78f9f4da222d67da17b84ad9ec8cf9d98405e5d93e9c4ed7c0e84fd79fc674d74b9fccd71006a7d70c6e5bd68be18ad682427ad46da0e1d46a395dd4472276d40d082cd3e467f1d3c8e790d39c51fed3984e2ad3678eead28a48fcd27dc9bcd2306997d1d9204f
  | 7, 12 => 0xfc09642efb48ed8efb2c27e1fb0291e7fae590ccfaa06856fa663212fa3b0293f9f4b883f9deadd5f9573119f85107b4f8029c7af7bb82e7f7aedcd5f5fd26dcf5843789f5353541f4d3bca8f4c404daf4ab13bdf494a606f420a584f2d34b1cf2840f3ff22a0267f1b5788ff19ff405f1417604f0b138d6f0980234f05a6807f040f900ef189e53eee2d643ee6a2283edb5ee6dedb1d2a7ed8889f2ed1b347aec1a5c24ebfa5a3aebea2dceeb951f24eb5f082aeb1ba777e9d2a346e9739715e95de944e927ea22e8f75c4ae89db55be878840de7e1bd1ee7962871e776c717e7583973e5fd3d0de5d3c32de5d309aae58f2ec2e53031e4e4fa7372e47c4251
  | 7, 13 => 0xff6375c0feff169ffe8e9fb3fdb84d9ffd9c6aa0fd942647fcf7da3dfcadcda0fc821ce0fc64b55c
  | 8, 0 => 0x1a8a871e1a69146e19cec221194af0fa191da05119056fde18f6971718d249fc18275124179e9253175364fb15c9f8f4158a5a4a1566e6f21526407d14e4c63813e03d4013b9b29913a6229013741cbf13172ba712859ef0127e0843120d0f3e12034bf411aa665d1147512f1134d98b10cf47f71023c85f100673930fd78a7a0f6354fd0ea2ab780df8ccb50d1f0d050cd5cba30ca67d530c96cc030c8c6ab90c5d09e50c3965cf0bfe0a830a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d60958a7570861fe1d072f7f9a06eb5efe052a6dd705133d1404782a16031edf8a030b9f2e02c61e3b029f3d0302794b7801dbcf08011ae94c001a2430
  | 8, 1 => 0x30bd70412fed1c872f407caf2efa42272ee480802ecb0af82e8161812e4ff8b42de250752dc2dfc42d9095e52d85324f2d0125432cb507312c6412602c07c3d52b7606152b6edaf12b61d0852b57d14a2b1fd4852adb030f2ad6a3842a92cbe42a4383fa2a23fcd82a134ad9299e18fb2993b03c292cd5a028e43b1e28d33cda27b71d74277001772629e4ba25eb3ab6252c39f925050bbd24582c8423d4433c23c8f7f1237cdf7522643afd224ab559223364cd21d1e5fa2192b39b211ed87820d53b2f20d44a15209f677720413c611f5f298b1f598dcd1f233dd11d6cc1251d29cf891cf51ab41c8ec7671c4f95081bfa5e071b7a5e6c1afe2ed51acd78dd
  | 8, 2 => 0x48262bfc4824f9f147e83f4847aa86504747e7a847311ff74729fcca46a7880d467d24f3462e36a1460f7327454ab35b44cc331244a1f9124464ac9d438943f44328eb01431541694210a9cf41ee016441bedf38416b83fa41579f7d4129e34b40bb7374404bf1993fa2db913f3c68383f236fb03ea9d6383e8e344a3e70b6583dc259163d6ce5633d421e443bef7fd43b20111c3ac240543ab903833969f3d63958a0f338b598033842a06a37db8c59379bce5137933a5537839df33758d8c136650291351f28e73415ef49340a2dc333c660013380ffa732d3b478326090e2321af59831e4c1ee31caa44b31b11721316461b0315b8c383157935130ef0df9
  | 8, 3 => 0x65a9e55465a3f96a6589e6d0657e3cb165386bc56498198863c0dad362ece9106256236e623d59bb61c4ca0961aab76f6170563460de9ed75fe8db155f2c42f95ed814615ec4e5225e76f40d5e46c38d5e10b92b5dfdfb1f5d2251fb5d220a4f5cf92bd15c84385a5c5f392f5c2d37a15c09abb45bc117205b104e755ab1743c5a85d80d5a659f515a3189ca58afec955843cc14583a9aa157fe302e56cab36256bc14ea555817c953af9a6d536d36bc52f4ce4052d9dbb352c7434052bb119b5287781551e8ca484fd860234fb656414f3dc68f4f23b3f54ef8d9b44c39fd774c0ecdf84beff0934bc883e84b9cd32849e3d24e4982a83a48812873485d3356
  | 8, 4 => 0x7e439ce07e29b6107dd906fd7dbe67387d6c23487c5cd0ed7c5b23ec7be224367be06ce07b71e4607b6994847b4f81ea7b34b1e67b0410d47a915ed17a72d5957a4a86af79fe75a079eed83c79eac4a4789c2ad6781bbe8877a9b5ef775fe21d771805597703944876f5200b768084537656ba3b75ae762f75a338447546e97a74a65cec749a9120744b2fc67433b9e773f2d57473d65445739aba4d737e3fee72f0848b712eded3712e11c7709007b36fbcfbd86efb5b9c6e6463096def1a866ddf9bf86ddf391b6ce1db266ccba2d86c3fb0cc6c2af9786ba28d866aad1ab56a2305c369a020e96921447668cac95767e462e867c3833566a00faf661c891c
  | 8, 5 => 0x95b644f09575775e94ba15be93ef512a936e5d7d92e0a5cc92b76c1d92251e7691890b86916cbbed913ca0a890f3b9b09073265d904481bd9016997d8f7e85b78f7e68f48f76f72b8ea617348e158a828d8d8c8c8cf9d90f8cf5db518c39ef2c8c27b2438bf9ac1f8bd8affb8af104c38addefd28abc432d8a80765f8a59084f8a4c21108a31c075897f98c8891d8b73887fc3178836d17687d44ae6878f7c008754b390873abcfc86f6d099869920c38679d8ee863e8dca85618e7784a4eb0984554d61843c7a358429fe238379858d8319792382af41db82912c5381a96b4a81825f1681544ac580f8674380bf2f2980761e008059a2527ee6df907eb1fcf2
  | 8, 6 => 0xb77b7096b777c4cfb6e81122b6cc9902b54ee1f2b398956eb359fd8cb2eae545b21132e4b1b9b89cafe6373aaea6f46eae320383adeac070ac857047ac6a2aeaabd6dc81aba938e9aba80171aba72f48ab9132c3ab8343f3aaf8f363aaab0016a9167427a8cdcb30a8a06769a87d0737a7325707a69ea38aa693bdeea5979a20a54897d8a51d260fa50c4a0fa3bc95ada35d48d6a2dc573ea2856c09a22ad984a12d1aaea1227608a0cdf1f5a01ea3699fdffdca9f7083209e7fde839d99e6009d5b548d9d4346a79c702a6a9b2729919a6fb1559a1ae87b99f3538199e605dd9917c93398a02c339856c76d97ac1cb9973ed5bb971b78fa96bfd52d95f61702
  | 8, 7 => 0xd170931fd0efa87bcfe6bf07cf7e006acd75390ecd3d5fe9cc5e2bf6cb9ed109cb61fcc4caada87dcaa8a944ca247a61c9723d2ac93813c2c8f9ad78c8df9adec7d6cdfec749d4ecc66fa402c5abd77cc5abd254c57e8c6bc4fea445c4d96a24c4c3a943c42f1e97c3b68ee5c39c7c4bc35c2706c33e8f23c2e1d632c267a10bc25b793ec2054b3fc1c7c6d9c1905420c1666d39c0b1d38bc068b8e9c0277fcec01f313fc007f3c7bf344d4bbf05185fbe3cff8dbdfb7090bdadf2e6bceb6dddbc61b383bc25a7b5bc234ea6bbec2fc5bb73ec4ebaf6b536bad1e529bac7e909ba9d028bba7e2584ba5dd02cb95728e1b917cd8fb91526ddb8a6039ab7f3667a
  | 8, 8 => 0xe9b0e5b2e98d012ee955a311e90c618ae8b74285e86b9dcae7b46f4be7ab016fe7a23e5ee646e807e5e6e061e5d309aae5b3348ae548998ee5439b84e4ee52bee3e7eb29e3db6be9e37423f2e27ec387e2699555e267e2dce1b418c1e17f6a1ee1693461e11b01c6e06c94e1e02ff8c6dffc3c88dff6d8e6dfdf8bdfdf7e4a35df632782df333469deea97d0ded08536dec9a6b6de635fcdde1a2cf5ddcd7784dd2676c2dc3c4b8bdbed03a1db9cc1d4db22e5a3db1011a3da3bba91d980a4dad96314cbd92f797bd909a4cbd8bf007fd866e599d76b586dd7575791d744e4e4d6416443d54d50f2d4029aa7d3261dd9d303e22ad2e7ae7fd2239776d18f0176
  | 8, 9 => 0xffa1947eff8781e4ff86af3aff42f187ff350b83fea82cddfe1aa226fe02d276fdae81a5fd95197efcfd74c7fc53be82fbdf11d5fbd7cab9fbb7c077faea3f8cfa3b72c5fa15893bf9305a69f80e543ff7705476f65a6128f5d284e5f5cfbdb3f52ca743f50052a3f4ea3e47f4d26aa8f4c26ffbf4a87c20f42ebc7ef2d80fa1f29d48ebf16dda4df1551f9cf0ca0198f0c94cbff09436ceef83ac5cef7f5168ef463ff4eeeb9debee5c5056ee43f5cfedaebc5ded4cb68cec4d3744ec02065ceb9a0147eb6e52df
  | 9, 0 => 0xf4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb398956eaa83b7faaa179779a11191f4904481bd85e9baae7be7163e6aa6156163e0daa35e7a48b85c4f4d0e51755fe34d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe41acd78dd158a5a4a12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000ffffffffffffffffcc00cc00cc00cc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff000000000000000000fffffffff0f0f0f0fffffffff0f0f0f0ffff0000ff000000ffff0000cc000000aa00aa00aa00aa008800880088008800ffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0ccc33cc33cc33cc33cc33cc33cc33cc3355555555555555555555555555555555ffffffff00000000ffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ffffffffcc00cc00ff00ff00ff00ff00cc00cc00cc00cc00fffffffff0f0f0f0ffffffffc000c000
  | 0, 2 => 0xaaaaaaaaaaaaaaaa88888888888888880000ffff0000ffff0000ffff0000ffffff00ff00ff00ff00aa00aa00aa00aa00cc00cc00cc00cc00cc00cc00cc00cc00ff00aa00ff00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00fffffffff0f0f0f0ccccccccc0c0c0c0fffffffff0f0f0f0ffffffffc0c0c0c0
  | 0, 3 => 0xff00aa00ff00aa00cc008800cc0088000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00ff00ff00ff00ff33ff33ff33ff33ffaa88aa88aa88aa888888888888888888aaaaaaaaaaaaaaaaaa88aa88aa88aa880000000000000000ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 0, 4 => 0xf0f0f0f0f0f0f0f0c000c000c000c000ffff0000ffff0000ffff0000cccc0000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0aaaaaa00aaaaaa00aaaa8800aaaa8800ffff0000ff000000ffff0000ff00000033333333333333333333333333333333ffffffff00000000ffffcccc00000000
  | 0, 5 => 0xffff0000ffff00000000ffff0000ffffffffffffff00ff000000000000000000ffffffffffffffffffffffff00000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0aa88aa88aa88aa88aa88aa88aa88aa88ffffffff00000000ffff000000000000ff000000ff000000ff000000ff000000cccccccccccccccccccccccccccccccc
  | 0, 6 => 0xffffffffffffffffffff0000ffff0000ffff0000ffff0000000000000000000055005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaffffffffffff00ff00cc00cc00cc00cc0000ff00ff00ff00fffffffffffffffffffff0fff0fff0fff0cc00cc00cc00cc0000000000ffffffff00000000ffffffff
  | 0, 7 => 0x33ff33ff33ff33fff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffffffffffff0000ffffffff0000000055005500550055004400440044004400ff000000ff000000cc000000cc000000aaaaaaaaaaaaaaaa880088008800880000ff00ff00ff00ffff00ff00ff00ff00aaaaaaaaaa00aa00aaaaaaaa88008800
  | 0, 8 => 0xffffff00ffffff00ffffcc00ffffcc00ff00ff00ff00ff00ff00ff00cc00cc00aaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaaaaaaaa00aa00aaaaaaaaaa00aa00ff00aa00ff00aa00fa00aa00fa00aa00cccccccccc00cc00cccccccccc00cc00aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0
  | 0, 9 => 0xffff0000ffff0000ffff0000000000000000ffff00ffffff0000ffff00ffffffff00aa00ff00aa00ff00aa00ff00aa00ffffffffffffffffcc008800cc008800ffffffffffffffffccccccccccccccccfff0fff0fff0fff00000000000000000aaa0aaa0aaa0aaa0a8a0a8a0a8a0a8a0cccc3333cccc3333cccc3333cccc3333
  | 0, 10 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8aaaaaaaaaaaaaaaaaaaaaaaa88888888ff00ee00ff00ee00cc00cc00cc00cc0000ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00fffffffffffff0fff00000000000000000cccccccccccccccc3333333333333333ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 0, 11 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0f0f0f0f0f0f0f0f0f000f000f000f00000ffff0000ffff0000ffff0000ffff0055555555555555554444444444444444f0f0f0f0f0f0f0f0f0f00000f0f00000ffffffffff00ff00cccccccccc00cc00ff00ff00ff00ff00cc008800cc008800ffffffffff00ff00ffffffff00000000
  | 0, 12 => 0xff0000ffff0000ffff0000ffff0000ffff00cc00ff00cc00cc00cc00cc00cc00fffffffff0f0f0f0ffff0000f0f00000aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00fffffffffffff0f0ffff0000ffff0000aaffaaffaaffaaffbbffbbffbbffbbff000000000f0f0f0f000000000f0f0f0f
  | 0, 13 => 0xffccffccffccffcc0000000000000000ffffffffffffffffff00ff00ff00ff0000000000000000003300330033003300ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff00000000ffff0000ffffffff0000ffff0000ff00ff00ff00ff00c800c800c800c800f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3
  | 0, 14 => 0xcccc8888cccc8888cccc8888cccc8888ffffffffffffffffcccccc00cccccc000000000000000000ccccccccccccccccffffffff00000000ffffffff0000ffffffffffffffffccccccccccccccccccccccffccffccffccffccffccffccffccfffffffafafffffafaaaaaaaaaaaaaaaaa0000000000ff00ff0000000000ff00ff
  | 0, 15 => 0xcccc0000cccc0000cccc0000cccc000055505550555055505550555055505550cccccc00cccccc00cccccc00cccccc000000000000000000cc00cc00cc00cc00ffffffff00ff00ffffffffff00ff00ff8888aaaa8888aaaa8888aaaa8888aaaaffffeeeeffffeeeeccccccccccccccccffffccccffffcccccccccccccccccccc
  | 1, 0 => 0xfffffffff0f0f0f0000000000000000000000000000000003333333333333333ffffffffff00ff00ffffffffff00ff00fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffccffccffccffccffffffffffffffffffcc88cc88cc88cc88ffffaa00ffffaa00aa00aa00aa00aa00ff00ff00ff00ff00ee00ee00ee00ee00
  | 1, 1 => 0xffffff00ffffff00ffffff00ffffff00ffffffffffff00000000000000000000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccffffccccffffccccffffccccffffccccffffffffffffffff3333333333333333ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fffffffffffffffff0f0f0f0f0f0f0f0
  | 1, 2 => 0xffff0000ffff00ffffff0000ffff00ffaaffaaffaaffaaffaaaaaaaaaaaaaaaacccccccccccccccc0000000000000000bbbbaaaabbbbaaaabbbbaaaabbbbaaaacc88cc88cc88cc88cc88cc88cc88cc8833ff33ff33ff33ff33ff33ff33ff33ff00ffffff00ffffff00ffffff00ffffffffffccccffffccccffffcccccccccccc
  | 1, 3 => 0xffccffccffccffccffccffccffccffccffccffccffccffccccccccccccccccccffffffff0000ffffffffffff0000fffffffffffffafafafaaaaaaaaaaaaaaaaaffffaaaaffffaaaafafaaaaafafaaaaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00cc00ff00cc00ffffffffaaaaaaaaffffffffaaaaaaaa
  | 1, 4 => 0xcccccccccccccccccc00cc00cc00cc00aa00aa00aa00aa00aaaaaaaaaaaaaaaaff00ff00ff00ff00ff000000ff000000ffffffffccccccccffffffffcccccccc0000ffff0000ff000000ffff0000ff00fff0fff0fff0fff0fcf0fcf0fcf0fcf0ffff00ffffff00ffffff0000ffff0000c0c0c0c0c0c0c0c0cccccccccccccccc
  | 1, 5 => 0xffff0000ffff0000cccc0000cccc0000000000000000000000ff00ff00ff00ffff00ff00ff00ff00ff33ff33ff33ff33ff00ff00ff00ff00f000f000f000f000ffffaaaaffffaaaaffffaaaaffffaaaa0f0f0f0f0f0f0f0f0f0f00000f0f0000ff00ff00ff00ff00fc00fc00fc00fc00ffffccccffffcccc0000000000000000
  | 1, 6 => 0x5555555555555555550055005500550055555555550055005555555555005500ffff0000fff00000ffff0000fff00000ffffffffffffffffaaaaaaaaaaaaaaaa33003300330033003300330033003300ff00ff00f000f000ff00ff00f000f000aaffaaaaaaffaaaaaaffaaaaaaffaaaaffffffffffffffffffffccccffffcccc
  | 1, 7 => 0xffffffff00000000ffff0000fafafafafafafafafafafafafafafafa00005555000055555555555555555555ff00fa00ff00fa00ff00fa00ff00fa00ffff0000ffff0000ffff0000f0f00000ffffaaaaffffaaaa0000000000000000fffff0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000ffff0000f0f00000
  | 1, 8 => 0xffeeffeeffeeffeecccccccccccccccc00003333000033330000333300003333ccccffffccccffffccccccccccccccccccffccffccffccffccccccccccccccccf0fff0fff0fff0fff0fff0fff0fff0ffccccccccccffccffccccccccccffccffaaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffaa0000ffff0000ffaa0000
  | 1, 9 => 0xffffffffccccccccffffffff00000000ff00ff00ff000000ff00ff00ff000000ff000000ff000000ffff0000ffff000033333300333333003333330033333300fff0fff0fff0fff0ccc0ccc0ccc0ccc0fffffffffffffffffffffffff0f0f0f0ffffcc00ffffcc00cc00cc00cc00cc00000f000f000f000f000f000f000f000f
  | 1, 10 => 0xffffffffcc00cc00ffffffffcc00cc00ff00ff00ff00ff00ff00ff0000000000cc00cccccc00cccccc00cccccc00ccccffffff00ffffff00cccccc00cccccc00ffffaaaaffffaaaacccc8888cccc8888fffffffffff0fff0ff00ff00ff00ff00ffffffffffffffffffffffffccccccccfffffffffff0fff0fffffffffff0fff0
  | 1, 11 => 0xff00ff00ff00ff00ff00aa00ff00aa00ffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00000000000000000000000000ffffffff
  | 1, 12 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffff33003300330033000f0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aa00ff00ff00ff00ff0000000000000000ffffaaaafafaaaaaffffaaaafafaaaaaccccccffccccccffccccccffccccccffff00cc00ff00cc00ff00cc00ff00cc00
  | 1, 13 => 0xffffaaaaffffaaaaffffaaaaaaaaaaaa00003333000033333333333333333333ff00ee00ff00ee00ff00ee00ff00ee00ffffffffffffffffccc0ccc0ccc0ccc033333333333333333300330033003300ff00ff00ff00ff00ffffffffffffffff33332222333322223333222233332222ffffffffffccffccffffffffffccffcc
  | 1, 14 => 0x332233223322332233223322332233220033003300330033333333333333333300cc00cc00cc00cc00cc00cc00cc00ccfffffcfcfffffcfcccccccccccccccccffff0000ffff0000aaaa0000aaaa0000fffcfffcfffcfffcccccccccccccccccffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000
  | 1, 15 => 0xfffffffff0f0f0f0ff00ff00f000f000ffffffffffffffffeeeeeeeeeeeeeeeeccffccccccffccccccffccccccffcccc00ff00ff00ff00ff00cc00cc00cc00ccaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffcccccccccc00cc00
  | 2, 0 => 0xff000000ff000000ff000000ffffaaffaaffaaffaacc88cc88cc88cc880033003300330033003300330033003333333333330033003333333333003300ccccccccc8c8c8c8ccccccccc8c8c8c8cccccccc00000000ccccccccccccccccffffffffff000000ffffffffff000000ccccccccccc0ccc0ccccccccccc0ccc0
  | 2, 1 => 0xffffffccffffffcccccccccccccccccc0000000000000000ff00ff00ff00ff00ffffffffffccffccccccccccccccccccffffffffffffffff00ff00ff00ff00fffff0f0f0fff0f0f0f0f0f0f0f0f0f0f055445544554455445544554455445544ccccddddccccddddccccddddccccddddffaaffaaffaaffaaeeaaeeaaeeaaeeaa
  | 2, 2 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0aabbaabbaabbaabbaabbaabbaabbaabbff00f000ff00f000ff00f000ff00f000ff00ff00ff00aa00ff00ff00ff00aa00ffaaffaaffaaffaaffaaffaaffaaffaaffccccccffccccccccccccccccccccccffffffffff000000ffffffff00000000cc00cc00cc00cc00cccccccccccccccc
  | 2, 3 => 0xfffffffffcfcfcfccccccccccccccccccccc0000cccc0000ccccccccccccccccccddccddccddccddccddccddccddccddffff0000cccc0000ffff0000cccc00000000ffff0000ffffffffffffffffffffffffffffcccccccc0000000000000000ffff0000ffcc0000ffff0000ffcc0000fffffffffcfcfcfcfffffffffcfcfcfc
  | 2, 4 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffff0000ffffffffffff0000fffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffffaa00aaaaaa00aaaaaa00aaaaaa00aaaaff00ff00ff00ff0033003300330033008888888888888888ccccccccccccccccffffffffffffaaaaaaaaaaaaaaaaaaaa
  | 2, 5 => 0x33303330333033303330333033303330ffffffffffffffffc8c8c8c8c8c8c8c8fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffff0f0fffff0f0000000000000000000000000000000000000ffff0000ffffff00ff00ff00ff00fa00fa00fa00fa00fffffffffffffffffcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffff
  | 2, 6 => 0xffff0000ffff0000000000000000ffffffffffffffffffccffccffccffcc55555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaffcccfcccfcccfcccfcccfcccfcccfcccf00ff55ff00ff55ff00ff55ff00ff55ffcc008800cc008800cc008800cc008800ffffffffffffffffcccc8888cccc8888
  | 2, 7 => 0xf0f0fffff0f0fffff0f0fffff0f0ffff00000000000000005555555555555555ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffcffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaffffaaaaffffaaaaffffaaaaffffffffffffffffffff0000ffff0000ffff
  | 2, 8 => 0xffffffff00000000ffffffffffffffffffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaff000000ff000000000000000000000000000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaf0f0f0f0f0f0f0f0ffffffffffffffffffaaffaaffaaffaa0000000000000000
  | 2, 9 => 0xffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff00000033330000333300003333000033330000ffeeffeeffeeffeeffeeffeeffeeffee00000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0faaaaaaaaaaaaaaaaffffffffffffffffffaa0000ffaa0000ffaa0000ffaa0000
  | 2, 10 => 0xffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaaffffffffffffffffff000000ff000000ffffffffffffffffffffffffff00ff00000000000000ffff000000000000ffffffffccccffffccccffff0000ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafa
  | 2, 11 => 0xffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000ffffcc00ffffcc00ffffcc00ffffcc00ffffffffffffffffcccc0000cccc0000fffffcfcfffffcfcfffffcfcfffffcfcfffffffffafafafafffffffffafafafaffffffffffffccccffffffffffffcccc
  | 2, 12 => 0xffffff00ffffff00ffff0000ffff000000005555000055550000555500005555fff00000fff00000fff00000fff00000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffccffccffccffccff00ff00ff00ff0000550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaa
  | 2, 13 => 0xfffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefffffffffffffffffffff0f0fffff0f0fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffff00ffffffffffffff00
  | 2, 14 => 0xffffffffffffffffffffff00ffffff00ffcc0000ffcc0000ffcc0000ffcc0000fffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffffffcccc0000ffffffffcccc0000ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0xc0102c02005018280e010028200e0902801406020481400a08038180a045
  | 6, 0, 0 => 0x68060c038240ac00060240a1e0b0018000c038600a1d00300018070582438006000300e0b0486c00c000d0300e0b0485d8000c0c8602e160030001807058180a156000300e0b0a04c00c000601c1606028118000c0382c0c120230001807088240a0060004018070481400c000601c1205078018000c0382c1c050030001807058241a006
  | 6, 0, 1 => 0x300e2c0481400c000d0300e0b048158000c0382c122b0030001802058240a006000a8520b1404800c000d0300e0b048498000c038184e0502300018260c82c2e0060000c14070481400c000601c1609128018000c0389012050030001807058343a006000300e0b0488c00c0006088161210801800200382c120500300018070587c0a006
  | 6, 0, 2 => 0x3016090085800c00060dc1609028d98000b048142c300030001807058246a006000300e0b048d000c000601c163302801800320601c160602b0001807048043c006000300e0b1881400c00038240a1e180018001a0608816280930001807048601a0060001c32180b8c000c00060641628028bd8000c0382c0c05173000062d038240a006
  | 6, 0, 3 => 0x30440b2104800c000601c1609208018000c058242e160030001807200240a006000300e0b028fc08c000601c12170f0018000c038f81205003000063d1b86450056000681807058143ac000601c160606811800071502c120500300018070582478006000300e0b1d80400c000601c16091d0018000c038e4162802b00018070582470006
  | 6, 0, 4 => 0x30320b2401400c000601c32110b8018000c2382c7605003000200c038642e0060003016090285800c000602c12120b0018000c038240a1e00300018072302c2e006000681807058241ac000601c12120f0018000c0382c1245003000340c038243005600030440b0a11000c000183012050b0018000705824023000300018072182c50006
  | 6, 0, 5 => 0x300e0b0491000c00018dc9e19140158000c0382c0c3a023000180b028742c0060003016280913800c000382c120518001818072682c98050038001807028743c0060001c1609090c000c00060881614090018000c1102c9612003000060c0382402006000300e0b0301494c000382c1217180018000c0382c12490030001822140483c006
  | 6, 0, 6 => 0x300e060287808c000601c16280294d8000c1302c1205003000060c038500a526000200e190301400c00018300e09028018000c0382c021d0030000e0b02874600060003016090685800c000601c320b02945800030601c12120030001807048343c0060003012180285800c000601c1609280018002a2682c5005003000060c038242e006
  | 6, 0, 7 => 0x300e0b0a014a4c000601cbc090280180007048600a30003000180b14014ba006000300e0b0497000c000601cb609028018000c0382cb4120030001807059640a0060000cb0070a01400c000601c9a0b2b8018000c0382c1212003000180705824ac0060003016060285808c000601c1655028018000c1102c120500300018070c05ca8006
  | 6, 0, 8 => 0x300e0b0498c00c000601c16120e8018000316988322802b0000e0b030146004600068180b048142cc000601c1227028018001a0601c12050f3000180705824c2006000300e090298000c000601c16092f8018001a0601c32180bb000060c038143a0060001c1609068c000c000601c16170e8018000a0601c160100300018070486002006
  | 6, 0, 9 => 0xc18070301408c000d0300e0b048058001a0382c120518300018070486024006000300e0b3087400c00061a8320b14015800030601c120d0030001822058a0c6006000300e0b3481400c000601cd009028018000c3382c50050030001807048602e006000300e0b3304800c000601c16050e8018002d03994322802b000180705824c8006
  | 7, 0, 0 => 0x1d00e19058a00a007000300e19059cc0a0070001c1672029506000700030320b0a0342c007000300e19058a0e2007000300e0b14048e0007000304419140143c007000300e190592c0a6f7000001807058241a0060006818070c8a0300570000c18070c85024007000300e6e140143c047000300e1905814da007000300e0b09084a800700030d80b14014d600700030320b258342c007
  | 7, 0, 1 => 0x30320b3e8142c0070006818070c82cf8057001ec1807058a02400700068060c038640a217000306e19058a0a000700030320b141e82c007000300e19059e40a007000303205108782c007000300e19059e02400700030320b3b8142c00700030dc0b140142c047000304c190592c0a007000300e0b030240a007000300e19059d80a0070006818070c9d40a1e7000300e0b02884a8007
  | 7, 0, 2 => 0x300e1905a0c0a007000300e19059e00a007000300e1905a080a007000300e190592cac007000300e19058a10200700068060c038a00a547000300e0b4012c0a0070000c5a070c8a01a0070003050050f1502c0070003044190592c0a007000681819059d40a167000b41807058240a007000300e0b3f8240a007000300e6e0592c0a047000300e19058a0fc007000300e140287800047
  | 7, 0, 3 => 0xc188b0c9fc0a007000690a0c0382c5012700030325b140142c0070001c320b1414060007000304419058500a0070006818070c82c0a8a7000300e4b02878a8007000300e6e058500a047000001807058180a04600030161402858000470000c18070ca240a007000300e19440a00a8770001c320b02a18600070021418070a0143c007000300e1905818740070001d080b0a01460007
  | 7, 0, 4 => 0x3120070c82c0a007000300e192f12c0a0070001c320b0481460007000311e29140143c0070001c324b0c01460007000306e19058a00a8e7000300e190592cb80070006818070c82c2421700030164b029502c007000300e192d92c0a007000300e1402878a80070001c3228068786000700030320b4681518007000300e28048600a00700214180b0a0142c00700030325e140142c007
  | 7, 0, 5 => 0x30320b140149c0070026018072682c50007000300e0b140241a0070006818070c82c0a217000306e19058a01a367000301614029502c007000312e19058a00a0070006416280685860007000300e0b14258a8007000681807058a0245470000c18070c92c0a957000300e19058a1280070000c18070ca4c0a007000300e190582402007000300e0b02a4800047000311e0b1401522007
  | 7, 0, 6 => 0x30322802858c0007000313e0b0a0142c007000300e194f0143c007000311e290592c0a0070000d3a070c8a00a0070000c18070c8a138007000681807058a00a547000300e194d82c50007000300e0b140aca80070000c5a070c81442007000300e0b4d0240a007000300e99058a00a00700030320b1417c2c0070001c320b25834600070000c1807140d0a80070021418070581524007
  | 7, 0, 7 => 0x300e650c8a00a00700030320b14015460070006818070c92c0a1e70001cdc0b1401460047000300ea2058240a0070000c180739014a8007000300e1925814c0007000300e0b02a48a80070001c320b0a034600070000c5a0714014a800700031420b14014a8007000681819140143c167000300e190592cbe0070006818070c82d400570000c18620c8a00a007000300e19059c81a007
  | 7, 0, 8 => 0x680e19059d40a307000300e190a014c0007000300e191401554007000300ea90592c0a007000f418370c82c50057000300e0b140180a0470001c320b3e81460007000300e190592c0aa87000300e0b53814000470006818070c82c50a670001c3205108786000700030320b4f0142c007000300ea5058a024007002901807058240a007000311e29058500a0070001c320b3b81460007
  | 7, 0, 9 => 0x300e29140483c007000300e190592cc6007000300e0b0481442007000300e0b560a024007000306e1905814423670006416051085860007000315607058240a00700214180705a9c0a00700030320b141902c007000300e19058d442007000300e19058d042007000300e190585d0c0070006818190592c0a1670001c50050f150600070006818070c8500a1e700030320b1418c2c007
  | 7, 0, 10 => 0x2c50052a058600070001c325b1401460007000681819058500a167000304419058a088007000300e0b140d4a8007000300e0b140d0a8007000300e190592cc80070000c18070c8150c00700031601905abc0a007000300e0b140155c047000300e0b14049220070000c1807420500a007000300e0b390500a00700000340c0382c120560001c1614028c000047000300ead0592c0a007
  | 7, 0, 11 => 0x300e19258602e00700030c419058a00a00700030520b140482c007000300e0b04ad00a007000300e0b2b814a8007000300e0b53814a8007000300e19030143c0070001c325e1401460007000300e1902acc3c0070000c18070c8a0a0007000300e0b39048a8007000300e84590a00a007000300e19058a138007000300e19058a162007000306e0b14014a8367060dc0e19058180a008
  | 7, 0, 12 => 0x1c5419058144200700030320b02acc2c007000300e4b048143c0070000c18070c8240a007000300e0b39014a8007000300e290592c24007000300e19058a168ba70003172b80c8a00a007000300e6e058240a007000300e190581968057000300e19058a16e0070006818070c82c502b7000300e19058a16c007000300e19058242e0070001c164b02950600070000c18b50c8a00a007
  | 7, 0, 13 => 0x300e290585024007000300e19058490c0070001c540b14014a800700214180705850880070023c520b1401460007000300e4d5f02c500070000c1819140342c007000300e19058a17a007000300ebc058a00a0070000c18bb0c8a00a0070006818070c82c0a9270001c16140295060007000300e193412c0a00700030320b030142c007002141807059082400700068062d0386450057
  | 7, 0, 14 => 0x300e19058a0a0007000300e192586024007000300e0b21014a80070000c18070c8501a007000306e19058a00aba7000300e0b06884a8007000300e19058150c007000300e19058a182007000680e19140143c307000300e0b04814003670001d3e0b0a01460007000318019058a00a0070001c320b140157e007000311607058240a0070000c18070c92c1a00700030164b048142c007
  | 7, 0, 15 => 0xc18070c9f40a0070006818070c82d4e057000300ec3058500a007000300e0b3a814a8007000300e1905b080a007000681807058a0120570003032280c0142c00700068320b140142c307000316a19058a00a0070000c18070c9dc0a0070000c1807370a00a0470006818070c82c503570006818070c82c50347000300e0b0a014006f70001c320b4f01460007000300e190582424007
  | 7, 1, 0 => 0x300e460592c0a0070000c1819028842c0070006818070c82ce4057000300e0b0a01590007000317619058a00a007000300e1905b1c0a00700068060c03864ea05700030320b3f8158c007000300e19059e01a007000300e19058240a00700030320b628142c007000680e190592c0a307000300e4d0581442007000300e0b62014a8007000306e29058a0240070006818070c82cae057
  | 7, 1, 1 => 0x300e6e058a024047000300e1905815980070000c1807058240a0070001c520b1404860007002141807140483c007000680e2a0c82c50057000300e19258141e0070000c1828029502c007000300e0b2585ca8007000300e1905b2c0a007000300e19059680a0070032818070c8a00a877000680e19058500a3070000c7a070c8a00a0070000c18070a01400047000300e1905b240a007
  | 7, 1, 2 => 0x300e6e058a00a0470006818070c82c1a2170006818070c82cea12700214180b140482c0070001c320b03014600070001c320b02acc60007000300e0b048142c007000300e19258440a0070000d9e070c8a00a00700030320b02a282c007000304419058a0240070000c180725814a8007000304c19058a00a007000300ece058a0240070004018070c92c0a007000319a19058a00a007
  | 7, 1, 3 => 0x3441807058240a00700340060c038500a0070006818070c82cea0570001c164b04814600070000c188f148a00a007000300e6e2f0a00a047000681807058a01a547000300ead058150c007000300e0b0a048000470021418070592c24007000300e0b400a00a00700030320b090842c0070006818070c82c840570000c18070a014a8007000300e19058150c957000300e2809078a8007
  | 7, 1, 4 => 0x300e0b41814a8007000300e0b3c014a8007000300e0b0a014000470021418070585024007000300ed6058500a007003401807590a00a00700030320b6a8142c007000300e1905b500a0070000c18074f8500a007000300e1905b4c0a00700030320b028842c0070000c1807690a00a007002141822058500a007000301628091502c007000300e19059c868007000300e0b2582402007
  | 7, 1, 5 => 0x311e29059f40a007000300e0b25814a8007000300e190592c3600700068060c0c8a00a167000300e0b0a048a8007000300e19340150c0070006818070c82c961770000c0e1914015b00070000c18070ca780a0070001c32280c01460007000300e19058a0b8007000dc5419058a00a367000301628029502c0070000dae070c8500a0070006818072682c50057000300e0b25848a8007
  | 7, 1, 6 => 0x800e190592c0a007000300e0b578240a007000306e07058240a007000300edf058a00a00700068060c038649605700030324b028782c00700031bc19058a00a007000300e19058143a007000300edd058a00a007000311e29058a024007000300e1905b700a0070000018070c8602e006000300e1905a5042007000300e0b0a0142a007000300e0b1436ca800700031b40b14015b2007
  | 7, 1, 7 => 0x300e88058240a007000300e19058a1ce007000300e1905815cc007000311e29058a00a0070006818070581442547000300e6e05a780a0470006818070c8a0241e7000300e1914015ca007000300e0b14015c8007000300e0b0a01400e370000c18e20386450007000300e1914048c0007000001807048143c006000300e1905b840a007000300e0b0a014a8007000300ee0058a024007
  | 7, 1, 8 => 0x1c320b02a2860007000300e29058240a0070000c1807148a024007000300e190592c4a00700000180b048142c006000300e1905a7824007000300e84058240a0070000c5a070c8a00a877003a01807058500a007000300e191212c0a007000300ed2058a00a007000306e4f0c82c50057003401807058500a00700068060c0386428057000300e19059980a007000303214028782c007
  | 7, 1, 9 => 0x1c320b0908460007000300e1905bb00a007000300e1905a780a007000300e1905815d6007000300e190c0150c0070000c18070c8180a007000300ea9058a00a0070006818070c82c96127003a81807058500a0070000c18070c81566007000300e1905815d20070006818070c82cf0057000300e0b44814a8007000300e0b39034a8007000300e6e058a0c8047000681819058a024167
  | 7, 1, 10 => 0xc1807258240a0070000c5a19140142c0070001c162809150600070006818070c82c96057000300e0b048ec0a007000300e190592c560070006818070c82c28127000300ead058a00a0070026018070c82cee00700031de070c82c50007000300e1905815dc007000300eed058a00a007000300e0b258242e007000681819058a00a16700030320b140ac2c00700031160b3f814a8007
  | 7, 1, 11 => 0x300e1905815ec007000300e0b39015ea007000300e1905bd00a007000315619058a1e6007000300e1905bc80a0070000c5a070c92c0a007000300e19048600a007003c418f00c82c5005700031c4070c82c50007000300e0b1a084a8007000300e0b25814a8957000300e19058350c007000300e191612c0a007000300e0b49814a800700030320b02a482c007000300e6e058a00a2e7
  | 7, 1, 12 => 0x306e19140143c367000300e0b0a014002e70000c5a070c8500a007000300e19058a1f2007000300e1905be00a0070006450050f058600070000c18070c8a00a527000300e0b142c4a8007000300e19140d43c007000300e190581824007000c818073702c50057000300e19140d03c007000300e190584966007000b40e19058a00a877000300e1905815ee0070006818070c82c28057
  | 7, 1, 13 => 0x30320b140d02c007000300e19058180a007000300e0b2582424007000300e190581566007000300e1905bf40a007000306e19059e00a3670001c324b0287860007000311e29058a0c6007000300e19058241a007000300e19340a00a007000300e19258601a007000300e0b25815f8007000300e28048143c007000300e19058a1f600700031161905abc0a007000300e197d0a00a007
  | 7, 1, 14 => 0x306e190592c0a36700068188b0c82cfe05700064164b02858600070001c32140287860007000300e190592c6a007000300e190592c6800700030320b2b8142c00700030320b538142c007000c81807058500a007000300e19390143c007000301628048142c007000300e0b14110a8007000311e07058240a0070006818070c82d12057000300e0b7f0240a00700030320b140d42c007
  | 7, 1, 15 => 0x6818070c82e04057004041807058a0240070000c18070cc000a0070006416140285860007000300e19058506a007000300e190585068007000680e19058a0243070000018070582402006000300e0b04814000470000cb0070c8a00a00700030320b390142c007000000e0b04814600060001c5419140143c007000300e197f8a00a0070003156070c82cae007000300e0b258240a007
  | 7, 2, 0 => 0x300e190581608007000300e0b14140a8007000300e19058a00a5270000c18070cc0c0a007000304419058a01a007002141807058240a007000a8320b140142c0070000c0e4f0c8a00a007000300e6e058a01a047000300e0b02a18a8007000300e19058180a047000300e0b048500a007000306e19058500a3670000c18070c81514007000300e1905940420070006818070c82d26057
  | 7, 2, 1 => 0x300e0b04814a80070000c180714048a8007000300e4b0c014a8007001601807058500a0070001c320b02a486000700030320b068842c00700031b40b140482c007000300e1905b140a007000300e0b0a0160a007000300e46058a00a007000311e22058a00a007000300e2806878a80070006818070c82cea0d70001c54190592c0a0070000c18070c84842007000681807058a068547
  | 7, 2, 2 => 0x2141822058a02400700030320b3a8142c007000300e190309c0a0070006818070c82c50447000301628069502c007000300e19058950c007000681807059c80a547000308e07058240a007000300e19140141e007000300e0b0481400957000300e0b1405ca80070001c5419058500a00700030320b210142c007000300e191f12c0a007002601807058240a007000300e0b0a03400047
  | 7, 2, 3 => 0x300e0b0a034a80070001c320b140d4600070001c320b140d060007002141807059f40a007000300e6e0581442047000309a0b140142c007000300e0b258240a957000300e1905c180a007000300e192012c0a007000300e192585c3c007000300e29058a0c6007000300e0b25834a8007000300e19140440a007000300e9f058240a007002141807058501a007000300e4d140143c007
  | 7, 2, 4 => 0xdae070c8a00a007000300e190592c820070001c320b2b81460007000300e0b3b814a8007000300e0b14024020070001c320b5381460007000311e29058a01a00700030320b2585c2c007000300e4d0592c0a0070006818070c82c0a867000300e0b840240a0070001c1628048146000700030520b140160e0070006818074202c28057000dc320b14014603670003044190581442007
  | 7, 2, 5 => 0x6818070c8a01a1e7000300e4d058500a007000681807059d40a5470001c320b3901460007000300e1914034c00070000c1819258142c007000300e0b3e814a8007000300e0b258143a007000001807058242e006000300e19858a00a007000317207058240a0070006818070c82c5050700030440b14014a8007000300e19058a214007000300e0510878a8007000300e1905c240a007
  | 7, 2, 6 => 0x300e1905a781a0070000c18190a0142c007000300e190592c8a007000a83229058a00a007000300e0b1401618e370006818070c82c1205700068060c0386450127000301605109502c0070006818070c92c30057000303228090782c0070000c5a370386450057000300e84058180a007000300e22058a02400700000060c038240a006000300e0b390d0a8007000300e4d058a168007
  | 7, 2, 7 => 0x300ebe058240a0070006818cd0c82c5005700030320b258482c0070001c320b068846000700030320b3c0142c007000300e1905c3c0a0070006818070c82c960d7000300e5e14014a8007003a818078702c50057000300e5b14014a8007000681819058a01a167000300e19258483c007000300e193c0143c007000300e0b14014a8007000300e1905c340a0070006818070c82c50177
  | 7, 2, 8 => 0x6818070c82cee05700030320b258142c00700030320b0a0482c007000300e19058a04a0070001c320b3a81460007000306e19058a0a0367004440e19058a00a0070001c162806950600070006818070c82c280d7000300e0b0a014e000700000180705824240060006818070c82e20057000311e2905814420070000c18070c81524007000306e4d058a00a007000300e0b048150c007
  | 7, 2, 9 => 0x681807140143c547000300e19058356600700030320b0a0142c0070001c9a0b1401460007000300e2802950c0007000300e19058a12c007000300e4b048600a007000300e6e058a00a4a7001ec1807058500a0070006818070c82cfa057000001807058240a006000300e0b1417ca80070006818220c82c500570006818070c814421e7000300e0b4f0500a007000300e1902884c0007
  | 7, 2, 10 => 0x300f14058a00a007000300e1905a7838007000300e0b4f014a80070034418070c82c2e0070000c1807140240a007000300f13058240a0070000c18370c8a00a3670001c320b2585c60007000681807058500a0470000c18070c8a06a0070000c18070c8a0680070000c5a070c8a0240070006818190581442167000300e0b140242e007000300e1905c480a007000300e19058181a007
  | 7, 2, 11 => 0x300e0b1418ca800700030320b448142c0070046018070cc5c0a007000690a0c0382c28057000001822058a0240060006818070c97850057000314219058a00a007000300e19058a22c007000300e0b0a014004a70000d3a19140142c007000300f15058a02400700068180b14014a81670000c18070c95c0a0070006818070c96c50057000300e0b258241a0070000c18070ca9c0a007
  | 7, 2, 12 => 0x300e2905848420070000c18070cc7c0a0070006818070c82e3c057000300e1905c740a00700031171c0c82c0a007000300e0b03014000470001c16051095060007000300e19058147e0070001c322809078600070046c18370c82c50057000300e0b14190a80070000c18070c9c80a007000300e190592c0b1a70006818070592c0a547000300e990592c0a007000323219058a00a007
  | 7, 2, 13 => 0x6818070c82e4205700030320b258142c9570006818070c82c505f700030320b498142c007000300e19058a240007000300e1905abc2e007000300e0b1402424007000300e281a078a8007000306e19058a02436700068188f1482c500570006416280905860007002141807058180a007000681807058500a547000300e6e05a9c0a047000680e19058a01a307000300e0b14015f8007
  | 7, 2, 14 => 0x300e0b02acca8007000300e0b7e814a8007000300f27058500a007000300e190581514867004981807058240a0070000c18070c83442007000300e19058a0680070006818070c8a00a6070006818074f82c28057000300e0b14048d60070049418b80c8a00a007000300e19920a00a00700030320b1448c2c0070001c320b2584860007000300e1905816440070001c320b3c01460007
  | 7, 2, 15 => 0xc18070c9d40a0070006818070c82d3c057000300e0b258d0a8007003a8340c0382c280570001c320b0a048600070000c180714034a8007000300e7202878a8007000300e0b030500a047000306e192d8a00a367000300f29058240a007000300e19059c824007004a018070c82cea057000300e0b140240a0070003016281a1502c007000300e0b03014a8007000306e19058a00a367
  | 7, 3, 0 => 0x6818070c82c50647000316007058240a007000300e1905c7c0a007000300e0b0a0d0a8007000300f2d058240a00700030320b141102c007000301672029502c0070006818070c82c50637000300e0b048143a007000306e19058a00b2c700030320b1401656367000300e19059c80a007000001807058143a006000300f2a058a00a007000300e19058a026007000300ea5058500a007
  | 7, 3, 1 => 0x300eda058a024007000300e19141403c007000300e4d05cc40a007000300e1905cc00a007000300e280c014a8007000680e0b14014a8307000300e19058165e0070000c18070c92c2e0070001c54192d8a00a007000300e1902a183c007000300e0b560500a007000300e1905cb80a007000300e190592c88007000304419059080a007000680e1905814423070000c1807268a00a007
  | 7, 3, 2 => 0x6818070c82c0c0570006818070c82c0ab3700030320b141402c0070000c180702884a8007000300e19048143c0070022c320b3f81460007000b40e1914014c0007000681807058240a007000300e4d059dc0a007000300e19059e0a000700030320b02a182c007000300e1905ccc0a00700031080b0a0142c0070006818071482c50127000300e0b14016640070001c320b4481460007
  | 7, 3, 3 => 0x30320b1405c2c0070021418070584842007000300e19258343c007000300e19058a26a0070006818070592c120570001c320b258146095700030320b048142c0070000c1819140482c00700030324b0c0142c0070001c320b4981460007000300e19058a268007000300e190592ca000700068060c03864500d7000300e1905b100a007000303228068782c007000300e0b4f0240a007
  | 7, 3, 4 => 0x281807058240a007000300e0b140143a0070001c16281a150600070000c18070c92c2400700030320b1401671377000300e1905850a00070000c18070c9e00a007000001807048600a006000300f36058240a007000300e0b02a28a8007
  | 8, 0, 0 => 0x3864162802950600080601c3288058a0240080000c18070c8500a007000300e0b02884a8007000300e19140483c007018300e191445c0a008060dc0e19058a024008062e40e19058500a0080000c18070c92c0a0070601e7419058a00a0080601c320b140158c008520300e19058a01a008018300e1914014c00080606416289c8142c0080386416280a01460008018300e19148a00a008
  | 8, 0, 1 => 0x300e19059e00a0070601c320b258150c0080601c32be0592c0a0080601c3229058a024008062ac0e195f02c5000800030320b140482c007428300e19058a0880080601d0819058a0240080601e7619058a00a008060dc0e192d8a00a008038641628028c0009580622c0e19059fc0a0080601c320b142bc0a008060657c0b140142c008060dc0e19058a00a0080006818070c82c500d7
  | 8, 0, 2 => 0xd0b418070c82c500580601c320b140167c0080601c32be058a1680080d0300e19058a0fe0580601e2619140143c0080601c3229058a00a0080601cdc19058a01a00800030320b140142c007064f40e19058a00a0080601c169a14014a8008062e46e19058a00a008940300e19058a00a0080601c320b1401656008000300e190592c2400703a7c320b14014600089e0300e19058a00a008
  | 8, 0, 3 => 0x601c320b14014014085c81c320b1401460008060667e0b140142c0080601c32c3058a00a0080601c320b1401670008520300e0b14014a80080601c320b258a02e0080644c320b140142c008018311e070c8a00a0080601c320b14014008e80601c320b258240a0080601c320b14014006f8000300e190592c0a007000300e190585024007520300e1905814420080601c320b14014c0008
  | 8, 0, 4 => 0xa08300e19058a00a008000681807058a00a5470601c162802884a80080601d0819058a0be008018300e191401400048062ac0e0b14014a80080601c330e058a00a0080601cdc0b14014000480601c320b14015900080006818070c82c0a217018300e19258a00a0080601e26190592c0a0080601c320b1403400368062ac0e1905814420080622c0e19058a01a008000300e19058500a007
  | 8, 0, 5 => 0x311619059fc0a0070d0300e1905a68500580601c16285a014a80085203116070c82c0a0080623c0e19058a0240080601cdc190581442008930300e19140143c0080623c0e19059f40a0080601c320b1401618008000300e1905a240a007428300e6e058a00a0080601c320b5a014420080d0300e19059d40a008018300e19140500a0080601e2619058500a008808300e19058a00a008
  | 8, 0, 6 => 0x65140e19058a00a0080601c320b14014014487886818070c82c500580001c320b14048600070601c320b1401686008065080e19058a00a008018300e1914014a80080623c0e19058a00a0080601c320b7f0a00a0081e8300e19058a00a00893030320b140142c00806368320b140142c0080601c320b258a024008038657c0b14014600080601cdc0b14014a80080601c320b3c0a00a008
  | 8, 0, 7 => 0x18300e9f0c8a00a0080601c33290592c0a008428304419058a00a0080601c320b258a00a008018300e19058a01a0080d29018070c82c500580601c320b02884003686800c18070c8a00a008a38300e19058a00a008000300e190592c0a957930300e190592c0a0080622c0e190581442008000300e1905a4c0a007018300e1914014009580601c320b14048000480601e8c19058a00a008
  | 8, 0, 8 => 0xd0300e19058a00a2180d03156070c82c50058060665a0b140142c008a486818070c82c500580601e261905a4c0a0080d0300ef00c82c50058930300e19058500a0080601c162802950003680601c320b140342c0080601e9019058a00a0080601c320b1401400048000300e0b140d0a80070622c0e0b14014a8008428300e19058a0240080601c32d6058a00a008678300e19058a00a008
  | 8, 0, 9 => 0x601d3e19058a0240086500c18070c8a00a0080601c320b14014a80080d0300e19058a1680580183172070c8a00a0080601e9819058a00a0080601c320b1401400a88000300e0b39014a80070601c320b140142a0080d0300e19140143c008062c00e190592c0a0080601c320b14048a80080601c320b14016960080601c332d0592c0a00803c4c320b14014600080601c320b1401694008
  | 8, 0, 10 => 0x601d3e19058a00a008000300e84058500a007740300e19058a00a0080d0300e190592c0a0080601c320ba78a00a008018300e1905814420080601c334e058a00a0080601c320b14015b0008680300e19058a00a0080601c320b028869a008930306e19058a00a0080601c4419058a00a0086b8300e19058500a0080d0300e6e0c82c500580601c320b1401400e380d030320b140142c008
  | 8, 0, 11 => 0xd0300e19058a00a368062e40e19058a0240080601c320b4f01400048060dc0e19058a01a0080601c320b14016a60080d0300e19058500a0080d03116070c82c50058000300e19058a0a0007065480e19058a00a0080601ea219058a00a0080601c3350058a00a008018300e0b14014a80080623c0e19058a0c60080601c320b028842c0080601c320b1401400ba8000300e19058150c007
  | 8, 0, 12 => 0x601cdc1905a9c0a00806064168d140142c008650300e19058a00a0080601c3229058a01a00800030320b140342c0070601d0819058a01a008aa0300e19058a00a008000300e19058240a0070000c18070c8a0240070601c3288058a01a008000300e19258600a0070601e6c190592c0a008018300e195f0a00a008000300e19140343c0070601c1628029502c008750300e19058a00a008
  | 8, 0, 13 => 0x300e19059dc0a007000300e6e058a00a047060dc0e19058144200816830320b140142c0080606416283f8142c008018300f130c8a00a008000300e19058501a0070601e3819058a00a0080601c320b14014002e80601c3355058a00a0080601c320b144e40a0080623c0e29058a00a008168300e19140143c0080601c167214014a8008038665a0b1401460008000300e190592c1a007
  | 8, 0, 14 => 0x601eae19058a00a008ab0300e19058a00a0080601c328805814420080d0300e19058a00a168060dc0e0b14014a8008190300e19058a00a008000300e19059f40a0070d01c320b14014600080601c320b140150c0080601c320b030500a008000304419058a00a007168300e190592c0a008000300e19028843c0070601c320b259fc0a0080d00c18070c82c500580601c3315058a00a008
  | 8, 0, 15 => 0x601c320b140240a008000301628029502c0070601d080b14014a8008061b00e19058a00a0080601c324b140600a008ac80c18070c8a00a008062ac0e4d058a00a008000300e0b0a014000470601d100b14014a80080601c3229058144200800030320b028842c0070601d08190581442008168300e19058500a008ac0300e19058a00a008000300e2802878a80070006818070c82cea057
  | 8, 1, 0 => 0x520300e19140143c0082c0300e19058a00a0080601d860b14014a80080601c320b140160a00806064169a140142c0080601c320b258a01a0080601c333f058a00a008065680e19058a00a0080601d08195f0a00a00806064162802859b2008000300e0b25814a80070601c320b14014d6008002141807058500a0070623c0e19058a01a0080601c320b140160e0080601c520b14014a8008
  | 8, 1, 1 => 0x300e1914014c0007065700e19058500a008000300e9f058500a007062ac0e19140143c008428300e19058a01a0080d0306e070c82c5005852030320b140142c008018300e19968a00a0080601c320b1456c0a0080601c9e19058a00a008018b40e19058a00a008000311e29058a00a0070601c320b4d12c0a0080601c320b1403400048000300e0b0a014a80070001c320b1403460007
  | 8, 1, 2 => 0x623c0e190581442008000300e1905a780a007062ac320b140142c008b00300e19058a00a0080d0300e19058a0ea0580d0300e194402c50058428311e07058a00a0080601c162802c30a8008520300e190592c0a008ac8300e19058a00a0080386416283f81460008930300e19058a0240080601c320b14014015f80006818070c8a00a1e70601ebc19058a00a0080601c320b14014015d8
  | 8, 1, 3 => 0x601c3329058a00a0080623c0e0b14014a80080d00c18070c8a00a0080601cdc19140143c008062ac0e190592c0a0080601c16280a01400048520300e19058500a0080d0300e191482c500580601c320b14016c20080601db419058a00a008000681819058a00a1670d0300e840c82c50058060641628028842c0080601c32285a0143c0089406818070c82c500580601c320b14034a8008
  | 8, 1, 4 => 0x1c162802950600070601c320b25ad00a0080006818070c82c28057061b8320b140142c008062ac0e19058a168008062ac0e19058500a0080601c164b14014a80080601c324d058a00a0080601c320b0288400048428300e0b140500a00806064162802859180080606416285a0142c0080001c320b02884600070601d3e19058a01a0080006818070c82c960570601c320b2581442008
  | 8, 1, 5 => 0x601c320b3c01400368a086818070c82c500580601c320b0a2d00a008065900e19058a00a0080d0300e198702c500586b8300e19058a00a0080601c16280a014a8008b18300e19058a00a008000300e29058a0240070601c322802878003680601cdc190592c0a008062c00e19058a00a008428300e1905814420080622c0e19140143c0080601c162802950000480601ec419058a00a008
  | 8, 1, 6 => 0x62ac6e19058a00a0080622c0e190592c0a0080000c18070c8a01a007168306e070c82c500584c0300e1905814420080601c320b02884a800806064162802858003680601cdc19058500a008000300e19058180a0070622c320b140142c008000300e19058156600703864169a14014600080d0300e19058a024008062e40e19058a01a0080601eca19058a00a008428300e0b14014a8008
  | 8, 1, 7 => 0x601c320b0a014003680601c320b140d00a0080622c0e19058500a0080d0311e070c82c500580601c320b4f0a00a0080601d3e1905814420080601c162802950009580601c16280295000e38000300e0b258240a0074c0300e0b14014a80080659c0e19058a00a0081b81c5419058a00a0080601c320b25814003680d0300e19058a00a0080601c320b14014e00080601c320b14016cc008
  | 8, 1, 8 => 0x601c3228028782c008062e40e19058144200806064162802858013780d0300e19058a00a0480601c3369058a00a008000680e19058a00a3070601e6c19058a00a0080386416280288460008018300e19590a00a0085581c320b14014600080d0300e190592c50058018300e19141fc0a008a386818070c82c50058b40300e19058a00a0080601d3e0b14014a80083d8300e19058a00a008
  | 8, 1, 9 => 0x601c320b1401566008168300e19058a0240080000c180714014a80070601c320b468a00a008018300e190592c0a008065ac0e19058a00a008060dc320b1401400368039b8320b14014600080000c18070c81442007062e40e0b14014a80080601ed419058a00a0080d21418070c82c5005801830320b140142c0080386416285a014600080601c320b14014004a80d0300e19058a028058
  | 8, 1, 10 => 0x601c320b0a0142c0080601c320b140155c008018300e194d0a00a008038641628028c000368002141807058a0240070601c32b2058a00a0080601c164b140240a0084581c320b14014600084e830320b140142c008000300e190581514007018300e19058500a0080d0300e19058a00a9580d26018070c82c500580d0300e19058a00a5480601c320b258142c0080601c320b140180a008
  | 8, 1, 11 => 0x601c320b140d0a8008000300e0b14014a80070d03172070c82c50058018300e1914014008780601c320b14015e6008000300e1905814420070601c32a5058a00a008060dc0e19140143c008000300e0b14048a80077506818070c82c500580601d7c0b14014a8008688300e190592c0a008000300e1905848420070601c3327058a00a0080d0300e9f0c82c500580601d3e19058a056008
  | 8, 1, 12 => 0x601c162802950d60080601c320b25abc0a008060dc0e190592c0a0080601c320b14015220080601c320b14015b20080601c3229140143c00800068060c03864500570601c320b560a00a008018300e191401442008000303228028782c0070601e261905814420080183156070c8a00a008930300e19058a01a008061b00e0b14014a8008060dc320b140142c008065b00e19058a00a008
  | 8, 1, 13 => 0x60dc0e19058a00a368788300e19058a00a00803864162802858600080601c320b1414000368060dc0e19058500a00806064520b140142c0080601c32880592c0a008018300e19142d00a00806210320b140142c008520300e19058a0240080601c320b39014a8008018300eb80c8a00a0080601e260b14014a8008000300e19258143c007065700e19058a00a00806065100b140142c008
  | 8, 1, 14 => 0x6818070c82c5012706064162802ce02c008000001807058240a0060601c3288058500a0080d0300e195f02c50058428300e19059080a0080601c320b02884015d88c00c18070c8a00a008b70300e19058a00a0080601c32290592c0a00800030320b258142c0070601d08190592c0a008065b40e19058a00a008000300e190a0143c007018300e6e0c8a00a008062ac0e19059dc0a008
  | 8, 1, 15 => 0x601d7019058a00a0080000c5a070c8a00a0070601cdc19058a024008930300e0b14014a80080d0300e19058a01a0080006818070c82c50057018300e191401400368930300e1905814420080183116070c8a00a008a48300e19058a00a0080601ede19058a00a0080601de019058a00a0080601c3229058500a0080601c320b140140087800030320b0a0142c0070601d0819058500a008
  | 8, 2, 0 => 0x601c320b14048003680001c322802878600070601cdc192f0a00a0080623c320b140142c0080622c0e19058a0240080601c324b140143c0081b81c320b14014600088c0300e19058a00a008060dc3229058a00a0080601cdc19058a00a0080d0300f130c82c500580601c320b145c00a0080623c0e19140143c0088d8300e19058a00a008000300e1905815240070601d081905a240a008
  | 8, 2, 1 => 0x3864520b1401460008428300e19140143c008000641628028586000703a10320b14014600080601c320b1401400368000300e19058a06a007000300e19058a0680070622c0e19058a00a00806064164b140142c0080623c0e190592c0a0080601c320b7f12c0a00803865100b14014600080601c162802951ea008b88300e19058a00a0080601c322802878000480601e5a0b14014a8008
  | 8, 2, 2 => 0x601c320b14014011a80d0300e0b14014a80080601c320b2581400048018300e19140142c0080606416280a0142c0080001c320b25814600070601c32ce058a00a0080623c0e19058500a008000300e190595c0a007000300e1905a9c0a0079280c18070c8a00a0080601cdc19058a00a0480d0300e1905814420080606416280285800048000300e0b140240a007000306e19058a00a367
  | 8, 2, 3 => 0x601ee819058a00a0083d8300e0b14014a80080601ee619058a00a0080601c16281a014a80080601c320b0a01400048428300e190592c0a008168300e19058a01a0080001c320b0a014600070601c3372058a00a0084c0300e19140143c0080601c320b258500a008000300e19059c80a0070601c322802878a80080601c320b14014012c80d49818070c82c5005842830320b140142c008
  | 8, 2, 4 => 0x627c320b140142c0080601c320b2581400958000300e1905834420070601c320b140169a0080601c320b140482c0084c0300e190592c0a0080d0300e199682c500580601c320b25814a80084c03156070c82c500080601c320b1401401378428300e19058500a0080606416280285800958018300e19058a0240084c030320b140142c0080601d3e19140143c008060641628029502c008
  | 8, 2, 5 => 0x601c32e0058a00a008018306e070c8a00a0084781c320b14014600080623c3229058a00a008065d40e19058a00a008000300e19059d40a0074c0300e19058a1680080601c320b02885660080601c320b140142c0080601d3e190592c0a0084c0300e19058500a008000300e0b14034a80070601c320b0a014a8008928300e19058a00a008000300e19059080a0070601cdc19058a0c8008
  | 8, 2, 6 => 0x300e190592c2e0070601c320b390a00a008062e40e190592c0a008038641628028c000048168300e0b14014a80080601c320b141400a0080601c16283f814a80080601d086e058a00a008688300e19058a00a008018300e19440a00a008000300e4d058a00a00703864164b1401460008062e4320b140142c0084e8300e19058a00a008168300e1905814420080601d3e19058500a008
  | 8, 2, 7 => 0xc1819140142c007018300e840c8a00a008
  | 9, 0, 0 => 0x4c0300e19058a00a0080601c320b14014a8008428300e19058a00a0080601c320b140500a0080601c320b14014000480001c320b14014600070601c320b258a00a0080623c0e19058a00a008000300e19058500a007000300e190592c0a0070601c3229058a00a00800030320b140142c0070601d0819058a00a0080601c3288058a00a008000300e19140143c007060dc0e19058a00a008
  | 9, 0, 1 => 0x300e0b14014a8007000300e190581442007168300e19058a00a0080601c320b141fc0a008000300e19058a01a0070d0300e19058a00a0080601c332d058a00a008930300e19058a00a0080601e2619058a00a008000300e19058a00a007000300e19058a0240070601c32be058a00a0080000c18070c8a00a007062e40e19058a00a0080601d3e19058a00a0080601c320b1401400958
  | 9, 0, 2 => 0x601c320b140142c008018300e19058a00a0080601c320b14014003680622c0e19058a00a0080601cdc19058a00a0080601c320b142d00a0080006818070c82c500570601c320b1401442008062ac0e19058a00a008520300e19058a00a0080601c320b4d0a00a008
  | 10, 0, 0 => 0x300e19058a00a007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 76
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
  | 0, 0 => 0xfff0000000000000fffffffc0007fffffffc1c0000001e00001c4038e0039c1c1ce673380e719a19ea001fe000000000000000000000000000003fffffffffc01ff83f1f000000000000000001e000000000000000000000000000000000001fffffff80000000000000000000
  | 0, 1 => 0xfffffffc038001f003c0007008081ff803fc1c00f0781e003c7c41871ffc63e3e3198cc7f18e65e61400000007fffffffe0000000000000000003fc03fe00fc01ff83f1f0007f801ffffffff81e00001c400003fc00e0e0000000f00000e20000000007fffffffe00000007000
  | 0, 2 => 0xe3800e70000381c00001c0600188007ffffffffffff80000001fffc003fc001c1c0000380e00001980001e000707000000078000071000000000070700000e03800006600000000038380000701c000033000000000e0e0f87c00007e00e07000000007fffffffe0003f007038
  | 0, 3 => 0x3c000000007ffffffe01fe00ff81ff003e0707ffc03ff1f1fffffff0fffff1dffc0001c0000070380000380c0031e3800e70707381c0e039c06067880000001fffffffffffffffffffc003fc00ffff00003fff8000ff80000000070007c0000003f007038
  | 0, 4 => 0x380000000000000038007ff800000000000001e0fc3800038e0039c1f1fe7f3ff0ff1fb1dee00000007e007f001c003fc07c3ce380000000000000e039c66800000000000000000007fff000000000fc3c1f1f1f0783ff0f81e31d8c000000070707c3e000000000000
  | 0, 5 => 0xfff00003ffffffff00000003fff8007f80000000000000000000003fffffffffffffffc00000000000000000070007c001f803ff07038e0000e00707381c0e039c06067880000000000000000000000000000000000000000003fff80000001f81e1f070707c3e00783f0e7139
  | 0, 6 => 0xfffffffc00000000fffffffc0007ff8000000000000000000000000003fc00e3e3000007f18000e601ffe01ff8e0e7ffffc073fff8cff000ff0038380000003c000038807ff807fffffffffffffffffffffc003fc00e0e0000000f00000e201fffffff800000001fffffffffff
  | 0, 7 => 0x7c7ffffffc3ffffc77f80000001fe01ff000000fc01c0e3ffc0000ffffffffc00000000000001fe0070700000007800007100000000000000000003c0000000071c0073800000000000000000003ffc03ffffff00003fff8000ff8000000000e0e7339800000000000
  | 0, 8 => 0xfffff00383800000ffffffff8800007f801fffe000001e00001c4038e0039c0000e070380e719a006200000000e0e73399c0700000cc00000000070700000fc38000066000078001c1c1f0f801e00001c4038e0039c1c00e67038007198186a00000007f807c001f803f007e38
  | 0, 9 => 0xfff0000000000000000000000007fffffffffffffff8000fffffffc00000001c1c00003fff80001981fffffff80000000007800000000ffffffff8383e1f003c1f87389c8007f8000000000000000000000000000001c00e600380071801869f801e0f8f8f83c1e0783f0e0ec6
  | 0, 10 => 0xe0000e038003e1c00001f86381cf1c007383839cce60000e03000c4003c000e0e0000000f00000e201ffe01ff80007fffe0003fff803f000ff0000003ffff0001fffc01f8007f80000000000000000000003f03c3e01f1f0783ff0f81e31d8dffe01ce0e0e73399c0738cd0cf5
  | 0, 11 => 0x70739800e039c60067a00000001fe0000007e000001f803ffffc00ffff000000007fffff8038ffe31f0700c060078070271080000000000000000fc01ff800000007f801c1c1f0f801e00001c400003fc000000000000f000000000001fe007fffffffe00000000000
  | 0, 12 => 0xffc0003fffffffe000001f80078001c1c0000001e00001c4000000000000000003f007fe00001c7001ce0e0e00001c0700000cc0e380000070700000e039c6686607ff80000000000007ffffffe0003ffc03ff1f1fffffff0fffff1dfffffffff80000000007fc00f81c1
  | 0, 13 => 0xfc0fff8000000000000000000007ffffffffffe00007fff0001ff0000000001f1f00003f0f80001d81ffe01ff80007fffffffffff803ffff00000000000000001fffc0000007fffe000000007ffffffe0000003fc00e000000000000000e00000000007f8fffc1ff87fff1fefe
  | 0, 14 => 0xfc000e00000381c003c1f870018ffffffffc1c0000001e0fc39c4000000000e0e0f87c00f07e1ce27200000007fffffffe00000007fffffff0f838383e1f003c1f87389cffff87ffc1c1ffff81e0ffffc4ffffc039c1c1ce673380e719a19ebffe01ff8000000000003fff803f
  | 0, 15 => 0xfc0000000000000003c1f8700000007f801c7c633000fe31cc1cc2bf03c000e0e0000000f07e1ce200000000070700000007800007100fff00fffffffffff0001fffc01ff00007383839cce60000e03033d7fffc3fce0e0f87c00f07e1ce273fffe1f070707c3e00783f0e7139
  | 1, 0 => 0x3e3e0f07fe1f03c63b18003fc00ffffffffffff8000ff80001fe007fffffc01ffffff07ffeffffffff8383ffff03c1ffff89fffffffffc1c1c0e001e0e031c4c7ffc00001c1c0000380e00001980001fe007e7e00001c7f00007dc0
  | 1, 1 => 0xfffff003fffc0000fffffffffe07ff8000000000000000000000003f03ffffffffffffc0f07e1cfffe001e1f070707c3e000000007139ffff0f838383e1f0ffffffff89cfffffffe3e3e0f07fe1f03c63b18003c000e0e0f80000f07e00e271fffffffff807fc01f803ff07e3e
  | 1, 2 => 0xfff00ffc00000000fffffffc01ffff807fe3839cce6701ce33433d7f03c3e000000000000000000001c7e01ce0e0e73399f87f8fd8cf5e00f0e03838381c003c1c063898fff87ffe3e3ffffffe1ffffe3bfffffffffffffffffc0007ffffffffffe1f070707c3e00783f0e7139
  | 1, 3 => 0xfc0fff83ffffe1f0fffff873ffcfe07ffc1c1c1f0f801e0fc39c4e4003ffffffffffffc0000000ffffc7001ce0e0e73399c0738cd0cf5fff00e70707399ccfc39ffe867affc787f9f9f9fcfe71fcff3df7f4003fc00e0e000003fff8000e201c7001ce7ffffffffc0738cd0cf5
  | 1, 4 => 0xfc0f0f838380000003c00003880000000003839cce6701ce33433d4003fc00000000003fff80000001f81e1f07fffffffe0783f0e7139000ff003ffffffff00000003fe00007f801ffc1ff007fe0ffc1fcfbffc03ff000000003fffffff0000000000070707c3e00783f0e7139
  | 1, 5 => 0xfff000000000000003c1f870000000000000001ffff8000fffe00fc003fc00ffff0783ffff81e3ff8c001fe007f8000001f8000007e00fff00e70707399ccfffffffc67afffffffe0000000001ff003e0000003fc00ffe000003ff00000fe01fffe1f000000000000000000000
  | 1, 6 => 0x1c7ff18f8f8c00001fc600039800007f801c7c633198fe30001cc000000000000000003fffffe00001fffffff8e0e73399c0738cd0cf50000f0007c7c0000fc3e000076000000001fffe00007e000001f803ffc039c1c1ce673380e7fff19ebffffffff0707c3e1ffffffff139
  | 1, 7 => 0xfffffffc00000000fffffffc00071c00739fe39ffe67e1cfff5fbfc003fc63e3e3198cc7f18e65e61400000007f8e00001fffc0007ec0fff0000000000000fc01ff800007ff8073800000000000000000003ffc0000ff00ff803ffffffffc7c0000000000000001f803ff00000
  | 1, 8 => 0xff8ffff38383e1f003c1f87389c8000783e3e3e0f07800000003b1bf03ffffe0e0f87c00f07e1ce273fffe1fff0707c3e00783f0e7139fff00ffffc03fffffc01fffff1fffff87ffc1c1f0f801e0ffffc4ff8e0039c1c1cfffff80e7fff19ffc700000000000001ffff8cd0000
  | 1, 9 => 0xfc0f0f83ffffffff0000000000000000001fffe00007fff000000000000000000000003fffffff000007e1e000f8f80001f87c0f18ec0000ff0038383e00003c1f80389c7ffffffffffffffffe00ffc1f8fbfffc000e0e0000000f00000e201ffe01ff8000003fe000000f8001
  | 1, 10 => 0xf0003ffffffff03c000038800007f801fffe0000000000000000003c3e0e0e0f87c00f00000e273ffffe007070000000783f0e7100fff00e70000381c003c1f8700188007f801fffe00007fff0001ff03fffffffffffffffc0f07e1ce272001fe007ffffffffffffff07ffe
  | 1, 11 => 0xff00070700000fffe00006607ff80000000000007fff00000000003fc63ffff198cffff8000ff95f81e1f070707fffe0783ffff13fff800ff07073f9fce039fe7867e8007ffffffffffffffff0001fffc003fc00ffff000000000000ff800000000000000001fffffffffff
  | 1, 12 => 0xe3800ffc7073ffffe039c66867ffffffffe3e3e00007e1f00003b03fffffff00ff000000ff80000381ffe01ce0000733980003fff8035fff00ffc000000000000000000071c007383839cce67e1cfff433d7f03c3ffe0e0ffffc0f07e1ce27e001e000707000001fffc0007100
  | 1, 13 => 0xfff00e70707399cce039c66867a8000783e3e3e0f07fe1f03c63b18003c000fcfc00003fff8000fb81ffffffff0707c0000783f00713803f0f07c7c7c0000fc3e00007600007f801fffffffffffffffffffc0fc001c1c1c06033f0f81e31989f81fff07fffffffffffff0e7ff9
  | 1, 14 => 0x380f0707c7c180cfc3e060876201f8003e3e3e0f07fe1f03c63b1bf0003e00000f87c00007e1c0073fffe1f070707c3e00783f0e7139fff0000000000000e039c6680007e07ffc1c1c1f0f801e0fc39c4e7ffc0000fffffffffffffffffffe0000000000000001fffffff8000
  | 1, 15 => 0x3fffc0000fc000003f007ffffffff9f9fcfe71fcff3df7f7fffc3e0e0e0f87c00f07fffe273ffe01ff80007c3e00003f0e0039fff00ffc707399ffe039c67c67a80000001fe01fffffe00fffff8ff8e0039c1c1ce673380e719a19ebffffffff0707c3e007800007100
  | 2, 0 => 0xffc0003ffff0000000001ff1c7ff39c1c1c0e001e0e031c4c40fc001f00000783c00001e3000c0001e000f8f83c1ff87c0000ec0e0000e038383e1f00001f86381c80000001c1c1f0f801e0fc39c4e40000000ffffffffffff80000000001e00070707c3e00783f007138
  | 2, 1 => 0xffffff838383e1f003c1f87389c80000001fffe00007fff0001ff03f03ffe0e0e0f87c00f07e1ce273fffffff80007fffe0003fff803f00000003fc03fe00fc01ff83f1f0e07f8c1c7c630180fe31c09cc23f03ffe3e3e3f9fcc0f07e1ce677c71ffce7e7e73399c7f38cd7df5
  | 2, 2 => 0x38383e1f00001f80381c71f8073e3839cfe7f01ce3f633dc0000000ff0000003fff8000fc0000000007fff80001fffc0000cc0e38ffe73ffff99ccffffc66bffafe0787c1c1c1f0f801e0fc39c4e40000000ffffffffc00000000000001e00070707c3e00783f0e7139
  | 2, 3 => 0xfc0f0f838383e1f003c1f87389cfe000001c1c1f0f801e0fc39c4e7f1fc3e3e0e0f9fcc0f07e7de277f8000000000000000783f0e0000000fffffffffffffffffffffffffe0787c000000000000000000003f000000000000003ffffe1c0001f81e1f07ffffffffff83ffe7f3f
  | 2, 4 => 0xff003fc03fe00fc01ff83f1f7ff80001fffffffffffffffe0003ffc0000fffffffffffffffffc7c00000007fffffffff803ff07fff00000e70707399cce038000067a8007f8003e3e00007e1f00003b038000380e0e0f87c00f07e1ce273ffe01ce0e0e73399c0738cd0cf5
  | 2, 5 => 0xf0007c7c1e00fc3e07807637fffffffc001f0e00000fc31c0e7f03c3e0ffe0fffc3ff07ffcfe7fffe00000000000000000000000000000003ffffffff00000003fff8007f801fe3800007e1c0001fb03fffffffffe0fffc3ff07ffcfe7ff81e1f07fffffffffffffffffff
  | 2, 6 => 0xffffc00000000000000000007ffffffffffff0f87ffffc39ffe471ffc00e3e3000007f18e65e601ffe01ff8e0e73399c073fff8cffffff0fff8383e1ff03c1f87f89cffffffffc7c7ffff8000ffffccfc00000000000000000f000000001fffffff8000703800783f0e0031
  | 2, 7 => 0xffffffffffffffc01ff83fff80000001c7c633198fe31ccbcc2bfffffe0fffff87c3ffffffffff3ff1e1fe7ffffffffc7f3fcf7dfdfc0fff83fffffff0fffffff3ffff1c007383839cce67fffe33433d78e3fffffffffffff80e719afffffffffffffffffffe00000007fff
  | 2, 8 => 0x3ffffffffffffffffffffe0787c1c1c1f0f87ffffc39c4e7fffff9cffffe6733fffffffffea00000000000000000000000000003f0f07c00000000fc3e078c7637ffffffe3839cce67ffffffe33d40000000ffffffffffffffffffffc71ffce00000000000000000000
  | 2, 9 => 0xfff0000000000000fc01ff800007ff80000000000007fff000000000fc0000000000003f0f81e30001ff1fffe7fffff3f9fffffcf7ffd000ffffc03fc01ff000000000e08000000001fe00ff81ff003e07078e0039cffffffffffffffffffffc700000000000001ffff8cd0000
  | 2, 10 => 0xfffff003fffc0000fffe0003fe07ff80739fffffffffffffffe33d7fffffff000000003fff80000001fffffffffffffffffffc0007fc0000ffffc0000000000000003fffffff87c0000000007ffffffe00000000000ff00ff803fffffe0fc7dfffffffff8e7ff99f873ffd7eff
  | 2, 11 => 0xfffff00000000000000000000007fffffffffffcce67fffe335ffd40fc3c1f00000000000000000001fffe000707000001ffffffff100fffffffc0000000003c1f8700007fff87c1ffc1fff87ffffffffcff8e0039cffffffffff0e7ffafdfffffe1f07ffffffffffffffff139
  | 2, 12 => 0xfffff00000000000fffffffc0000007f8c7c7c6331980000001cc280000000000000003fffffe00001ffe01ce7f8e7ff99ffffffffeffffffffffffffffffe039c66867afe07ffc1fffe00007fff0001ff0071c00630000198cc0000e650015c71ffce7ffffffffffff8cd7ff5
  | 2, 13 => 0xfffffffffffffe00ffffff83fff7ffffffffffffffffffffffe0003fffc3fcfcfcfe7f3ffffffffbfbfffffffff807fc01ffffffffe3efffff003fffffe00fffffffffff7e07f801fffe00007ffffc39ff00003c000ffff000000f00000e201ffffe007fffffffffffffffffc0
  | 2, 14 => 0x3fffffffffff00003fffffffff81f800000000000001fffff0e0000e38ffe73ffffffccffffffebffffff80001fe01ff007e00ffc1f8fbf000000ffffffffc0f07e1c0001c71ffce0e0e73399c0738cd0cf5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff4400125252a95fffffffd0007fffffffeded6ab55bf6b691ffff8e0479c3c3ce673381e719a3bea925fe8449490000124480004a80b6daabdffffffffffd93ffdff1f6db220009292954affff6d7e8001040450834342010281a10083ba3fffffffc9494aa55244a4a04aae
  | 0, 1 => 0xdb6ddd6803d801fa036c00700e0a56f822fc9c84f2793e427d7d55c71fb863c3c3198cc7e18e65c41524911297fffffffe922525b800024922297fc03fe00fc81ff83f1f6db7feb5ffffffffffff6d7fff4524bfd08f6f620102dfb1208ffa36db557bffffffffffb27ffbfe3e
  | 0, 2 => 0xe3811e70d0d391c8a069c460efa8005dfff6d6d6ab5000000017ffd24bfd08bebe20103c9f1008bfa2901e0807272100804f90904755149255420f0f08040f27c4020ee8a0808a1078784020703c20107746db6aaf7f6f6fd7ead607f54fc7d6db557bffffffffffb27ffbfe3e
  | 0, 3 => 0x49255421d1d08040b7ec4821ee8edb6eeb401fe00ff81bf003e0706db402f70909dfefd204edf7005dc2023c41a1a7038140d380c1df1e3811e70f0f391c8e079c460efa80000000dadad56ab6ed6d7ed54524bfd08ffff20103fff9208ffa24924452fb007e8016903fa07e3e
  | 0, 4 => 0x24922297d802d400b4816d03f1f7ffa20009292954afffffffe80038e0479c3d3de6f37a1ef1bb3bea4924452ff007f801e903fe07e3ee3811420f0f188c4e079c668ee8edb220009292954affff6d7e80000fc3c1f1b1b0783f60d81e3150d24911297fffffffe922525b8000
  | 0, 5 => 0xfff440009090804092252500aa8edb7feb525252a95491200012a03ffffffffffffffff6cdedf7955c4924452ff807fc01f903ff07e3ee1011e20f0f381c0e079c060ef8c92444a5b7b7bfdfa489496e00012491000494900003fff92084001f81e1f072727c3e04f93f0e7579
  | 0, 6 => 0xffffffff6f6f7fbfffffffff5577ffa20000000000049129280000020bb800c3c3000007e18200c401efa23ff9e1e7ffffc0f3eff9dffdb6ffd6bdbdad56ab7ec4823fe8db6805eedadbffffb6edfffed5fdb6ffdadf6f6b5102dfb5b48fffedb6eed68000000016ddada47fff
  | 0, 7 => 0x24252a95481292dc0001249114bfe01ff007e40ffc1f8fbfff3252fffffffff6cdedf70000105dc006161000002f0810062004924400101000000b7ec482100071c08f38686948a45034a21077d6db402f76d6db55a9b76db486aff860238c1e1e73399c0f184d1dd1
  | 0, 8 => 0xfffff423fffdaad5fffffffffe8a497fa11fffe40207fff2411ff478e0479c3c3ce673381e719a3beb860238c1e1e73399c0f184d1dd149255421f4f08040fefc4821ee8ec078681c9c9f0f813e46c39d5478e0479c3c34e672381a71983bea4924452ff807e801f903fa07e3e
  | 0, 9 => 0xfff4400125252a95db37b7dc000124ddfff6d6d6ab5000092817ffd24955087d7d20103fff92087ba3ffffffffb7b5aad56fdada47fffffffffffdbdbf5fab7edfd73fffb6dffb5b25252a00491292812ab9860458c3c34e610381a71883bebf80960fa929269344f93f0e2a86
  | 0, 10 => 0xe4030e839093e1c024c9f863abcf1c08f387879cce6703ce33477d524bd508f4f420102dfb1208fba36da017b80006ff7e00036fb802e492ff4224a492a95922492de5407fffffff25252a95491292812abbf03c3e0898992c95284c8a38051ffeabce1e1e73399e4fbced1df5
  | 0, 11 => 0x61811630f0f39840e079c620efa9249114bfe016a007e40b681f8fadb6ed08b6b66ab540006df7bfa238fdc31e1610c8642f08722620a249222976c037e00fc81ff835176db7feb5ededfafd5bf66c39ff4524bfd08f6f620102dfb1208ffa3b6dffad7ffffffffb66d25bca80
  | 0, 12 => 0x49244bdd2526552afffe48210172497a201c9c840205bf62411d546db6aaf7dbdbdfefff64fff7d45dc7023ce1e1e52291c0f28841df5e3811420f0f188c4e079c668ee8ffff75efb7b7bfdfffffffffa8bbdf447ff3d3dfffffa1efdff3bfe924aa8400000000004d800401c1
  | 0, 13 => 0xfd2fffa24a4a4120922520025547fffffffffff6ab57fffb691fffc000000009090000120480000001ffe897ba4a4eff7ffffffffa02eb6d0000000012a950001b7dc0000005dfffb7b7bfdfb6ed6d7faab924bfd08f6b620102dbb1208ffa24924452ff84ffc0bf927ff1fe3e
  | 0, 14 => 0xfc050e019193a1d027c9f871ab8ffffffffededfafd5bf6feb9fffc0000000646468340972361c6aa324911297fffffffe922525b9551ffffcfcbdbdbf5fab7edfd73abcff6f87efc9c9ffff93e4ffffd5ffffddfbdbe3cf7733c9f79dabffe492005280000000000024a0002e
  | 0, 15 => 0xfc0400010101209027c9f871000061f7043878633000fc31cc1882bf03c100e4e4683409f27e1ceaa200000003232100804b909043551b6d88bdfffffffff4913b7dc01770008f386869c8e41024e03077d7fffd7fcf4f4fc7e2dfb7f5cfbfbfffe9f072727c3e16fdbfae7579
  | 1, 0 => 0xb6daabde4a4a552a900125025170000000012120502a409014600036dbff5affffffffffffb6bfffa2db7fed6ffffffc81ffffff47fffffffffffdbdbffffb7edfffffffffffffffededeaf55bf6f6b1ffffffd55083c3c20103c9f59483ba2925fe847f7f10081eff89047fd1
  | 1, 1 => 0xfffff423fffdaad5fffffffffe8fffe64a525252a95491292800003f03effff6f6fd7e89f27e1cfffe00161f05252582c000000005579ffff4f83b7b7ebf5ffffffffabcffffffff37372f97ed1b93c72ab9b03c1a0e4e4f81009f27e08eaf3fffffffffc97fe55fd4bff07ebe
  | 1, 2 => 0xfff4429525252a95fffffffd0177be88ffe7879eef7703cf3b477fff03c3e080809048008048008051c7e2bce1e9ef379bf0ff8fd9df5e80f0e03939381c027c9c863ab8dbf87dfe3637bfdfec1bdbee2abadb6efffb6b6ffffc0006df7bffffffe9f076f6fd7ebffffffff579
  | 1, 3 => 0xfd2fffa3ffffe1f0fffff873ffcfe97ffd1ededf0f85bf6fc39ffe6492efffffffffffd244a4b7bfffefb77ffdf5f7bbdde0f3ced5ffffff55e71f4f3bbccfefdffe9efaffc78ff9f9f9fcfe73fcff3df7f524bfd08ffff20103fff9208ffa3e7933ef7ffffffffd2f7adf9df5
  | 1, 4 => 0xfc0f0f839392c16027c96823abca0808a107878c462703c6134774524bfd08dbdb00003fff9208d501fc9f1f97fffffffedfb7f5ff579000bbd6adadad56a00000002fe8b6dffb5bffedff207ff6ffd1ffffffd12f74949dfefffffffff405c480405072327c1a04b93f0e7579
  | 1, 5 => 0xfff4400101012090b7edfd71000000000000000954a8000496e000124bfd08ffff22917fff92abffa2925fe847fc910001fd489007e90fff55e71f5f7bbddfffffffdefaedb6eeb401b600df81bf003e020124bfd08fff620103ffb1208ffa3fffe9f0404048241244a4a04028
  | 1, 6 => 0x1c7ee18f0f0c44221f8629031050c377085878633198fc30c4b8803ffd100049494aa57fffffff4001fffffffdf5f7bbdde4fbced5fff0120f0206c6c0000d836000054000055001fffe40207ec92401f843df4479c3c3ceef7781e7dff3bebfffffffffffffffffffffffffff
  | 1, 7 => 0x6db776b400000000b6ed6d2355773c99f7bfe79ffe67e7cfff5fffc002a863c3c3198cc3608625c414924ee847fbe90081fffc9047fd1fff4400125252a95ffb7ffdd0007ffaaf3820210884491292802293ffd98a5ff49ffa57ffffffffc7d6da000024a4a552bfb27ffba000
  | 1, 8 => 0xffaffff3dbdbf1f8b7edfc73ffe8000583e24240a05000000002a1bf03effff6f6fd7e89f27e1cfffffdbe1fbf2727ebf44f93fae757fb6d22bdffc03ffbffc81ffdff1f7e4f87cbc9c9f0f813e4feb9d5ff8e0479c3c3ceef7781e75bf3bebf7c880024a4a552bffffbdfa000
  | 1, 9 => 0xfe4f8fcbffffffff4b13b2de01424966001fffe40207fff24108001249100049494aa57fffb6bf400007e1e040d8d8140bb06c0f18a806dbff6b7dbdbf440b7edfd23fffffffffffffffffffffdbffeffafbfffd100e4e420102dfb5b48eaa3248012900000037e000000b8000
  | 1, 10 => 0xda4f8d4bffffffff6fdadaffaa8a497fa11fffe40206d9b00012a01203c3e0e4e4b05809f21208eaf3ffffe847b7b341a16fdbfae7fd1fff55e71d1d3b1d8b7edfd71efaffffffffffff6ab57fffb691ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 1, 11 => 0x492ff423fffc8040fffe4823fe8fffa20009292954afffffffe800124bfd6bffff3118bfff9208ffb7f81e1f072727d7ea4f93f5ff579f7811ff0f0f3f9fce079f678efea497ffffffff6ab57fff2411fffc002ed08b6b6201000000000bfa2000000000000000049909043551
  | 1, 12 => 0xe3811ffcf0f3ddeee079c668effffffffff37372a956d1b92812abb6db775a00ff005a80df800803836da014a00006773a00036fb8024b6d00bdc0002552a000125000177be88f38fafbddeefefdfffef7d7f03c3f7e4e4fd7e89f27e1ceafe925e88076f690081fffc9047551
  | 1, 13 => 0xfff55e71f5f7bbddfb7ff7fcefa8000583e36360f07a40901462a1924bd508fdfd20103fff9208fba3ffffffffb7b7ead56fdbfa47fff03f0f07c6c6c140ad83605005432497fa11fffed56affff6d7fff440fc141c19190683760d81e31109fedfffd7fffffffffffff5ffff9
  | 1, 14 => 0x3a0f0706c6c180cd83606085420168002e12120f07a40903c6001ad0002e00000d86c00006c140051fffedf2fb727ebe16fdbfae7f7ffff4400020210884f27de7680007edfffdbededfaf85bf6feb9ffffffd10006d6d6ab57fffffff6aa2000000024a4a552adbb5b5fa000
  | 1, 15 => 0xb6daabdffffed56afd936d03f1f7ffffffffdfdfeff7bfeffbdfffffb7c3e0e4e4fafd49f27fffeaf36da017b80006eb7400036aa002ef3c11f78f0f399ffe079c67cefa9249114bfe01ff4afe40ffeff8fbae9579c3c3ce6733c9f719a3bebffffffffb7b7ebf56fdbfae7fff
  | 2, 0 => 0xbdc0002552a0000000001775d7ff39ededc8e45bf6e631ffd40b4001700000783c00001e3000c06c1e0d0d8d83c1fb06c0518a80f40b0f839393e1f025c9f873abcc8040481c9c9f0f812e46c38d5476db3252ffffffffffffb6bf4001f81e1f072727c3e04f93f0e7579
  | 2, 1 => 0xffffffa3dbdbe1f0b7edfd73ffc80000000dada402036ed2410d547fdbfffaf6f6fd7eadfb7e1cfff3fffffffc9496ff7f244b6fbcaae6db66297fc03fe00fea5ff83f1f0e1770c1878630180fc31c098823f03ebe3e6e6f97c89f27e1ceef7d75ffce7f7f73399effb9cd7ff5
  | 2, 2 => 0xb40a0b839393e1f02581f853a1c71e88f3e7879cfe7f03ce3f677dd2499800ff4920003fff9208fc20925ba847fff90081fffc9043dd1ebaffe73ffff99ccffffce6bffafe97a7c1c9c9f0f85bf6fc39d5e76db3252fffffffff6cda4b70000901e0807272341a04f91b0e7551
  | 2, 3 => 0xfedfafdfdbdbf5fab7c9fd73fbffe020000c8c8d06813e4fc38d547f17c3e3e4e4f9fcc9f27e7deaf7fc8800024a4a552adfb7f5fa000000bbfffffffffff6ddadafffffff27c7e525252a950100900100a3fd9100049494aa57ffffebf4001fdbf5fbfffffffffffb7fffff7f
  | 2, 4 => 0x6dbff6b7fe4bfe00fea5ff83f5f7ffe64a5fffffffffffffffe8003fffbaf7fffffffffffffffffc7c4924452ff927fc81f903ff07f7f41011e70f0f29148e0784020efaa497fa11373600006d1b00012a0380043806464e8740972761c6ae3fffbbef5f5f7bbdde4fbced1df5
  | 2, 5 => 0x1b0f0346c6c1e00d83607805437fffffffed6dfaf55b76feb1fffff27cbe5ffe4fffc3ff27ffcfeffffecc52c9004a801244a4a04a2e000000009090804000000000aa8a497fa11ff7c40207f7e2411ff47ffffffffff6fffebffb7ffcfffff81e1f076f6fd7eadfb7f5ff579
  | 2, 6 => 0xbbffe4a4a552a000000025577ffffffffffffafd7ffffeb9fffc71fb800c3c3088447e18e65c401cf223de9e1e73399c0f3ced1dfffe4f0fcb9393e1ff27c9f87fabcdb6d55ef0505bfdf8000dbef08b920141006464201009f212086aa3ffffffffb7b7ebf56fdbfae7fff
  | 2, 7 => 0x249bbffffedbff6afc81ff83fff800000008282110886c10c4a8003fffffe8fffffafd7ffffffffff3ff9f3ff7ffffffffdff7fdffdfdfdbfffb7fffffff0fffffff3ffff5d2af38fafbcce67fffe734f7d78e2efffbebef77bb81e719abffffffffffdb5b5aad5244a4a05fff
  | 2, 8 => 0x9248894bffffffff6ddadafdaa8fe97a7c1dbdbf0f87ffffc39d5e7fffff9cffffeef77fffffffffea92488000000000012448000000001b0703400000000902405005437ffffffffffffffffffffffffffc92488a5ff6dffb57f76fffffeffd75ffce494942211244a0804aa4
  | 2, 9 => 0xfff4400124012a00fea5ff810007ffa2000929200007fffb69080000fc100009090281760d81e30001ff5fffe7fffff3f9fffffcf7ffd00099d6802d8016a000000000e08000000000da006a80ad003e05078e0479c7d7deef77b7ef7bf7bebd74880024a4a1109ffff9cd2000
  | 2, 10 => 0xfffff423fffc8040ffff6d23fe8fffeefbdfffffffffffffffef7d7fffffffdbdb954abfffdb48d55dfffffffffffffffffffffffffff000336b40000000000000002fffffffa7c19393b5daffffffff80a1b6d98a5ff49ff803fffffe8fc7dfffffffffdf7ffddfdfbffd7fff
  | 2, 11 => 0xfffff4224a480000922525025407fffffffffffeef77ffff7b5fffc0fc3c1f12120502a4090140150dfffe88076f6b55abffffffff551ffffffff4b4b75bab7edfd735577fffb7cbffdbfffafffffffffdffdf6efffffffffffff7effffffffffff9f97ffffffffffffffff579
  | 2, 12 => 0xfffff4236f6d2a95ffffffff540000550c705042211000000010829b6d100049494a803fffffe84001ffeefdeffbefffbbffffffffffffffffffffffffffffb7ff7feffffe97ffd1ffff60b07fffb411ffe451400630000198cc0000c650015f7dffef7ffffffffffffbdffff5
  | 2, 13 => 0xffffffffffffff6affffffa3fffffffffffffffffffffffffffaabbfffd7fcfdfdfeff7ffffffffbfbfffffffffedfff7fffffffffebefffff6b7fffffed5ffffffffffffe97fa11fffed0687ffffc39ff45203e100ffff20101bf69208eaa3fffffad7fffffffffffffffffd1
  | 2, 14 => 0x3ffffffffffffffffffffffffffffa4880024a4a4121fffff0e2000efbffef7ffffffccffffffebffffffb314bfe01ff007f52ffc1f8fbf932252ffffffffdbf6febf4001d75ffce5f5f73399e4fb8cd5ff5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 374 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 374 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 374 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 374 then wireAt i else 0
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
  | 6 => 52
  | 7 => 594
  | 8 => 547
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf995d35d
  | 6, 0 => 0xfcadcda0f7be7622eb973a3ae9ea7e2ee5e9a44bd352d32bd12e4dcfd05875c8c66fa402c571770ebf8a669bbec2d30fbb69af3eb53f0d56b498433eb06bf8f2a67614519e85283f9e0bd6619dd9df5c9a49f9d1967649b995866f8594916fd6938770c791f94e098db4a3a48a24be1989c3dcd58323d08880e1b1d47becda7a79374fa06a53bada5fce33d14ed0e8384cd26ae94bf2e9754aff7e4248ab714a4760121b3994f34a38db27a837ccf8fc2ffec4982d3482bb29fac9fa1d40f99f19bd6b5613ba53d50711e34b054cad31
  | 7, 0 => 0x1cbc460c1c8d0fad1bf5e1041acd78dd1abab8251aa6a39d19edad7f193520121931313f18ec568a18c949bb17bf34b416d9da4615ad69bc158a5a4a1581e1591566e6f2152a79fa146ac20b13b0aa69137d159a126ee6ee1266300812373fbc12344f2212244500120d0f3e105fae6e1023c85f0f544ec70f1f23940cff68d80ca67d530c951d1f0c51f0e90b47434e0ae9daa00a6e173a0a448bfe0962ca5209380fd408d2564308c240fe0861fe1d079798d6074862a90703f3cf06702c4b05adbcb605a9839f059368410508f76c04c9cdcd04c274a204bc7839038ed979031edf8a02f6ee5302dd72760285c8da01701e9d01520e1400e34541006f4674
  | 7, 1 => 0x3300750432226dfb3202a67731cb1f3231400f6730e893b330be6335308c6c3030166e862fce003c2f2ce4cc2eecde952dc2dfc42d82a3da2d5eedfb2d3c4e342d121e5d2cb24ee02ba14e5f2b92157d2b6264c42a9d14172a97ccdf29ef0c8229e34875293cc1c1291bb89a28d519c928a985ec28727a44285c4dd9283886fe27b71d7427b0a806279a93582795f4ba278b7ca526bde4b62694d767268b5817265d76572604191425dd4c872586f8f424f5ea6824d2d63e24b64aa3231151c222ee6797226d897322508b892206bbbd21fca9e320e5525020cdd0012014f6c6200418631f83d1e61f732c101e99ebb21e89ccb61e4bb9171e164d8a1cd9d557
  | 7, 2 => 0x551f462254f0ea985400451d52c0a55c52bb119b51755fe351638126513ee176510ba27b50d6549e508cb81250705f924f794c924f3dc68f4ddd2f934d3e1ed84cf7253d4cdeec904c6fe28e4becba3f4bc883e84af7ca6349f3be6f49dd75b7494aa0a148eba98648d1af4746dca7694653db0b45c7f056449cab7f449610f043154169421ddd714183e57e41665d3f4062af313ff50f153fa462ac3f0ca2f23e9ab4e33e06d4c33daeaf7e3da1925e3d7f4eaa3d459d153cfb0a423cdabede3b71b4d33ab1f0823a7021c339a231d3399419c3395d73d2391bdae1390fc9263866e2e936ee023836e9b4de3506e00b34c1eb7a347febe2342ef2dd33a2557d
  | 7, 3 => 0x6f5f5f496ee49ddb6e68ba0b6e295eb96e0aa3406df680d76da50fba6d95e93e6d25bd346cf2899a6c6df3a36c15e9156baec7116af397156a31dc9468631a7e6861f127681828b067e462e867d1b34a67c7435b679e9220679d2e7c6770f19467690736669befb865a071736501cb2c64e7d4c564e4a61b6401096263e67dd563e0daa362d50a1d62369c916105ed1760ad96c66039df885fe8db155fc39fa05f57bf115e7a48b85e588f0c5e3f459e5d2738d75d2251fb5c5f392f5c539b3d5c35b7855c16ec3d5c09abb45b839fc65b5bdba75aa9b1995a75c15359a76ea157fe302e57bbc010577cac465756bf3656e49f1156a319c955e5f96d5578e828
  | 7, 4 => 0x880948ff87f5ddf087e6404787af6dbb8754b39086e7af44868e90528676cf7185caad4c85325e8685082156848f9194847892e4846c584a846045eb84554d61841b5931840eb8c683bdb7d783bda70983b5fb2483af9dc383a1def08395fa12836a643880b0623380761e008045f8ba800a23d0800163fe7ff077797f7740317f16c98d7ebd748f7ebcc4717e36f1407e1a41d17e0913087c6800e47b35cfc17b2cdee67add95107aa4048c7a94adbc7904a624786ebb5578645c80783cc450781937be77dab3ce775bb929774daf85765476527604072c75b65fd375ae762f759330d27516bf6674acdec5744b2fc67340ec507318b35072d6cc9f71e9d2a1
  | 7, 5 => 0xa189e56fa12d1aaea11191f4a0d8e4b1a050be509f9ed0dc9ef135449ee8402f9e40d3f99d94ea5e9d693aad9cec36ec9c542b6c9bed21319be8896a9b99000f9b454a889b11dea19b0e5f319b0d9fbd9a552cae9a53094c9a1f04419a1ae87b99ffa31e993a63059925b80398ede31198b731ef97b68f5e979054b1967ac863966738579661c83b95faf2c59537d78c950e478c94b8725694825f8b939604c3913ddb9f911ea9a890faa97290f27a008ff1716e8fe4f7088f71e25f8ef38f198e9fe9448e1e958b8df2c8258dc0fb368da15e9c8d38fc838c7cc56f8c5bedf68c2acdd789e1cbbf89da4aa789a81592898c180c896d434e88afa99288899838
  | 7, 6 => 0xbf9eb5febf7ad17dbf198673beb18fb5bdfb7090bdd7fd38bd816734bbc864ccbafba5bcbad1e529bab69fccba7e2584ba1b9cc9b9eb58bbb9a197a3b96e7122b7ae08a2b7a1f54db7a087e6b7599c14b754e947b678c9cab5f12616b5c738d6b5c72fceb5582c3eb52bb55ab42c08acb3e0c6e7b3dc40a1b398956eb30c7f63b2ab3aa7b21132e4b17be717b151df95b0e010e0b03607c1affadb47aee8ea19ae320383ac52b293ac013418abc4f88bab9132c3ab6b9f0daafa63baa9ec8547a8cdcb30a89574a1a84c7657a6c8d022a6b3d68ea5b70c88a53e5d47a50c4a0fa4dddfcfa4cde5cda46037bda3673945a2d128c4a2b7fc6fa294f7bea1bba7cc
  | 7, 7 => 0xdccf59ecdc9f5b07dc02a276dbb46fdbdb4abb3edb126aabdae8fa02da208f12d9c529f5d969bdaed9520ee0d93f7461d8c02ba6d7ef4a94d74fbb92d72631afd66adc9dd633f60ad63069a2d5f04245d5c22955d5723b89d53f86afd53e2f9dd4a27a0dd3885ee8d2239776d1f036bad0e5cc5ed02833bad0070b00cffc681ccfd79db2cfb91ec9cf1008b0ce143b7dcdd1fc9ccd679067cd3d5fe9cd221a8ccd184e09cd09af41ccbd058bcc7f1d10cc218056cbedf5bbcb312bdccb0790c2ca5f237fc871f6cbc861f688c7d6cdfec639282cc506b13dc47709d4c45af3f8c33e8f23c3376a2fc219e298c1ef4465c1e6d52bc16ce0f6c1609695c07bc497
  | 7, 8 => 0xf72cb833f6819ca5f6787feaf64e45d9f5cfbdb3f55976bbf55246cef4ba130ef4b1b0cff4a87c20f48dc47df4737d4cf473714bf3e928d1f29d48ebf264f621f0c94cbff0af8180f0a226bdf0692bc8eefdf988eee682d4eeb9d944ee5c41c7ee587d50ee573222ee232b98edbbba0ded36b700eb8657afea86bbddea5ac554e9d6bf0ce9642016e8d49d57e804970ae7e545a2e7ab016fe772088ce5fe8281e5cf861ae4f43369e4d7559fe4a125cde485ba91e3fd8e2be3d9d697e3ac261ee3135d48e2a2270fe267e2dce2269ec9e212787fe123dac1e11b01c6e031ce2be02ea024dfcc4edcdfaac59fdeea97d0de8292f4de635fcdde23db54dd8c6faf
  | 7, 9 => 0xffd52eb8ffa1947eff86af3afef5b678fde20363fd3b8b21fcef2995fca4dc33fc792c06fc5978d2fbdf11d5fbb3eaeffacff10dfa6b6002f9b12052f80362d7f7d8d887f78595cb
  | 8, 0 => 0x19adf71317beeb921795e897168f19c115ecdf7b15d59321158378621472a59a13d5d67113753dcd133beb4812afea6011f56dd811f2fca411a74fbc1133706110fb98ac100ddd370fc3b1df0f597a970f3fa5900f0eb80d0ebf39420ebc67fb0e0815b50dd52f760dcb36fc0c773f860c51f0e90c0d30c80b0609310ab35a530a39349c0a165c0409d68ccf09b19a3509362f25090539cd08f35af20833f08107db97c807c4f17b076dbcc5074f616d069910f8068a022605dedabf0542e9eb053879fc04d9263804c063540449746d03b7b653039fa6b5036a18610335e21d02aad2c502364b0c022591170109c30d00e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x3cd658e83c82caf53c5a87423a5d6d8d39b9f00639b58883394fb8b438e13390386f3fd6378e462f375cae6736c21e2336b8da2f36703f89360b263135d682b235758c3a353ad8eb3517af4534f24128343d60ba32f7a6263281b02f3242a89b31a9088330f8a76830be63352ed6cecf2eaf12402e5ad0f42e4d59812dbc729b2d3e919c2c54b4db2b6a57012b25da452a709c152a65718629c14690298a64c9294880552946da2728c93b4a281f54352795f4ba2603f20d254a64ef24ebbc022456a3632406283b2337f35b22a83ace227957f720e76f15207f55311e52e8751dedaf2f1d12c60c1cca14431c4f9d401c4397801b3c369e1b23c16819d93785
  | 8, 2 => 0x58d9d417586cdc5d57273c375709eed657071c3856f6dacc56e8bb2355ca6f1f54faa4b654c439e7547a381d5408293353a138d55288adbf5259d3f651755fe35169f3c25146eedb4f47666b4ea4dd984ddd2f934d8b8bdc4d654bd94d1f0d0a4c976bcf4c197ce34b8bd0864b7de2204b68370a493fdda9490f85aa48c49ed047fcc98a479eb2bf475dbbe84732c7a14719203d46710d20465f83814601619d455186bb4518904744fac76444bce07c43cc671743007ac44273a13c426ce2424231548841f729fd41a5e6104127055141082a1641063c8740fbaa51404f1c0b3f2081f13ef803273eaffdf93e95daab3dd5d1c13d5b38783d4653de3cecc752
  | 8, 3 => 0x7124643070c409cc709f29e0701cc08b6ffb47d66ff842d26fe334a96fc605806ecbe70b6e9f6f316dc9ac696db13d6a6d7021b16be59fe46bdfc9916b6945db6aa6156169dfb6346992b6f76990f250698745fb697b9b7e696c7d4d692997356905f1de686b79bd67fd978d679d2e7c670c27f9668492776673a3f36633c4bb65a07173658d4dec653f8376650d0185649c97a1642c250c640b0b2163e0daa3637cf86f6379968f632cf89862ec7d2c62e4a82461ea5a3f619d587e615fcb7161437d3a611f4c95610435b360e283725faa0f485f0070025e7a48b85e39d9dc5df314645cd9d4965ccd19515c8529465c4f4d0e5b642e405abc8ed05a07587a
  | 8, 4 => 0x90af3f808ed83cbc8ebfc4d98e6174548dbb17a38d7050208ca08ee28c564a1f8bfe1f158bd5dd3d8b44b64e8b313f3789a28962890870db878bfb7786ca8c4985e9baae85096e75848e7339847d64f584515c6283f51b858335bccb8245fc6c81c436db808328c3805cdfa1800163fe7fd0a08c7fb76cb07f4e6f717f3218677e66cd0b7e1a41d17df89e587d7af2fe7cd1c3137c5139427bf5a68f7be7163e7ba151157b9511f57b560a617b0689127a7d51517a73dcc579e4cdcf796de2c778bbf1df7761408c769239d8767fbeac7610422375835276757993917506df3b75001a6b74a1af3c7432ac4a73f5bfea73c806ee723112c2722f1a60716e180b
  | 8, 5 => 0xb2f317fab29d1a79b1c03c6db1835a13b12b8a76b0ba412eb08cb4d5b074c118afb0ccd5aed3962eae13f666adb40031ad59fbe6ad2b887fac905a35ac0707d9ac03c689ab31a285aa8f5ebaaa83b7faaa179779a9dcb0daa990779ba854886da8249728a7d86a90a7d6ccb2a7b45779a787170ba7451c10a729c84aa6c36e48a6132c8fa4b1058ea390573ea31aba40a2801d8da1f93924a11191f4a0879d3aa0580e3aa02f27be9f665d639e6b37349e2ebeaa9d88b8ae9d7dd3be9d74f3089c2db8489af4a6149a24df759a1f04419980045f9953801d98183d3a980b9786971576b396d0746a95a5e40293ed392e924c0e4492271bc39222e77090bdf752
  | 8, 6 => 0xcee4c0d7cdfdc547cd2c68a3cd221a8ccd087d4bccc2315bccaea0ebcbf8a2e1cbc2a3a1cb82b72ccb644391cb4cccc0cad798a1cacc134fca61dc07c88e04d1c8200e9bc8056c20c7b2b977c7a1eb60c78ef939c77f12c8c74fc98cc6961c3bc65c11b6c57106b6c56e85b2c51ebd74c401c7bcc3c94e1ec397ce49c31a71ffc2f82f95c2838668c24a4dcbc23db30dc1c961a3c1c2c016c1a17268bf932072bf203be4bf043721beaa9bedbe9151c1be46a967be137c31bd919daabd29a123bca76cc7bc2f8825bbe65413ba6412eab94a71c2b8d96746b8acea46b87c35b6b7304f88b6ec6992b6e1f9a3b6b87180b5f3d32ab3a73663b36f1e86b3030af2
  | 8, 7 => 0xf1b3c92ff1585dc2f110d2ecf0cb414aef56e089ee7ae469ed407379ec49cb77ec06ed34eb937f53ea5ac554ea52f08fe9c11186e9642016e945017fe7919837e7484ecae71ca81ee682d354e5b9d19ce59bb07ae57b7d34e4f1973be48b24f7e39c45fae2b31bb3e1daa23be05891e7e052c65fdfdc66f4dfb9ecf3df752a01de2301cddd4e61d9dcdb46dbdcae7700da3e4308d9d7a6ccd9ce1a0cd98aad38d965f631d8a178c2d8a058a1d85ec19bd70629ebd6d9413cd64c5e49d5a17579d58cc4afd56e1b5dd53e2f9dd4950c5cd422d79ed3803890d33ae6d7d3360f72d2ef6187d2ef3c3dd2cc32a8d292fa8ed12c9509d0c5d5bfd0a58c92cf2bfc21
  | 8, 8 => 0xffdc5800ff4ee851fe4a5a22fdcbb131fd3f6a72fc481500fbb07c3ffb8c9ad2fb7f6cb6fb7dff07fb692170fb443382fb10db2cfad91c3efa8ae9a3f9cf5244f98822def9073b8ff8213c27f7e6f7f4f6b1a46cf649ea54f60d202bf5fca222f589f083f4d53b27f42190f3f4063ffcf3f7ad9df3b5d1abf3481209f2d76f2bf2d2750bf2806609f2721ab8
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4c2f82f95b2f317faac905a35a31aba409222e7707b9511f56992b6f7586cdc5d475dbbe82eaf1240227957f719d9378515d5932113753dcd0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xc621240298154809300a900a60152016c0aa40658054805300a900a60152010019020898054805b02a901a60552024c02a40298054805b02a901960152014c02a402d815480d8086101a60152014c02a40298054805b02a901a60552024c02a402980548058086101a6015201c00aa40498154808b00a900a6015201
  | 6, 1 => 0x4c0aa40498154809302a9016005520200000000980548058086101a6055202c60aa406980548040000000300d02034c0aa4058c424805b02a901a6015201000000078c40480d8068101e3109201
  | 7, 0 => 0x1c2020002840c000000100105101c00aa4040005840400050808000000600024202000000080064080800c41030000000a000000040000001800061020000000a980548040000003000000050000000e000284080000000b010c203000aa20600000018000000280000005000000060000000c000308100000000
  | 7, 1 => 0xc000000180007081000000050000000800000008006208180006101000000040030040c0000001000000070000000a00210408002a881a60152010010020200414404000508100000003000042060000840800000008000e10200000002000000080007080800000030002a2020000001d302a90100000005
  | 7, 2 => 0xa0020040400400808000000100000008000084040001081800000000002c2040001840c0068081b60552030000c2040000001400420810000e10200014206000544040000003960152010020a20200000004000000080016102000000060000000c002a881000401010000000c0000001c000000380000007
  | 7, 3 => 0xe00000018000000080000007000aa206000484080000001800000010000000a0000001c0001080800000010000000a0000001400000018000000500000004000000140000002800c01030002c202000284040000002801051010001c2060034040c00000038000a1020002420600000000000000380000000
  | 7, 4 => 0x1082040031040c0005081800c81010002c202002104080000002800000040002c204000000140000000000121010000000c0031040c0007081800551030000000800154408000108180000002000000060004840c0003081800c8101001802060000001c000000080000007001882060003840400000018000a103
  | 7, 5 => 0x1802020031040c0064080800161030002a202000000080000000000000060000000c0003840c0000002800c81010000000a000384040000000800000030000c20600000010000b081a6015201000aa204000000100068081800121030000000000058404000b08080004102000000000000000c0000000b6055203
  | 7, 6 => 0x2001544080000000000c01030000000e000000000005081000000040001c204000000040082880a6055202000000020000001400860818000000700000002d815480c0003081000021030001420200000015b02a90180000004001002020000001c0001080800000050000000a000000000009081000c4103
  | 7, 7 => 0x80000001c0080881800021030000c2060000000c0042081000000040000000a0005840c000000100000002000000080000001c004008080080102000aa204002104080062081b60552034c02a40200000008000000100000005001802020005840c0000001000000020000000e00038408000000300000005
  | 7, 8 => 0xa0002840c0005080800000020000000200048409b02a9018000000200014202000084040000003800000060000000a0030040d300a90080109101c6202406003204040000003800021010010820498054804000000180016102000000000030040c008488080000005000000020003840800000028000e103
  | 7, 9 => 0x60015440c00030808001610300190202001544080005080800000000018020600038405302a9010000e103000242060000000800000008000e103000000000000001c0000000000c81010000000a0034040c0040081000121020001c2040001840c0003081800000000000000600000004000000280006101
  | 7, 10 => 0x6002004040000002000000030000000a00000000000b080800c81014c0aa40400054404000908100016101000142020000000800000018000000300000002004044040040080800000050001c2020031040c00000020000000500108204000000140002081000000010000000c0000001c000a880e3109201
  | 7, 11 => 0xa0001840c00000008000000500188206000000140000003800000010000000c0000001c0000000a60552020002c2020005440400000010000000600000000001544080000003000551030002c2060000001c00000010001610300000008000000000060081800000030000000a00300404000908180015101
  | 7, 12 => 0xa000284040000003800801020000000a000184040000000800551030000420200048404000000280080102002122020004840c0001081260552020000000a00200404000000280000003001902020005840400000018000e10300000006000000000000002800000070000000000000008000000280000003
  | 7, 13 => 0x20031040c000908100080101000aa204000000000003081000000034c02a4020005840c00000020000e1020000000a0000000400000010001510100004206000284080000000800000010000000c000384040007080800000050000000a000000180086081800c41030000000a0000000c000000280000003
  | 7, 14 => 0x1002040000001c00000010000e1030000000e00058408000b0808000000100000008004144040000003800121034c0aa40400210408000000200055102000000020000001c000108180016101000042040020040800000018000a101001082040000001800000028000a1020000000e00000008000508100002101
  | 7, 15 => 0x2a202000284080020080800000076c0aa406000000040003081800161010002c2040002840c0007080800151010000c2040000000c0000000000161020000000a000000180086081800000010001c2020000001800620818000000200024202000000140000002800000050018020600000018000308080055103
  | 7, 16 => 0xc0000000c000000100000001001882060031040c00000028000000700000004000000100000003000151010001c2060030040c000b08180015101000000060015440c002a8818000000000100202000384040000002800c41030000c206000000040003080800121030010020200000005300a90080000007
  | 7, 17 => 0xa000000080064080800000000000000a004144040005080800c41034c02a40200028404000b081800121010000000200008408006208180016102000042020002840400000038000000700000004000000080084880800021020001c2060000000c0000002800000030000000e00210408000708080000003
  | 7, 18 => 0x9080800121030002a202000000040000002800000070000000298154808000b081800121030019020200000008000a880800000060000000600048404006008180000004
  | 8, 0 => 0xe00054404000000100000003000000060000000c00000008000000500000004000000040000001800000050001c202000284040000001000000030000000200000014000000100000002000000040000000c008288080000004000042020000000c000000080105101000000020001840400010818000a102
  | 8, 1 => 0x80003840800000028000e1030002c204000000040000000800c010300000006000000040000000000061030000000a0000000800000030000000300000006000000080000000800801010000000a0003840400000010000000500000004000000040000003800161010000000400000014000908180000003
  | 8, 2 => 0x2a2020005840c000000180000001000242020015440c0007080800000010010020400000008000000300000001000000020005840c0009080800000010000000600018404000000280000002000000040000000c00420810000000300000004002004080000000800161010000000400154408000000100000003
  | 8, 3 => 0xc000000080000000800000020000000e0000000400000018000210200000002000000140000000800000030000420600048408000b0810000000600000002000000040001081800000020000000a000000040040080800000060000000e0000000c0000001800000070000000400000008000000080000001
  | 8, 4 => 0x2022060001840c000000100000005000000040000001400000038010510100000004000000040000001000000010002a202000000080001081800000070000000e00200408000000180000005000000020000000400000010000e1010000000a000000040064080800000020000000200000008000000280000005
  | 8, 5 => 0x1c206000000040000001000021030000000a000000080000000800000010000c2060005440400050808010510100000002000000180000001800000030000000400038404000508100000000000000020000000800000018000e1030001c2040000000000030808000e1030000c2040001840c004008080000003
  | 8, 6 => 0x4000084040000000800161020002a2020020040800000010000000100108204000000040001080801091010002c206000000140000001800000070002c2060003840400000028000000100004204000484040000000800551020000000c0000000c0007081800000060000000200018404000708100080101
  | 8, 7 => 0x24206000000040003081800000010000000600048404000000100084102000000060005840c0000001000000070001c2060000000800010810000a1030000000200200404000000100006103000000040000000c00050808010510100000006000000080000001000000020001420200000000000000080000003
  | 8, 8 => 0xc204000000040000000800000020002c2020000001c00000018000000300000000000000040000003000000010000000600000008006208180012102000000060000000c00000028000000500014204000000040000003000000040000000e0015440c0000001000000050000000400018408000000080000007
  | 8, 9 => 0x20a202000000140086081800000010000000a0000000c0000001800000010000000800058408000000380000003000000060000000800000028000000100000004000000080001081000000010000000200000014000b0818000a10200100202000000000000001800000010002420200414404000000180016101
  | 8, 10 => 0x242060000001c0000002800000010000000a0002840c000000080105101000142060000000000000010000000200000002000000140009081000000030000000a00028408000000100000002000000020000000c0000001800161020000c204000000040000002800000030000000600000000000000080002101
  | 8, 11 => 0x20021040800000008000000300000004000584080000001800c41030000000e0031040c00000010000a103000aa20400000004000000100000000000142020015440c0000001800000030000000a00038408002a881800161010000420200000004000000080012103000000040000000c004008100002102
  | 8, 12 => 0x6000000040005081800000050002c2020000000800070808000000500000002000000080000000800000030000c2020000000400600818000a102000000060031040c0003080800000020000c20400000008000000080000005000000040015440c000a88080000002000000040000000c000908180000003
  | 8, 13 => 0x60000000c0000000800000010000000a00200404000000100000005000000020015440c0000000800021010000000200000004004008080012102001882060004840c000000280000007000000040005440400000018000000100000002000000040000001800151010001c20200000008000000180000000
  | 8, 14 => 0x60000000c0007081000000060000c2020000000000000008000000100108204000000040005081000000020000000200000004000000180000006000000020000000c000000100000006000aa204000000140000000800000010000000200058408000000280000001000000040031040c00070810000a101
  | 8, 15 => 0x40000000c0000000800000020002420400000014000000280000003000aa20400000014000000180000001000042040000000c0000001000000060000000e0000000c00000028000a101001082040000000c000b080800000020000000c00048404000108080055102000242020000000c006008080000001
  | 8, 16 => 0xc2040000000c000308100000002000242040005840400000008000000100000002004044040000002800000050000000a0000000c002a88100000003000000060002840400400810000000500000004000384080000000800c010300000002000000040000000800000050000000600008404006008180000001
  | 8, 17 => 0x30040c000000280084102
  | 9, 0 => 0x100000003000000060000000c000000080000002000000020000000400000008000000200000002000000080000001000000020000000600000004000000080000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 3 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 4 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 5 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 6 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 7 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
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
private theorem z6 : ∀ i, 0 ≤ i → i < 160 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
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
private theorem z7_832 : ∀ i, 832 ≤ i → i < 842 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 832 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 842 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720))) (range_split (range_split z7_736 (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))))))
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
private theorem z8_624 : ∀ i, 624 ≤ i → i < 626 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 624 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 626 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 z8_576) (range_split z8_592 (range_split z8_608 z8_624))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 43 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 43 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920920305687546680602238420992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [7, 13]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105790__k11_aux

theorem PEqualNP.Outside.V_meta_105790__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920305687546680602238420992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920305687546680602238420992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105790__k11_aux.upper, PEqualNP.Outside.V_meta_105790__k11_aux.lower⟩
