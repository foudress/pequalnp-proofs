import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130383__k11_aux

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

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0x5050ffff5050ffff5050ffff5050ffff5050ffff5050ffff5050ffff5050ffff
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0xf0f03333f0f03333f0f03333f0f03333f0f03333f0f03333f0f03333f0f03333
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xf0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000ff
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0xccffccff00330033ccffccff00330033ccffccff00330033ccffccff00330033
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0xccccffff00003333ccccffff00003333ccccffff00003333ccccffff00003333
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xfffff0f0ffff0000fffff0f0ffff0000fffff0f0ffff0000fffff0f0ffff
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xf05000fff05000fff05000fff05000fff05000fff05000fff05000fff05000ff
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf0f00033f0f00033f0f00033f0f00033f0f00033f0f00033f0f00033f0f00033
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xccccfffff0f03333ccccfffff0f03333ccccfffff0f03333ccccfffff0f03333
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xccccccff00000033ccccccff00000033ccccccff00000033ccccccff00000033
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf00000fff0f000fff00000fff0f000fff00000fff0f000fff00000fff0f000ff
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfcccccfff0f00033fcccccfff0f00033fcccccfff0f00033fcccccfff0f00033
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfcccccfff0500033fcccccfff0500033fcccccfff0500033fcccccfff0500033
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_21
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (21, 5), (16, 20), (21, 20)]
def r1sG : List Nat := [16, 17, 21, 16, 21]
def r2sG : List Nat := [0, 1, 5, 20, 20]
def mpG : Nat := 0x1f
def pool6G : List Nat := [23180290818048]
def xsM : List Nat := roots_21.map (· &&& dom_21)
def goalM : Nat := goal_21 &&& dom_21
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda66e057
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330000c000c220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 22 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7e96
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6386
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_21 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_21 goalM u ys) : RunD dom_21 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_21 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_21 roots_21 goal_21 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_21 goal_21 := by
    have h0 : isConstB dom_21 goal_21 = false := by decide +kernel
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

end S_21

theorem low_21 : Lower dom_21 roots_21 goal_21 4 := S_21.noCircuit

namespace S_22
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (6, 4), (6, 22), (16, 20), (18, 22)]
def r1sG : List Nat := [2, 16, 6, 6, 16, 18]
def r2sG : List Nat := [0, 0, 4, 22, 20, 22]
def mpG : Nat := 0x3f
def pool6G : List Nat := [6622940233728]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154000280028440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3232d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38f28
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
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

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 4 := S_22.noCircuit

def isoMv_28 : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_28 : Lower dom_28 roots_28 goal_28 4 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22

def isoMv_42 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_42 : Lower dom_42 roots_42 goal_42 4 :=
  lower_iso isoMv_42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22

def isoMv_50 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_50 : Lower dom_50 roots_50 goal_50 4 :=
  lower_iso isoMv_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22

def isoMv_52 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_52 : Lower dom_52 roots_52 goal_52 4 :=
  lower_iso isoMv_52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21

namespace S_29
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (9, 1), (17, 1), (12, 4), (13, 5), (21, 5), (12, 28), (13, 29), (16, 20), (21, 20), (21, 29), (24, 28), (25, 29)]
def r1sG : List Nat := [8, 16, 9, 17, 12, 13, 21, 12, 13, 16, 21, 21, 24, 25]
def r2sG : List Nat := [0, 0, 1, 1, 4, 5, 5, 28, 29, 20, 20, 29, 28, 29]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 1
  | 4 => 43
  | 5 => 18
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3a303694
  | 4, 0 => 0xfb4375fcf247dfc6ec73bb34e20582c4dc9878b9db09fb83da118ca3d7bc89c9cac84ee1b62c23d8b293a696aef2def9ade290bdab3756f3aa5271b9a9981060a89ed4e6a4e6fa879fa33eb099d867948774a90382e15edf803cf6fd66430f93655230a26191f9ba6160c10c5c4e3de3592c997757a08a914ea4f45b4658d5063e8620be39ba17a0378d27972d9855e72ad5abdd266223a61fed79861d668d701815fe7d0b4ff38e0b029ccb
  | 5, 0 => 0xe14b216bdc9a0b92d7564fbba05e836f95e373678ff03746872b0d7a865805667f3a6b5974bc402664e0fdab57a08a9155199e7b4ea4f45b43d60cad29faf0d10b4ff38e0a23838c
  | 6, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c000022222222cc00cc0222233330000cccf3330000cc44cc030303030
  | 0, 1 => 0xc080c0820202020444444440330033cc80cc8332233220c0c0c0f3333300
  | 0, 2 => 0xc0c00030303333808000022220000404040403033333444400030302020
  | 0, 3 => 0xc8c8c8cb3332222ccccc0c33220000c0c0c0000110011cc88cc023232323
  | 0, 4 => 0x33303330
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x851cd4085011414018340851894085406408500f4085004408038c408034c408b14042850034146243408a14942051c640851c641401034
  | 4, 0, 1 => 0x851d440063034099140408560940853894140343408624c40853494085197415618340851d5408050c40851ce4085013408718c40851924
  | 4, 0, 2 => 0x140503408550947451c640850184147183409c140408a14740856c6408501a408558641403834
  | 5, 0, 0 => 0x2140350808500650a0140194215f006508500625400850064782140195d08500650850060d401401834002285010008518940850071940085014400214719022850065
  | 5, 0, 1 => 0x2140390008018c4
  | 6, 0, 0 => 0x850064
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3102d6cc6d6dfd06d7e4acedcdf0
  | 0, 1 => 0x37c0d604a4ce4af7d7dfdc83ffff
  | 0, 2 => 0xc828df53102c4802433bf4808d60
  | 0, 3 => 0xb7f3f6effebc4837c0202f7f7f6f
  | 0, 4 => 0x3df5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe0296ce60297f01fff80fe03ff0
  | 0, 1 => 0xe7829605a4c67fe7839ec003ff80
  | 0, 2 => 0x3fffa4029005a4007f5a03fe0
  | 0, 3 => 0xfff3fecffc3980fe00613e60296f
  | 0, 4 => 0x3ff0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 33 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 33 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 33 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 33 then wireAt i else 0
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
  | 4 => 20
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfde970b7f0d483acecbbbbbee99c27f1e8a74740e14b216bdc9a0b92d7564fbbb25d3a2cab5ba4a79a44d010865805667184a9af618f55705931185155199e7b2d78590c2af6a5d229faf0d1159ce3aa
  | 5, 0 => 0xdf04d5e29d29867a9655067c8c6034cc6b7d44eb68219fae2e4aa4b6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3a410
  | 5, 0 => 0x26
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 1 => checkCutEntry dom_21 roots_21 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 43 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 43 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 7 := by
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

theorem low_29 : Lower dom_29 roots_29 goal_29 7 := S_29.noCircuit

theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444, 0, 2)] (by decide +kernel) (by decide +kernel) low_28

namespace S_54
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (2, 34), (6, 4), (6, 22), (6, 38), (16, 20), (18, 22), (18, 50), (52, 20), (48, 32), (52, 36), (48, 50), (52, 54)]
def r1sG : List Nat := [2, 16, 2, 6, 6, 6, 16, 18, 18, 52, 48, 52, 48, 52]
def r2sG : List Nat := [0, 0, 34, 4, 22, 38, 20, 22, 50, 20, 32, 36, 50, 54]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [57398815358976]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 19
  | 5 => 14
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf0165126e794ad76dd17093fd4bda8dcd19745bbbd9da288b66378d7a3d5e3929e1cc7289dde2f5c804afdb77d74d7637d22532a7910d40659976d4f3fcfae593242303926a1320f01e46495
  | 5, 0 => 0xf5222b96d19745bba56c3aed9f7c71e19f2d00d69ac8fd7986e9c2f85d3dccc25330ac99359d7af42e6351430ee9ea8c0b24ce3b0784a33b
  | 6, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000aa00a000aa00015400000156a80000028000044004400440044aa00aa00a000a154015400000002a8000002a800011001100110011
  | 0, 1 => 0xa000a14000000140002a802a8028000055004400550044a0000000a000014001400140014000000002a802a85000500050005
  | 0, 2 => 0xaa00aa00aa000150015001500152a802a8022002255005000550050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1048e41288640a80940ac89410408468824418886412806413164409109412c864510c9411106411c864104a44188204
  | 4, 0, 1 => 0x1048f4104e44105604
  | 5, 0, 0 => 0x20910801288649882a22883251144c0a88a20a88650082a220c415114031048801054040082b22002a2252220a88a2805445
  | 6, 0, 0 => 0x105444
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa8f403df8001bdf8e3e00ff0be42
  | 0, 1 => 0x71d5c2f803fffa802a3807fd5c7
  | 0, 2 => 0xff0abbdfef7ffa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbbfcc2fcf431b4fff3d24cf40e4b
  | 0, 1 => 0xd100ffd33f48b42af80b6d507
  | 0, 2 => 0xffd3bfcf6d3bf8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
  | 4 => 20
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf5222b96e5cc79c8e228e26bdef490b1db30d42db2b6f19b86e9c2f8817b3d717f161130699b91185330ac993d61d528359d7af42e6351432d33b64321c0a57015e9732b0ee9ea8c09ca4578055195bd
  | 5, 0 => 0xff2f4bbfe8206d5ce1d84caccf0cd7f99f5e475985bd89af3870716c165a03e51198c239
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5818529085
  | 5, 0 => 0x1885a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 1 => checkCutEntry dom_50 roots_50 4 s ws hint
  | 2 => checkCutEntry dom_52 roots_52 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 7 := by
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

theorem low_54 : Lower dom_54 roots_54 goal_54 7 := S_54.noCircuit

def isoMv_58 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

def isoMv_60 : List (Nat × Nat) := [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 7 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (16, 0), (2, 34), (6, 4), (12, 4), (6, 22), (6, 38), (10, 42), (12, 28), (14, 30), (14, 46), (16, 20), (18, 22), (18, 50), (52, 20), (24, 28), (26, 30), (26, 58), (40, 32), (48, 32), (44, 36), (52, 36), (40, 42), (44, 46), (44, 60), (48, 50), (52, 54), (52, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [2, 8, 16, 2, 6, 12, 6, 6, 10, 12, 14, 14, 16, 18, 18, 52, 24, 26, 26, 40, 48, 44, 52, 40, 44, 44, 48, 52, 52, 56, 56]
def r2sG : List Nat := [0, 0, 0, 34, 4, 4, 22, 38, 42, 28, 30, 46, 20, 22, 50, 20, 28, 30, 58, 32, 32, 36, 36, 42, 46, 60, 50, 54, 60, 58, 60]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [15453527212032]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 61
  | 5 => 670
  | 6 => 1303
  | 7 => 386
  | 8 => 24
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf4e65762f38a6043efb01aadecb0e1c0ec521d52e7fc4867dfec2d71dead96cbdbcb8bb8db0a175fcd5529ccbd3aaf96bb24bdadb3422558af87c16eac56985ca1c625dca1a69c63a111b9399d0ae22398a421bf960c68d995768b7e8b97c9d38470dfe47627d05472c50da370af1bba708ff8ec6dcd77526ac221e75ebb6a855a5da38e5925a35857e8738e569c1746555d412a535a3c6d514db1e14fc17350476aa09042f8836842818c0641b075733f129ee43eaf7e123454a50f3440696c327be9773251cc942f0449be2aa98d7c28085235257fb95223c725d721dce26521a3b68c20e16ee61d68c0c91371f2060fc43a42
  | 5, 0 => 0x1946e7521876250f1726c36c171d87e815d005ec15aac36c159e65bf1560f5a7150a29d714f4f2bb14b3819d144c466b1363a05f1338757013307e131320140313171e1c126e5db2124424c111b53acd116ddd3e107ec6091052e449104eaa810fc43a420f560b5e0f2f57180effc2d00eda876f0d726a9a0d2703ac0d119b0e0bc43d080baad3c60b75325f0b5c78b10b538c720b163d770b1005f50af689410a4f4f1a0a4eb2690a07cf4a093260b7087e0ed407f714e707f1d61807d8e5c60701b6bf066684d7062014ae05cd3d2b057b8d7c056acb5804a2d90e0384ea5702d76c2f029fe9fc01e93a97019c2f47015b3c49012223db008e7d8a00592530
  | 5, 1 => 0x34dec97534d2cb4434c7ff26343454c533a62bd832e8a5c832747e0531efca6031e9716e318da84e315e2df3309c14ea3023e875300cb4d62ee6a0fe2db1af352d3c24192d2a22902cbff30a2c78a5b42c0346bc2bf0a8962b84b0a32b80e1b22b59952f2b34342f2a6cff132a5cc02b2a1beedf2a0cf20129dd6549289beb6f2868e92227fa2e1c27bbec8f2726b373261df66925d63d4a254b26d224f3b09e24a89c312437733e241cb7bd240f43fb2399a123237d7b55226ccd8a21f0966c21a6b9b4218b4d39215fc337211ebe2d20e6ab0520bba4a3200d28ae1f8a27511f31c3f01ec175cf1caf57e61c1be1a91addbcf11a13682319618d0b195c8fca
  | 5, 2 => 0x4d553e544cd4696d4ba1f7fd4b18a0a04ad054414a63ccdb49cc0b164950f2744928e1614900bcb54825ed44481b7f7947c4b3a94678557b45d1a7ee459ea5a1458585bb454282b44503457b44ed3c294418fd6844003684434193a543085e1e42d893bb42b28f45429b9b364280e35142736f004264286a4203fae2410b474f40b337d44030fadd40144c3d3fbbfafc3f8881523f7363003e26693e3de537df3d41182a3d3941403c9a855f3c5ce67f3bfcf8473bfb80033b845ada3b5aba4d3acea9173a8b30d33a202d2239d10fa53944c86438c7db803818155d37c0756637b4fe61374be7e0370c857f368f023235a8a63e35588b38351ad26534e7acc5
  | 5, 3 => 0x69f841b469c339f8698805b8678d08b967876083662e822264890a166462c8a663e07ada63b60f3e631b1f3462a0b547628a08b2625b9a61623c5e536222f8a861627b3561319d1760b49e32603e1a9d5fb56d315fb1aa155f7fcbca5f66b4705f2ce2b95ef766505e8fc62c5e0c38285df840a25d8e515c5d080de55ca015535c93e7c55bf7b4935b2372f45b1af45e5af9c4db5ac63c485a81a56f5a711e425a6efdbf59ff46fe5980b0c0593235d2590732af5905758958fe92bb588b0376578bd61c575d253056016c4d55f9a5565520dbb9551d7e0c5505c0945476827954705b9a5468a3fa5419a12e5382d5db51f0195a503ce6e94da0c1bc4d86fcc4
  | 5, 4 => 0x82c46e6e8289879881e3683581e24d5e8193baa080db3d5680833f1f804e2af7802e32067f9156e07ec902cb7eb66a3f7e8093fa7e6759967dc913b27ca684da7c62d6737c35fd1c7c1248f27bc685fa7b7197ae7af607447a56e5a37a0c621379dfee41797886df79026621786d6b3e78592f7377d1e78a77b761ee76f5c82d76d14245767766f5765197f975f683a575d05fb8759c043b752322bb7482023373645abf735d4b7d72fb6304729ddbb8727d517a72533a8b71d31b7471a6181970de7e1b701674bf6fc0c8c56ee8565c6ea3653a6ddda05a6d6c26766d59f3b86c97d0256bc713b86bb81bf56b9ecba76b5913cf6abcf7816aa959986a118015
  | 5, 5 => 0x969963d195a2a978944e4244941720c193d7bc0293aca67a934a6f45928ee4a792250c2791ca666291736f0c915bfd889114f09c8fb30df98ed942828e6e39ac8e58da9e8ddbd2578dad04088d40d1e68cf685448cf209c68cef89a58c8d05868c7d01418c663eff8c1508af8c0be01d8becbfa48bd921b98bd345b28bb91c8d8b55d3ba8b135cd98a57690e8a2a07428a17af0289cd8ca489c3297e89b9a2cc88b42f2887d807de8737fc31871fd58b8700c97886f224b7868e6750866cbf30863e6ffe86072c3485caf4948593cfa084b9fc8c8495cf15848c6013847824708475c8cc844a7ffc83d6de7a83d33a73839b0a2c833a6d2b8303443382d8942e
  | 5, 6 => 0xaba3f62bab21e2f2ab018cadaaea31ebaa49b2c0aa04c8b4a95ec538a91918afa8b5b9a9a89f9277a890264ca7f33cbba7eed6cba78d258da780c7e0a70989b8a6e9dce3a61ee491a5ec262da5af5676a5a06c06a539ceb5a526614da50dc45da4bf8d66a48ea3afa3f80afea3f64db0a3e09118a341aebca2208422a212cf14a1d7b7a5a1d6c832a18ceb7aa07f2c87a05371779ff997a49ff80d559fbc00269f58d32c9ec894819e7bdd6f9e139da19d6606539d63e36a9d62a9de9cba8d9b9c219ca99bef9d5a9b3fa5929b2702f09a57292f9a3715439a1e4cf499dc415999a45b54994874549948057198f3762898e6e16a98d472bd987a5e0a9729e7e1
  | 5, 7 => 0xc1ed3a8fc1e5d7c5c1a02a01c193cc54c160ca07c0867905bf600b9fbf0c84b1bec2a7f9be7a219ebe414cbbbe105d8cbe0b0f72bdfd9816bd2dc9d4bc755c3abbfe5100bbd677f9bb8c9b41ba391b8db9be07d0b9afeb1db96bd7a0b8c5a30ab8b4ed9db87c212ab87b7fdab7cf8d04b7cc0012b6acef8db665ec04b62932a7b60a2f3cb5febbdeb5604c5fb4bf379db468a09eb44c1b34b42eefe8b3ef45cdb35b09e5b2d30ee0b2b0f372b23489efb1dd4ea0b1b8aa7cb1938fe7b0476242b0470afcb031007caf790358af2e0c5faef32589aeccd2c4aead5511adcd757fadbba68fadb09116ad50a2dead303cc3acffaaa5ac8da4d6abe656b2abc73db2
  | 5, 8 => 0xda63ee55da084f65d9bd6d5bd88e0c0bd88d207cd8806237d8551967d8115138d802e180d717576bd6f5525bd6dd18c4d66dce3ed63d7fd2d6312225d574f113d4aec211d4844b6dd44c2001d43bcc69d2232b07d182def2d150430ad058efbfd03c371bd01d33b0cf82fcfdce685065ce5bb87cce2fc3cdce1a3652cd66bcfbcd25a4e8ccd8d6c6ccb6468fcc63c8decc028f43cbdc80f5cbd60f6ecb361b8ecb04e8d8ca22a659c9c36155c977c3acc938923dc92de6f4c8cc828bc8579f71c811483ec77f6f3fc6ae4cf9c5f87da5c5e2fbfdc5ca2d10c5272c5cc4b9b525c41f9962c4063f1ac3a8346ec36f5bc0c332a662c3222c58c2f62c0ec24cba84
  | 5, 9 => 0xf1c92000f1c28c4ff171b7a9f1622debf149743df054e835f02c3614f00c1f08ef780e35edaf0bc3edaef4bfed683c7fed54c842ec402aa7eb7de7e7eb68c995eb34814ceaa32947ea9341a2ea0faf9aea05817ce9e79c6ee9e3208ae8affb5ee81d5a66e7bebc20e779c16fe758c1c9e67fc116e676cd52e62fa592e5b15906e4c31a61e4acfdb7e4a0b054e3bda764e32e3a24e301ec14e26aa3e5e1dd51f8e19273b3e1644e7fe1624e32e1547482e13bfb99e0ddf0ede045bae8dff7590fdfc3b5f8dfbbfe58df96d78bdf758a59df39fe05dead96cbde91b940de329dd6ddded803dcbec893dc099c18dc003f03dbac7a02db3d412edaf38eb0da6c79da
  | 5, 10 => 0xffc2bd93fe384cedfdd0abd8fcab46d8fc1b8c4ffbe4a1d3fb537b46fb4f000dfaac3863fa931547f9be1be2f90c8e6ef8d907d3f800e924f7e77879f7a23659f6deb52bf6d96711f6234055f5e1619df587e2f8f4e8be98f4a7c461f43820bff41b53d9f389e6d1f31d27caf2b363a2f2ae439ef2971fb4
  | 6, 0 => 0xdfb81030dd5380c0db524210d76710b0d74a34c0d448b8c0d281b5c0c86ba950bee13650bd6997d0bc456450b3624280aa9d6310a6374660a609f890a527e2b0a49ecec0a33b1500a0cec2109ee013909e2d53209e0b102098fe0db09044ebf090390ad08a7709b0890bc3b08733a090851498908205a7907f9df3807ebfddd0765a35007231fcf06ef9f1906e15f3806abd90706974ad30661fc4f0618e61706134596058e2608057b8d7c055c6c69051f0cfe0502d10604a05ba20480980c043edab10419fed804026b0903c31268030bf0b7030ac9e402e8ae7602d76c2f02cf8343027a4c730238f43f02274ca801bb2a810192db44015b3c4900d18550
  | 6, 1 => 0x18cc313f18cae1d418b0635f188be98d17f4878517dfa02517c8301817b72a4317a2b9c0172ce09d16f1f60216c23c9a16c101f2168fbb5316783136167340ec1664c880161ab70115fa534e15aac36c159e65bf15908464155ee760154434ba1514e15f143dfa1e1405514b13f1ffef13eb7c0713e31cb513b4ace213a1e3991397d12f136650641352fa221342247e132b623c13171e1c12e7204b12cd41641295a8a6127a2f551249a9471225b3b312206e17121af6f71215a8dd11d6915f11c935f611bac9bd116a65a7113d7a2210faba9710f68a0110a43e31105a617910408c350fcf02680fb37ba20f36a4ac0efa62fd0eac29260e9b23420e75b9a6
  | 6, 2 => 0x255adc75255616f8254f81a9254ef49c24b246832446d086243851412427cd1b24217681240c9be823f5d9a623e1958623d5027a23c109bc2397b8ce2336169d2325312f232494f222e7fc8a22dc4a2222c958df22c72bd022bacd66226651e722599ba021e6644420f8cee720e370312045ccf7200d28ae1ff3064e1ecbf1fb1ea00b691e51df251e2c96451e20ac6f1ddee2301d9a48c31d0846901cdd1df91cb0665f1ca9f0671c9d9d391bd08cd21b79593d1b21a7391b0fb2051ae502001aa4217b1a6e98f81a1885e31a0fb8521a06094419ead2ba19e4b96519d4c67b19c1940a19b565d919aa5ef61981749d1965a1f8193db173193797e518e9385c
  | 6, 3 => 0x3173b69d3148564b312dde463107cea030d7a01830d5410e30d4066630a95259309c0ce3307d75ec300f9c5b300ad86e2fe344ee2f7b8cc52f5eaf252f562a962f0c4dde2ef126682eb85ff82e8438402e3d17662dbb551d2d91e3a02d8b32a72d2a22902d1655172ce045d82c41571c2c0fc8bf2c00a5b42bc532f62ba8cae02b77dbd02b4b67b32b1fb55c2af539792a1beedf29e206dc2989fded29186e5428c5c70f28bf2d9a28b3edc02856b96c284bbf3c2841b5ce283a9c8427b6cc9c27965c082759ec6027591264275790002742a8a0272b38932715d65426cf8f5626a7d8c8268fce3e26777f2f26753ad626749b652668dd292598811d255e1a80
  | 6, 4 => 0x3df499fa3de6c6c73daabd423da32a103d2b0f413d0e9ad93cc908a63ca6435f3c5e25813c23b2963be4ac673b845ada3b6252c43b52e0d93b2fb92e3b0bd35b3adae44b3a8b0dc53a8166bd3a40d9be3a202d2239e73caa39d592e539ac90613955a45e394bf5503933b75138df016938a271dd389bb611385d20e9385962ff38169c0937e0ff3437c2880237868d6337761b5d3750382136bcf4db36b77c1a3698132b36753d5036676096363ea1a2360c3e2f35e61fde359d0d1e34f244853494fb79345f73d633f58b68338ef23433126f6133000279325425123245f358323d374132150cfc32117f9c31f2a49931ca2eb731c95a6231ade79b319a0936
  | 6, 5 => 0x4acad04b4aaf11574a82b9ea4a6a54594a04a56b49e74f9549cc1cbc498932ee496ce94749692f0a492a5935491f5252490417a748b25dcc48ad984f4825ed4447febe8c47697ae1473d237447395e60465afb59463f7de1460647aa45fba76845bf9dfc45be3f38459fa93e45817bbb457de5194520799c44ef388b44b485bb44832e7f446cb854445e1ba7445bbfa1444b92d343934ea74354e2ce4326a972431c11f542df8fbb42db43c042cedab842befb0e426e683041d8b2e841a9607c4199e8ef41782dc64164a37e415f13da40d54fd8406fadf33fff155e3f82d7623f6de0e93f691b6c3f1c20c33eba89993eadc2b23e9b34083e70ef873dfba2d2
  | 6, 6 => 0x585017a45828e11c581566475810a0ca57e87780572036c4571ddfb9570b4f6456cedfbc56b37bf0568e7d495669f0b8565ef082562a26dc55d5bc5755c76c0e55a2865c559d74af5592dd68557557385520dbb954df598f54da941254ad4c6d5485f4a053a1a12e537a43e4530cb3b45309d84a52b449ca523c1f2c522544cf51f7c9e351db454351ae2e8a514bd8035100f51a506dd66e504da6ad4ff924524fe532014fa073454f97a7cb4f9144e74f783a1c4f5999784f1cb44d4efb8ecc4ed66b7b4ec8aaed4e7e7c934e7949704e0866dc4ddd67ef4d5eab4d4d553e544d1a39c34cad04f24c4ed2444c49e4e84c1290954bb9f4bf4b86bb114aeaa48c
  | 6, 7 => 0x64de864b64a094af641054e86409eed563a84da7634f02206328945262c5624062c09cc3627bdfc5624dd5b26217f8a962061a6e61917c2061319d17608a9f4d601d232e6011003f5fd0dee95fbbf19b5fb56d315f94802f5f8dc6625f7fcbca5f67121c5f5243b95f1242735d612f835d392c2e5d10cdad5d0ee82a5d0026035cfa22015cf95a825cc431455c97d9d85c8ae1e35c4f97f55bf046185be37f315bb4a2405bb3340b5baced635b7df21b5b1dbe3c5aeccf2c5ab1c6ff5a937f8c5a866d6d59f5070459cee07559a61fcc597cd536597564c359709f46596705d459483033592f25375910d8c958f064ae58d9169658d6c8c458b5c9d85852b08f
  | 6, 8 => 0x73bf00c0738fd9aa73476e48733cb358730b78d672c9ec477298149671fc148171de74b871c3083d71212e76711e53d870ed2122707fe49b7071bb1a704a43346fa992ac6fa5e1dc6f83f2a86f7209c76f5b014e6ef930d36e98f9146e83df5d6e430f906e2a7b956e10a2af6d8421196d70962e6d5180bd6cc861436cadf69b6c019e1d6bb439126b98a5f26b4a05286b0a8a246ac8e4b76ac7d4356ab36eb16aa1c4a86a5fce9d6a52ca776a4ff6426a3fdc2d6999480f69826b8e698147d5695c3006689ebf0b6810a96d68063ba867fa772567363b02670a28656692ab18664e4d36663aad9665eb532365d1977c65bfd43865b394fe6556dc7d652cadbf
  | 6, 9 => 0x7e91a7a97e8f491f7e7082287e6759967e0117047dbb74cf7d73df1d7d56be527d4b07027d2307bf7cbe872b7ca684da7c98a37f7c76bba07c61a6467c2e4a1b7c1e05457c0006f87bf479ab7bbed8447ba480947b62296b7b3e03167b1c73997b1536287abfeb387aa403827a2fde807a2404b37a15204d79f7ad4679c09e62799bd0d2795c42f17941101878ea5ebf78bb6ab07883cfed7835483c7827512878228bab7772ae78771b280e7705250077049cf476f2b3ef76e6e38d76d1c53b76d1424576c2f19976969a2c767914e17664350b764cbd7476034a8c75f683a575b4713d759a9bf97595e6a474fff23b747417fc7414447c740b5db073f8e79a
  | 6, 10 => 0x8b29959c8a5eb7308a26ba5b89f0da5c89ee9fe189ad65b68972988e896e05c28906aff288f1c89288e6d1a888da5885889ea5918865ff6a88615284884046a38783a2e48771da638767d63f8726d4f786c0fb0f86b8280d86754a4f86729a3a85ea1fc485dee41485dafbee85d3f3cd85c73d868590463c853e8f66851f67c9851308818512680b84dc4bdd84d1b017849976408495cf158484817e8462fab684223fc983b8fc2b838ca4be8389f37183706a15830753fb829c0a61828ed1ab8275eeb3818db942815525238134bbfb8126daa080fd8a2a8090ad8580833f1f8000ff177fe2c9ca7fd4c3957fd2c5617f9b48887f8b7b1d7ee9505e7eac632a
  | 6, 11 => 0x997cf62d9953c1c498a88475987a5e0a9840027f980acfef9769616e973d11a49713cdbe9712f78996d18d519560467f9524f72d94d0c13b94ca19c49442e2f4943b9448943ae17f93d3a2d693c6946793794ea99377c9829325af7d92fd633392f0429c92cd521192b8a635927e96409255111d923a559c9235901f922eaf8c9218afaf91682406914db689914a00fb912aacb79117a16890ae55fa8ff3b6008ff3870c8f31d1008ed942828ebb876b8e8aa04d8e620b7b8e60b6ff8e5e24428e2ac68d8db74ff48da777998d70fc448d4f61cf8d259f0d8d208b7c8d1e7d4a8d1b07118ce5db958cad0b488c635c9c8c333b078c19ae188bdc23338b9126ce
  | 6, 12 => 0xa7f76650a7f0f797a7dd6ef3a7ba7c0da775bf0fa6c60f6aa6be253ea6944b58a67f7cf5a6760004a66a4e0ca646b897a5d92867a53d7b98a53813c3a4fa5ba7a4910bd1a474e597a31ce39fa304cd06a2e32719a2e104e6a2b1a6b4a2534b17a248c500a240d1b5a237d849a1ae3550a14dadaca1183b5ea0cb2c81a0bc6e61a06c2486a04697daa00c0a8f9ffff8ce9fe6ae769fc48e2a9fa3b9ec9f7b0c909f3b0b0a9eb9aac29ea9f7f49e8eac7e9e6a7e909dc513f69d1c90549d127c989d0a80149cdeac879c9a718e9c84b7a89c48e4109c2618e49bcf4d149b85b7439b505ba49b461bb39b1169a89aa5df9499dc415999d4735c99ce5ffe99c9c3c3
  | 6, 13 => 0xb427bc99b3ef45cdb3e16472b3c68413b3bc4380b37bb681b366c638b3520403b331d9c9b26930b2b25ab3acb1d5d41db1a3da30b146c7bdb10e7ab2b10acb23b0dbd1f0b0d681f9b09e8130b0915209b0476fefb03674a0b005a0e1b0030e90af33a48aaf2f2154af2e0c5faf152223af0dcb3faed0d5b3aea4f429ae1cb33dadbefe3fad67e6d2ad485bb3ad39bea2ad30682bacf0904eaccd01d8ac7798d2ac5e3149ac337a87ac31d9dcac233dbdac1a73eeac0e4b8fabdbe112aba33d77ab97c7faab5d056fab184efcab0b5772aaf96517aaef51d1aaa6b8c3a9cccba6a97a9527a944d574a94448b1a941a11ba92b7524a8c2be7aa85f521ba85ed653
  | 6, 14 => 0xc00db739bff883c9bfbe0a55bf8f52aebf6d94c8bf62fb41bf0a1cacbee12440bec766bdbec6c7dbbe9df0f4be5b565fbe27e22ebe155b5ebdecc98bbdd6fed7bdcb216bbda3e17abda1e105bd969c64bd765beabd2c4350bd1c6af5bd0aafa5bccf8b29bcab642ebc5acef1bc40f9adbbdfb473bbd686abbbc468fdbbc139c4bba8e237bb94e257bb535b43bb459590bb3540b5bafad075baf97802baf4b285bade4529bab30a89ba88e31cba0fb9d3b9d7929eb9bfc0bcb9b4dc6ab92fd421b8a02737b88e7d9fb869af75b84d102cb7c4c3bdb76e7596b7540012b6dcc99bb624d368b6178b31b5d61797b58fe44ab56a0911b55e8770b51f892ab448b408
  | 6, 15 => 0xd0409687d03f5de6d024832fcfa6de26cf993659cf8e8bc0cf246f1ace5bb87cce2e9e1ece16fb7ece118e6fcdc70e88cd85bc38cc9a9177cc836275cc6db820cc63c8decb7bdc5bcb0b08b5cadbdbb0cad6cc7eca011d10c9f0e8f3c9cd815bc93a2125c938923dc88c9b9ec8702f0bc8188d4dc7f99dbdc7d06a8cc7b0785bc77c1925c68fb06cc687eae5c67464f6c62e3ea9c61cc3a9c5bf74dac5aacc6ec5660f70c5132b72c4b9bd37c46fbcb5c45faa35c3d3be16c3abbc83c3950681c37c78a7c32f78c3c2b50c7ec2b435f5c272568fc26535f8c20ad678c201794bc176113dc138dc98c102e48fc0dd1762c0a3720ec075afcbc071c113c06c9811
  | 6, 16 => 0xdbe2a149dbd324a5dbc130ccdba6cd38db5415badb4ce7b3db4b17dddb268b2edb0cbb56dacc58e3da97f8c5da3446a9da1c054bda11c59fda086d28da0547a8da0309a7d9d1d6f1d980993cd941bf02d930c24dd8b69477d8a06880d8770a81d7d10a6bd7bfec5cd7b4e579d7a5a397d765eaf3d752624fd7457652d72f6f69d6d7ea33d649c4edd60b7d9ed5f2b8e7d4c1a657d47c9b0bd45336fad44f0a1ad44c2001d438cb71d3d2c530d3ce5c4fd372282fd35a8fe7d3104f32d309bd38d2e0fc8fd2ce1f5fd1e5d1d0d1d3ad1dd1bb8dccd1b80cabd1b5c511d195777ed184a29fd16481c6d16157bdd15501ced112f85ad087c082d065ed0ad0601cba
  | 6, 17 => 0xe7765d78e7091e32e7068e69e7033ddae6efd524e6892fabe676cd52e60bb74ce5d4ffcde599c6c4e5512bcce54b0af3e5486162e50342dbe4b5a664e4b02b38e4905defe4537499e44edbc5e41d96dee3cd3122e3cb9e78e3bda764e33fc97ce33bd1dee2c6f75fe2619e03e25feee8e25cc72be2132d13e1f5724be1e6d5a6e1909d5ae14ac779e12916b5e10b0df1e10797a8e0c27d81e0b36170e0a10beae070d86ae025acc1dfeac8fddfc3b5f8dfa9350fdf3735cadf262fe6deaba4fcdeaac542dea897e6de4030c5de3b59edde2d0529de22486ddd2e4048dcc4c08adcbd4f0fdcb4bc45dca2bb14dc89dee3dc4cc3b3dc3fd92bdc344660dc0b00b6
  | 6, 18 => 0xf29945e9f24a8a18f21e370cf1d2df89f1c4a67ef1beacb0f1991555f18e07f4f1766ca7f174cff8f16e7cd5f1587ac6f11d1603f08e2d62f077d7ebf045b3aff03f79b7f00ecf0deffa3cc1effa36c5ef2def3fef1c0313eef14a4beeecbfd7eecd9d3cee9a3e45edfe8b15edaef4bfeda33940ed9dc157ed407288ed28d75decf9dd83ecdc9aa5ecca297eecad18b3ec84f775ec7fa301ec57b090ec45beb6eb8a6713eb776096eb700ea4eb34814ceb332dd9eb243947eafde500eaa59e17eaa36485ea9ac4f6ea5607f8ea27fde5e9fc872ce9a4d998e97db3f9e9744500e91f39ace916f631e8d053c3e8b15058e849edc3e8279e72e824cb82e7da12fc
  | 6, 19 => 0xfcaa2be2fc481796fbfef8b6fbf97036fb4e5a0dfb142323fb0e540ffaa9e3a6fa816dc4fa2e3919fa297dfcfa176512f9f6bf98f9d87793f9ab0571f98c801bf98b4573f96a02dff94cb26df94a3a3ef9461be2f9443a00f94274b7f9312720f930fab8f92db3c0f9185dc8f9057d40f8d74d7bf8d6254bf882a432f879feacf8105035f7eb2a83f7cdb544f7c644d1f77c5361f74144bcf6c6ba7ef6a57dddf65de482f65b459bf652dd9ff604a3c8f5e95852f5e1619df59784e5f582c2c8f56ebfc7f55e1c51f53d5327f51fbfcaf51dec03f4df5d57f4d5c5ecf4c65eb3f4ac8325f497a88cf4881ecef4184c1cf3e4b011f3b6b8dff2c6c15af2af2a3e
  | 6, 20 => 0xfffcb3deffee91cfffb5ef4cff99768bff975a82ff82b449ff6faa79ff328e7bff0ae9fafeb4b742fe796c29fe197c94fdf80402fdf36193fdd0abd8fda3951ffd8814d6fd647821fd5bbd69fd381974fd3765a9fcdef18efcc102f3
  | 7, 0 => 0x2bbf7ee42b6896532b3a08d42a7fdd4329fd525229e206dc29186e5427dd5e9b264b2212256f1b312470867523a3cfc4226651e7214c66442078518b1e20ac6f1dd81ac61dc3af571bb1da701a38d81419b565d91992754e1943b97d18c456a218b6754717b655ee16bfa5e9167ceffa163958e91580aaa8156fc06115437603136733c712a14670129cf0fc11f3356d11b6feb810b5fd99106662df0fcbd32f0fc70db20f9f7bc20f9ab6450f0569e00eff21c10de22c090d3a6d8c0caf43010c9289f50b5e997d0b281df30ae7630609ec976e07f9df3807ebfddd07715fa306c62254064f7d6205ae739b04ef2b3004e11b64036994cd02587f5e02274ca8
  | 7, 1 => 0x5242a53051db45434eddb08a4e0866dc4d54d3a94d4d0e224ce1e6e64c8498174c7fd29a4bd84eaf4bd0de3c4b4bde274a759e844a70dfc04a5d770a497959324968b5bc49656ec4492a593548e9f6c24853ddc14822e58747fdffd5473ad308463c5ecc45cf3fe94563143142a4d7b041add2ab41ac8afc41782dc640d4c2e94031f7c54003d4223f2ed2b23f087e6b3ea55e613e55aa113da594033c89f64e3c2f2c4e3be4ac673b0dd7453a8166bd3a5fb8e938fce69d389af75a37f56e2136c831cd3490b0e33484217c346e472e345551e23430462c33f5626833922515333fcb4b3330c95131c95a623182827d30d8c6ee2ea292302d8b32a72d3b2341
  | 7, 2 => 0x7d2307bf7d1800dc7cc9c7057cbc990a7b62296b7b4d420b7b35d1fe78da62207800731176d3f24a75cfcb6c74685c7d736dd1a1731bbd6f72b13d5d7284e5f0725c789070ed21226e1a51bd6dd95f946dce416f6db4f8616d4e52e86cd278686afc8f6d6a90c1b56a82caa16a04ecb969ab8c82696f52e9680feab667f6157267ee39f26787a0be6735fba766a04211669c838465eb5323655fb6a16505540265007d2a641ad7b96304fc6862a5bcad60bfae8a60921c7d5e5d17965e1f4b135e17858c5df839d15decdf255d844b105d0ee82a5cb7dc245c9b55a65afa38845a81a7f059f4d09f58aaf50d581a250b5520dbb954dc1ebb54c0ecfc5494958f
  | 7, 3 => 0xa5170262a4e5cfaca403bdbda3a24136a2c7f440a2130047a16944b89fd82e499f91547c9ef53df79ec082bf9eb9aac29e8d53559d73c8759d54de909d29ebbd9d0f3ed89c0957f79a74054a99ac4388988dc7ea98029d5f97a135e5979de8129774de7896cb22e995b3f9e79560467f947a475e94509d9a9409aec993787a549373b4d791ff336591b556ad9196cede9179b1e490f8d48d8f166cc68ee57db68e2ac68d8d943e6f8c218fa68b03fdee8ac78e468ac2c8c98a2be46488911e038634cdb685fd3e0485d4c82285d3f3cd84dfda7984de9fd184a4a2648495cf158386263081b7988c8134bbfb80eadf43800b3f1f7f28e16c7e7f6fcb7deca047
  | 7, 4 => 0xcfbca813cfaf19ffcf600c8fcea83d2cce2e9e1ece0246b1cbf33e0ecb100c80ca0de3f7ca011d10c79a7315c738785bc6b0cfe5c6847878c6330426c62e3ea9c5cda1a8c528ed43c3b07b47c301a74bc2a3927fc17fe893bf224426be623699be012b86bdab1f0abaff8f39bad97facb9f5ec8eb9d7929eb90b1695b88e7d9fb81aee53b6cffbabb6cb362eb5ed04e6b4fb7aabb3e008abb3db7854b39f199ab28a5633b28590b6b26930b2afb786ceaf84222caf6a0245af57cabfae1cb33dadf46327adf05bd0ad54f17bad39bea2ad311586ac1fffb2ac1b3a35a9ad1fc7a9a85a4aa97ff0a3a92b7524a887d2a8a650ab2da62ee4aba62453c0a544bec8
  | 7, 5 => 0xfd4f6edffbc51578fb3ca939fb1051ccfb08b190fa80996ff9219bcdf7892ad9f77f7000f70f6671f66b0519f65de482f5584717f4d5c5ecf4aca09bf416a3faf22af4d0f1cfad61f18e07f4f124f1daf115197ff0537d7beeafd16beea23994ec84f775ec3ce714ead57825e98c72b6e96adfeae84d7c5fe7de3c41e797c824e707fc9ee644ef07e640298ae5223ad3e501d4c8e3fe4f6be3583137e3097015e1b00d1ae12916b5e02c2911df9bec01def91588deccbe1bdec25b51dde55a01dd789f2ddc5800a5dc51691cdb726faadacb947ada3f6721d9e520bad9d1d6f1d8a06880d86d9421d72cca32d6aa553ed612b6f2d5e93bbcd459facdd3df5d00
  | 7, 6 => 0xff679edafd68232f
  | 8, 0 => 0xf9219bcde96adfead8a06880d1229a47c872f5e8b9f5ec8eb88e7d9fb0c2758fa92b7524a4e5cfaca21300479e7b792b9c08994085d3f3cd8145bcac7d2307bf5f32b75e4a759e843ee011901a3d9d911a38d8140c99170a02274ca801faf53b
  | 9, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa88aa88aa88aa8951511110000000028280000282800000000555500005555aaaa00000000aaab54015401540154028282828282828284444444444444444
  | 0, 1 => 0xa0a000aaa0a000aa1415414014154142aaaaa802aaaaa80500000005050000000000000aaaaaaab5555555400000000282aa2a0282aa2a0055005500550055
  | 0, 2 => 0x22002200220023414014154140141682800000282aaaad555555550500000aaaa0000aaaa00015151111111111112a82aaa22a82aaa25500555555005555
  | 0, 3 => 0xa8a88888a8a888894100000141000000888888888888888d050505050505555aa0aaa08aa0aaa09111111551111115622aa222000000004455444444554444
  | 0, 4 => 0xa0a0a0a0a0a0a0b4105410541054106a82aa802a82aa80505050500505050588a888a80000000014155554141555540808888aaaaaaaad555554455555544
  | 0, 5 => 0xa8888888a888888955100045551000468280002a8280002d55555555040000000a000aa00a000ab5555414155554142aa22aa200088008d545554455455544
  | 0, 6 => 0x88888888a8a888894141414141414546aaaa2222aaaa2224444000055550000a0a00202a0a0020341404445414044462222aaaa2222aaad050505050500000
  | 0, 7 => 0xaaa8aaa955555554141400002828282800000005555555501010101aaaaaaaa0000aaab555511100000000000000002aaaa2225554555400000000
  | 0, 8 => 0xaaaaa8a8000000000044000000440002aaaaaaa80000008d454545400000000a0a0a000a0a0a0015555555555540002aaa8000000000004444444455555544
  | 0, 9 => 0xa8a8a8a8a0a000015510000155100002828282028282820555555555050505000002222aaaaaaab4141555141415552aaaaa2a2aaaaa2a0000000000005555
  | 0, 10 => 0xa0a2a0a2a0a0a0a01414141414141402a222aa22a222aa25050555550505555aaaaaaaaaa88aa895511551000000002aaaaa2a2aaaa2220000111100001111
  | 0, 11 => 0xa000a000a0a0a0014141415541414156aaa2aaa2aaa2aaa5040504050405040aaaaaaaa0000222214145454141454568280000282828284444444455554444
  | 0, 12 => 0xaa00aa22aa00aa23414141454141414622222222aaaaaaad050404050504040a0a0aaaaa0a0aaa01415111014151112aaaa222282820205050505000000000
  | 0, 13 => 0xaaaaaa88000000000001555555555556a802a802aaaaaa25000550050005500a0a0a2a2a0a0a2a20001414000014142a802a802aa82a800505000005050000
  | 0, 14 => 0xa080aa88a080aa895511551155555512a802a802aaaaa8000000000554455440a0a08080a0a080955555554040444442828282a82828285555555500010001
  | 0, 15 => 0xaaaa0000aaaaaaab1111111111115556aaaaa2a2aaa80000000555500005050a0a08888a0a0888844444444000044442aa82aa828282828505550005055500
  | 1, 0 => 0x8888888800008888000014140000141400000002aaaaa2a000000550000005500000000a8a8a8a91111111115151516aaaaaa22aaa80000000000005050505
  | 1, 1 => 0xa0a0a0a0a0a00000000000155555512aaaaaaaaaaaaa805555550000000000a0a0aaaaa0a0a8a80001555400000002aaa2aa2000000000505050405050504
  | 1, 2 => 0xaa8aaa8aaa8aaa8a141014101410141028280000282828285050505050555550000000a0000000a0154015400000156aaaa8202aaaa8205050505050504040
  | 1, 3 => 0x8a8a88888a8a888941415555414141428002880280028800101010155555555000000000022002341414141555555540000000282828285555555505050505
  | 1, 4 => 0xaaaaa0a0aaaa00015400000155540002aa22aaaaaa22aaa8000554400005544aaa8aa88aaa8aa880001555555540002a802a8000002a800000000054544444
  | 1, 5 => 0xa0a0a000a0a0a0141400001555555540000000282800005050550050505500aaaa0000aaaaa0a00000000155540002aaa82822aaa82825555050555550505
  | 1, 6 => 0xaa88aa888888aa89555555555401540222222222aa22aa2555555545555555488a888a888a888a941415555414000000000008800000088500050005050505
  | 1, 7 => 0xaaa00000aaa154015401555555568280000000000005555555555554444a8a8aaaaa0a0a0a111111111515151500808888808088888505555505050505
  | 1, 8 => 0x88aa88aa888888894001400141414142aa22aa200002aa20505055505050555a8a8a8a88888888955415541554155402828282aaaaaaaad050505050505000
  | 1, 9 => 0x20002000200020000000014155556aaaaaa82aaaaaa850500000505055550a0a0a2a0a0a0a2b5401540000004402aaaaaaa80000080d454544400000000
  | 1, 10 => 0xa0a0a0a0a0a0a0ab4141555400000000282aaaa828280000000010100000101a0a0a080a0a000000000000155555402aa22a802aaaaa805050505050505040
  | 1, 11 => 0xaaaaaaaaa0a0a0000000000001540156aaaaaaaaaa82aa80000545400005454aaaa0000a0a000001414141414141012aaa8282aaaa80005505550555055505
  | 1, 12 => 0x200020002000215555555511111112a2a2a2a2a222a225050505055555050aaaaaaa0aaa0aaa15554000155100002aaaaaaaaaaaaaa85555505050505050
  | 1, 13 => 0xaaa8aa00aaa8aa000014001400140016aaaa222222222225554505055545050aaaaaaaaaa88000155555555515151502828282828002805555555550405040
  | 1, 14 => 0xaaaaaaaaaaaaa0a000000000444444440002aaa80002a80555555555550550002020202020202035541540155415402a2a2a2a2a2a22225454545454545454
  | 1, 15 => 0xaaaaaaaa0000a0a151515151515000022222aaa800000005555555555555544aaaa8888aa8888895401540154155416a2a00002a2a00000011001100000000
  | 2, 0 => 0x8a8a8a8a8a8a8a8b5415541554015402aaaaaaaaaaaaa2a5500555500000000aaa8aaa8a0a0a0a1151515151111111000000000000002ad555555055550000
  | 2, 1 => 0xaaaa0000aaaa0a0b5555555555515552aaa2aaa2aa22aa25500550055505550aaaaaaaaa8a888894140000155540000282aaaa800000000000000000000505
  | 2, 2 => 0xaaaaaa00aa88aa011111555511111112a82aa8280000000550055005500555500000000000022235555540154015402aaa22222aaa22225555554455445544
  | 2, 3 => 0xaaaaaa00a0a0a0015555540155415402aaaaaa8282828285050505050005000a8a8a888a8a8a8895405540554055406aa800002aa800004545454500000000
  | 2, 4 => 0xaaa0aaa000000001540155555401540000000002aa82aa84040404050505050aaaa0000aa0000015555515151515150000000000028002c444545444445454
  | 2, 5 => 0xaaaa0a0a000000015554000111100002aaaaa2a28282828000000000101010100000000aaaaa0a15151500151515002aaaaaaaaaa800005550555055005500
  | 2, 6 => 0xa0a0a0a0a080a0815401554154015542aaaaaaa8000002ad555555550504040aaaaaaa0aaaaaa015555111151511112aaa8080aaaa8080d555555554540000
  | 2, 7 => 0x5555505000000000a0a0a0a08080808155500001555000002828282820202020000555500004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1808380040506c0a0040501c0a1a4098043217405014301740505800084098082a0040a04c0e124050440a004050401e0040501c000e406830000b405008000940180400084038180a0440180802004
  | 4, 0, 1 => 0x98180a1740981c0c2740501c0a1840504c4c004010001c0b40109000044050943a2241001c0c0540981c4800409804461740981c0c22403818020440981c0a2140681c0c054050803e1e4050083a0e4
  | 4, 0, 2 => 0x50082c1d4050b8020040180800274098180217401808021d4050940a1d4050085a0041604c0e1f40501c2c00405000442b41501c0c0540181c02004098a402004050a00022412800440b409808481d4
  | 4, 0, 3 => 0x500866004050086431401808600040a04c0e0640989000084050805e05405014002b40980848004018080a004050440022401058000b4050a00a00412814000b4
  | 5, 0, 0 => 0x211040e3000284c04012002d42607008007ea3e09808003d51e04c04010028d40a000402d4543a0101400a3b1d008020050504c0e00112828260219001426020009c72a380380400045050d4040011284c04051b82d41413010d800a3501004680b5
  | 5, 0, 1 => 0x50809c4d0028d404300002d40a000401016a1312804000b526008880002284c04001392d426070f81802a0a0103c0a0050501c9400022828920500021482021800090a47098080a005050140017232914260700801426022210c00a2a010143a0b5
  | 5, 0, 2 => 0x5008a81d0228282602001594142a028002ea0218000080b5050a8041d11282826552a00148441010143aa5329004000450000c0401002028a202028014000a128140080a1a800440851d0080a00282828262800801426071800016a0a098089e005
  | 5, 0, 3 => 0x1190000405a8280463000114143501000c4a6109808c000509808be0005a82826022f001414132a00010a0a2e9700004505000440802296c0405001414741301000b4a022c800080b509808b02705a8e8040100121414132b8002ea3c0980400085
  | 5, 0, 4 => 0x680888050028080a310002d4000a010580080a0986c002751d04c0a00042828a81d04011414130107444a1334814000b50504c4a1d342828ce0202801414130119800a0a03804ca0450981c0a6505a82804001118946a020299416a5b098080a005
  | 5, 0, 5 => 0x501c00680228080200371214266d0080016a3a09808600050504ca86c0ea8e82602358014140700088d0a131c01c002752384c0464002908820218075426050e82016a14098080c0050980802581ca8280e54001a9426013285c16a022215000045
  | 5, 0, 6 => 0x2491c0405002808a8000202d4741301000e6a1303934000b50980c040100296c260235801414132a00056a2a01000440b53784c0e050029c82602028014981301000e2a13010c03a0b52080802002429c02607008014de350101400a1303950000b5
  | 5, 0, 7 => 0x4c040038a16c26023200141413180002ea4400800100452984ca40013a9bc26010005d4140d01000f0a0a2a1dc000450504cec0100284cea5f0002d426020280072a140504c0e1f50504c020015a84c0e01329d1426022200044a0a0987444085
  | 5, 0, 8 => 0x2a000100405a84c04050012d426020008816a4c099800017509894006805a8280454001f14843a010004ea41008001048505008f6000229247402028014141301004f4a0a009dc0004509808007905a82840052e00142602008dc16a0a0381400465
  | 5, 0, 9 => 0x5008a81d35284ca86c0002d414130380504a2001014000b50504c0e012c282826073289d414810101400a1303980008051d9fc04010028280e54028014141303804fca3a09990000851a8e804001129f4044402801414130107000a0a098a000685
  | 5, 0, 10 => 0x1d80400084529bc260221801426890101400a0a03814008450504c040044280802870202d41405000210ca070009c080b5098080a5805a84c040100215474130115000a0a010744468501180000440282826070f879414020780108a020080008835
  | 5, 0, 11 => 0x2d84c040100284c0464000e542607008011ca8d460080a005010180a00022828260207801414024580008a0a10008002250504c38000428289c010021141413001a010a132e970000b509800440805a8e8260226801426022a07416a0a01074d0045
  | 5, 0, 12 => 0x991000270428280e1f02811426023200096a0a008012404509808002705a8280e4300011414910381400a3a09809200050504c0e0047a84c70070280141413268002ea1334804000b521104021d04282826540005d406410100400a7500800080b5
  | 5, 0, 13 => 0x1000446805a84c70010005d42607001a016a13011803a8052d84c0200042808a8003502d414130380128a0a098080240505008a8050eaa60260222001414134b8012ca0a010012a0452080838002428286a0200251414020023c08a0a0101400935
  | 5, 0, 14 => 0x1004009c0228282607180014041c0001016a020e89c080b5050d4043000280800680202d414050002008a1409808240053904c04010029bc1a02028014de130393400a0a09800d02b50994802004da809340002265474020009c08a42208004e085
  | 5, 0, 15 => 0x504d465c00284c0444002014142a0287410a421d0080a00500008020051204cea010e82d4140202800c4a13010004e83537808020002282942010e8114a6132901400a130101400a05050093e001128280e9e000114141335a7400a0a010143a845
  | 5, 1, 0 => 0x99d4002705a82952020009d4140702800d0a0a0981c0a655052a00e003428280e10028014143501014caa0a1a8c0000850529c0e050028354c010002d414a50080148a0a01014340050500800730228a8044402801414001385c08a0a0986c00735
  | 5, 1, 1 => 0x9808025805a82826013285d42602570015aa2a01014000b5050d4043200282804ac000114741301000d0a022a014000b5050c00008022aac04050002d426010002072a7f010004eaa503814000405a82804430e8114406f0101400a0a098083a8f5
  | 5, 1, 2 => 0x238d404050028080a004202d414070008808a0a099b402005210e80430002828c80004011426020280042a010005c080b5068080c05002828260259001414020280162a4c3000010045098083a6805a84c04005802d414130107528a0a0989400af5
  | 5, 1, 3 => 0x504c00680ba82826010c05d414b70080008ab629004000450981c02b505a829680202801414130393400a42018080200501014005005a828049e0e811404060080008a3c01004000450504c02b30ba828260218075542010001016a0a0981ca8005
  | 5, 1, 4 => 0x5009760002284c04002d02d414020008908a4220808008f50980800274e284c04050002d414130d80400a0a0981c021a509804b00805a84c0e015d02d414130381572a1301001700b515014000805a8280a31000214843a0119000a42460080a005
  | 5, 1, 5 => 0x501c3e01022828200202875414130397800a0a09808007850981c3e0505a8294e02028754140200088a0a0a2a9500004509804009205a84c0e430002d4de13010004ea130101800225099100a0004284c0401328e541413038180aa0a0681c3e055
  | 5, 1, 6 => 0x5154020002282826250e89d414200287800a130111060005050080a1d3428506a025e801470020080008a5b1a8080a0051d0080a0002280886000202d484410280010a0a098c03a08509808009505a82950020e9a15783a0101400a13010011e0b5
  | 5, 1, 7 => 0x98080200502828044a000114fe020096154a351d01400085098080a0041a82826070f88948a130100400a133a804b00b506af80a0005a84c04004a02d42602008007ea0a0981ccc0052604cc01d0428080a1d0202d414540002008a140981d7a005
  | 5, 1, 8 => 0x99d8025805a84d845c0002d4147d0101400a1301001828051a8e80430002800260703015014050005c08a0a09808a81d501278000405a82840070f815414020e88808a0a0981d8000505008a8005fa8282607002bd426021800016a13011ac000b5
  | 5, 1, 9 => 0x1d04c044300281ca8000202d41a070280016a980980934005099d40a0005a908823000021428130398000a3b01278008a505150d81d0229040e0100121428350118000a1301000e60b524808880500284c00270b82d41402002bc08a140980986005
  | 5, 1, 10 => 0x504c0e0062284c60000402d55002001a016a0a00a1c1004506938020005aad826520009d420020280016a130110c3a0b505150002b0228d40405000e5414013607408a0a0980800625538080a0005a84cba382e00142602030004ea7f0101400aa5
  | 5, 1, 11 => 0xa04c04bd0ea8281a070008942607030040aa0a0981c02b350501c0a0043282826280009d41401000ac08a0a101380027509808885400292404050002d414c50080008a3a011900004509894002705a82826022f075414132a07410a0202800d00b5
  | 5, 1, 12 => 0x98e0040013a82826070e00141413218002ea0a0981c006850504c0e010c284c0e001102d414130387c4ea130113c880051a8080a0025a84cc8000402d46a020008816a0005008000e4050080a9f0028ec0e0100229426021200100a0a011ac0a005
  | 5, 1, 13 => 0x504c041d57a83426c60002d4e0130100400a0a01070000451001c0a0005a82826016385d426020280138a1301150000b501000440405a8290207028014140202800e6a0a248080022501318000405a828261f0285d414a801000e6a0a01004f4045
  | 5, 1, 14 => 0x20808021d2428e804540001141a3a0101400a0a099d4021d56484c040100284d1207028014a86c0001016a0a0981c008850504ca8770028809c010002d426026410c00a0a0981c02b95098089a0005a9bc26020280148e020080008a0a09809801d5
  | 5, 1, 15 => 0x50744e08022828260709015426022f00016a132a000100b505000d00802284c040c0002d414130380196a022a074080b5068080a1d05a82826023d8014b6136500400a130387c020b5009b0000405a82840070008942813011803aa0a2a000106a5
  | 5, 2, 0 => 0x3804ca0405a82804050ea19482020009c90a980981c003d5050400a0042284c04900002d4140d2901400a0005094002240504c041d6228299a070280148441038004ea0a0980998005050086405002808880013811454020301400a0a09a8c3c005
  | 5, 2, 1 => 0x504cb80067a84c0a000b82d414130009c56a0a098083a685098083a2205a8282602002c1428130111000a1301090c00050504c042400284c04bd00339476020087514a0a2a0002e04509808c0004028281a050005d474130100044a0a068083a225
  | 5, 2, 2 => 0x5b04ca40500284cda01000e5426750080016a4c09808480053784c04640028f02602028014021d0401016a0a0981da000509809800005a84c04005782d4142a0387c0aa201d0080a005010004e0405a800260703005074010002008a0a09808381d5
  | 5, 2, 3 => 0x9b44020005a828261d3402148e13010004ea0a101380a0053781c020002282826012c021414130380574a420100400a2505080a40500284c0e1f0301542602008011ca1330000108050504c00220ba828045e02801414540280010a130080010835
  | 5, 2, 4 => 0x504c040047a84c7002028014141303b4c00a4c0398000045098180a00042800260212001004010001072a1301001880b5099d8020005a82826010024941420028002ea0013820080b509808c00067284c0444001a1426be00801a4a0a038c000045
  | 5, 2, 5 => 0x52a40e0013a828200100291458130381400a0a010143a0454c04c041d1ea84c04013d02d41a020008816a0a028001050501014008605a84c0e020301541402028c4a0a4220808380050533404050ea90882020e89d4140202801a8a0a0980800955
  | 5, 2, 6 => 0x504c046b0028a80e050002d4406f2700400a0a0981c3e5c526009ac0002296c26020009d4de130113400a0a0981c5e05505008600028280802000212d426020e00016a0a0980800d55101bc0e0500284c04003402d4140d5f01400a0a0987c02175
  | 5, 2, 7 => 0x3f9d402005528289c01002c5474130009c10a0a02874100450504c4a010ea829b202001a1414133b004b0a0200960080b50980802240028280e05002c5414024f00008a0a098011e0850504db0004b282826026b801426070096016a13039944e0b5
  | 5, 2, 8 => 0x9b6c044400282804300e8114980a0981c3ea4c051b000045208080a002428280e5400011414b40381400a0a5281c0a005098744e0805a828540700089426003402016a0a0980800da5211040e0500282804b2000114140d0103c00a022201400045
  | 5, 2, 9 => 0x1413001cc10a0a010c80050501014000405a93004600e811414030100400a6f0981c00275052780008022b3404050002d48441008002ea47150080a0050501c9a00022828045400371414133580010a030100400485
  | 6, 0, 0 => 0x500802600e81181413010004ede6210280200040119ba0a0981c020060504c046b00141814810981c020060504c0401001cd8000a0981c002250504c04050e82d8141300800104860504c02001385d8980a098080200600028266400021426be010004e0b6000286a020008940013008002e0b5
  | 6, 0, 1 => 0x28040011011414130130c002767004c04010002d8142a0107c0a0060501ca80100011814130397000276050340e01028018280a098097a0060504c04010026d800130101802005000f02602008014049a00800080b66f8282602008018844161008020061004c0e010002d81413010004e8a6
  | 6, 0, 2 => 0x512454020280181402008007a0460981c02050002d8141301278000460504c0401218758147f09808002760504dc4070080188413010c0000b670828260200801800b609948020051a80802050002d8000a1001c0a0056e8280401000118142a03804000460002826022a0014280a098080a006
  | 6, 0, 3 => 0x9808020005b498141301394020060501c0405000118000a2a1b000045051240401028018980a010043a04609809c8010002d8000a10138020050504c0464001418000a098089a005068e82602008018a60a098080a006098094c010002d814e309808020060504c0e600009d8760200800080b6
  | 6, 0, 4 => 0x74028260700801814130380400e76468282602028018145201004000460981c04001382d828e6098080a006050d40454000118140d1a8080a00605035b6020080181413010043aaa60504c04015d0019cc0a09809200060684c04010e82d96c0a098080a1d6010040a000202d826020f8180a006
  | 6, 0, 5 => 0x980800c11382d8980a0981c00276750282601000218003a098080a0050004c04430002d4000a011503a045050088801000118000a068080a1d54c04c04001382d8265d1c008020060504c040013ba58143501004002260504c0e54000118000a0981c3e01500028026c000114140d0981c0a006
  | 6, 0, 6 => 0x50340405000118141308004008460981c025c0002d8000a09808bc005000282654000214280a09814000860503426520080181402008002e0460504dd80700801814cd0981c020061a84c04050002d9d60a098080200609b6c04010002d814cd068080a0060004c700200801414130380400226
  | 6, 0, 7 => 0x533404010001181413013c4600060504c0ed80009d8141378014000862602804001381181413010143a2767302804001381181413010043a8660a028260230001814137780802006098080a001102d814a8098083a2760504c04010ebb9814ed01004000460004c04050e82d414410100400486
  | 6, 0, 8 => 0x5e0280401000118260278004009c6210280401188018260202800080b601004000405921814130100400dc60504d4607028018000a09809200050005026025e8014840a09808002760684c04001382d814022a000080b60503426010005d81420038040a0060503404050002d81449098080a006
  | 6, 0, 9 => 0x100e82602008018040130000080b60504de407028018140200800080b62104c0444008018143509808002267a0282602028018140200801e6046050d5e402028018840a098043a0860504cba070009d8280a0980860006099d404010002d87c0a0980800276050e82602320018148c098080a006
  | 6, 0, 10 => 0x504c3e050002181413008002ef86050d40200040118260200960000b62604c0e010002d82602328004e0b6053c80405000118000a010004e04509808002705a019ee0a0981c020066e8282602008758000a09814001750504c0200043d98000a098083a225050080200023d581413013c060006
  | 6, 0, 11 => 0x28021d040114142a010043a0460504c0e020f81591a0a0980860006050802607028018000a09809800051d8280401002298000a0980800af50504c82050002187413010040a0060980802430002d814022a0043a0462604c04f03000181413010700048605034040102875814201a8080a006
  | 6, 0, 12 => 0x504c04600e89d8840a098004e0860504df402008018980200800080b60980802050e82d9cc0200800080b60010882070080141435010157a00609808020005ab58000222004000450504c04001102d8141301178020067b828040100011814132a004000862602826027c80196c0a0115000046
  | 6, 0, 13 => 0x50a826070009d8001409808c00050504c049f001a1884351d0080200600104040100121426020080016aa60504c045e002118841301004000b605080264e0080196c1301014000b60980934001382d8000a099d4020050504c0e055e801814fb098080200605080265200801814610980802006
  | 6, 0, 14 => 0x503426020287581449013c00a006000e82602320014260700800169962602826020f80181413013f8020060500802fd0001181413010004e3d600008a8000202d4a60a03804000460003404050002d4142009804001767e0282602008018265d03804000b60500400080202d9ba0a0980800276
  | 6, 0, 15 => 0x53342602008758980a09bc00008605400260200801826be01014000b60504c04010e88995013010004e0b60980802007702d9fe0a01004000462602826020e89d814130100400d46260282602001a18000a0009c10045730282602001a186a1301190000b60504c04f00026581413011503a046
  | 6, 1, 0 => 0x504ca4020009d8144909808c80060504c040500229814130101400de601004000405a65814020080008bf65b028260200089814be010040004600028260200311414130080010506098080200059d182602028004e0b60980802004302d8000200800080b50504c02050005d814130100462506
  | 6, 1, 1 => 0x504c05020009d8003b01004008a51e04c04f000801826010002016aa60504c0401004058140708004000462104c02000402d8406f0981c020060504c04c3028018000a06808002250503426be008018141301110002760504c0e052e001814136c0083a27600028040500219414130100400af6
  | 6, 1, 2 => 0x1504c0e010002d8840a150080a006000282602001a141413013c0a80060004c04001102d414ed09808002760504c0e60028018b60a0980802006051fc2602028018147f01004004860980802001a02d81413013c4020060004c04c60002d41413010004e176051040e010001181435011800a006
  | 6, 1, 3 => 0x115002000202d814130380400b160680802050002d9300a09808003d60011c260200801414070115000046260e8260200801814138181c020060504c04010033d814cd09808002760a0282602008018000a09808380050504de402028758840a20808002760504c00271e8219ba1301004000b6
  | 6, 1, 4 => 0x504c021d0401181413010004e0b60504c02600005d8980a1a8080a006050040027040118260701014000b62604c04010e82d8741301004c80060000400080202d4540200800080b67b8282602008759300a0981c0200600028540702801414200980886006054100401000119780a0980800276
  | 6, 1, 5 => 0x993804010002d8141300874100b6098088801003cd8141303804006a6001088202008754260200c1c000b62104c8207008018141312808002760504e0c020009d8143501004006a62602826070280182602220040004682828260200801826020f81802006210d482020080182602300004e0b6
  | 6, 1, 6 => 0x980802000b82d8980a0101400046730280405000119784220808020060990404010012181435098004e08609808030a0002d82638013c002006052d02607008018140d0115000046099d4020005aa981413010157a1d60504c040011425814135281c020060a398260200801814130100401086
  | 6, 1, 7 => 0x238a826020080189813010004e0b67304c04001382d8980a09804001760504c0e02000898001301110002757b82826020009d8280a09804000860980802c60002d826022a000080b62102826020280181a1301014000b6050093c00022298000a098744e085050a826020e89d8000a09800d0085
  | 6, 1, 8 => 0x4c0e013282d4980a0981cb80060504c0e0100201814137c804000860980802000202d814135181c020065e04c04010002d8005b0980802005053080e01000118140118800100460504c041c00801814130009c100460504cba07028018260200874169966684c04010002d8260200800440b6
  | 6, 1, 9 => 0x9c3004010002d8000a01014000450504c0401000e58009809808003d57a0282602008018a60a0981c002762102826020023d826d8010004e0b61a8e804010001181420038080a0060980802007982da160a098080a006050a80e01028018000a668080a0050504c00270402d800422080800275
  | 6, 1, 10 => 0x1a84c02000402d814135f008002760510404010e811826f201014000b60004c04001382d4003a0980400085150e826020080181402780004e0460504004010e811814132e80400176050080265000118140200800088067b9088202008018140d0980800226098080a650002d814137901c02006
  | 6, 1, 11 => 0x50801a0202801826024d014000b60004c021d0402d45413010043a0b6050802607268018980a01180000460504c3e010002181413011800a1d621028260500021814f20100400046050040008021a9826020009c16996210282602002518141386808020060501c020002229814a70980400086
  | 6, 1, 12 => 0x5124260100021815100981c020061d8282607008018141301004007c60504c021d138218000a1a81400085050a86a0202801814024d004000460504c0e020f8059ee1301004000b60543c2602008018141300800d008687028260200801804f022004000460504c02000b9198760a1a80802006
  | 6, 1, 13 => 0x52a0260700801814cd150080a006260282602218019cc0a09808860060504c0e00139a18141388808020064c0282602008758000a150080a1d50504c82070009d81413038004e9660980400080202d8143554008020066e8282602028018142a0981c0a0060980888010009d8141361008a8006
  | 6, 1, 14 => 0x9808020005a0d8980a098080a1d62984c0e010002d9be0a0980886006000286a02180014260202af4000b6051442602008018000a0280010045000282625008014006f0981c020051d04c0401001418280a09809e00060508004010001191a0a0980980006210282602180018141301014003d6
  | 6, 1, 15 => 0x512404f9008018840a09808c8006013c002000202d81413290080a006050d40405001418141301150008a60504c04012c02d800130009c100b51504c04001382d8142a0980400176050a804050002d8844c09808c00060504c04010034981413010043a6a6000282607180014841320808021d6
  | 6, 2, 0 => 0x53b4260202801814e009804000860504c04050005d8143501004004860a02826020f801814138a808002760504e280200801814130100401136098e18402008018004c0981cc00050980802001382d815120981c020060002804300001141413011100a0060004c0401000e54b6130100400506
  | 6, 2, 1 => 0x1d82802000401181413010043a80605334260202801815170980802006210280e01000118004c0118000045210288202028018840a098c0000867b82854020280181512010040004605008031600011814c2010043a046050d402050002186a1301004ca0b60504c0e01001218143509808005a6
  | 6, 2, 2 => 0x504c0405003cd8820200800080b60504cea020080188e13013c0020060504de402008758141333808020060800802000202d8001301004004b5211040e020080196c0a150080a0060500802000212180401001b8080b65e0282602028018000a01190000450504c04f0001a18142a010040a1d6
  | 6, 2, 3 => 0x504c04546b001826010009c100b60504e34020080186a3a098080027605008021d02229814351d0080a006050d63202008018141303804600060684c04440080182602008c4000b60504c05180009d8260230014000b60504c04050002d8143501004600060504d84070009d814010280010046
  | 6, 2, 4 => 0x4c04012c02d4980a0115000046730280454000118980a068080a0060504c040013a019cc0a068080a0064c04c04010002d8002a01014000b5050d4260500021814136d8040008600028040518801414c2010004e0460002826024f001414138c81c020066e9302602300018141301004fc006
  | 6, 2, 5 => 0x504c0e018e00180013011100a0057b82826020280181413208083a276210280401001418840a09808a80060504d8601000218000a098143a085050a82602028758141301005040060504c051b008018981303804c00061d8282602008758840d20808020060504c04012c001814130119400276
  | 6, 2, 6 => 0x504c0ed8008018151d0980802006050d42602180018141302800100460980802003502d8980a01004000460536426020009d8280a1a8080a0060504c0443002118141303804009b6050d4260235801814a809808021d62604c04050002d8de3509808020067304c04050002d81413010744e686
  | 6, 2, 7 => 0x504c0a000402d87c0a0980802006001088202028014000a09808601d50547c260200801814020009c088a62491c2602008018260257014000b6054782602008018840a09808020060504c049a0009d8000a0981ca80050a028260702801814e009809e000626028260283801826027811000276
  | 6, 2, 8 => 0x54882602008018143509808007365e0282602180018000a01150000450a0280405000118983509808c00060508026020009d8000a0981c9a00505004c000040118a60a0981c0a00609b080e010002d8141301004012160504c0401900018000a1500800225750280401000118840a2080860006
  | 6, 2, 9 => 0x504e460700801814135f0080a0060504d2e070009d81413010c0000b6051740401000118001301014000b5050080200022919840200800080b605009e005000118980a098080022673028260200089a160a0980802006001302602300754151209808021d60504c040183bcd814130380400996
  | 6, 2, 10 => 0x248e82602008018a60a098040017609809e0001382d8265d1c01c020061500802050002d81413010043a4860501c9c0100011800351d0080a0050501ca40100011826020280016996050a80e02028018000a010040004509808020005a018142009804b80060504c049e00801814130380400466
  | 6, 2, 11 => 0x504c8207028018840a09809200060980888010280181407008002e0460980802009202d81435208080a0060504db60278001826f201004000b62602802000401181413008143a0865e0282602320019cc0a0080010046758282607008018980a0980800f360004c7007008014840a010043a046
  | 6, 2, 12 => 0x282602000894151209808002760504d84020e89d814130395002006000282625001a15ee0a09808600060504c040013a3d8040100011140b60504d8402001a18840a1a80800276000282602630014141301190000b63e84c044400801814491a8080a006050080200023d9814130080010aa6
  | 6, 2, 13 => 0x13026022200141413010004e4860504c0e0126801814138c808021d6050d42664000218761301004000b65b0282602180018401301004000b60504c0405004258141301004601d600028a80004011414020f81400046050345402028018840a0981c002760504c0e050f001814810980802006
  | 6, 2, 14 => 0x282654360014981301004c01d60980800273402d8000a100080a0050504c0200042198260200800172560500802000237182641010004e0b6210280400138118140700800080b60504c82010005d8fe0200800080b6001088202180014001302800100b51504c04050002d9ee4c09808c0006
  | 6, 2, 15 => 0x504c04f021801814136c008021d60504c02600e82180013010c0000b55b0282602320018000a010050e045050d426022a00186a3a010040a0060014c2652008014000a038004e0450504c04018e0758260200814000b60504c0e01002118840a0980980006050340405002119501301004000b6
  | 6, 3, 0 => 0x9b0804010e82d8980a013c0000460504c049a00201878130100400f36210d404010002d8000a09974b800500028260011021400421d0080200546a3026020080181435098089a0060004c04590002d4844101004004860002826022a0754741361008020060a028260202875814130127c00276
  | 6, 3, 1 => 0x50342607218018141301150000b60004c04640002d51a0a09808860060504d84070280181413010043a9960515002000401181413010004e736054980401000118980a09808002765b0280e0100011826070080016aa6050d58402028018841303804000b67402826020080186a020080016aa6
  | 6, 3, 2 => 0x5080040102801814c2010140004601004000405aa98260102800100b62604c0444008018000a0981c026551a8e82602028018840200800080b60504e4602008759d40a09808002760504c0e00138f58980a098043a08609808025c0002d8142a0080010046098080200059219f80a0981c02006
  | 6, 3, 3 => 0x21130820200801814132e808002760501c020013811826c2010004e0b60504d84010005d814020009c7a0460981c0200059d18141312808020063784c0e02008018000700800080b57504c0444008018141301014ca0060504c040500201814910981c020060504d4602028018140d0110c00046
  | 6, 3, 4 => 0x2102826020e89d8271901004000b60504ca800040118840a0980800686053b42601000219301301004008060504c0454008758141303938002760523026022180182602008c0000b6050d42602480018141303948002760002826020009d4141301004009360504c820202875814130380860006
  | 6, 3, 5 => 0x549c0401000118981303808c00060504c0e001385d9ee0a0980802006050080a0002229814132e804b8006050e804010001187c0a09808006862602826001382181413012680a0067302826001382196c0a09808a8006099740444008018840a09808380060980802590002d82602781100a006
  | 6, 3, 6 => 0x504e5007008018260200990000b6000280400111a14280a0981c02006001080401001b94280a068080a006050802602028018140200874080b60504c040013bd98de0d0980802006000282607001a14280a1a808020065e0282601000218000a01150006a55e0282602480018981301004000b6
  | 6, 3, 7 => 0x504c04010020d8001301150000b50a04c04050002da520a09808020060002804003401141402781500004609b6004010002d81413038004e0460503404f0028018004220808020050504c04010ea1181435010004e0467504c04010002d8141300801e608605034260218001814130380400cf6
  | 6, 3, 8 => 0x50342602320018001301004000b529828040100011814130101400ce6210e82602008019fe0a09808020060997404010002d8260278014000b60504c0e001382d8980d09808c00063f84c04001382d814130118000806054a004010001181413014a8020060a0280401000118000a010744e045
  | 6, 3, 9 => 0x980802ba0002d9cc1300800100b60529c6a02008018141301004012c60504c0405002e588413010043a0b60004c8801000214541301110020067b828260100021814020009c080b609808020005cad91a0a0981c0200609808020005a658142a098043a086468281a02028018260727004000b6
  | 6, 3, 10 => 0x5034041f02801814350980802656050342602218758140700800086a60a02826020008981512098080a0060504d84020287581413010004e8460529c26070080182607008002e0b6210286a02028018840a6d808020065b02804010e81181413010043400609808021d05aa98981300800100b6
  | 6, 3, 11 => 0x1088201000214141303804006865b0502602028018980a150080a0060504c041d138f59cc0a150080a006050340e010001181413010007a6860503482020280189813011800080646828040100011814a503804000461a8e82602320018141303840020060504c0406028018840a0981c0a006
  | 6, 3, 12 => 0x1302602003054140d460080a0060981c02000202d814020f804000460990404050002d8840a0101400046101bc26020080196c0a0981c00276098083e050002d86a0200800080b60504c0400139418141301014004860504cea010002d8003a01004000450504c04f0000898152d0980802006
  | 6, 3, 13 => 0x9804000805a6596c0a010004e046000280e0500011426020009c16aa61504c04010002d814490100400046053c002000401188413010004e0b62102826010005d81402008744e04609808a8010002d8142a098004e0862604c04f0220018141303808a800600008021d0202d5561301004000b6
  | 6, 3, 14 => 0x2826020e9a14142009808c80060504c041f000898000a09808025850504e1a07008018000a150080a005050d42602001a180013038004e0b50504c0401002c58001301180008050002804540280156c0a0980980006052300401000118141381808020060004c04010020d41413038089a006
  | 6, 3, 15 => 0x280405002114840a1a80860006050e826020009d814e00981c020062604c04f00002d8263803808020060504e5c0100021800020009c080b5260282602028018000a008002e0450504e5002008758280a09808021d68702826070080188e3509808020060503426022a0018260200801080b6
  | 6, 4, 0 => 0x50080200021f18141301000d00b6050800e01000118000a508040004521028260718001814130146c860067502826020280180013010180a0050504c040013abd96c1303804000b60504c04ae02801814410080010046052d026020080181413010744e0460980802002802d8140d098089a006
  | 6, 4, 1 => 0x54c42602008018840a010c000046001fc0401002a956c0200800080b60504c043000121814131280800686980282602008018152f09808002760004cea010002d4000a01014005051504c02000402d814c201150000460504c02310002181413010744e0b6212302602008018760a0380400046
  | 6, 4, 2 => 0x98080260002018141301004008060980800271e82d81413039380a0060504d46020080181413039480a006000282602028014280a0980800276210286a02320018840a09808860060684c04430002d8000a15014000850504cba020280181407008140004646828260200875826c201014000b6
  | 6, 4, 3 => 0x282607218014980a09814000862982826020009d9cc0a098140008609809e00005a659300a0981c002760504c200200875814356d80802006210282602028758140200874086a60981c02001382d8140d09808bc0062602826022e0018000a09808005a5054c8260200801814a709808021d6
  | 6, 4, 4 => 0x5b0282602001a1814130101400f660501c04001381197c0200800080b6050d40405000898000a0981c3e0550504c04010e9a18b63509808020060504c0e050005d8741301004000460504db60700801814022a000088a62104c8201000218140d010043a0460504c0e01003799783a0980802006
  | 6, 4, 5 => 0x980888f900801814350101400046050080200022298140200814008461d84c040100121814020080008de6054cc2602008019780a1a8080a0060002804430001142602838004e0b609808021d0202d8000a09808008f50504c0e050008996c0a098083a2760100400270202d814d90980802006
  | 6, 4, 6 => 0x1a84c04001382d8001301268009951a8e82601000218143501014000b6000e826020009d4140261804000460002804050e811414070097000046050802602268018141303814000460503426070009d82602030040a0060684d7c010002d8980a09808600064682826020009d9cc0a0980860006
  | 6, 4, 7 => 0x504c0200042018140700980000460504c040013a5980013010744e0b5050340400138118147f01004000460004c04003402d414130107c00276000282602002514141303814000b60504c02000bb9d8fe1301014000b6054402602008018140200814005069a02826023200188441013c002006
  | 6, 4, 8 => 0x75130260230001826020009c080b60504c02000b8118140202800080b60504c82010e8218980a09808c80069a8282602008018144909808002760503404f90080181413780004e086050342602600018140d0980800af60504d2e07008018001301004009c509808025805aa98281301004000b6
  | 6, 4, 9 => 0x5008a8d600011814e009808021d609809f2010002d814130380486006000282602180014141301014008467b829b60200801814130100400ce64c0282602780018147d09808020060523026020009d8000a09808d6005469088202008018a61301004000b60100462000202d8006f0980802005
  | 6, 4, 10 => 0x1d82804010e8118980a03804000465b0286a02028018000a09b08b80050504c0401002e58000a09808b200521028260218075814130387c020560500400080222996c13010043a0b6054d80401000118000a01278000450380802000202d89213011100200609bc088010002181413008002e0b6
  | 6, 4, 11 => 0x504c0e01002a98fe130100400aa6000282602001cd4780a09808020060684c0e010002d8840a011500004605009ac01000118004c09808c00055b0282607028018840a068080a0060002826001385d51a1301004000b6050d40401002a98141301004008f60504c04050014181413038066e006
  | 6, 4, 12 => 0x98083e010002d8261001004000b60508026070009d8841301014000b6098093401002658040100010d40b60504c04010012186a1301004003960504c8200138218741301004002760500802050e81194e1301004000b6050a826050002196c1409808020061d828260100021826020280016ad6
  | 6, 4, 13 => 0x50d550020009d8000a538080a00509808021d1382d8003501014000b5050080200024e18260200800d00b605034260200311814350980886006210280401000118141303808006860680802000202d96c0a0101400046098080a0005aa98000a0395000045000281a0702801414130009cd0086
  | 6, 4, 14 => 0x504c0e01003b981413010043ade60a02854020280196c13010004e0b6051740e010001181413010480a0060004c0e050002d414070080008a46000282002028014143501014002760002826022187556c0a09804001762484c04010002d8140200c80000464c02826020e89d826f000800100b6
  | 6, 4, 15 => 0x289202028014142a013c00a0060504c046b008018000a09894002750504c04f0002018000a0101400685968e82602008018141303814002760504c0e0100219814cd098088600600028263000021426027800400836000295002001a1414136d808021d6000281a4e00801414a80981c00276
  | 6, 5, 0 => 0x1302660000214140d098080068621028260200089814024f00400046050080200770118840a1a804000861a84c04010012d8000202800080b5098080200058e58980a09808a80060504c040013ce59cc0a09808a80069a02826020080181413010053e0060504c04050e889814350119000046
  | 6, 5, 1 => 0x1413010143a04609b08044400801814139d01c02006050e82602028018140d098083a2760504c04430002d8040132800080b6
  | 7, 0, 0 => 0x210286a130100400e000504cba02008018001361008020005b0001413013c00a006468281a130100400e000002826022a001400140504c040500300014136c008020060002826013000010c0a099040e0200801c00ea0504c0401003000141301006380060002826020099000c0a0684c04f000801c004c098080260003000980a0980802006
  | 7, 0, 1 => 0x503518130100400e000504c0401003d98840a098080200023af0840a098080200700028260200cec00c000504c0e010005d8000a09c8c0401003000980a09804000862602854130100400e00730282601000219cc0a1504c0401003800840a09808021d60503426410100400e000504c0401002658000a0981c9c0100300014130394802006
  | 7, 0, 2 => 0x1413038004eaf721028260200801c1413013c00205003800142a0980802006001081413010004ec000504c0e010002d8007f09808020005b000141301150020060a02826020081400e000002804010e8114000a0981c02000230001413208080a0060504c04010002d54e000504c041f028018840a09808020005b80014350100400046
  | 7, 0, 3 => 0x281a130110c00c0a09809e00130001c000a09b08040500310814130100400277002d814020080008c0009808020005aa98004209808020005b000142a09804000860504c041f0081400e005b0282607008018000a098080200283000980a09809e00060000014020009c08a425b028260200801c000a098080200423000140200800080b6
  | 7, 0, 4 => 0x2826020087416c5373028260200801c000a09c9c04010031301413013c002007050d426020080016e000504c05070009d8000a09808021d023000143a09808020066ead814130100400e00050080200138118000001004000405a8286a1301004000475e0286a130100400e000504c0e010009d8000a0980800271eb000001303804000b5
  | 7, 0, 5 => 0x5b0286a130100400e4c0504c820200801c00530504c04010030001402008c4000460002826020009c08c0a098080200138f5c14132e809e0010038281a1301004860070002827280100400c000a028260200801800000504c041d13a800000a09808006850504c04010001016e420504c0e0200801c000a1a84c040013b3a81413013c002007
  | 7, 0, 6 => 0x2826100100400c0a1a84c04010009dc00420504c0405003000140200800086a600028260200800dcc000529c2602008018003509808020005b000003a09808020055b02826020080008e00050342607008018008d0504c04010030016c0a09808021d6000280e020080008c4205034260200801c000a09808002705b0001413013e402006
  | 7, 0, 7 => 0x504c04010009c16e00000280405000114000a4604c0401003000260200800080b6002d81413010004ec00000282607028014000a2484c040100300014137800400086050a826027800400e000504c04010e89d80000050d40405002800141301004006860002826410100400c000004c04010e82d4000a06808020002300014130107c02006
  | 7, 0, 8 => 0x2826070081400c0a09975840200801c141303808020002393014136d80802007001081413010c000c005b04c04010002d8000a1a808020500300014e009808020060512454130100400e420504c040102801c000a1004c0e01003000141320804000860000026020009c16a000002826010005d4980a09b080401003b9814136100802007
  | 7, 0, 9 => 0x2826020080114c000504c040100379800000504c0443002801300a09808002760503426020080008e000980802001382d8840a098080200243800141303808002760004d7c020080016c0a66834260200801c000a0684c04010eb000140200814000460504c0e020080016e0a068d4260200801c003b0500802000232d814130100400277
  | 7, 0, 10 => 0x2804013000008c000504c04050002d8000a098080a00023108141301004600070002826070098000c000503426020009d8000a3f84c0401003028541361008020070002826020280044c000504c04c300801800000504c04050ea800141303804b80062102826020098000e0a0684c04010002dc000a1a84c040500300014136d80802006
  | 7, 0, 11 => 0x10814130100400c000684c04010002d800b60504c04050030282641013c0020070013014020080008c000504c040102875800e60500802000230286a13010040a0070002826020090c00c00260282607008018141303808020013b800260701004000b6050806a130100400e0a09809e0f900801c844c0504c0401003909cc0a0980802007
  | 7, 0, 12 => 0x4c04013280016c000504c04050009d8000a098080200433000000a0100400045000295013010004ec000504c0401003b99ba4c0504c0401003800001301014000b5000286a130119000c0a0980802050002dc000005008a800022800000a068080a00500028265d0380400c0a2484c04f000801c140d09808020013b80014130100400aa6
  | 7, 0, 13 => 0x2854020080008c0005008a801000118000a068080205003130143509808020070504d84027800400e000504c0401000f5800dd0504c0401003000142a0981c020060000014130100044ab60504c040102801c001301268020005b000141301004c01d60010814130080010c42050a8260200801c000a9e04c04010030286a1301004c0007
  | 7, 0, 14 => 0x504c82c20100400e000504c04010005d8980a09808020005b8001413011100200600028264e0100400c000504ca402008018980a0980802000238001413010060e0067302826020080008ebc73028260200801c000a09808c00013b000260200814000b60002826070101400c0a1a84c040132001c004c0504c04010eb000000a0080010045
  | 7, 0, 15 => 0x4c04013000016c000504c04010002d8000a09b60040013b00014130100400f367b93014130100400e000504c040100011800bc0504c040100302840130380802007000299a130100400c000504c04010008980042051040401003000980a0980800276003981413010004ec000504c0454000118000a7684c0401003000140d098080a006
  | 7, 1, 0 => 0x503426020081400e007304c04010002d80000098088801002801ee0a09808020060533454130100400e000002826010e8214000a1504c04010eb00014350980400086050a86a130100400e000504de40202801800000504c040013a828400d09808020075b13014130100400e0a09808020005a65d6ce60504c04010038282607010040a007
  | 7, 1, 1 => 0x2804f00080008c00000282600138214000a1504c040013b234840a09808020070504c0e020098000e0a1a84c040100141c00530504c0e010030001413010157a0060002826010002016c0a1504c04010002dc000021104040100280014130080010046260282602008004ee420504c04f000801dcc0a09808020013b800981301004000b6
  | 7, 1, 2 => 0x282602008c400c000504c0460028018000a2080802000230286a3a09808020070002820020080008c000504e5c02008018000a099040e010032d8142a09808020072602826070100400e0a0684c040130001c840a099040401003bdc142a0980802007000282602008004ec0009808020005a658000a09af80401003000001301004000b5
  | 7, 1, 3 => 0x2102826c20100400e000504c0401001a98980a098080200403800841320808020060013014130101400c007302826020280181413013c0880100380014130100400c160026014130100400c00000285402028014000a098040027043028265d0380802007260281a130100400ee605034260200801c000009804000805a800541301004000b6
  | 7, 1, 4 => 0x2826f20100400c000504c820200875814491a84c04010038001413013c0002760002854020081400c000504c04013280181435099040401003800141301004008060000014130101400a000530804010001181413013c0020005b8006a3a0980802006050a826070100400e0a09809e001003cdc1413013c0020002380014136101c02006
  | 7, 1, 5 => 0x282641010004ec00000282605000214000a1504c0405003000760a09808020060503426020080108e00050802602008018a6b60504c0401003ad81413013c0020076e82826c20100400e00050080200022298000a098093401003000260278110020062602826020081400ee60504c040102801c140d1504c0401003800980a09808c0006
  | 7, 1, 6 => 0x533426c20100400e0021028260700801800002604c0460002800151209808020060002826c2010043ac00210286a02008018980a0980802600038286a136100802007000001413010c000a0a09809e0010009dc0013013c0020005b2356c0a09808020070002826020081400c00052a02602008018000a0980800273430001413010057a006
  | 7, 1, 7 => 0x282602008c000c000504d84020009d9d44c0504c0401003ba9cc0a09808020072982826070100400e00000280e01000114000a098080260003131cc0a09808020070504d84020080016e000504c0205000218001320808020005b000840a01004000460002826020097000c000504c04010012181413610080200023800000a09808c8005
  | 7, 1, 8 => 0xa09c640401003028260200800088a7
  | 8, 0, 0 => 0x2826020009d4141301004000b60504c0401000118000a09808021d5050d42602008018000a0100400045000282607008014840a09808020060504d8402008018141320808020060504c04f0008018000a0980400085050a82602008018000a0980802005260282602008019cc0a0980802006
  | 8, 0, 1 => 0x504c04013000181413010040a006000282602028014140d09808020060504c0e02008018141301004002760004c04010002d56c0a0980802006
  | 9, 0, 0 => 0xa0980802005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc75edff661020000c20400003a80ffbf8a11ff78ebc3c88db0477800066dd9
  | 0, 1 => 0x308101b39cddfbd3fffff9300000000000effffffe2000339bbffe9c50f0dd
  | 0, 2 => 0x38a120086322042cc23fffffff88000f8afe008611bb7673dfbfffe3af0ffb
  | 0, 3 => 0x308ddbb200000003ffcc9131b608ffbcf7efe5e0019b764e2840001c56fddd
  | 0, 4 => 0xc93ee21e1cc07bd33dfbf931b67f10f308100019efdffff3dfbfffffffffff
  | 0, 5 => 0xcdbb3801d8000c204004fff88000308101b3fddffbd31d4080267bf7fff
  | 0, 6 => 0xcdbb26d823bcbe2bfeee80077004319100046fa208881d737fd9b608000
  | 0, 7 => 0xedff7ffffc01324c00007ff99006fff11ff7f1420000003beeefbe88000
  | 0, 8 => 0xfee1000071424013ffc40001b60800036c11c41ffffc013e28400000077fff
  | 0, 9 => 0x36c10001801d8000db047787ff88ef0075efffe6fa23feffbbfffe80000ffb
  | 0, 10 => 0x3ee11de1927dc4181d737fd9be88ffbffffdff78ea00003fbbfeee83a80222
  | 0, 11 => 0x6401c406d823be7df7f7fd83200ef0fff104459efdccbcc20477800077ddd
  | 0, 12 => 0xc75e1e446d823bc0003bfff98408cd037d11fe5905df777e2846681b608000
  | 0, 13 => 0xfff100000ebdffff1d7bfff83a80f2237d11de40c803bc31d7879164177004
  | 0, 14 => 0x7501ff78ebdffff1d7bf9300076ffbc82ee21bffe6489b24c07787ff89004
  | 0, 15 => 0xf8affffe0019bfeffbbf80203a80ef030811bb3ffe2088be6ff887e7bf7f26
  | 1, 0 => 0x1bb20220042c003bffe800000d9000cdff2001df77fffff8020007710f
  | 1, 1 => 0xc93ee008001dfffffffff937ff8800037d11ff20ea00003df44000649f710f
  | 1, 2 => 0xcf7effff823d842f20bb887e49f7fff0000001271420367fbbff7a1b608cd0
  | 1, 3 => 0xc82efbba6fa23bc01d40711649f7fff000020086d9ffffc00007787ffff10f
  | 1, 4 => 0xfeefe009801dc0131d7b7fd83a80ffbf7dfdff60ebdc0131d4079100066dd9
  | 1, 5 => 0xc93ee20c611ffffc00000001be88f22f8affde8001dc013e6ff887fcdff10f
  | 1, 6 => 0xc75cdff7fffe3c88003b7fdffffffff308ddbb26fa200000000000608f710f
  | 1, 7 => 0x7501fe58ebdfffcc2040007ffffddd37d11de00019bfe73dc891367bf710f
  | 1, 8 => 0x38addbb20c803bc31d407fde49f71df36cddbb3efbe3fcb24fbfff9b608e20
  | 1, 9 => 0x8202008001dffffffffffb18408ffbc93ee21f8ea0088bffc40011b608000
  | 1, 10 => 0x36c11df26fa200033dfb8020088000236c10000001dfc9b1d7bf931b608ef0
  | 1, 11 => 0xfff11c400001c377fffc7f903200ff9f8a10001927dc437e6ff80267bf7f2f
  | 1, 12 => 0x30810001fffbb764db377fc9b67fef4ffff1fe5f15f8003ffffffb7f708ef0
  | 1, 13 => 0xf7dfde441041c037e2b76ecfb67eef0ffffc001fffbbfe724f80817ff88ef0
  | 1, 14 => 0xfffffde8000448981d407917fff8f22c932200defbe3c88db376ec9b66eff9
  | 1, 15 => 0xfff11de06d9b80001d400007ffffffff8afdbb38ebdfcbcc2370001c508000
  | 2, 0 => 0xc93efbbf9efc3c8bffffffee3a80000f7d11de19279b764000006cfffff004
  | 2, 1 => 0xf8afe21fffffbfefdf7f7fde3af0ff2fffddbb2611fc0133dc00000000010b
  | 2, 2 => 0xffffde440eb9b7673dc000063af0ffb00000445fffe3c8bc23f6ecffffeffb
  | 2, 3 => 0xfff11c41fffe3c8bffc47781b608e2036cddff39efc7c9bc23c00064980000
  | 2, 4 => 0xf7d100018ebc3c8800387f900000ef0f8af0001fddbbfe4000380683266ff9
  | 2, 5 => 0xf9b10001f15b8003fb8477800011006000efde86d9bbc83fffc0007bef8f22
  | 2, 6 => 0x36c11de18ebc3fcbffc406cfff88cd0fffffe4df15bb767e6ff8037ffee000
  | 2, 7 => 0x7f70800036c119a1e11f800324f308483a80dd9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0edf91fe112622d01db2001f809bffc08806fce1c3c02db1df782d866dc8
  | 0, 1 => 0xb4f76dfe959122c3fc3ffa05203b64000076ceffff126212f224dc0c78f0ff
  | 0, 2 => 0xf1206f6a6edd3ed00001bffffffc8fc0fec81fe19b723bc3a7c473ff0fbf
  | 0, 3 => 0xff0fff91680c990293cc91bdb63bef7ef0e9e10b7f9b7fd6c224c42d86fdc8
  | 0, 4 => 0x4938821f6c6cbb1fbc3a7805b6008875bc8931097f126fc03ddb3bff87ffc8
  | 0, 5 => 0xff0edf91f9fd99ded0ddb27ffff6fc810f161fffd9ffbc3fc26cdfff876fc8
  | 0, 6 => 0x5b0fff916d8efbdffc3ffe42c07f640b4376c8f69eed9dd6ff36ffdb63bec0
  | 0, 7 => 0x76ce1fff1262124e20847ffc498ffff8937ffe112620001db207fe44988
  | 0, 8 => 0xffc8931000024003ffe24dfffe44988b6077c81ffffff23f0220002d87ffc8
  | 0, 9 => 0xffcfff91f81d9902d81df607ffffff800f76cef6f8effe3ff3fffc00000037
  | 0, 10 => 0xb6f77de092710423fc3b7e45bfbbffffffedf91fe112623ff3ffe400780037
  | 0, 11 => 0xa6077c816deefbffff3fffc5b032ec0fff8937e93f104fed01db382d87ffc8
  | 0, 12 => 0xe7fe1e6f6deefbdd6c3ffffdb03bec0b7f77ff096112623fc3ffe45b600880
  | 0, 13 => 0xff08931007eeffff9c3dfa053830f00b6f77dee058022c39c3dfa024044000
  | 0, 14 => 0xb7065f91fe1fff239c3dfa00003264049088211fff126fd24ffbbc7ffc498f
  | 0, 15 => 0xfc0feceeb619b7ffff3ffe401f809b8b7077f9149e000dd67e20c7a5844900
  | 1, 0 => 0x5b0893100260043c001db38007800bf00076ce0b619b73ffc3ffe400000007
  | 1, 1 => 0x49388210000ed903fffffe47f844900b7f77ff007e02623fc224c424844108
  | 1, 2 => 0xff3edf9e921104212022003a49c413f0030001e31e102fff83ff605b63bec0
  | 1, 3 => 0x5b0cdb916feeffe29818700001bb6770001206f6d8efbdc001db387ffc498f
  | 1, 4 => 0xfecffd81c81ed903fffb7ff81800988ff0fff9007eeff239c204800003b640
  | 1, 5 => 0x49088201680ed9dc001db205b83bf40fc0fece0000ed903f43fba47e9ff74f
  | 1, 6 => 0xff0cdb91fffd3e216c3b7e47fe7fff85bcdfbf16feeff2003c001ba0840107
  | 1, 7 => 0x3c01361ce1efdded0000007fffffc8fffffff0b61fffe003c001ba5fc498f
  | 1, 8 => 0x5bfcdb914c0ef9c3fc224c424fc41bfffccdb91ef9effc124ffbbfdb63bec0
  | 1, 9 => 0x30000e000000dfff3fff85a03b67749f8827fce102403ffe24c7ff844988
  | 1, 10 => 0xb6c77def6fe026212fe24c400180007b6077d80000ed903fc3ffa05b63bec0
  | 1, 11 => 0xffffff900002c1dfffffffc01e009b8fc0fec8092710423f4ffba4779f4f0f
  | 1, 12 => 0xc12061fff9b723ff3b7e45b63bef0ffcfffe1f81d9903ffffffc7f67fef0
  | 1, 13 => 0xff0ffe801061003ffc336e47f67fef0fffedf91ffffffe124e20847fff6fc8
  | 1, 14 => 0xfffffff0000648dc0fc04c47fffffc80030000fee1efd03ff3ffe47fe7fff8
  | 1, 15 => 0xfff89371ff9fff216fe24c47fffffc8ff0edf91ce1c3c1ff03fb2000780000
  | 2, 0 => 0x5b3cdb9fde7d3c23ffffffc73fc0988ffcffff0b679b720000001bffe7ffc0
  | 2, 1 => 0xfc0fec8fffffffe3ff3b7e47387bf70ffffff91680ed9012fe24c400000007
  | 2, 2 => 0xff0ede80b7f9b723bce248473870f370000006ffe1d3c03fc3ffe47f876fc8
  | 2, 3 => 0xff0ffe81fe1ffd03ff3fff85b630e80ff0fff91ce7c3c1fd03db202d9c4988
  | 2, 4 => 0xf7c81301cffc3e20001db380903bef0fc0e8c01ff9fffe00000003ade66df8
  | 2, 5 => 0xfd388211f8199103ff3fffc0000000700076ce1fe1ffd03fffffe47be70f80
  | 2, 6 => 0xb6c65d81cf9c3ec3ffe24dfffffffc8ffcfff81fe1fff23f0ffb23ffffffc8
  | 2, 7 => 0x7f644880b6c45981f81fd90124e208401f80988
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 317 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 317 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 317 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 317 then wireAt i else 0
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
  | 4 => 35
  | 5 => 1142
  | 6 => 2576
  | 7 => 411
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf969c2a4f1747652e1aed906dc340625daa3e804d5209343c6c12b96c65f6c5ac4b9b525bad4c34ab5ad50bdb2f38201ae19a638ad45a73bad303cc3a98b6f179a37154381a1c2157db74fd27c8257ce76f131f275ae4ff7752be70a678760835ee587684da9138b477340ee42834ffc34dec9752ed4c04f2c35027c215fc3370f2f57180d678aff0419be9d
  | 5, 0 => 0xbd6997d0b8291820b3ea5120b2903de0b22489a0a6926a30a3d20a70a3a999b0a09554909fbe1a109cbfbfb09ab8d65098151cf08b8a9aa08733a09085157d7081b12e707f9df3807acf50d079b461f077848c50765a3500731e1c2070f35b606d5813f06c5555106bce44f069579fb068a3e92066b20ef06567a1d0653af8206327b9c05f87d6805e7e80b05a5b1ac058fb10a05783c2a05621342054f123b050733eb04e3f78504db872004cfd6c504aa0ecd04955267048e36ef03e850aa038ba2ac036c7c420366f245030295d502c099700298b5d6021c7ccc01bb2a81017a58820159b0ea012d23f6012373f000bdb9c80066417e004721b5001424b8
  | 5, 1 => 0x1d775c231d50b0641d18aeae1ca8a9e81bd00e1c1ae1abf71a53de361a43b4a519df0ffe19d4c67b19c1940a198f60b6197b2004190d3b411902299c186c51171854fc5b17b655ee16917d44167831361676eb4a15a61f38156fb2de155cfd0914b8b03114911270146aa80b1429551c13b4ace2136165fd1342247e1332ac8f132b623c12ee87fa12d2d9b612cd41641265a14012024a3f1196254311904abf114965eb113029331110e21310ebb2eb105f426310325ce50fbe0f4a0f558f940f550dcd0ec8f1a00e966dca0e88e6fb0e3e10800dd241fa0d76710b0d1aafa00d06154f0ce714fe0cd92d760cb775910c9a5fab0c99170a0c86ba950be6ee61
  | 5, 2 => 0x2ac43a442abd2e3b29dde6dc299be38f29630a7729417e4629325d5228f62fdf28f559aa28e02790285eb5422856b96c2812cff42801c31127f4d28b27794d0227661a91272628572715d65426cd2cc026c4a62126b0d63626a00a60268fce3e267db344265a172c263fb39825e5ce1325a8f68825a8d6502519fc6c24f4159124e822dc24818ade2446d0862427cd1b23fb11d0235f1eb5234f49f322e630ff229d976b227cd61422691188226651e721930a462159336920cfe8c320bd89892071c7eb20697e91204ebb662018821f1ff9ce821ff67e9d1f787a5f1f44e16b1f2fcf8e1efaa7a91ecff32c1e8f6d691e122b0c1dd81ac61da2a3981da118fb
  | 5, 3 => 0x385862253850f2d7384b74b638291e4937e0ff3437c1bdbd378a60973760653a3718f71636f8dc7b36786f1036753d50359d0d1e3522556d34f4b06b34eda69a34d7069e34bdad90349d2e093478651633fae0353341c762327f558b323d374131f80d4131ee6cb031eb570d31cca9f431cc53a231c95a6231a204923175f3843170d1dc30e4c2603032ad24301bd987300ad86e2fe147c22f8cdb6b2f6e71ba2f5549892eb67d3e2e7754ec2e6484d82e087b052de42cdb2d6819642d67c8672d3b23412d17cb332d030ebc2cf3cbc92ce045d82cd19a0a2c87bd522c7fbc062c7479b32c0cfeab2b9642682b6e63922b6761d72b4b67b32b2044b12afeb75f
  | 5, 4 => 0x47f4a3c947f0ce31473ad3084717d12646d1cc4f4646f86446421d2046249a74453f1a4244d032af44c5ed3a44998cae4450af15444b92d34419c3d74416b8734407cbf043e0ca9e43dd206043a803c8439e63a0438eb2bb4376f3024229d21041f3392e41c8bbd041106e80408c09944060a6473ffdf8903fe1bdc83f8c63b03f6de0e93f6372763f2d00e03eadc2b23e6bfe163de1e5e23db303dc3d322c493d2d5c6e3d2b0f413cc6e56f3cb7556a3c8fa2fc3c7d102e3c7798b33c6617373c4392bf3c0f53073bb5fc633b647e913b128ac33b0dd7453aed62223ade9a0f3ade56563a9323213a84cc5f3a8166bd3a2b2a2639c7a49c38efee3a38a271dd
  | 5, 5 => 0x5694b751565c905455cf0a88555edac85559d4d15558213d54f985e954df598f54dc1ebb54ce50ae54c8533354b0a62d5463be9b5447ea0e5428c73b53e4d1c7534ca26252d30bf152ad66a6527e0622525811ec51db454351bc062f5152be29514bd8035118b0a150ac2bf64ff9ef5c4fef8c714fc8bca64f5999784f281c1f4f1750b54efb8ecc4ed66b7b4ec4de7d4ebe6b414e6ba9de4df9d3374de21e354ddc94384dd7be884db2e75f4d4d0e224d29d3fe4cfad8264cdbda234cd9ce094cc4baaa4c923b694c7a4ff64bd0de3c4b26dae94acf95c84ab823404ab365fd4aa0c2d04a70dfc04a17db5649e74f95495a68554909ece648e5711348c1f858
  | 5, 6 => 0x64d1953064c5804a64bcdd4c64aa8fe2646f5e0f646299f66408a23363c8a8b5639364b76377d99f6341199f62c5624062aa683b626116786228fb8c615ac9c66128a1b360b8495c600fb0915ff95d9f5fe126ee5fd2d7a25f67121c5f5243b95f2bfbf85f295e305f0fdc905ef05e8a5dde9b3d5d3da3935cfe1fff5ce9c5875cd444145c9d736c5c7802185c621c565c3d2d6f5bee5c105be37f315bafe37c5bac4a1d5b32d3e55aea7fe15ac7da4a5a9f5ead5a9f0e085a73aabb5a722c2a5a00c68859fc4a1559cf8b0c59b2ccad597564c359001a3b58fa60fd5898d05a5879d6c4586e1e6c586a4d06586360225805de7657d3a89e579c5d665769c936
  | 5, 7 => 0x7607e1eb75d376e375af9343759dfb1f7595e6a4756309f875344cf974eb6ee67484b81e747bbfac747417fc740355bc73a7ccb67384fd3f72e4a59c72da9c2e72cebcd6722dcc3d71c32b35716875b67156d1847148b8e270caa4b9701dcff36ff6ab076f3fb6976ec9cf926e83df5d6e660b376e401e946e31135f6dc5036a6dbd7b526d9d65af6d74e9a76d5180bd6c72ea736c007be76bf427c06aea31e96adeb3576ac8e4b76a82caa169da9f576964b81c6935138868c4fa866856dfd667eddfbf67cea8fa676e39ca6735fba766f15eeb66cadcae66b117aa6685950b6641f482663aad96661b2d9265bfd4386569669e6556dc7d64e9d73b64e21d90
  | 5, 8 => 0x84dfeca884cec82d8480230a846e79458449cc1f844576c1843d468f8400992d83ec236483e0b88483a4036683a0f41183706a158350f9858350def6833624718332cd2182f6074982f2495f82e3499f82c116a982189e8381dc98e68171784e81635a2e8134bbfb8130f98b80fe653480eadf43805e3d93803c18f67ff6d81e7fb2a0427f8b7b1d7eefcfdd7e7082287e2cd80d7e16f9ab7d9e8a4e7d8525717d16e36d7cc67f6f7c8800387c80402b7c4ec1657c2865e47bd2ecd27ad14ee47a7c2b4e7a5e1c4a7a57fa6e7a4254997a3acbaa7a28331e7a0a0093799f58ab795c42f178fbf40578da6567782a2ee877af3b7777aa1642768d44b97635d6ba
  | 5, 9 => 0x93787a54936b981d933d9e6a930fa33e92fc70cd92b3e771929519b59255111d923a559c921bb908920b9986920068e891d609d49154e3f2907ba66c90659d309033505a8fe6b5a58fc52b188f2768c68ee5a02f8ebbc8198e97bc928e8c8e038e816c1d8e2ac68d8df4f89f8de5fbaf8db6ff708d4f61cf8d3001a48cbda0a58cbc39738cad0b488c6ad4e98c698e918c4f52148c1266c88bfd89de8ba519758b8d67928b24d6d889d2b38f89b33fa989adb6d689a8a6f2897a759989536ff98952bb0b8861528488145ea387eeca2087c3c3be879c94248779e706870d1ebd86ca38b086729a3a863ab10585d3f3cd859841b9859313c485117640850775c6
  | 5, 10 => 0x9ff6f5bd9fdae7239fd2b45a9fbd36369f7ae7d39e691cb69e3ec2ee9dd38f109db8fb9e9d81ad499d5474919d324b7c9cc62efe9c7e97639c7a175b9c4f4fcb9c4714ea9c2618e49bcf4d149bc705099b81b03f9b3c73e09b1169a89b06bcce9aea0d759ae6d5a09a9b744f9a89d2bc9a559c2a9a5191cf9a4d2ed69a4734969a297e919a0f5b7099e6bda29984f32398dacc1a98c862df98ace5a6983e59ec9821d58497abe97897a4610d9792d6a197708829975def9d973f2f6a9713cdbe9712f78996e32d2696a5a59e96848e3e96427c26963d638b9520201594e1d3d294b9ce50943b94489414275a9413e5ed94085f1b93c69467939d8ca2937c98ce
  | 5, 11 => 0xae0aeca4adc9f8e0ada66fa2ad758890ad54f17bad4f177faca4b40dac35d769ac1fffb2abb7289caba7b4f9ab781404aae4b8baaa64a014aa180af3a9c289e3a992325ca987dbdba930fdd5a92b7524a92a3dcaa90a91f3a8b5f02fa88e00b5a8729b17a8376dffa7fc0446a788a242a730c038a72a1354a71f099ea6fb84bda6760004a6625688a64d88a0a64cdf6fa5e508dea5970f03a57f54d7a524869fa48ded64a4864476a47ecb5ca467c6d5a4477d1da365059aa342273aa32e5533a2eb96efa2e104e6a29f71fea257c9a6a229c1e9a20deb96a1e467b8a1cf3f7da191962fa16b1aeea1381e91a12faf4ea114a297a0c30d3ca061051aa00c0a8f
  | 5, 12 => 0xbf45282abe93f537be7cf138be5ce70abe4307b7be26c808bdebf676bd62d2a7bd54256fbc17d106bb6ec911bb600f34baf97802bacffdcdba8715dab9b4fe68b9002450b8f83875b8f53ad7b8c02a3ab88e7d9fb88e69a7b87fcf3bb872305fb84ce5b8b83b16c1b835f519b79a767ab78951ffb773778cb7605909b7139db5b707412fb6cffbabb65e8d38b63394f7b5b9f483b4e25d52b4822be3b448b408b4283ee5b3f51666b3de622db3bc4380b396bd47b31f2bdbb2c5d252b26930b2b2134970b1d7b4e3b1c2d755b09e8130b09b41fdb06a7ddcb0476fefb039404bafd3535daf810941af36028eaec9fd6eaebb58c5aea806f7ae4f942dae0f21e8
  | 5, 13 => 0xca16ea2eca011d10c9f47fa0c9cd815bc97a73b5c96571d0c92bdf98c9039969c895a9a7c88c9b9ec7d06a8cc76f3813c76be39ac7661431c6c31bcdc6b422c6c6949764c6901b17c687eae5c6330426c5b256e7c558d198c4e91786c4dd5cc7c4c7e7c1c434b732c3f9b65ec3f5e46bc3d06d64c3af0c15c3abbc83c3a44d35c3985c20c3982ee1c37c78a7c2cec398c2ce2e9cc26bc800c262d31bc20c0acdc201e3f6c1a5b292c1855c97c17fc9edc17651ebc15ce069c159f94ac12f808cc12a48f3c11e4977c0e5a3d4c09ac219c08379bdc075afcbc03b0723c00db739bff3b31fbfd1ad23bfd198b2bfa4e023bfa27588bf8925c1bf6c9bcabf518af1
  | 5, 14 => 0xd8a63c07d8a1eedfd8a06880d7ddd3ded7d2dc78d7ac615bd7a5a397d7117229d7048984d69f06b0d6788056d6750993d6707819d60b7d9ed5c27bfcd59e540bd4f44833d49195abd4735d4ed46212d3d4464c16d438cb71d3ea3920d3733ee5d3378bf1d3165151d2a78970d2a63ccbd285b434d20ac0c3d1ce9a62d1b413a3d195777ed120ff2ed0ab64a8d0949fa9d09024d3d0409687cfabeee1cf5b6b3dcf0d7162cef6396ece5f080ece258b1ece04062bce032ff6cdb782c8cdaf9bd9cd77207acd34754bcd27b80bcd0fbf7dcceb5ca6cbb1ca0fcb3c4ae0cb3bf865caf6a39bcadbdbb0cac559c1cab6ccd4ca86b4c6ca84d3feca7bb02aca359a29
  | 5, 15 => 0xe9093de2e8d8d728e8279e72e7b64c26e7033ddae6c1bbb0e6b233dfe644ef07e61e44cce5d4ffcde55cb39ce4ba8981e4b461c0e4a40976e4537499e3cd3122e3b00425e39d25f6e36e8ae8e33084ffe30e9f5ae249206be22a5e40e20a91ebe1fe265fe1d4728fe1d1785ce1b47523e1883ccce1585d38e0f62342e0f5272de0963651e070d86ae0518065e00c0ce6dfebf46ddfbef659df37a075def0613bde895a8ede22486dddff88b2dde51d0eddd7badeddc21089dd663871dd518c95dd0527ffdbe2a149dbc9b1b6dbbe6bdcdb6aa935db17b828daa9f504da785a3dda4b5680da11c59fda0465c7da03821fd9d99370d9b4dce5d90725b8d90641bd
  | 5, 16 => 0xf5cc24f9f59784e5f5924b77f56a5bedf524e328f518671bf48b5484f485c84af45e0ae2f4412fa0f416a3faf3f89a8cf3798654f355beebf3292e83f313ff38f30f3fb0f2abd00df27b3aa4f21e370cf1f7fb20f197cf52f18e07f4f1377b0af134a5daf0fb14a2f06a83adf029db59efb1a91fef49a13cef468c0eef1c0313ee3d7eebee155ef1ee08e893eda899a7ed1b58bced0bb2f8ecbfda02ec9ed4c0ec8cb8adec84f775ec5b1ac0ebe02d2eebc71817eb8aa387eb889f12eb57c6e4eb39a5a2eb276b2beaeb9b8beae68f29eac29e46eaa59e17ea7b327bea55070eea51e43cea428c46e98d3640e9700700e942de54e93187cae920bd9ee9174d65
  | 5, 17 => 0xffcf1a0affaa7899ff61bcaeff33e2deff328e7bff098d49fe6f397ffe318c17fe2e48b3fdff5eb7fdd3fb6afdbad0bcfdb7f629fda2d7d7fd7a3e3efd782352fd5e205afd39d866fcf49ffafcc9ccd6fcc0899afcaa2be2fc6e191efc612778fc1a878cfbf97036fbbe233bfbb09223fb74b850fb1f3fdcfb142323faacd150fa80996ffa68f380fa297dfcfa24ac2cfa079a4ffa05a8c1f9d1facdf9cc8aeaf99883e7f95380fff94274b7f930fab8f9185dc8f8f03ebbf84a249ef81d0fb7f7eb2a83f7c644d1f7393e9ef6e3da7af6d0f41bf6cac03c
  | 6, 0 => 0x5acf62505a57a2f05822ae80577b48a05619231055a064704f27f1e04ef2b3004e11b6404dbbacd04d582b50488738c04861a46046d7d0d04206e2404161d31040f8ba0040043e803cd5ae3039e6ef5038ba2ac0366c127032bc01a0316c7f90314b1e603102c4a0303cfc402fccd9e02eb64ac02dd47d102b0f064026f726b026b085b02587f5e025505d60226b13e021f3eef02044c4201faf53b01e6c92c01d0424901b6650401b1090d019b2e280134fb14011bf35300d35b1000ce354800ca522c00c4ae2f00c3d40b00a3e5a60095fe580094a4ea008b72f2008a41d30082243e007eba780071b2040061fba4005dde9e005183e9002bcd74000bfeef
  | 6, 1 => 0xcdc145f0caf43010c99170a0c8c108c0c8a09460c4a8db40c275af40c2087a70c1494a60bde9a8d0bbe3da60bafa0820ba50fe50b93eb6a0b5f5a2c0b5e997d0b4c9c260b49a4bb0b281df30b0fcfe10b0c04100af3f5660ae763060acf956d0a97b53a0a6926a30a05ebab0a049f0609fb722209f3cc5a09c3bbe209bb2a86098a734509699bff094534ad094449490943d8320920e14308ecf6bd08b6546b08b5a1ed085aecf50838bf6e08367dc40835922b081d30930807e47a07ee870e07dda48a07aabd1a077a356d07715fa3073af075070a511c06c6225406c5d20906bfb5d306afbd0206840df906748bf1064abe9e064369ff05f1af8705ae739b
  | 6, 2 => 0x13470630133ab7ef1339f8f712ddc6bb12ad22851293b1b71285a1eb1254c92612243a6e1201843211eda14011c8a4ad11b6feb8119de6b2119bbfd41191b44e113a7a9f111d5ed811108eb6110625aa10d8c4d510d584b710c692c610bc82da10b5fd991072c227106662df106587f31036638b102fa63b101cc54c0ffd05e50ff3a69b0fda308c0fcbd32f0f968ca50f5363bb0f39b0e90f3428470f0569e00eeed6aa0eac80ce0e9f87a00e937c870e5e830c0e58e92a0e4ce8b10e0deab30deb166c0de22c090dd241fa0dceda540d9a8dab0d63118a0d603d620d3a6d8c0d3050e80d232e080d20de370d1b819a0d18341f0d0c25610cffd4420ce075b7
  | 6, 3 => 0x19116448190320041900e65918e69f0718cd64ab18cca47a18c456a218ae70d2189b2d11189795f1187edffb184ee6d818301aba18172fd718044fc91800ae5017b655ee179f9fec17532f9d174f2bff174e388b173f7a2c172c8b4517190f9a16ebddca16d91d1416d4ca3316bfa5e916a63733168dd27e1686284a16849a86167ceffa1635cc121629f6f51615ea5a16073bde15ea11eb15caccce15b9cf2515a0492c1599a0421580eb561580aaa81570073215688851154376031539161d1515e62a14f1483814dabd0514c49aac14bded361492d12b145b2f3714561a16142a36fd1415655113e3a08713da2e3313ae7dfe137d0753136d286113677a97
  | 6, 4 => 0x213b585221241d3821218dda20cc5aad20cabb1120c7dfd720b8053b20a1408f206fc97f20537a2a1f9f9ad51f893f6b1f5b853f1f407ab71ed2dcd31ecff32c1eb856bd1e9562bb1e7933131e6b194d1e40e8751e1776901e0f89491e0ae9661e03f1c71df5f4fe1dec13431dd9dabb1dd81ac61dca61691db6ba431d7ca7071d47506a1d3e9a801ce4d0a11ca110e71c9abd641c9359631c8891e31c62e90c1c5e62d41c5e06571c551b1a1c18cd691c13096e1c0e46851bcd7ad21b86b2901b73b3691b40efd71af76f701aeed33d1aee87d81a7efe611a46889e1a3d9d911a38d81419c3a80419b4115d19b22eb919b074441992754e1968f4261943b97d
  | 6, 5 => 0x2982614e29804a332965a47b2957f7c728fa8eab28d6cd9d28cec73328bfe5ce287a5d6228682d62284aaa4f280ec5f227dd5e9b2743b5e82729ced12709eb80270189fa26e8400426d6c1b426d2e27b26be427e2693cda32679b96f26619c4a265d9e80265ca97f260cd70626002e472577a8ba25467604252c03372527c3a025143dc824bb8c3024b8bff5248a8db2247e071a2448967c243795cb2432590523ec264123c4ced523b97cfb23a4afca23a3cfc423963d75234c314a233f3a98232b0cdb230fda8522db36ae229dc06a229d017222850031226cf8c42267263c2221008122158f9a2208b2f52201971d21ebcea721b369492170fdeb216007be
  | 6, 6 => 0x2f7b71f22f6a8f6e2f56b5af2f3740b12f1584722ef0b2372eda6ccc2ecc1e862ea292302e91917f2e741e6e2e47b4c72e1cd8122df117972def36912dee50bd2debba182de42cdb2dbc655d2db7bc372d7a7f0b2d7228432d643f482d4f1bbe2d3ce88a2d3ce3032d3b23412d2a513c2d17d6712cf1538c2cd9f65d2cc8be282cc793f52c9bcaa02c151eb72bfdb6462be9d1d12bdc9f842bd5441f2bcc83902bbf7ee42bb691f42b8ea5a92b5dd8fd2b55ccc52b3a08d42b280fb92ab3fe9b2a9f3de52a8caeaf2a8c0b742a8790be2a7261732a702a0b2a64690c2a617eef2a453a392a36135229fd525229e4ff8029d7667529d5a6c329cf8f3929b57d85
  | 6, 7 => 0x3559af563537c3d835202604351cdba6351acf92351147f0350734af34eca7e634d70fb434d6858d34bc829534b05e4f348acc1b3484217c347955b33477690234435c43343c8eaa3430462c33fd66e833f5626833c357cb339225153378e9c733707800334f2ebc334ba6d9333381d43330c951331c857632fafaa632d31a8b32d04c7a32b221f232af39c532ae4c223280db6f324f3ba7323ff2e9323f90f63235777932040df831f708f731f32b7431cca9f43170d1dc312e4078312ce2313128c9683121f42330f6e62230a2e4e0309506073090d5f63071bfac306fb57630484e6c3043c7ea30283156300612f12ff6b15d2fe977eb2fbea1472f8dc559
  | 6, 8 => 0x3c2f2c4e3c15df1d3bfed31b3bd373e63bc7f6e53b90409f3b8f81e83b879c113b4d48c63b2dbd883b0dd7453abac5563aac37533aa6ad563a96fb833a8a78203a7cbc833a7a474a3a6946993a1109c739fe30463981784c397adf0739710a173964056b39586d63392c363d391f0ad338de8f5b38c01586389af75a3889af2e386e036d3832c1f2381c1c03381583ca380f391037f8f27237dd65dd37d75f0537bcac0037a1d8d9375dead53739bfc4372806df3727700137162ba83708dad4370564e936f9648336c831cd36b845dd369562dd36854018362c8e35362b356436214af936152b5635f6d61e35d2c0ef35d29d3235b7008935980e713584a357
  | 6, 9 => 0x41d4ccb341c788de41c2ee9641bfaa8141add2ab419a292f417e52fb415a11724156b7384136ab9c4132cfa64132bc6d4121e2c041198cc140d83ead40d4c2e940be4682409572384082b7d040349f503fffdc803fe964233fd2bdf13fd1b1823fbcb2223f960cb93f854d773f37539c3f2ed2b23f2532a43f1e97c93f087e6b3ef7cbfe3eed1e7c3ee1380b3ee011903ed999b13ecbdd173ec1bb2f3eb9adfb3eaea4453ea55e613e7539ef3e63ca063e4ef0c73e21742a3e04f8863dc649703dbb050d3d9b4ec83d90ddd73d2b4baa3d13d74d3cee3b223cc4be213cc473b13cc0757d3ca544443c9cb1393c84a7053c7bb87f3c3cea263c39e95b3c2f64ed
  | 6, 10 => 0x482127c747fdffd547e319ef47a636064793ea6a473fb4ba473ad3084708af1f46c3f18246be541a46b9c3a946b0444e46aca6554695c573468fb42f4680a2c146678488465fc7b745f541c145e8489345e7493645d666b245bdda7545b084c345a9382c45a1aa1d45a197f045819ec7456314314556f244454a20fd4542147544ee87dc44c97dea44c30f88447bce9e444ae943444abef044483d95442aa5f94427a8484418e2964415d7cc4407c48743f8c1e643f803f443f7d1ea43c5721043b422cb439f7b6e4348c0ba433cce284324f838431671744307aeab42f2d18b42e9532f42afab4b42aeec534236b4084228a8034224afd74222113941e3c4f6
  | 6, 11 => 0x4dde4eb74ddc94384db1f9424dafde564dacbfe74d8c69ec4d61069f4d54d3a94d53f2ec4d4ede834d4d0e224d2c5afe4cfad8264ceb065c4ce1e6e64cd359394cc92c3c4c89cfa04c70e3154c6e8fc74c33ae704c2e4ef44c26488a4bd84eaf4bd0de3c4bbbc03f4ba995c64b7f81dc4b56fae04b4bde274b46e7154b2fa01d4b2b99ad4aed78b64abed99b4ab5e9544a759e844a74304f4a70dfc04a5d770a4a3dfcec4a313bf14a0cd0db4a09b5d149fd507449fa03fe49f3f1bd49d3b2d549bb7bfa49aeb0bd49917edd497959324968b5bc494a452549495b69494826674939d9cb48e9f6c248e863bd48e480c74853ddc1484f65974822e587482203a6
  | 6, 12 => 0x54200bae53be806a53b3f3d153b3bf63539ebd565363c82753624ab45361199d5340f942532e705753079ab85300e36552edac9c52e8ad3952d2492152c124a65291ffa3528e1145525437d051e4e9b751dc199851ca676651c4ee7651965fdf5184d7a9517e50005140c9825104a64750fcc6e850e863c250e5f147509c28ec5084eb3b5082adbb50790f26504fc4e15049f76050495e375043cc955035273d501f154c4fd4a9d74fd13ef14fc8bca64f8e32e34f85b29f4f841d304f7a97884f6c0f654f56d4db4f547fe94f5259324f2cc5764f05ab8b4eec0cc34eddb08a4ed5956b4ebe13484ea054ee4ea037d74e883b1f4e6560284e2f5b7d4e0bb66e
  | 6, 13 => 0x5b34e7345afa38845af95a305af02a365adb316a5aacbb905a7ba6915a72549f5a6d9c675a5720385a4a08d35a3862225a339ca55a117ffd5a0cd42e59fb86ad59bddfc45971334a596cacad5963189f5956ca025952e3c75942e219590e81e05909f39e58aaf50d5898d05a5879016a586bdc58583577ed582b078f5821cf97581b7fbe581a250b58132ffe580a61af5801fd9157fff7c257ef50be57e6679d57b003c9576b11035740477a573eb996570d3c4356f97eb956928f37563335da561e846f5608c0ff55f86448559ea9bd558e0723556dc28555482c7855270735550105d354d8ceb354c8533354a3aa47549cb6fc546f7c43544891a35435275e
  | 6, 14 => 0x6125490b61191904611079bd60d2a4e760d21a0760c16cb26053bbe56042d961603e89cb602410e25fefcc6d5fe4a8d25fc606365f9974965f821dc75f7b064d5f71322f5f35f0995f32b75e5f1f783c5f0a4eb05ece28ce5eb73ad95eb46f9c5ea70ba25e8fcdf15e7826bb5e6b529b5e5d17965e34786e5e2b8efb5e17858c5e1246ad5e0f38715e0684db5dfe6c9b5dd695665dce554d5d6429ed5d44304e5d3fa9835d3a2cd05cf26ea15cdfa3935ccb9efb5cb7dc245caa32125c9b55a65c952e7b5c8237115c5f539e5c5d43fd5c446dc65c4358d95c10bdfc5bf2c7a35be9905d5bc584c45b91576f5b8951055b855a2c5b60bee25b5ef81c5b59c139
  | 6, 15 => 0x680feab667f6157267ef0ea067ee39f267db1ef367a26a9a67910f5f6786d99367654f0f6735fba766eb3da666d6512366aea64e66a04211668b42b66666dc74664ea6136648d6aa66383f80662ed3d9662b986d66249935660aa9ad65ff94fb65fa337465c1bf216592ca9d658e0b29652b81006505540265007d2a6500231d64b1471a64951960647a1d1764722fac6440fcf6642ffc45642b5bae63f9b3c563e61f8d63a539886395127d63891b3c6378b9b26358dad96352f643634ce7d2631877f662a5bcad62a401bd625fffc2624f4f1362164f6d620f6e7c620f562461f9b5fe61dcdb6561885922616bfc53614595946134aff26132b4c7612dc773
  | 6, 16 => 0x6d8e9db86d7d85bd6d754f286d738d916d7364066d54d1cb6d511bed6d4e52e86d4a07226d49eaa96cf5bf7d6ca9648a6ca498236c8979666c8815b16c4178196c3568d96c21c9426c1d865b6c1c0fcb6c1510b46bf281f66b72dbd46b3a9b466b288d3f6b17aabb6afc8f6d6a90c1b56a8b993a6a82caa16a6c73d46a5c62ab6a3724176a2c69756a1ba0b26a0beedf6a04ecb969c0608769abc669696d68b36954d97b693fc9ea6939e4a0692ed059692c7755692977a7690066cd68fb0cec68f66ba868f17cbe68da9bce68d7421968d455bf68cfb52868cf341768c3499c68bc4976688fbef9688cb75f688a790768718a5b68650c36685d33ca6843249b
  | 6, 17 => 0x74908e8474685c7d745954d17454483f7444c898743503457409628373c00c8b73aa5780739d4821736db54273557bac735440ee72b4911872a9da8972a503b1725c78907258893f721cb9b1721a22b4720e8b327209220371efc07571e674e671dfbc7671d9c03b71bf454b71abb266719aff7871898c6171837bf8717e4e22717d135771489c5c712606d770e54dda70ba73f770abbd7c70ab744370a982ef7096d61c7093f3b8708851867012f276700801916fd725a26fc7bc226fb6c4606f8b2fc76f7c9c6f6f41378e6f20d4b96f1eafcf6e9a26006e9323da6e8280b76e5836406e2ea1576e1a51bd6dfa3c5a6dce416f6dc3e4236dbd40be6db4f861
  | 6, 18 => 0x7ab34b507ab272337a8452da7a6fd7d77a5b193d7a5095a47a30be807a2833e27a0afd47798dc1067981cd8e797e162d797a2a457976e772796a185679457aea78f9e33078c226f678a89a5578a27b9d78a115f4789e0b18788f0e507881bafb7874e705786ed0bb785e3892785dee3778397e157800731177f990c277f0dbed77f08074775df294773811aa7705731576d3f24a76a859d576a20982768a4ba27673ba9e7671a59876523c3576408f097620cfd2761f0b1f75e0b18c75ca605175bc92c175b74b2d7592c079756f3022756a351d756087757551b7707548ab18753acaf0752c2745751c6fcd74da822e74d5bcb174cd2aba74c3ae5274b8a491
  | 6, 19 => 0x81739c318159b5298145bcac8135905080eadf4380cfd2a180ac3c668093d285806ae3488069919f8053948b80240e78800e7cbe800b3f1f8001b3697ff64a5d7fa48ab47f9408a87f6299947f3b1cb87f2997437f0e61d27f0950ca7eff2c957eee38427ecb75c87ea1b8d27e7001bc7e6c085b7e4279557e41769e7e2a07f37e1bf8277e18c1f77e17d8c27e043ce77deca0477dd902e87d9f836b7d69216e7d6455857d51b8fd7d4264927d1800dc7ce565107cdf58357cc9c7057cbf78567cba7d577cb7da467ca02d3b7c7279ab7c4be56d7ba342507b9b3be67b990e0d7b935c217b597ee87b54e9d87b4d420b7b35d1fe7af317587af2d96f7ac3ab52
  | 6, 20 => 0x88e1a00988bb8e1088b120648883753c884d673a87dd095087585197874dec128748c776873aa9388730e7338730977f87271ee187231941871d08cc8707f13186feeabe86eb0e1586e09c9386beb6a8869b1a258689eef68670c2b48663a45a86605e0e864a8c548634cdb686348388861c190785fd3e0485f9061b85d4c82285a4f9988573b22185733868856237b785283d0685175a82850c08f484dfda7984cda9a4846000d7844ce05c84411089843d468f842a263e83f7088283f4dc6483d04dc483b20f8283af6e3c83862630836b1fcb8304813282c5500882c116a982b5ec9e8235df9c8217b8f7820ce30481fee0b281b498ed8195c53281851876
  | 6, 21 => 0x8e6c59458e42b75d8e1eb5308e19a0e68df05f1f8df030768dd6201c8db093b28d99ad0a8d873a098d704a108d69e1d48d67e1cc8d6745628d3e50bc8d184eb18cc75e008c83f8ac8c7b4dc38c76f40d8c6f4db18c6ad4e98c62fb908c57e8248c3d5b5d8c26b56e8c218fa68be7ff488bcc57288b94fa028b816fd58b7cdfbf8b51f7c98b3a78208b32a04a8b1e5f328b0949aa8b03fdee8af1db7b8acade258ac78e468abc87638aba29fa8aa9da908a7459a98a6e4d8c8a2d504a8a2be4648a1c53868a016f8989f01ba589dac09689c7b91289c143c489be5dcb89be483a89a13fa289908d378973a603895342da89378a18891c6e2e89150d4f88ff49d6
  | 6, 22 => 0x94cba5689490e4e7947a475e9477902c9457a8a4943f86f4943ed2089423d5eb9409aec993f8cccd93d9543d93ad2cc493a1c48b938d2eb9938b8e1393787a549373b4d79362c7f5934cbe4b93379a4b930e45b792d6768292c988b99298b8e5928461009283265892263a4891ff336591eaa53191d4f31e91b556ad918b3169915bf2a3912a074390f8d48d90d5854690cb0ee8909a3c679098614b9097f3229070b0a29055f287905031c590364a4090096c868fdf97088fd3c8348fcc67ef8fc8af418fb7ccbd8f9b2d7a8f64bbe48f5326808f4f3ce28f3af9928f166cc68ee57db68edb25ef8ed47d058eaae3f58e9681408e946b988e8f65ca8e757606
  | 6, 23 => 0x9a62fb369a1b218f9a10e1159a08ca769a03583799ffdb2c99f2e1fe99e1ccf999dd763e99cb3bf599c6162d99b32e4e99ac438899ac177399aa42a99986b9b3995776619941fe3399216646991d2c1798dacc1a98d726d198b6ebee98b4bd4698a02c6f9889069a9874d695985b4880985075669833d01597fb85d997decf9797d06aeb97cb9d7b97a5f61097a41a79979de8129799c0c59790d5bc978c849c97546660972af24a9726f0069718b11397175df696f5f5e296f50b8296c37d859643a50e963623e59615356d9603a4b795b86a1695b7667995b3f9e795959ff7957ced68956470fc9553aa2c953141929509cd749507bdf994f48b3f94e33b39
  | 6, 24 => 0x9ed9e4d39ecf9a869ecdbe399ec082bf9e9d5b149e91a5229e8d53559e7b792b9e78a8d49e2957839e19d9399e144f3c9e049d699df39cb89dab63389da9c0009da493489d8ef5799d859a7d9d83733f9d7782b29d73c8759d685a849d54de909d40fb9e9d354c539d29ebbd9d1a586f9d1482589d0e241b9cef1a329cd597849cc9c5279cbe94699cbaf34d9c9eefc89c9ec1fc9c5f716c9c5a6d279c5980089c1879679c0c92cb9c08f21d9c0899409bf9fcf49bf823529bf58c6f9be701279bca87979bb66b759ba202ff9b89bde99b843def9b7f881d9b485d449b24aab49af661939ae0a5339adcaa209ad87dd49ad083e49aaf8ea29aa366279a95a8c5
  | 6, 25 => 0xa40211b5a3eaf04fa3c93b9ba39960d9a3925165a366474ea358806ea3583023a33d96baa31f8887a318b0aaa2e521aaa2c8fb70a2b6cfaca2b6c478a2985fbaa292d48aa27d9a6ba278fa8da249b4bea2204af1a21ecde5a2130047a2056289a1fbc160a1f339cca1ea4761a181dde3a181894aa180fa22a173797ea17114b0a16944b8a164b3d1a154afd2a10d2983a0ff13dba0f52526a0a29dffa09d2757a099e5e9a0792932a0683bbda0474fa5a02e1763a020679fa00dbf3ea00636699fd86c919fc609969fb962df9f91547c9f8a1b479f59dd349f429f839f3174549f2eead69f2d7bef9f1ccfad9f0023239efc99819ef53df79ef1b5759eeadd78
  | 6, 26 => 0xaa93a0b9aa88688aaa7f6691aa748a23aa6a5422aa5cd0e6aa4307d7a9f29b7ca9e4697aa9adde7ea97ff0a3a962e3a7a962d356a962baa8a9321c01a930c71ea92e4470a90a14a1a8dcebcea8cdd632a8a3a1fda8a2080aa89bfaaca870f8a7a86491fea83ecab7a80334eaa7cb0ee3a7b2159da7a956c1a7a461b3a77c322ea7630cc9a757b4d5a753951ca750ca0fa725d824a6f3e463a6ef8d17a6dda55ca6b8298ba6ad0506a689f881a689b3dba6324e71a602634ea5cbf150a5a723e6a59bcad5a59251bda5426e99a52365a5a5170262a5128321a5076053a5060bb2a503cea2a4ffce2aa4e5cfaca4cb1d88a4be79dca4916329a483a891a403bdbd
  | 6, 27 => 0xb004fd6aaffcee64affbebbeaff9ee68aff082d8afe08b73afdc7d46afd3cab4afce7564afba7ce7afb786ceafaf04d2afa122f3af9bf0daaf96aa89af889123af76a6c5af7024d5af611934af4204dcaf3f809faf296225af2126afaea9a773ae941d97ae7e4426ae495cd2ae3f02dfae06903badf05bd0adc42ab7adbc10eaad9cbd8fad793043ad6b22efad58f0e0ad54f17bad479cfcad35db03ad0c9604acfc5d5aacf8c0f9acd948e1acd1fa43ac99c47eac6df98dac693410ac650946ac401158ac389fffac1b3a35ac1077e1abd415a3ab74d76fab5894eaab3faeccab261b9eab1b1122aafcb908aafa5a02aae9a74aaace7244aaafa6cbaaab65bf
  | 6, 28 => 0xb835f519b823d6d0b81aee53b80fa56eb7e8663eb7db82a1b7a81cc6b751ae9cb7517d52b724772ab7076a2eb6fb778cb6cffbabb6cb362eb689a1d3b6742e80b66823e9b6558fefb652e896b64e3218b62d1fdbb5c63263b58631e5b584e44fb581688bb556b4bcb52f5d72b529a815b4f7fe9ab4c278d4b4bffec5b45706ddb454cdd5b429de0db41cbd02b40538a5b3db7854b3b79946b3b5240db39f199ab378d4a3b368fcf6b338954db3075339b2bb88e9b28a5633b27bb531b2688431b2260a6bb1a84444b1a0b6d4b14f6cdcb1298c49b11b6fb4b0f00460b0e491c5b0c8bac0b0c2758fb07035bab0588846b04041acb0375b11b0168aa9b00bc419
  | 6, 29 => 0xbd934d47bd4a6355bd3870f7bd1dcc50bd008363bcdaef4bbcd8682bbccf93f1bcbbf95bbcb43c9abcaaa577bc7c23c6bc5bc974bc391e2dbc2cdd8dbc0e6d45bc07bb6abbfb7127bbf8ec08bbe778aabbccdb80bbc2eb8cbb9fd106bb9ba8cabb8eaa15bb868e0dbb80d1e4bb4a859fbb298edcbb0265a1bad58318bab92fbebaa793a6ba765e9dba6c38d5ba67209fba546984ba2f32a0ba2d3212ba21208fba0f9facb9f5ec8eb9eb7105b9dc2b11b9d9ae84b9cf9bfbb9c525b6b9bd9493b98aa1f5b9736f5fb972ba21b94478c8b9335127b90c4ba3b90b1695b90adc1fb8dcd45db8c776b7b8b0d9a2b8a4a996b89ae6efb8817721b87d3c2db86727cf
  | 6, 30 => 0xc28d1a22c2833913c2658741c262cfabc2596589c2390f8ec21763bac20dac41c1fca273c1eb80cbc1cecea6c1b3fabdc1993723c18eba84c18e8c88c18bf333c188829bc17fe893c17444d6c173dfacc168f89ac15f988dc15dc24ac143a021c13115cac12e69d6c10fce8fc0dd1bd4c0bcdfa8c0b1d234c0917c5bc084f451c07d83dec0400244c00b1552c008f1bcbfe78318bf9b4d1dbf741eddbf6ffabebf577808bf548a64bf48bb90bf317ddfbf224426bf2225f9bf20d5f1bf1d8562bf114375bf09dc3abed84941bed38855becc9a02beb1cf6fbea2891abe96ad05be441a03be25fed4be16a6cfbe045aadbddf01d1bdac654dbda60648bd991340
  | 6, 31 => 0xc9e179d8c99cbcdac9993a53c974ce88c956c055c9402f51c8f204e7c87ea608c872f5e8c8609973c85ee1aac84f845bc8151fcbc7cd2cb8c7b364b2c79a7315c77eeec3c74b6eb9c73ab6e7c70e7d79c70803f8c70177f8c6c746afc6c4ffbdc6af9d1cc69be362c6881ee3c666839dc66322aac65d2648c65606aac6368a06c6330426c61a2a54c612a84dc5ea55e1c5d5b623c5ceb85ec5cda1a8c5c18794c58637c5c5748736c5692bb7c560da41c53612c4c528ed43c4efe745c4a634eec486baeac4814f79c40f57a6c40a4d50c3f2941fc3ec3596c3c15dcbc3b825d3c3b07b47c3a3d2fdc38a562cc3654095c3544160c3372184c2f59bf1c2a3927f
  | 6, 32 => 0xd0e3555ed0aac6a6d09f6d45d07df535d073d3fad0481906d040244fd02e9322d02c8312d015288bd00ed945d00b47e1cffb4ffacfea5b46cfdcd38dcfc93ae4cfaf19ffcf8ba40acf8037bfcf28116fcf1b6b02ceff7773ced30339cea83d2cce5fd0d4ce399999ce0246b1cdb72832cda354cccd5ae871cd5a1765ccdd8daaccd89698cccc670dccb0eb11ccad6bd0cc8cb90ecc867c69cc5f1ea4cc5b8658cc4a8ae0cc18308bcc0aa7d6cc074e07cbc8ee08cbc44c05cb7175c0cb6ef050cb6a7fcbcb100c80cae8b3edcadafb09cabd50a0caaa252bcaa3dce8ca9a2926ca7d597bca7a0f9dca456bbcca26d59eca20aa4dca13d238ca0ef032ca0de3f7
  | 6, 33 => 0xd70f1a9dd7093210d6fcf024d6aa553ed68b57a2d670ba5dd631f18dd6067bbed5dcb4bbd5d00b3ed5cacec8d5bc9f06d5999281d57e359cd57d8bc2d54d5e5cd530cd1bd5068331d4f47ebad4cc3432d49b80c5d48ed05cd489483ed47ef07fd446f011d4455e9cd44516fdd44010e4d4351547d4317395d4249139d39034ccd38edc68d3847f97d378b119d344c788d32a0463d327c0f7d3051ee5d2f99064d2f8d1add2e0127ad2cd73cad2c84910d2c2333ed2b7250ad27afaefd276a1c6d266cc1ad26519f1d259c9f9d2377178d232abfbd2170171d18b34d5d165e452d147fb48d1229a47d1167f96d11134d3d0f67ca6d0effe7bd0eae08cd0e86cda
  | 6, 34 => 0xdd5d5476dd595d7ddd588076dd53a086dd41cc15dd3c44cadd1515eadccfef40dccde43cdcbc9058dca5fa80dc9adf94dc6db455dc6a5a5cdc5800a5dc4a21ccdc2c2255dc1ef80edbf699c6dbc62910dbb63dbedb9adc85db726faadb68cd84db5bbb53db4a4b3fdb449a95db17b828dae18d41dacb947adaa5b390da47410ada3f6721da363fe2da176a0bda0a6e93d9fd5be6d9e97d7fd9e061f6d9ae30efd9ad22ccd9678ed8d9571308d92da1b8d91d3529d90d7c38d8c18a68d8b49307d86d9421d8597d25d805284ed7f69a8ed7d95296d7d8d0e1d7d3d480d7c1ea25d7b26a7ed7b1a20ad79de9ded73eb8d3d739495ed719550fd7135586d711e444
  | 6, 35 => 0xe2f1e4e3e2a255fde2a11aabe28fb63ee2800f71e2626dfce24a7d69e2431af5e2203333e21e3cbbe20dc4d8e1faf88ae1bd9cb0e19b9b5ae171decde1640949e13f21efe13d3016e130f235e102bf3fe0f09497e0d2b2b9e0d0cf9be0c466e1e0c012abe09f28bde09d5834e0830301e0798811e05d5bc7e045a510e02c2911e0080556dfe98311dfdb1ed4df9bec01df8881bcdf878baadf87792adf7bb149df6ecc0ddf5f23cadf503134df4368c0df3d6757df2f7043df1242e2dec91222dec44907deb473fbdea2b8d2de66fa38de59e6f8de4106fade3bb661de200b41ddf9394cdde55a01ddbe502eddb3405dddabeadbdd7bd9b9dd789f2ddd672103
  | 6, 36 => 0xe9fa5f1be9de649ae9b2e964e9a03962e987d2cce978822be971ababe96adfeae9692197e92639b5e918bb18e8701b01e84d7c5fe82492e3e802214ee7edc4f0e7e3eda8e7de3c41e7c8e017e797c824e797a286e78262ede75d599ae7271206e718df22e7183260e70fa72ae707fc9ee704235de6efe625e6bffdcde6be80dce6722318e65ead90e64ada2ae644ef07e640298ae6121aa8e5fb13d6e57c54dce56670ace52be50be5262b93e5223ad3e5147168e506f79ee5036718e4eb0a02e4e63bdbe4cba818e4b543a1e49c87b9e473af46e4707366e44ba0f1e43ae881e4376c30e3fe4f6be3b5f879e39e9008e399d17de3535220e35287a9e2fc8650
  | 6, 37 => 0xf117edb4f0fea3d5f0fad623f0c8536af0bd3a20f091a75bf0569ab0f0539d12f0537d7bf0520f30f03fac37f016b3baeff9e7adefe277a0efc58a0aef9978fcef945754ef700a3bef5c1248ef206f5feee4ee1aeea04230ee7db7c7ee767df2ee25bafaee23f769edf2208cedd0af98edbcef73ed8a82e0ed6a0680ed2e609dece96f78ecde45e5ecbf56b1ec972633ec781e65ec562df4ec523b4aebe932f5ebe7310eebb4f88bebaefa78eb905554eb8bf8fceb89e088eb8360a1eb820089eb64318deb54ff77eb425b79eb3178f5eb1d25b4eaf51f82eadc3d09ead69ea0ead57825eacbb0c1eab7f01aeaa65123ea8d572eea7f712fea60d273ea0e3e22
  | 6, 38 => 0xf80dbf99f7f633aaf7f2c500f7f1b1f0f7d3d506f7a2136ff78c969ef770e0b9f75916f5f756c4a2f7277d0af70f6671f6ef0747f6e7b623f6e2df4bf6c9e178f69f7737f6935ceaf6849a73f67be79df67abcecf672afa5f66b0519f6562d31f64c8baff631be18f6127c93f60776e8f5f55a1af5f202e6f5e5f7f6f5d6e0aff5ad566ef5ab7d62f55f493df53c4eabf4fec2a8f4de1f13f4bd65a9f4b132ebf4969f18f48263fbf4494456f416a3faf40f3f36f3a3ec26f3781b6af36e87c7f34d38eef2da33f1f29902f0f226cfbef1e57815f1e2ab49f1da8a92f1cfad61f1a2d5f2f19fc2cbf19eb4d2f163135af14d1c52f14c5d9bf13b4fd4f124f1da
  | 6, 39 => 0xfeb9a006feae152bfea8ad87fe8377dafe745eb4fe6f397ffe1ab73cfdfd34e7fdae581bfd962119fd6d7d12fd6a1091fd4f6edffcbaf3b4fcafe4e4fca41bbffc989a20fc9732f4fc8eda18fc7971e2fc7323d6fc44c8b7fc0dce55fbe74edafbd3c483fbc6a586fbc51578fb93196dfb15fe8dfaef75b0fae17358fad3171fface85c0facd5a6efac8bea9fabff539fab6d60dfaacd150fa9491ecfa852fc8fa80996ffa720a2dfa6ceff3fa60b367fa2aaf75fa299407fa24b87ffa01e3dff9fa44e7f9f24cd7f9f0b11ff9d09c13f981d081f96aa2d6f95d325ff9566d34f9219bcdf905e003f8d5b6f3f8d4b426f8ce4540f8b133d9f85e2aedf832cbd2
  | 6, 40 => 0xfff4aff3ffe67a7dffdf45ecffb0a390ff94610bff6dbd92ff679edaff381ac7ff34a6efff30b509ff2dc8feff0fa4e5feef5225fee16277fed88a06fec97861
  | 7, 0 => 0x28b7b111275849e82747676426d2e27b267fab5425f45a0a258313ae25744f9e244abdba23bc3a9b22dd9ca421db51da20b8053b204ce38f1f7c0f2b1ee62d651eb9d5f81e19899d1dec13431d44b5ab1b5608241b0c963c1a3d9d9119a66dcb1804e7bc16d39e66168dd27e16463ad91619e36c15e07c8a133c174a13281ecd12ad22851168d0ce10c9375f10c692c610b53ee20f1004450ec7ac510df60a700d603d620d4f12330d4089fe0c99170a0c8f8ce20bb0ff430b1203990b0d3e1c083b58230838bf6e080f00b6080324a10718dce906c15cd706605fe60629c0a7059b0b8a05943552040787cf03a4ab5b035c15e301faf53b01d871d80043396a
  | 7, 1 => 0x53dc7c3d52feffc1528e114552013f2e5157cf375089a9ff50071d664f6fd5cb4df35b904d8c69ec4d61069f4cdf4d914c93db9b4bbb3c214ad47ae34a8681084a7d4910490f2e3146d2512245e338664515da1745093d4044fabd9644f41d0b445e367d422df7a841c788de41198cc14082b7d04014b6a63fe85f393fd77cb53f8c99f43ee011903e3c9fad3d3394073c04803e3b4a048c3a7cbc833a6b1b7138eb2da8370f05cb36fe234736fc7e4e36f7b8d1364db46034ab6a4a3441efc133170ad7328a33f0321538482fb477982f0179542eb68aad2e57c6452deafb612d7228432d70dece2d4f1bbe2d0b3c932bcc839029a42bec2957f7c728d6cd9d
  | 7, 2 => 0x871dc1d086b9d3308630653b850e409183a833048337133a818518768159b5298145bcac7f03d98a7ee4c9277db42a847ccd7b8e7cb5547f7bf1981b7bc706d77a9c24107878e1b3776ab97b76e7eac776bb935a76a859d576a79add754bf8cc7351a58f728c1fc3721a22b4709df2ce6f0a97d76df76dc76de239ec6d738d916cd73de56c9c546d68e5567068cf341767347f416546c2d96529033c64c2a1836440fcf661dcdb65616ad6cd601e48095f32b75e5e948cb55e56e1565e2b7e095dce554d5c4358d95b9ef24d5b478ae55a555809582b078f5826421258155f8e57e336d557e2781e5719467856f90c6b56ccb4fe547c4b6f546878095467a6c8
  | 7, 3 => 0xa904a889a8270bc2a76663cca67e7151a6407c03a48f84a6a292d48aa21ca4bba1bc92ada196db97a1958652a02e17639f475e479ec973069e7b792b9e144f3c9e049d699d4afa529d20215c9cf12cd89cef1a329c0899409bfd17b49baadcc79b89bde99a47addd99ffdb2c99f2e1fe99e1e87c98d6bffe98620f5397cba56e96f7d6d196c7b56e95ba35b495aa51e39564aadd93dd575c93bdb5d993b1d1539374892c92e7664f916e546f916a7771915cd8779141f5f090cb0ee8906a98bf90096c868ef976338e9b850a8cfc79258cdcff488c8569708c26b56e8be7ff488b32a04a8a016f8989b29a0b889565868863088287e10ff68759c82787271ee1
  | 7, 4 => 0xce4f93c6ce14dabfcd81564cccad6bd0cc662034c974ce88c872f5e8c795ad98c5ea55e1c4e163c0c492eaf1c4699104c4193c32c3c15dcbc28d1a22c1f7004fc1a4b069c0400244c009f809bf363ca3bf3326aabed1e104bea2891abe66fc16bdd4d419bd4a6355bcda4e93bc7c23c6bb9ba8cabb1071bdba4a680db9475bf0b904bdddb8c779fdb8c2340bb835f519b7989143b6e1c6c4b6d6810ab6ae9b28b631ee78b4ce3527b48fc164b41dda91b4047721b3a0afafb38cb732b29a675cb2517993b13225f5b0c2758fb0278771b0128facafb2c151af9bf0daaf93ea70af3f809fae3e3fdfab6e3632aaf9db27aaca5296aa8edb3ca962e3a7a91889b5
  | 7, 5 => 0xf2da33f1f2cf5b43f1e3a5def19c03f3f0da5903eff19a92efc58a0aef945754ef7eeb65ef119fd7eeafdf8deea04230ee9efd09ee8379feede17b04ed2bffb1ecbf56b1ea4e3e79e9f601d5e9c6e66ce99a8effe7d99207e718df22e5418878e531d6a5e5228cf2e4f63585e36f554fe2d339aae2c25726e276f2b0e171decde0d1f76be0c13591e0006a45dfef87c1dee29ef9dec720cedeb473fbdc91e419dc1cdc17db31660adaa5b390da7712e5da3f45f2d9f6033ed88a11b3d7c1ea25d7784025d736a5c2d70f1a9dd6b4cd4bd6177c6fd5f364add54d5e5cd4204ce7d4191629d3f3557dd2f8d1add1f4c782d1229a47d10a79aed0c273b1ce870163
  | 7, 6 => 0xff632e55ff35a748feb5ff2afdfd34e7fd89ce1bfd6d7d12fd38dddbfd34185efc0dce55fafa2682fab9f06efa9491ecf9b78f6ff8a8b3abf89ee378f7e3568cf7d27408f770e0b9f70aa0f4f6e4c00af67be79df6065acbf55f493df490117bf438b0cef34d38eef2fbb2b0
  | 8, 0 => 0xfd6d7d12f438b0ceef9457548159b529616ad6cd4a8681082957f7c720b8053b12ad2285
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa240101800c002880c0068814406000180a20300000000018008402881c004800c40e00324c820300000010818001221081c0062814406000000000800180031018008002880c004000c406001440a207001a2421038000203880c0009190406001400e207001a0031018010121081caa4801c6060000000006000000000080000000008000000000a000000000400182401018000012441400681004060000000000
  | 1 => 0x200649018010420481c000101440e000280e20300192031018005130080c004001c406003404120700190401018008403881c0062014406000080620300004031038001102880c000300440e000180e2030002007103800c500880c004290840600400852030010a42103800c020080c006080c406003208420700102401018004003880c0042900406003200620300192641038001220080c004200440e00304c0203
  | 2 => 0x20807103800c503880c006280c406000008110100020071018010031480c0062900406003200a20300188011018010432481c000001420e000280e2070000c051038010532080c0020880406001048420700210629038000603881c002090040600314842070018a621018000202880c000918a40600314c4207001a2011018009000880c000101c40e002400e203001a0409038000000001c00680824060034480203
  | 3 => 0x10a01101800c900880c0068004406003440a207000a0051018005102880c0048804406003040e20300082051018008502880c0064814407401440e303001a005101800c102880c002801440e003048420700192071018005000880c00621004060030402203001a0429018001230080c0068880406001400e20300190011018010831480c000010020600204842070000007081800c920080c00000142060030002203
  | 4 => 0x600818000001841c000019020e002100620700000030818000030440c000018820e000008110300000428818000001041c000018a20e00000c110700000640818000032441c004081440e00000021070000007083800c921081c004280c406001040620300000420838009003881c0068908406001440220300000428828008503880c002081c40600414c82070010807101800d020480c00080144060010402203
  | 5 => 0x18a05103800c903881c006480c40e003400a2070010a05103800d101881c006480440e00000c01070010207101800d021081c000010020e000440e20700192051038008100880c004081c40e003000e2030010203103800c501881c000018a206000008510700022071018008102880c0000080206002440e20300000408838000032440c0000188206003108420700000208838000021040c0000082206003200e203
  | 6 => 0x6401c40e00340062070018207103800c801881c006201c40e000440a2070018a20903800c800881c006080c40e00244062070018803103800c400881c000918a40e003200a20700182051038008000880c006201440e001440e20300082071038008101880c006281c40e0010406207000a2071038009103881c004281c40e003140220700022031038008501881c002081440e0021402207
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6010a0609020401060001050601010609060408070601000405040300020100
  | 4, 1 => 0x60b01
  | 5, 0 => 0x1f10001e04050e1d1c041b1a1918080017001615141312110706100f0e0d040c
  | 5, 1 => 0x2c2b2a12051b29280027261c0704252416002304120003221a20210300000620
  | 5, 2 => 0x36162c212c013518213404331918061c1b1b2b323130100e002f241d2e1b2d04
  | 5, 3 => 0x21444342033d0341403f05143e01123d373c3b3900043a083905383607053708
  | 5, 4 => 0x720051920291007120446001b3836072107451202003f2b2c091b06190e1d45
  | 5, 5 => 0x46144d1442394c4b4a1b34001b254204041b1849481b1b1e0d2e1147251c2106
  | 5, 6 => 0x351b392753521b1d1439421e511118503c3934063632253f140632004f05004e
  | 5, 7 => 0x3c0622060030361b05253f040058545739200012000054051a39565519541e32
  | 5, 8 => 0x542536272200214406071400395b14302b594442000e325a105936001b22040c
  | 5, 9 => 0x32430d00485f01221b0801185e1816002505011b5d182d065c56462121001605
  | 5, 10 => 0x2200632b22546200281b06391361130000222c39450806052b3c006011071216
  | 5, 11 => 0x50459064a3960243000571900006610003964005800606505004920641b2b25
  | 5, 12 => 0x6a6711691b18270e050968001c3636185b0f3f5b11060042675a12303911060f
  | 5, 13 => 0x5103c08326d16060301274e184a446c5864401c3218006b1d11000407102b27
  | 5, 14 => 0xb644612396f22053000390510000e00066e00360f4600072c2012003f441e04
  | 5, 15 => 0x22726727120500712106070a1a00016607704e012756072c1b33340700051f2c
  | 5, 16 => 0x2805220030000842324a6b190008000446616a2701476a002a073e1515530006
  | 5, 17 => 0x7612672a001d6d461b0075422074340738582a00370851251b002a0636730025
  | 5, 18 => 0x195f201a210113002d392505193900474e410e37325825541737773c001a0001
  | 5, 19 => 0x5400220000301d003600221b127504110014191a107636273f05420a1d000410
  | 5, 20 => 0x2c130063423f47273f4778060147674b4a003f5b6b000505221007111b25111b
  | 5, 21 => 0x3f7a0108052d11072c00201a3f243d07445104672e1e072e426b004b255f791b
  | 5, 22 => 0x3c36670041417e3752003f1d603707321d636b011b477d200064367c113a7b39
  | 5, 23 => 0x38003c051e062353303f00005e4e46258020050e085608781d7f42372c531a7e
  | 5, 24 => 0x114e6f1b646f114a32372500322311077f82140581520718070e001400000706
  | 5, 25 => 0x19603d4f04000837142c0208130006110118851e3c07841e07321b83392c0740
  | 5, 26 => 0x7200507130056041d1464448654643262222537435800233200330012740841
  | 5, 27 => 0x53e0e59221b7264005b00484c0037051d125400490033275a3c412c3d3c07
  | 5, 28 => 0x1040764271a6682822153224b4a053b88005b8707401b375900062500065940
  | 5, 29 => 0x700390500252b772c1a103c620737426210003f37128a1c89514a635d5d3f21
  | 5, 30 => 0x8c1a002500211d4e00653b1a10543c242b8b60001b1c42193c05454436554d07
  | 5, 31 => 0x363f07040e243736460518044e0107670804160d1964373c1231463e25050427
  | 5, 32 => 0x1a2a06420100052a056c20361010111b00073d4607143f07124a231532068d
  | 5, 33 => 0x88b240a82050005000539050405043f1b054646083f05456b3762428e462105
  | 5, 34 => 0x47041b0078423a3705183c8004560519360e6529391a213c43200539441b2734
  | 5, 35 => 0x71b8e12480634001b1a1a1b440e39121b0527200427
  | 6, 0 => 0x1b055938001b1b92910061051b901706000522564255041b00118f728f420507
  | 6, 1 => 0x480614174a076599659888005b4a30970816421817000c169340119616959493
  | 6, 2 => 0x1b9e63553f991b9a059f8f043e0505270065429e23669905009d9c06639b429a
  | 6, 3 => 0x65a51b1ba4173294a305a2421b658ba19f148f008b0465a1551b4a630042a093
  | 6, 4 => 0x421b9590a69e42a600175500009f201004058f62931b8fa2175b3763618b1b06
  | 6, 5 => 0x44a1705a9990492a893a1009f071ba71b97701400651b1b9b009d4d63051b04
  | 6, 6 => 0xaaa6070006a500001b65006561429e00633ca305001700420795068f0621
  | 6, 7 => 0x99a37c25a78f00056514ab1700636100610000550561a1059342a96142650665
  | 6, 8 => 0x7004205046346ad658f0710ad069e04939261ac97009e420006051b1b633c07
  | 6, 9 => 0x7048fa7429842158b9d1b4204ae2b1b9d28551c009c639d061b9e05173d9b46
  | 6, 10 => 0x8b9d329e934210119ea56c009a0717901b8b063c630700004638009f903f9e00
  | 6, 11 => 0x717651b9b5561a653423600aca623000008551b004a44076565550848481baf
  | 6, 12 => 0x619e9fb01b9f3d1b8b619f08468b414205a605043fa20000429355a500374200
  | 6, 13 => 0x200705939e9b93651700070455ad9e009b8b0506368ba68f06ac63040008000a
  | 6, 14 => 0xa39d6300a706068b00659e0055610f981b006506a6009417651b420090550061
  | 6, 15 => 0x1400a69a0519651b121b93b1998f11610617006107931b658fa69f00789e3a
  | 6, 16 => 0x61070e8b9342549b075595420e96631b420663071b53930007613cad171e0717
  | 6, 17 => 0x99058f93b39b9b05a55c1700009e171b4261000642b212308b0595078b921704
  | 6, 18 => 0xd2b071b17b42b9e8b00000017651b4204141f148b078b9f0e6593ad9b071b00
  | 6, 19 => 0x41b0042618b3d8f56081b653393b5655b1942170042638b06a39f9fad4a0461
  | 6, 20 => 0x6000007000005a204651d8b2e07b69e00a50000060005ad4212651b99179a07
  | 6, 21 => 0x63009b000493984299050400a99b4200480e543200ad9b9a07ad6b929a0090
  | 6, 22 => 0x9d066307071463559b2c048f616300998b006365550606a904003eb7071b008f
  | 6, 23 => 0x8b8b6361058b8b9e6143659861009894651b656361531717659e060793000500
  | 6, 24 => 0x4563639f5390840017b8071b0606081b3b0506553355639d2c2419073c990055
  | 6, 25 => 0x51442071b938b9e03929214651b6506426164008b551b650805933c93048b
  | 6, 26 => 0x659d462c55141a426195469b55050800421208ba1b6542631d06171064b99f1b
  | 6, 27 => 0x4e009e9007bb05421b27659b9808611b000017a6008b10604297429b1b079b9b
  | 6, 28 => 0x1b001b1b1b8b474f630663108f5565059dad0506428b0504175463bc610543
  | 6, 29 => 0x1700630006424a001b04646500a163001b0042bd044205008b45ac0700064965
  | 6, 30 => 0x800009f1b326393250505611b04971b05008f006505001b1b9b008b569f001b
  | 6, 31 => 0x650000074a053965008b1b0000050455484c421b050c65081aa1170405178fa6
  | 6, 32 => 0x17178b65a9074205004e619f61051e902733173e32636165ad659325b019231b
  | 6, 33 => 0x78f0661041705078b420400001b3d0539639520120524006306059f1b65908f
  | 6, 34 => 0x4200220742bf17902100633ead05063c17ac5532141200be078b009f9f65009e
  | 6, 35 => 0x4463900e041c00321b055907c0009e8f0007631b063217a70e6125429b1b049f
  | 6, 36 => 0x420553079a6108001c8b9a0504ad9722070808ac390790bf078f9e8b00950406
  | 6, 37 => 0x5051b739a421b9e046593c106a64214559f000004611ba204460700978b0455
  | 6, 38 => 0x865c20092429317a0618f8f058b9710630700421a6505009e8b6561a6088f
  | 6, 39 => 0x54421b008b820000a2651b0463a19e141b650542ad909e22631421078a9b0600
  | 6, 40 => 0x8b421b329393610500951c8b65051b2c8fa66565064e81658ba6008f00000042
  | 6, 41 => 0x6565652a0607206310a9551b1b9b00008b9517945455c39f0006636514056500
  | 6, 42 => 0x9f65171b009f00ad928f9e36078b650793616107ad429e6500001bc405976155
  | 6, 43 => 0x8f65050006c405421b00050007c500426317423d909f6160071707559b8ba98f
  | 6, 44 => 0x50707176590049b059f7d42339e951200978f198f009598000000c78e8bc6
  | 6, 45 => 0x296165009a97169b9a930893040765550000188b0e429b9e049ea10005008b42
  | 6, 46 => 0x88b1c1b17a29a34556153a1051b0865631b0508a1080507071810178b659f00
  | 6, 47 => 0x614500181b1755059f3408559f6500041b008f6142346136ae04421b9a07569a
  | 6, 48 => 0x65a79506078b42145543081b0497176300050063061b9e25650405ac08001b0e
  | 6, 49 => 0x2b391b0708a5171b949f00421b32612505a1555505000793a19f8b0800051bc8
  | 6, 50 => 0xa66539a538a96405171b00ac6365120f90429dac078b459007a1a265ac050705
  | 6, 51 => 0x8b14399f17c904051800ada7559f429b61005616ad8b00428f04559b059f0520
  | 6, 52 => 0x65550508613f3065081a5408b50405b88f1b042c07003c001b05074e9f8b639e
  | 6, 53 => 0xca9ead058b00014e149b8b639f650006309b17051b6142052293c9068b07342c
  | 6, 54 => 0x1b2b004a9f17ac4227006542049b980807cb986514636393061b101b228b388f
  | 6, 55 => 0x56390a565421b07331755cc054217158b059b199e420c8b008b059e06639a61
  | 6, 56 => 0x5920465ad5361051b389e00088f1b9a619e2707009fa7084442a11b711ca69d
  | 6, 57 => 0x1b93614217a36507ad8b30a19e00051b0565612290939a146500429f1b009007
  | 6, 58 => 0xce6505055842659a00058fa7008b04cd16071b8f8b428f1b9a619d061b63239f
  | 6, 59 => 0x79e9ba60665ad173c65631b08071b178b4365932a3ea16505901b1b8f75273d
  | 6, 60 => 0x65651b0000008b9eba218b459332146300082507059f8f63cf659d0042060177
  | 6, 61 => 0x42394207148b058b0706056a0700981b14930038050500042500059e64476417
  | 6, 62 => 0x8f761717986161000093534207050765001461059407616100a306ce42431b55
  | 6, 63 => 0x4e900565051108141b140e654c64049e1b6342141b111a008f1a23060719429e
  | 6, 64 => 0x508428f0500330750220000d08b638b65058b1b8b04071b1798a392139f8f05
  | 6, 65 => 0x6307141b00558f97552b65470042420705073f18d1998f00051b655555004200
  | 6, 66 => 0x348b05059f79659b1b2e04398b651b4292d2059b9817051c654204ad05426165
  | 6, 67 => 0x9e580793050400109b00428b8f5417638f610554a907200705429336009a3f61
  | 6, 68 => 0x63061b978b056305063600209305040455a695936394076304979b8b7a118b65
  | 6, 69 => 0x9e3f43046505d300126593060061931b06178b1d6500171065009f5507055542
  | 6, 70 => 0x4200009f1b0742d4215542219f659817988b059b7e14012b0507056567618b00
  | 6, 71 => 0x304242004220425e619361069bd542a6079a0048808f140406059b0007071407
  | 6, 72 => 0x4e90908b005500003004000007d700650000001405d69b270097ad5e05140516
  | 6, 73 => 0xcc42080507657f05461705040508149308005205180465ba178b17009306279b
  | 6, 74 => 0x17428b00d9998b05cc041b9f9308656308619f078b32050763add88b979f0508
  | 6, 75 => 0x6db9e04ad951885a68b00ac65619f321bad07da8b1b659b450714086f0855a2
  | 6, 76 => 0x8b6504071a348b42000765141b14009b65569a071bdca6a7061ba19b9b009d
  | 6, 77 => 0x9b55394800950055008b5517066305050063066307550f4293a61004328b
  | 6, 78 => 0x8141a9393551b61148b673e8f000697651706362c633605614e86328b2365
  | 6, 79 => 0x906105ddad9e009e049b1b13059e001b1ba61b1b9f3442a91b079e5a99006307
  | 6, 80 => 0x6105179f9f008b00930600001b42069d
  | 7, 0 => 0x4297a71b1b979e428f42991b04089b98958f940606001b6507421b65421b9842
  | 7, 1 => 0x465001b1b4242074242421b42ac1b9a1b429e421b42428fa7556595949f901b
  | 7, 2 => 0x1b1b8b42049342941b9f079b981b001b92a3931b089eac1b8b938f991b421b55
  | 7, 3 => 0x14a34204079da100998b8b1b1b041b1b1b08a142554205a31ba11b93429a1b06
  | 7, 4 => 0x42421b61934200a61b4242a6429d8b8b1b421b001b9b9800141b069594424214
  | 7, 5 => 0x41b07611b9242421b1b00421b9aa1050007059594611b4242071b1baca69961
  | 7, 6 => 0xa1056305421bada30061071b4292179d42ac00421b631755176161429363421b
  | 7, 7 => 0x9f55ad05619061a71bad17639d1b1b421b08a1171b1b179363061755a600ad00
  | 7, 8 => 0x8f1b971b050642425505089742a31b90a61442a71b00421b9e001b8f17986308
  | 7, 9 => 0x1b9ead8f65651b0017421b056361429763659e9d1b618f421b9e1b1b65a6041b
  | 7, 10 => 0x1b9f610000428b429f0655ad651b426304429e17420563051b421b9242651b42
  | 7, 11 => 0x651b9295a71b9f1b8bacad1b080697428b1b9f9a1b9e17421b9a1b4263074242
  | 7, 12 => 0x1b99429e8b1b9b98429b1b558f001b17009500556342658f1b909a
  | 8, 0 => 0x1b1b1b42421b1b4242
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 2 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 4 => checkCutEntry dom_50 roots_50 4 s ws hint
  | 5 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 6 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 7 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 8 => checkCutEntry dom_52 roots_52 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 61 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 61 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 670 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 656 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 670 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split z5_288 (range_split z5_304 z5_320))))) (range_split (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 (range_split z5_384 z5_400))) (range_split (range_split z5_416 z5_432) (range_split z5_448 (range_split z5_464 z5_480)))) (range_split (range_split (range_split z5_496 z5_512) (range_split z5_528 (range_split z5_544 z5_560))) (range_split (range_split z5_576 (range_split z5_592 z5_608)) (range_split z5_624 (range_split z5_640 z5_656))))))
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
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1303 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 1296 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1303 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640)))))) (range_split (range_split (range_split (range_split (range_split z6_656 z6_672) (range_split z6_688 (range_split z6_704 z6_720))) (range_split (range_split z6_736 z6_752) (range_split z6_768 (range_split z6_784 z6_800)))) (range_split (range_split (range_split z6_816 z6_832) (range_split z6_848 (range_split z6_864 z6_880))) (range_split (range_split z6_896 z6_912) (range_split z6_928 (range_split z6_944 z6_960))))) (range_split (range_split (range_split (range_split z6_976 z6_992) (range_split z6_1008 (range_split z6_1024 z6_1040))) (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120)))) (range_split (range_split (range_split z6_1136 z6_1152) (range_split z6_1168 (range_split z6_1184 z6_1200))) (range_split (range_split z6_1216 (range_split z6_1232 z6_1248)) (range_split z6_1264 (range_split z6_1280 z6_1296)))))))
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
private theorem z7_384 : ∀ i, 384 ≤ i → i < 386 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 384 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 386 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 10 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 10 := S_62.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 20, 21)] (by decide +kernel) (by decide +kernel) low_62

def target (x : Fin 6 → Bool) : Bool := (18216159992427315251 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [9]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [8, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_130383__k11_aux

theorem PEqualNP.Outside.V_meta_130383__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216159992427315251 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216159992427315251 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130383__k11_aux.upper, PEqualNP.Outside.V_meta_130383__k11_aux.lower⟩
