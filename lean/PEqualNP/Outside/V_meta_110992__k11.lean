import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110992__k11_aux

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
def goal_120 : Nat := 0xffffff0000000000ff00000000000000ffffff0000000000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xe0e0c0c0e0e0c0c08000000080000000e0e0c0c0e0e0c0c08000000080000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffff00a0a00000ff00000000000000ffffff00a0a00000ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffc0c0c0c0c0ff00000000000000ffffffc0c0c0c0c0ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffc0e0e0c0c0ff00000080000000ffffffc0e0e0c0c0ff00000080000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 56), (40, 56), (40, 104), (48, 56), (48, 112), (72, 104), (80, 112), (88, 120), (96, 104), (96, 112)]
def r1sG : List Nat := [24, 40, 40, 48, 48, 72, 80, 88, 96, 96]
def r2sG : List Nat := [56, 56, 104, 56, 112, 104, 112, 120, 104, 112]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [52949974804536]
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
  | 0, 0 => 0xc78d929fe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffedb6bff4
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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

namespace S_95
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (14, 78), (15, 31), (15, 79), (21, 85), (22, 86), (23, 31), (23, 87), (27, 31), (29, 31), (29, 93), (30, 31), (30, 94), (66, 70), (67, 71), (68, 70), (69, 71), (69, 85), (74, 78), (75, 79), (76, 78), (77, 79), (77, 93), (81, 85), (82, 86), (83, 87), (84, 85), (84, 86), (89, 93), (90, 94), (91, 95), (92, 93), (92, 94)]
def r1sG : List Nat := [6, 7, 14, 15, 15, 21, 22, 23, 23, 27, 29, 29, 30, 30, 66, 67, 68, 69, 69, 74, 75, 76, 77, 77, 81, 82, 83, 84, 84, 89, 90, 91, 92, 92]
def r2sG : List Nat := [70, 71, 78, 31, 79, 85, 86, 31, 87, 31, 31, 93, 31, 94, 70, 71, 70, 71, 85, 78, 79, 78, 79, 93, 85, 86, 87, 85, 86, 93, 94, 95, 93, 94]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [84727308440902, 84761433294421]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x2f1837e6
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000aaaaaaaa00000000aaaaaaaaff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaa000000000000aaaa0000ffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x346a86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff003fe02975a3eebe0f83e1cc639cf7fcc618f3df294003e83ffffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff843fe86b75a7eebe0f83e9cffffffffed67bf7df6b6107ea3ffffe977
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(21, 85), (24, 56), (25, 57), (28, 60), (29, 61), (29, 93), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (69, 85), (72, 104), (73, 105), (76, 108), (77, 93), (77, 109), (80, 112), (81, 85), (81, 113), (84, 85), (84, 116), (88, 120), (89, 93), (89, 121), (92, 93), (92, 124), (96, 104), (96, 112), (97, 105), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117)]
def r1sG : List Nat := [21, 24, 25, 28, 29, 29, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 52, 52, 53, 53, 69, 72, 73, 76, 77, 77, 80, 81, 81, 84, 84, 88, 89, 89, 92, 92, 96, 96, 97, 97, 100, 100, 101, 101]
def r2sG : List Nat := [85, 56, 57, 60, 61, 93, 56, 104, 57, 105, 60, 108, 61, 109, 56, 112, 57, 113, 60, 116, 61, 117, 85, 104, 105, 108, 93, 109, 112, 85, 113, 85, 116, 120, 93, 121, 93, 124, 104, 112, 105, 113, 108, 116, 109, 117]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [58469091665976, 45463527839032, 111244844480616, 98084660263024, 111279069476976, 48774947362104]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 7
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6dbcbe80
  | 4, 0 => 0x54726aff504fb834
  | 5, 0 => 0xe6ae51ffe5e29e118b2b1f366a98d7344812b41b27e37cc40c7c94ab
  | 6, 0 => 0xeeaae7c2ce189fc0ab927ca78b634550606071c44962669d27f2bb88
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc80808080cccccccc808080833333333000000003333333300000000cccc0000cccc0000cccc0000cccc00033003300330033003300330033003300cccccccc8080808000000000000000033330000202000003333000020200000cc00cc0000000000cc00cc00000000033333333333333330000000000000000
  | 0, 1 => 0xccccccccc0c0c0c0ccccccccc0c0c0c3333000033330000000000000000000000000000cccccccc00000000cccccccc0000000000000003333333333333333808080808080808080808080808080800330033003300330033003300330033cccc0000c0c00000cccc0000c0c000022222222222222222222222222222222
  | 0, 2 => 0x30303030303030303030303030303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x394204314834
  | 5, 0, 0 => 0x73148053148b0398062856050148b68140c3148b5018ab501406491005
  | 6, 0, 0 => 0x314304018052410d030186292086018b04280c0018a45814c5241007381e6291006
  | 7, 0, 0 => 0xc5241006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 34
  | 6 => 39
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
  | 0, 0 => 0xff0031ffffc7fc0003fffc000ffc0ff00fc03e0f803ffeff0031000000000003fc03100000000ff03fffffc00000
  | 0, 1 => 0xffc639ffffe403ff000000000ffff0000fc000003fffffc00031c0c0c7fc1f07fc00100c600ff00e730c6d733335
  | 0, 2 => 0x3c318e7c3c39
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffffeb5bbfffdeaaffd1ff55fd57e0f957ffeffffffaaaa86abff47fd57f55a82e55ff7bfffffeaaaa1
  | 0, 1 => 0xfffffffffffeabff46a80210052910000840000015555ec052b1c0c0c6a81f06a8001aaffd1ff55ff31ced733335
  | 0, 2 => 0x3c35ae7c3c39
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x564c64572cb8253b1c106d60
  | 6, 0 => 0xc3e03a5051458ca53d85d3a8328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
def pairsG : List (Nat × Nat) := [(6, 70), (14, 78), (22, 86), (24, 56), (26, 58), (28, 60), (30, 62), (30, 94), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 70), (68, 70), (72, 104), (74, 78), (74, 106), (76, 78), (76, 108), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116), (88, 120), (90, 94), (90, 122), (92, 94), (92, 124), (96, 104), (96, 112), (98, 102), (98, 106), (98, 114), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [6, 14, 22, 24, 26, 28, 30, 30, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 52, 52, 54, 54, 66, 68, 72, 74, 74, 76, 76, 80, 82, 82, 84, 84, 88, 90, 90, 92, 92, 96, 96, 98, 98, 98, 100, 100, 100]
def r2sG : List Nat := [70, 78, 86, 56, 58, 60, 62, 94, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 112, 58, 114, 60, 116, 62, 118, 70, 70, 104, 78, 106, 78, 108, 112, 86, 114, 86, 116, 120, 94, 122, 94, 124, 104, 112, 102, 106, 114, 102, 108, 116]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [55157621549112, 99188482652272, 107950618589288, 107984844109936, 99154122913896, 57365234870840]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd7a2756b
  | 5, 0 => 0xff280f89d0616469c7edc8d2767e31125041d3cd
  | 6, 0 => 0xef1d8f749c410ec277c76deb4900c2cb408d2734
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa0000015554000155540001555400015556828282828282828282828282828282844444444444444444444444444444444aaaa000000000000aaaa00000000000154015400000000015401540000000002020202020202020202020202020202055555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaa00000000aaaaaaaa00000000000000015555555555555556aaa80002aaa80002aaa80002aaa800055555555000000005555555500000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x971b05a89715837105871605325405
  | 6, 0, 0 => 0x875460608971059754b06a8975468375406
  | 7, 0, 0 => 0x8975406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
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
  | 0, 0 => 0xf83e007fbebfc00fe01ff03e0c631787879c70c6339999d70000007f8000000000001fe00000000606071ffffffe000000
  | 0, 1 => 0xffff80003fc000001ffffff00ffc07f803f3fc0001ffff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x49f83e2affbe9b400fe015503e4d6b5f87879cf1ce779999d792ad407faa9e126a0a8abfe78245295e06071fffffff555587
  | 0, 1 => 0x5295800021c000000aaaa7892ffc07faabf3feb5a9ffff78
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 5 => 2
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbe8307af7275d904
  | 6, 0 => 0xc9dcc0d147cb6308297cd64f14e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (14, 78), (15, 31), (15, 79), (21, 85), (22, 86), (23, 31), (23, 87), (24, 56), (25, 57), (26, 58), (27, 31), (27, 59), (28, 60), (29, 31), (29, 61), (29, 93), (30, 31), (30, 62), (30, 94), (38, 102), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (66, 70), (67, 71), (68, 70), (69, 71), (69, 85), (72, 104), (73, 105), (74, 78), (74, 106), (75, 79), (75, 107), (76, 78), (76, 108), (77, 79), (77, 93), (77, 109), (80, 112), (81, 85), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 85), (84, 86), (84, 116), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (92, 93), (92, 94), (92, 124), (96, 104), (96, 112), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117)]
def r1sG : List Nat := [6, 7, 14, 15, 15, 21, 22, 23, 23, 24, 25, 26, 27, 27, 28, 29, 29, 29, 30, 30, 30, 38, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 66, 67, 68, 69, 69, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 77, 80, 81, 81, 82, 82, 83, 83, 84, 84, 84, 88, 89, 89, 90, 90, 91, 91, 92, 92, 92, 96, 96, 97, 97, 98, 98, 98, 99, 99, 99, 100, 100, 100, 101, 101, 101]
def r2sG : List Nat := [70, 71, 78, 31, 79, 85, 86, 31, 87, 56, 57, 58, 31, 59, 60, 31, 61, 93, 31, 62, 94, 102, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 70, 71, 70, 71, 85, 104, 105, 78, 106, 79, 107, 78, 108, 79, 93, 109, 112, 85, 113, 86, 114, 87, 115, 85, 86, 116, 120, 93, 121, 94, 122, 95, 123, 93, 94, 124, 104, 112, 105, 113, 102, 106, 114, 103, 107, 115, 102, 108, 116, 103, 109, 117]
def mpG : Nat := 0x7ffffffffffffffffffffffffff
def pool6G : List Nat := [33111452046623, 109054444714088, 49603875268664, 100293449106975, 111287390248774, 100257929508968, 109088667482224, 59572864772408, 109243790616688, 109054441961576, 47671140963640, 109088669710448, 58469058243128, 100257913714792]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 11
  | 6 => 243
  | 7 => 1076
  | 8 => 719
  | 9 => 48
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7620988b
  | 5, 0 => 0xe3abcc30db56d7f7cde631167a4f46ea72370d616fc638aa5488c173544e6e06472ccf7c1063aae60aad0790
  | 6, 0 => 0x439b76ed417d606e406d86043f62d82b3f1055763d98843d3d02e7f43c109a193b65de983b24c83039e5ff1838acef7737e92c8d3701c371361139cf34865d0c3416897e33f2aaa732a129182f89c1482e15cdc32df886382c1c2a962b5471202803cf4127ffb37b260f10692592670c2288d989227941a42182f9b22074b1c7206e0105204b9eb51e7746601a8db0361a564dfa198cc6e1189675a817f6bf5a17ec337017eb32c616bfea0e161fedd71470597012ea9438123a186111b2202f10a29b6b104e9c820edbb5ef0e5ae9000e4190c10cff772e0cf95e9b0ca4866e09e56bda080250c206ebef1605fcc658058a7bbd0453b61d0393412f01a1697f
  | 6, 1 => 0x7e150c2a7e14a6897dd947b47d2150c67be2d3da7ac0fd557a7f1f7f7a4f46ea794e095b7906935b78ab92f2789ab80a783f905478383b3576a5174876677100762d1d9375dc5cec74f671297480e06770255f626fe346fc6fbdd1c66f4dff616f173d306f04cbd46effccc66ee35fbe6c30d795690b7f096714447b66f285ec66a95b5063a85e796272a01b60cce5f6605dd7ca5f3556a65dcae3885db9e4a25d2c75f35bba091b5b3904c55b222ae95a17328f59790315591270ca552f47a4549349bd4f11b9d84e6e19e94de2c35f4c0dfd034a722e714a219f004a0393fe49fed958485985ad46db48c54634fd62455c8fcf449f0cbd449d3c80441ee503
  | 6, 2 => 0xcb715024cab14746c9d629afc9aef955c9439cb4c84ba81cc6807353c5981a8ac3bc498ec289b0abc22ba649c11ed75abe425b0fbd07ea8abb746f17baac0c41b98481efb96108cfb8149403b74d6607b5d96780b5708d74b39db57eb382834bb1bb3701b161aa75b12fcaf3b0f1d223af6db228aeb91515ab4cce7aaad9e5b4a62a523ca5ef579ba4df380ea4814d76a2bcef79a28a22e09f22d35f9c2df6779a36bbe999cd5d7a99923d1b98d9e5aa96e4b7e595144a9a9415bcee93da41a3927e76fc8ebbb25c8e8cc4648e7f736a8e0bffcd8cf978fa8cdb9e198c4661ae8c0acbba8adc82fb896030c88600ba3f8297b6ee7f54d1e87f298cbe7e324453
  | 6, 3 => 0xfe841c2cfe24a9defd68fbc1fd358784fb810a85fa207b27f77cee83f75b44eff6962f43f5d78a13f581f97cf3853c73efc4e0a3ef4e613eef22fb52edfaf3c4edcda615ebe5b142ea946691e9ee76b4e9ce8a4ce9153078e84a6a51e74f12ace739711ce704dad0e67dd60ce54ce02fe4524261e395de76e38ef0c4e131d703e0d09429e039520edf97470bdf4548b4dbb93e81db08bd34d981e4a8d95d6038d8a9f0f8d77b5641d5dd5e82d598d26ad12d4ba0d071a75bcfc1700ecf0844cece0305d0ccd90b91ccb4b489
  | 7, 0 => 0x1019c3b40fd4a5750f944e600edbb5ef0e9ae28d0e18e35e0e150fb00e02eb100d1898a10d05d0f30cd661dd0c7fd7a60c33e2950bda75390b802fe30af3e0050ac3c2f00a91bd830a5779500a35e04f0a15f3e709cbe13e0990f8f60935c21c08ff05a5089a90f10891d3ec085d631f0854b33407cf8fa407538b61072b8fbc06eb86ba06e6a5af0630f1ee061fa53005d95f5205b0d54a04e85f4804c8ed3704c274a2047e33be0472b37b045ad5920453a7160402e1160402218f03b4ae7b037b898703747a5c03652a72034829b803037fac02f1115b02ebaa3b02d6b59702b5072002af43b6024a68570218019b0217f6ea01db3ac101c0a2e701844485
  | 7, 1 => 0x2141864720eef90520d44a1520cc784520bfad6f2086e9f02062cbb9205b4efb2014f6c62003596b1f5186ed1ebb6f221e294cbd1e22fe391e15127d1e01f7391d3c2d0e1caf01861c1b4f211bf5e1041be5404a1b8667f21b72578c1b0c98891abab8251ab409c31a8af6b41a609bfb19f69888195744361939f47c19011df9187aa23a1874ded0184b5e311800426c17c4581e175e0d31174d9cd0166030cc163e723d163044fe15e7beba15c96317158ea45c157447001519bf4e14918ffc146ac20b13db80c413ce85ae13cca60e137d159a130fd46b127d75521217d09b120d0f3e11d6327b112d10cb111164b51101aadf10911804107ee145106aac06
  | 7, 2 => 0x30ea050630c187483096061d30833300305d900f3020404e2fa77c282fa1bc442f4f3ae72f3605002f30353c2f1cdf502eeb9d9e2ea2529b2e7d5f9a2e2d98992dcef4e22d8fa4172d46e0c92cd3970b2cc663a72c46766c2c0bc31d2bc41b672b895bc02b57f9062ae907422a7dbc5d2a5c92ff2a5563c92a23f4e029e3487529c92c4f29019fa529018c1128e7344628ca9ea328c747de28c575b72891e9e22839bed82831dca627db75e5278b7ca52780a9cb274327e3267a268c265d76572604df582604191425b8ea7e245a8f772457c97323daaaca239e17062378220f236c03ce233d998e2334551f231151c22304fb0d224572c021f97daf21833ea1
  | 7, 3 => 0x417d606e41551bd7407c8821406ff8b6406732c94055f5ed402224163f8ec7693f66c3a93f0ca2f23f0028873ef440913ec585cf3ea6761b3e5784fc3e4b1ee13dff59f23df1af803d6d90453d57ec1e3d2edc593ca71c6e3c763adf3bf15eaf3b8dcaae3b24c8303af7f12a3aa542783a7525353a12801f39f0f12a39cae2fd39c9e253395d73d239319ee838dddf43386882fa386169bc37ffac0337ed4d17373f049536fcb22836ae23583675ac15363e06d336269e4a35e429ae3582d5673517220735001e8d34b1ebf234a6bbf334a3e2ec347c9b2f347ab70e33d1b98d33a2557d338ca333332c4b1d332632b233153461328181fc327dfa053164e7e8
  | 7, 4 => 0x51d60f3151bceae651920652517d032a516870d5512a4ed8502950cc50163bdf4ff47d504fdeef984fd735c54f9b58fd4f475a144e04f6154deb8f024deb255e4daf738d4d9eef3e4d9dd3c94d9065bf4d4045134d3320ad4cef0acb4cdeec904c04f3214c0247bc4bf847314bf834c04ba9c4c84b4d97c54af7ca634ac5b9a74abd17144a80849f4a77870c4a256f294a1a568049f2511e49dd75b749c3ddf9485aadf048529733484b38dc48471d16483e998a472c79c2471a17ac46bbdc06467018b646168c2a4598f8e7455c8fcf44c5664a446036eb44390ab2436df6ca4361a93f434e2aa442d04324428bfec1426a4032425cbab8424d1e51422a4e42
  | 7, 5 => 0x6077c58e601628c45ffe7fcf5fe8db155f81e1d65f57bf115e8b0b645e7a70745e2af37d5e21f32a5e0501665dfd2e695dde03f45d4a518f5d448e255d378f395be9bf4c5b222ae95b0364165ae63bb05ac5f2ec5a87a3155a659f515a4afcc25a3f1ea55a25d20559c7dc1a59a76ea158fc3f3e58990b0c58712b4357efe95c57b3aed6578f333a576d74ab571647e457105f8756b5173b56650c99563011c755e8acb955e5f96d55d15a34556ef3b354ff352254f92f2554c5c3a154ac180854ab2a7e5463fdb5543192965406d71e53e2c52953d021ab53be1ef953b74a9a536a91e2535350b253028e6b52f73cc452e892b352ab434552a8546b522f72ed
  | 7, 6 => 0x6f0d31046ee14a5c6e9a90b96e93a4626e36c65d6e3170506e295eb96d9c3f856cf31dd56cf2dada6cf2899a6cae71b66bb242846b7f01cc6b12ba756af45aa56ac05b686a5d6d8d6a4db41f6a38353a69f72db06983ba136931d89668ba7f13685310e86810395f67f50e0767dfa940678db1c76782860067626fc1675cdf696747949567429e446715221566fc8cd366fb0f7b66c92d04665459e066028f3c65f834e665a3f96a657a267a6566451d655ca04e64e4a61b63f6989a63c74c196368653463420ca263321bf26309a56b62f2ad8e62e9a1cf62d1bbfe6252acaa6236c44d618ded466181971b614187b8610e0eaf60ec502060da198d60b4ef9f
  | 7, 7 => 0x7f0b25807ebd748f7ea358697e86ee8c7e836c017e738c597e1641fe7e0913087e01dd267e014e3d7d475ee27d2150c67d17b4527d13eaf27d0d2faf7cff4c067cd4ce537c45d2bd7c09507f7bf5e21c7be6b32d7b9f24317b6994847b57b2a27b32b7c17b22aca07a9af9cf7a12264779f31e1879bc33b47907e91678e6f50e78c7fc717897571878804a33776d562d7713c9a1770df73176f25705768628ac7684d7477671f94a75fe789e75ae762f758df98c7570a549754e146e74ffc07c744c28c0742bb30773ec8ea5737288607318b350730835df72395a88722530ed7199e6aa713c407e70f0696570abd6ca709007b3708c04e0703d20ac70255f62
  | 7, 8 => 0x8e0f87228dc931fe8d44168d8d39a9fd8d32f1478cd964bb8c31d0388bca30fa8ba7fbe18b8c1a448b2c5d868ac96ee18aa9e6148a7a5d728a36db3189f3052f89517772893d7c9f88dc4f8288db1f0e88d88a2d88cdd0f9884a06e7883da61f883a1e28880cee868805ca0187ef607b87c77d85875bae16874670d28739ef8786d2b7228698f62585c6760c8505c9388490abad848f9194847892e4845e76be84554d6184514fa8840328a08395fa1283779b3f83631c428334e44f8327345182f8a7a782cf094782afd579828287ca82649a2081f99a16817ed132816145a281141d2980e6c36080b06233807220477f9adebb7f98942f7f6643967f0d5c5f
  | 7, 9 => 0x9cb2a2349ca404429ca0039b9c9face29c83ed149c5450049c2df6779bab27c59b9919d19b7673659b4af1969a552cae9a383f6a9a36bbe99a1ae87b9a16eac299a96ef6999572f6995eda82991a769d98d13235989825539886f9ef985e99ff984822e4983e43a297be88cd97bb0c7997ad9c0c979656a29748622597047a5c96ec295d962dd884957fab2195738f3a94f202d494b35c5a93dbdd1893d1fa3b93c53f1393ab894c9329b46892cbdb9a924a311b9213dceb9210642891c1f68991ad297d919c815391945fd9913362cd911aad1d9110daea90faa97290e847ba90e37b6190c20f4b9079741d9035ec3a8f9568fc8f4736618f156fc48f0e14ce
  | 7, 10 => 0xaba17a17ab74cbc3ab392a54aa9420a4aa5056b2aa1d5a1ca9f54c86a9be5ca7a9979555a978411ba92d13a9a8b2df49a8984b13a7df69cca79f75eda792c213a7596435a6eefa16a6d67604a699e0a7a6572f44a5ecd2b1a5eb437ea5577d20a53a7ac2a52e01a8a5037e37a4d55030a4d3afe8a49346cba476667ba418a43da3f43a8ba3b43106a30fcab5a2d4b0bba2939eb3a1d88848a1d49452a1b458e3a1805d3ea17cfcbda17419bfa0801229a0761805a06a69f0a010f3e09ff356169fd7c7a49f80774c9f73db939f6208409f3780289f3403d49ef5815a9ef1b5419e176ecb9e0341399dbfc3e49dbc557a9db3b2ca9d68ba619d6834e89d199266
  | 7, 11 => 0xb87796e4b84bc6d0b846c6edb7b1508bb78e6097b777c4cfb73dbb3eb739b4d9b710088cb6a0808bb5e996d6b5b8f130b5a4d64fb57b861fb56e394bb55bb435b45d2689b40e8a33b4098ec8b3dd09e5b32dd002b30675b2b2e1e5f0b2df2d80b25f9167b2115aa0b20a6775b11cd10cb1108cb0b08b28f8b06b73f1b05e22f7affe681aafa095e0af91e392af7c2f46af586127af2ac814af24759caf1a1f3baecd5a69aec6dd05aea20834ae96cd4fae536968ae46bcf3ae41a896ae322b3fae25113badf88a58adc0bf04adbefb81ad977fb2ad4b575dad3a037dacc4bd5cacbe40f2ac9d4b7eac82173dac5bd2c7ac523555ac124d99abef5dd6aba21d90
  | 7, 12 => 0xc861f688c80901c9c7d6f5bac7560acdc6ac3bd8c5c6048cc59b4121c56d8e55c56630fac5464492c537b917c4a6e923c47e3942c427aa15c39a01c8c3246cf4c2d18c7bc2cd0c77c283dc0cc21e179cc1ef4465c1dcdf04c18604b2c1609695c0a6a639c047c27ec03c5ecdc0026716bffe1095bfaf6f4bbf83f7c1bf40bc43bf16cc31bea32e35be8be309bdb613c2bda6d551bd67066dbd2f0dafbd166e26bcdf0d27bcb8b0f6bcb49530bcaeb2babc93dd40bc53f60abc21c0afbc1a0e58bb907fecbb70eca8bb3418a8bace1b3bba7e2584ba4748c1ba0d184db9b0e6b0b99e9bd5b94cd0e8b9375b9fb908a40ab8d73c9cb8d0c4b4b8c36772b89a4bd5
  | 7, 13 => 0xd600ba5dd5b7f70fd56132d8d52267b9d4a2d4acd46a395dd42cda16d40d082cd3e51f19d3c5372bd3a750bdd39c51fed3984e2ad37baedcd30e7a80d2f4a8c9d2d081b0d2ba8ec5d2b1965ad275bea4d25c038fd202a09cd1b7c9a9d1b12bfdd1a91410d17678aed1561b06d14c61b5d130158dd10f5981d10db601d0f9b3c2d0ef2915d0a2f2ecd07a79c9d0298d22cf007eb0cefcf6b9ce9ae0cdce860bb7ce2a00c4cdd53e1bcda6858acd9d804ecd7830fccd3d5fe9cd2b7e07ccf1fc32ccb4b489cbc5e90bcbba9cc1cbaf31f0cb761153cb37e1d1cb26e944cb214f4fcb1f7bcccb03894ccac3a190ca8794b4ca6ad993c9bb3a42c945605bc8e03e5e
  | 7, 14 => 0xe485ba91e4524261e43dce63e403b329e3d7eb34e3c85480e2a5312be2443485e182e072e16874dae13de105e0f8803fe0b26669e0277a65dfda46e1df7e4a35df56673fdeea97d0dee69a17deb3bb0dde4894d4ddf1c139dd749ccbdd455094dd29083cdd17d239dcda2a33dc9f5b07dc8abbcedc71d6f2dc185a64dbbbd8b2dbb49797db8b9fa6db7056dcdb57c61adae8fa02daa84752da7d8061da706628da49790bda117184d9ec8cf9d9c529f5d969bdaed9521e35d92f797bd92b7bc2d90dbaecd8fdc39bd8c55910d8c49050d8ab8c6dd7f715ffd7b8170dd79fc674d74b9fccd739dc77d73642d7d72631afd6cf9d79d654ba97d61e9a62d600bbae
  | 7, 15 => 0xf2967310f2801299f26ec657f264f621f25056e8f2467e6df1c5a5a3f19ff405f1750b6bf0e6f45bf0b3f493f06eead0f05a6807f008d9a9efeb3a30efd70c9eeeefc172ee9f484bee936416ee6744aaee587d50edb5ee6dedb1d2a7edae57cdedab5e4fed8889f2ed853575ed828e9eed4a3ecaecb0f16ceca9b022ec953893ec84cd3dec4ed445ec1a5c24ec1a55b1ec0c0acfebc951a7ebc656c8eba62559ea7e72b0ea4dbb54ea34180eea2a57a9e9d2a346e9a35f3de95de944e8e2a852e8a59ddce8773174e83af8b5e7c77049e7889a4fe776ca17e776c717e73c13c8e69c1567e6594f7fe65905a8e5d3c32de5abbc3ae58bbf71e54c9494e52a800e
  | 7, 16 => 0xff8bcad1ff797c13fef68ba2fe0093cffd9c6aa0fd97ee0efd8d0b63fcb7da38fcb2b799fc792c06fc6db308fc5978d2fc09642efbcc198dfbc92630fba767a1fb9fd784fb5e3d05fb3c0fc5fb0291e7fa88a085fa6d2ca9fa4bd933f9ceb346f9c94e43f8d8aad7f8d54773f8b68fc1f88ae061f87c35dcf86e9ce7f8534844f84907b6f7fd7f57f7f01294f7aedcd5f78595cbf77d9447f77781f7f75ce064f6be1b59f5e03c05f4f61812f4dc82a0f48dc47df4694b06f40e2feef3f424f1f3d87f7ff3667ca4f30616abf2f19ae5
  | 8, 0 => 0x191da05119056fde18f6971718d249fc182316f117beeb92179e92531783eafc168f19c11634e8be15ecdf7b15c9f8f414e4c63814a557e0144d75e413e03d4013d5d67113b9b29913b0aa69136e7e0313172ba712afea6012859ef0127e0843120d0f3e12034bf411f2fca411d6327b11aa665d1134d98b10fb98ac10cf47f7105fae6e100673930fd78a7a0ebf39420ea43b7c0c5d09e50c51f0e90c3965cf0b0609310ab35a530a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d6072f7f9a072b44210630f1ee04da411703c5ab72039fa6b50335e21d030b9f2e02c61e3b029f3d0301dbcf080163536b009aa86a006724390028e6e600274461002734cd
  | 8, 1 => 0x30ba657c2eeb9d9e2ee480802ecb0af82e8161812e5e87332e1d54c32de250752d9c2f0a2d8fa4172d5db3a82d137bb42c54b4db2c07c3d52b7606152b6edaf12b61d0852b1fd4852adb030f2a92cbe42a7f57d22a4383fa2a23fcd82a134ad929cf964b299e18fb292cd5a028e43b1e28e371b928d33cda278bc2742770017726516308263c19f42629e4ba2603f20d25eb3ab625cf8ed225b8ea7e25050bbd24582c8423c8f7f1224ab559216a7a5e213adaef211ed87820d53b2f20d44a152073dbac20413c611f714bb31f598dcd1f233dd11d6cc1251d29cf891cf51ab41bfa5e071b7a5e6c1afe2ed51a8a871e1a69146e19cec22119adf713194af0fa
  | 8, 2 => 0x44a1f9124464ac9d4424224d431145a44273a13c4210a9cf41dca50e41bedf38416b83fa4157e95441579f7d4129e34b40bb7374403b100f3f6bf1183f565a033f3c68383ea9d6383e8e344a3e70b6583d421e443ceb48163c82caf53c5548163c47a3c83c1a0eb13bef7fd43b772aa23b6409d33b20111c3ac240543ab9038339def1f93958a0f3394fb8b4392c4c5d38b59803379bce5137839df33758d8c136c21e2336703f89360b263135d77e8e351f4ba5351f28e73517af4534a6bbf3348ca9593415ef49340a2dc333fa8a6f3380ffa73271372f32624d2e326090e2321af59831e4c1ee31caa44b316461b03158e5f73157935130f8a76830be6335
  | 8, 3 => 0x57273c375709eed656cab36256bc14ea5627727b55b0691a55802c59555817c9551bf51d54faa4b654b439e85464510053f686ff53af9a6d53ad0ab1536d36bc53580fea52f4ce4052d9dbb352c743405287781551e8ca4851b693ab5193eedc5148bef550f2b44d4fd860234fb656414f3dc68f4f23b3f54ef8d9b44ee79c974d8b8bdc4d4d1ae64d2c78994c976bcf4c5c6bea4c3413564beff0934b9d19a84b7de2204ad6c4c94a80849f4a46c8134a225d6049d14abc4982a83a48c49ed048812873485d335648262bfc47b4076a47aa8650479eb2bf4747e7a84729fcca462e36a1460f732745c7f056454ab35b453a4809451c491b451304ac44cc3312
  | 8, 4 => 0x6c21c35c6be59fe46bd100ab6ba28d866b6945db6aad1ab56a1f299669a020e9699823836990f250698745fb68cac957689a8b9367f995c067c38335679d2e7c66a83bea66a00faf6633c4bb661c891c65c297b665ac0cb865a9e55465a3f96a65a071736589e6d0657e3cb165386bc5648b31c76256236e6252acaa623d59bb61c4ca0961aab76f61437d3a60de9ed75fe8db155fdbcaf95ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5d2be6265d2960755d220a4f5cf92bd15ccd19515c99a7b05c83f2055c09abb45be9bf4c5b104e755abc8ed05ab1743c5aa50f235a659f515a3189ca595bcad8592756c658d9d41758afec95
  | 8, 5 => 0x8059a2527fc58d287f1aac2e7ee8f9c37e439ce07e29b6107e29734e7dbe67387cc8d37b7c6652a27c29ac4f7be7163e7be224367be06ce07b71e4607b6994847b4f81ea7b0410d47a915ed17a72d5957a4a86af79eed83c79eac4a479925e63796de2c7781bbe887761408c775fe21d770394487656ba3b7646b1b3763302ef7610422375ae762f75a33844756a51b37506df3b7433b9e77432ac4a73f2d57473effae773d6544573c806ee739aba4d7349f806731551ac712eded371246430709007b370253891701382ee6efb5b9c6ecdba586e9f6f316def1a866ddf9bf86ddf391b6dc9ac696d7021b16ce1db266ccba2d86c7230226c3fb0cc6c2af978
  | 8, 6 => 0x92586433924c0e4492251e76916cbbed913ca0a890f3b9b090e558af90bff9e990bb5efa906cc8fd9052b663904481bd9016997d8f7e85b78d8d8c8c8d3fc2168d217f1f8d1ef3018cf9d90f8cf5db518c2c63ac8bfe1f158bf9ac1f8bf8ef468bd5dd3d8b46ae338b313f378af104c38abc432d8ab1aaa88a80765f8a59084f8a31c075896c6154891d8b73890870db88f3d1a288d9bf0888d988be887fc317878f7c00873abcfc873a7812869920c3867a87588679d8ee863e8dca85a5fba685618e7784554d6183a2a3aa8379858d8338b34d8335bccb8315e72a82912c538269d1828245fc6c81a96b4a81825f1681609163815e91d780bf2f2980761e00
  | 8, 7 => 0xaa2928b5a920f00ca9167427a8f285a3a8b166afa8836763a7a52599a7325707a69ea38aa6132c8fa5e1048ba53e5d47a4bc5e18a3bc95ada2dc573ea2856c09a22ad984a1b7ccb9a1798e48a1227608a0580e3aa01ea3699fdffdca9f7083209eb37de09e80c2f39e7fde839d7dd3be9d5b548d9d4346a79c8471599c702a6a9c5450049b2729919af4a6149ac5a49b9a6fb1559a6434249a24df759a1f04419a1ae87b99f3538199eba47299d191d8999d40fd99563c299953801d98ede31198a02c339856c76d9838f144980b978697a08bf0973ed5bb971b78fa96bfd52d969dce7695f617029575775e94a40e899430861d9403e07a93ef512a936e5d7d
  | 8, 8 => 0xc2054b3fc1c7c6d9c1162fb5c0b1d38bc01f313fbea0b357be9151c1be3cff8dbd29a123bceb6dddbc61b383bc358b80bbec2fc5bba1d803bb73ec4ebaf6b536bac7e909ba7e2584ba6412eaba5dd02cba193071ba0fad65b9a9397fb917cd8fb91526ddb8e8ed7ab8a6039ab89cf869b7f3667ab777c4cfb7304f88b6e81122b6d8d75bb6b87180b6ad522db54ee1f2b521d7e2b4c678f3b428e0a8b38bd90ab36f1e86b359fd8cb3491b5db3294770b2eae545b2de2e72b2716118b1b9b89cb12b8a76b0ba412eb02a5e0aafe6373aaf1e1cf4ae97cbcaadeac070adb40031ada8e087ac857047aba938e9aba72f48ab8343f3aaab0016aa913bfaaa83b7fa
  | 8, 9 => 0xdd836026dd2676c2dcdb46dbdb9cc1d4da3bba91da117184d980a4dad92f797bd90dbaecd909a4cbd8bf007fd8a058a1d76b586dd7575791d744e4e4d64c5e49d6324223d56a2110d54d50f2d513ef94d4a2d4acd4289873d4029aa7d3261dd9d303e22ad2ef3c3dd2e7ae7fd18f0176d170931fd134612bd0a58c92cfe6e6c3cfd519a2cf7e006acf2a06eacd75390ecd3d5fe9cd1d64afcbeb459bcbba9cc1cb9ed109cb56f0a8cb0bf4d2cb078035caada87dcaa8a944ca6f605dca247a61c95ae30ec93813c2c9317ce4c8056c20c78ef939c749d4ecc6d9260ec5c05a0ac5abd254c520b378c4c3a943c4724e40c397ce49c35c2706c25b793ec24a4dcb
  | 8, 10 => 0xfa3b72c5f9305a69f7e6fda7f7705476f6ba45b7f65a6128f5fca222f5d284e5f589f083f52ca743f4ea3e47f4a87c20f43ab31cf2d80fa1f2cdd8a2f1c5a5a3f1b3c92ff16dda4df1551f9cf0fa02bdf0e506c5f0c94cbfefd70c9eef56e089ef463ff4ef3c85c6ee9ef714ee936416ee5c5056ee43f5cfec02065ceb9a0147eb6e52dfea5ac554e9b0e5b2e98d012ee955a311e90c618ae905cf20e8083267e7b46f4be7a23e5ee646e807e60659a2e5b3348ae548998ee5439b84e4ee52bee48b24f7e3e7eb29e3db6be9e24d3f82e1b418c1e0ad28e6e02ff8c6dffc3c88dff6d8e6df7e4a35df632782df333469df3041e7deea97d0ded08536dec9a6b6
  | 8, 11 => 0xff8781e4ff42f187fea82cddfe9888c1fe1aa226fe02d276fde618fefcfd74c7fc566e63fbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfa46cffd
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92febbf6fd7e2409462dec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eac905a35aa83b7faa11191f4904481bd867a875885e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000aaaa0000ffff0000aaaa0000f0f0c0c0e0e0c0c0c0c0c0c0c0c0c0c0ffffffffa0a0a0a0ffffffffa0a0a0a0ffff0000ffff0000ffff0000ffff0000ffff0000a0a00000ffff0000a0a00000ffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffff0000000000000000
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00fffffffffff0f0f0f00000000000000000ccccc0c0c0c0c0c0ccccc0c0c0c0c0c0ff00ff0000000000ff00ff00000000000000ffff5f5fffff0000ffff5f5fffffc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000ffffffff00000000ffffffffffffffff00000000ffffffff00000000
  | 0, 2 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fccccccccccccccccccccccccccccccccf0f0f0f0f0f0f0f000000000000000000000000000000000ffffffffffffffffff00ff00a000a000ff00ff00a000a000
  | 0, 3 => 0xffffffffa0a0a0a0a0a0a0a0a0a0a0a0ffff0000f0f00000ffff0000f0f00000555555555555555555555555555555550000ffff5555ffff0000ffff5555ffffffffffffaaaaaaaaffffffffaaaaaaaaffffa0a0a0a0a0a0ffffa0a0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff000000ff000000
  | 0, 4 => 0xff00ff00ff55ff55ff00ff00ff55ff55ffffff00aaaaaa00ff00ff00aa00aa00ccccccccccccccccc0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c033333333333333333333333333333333aaaa0000a0a00000aaaa0000a0a00000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff0f0f0f000000000f0f0f0f000000000
  | 0, 5 => 0xff00ff0000ff00ffff00ff0000ff00ffaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0000000005f5f5f5f000000005f5f5f5fff00ff00ee00ee00ff00ff00ee00ee00ffffff0000000000ffff000000000000aaaa0000aaaa0000aaaa0000aaaa0000ffff0000ffaa0000ffff0000ffaa0000ff00ff00aa00aa00ff00ff00aa00aa00
  | 0, 6 => 0xffff0000aaaa0000ff000000aa000000ffffff0000000000ff00ff0000000000aaaaaa00aaaaaa00aa00aa00aa00aa00f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffffaaaaaaaa0000000000000000f0f00000a0a00000f0f00000a0a00000ff00ff00cc00cc00ff00ff00cc00cc0000ff00ff00aa00aa00ff00ff00aa00aa
  | 0, 7 => 0xffff000000000000ffff000000000000ffffcccceeeeccccccccccccccccccccffffffffffffffffffffffff00000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffff000000000000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ccccc0c0c8c8c0c0ccccc0c0c8c8c0c030303030303030303030303030303030
  | 0, 8 => 0xffff0000ff000000ffff0000ff000000ffff0000ffff00000000ffff0000ffffffffffffffffffffffff0000ffff0000ffffffffeeeeeeee00000000000000000000ffff0000ffff0000ffff0000fffff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffff00ffffff00ff00ff00ff00ff00fffffffff0f00000fffffffff0f00000
  | 0, 9 => 0xf000f000f000f000f000f000f000f000ff00ff00f000f000ff00ff00f000f000cccccccccccccccc8888888888888888ffffffff00000000ffff000000000000fffffffffffffffff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ffff0000eeee0000ffff0000eeee0000ccccccccc8c8c8c8ccccccccc8c8c8c8
  | 0, 10 => 0xffffc0c0c0c0c0c0ffffc0c0c0c0c0c0f0f00000f0f00000f0f00000f0f0000000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffaaaa0000ffffffffaaaa0000fffff0f0fafaf0f0fffff0f0fafaf0f0f0f0c0c0e0e0c0c0f0f0c0c0e0e0c0c0fff0fff0fff0fff0fff0fff0fff0fff0
  | 0, 11 => 0xffff0000aaaa00000000000000000000f0f0f0f0f0f0f0f0f0f00000a0a00000fffffffff0f0f0f0fffffffff0f0f0f0ff00ff00ff00aa00ff00ff00ff00aa00a0a0ffffa0a0ffffa0a0ffffa0a0fffff00ff00ff00ff00ff00ff00ff00ff00fffffff0000000000ffffff0000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 0, 12 => 0xa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff00aa00aa00ffff0000ffff0000ff000000ff000000cccccccccccccccccc00cc00cc00cc00ff00ff00ff00ff000000000000000000ff000000ff000000ff000000ff000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffffffffffffffffff0000aaaa0000
  | 0, 13 => 0x5555ffff000000005555ffffccccc0c0ccccc0c0ccccc0c0ccccc0c0ffff0000cccc0000ffff0000cccc0000fffffffffafafafa0000000000000000cccccccccccccccccccccccc88888888ff00ff00fa00fa00ff00ff00fa00fa00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ff00ff00ff00ff00ff000000aa000000
  | 0, 14 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0ffffffffffff0000ffffffffffff0000cccccccccccccccccccc0000cccc0000cccccccccccccccccccc000088880000a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffff00ffaaff00ffffff00ffaaff00ff000000aa000000ff000000aa000000
  | 0, 15 => 0xffffff00ffaaff00ff00ff00ff00ff00ffffffff00000000aaaaaaaa00000000ffffff00aaaaaa00ffffff00aaaaaa00ff00ff00ff000000ff00ff00ff000000ffffffff00000000ff00ff0000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0
  | 1, 0 => 0xffff0000ffff0000ffff0000ffff000000ffff0f0fffff0000ffff0f0fffffffffff00ffffff00ffffff00ffffff00ff00ff00ff00ff0000ff00ff00ff00ffffaaffaa00000000ffaaffaa00000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffffffffffffffff00ff00ff00ff00
  | 1, 1 => 0xffffffffff00ff00ffffffffff00ff00ffffffff0000000000000000ffffffffff00ff00aa000000ff00ff00aa000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f000000000f0f0f0fffffffffffffffffffccffccccccccccffccffccccccccccf0f0f0f0f0f0f0f0f000f000f000f00000ff00ff55ff55ff00ff00ff55ff55ff
  | 1, 2 => 0xff000000ff000000ff000000ff0000fffffffff0f0f0f0ffffffff00000000c0c0c0c0c0c0c0c0cccccccccccccccc0000ffff0000ffffffff0000ffff0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000ff0000ffff0000ffff0000ffff0000ffa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffffaaaaaaaaf0f0f0f0a0a0a0a0
  | 1, 3 => 0xafafafafafafafafafafafafafafafafffff0000ffff5555ffff0000ffff5555afaf0000afaf0000afaf0000afaf00000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0acfcfcfcfcccccccccfcfcfcfccccccccfff0fff0f0f0f0f0fff0fff0f0f0f0f00000ffff000000000000ffff00000000ffff00ffffff00ffffff00ffffff00ff
  | 1, 4 => 0xaaaaaaaaafafafafaaaaaaaaafafafafffffffffffaaffaaffffffffffaaffaaffffffff00000000ffffffff0000ffff33333333333333332222222222222222aaaaffffaaaaffffaaaaffffaaaafffffffffffffafafafafffffffffafafafaafaaafaaafaaafaaafaaafaaafaaafaaffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 1, 5 => 0xf000f000f000f000f000f000f000f0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00000000aaaaaaaa00000000aaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa55505550555055505550555055505550ff00ff00ff000000ff000000ff00000000000000555555550000000055555555aaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 1, 6 => 0xaaaaaaaaaaaaaaaa8888888888888888fffffffffffff0f0000000000000000000ffffff00ffffff00ffffff00ffffffffff0000ffff0000ffff00000000000000ff00ff00ff00ff00ffffff00ffffffaaaaffaaaaaaffaaaaaaffaaaaaaffaaffffffffffffffffffffffffaaaaaaaaf0fff0fff0fff0fff0fff0fff0fff0ff
  | 1, 7 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffffffffffffffaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00cc00ff00cc00aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffff0000fafa0000ffff0000fafa00000000000000000000fffffffff0f0f0f0
  | 1, 8 => 0xffffffffffffffffff000000ff00000033333030333330303333303033333030aaaa8888aaaa8888aaaa8888aaaa8888cfcfcfcfcfcfcfcfcccccccccccccccc55554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0afafaaaaafafaaaaafafaaaaafafaaaa
  | 1, 9 => 0xaaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a033333333333333333030303030303030aaaaaaaaaaaaaaaaaa00aa00aa00aa005555555550505050555555555050505000ff00ff00ffffff00ff00ff00ffffffa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000
  | 1, 10 => 0xccccccccccccccccccccffffccccfffffffff0f0fffff0f0fffff0f0fffff0f0aaaa0000aaaa0000aa000000aa00000055555555555555555500550055005500ffffff00ffffff00ffff0000ffff0000ffffffffeeeeeeeeaaaaaaaaaaaaaaaa50505050505050505050505050505050000000000000000000ff00ff00ff00ff
  | 1, 11 => 0xffffffff50505050ffffffff50505050aaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffff0f0fffff0000ffff0f0f00ff00ff0fff0fff00ff00ff0fff0fff00000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffffffaaffaaffaaffaaffaaffaaffaaffaa0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
  | 1, 12 => 0xffff0000aaaa0000aaaa0000aaaa0000ffaaff00aaaa0000ffaaff00aaaa0000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee00000000555555555555555555555555ffffffff0000ffffffffffff0000ffffffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000cccccfcfcccccfcfcccccfcfcccccfcf
  | 1, 13 => 0xffffffffccccccccffffffffcccccccc00000f0f0f0f0f0f00000f0f0f0f0f0fffffcccceeeeccccffffcccceeeeccccaaaa00aaaaaa00aaaaaa00aaaaaa00aaffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f00055550000555500005555000055550000ffffccccccccccccffffcccccccccccc
  | 1, 14 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffaaaaffffaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfccccffff0000ffff0000ffff0000cccc0000afafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafff00ff00fc00fc00ff00ff00fc00fc00
  | 1, 15 => 0xff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00f0f0f0f0f0f0f0f0fffffffff0f0f0f0ffff00ffffff00ff00ff00ff00ff00ff55555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaa0000ff000000ff00ff00ff00ff00ff00ffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 2, 0 => 0xffff0000ffff0000ff000000ff00ff00ff0000000000ff00ff00ff00ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffffffccccffffccccffffccccffffccccffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff
  | 2, 1 => 0x33333333333333333333000033330000ffffffffff000000ffffffffff000000ffffffffaaaaaaaacccccccc8888888855555555555500005555555555550000ccccccccccccccccffffffffcccccccc00000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f00
  | 2, 2 => 0xffffffffaaaaffffffffffffaaaaffffffffffff000000ffffffffff000000ffffffffffaaaaaaaaff00ff00aa00aa0000000000f0f0f0f000000000f0f0f0f0333333333333333333003300330033000000ffff0000f0f00000ffff0000f0f00033003333333333003300333333333300003333333333330000333333333333
  | 2, 3 => 0xcfcccfcccfcccfcccfcccfcccfcccfcc00ff00ff00ff00ffffffffffffffffffffffffccffffffcc000000000000000000ff00ff00cc00cc00ff00ff00cc00ccffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff00000000ffff0000aaaa0000ffff0000aaaaffffff00ffff0000ffffff00ffff0000
  | 2, 4 => 0xf0f0f0f000000000f0f0f0faaaaaaaaaaaaaaaaffffffffaaaaaaaaffff0000ffff0000ffaa0000ffaa0000aaffaaffaaaaaaaaaaffaaffaaaaaaaaf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 2, 5 => 0xffffffff00000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaafffffffffff0fff000000000000000000f0f0f0f0f0f0f0f0000000000000000ff00ff00ffffffffff00ff00ff00ff00f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffffffff000000000f0f0f0fffff0000fcfc0000ffff0000fcfc0000
  | 2, 6 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00ff00ff33ff33ff00ff00ff33ff33ff00ff00ff00f000f000ff00ff00f000f0ffffff00ffffff000000000000000000ff00ff00ff00ff00ff00ff00cc00cc00ffffffffeeeeeeeeffffffffeeeeeeeea0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aafafafafaaaaaaaaafafafafaaaaaaaaa
  | 2, 7 => 0xff000000ff000000ff000000ffaaaaffffaaaaaaaaaaaaffffaaaaaaaafffff0f0aaaaa0a0fffff0f0aaaaa0a00f0f00000f0f00000f0f00000f0f0000cccccccccfcfcfcfcccccccccfcfcfcf000f000f0f0f0f0f000f000f0f0f0f0faaaafafaaaaafafaaaaafafaaaaafafaffffccccaaaa8888ffffccccaaaa8888
  | 2, 8 => 0xffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0ccccccccccccccccdddddddddddddddd00000000ffffff0000000000ffffff00ffffffff55550000ffffffff555500005555555555555555505050505050505000000000555500000000000055550000
  | 2, 9 => 0xfff0fff0aaa0aaa0fff0fff0aaa0aaa0aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0ff00ff00ff00ff00ff00ffffff00ffffffaa0000aaaa0000ffaa0000aaaa0000ffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcf
  | 2, 10 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffff00005555555555550000555555555555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc000f000f000f000f000f000f000f000fffffffffffffffffccccccccccccccccff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 2, 11 => 0xfffffffffcfcfcfc0000000000000000c0c0ccccc0c0ccccc0c0ccccc0c0ccccffccffccffccffccffccffccffccffcc000000ff000000ff00ff00ff00ff00ffffff0000ffff0000ffcc0000ffcc0000ffffffffaaaa0000aaaa0000aaaa000000550055555555550055005555555555ffffffffaaaaaaaaffff0000aaaa0000
  | 2, 12 => 0xff00ff00ff00cc00ff00ff00ff00cc0055555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffffff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0f0000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff000000ff0000
  | 2, 13 => 0xffffffffffffaaaaffffffffffffaaaafafafafafafafafafafafafafafafafa00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff00ff00f0000000ff00ff00f0000000fffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ff0000ffff0000ffff00ffffff00ffffff
  | 2, 14 => 0xff00ff00ff0fff0fff00ff00ff0fff0fff00ff00ff33ff33ff00ff00ff33ff33cccfcccfcccfcccfcccfcccfcccfcccfff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff0000000033303330333033303330333033303330ffffffffffffcccc0000000000000000
  | 2, 15 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff555555555555555555550000555500005555550055555500555555005555550033333333303030303333333330303030aaaa0000aaaa0000aaaaaaaaaaaaaaaa
  | 3, 0 => 0xccccccccccccccccfffffffffffffffffffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa00003333000033330000333300003333f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000
  | 3, 1 => 0xffffccccffffccccccccccccccccccccfffff000fffff000fffff000fffff000ffffffffccccccccccccccccccccccccffaaffaaffaaffaa0000000000000000ffffffffffff00000000000000000000ffccffccffccffcc000000000000000000000000000000005555555555555555ffffffccffffffccffffffccffffffcc
  | 3, 2 => 0xff00ff00ff00ff00ff00ff0000000000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaff000000ff000000000000000000000000000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000
  | 3, 3 => 0xfff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000ff00ff00ff00ff00aa00aa00aa00aa0000000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaffffffffffffffffffaa0000ffaa0000ffaa0000ffaa0000
  | 3, 4 => 0xffffffffffffffffffffffffff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaffffaaaaffffaaaa0000000000000000ffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000fffffffffff0fff0fffffffffff0fff0
  | 3, 5 => 0xffffffffffffccccffffffffffffcccc00000000000000003333333333333333ff00f000ff00f000ff00f000ff00f000ffffffffff00ff000000000000000000ccffccffccffccffccffccffccffccffccccffffccccffffccccffffccccffffffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0
  | 3, 6 => 0x550055005500550055005500550055ffffffffffffffffffaaffaaffaaffaaffffffffff00ff00ffffffff0000000000330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfc00000000ffffffff0000000000000000ff00ff00ff00ff00cc00cc00cc00cc00fffff0f0ffff0000fffff0f0ffff0000
  | 3, 7 => 0x5555000055550000555500005555fff00000fff00000fff00000fff00000fffffafafffffafafffffafafffffafaffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffccccff00aa00ff00aa00ff00aa00ff00aa00fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000
  | 3, 8 => 0xffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00aaffaaffaaffaaffaaffaaffaaffaaffffccffccffccffcccccccccccccccccc
  | 3, 9 => 0xf0f0f0f000000000f0f0f0f00000000ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ffffeeeeffffeeeeffffeeeeffffeeeeff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ffff0000ffff0000aaaa0000aaaa0000
  | 3, 10 => 0xfffff0f0fffff0f00000000000000000ffffffffcccccccc0000000000000000fffffffffffffffff000f000f000f000fffffffffcfcfcfcfffffffffcfcfcfcffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffff0000fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000
  | 3, 11 => 0xfffff0f0fffff0f0ffff0000ffff0000ff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fff0ff00fff0ff00fff0ff00fff0ff00ffcc0000ffcc0000ffcc0000ffcc0000fffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 3, 12 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x44100300829410030802800a08018281e0050400c020a0028200e0105039410030083400a03008301400504004140b00280c020a04801410070081800a050200802005
  | 6, 0, 0 => 0x401c0219128018100700890260060282008010500180e010c88c1200604078020a110018100700864420060f00440130b039810040084c3e12604078020a0e8018021909870120060d8200801050398101a02004140060882006010c84d810180b84c2c156088200e0109851810030084c00126
  | 6, 0, 1 => 0x40100234098cd8101e050581e0060401c02320500181003008641400602810621909801810070c84c600060401c020a0a0018082f0c84c2c00604078020a1700181004008285a0060401c581909801856010c84c54006040a450190980181007138642600603864260f04801810041306426006
  | 6, 0, 2 => 0x40105019099118020a1e10c120060401c02132100181004008285c0e604010820a1e0018803f008282c0060401c02191f00187a0400828783b60401c02131d0018220700864260960401c02191c801810071404c280060401c02191c001810011b8642600604010020a0e839808360c84c6a006
  | 6, 0, 3 => 0x4078020a1e0018100700864460060401c0219268018084c00828780060401c024b0984981004141282600603804320a0480181049140642600604004142e21801810010c84c380060401c02192400188e0c0c84c5400604010141607839810010c84c2c466088203c0105059810450082878156
  | 6, 0, 4 => 0x4078020a1500181004270285c006040100258098398a63f0c84c1e0060415c02560b001810042a8642616602004a8130b0018a63f0086446006038a032130480181004008283e006041480232098018100700944260060401c321307801810030084c280060401ca04f098018084e1004c2c0e6
  | 6, 0, 5 => 0x401ccc1909801822531f8043213602820080a07801810650c9902c6362c9883213308018106000864265f60401c025e098018ba08038041400604010060105001810072e0642600604010020a1e03982208038043213602004142e04801810010516c8600604010b4130b0018b2040082878006
  | 6, 0, 6 => 0x40043213058018220802028780f62c99432130b0018100735064260060401c02190500180a0802040140060401c0258050018100700864d20060401cd019098018101e008282c0e60401c02193200182208020041467604010020a15039806010c84c1200603804261404801810072086426006
  | 6, 0, 7 => 0x41c8060109801810042c0281e006041c4e019098018100714064260060401004011e0018100427028780061f8043213378018000801804140050401c0219370018106d008902c006298fc0219050018100400960266c6039300219098018220504010020a6040100219358cd806010606426006
  | 6, 0, 8 => 0x4004141621839810190983c38006040789c0a0b0018100700958140062c81c021909801810013d04c2c0063c80432130b001810043c004140060401c02193b801810010c88c380060401c0234098018ec3f008287800604010300a1e001898010c9d42c1560401c02193a00181001051cc86006
  | 6, 0, 9 => 0x40109c0a0b039810073f864260060380432133f0018220800864261c6298fc02130a0018100718864260061b19432130b0018100300864260060401c02130a0018107d31064260060f00414160480187e7c0c84c5400602004f60a1e001810070c88c1e0060401c0219098398220802004b00a6
  | 6, 0, 10 => 0x4004320a0e001810040c84c2c84603a0c0219098018100700a0826006040105058050018100700884280060401c9c19098018100132828780060401c02193a80181007008650200602004141604839810043e0287800604011000a1e18d8220803864260f604010020a2d801822080380432236
  | 6, 0, 11 => 0x281114010c8018087b4484c2c6360401c321344001810040084c843360406426164380181001050590c006040a032130e0018108531028780060401c320a07801810180c9d42c15604078020d0b001898010b84c2c1560401c0219099b180a0800828860060401c3019098018100a1e03c86006
  | 6, 0, 12 => 0x200432130b23980a0400828120060401d1a19098018220803804320a602028780f04801810012c02886006040100219268cd8101e009b82c0060401c020a00049810040084c2c8c608820020a1e10d80e013d86426006458200801050598b2620c84c540060401c5019118018101e008282c006
  | 6, 0, 13 => 0x401c02230a001810073e0642600602810020c050018100740064266360419512130b18d8105702004780060424832130b00182208038a0321360400414912180181004008282c0e60400426140e0018a63f46864260060401002900984981004050b81e00647810180a1e0018100700864d6006
  | 6, 0, 14 => 0x400c2019098018100714064140060882008014a8f181007009282600602004b00a048018220802004142e6042500219098598100700a24260060401c021709801810030c84c1e0060d8203c01050018220400828780960401c02190991181007098501e0060400c02191180187e7c0c84d26006
  | 6, 0, 15 => 0xa0801804140064b010020a0b0ed810041420826006
  | 7, 0, 0 => 0x88200801098e82ce0802004269d0a001c10040084c2c9c00384410010c84c5443704010029b0b05000e080222802190e801c1007008a03213003820088009858286370206414160782400e0802064262e07801c22080226802130b3a3c080c0c84c780070d8208a010c84c2ae0800864262a4c801c10980c84c2c9700386c02190990c12007
  | 7, 0, 1 => 0x4004ca130b05000ea50200432130b001c100400864261607382008190b1341e0070401002190b29000e1104010021909a8dd440803804321300382008010c84d420070401096130b03c24e0802280021911801c360802004b00a003820087c09858280070400432134f90c00e1b04010021934801c36084f004321300386c100400864c8007
  | 7, 0, 2 => 0x401002130a2a400e761f804321349801c08010c84d260900382002161185086007041f032130b10c00e760401c021909801d1e0406064141600386c1004350642600704114021909aa02ae0802004321353801c10800c84c2c4331b82008a00c84c1e00702004322a1182400ea60401c021909801c10010c8287843003820021909a4486007
  | 7, 0, 3 => 0x2e8100220098581ce080226802131e001c220802004321356b8000a0802004140060882158040086426e110401002130b109c10130b0501e4300386c100400864dc00702004263c0480024e5d04010020a0e801d0a593106426160038001004050f01e00602064262a0782400e0802004321355801c100455064261600381408010606426007
  | 7, 0, 4 => 0x401160130b2bc00e0426004321354001c100700ab83213003820021709858860071e81002190987476e8f02030321315001c22080380432130b394c08010c84c120070400432130b10c00e1b04010501909801c36080f0043213003974100400a042c007088100219098f012e082b81002190b001c10010c84c86a90038207e01098a828007
  | 7, 0, 5 => 0x881002190505812e11040100219098b9c10010c8285443003820083f00828780070400494130b10c00e010c84d464304801c10044d004141600381002130e850120070401082190987400e085a004321315001c10040c84c2cb3003820028909858860070400432135910c00eb10401c021909801c360800864261c003810020a0b02400127
  | 7, 0, 6 => 0x5c02008010c84c2ce082280432130e855c0219098748609003974022009858860070882008010c8589ae040084c280956801c36080380432230039741004008285c0070200432135b82400e0802004320a51801c10040086426165b396408010c84cc20070421432130b2d400e0802228321607801c08010c96026090038210a620985828007
  | 7, 0, 7 => 0x864264304ab400e080200494135e001c220802064261607b820089a0084c540070d82008010c9dc00e08022ec32130b001c0a08018043213003820021909ae8860070882008502784c2ce960200432130b0edc360803864260f00382172010c84c2c007088200e010c84c00e110401140010c84dc360802004681300382008010c84c38007
  | 7, 0, 8 => 0x2004320a1e02400e3d020043216118edc1004270642616003820080700864460070401002136005000e110400426160a10dc10ac02004320a0038441004008652a1672e820080a0b03c00e08020057e0a0b001c360802004ac0a00382002be098597a0070200432134f82400e00088200801050f18220400864262a04b820e4012b04c2c007
  | 7, 0, 9 => 0xd82008191183c00e590218832130b001cec3f3e0642616003810021611850120070d82008010c84c1ce043e064261604801c1004208642c23003820081909b141e007040100e190983c00e080200432c40b001c101a02004321300381098010c84c3a0070401c02190505800e044006426160498dc10040086426c3003b08100400b0426167
  | 7, 0, 10 => 0x4010021909b3000e080206032130b001c10010c8842c43003820081909859960070204c2c140782400e0800864266121801c10010c84d94430038203c010c84c3a0070401002130b32400e0132864261604801c10c800864261600380010040096014006040058e19098582ae0802200020a1e001c1004008642cc60038f40819098581e3b7
  | 7, 0, 11 => 0x400432250b10c00e080206426166818dc10011204c2c43003820089a0084d9e00704010021909858d8e080f004321311001c1004008642cce003974084e1004c2c0070401030170985800e0822804321611855c08010c84c12a9003844100445004321670d82008010985000e010c858464304801ca608022343213003820021909b3486007
  | 7, 0, 12 => 0x886c10070086426e0802064d21607801c10040c9902c0f00386c10010c84c86007041c40e010c84c00e08038a032130b001c08014484c2c090038200801050f0001574781018130b05000e08021409c130b001c10040084c783b09382008a000864140070411432130b03c2ae19098581e4304801c08010b84c2c0900382002131e05086007
  | 7, 0, 13 => 0x40100219098b400e8f06064261621801c225d04010020a0b3820020a0b050860071e8200e010c84c00e04401ec32130b18dc10d60f004261600382002650c84daa0070d82008310c84c00e0400864142a04801c10040086426d4003810024a09858120070434c0219098a800e0802004321369001c10040c84da20f003820087c0c84d26007
  | 7, 0, 14 => 0x882008070086426e0426064261607801d0a620c84c2c0900396408010c84c3a0070401002130b36000e080222802191e001c027b328642616003820081909859100070400432135410c00e000400432130e0018100400865ae16003820080105058761270401c02190985000e0426004321611801cba0802004b0130038203c010c84c5c007
  | 7, 0, 15 => 0x200e010c88c00c1b042e4021909801c10040c84c2cdc00382052010c84c2c0070200432130b36c00e0803804323209801c1004500a032130038443608020043223704011b4190985800e040086426ba04801c10040c9b82c0f00382008280c858460070401002194804c00e0802364501909801c220802004321362b8203c010c85846007
  | 7, 1, 0 => 0xd82008010c9d400e1b04010021940801c08013da24261600380010070c84c1e0060401002135185000e08020643a2307801dbe08020043213003844360802064260f7040100219098741ce080200432136f001c10010c8587043003844080109858280970882008410c84c2ce080084c541421801c10dd0086426160038203c19098581e007
  | 7, 1, 1 => 0x200432136502400e080086426a321801c22080200432640b386c100400884280070d8200e010c82800e0802004143c21801dc6010c84c2c9900382008015f0282c0070438802190985800e1b040109c1909801c1001098e82c43003844021909858860970438402190985800e080200432e00b001c109a0084c2c4300397410040082878007
  | 7, 1, 2 => 0x42b008010985000e0802228021915001c100400865d223003821d004008643a00704010021909b9c00e3d0200432131e0edc1004008287809003810021909b341200704011cc010c84c00e1b04010028209801c100700865ca13003810021910858120070882008010c84da2e0802004321372001c08010c84cc209003844100400864d2167
  | 7, 1, 3 => 0x401062190987400e0802064ee1607801c10070084c2c14003820081909ba41e007040100219098b81ce080206426ec07801c360802060321300381002131e05012007040108219098f000e5902004321611801c803f008642616003810021912858120070200448130b02400e087580432130b001c1004750642616003a9810041406426007
  | 7, 1, 4 => 0x41148219098582ae0800864264356801c10042b0282c0f0038203c01098580012704011e0190985800e083e810021909801cb2040c84c2c0f003844084c0086426167042b002190990c00eef0401c021909801c100403804320a00386c100400864266c70400426162110c00e0802004261677001c10ed03804321300382008134f8501e007
  | 7, 1, 5 => 0x2e8200801050a800e04008282c1404801c100420864141600386c1007140642600704010301909aa000e087980432130b001c104500864263c0ab820080109bc8280070401002190b08c1ced600958261604801c0219098f0860900382008010c84de200704200ca1909858c6e080210432131a801c220802004326e0b38f408010c8282c3b7
  | 7, 1, 6 => 0x4010f8190985800e00088200e010c84d8100400864269d003820081909bd81e00704011344e0985800e5d04078020a0b001c100440064261631b820080106028780070200432135402400e110401002190e88dc10040c84c2c0f073821ea0700864260070401002f40b05000e1104010501909859c360802064140f003844101e0086426167
  | 7, 1, 7 => 0x401c021909af000e080200432130b111c1004038a0321300382008130b0501e007041140801050f000e080092c261621849c360802064268800382002650c84c2c0071e8100219098a876e080220112130b18dc220802064261d07b810027b0c84d9a007041140219050582ae010c8282c4304801c10010c84c5c4300382008a00084c28007
  | 7, 1, 8 => 0x401002197c08c00e080380432130e001c100740004321300386c102900864260070428002190990c00e080213832130e801c10040c84dee0f00382008010c84d5200704004ca890985800e1b04010501911801c08010c858700900381098010c84c7800702004262a0a02400e0802104321315001d84110401002131e382002190b13486007
  | 7, 1, 9 => 0x401032137c03c00e1104010021909ba5c000800828784300301002131d0581200704010a001050f000e010c84c544304801c10040c84c2cfc00382008010c84df6007229300219098582ae080c84c2c0f21801c101e00864263c003820080109be82800704011f2190985800e082813c261621801c10e8020642c0f00382008012582878007
  | 7, 1, 10 => 0x401030190987400e087f86426167f001c360802004140009382008010c84c3e0070882008012b0282ce112c810021909859c08010c84d460900381098010c8282c007610441004008282ce082480432130b001c220802004269f0a3845fa080200426167040100262050f000e110401002193b859c10040086426b20038208a010c84c54157
  | 7, 1, 11 => 0x400432130b41c00e0802004143c000edc100483064261600382008010c84e0a0070886c10040086414e080222802160a001cec3f00864261d00382008280c8282c0070407802190505800e080241032130b001c08010c84c2d031db8200e010c84c00157044080e010c84c00e088080432130b001c100400866001600386c10e20086426007
  | 7, 1, 12 => 0xd82008010c9ac00e1b0401c02130a001c108a008642c430038461608020043216704004ac130b42800e0802064141d07801c084c00864262a0039741004008282c0e70200426162102400e0802004321384801c100427064262e00384410040086426f6704214c4190985800e110401032161183dc10040084c2d0800380010070086414006
  | 7, 1, 13 => 0x401002190b44400e1104010021909bddc1004008642d1000382008193a8581e0070401032810b03c00e590200432131e001c1004008642d0f00382008800c84d9a6370401114310c85800e080f004321315001c0e010c84c2c0900384410040084c2c1478701018190985800e0802138321611801c100400864270d00382008010c84e18007
  | 7, 1, 14 => 0x40fc02560505800e0802004320a74801c100400c5432130038100219098b81200704010021909b0000e04008282c098a001c220800864261621b82002190996c860070886c10041406426e08020842c1407801c10013286426cd00382018650c84c2c0070401002190b44c00e11043a008010c859c10010c84c2d120039001004008282c007
  | 7, 1, 15 => 0x401006010c84c00e3d0200426160a0edc360802004461400396408010c8282c0070d820087c0c84c00f160200432130b001c10040c8f0460f003810024b09858121270882008310c84c2ce5d04004141621801c10040c0642c2300380010071406426006040100219098f01ce080201c02130a001c22080200432137c386c10044006426637
  | 7, 2, 0 => 0x41c808010987400e0803804321321801c360802004321322386c1004098501e0078d82234010c84c2ce080086426168c801c10042084c2c1400382230620c84c2c0070d82002650c84c00f1704004321321801cec3f008642c2300381410040086446007042140801050f000e5d0401c021909801c08010c8589a09003810027b0c84c3a007
  | 7, 2, 1 => 0x4010020a1e000c6f1e04011001909859c000400828780900302008270c84c2c007040100219050581ce761f864261607801c7a010c84c2c431db86c10010c88c860070206426160782400e0504010321307801c10040086426168eb810a04f0985812007040104e1909aa400e080206426168e001c1004062242616003820021909b1486007
  | 7, 2, 2 => 0x401003230985800e083001c021909801c1122008642616003820082c0c84c2c0070407802193b85800e1104010021905075c100400864272100386c10190983c860070d82008010b84c00e080200640130b001cb20400864262a0038208a01098582815704010031f0b05000e0109858284304801c10e802004323c00382082190985886007
  | 7, 2, 3 => 0x40100219098a81ce119302008010c84dc11250086426160038001004008285c0060882008010c9d42ce1104010021940859c3608020049413003a3c100400828780070401032130b0c000e08020c432131e001c10042704c2c000938210a620c84cc20070d82092010c84c00e530401c021909801c3608020051213003820081909c901e007
  | 7, 2, 4 => 0x2e820084e0505800e0803804325809801c08013d8642c2300382250010c84c2c0070401c02190980066e0802064269307801c08011004c2d270038441004008842c147040780219098581ce110401002190999dc10010c84da24300386c100414064140070400432690b10c00e0800864c81621801c22080213832130b382008191508c1e007
  | 7, 2, 5 => 0x882008180c84c2ce0504010021300049c1072020042c23003810f619098581e0072982008010c88c00e080200654130b001c220802004323c11b82008131e03c001270401002190985a52e042383032130b001c36084298832130038109801098582800704010020a1e03c00e08020a032e509801c10040086414f800381410040806426007
  | 7, 2, 6 => 0x401002190985a5ae0800864dc1621801c10720204c2c0f003820087c0c84c3a0072982008190983c00e1b03804321304801c98010c84c2c430038208a0700864260070886c10040084c28e0874010021915001c10040084c780096384410040c84c780f70401050130b05000e080220032130e98dc092b0c84c2c090038203c010985828007
  | 7, 2, 7 => 0x2e810020a0b02400e0803804961909801c08010c84c2d2f003820084e0c84c78007040106219098a800e0802004321351801c000801804321300302002650c84c3a00704010181909b3400e0800864272e21801c1004050581e00093844ec3f00864261670400432a31190c00e000401c02130a0018220400864261604b8440a080200432137
  | 7, 2, 8 => 0x401ca0010c84c00e04208d832130b001c104500864ea160ab8210a650c84c2c00704010020a0b00258e1104010320a0b03dc10010c874464300382008800c84c2d3470406426a30790c00e110d82002190990dc1004998642616003cc8100700864260070401032139883c00e0814064261621801c100498064260f00382008130e8501e007
  | 7, 2, 9 => 0x400432139c90c00e089c010021909801c360400864460900382032130e83c86007043580801050f000e040086426c504801c10040084c2d3700386c100400864420070201c02190982400e080206426169b001c10040c84d6e0f00382008190985a6a0070401002193b8581ce0803804c41909801c10010c84ce64300382008192c04c1e007
  | 7, 2, 10 => 0x4010020a0b0001ce1b02064260f04801c220802004321349b820ca1909858006370401002137485000e0802004333b0b001c08410c84c2c0900386c1004008644a0070401004010c85800e080200426169d001c360802004481300382082620c84c2c0070882008010c8a846e1b0400432138c801c10040c064263c003820084e0c8282c007
  | 7, 2, 11 => 0x4010f8190b08c00e1b04010581909801c2204009ec32130b3820021909cf8860070213002193a85800e080220032161198dc113d020043213003820081909a7c1e007088200801098f024e080200414169e001c10450c06426160ab84410040c84c540f72c81002130b05000e761f80432131e001c36080209c32130038200e010c84d52007
  | 7, 2, 12 => 0x4010f0010c84c00e0400864c81604801c108531064261d00382008010c84de4007040109c19098a800e1b04010020a0a001c10040084d421400382002134f8508600704010320a1e03c00e083106426169f801d620802004321319b914021909858121570400432770b10c00e080086426e921801c10040c064141600386c10d60095826007
  | 7, 2, 13 => 0xa102008010c84c00e0802058461407801c10040f004141600382008010c84e820073b0fc02190505800e040086426d104801c22083901002130b38141004008641400704010021909d0000e0800958141621801c10040084c2c14073844a60802004321372c80432130b10c00e0400864d21604801c360802064263000382002650c85846007
  | 7, 2, 14 => 0x400432130b10c1ce080226803450b001c084c0c064261600384410010c84d464370882008019806426e1b04004320a21801c10070086426002fb84410040084c3a147040100219a205800e0832864261607801c10040086446a900381002190985a860070882008010505824e080200432f40b001c101e2706426160038200e010c95826007
  | 7, 2, 15 => 0x42140e010c84c00f4b0200432130b001c08010c9b82c090038207e010c8a8460070401294190985800e0802064261607801c360802004323800384410040086426b770401002190985a92e080200433480b001c10040c84c1ea9003844100400864b01370401032130b51e8ce080086426f621801c10040c064262a00382032161183c86007
  | 7, 3, 0 => 0x40fc32131503c00e1e00864261604801c10044484c2c0f003d441004a8064261670400426160a10c00e1b0401050130a001c1004a78043213003820e4040084e9c007041c808010685800e080253432130b001c10040b84c2c0f003820094c00864260073b0fc0219098a800e087401002160a001c08013d864263c00384410010c84c3a437
  | 7, 3, 1 => 0x2004f6193205800e0003804321304801810e8008642c430038200819050a81e00702004321d1182400e080086426f721801c10042504c2c0f003820083109858280070401c0219a904c00e1b0401002131d001c221b02004321304b820e4040084c780070401c02192784c00e08310642616004d1c10040084df01400381050190985812007
  | 7, 3, 2 => 0x40c432130b10c00e0400864460956801c220802004320a1e38200819aa0581e007040109e130b54c00e080086426f821801c0819098741e090039740820098581e007041480e010c84c00e0842988321611801c08013d864141600386c10280c84c86007040109c193b85800e080380432130018dc22080200432134fba8810040096026007
  | 7, 3, 3 => 0x4781018190987400e080213832130b039c22080099432130b386c10040084c8400702064260f04ab400e080206426ba07801c10180c84c2c000ab82008010c84cde0070882008010b08c28e1104010f81909859c1004008642757003a3c1007008642600704010021909d5800e0839010020a0b001ca60802004320a00382008010c84eaa007
  | 7, 3, 4 => 0x203c010505800c08020043213ac801c360803804321300384410040086426a9702004269f0a02400e0802560021909801c100700864260f00384410010c858464377781408010c84c00e0400864ee1604801c08010c84dd209003bbc1004008902c0070401256190985800e04009ec321315001c22080204c2c1407b82002190528c86007
  | 7, 3, 5 => 0x3b0200801050f000e080200588160a001c10720f004261600382008190985ab80070882032130b03c86e1104010021709859c3608020043248003822b6010c84c2c007040109c130b05000e080217032130b001c107202004262a0038200219050748600702004ac0a0b02400e1104010021909859c100400864265b00382008010c84eb4007
  | 7, 3, 6 => 0x4010f819098f000f1704010021909801c10040c8842c0f00382008190985ac00074b02008010505800e0800864ea1621801c36040086414090038200819099841e0070400432810b10c00e080206426ca07801c22081f804321315382008800c84c786370401002190985abee0800866bc1621801c1007ae8043213003844100400a2426167
  | 7, 3, 7 => 0x401030130b05000e08008842c1421801c100132864263c00386c1004008649a007040100e010c84c00e08811b402190b001c08010c84dec0900381032161183c120070413832130b10c00e1b04010024b09849c1041328642616003d84104500864261670401032136683c00e11040100219050a9c08010c84c2c0907384410040092826167
  | 7, 3, 8 => 0x401082190985800e5d04010026e0b001c100440064141631b82008660c84c2c00704004323c1190c00e11040120c1909859c100414064b01300382008800c9902c6370881002190987412e086998832130b001c100414064260019b844ba04008802616704010263c0a03c00e08020644a1607801c10044d004261d0038200824098581e007
  | 7, 3, 9 => 0x4004ca193205800e1104010021909ae9c10d603804321300382009640c84c2c0074781018190b08c00e08020642616b1801c1004ae8c4321600382008c70c84c2c63704010f8190505800e1b04010321307801c22084298832130b382008010985ac41273b0fc02130b05000e1b04010a04f09801c080109858280900381410040084c28007
  | 7, 3, 10 => 0x401002198f85800e010c84c2c4304801c0a0800864264300386c08280c84c120070401014160a03c00e08022689e130b001c10040086427660038200801b284c2c007298107e010c84c00e1b04004261421801c1001328641416003821ac56098581e00704064263c0790c00e1102004321304ab5c08010c84dee0900382030190985886007
  | 7, 3, 11 => 0x203032130b5a400e0004010020a0b0398104700864262a003820320a0b03c860079902008280c84c00e08021f0321315001c10010c84c2d6800382008800c84c54637020c432130b02400e084f00432130b001c10450085c26160ab820081909aa01e007040100219052a400e080259c32130b001c109e0086426a90038208a010c84c2c157
  | 7, 3, 12 => 0x401134010b08c00e1104010021910859c10040c858700f0038200813150501e0070401002bf0985824e084298832131e001c220802004321330b84410040086426ca704010d4190985800e081f804320a15001c100132864262a00382002190985ada15704010021909db000e08025ac32130b001c220802004143c003da8080c0c84c2c007
  | 7, 3, 13 => 0x401134130b03c00e0400864141d04801c084c0085c26160038441004008644a1670401002195188c00e590220032130b001c22080200448130b3820021909a4c86007042b00e010c84c00e04009ec26160a001c100700db832130038200219098590c0070881002190b08c12e0800864542321801c220802004321366b8200e013806426007
  | 7, 3, 14 => 0x4214c4190505800e08025d032130b001c101e00864261600382002131e10c00127b981032130b5c800e080204c741607801c22040c84c2c0f04b82008280c84d520072982008010985000e08020043216b8801c10040c064ea1600382032131503c8600704010021909cb800e080200432130b5c1ede0803804321300384410040084c78147
  | 7, 3, 15 => 0x213832130b02400e080086426160e001cba1b04010020a00384410d60095826167088200219098f086e08025d832130b001c000803804321300302008010cdd42c00702004320a04ab400e8b04010021909859c08010c9d42c0900386c10042e064260070200432810b02400e013d864261621801c10040c84d460f00384436080200432137
  | 7, 4, 0 => 0x4010021909af066ec20401002131e001c100700864260009381002191e08c120070882008010c84d50e08008282c4300049c10ac02004322300382009770c84c2c00708a3c080c0c84c2ce04008842c1404801c22080200414160a3820e4010985886007020fcf8190985800e5304004321321801c1004008282d2700382002135185086007
  | 7, 4, 1 => 0x400432580990c00e040c064261604801c00531f804321300302008190983d5a0070882002190505886e0803804321611801c10ac02064260f00382008010c85af20070401db2010c84c00e5d0f00440130b001c108531064262a00382008130b1081e0070882008010c84ef0e0800cc0321321801c10015f0282c4300382002130e85086007
  | 7, 4, 2 => 0x400432130b60700e0502004321304801c220802004262a0a38200e19098581e0070401018193205800f7fbf010021909859c100400864277d0038fc02190985af80070400432135b90c00e0836804321315001c36040084c280900386c1004208642600704010021909dec00e1b04010cc1909801c0819098f01e0900382008010c84ef4007
  | 7, 4, 3 => 0x1e8200801050f000e080200704130b001d84080200414160038441004008642c387
  | 8, 0, 0 => 0x882008010c84c780080002008010c84c2c0e70006c100400864140073b02008010c84c54008478100219098581200804010021909858003380401308010c84c2c0080401002190985b060087782008010c84c3a00804004321351858860080d82008010c84c001580002008012b0282c0070d82204040086426008040107e010c84c3a0080401032130b0501e0080016408010c84c2c007
  | 8, 0, 1 => 0x21d004008642c00702574021909858120089902008010c84c2c00804010024b0c84c2c0080882008010c8282c008040130c010c84c2c00800020080109858280070411408010b84c2c0080400432130b10d320080d8100219098581200804010021909e142c00804006dc1909858860080411408010c84c2c00800044100400864261d70200432130b03c120080002008190b08c1e007
  | 8, 0, 2 => 0x3b0107e010c84c2c0080401002190985b120080002008010c84df00070401002135e0588400804011b2010985828008040107e010c858460080401002620c84c2c0080401100010c84c3a00800020021909858860070462008010c84c2c00804010a0010c84c2c0080006c100414064260070401032e5098581e008c382008010c84c2c00847810020c0c84c2c0080401002190985ada008
  | 8, 0, 3 => 0x401002190985b02008778200819098581e008040100219a904d6e00804364021909858860080882008010c84c540080400432130b10c0012804010021909858018b80d82008010c84c86008040107e19098581e0080421408800c84c2c0080882008010c84c2c14804010021909858018a80401002190985a4e0080002008310c84c2c0072e86c10040086426008088f410040086426168
  | 8, 0, 4 => 0x40100219c684c2c00804010a0010c84d740080002008010c8283a007043d40819098581e0080401003500c84c2c00804011001909858006380401002190985aa6008000441004008642c2370401002190987400158043d408010c858460080440808010c84c3a00804010021909858018c86b01002190985812008040057c19098588600804010021909859520080401002b00c84c2c008
  | 8, 0, 5 => 0xd82008010c960260080463808010c84c2c0080401032135e0581e00808822fc040086426168778220404008642c0080d82008010c84c0033800020084e0c84c2c0070401100010c858460083b020080109858280080401002190985a8e0080401002195e058460081e82008010c84c780080401002195e0589a0088702008010c84c2c0086102008010c84c2c0080004410040c84c2c0f7
  | 8, 0, 6 => 0x8d844100400864261680401002190985b260080464808010c84c2c0080421408010c84c2c0080002008010c8f046007040100219c884c2c008c802008010c84c2c0083b02002190985886008043a008010c84c2c008043fc0219098588600802006dc190985812008040110019098581e0081e82008010c8282c008040100219c784c2c00800020080110858280070882008010cb9426168
  | 8, 0, 7 => 0x14100400864260070006c10040084c280072e82008010c84c3a00808bbc100400864261680401002190b08c00158000200819098f01e0070401018620c84c2c008bf82008010c84c2c00804010024b0c8942c0080002008180c84c2c00704010021909a8c860080d8208a04008642600808820083f0086426168040132c010c84c2c0080465408010c84c2c0080401002190985801948
  | 8, 0, 8 => 0xd82008500086426008040055c190985886008cc844100400864261680411408010c84d5000808820091a00864261689906c100400864260081e82008010c84c540080401032130b03c0015804010021909874860080401330010c84c2c0080401002190985800638044080819098581e0080d820080125864260080401003970c84c2c008001d87e010c84c2c0070001002190985812007
  | 8, 0, 9 => 0x40107e010c84c780080401002190985b360080200432130b027340080401134010c84c2c00808820080109858280080401002190985a1400802364021909858120080401002190985ac40084782008010c84c2c0080200432130b024001280882008010cb0426168000200819050581e0070d8200801310642600808821ea04008642616804010021909874120080006c10010c84c86007
  | 8, 0, 10 => 0x40108e010c84c2c008088200880008642616804010021909858014680882002190985886008040100219098581e0082e82008010c84c5c00804010a0012784c2c0087782008010c84c780080d82008010c84d520080401002190985b3c0080882008010c84d781680002008010c8a8460070446008010c84c2c0082e821ac040084c2c008040133a010c84c2c00804010021909858019c8
  | 8, 0, 11 => 0x401002190b08c860080401002190985801a4800044100400864263c70401346010c84c2c00804010020c0c84c3a008d102008010c84c2c00800010027b0c84c2c007040100219d084c2c0082e82008010c85846008040107e010c8282c0080401002650c84c2c0080401002190985a06008d002008010c84c2c008000200801098f000127040133e010c84c2c008000200819098a81e007
  | 8, 0, 12 => 0x401032130b03c86008a882008010c84c2c0080882008010c84c2c15800020080105058001270411408010c84c3a0080401002190b08c120080401002190985af80080882204040086426168040134c010c84c2c0080401003a50c84c2c00800020e4040084c2c0072e8200819098581e0080014c100400864260070401002bf0c84c2c0080d82008010c958260080421408010c84cc2008
  | 8, 0, 13 => 0x435808010c84c2c0087782008010c84c540080d8210a0400864260080400432130b10d7a0080002008010c960260070401100010c84c7800804010024b0c84c3a00800044100400864141670401032130b03c12008040107e010c84c5400800020021909a8c860070401018192784c2c008043d408010c8282c008000200801980642600700020080109874280073b01002190985812008
  | 8, 0, 14 => 0x6c08010c84c120071e820080109858280080401033ab098581e008020055c1909858120080401100010c9902c0080400433aa09858860080401003a90c84c2c0080d82008010cd48260080d82008010c93c26008040100219052f02c008d402008010c84c2c0080401002620c84c3a008000200219098748600704010a0010c84c3a008d382008010c84c2c0080440808010c84d8a008
  | 8, 0, 15 => 0x2e8200801098580012804010021909874003b804010da010c84c2c0080401002190985801ac80002008010c84d3e007040100219098f0001583b02008010c84d260080401002c70c84c2c00800044100400864262a704010020c0c858460080440808010c84c780080d82008010c84c00638040108219098580015804010021909a8c2c0080401100010c8282c0080421408620c84c2c008
  | 8, 1, 0 => 0x401002190985b5c0080401032130b03ee4008042b008010c84c2c00804010021909858761280002008010b08c2800700020087c0c84c2c00708974100400864261680400432130b050860080401003ad0c84c2c00804010c41909858006380002008800c84c2c6370411408010c858460084786c100400864260080002008010c82878007040101819098581e0081e82002190985886008
  | 8, 1, 1 => 0x2002190b08c8600704010a0010c858460080882008010c84c2c098d782008010c84c2c0080002008130b0501e0070d82008010c84c1e0080401082010c84c2c008b782008010c84c2c0080002002650c84c2c00704010024b0c858460080882008010c84c2c438041140819098581e0088f02008010c84c2c0080401100010c84c5400804010021905058001580881002190985812008
  | 8, 1, 2 => 0x40100219098a8001580401002190985a7e0080200432130b02401b2804010c419098581e0080d820095d00864260080440808010c84c5400804010021909ec42c0080002032130b03c860070002008010b84c2c00704010a019098581e0080426008010c84c2c008040100352098e82c008046c008010c84c2c008040109619098581e0080002008010c84d520070401002620c85846008
  | 8, 1, 3 => 0x401140010c84c2c0080435808012b04c2c008040100219098f0860080401002be0c84c2c008040107e010985828008046cc08010c84c2c0080002008010c828540070400432130b10dfc0080002008012504c2c0070401002190b08c003b80401002130b050012c8040100219098592e0082e82008010c84c78008000207e010c84c540070421408010c84c3a0080002008014484c2c007
  | 8, 1, 4 => 0x210a620c84c2c0070d821ac0400864260082e82008010c8282c0080401002190987400638040100219098f012008088200801060642616800010021909874120077782008010985828008da82008010c84c2c0080017408011004c2c0070401032130b03c003b8040116019098581e0080401002190985b680080401002190985b340080400432e50985886008040100219a904c3a008
  | 8, 1, 5 => 0x40103256098581e0080004410040084c2c147040136c010c84c2c0080401002197284d780080401002280c84c2c008043d40801098582800804010024b09858001284782008010c84c3a0083b020087c0c84c2c008088208a0400864261680401002130b0527800877820021909858860080401002190505886008000100219098255a0070401168010c84c2c008040fc02190985886008
  | 8, 1, 6 => 0x8820085000864261680401002135e05828008c384410040086426168040100219098741e0080421408010c85846008043d4021909858860085302008010c84c2c0082e82008010c84c540080200432130b0501200808820080125864261681e810021909858120080401032130b51c1e0085102008010c84c2c008040100219098580134804010021905058120087782008310c84c2c008
  | 8, 1, 7 => 0x4012ba010c84c3a008040100219098a8120080002008010c8842c0070d8200801b7064260080401003b90c84c2c008042140819098581e008040100219dc04c2c0080401100010985828008040100219098a8860082e8203c010c84c2c00804010020c0c84c780083b02008010c84c2c00808820080131064261680401002190985b6e00804011fe010c84c2c0080004410010c84c2c437
  | 8, 1, 8 => 0x401032130b03c006380001032130b03c1200704010020c0c8282c0080420002190985886008000200801098f0280070882008010c84c2c3b80d8200e010c84c2c008040103352098581e0080002008011204c2c00704010324f098581e0080401003ba0c84c2c0080401002190b08c006380411408010c84c78008b786c100400864260080400432135e058860080001002190b08c12007
  | 8, 1, 9 => 0x61044100400864261680401002620c84c78008046f408010c84c2c00800021ac012b04c2c007000200219098f08600704010a0010c84c780080411408010c8282c008088200801a8064261685882008010c84c2c0080401002130b050001580401378010c84c2c008046ec08010c84c2c0080006c100400864260074782008010c85846008044080801098582800804010024b0c84c78008
  | 8, 1, 10 => 0x4010020c0c84c5400804010024b0c8282c0080401002190b08c1e0080400432130b10c001580d82008010c84c00128040100e010c84c2c00804408021909858860082e82008010c9dc2c0080882008010c9582616877820095d008642c0080023c080c0c84c2c0070200432e509858120080435808010c84c3a0080002008010505828007040137c010c84c2c008478200819098581e008
  | 8, 1, 11 => 0x411408010c84c5400877810021909858120080401032130b03c014680d8200819098581e0080434c08010c84c2c0082281098010c84c2c0080401002620c8282c008040100219098f0003b8b502008010c84c2c008000200219050588600704010a0010c8282c0080882008010c84c2c0080401002190985ad20080401002190985b7e0080d82008010c858460080d82008d90086426008
  | 8, 1, 12 => 0x7a810021909858120080882008010cd482616804010021905058003b80882008010c93c261680d82008011406426008bf84410040086426168e102008010c84c2c00804012ba19098581e00804010024b0c84c54008b982008010c84c2c00804010021909f042c0080002008010c85870007000200801098a8280072e82008010c84c2c0e8088210a040086426168040100219e004c2c008
  | 8, 1, 13 => 0x2008010c84d460070882008010c84c2c638040103220098581e0082002008010c84c2c0080401002310c84c2c0080401002620c84c540082e82008010985828008000200801098e82c0070004408010c84c2c0970401386010c84c2c008000200219098a88600704010a0010c84c540085106c100400864260080401002190985801b281e810021909858003b800020089a0084c2c007
  | 8, 1, 14 => 0x220002190985812008040100219098a8003b80421408010c84c78008043580819098581e0080401002130b0501200808a3c100400864261682e820021909858860080200432135e05812008040fc02192b04c2c0083b06c100400864260080401002190985801c480200432130b026280080401002130b050860080435808010c858460085306c100400864260080400432130b10c01808
  | 8, 1, 15 => 0x5886c10040086426008000200e010c84c2c00771820021909858860080421408010c8282c008040100219098f0006380d82008015706426008000100219098f0120070886c100400864261680882008010c84c2c0f80400432130b10c12008040100219a904c7800800021580400864260070002008010985884007040100219d504c2c0080471408010c84c2c0080411402190985800158
  | 8, 2, 0 => 0x2008012584c2c1270882008010c88026168040100219050580063804012dc19098581e00800010021905058120070d820080700864260080401003c60c84c2c00804010020c09858280084782008010c84c7800808820095d008642616804010021909859a00080200432130b0240015804010024e0c84c2c008810100219098581200804004c41909858001581e82008010c84c2c008
  | 8, 2, 1 => 0x40100219a904c540080002008502784c2c0070401392010c84c2c0080401002190985b900084782008010c8282c0080002008a00086426007040100219098f01e0082e820084e0c84c2c00804004181909858860080401002180c84c2c00802200027b0c84c2c0080471c08010c84c2c00804114080109858280080886c100400864260080421408010c84c54008a884410040086426168
  | 8, 2, 2 => 0x40100219e584c2c0080002002130b0508600704010a001098582800804011b2010c8584600804010024b0c84dee00804012ba010c84c78008040100219098a8006383b02008010c84c3a008042600819098581e00800000100400828780060411402190985886008000100219098a8120070472808010c84c2c008000200819098581e00704010024b098582800808821ac040086426168
  | 8, 2, 3 => 0x8d82008010c84c2c0080200432130b10c1200804010021909858012c804004c419098588600804140021909858860084782008010c84c540082e8100219098581200804011b219098581e0080401032130b03c0012804004961909858860080401032130b03d2e0080d82008010c8282c008040100219098596a008040100219050581e00804010021909859fc0080401002620985828008
  | 8, 2, 4 => 0x40100219e804c2c00804010021909858000e80d82008280c84c2c0080400432130b10c003b80401002130b0539e0080400432130b604860084296408010c84c2c00800020088a008642c007088200801b706426168040100219098a81e008e702008010c84c2c0080435808010c84c780080200432130b0279a0080473008010c84c2c0080411408010c84c2c1580401002130b050003b8
  | 8, 2, 5 => 0x1741004008282c0073b0200819098581e0080d82008010c84c280080882008010c84c3a00800044100400864261670d8f4100400864260080435808010c8282c0080006c100700864260073b02008010c858460080401002190985a7800804010021909be02c00804012ba010c84c54008cc82008010c84c2c00804013a2010c84c2c0080411408010c9d42c0080401234010c84c2c008
  | 8, 2, 6 => 0x6c100400864460070435808010c84c540080401100010c84c2c0080435808010c9b82c00800020080700864260070411408180c84c2c0080882008d9008642616804010021909f4c2c00804214080109858280080882008010c84c2c128b082008010c84c2c00804010a0010ca042c008040103c010c84c2c0080474808010c84c2c00804004325609858860080420002650c84c2c008
  | 8, 2, 7 => 0x40100219ea84c2c008040043352098588600804004324f098588600802004961909858120080401002130b050006380006c10040c84c1e007040115c19098581e0080001002130b050120070002008410c84c2c0070401100014484c2c00804214021909858860080401032130b03d5e00804010035209858280082281002190985812008ea02008010c84c2c008000f408010c84c2c3b7
  | 8, 2, 8 => 0x401002130b0533c0080401002190985801d68088200819098581e0080002008010c84da200704010027c0c84c2c0080d82008010cb94260080401100010c84c2c6380882008010c858460080400432130b10c00638000208a010c84c2c15702004c419098581200847820080109858280080401114010c84c2c0080000432130b10c1200702140021909858120080401002190985800158
  | 8, 2, 9 => 0x400432130b03c860080001098010c84c2c00704013b4010c84c2c008b98200819098581e00804013b2010c84c2c008040103213e08581e00804011b2010c8282c0087786c100400864260081e82008010c84c3a0080401003d80c84c2c0080d82008010985828008041c808010c84c2c0080401002130b0501e0080401002190985801d78089d8100400864261684782002190985886008
  | 8, 2, 10 => 0x2e82008010c84c2c0080401100010c84d9a00804574021909858860080435808010c84dec00804011000c0c84c2c0080002008010c874460070004436080200432137020043256098581200808820080157064261680002008280c84c2c00704013b6010c84c2c008000203c010c84c2c0070d821ea04008642600804010021909858018080d8200219098588600804012ba010985828008
  | 8, 2, 11 => 0x1e82008010c858460080401003de0c84c2c0080d8200880008642600842810021909858120080401002190985b9a0080421402620c84c2c00804358080109858280080477408010c84c2c00804004322009858860080d82008010c84d780080401002190985886008000200819098741e0074b02008010c84c2c008ee02008010c84c2c0083b02008010c84c780080000010070086426006
  | 8, 2, 12 => 0x2e82008500084c2c008040100219d584c2c0080200432130b0240063800020080109a7c280071e8200819098581e00804010021909f842c0080002008010c84dd2007f002008010c84c2c0080440808011204c2c008020043352098581200804358021909858860080477c08010c84c2c00802004324f09858120087182008010c84c2c0083b02008010c8282c008
  | 9, 0, 0 => 0x40100219098581e0084782008010c84c2c00804010021909858006380001002190985812007040100219a904c2c0080401002192784c2c0080421408010c84c2c0080401002192b04c2c00804010021909858003b80401002620c84c2c008000200219098588600704010a0010c84c2c00804010024b0c84c2c00800020080109858280070411408010c84c2c00804010020c0c84c2c008
  | 9, 0, 1 => 0x2008010c8584600704010021909858280081e82008010c84c2c0080002008010c84c3a0070882008010c84c2c0080006c100400864260070401002ae0c84c2c0083b02008010c84c2c00804011b2010c84c2c00804010021909858001280002008010c84c2c00704010036e0c84c2c0080435808010c84c2c0080401002191004c2c00804012ba010c84c2c0080d82008010c84c2c008
  | 9, 0, 2 => 0x40100219098581200804010021909858860082e82008010c84c2c0080002008010c84c540070002008010c8282c00704010021909858001580440808010c84c2c0080002008010c84c780070401100010c84c2c00804010021909af02c0080004410040086426167043d408010c84c2c0087782008010c84c2c008040107e010c84c2c0080401002197284c2c008000200819098581e007
  | 10, 0, 0 => 0x2008010c84c2c007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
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
  | 0, 0 => 0x198660000ffff0000076b400000000000001e001e001f0077ffffc000038063ffffffff1c0dd00007ffff80007fff80001fffe00000000000000ffff00000703400000000000001e001fffff0077c0003ff003ff800003fffcfff0e7ffffffffffff80000000000000
  | 0, 1 => 0xffff003ff001fffff0000c003c7ffffc0701f038000000000000000000000000003c3c3c003e00ef800000000000000007fff800000fffffffffffff0000fffff8fcbe0000000000001e001e001f0077c0003ffffffffc00000000fffffffff8000000007fffffffe00000
  | 0, 2 => 0xfc00e0380f81cff0000003f83c1c718330cdccb5999999990ed6e80003ffffc0000000000000000001ff8fe3f83f1807f807f803e0003f01e0780783f0f0f0f0f873bff801c0701f038000000000000000000000000003fffffffffffff800000000700000007fff838018
  | 0, 3 => 0xffff00000e018cc00cc008703740001c07000001fffe00007f078071cf99e646694cccccccde2522fffff33ccffff80007ffffc4a5fffff19866e65affffffffc76b75c00000001c031ffff98010e06ebf00380e03e073fc03fc03fe0ff80007fe007ff0000000001ffe00
  | 0, 4 => 0xfff99ffe50000ffff3ffcba0000330cdcc800001fffe0ed0600fc0781e01e0fc003c003e00ef8000701c000007f8078007fc1fffc0fe1f87f87c0f0f0f0f078c400000000000001999800000e06800ffc7f1fc1f8fc3ffc3ffe1feffe000000000007f807f80600000
  | 0, 5 => 0x3ff001f0000ffff0003c7c71800001c031999999990e06e80003ffffc7f9c00000000e3f2280000fc0073e000007fff9fbc1c0000000000000ffff00000000000000330cc0001999800000ed6800003ff1980003fffc0000fffd000000cc00732000007fff83b418
  | 0, 6 => 0x1986600000000000007680000000000000000001fffe00000000006619b9900000333301da0c7e00701c07c0e7f807f806381baffff19866e65a000000000000000000000000001fe0000000e06800000780001e000003fffce1c0e7fff80033000d7fff80006001a2
  | 0, 7 => 0xffff000000000007e03f0fc0f07e1e1e1e1f0e77ffffffffffffffffffffff00000700000000700c660066004381baffff00000000000000000000001f801c0701f039e001e001f0077c0000601800003c3c3c003e18effe00701c07c0e0780078003c020
  | 0, 8 => 0xffc000000ffff00003ffc000001ffffe00000001ffff80007fffffffffffffffffc0000ffff07fff8fc3f73ed80000000000000ffff00000ffff0000ffffc0003ff801c0701f039980198010e06e80003fffffff800003fffcfff0e7ffff01c000007fffffffffc1e0
  | 0, 9 => 0xe0000f8000000ff003f80380001c0001f0000001fffe7f00700fc0781e01e0f03030302018cd7fff8000000007fff8000000000fffffffffffffff00ff00ff83ffc00000001c031f801f801fe07fc00007e1f80003fffc0000fdef001f80c0300301787878787c31df
  | 0, 10 => 0xfffff000f803be0001c07000001fe0000007f0783fffc00ffc007c0003fffcfff0e7e000fe3f83f1ff807f80603e00ffff198660000ffffffffc76b41f801f37cdf039fffffe01ffd7fc0000000000003fc03c003fc0fffe007ffc07ffe7f807fffffffff
  | 0, 11 => 0x19866000000000000000001f801c0701f039fe0000000e0683ffff80e03e073fffffffffe0ff80007fe00732000007fff9ffe18ffff00000ffffcc00ffffc7037e07ffc00fff00601fffe007f00700000000000003fffffffc000007e0000000700c7f807f806381ba
  | 0, 12 => 0xe00000000e018cccccccc876b740001ff801ffc00001fffe0ed0600003ffffc000000000000fff0001f80f03c03c1800078781c381c0000ffc00ffe0000000000000000001ff8000000000000007ff80000006619b9903333333301dadc7ffffffffffffffff800003b5a0
  | 0, 13 => 0xe6799ffff000000003894be00003c0f00001e1e1e001f0e77c0000781e00003fffc0000e1ce07ffffcdf37f2f0000000000000003f01e0780783f0f0f0f0c063340001f3001fc800001fffe7fd0700e0060180180bc303c303e18ef80007fe007ff00000000003b400
  | 0, 14 => 0x3f0000000000f0f0f0f0f803bfffffffffe0001ffffffffffff800fc0781e01e0fc3c00000e1ce001f80f03c03c1f8780000003180fc0000000f81ccc00ff00c7037ff801c0701f039fffffe01ff07fc0003ff19bff83fffffffcfffde00000cc0000000000000003b400
  | 0, 15 => 0xffc66ffe00000ffff3ffc39fffe0000000019999999900000000006619b9903fffffffc1dadc00007fe00000000007fff9ffe00ffff0000000000000ffff00000007ffc07000fc7fe0001fe7f0780000000003fffffffc00000000ff00000000700c66007fffc381ba
  | 1, 0 => 0x3ffffe0ffffffff0003f9fffe3f8fffffe0001ffff80f87c0003fffffff83fffffffcffffe00007fe007ff07fff80006001e3e38c000000000ccccffff800001f80000001c031fe01fe01fe07fc0000780001e03c003c3c3e1ceffffffffffffff80007fff9ffe1c
  | 1, 1 => 0xffffffc00ffe0fffffffffffc39fffe000000000000000007ffffc00006600000000003fffc1da007e00701c07c0e007f807f803e0000001fc7f07e3fffffffffffffe07e03c0f00f07e1e1fffff0e77ff00380e03e0700003fc00fe00e7ffff33ff8cdfffff80007c4be7
  | 1, 2 => 0x3ff0000ffff00000003c1ffffc0701f039ffffffff8000000000000000003c3c3c3c3e1cefffff800007fffffff80001fffe0e38c198660000cccccccc876b41ffffff800003e00000001fff80f8e3000003996b300333321c0dd7fff8cc33732d7f807f806381ba
  | 1, 3 => 0xe3ff1fc7fe7fbccffccff877f740001ffffe334bfffe00007fff9400007f1fc000333fc00001dfd001ff8fe3f83f18066006600340003ff1e0780783f0fff0fff873bff801c0701f039fe01ffffff07fffffc0000000000003ffff000007ffffffff800fffff80007fffe3
  | 1, 4 => 0xe38c1fc7fe7fbcccccccc877f75ffffff8cdfff5fffffffffffefbfffc000000003ffffffff0000ffe07f0fc3fc3e06060606038420ffff19866ffffccccffffc76b7ffffff37cdfcbdffffffffffd7ff8e307f19b9feb333333fe1dfdd71c60cc33732d66667fffc3b5ba
  | 1, 5 => 0xfc0000380001cff000000c003c7ffe1fc7f1ff3fffe1ffe1ffe7fc00006619b9968000000001dadd71c60cc33732d7fffe66643b5ba1c00e678019a43300333378948a0001ff8000000000000007ff800000399e64669400000000e2522f1c60cc33732d6666000003b5a0
  | 1, 6 => 0xe38c19866e65ac0c0c0c0806335ffffffffff03800000000000003fffc00fffffffffffffff000ff80007ffff80007fff8000000000ffff003ff001fffffffffc003ffc718330cdfff59999ffff0ed6fbfffffffffffffffffffff1dadd7ffff01fffc0fffffff807fc1ff
  | 1, 7 => 0xffffe0380f81cff00ff00ff83ffffffc0701fffffe01ffffff07fff00000003e0700003fc030000ffffffffffffffe666666643b5ba0000ffc00ffe00000f0f03ffc39c00033001ccb1980199990ed6e80003e6f980003fffc0000ffaf000000000000007fffffffffc1ff
  | 1, 8 => 0xfffffffffffff000000003ffc01f801c3f0ff0381e1e1e000f18800e0066198180b333303021dadd01ff8fe3f83f1f87878787c39df0070e679901813333303078948bf801c0701f039fffffffffffffc0000000000003fc03fc03fe0fff1c60fe3ff32d667fe66643bfba
  | 1, 9 => 0xe00000000e018cc00cccc870375f81fc3f0ff0f81e001e000f00838e306619b9968000333301da0c0e39f01c00c0219999999bc4045ffff003ffffffffff0000c003ffc700300c1cc35998199810ec6e80ffc7f1fc1f8c03fc000001f0000007ffff80007f8000001fffe0
  | 1, 10 => 0x3f01e0780783f0f0fffff873bff801ffffff039fffffe01fffffc0000661980000000000001da000e39f33cc8cd2800019999c4a040000fffffffe0ffff00003fffc1fffe3f0fdcfb7999999990ed6e8700380e006010cc00cc01e202280000000000007fff80006001e3
  | 1, 11 => 0xffffe03801804fffffffff8808bc718330cdccb5ffff99998ed7ec0003ffffc1f8ffffc0000ffff07fff8ffff83ffffff8000603fe30000fffffffff000000003fffc00001ff801fffe0001fffe7ff87f8e33ff19bffeb3333fffefffdf01f80fe3f83c1807f8078003e00
  | 1, 12 => 0x198660000cccc0000076b400000330cc00019999fffe0ed6838ff07e1fb9f6ff3f3f3f3fdeff8000733cc8cd299999999bc4a45ffff00000ffffffffffffc0003e0001ffffe0001fffe00000ed6800003ffe000003fffc0000ffff001ff8f03c03f1f878787ffc39df
  | 1, 13 => 0xffff1e0780783fffffffff873be07fe3f8fe0fc6000001fe00f8000fc07e1f81e0fffffc3c3fdefff1c60cc33000d6666000043b5a20000fffff0000ffff00003f83c00001ff801f0000001fffe7ff870000399e640000cccc0000e252001f80f03c03c1fffff8787c39df
  | 1, 14 => 0xe38c19866e65acc00cc00870375c000330cdc031999998010ed6eb8e33fffff996bffff3332ffffd01f80fe3f83c1f87ff8787c3fdf0000fffff0000ffff0000387381c7fe3f8ffcff7999999990ed6eb8ffc6619b9fef333333fe1dadd00007f0007fc000007fff9ff81c
  | 1, 15 => 0xffffffc00ffff0000fffffffc3e000000001ffc00001fffe000073f00380e03e073fffffffffe0fffffffffff800fffff80006001e31c73e679919a53030303078108bc7fe330cdccb599ff99ff0ed6e8000000003ff800003fffcfff0e7fff8cc33732d6666666643b5ba
  | 2, 0 => 0xffff00000ffff0000ffff00003800000000000000001fffe7ff8738e306619b996b3333ffff1dadf80007fe007ff0000066661ffe180000000000000000000003ffffe07e1ffffe0f07ffffe1e1fffffc0003ffffc0003fffc0000fff0001f80f03c03c1fffff8787c39ff
  | 2, 1 => 0xfc0fe1f87f87c0f0f0000078c41ffffff8000001fffffffffff803fffc6619b996bc3c3c3c3018cd0e39f33cc800019999999bc4a4003f01e0780783fffffffff873be07fe000000fc6000001fe000003fffc6619b997f333333331dadd81ff8fe3f83f18000007f803e00
  | 2, 2 => 0xffff19866ffffffffffffc76b7ffffe00000003fffffffff80000ffffc6619b99680003fffc1da0c0000701c07c0e000000001fc1fffc0fe1f87f87c00000f0f078c01fffe00001f0380001ffff80007ff03f87e1fe1f03c3c00001e3107e07f0fc3fc3e0000078783c620
  | 2, 3 => 0x3f01fc7807e3f0f0f0fff87fbffffe007fe003ffffffffffffffc0fc3fffffff8c00000000000007fff8003c0001ffff80006001c30000fffff0000fffffffffffffe0000000000001fffe00007fff83fffc0000399680003ffff0000d00007ffff80007fffffff9fffe0
  | 2, 4 => 0x1fc7f07e300000000007c01c718330cdccb5ffffffff8ed6e80003ffffc000333300000fffd07fff8cc33732d7fffe66663b5bafc00e0380f81cff0fff0fff8ffe0001ffffe0001fffe0001ffff8f8ffc661ff996f33ff33321dadd7e00701c07c0e7fffff807fc1ff
  | 2, 5 => 0xfffffffff000000003ffc39fffe330cdffff999999990ed6ebffffffe03fff0000000000000001ff8fe3f83f1800000000000000000fffffffff0000ffff3ffc39f801c0701f039fe67fe67ff2fffffffffffffffc0000000001f0000007f1fc00007fff80001ff9e0
  | 2, 6 => 0x3ff1fc7f07e300f000f0007001ffffc3ffff0fffffe00018f1f8ffffc00e000073fffc0003000f180007fffffff0000000000000000000ffc00ffe00000ffff387039fffe3f0fdcfb7fffffffffef7ff8e300019b806b333330021c0dd7fc60cc33732d7fe67fe663b5ba
  | 2, 7 => 0xffff00000001f00000000c00007fffe330cdccb59999ffff8ed6ebf0006619b8063fffffc031dadd00000fe3f8000007f8000003e0003f01fc7f07e3f0f0f0f0f87fbe07fe3f8fe0fc601fe000000f803fe306619bf97b3333ff331dadf81f80cc3303017ffff87863b5ba
  | 2, 8 => 0xfffffffffffffffff0000c003c7fffe007fe003e000000000000000000000000003c003c3c3e00ef81f80f03c03c1f9f9f9f9fc7bdf0000fffffffe0000000003ffff9ffffccf320001fffffffff1290071cf99e646694cc00cc01e20228000733cc8000000000001c4a40
  | 2, 9 => 0xfc0019800e658ff00ffffc76b75c00000001c031999998010e06e80003ff003ff800003fffffff0f80000cc3300006666000003b5a0ffff000000000ffffffffc003c60001ff801ffc00001fe007ff873f003ffffffff0000000000000001f80f03c03c1f87ff87ffc3fdf
  | 2, 10 => 0xe38c19866ffffcccccccc876b7e38e7ccf32334a00006666f129178e306619b996b3f3f3f3e1fbdd01f80003c0001f87878007c01df03ff0007f000300ff0000000001fffffffffffffe1e1e1e1f0e77c0003ff003ff83fffffffffffff800000000000000007fff9ffe1c
  | 2, 11 => 0xfffffe3f8ff9f0000000000000007e0000000f07e001e1e1f0077c0fc3ff1e3ff8fc3c3fffffffefffff80000000fffff80006001e30000fffff0000f0f000003fff81fffe330cc0001999800000ed68071cf99e646694cccc0001e2522ffff8cc33732d7fff800003b5a0
  | 2, 12 => 0xffc0007800000ffff3ffc383801ccf32300866666600f12917f00380e03e073fc03fffffe0ff80007fe007ff000007fff9ffe00ffff003ff0000ffff0000c003c0000000000000001fe01fe00f803fffc00003fffffffffffffffffffff801ff800fffff80000001e0
  | 2, 13 => 0xfffffffffe65afffffffffffff5ff19f37cdfcbdff99ff99ffd7fc00000000000000003ffff0000ff1c60cc33732d667fe67fc3bfba0000e000000000000ffff3f8001ffffc0001f001ffffffffff0070000000ffc007c00000000000f1ffff800007fffffffffffe001ff
  | 2, 14 => 0xffc7fffe30000ffff3ffc380001fff0ffff80001fffe7ff8f00ffc781fc1e0fc3ffc3c3e1cef80007fe007ff000007fff9fc01cffff003ff001fffffffffc003c7fffe000000001fffe0001800003f00387e03e1f03c003c3c1e3107ffffffff83c180000000000000
  | 2, 15 => 0xffff000000000fffffffffffffe0000000000001ffffffff800003fe3c6619bf9fb33333f3e1dadd0000000007fff8000000000001f1c73e679919a5333300003894800001ccf32334066666666712913f03f80e03e0703c3c3c3c1e01000000cc3300006666666643b5ba
  | 3, 0 => 0x3f01e0780783ffffffffffffffffe1ffff1ffffffe1fffffffffc0003ffffc0003c3c00000e1ce071c67fe33732d666666665fffbafc0f00000f87c00000f0f000001f81fc0701f0f9fe01fe1fff07ffffffffffffffc0003ffff0000fffff800007fff80000000000000
  | 3, 1 => 0x3f0fffff0783f0f0f0f0f873be0001ffffff001fffffe007ffff3fffc781e01e0fc3c3c3c3e1ceff1c67fe337ffd00000000000000fffffffff00000000000000000007e1ff8f1ffc6000000000000000000000000000cccccccde252281f87fffffff1ffffffffffffff
  | 3, 2 => 0xffc00ffe00000ffff00000007e1ff8f00f07e1e1e1e1ffff7f8e33fffffffebfffffffefffff00007fe000000000000000000000000e1f87f87c00000000078c41fffffffffffffffff99997fffebffffffffffffff3f3f3f3fdefffffffffff80007fffffffe00000
  | 3, 3 => 0xfc00fff80fffc0000ffff3ffc3800003f8000fc0000001fe00f8038ff3ff1fbffeff3f3fffffffff81f87ffff83c1800000000000000000ffc00ffe00000cccc0768300001ffffe0000000000007fff838e306619b996bfffffffffffff80007fe330000666600001fffa0
  | 3, 4 => 0xffffffffffffffffffffffffc39f801fff01f039fe01fe01fffffffffffffffffffff33ff33ffafff1c67fffff32d00000000000000fffffffffffffffff0000000001ffffff8f1ffc7ffffffffffff7c0003ffffc0003fc000000fe0f07ffffffc07ffe7fffffffffffff
  | 3, 5 => 0xfffffffff0783fffffffffffffe00000000000001e1e1e1e0f18800003ff003e0000003fc00fff0e7fffffe007ff000000000000000ffff1e3ff079ffffff0f0f873fffffe3c0f1ffffe1e1fffff0e77fffffffffffffc0003fffc000007ffffffffffffffffffffffc1ff
  | 3, 6 => 0x1c7300399000533330000400083fffffffffffff9999ffff7ffefbffffff003ff83ffffffff000007e07801c3800e07878000000020fff0fffffff9ffffffff0fffffe0001ffffffffe000000000000000003ff003ff800003c3c0e1c0e7e007ffff80007fffff807fffe0
  | 3, 7 => 0x1c730000019a50000333340000a0001fff000001fe0000007fff83fe33ffffff97bffffff33fffffffffffe007ff000007fff9ffe1cffffffffffffffffff0f0fffffe0001ff801cc80000199987ff863fffffffffffffffc3ffc3ffcfffffffffffffffff8000001fc1e0
  | 3, 8 => 0xffc00ffe0ffffffff3ffc39f801fff01fff9fe01fe01ff07fff003ffffffff3ffffffffffffffe007ffc07ffe00000000000000ffffffffffffff0f0ffffffffbffffffffffffc1fffffffffffff3fffc66fff997fffff33331dafd81f87fe3c7ff1f87878787c39df
  | 3, 9 => 0x3ff00000000000ff00ff000001fffffffffffffffffffffffff800003ff003ff8000000000fff0e71fe7fffff3edfffffe7e7fffff0000ffc00ffe00000ff003f8039ffffffffffffffffffe01fffffff003ff003ff83fc03fffffff0e00007ffff80006666000003b5a0
  | 3, 10 => 0xfc00ffffff81c00000000000001fffe3c0f00f0600000000000003ffffffffffffc0003fc00fe00e7fffff1fc7fcffffffffffff9ffe38cffc66fffacccccccc876b75ffffffffe0001fffe00007fff83ffffffffffffffc03ffffffffffffffffffffffff807f80600000
  | 3, 11 => 0xfc00ffffff81cffff00003fffc00001ff8000f000001e1e07ff873ffffffffffffffffffffcffffe7fffffffffc0e7fffffffffffff0000fff80ffe0ff00ffff3ffff80001ff8f00001e1e000007fff03fe33fff9bfffbff33ffffffffffe007fffffc0e7f807f807fc1ff
  | 3, 12 => 0x38e33fffff996b333333321dadd7fffffffffffffffffffffc39df
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x924abdef74010ffff55551fff516921d5754d53ff401e001fa47fffffef7bdfddebffffffff7ffdd49257ffffa0087fffaaaa9fffe8924abdef74010ffff55551fff50db6bbea517fdfeaabfffff7ff7d2497ff003ff815557fffcfff4e7ffffffffffffd5555555720177
  | 0, 1 => 0xb6da003ff001faaaa0000c002c7fffffffffffff55555555c805dc9b41785e0aa3fc3c3c143e5cefa492caa004ab02aaaffff896e006db542108bfef0000aaaae000ae492094250551fe001e001f2477c0001aa6a9aa7c00000000b48ffffffcab2acab07fffffffe96e00
  | 0, 2 => 0xfc90eabaafa9fff00ff00ffa3ffc718731cdccb5999999991ed6ea492bffffd0042aaa80000900b001b78aa2a82b0007f807f802e0027f05e1782f8ff0f0f0f0f973bff921d5755f53f54015401c805dc0000000000001555555546ff442492dee007bb02aaaffff8ffe98
  | 0, 3 => 0xffffbdef7f77aeeaaeeaacf23752495ffffe8021fffeaaaa7fffa071cf19c646694cccccccdc2522b6daa10845ff780005555700057ffffbdef7f77affffffffdfff75e5957bdefc435ffffbaab3ffeebf243aaeabea7ffc03fc03fe8ffa492ffe007ff02aaaffff9ffe9c
  | 0, 4 => 0x4925ffd08ffe55555ffff3ffdbbb6df7bdefeee1fffffffe3ffee09fc1785e0be3fc283c283e48efda48755d5354fff807a807fd1ffd80fa1e87d0700f0f0f0f068c410410731cc8021999888881ed6a09ffd7d5f4bfbfc3ffc3ffe5feffe484010048007f807f80694000
  | 0, 5 => 0x4925955aa957f5555ffff12dec7c718731cdccb5999999991ed6e800010842022140000000080022a492ffe007ff02aaaffff9ffe9cdb6f956559560ffffffff12dc010410731cc8021999888881ed6a2492bffbdd0043fffd5554fffd42492dee007bb02aaaffff8ffe98
  | 0, 6 => 0x924abdef74010ffff55551fff51b6df2acab2ac1fffffffe25b8030c30e639b9943333333303dadc7e48755d57d4fff807f807fd1ffffffbdef7f77aaaaaaaaac402652001515448021fe00aa003f46a124977d002ff815557fffceff4e5b6d0017b800d55550000600122
  | 0, 7 => 0x924a956550000ffff555512dc016ff5ffffedf3ff5f5e1e1fae7fffffffffffffffffffffffdb7bbf04014451710d660066004791baffff956559560aaaaaaaac00001f921d5755f53ff401f401fa47fc9b41785e0aa3fc3c3c143e5cefec0050541680807800780034020
  | 0, 8 => 0x924affe554000ffff55553ffd112495ffffe802155540000480583fffffffffffffffffffffffffffffffffffffffd55555557201776db500000bfef0000aaaac0002ff921d5755f53fdc01dc01de47ff6dbffffffffc3fffffffcffffe7ffffffffeab87fffffffffffe8
  | 0, 9 => 0x4800ea800fa805500ff003fa138924bff801ffc0aaabfffe7ffa709fc1785e0be3f83838383a58efffffcab2acab07fffffffe96e00fffffffffffffffaaffaaffa3ffc920d5355d53ff801f801fe47fe492bffffd0043fffd5554ffff413f82f0bc17c7f87878787cb9df
  | 0, 10 => 0xb6dadf77d2a8ffffff555fbffbf2001d57548021fe00aa007f47a2db6800ffc007ffffd55576fff5fe484010048007f807f80694000ffffbdef7d570ffffffffdfff51fdb5ffffff53ffffffeabfffffed243aaea9aa7ffc03d403fe8fffedafffd57fffffaaffffffffff
  | 0, 11 => 0x924abdef74010aaaa0000040241f921d5755f53ffe01fe01ff47ffffffffffffffffffffffffffffa492ffe007bb02aaaffff9ffe98edb5288a2ffffcc00eeaacf237e9495d50abf500ab55fe007f42736dbe559565583fffffffc4b7007e4854551790d7f807f806fd1ba
  | 0, 12 => 0xe080288a2e21acc44cc448f6b74924bff801ffc0aaabfffe7ffa72492bffffd0043fffd5554ffff413f82f0bc17c7f87878787cb9df4925ffc00ffe00000aaaa2400280001ff8008000aaaaaaaa7ffa230c30e639b9943333333303dadc7ffffffffffffffffffffffffff
  | 0, 13 => 0x421082a8f000000002000ae4da0bc2f0551fe1e1e0a1f2e77e492b7ddf40003fffd5554effe47ffffffffffffd555555572017727f05e1782f8ff0f0f0f0f973be924bff801ffc0aaabfffe7ffa709e41685a0ba3fc303c303e58efa492ffe007ff02aaaffff9ffe9c
  | 0, 14 => 0x27f05e1782f8ff0f0f0f0f973bffffffffffaae1ffffffffffffa09fc1785e0be3fc3c3c3c3e5cef93f82f0bc17c7f87878787cb9dfec90288a2fa9fcc00ee00cf237ffdb5ffffff53ffffffeabffffff6dbfffbdfffc3fffffffcfffde00005ee0020002aaaaaaa8ffe88
  | 0, 15 => 0xdb6fffef7fff0ffffffff3fff79ffff2acab2ac1dddddddd8490036dbef7bdfddc3fffffffc7ffdc2492ffe006ab02aaaffff9ffe88ffff956559560ffffffffd2dc01224bd57548ae1fe00ab547f47a2492a55954aa3ffffd55544b70bf4d2dee517bbd6eaaffffcfffba
  | 1, 0 => 0xdb6f003ffbff0aaaaaaaa0002e8db6a000017fde0001555580005f6dbffffffffc3fffffffcffffe2492ffe007ff000005555120014ebad954449560ddddffff92dc01f921d5755f53ffe01fe01ff47fc96c1784a0be3fc143c3c3e5ceffffffffffffffffffffffffffff
  | 1, 1 => 0xffffffe55ffe0fffffffffffd39ffff2acab2ac1555555559242212496f700355815557fffc7ff447e48755d57d4fd52ad52af22f770000000000000555555551bfd10dfebbeaf17fdfebebfffff7ff7ff243aaeabea7ffc03fc03fe8ffdb6d211ff844fd5550000700167
  | 1, 2 => 0x924a003ff0010aaaa00000002c1fffffffffffffffffffffedbddc9241284a0aa3fc143c143e5cefb6da800005ff7aaaaffffedfe9fe38c398e6c450cccccccc8f6b504921ff800801eaaaaaaabfffa2f8610a228b996b300332223c8dd7fffdef7bfbbd7fd57fd56fd1ba
  | 1, 3 => 0xe3ef3dcf7e77accffccff8f7f752495ffffe912bfffeaaaa7fffb60928f73dd004333fd11543dfd401b78aa2a82b00077007700240027ff5f57d2feff0fff0fff97fbffb6bfff55fffffeabfffffffffdb6d40000255800002aaab000005b6d7ffffa00fffffaaaaffffeb
  | 1, 4 => 0xe38c398e6e65acccccccc8f6b75ffffffdeffff5fffffffffffefbfffe559565583ffffffff4b7006c07d0f43e83807070707030420efbd398e6ffffcccceeeecf6b7ffffffffffffffffffffffffffff8eb4f739b9deb337733fe3dfdd75d6dee737bbd6eeeffffcfffba
  | 1, 5 => 0xb490003aa001faa000000c002c7ffe1fd7f5ff3fffe1ffe1ffe7fc0000a2289886800000000348dd79e75ef7bf32d7fffeeeecfffba1c31c670819a53311333370948a924bff801aac0aaabfffe7ffa2000010842022140000000080022f1c61cc73732d6666666647b5ba
  | 1, 6 => 0xe38c398e6e65ac8c8c8c88d6375fffffffffffff55555555c805dffffc00ffefffeaaaaaaab000bbc9257ffffa0087fffaaaa9b6f60b6da003ff001faaaa0000c002c7d75a731cdfff59999dddd1ed6fbffffffffffffffffffffffffffff6d755fffd4fffd57f807fd1ff
  | 1, 7 => 0xfffffffffffffffaaffaaffa3fffb6bd5755fffffe01ff55ff47fdb24000002ea3c0002a8030000bffffffffffffff777777777b5ff4925ffc00ffe05555ffff3ffd39c30873145ccb5988999991ed6ea492bffffd0043fffd5554ffff400000000000002aaaaaaa8dfe88
  | 1, 8 => 0xfffffffffffffffffffffffffffb01543d0fa0201e1e1e0a0d18828e20e6399986b333313123dadd13ffafabe97f7f87d787d7cb9df1472c671909853333313170948bf921d5755f53ffeabfeabfffffc0000000000001540154006e84471e71ee7bf32d667fe66ec7bfba
  | 1, 9 => 0xe184398a2e65acc44cccc8f6b75b01f43d0fa0e01e141e140d00838e30e639b996b333333323dadd0e39e338c8cd299999999b84a45b6da003ff2a9faaaa0000c002efc700711c5cc35998199811ec6e80dbc55154158003fc03fc0170049257ffffa0087fffaaaa9fffe8
  | 1, 10 => 0x27f05e1782f8ff0f0f0f0f973bffdb5ffffff53ffffffeabfffffe0820e63990043333111103dad40e39e338c8cd299999999b84a45db6fffffffff0ffffffff3ffff9fffffffffffffddddddddded7fc704308c206214cc00cc01c2022800000000000000000000000000
  | 1, 11 => 0xffffd775d9de5fffffffff2dc8bc718731cdccb5999999991ed6ea492bffffd0043fffd5554ffff45b6d001ff800fd555000060016300006a9aa6a9f000000002d23fe924bff801ffdeaaabfffe7ffa7faeb7ff39bffeb7777fffefffdf01b50aa2a8280007f807a802e00
  | 1, 12 => 0x924abdef74010eeee44440f6b51965b7b9cdaae1bbbbfffe3ffea39ff1fe7fbbf7ff3f3f3f3fdeff800021084044288888888984a45ffff95655bfefffffffffd2dc2f2495ffffe8021fffeaaaa7fffa2492bffffd0043fffd5554ffff413faaf0bc17f7f878787d7cb9df
  | 1, 13 => 0xffffdf77dbfeffffffffffbffbe024a000000ac000000154000002dfebffffdbe7fffffd7d7fffffd1441cc73200d6666222247b5aa924afffff4010ffff55553fffd0924bff801ffc0aaabfffe7ffa70410b19c640000cccc4444c25205bfd6fbbe97c7fffffafafdffdf
  | 1, 14 => 0xe38c398e6e65acc88cc888f2375c510731cdc435999998891ed6ebcf3bfffff996bffff7776ffffd13fd2fabe97c7f87ff87afcbfdf924afffff4010ffff55553fffd1c7de7b9efcef599dd99dd1ed6eb8eb4e639b9deb333333ba3dadd2492ffe007ff02aaaffff9ffe9c
  | 1, 15 => 0x6db5ffc00ffef5555fffffffd3e924a000017fc000015554000053f243aaeabea7ffd57fd57fffffdb6d7ffffa00fd55500007201631c73c671919a53232323270108bc7de7b9efcef599ff99ff1efee9249400002ff815557fffc6ff4e7fffdef7bfbbd7777777767b5ba
  | 2, 0 => 0x6db500000bfef0000aaaac0002e924b2a8012ac0aaabfffe37fa238e30e639b996b333333323dadd2492ffe007ff02aaaffff9ffe9c0000000000000000000000921116ff5ffffedf3fffffebebfffffe492bffffd0043fffd5554ffff413f82f0bc17c7f87878787cb9df
  | 2, 1 => 0xd80fa1e87d0700f0f0f0f068c41ffffffcabaac1fffffffffffa23fffef7bdfddebebebebeb75cdd0e39e338c889019999999b84a4027f05e1782f8ff5f5f5f5fbffbe024a000000ac0000001540000039e70e639b997f333333333dadd81b78aa2a82b0007f807f802e00
  | 2, 2 => 0xffffbdef7ffffffffffffdfff7fffff2acab2adfffffffffa5b80ffffef7bdfddebffffffff7ffdd0000354d5354f800000001691ffd80fa1e87d0700f0f0f0f068c40db6a000017fde0001555580005e402882a1d00402828000010010240290441683800000505020020
  | 2, 3 => 0x27f55f5782feff0f5f0fff97fbf6db4007fe003ffffeaaabb7ffafffffffffffffeaaaaaaab900bbdb6d001be8007d5550000600143924afffff4010ffff55553fffd00000000000000aaaaaaaa37fa21b6d400002dda80002aaab000096db7fffffeab87fffffff9fffe8
  | 2, 4 => 0x1c718731cdccb5bbbbbbbb3ffeea492bffffd0043fffd5554ffff47bef1cd7bf32d7777666667b5bafc90eabaafa9fff05ff05ffafff2495ffffe8021fffeaaaa7fffa38f38e63df996b33bb33323dadd7e48755d57d4fff807f807fd1ff
  | 2, 5 => 0x6a9aa6a9f000000002d23ffdf7a731cdffff9999dddd9ed6ffffffffffffffeaaaaaaab900bb81b78aa2a82b0005500550000004925ffdaaffff5555ffff3ffffff921d5755f53ffe23fe23ff6fffffffffffffffeaaaaaaab900bbc9257ffffa0087fffaaaa9fffe8
  | 2, 6 => 0x36f15455056000fa00fa0050016db4417fe803f5554000188058edb6800ffc007eaaa80003000b1edb7ffffffff8555555551201744925ffc00ffe05555ffff3ffd39fffffffffffffffffffffffffff8a20a239b886b322330023c8dd7fce5cd737b2d7fe67fe66ff5ba
  | 2, 7 => 0x249000000000f00000000c00007df7a731cdeef59999dddd9ed6ebfb6af7bdfc86bfffffd577ffdd01250aa2a8000007f802a802e0027f05e1782f8ff0f0f0f0f973be0494000aa000001540000000003be70e639bfb7f3333bb333dadfdbfd5ef7bb38d7ffffafaefffba
  | 2, 8 => 0xfffffffffffffaaaaaaaae402ef6db4007fe003f5554000180058c96c1784a0be3fc143c3c3e5cef93f82f0bc17c7f8f8f8f8fcfbdf00006a9aa6a90000000002d23f9ffffaeebb2ac1ffffffffe5b90071cf19c646694cc88cc89c2022800021084000000000000100040
  | 2, 9 => 0xfdb5bdea2f77aff55ffffdfff75c510731cdc435999998891ed6e92497ff003ff815557fffcfff4e41045ee7320086eeeaaaa8fffa8ffff956559560ffffffffd2dc00924bff801ffc0aaabfffe7ffa73ffffffffffffeaaaaaaab900bb93f82f0bc17c7f87af87afcbfdf
  | 2, 10 => 0xe38c398e6eedfcccccccc8f6b7e186284210334a00004444c001178e30e639b996b373737363fbdd1368250bc1547f85078007c91df024a00055000000aa0000000001ffffffffffffff5f5f5f5fae7fd2497ff003ff815557fffcfff4e00000000000002aaaaaaa8dfe88
  | 2, 11 => 0xfffffffffffffaaaaaaaae402ee4b60942505f1fe001e141f2477dbfd7ff5e3ffbfd7d7fffffffef924800000000780000000600003924afffff4010ffff55553fffd1ffff7bdefaae1dddddddd9ed6a0514908c6422148888000180022ffffdef7bfbbd7fffffffefffba
  | 2, 12 => 0x4925ffc00ffe05555ffff3ffd3838a58ce32310a66666622e12917f243aaeabea7ffc03fc03fe8ffa492ffe007ff02aaaffff9ffe9cb6da003ff0010aaaa0000c002c0000000000000000aa00aa00b801b6d400002ffbd5557ffff6ff4fdb6d001ff800fd5550000600163
  | 2, 13 => 0xffffffffff77afffffffffffff5ff39f77ddfdbfff99ff99ffd7fc0000000000000000000000000071c61cc73732d666ee66ec7bfba4925ffc00d5605555ffff3ffd11ffffffcabffc1fffffffffffa700000006a8007c00000000000b1b6da800005ff780005555600017
  | 2, 14 => 0x4925ffc00ffe05555ffff3ffd38924bff905ffe0aaabfffe7ffaf09fe9785f4be3fc3ebc3c3e5cefa492ffe007ff02aaaffff9ffe9cffff957ff957fffffffffd2dec76db4004aa000155540001800003601687a0b41c03c143c3c1a3107ffffffffffffd5555555720177
  | 2, 15 => 0xffff956559560ffffffffdbfd100000000000000aaaaaaaa25b803ae34e639bd9eb33333b3a3dadd0000000001547800000000000171c73c671919a53333333370948a30c78ce32334066666666612913603e87a1f41c03c3c3c3c1a31041041cc7320086666222207b5a8
  | 3, 0 => 0x27f05e1782f8ff5f5f5f5fbffbfffebffff5ffffffebfffffffffe492bffffd0043ebe94140f5cf471c67fe73732d6eeeeeeedfffba480500000906000000a0a000001f92bd5755f5fffe01fe15ff47ffffffffffffffeaaaaaaab900bbb6da800005ff780005555600017
  | 3, 1 => 0xb7fafffff6f9ffafaf0f0fd73ffb495ffffff521fffffeaa7ffff3ffff7ddf6ffbfebebebebe5ceff5d6ffe737ffd44445555520136fffffffffd570aaaaaaaae402c0dfebffaf1ffdf41415555c8055c000000000000044444444425007ffffffffffffffffffffffffff
  | 3, 2 => 0x4925ffc00ffe05555ffff36dc284fe1ffaf0df1febebebebffff7fefbffffffffebfffffffefffff00007fe00200000000000120000000020882401000000000040041fffffffffffffffffffffffffffffffffffffffffbfbfbfbfdefffffffffffeab87ffffffffb6f60
  | 3, 3 => 0xfdb5fffaaffffff55fffffffffe024a2a8000ac000aa01fe00b803bff7ff7fbfffff7f7fffffffffdbfd7ffffb7cfd55550507201774925ffc00ffe04444eeee2f69380000d53548020000000005a47a38e30e639b996b777777767ffdd41047fe7320086eeeaaaa9fffa8
  | 3, 4 => 0xffffffffffffffffffffffffffff921fff55f53ffeabfeabfffffffffffffffffffffbbffbbffafff9e77fffff32d55554444520172ffffffffffffffffffffff6deefffffffefbffdfffffffffffff7e492bffffd0043fea95400fe8f47ffffffffffffffffffffffffff
  | 3, 5 => 0xffffffffffffffffffffffffffe00000000000000a0a0a0a0518012003ff003ea015557fd54fff4e7ffffff2afff055555555720014b7fa5e3ff2f9ffafaf0f0f973fedfeabc2f17fdfe1e1f5f5f2e77ffffffffffffffffffffffdb7bbfffffffffffffffffffffffffff
  | 3, 6 => 0x145200319000522220000400083fffffffffffffffffffffffffffffffff957ff83ffffffffdb70a480500143800805050000000020fffafffffff9ffffffff5fffffe0000d5354d53e000000004805dd2497ff003ff814143ebe8f5c4e7f6d7ffffe8087fffffaaffffe8
  | 3, 7 => 0xc310000019a50000222240000b2001fff548021feaaaaaa7fffa3ff7bffffffb7fffffff77ffffffffffff2afff07ffffffffffe9cffffffffffffffffffffffffffe8209ff801cc80aaabbbba7ffa63fffffffffffffffebffebffcfffffffffffffffffd57fd57fd1ff
  | 3, 8 => 0xdb6fffe55ffe0ffffffff3ffd39fb6bfff55fffffe01ff55ff47fffffffffffffffffffffffffffffedafffd57fffd5005555720177ffffffffffffffffffffffffffffffffffffffe1fffffffffffff3df78e6fff997fbbbb33333dafdb7faffebc7ff7f8787d7d7eb9df
  | 3, 9 => 0x36f15455056000ff00ff005c01ffffffffffffffffffffffffffc0001aa001aa0000000000b484e7bff7fffff7effffffefeffffff4925ffc00ffe05500ffaa3fa139ffffffffffffffffffffffffffff6d7ff803ff83fd57fffffff4e49257ffffa0087777222217b5e8
  | 3, 10 => 0xfedaffffffa9faaaaaa00e402efffffbeefb7fdf55555555c0055fffffffffffffffeabfeabfe8fffffffffffffffffffffffffffffebadffce6fffacccceeeeaf6b7dfffffffffaae1ffffffffffffa3fffffffffffffffffffffffffffffffffffffffffd57fd57b4177
  | 3, 11 => 0xfedaffffffa9fffffff55fffffe0241ff800df00aaabebea7ffa73fffffffffffffffffffffffffffffffffffffffffffffffffffffd925fffaafff0ff55ffff3ffff80481ffaf08001ebeaaaaa7fff23fef7fffbbffffff77fffffffffff6d7fffffd4fffd57f807fd1ff
  | 3, 12 => 0x3cf3bfffff996bbbbb3332bdafd7ffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 107 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 107 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 482 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 482 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 482 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 482 then wireAt i else 0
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
  | 5 => 4
  | 6 => 102
  | 7 => 757
  | 8 => 540
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf8779e6d8e6b7a2b3ed53229302fc3df
  | 6, 0 => 0xa225084da1659029a155dd3e99e2a94d960b632f94bcfc8993bf2ec790c3f5e190c327f184ef160b844192a3838f074e82038d5c80964e367b315556765868687416b20b6f54b3406f0290df69ad6ab7663dc21465943b7164755079643129495d70f017594f470058a19b8955a9dadd513bb3da4fbc4f62466328b54444989d3e99ef9e3e0442763b7618c039f047923720ab943661a60134ab4aa12b3002752a7dbc5d29a65c5c28de678722f7e930216e12bf209c0ae71b6ee9ee19160a371578c4b11374966b130ed02e12071d9c11ecef2f0c731f180ba877a50a2d13900a09c65708621c5107fe38e005abdf1b0586da78022ffac60116844b00e4b97b
  | 6, 1 => 0xfe2902e3fbae7769fa4bd933f86e75a2f520983df43e5c13f1efd621f1c5a5a3ef03a79cedf23b5cebda95f6eb587260e62eef3fe0d0e7cadf5afd23dc32eee6db3f6172d9977b05d93730f7d361a12ed0060fb8cdacf359c55d643bbea32e35bba7aac4b8e8ed7ab5eb2170b4bcb726afbbf4ecaf97c921af516600af29a3c0ae5fdf3aab621330a9f1fbd5a940cc3fa6caacfea688c30b
  | 7, 0 => 0x14b6dbab14a557e01495e0e6148bcc921478698b1403919013b0aa691316358c12dfbd1b12a578e812903fdc12373fbc12344f22122445001105c6a510e7060f1090d493105fae6e105286ac0fee7d350fd0eae90f3ad1d20de17a1d0d69f8b30d3721ed0cf472090c51f0e90bddc30e0bc14fd20b8ad0ed0ac65b250a9c659f0a6e173a0a4866b609c352630979dcf509380fd4080ed280080d9ecc07f001d107986884077c039807682a9a074f5184072f7f9a06f9416206702c4b05adbcb604da411704bc783904597f0c0285c8da025be68501dfd2d5019b0ddb01986d0c01520e14014f16710139acb000fe0bba00e3454100ddacaa00c98b41002734cd
  | 7, 1 => 0x28a985ec2899f5ac28727a44284b9dcc28124cda279b0d65278bc274278a8ea827658a0526bde4b6268b58172634a7e025efbf83259602d1249782d923f4142323d66c01237cdf752372d72e231c17d722ee679722e324e622c0e18222776461220f1c9b21fd9975218e6eda20cab6782095c4822007b270200418631e706c7e1e4bb9171daf3f791d74b63d1d69b1791cf51ab41cf3364a1cbc460c1cb72b1e1c82a3bd1c71e4881c463f541ba3207c1acda2741aa030a61a76988919d25a4c199b8946195e111b193520121931313f18f6745818ee90b7187ebe0017e67a6017bf34b41790a8a616ff47ca16d9da4616aed34e165ad6cc153e33c315323cde
  | 7, 2 => 0x3bb55a9d3b56b80b3a13611739c351b3399419c33985b8d03926d0fb39170b0e390a1faa37fc62793757743e375409f437235dc336e9b4de364dbd6035d77e8e35d2ac59352a871635182b3f34ed7fbb34d71e52347febe233e5cd29338d7ef4337f6b0e32f95b2332d58a5b32607e9c321b92e73204fa4d31cb1f3230ff854030f8a76830e893b330be633530ba657c30166e862f8b44352f3b37e52f2ce4cc2e5e87332e51cea52e17c79a2dc2b55f2d9f33e42d7813492d66d4722d3c4e342c9af34c2c76e7bc2c6d3d172c6000622c027c432be875e42b6264c42b46e2812b41ce8e2b2ee6b12a9d14172a5397032a05234829dce86d29d8b8d129689b07
  | 7, 3 => 0x51b27c0b50dcfa95505c8c794f794c924f3dc68f4f29e0d14ea8df604e50438c4e04851c4d5727714d0eb2024cc975b84cbfb1264cafc42b4c5c6bea4c573e6d4c3be6884c30b8a94b9d19a84a5c904b4a50ca294a1cc89e49f3b1cf49e0ab7349d14abc4982a83a495d7fa148eba98648d1af4748a074f04793b53d470492d146e3fac846401453461ee80045c7f05645553f88453a4809449cab7f44976d784494f4664424224d43eda43a43c02be1431f5d604233104941dca50e4128b85840d7e2fa4062af31405830e33f565a033e9706b43e8d2cca3e87bd2c3e06d4c33dcb5fbb3da1925e3d79f0be3d53b7463d2c3dc53d21c0753d1dc2bc3d1524cf
  | 7, 4 => 0x679d2e7c66dbb4016623482a6608295f65cb6ba365a071736522b22b64e7d4c564d4c25764bc79c5647e4f74647651c3645d12ab643191986401096263e0daa363d7187c639973c262ccf2c46261d50e625000bf6200f11861c4ca096107235260ad96c660acf9415fe2f2035fb94ce95ef28c9d5ede9fa65dd4e3c05d81b6995d2738d75c8581a55c09abb45beec3b25bd03aab5bcef71f5bc1c96e5b5bdba75af9d14a5aed484b5a18f8a058ff5b2158a89c8e5801c42a57896fd0577cac4657070c4f56d2ddef56c95de3566cd1dc5627727b5613d8ca55eca3c95565e3aa55601229551bf51d5476faa353ba1c82539de95c5392541d53580fea52d7e4e8
  | 7, 5 => 0x841b5931840254fe83bdb7d783b7251783b5fb2483b3d10982bdd06b82b9ab5581a401858159c9f0808509f280761e008031dae5800163fe7fefb15a7f7740317f1aac2e7f16c98d7f0181c57ed72b9e7e3b5cd77e36f1407e1a41d17d7f39fa7d6c15fc7cf842807c23b9497b4e07a07b3c6fc47b2002ac7a804b1677816ace771b1afa76abe47e76689af47654765275b65fd3755bd4ce7550630f750cc31e74ae44da74679e547347d38f731551ac72562a0c722f1a60721be5d9719afeef711e87ac6fea429c6ed9ebf36e872d706def1a866dc9ac696d438a076cd6c8606c85ab036b71051d6b6e4a926af397156ae0a6bd68f996fa68619d0b679e9220
  | 7, 6 => 0x9a63a1d999eba47299890587993a630598ede31198d142879830fdd897acbdb197457b0a96e4dc7b9667385794a40e899430861d93da54a19327b4eb9305119f92dde498929de29c9113a2ba90e1406c90ab7929906cc8fd9063591e8ff2cada8ff1716e8f212ce38f0439188eec82708eebe2598ed7b53c8e2cdb3d8df3f5888deb1aab8da15e9c8d9a8b918d6196138d31ab898bcb13fc8bc412f78b7ca34a8b313f378abe55c88a6c67b389a815928995473f898c180c890870db88f3d1a288793d9e882df26787e64047876cedde86a4b7d6868e9052867a87588645f2558624ab3a861c2e0f860495ee85cbc2f485af0b4385325e8684e4bebb846045eb
  | 7, 7 => 0xb03607c1b01f7f16afc067caaf95b2a8af6a57a8af30a67baf1e1cf4af18598aaf071ab3aec2a81daec19b9fadcaebecac65e7a8ac52b293ac013418abb50135ab5b74a9aafa63baa9de97f6a920f00ca84c7657a7d3d57ba7be0285a7a52599a6c8dad4a6971700a637c91aa5df2d46a5b70c88a56db6dba53e5d47a4cde5cda4a9a228a48c7509a488fc3ea454e127a3f275a7a3ba5e21a2d128c4a20951b7a1bba7cca15a08cda11191f49f4625199f3a78fd9f365de99ee8402f9ecddde99e9ddfd89e937c8b9e7284d89dede79d9d693aad9d577f529d2587949d16fe069cf576d99c797e4c9c65cebf9c542b6c9c1426b59b69b2ca9ad50d409abd2e65
  | 7, 8 => 0xc639282cc5c05a0ac55a2346c522a6e1c506b13dc4e6fdfac47e605ac47709d4c46b04dbc45af3f8c412c2bac403b7dac3db220fc33a5035c2931cfdc2222bbac1e6d52bc1ae50e5c1816788c1746df2c16ce0f6c11c134cc07bc497c03e47a5c03691f8bfee87bcbfae2838bf9a88d3bf96f89dbe9ac9cebdb64b1ebd816734bc9c0c5fbc4b637fbbd9aa7dbbc864ccbb878fc6ba1b9cc9ba061fc4b94fde4eb9042b79b9012b50b89cf869b7ae08a2b7abe818b7a1f54db7599c14b754e947b6b87180b69bac16b678c9cab5f12616b5a40fa5b5a174f8b5663557b5582c3eb4c678f3b398956eb30c7f63b2de4f3db2a1d77eb1cfdef2b17be717b12b8a76
  | 7, 9 => 0xdf5e8ecfdedfcd84de83f0e0dda7b50cdd777b33dd6aa711dd3d3700dd1950dedc8733d7dc3ecb7bdc16dd87dbef145fdba99926db640746db126aabdac79d07da208f12d9a0bd29d8c02ba6d7c9d0fdd7b78622d74fbb92d6751751d64c5e49d633f60ad6324223d54286e8d4f9c91cd4a27a0dd4872c3ad349a2bdd2f06e18d2ca58bcd2218c4dd1d4c5dad108534dd02833bad008803ecfd519a2cfb91ec9cf929c9ecf1008b0ceec91bdcebd5b67ce143b7dcdf784aecdd1fc9ccd88a925cd679067cd054cf1cd0520bbcc478247cbedf5bbcbc0b069cafdf294cabd3711cabc25a9ca3cff01c9f06b21c9602c56c952a32ec8677298c831047bc7e261f9
  | 7, 10 => 0xf1cc1a80f176b8b7f16413b5f0efa983f0ca90eaf0af8180f08ed41ff0759afdef7bc3b0ef3c85c6ef23c38beefdf988ee5c41c7ee4b3756ed7f06a7ed10be9eec3446d8ec296628ebbf6fd7eb693e5beb5b6847eb31f22aeab87239ea86bbddea5ac554e9d6bf0ce8d49d57e85a06bfe835be74e8314373e7f7dd42e7f14df5e7df2e94e7759e87e7675aa1e668c321e651a75de6249c66e5fce83be5eb0704e4d7559fe4b06ecde43165f4e42b15fce4002b32e3f14ce3e3e840e8e3d9d697e331f3dee24d3f82e2409462e1ed1569e1d906c6e13cfe9de123dac1e11b01c6e0f0d7fce0c3e70de08e32fbe07ee5e7e02ea024e01c9ac7dfcc4edcdfc005fc
  | 7, 11 => 0xffef333fffd52eb8ffa51c9efed01455fe9888c1fe611dbdfe2600bafde618fefdc22a3efd9364acfd5a7d4ffd588862fd3b8b21fd0dbf9cfcef2995fcead502fc79fb90fc29c4fafbb3eaeffb7b65c8fb762a92fb3647f0fb15e084faa06856fa98be21f9b23920f9a492cff95093e6f905cab7f8e60afef8b10098f85763bff838a23cf7db01daf6819ca5f64e45d9f6016e92f5ef83e5f5a8419df55246cef4e6690cf4cd8230f4b52652f4a87c20f494a606f47418e3f41f13f2f3e928d1f383f695f3643e79f2426102f22a66b7f1e4bf45
  | 8, 0 => 0x1b5837d81b23c1681aea0a4d1a80a4a91a0a904719d937851795e897165c071915d593211526407d143b447a13753dcd13741cbf1203cd3d11f56dd81148f4dd1133706110bf01891082a12f0fc3b1df0f3fa5900f3ad1d20f0eb80d0e0815b50dcb36fc0dc84fe20d82bce40c773f860c61d3620c0d30c80bfe0a830a944c7d0a39349c09de22d109d68ccf09cffd8209b19a3509362f25091c8009090539cd08f35af2089092cb0833f08107db97c807c4f17b074f5184069910f8068a022605dedabf0542e9eb053879fc04d9263804c063540455b2390449746d03b7b65302364b0c02073845012c952501203cb5011ae94c00e490f200e34df100ddf2a3
  | 8, 1 => 0x3a93fdb63a5d6d8d3a4ff2593a3de66b38e13390386f3fd6378e462f375cae673739210536b8da2f36a4a3bc3674907336650291360eea8235758c3a353ad8eb351a71ab34fa3e9534f24128346eef69343d60ba32f7a62631f62cad31cd2cc2316d48f42efa42272eaf12402e5ad0f42e4d59812dc2dfc42dbc729b2d85324f2d4e2c012af013f42a709c1529c14690298a64c92946da2728c93b4a281f543527dc96a027b71d74254a64ef24ebbc022406283b23d66c01237cdf7523771c992337f35b22a83ace227957f7217a73ff20fe59dd209f67771f6c42e51f54e0291f3737ef1f1de2f31e4a28f41dedaf2f1cca14431cb620801c4f9d401c21cf93
  | 8, 2 => 0x5c4f4d0e5c2d31435b642e405a718fc2586cdc5d5843cc14582c6ced57071c3856f6dacc56d70d6f56be7b5a5628883b55ca6f1f54e7127f547a381d53a138d55288adbf5259d3f65169f3c25146eedb4fd5168d4f8c4ec84f47666b4ea4dd984ddd2f934d654bd94d1f0d0a4c197ce34b8bd0864979bcf248729a87475dbbe84732c7a14719203d46710d2045f21165455186bb44fac76444bce07c43ef3faf43ce3f714328eb0143007ac442a96605426ce24241a5e6104127055140fbaa5140e84f8e404f1c0b404bf1993ff68f7c3f2081f13ef803273e95daab3dd5d1c13d79f0be3d5b38783d4653de3cecc7523c7335f03c72e43a3c5a87423b7a38d3
  | 8, 3 => 0x769239d875835276757c98e975799391744b2fc673f5bfea72973ea3723112c2722f1a60716e180b70c409cc709f29e0706ee542704437e36ffb47d66ff842d26fe334a96fdeeb236f7703606ecbe70b6def14606db13d6a6c6fb5386c3b3fd86bdfc9916aa6156169f7689d6992b6f7696c7d4d6905f1de687be4eb686b79bd67fd978d67226952670c27f9668492776673a3f3658d4dec653f8376650d018564fe0ced640b0b2163e0daa3632cf89862fdb38362e4a82461ba2ea661acaf40619d587e615fcb716123ef47611f4c9560e2837260800df6606bdc575ffebdc45faa0f485f42f66a5f0aed525f0070025efc72495df314645d9313835cd9d496
  | 8, 4 => 0x988a940b971576b396d0746a95a5e4029510fdda94354ce09422854893ed392e92e0a5cc92b76c1d92271bc39222e77091d4f78c90bdf7528fd5b8278e6174548e2c693f8dbb17a38d7050208d6196138d4cfa1f8ca08ee28c564a1f87eccaff87d44ae6878bfb77873e452386ca8c4985e9baae85096e75848e7339847d64f5847427a684515c62838f117382bdd06b8166b81280f867438065600a805cdfa1800163fe7fd0a08c7f4e6f717f3218677eb1fcf27e66cd0b7e1a41d17df89e587ddf8e827d7af2fe7cd1c3137c5139427bf5a68f7ba151157b9511f57b34b1e67b0689127a7d51517a73dcc578bbf1df789c2ad678684b4e77cb535676f5200b
  | 8, 5 => 0xb873dd03b68da774b6074455b5f3d32ab4bc9425b3a73663b398956eb2f317fab288bb04b270e6dfb1c7f7b8b1c03c6db1835a13afb0ccd5af18598aaec60e88ada2c284ad5b52d7ad59fbe6ad2b887fad0ecbffac905a35ac0707d9ac03c689ab24231eaa8f5ebaaa57ed2baa179779a9dcb0daa87d0737a854886da8249728a81cf1a1a7d6ccb2a7b45779a787170ba7451c10a6c36e48a641cd3da637c91aa595d4a4a4df4548a477a994a4219285a31aba40a1f93924a11191f4a0d911b6a02f27be9fe86e8d9f665d639ed6f20d9ea809f79e937c8b9e6b37349e2ebeaa9ddc40279d99e6009d74f3089d31aa1e9c2db84899e605dd9980045f99601a5b
  | 8, 6 => 0xd4faffb6d4950c5cd3360f72d2ef6187d2cc32a8d292fa8ed258d557d220727dd12c9509d0a04b2ccf3c511ccf2bfc21cee4c0d7ce88a557cdfdc547cdf784aecd087d4bccf7257bccb1442eccaea0ebcbf8a2e1cbc2a3a1cb4cccc0caea6e3dcacc134fc9a9074bc89dcc01c88e04d1c7ca2bc0c7b2b977c74fc98cc6ff1725c6961c3bc665ab70c5d12534c5bd75a7c5b466f5c56e85b2c4fea445c401c7bcc3cac511c3c94e1ec31a71ffc2f82f95c28895cfc2838668c1c961a3c1a17268c188a4c0bffa6377bf932072bf203be4bf043721beaa9bedbe46a967be447e4cbe137c31bca76cc7bc493651bc1bf5eebbe65413b94a71c2b8d96746b8acea46
  | 8, 7 => 0xf2721ab8f1714c2bf1585dc2f110d2ecf0fd7c3cf0cb414af0ca0198efced22eefa22a00ed4cb68ced407379ecdca221ec49cb77ebbf6fd7eb693e5bea52f08fe9c11186e945017fe7f270b6e7919837e7484ecae6c9add1e6c5ad87e6b6c017e682d354e5b9d19ce591dc4ae4f1973be42de242e39c45fae2b31bb3e2699555e2409462e1daa23be18cd7c5e1693461e11b01c6e079795be052c65fdfdc66f4df752a01de2301cdddcd7784ddcd5c28dd4e61d9dcae7700dbe4cf51db22e5a3dac79d07daaf06cdda67937eda3e4308d9d7a6ccd9ce1a0cd8a178c2d85ec19bd7202886d70629ebd6d9413cd6cc961cd5a17579d58cc4afd5785759d56e1b5d
  | 8, 8 => 0xff4ee851ff1600c5fe2600bafdcbb131fdae81a5fcd07d12fc481500fbb07c3ffb7f6cb6fb443382fad91c3efa8ae9a3fa15893bf9f4cbb4f98822def8213c27f7e6f7f4f7965a78f6b1a46cf65cc7a3f50052a3f4d53b27f412b20ef3f7ad9df3b5d1abf3481209f2d2750bf284aa95
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faaa179779a31aba409222e7707b9511f5586cdc5d3f2081f1343d60ba15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x800b1000019441480000c020a40000631052000021020100000d510080000828804060005840203002102010180184404800002001c4060005840200000800910000119100800002002c406001000a200002022010000000040408006a880406004344020300328809000004002880c002001c400001001220300218201018009510080c00c620240000001001020002a2010046508100c03988c8806000000000001
  | 1 => 0x188201018000000840000000242000000108103000000108180000058400000000c200000005410000000a00800004015080c00000a8206000000e10000000840800004001880c0000080200000000e10300000090818000005840c000000c206000000a1000000080880000000000000000180200000004010300000050818000000000c0000188200000000000200000860818009510080000648804060043108203
  | 2 => 0x8288000040150800002000c4000000014103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x404080
  | 6, 0 => 0x2c0051500502800000992224078e1a1400c160050910143860014203
  | 6, 1 => 0x1000e932a0008014202990800480167041b2a6818e00644003000017
  | 6, 2 => 0xa38b00445509c1410b0000480203e1028800202103c000000048218
  | 6, 3 => 0x38e4678c00
  | 7, 0 => 0x5c000235e0132e48b4026580002a569802a529918048a13a600992a4
  | 7, 1 => 0x4acdb00080123548900344c0000000919b24c9988060900280001500
  | 7, 2 => 0xec00474a1c8000911b5460188000016805601c246ec572a48d002a
  | 7, 3 => 0x680001200a00264cec031200000054a800072a923448013a8008d215
  | 7, 4 => 0x48f5226540153b4e9802600018aa6a01e0050bd70066013a4548d500
  | 7, 5 => 0x2801300488d300001532e009942c009000008c133e48918aa0000023
  | 7, 6 => 0x7094024489933132b8b2a7e1123d46b802700a152a00bd3265021400
  | 7, 7 => 0x54115aa60a8000000002460d00284a91d00569960448b402e5cd402d
  | 7, 8 => 0x4c01cb870c1d270015226080003b009824000b542854b9224009122a
  | 7, 9 => 0xa9e00480123e620002466a1c26480133c0001a00000003a00a1400
  | 7, 10 => 0x78e56804802080001402f489920048a922a5e918a64cbd43e0001200
  | 7, 11 => 0xc400054b150048b04bd549802d00a95265201324000182c4cc5780
  | 7, 12 => 0xc0026001142848013260a000300099685569d324509000e00c0026
  | 7, 13 => 0xc000048a58a600ad22a5a007335091d2f00d12004e015265401300
  | 7, 14 => 0x6201a00008c000488d331504d339629802c4c0002b6a0002e0001780
  | 7, 15 => 0x5aa80290095ea684ec02448bd500000002354a872f50013005c99200
  | 7, 16 => 0x5e0002448a94314c017be00b1300000183054a618048a922f4e01f00
  | 7, 17 => 0x9122400a1aa4009d32614f520500ad30400a9da44c014004801300
  | 7, 18 => 0x940007202180000002f58980007415880009940000918ab00b8000
  | 7, 19 => 0x549003a48a1200009923448993265c6002654019a472ac7265e00000
  | 7, 20 => 0x50f18a44670000000002d010c03a4899535000182a78992287ae9324
  | 7, 21 => 0xa18a6489c02400f140000ec0244c0132a4cc553048e00244c01428
  | 7, 22 => 0x4c01eb5000000048c12240000000000138000913bd00140000001380
  | 7, 23 => 0x5e9800000a931e4ced4004c992005200026
  | 8, 0 => 0x7c0002648915a44ca95004c99827009132a009150054900247a9932d
  | 8, 1 => 0x13244a915244ca9226740152854a94265499800540002e4ca9eaa
  | 8, 2 => 0x48017b04c0002648a97a65aa9500540002862b12234c915804c0172b
  | 8, 3 => 0x5a012247c9952654f932674993264c9920054994a678a80004ca932a
  | 8, 4 => 0x54e5526000133154a802600a950054c152454980264c0152a5491300
  | 8, 5 => 0x4ca96a64cd132a00ad5244ca53a6729003066a96004c916005a997a4
  | 8, 6 => 0x913804ced33a4ca933b4ce95a64801c304c99324000132f4c01324
  | 8, 7 => 0x549803954a98804cf932a62a122f0099224540000000992004e91300
  | 8, 8 => 0x4c994aa52d13244cbd22e54013264ca973e48013344ca8024749133d
  | 8, 9 => 0x132a4ca002a54b002650ed22654a92264c9130058a95265400026
  | 8, 10 => 0x5499a00480002600915394ce53000000000549802600e922454f5300
  | 8, 11 => 0x48018804c91526549122648013264c995260000027629002a68e973b
  | 8, 12 => 0x4cf40004ca953000000245499730540152600996804c912295a01526
  | 8, 13 => 0x4c0132654998a45400027489122654995805499d804c9153d00a9229
  | 8, 14 => 0x54ed32a54017a44c9152654e532c4c0122d009932a0099328549803d
  | 8, 15 => 0x4c01226000150056d15264899526010c0397c91324549d22e4c017b4
  | 8, 16 => 0x540152a580002a5c9952a54a152448d53aa54992264ca9da6
  | 9, 0 => 0x2a54a932a4c9932654a9326
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 243 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 243 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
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
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1076 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 1072 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1076 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528)))))) (range_split (range_split (range_split (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656))) (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))))) (range_split (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)) (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928))) (range_split (range_split (range_split z7_944 z7_960) (range_split z7_976 z7_992)) (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072)))))))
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
private theorem z8_704 : ∀ i, 704 ≤ i → i < 719 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 704 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 719 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336))))) (range_split (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416))) (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512)))) (range_split (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split z8_576 (range_split z8_592 z8_608))) (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split z8_672 (range_split z8_688 z8_704))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 48 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282361919932414388546233380374577152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110992__k11_aux

theorem PEqualNP.Outside.V_meta_110992__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282361919932414388546233380374577152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282361919932414388546233380374577152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110992__k11_aux.upper, PEqualNP.Outside.V_meta_110992__k11_aux.lower⟩
