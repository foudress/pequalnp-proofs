import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110156__k11_aux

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

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf000c000c0000000f000c000c0000000f000c000c0000000f000c000c0000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffffc0c0ffffc0c0c0000000c0000000ffffc0c0ffffc0c0c0000000c0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffff0000aa00000000000000ffffffffffff0000aa00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffc0c0c0c0c000c00000000000ffffffffc0c0c0c0c000c00000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffffff0000f000000000000000ffffffffffff0000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfa00c000c0000000fa00c000c0000000fa00c000c0000000fa00c000c0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffff0000fa00000000000000ffffffffffff0000fa00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffffc0c0f000c000c0000000ffffffffffffc0c0f000c000c0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffc0c0fa00c000c0000000ffffffffffffc0c0fa00c000c0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_62
def pairsG : List (Nat × Nat) := [(14, 30), (14, 46), (22, 30), (26, 30), (28, 30), (28, 60), (38, 46), (42, 46), (44, 46), (44, 60), (52, 60), (54, 62), (56, 60), (58, 62)]
def r1sG : List Nat := [14, 14, 22, 26, 28, 28, 38, 42, 44, 44, 52, 54, 56, 58]
def r2sG : List Nat := [30, 46, 30, 30, 30, 60, 46, 46, 46, 60, 60, 62, 60, 62]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [30847197261342]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbab571df
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2a802a802a802a805050505050505050aaaaaaaa0000000155540001555400028002800280028004444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xceecf77ff03c3c0cce8cf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffff8be3dfffe9df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

namespace S_94
def pairsG : List (Nat × Nat) := [(6, 70), (14, 30), (14, 78), (16, 80), (18, 82), (20, 84), (22, 30), (22, 86), (24, 88), (26, 30), (26, 90), (28, 30), (28, 92), (64, 80), (66, 70), (66, 82), (68, 70), (68, 84), (72, 88), (74, 78), (74, 90), (76, 78), (76, 92)]
def r1sG : List Nat := [6, 14, 14, 16, 18, 20, 22, 22, 24, 26, 26, 28, 28, 64, 66, 66, 68, 68, 72, 74, 74, 76, 76]
def r2sG : List Nat := [70, 30, 78, 80, 82, 84, 30, 86, 88, 30, 90, 30, 92, 80, 70, 82, 70, 84, 88, 78, 90, 78, 92]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [81475766470224, 81424428191814]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9b11a992
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x282828280000000028282828444444440000000044444444aaaa000000000000aaaa000154015400000000015401540202020200000000020202020555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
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
  | 0, 0 => 0x318c7398c6d7003ff1f07c1800063ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35ad73b9ced7ad7ff5f07d194a563fff5bd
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

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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

namespace S_121
def pairsG : List (Nat × Nat) := [(16, 80), (17, 81), (24, 88), (25, 57), (25, 89), (32, 96), (33, 97), (40, 104), (41, 57), (41, 105), (48, 112), (49, 57), (49, 113), (56, 57), (56, 120), (64, 80), (64, 96), (65, 81), (65, 97), (72, 88), (72, 104), (73, 89), (73, 105)]
def r1sG : List Nat := [16, 17, 24, 25, 25, 32, 33, 40, 41, 41, 48, 49, 49, 56, 56, 64, 64, 65, 65, 72, 72, 73, 73]
def r2sG : List Nat := [80, 81, 88, 57, 89, 96, 97, 104, 57, 105, 112, 57, 113, 57, 120, 80, 96, 81, 97, 88, 104, 89, 105]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [80372414636112, 80440865673312]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x49460cd3
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c000c000c000c000c02020202020202020202020202020202c0c0c0c000000000c0c0c0c000000030300000303000003030000030300008000800080008000800080008000803030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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

def isoMv_110 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

def isoMv_124 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121

namespace S_63
def pairsG : List (Nat × Nat) := [(14, 30), (14, 46), (15, 31), (15, 47), (22, 30), (23, 31), (25, 57), (26, 30), (27, 31), (27, 59), (28, 30), (28, 60), (29, 31), (29, 61), (38, 46), (39, 47), (41, 57), (42, 46), (43, 47), (43, 59), (44, 46), (44, 60), (45, 47), (45, 61), (49, 57), (51, 59), (52, 60), (53, 61), (54, 62), (55, 63), (56, 57), (56, 60), (58, 59), (58, 62)]
def r1sG : List Nat := [14, 14, 15, 15, 22, 23, 25, 26, 27, 27, 28, 28, 29, 29, 38, 39, 41, 42, 43, 43, 44, 44, 45, 45, 49, 51, 52, 53, 54, 55, 56, 56, 58, 58]
def r2sG : List Nat := [30, 46, 31, 47, 30, 31, 57, 30, 31, 59, 30, 60, 31, 61, 46, 47, 57, 46, 47, 59, 46, 60, 47, 61, 57, 59, 60, 61, 62, 63, 57, 60, 59, 62]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [31951020633630, 47343881231918, 63896685190716, 49542938041902, 15642995407134, 47395218791993]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 2
  | 5 => 6
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdfe367947a862b94
  | 5, 0 => 0xfad0776da72c9b137ba70c225eba08102056064b18b0989c
  | 6, 0 => 0xf61649e1d43a869fb749d50ab4743d2ab03b1c5f9990e4096e4243825dbd098819570811154a7685
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0ccccccccccccccccffffffff00000000fa00fa00fa00fa00ffff0000ffff0000ff00ff00ff00ff00fafafafa00000000c0c0c0c0c0c0c0c0
  | 0, 1 => 0xffff000000000000ff000000ff000000f000f000f000f000fafafafafafafafaff00ff0000000000cc00cc00cc00cc00aaaaaaaaaaaaaaaafafa0000fafa0000
  | 0, 2 => 0xff00ff00ff00ff0f0f0f0f0f0f0f0f33333333333333330000ffff0000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x28c804188204
  | 5, 0, 0 => 0x16e3992a35b4c9528c4c028d675254a241cca5190e65
  | 6, 0, 0 => 0x519cc99b00a3119326014623a62c028c4c39980511cc98300a311c09600c4b3992c028c4d3258a3788e64b80a311d496
  | 7, 0, 0 => 0xa311cc96
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 39
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf3c3f0ff320ec3bffffff000000fd3f4fffc00ffc3c0ff3fcf0fff700003000c03f
  | 0, 1 => 0xffc000003c0003fc0003c0f03c3ffdff7ff03fc0003000e038f0af36cdb03f003f70
  | 0, 2 => 0xfc0300c3c30f03c0337c4f10000ffc00f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaf3dbf6ff325ed7bffffffa92bffffffffffea4ffd7fffffffffffffa92a3056d5bf
  | 0, 1 => 0xffea4a903ffa93ff5af3dbf6fffffffffffffffa92b325ed7bf5af36cdb3ffa93ff5
  | 0, 2 => 0x14309024033684a1000056c00a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 34 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 34 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe0d5e2e3
  | 6, 0 => 0xa7eb8b527319db9a69904ec93e51fe3b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 8 := S_63.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 56, 57)] (by decide +kernel) (by decide +kernel) low_124

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (14, 30), (14, 46), (14, 78), (16, 80), (18, 82), (20, 84), (22, 30), (22, 86), (24, 88), (26, 30), (26, 90), (28, 30), (28, 60), (28, 92), (32, 96), (34, 98), (36, 100), (38, 46), (38, 102), (40, 104), (42, 46), (42, 106), (44, 46), (44, 60), (44, 108), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (64, 80), (64, 96), (66, 70), (66, 82), (66, 98), (68, 70), (68, 84), (68, 100), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (76, 78), (76, 92), (76, 108)]
def r1sG : List Nat := [6, 14, 14, 14, 16, 18, 20, 22, 22, 24, 26, 26, 28, 28, 28, 32, 34, 36, 38, 38, 40, 42, 42, 44, 44, 44, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 64, 64, 66, 66, 66, 68, 68, 68, 72, 72, 74, 74, 74, 76, 76, 76]
def r2sG : List Nat := [70, 30, 46, 78, 80, 82, 84, 30, 86, 88, 30, 90, 30, 60, 92, 96, 98, 100, 46, 102, 104, 46, 106, 46, 60, 108, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 80, 96, 70, 82, 98, 70, 84, 100, 88, 104, 78, 90, 106, 78, 92, 108]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [30847197261342, 81613206472288, 83795283693638, 81458586601040, 81613442273376, 81424428191814, 81596496371782, 72800133861446, 81484356404816]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 17
  | 6 => 55
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xeebc7a75d70de3c9d4be63e1b12b2e4b83fb2ae881e15c2d705048716ee46eb25dc18e605747faf44d1a98e733ba845d2b88315027437a8814a31e9308d421a901d27ab5
  | 6, 0 => 0xfdfd1678fb022fcefa80ba8ff5aa3706f09684d3e93d2e8ae783cd14e6f74433e399ed5fde441b76c9dcc0d1b9965a73b8444e32b82a80b4b43e61abb2d287ecb1bc1dccb07a5041affe837baee8a837ac59e2bfaaa68ab39f37adce9e39823790a725958870eb76870511b77d0ad8a47a71d9175de93095589137cd5204903b4f1910f2476852ff45a37942449e8a5c412bec663be4b0ea37d45d54365b989034efbed13238b51c2f2285752cc3c1982bbf5b542a53819529ca8cad233de51b2227845c1f376cbd195438b61930a14317bcb8090794ed70062913b1
  | 7, 0 => 0xffa47019fb022fcef5aa3706dd5a9d66d37497c9d208be0ace5d6c26c9dcc0d19f09004277c76deb743552236d2b30af635d6ed14900c2cb45cf79b544996c483b20f4e134e3af232cdfff6127880699183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aa00aa000000000141414141414141414141414141414142222222222222222220022002200220055555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000155555555555555554001400140014002020202020202020202020202020202055555555555555550000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa0000aaab55540001555400015400000154000002a802a802a802a80280028002800280055005500550055005500550055005500aaaaaaaa00000000a0a0a0a00000000141414141414141414001400140014002222222222222222222222222222222200000000555555550000000055555555
  | 0, 2 => 0x80808080808080808000800080008001110111011101110111011101110111022222222202020202222222220202020000000000000000055555555555555550a0a0a0a0a0a0a0a0aaa0aaa0aaa0aaa155415541554155415541554155415548888888888888888888888888888888d0005000500050005000500050005000
  | 0, 3 => 0xaa00aa00aa00ab4141010141410101414101014141010002a802a802a802a802a802a802a802a85050505050505050505050505050505aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa001400140014001400140014001400142aaaaaaaaaaaaaaaaa802a802a802a8055004400550044005500440055004400
  | 0, 4 => 0xa080a080a080a080a080a080a080a08154015401540000015401540154000002aaaaaaaaaaaaaaaa828282828282828550555055505550555055505550555052020202020202020202020202020202115151515151515151515151515151516a802a80280028002a802a802800280055555555505050505555555550505050
  | 0, 5 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0155554141555541415555414155554142a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a55555555444444445555555544444444aaaaaaaaaaaaaaaaaaaaaaaa0000000155115511551155115511551155115512aaaaaaaaaaaaaaa802a802a802a802ad4005400540054005400540054005400
  | 0, 6 => 0x2aaaaaaaaaaa80002aaaaaaaaaaa800055555555555555554444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10341601440d054055040d005440c94c0510305201440ca440510328101431ca240511004f0147386240510334101440ca14050cc2c1014328920050c718501440c20405
  | 5, 0, 1 => 0x40ca5c05
  | 6, 0, 0 => 0xcc19120060cc181200610331e24065040c625d60cc25c2006103646440610364604065040c6409650430624f610364970061036d0240610318968060d91c6240610360624065040cc19165040cc1816
  | 6, 0, 1 => 0x10390970061033068806103311700610330170060040d0040510318224060c625d20060c6409200630624f20061033068c061191893c06103322700610384624068040d0240610364a24061031897c06
  | 6, 0, 2 => 0x103646140610330a2406103a0624061033097006103191740610332724061031817406103190440610319004060040ca2405103986240610325c7406103310040610318d240610340970061033250406
  | 6, 0, 3 => 0x5040cc25c6103189740610318948061031902406103189a406103906240610318a2406
  | 7, 0, 0 => 0x40cc25c01840d9306240700330624801840db30624070040d91890184bc330624070141033062584b83306240710332d18901ec1033062407ac40cc18901c40cc189740710330640901c40ea306240710332518901c01033062406
  | 7, 0, 1 => 0x40cc18970070040c625d01801031902406c440cc18901c010330644060040cc18101840cc1b02407
  | 8, 0, 0 => 0x1033062406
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
  | 0, 0 => 0xf03f00000e0e00f38e71cf1c1cc00600c0e0000fffff80000000ffc007ff0ffff00380700e00000c00c018fffff000000000
  | 0, 1 => 0xffff003ff800f0000f00007e00ff0000380700eff00f03f07e0e00000f38e0000e0e000380700e1c1ccc86d0dafffff000007fff
  | 0, 2 => 0xe1c00cc06c0d8f0000cc86d018f0000fffffffff1f1fffc7f8ff11fffffc7f8ff1e3e333792f250e00000380700e
  | 0, 3 => 0xfc0f81f100000f00c71cf00ff0fc0f81f11f1ff0c718e30ffe0ff3fe7fcf00e00f00e01c1fffff03f07e0e1c00f00607e0e
  | 0, 4 => 0xe0000c38c718f0000f03f07e00ffff0f38e71cfff1ff0ff1fe3ee0e00338270401f1ffcc7d8fbfe000f03f0700ee0e0ffffff1cf
  | 0, 5 => 0xff00ffff07ffee0e0fff8e7ffffcfccfbef7def1c1cfffff8daffffffffff8000ff1cfcbfd7fafffff0fc0f81f1fc00c03e07c0e
  | 0, 6 => 0xffffffff0ffffcc86d0daf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9292fffffa004e4e45f3ae75cf3c3ccc8ed1daf9292fffffa0044949ffd007ff2fffffffffffff24244c0ac158fffffaae5bcb79
  | 0, 1 => 0xb6b6002ff800d4949ffd007ff2ff00f53f47e8eff00f53f47e8e9292fffffa004e4e45f3ae75cf3c3ccc8ed1daf6d6d000005ffb
  | 0, 2 => 0x24244c0ac158f3c24cc0ec1d8f3434cc8ed158f0000551a434861b1ba0c518a301bffaac5b8b71c3c333712e250e400553a4748e
  | 0, 3 => 0x64645f1ac75cf00ff0ac0b81711b1ba0c518a30ffe4ff3fe7fcf00e40a00a0141fffffffffffff7d00f51e47e8e
  | 0, 4 => 0xe4245d3ac758fdb00f53f47e86fffffffffffffff1bf5ff5febec0c01330260403f3feccfd9fbff600f53f4748ef6f6ffffff5cf
  | 0, 5 => 0xff49ffff47ffeededfffae7ffffcfcdfbef7defbebefffffbdaffffffffffeb7dff3cfdbfd7fafffffaae5bcb79fc00d53e47c8e
  | 0, 6 => 0xdbdbffffffff6ffffeeeffdfff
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
  | 5 => 7
  | 6 => 28
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf5770965e5dc7373b1bc1dcc7d0ad8a465a4bd14533fa2e631a44cac
  | 6, 0 => 0xe0379701d37497c9d208be0acf097fc5cbfa0de6c0e5ddb8b6213bcda83d884ca14b865697485f958eac80a87829dace77c76deb721a0e6b6d2b30af5e502c7459c88df7556cd20e4900c2cb47d0e34d2c0bc92f29bc494728952cea14e06d2411eec1c610878fbf0a46a0310114de3f
  | 7, 0 => 0xc4b9451aa6db65159eb586be91edaff88a8e20287d9312506b3ea21160b05f565f448597407e18382faee1db2ebb9d35112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1000004010200003000024010084101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x40248
  | 6, 0 => 0xb6ea9dd6b4f6b76b458ca
  | 7, 0 => 0x66dadad76d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 2 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 3 => checkCutEntry dom_110 roots_110 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 55 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 55 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 84), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 88), (25, 57), (25, 89), (26, 30), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 104), (41, 57), (41, 105), (42, 46), (42, 106), (43, 47), (43, 59), (43, 107), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (48, 112), (49, 57), (49, 113), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 57), (56, 60), (56, 120), (58, 59), (58, 62), (58, 122), (64, 80), (64, 96), (65, 81), (65, 97), (66, 70), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (68, 70), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109)]
def r1sG : List Nat := [6, 7, 14, 14, 14, 15, 15, 15, 16, 17, 18, 19, 20, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 32, 33, 34, 35, 36, 37, 38, 38, 39, 39, 40, 41, 41, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 48, 49, 49, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 58, 58, 58, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 76, 76, 76, 77, 77, 77]
def r2sG : List Nat := [70, 71, 30, 46, 78, 31, 47, 79, 80, 81, 82, 83, 84, 85, 30, 86, 31, 87, 88, 57, 89, 30, 90, 31, 59, 91, 30, 60, 92, 31, 61, 93, 96, 97, 98, 99, 100, 101, 46, 102, 47, 103, 104, 57, 105, 46, 106, 47, 59, 107, 46, 60, 108, 47, 61, 109, 112, 57, 113, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 57, 60, 120, 59, 62, 122, 80, 96, 81, 97, 70, 82, 98, 71, 83, 99, 70, 84, 100, 71, 85, 101, 88, 104, 89, 105, 78, 90, 106, 79, 91, 107, 78, 92, 108, 79, 93, 109]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [84787203032656, 47343881231918, 84899376554054, 82712936927328, 63965673107004, 73835039567456, 31951020437022, 84899107066950, 72800150706502, 84727308374086, 31951558168606, 83683396503376, 84890753917520, 47395218791993, 82699848926800, 82700050256454, 81527323969376, 84855923557984, 63896685190716, 49542938041902, 82579590891096, 84787708125264, 82700085579872, 60710338834000, 60710337781328, 80371976652368, 29752501358622, 82700538761286]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 4
  | 5 => 53
  | 6 => 274
  | 7 => 617
  | 8 => 359
  | 9 => 31
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdd7bcfc8d18897af413c04952ce7a673
  | 5, 0 => 0xd891b02dd5e059dfd4ea7ce1cd68b4bdc67ffb6fbea38cdabc349180ba226c89b91555e29ce943f0949184e591ac2ca6905f929987a499077fc0576c782862b875c28c2e741c7ccf6f7b57f56e522fdd68fabf5067b4a78b640c2f7763881fdc631ab42262d2c3e1608ffcc959aff0c258b38e344ee89f213ada7b8739fc3a763944224236a1c61336444b123233e2ae26aff38123735fed20126b2f1f91015d1f664e8d1f269ebe1db6fb2d1bd7bf05188fb6961373167412adb82012386412115910e40e42a1180e386c8a0bf637ee03733c2f
  | 6, 0 => 0x2ad5858c2963769328eef70c27880bf22720f59f26be484625661fcb23fa328623d03e7d2397183d23596cd72332933c22c7c6b42072e4b11f4f39c01f2cbab11f042e141ead564b1ea624071ce3a48d1c1dc3f11b01adcc1a8c17f419e1aea019be66e217f6bf5a170f9a5f157a80651539a1ac14643d5c1440b21a1293c0401159be9e1059af1c0f8857ab0f865a3d0e9869ed0e085ce50c443bd70c14b7660bf637ee0bc3dc650b68aee40b0232ab0a455a0e08c6f0cb07fae19b07dcc5940676cf5006639c350661576105d08ddc04d665f30470c84c0464aa59044a98c303eb20ac037338c203659f200361e98503298328014ff85f00e1c774008e0b9f
  | 6, 1 => 0x5c7aa1e25c3c46e25bdaea035b46e62a5b22d1cf5a17d85459310fee591270ca5822fa9f57fbbaa25547079455177035544d8df85354b80452a2317a51cad179517c9ede502d1fdd4db579ff4cb33a5d4cb1dd434ca58f824c594bac4c15e0bb4b9355e74ac5c2e54a219f0049ee62e4455dbaf4451357e944f0999344ed62f343be21b0434c1daa41f34c554191fa0b41054e4b402e30234008c28a3ea494f83e2e59313dcca3e33db66e923d2f7e003d08c6953ad6a221382e21a33803b63135757ca4350b9b293417139f33e6088d33d9d055325cddcd3162b9883051b30e302150a52f1e43642e5bf54a2e15d71d2dd4e77b2c03a81d2beed7482b8dd877
  | 6, 2 => 0x9854b29e97a13bbb971310b696f9a2f794d354bf923fc22391c091639143aee99030df6a8fc480288f95723a8f3590f38ebe12398cdb9e198ad96edd8a981aba89935718898716e387cdb1aa86a3b99686a2239d85eadf0485cc599584d871df84b1736e82dea46182d3a333826eac56813409ef8120078c80f1ac727e918fd77d8ca2467d7c17547cb38e017b1e37c17aa857d97a923dc17a5f9abe789afcba775505367521626374d71f6c729e57be712001ad6fa9417a6dfad40d6d63add46b5a6c7266c5d7b966a2bcbc6501d3a9640c2f776326c018630c956161111d83610d007c60ed734660972b8f5fa179f25f5d0ce15f1cf7b05d3a68625ccce4c1
  | 6, 3 => 0xe2594b05e1bd8902e18c11fbe043ab03dec768e8dec5f3a1de13410ddc011c16db116109daf4056fda14fed9d79063b1d6686236d645fdc1d61ecfcad5a299cfd23437f7cd057e70cbd3b00bc901cdcec893e8cec6fcb192c69f9cc1c6255191c3f74176c06c635dbec7f37dbd3316f1ba683543b9a6cec1b8118c6bb6d4968db6cec4dcb38adc33b2974aa2b263c82eb23e4226b165d6bab14025deb0b5161daf67a289ad8de509acd8abd0ac88a1bbac34a13aab5d4139aad23a99aa875999a9ae2056a5729ea1a5228525a2f5cc04a2b87f62a224fdaba1a9186ea0834824a05a7c92a05776a6a04229459c67beb79b6f59059aae89d39aae26299a9e0cf9
  | 6, 4 => 0xfe1f1045f7bf096cf6197ed3f2de92f2f10e0e19ef47644aef3cf654eef20231ee24d072ec0932f2ebf4cb54eac87085ea620ef3e9d688ece928d741e534237ce4eb655fe28ce39b
  | 7, 0 => 0x1135b87b11212935111ba5e110e841a41091180410820ec2105286ac10037fff0f1efc4f0ef5d93e0ec3d3160e1e793d0e150fb00de7e27f0dd046a20d1c85c60d13e27d0c3c827c0bb538790ba6353d0b7a9a260b0786ce0a8a9ccb0a35e04f0a15f3e709f56c9e09e8b8d709a42ae609a2783c0990f8f608c5f60d089a90f1088a1b86084e437e0843ffd70728576d06eb86ba06d02214067fba6506795472061c45b505e1c03b05b0d54a054c2f7504cf7e76049ddfeb0490ad91046b9328045ad59203e90c9103daa9df03ab2eb5036ac18803037fac02b5072001c0a2e7016b7ff100fcbcf600d459b800b2724200a6187500a4a32e0075077b005d1049
  | 7, 1 => 0x27e6dd3527af3d6926b8d8fd264359e625b8ea7e25444ead252081eb250832b5249ed5922477626023daaaca22bfdaee22776461225336432192358f20cd21e820bbe78c20909de8208e22142086e9f02014f6c61ffdbfd21fe02fab1cfaceec1c9ac4421c5e583b1bf5e1041bd7173a1b61e0a31ae869901ab409c31a42a17d1a3b5f2419796659191b9f8b19011df918de6b0e187aa23a1837f0ce17f82e6017f3691517c3824617b3d7d0175e0d31173fb09716fa15e016a10851168b241c163d2d1715fa42c915c9631715a94cee157a293414d1eced14a557e0146ac20b141eb6bc13870ab21360813613593a4e134094ce132ddf4e132cda2a12373fbc
  | 7, 2 => 0x404389863f66c3a93f0028873ec2541a3e43a00d3d2edc593d0b30453ce05d593cabcc2d3c763adf3c6ac7813b0f6b8c399946be395d73d2394c72bc390735c538dddf43388b982037253f0437185139367181b035d0566134f8f66034b1ebf233e1a2d333386e2b330b3971328181fc323c2d9e31d426d3314187b3313b15c13127751930ea05063096061d30298b252fa77c282fa1bc442ef0477e2ea2529b2e22eb642df3b1b72dd4e77b2dd1e7c02d475e712d46e0c92d10bf462cd3970b2c8ed7c32ba9d5592ba205482b57f9062b41ce8e2abcd6762a6e6cd02a23f4e029bb752129ae4774299b334d29118cb729018c1128a985ec28681886281857b9
  | 7, 3 => 0x54c5c3a15473a4ae543b8d5a5431929653e2c52953ba0d8353b315565346d486534169155340aefa53092e9b52bc5a995230629b518a81b55172d67050fcf2f14fad27fb4f7935564e2eba9c4deb8f024dcd86d54dab52544d66e6e34cb435194cafc42b4c63f2f74c2ad3174bfae40b4b4903c74b4226204b032b994ada54534ab16f904a0af35749f3b1cf49c744594991c11b489cf7d3489aa3a848471d164842a79c47c39e7f47abc88e4776b23b472c79c2466fb4c245e80e1b45aeee0a4598f8e74575c7ca454c684a45381c64449aec0f4458916443f0fb04437c268a434e2aa442d043244251943e4208802a412ad453410b6a3e40e2dda1407773e1
  | 7, 4 => 0x703d20ac6f0d31046eb76ff26e93a4626e91e9ea6e0f47026df490486dd9560d6d7205746cfe579d6cd579316c3955c36b4df5586b12ba756abcc9086ab8e6676ab70fe66aa1c1416a77507169f72db069728ab76937a9b768da22de6733971466f20776668774f6665c3713659cd13d65953af26543eb9c64e4a61b645d12ab63f6989a625d637661e772176083448560674cdf600d08be5fe1b2e85fb94ce95fab53705e0842b65e040a535dca229c5d4a518f5c79e6b45c7696b95c6f7e7f5c64ed535c5ebee25c4ac3c15be9bf4c5bdf3d865aaf4dde5a9abc305a1e2c7e5a0cd13059e265be596bc94357542c3156cf2e8f56b4d74f55b87fe25533c8e4
  | 7, 5 => 0x882757cf880cee8687c77d85875bae1686f7343186e9adc286e0833686db1858868b433b8645610e85eadf0485056fa584eb44ee84a63bd9848f919483b3d10983631c428334e44f83134f6282efcd1082ebb00982e797e48168d1ec813bbc6e80b0623380462b637e59516f7e1af66f7e0ebedd7e01dd267dd476297d58310d7d367cb37c5351487c0ee5d77b4e07a07b22aca07b0fbf7b7ae9533b79f31e1879bc33b478804a337713c9a176f61fc276eaa6907653c782762ce7f9762c3d857613468f75969a3f758df98c756ed074756ae3a2752e34e675220ce4747e6c5c744e17f473af0b607318b350720bcf6a71d4fb06713c407e70efcd9c708c04e0
  | 7, 6 => 0xa664adcfa620425ea488fc3ea43e9933a3f43a8ba3190697a312b97ca2feb719a2f70621a2d7f20ba2c013dda209c314a1c4a359a17cfcbda0fc03179f3403d49eeddbd39eb763869e4b06549e1e2fe69dede79d9cfce74e9cc42ee09c8707669c1dcc969b1b8eb39b0d9c679b0cbe509a552cae999572f698e9397c9787e53097318659970011f096416d5296380cbd9591ed1595738f3a94cd206b94b95f9b945273589305119f91945fd99163212f9144f39b9113a2ba910cf41090e847ba8f4736618edacb7f8e005f808d391bff8cd964bb8cb041aa8c6ed1b08c4661908c3df0498bd8e1a988dc4f8288c8444a88beec0688856b3a88816c49884a06e7
  | 7, 7 => 0xc5f8d7a5c56630fac5464492c537b917c4d47b91c4972eefc4273835c4198dc8c403ad38c2392c1fc220d8d2c21e179cc1ef4465c1609695c0979772c047c27ec03c5ecdbfce9f72bf63a033bf16cc31be86551cbcafb1cdbc8cd5b6bc7cbc86bba7e2a8bba4b099bb3418a8bafc974eb8f1c043b8d0c4b4b7f17decb7c8b347b7a1f54db78e6097b6c19e31b6abe16ab6a0808bb55bb435b39f40f0b34e3acdb3225e76b30ac071b2c13eabb1a32fb5b1144080b111bd77b010d0e0aff5525cafa095e0af586127af01d4f2adb39d25ad911e86ac9d4b7eac76ca47ac523555ac1622fbabde7ba7aba17a17ab2fb116aab8e90ba978411ba92d2baba6b7216c
  | 7, 8 => 0xdf56673fdf11c67edee297f6de6be389de4894d4ddf1c139dda7b50cdd5f9754dc63c412dbbe72bfdb87991cdb57c61adad3b4f7dabe21efdaa84752da49790bda222d67d9ec8cf9d9d7b00ad969bdaed9005009d8b3461ad72631afd70b5b35d6ac3d44d654ba97d5efd82ed5b7f70fd59440b6d502a5efd475fa2fd44277bbd40b140fd2b1965ad1b51155d1a91410d19f0515d17ff0ffd1465216d144a0a0d0a890fed0797279d0563805cf007eb0ceb75b5dce7c4248ce675148ce4ff5bace474e05cd7830fccd679067ccb0ea26cc660926cc5c9d4fcb214f4fcad1201bca8cb4aaca8794b4c9bc49cfc945605bc7cf4429c7b683f0c70134b2c6f52dc8
  | 7, 9 => 0xfe0093cffc5978d2fc01cb48fb619c8bf992519bf8f9f519f8727f8df76c416df55daa45f481c967f412e784f40e2feef3b2c976f19ff405f0b3b958f0ab1446f01c2521edb65947ed8889f2ed2e5410ec71d85eeae07d5be87e4c4ee8773174e84f7ceae83af8b5e7014dfae58bbf71e4a2fe27e441dd62e24b12eae241f56be22ca80ae223b97fe1fee47de1693d9fe091dd9ee06515a5e04dda4ae0277a65dfdd4bbc
  | 8, 0 => 0x2a134ad929cf964b28e43b1e28e371b927b71d74278bc27426c7b764263c19f42617efd525eb3ab625dedf7425b8ea7e25050bbd24582c8423c8f7f1237cdf752353bc64227c5c63211ed87820d44a15209f67771fdf7d941d29cf891cf51ab41c60800f1c4397801ac0a6871a69146e1a512f1a194af0fa19056fde168f19c1166078f41634e8be15ecdf7b1526407d14e4c63814a557e013b6b7da13741cbf12afea6012034bf410fb98ac10cf47f710bf0189105fae6e100673930e5087eb0e1b74d10dadfa5a0cd062b30c5d09e50b0609310a1fa6d6072f7f9a0681adb40650719204e2615e040b5797039fa6b502c61e3b011ae94c009aa86a00274461
  | 8, 1 => 0x53ad0ab1533f4b5653203740530624a652f4ce4052d9dbb35287781551b693ab4fd860234fd5168d4fd261444f47666b4ef8d9b44d6518eb4d1f0d0a4c976bcf4b9d19a84b8cf7014a46c8134a3e12424881287347aeab824747e7a8465611ed454ab35b44a1f91243ce3f71431145a441dca50e416b83fa4157e95440bb7374404bf1993fa2db913ee651823d4090303c82caf53c1a0eb13a9af68e39a231d33992875d392da8b6392c4c5d3758d8c13665029135fd664935d77e8e34ee810e3415ef49333debc032c6f13131b117213157935130f8a7682ecb0af82ecb07db2e1d54c32d9c2f0a2d7ec1e82cfa0dc62cf9bc572c54b4db2c07c3d52a68cb13
  | 8, 2 => 0x775fe21d7718055976f5200b763302ef7610422375ae762f744b2fc673effae773c806ee739aba4d7349f8067261ed79718bd788709007b3701382ee700d6a296ece9a516e9f6f316ddf9bf86dc9ac696ce1db266ccba2d86ba5f3e66b6945db6aef6af06aad1ab569a020e96810f87c679d2e7c6789331866a00faf65a9e55465a3f96a6589e6d0657e3cb1655ad617650d0185648b31c7640b0b2163e72fb7630983e06256236e61c4ca0961aab76f616e6cfb60de9ed75fe8db155e76f40d5e46c38d5e10b92b5cf92bd15ccd19515c5e68305c09abb45be9bf4c5b77f64b5b104e755abc8ed05ab1743c5a3189ca58d9d41758afec95582b812f54faa4b6
  | 8, 3 => 0x9dfe9e7c9d99e6009d5b548d9d1ccf2c9c853af59a6fb1559a24df7599f35381999769e49832770f980b9786974b55c39749932f971b78fa96bfd52d95b9b45394a40e8993ef512a92e0a5cc925f47ca90961f7f906cc8fd9052b6638fb8059a8eb428be8d2ca4e58d1ef3018cf9d90f8bf9ac1f8bf8ef468bd5dd3d8ab1aaa88836d17687d44ae687229b29869920c38595705b845f52cd843c130383a2a3aa8379858d8315531882bdd06b82912c538245fc6c81fd568a80f867437f1aac2e7eb1fcf27e5546467e439ce07e29b6107e29734e7dbe67387cc55b347c64df8a7c5b23ec7b6994847b4f81ea7b34b1e67ae5581c7a4f05177a4a86af7761408c
  | 8, 4 => 0xdd836026dd2676c2dcdb46dbdc73032bdb22e5a3d9d02d79d980a4dad909a4cbd8a058a1d76b586dd303e22ad18f0176cf7e006acde2b13cccbd1ea0cb9ed109caa8a944c963e4c0c949d226c89dcc01c4c3a943c3a8c66bc188a4c0c01f313fbe9151c1bcfa3e40bceb6dddbc99bf6dbba1d803bb73ec4ebac7e909ba7e2584ba6412eab91526ddb8aa9a25b816bc4ab77b7096b7709ca2b7304f88b6b87180b6ad522db64ac61eb38bd90ab36f1e86b3491b5db3294770b30751c1b110a28cafdf0f0dae9a4c6fadb40031ad59fbe6ac857047ac4113c9aba938e9ab5143c1a9dcb0daa8f285a3a69ea38aa6132c8fa5979a20a54897d8a477a9949f3ab248
  | 8, 5 => 0xff42f187fd95197efd6648a9fa7fc083fa46cffdfa15893bf88aecd1f7f40dc3f65cc7a3f50052a3f4abbd70f498f3c6f37db4a2f2d80fa1f0e506c5f0c1a738ef56e089ef463ff4ece089b5eb9a0147eb94363ceb693e5be8d3dd55e7529919e62d067de60659a2e605e7c2e5b3348ae5439b84e4ee52bee48b24f7e1e9a166e1b418c1e19a597ce1424fc0e11b01c6e08c5b21deea97d0de1a2cf5
  | 9, 0 => 0xfbb07c3ff4ea3e47e2409462d54d50f2cd3d5fe9cd087d4bc56e85b2c2f82f95b777c4cfb398956eac905a35aa179779a4f402a585e9baae7be7163e4f82f77d4d8b8bdc4328eb013d421e44343d60ba2efa42272eaf12402a92cbe4227957f71b37b025120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0fa00fa00fa00fa00fa00fa00fa00fa00ffff0000ffff0000fa000000fa000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffff0000ffff0000ffff0000ffff0000ffffffff00000000fa00fa0000000000c0c0c0c0c0c0c0c0c000c000c000c000ffffffffffffffff0000000000000000
  | 0, 1 => 0xfafafafafafafafafafafafafafafafaff00ff00ff00ff00fa00fa00fa00fa00ffffffff00000000ffffffff000000003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f0000ffff0000ffff0000ffff0000ffffffffc0c0c0c0c0c0ffffc0c0c0c0c0c0ffffffffffff0000ffffffffffff0000ffffffffc0c0c0c0ffffffffc0c0c0c0
  | 0, 2 => 0xff00ff00ff00ff00ff00ff00ff00ff00fffffa00fffffa00fffffa00fffffa00fa000000fa000000fa000000fa00000005ff05ff05ff05ff05ff05ff05ff05fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccc800c800c800c800ffff000000000000ffff000000000000ffffffff00000000ff00ff0000000000
  | 0, 3 => 0xccccc0c0c0c0c0c0ccccc0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0ffff0000ffff0000fafa0000fafa0000fa00c000fa00c000fa00c000fa00c000f0f0f0f0f0f0f0f0f000f000f000f000ccccccccccccccccccccccccccccccccfffffffffffffffffa00fa00fa00fa000000ffff0000ffff0505ffff0505ffff
  | 0, 4 => 0x5ff05ff05ff05fffa00c800fa00c800fa00c800fa00c800fafafafafafafafafa00fa00fa00fa000000000000000000fffffffffffffffffafafafafafafafafaaafaaafaaafaaaffffffff00000000fafafafa0000000000ff00ff00ff00ff00ff00ff00ff00fffa00fa00fa000000fa00fa00fa000000
  | 0, 5 => 0xffffffffffffffffc0c0c0c0c0c0c0c0ff00f000ff00f000fa00f000fa00f000ffff0000ffff0000ff000000ff00000000000000ffffffff00000000ffffffff00ff00ff00ff00ff05ff05ff05ff05ffffffffffffffffff05ff05ff05ff05ffffff0000ffff0000faaa0000faaa0000050505050505050505ff05ff05ff05ff
  | 0, 6 => 0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8fff0fff0fff0fff0faf0faf0faf0faf0f000f000f000f000f000f000f000f000cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffffffffffffffff00ff00ff00ff00fafaaaaafafaaaaafafaaaaafafaaaaa
  | 0, 7 => 0xf0f0f0f0f0f0f0f0fff0fff0fff0ffffafa0000fafa0000fafa0000fafa0000fffffffffffffffffaaafaaafaaafaaaffffffffffff0000ff00ff00ff000000ccccccccccccccccc8c8c8c8c8c8c8c8ffffff00ffffff00ffffff00ffffff0033333333333333333333333333333333ff00ff00fa00fa00ff00ff00fa00fa00
  | 0, 8 => 0xfffffffff0f0f0f0fafafafaf0f0f0f0fafac0c0fafac0c0fafac0c0fafac0c0fffffffffffffffffafafafa00000000ff05ff05ff05ff05ff05ff05ff05ff0505050505050505050505050505050505faaafaaafaaafaaafaaafaaafaaafaaaffffccccccccccccffffccccccccccccffffffffffffffffcccccccccccccccc
  | 0, 9 => 0xff00ff00c000c000ff00ff00c000c000fffffffffffffffffafafafafafafafafffffffffa00fa00fffffffffa00fa00fa00fa0000000000fa00fa0000000000ff00ff00cc00cc00ff00ff00cc00cc00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ff00ff0000ff00ffff00ff0000ff00ffff00ff00f000f000fa00fa00f000f000
  | 0, 10 => 0xfffffffff0f0f0f0ff00ff00f000f000f0f0f0f000000000f0f0f0f000000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ccccccccccccccccc0c0c0c0c0c0c0c03a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3acccccccccccccccccc00cc00cc00cc00ffccffccffccffccffccffccffccffccfafafafafafafafafafa0000fafa0000
  | 0, 11 => 0xffff0000ffff00ffffff00ffffff0000000000000000050505050505050505000500050005000500050005000500fafffafffafffafffafffafffafffaff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffaaaaaaaafafafafaaaaaaaaafffff0f0fffff0f0fffff0f0fffff0f0fefefefefefefefefefefefefefefefe
  | 0, 12 => 0xff00ff00ff00fffffff0f0f0f0f0f0fffff0f0f0f0f0f0ff00ff00f000f000ff00ff00f000f000fafafafa00000000fafafafa00000000ffffffff00000000fff0fff000000000ffffffffccccccccff00ff00cc00cc00cccccccc00000000cccccccc00000000feccfeccfeccfeccfeccfeccfeccfecc
  | 0, 13 => 0xfffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000ffccffcc00000000f00ff00ff00ff00ff00ff00ff00ff00fffffffffffffffffaaaaaaaaaaaaaaaafffffffffafafafafffffffffafafafa05050000050500000505000005050000fe00fe00fe00fe00fe00fe00fe00fe00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 0, 14 => 0xff00ff00ff000000ff00ff00ff000000cccc3333cccc3333cccc3333cccc3333cccccccccccccccccccccc00cccccc00fac8fac8fac8fac8fac8fac8fac8fac8ffffffffffffffff0505050505050505ffaaffaaffaaffaafaaafaaafaaafaaa333333333333333333ff33ff33ff33ffcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd
  | 0, 15 => 0xc5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5fffffffffffffffff0f0f0f0f0f0f0f0ff000000ff000000ff000000ff00000000fa00fa00fa00fa00fa00fa00fa00faffff00000000ffffffff00000000fffffffffffffffffffffafafafaaaaaaaaaffffffffffffffffffffffff00000000ccccc8c8ccccc8c8ccccc8c8ccccc8c8
  | 1, 0 => 0xffffffffccccccccffffffffcccccccc05550555055505550555055505550555ffffccccccccccccff00cc00cc00cc0032323232323232323232323232323232fac0fac0fac0fac0fac0fac0fac0fac0fafafafafa00fa00fafafafafa00fa00ff00cc00cc00cc00ff00cc00cc00cc00ffffffff00000000ffffff0000000000
  | 1, 1 => 0xfafafafaaaaaaaaafafafafaaaaaaaaafaaa0000faaa0000faaa0000faaa0000fffafffafffafffafffafffafffafffaffffffffffffffff00ff00ff00ff00fffff0fff0fff0fff0aaa0aaa0aaa0aaa0c8c8c8c8c8c8c8c8c800c800c800c800fafac8c8fafac8c8fafac8c8fafac8c8ff00ff00ff00ff00aa00aa00aa00aa00
  | 1, 2 => 0xcfcfcfcfcccccccccfcfcfcfccccccccffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000fafafafafafa0000fafafafafafa0000fff0fff0fff0fff0fff0fff0fff0fff0fafac8c8c8c8c8c8fafac8c8c8c8c8c8ff00ff0000000000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f000f000
  | 1, 3 => 0xaaaaaaaaafafafafaaaaaaaaafafafafcccccccccccccccccc88cc88cc88cc88f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0fafafafac8c8c8c8fafafafac8c8c8c8aaaaffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaffaaffaaffaaff00000000000000005555555555555555ffffcc00ffffcc00ffffcc00ffffcc00
  | 1, 4 => 0xffccffccccccccccffccffcccccccccccc00cc00cc00cc00cc00cc00cc00cc00ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fafafafafafafafafafafafa00000000aaaaaaaaffaaffaaaaaaaaaaffaaffaaffffffffffffffffffff0000ffff0000ffffffffff00ff00ffffffffff00ff00ccccccccc0c0c0c0ccccccccc0c0c0c0
  | 1, 5 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfff00c000ff00c000ff00c000ff00c000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaaaaaaaaffffffffaaaaaaaaffffffff
  | 1, 6 => 0xf000f000f000f000f000f000f000f00aa00ff00aa00ff00aa00ff00aa00ff00ccccccccccccccccccc0ccc0ccc0ccc0aaffaaffaaffaaffaaffaaffaaffaaffff00ff0fff00ff0fff00ff0fff00ff0fffff0000ffff0000fff00000fff00000ff00f000ff00f000ff00f000ff00f00000000000000000000f0f0f0f0f0f0f0f
  | 1, 7 => 0xffffffffffffffffff00ff00ff000000ffffffffffffffffff00ff00f000f000fffffffffffffffffafa0000fafa0000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaff00ff00ff00ff00ff00cc00ff00cc00ffff0000ffff0000f0f00000f0f00000ff00cc00ff00cc00ff00cc00ff00cc0000ff0fff00ff0fff00ff0fff00ff0fff
  | 1, 8 => 0xff00f000ff00f000ff00f000ff00f0ffffffffffffffffeaeaeaeaeaeaeaeaffffccccffffccccff00cc00ff00cc0033333333333333333030303030303030ccccccccccccccccccffccffccffccff00ff00ff00ffffff00ff00ff00ffffff33333030333330303333303033333030f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 1, 9 => 0xfffffffffffffffffff0fff0fff0fff0cccccfcfcccccfcfcccccfcfcccccfcfffff0000ffff0000ffaa0000ffaa0000ffffffffffffffffaaffaaffaaffaaff30303030303030303030303030303030ff00ff00ff00ffffff00ff00ff00ffffccccc0c0ccccc0c0ccccc0c0ccccc0c00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
  | 1, 10 => 0xff00f000f000f000ff00f000f000f000f0f0f0f0f0f0f0f0f0f0f000f0f0f000ff00ff00ff00f000ff00ff00ff00f000ffff0000ffff0000aaaa0000aaaa000000003333000033330000333300003333ffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3
  | 1, 11 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffff0f0fffff0f0ff00f000ff00f000fffffffffffffffff0f00000f0f000000f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbf0f00000f0f00000f0f00000f0f00000ff00ff00fc00fc00ff00ff00fc00fc00
  | 1, 12 => 0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeefffff000fffff000fffff000fffff000cccccccccccccccccccccccccc00cc00ffffffffffffffffffffff00ffffff00aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeef0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f333333333333333333300330033003300aaffaaff00000000aaffaaff00000000
  | 1, 13 => 0xff00ff00cc00cc00ff00ff00cc00cc00003333333333330000333333333333ffffffffff000000ffffffffff000000ff00ff00cc000000ff00ff00cc00000000000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffffff000000ff000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 1, 14 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affffffffffffffffffccffccffccffccffffffffffffffffff00ff00cc00cc00aaafaaafaaafaaafaaafaaafaaafaaafcfcccfcccfcccfcccfcccfcccfcccfccaaffaaaaaaffaaaaaaffaaaaaaffaaaaccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00cc
  | 1, 15 => 0xccffccffccccccccccffccffccccccccaaaafafaaaaafafaaaaafafaaaaafafaaaaa0000ffff0000aaaa0000ffff000000ff00ff33ff33ff00ff00ff33ff33ffaaaaaaaaffffaaaaaaaaaaaaffffaaaa003300330033003300330033003300330f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cff00ff00ff00ff00f000f000f000f000
  | 2, 0 => 0xaa00aa00ff00ff00aa00aa00ff00ff00fffffffffffffffff000f000f000f000ff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffffffffffffffffffff000000000000000000ff000000ff000000ff000000ff0f0f00000f0f00000f0f00000f0f0000
  | 2, 1 => 0xff00ff00ff000000ff00ff00ff0000f0fff0fff0f0f0f0f0fff0fff0f0f0f0aabbaabbaabbaabbaabbaabbaabbaabbffff00ffffff0000ffff00ffffff0000aaaaaaaaaaaaffffaaaaaaaaaaaaffffff00ff33ff00ff33ff00ff33ff00ff33c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc000f000f000f000f000f000f000f000f
  | 2, 2 => 0x5500550055005500cccfcccfcccfcccfcccfcccfcccfcccf33303330333033303330333033303330ff00ff00f0000000ff00ff00f0000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ff00ff00ff00cc00ff00ff00ff00cc00fff0fff0f0f0f0f0fff0fff0f0f0f0f0ff00ff00ff00ff00ff00ff00ff000000
  | 2, 3 => 0xf0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffcc00000000000000000000ffff0000ffffffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000000000000000ffff000000000000ffffaafaaafaaafaaafaaafaaafaaafaaafa
  | 2, 4 => 0x33330000333300003333000033330000ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff0000000000ffffffffffffffffffaaffaaffaaffaaffccccccffccccccffccccccffccccccffffffff00000000aaaaaaaa00000000ffccffccff00ff00ffccffccff00ff00
  | 2, 5 => 0xfffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffcccc0000000000000000333333333333333300ff00ff0000000000ff00ff00000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f00000f0f00000f0f00000f0f00000f0f0fffffffffff0fff0fffffffffff0fff0
  | 2, 6 => 0x33003300330033003300330033003300ffffffffffffff00ffffffffffffff00ffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffccccffffcccc0000cccc0000cccc0000cccc0000ccccfffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00ff00ff00ff00ff00cc00cc00cc00cc00
  | 2, 7 => 0xfffffffffffff0f0fffffffffffff0f0ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffffffffffffff0000fff0fff0ff00ff00fff0fff0ff00ff00ffffff00ff00ff00ffffff00ff00ff00ffffccccffff0000ffffccccffff0000ffffffffffffffffcc00cc00cc00cc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2414060020241007030014000202810008000180802004
  | 5, 0, 0 => 0x34061c020014000d01838180050000c041b0d001400090505c1e0050000c2006020014120801818080060000c3202020014000d0b81030005048200e17078018000d0b05408005000340814058014000d0284c2400500024220602001400030803c0200500034060e020014000d0303016005
  | 5, 0, 1 => 0xc440e020014000d0181028005040340e0303001800020284c34005000340626020014000d1281016005000340619008014002406818080b50000c2023008014000d01864180050000c4404108014000d01880080050003406060f8014000303008080050003406060f0014000d0b87418005
  | 5, 0, 2 => 0x901a0303031400060202c58005000341c04058014000d01810560050000c44060200140017110101600500034060415001400030809408005000342e2902001400030b8080800500034060c0a0014000d0181050005000340606008014000d0500c0c0050005c441d020014000d018104e005
  | 5, 0, 3 => 0xd018b808005000405a0f020014000d0c81016005000901a03020514000d0189418005
  | 6, 0, 0 => 0xc1e06020b000c00080b426331c8018000d0181826120030001a031c03c08006000340606098dc00c000680c6c350d0018000d0183c1c040030001a0309810280060003406131a0cc00c000680c26320a0018000d018c460040030001a03030bc080060003406060a81000c000b874261a16001800030803c361a003000480d0185c1e0c6
  | 6, 0, 1 => 0x3406440210c00c000185c8404160018000d2080c0c1300300006100d8cc72006000342e1d098ec00c000000c0c04160014000d0181880040030001a2d0d0cc7e006000001a030701000a001203406171f0118000d0185c7a040030001a1707874080060004478130d0cc00c00068183404058018000d01838263b0030001a3a0181808006
  | 6, 0, 2 => 0x3406440781000c000680c621e198018000d0193c1e040030001a310781016006000901a030304c72c000685c9c04058018000d0181808210030009a032604c3400600034064b250cc00c0001924261a198018000d01920261a003000061909868580060003406172381000c000680c2e46020018000d0185c8a04003000000d0b87408005
  | 6, 0, 3 => 0x34b2030301000c000680cb00602001800032b95834330030001a032a818080060000c2e220995000c00000340619020014000d0183834040030001a031284c720060003406311281000c000685c0843058018000d019380c040030001a030b83ca6006000b42652198b000c000680ca206020018000d0185ca0040030001a030786408006
  | 6, 0, 4 => 0x3406170217400c00080b42604198018000d09868280b003000202d099486600600034064b0781000c000680cb804108018004d0680c0c04003000480d0185c0c0460002422060986800c000680c6242020018000d01868b6140030201a030b8f80800700034060e0986800c000685c3a1a020018000d0181808430030001a030b96808006
  | 6, 0, 5 => 0x342e640202c00c000198c361a19801800033104cc23300300006101186c340060000c20060986800c000680c321a02001800240680c1e0410b0001a0330018080060000c201b020cc00c000680c2e3602001800030c808261a0030001a030304c760060000c201b290cc00c000804c34332f8018000d0185c4a040030001a030b810bc006
  | 6, 0, 6 => 0x3406250994800c00048442e0f020018000d0183c0c0c00300006310803c0800600034060e0995000c000680c2e15020018000d01864361a0030001a0332018080060003406690781000c0012034060609811800030b9a03433003000480d0181826326000342e0f0602c00c000680c1e04338018000d3300c0c1a0030001a033283c08006
  | 6, 0, 7 => 0x34060f0205000c003780c2e6402001800031104c3421003000066e09948660060003406200986800c000400c2e6402001800090680c0c040030001a0336868660060000c0c020986800c000185c44131c801800000680c0c0c002800061711010d8006001ac1a030301000c000680c2e04350018000d0189426040030001a031284c64006
  | 6, 0, 8 => 0x3406300208400c000680c0c1b0d0018000d0185ce80400300006101a81066006000001a030205000a000680c2e04398018000d018640c0400300006170803c080060003406310210c00c00068182639058018000d0d868665f00302410030b83c080070003406173901000c00080b434332d801800030804c66710030001a030304ce0006
  | 6, 0, 9 => 0x34060e098e400c000680c34040a0018000d01894345b0030001a033b83c0800600034060e021b000c00120340c130d02d800030803c26520030001a17099d866006000345a133a8cc00c000685c0c0405801800240680c0c1a2db02410070b84c660070000c201b008cc00c000681c060602001800100d868660b00300006100980466006
  | 6, 0, 10 => 0xc440e0986800c000680c2e0c21801800790680c0c0400300006171104c0800600034061e1988400c000680c261a0a001800030b88826320030001a0f02084160060003406260986800c000680c0c133c0018000d018c41e0c0030001a2509868160060003406313201000c00120340617180118000d0185c9c0c003000120a0b84c66006
  | 6, 0, 11 => 0x340619098e400c000680c261a140018000d0190808210030001a034087866006002005a130d0cc00c000680c2e7f020018000d0185c1c040030000617111f8080060005c441d0986800c00068e8fa0f020018000d0304c080b0030001a0307810f8006000340c131902c00c003d85c261a198018000d0184c34270030001a030b9e808006
  | 6, 0, 12 => 0x3406173203000c080681c061707801c000d018d40888003000480d0183c0c0460021c1a030301000c000680c2e04430018000d018c41e010030001a034284c660060003406060205000c000680c0c13420018000d018440c04003000480d0185c3c3360003406830301000c000680c2e133f8018000d0185d0404003000480d0b83c080b6
  | 6, 0, 13 => 0x34062509a2800c000680c261a150018000d018c40c04003000000d01894080050000c20250986800c00068280617078018000d0185d1204003000061711068b60060003406311181000c000680c2e2202001800240680c2e420230001a030b8640800600034060e0981000c000680c1c13190018000d0183c4a0400300000240680c0c045
  | 6, 0, 14 => 0x3406060202c00c000680c2e8e020018000d0189434040030001a030210c420060000c2e4e1101000c000680c3213020018000d01a340c040030001a030c84c64006000901a030306808c000680c9c04108018000311018261a0030001a030781118006000405a1b0d0cc00c0006818345b058018000d018d4348b0030001a03071f808006
  | 6, 0, 15 => 0x3406311180400c0001840a4332d8018006b0185cc8040030001a030304ca4006000901a030b81086c000680c2e5c020018000609868162c0030001a0e09868160060003406170303000c000680c261a158018000d09948665f003000120d0b8f8080060000c20900d0cc00c000680c1c1a2d8018000d0ba3c080b0030001a03098e428006
  | 6, 1, 0 => 0x3406174a01000c000680c2e0f3f8018000d01864345b003000480d0184c341460003406930301000c000680c2e92098018000d019381c040030001a03031f8080060003406190984800c000680c1e0c108018000d0185c3c6c0030001a030b810280060003406640208400c000680c2e7f218018000d0185d06040030001a034881808006
  | 6, 1, 1 => 0x1707810162c003000202d0784c34006
  | 7, 0, 0 => 0x3406770d0ccb600700034060f03068b60070000c20130d0ccce00700035307d0986866007001ac06173204c340070003406174b8ccb60070000c26041988458007000352c130d0cd2a00700034621b0d0cc160070003406173f0cc1800700034063109804660070000c2e0f1104c34007000901a030b84c344370003406172e04c3400700034061009948660070003406170981110007
  | 7, 0, 1 => 0x34068d0b83c080070002406173204c340070000006171104c340060003406173204c72007000342e2d0d0ccb600700034061709a78d80070000c2e300986858007000901a030ba74343370003406174e04c34007000901a030b83c34047000901a030b84c349b70003406130d268ce0070003406170d264b6007040340e030b84c660080003406310d804660070003406910304c34007
  | 7, 0, 2 => 0x3406172704c080070003406172704c6400700034061709868280070020006310986866007000001a0303068b60060003406640986842007000342e130d26416007000342e331c96c1600700034ee130d0cc1600700034067d09948660070000c2e130d28c58007000341e0609868160070003544030304c3400700284069109810660070003406173f28066007000340617098693e007
  | 7, 0, 3 => 0x1a0609868160060003406312b010660070003406930304c34007001bc1a030b83c080070003414030b84c660070003406170d2a0b60070003406a709a986600700034064e0704c3400700034063109a94660070003406310784c08007000201a030b83c080070003406310784c640070003434332d884160070003406063f04c340070003406310784ca40070003406175204c34007
  | 7, 0, 4 => 0x342e130d2a0160070003406b10784c34007000342e1b0d0cc160070003406170981086007000340617020cd60007000340617098c88600700034064b09868660070003406af0d0cd5c0070003406170781016007000342e420986816007000340617360e4b6007000355a3109ab06600700034067709868d8007000340631558ccb60070003406aa0981066007000342ea9020cc16007
  | 7, 0, 5 => 0x340617020cd6e007000340617098696c007000342e13360e41600700034747d0d0ccb600700034063109ad46600700090061709810662c70003406130d2d1180070003406174a04c340070003406b30986866007000001a030b8c008006000340617271f8080070005c261a4d82c5800700034061a3616c42007000c45a130d0cc58007000342e4e0e84c340070003564310986866007
  | 7, 0, 6 => 0x3406175e84c340070000c62130d2a058007000342e135e068160070003406bb0986866007000901a03498d4343370005c1e130d02c580070003406175d0106600700034261a36084160070002422310986866007000340613020cd18007001bc2e560d0cc160070003406b90d0ccb600700034061754810d80070003406130d0cd7000700034061709811360070000c2e0f0d16c58007
  | 7, 0, 7 => 0x34747d09868d80070003406380784c340070003406bf098686600700034060f0704c3400700034066509868660070003406311804c34007001bc06172b068d80070003406060a84c340070003406b1098cc720070003406174883c08007000901a170d0ccb60b70003406130d0cd1867700034a213530cc160070003406be09868660070003572130d0cc16007000901a030b990261a7
  | 7, 0, 8 => 0x340617601006600700034064b600686600700034065109a98d80070005c5a130d0cc580070021c064b09984660070003406b909868d80070003406170d220b6007000340617098cd820070003474030304c340070003544030b83c0800700034061b0d0ccce007000342ec00d0cc1600700024227709868660070021c2e13308cc160070003406911a81066007000c4202d0986866007
  | 7, 0, 9 => 0x3406930b83c08007000342e132a0cc16007000342e4a0d0cc16007000342e130d22016007000340617098cd88007001bc06652b0686600700034063109869340070005c26331c82c580070003406060990034007000340617079f808007000001a030704c3400600034061709ad0720070003406171e84c34007000342e13558cc16007000340613618ccce0070003406130d0cd84007
  | 7, 0, 10 => 0x342e041996c160070003406170304c7200700034061727068b60070003406172384c3400700034061709aacd80070003406173204c080070003406173204c64007000340613290cc420070003406c509868660070003406440986886007000001a030b878660060004c34331082c5800700034061760068d80070021c061709984d8007000001a1707810160060000c62100d86866007
  | 7, 0, 11 => 0xd72130d0cc580070003406ca0986866007000340613648cc4200700034620f0986816007000901a035884c343370003406170d0cd900070003406170986946007000342e4e09868160070003406130d0cd8e0070005c202d0986866007000340606098684200700034061709b1808007000001a0307818080060028522130d0cc16007000000610099486600600034063107868b6007
  | 7, 0, 12 => 0xc2e100d86866007000342e130d10c16007000340617078bc0800700034064e0304c34007000359a1709868d80070003406135e010420070003406170986998007000001a030b908080060003406170986934007000342e1319b2c160070003406510304c34007000340617021b0b600700000000d018180800500034060f0c84c340070003406440784c3400700034067e020cc42007
  | 7, 0, 13 => 0x342e0f0d010160070003406d10d0ccce00700034061319830420070003474030b83c080070003406176806866007000001a030c84c340060003406cf0d86866007000902e130d0cc162c700034060f098e442007000342e13021b016007000340631198e4b6007000901a030b84c34b4700034061709b386600700034061a1996d18007048340e1709810660080003406311284c34007
  | 7, 0, 14 => 0x34063154810660070000cdc31098686600700034061707900080070003406d50986866007000340606098688600700034061709b5072007000346213198e41600700034b2030304c34007000342e13560cda600700034063109868668c700034261a19a3016007000340617099b196007000342e9d0d0cc160070003406580304c340070003406af020cc4200700035a4130d0ccce007
  | 7, 0, 15 => 0x901a030b84d923370003406174e868d800700034065c09868420070003406d9020cc420070003406d809868660070003406d7098686600700034063109869500070003406b10981066007001341a030304c340070003406316b0686600700034060f03068080070000c20130d14866007000901a030b818261a70003406130d350420070003482030b83c260070003406312104c34007
  | 7, 1, 0 => 0x3406176f810660070003406de09868660070003406176e8106600700034067709868660070003406310d0cdb80070003462130d0cdb6007000001a030306808006000901a030b84d780470003406171284c3400700034061709868bc007001bc06312b0686600700034061709868ba00700034061709869b400700034063109b0c6600700034064b0784c3400700034063c0986866007
  | 7, 1, 1 => 0x348203098cc420070003406510b83c08007000901a030784c342170003406600304c34007000340635020cc420070000c20130d8686600700034061732068b6007000901a030b84c660c70003406171b04c34007000901a030b83c2639700034063109af0340070003406130d380420070005c26041982c58007000340617098116800700034061707810420070003406b109b2466007
  | 7, 1, 2 => 0xc207d098686600700035c82d09868660070003406130d38c42007000901a030bb64083370003406550b83c0800700034061771068660070003406172704c760070003406170304c0800700034060f09868ce00700034063160068660070003406170304c64007000342e640986816007000340631098cdc20070003406172703c080070003526350d0cc1600700034064b098cc72007
  | 7, 1, 3 => 0x3406170d0cdb8007000342e130d0cdb6007000001a031883c0800600034061709869d00070000c62100784c340070003406931a868d80070003406640304c3400700034061707810860070003406690784c340070000c2e130d39c58007000001a030b9380800600035cc7d09868660070003406172c03c0800700034061709b0c6600700034063109aac6600700034063109b9466007
  | 7, 1, 4 => 0x34060f098c842007000340613198e4ce007003b4069109868660070003406ec0986866007000001a030b81086006000340631290ccb6007000355a032584c6600700035a43109868660070003482034084c660070003406316886866007000342ed90d0cdd60070002422170784c34007000342e1a3616c1600700034061709869d40070680d22e90986866008000901a03098cc72217
  | 7, 1, 5 => 0xc6210098cc7200700034061709811a8007000346213020cc16007000355a13560cc420070003406ab1996c42007000241a030304c34007000346213290cc16007000340617098cdc2007000901a410185c26337000340617098cddc007000340613528cc420070000c2e2209868d800700034060f0981042007000340631020ccb6007000901a030b8d408337001ac1a030304c34007
  | 7, 1, 6 => 0x3406130d0cdde0070003406910d868660070003562130d0cc160070000c2e100784c3400700034063109868860070003406310d0cc7e0070003406135a0e4420070003406173904c34007000242217098cc72007000340631098cd9600700034060f0986828007001bc06173204c340070003406130d33118007000901a032584c3433700034202d09868660070003406b10d0ccb6007
  | 7, 1, 7 => 0x34063107868080070003406176886866007000340617798ccb60070005c34332d82c580070003406100d868660070003406130d3c8420070000c20131a8686600700034cc030b83c340070003406170d2d0b60070003406172706808007000001a03098682800600034061709868e60070003406190304c340070000c2e13540e4580070002422130d0cc42007000340613788cde0007
  | 7, 1, 8 => 0x342e13290cc160070003406170d0108600700034061707990080070003406300986842007000901a030b84d4a337000901a030b83c260470000c20130d29866007000342e130d2d0160070003406b109868d8007000901a030b83c2632700035a41709868660070003406f509868660070003406314e868660070000c261a54084580070003406173a04c3400700034061709869e8007
  | 7, 1, 9 => 0x1a030b83c18006000342e0609868160070005c261a3602c58007001ac1a030b83c08007000001a030b990080060000c20130d0cc420070003406aa09868660070003406170d16dee0070003406310786c3400700034064b09810660070000c2e10098cc720070003406f6099486600700034061703068b6007000901aad0b84d58337000340617099c086007000901a030baac665b7
  | 7, 1, 10 => 0x342e135e010160070003406170784ce000700090061709869502c70000c2e130d3ec58007000340613530cdf40070003406770784c340070003406170d0cdf200700034060e09868d800700025227d0986866007000241a030b83c08007000901a030986968217000342e7e020cc160070009012110b84c34337000342e13648cc160070003406177c010660070003406130d33042007
  | 7, 1, 11 => 0x3406170d350b600700034621a1996c16007000342e131983016007000340613020ccce007000342e130d3f816007000340613290ccce0070003406313204c34007000901a030b8c0261a70003406310d8cc72007000342e0f098e41600700034061709b24d80070000c2e130d3f4580070000d62130d0cc580070003406130d0cdf800700034060f0d16c42007000901a030981066217
  | 7, 1, 12 => 0x3406331c96c4200700024221709810660070003406173206808007000340617099b0180070003406172704ca800700034fa130d0ce020070003406173d04c34007000342e13500cc1600700034061709a64720070000c62100981066007000340677098cc7200700034060f0304c720070000c62100994866007000340617020ce000070003406137f8cc42007000341e130d08416007
  | 7, 1, 13 => 0x3406a9020cc420070003407050986866007000901a030b83c345b700000202d098686600600034061709c10660070003426331c884160070003406170704c340070000c2e13022a0580070000c2e223f04c3400700034061781868d8007000001a030304c7200600034747d0784c3400700034060f09868f80070002604170986866007000340613022d0420070003406130d26442007
  | 7, 1, 14 => 0xc2e1009810660070000006100d8686600600034061707818080070000c2e100994866007000340613360e44200700034061709b18340070003406174104c34007000901a170784c340b70003406130d2a042007000340617830106600700034061b0d0cc42007000342e35020cc1600700034064209868420070003482030b8ccb60070003406176c810d800700034061709aa072007
  | 7, 1, 15 => 0x3406135e06842007000901a030b8cc725b7000901a033b84c343370003406170986a16007000901a0307818261a70021c1a030304c340070003406171a810d800700034070a0986866007000340617098690c00700034060609868280070003406110304c34007000340613848cc420070003406350d0ce10007001bc06560d0cc420070000c2e130d41c5800700034747d098cc72007
  | 7, 2, 0 => 0x3462130d0ccbe0070000c2ed9020cc58007000901a030baa40833700034060f1284c3400700000480d01818261a60003618130d0cc42007000901a17098cc720b70000c2e130d35058007000c4261a1982c580070021c1a030b928660070003406310986968007000901a030d0ccb621700034068109868660070003482030b84cd80070003406131a86910007000001a030b81808006
  | 7, 2, 1 => 0x34261a1999c16007000340613558cc4200700034061709a2072007000342e13528cc160070003406310d81066007000342e0f09810160070003406311184c3400700034070e0d0cc42007000342e0f098c8160070003406310d948660070003406170986a1a007000901a130d0cc420b7000901a030b908261a70003406c00d0cc420070003406170c84c3400700034061a1996cce007
  | 7, 2, 2 => 0x34061a5a16c42007000901a3a3e84c3433700034060f0304c080070002422170d0ccb600700034060f0304c6400700034060e3f04c3400700090de030b9583433700034063109b2466007000001a0307810420060003406132a0cc420070000c62100d0ccb6007000342eab1996c160070003406130d220420070003406311186c340070003406310304c34007000001a031284c34006
  | 7, 2, 3 => 0x34061709bcc6600700034060f0986918007000340617559b0b60070003406172704c720070003406041996c420070003407111a86866007000901a032884d4c3370000c2e1a5416c5800700034063109af008007000901a030b84d781a700034061727010d8007000340710098686600700034061709a94d800700034061709811320070003406130d0ce1e0070003406770981066007
  | 7, 2, 4 => 0x34061319b2c42007000340617098e48600700034071409868660070021c1a030b83c08007000901a030bb003433700034064e09868420070003406170784d080070003406110b83c080070003406318986866007000340631098cc18007000001a030304c08006000001a030304c6400600034061703068080070003406310784c72007000340712098686600700034261a5a08416007
  | 7, 2, 5 => 0x3406310b83c080070003406060986816007000901a030b810665b70003406170986a2e00700034061709c586600700034069d0d0cc42007000340631098cce200700034060f0d01042007000340613198e518007000340617098ce2a007000340613021b04200700000480d0185c1e0460003406130d10c4200700034068d0304c34007000901a030b84d5633700024221709868d8007
  | 7, 2, 6 => 0x901a030b84c66cb7000442e130d0ce320070003482031884c660070003406173f2f0080070003406130d460420070003482030b878660070003406311a810660070003406175781066007000340617098ecd8007
  | 8, 0, 0 => 0x34063109b6434330040001a030b84c351c19802000000680c2e35020cc00e000680e36170986866008000342e130d0cc171a004000061709868662116002000000680c26331c88400e004383406170784c340080003406173f06808330040001a590185c261a360020000d018442e0f09868010005080c2e130d0cc580080003406170986866d30040000617098694c3316002000000680c2ed9020cc00e000680c261a1996c42008
  | 8, 0, 1 => 0x3406310b83c261a0040001a3a018c4261a19802000240680c2e130d0ccb7000438340617098cc7200800034061709868671f004000000d0192c261a19801c120d0185c261a020cc0120012034061709869583380003406110b84c66390040001b1e0185c261a19802000a10185d22130d0cc010000680c2e130d0ce3a008000340e030b84c0833004000000d2080c2e1319801c00032885c261a198b001000000901a030b83c261a7
  | 8, 0, 2 => 0x1a030b83c2604003800000d0185c1e1319001c00ed0680c2e130d0cc01000000901a0309868662170003406130d0cc72210040001a031884c34a6198020000d0185c261a19c2001000000901a030b84c6639700000063109868662c003800de0d0185c6a1a198020000d01c802e130d0cc010002c80c2e130d0cc58008000340631098d434330040001a030babc261a19802000870680c261a19884010000680c22130d0cc42008
  | 8, 0, 3 => 0x241a1709868660b0040001a410185c261a198020000d018c4261a19884010003c83406170981066008000001aad0b84d5833003800000d0185d56332d801c00000680c2e130d48400e0006b9806170986866008000340617098685e330040010e0d5680c2e1319802000000680c261a1999c00e0000034066509868660070003406310b84c6639004000120d0185c34332d8020000d0185c261a19a300100000034061709a9466007
  | 8, 0, 4 => 0x342ea909868660b004000120d0185c261a360020006f0680c2e0f09868010000003406130d2d0420070003406179204c343300400000090885c261a19801c002443834061709868670000680ca23109868660080003406913e84c34330040001a030b9f826541980200000018c420130d0cc00e000680e461709868d80080003406311684c3433004000480d018442e130d0ce0000d01c882e130d0cc010000680d1a170784c34008
  | 8, 0, 5 => 0x340617098cc7327004000120d5105c261a19802001260680c2e130d1b0010000680c2ea909868d80080003406930b8d434330040001a030b84c34335b802001250680c62130d0cc010000003406171804c34007000340617271f8261a0040001a59018c4261a198020000d01c442e130d0cc010000680c2e130d0cd60008000901a030b84c34331cc0001a030b83c261a05802000000680c26041988400e000000c2e130d2a058007
  | 8, 0, 6 => 0x480d0185c260419b8001aa20185c1e130d0020000d01a4426350d0cc010000680caa1709868660080003406130d0cc420b004000120d0b9f4261a198020000d0185c261a19c64010000680c2e910784c34008001bc1a030986866210040001a030b84c663905802000870680c2e13020cc010000680e041709868660080000006170804c3433003800de0d0185c26331c8020000d018442e13020cc010009403406170986866008
  | 8, 0, 7 => 0x3406310b84c0833004000000d018c4361a19801c00000685c1e130d02c00e000680d26170784c34008001e41a030b868665b0040001a0309bc43433108020000d018c42e13290cc010000680c2f2b0986866008004a81a030b84c34330040001a034884c34a6198020000d0185c1e7e09868010000680c261a020cc42008004941a030b84c3433004000000d0185c1e1a2d801c000d0184c346119884010000685c261a1982e52008
  | 8, 0, 8 => 0x901a030b84c343305c0001aa20184c3433108020000d0185c261a19cb4010000680c261a1988658008000001a030b84c3499003800000d0185c66392d801c00000680cee130d0cc00e0000034060f0304c3400700090de0d0185c261a19c0001a1709868665b058020000d0185d62130d0cc0100006a880617098cc72008000340691098686621004000f20d0b84c3433058020000d2c80c2e7e0d0cc010000680c2e91098cc72008
  | 8, 0, 9 => 0x1a130d0cc420b0038001a034984c3433108020000d4b00c2e130d0cc010000003406172104c34007000901a030b84c340419c0001b2f0185c261a19802000000680c2ea9020cc00e000680c2e130d1b0b600800000000d01818261a0030001a033f04c343310802000000685c26331c82c00e000680d2617098cc7200800034061709869586c0040025c0d0185c261a19802000000680c34332d88400e000680c2e7e098cc72008
  | 8, 0, 10 => 0x1a0309868d821003800480d0185d22130d0ce000870680c2e1a1996c01000001bc06172b068660070003406af0986866210040001a030b84c34337d0020000d1d00c2e0f09868010000680c22170d0ccb6008000001a030b84cd8390038001b320185c261a198020000d0b84c343305cc4010000003406170986950007000001a030b86c3433003800120d018c4261a198020000d0185c261a19c04010000680c2e130d4c066008
  | 8, 0, 11 => 0x3406130d0cd18210040010e0d0185c264019802000030b84c34ac198b00100043834064b09868660080003406136c868662100400000240680c2e1a1996dc00000680ca213530cc00e0004834067709868660080003406170d0ccb7000040010e0d0b84c3433058020000d0185c26041982c0100000034061709af0340070003406315484c3433004000000d1d1f4261a19801c006f0680c2e13020cc010000680c2e0f0990034008
  | 8, 0, 12 => 0x3406170990066390040001a030b83c261a108020000d0185dbe130d0cc01000068e806130d0cc4200800034061709b7434330040001a031885c34332d802000870680c2e130d1b0010000680ca2174e868660080021c1a030b84d4c3300400000240685c261a1982dc00240680d261709868670000685c261a198e416008000001a030bb0034330038001a030885c261a360020000d1d00c2e13198e4010003c80c2e130d0cc58008
  | 8, 0, 13 => 0x4d41a030b84c34330040001a03098694c33108020000d0185c9c0f098680100006cd0061709868660080003406f61884c34330040001a030b84c346c1c8020000d019442e0f09868010000680c2e91098106600800034621709868660b00400000000680c2e0f02001800000680c2e132a0cc00e000680c26400d0cc420080003406131a8686621004000000d0185c261a44001c000d0b84c343305ccc0100000034061709aac66007
  | 8, 0, 14 => 0x1a030b84c66cb003800480d1d00c2e130d0ce0000d019442e13198e4010000681c06170986866008000001a031883c261a003800000d0b84c083305801c000d01a4c2e13020cc010000680c2e0f0986886008000001a030b938261a0038001a030b9601e130d0020000d0185cfc13020cc010000680c2e13198e442008000355a1709868660b004000de0d0185c26a019802000240680c2e136c86867000000340617020ccb6007
  | 8, 0, 15 => 0x1a0309868668c003800480d0185c261a530ce0000d0185c34332d82c010000003406174e86866007000001a030b83c34040038001a030b92c261a198020006f0680c2e1a1996c010000680dec170986866008000001a030b84c086c0038001a031884c34332d802000240680c2e131a868670000680c62130d0ccce008000001a030b84c34430038026c0d0185c261a198020000d01944261a19884010000680c62130d2b066008
  | 8, 1, 0 => 0x34061707990261a0040001a03088c4261a198020000d0185d221a1996c010000680c2e132001066008000901a032885c261a19c0001a030b84c346c058020000d0185c261a1999c0100006ce406170986866008000342e130d010660b0040001a3a0185c260419802000240680c2e130d0cc430000685c261a1982c580080003406170986a70330040001a030b84c34339b8020000d0185c262f020cc01000000340631098cc72007
  | 8, 1, 1 => 0x3406930b868665b0040001a960184c3433108020000d018c4261a198e4010003583406170784c34008000340617098696821004000000d0185cc8130d001c000d0185cfc1a1996c010000003406931a8686600700034073b0b84c34330040001a03678c4261a198020006f0680cca130d0cc010000685d22130d0cc160080000c62170804c34330040001b3a0185c261a198020000d0185c261a021b0010004383406310986866008
  | 8, 1, 2 => 0x3406cf0b84c3433004000000d0b84c346c05801c000d01a4c2e130d1b0010000680caa170981066008004f01a030b84c3433004000000d0185c346c2d801c000d019442e13020cc0100006a4c2e130d0cc16008001bc061709868662c004000120d0185c1e130d0020000d0b9f8261a1982c010000680c2e9109868d80080003406170981066210040001a030b84c3433988020000d0185c26f80d0cc01000000342e1a1996c16007
  | 8, 1, 3 => 0x34061709c1834330040001a17099003433058020000d0b84c6a1a1982c0100043834061760068660080003406130d0cc42f00040001a030b84db21a360020000d01aa4261a19884010000680c62170d868660080003406130d0cc42ae0040001a030b90034332d8020000d1d00c2e1a1996c010000680d261709a9466008000241a03098686621004000000d018c4260419801c00000680c6213290cc00e00048340617098cc72008
  | 8, 1, 4 => 0x3406310986808330040001a031884c3452198020000d3300c2e130d0cc010000680c2e131a868d80080003406170d0ccb62100400048090680c2e130d0ce000a10685c261a1982c010000680c2e1a1996d6e0080003474030b84c346c0040001a030b9dc261a198020000d0185c273d0d1b0010000680c2e0f0304c34008000001a030b84ca4330038001a031884c343305802000000b84c3433058b000e000003406170986968007
  | 8, 1, 5 => 0x1a0318868665b003800000d0185c263306001c000d0185c26331ccdc010000003406170784c7200700034061709868d8210040001a031884c361a198020013e0680c2e130d0cc010000680c62910986866008000001a030b84d7804003800061709b64343316002000240680c2ea909868670000003406173f010660070003406510b868665b0040001a030b84c34a636002000000680c2e13648cc00e000003406170304c34007
  | 8, 1, 6 => 0x1a030b84de21a198020000d01a4c62130d0cc010000680c2e4e09868d80080003406510b84c346c004000120d0185c2604198020000d019442e13530cc0100000034060f0986842007
  | 9, 0, 0 => 0x340631098686600706964061709868660080680ca21709868660080680c2e130d0cc420080680c2e130d298660080680c2e1320068660080680c2e131a86866008068e8061709868660080680c2e136c8686600800034061709868d8007000342e130d0cc160070680d261709868660080680c2e7e09868660080003406170d0ccb600706a88061709868660080680c2e910986866008
  | 9, 0, 1 => 0x680c2e130d010660080680c2e130d0cc1600800034061709810660070680c62170986866008000901a030b84c343370680c2e130d0cc7200843834061709868660080680c221709868660080003406130d0cc42007000340617098cc720070680c2e130d0ccb60080680c2e130d2b0660080003406170784c340070680c2ea909868660080483406170986866008
  | 10, 0, 0 => 0x3406170986866007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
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
  | 0, 0 => 0xfffff0003c0ffffffffff8c000000000ff9800ff9800fc0000000000000000000ff9800000000000003c000003c00003c0ff00000000fffff000000ffffff000000000000000ff9800000000000000000000000000000000000fcffffffff0000000000000000000
  | 0, 1 => 0xff8cff8c03ff6ff9bfaff9bfaffffff000000000ff9800ff9800fc00000000fffffffffff00000000fffffffffc3fffffc3ffffc3f00ffffffff00000ffffff000000ff00000000fffff0003c00003c0ff00000000fffffffffffffffff0000000000fffffffffff0003c0ff
  | 0, 2 => 0xffff0000fc000fffc00fffc00fcff8c0000fffffff9800fffffffc0000000000000000000ff9800000073fffffffff0067ff0067ff03fc00fc0003fc0fc03f0fc03f0ff03f003f000000038000038000fc00000000fffff0000000000000000000000fc000fffc0000000000
  | 0, 3 => 0xe3c380003c00003c0ff0000000003fc00003c00003c0ff0000000003ff6000000ff9bfa000000000000000000000ff9800fcfc00fc0000000fc0000fc0000fc03f003f0e3c3803e3cc03e3ccffffffffff00000ff9800ff9800fcfffffffffc009ffffff006405ff
  | 0, 4 => 0xfffff0067ff0067ff030380000000000038000ff9800fcff8cff8c00000ff9800ff9800fc00000000fffffffffffffffffffff8cff8c03336ff9b2aff9b2afe0000000003ff6ff9bfa000000000000ffff03fff0003ff0003ff030000000000000ff9800ff980000
  | 0, 5 => 0xffffffff03c000003c00003c0fffc00000000000fc0000ff9800fc00000000fc000000000fffc0000ffffffff00000000000ffffffff0000fffffffff0067ff0067ff03fffffffffffff0067ff0067ff030000000003336000000ff9b2a0000730073fffff0067ff0067ff03
  | 0, 6 => 0x3f00380e3c3003e3c803e3c8fffffffc0003fc0ff9bf0ff9bf0fffc00000000000fc0000fc0000fc03f0fc0fe03c703e03303e033fce38ce38c03336e39b2ae39b2ae20380038003c300383c80383c8fffffffffffc000fffc00fffc00fce38ce38c03ff6e39b2aff9bfae2
  | 0, 7 => 0x3ff03fffffff03ffff03ffff030000000003ff6000000ff9bfa00ffffffff03336ff9b2aff9b2afe00000000fc000fffc00fffc000003f003f003c300383c80383c8ffffff0000ffffffffc00fffffffcfc0ffc0f1c3c7fc1c33fc1c3300ff8c0000fc000fffc00ff9800fc
  | 0, 8 => 0xfc00fc0003ff6ff9bfafc03f0ff0000000003ff60003c0ff9bfaffffffffff03ff6ff9bfa00000000ffff0073fc009fffc05fffc05fc00730073fc00900640500640500ff8ce38c03336ff9b2aff9b2afe03f003f0fffff03e3cc03e3ccffffffffffe3c3803e3cc03e3ccff
  | 0, 9 => 0xfc000fffc00000000fcffffffff03ff6ff9bfaff9bfaffff8c0000fffffffffffff9800fc0000000000000ff98000000000003f00000fc000fffc0003e000fc0000000003fc00003c0fc03f0ff0000fffffc000fffc000003ff03fc00000000000ff9800fc0000fc
  | 0, 10 => 0xfc00fc00fc000fffc00fc0000fc0000000003fc0fc03f000000000ffff0000ffc00ffffc0ffffc0ff03f003f003c000003c00003c0ffff8cff8c003f6ff983aff983a0003f003f0e000003e00003e000fcffff03f0ffc38ffffccffffccffff8cff8c03ff6000000ff9bfa00
  | 0, 11 => 0xffffffff03fffffffff0003ffff00000000fc0090064050064050000730000fc00000640000640000ff8cffff03fffff9bffff9bffff03ff03fffc03f03fc0f03fc0f00e38ce38c03ff6ff9bfae39b2ae2fc00fc00ffffffc03f0fffffffffffcfffce3ffefffbfefffbfeff
  | 0, 12 => 0x3fff0003ff0003ff03fc00fc00ffffffc03f0fc03f0fffc000000fc000fffc00fc0000fc0000000003ff6ff9bfa0000000000000000fffc0fffff00000000003f003f0fc000fffc0003e000fc00000000e3c3803e3cc00000000fffc03f0e3c38fffbccfffbccff
  | 0, 13 => 0xfc00fc00ffffffffffffc03f0ff00000000ffc38ffffcc00000000fc0003ff0003ffc000ffc000ffcffffffff03336e39b2ae39b2ae2ff8cff8cfffffffffffff9bfaff00000000fc00900000000640500fffc0000e0000fff800fff800fc03ff03ff03fc0fc03f003fc0f00
  | 0, 14 => 0xfc000fffc00fffc0000fc0ffc0fe3c38fc1c3303e3cc0003f003f0e3c3803e00003e3ccfcff8c038003c30ff9bc8ff9bc8fffffffffffc00900640500640500ffffe38c03336ff9b2aff9b2afefc0ffc0f1fffffc1ffffc1fff0303f303f3ffc3903e7cd03e7cdff
  | 0, 15 => 0x730073ffc090067c50067c5ffffffffff03fc0fc03f0fc03f0ff00000000fc000000000fffc00000000ff8c03ff60003fa0003fa03fffffffffffff000000000000ffffffffff03ff6ff9bfae39b2ae2fffffffffffffffffff0000000003800380e3c380383c803e3ccff
  | 1, 0 => 0x3f003f0fffffffffff03e3ccff00731c73fccc90064d50064d50103f003f0fc00003e00003e000fcfc0cfc0c003c6fc1832fc183200ff8c000003c00ff9bc0ff9bc0ffff8c000003ff6ff9bfaff9800fc03f00000fc00003e00003e000fc00000000ffffffffc0000000000
  | 1, 1 => 0xe38ce38c03ff6ff9bfae39b2ae20000000003336000000ff9b2a00ffffff8cffff6fffffafffffaffffffffff03fff0003ff0003ff03fffffc0003300e39b20e39b20e20380038000000038000038000fc0380038003ff60383c8ff9bfaffffff000000000e39800e39800e0
  | 1, 2 => 0x3f003f0ffc3f03ffcf03e3ccff0000fffffffff0003ffffffff030000000003fff0000000003ff000000000003ff6ff9bfaff9bfa00fffffc00fffc0fffff0fffff0ff0380038003ff60383c80383c8ff00000000fc000fffc0000000000fc00fc0003fc0fc03f0fc0000fc
  | 1, 3 => 0xe3ffe3ff03336e39b2ae3ff2fe203f003f0e303003e30803e308fefc00000003c00fc03c0fc03c0ff0380038003ff6ff9bfa0383c8ffffffffff03336ffffffe39b2affe38ce38c03fffe39bffe39bffe300000000fccc91c64d51c64d51d03f00000fffff03e000fffffffc
  | 1, 4 => 0x3f003f0ffc38ffffcc03e3ccff03f00000e000003e00003e000fc03f00000e3c0003e3c003e3c0ffff8cff8c03ff6ff9bfa00000000ffffe38c03336e39b2affff2afefffffffffffff000000ffffff00ffff0000ffffffffffffffc00fc00000000e3c3803e3cc0003c0ff
  | 1, 5 => 0xfc00ffff03ffffc03fffc03ffff0000fc0003fc00003f00003f00303f003f0fffff03e3ccffffffff00000000e3c3800000003e3cc0003ff03ffffc3f03ffcf03ffcfff00000000fc000000000fffc00fcfff0fff0e3ff8ffe3fcffe3fcffffffffff03336e39b2affffffff
  | 1, 6 => 0x3ff0000fc00003fc0003fc0000ffff000000000fffc00e39800fc03f003f0e3c0003e3c003e3c0ffe38cffff03fffe39bffe39bffe3ffff03fffc000fffc0ffffc00fc00000000fffc0000000fffff000fc000000fc000fc0000fffc00fc00000000fc03f03fc0f03fc0f00
  | 1, 7 => 0xfffffffffc000fffc00fffc0000fffffffffc000fffc00fc0000fcffffffff03ff6000000ff9bfa00e38ce38c03f36e39beae39beaffffff0000fc00003e000fffc00fc0000000003fc0000000fc03f00003f00000fc00003e000fffc00fc03ffffff03fff03ffff0003ff03
  | 1, 8 => 0xfc0003fff0003f00003ff03ffffffff03f36e39beae39beaff03f003f0fc00003e000fffc00fcfc0ffc0f003c0fc0030fc00300003f003f0e3fff03e3ff03e3ffffffffffff03fff0003ff0003fffffc00fc001c3c7fc0030fc1c33000000000003fc0fc03f00003c0ff
  | 1, 9 => 0xfffffffffffc0fffff0fffff0ff03ff03ffe3c3803ffcf03e3ccff00000000ff336000000ffff2a00ffffffff03fffe39bffe39bffe3fc00fc00003c0fc0030fc003000fffffffffc000fffc00fffc00ff00000000e3c380003c003e3ccff03f003f0fc03f03e00c03fc0f00
  | 1, 10 => 0xfc000000fc000fc0000fc0000fcfc00fc0003fc0fc0000fc03f0fcfc000000fc000fffc00fffc00fc0000000003336000000e39b2a00fc0ffc0f00000fc1c330000000000000000fffff0003ffffffff03fc00fc0003ffffc03fffc03fffffc00fc0f03fc7fc03f3fc03f3ff
  | 1, 11 => 0xffffffffe3ff8ffe3fcffe3fcfffc00fc00fc000fc0000fffc00fcffffffff03fc0000000fc03f00003ff03fffc00003fc0003fc0000ffffffff00000fffc00000000fcff8fff8f03336e39b2aff9f3be20000000003fc0000000fc03f000fff00000fc000fffc00ffe000fc
  | 1, 12 => 0xe3fce3fc03336e39b2ae3fbeefffc000000ffffffc0000fffffffc03f003f0e3c3803e3cc03e000fcffffffffffffffffc00fffffffce38ce3fc03f3ee39beee39beee3fc0ffc0f03fc0fc03f0fc1ff3fffc0ffc0f1c000fc1c00fc1c00000000000003fffe39bff00000000
  | 1, 13 => 0x3f003fff0003ff0003cc03fc0ffc0f00000fc1c33fc1c330000000000ffffffffffffffc000000000000fc000fffc0003e0000003ff03ff0000003fc0f00000000e38cffff03336e39bffe39b2ae3fffffffffc000000000fffc0000e38ce38c03336ffffffe39b2aff
  | 1, 14 => 0x3ff03ff0003603980a03980a00ffffffffffc38ffffccffffccfffffffffffc000fffc0003e000fce38ce3ff0333fe39b2fe39b2fe203ff03f0ffc3803ffcc03ffccffe38ce38c03fffe39b2ae39bffe203f0ffffe3fff03e3ff03e3ffff000003f003c380003cc0003cc03
  | 1, 15 => 0x3f003f0e3fff03e3ff03e3ccffff8cff8c03336ff9bfae39b2aff0000000003336000000ffffff00fc0fffff03fff0003fffc1fff03e38ce38c03336e39b2affffffe20000fc0f003c70000330000330003ff03f0fc03803fc0c03fc0c00ffff000000000fc0000fc0000fc
  | 2, 0 => 0xffff000000000e39800fffc00fcffffffff00000fc0000fc0000fcffff0000fc000fc0000fffc00fc03f003f0ffc3f03ffcf03ffcffffc00fc0003300fc0320fc0320fefffffffffffff000000000000000000ffff000000003ff0000000300000000fc03f00000003fc0f00
  | 2, 1 => 0x3fff0003ff0003ff00fc00fc0003ffffc03fffc03f0ffe38cff8f033f7e39b3be39b3be200000000fffff0003ffffffff00ffffffff03336e39b2ae39b2afffffffc0ffc000fffc33fffc00fc000003f003c380003cc0003ccff000003ff0003f00000f00000f00
  | 2, 2 => 0xfc0001c64001c64001c03f003ffe3c3f03e3cf03e3cffffc0ffc001c3c0fc1c30fc1c300000000000fc000fffc00fc000000fc00fc0003c00fc03c0fc03c0ff03f00000fc000fffc00fffc00fcfc00fc00fffc0fffff0fc03f0ffffff0000fc000fffc00fffc0000
  | 2, 3 => 0x3ff03ff0000000000003fc0f00ffff03f0fffffffffccffffffff0000000000000ffffff000000ffffffffffe3c3803e3cc00000000fffffff0ffff8fffffcfffffcff0000000000000ffffff00000000ffffffff00000000000000000ffe38cff8c03ff6e39bfae39bfae3
  | 2, 4 => 0x1c3c7000000fc1c3300fffffffffffffffffffe39b2ae2ffffffffffffffffffffffc00fcffff0000fc000fffc0000000000ffffffffff336ffff2affff2afe03f003f0ffc3803e3ccffffccff0000000003336e39b2a00000000ffff0000ffc38ffffccfffc00fc
  | 2, 5 => 0xffffffc03f0ffffff0003f003f0fffffffffffffffffff000000001c3c7fc1c33fc1c33000000000003fff0003ff00000000fffffffffc000fffc0000000000ffffffffffffffffffffc03f0fffc00fc0000000fc03f0000000fffffffc00ffffffffffffffff0ff
  | 2, 6 => 0xfc0f00001c000fc1c00fc1c0000ffff0000ffffffffffffffffffc03f00000fffffffffff03e000fcfffffffffffff03e3ccffffffff03f003f00000003e3cc000000fffff0fff0fffffffe3fcffffffffffff000000000fffc00000000fcffff0000e000003e00003e000fc
  | 2, 7 => 0xfc00fc00fffffffffffffffffffffffffffe3f3ee3fbeee3fbeefffffffffffffffffffffffffff00ffff0000fffc0fffff0fffc00fcffff0000ffffffffc00fffc00fc00000000fffff03e3ccffffff00ffffffffe000003e00003e000fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6db56db5fffff6dabc0ffffffffff9c00006d552ffb940ffb940fc49254925fffff490800ffffff242490249043c0024a3c024a3c0ff49254925fffff490800ffffff24924a924afffffffffff490800482490249043c0024a3c024a3c0ffffffffff92aad9256bf9256bf93
  | 0, 1 => 0xff9cff9c6fff6ffbbfaffbbfaffffff0000fd552fffd40fffd40fc924a924afffffffffff49080048db6fdb6fbc3ffdb5c3fdb5c3f00b6dab6da00000b6f7ff000000db24902490fffff6dabc06dabc0ffdb6fdb6ffffffffffffffffff6cb6dab6dafffffffffff6dabc0ff
  | 0, 2 => 0xffff0000fd552fffd40fffd40fcffbd4925fffffffb940fffffffc490400006d552490800ffb940240063ffff92aad0046bf0046bf03fc90fc904bfc0fca3f0fca3f0ff27f027f0e3c3827e3cc27e3ccff00000000fffff49080049080000924a924afffffffffff49080048
  | 0, 3 => 0x24902490e3c3825a3c025a3c0ff249024904bfc06ca3c06ca3c0ff49254925fffff490800ffffff246d9400006d5526da940ffb940fcfc90fc904bfc0fca3f0fca3f0ff27f027f0e3c3827e3cc27e3ccfffffffffffffffffffffffffffffb6dab6da00000b6f7ff000000db
  | 0, 4 => 0x6f9400006d5526fa940ffb940fcff9cff9c6fff6ffbbfaffbbfaff000000006d5526da9406da9406cff9cff9c6fff6ffbbfaffbbfaff924a924afffffffffff490800480000ffff02aad0002bf0002bf03db0c00006d552ffb940ffb9406c
  | 0, 5 => 0xffffffffd3eadb6f7ffb6f7fffffdb50000fd552fda940fffd40fc49254925fffff490800ffffff246db56db500000000000b6f7ffb70000ffff02aad0002bf0002bf03ffffffff92aad9256bf9256bf9349254925fffff490800ffffff24006300639000900440500440500
  | 0, 6 => 0x27f02790e3c3027e3c827e3c8fffffffc90fffd2fffff0fffff0fffc90000049540fca140fca140fc27f0d80fe169527e17327e173fce38ce38c27336e39b2ae39b2ae22790279063c3027a3c827a3c8fffffffffffffffffffffffffffffeb8ceb8c6fff6eb9b2affbbfae6
  | 0, 7 => 0x36f036fb403f035c0f035c0f00490449046fff6490800ffbbfa24fffffffffffffffffffffffffffdb6fdb6ffffffffffffffffff6c27f027f0e3c3827e3cc27e3ccffffff4925ffffffffd40fffffffcd80fd80f1c3c7d81c33d81c3300ffde0000fd552fffd40ffb940fc
  | 0, 8 => 0xfedafedaffffffffffffdabf0ff6d946d946fff66dabc0ffbbfafffffffffffffffffffffdb5ebfdbffff0063fd55bfffd45fffd45fc006300639000900440500440500ff9ce38c6f776ffbb6affbb6afe27f027f0fffff6febcc6febccfffffffffff3ebdb7f7ffb7f7ffff
  | 0, 9 => 0xb6da0000fd552fffd406da940fcfffffffffffffffffffffffffffffde924afffffffffffffb940fc920800006d552ffb94049080048b7fa0000fd552fffd406fe940fc6c906c904bfc06ca3c0fca3f0ff924a6db5fd552fffd40490abf4bfeda0000fd552fffd40fda940fc
  | 0, 10 => 0xfedafedaffffffffffffdabf0ff900090004bfc0fca3f048000048ffff2490ffd52ffffc0ffffc0ff27f027f0c3c2826e3cc26e3ccffdb0cdb0c2c3f6db183adb183a0027f027f0e3c3827e3cc27e3ccffffff27f0ffd7affffccffffccffff9cff9c6fff6db1abaffbbfab7
  | 0, 11 => 0xb6dab6da00000b6f7ff000000db000000000000000000000000000006300009000000440000440000ff9cffff6ffffffbbffffbbffff036f036fb403f035c0f035c0f00f3cef3cefffffffffffeb9b2aeafdb5fdb5ffffffdabf0fffffffffffcfffcefffefffbfefffbfeff
  | 0, 12 => 0xfc90fc90ffffffdabf0fdabf0fffeda0000fd552fffd40fda940fc920892086fff6ffbbfa49080048924a924afffffffffff49080048b7fab7fafffffffffff6febccff02400240e3c3827e3cc01000048fffc27f0efd7afffbccfffbccff
  | 0, 13 => 0xfedafedaffffffffffffdabf0ff924a924afffffffffff49080048fc90036f4956dfca14ffca14ffcffffffffb7bbff3dfbff3dfbff3ffdeffdefffffffffffffbbfaff002100219000900000000440500fffc0000ed552fff940fff940fc912591254bfc0fca3f04a540f48
  | 0, 14 => 0xdb6f0000fd552fffd40fffd406c912a912ae3c3891143327e3cc2427f027f0e3c3827e3cc27e3ccffff9c27906fd72ffbbc8ffbbc8ffffffffff92aad9256bf9256bf93ffffe38cff776ffff6affff6afed80fd80f1c3c7d81c33d81c330027f327f3f3c3927e7cd27e7cdff
  | 0, 15 => 0x24f324f3d3c0924e7c524e7c5ffffffffffdbfedfef7fffef7ffff49250000fd552490800fffd40240000ff9c02aa40002ba0002ba0324902490fffff49080049080093ffffffffffffffffffffbdfbffbfffffffffffffffffffdb5ebfdb27b027b0e3c3827a3c827e3ccff
  | 1, 0 => 0xb7fab7fafffffffffff6febccff00631c73908890044950044950127f027f0fffff6febcc6febccffd80cd80c0c3c6d81832d8183200ff9c24906fd52ffbbc0ffbbc0ffff9c92086fff6ffbbfaffb940fc27f00000fd5526fe9406fe940fc924a924afffffffffff49080048
  | 1, 1 => 0xf38cf38c6fff6ffbbfaeb9b2aea490441046f776490800ffbb6a24ffffff9cffff6fffffafffffaffffffffff92aad9256bf9256bf93fffffc90b7b92f3dfb0f3dfb0f32790279063c3027a3c827a3c8ff6f946f946fff66fabc8ffbbfaffffff0000b5112f3dd00f3dd00f0
  | 1, 2 => 0x27fa27faf7c3f27ffcf27ebccff4925fffffffff490abfffffff270000492502aad0000000002bf00db0cdb0c6fff6ffbbfaffbbfa6cfffffc90fffd2fffff0fffff0ff279027906fff66fabc86fabc8ff924a0000fd552fffd4049080048fc90fc904bfc0fca3f0fca3f0ff
  | 1, 3 => 0xe3ade3ad27336e39b2ae3df2fe227f027f0e3c3827e3cc27e3ccfffc9024904bd40fca3c0fca3c0ffb798b7986fff6ffbbfa6fabc8fff7def7de27336f7ffffe39b2afbe38ce38c27336e39b2ae39b2ae200000000484400c20400c20400c6ff54925fffff6fe940fffffffc
  | 1, 4 => 0xb7fa27f0ffd7affffcc6febccff27f00000e141027e14027e140fc27f02490e3c1027e3c027e3c0ffff9cff9c6fff6ffbbfadb1abadbefbde38c27336e39b2af7ff6af6fffffffffffffdb5ebfffffffb7ffff924affffffffffffffd40fc26d026d0e3c3827e3cc25a3c0ff
  | 1, 5 => 0xfc90ffff4bfedfca3fffca3ffff0000fc9002a800002b00002b0036ff56ff5fffff6febccffffffff01200120e3c3801000027e3cc2427ff27fff7c3f27ffcf27ffcfff6db50000fd5526da940fffd40fcfff0fff0ebff8ffe3fcffe3fcffefbdefbd27336e39b2af7fffff7
  | 1, 6 => 0x36f0000b4012035c00035c0000f7de000025112f7fd40e39900f827f027f0e3c3827e3cc27e3ccffe38cffff27bbfe39bbfe39bbfe3ffff024afd552fffd4ffffd40fc49254925fffff490800ffffff24fdb50000fd552fda940fffd40fc000000002401201080001080000
  | 1, 7 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb5ebfffffffb7e79ce79c67f36e7bbeae7bbeaffffff0000fd552fffd40fffd40fc49254925dbfed480000fef7ff246ff50000fd5526fe940fffd40fc024affff02aad0256bf0002bf03
  | 1, 8 => 0xfdb502aad0002b00002bf03fffffffff7fbff7fffff7ffffff6ff56ff5fffff6febccffffffffd80fd80f183c5d81433d814330027f027f0e3c3827e3cc27e3ccff2490ffff02aad0002bf0002bf93d805d8051c3c7d80830d81c3300b490b4904bfc0fca3f06ca3c0ff
  | 1, 9 => 0xfffffffffffffffffffffffffff27fa27fae3c3827f7cf27e3ccff49254925fffff490800ffffff24ffffffffb7bbff3dfbff3dfbff3d800d800083c0d80030d8003000ffff2490fd552fffd40fffd40ff25b025b0e3c3825a3c027e3ccff03650365b403f03480c035c0f00
  | 1, 10 => 0xfc900000fd552fda940fda940fcfc90fc904bfc0fca3f0fca3f0ffffff0000fd552fffd40fffd40fc49254925b7bbf410800f3dfbf20900a900a000009014330000000049254925fffff490800ffffff24fc90fc904bfc0fca3f0fca3f0fffc90fc9f4bfc5fca3f3fca3f3ff
  | 1, 11 => 0xfffffffffbffdfff7fffff7fffffdb5fdb5ffffffdabf0ffffffffffffffffdbfedda56bffef7ffb7036f036fb403f035c0f035c0f00b6dab6da00000b6f7ff000000dbeb8deb8d27336e39b2af39f3be2480048004bfc0480000fca3f024fffa0000fd552fffd40ffe940fc
  | 1, 12 => 0xe7bce7bc27336e39b2ae7fbeef7fdb54925ffffffda940fffffffc27f027f0e3c3827e3cc27e3ccfffffffffffffffffffffffffffffe38ce7fc27b3ee39baee39baee3fc95fc954bfc0fca3f0fcb7f3ffd80fd80f1c3c7d81c33d81c33008208924a27bbfe39bbf41080040
  | 1, 13 => 0xb7fa02aad0002bf00028c03d80fd80f0000090143390143300db6f924affffffffffffffd406c936a0000fd552fffd406fe9406c024a024a0000002540f00000000e38cf7de27336e39bbfe39b2ae3fffffffffffffdb5ebfffffffb7e38ce38c27336e7bb6ae39b2aea
  | 1, 14 => 0x36f036fb403f035c0f035c0f00ffffffffffffffffffffffffffffffffffffffffffffffffffffffe38ce3ef2733fe39b2fe39b2fe227ff27f0f7c3a27ffcc27ffccffe38cebad27bbfe39b2ae39bbfe227f0ffffe3ebd27e3ff27e3ffff000027f00282800028c00028c03
  | 1, 15 => 0x27f0b7fae3ebd27e3ff27e3ccfff79cf79c27336f7bbfae39b2afb4925492527336410800f7ffff244805ffff02aad0002bf9016bf03ebadebad27336e39b2af7ffffe60000d80f0028500003300003300036f0360b403a035c0c035c0c00ffff0000d9540fef540fef540fc
  | 2, 0 => 0xefbd000025112e39900f7fd40f4ffffffffdbfedfef7fffef7ffffffff0000fd552fffd40fffd40fc27f027f0e7c3a27ebcc27ebccfffc90fc904bfc0fca3f0fca3f0fffffffffffffffdb5ebfdb5ebf930000b6da000000002bf0000000301250125b403f010800035c0f00
  | 2, 1 => 0xdb6f02aad0002bf0002bf00fc90feda4bfedfca3fffca3f0ffe38cfb8f273b7e39b3be39b3be24925db6ffffff490abfffffff24e79ce79c27336e39b2ae39b2af3ffff900afd552fffd73fffd40fc249027f043c2824a3cc24a3ccff0000036f0002d00000f00000f00
  | 2, 2 => 0x484400c20400c20400c27f027ffe3c3d27e3cf27e3cfffd80fd8001c3c2d81c30d81c3000da4a0000fd552fffd40fda9406cfc90fc904bfc0fca3f0fca3f0ffffff0000fd552fffd40fffd40fcfedafc90fffd2fffff0fdabf0ffffff0000fd552fffd40fffd40fc
  | 2, 3 => 0x12501250000000000002540f00ffff6ff5fffffffffccffffffff000000000000024a14000000048fffffffff3ebdb7f7ff9356bfdbfffffff0ffffafffffcfffffcff924a924a00000b6f7ff00000048249024900000000000000000093e38cff9c27bb6e39bbae39bbae3
  | 2, 4 => 0x480548051c3c7480800d81c3300ffffffffffffffffffffbdfbffbfffffffffffffffffffffffffffffff0000fd552fffd40db5c00d8fffffffffffffffffffffffffff6ff527f0ffd7a6febccffffccff924a924ab7bbff3dfbf41080040ffff0240ffd7affffccfffd40fc
  | 2, 5 => 0xd925d925ffffffdabf0ffffff6cfffffffffffffffffffffffffff000000000c142480800480800000000924a02aad0002bf00000000fffffffffffffffffffdb5ebfdbfffffffffffffffffffffffffffb490b49000000b4a3f0000000dbfffffedaffffffffffffffff0ff
  | 2, 6 => 0xd80f00001c142d81c00d81c0000ffffdb6fffffffffffffffffffcb7fa924afffffffffff6fe940fcfffffffffffffffffffffffffff26d026d00000026e3cc000000dbfff5fff5fffffffebfcffffffffb6da000000000b6f540000000d8ffff0000f1410b7f540b7f540fc
  | 2, 7 => 0xffffffffffffffffffffffffffffffffffff7fbff7fffff7fffffffffffffffffffffffffffffffffffff9000fffd2fffff0fffd40fcffff0000ffffffffd40fffd40fc4b654b65fffff6febccffffff6cfffffffff3ebdb7f7ffb7f7ffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 319 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 319 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 319 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 319 then wireAt i else 0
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
  | 4 => 1
  | 5 => 25
  | 6 => 165
  | 7 => 763
  | 8 => 508
  | 9 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc8b03752
  | 5, 0 => 0xe55570aad973b6dbd2076d24cb2d8becb3b2e203b39657f9b263c82eaa87599991fd6792901acd8c7552bd3462482b3b5d4858c85aafbf7f4fc1d590412ad4534009586932b1d8e531a0f01a26be48461d090d0d1c49f6f11bc04d741293c0400e085ce5
  | 6, 0 => 0x5ef38bd25b3254f159cf68d05877960b579859cb558eafaa556cfc1754908872537f9fa7523251fa50938bba4dab192d489cf7d346dcb0a7446b5cf4412ad4533d9efd013cc557c13a72f4293a6e66233a455ba63a286d1c399946be34194d7933e5e0d1330b397131c032e9314187b33073c5392fcbabee2f5d1ac52da4a7862da368132d9baaf02ceb89012bdfb5872b7de645292b24b826dfc6b126b46bb124a7b598243c856722a588b221e9e217213d545d20278c5b20148ca7200866b01cd2cd9e1c6a7ba11b5b35111a6f62a019fe7cd8199d22291704ce5311875a6a1135b87b0f149dfb0e7357e70db84e1c0d4113a40bf90bf00a8150d50843ffd7
  | 6, 1 => 0xbb45b1aaba680d87b9a3b10eb6432b0bb606fb94b5df477bb5a8bb4bb3dc171fb1f97d19b1454f7fb05433b3af44c09daecc224fae14cf2cac1f92fdaa5276fba8a139cda3269299a2a8f802a19f06f9a0d11c499fd28f7f9f3828bd9c45786999a55fa59947ad7e97316cc1962360f69591ed1594060d6193ccb7c69364265a901ebe0d8a9877b789da53e5890a74fc8902f3e4876191298315531881e679a87f2708557ec8e7807c5318217b2d85857b1f974e7a0e0159799a17c6788c44d8772574f4767d2a0d756ae3a2741e617371a0851d703bf0c26f7115736eb76ff26eb6ef716eb06af06e02b6ec6d8e7b6d6cf255a66cd57931630983e061e807f6
  | 6, 2 => 0xfd9249e8fb526668fa001a30f790db86f58570e0f580d6bef3dc98bbf28becc7edd6c0a1ed16a930ed0c3b79ec71d85eeafbfc99ea91e798e5d08470e1693d9fe1376e0cdbef28cddac73649d82315eed814987dd813f538d7fecb94d6aff5aed6ac3d44d631fe77d5919190d5750786d44277bbd2cc6ac5d2bf2278cc660926c6f52dc8c5efb6e1c4e195d6c4b16112bc13a066
  | 7, 0 => 0xe4a5e270df55ab60dcbec5d0ce84b330cdaac260cd2b54b0c51f0e90c33e2950bffd62a0bc14fd20b9cd77b0b6f7c740b13688d0af91c830a9c659f0a9620d80a91bd830a5779500a4866b60a448bfe0a3338700a27a3d709edd5f109c352630897378e0891d3ec0854b334080ed2800769d0c807682a9a075b23c2074e26130703f3cf06f9416206ea8bbd0693111506702c4b065e0f150508f76c04f27c6e04ddda7904c274a204bc78390469870f035deb4a034829b802f3ef2a02d6b59702c3ed5002af43b60285c8da025be6850230888001cb171101c8edaf017362d001701e9d01520e14010131ed00fe0bba00e3454100ddacaa00c98b4100086ca6
  | 7, 1 => 0x1d3f06c81cd9d5571cbc460c1cb72b1e1cadccc41c82a3bd1c1b4f211bdec9bd1bbca6341b7c88eb1b6db82a1b69c1021b5175891b37b0251ad7126d1ad303bf1aa030a61a8af6b41a1c587a1a0d94b319f6988819cfb573199b8946196f8b131931313f1901e0c218ee90b718c2ec0818bc9b531874ded0185335d2178e88c9175f864b174f9ed617115e6916f9ee2416aed34e166030cc165ad6cc160187df15f90cac15d145f615323cde14b6dbab142c76a41414971e134c178f130fd46b12903fdc1269d43e12468c3812344f221217d218120d0f3e11baf47f10d0e741105fae6e0fd0eae90fd04d310f7709dd0f3ec5f50f1bbb400eb4685e0e851579
  | 7, 2 => 0x2d054bb12c7c665d2c76e7bc2c6000622ba14e5f2b92157d2b2ee6b12ae907422a5c92ff2a3acd562a11410629e3487529a144a8295b6156291c0d9828f5d420289e16f42899f5ac2891e9e228727a4428370b7228182ffd278bc2742719477c26cf67d3268b58172612ba5b2604191425dd33b02557a55d24fb646024e08d7224b2ba812430c39a23f41423238f69f1237cdf752372d72e2353bc64231151c222ee679722e2f89f22508b89222e29c82225308921f97daf21a2013420ec95f420e5525020b904b8208cfc2520784d89205b4efb2052589320187a70200418631f83d1e61ef403fe1e54eed61e4bb9171e42d59d1e17dfef1e164d8a1e1458bc
  | 7, 3 => 0x3f7cc8ad3f4384b93e64f3fa3e5784fc3e492b2e3e1cca2a3dcb5fbb3d1524cf3c7613233c1464d73bdd2c653b8dcaae3adfe3693a98b8af3a6dfa2b3a14a5ed3a13611739886664393070e1390daffa38fac1bc386169bc37ed4d17376fefa5373f368236fcb22836e9b4de367e9fd23619a3e635d2ac593582d567354007b03524c51435182b3f34ee810e33ad0e69338d7ef4336609f732c06a0632607e9c31fa49f931d1f65631cb1f3231b1172131336a2330f34d8830c187483070eca330166e862fab20bf2f96fda92f8b44352f3b37e52f0127f52e3b9e252e2d98992e2af0ab2df55b692dd7bb7d2d7ec1e82d7813492d3c4e342d25b5b72d160b89
  | 7, 4 => 0x56832d61563d0efb555573fe54ac180854096d6653ba1c82539ee2765371d92f535ab975533f4b56526d246d525274c651d60f3151aa5b7b512a4ed850ff1cc05052a9ec4f82f77d4e8cd0c24e0cadc64e04f6154e04851c4de38ab54dd8b96b4dcababa4d9065bf4d39769e4c7b214e4c76b6584c3be6884bc22b444b81d44b4b7e2cae4b01ae4b4afd6da54af7ca634a77870c4a4638e34a011a0449c3ddf9499f4b43495d7fa148f1b0574800850a4763d51247227eea46c0e4b846401453463687bd461b34f445553f8844902830446036eb43c891a443c02be1431c03ea41ff68cf41dca50e41add06c4173eeaf412b806d4109846a40b0f8cf3fbaa975
  | 7, 5 => 0x6a5d6d8d68ca457668bb6034689eea766889e07368631a7e6810f87c67fe6ecb679e9220679d2e7c67886c8367501ccf670bb15e664a0c816613ff3364e7d4c564bc79c56490077763e67dd563e0daa363d7187c630f96c5630983e062fb681962ccf2c462369c91615093096105ed1760f3955360c7496560ad96c6603d677f5f58cc9f5f57bf115ea479365e7eeda35e7a48b85e54fa665e21f32a5e0819015e0501665dfd2e695dd1373a5d81b6995d448e255cec0e675cc5affb5c5e381e5c51a3b65c240b335bc1c96e5aa9b1995a82492a5a7aa1765a3f1ea55a25d20559328e73584cfaac57896fd057070c4f56b5b48c56b5173b56a319c9569187ca
  | 7, 6 => 0x82bdd06b819f77538159c9f0812d36fe811523617fefb15a7f570ff07f1aac2e7f19fcc57f0d5c5f7f0181c57ebd748f7d967b3d7d573e807d4e079d7cb96cf87c14b8b77bf5e21c7b873a9a7b6057077b4e4f277ae5581c7a56459879b41a4378273e6277ed71b476abe47e7679e2cb76547652763e52c07603029975ca7dde759330d2757ec631754a326c7533679174fe44c974dd1885746a552e730835df72f8aabc729ab36a728c1df772723b4770fde92470f0696570b89b577047e4446f5fd4b16f58f7c36ee49ddb6ed607c66e872d706e843f0f6e5fed456e295eb96d9f73646d6340dd6d294f9c6cf2899a6cc13a4b6ba53ddb6b2975c86aaf7939
  | 7, 7 => 0x98dce24798980c919871d74897b63d4197acbdb197457b0a96db472e96c5f82596306b7794a40e89941cd0bf93da54a193c78d8591607a00914fc5009112ac209110daea907002a78fe4f7088fd751e68f6d2afa8f3d7c9e8f3b64ba8ef38f198eb428be8e0787ad8deb1aab8dd7aed18d4c72af8d31ab898c5bedf68c3f7de58b0637128aa2b39f8a6c67b38a6a919c89a81592898c180c8972a068896d434e896c9c9e8959ec9e890b578788cdd0f988c72f6c881bae09880948ff87e4af5d8637cc5d85d7f94485666c83854b18bd853986be851263eb8494ef12847892e4846045eb842ce8478413f42283d5cc5e83bdb7d783b60a8a834dc40283155318
  | 7, 8 => 0xb15b9438b151df95b0e19e3db0a16e36af78fa32af4ae345af30a67baf12edf9aedcd46baec6dd05aec5fbf8adc0bf04ad87244fac1fcc24ac124d99abf60691abb90372ab392a54ab267fe8aafa63baaa757a37aa1d5a1ca94040b6a8b0567ea7d3d57ba6d67604a641fffca4f402a5a4cde5cda49e2640a46037bda454e127a4375f37a3cd22c7a3120dc9a2fbb8eea2d4b0bba20951b7a142b25ea13bc272a0517a1a9fe3b1b99fdbda659fa5e8189f25729f9ef5815a9ecddde99e31c7ae9dfe9e7c9d693aad9d1cd3b69d1ccf2c9d1992669c83ed149b78c7539aba76649a3a2cdd99d4205d996a544a9966806a9958e45c993a63059932bd7e991a769d
  | 7, 9 => 0xcad67017ca9d12e7ca7fe95ac8a5f2a2c87c1f51c7f61b65c7e261f9c7568cb5c71ad989c5c6048cc5baed76c506b13dc5054226c4c92326c48290e4c463f80ac439c78cc3d0f86dc2a9caabc219a844c1e6d52bc1bd966dc19019f2c041c7fec02dd430bfee87bcbed35d5dbe8be309be1ecd1cbd816734bd5deb7cbc9bd09cbc62989dbc4b637fbc42ac35bbf8801ebbd9aa7dbb65c3acbb5b3ba3b9a197a3b8c43766b89c9b0fb89a4bd5b8326cf4b81bab46b8160f6db8154242b801eb92b777c4cfb7709ca2b7599c14b754e947b5a4d64fb55e57c8b54ea8cbb5179399b51290e2b506019ab399a7ccb398956eb398383fb2df2d80b21132e4b17be717
  | 7, 10 => 0xe1bd0e44e11b01c6e0cf0ae9de635fcdde2ff72ede1a2cf5dd8c6fafdd777b33dd375138dd35b4f6dc6c431cdc6b6999dbfed891dbef145fdbb46fdbdb8b9fa6db4e918ddb322c43db2f55cdda4d867dd9c529f5d98405e5d8c55910d882a68fd82b1f97d80ddfbbd7c9d0fdd7b78622d79fc674d71e4fb4d65b3f0fd633f60ad6076318d5b7368bd53a5323d4a41cafd44bf036d3a750bdd3984e2ad349a2bdd3162454d2a1eb78d1d4c5dad10f2d3ad0f9b3c2d0aad1dcd008803ecff37eb9cfb91ec9cf8fac33cf1eccafcf1008b0ce08cc85cdb5eb8acd9d804ecd88a925cd3d5fe9cd1e72efccbd1ea0cc312688cbedf5bbcbc4d2aacaf4f3c1caed72a9
  | 7, 11 => 0xfffc5d93feda9194fe611dbdfdf35e62fde618fefd3b8b21fad9257cfad770f3fa01c57bf9f3480af9f2a4c5f810ae04f7cb9982f7933a10f6819ca5f5e3b212f47d578cf3e928d1f2d47587f28d7bd8f23eb278f0f635b8f0c1a738f08ed41fefea4737ef03871eeee42dfdee232b98ed970bf3ece089b5ecd489f7ecb0f16cec484955ec3cf5c0ec1a55b1eba40d57eb693e5beb5b6847eb59dbd0eab87239ea033a97e9615dc4e9608915e8dda7fbe8d3dd55e779f7cae690109fe668c321e602ac70e5fce83be5eb0704e4d7559fe4ae3a4ae3ce679fe3ba8fd6e30ce0f9e2a5312be2409462e2134819
  | 8, 0 => 0xfd78a7a0fccaf800f0eb80d0ebc67fb0ea43b7c0e1ba54d0e0815b50dcb36fc0dc84fe20d82bce40d1f0d050ce9471e0ca67d530c96cc030c8c6ab90c773f860c0d30c80bfe0a830adca4e30ab35a530a944c7d0a7c280e0a7b81a90a7084620a6e173a0a39349c0a332f510a318f1509de22d10958a75709362f25090539cd089092cb0833f08107db97c8074f616d074f518406eb5efe06d9ccff069910f8068a022605dedabf057b545f053879fc05133d1404f0cf2c04d9263804c063540449746d03c5ab72030b9f2e02b569a202aad2c5029f3d0302364b0c0207384501dbcf080177affb012c952501203cb500e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x2a4383fa29c1469029bd37e2299e18fb2993b03c298a64c92977ee9b2948805528c93b4a287751382770017726404a902629e4ba2603f20d25c7729b252c39f924ebbc022406283b23511c7e2337f35b22fecb4122e2f89f224ab559217a73ff21462e5920e98c7920e76f1520413c611fdcceb81f714bb31f6c42e51f598dcd1f1de2f31dedaf2f1d6cc1251d12c60c1cb620801c4f9d401b7a5e6c1b5837d81b23c1681aea0a4d1a9c5f011a0a904719cec22118d249fc17d0b1b817beeb92179e9253165c071915c9f8f4143b447a13f1825713e03d4013d5d6711398ef5013172ba7127e08431203cd3d11f56dd811aa665d1148f4dd113370611082a12f
  | 8, 2 => 0x41063c8740fbaa5140e84f8e404f1c0b3ff68f7c3f3c68383ea9d6383e8e344a3e70b6583e26646d3dc259163d79f0be3d5b38783d4653de3d421e443cecc7523ceb48163cc3a4413c7335f03bec44403b7a38d33ac240543ab903833a9b4ae03a93fdb63a709d813a5d6d8d39b5888338e1339038b5980337db8c59375cae673739210536b8da2f360b263135d682b235a63ddb35758c3a353ad8eb351f28e734f24128340a2dc332624d2e326090e2321af59831f62cad31cd2cc23152d1b930290db42ee480802ed6cecf2e8161812e5ad0f42dc2dfc42d964cd22d616a342d5db3a82d4e2c012b7606152b6edaf12b61d0852af013f42adb030f2ac29ecb
  | 8, 3 => 0x632cf89861da8d7c6145551e611f4c955faa0f485f42f66a5ec4e5225df314645d9313835d2960755cd9d4965c99a7b05c0969285b642e405ad971495a659f515843cc14583fe4dd57071c3856f6dacc56cab36256be7b5a56bc14ea568219115648323b55802c5955432b305534d3d1547a381d53e0855e5288adbf5259d3f6520cb61851e8ca485169f3c250f2b44d4f3dc68f4f23b3f54ee79c974d654bd94c197ce34beff0934b68370a4a225d604a1c65924982a83a493fdda948729a874824f9f147f169e847aa8650479b573f4732c7a14719203d460f7327455186bb4518904744bce07c440ef93743007ac44299814b4273a13c41bedf3841270551
  | 8, 4 => 0x808328c38059a2528033a9f3800163fe7f3218677e66cd0b7dc5044a7d7af2fe7bf5a68f7be69e977b71e4607b560a617b0410d47a915ed17a72d5957a71e25979925e63789c2ad678684b4e781bbe88770394487680845375a33844757c98e975799391755088bc7546e97a7433b9e77432ac4a72de8bd972ddcc4d7265fc27724be98d723112c2722f1a60716e180b712eded3712464306ffb47d66fe334a96fc23a426f7703606f18262b6d9071996caaddd26ca5b7746c3fb0cc6c2af9786bdfc9916ba380d86ba28d86698745fb696c7d4d67c3833567372ecf670c27f9668492776673a3f36633c4bb659bd6d4658d4dec64fe0ced63e0daa3638c7ff9
  | 8, 5 => 0xa8249728a81cf1a1a7b6a8d1a787170ba729c84aa4b1058ea4219285a390573ea381d7eaa37e26e0a0d911b69ea809f79e9534d49e7fde839e6b37349d9b0b2d9d88b8ae9d74f3089c2db84899563c299953801d98a02c33988a940b9856c76d971b0b0c9625d4d496207c3895a5e4029575775e94964da394354ce09422854892e93b1e92b76c1d92251e7691d4f78c9117501e90bdf752904481bd8f532f108f07ff298ed83cbc8e2c693f8dbb17a38d6196138cf5db518cb3aece8ca426748ca08ee28b44b64e8aebb8cd8a31c075887fc317878bfb77873abcfc85618e7785096e758494356b847d64f583f51b85834f786382d244e081825f1680bf2f29
  | 8, 6 => 0xcb4cccc0cb10881bcaea6e3dcad798a1c93813c2c7d6cdfec7ca2bc0c7a1eb60c749d4ecc6fce2b0c6961c3bc6160ec4c5abd254c4fea445c401c7bcc3c94e1ec32161ebc31a71ffc28895cfc23db30dc1c961a3c1a17268c1162fb5c0b1d38bc007f3c7bf932072be46a967be3cff8dbe351768bd919daabd803bb0bd29a123bc493651bbec2fc5bbe65413ba5dd02cb94a71c2b917cd8fb8df7cc3b8d96746b87c35b6b5f3d32ab29d1a79b21132e4b1b9b89cb12b8a76b02a5e0aafe6373aafdbe466aec60e88ae320383ae13f666ad0ecbffac905a35ac6a2aeaac0707d9ac03c689aba72f48aaa5def9aa913bfaaa8f5ebaa9b5990ba9167427a854886d
  | 8, 7 => 0xff175aa7ff1600c5fdcbb131fc519ce6fc481500fb7f6cb6fa8ae9a3fa61561cf76ac41ff6775773f649ea54f60d202bf4ea3e47f4d53b27f4a87c20f3481209f16dda4df0f93e04f0ca0198f0c94cbff0af7675ef83ac5ceda38237eb937f53e9c11186e955a311e92179cde90c618ae905cf20e7f270b6e7919837e6c9add1e65117a9e5b9d19ce3db6be9e39c45fae1daa23be02ff8c6dffc3c88dff6d8e6dd4e61d9dcda0277dcae7700daaf06cdda3e4308da3bba91d85ec19bd7202886d6cc961cd64c5e49d5a17579d5785759d4950c5cd4029aa7d33a43c5d157a9bfcfe6bf07cf2bfc21cd221a8ccd087d4b
  | 9, 0 => 0xd292fa8ec439c78cbe137c31b2f317faa11191f49222e770904481bd7b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e586cdc5d3f2081f13dd5d1c131caa44b19d9378515d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6c3004a981f1181430c0c3cc212a606003608120100298641008000010041230c212a606004608120100218a6100800000000130ac212a60600000000060010242100b6184254c0db08c12a606002100e203000002088127055100c0c0086188402002104020300000200830015820480780c212a60695210403030b10820181c1484100c0eb84090860200260412026e10242180c7081210c0508200246060000040100
  | 1 => 0x310869018000202880c0000218202000000000100000030808009521080c000b0804060000004100003084a9018004002880c000b108406dc154403030029862100b2184254c0f88c09a0607c42540e3030020a42101f1095100c0f08c012a606000000000700080031018009510080c000010820bc425402303641082018180000000000008208040600000000038c3004a9818004003880faa42080606841000e303
  | 2 => 0x24071018010803880c00c4202406002540620300000000028009532080c000301c40600028122030021003101800d510080c00c0a18406006005520300000640808010d43080c006882440600610c120300000050818018025480c0000024202000081220300080091018001901880c0084824406006108120300000070808001603880c0000108202000000a10100308809018010502880c00000000040040500203
  | 3 => 0x182011018005510080c006c12a406000000610300182601018001604880c0040814406004540a203000344a9018008503880c00c420a406006008520300102011018011500880c002c004406000008410300202071018001602880c004c00c406002140620300000200818009503880c000b20a406000580220300000408808008521080c004a824406000181220300202031018010942080c000028020200620c5203
  | 4 => 0x1b205101800d940080c0040880406004300a20300192091018018041480c000000420200430022030001c091018001630480c0062080406003540e203002020910180000530404000b10240600000c4101001aa031018000004840c000d080406002605520300192641018010510080c006298840600104402030012a869018018031480c006081440600460952030012a01101800c901880c00ca8144060042495203
  | 5 => 0x212011018018525480c0082824406002040e203000000b0818010c10080c004080c40600364952030019005101800d801880c006400440600604d02030002c031018008120080c000018020200000161010020a82101800004004040064108406000590c20300014071018008525480c008281c406000080e2030000c05101800d504880c004aa0240600414062030018a011018000201880c00608804060065484203
  | 6 => 0x868818000032040c00000042060000101103000004a8818000043040c004288040600434062030012a861018001621480c004a814406004644020300132201018008502880c004280440600620d12030021a201018008125480c0084880406000010410300000070818001643480c000b21240600604952030021803101800c810080c004aa0a406004340a203000002a8818010902880c008680440600058c8203
  | 7 => 0xc510300000608818000020440c000020a2060000080103000000a8818000032440c00001a020600000c410300000208818000042440c000010a206000011510300000600818000040040c00001aa2060000108103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x9080503030303070303030406000501050003030304030201
  | 6, 0 => 0xb1d1c160b1b1a1a1a041a130b191817160315141312110410030f0e0d0c0b0a
  | 6, 1 => 0x131a1613160a23261c0400281c03270c1c12022625160c242316002221201f1e
  | 6, 2 => 0x11301a1a1a04221a2f262e2d1c1a132c1b232b160a1e032a042917031a13100a
  | 6, 3 => 0x12191a1f2c12031c1c111c09000c3004030833140f04321a231a1c0425291a31
  | 6, 4 => 0x13111a1a041c39071a160c38191e0c1313370f36131c1c1c1100350c00340b03
  | 6, 5 => 0x1a3a0c0c1a
  | 7, 0 => 0x3c4a1649164841244147242441464544434241403f263e3d3c1414243b241614
  | 7, 1 => 0x165b165a35145958575624162a5554535251504f14244e163b4d4c160c16474b
  | 7, 2 => 0x6726666514642663163d4116455c5b622b611624605f5e3c2624164b5d16165c
  | 7, 3 => 0x1673161672715f706f166e6d162459166c3c266b266a1624161c165d0f693c68
  | 7, 4 => 0x7f7e167d41166b26167c7b164a7a1a16247978777675251414535d4e60167414
  | 7, 5 => 0x44168914415216263d887e47243c877d5986855c2484168324822a3b81804845
  | 7, 6 => 0x5c168e168d1a4d414f16744f161c473641248c45410f2a6a168b70848a412c4e
  | 7, 7 => 0x2c973c961c4a9516841667946a419345246424130c927d16454b2491908f3f60
  | 7, 8 => 0x2c9c149b90240c00849a6b993c981616391a146e3e6741147792164e242c687c
  | 7, 9 => 0x3f4547451616260fa1373ba05d109f139e658d162616163724557e162416869d
  | 7, 10 => 0x244d889a2413536a6e84aa16a91660a818243b41a75ba668a55ca4a38d26a23b
  | 7, 11 => 0x26161c1624af8e2416533eae4dad5c7b4a1641241477703c2437446295ac74ab
  | 7, 12 => 0xb943b8265db7b63624a24126b575b4b33739b26741264552b1160cb014168b84
  | 7, 13 => 0x450c476e45533c4a168441445b54686590bd4a41bc16674a411616a716bb46ba
  | 7, 14 => 0x22c0248d24165bbf2416be391326144a77250b2b451a434d24409074377c5b6b
  | 7, 15 => 0x148190482416925b36160f1637241c2fc437165b1c714714c3361684c2c141b3
  | 7, 16 => 0x4539c9c8ab162b884114c7c646a8163747241616a75d67c52483b3243ca2163f
  | 7, 17 => 0x13664d0f1344162416002c8b1626cb391a9244af7d3b1a1641ca612437419016
  | 7, 18 => 0xa24ad016cf26833cce8e46165543cd16abcc241647163759164d16a837b34fb2
  | 7, 19 => 0xd4161cd32a372b4e3cd2bb663a16528824162c41d1165ba716547d2645165353
  | 7, 20 => 0xb31641b23b3dd5164a24715953264570835b9516a7412216462c4e1a16161616
  | 7, 21 => 0xf904c24164fb22616473783674d4ed624168148445f4545470f244190415b44
  | 7, 22 => 0x412645163c5b0f452b4124b1412a89164e707e26268616d81658b316d7262216
  | 7, 23 => 0x413c2a37244e1a0c1a6767671613162416665b5c678d6bd96b1626
  | 8, 0 => 0x414116dd247c3ccb4f163c24e1e0417c16dfde3cdddc4114cbdbcc1424247cda
  | 8, 1 => 0xdc41cb41451616dde77cde7ccbe6e5bb41b0e48e2626cbe3bbdde24116c31414
  | 8, 2 => 0x14163ce870bbdd1616243c1626cb4f4d3c163c14dd3c26e47cdb44414f6b416b
  | 8, 3 => 0xebcb6b26eb24db701641bb164f3cdcea247ce941db7cdd6b243c14e5676b8e4f
  | 8, 4 => 0x41e23c16db2424bb14bbe447cbe3246b16edec3b163cbbdd2616ea3c3c16e13c
  | 8, 5 => 0x241641cb16263c3c4defee2416414f41ed166b1616ee3c167c6b16246b444f24
  | 8, 6 => 0xed263c6bcbe5ef26e7c3416bdb7c418ef0dbe13c3c16c3162424db3c6be02641
  | 8, 7 => 0xdd3cdbcbe816df16244514da6b7c703c268edd1626453cdadbdfcb3c4f6b1614
  | 8, 8 => 0xe51624ec262614161626c3247c5bcbeb70db26444feadb4f7c24b0e0dd242416
  | 8, 9 => 0xe7ee6724bb16db41143c26167c3c4f24ed3c263ceddfdb1616163c7c3cde67cb
  | 8, 10 => 0x2447476b8eddbbeb703b4141244ddb3c14ecea3c3c414447163c24415be83bcb
  | 8, 11 => 0xdd6bcc167ce31641ee701641db3c164f413c413c3c8e163ce63c3c414fec6b53
  | 8, 12 => 0x3c267cdd3bdf3c41417c414f3c3c454fdb24dd16167ceedd4fb0673d3cdb26bb
  | 8, 13 => 0xdd5b16243cbb16dd2616243cbb3bcb167ce74141bbcb3c26dc3c7c4fdbda4547
  | 8, 14 => 0x6b4544143c4f4716dd3c3b4d3c6b166b7c443c166b3c16163cbb6767db4f24dd
  | 8, 15 => 0xdb16165b16bb413c243c6b90cb244f41dbbb3cdd5bcb16417ce53c4f
  | 9, 0 => 0x2424242424243c24243c242424243c243c3c2424
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 1 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 4 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 6 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 7 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 53 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 53 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_272 : ∀ i, 272 ≤ i → i < 274 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 272 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 274 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272)))))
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
private theorem z7_608 : ∀ i, 608 ≤ i → i < 617 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 608 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 617 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608))))))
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
private theorem z8_352 : ∀ i, 352 ≤ i → i < 359 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 352 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 359 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352)))))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938164791709175545644187648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [13, 10]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110156__k11_aux

theorem PEqualNP.Outside.V_meta_110156__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938164791709175545644187648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938164791709175545644187648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110156__k11_aux.upper, PEqualNP.Outside.V_meta_110156__k11_aux.lower⟩
