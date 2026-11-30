import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110725__k11_aux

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
def goal_118 : Nat := 0xfcfcfcfcc0c000000000000000000000fcfcfcfcc0c000000000000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfcfcfcfcc0c00000a0a0000000000000fcfcfcfcc0c00000a0a0000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffccccccff000000aa00000000000000ffccccccff000000aa00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfff0f0f0ff000000aaa0000000000000fff0f0f0ff000000aaa0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcfcfcffc000000000000000000000fffcfcfcffc000000000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcfcfcffc00000aaa0000000000000fffcfcfcffc00000aaa0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_118
def pairsG : List (Nat × Nat) := [(22, 86), (34, 98), (36, 100), (38, 102), (50, 114), (52, 116), (54, 118), (66, 98), (68, 100), (70, 86), (70, 102), (82, 86), (82, 114), (84, 86), (84, 116), (96, 98), (96, 100), (112, 114), (112, 116)]
def r1sG : List Nat := [22, 34, 36, 38, 50, 52, 54, 66, 68, 70, 70, 82, 82, 84, 84, 96, 96, 112, 112]
def r2sG : List Nat := [86, 98, 100, 102, 114, 116, 118, 98, 100, 86, 102, 86, 114, 86, 116, 98, 100, 114, 116]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [123498904577122, 123447331414628]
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
  | 0, 0 => 0x7807ecf0e219db40f6dfff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d5fecf4e35bdb55f6dfffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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

namespace S_119
def pairsG : List (Nat × Nat) := [(21, 53), (22, 86), (23, 55), (23, 87), (34, 98), (35, 99), (36, 100), (37, 53), (37, 101), (38, 102), (39, 55), (39, 103), (49, 53), (50, 114), (51, 55), (51, 115), (52, 53), (52, 116), (54, 55), (54, 118), (66, 98), (67, 99), (68, 100), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 116), (85, 87), (85, 117), (96, 98), (96, 100), (97, 99), (97, 101), (112, 114), (112, 116), (113, 115), (113, 117)]
def r1sG : List Nat := [21, 22, 23, 23, 34, 35, 36, 37, 37, 38, 39, 39, 49, 50, 51, 51, 52, 52, 54, 54, 66, 67, 68, 69, 70, 70, 71, 71, 82, 82, 83, 83, 84, 84, 85, 85, 96, 96, 97, 97, 112, 112, 113, 113]
def r2sG : List Nat := [53, 86, 55, 87, 98, 99, 100, 53, 101, 102, 55, 103, 53, 114, 55, 115, 53, 116, 55, 118, 98, 99, 100, 101, 86, 102, 87, 103, 86, 114, 87, 115, 86, 116, 87, 117, 98, 100, 99, 101, 114, 116, 115, 117]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [124602727949410, 78164767629910, 78233220822372, 124551154786916, 93816873050710, 42980934575157, 123447381800290, 93690808120676, 124550668248162, 93559175012950, 93815631536726, 91478897940066, 78297911616086, 77129414227298, 123451676714082]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 7
  | 5 => 72
  | 6 => 157
  | 7 => 43
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xffc31becc88294fcc2065c318a728ef27f3f299275f2dddc51e86567
  | 5, 0 => 0xe98f0596e82cc791dd29c83cd7a81c49d71d653ad3e64dc2c69981a4c046eb49bde2b690bdc37cd1b5f47e11b088a9eca6ba4b15a2d2fa1aa15da646a0e7cad3a0a840729f6fa9469f48b3309c29277092ee73968dc2c3418c59f2fd8a505cb18812a17b87cd9c6586288b5785834d7782dd09e58142f3a17dfa16737d9514f87d435c5b795e4db87026d26770222411688861ba63f31876638e34c16287a52861501b8b50c7b1f14e9cf8494e3de10c4a1ddf4749ed6b0f3f3ed6bb3af35b2e3accdaa238a7bb1b37b61f2c36075952310898682ab55fe12a33689729da5a8825bf52e31eeeb4111ba4313f186848d80fedfeb909cc6a570969f67007ffc63a
  | 5, 1 => 0xfda7f039fc461207f7d0f524f7028e69f5acabbcf2f312fcf17af16ff054fb78
  | 6, 0 => 0x79a8a97671f045c36f50da296eb151956c531d8a6bfe2a846b3976c668a04e1867c37bdf64980b296464e50b6018f2275fce0b355f13207b5ecbecbc5ce866d35abe33c85a4cd3ba589e7dd457c27f7a54e35e6552e8e53150c7b1f1507a9e874f5831cd4f033ec74edae85f4e7510c54de010404c026c3249d7b28a48284e9c46364dc54582e7c345589988444d6ecd437697bb3fd56d683fce55cb3dc3480b3b0fcc94399b1ebb352e761b31dffca22bb7cfd62535000423fde2521e9211461d7f12381d7bb45b1d52378c18eea43c186848d8146f8b3a135bf421129ca1ab1169a37f1001225c0e0204c607d09d2007a2669804fc2eb8005905450011eca8
  | 6, 1 => 0xde988989dd49ed18db161116da2b37cdd84ac182d81f8095d52f0985d47aabd4d3ddc970d2e2d68ad255aca2d20785f6d1b30fc8ce11ab03cdedc9e9cd5892cdcd33f6c6cbef90f1c9410d48c6ff8b21c1245bdec077cac1b91d70d1b7f6d7e9b726baddb6e2ddb3b56abc26b5027175b4b8240bb3932d14b339bef8b116bf46b0390b09adfaf1d3a7984fd9a7844403a76764aca5cc7cefa36351ada2d2fa1aa1f9c83ca1dbf5849d85a9549b19da83984a0dd7975879ff96984157961680b39283a9868d9317068b609b3d88b0239488346283863f79598618834385c3903d8552916383ed2f0583c634e0830026c57fd99f4e7b7a11847af90c4c79e044d4
  | 6, 2 => 0xff3818ebfee325e5fd0d5f43fcf6bc6afcb86c3dfbb8b43ef9170778f8ebe836f88e4641f839533bf3ddf1e5f01b2b64ee80593bee1b7586edca253feda32f29ecd76c89eb787581e7d710bce7adb4d4e6f95c7fe69571d9e5bcb3b7e477c04ce43141cbe422cd46e359b070e2f82d54df952a18
  | 7, 0 => 0xff3818ebfee325e5fe93ff06f8ad5c21f8739231eda32f29e1bfe3c0dcd4d7f1da8dfe87d3ddc970c5580fd0b6e2ddb3ae8b2317ab989b5c9c3a8c3992f883ab87baa2dc85e85c638381e5777fb5030879675eb67364ddb36fad8d066c19aef86ad3d4086981f9dd66c2c4d16502e0db64980b2963548af560f6a6646018f2275fbc4a4a5b2202474c026c3246782875292c55cc200bb9b71b195de415eddc0214543f840e7a6fca0c0f5fe5
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000aa000000000000cc00cc00cc00cc0000000000000000ff000000ff000000ff000000ff0000f000f000f000f000a000a000000000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccff000000ff000000aa000000000000ff00ff000000000000000000000000
  | 0, 1 => 0xf000f000f000f000a0000000a00000ff00ff0000000000ff00ff00000000f0000000f0000000f0000000f00000aa00aa00aa00aa00aa00aa00aa00aafc00fc00cc00cc0000000000000000ff000000ff00000000000000000000ff00ff0000000000a000a000000000f000f000f000f00000000000000000
  | 0, 2 => 0xfc00fc00fc00fc0000000000000000ff000000ff000000aa000000aa00000000000000000000ff00ff00ff00fff000f00000000000f000f000000000a0000000a0000000a0000000a00000ff00ff0000000000aa00aa00000000cc00cc00cc00cc0088008800880088ff00ff00ff00ff0000000000000000
  | 0, 3 => 0xf000f000f000f000f000f000000000330033003300330033003300330033f000f000c000c000f000f000c000c0cc00cc0000000000cc00cc000000000000ff000000ff005500ff005500fff000f000f000f000a000a000a000a0ff00ff00f000f0000000000000000000000000ff00ff0055005500ff00ff
  | 0, 4 => 0xf0000000f0000000a0000000a000000000ff000000ff000000ff000000ffa000a000a000a000a000a000a000a0fa000000fa000000aa000000aa00000f000f000f000f000f000f000f000ff000f000f0000000f000f000f00000aa000000aa000000aa000000aa0000ff00ff0000000000f000f000000000
  | 0, 5 => 0xcc00cc00c000c000cc00cc00c000c0cc00cc00cc000000cc00cc00cc0000ff00ff00ff00000000000000000000ff00ff00ff00ff00a000a000a000a0ff00ff0000000000ff000000000000ee000000ee000000aa000000aa0000aa000000ff000000aa000000ff0000ff00ff00ff00ff00aa000000aa0000
  | 0, 6 => 0xff000000ff000000ff000000000000fc00fc00cc00cc00fc00fc00cc00ccf000f000f0000000f0000000f00000ff000000ff000000a0000000a00000ff00ff00ff00ff00aa00aa0000000000000000ff00ff0000000000ff00ffaa00aa0000000000aa00aa000000000f000f000f000f005f005f005f005f
  | 0, 7 => 0xff00ff00ff00ff00ff000000ff0000ff000000ff000000f0000000f00000aa00aa00ff00ff00aa00aa00ff00ffee00ee00ee00ee00aa00aa00aa00aa500050005000500050005000500050ff00000000000000ff000000000000c000c000c000c000c000c000c000c0fc00fc0000000000fc00fc00000000
  | 0, 8 => 0xff00ff00aa00aa00aa00aa00aa00aaaf00af00af00af00af00af00af00afff00ff00ff00ff00aa00aa00aa00aaff00ff00ff00ff00f000f000f000f00000000000000000aa00aa00aa00aa5500550055005500550055005500553300330033003300ff00ff00ff00ff000000000000000055005500550055
  | 0, 9 => 0xcc00cc00cc00cc00cc000000cc0000ff00aa00ff00aa00aa00aa00aa00aaff00ff00cc00cc00ff00ff00cc00ccaa00ff00aa00ff00aa00ff00aa00ffff00ff00ff000000ff00ff00ff0000ff00cc00ff00cc00ff00cc00ff00cccc000000cc000000cc000000cc00000000f0000000f0000000f0000000f0
  | 0, 10 => 0xff00ff00cc00cc0000000000000000ff00f000ff00f000ff00f000ff00f0ff00ff00ff00ff00ff00ff000000000f00ff000f00ff000f00ff000f00ffcc00cc00cc00cc00ff00ff00ff00fffc000000fc000000fc000000fc0000ff000f00ff000f00ff000f00ff000ff000f000f000f000f0000000f00000
  | 0, 11 => 0x550055000000000055005500000000ff00ff00ff00ff00cc00cc00cc00ccff00ff00ff000000ff000000ff0000cc00cc00cc00cc00cc00cc00000000550000005500000055000000550000fc00fc00fc00fc00fc00fc00fc00fcff00ff00f000f000ff00ff00f000f0fa000000fa000000fa000000fa0000
  | 0, 12 => 0xee00ee00ee00ee00ee00ee00ee00eeff00ff00aa00aa00ff00ff00aa00aacc00cc00cc00cc00c000c000c000c0ee000000ee000000ee000000ee0000330033003300330000000000000000ff000000f0000000ff000000f00000fa00fa00fa00fa00aa00aa00aa00aaff000000cc000000ff000000cc0000
  | 0, 13 => 0xfa00fa00fa00fa00fa00fa00fa00faff00aa00ff00aa00ff00aa00ff00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1c1478641c3460b4060838a40a0848840a0c38640a08200406080804
  | 5, 0, 0 => 0x3910242414005400860850014f821801400e0a68f1050014e9c1841400e0608d9050038182024140050448d1050014a02186540050608c1050038682185d400e0608b105005428304494005060839051c506822641800506488905
  | 5, 0, 1 => 0x1c0c68c0019802b060860a500381825441400e0609490500381962019400e0a0d4065003868c1019400e060939050a5010c0021800e0a08d105003811a4c41400e0a08210500386823441400e0a94406500381824841400504491905
  | 5, 0, 2 => 0xc1124c41400e0458d105000c116644140031a08910500141b10019400e0a0981050014a2f1841400e0a08790500141923c41400e06b90905283410c200180151c0c1165003818242b5400e0a0960851c506824241800e06588905
  | 5, 0, 3 => 0x3811a4e414037060860050039b0d18414005046991050014182124147141a3080660039a821841400e06a8806500547050469400e0609a105003829a2241400e045919050038182502940050608910500141826601400e0a688065
  | 5, 0, 4 => 0x381963c41403a060862d50015c391841400304a5910500e06821841400506488065000c1122c41400e0a0c60b5
  | 6, 0, 0 => 0x15c03043083000a0c1312001800e0a0c11620c0070304c531060000703045882801c0c6826241800e7e0c10c14c007037c086106003828304f483001c14f821841800e0a0d78c20c3818d04308007003828304f083001c15b031841800e0a0d89e20c007050609d906
  | 6, 0, 1 => 0x38283427883001c151021841800e063461e20c007030495310600382830430bb000a0c10c2441800e063412520c0028318c8806600382c40430430e0a5010c2021c0151c1418286c007050708806600382834a7883008238283184180151c1418c0cc00705060a0106
  | 6, 0, 2 => 0x54283043193001c0c6824241804b1c0c12120c0070506f08066003a503923083001c0c10c904180001c1411a20a00705060a390600382838a4033001c14623201980151c1418284c00705060a310600381828a5883001c1418c3c41800e0630f2620c0070506089106
  | 6, 0, 3 => 0x3828304cc83001c141823441800e0a0e78c20c00703052509060054705060a2b002a38282188d800e0a0d8900cc00283050991060038283053883001c0c10c4c41800e0a0e29120c007031a0861060134283383083001c141829841800e06090a620c0070305313106
  | 6, 0, 4 => 0x382835c3083001c1418218b5800e0a0c6080cc382941a086107005470506098b001c1414534418005060a2b220c00282188d910600141a0043083001c1418c0019800e283410c20c0298e0a0c6106003a903043083001d4410c4641800e0b4010c20c0070505091906
  | 6, 0, 5 => 0x3818d18403305065010c2001c70506086000ce02c852808610600382830430cb0e0a0ca024241c00eb00c10c20c0000506089105001418262c883001c14182195d800eac3410c20c02a850608600600141827ac883001c141454641800e0a0d2900cc007030432a106
  | 6, 0, 6 => 0x547031a0863001c1418c2241800e0a0ee0c20c007050708f1060015583043083001cdc182184180151c1418c3cc00705060ad90600382da723083001c1418c2019800e060861620c0075a1a086106003818c4c4033002a382830495800e0a098a320c0070506848066
  | 6, 0, 7 => 0x382824a8c83001c14e821841800e063414220c007600608610600141828a4883001c14182be41800e0a0ef0c0cc00705049480860054705060863000a0c61e6441800eba0c10c20c025ba060861060054703043133002a382830485800e0a0c12c20c0028304959106
  | 6, 0, 8 => 0x38682184043001c1410c34418005060863220c0070506308636000c10c4cc883000a0c1216441800ec40c10c20c0018d0431910600382828c8c83001c0c6822641800e0a0e29e20c00705060b0906003828c3c8c83001d4418218418705060860010e0070305093106
  | 6, 0, 9 => 0x705060a29060038282188c83001c0c1454c41800e0a0f28c20c00702188d31061c14194184033801c141214641800e079010c20c007031a0a29060038682188c83001c0c121202980532a3828318c0070506094106
  | 7, 0, 0 => 0x1c1418d043083801c0c10c4c41a58e0a0c10c20e0070506090906003818d0430830e0a0ef021841c73f0a0c10c20e007050630f1060038283049483591c141821841c705060862320e00705060989061c14182184043e61c141821841c705060861000f3470506086107
  | 7, 0, 1 => 0x38283184033151c141821841c705065010c20e38283051461071c1418218c8838e0b101821841c7050609c8c20e38283047061071c15d030430838e0a0c1491841ea8e0a0c10c20e382830430f1071c141e70430838e94141821841c705060862620e0070506086106
  | 7, 0, 2 => 0x1c141828a41800e0a0862320c38283043080a71c174830430838ed0141821841c005060863220c00705060a11061c16d030430838e0a0c10c2019c0151c1418218c3ab0506086107
  | 8, 0, 0 => 0x70506086106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff00000d000000ff300000f0ff00ff00f00f0fc00d8000f0fcf0fcf000ff3cee3ef0ff000d000ff000000000
  | 0, 1 => 0xf0fc0000dff0000ffff000f000f000fccccca0ddad000ff300000f0ff0000000ff000000d8000f0fc00000
  | 0, 2 => 0xffff00000f0ff000d00d000000fffff000000f0fc000c0000000dff00000dda0000ff30cc2cffffff00000
  | 0, 3 => 0xf0fcf0fc0fff00c311c10000f0f0fce000000cee300f00fff2ff200f0fc00d8dfff0fc0000000fffff225f
  | 0, 4 => 0xf0000000d0f00ff00ff000c0c800d8dc0fc000d00dff0f030f03000f000f0fcfc0cc000d00dff0000f0fc0
  | 0, 5 => 0xf0cee3e000f00cee3effff0000000ffffff00d8dff0000ff000c0cf000d00dc0ff000d00fffffff0d00d
  | 0, 6 => 0xf0ff00ff000000ff3feffe00f000f000ff0ff000000dffffff0dda000ffff0000fcc00000dda0ff0f03ff272
  | 0, 7 => 0xffffffff00ff0ff00f000fccffff0ddafcccffb0ddad003034f0242f00000ff0000000f0c0e0e000000feff0
  | 0, 8 => 0xffccca0ddadffcfcb0fdbdffffff0ddadfffffff0fcf0000000ddad333335f2252fff00cfffff000000f2252
  | 0, 9 => 0xff3ce00efcffca0ddadff0ff3ffffecfccff0dffdffff00ffffff0fff3ffe3f000f00ce00e0000fc00fc0
  | 0, 10 => 0xff0ff300000f0fffcfffcfffffffffff0ff0fff0fff0000ff3fffff00ff00fe00fffff03ff03f00f0fcf000f
  | 0, 11 => 0x330000f2250ffffffcee3effff00ff00f000ff3cee30303300f200200fffffeffffff0fcfffffc0fc00fd00f
  | 0, 12 => 0xcccffbcffbfffcccaffffd000ff3c0e0ec0cf00cf00ffff00c00000f0f000ff00fccfcfe0ddadf00f00ff00e
  | 0, 13 => 0xccfcfefdfeffcffcaffdaf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffaaafffff5555ff38aa3af0ff50ff48faaf5fcf5fcfaaf5fcf5fcf555ff3cee3ef0ff50ff48fffaaafaab70
  | 0, 1 => 0xaaf5fcf5fcfffaaafffff5a0f550f548fccccca5ddadffffffaab7af0ff50aa00affaaafffff5aaf5fca0b4a
  | 0, 2 => 0xffffffaab7af0ff50ff48f00000055485aaa0acf5fc580c4405548dffaaafffff5555ff3cee3effffffaab7a
  | 0, 3 => 0xaaf5fcf5fcfaaa00c311c1aaf5fcf5fcf550aa3cee340f00af00b70aaf5fcf5fcfffffffaab7a0055500000a
  | 0, 4 => 0xa0f550f548f0f00af00b7088c4c855d8de0fd50fd48f550a030a030aaf5fcf5fcfc0cc405d48dffaaafffff5
  | 0, 5 => 0x555ff3cee3e555ff3cee3effffffaab7afffffffffffffaaafffff5d0df50df48fc0dd505d48ffffffffffff
  | 0, 6 => 0xf0ff50ff48ffffffffffffaaf5fcf5fcff0ff50ff48ffffffffffff0055500000acc888a5dda5550a030a030
  | 0, 7 => 0xffffffffffff0ff50ff48fccddda5ddafdddffbdffbf223134a0242f0aa00ff4850055f0c4e0effaaafffff5
  | 0, 8 => 0xffeeefffffdddcecb5fdbdffffffffffffffffffffff00000055485333335a2252aaa00c755c500000000000
  | 0, 9 => 0x555ff3cee3efcffdaffdaffffffffffffcfccef5dffdffffffffffff5fff3ffebf505f50ce40e0a00ac00b40
  | 0, 10 => 0xffffffaab7afafffcfffcffffffffffff5f0aaf0ab70555ff3dfebff0ff50ff48ff5ff53ff4bfaaf5fcf5fcf
  | 0, 11 => 0x332225a2250ffffffeef7efffffffffff555ff3cee3e303310a2002ffffffffffffffffffffffe0fd50fd48f
  | 0, 12 => 0xdddffbdffbfffeeefffffd555ff3cee3ed0df50df48faaa00c20140f0ff50ff48feefdfefdfeff0ff50ff48f
  | 0, 13 => 0xeefdfefdfeffcffdaffdaf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 106 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 106 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 106 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 106 then wireAt i else 0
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
  | 6 => 27
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfa3cc45cf610c9ebedbd8510ec668661ec4a942ee7ff289fe1bfe3c0c88860fec813717cb7418282b73a2bf3a2653074a1ead3cd8f4cbc8c7763797b66c2c4d160f6a6644cea361146782875235584151b88201e1b195de4178a9df516ac5a980f1db71a0b9f7cc507fbd8f5
  | 7, 0 => 0xfdf919b2e37a9bc3b99b7f08b81bd132b16773e67ec2570e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 72 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 157 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 157 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 43 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 43 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 9 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 9 := S_119.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(24, 88), (25, 57), (25, 89), (26, 90), (27, 59), (27, 91), (34, 98), (35, 99), (41, 57), (42, 106), (43, 59), (43, 107), (49, 57), (50, 114), (51, 59), (51, 115), (56, 57), (56, 120), (58, 59), (58, 122), (66, 98), (67, 99), (72, 88), (73, 89), (74, 90), (74, 106), (75, 91), (75, 107), (80, 88), (81, 89), (82, 90), (82, 114), (83, 91), (83, 115), (96, 98), (97, 99), (104, 106), (104, 120), (105, 107), (105, 121), (112, 114), (112, 120), (113, 115), (113, 121)]
def r1sG : List Nat := [24, 25, 25, 26, 27, 27, 34, 35, 41, 42, 43, 43, 49, 50, 51, 51, 56, 56, 58, 58, 66, 67, 72, 73, 74, 74, 75, 75, 80, 81, 82, 82, 83, 83, 96, 97, 104, 104, 105, 105, 112, 112, 113, 113]
def r2sG : List Nat := [88, 57, 89, 90, 59, 91, 98, 99, 57, 106, 59, 107, 57, 114, 59, 115, 57, 120, 59, 122, 98, 99, 88, 89, 90, 106, 91, 107, 88, 89, 90, 114, 91, 115, 98, 99, 106, 120, 107, 121, 114, 120, 115, 121]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [82580061381208, 82648512419938, 47396228847673]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf224e3d8
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00f0f0f0f000000000f0f0f0f00000000f0000000f0000000f0000000f000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x26a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03f00ff03f0f00fcf0f3fffc000fffc0000000f003f003cf3ceef8ccb2ca0ddb6ffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3f5cff53faf17fcf5f3fffe8a3fffd2aa175cf553f55fcf3ceef8ccb2ca5ddb6ffffffaaaed
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(21, 53), (24, 88), (25, 57), (25, 89), (28, 92), (29, 61), (29, 93), (36, 100), (37, 53), (37, 101), (41, 57), (44, 108), (45, 61), (45, 109), (49, 53), (49, 57), (52, 53), (52, 116), (56, 57), (56, 120), (60, 61), (60, 124), (68, 100), (69, 101), (72, 88), (73, 89), (76, 92), (76, 108), (77, 93), (77, 109), (80, 88), (81, 89), (84, 92), (84, 116), (85, 93), (85, 117), (96, 100), (97, 101), (104, 108), (104, 120), (105, 109), (105, 121), (112, 116), (112, 120), (113, 117), (113, 121)]
def r1sG : List Nat := [21, 24, 25, 25, 28, 29, 29, 36, 37, 37, 41, 44, 45, 45, 49, 49, 52, 52, 56, 56, 60, 60, 68, 69, 72, 73, 76, 76, 77, 77, 80, 81, 84, 84, 85, 85, 96, 97, 104, 104, 105, 105, 112, 112, 113, 113]
def r2sG : List Nat := [53, 88, 57, 89, 92, 61, 93, 100, 53, 101, 57, 108, 61, 109, 53, 57, 53, 116, 57, 120, 61, 124, 100, 101, 88, 89, 92, 108, 93, 109, 88, 89, 92, 116, 93, 117, 100, 101, 108, 120, 109, 121, 116, 120, 117, 121]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [84787707864152, 84856158902372]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000fffe03c0fc03fc07f0f00fcf0f1f800f3cf33bf1ccb2ca03ddb7fffffc00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe8a3fffe97e8fd73fd57faf17fcf2f1f957f3cf37bf1ccb2ca57ddb7fffffea2ada
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55005500550055005500550055005500, 80, 88)] (by decide +kernel) (by decide +kernel) low_118

namespace S_127
def pairsG : List (Nat × Nat) := [(21, 53), (22, 86), (23, 55), (23, 87), (24, 88), (25, 57), (25, 89), (26, 90), (27, 59), (27, 91), (28, 92), (29, 61), (29, 93), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (36, 100), (37, 53), (37, 101), (38, 102), (39, 55), (39, 103), (41, 57), (42, 106), (43, 59), (43, 107), (44, 108), (45, 61), (45, 109), (46, 110), (47, 63), (47, 111), (49, 53), (49, 57), (50, 114), (51, 55), (51, 59), (51, 115), (52, 53), (52, 116), (54, 55), (54, 118), (56, 57), (56, 120), (58, 59), (58, 122), (60, 61), (60, 124), (62, 63), (62, 126), (66, 98), (67, 99), (68, 100), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 88), (73, 89), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 88), (81, 89), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (96, 98), (96, 100), (97, 99), (97, 101), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [21, 22, 23, 23, 24, 25, 25, 26, 27, 27, 28, 29, 29, 30, 31, 31, 34, 35, 36, 37, 37, 38, 39, 39, 41, 42, 43, 43, 44, 45, 45, 46, 47, 47, 49, 49, 50, 51, 51, 51, 52, 52, 54, 54, 56, 56, 58, 58, 60, 60, 62, 62, 66, 67, 68, 69, 70, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85, 96, 96, 97, 97, 104, 104, 104, 105, 105, 105, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [53, 86, 55, 87, 88, 57, 89, 90, 59, 91, 92, 61, 93, 94, 63, 95, 98, 99, 100, 53, 101, 102, 55, 103, 57, 106, 59, 107, 108, 61, 109, 110, 63, 111, 53, 57, 114, 55, 59, 115, 53, 116, 55, 118, 57, 120, 59, 122, 61, 124, 63, 126, 98, 99, 100, 101, 86, 102, 87, 103, 88, 89, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 88, 89, 86, 90, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117, 98, 100, 99, 101, 106, 108, 120, 107, 109, 121, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [124551188341858, 56278724720949, 91376288621144, 56209666562105, 93799558830166, 86028720878946, 84787707864152, 114702828385634, 115789421503076, 93816738832982, 93661683669045, 56209635956793, 114685648528738, 86028990100824, 115651447502180, 91600535705686, 87063807800674, 86028990495064, 87063805909090]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 21
  | 6 => 343
  | 7 => 1133
  | 8 => 707
  | 9 => 46
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf7d8e52beadc6d9ee403d58cdefa7567de1e2591d7fcdf97ce601b24cd85354bc4cde698c38b184cacac2d0f934d83e4861293587ea860596227a20940781fca3a9428693447de07288c8fb12719769f0adbc2e3
  | 6, 0 => 0x2a816c992a164d3b29fdea51298127c628cf748724ff3a4623756576232f8d6f2261689821fe232b216ee2161fbd429c1fb82d731f94b4031f5d135a1de7b5b61dc1ab661cfa8fa61cd7db4c1cd5ff501b4098fe1b3346611b1668801a7343021a265f2818b362b6185704d117a3884c162ffba315d7f26814af797b133f3991130c8f7a12dbdb5f12982248122f5f271158debf10c15f0410591fd60f8c32a00f49456c0f16fb550f0b7e600de28d020dcb57400bccfe5c0a4e036c0a2f024c09d72b6009d210e409a901a908e809e8081038eb06f38424068bedfb05f94c7504d7a16504c1f8bd047c4d1002146c2a0197a754017ce880003fdc580017c70e
  | 6, 1 => 0x5d8e2e015d83120b5cdfbef65c7337a15b9783c65ac4c7645960bc74594311d458c74f8957c7f3b65795499f577795a6575c547256b8194c55fc6541558cff3c530319d852dfba0a52d77f00515076585055b8814ea6dab54d70c40d4be8ea374b14a8204a219f004a08ab6d49c1e48f491f834c473dd5be46d9b8fa4642ad3745d0f51845a498574438ba644418f5f243d4607143a8886c41f8eb4d41af822d4191568f3f4349bb39f35e4839d55cb339c51cc539a3bab137ababdd378c80313701c371369bd1733603aac235d747ad3454dd21336b8a02329eda43321ae5f932010d8131b2df2e312fd8bf2cebedb02ce4040c2ca140ba2c45ef2c2c0753bf
  | 6, 2 => 0x8cf978fa8cdb9e198b72df238acb675c8a0ff7cc8996c8c886da593a85573e3784c6b8dd8472edc68468caae83d4d8e68271247c812efffb80e95cc47f825dd17f54d1e87f3477ae7ea860597e7c186d7d1bd2cb7bea158a7ba946aa799c2460799b9cfb78a26ed3789afcba77f444277727dc867727946876d4d81d76b6160c76a3a01e76a11131756cf263754df34273baf776737ade6671712b9b716cbe317009635a6ea6a0526ace234b6a01ee9269feff0069ea25df69de19f369aadc7469951f4469127b516861185367d056d065e7b66e658fad3365785f77628b6c5f625508b6624a658b61858f62615eb975604be5675fc953235f9f22a55e0cd01e
  | 6, 3 => 0xbc3c3f50bbdce0babb8f0ce9bb3f0778babd3c41ba9ab84fba1a5619b8f3a1e3b874273ab64c8e3ab63c6d86b55b8e97b4acdce3b4666059b43ab57db37d4853b2b0f3a5b2557f42b21a17efb205025db1c02771b166215db10e1822af56dd70aefa7f8bae1dd969adf4fb33ade38f72ace9d278acdd18c8ac343948aba9a6c0aa99cc56aa01199ca9c3b083a29774d5a237b807a225edf4a1f67768a1905331a169a27d9f9207889d32eb259c9f5e2a9a15b96197c271fd965c97ab962accf5951d4abe92619ceb91bb00d6918796dd90b0a56f9071a45c90650758904d10a48fffba5c8f7e56498ef31ea38d81ec268d7eed9d8d7b300e8d2734988d2326d3
  | 6, 4 => 0xeffa86f4ef22867bed315e2ceadc6d9ee8dffbfae8188695e7f3f112e78c0238e4f86da1e4251d31e34217c4e30d8435df4548b4dce627f1dbf61e99db3c9237db0bf9dedafa7c4ada94d0ddd7ffbb14d7a7b1d9d42aa891d38c93b1d35c4658d34e9126d31ace27d27cb947d1b49bd0d16b3118d12d4ba0cf9b16b1ce0f6823cdb99ca7cb78c11acb63135fca6ce962c9dff85cc959d2ddc8fba7ebc85293c3c636648dc57362dbc54e713bc4b05c5bc405e489c4042703c3877ec6c297756ec1cd4158c14d4ac5c11ed75ac0ffd72bc0a1650bc08088f8c03200cfc001035dbf5f408abf446e33bf191d62bf14e7ddbea111e9be4908aebd2b28f8bd0eed2f
  | 6, 5 => 0xffb0003fff563dabff237274fed3f6a6fd089c6afd029231fccbf5e1fc8ff7dbfb50d050f9e448bcf9abd041f8f88370f7644e26f74b0d6af739adcaf7371cecf5d78a13f53c62a0f490ecd5f38339b0f265b12cf165d2edf03260e5
  | 7, 0 => 0xe18e35e0e0908ff0dcb57400d3044cc0cd582ae0c5044100bee46010b5267ab0b37ca880aef37990a9c659f0a91bd830a8a9ccb0a7d81440a5779500a3f68350a3b04730a35e04f0a16031a0a03363809ff173d09a901a909928d3a098f4acd098c97f209768e8d09380fd40909518d08ff05a5089a90f10877477e085b41480854b334081038eb080ed28007f001d107b3f6a5076ca8b506e6a5af06cb4f9006ad35a00638170105d95f5205b0d54a0585680905154b0104d30b6e04cf7e7604c119b9044817e3042cac6f0414915903652a72034829b802fb3fde02c3ed5002c3a51a02c14a7a025be68501a4701e010daddf00e3454100bd337000086ca6
  | 7, 1 => 0x1a35a33b1a265f2819352012191fe157191b9f8b18784c761874ded01815c0da180bc52117f36915179f56e01771ffda175e0d31175808f01720c06616fa6d0e16f4d72516ebb48e16672ff0166030cc165ad6cc163d2d17163044fe162ffba3160187df15e1007b15d7f26815977f871557faf414c20e4a13db80c413cca60e13b0aa691385109f1384daeb137d159a13608136134d365e132dd71f12e1a7ed12b330c812b0971f1250a6cc12373fbc120f6c5a11ec4a091184775f115a7d081129b4bb110d860010e7060f10e2a6a910c2f50510820ec20ffd77280fa26a3a0f9f9f670f77fa9b0f4dab8f0f3385cf0f2cc6050e9bbe830e9ba7580e657e93
  | 7, 2 => 0x2a6230c029e0b7ed2992d30e293bf0c229118cb728f0bc2c28e7344628b48a2f28a985ec278b7ca5277030e426c7b76426bde4b626a0a84a26994b11267a268c265d765726360693260419142601cbfc259602d1256d331d254d36b0252081eb24cca5b624b2ba8124a7126b23daaaca23af8cc4231151c222ee679722296db421f97daf21af3d442174f911216ee2162119934a20c844d420ae55401f5c86281e40051e1e379ff91e2e27a11e21ba521e08fd5b1de2f30b1db1811b1d8e46ca1cf922f11cf746f51caf01861cadccc41c71e4881c6614f51c1b4f211bf5e1041be5404a1bbca6341b80cfc91b61e0a31b37b0251b1668801ad7126d1a8af6b4
  | 7, 3 => 0x36a54b32369f19953652973f36269e4a362166ce3615600935d2ac5935c8ed5935bce913352a871634f5a8ff34edf945347febe23435bb9833f4f10c338cd1a733754981331ca41b32d8423c32ca9fd232c06a0632c021e83293c93d32869453327dfa05323e3076323c2d9e32399eb131ddb2e431da967a31d426d3318250eb30ea050630e893b3306f2de5300dcf042ffdb8462fbed9f72fa77c282f996bda2f60310a2f5384f62f3605002ee22eff2ea2529b2e7a9d432e30869a2e1b004c2dfeff862df7d7e62dd03e132dcef4e22d0d35552d054bb12cce47af2c9af34c2c8d2da12c76e7bc2c3c23272bb254ba2b895bc02b6264c42b2ee6b12ab88a29
  | 7, 4 => 0x470492d146a7880d4663f4dc45a8854c459acc52455f45b645553f8844c5664a431c03ea428bfec14286ca78425cbab841cdbb29416478b3412b806d40b90f6640b0f8cf406732c94062af31405f465d3fd7371e3fabc81d3f66c3a93f61959f3f4384b93ecf1afe3ec509dd3e9e3d9f3e5784fc3e1573a43dbcd7213dab0aa53da1925e3d3953f53d306db33d1f488b3ce21ad63cb5178d3c766e513c1464d73bce382f3b8dcaae3b56b80b3b30234f3af7f12a3adec9f33a6dfa2b3a6750383a14a5ed3a12801f39f0b0df399419c339886664390a1faa390150a338b4604b381e1c9037ccf38237adc7d63798d139377e35a037754f5e36c2c61036bd1918
  | 7, 5 => 0x55e5f96d55cf124055ae46e155a24069556ef3b35569db405511d2055497707f547a4150542b245f53d69f4a53b74a9a52e892b352e70f8f52dfba0a5171bdfd50a895735052a9ec50216f3b4f9b58fd4f56601e4f3155844f2366ae4e04f6154dd37e114dd2f6ac4dcfdff64dab52544d9dd3c94d5727714d4045134cbfb1264cafc42b4c9b77ea4c83a5fa4c524e014c44d5cc4c132a2a4c0a31dc4b9847dc4b8645984b4d97c54b3c5c0f4afd6da54ad8304c4ab3b23d4a8bac234a80849f49dd75b7496c782f495d7fa14958754d494dc8ea4949d3de491384b748eba98648a074f0485aadf048471d1647d3edab47c2e0ae47b23817477a0f9a47227eea
  | 7, 6 => 0x6550fef964e7d4c5643c4cfc63c5e81263686534630aa4426200f11861b945d7614d25566135c44a610e0eaf6107235260c7496560b4ef9f60633bfc602730d05f9f22a55f57bf115f0410315e7eeda35e2af37d5e240f755d448e255c6f06355c5f2fc45c5e68305c27e4395bf1ebf55beaa7ec5be1c1aa5bd7019d5bc1c96e5bbb63e35b7aa5f55b2f385c5b2a95085af9d14a5a7aa1765a50481d5a3f1ea55a25d2055991bd9f598bd1275843081a581dde97580d951057d5f08357ba3e1f57896fd057836091577cac465744d1d657070c4f56cf2e8f56b5173b56b3e7e056a610fd566cd1dc56522feb564a2530563011c7560077d45600458e55eca327
  | 7, 7 => 0x75b65fd3756f97c57567283f75490a0e74ffc07c74d94f20737288607318b35072fb49e772cc7d5d729fed6872395a8871d4fb067199e6aa70e818fb70b1481870abd6ca708d871c706e71056f41c2ea6ed9ebf36e93a4626e295eb96e13b0096d3548756cfe579d6cf2899a6cec92016ce793366cc13a4b6b91a0936b71051d6b47c2456b34f9f16af397156aeb39ee6ace234b6a93f15c6a28a5d769cc241969be48e169b666e96937a9b76931d89668c8a28a68c8312968825ff86810f87c67ba188f67a33ad967828600675cdf6967501ccf67429e446706b16a66c92d0466b227d966ae447a668c1d896688032765f834e665a37ef765a24d6f6599a71c
  | 7, 8 => 0x858b4554857885dc85325e8684dd550f84a63bd98494ef128494356b847892e48472edc6843e0b28842f58ea842ce84783d4d8e6834dc402832e30be832734518303c5de82f8317e82af60f18266625e82649a2081a802b08142ead880b06233809ab3838056f2547fa386e27f7740317f6643967ebd748f7e0913087ddc08ac7dd0fff87d86201f7d6c15fc7d4e079d7d2177ed7d0d2faf7ca4138f7c7d772b7c4de4f57c0fb8a47bf5e21c7bca8e4f7b2246947b205a2c7ae2c92f7a6cb7da7a2dbd72798b3f5378c3b6787843119677fcaf7477e914aa77a55e40775359f776f61fc276f2570576c258d676bc47ef767f722f7655c9c1763e52c0761b0032
  | 7, 9 => 0x96c5f825965f42d896416d5295ff349395a90c13957ad50395588faa9503056194b7e2a994b35c5a9441725a937bc7e493455bfa9334d6a192cbdb9a92c9a7e99248a43491d10b0191c827d091bbdcff9181ceca91748ace915194519151415f913be5a19117501e9113a2ba90faa97290e33b3890c20f4b90864efd90243caa902102018f7661298f212ce38f0d1f5a8edc8e0a8ec5d16a8ec594d28e8f31768e51afca8e1bccad8de12f728da333cb8d32f1478d31ab898d30e9e78c02c9bf8b33a4318972a06888100a5d87ef607b875bae1686fba0df86f5959186cc72ee8687d549868151188676cf718645f255861c2e0f860495ee85ad787d85ab29b3
  | 7, 10 => 0xa44f2b4aa3f43a8ba37e9414a3248fb8a30438a1a2d128c4a23c6f93a209c314a1d88848a1bba7cca1b19ad6a1774b44a14e09a6a13bc272a0ba5741a0b09e5ea0a291f7a07aa61aa03607f49ffe549f9fe3b1b99fdbda659f73db939f4f3b7b9f25729f9ef5815a9ed902429ea443139e522e459e4b06549e1e2fe69e18a1319d39eba59d12b76f9cf785229cbc98229c89ed749c8253ef9c663a479c5450049c542b6c9b7673659aff38ec9a9a9c9d9a552cae9a3f7dfe9a383f6a9a3551279a29480f99eba47299d39a8b998e19b7996a544a993a63059907b8ee98dce24798d5e95c98d142879886f9ef981c1dba97e1972496d51fb796cecf1f96cabf27
  | 7, 11 => 0xb25f9167b2050e1db1dcdac7b1d6f7a8b10d29f4b0bdb0bbb0b64245b03607c1b02d784ab0040d53afc067caafbc58b3af95b2a8af7d8e39af56dd70af2f93d3af1c85d1af1bc730aeb1f0d4aeb15ffcae470306ae34a141adbefb81ad97e07eacfe606dacadb6c1ac65e7a8ac5bd2c7ac523555ac2a84c5ac1fcc24ac1622fbac124d99abcaee65abb50135ab064891aafa63baaadd1ef4aabb13fbaa9420a4aa8805b3aa7de29baa5056b2a9e4f828a9beef19a93de178a8e9570ca8d35f4ba84ea237a7dcc229a6d67604a6971700a664adcfa6572f44a641fffca638dc61a62bfb76a5f12649a5ecd2b1a5d5df7ba5b70c88a596f8baa54b9c4ea4d3afe8
  | 7, 12 => 0xc12ccdb4c0c99b53c0a1650bc07bc497c05b6139bfee87bcbfc356fabfb5d86fbf9f4a40bf6b8354bf5f408abeb67797bdd6c696bda6d551bd816734bd482c64bd3034d4bc62989dbc2fee86bc21c0afbbc864ccbbc5da1cbbc40b66bbb0548ebb9d753fbb3b416bbade83e6babbfff4ba307dcfba1a5619b9d1c433b966b376b94cd0e8b93a8390b9113bbdb9012b50b8d73c9cb8c18decb89c9b0fb89a4bd5b876b4d8b8648361b8160f6db7c8b347b7ae08a2b7774a5cb6a0808bb690892eb678c9cab5f12616b5a174f8b57cd63cb57b861fb5582c3eb5386053b4f05d68b4e61b95b3dd09e5b2e60a1cb2df2d80b2de4f3db2d23b4ab2c8fd75b2754e97
  | 7, 13 => 0xce229952cdb1a3c1cd8b460ccd679067cd333cd1cd2dcdf1ccf1fc32ccb0237dcc88d239cc493475cc478247cc3dd6abcbd7cb9acb82671bcb214f4fcb03894ccaef4076cad1201bcac3a190caaacbaacaa40be0ca9d12e7ca2b00b9c994b0ecc97b1a82c91f10f5c8fba7ebc8c84686c8c6c54dc8c49cb4c825cba5c801dedfc7b6eae3c780eba3c7148d88c712a89fc6db6c58c6ca3cd4c639282cc61e73d1c5f95e5cc5f4c71fc5baed76c56fb8e0c56630fac537b917c53386e3c53154c8c526a1a9c4a27a40c48290e4c463f80ac4484cb1c42598aac4198dc8c3877ec6c285137dc244f79fc21db6f2c1dcdf04c1af5cdcc19019f2c17a63ddc13b6b54
  | 7, 14 => 0xdc8ee90edc7605b3dc61a627dc4734e7dc198727dbef145fdbc2816ddb8828b0db3e4505db2d4183db2135bedad63e3ada87eeb8da208f12d9c529f5d9aee5d4d98bbf86d9804336d969bdaed9371d77d9245769d8ca2c7fd8c02ba6d8b3a6c1d87068ccd7547389d74b9fccd72631afd6ecf6dfd633f60ad6076318d58069dad52c3a82d4f3ebffd4a27a0dd44bf036d42cda16d3f0c7d1d39c51fed382c7acd33c15ccd2c617f7d271b2e9d240b5b8d238ff48d202a09cd18c78bdd181a991d16d7dc2d16ba524d140a754d11d97c3d10ec562d0d19668d0743ad3d06336b0d0590796d02833bad008803ecf8fac33cf38cdaacefcf6b9ce30afc8ce2ffaeb
  | 7, 15 => 0xeac536a7ea86bbddea7cf01eea5ac554ea31e3a4e9d2a346e9a35f3de99c96b3e96612c8e9615dc4e9000c28e8b96856e89776d5e84f7ceae839ce3ae83190e8e7f9ecdfe7f3f112e74ea068e6c04563e668c321e63a8c42e62fd004e5eb0704e5d3c32de592816be519b546e4cb9d88e49d734ee441dd62e411372be3e840e8e3e02e5be3d9d697e3b596d1e36fac04e31ab5a9e316bd54e21090ece1ed1569e17911d7e14ef3e7e13de105e123dac1e10476d7e0cf0ae9e08e32fbe062fcdbe02ea024e01c9ac7dfc005fcdf358e02df0f2d53df0df2f6de50faa1de096a95dd749ccbdd5f9754dd455094dd2d80fcdd1950dedd076f96dd008727dce627f1
  | 7, 16 => 0xf766e720f7481018f7454094f71cb87af6be407ff6be1b59f6a6a6fdf6560fcef5c5df46f5a8419df55daa45f5466ae0f50b5f9ef4d3bca8f4c76597f494a606f47418e3f3ff4328f3a53ff6f38b7a51f3667e36f3643e79f3250db1f2f19ae5f2f00546f2cf0fadf2c921e4f2c866d9f2b2b829f286f8d1f264f621f131e957f0eb88a8f0b3f493f0a88649efb97255ef660c43ef57b508ef189e53eeaa9cb3ee5db8d9ee5c41c7ee4b3756ee0f2c2aedbdd211ed970bf3ed7f06a7ed721131ed4a3ecaed279227ecb0f16cec8630b2ec581153ec48cf8fec22759aec1a5c24ec1a55b1ec0c0acfebe9a055ebcdba36eba62559eb7388ebeb477ce2eaf33fca
  | 7, 17 => 0xffd52eb8ffd147e4ffb18372ff6babe3ff49b02fff002d24fed01455feb05e48fe9349c5fe3e28e3fe170010fdf39789fde618fefdc0814afd9c6aa0fd8d0b63fd450104fd29e40ffd0886c5fcd36892fc792c06fc6db308fc67ec09fc5978d2fc305541fb9fd784fb1d43cffacdb0a8faa06856fa82cad5fa73d564f98b3b6cf9450ecff92f15eef90d2aacf906bdb1f8b68fc1f8b10098f860be5ef84907b6f7c4f1aef7aedcd5f7ae3510f78595cbf76ec441
  | 8, 0 => 0x16fa6d0e15ecdf7b1526407d14e4c638143b447a13f1825713e03d4013d5d67113b9b29913b0aa6913a622901398ef50137f559c13741cbf136e7e0312afea6011a74fbc1134d98b10cf47f70fd78a7a0fc3b1df0f5b4b4d0f3808bd0f0eb80d0dcb36fc0dc84fe20dadfa5a0d3268a60ce9471e0c773f860c61d3620c3965cf0bfe0a830b0609310adca4e30ab35a530a944c7d0a7c280e0a7b81a90a7084620a6e173a0a39349c0a332f5109b19a35092d7b5908f35af2084ce464082f42f207c4f17b074f5184069910f80611f02b04e2615e04c0635403c5ab720335e21d02c61e3b029f3d030207384501dbcf08012c952501203cb500ddf2a30028e6e6
  | 8, 1 => 0x2e8161812e5ad0f42e4d59812de250752dc2dfc42d9c2f0a2d964cd22d85324f2d616a342d5db3a82c54b4db2c1b908a2b6276682b61d0852b1fd4852adb030f2a709c152a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2292cd5a028d33cda28c93b4a27b71d742770017726c7b7642617efd52603f20d25c7729b254a64ef24582c84242898c82406283b23d66c0123511c7e224ab559213adaef20e98c7920e76f1520d53b2f2073dbac1f6c42e51f1de2f31e6c691a1e1f0c7f1cf51ab41cca14431c4f9d401c429a3b1bfa5e071b7a5e6c1b1668801afe2ed51a69146e1a3c9bce19cec22119adf713191da051182316f117beeb92179e9253
  | 8, 2 => 0x46a7880d467d24f3465f8381460f732745f2116545d30e8d451c491b44a1f9124464ac9d431145a4426ce24241bedf3841a5e610416b83fa412b806d4129e34b4123d2d4404f1c0b404bf1993f22939f3ee651823e70b6583e26646d3db6d5af3d79f0be3d64d1663d4090303ceb48163c5a87423bef7fd43b772aa23b26574a3ab90383394fb8b438e1339038b59803379bce513758d8c136b8da2f36703f8936650291360b263135d682b2351f28e73517af4534f2412834ee810e346eef693415ef49340a2dc333fa8a6f3380ffa7333debc032f7a62632ebe77732624d2e321af59831f62cad31a9088330f8a76830ef0df930e2f8b82ee480802ecb0af8
  | 8, 3 => 0x5e46c38d5df314645d220a4f5cf92bd15cd9d4965c99a7b05c5e68305c13339a5c09abb45c0969285bd7019d5b642e405b104e755b03cc9f5abc8ed05a718fc25a3189ca59e10fc758afec955843cc14583fe4dd5709eed656cab3625682191155802c5955432b30551bf51d54e7127f5497707f53f2a6e153af9a6d53a138d552f4ce4052c743405288adbf5214412e520cb61851e8ca485146eedb50d3f8894fd860234f3dc68f4ee79c974ea4dd984d4d1ae64c976bcf4c197ce34beff0934b8bd0864ad6c4c94a80849f4982a83a4979bcf248c49ed0487a726248729a8748262bfc47b97a1f47aa8650479eb2bf479b573f4747e7a84729fcca4719203d
  | 8, 4 => 0x723112c2712eded37124643070c409cc709f29e06ff842d26fe72bac6f18262b6ecbe70b6e6019a66def1a866ddf9bf86dc9ac696db13d6a6d9071996caaddd26ca5b7746c9dac1a6c7230226c6fb5386c53776b6c3fb0cc6c2af9786be59fe46ba28d866b6945db6aef6af06ad2bbe86aad1ab56a64da186a49ed7c69df90866990f250698745fb6905f1de6810f87c66a83bea668492776633c4bb65ac0cb865a07173650d018564ea79b1648b31c7640b0b2163e72fb7632cf89862e4a82462e1516561da8d7c61c4ca09619d587e616e6cfb61437d3a612176f4611f4c9560de9ed75ffebdc45faa0f485f9f22a55f42f66a5f0070025ec4e5225e76f40d
  | 8, 5 => 0x85ac8cf984c7ef068494356b848e733984833e2e847427a6845f52cd83cb0ce1838f1173834f78638335bccb8319792382d244e082bdd06b8166b81280f8674380bf2f2980761e008065600a805cdfa17fe33ba27fd0a08c7fc58d287f07cb617eb1fcf27e439ce07e29734e7cd1c3137cc8d37b7cc55b347c5139427c35fc257ba151157b6994847b34b1e67b0689127b0410d47ae5581c7a915ed17a7d51517a4f05177a32246e79eed83c79925e63796de2c778bbf1df789c2ad678684b4e781bbe887761408c7703944876f5200b75ae762f75799391756a51b37546e97a7433b9e77432ac4a73d8428573d6544573c806ee739aba4d72f0848b7265fc27
  | 8, 6 => 0x9d5b548d9d4346a79cc887c49c702a6a9c5450049ac5a49b9a24df759a1ae87b99eba47299e605dd9980045f99563c299953801d98a02c339856c76d973ed5bb971576b3969dce7696207c389579d74f95244d069510fdda9462b9ff943c37c09430861d925f47ca92586433924c0e4492271bc39117501e90f3b9b090bdf7528fd5b8278f7e85b78f532f108f0d1f5a8f0439188e51afca8d9263128d8d8c8c8d7d2b808d7050208d6196138cf5db518ca08ee28bfe1f158bf9ac1f8bf8ef468bd5dd3d8af104c38abc432d8a31c07589c8886b896c9c9e891d8b73890870db879cb8be878f7c00873e4523873abcfc86b0ee8f869920c3863e8dca860986fd
  | 8, 7 => 0xb4005fd8b3a73663b38388a0b3098fafb30751c1b2eae545b2b08fa7b288bb04b1c7f7b8b1835a13b12b8a76b0def860b0ba412eafb0ccd5af3dcd76af18598aaedf1bd4ae42d19aade478c5ad8f2f48ac4113c9ac0707d9ac040c56aba72f48ab658904ab623f55ab5143c1aaab0016aa8f5ebaaa57ed2ba9dcb0daa9167427a90a9eb1a87d0737a854886da850758ba8249728a7b6a8d1a7b45779a7451c10a7325707a6c36e48a641cd3da6132c8fa5b90342a4bc5e18a443ceb6a3d3bf86a3bc95ada2856c09a1f93924a1b7ccb9a0996627a0580e3a9fdffdca9f9d36f59f796eda9f7083209e937c8b9e57715f9e2ebeaa9ddc40279d7dd3be9d74f308
  | 8, 8 => 0xce077de0cdfdc547cd75390eccf611f9cc498e70cb9ed109cb56f0a8cb4cccc0cb10881bcb0bf4d2cacc134fcaada87dca6f605dca247a61c9eba3e0c9a9074bc963e4c0c95ae30ec93813c2c88e04d1c8056c20c78ef939c749d4ecc6ff1725c665ab70c6160ec4c5b466f5c5abd254c4fea445c4c3a943c473b8cdc3a8c66bc35c2706c31a71ffc25b793ec24a4dcbc2054b3fc1d0a481c1c961a3c1c7c6d9c1a17268c1905420c1162fb5c05ae385be9151c1be33af47bceb6dddbca839f7bca76cc7bbe65413ba7e2584b9b6b765b94a71c2b917cd8fb8a6039ab89cf869b7f3667ab7304f88b6e81122b6d8d75bb6c6f64cb6b9fdb8b54ee1f2b5416367
  | 8, 9 => 0xe6b6c017e65117a9e646e807e642a797e60659a2e548998ee5439b84e4fa4eb6e4f1973be4491768e42de242e3e7eb29e231d891e1daa23be19a597ce145aa89e052c65fdffc3c88df995cf2df7e4a35deea97d0de2301cddd2676c2dd076f96dc73032bdc400327dba8f6f6db9cc1d4db1011a3da67937eda3e4308d9d02d79d92f797bd76b586dd7575791d744e4e4d70629ebd6d9413cd64c5e49d5a17579d56e1b5dd56a2110d544fd3ed4faffb6d4f48d21d4950c5cd46d5c29d3dcceafd3770f2dd2ef3c3dd2e7ae7fd271b2e9d1bae1c4d170931fd134612bd1300d07d0a58c92d08ef8b3cfa4cb5dcf3c511ccf1e1ca8cee4c0d7ce514290ce21b05a
  | 8, 10 => 0xfe2600bafe02d276fdf39789fde618fefdcbb131fd6648a9fcfd74c7fc959272fc519ce6fc481500fc1715cdfbd7cab9fbb7c077fba678c4fb7f6cb6fb443382faea3f8cfa3b72c5f886cad6f8213c27f7c4f1aef76ac41ff6775773f5fca222f5a78aebf589f083f52ca743f4e5aef1f43ab31cf3f7ad9df2d80fa1f2d2750bf2becd6af28e22a6f2721ab8f1714c2bf0fd7c3cf0fa02bdf0f93e04f0ca0198f0c94cbff09d6ea6f09436ceef8f5aa1ef602a22ef56e089ef463ff4eee682d4ee5db8d9ee43f5cfedd61869ed4cb68cec49cb77ec02065cea5ac554e9c11186e815afe5e81538b7e7b46f4be7ab06f8e7a23e5ee7919837e7484ecae6c9add1
  | 8, 11 => 0xffa59132ff6babe3feb4916a
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56992b6f75c4f4d0e586cdc5d4d8b8bdc475dbbe83f2081f13dd5d1c130be63352efa422725b09a14227957f71b37b02519d9378513753dcd120d0f3e0ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000aaaa0000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccccccccccccccccc00000000ffffffff5555ffffffffffffffff0000ffff00000000000000000000
  | 0, 1 => 0x33333333333333333333333333333333ffff000000000000aaaa000000000000ffffffffffff00000000000000000000ffff0000ffff0000ffff0000ffff0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffff00000000aaaaaaaa00000000ffffffffffffffff0000000000000000
  | 0, 2 => 0xfcfcfcfc00000000fcfcfcfc00000000aaaaaaaa00000000aaaaaaaa0000000000000000ffffffffffffffffffffffff0000ffff0000ffff5555ffffffffffffcccccccccccccccc8888000088880000f0f0f0f0f0f0f0f0a0a00000a0a00000cccccccccccccccc0000000000000000ffffffff00000000aaaa000000000000
  | 0, 3 => 0xf0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fffc00000ffc00000ffc00000ffc00000aaaa0000aaaa0000aaaa0000aaaa0000ffffffff00000000ffffffff00000000ffff0000ffff0000aaaa0000aaaa00000000ffff0000fffffffffffffffffffff0f0f0f0f0f0f0f0a0a0a0a000000000cccccccccccccccc8888888800000000
  | 0, 4 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cccccccccccccccccccccccc00000000f0f0f0f0f0f00000f0f0a0a0f0f0000033333333333333332222222222222222f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a00000ffff0000ffff5555ffff5555ffffffff0000ffff0000ffff000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 5 => 0xffffffff0000ffffffffffff0000000000000000ffffffffffffffffffff000000000000ffff000000000000cccccccccccccccccccccccc88888888ffffffff00000000aaaaffff000000000000ffff0000ffff0000ffff0000ffffff00ff00ff00ff00ff55ff55ff55ff5503030303030303030303030303030303
  | 0, 6 => 0xcccccccccccccccccccc8888cccc8888ffffffff00000000aaaa88880000000000000000ffffffff00000000aaaaaaaaffffffffffff0000aaaaaaaaaaaa0000cccccccccccccccc8888888888888888ffffffff00000000ffff000000000000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffffffffffffffaaaa0000aaaa0000
  | 0, 7 => 0xffffffffffffffffaaaa000000000000f0f0f0f0f0f0f0f0f0f00000f0f00000cccccccccccc0000cccc8888cccc0000ffffffffffffffffaaaaaaaa00000000ccccccccccccccccffffffffffffffff33333333333333330000000000000000f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f0aaaaaaaaa0a0a0a0
  | 0, 8 => 0xcccc0000cccc0000cccc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaa00000000ffff0000ffff0000aaaa000088880000cccccccccccc0000cccccccccccc000000000000ffffffff00000000ffffffffcccccccccccccccccccc0000cccc0000f0f00000f0f00000f0f00000f0f00000fffff0f0fffff0f0aaaaa0a0aaaaa0a0
  | 0, 9 => 0xffffffff00000000ffffaaaa00000000fff0fff0ff00ff00fff0fff0ff00ff0000000000ffffffff55555555ffffffffa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffff0000ffff0000eeee0000eeee0000ffffffffffffffffccccccccccccccccfffffffff0f0f0f0fffffffff0f0f0f0ffffccccffffccccffffccccffffcccc
  | 0, 10 => 0xccccccccccccccccc8c8c8c8c8c8c8c8aaaaaaaa88888888aaaaaaaa88888888ffff0000ffff00000000ffff0000ffff33333333333333337777777777777777f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc000000003333333333333333aaaaaaaaaaaaaaaa
  | 0, 11 => 0xffff0000ffff0000ffff0000aaaa0000ffffffffccccccccaaaaaaaa88888888fff0fff0ff00ff00aaa0aaa0aa00aa00fcfcfcfcccccccccfcfcfcfcccccccccfffff0f0fffff0f0fafaf0f0fafaf0f0f0f00000f0f00000a0a00000a0a00000ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffff0000ffffffffaaaa0000
  | 0, 12 => 0xffff0000ffff0000aaaa0000aaaaf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f000000000000000055555555ffffffffffffffff00000000eeeeeeee00000000ffffffff00000000fafafafa00000000555555555555555555555555555555553333333333333333ffffffffffffffff
  | 0, 13 => 0xffffffffffff0000ffffffffffff0000ffffccccffffcccceeeecccceeeecccccccc0000cccc0000888800008888000000000000ffffffffffffffff00000000ff00ffffff00ffffff55ffffff55ffffcccccccccccc0000cccccccc88880000fcfcfcfcccccccccececececccccccccf0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 14 => 0xccccccccc0c0c0c0c8c8c8c8c0c0c0c0ffffffffaaaaaaaaaaaaaaaaaaaaaaaaccccccccccccccccddddddddddddddddfffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaa55555555aaaaaaaa55555555ffff0000ffff0000aaaa0000ffff0000
  | 0, 15 => 0xffffaaaaffffaaaa0000000000000000aaaa0000aaaa0000aaaa000000000000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0cccc3333cccc3333cccc3333cccc3333f0f0f0f0f0f00000f0f0f0f0f0f00000ffff0000ffff0000fafa0000fafa0000ffffffffffffffffaaaaaaaaaaaaaaaa0000ffffffff00000000ffffffff0000
  | 1, 0 => 0xffffffffffffffffffffffff00000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555ffffffffcccccccceeeeeeeecccccccccccccccc000000008888888800000000fffff0f0fffff0f0fffff0f0fffff0f0ffffffffffffaaaaaaaaaaaaaaaaaaaa
  | 1, 1 => 0xffffffffaaaa0000aaaa0000aaaa0000cccccccccccc00000000000000000000ff00ffffff00ffffff00ffffff00ffffaaaa000000000000aaaa000000000000fffffffff0f0f0f0fafafafaf0f0f0f0f0f0f0f000000000a0a0a0a000000000fff0fff0ff00ff00ffa0ffa0ff00ff00ffff0000ffff0000aaaa0000a0a00000
  | 1, 2 => 0x5555ffff5555ffffccccccccc0c0c0c0ccccccccc0c0c0c0ffffffffffff0000ffffaaaaffff0000fefefefe00000000aaaaaaaa00000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0cccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 1, 3 => 0xffffffff00000000aaaaa0a000000000aaaaaaaa00000000aaaa000000000000999999999999999999999999999999990000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffff000000000000ffffffffffffffffffffaaaaaaaaaaaaaaaa00000000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 1, 4 => 0xffffccccffffccccaaaa8888aaaa8888f0f0f0f0f0f00000f0f0f0f0a0a00000f0f0f0f0c0c0c0c0e0e0e0e0c0c0c0c0ffffffff00000000ffffffff55555555f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffaaaaffff0000aaaaaaaa00000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0cccccccc33333333cccccccc33333333
  | 1, 5 => 0xffff0000ffff0000ffff5555ffff5555ffffffffaaaaaaaa0000000000000000003f003f003f003f003f003f003f003f0000ffff0000ffffffff0000ffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffffff0000000000000000ffffffffffffffffffffffffffff0000ffff0000
  | 1, 6 => 0xffffffff00000000ffffffff0000ffffaaaaffffaaaaffffaaaaffffaaaafffffffffafafffffafaaaaaaaaaaaaaaaaa55550000ffff000055550000ffff000000000000000000005555555555555555aaaaffff00000000aaaaffff00000000cccccccccccccccc5555555555555555aaaa5555aaaa5555aaaa5555aaaa5555
  | 1, 7 => 0x33333333333300003333333333330000fffff0f0ffff0000fffff0f0ffff0000ffffffffffffffffaaaaaaaaaaaa0000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888aaaaaaaaafafafafaaaaaaaaafafafafeeeeeeeeccccccccaaaaaaaa000000005555ffff5555ffff5555ffff5555ffff
  | 1, 8 => 0xffffffff00000000cccccccc00000000ffffffffffffffff000000000000ffffaaaaaaaaffffffffaaaaaaaaffffffffeeeecccceeeeccccaaaa0000aaaa0000ccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000ccccccccccccccccffffffffcccccccc8888888888888888aaaaaaaaaaaaaaaa
  | 1, 9 => 0xeeee0000eeee0000aaaa0000aaaa0000fefefefe00000000fefefefe00000000ff00ffffff00ffffff00ff00ff00ff00ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f0000000055555555ffffffff55555555fffffffffafafafafafafafafafafafafafafafa
  | 1, 10 => 0xfcfcfcfccccccccc0000000000000000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaafffffffffffff0f00000000000000000ffffaaaaffffaaaaffffaaaaffffaaaafafafafaf0f0f0f0aaaaaaaa00000000ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 1, 11 => 0xf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffffffffffffffffeeeeeeeeeeeeeeeea0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a005050505050505050505050505050505aaaa8888aaaa8888aaaa8888aaaa8888f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0
  | 1, 12 => 0x55555555505050505555555550505050aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a00f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff55550000000000005555000000000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffffffffaaaaffffaaaa55554444555544445555444455554444
  | 1, 13 => 0xffffffff000000000000000011111111111111115555555555555555ffffffffffffffff5555555555555555ccccccccccccccccffffccccffffccccffffffff00000000ffffffffffffffff33333333333333333030303030303030ff00ffccff00ffccff00ffccff00ffcc11111111111111111111111111111111
  | 1, 14 => 0xccccccccccccccccfcfcfcfcfcfcfcfcff00ff00ff00ff00fff0fff0fff0fff0ffffffffeeeeeeeeaaaaaaaaaaaaaaaaaaaaffffffffffffaaaafffffffffffffcfcfcfcfcfcfcfc000000000000000000005555000055550000555500005555fafa0000fafa0000aaaa0000aaaa0000fffffffffafafafaaaaaaaaaaaaaaaaa
  | 1, 15 => 0xeeeeeeee00000000aaaaaaaa00000000ff00ff00ff00ffffff00ff00ff00ffffffffffffffffffffffffffffaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaa0f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc0000000000005555000055555555555555555555ccccccccccccccccccccffffccccffff
  | 2, 0 => 0x555555555555555555555555ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafa00000000ffffffff00000000ffff0000
  | 2, 1 => 0xffffccccffff0000ffffccccffff000055555555000000005555555500000000ffff0000ffff0000ffff0000f0f0000055550000555500005555000055550000ffff0000aaaa0000aaaa0000aaaa000000003333000033330000333300003333fff00000ff000000fff00000ff000000fafaf0f0fafaf0f0aaaa0000aaaa0000
  | 2, 2 => 0xaaaa8888aaaa8888aaaa0000aaaa000000000000000000003333333333333333aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafaf
  | 2, 3 => 0xffffffffffffffffaaaaaaaaffffffffff00ff55ff00ff55ff00ff55ff00ff55f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3aaaaaaaa0000aaaaaaaaaaaa0000aaaaffff0000ffff0000ffffffffffffffffffffffffffffffffaaaaa0a0aaaaa0a0ff00ffaaff00ffaaff00ffaaff00ffaaeeeeeeeeeeeeeeee0000000000000000
  | 2, 4 => 0xf0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff00000000000000000aaaa0000aaaa0000ffffffffffffffff5555555500000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffffcccccccccccccccc00000000cccccccc
  | 2, 5 => 0xfafafafafafafafa0000000000000000ffffffffffff0000ffff0000ffff0000ffffffffffffaaaa00000000000000000000000000000000ffff0000ffff0000ffffffffffffffffaaaaaaaa88888888aaaa0000ffffffffaaaa0000ffffffff3333333333333333333300003333000055555555555500005555555555550000
  | 2, 6 => 0xaaaaffff0000ffffaaaaffff0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff05050505050505055555555555555555000000000f0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaff00ffffff00ff00ff00ffffff00ff000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c
  | 2, 7 => 0xaaaaffffaaaaffffaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000aaaaaaaaffff0000ffff0000555500005555000000000000000000005555555500000000cccccccccccccccceeeeeeeeeeeeeeee5555ffff000000005555ffff00000000ffffffffffffffffaaaaffffaaaaffff0000ffff0000ffff0000000000000000
  | 2, 8 => 0xffffffffffffffffaaaaaaaaa0a0a0a0cccccccccfcfcfcfcccccccccfcfcfcfffffffffffffffff5555000055550000aaaafafaaaaafafaaaaafafaaaaafafaaaaa0000ffff0000aaaa0000ffff0000ffffffff00000000fffff0f000000000000f000f00ff00ff000f000f00ff00ffaaaaaaaaffffaaaaaaaaaaaaffffaaaa
  | 2, 9 => 0xfafafafa00000000aaaaaaaa000000000000aaaa0000aaaa0000aaaa0000aaaa00000000555555550000000055555555aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeffff0000ffff0000cccc0000cccc0000aaaaaaaafafafafaaaaaaaaafafafafaffffffffffffffff00000000ffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaa
  | 2, 10 => 0xffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff33ff00ff33ff00ff33ff00ff33ff00ff00ff00ff00ff00ff00ffffffffffffffff00000000ffffcccc00000000ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000cccccccccccccccccccccfcfcfcfcfcfcfcf
  | 2, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffff5555555555555555555555550000000000000000000000005555000055550000ffffffff000000005555555500000000aaaa0000aaaaaaaaaaaa0000aaaaaaaaccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 2, 12 => 0x3333333333333333333333330000000000000000000000000f0f0f0f0f0f0f0faaaaaaaa88888888aaaaaaaa0000000055555555444444445555555544444444ccccccccccccffffccccccccccccffffffffffffffffffffaaaa8888aaaa8888aaa0aaa0aa00aa00aaa0aaa0aa00aa00fcfcfcfcccccccccf0f0f0f000000000
  | 2, 13 => 0xfffff0f0fffff0f00000000000000000000000003333333300000000333333330000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 2, 14 => 0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcfefefefefefefefeaaaaaaaaaaaaaaaaffffffffffffcccc0000000000000000dddddddddddddddd55555555555555550000ffff0000ffff0000ffff0000000003030303333333330303030333333333ffff0000ffff0000f0f00000f0f0000000000000000000000000ffff0000ffff
  | 2, 15 => 0x55555555555555555555000055550000ffffffff00000000f0f0f0f0000000000000000000000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaaaaaaaaaa33333333303030303333333330303030aaaa0000aaaa0000aaaaaaaaaaaaaaaaf0f0f0f0c0c0c0c0f0f0f0f0000000000000000000000000ffffffffffff0000
  | 3, 0 => 0xffffccccffffccccffff0000ffff0000fafafafaaaaaaaaafafafafaaaaaaaaafffffcfcfffffcfc0000000000000000ffffffffffffffff0000ffff0000ffffffffeeeeffffeeeeaaaaaaaaaaaaaaaa0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff
  | 3, 1 => 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeecccccccceeeeeeeeccccccccffffffffffffffffcccccccc00000000eeeecccceeeecccceeeecccceeeeccccfafaf0f0fafaf0f0fafaf0f0fafaf0f0eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee00000000
  | 3, 2 => 0xfcfc0000fcfc0000fcfc0000fcfc0000ffffffffffffffffc0c0c0c0c0c0c0c033333333000000003333333300000000ffffffffcccccccccccccccccccccccc0f0f0f0f000000000f0f0f0f0000000055555555555555550000000000000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fafafafaf0f0f0f0fafafafaf0f0f0f0
  | 3, 3 => 0xffffccccffffcccc0000000000000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff0000000044444444444444444444444444444444ffffccccccccccccffffcccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffccccffffcccccccccccccccccccc
  | 3, 4 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0fefefefefefefefefefefefefefefefe0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfffffffff0f0f0f0f0f0f0f0f0f0f0f0eeee0000eeee0000eeee0000eeee000033330000333300003333000033330000
  | 3, 5 => 0xffffffffaaaaaaaaffffffff00000000fafafafa00000000fafafafa00000000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000ffffaaaa00000000ffffaaaa00000000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa
  | 3, 6 => 0xffffcccc00000000ffffcccc00000000ffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000fafa0000fafa0000fafa0000fafa0000fffffffffafafafafffffffffafafafa0f0f00000f0f00000f0f00000f0f0000ffffffffffffffffcccc0000cccc0000
  | 3, 7 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c022222222222222222222222222222222ffffaaaaffff0000ffffaaaaffff0000fffff0f000000000fffff0f000000000ffff0000aaaa0000ffff0000aaaa0000fffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffccccffffffffaaaa0000ffffffffaaaa0000
  | 3, 8 => 0xfffffffffffffffffffff0f0fffff0f0ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffff0000000000000000000000000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0fcfcfcfcfcfcfcfcccccccccccccccccffffaaaaffffaaaaffff0000ffff0000fffffffff0f00000fffffffff0f00000
  | 3, 9 => 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffff0000f0f00000ffff0000f0f00000fffffffffffffffff0f0f0f000000000fffffffff0f0f0f00000000000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0ecececececececececececececececec
  | 3, 10 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffcccccccc0000000000000000ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffcccc0000ffffffffcccc00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0afffffffffcfcfcfcfffffffffcfcfcfc50505050505050505050505050505050
  | 3, 11 => 0xffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fafaaaaafafaaaaafafaaaaafafaaaaaffffffffc0c0c0c0ffffffffc0c0c0c0eeeeeeeeeeeeeeeeccccccccccccccccffffffffa0a0a0a0ffffffffa0a0a0a0
  | 3, 12 => 0x30303030303030303030303030303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x200c0e1802a8100607078154180b0b85810a150200c040750200c041402a810061000045408020801800a0401840260050200c040702a810041009001408030381422a04018401e0050200c040e06a830160a0482140802038180aa040180802005
  | 5, 0, 1 => 0x1c0f0283a0850200c0410002870160a0d821434040180820a040101c32055
  | 6, 0, 0 => 0x1703008020488d84204018801e0561681006021003583804018b0360860601004090302180803010ac540860e0a406020d82180803010240e0860e030162014021818040b89c2c0861081006261001581804128081208606010060912021838040108c440860a88408030108181804010243e086
  | 6, 0, 1 => 0xe010061b040e9818041c8087008606010063704821838040d8cc0c0860601006021b021808030106c6a0860e01006220782185a0401808680860e01006331102186404018801e00602008121b118218180418808120860200c0409150218380401808360d60d0700803010c180803010805e006
  | 6, 0, 2 => 0xe01036230404581804018087e0560200c121b19821838041f008360860e01014270d82181804018f4120860e01006020d82184204018082c0560601006021e01585c0c0200c120f61d8b838040186d85c0c0200c123360e0100602180018180401808200860e010060704045838040d83c0c086
  | 6, 0, 3 => 0xe010064b198218080301074200061707008030108981804019281211602008362321821892041c808360862401006470482184204018088c0560e01006022282185a0401910400d606010060904045808030101c860861901006020b0018180401908120860e010820220021808030486c1e086
  | 6, 0, 4 => 0xe010060210155808030d8cc860860200c0420038158180401808020860e0301617100218380401910360860e010061b2a0218380429808360860200c044d150218a40401944360860e03008032802189e0401808360861707008020d8198184e018081208606010044d030218380c0200898086
  | 6, 0, 5 => 0xe010060203815818040193410116300300803048218be0401808120860601006512f0218380c01808ba0861081006020e815808030101c1005606010b80304821838042d808b40860e01006590d8218b004018081c086060100657048218180429944ac0860200c360f2182185c0401808121b6
  | 6, 0, 6 => 0x200c04093382183804018080e0860e0303c0a1002185c04018083643606010060204835808020488c5408606010062c04821838043300836086060a406020482181804328084008606010060232015818040198c6608606010c4021182186404018083a0061681006023083585c1c0200c36116
  | 6, 0, 7 => 0x200c047021821808030483c540861d8b818040182580803048cc540863781006020702183804019b8da086168100620078358d80c0200c0420606010060215821818040483c0c086060100609040e98386b01808360860e010066a0d82181804048cc0c08606010066904821838043400836086
  | 6, 0, 8 => 0xe01006750d82183804010880c0860e010e8020d9cd86404010800c0060e01006300780181804018401e0860e01006260d82184204010800c056170701804019c9818040488c1011606010060203815818041f008120860a8300803010f1818040509c12086060100602048218180401808e2086
  | 6, 0, 9 => 0x6010a60204821808020486c0c08616810f60210035838043d008460860200c04091102181804018f0300561081006023c81585c0c02008120660200c04203c02181804019dc120860e010061b0782185a04018082c0d60e030160a308218420401808ec05606010063c07815808033180836086
  | 6, 0, 10 => 0x1901006421000185c0c0200c0410600010060203815418040196412086060100602049fd84204018800a1160e02c06020d82181804010f0320561081006023f015838043e808360860e010067c10021818040191012086170100602048a98180401824a80860218806020d8218640401808f2006
  | 6, 0, 11 => 0xe0110c021002190a0401808400860e03008030121185c0c0200c12116108100602048218180401a0d040860e010f6020d821838040d818101164081082020482185c1c0200c041b60200c041b0802181804018089a0860e0100622040458640401880001161681006024003580803010c020006
  | 6, 0, 12 => 0x6224060204821838040106c240860e01006024402185a04018083a0d60e0100602380218180433008120860200836062182181804299442c0860200c121b040458381e018083a0860200c96020482190e0401808360560200c04222182183804010c0240060e030160a0b021818040104024086
  | 6, 0, 13 => 0xe0103623198218180401898120860200c364304045838040181c1e0860200c0420080018640401809200060e01006024780186404018083608616810062006a3991a0301024540861681006024603581804458091408606010d002048218380401808280860200c04160381585c1c0602c14206
  | 6, 0, 14 => 0xe01126020d821838040101c32086168100420030358380401808200060e03008031024983804018c0260060601006100982181804018241e0861d87008030d82181804019d4120860e03008911002180803010401000606010e802049cd8388d01808360860e01006070c021838040d88c1e086
  | 6, 0, 15 => 0x1707008030101d9342d0200c042060e010041b0f82180803012300a0060200c04090da65838040106d30086108100602100158180401824300860e01006024b801838040186c26086020081206150218380401a58360860e030160a0e82192a04018081c0860601006024a021834320200c04206
  | 6, 1, 0 => 0x601006024f82186404018093c006190107c021000185a0401808f20d60e01006021102180803010f00e0560602c0602048218380c0200d3a086190100602100018080301081380560200c04204d8358180401024320860e01004300300181804010400c08606010fa0204821838040186c48086
  | 6, 1, 1 => 0x601006020800185a04018801a11606010f60204821818040180944056060101206040458380418808360861703008030102580803010f0540560e01006021f801818041ca59420861707008020d88d818040108c9a0860601006a0100218080301040540860e010041b0302181804010f00c056
  | 6, 1, 2 => 0xe01006420d8218380b05080540860601072960b02183804018c0001160601006100404585c1c0200c360f606010064d07821838040191d4e0860e0114c020d82185c1c0200c36336060100633268218180452808120865201006020d8218380c0200840a360200c122a0404583804018dc36086
  | 6, 1, 3 => 0xe03008031f845818040488c6608617030080301135800040180820005190100602558018384e01808360860200c041b218218087a01808120860e010064a0d8458380c05828f20861681006025503580803010c086006060100602102a5838040186c1011606010063c02845950040180812006
  | 6, 1, 4 => 0x19010060230801838040101c0c086060100696048218180b05080860860e030080339021838040180836ae6108100602308158180449808120860e030142056821838ac0200c042060e01006570d8218420434008400561d830080304821808030106c9a08606234060204821818040488c1e086
  | 6, 1, 5 => 0xc01c0200c360860e0300803588218180401025300860e010060258021838042e00c360860e1ac06021102195e040180812086
  | 7, 0, 0 => 0x710204018083608700070180410018103a7000711a030105854087000701804019103a0870007018040108130087000b83804018083a2a7000701804018c010117000701804298083a08700070080301080540d70003008030b03c10057001481804019443a08700070180b01808c2087000715e0401808400870007018043a0801e7370021c420401808400570007018040180964087
  | 7, 0, 1 => 0x3008030e83c86087000001804010240c0860012418041ca5840087000b8380c0200c04b87000b8380c021a004207000701804340088c087002dc1804018084008700268380c0200c0420700070182901808f2087002a0180401808120870007018040188048087000b8380c0200c04b67000701804018096a08700070180401058460870007018040180968087000701804012cc0c087
  | 7, 0, 2 => 0x700803010800e087000700820078185408700304380c0200c40087000700803100a8103a7000ec5c1c0601006c07000005a0401808400d6000ec5c1c0601040067000701804018817e087000717c04018083a087000701804018097a0870003008035e2ec86087000701804018b0f20870007150040180956007000701804018097408700070180401a40101170007018040180972087
  | 7, 0, 3 => 0xb8380c0200840237000300803010c0860870000008030102454086000b8388d01808402a70007018043d808c20870007008035b0a81011700070180401808f20d7000701804308181011700070180401b0c400870007018040180984087000701804019643a087001bc5a040180954087000700803012cc540870003008740180812087000300803012a8860870007008023c88c54087
  | 7, 0, 4 => 0x7018040180840c67000700803308a810117000710204208083a087000300803011e46a0870021c18043400840057000701804013140c087000ec380c0200c401170007008030106cc208700070180401b10101170003008030102566087000ec5c1c0200c402a700030080301024109970003008023c82446087000701804018982c087000700803011e4ce0870014818040b80c40087
  | 7, 0, 5 => 0x70180401808ec08700030080301240860870007008c801808360870021c180401808c20570007018043c83c0c0870007008021006c46087000701804019e4103a70007018040185866087002901804018096608700030085c01880860870007018043c8cc0c08700070080a13880540870007008030106c440870003008030131c2c0870007018043a0082c7370016038040180836087
  | 7, 0, 6 => 0x719a030108054087000b8380c0200c3a117000701804018801a117000300802308188608700070080366081960870007008030131454087000704204018083a0870000038040180860006000701804011580c0870007018040108194087000001804018082008600030080301024100570018018040188086087000b8380c0200c04c97000306404018095608700070083e0108054087
  | 7, 0, 7 => 0x29018040180840087000001804018087805600071a604010740c08700070180401809a40870007008033c83c54087000ec5c1c0601006797000b8380c0200c04a1700071a20401808400070007008033c8cc540870007018d00180840087000b8380c0200c4c20700070180401b3c101170001006025b0a886087000701804018988c0870003008ce01808400870003008030108012087
  | 7, 0, 8 => 0x3008033c824660870007018041f008f208700071500401808c2007000701804019181e087000550e0c0200c04207000b81804018082c057000100602308a8860870012408390108054087000b8380c0200c403370007008030115854087000ec380c0200daa0870007018040509cf208700070180401808f208700000380401808360860007008020b018540870007018040180840d47
  | 7, 0, 9 => 0xb81804018083a437001bc5a0401808400d700030080301080860d700000180401824101160007008031006c660870007008030106c107370021c180401898400570007018043d8801e08700070180401808c8087000300803208081208700070180401acc101170007018040188010d770003008033c8241e0870007018043c88c101170003008036b10c101170007018040185830087
  | 7, 0, 10 => 0x37c380c0237804207000701804340083a0870021c1804018801e0570003008036e808120870007018041f10840087000700803012ac1000700070180401371b60870012418041c808f208700070180b018082c08700070180401b681e087000701804220800c087000b83804010800c2a700070180401058320870007008d901081b0087001481804288800c0870007008031006c1e087
  | 7, 0, 11 => 0x700803220805408700070180401b141011700070180401809c6087000300803012cc8608700070085301080540870003008023c88c8608700030082007818860870003008031010c103a7001480803288805408700030640401808c20870007018041f080101170007018040180812087003881804018581e087000300817018082c087003841804018081208700070180401809c0087
  | 7, 0, 12 => 0xec5c0c0200c4043700070180401aedd0087000b8380c0580c0420700070180401809ce0870013c180401808f2087000b8380c02008f206700000380c05828400860007018040107446087000300803010251408700071020420809cc0870007008020e81810007000711a03010745408700070180401081ca08700390380c0200c04d570007018042c8800c0870003008032500812087
  | 7, 0, 13 => 0x7008032c8805408700030080a1388086087003ac5c0c0200c04167000701804013540c0870007018043d8082c0870003008033090c1011700070180401881d40870012418041c880101170007018040195810117000700803011e444087000715004018801e00700071d2030108054087000100620078a8860870007018040b0181011700070180401809540d700070188d018096c087
  | 7, 0, 14 => 0x70180401809e0087001bc3804018083608700070188d01808c20870007008030105836087000b8380401808f22a7000701804019e4a808700071a60401874101170003008030105810ef700030083e010808608700070180401bb81011700070180429808f20870007008023c86c0c087000701804013b40c087000300803010f02c05700148180401944f2087000b838ec0601006207
  | 7, 0, 15 => 0x21c1804018082c057000700803012e010007000b8380c0200c0446700070180401809ea087000701804018983a08700070180401809e8087000701804012ac0c0870007008030135454087000701804018080e087000300803010805e087000ec380c0200cc20870e03008030105810f3800070080301075e40870007008030b0a81011700070180401809e208700070180401910f2087
  | 7, 1, 0 => 0x70180401964f2087000306404018801e087000b8380c023dc0620700388180401808120870003008020b018860870007018043a0083a737000b8380c021ec0420700070180401808f27f7000b8380c7b00c042070003008033c83c86087000b8180401808f2097000700803013b454087000b8380c020800c117000701804013580c087000704204010800c0870003008033c8cc86087
  | 7, 1, 1 => 0x34c08030107486087000b838040188054117000700803013585408700070080a01808360870001006023c82436087000701804298801011700070180401809f20870007018041388050087000b8380401808401b7000700803012ac5408700070180401a58c2087000300803010809a08700070180401be040087000300803010241011700030080301158860870007018040187466087
  | 7, 1, 2 => 0xb8380c0200daa0f70003008030108200087000b9c40c0200c0416700071020420808f2087000715004018082c00700070180401bfc101170007018fe01808400870021c1804018088c0570001006020b0a8860870007018040106c46087003f43804018083608700070180401bf01e087000b8380c0200c04da7000701804018f01e08700070180401081f6087003e818040180840087
  | 7, 1, 3 => 0x701804012e00c0870007018040180920087000b8380c0200cf211700070420401808f20870007008030e8200011700070188d018801e0870041008030108206087000701804012d80c0870003008031c80812087000b81804010800c43700070180401c081e0870007008020e8185408700030090101808120870007018041ca584008700070180401808600870003008030102446087
  | 7, 1, 4 => 0x4180803010820a08700070180401b541011700070180401a59420870007008030106db8087001bc5a040191040087002041804018081208700030080322080860870007018040180966997000701804011e44699700070be040180840087000b80803010805443700070182901809660870003008530108086087000701804018f030087000b83804018083608700070180401a301e087
  | 7, 1, 5 => 0x70080323882140870007018040186c66087000700868010805408700070180b018083a087000711a021001854087000701909018084008700070180433008f20870007008033c86c101170007018040180a100870007018040180a0e08700070180401bb410117000701804018089a0870007102042088010117000306404018082c08700070080325808f2087000700803012d854087
  | 7, 1, 6 => 0x1006020e90c10007000721e04018083a08700070420401880101170003008032c88086087000701829018084008700070180401aac1011700070180401c381e087000721a040180840087000701804010f03208700070420401808fc08700070180401809880870007018040186c1e08700070180401c301e08700070180401909560870007018040180a16087000700803012e054087
  | 7, 1, 7 => 0x20408410108086087000701804019115408700070180434008f2087000701804018099e0870007018040180a20087000700803010c03a007000300803010742008700070180401808400d7000300803013548608700030080301024c2087000701804013240c087000b818320200c042070007008021008c540870003008030b10c10117000003804018080e086000b8180401808f2437
  | 7, 1, 8 => 0x701804012840c0870007018043d8083a087000701804019e41e99700070080301080ce08700070180401b981e0870007018040180a2a0870007228040180840087000701804130800c0870001006023c86c86087000701804019e4669970007008038988054087000300803013b486087000701804014480c08700070188d018082c0870007018040e818101170044418040180840057
  | 7, 1, 9 => 0x7008030e8a8101170003008020b018100570008408030108086087000711a03011e454087000701804100cc0c08700070180401808680870007008030106c3a087000300803012ac86087000b8380c0200cc20f70007008030132454087000300803010806a087000b8380c0200c04fc7000ec380c0200c2c0870003008c801808120870003008021002446087000b8380c0200c043c7
  | 7, 1, 10 => 0x180401808120860007008740108054737000b8380c4680c0420700070180401a582c0870021c1804018083a05700070180401ad8101170007008030128454087000700803130805408700070180401c5c1011700070180401809660870007008030106c1c0870000038040106c46086000b818040188086117000300803013588608700070180401880103a7000701804018822c117
  | 7, 1, 11 => 0x30080301024107370007090040191cc2087000300803011d82c0870007008030106c0c087000701804019d81e087000701804010742408700070180401808f31870021c380401808360870007008030111c360870001006020b0a8100570003008020e8188608700070180401908c2087000b8380c0200c048c7000700803100cc5408700070180401ae0101170007018043408010117
  | 7, 1, 12 => 0x70080301470540870007018040102446087000b8380c0200d2c207000715004018083a007000b8380c0200c041b7000b8380c0200c050c70046c3804018083a0870001006020e8a886087000300803100241e0870007018040180a340870007018041008c101170007232030108054087002a064040180840007000711a03100a810117000300803100246608700070180401898f2087
  | 7, 1, 13 => 0x70191e0180840087000300868010808608700070180401928c2117000300803010580a0070000038040186c1e086000700803010580e0870007008030106d7608700030080331808f20870000038040186c66086000701804019d4f20870007018048e80840087000300803012d8860870007018cd0180840087000b8380c0200c050e70007018043a008f2737000701804018098a087
  | 7, 1, 14 => 0xb8380c0200c04e67000b8380c0200c0525700070180401809dc0870007018040180a4808700031a20401808400570007018040180a46087001bc5a0401808c208700070184e01808c208700070180401b24101170003008030148886087000300803010824205700070180401910400d70003008031010e400870003008030147c860870007018040b89c40087000300803012e086087
  | 7, 1, 15 => 0x13c180401808400870007018040182466087000701804011180c0870007008035e008360870007018040180a500870003008030b0200a117000b9821c0601006207000700841010824e0870007018043a080e6117000724c0301080540870007016030108054087000306404018083a0870007008023c818540870003008021008c8608700070180401a8410117002340602100a886087
  | 7, 2, 0 => 0x705a040180836087000300803014a8860870007018043e808f208700030080301324860870007008030108044087000683804018083a087001bc18040180812087000300803010242c08700030086201808f208700070180401882520870003008023c8240c087000700803010740a007000701804018241e087000700803011e43699700070180401809dab37000b8380c0200c04c07
  | 7, 2, 1 => 0x70087b010805408700070188d018083a087000701804013680c087000b8380c0200c2c0f70008408030108010057000b8380c0200c0476700148380401808360870001006023c82454087000700820030a8101170007018040180a56087000300803012848608700070180b01808f2087000700803011185408700030080313080860870007008021006c0c0870003008030e90c10117
  | 7, 2, 2 => 0x7018042e00cc208700071a6040180836087000701804643701e087000c8080301080100070046c392c0200c0420700030080a01808120870007042040180840057001bc5a04018801e08700070184e018801e087000b818040180840097000ec380c0200c3a087003881804010580c087000300803100cc860870021c1804010800c057000300874010808673700070180401809fe087
  | 7, 2, 3 => 0x10060210024360870007018043c818101170038808030105854087000ec5c1c0601006d570003008036283c8608700070180429808ac087000b8380c0200c047970021c08030108054057000005c1c0200c041b60007008030106c1e087000701804019082c08700148180401944ac087000001804018089a086003f4180401808120870007008030106c660870007008030136854087
  | 7, 2, 4 => 0x7008033c8a810117000701804018094e0870007090040191c2c087000715004010800c007000100420030a8860870007018043d808f20870007018040187426087000b40803010800a0070007064040180840007000701804010826008700070180401808f32f7004b85a0401808400870021c180401808ec05700070180401a583a08700070180401808412d700180380c0200cc2087
  | 7, 2, 5 => 0x3008033c8241011700070080301230100070007018041f00956087000b8380c0200c40117000701803010815a087000701804019181011700070180401808bc08700072620301080540870007042040180840087000701804019282c11700030080301025b80870021c180401808f2057000b8380c0200c8420700070180401aa81e0870007018043300966087000b818040180812087
  | 7, 2, 6 => 0x7018049b00840087000726a04018084008700070180401808c20d70007018040180a6808700148180429944400870007018043d88010117001bc5a04018082c087000301603010808608700070184e018082c0870003008030105886087000b838480200c8e2070003008390108266087000701804018c01e087000b8380c0200c053270003008023c81886087000b8380c0200c04097
  | 7, 2, 7 => 0x701804018087008700070180401a401e0870001006023c8a8860870007008030106c100070007018040180a74087000700803014e45408700070080301024360870007090040180836087000700803010f00e08700070180433008400870007008031006c10117000700803010813808700070080301074113870007008032580840087000306404010800c087000700803014dc54087
  | 7, 2, 8 => 0x7008030106cb4087000700803010745408700030080301118860870007018040180a7a087000b8380c02009aa0670007018043083c0c08700070180401984103a70007018040180a7808700388180401858101170007090040191db4087000c8080301080540870021c1804018800a117000b8380c0200e7620700071500401808f2007000701804010f00c08700070180401b6810117
  | 7, 2, 9 => 0x7018040108d66087000700803013f0540870003042040180840057001bc5a043d80840087000700803010f05408700030087b01080860870003008030105810ae7000701804018096c087000b8380c0232004dc7000700803014fc540870003008200310c10117000300803013167c087000b8de2d0200c04207000b8380c2700c042070007008035b03c540870003008030132410057
  | 7, 2, 10 => 0xec380c0200d800870000018040102446086000ec380c020800c08700070180301082820870007018040180a3e087000701804012300c08700071500401908400070001006021006c86087000b8380401809aa2a70007008033083c54087000300803010243a0870007018040180944087000ec5c1c0601006617000b81804018098a437000300803015008608700070188d010800c087
  | 7, 2, 11 => 0x701804018801e0d70007008030151054087000701804018084408700070087a01808f2087000700803012403a0870007018041f008c208700030640401808400070003008030150c860870003008030136886087005081804018084008700030640401808f2087000300803010f01208700071500401880001170007018040509cc20870001006201510c10117000300803010241c087
  | 7, 2, 12 => 0x300803010240c087000701804014380c087000b8380c0200c04aa70007018044b0800c0870007018040106c0c087000701804014300c0870021c18040180812087000725c0401808400070007018042e00c2c087000ec3804018805408700070180401d18400870003008030111c12087000b8380c0200d78bb700070080301230540870007018040180a8a087000b8380c0200c3a0f7
  | 7, 2, 13 => 0x70080301430540870007018043c88c1e087000701804019083a087000701804018cd660870012418041c808c2087000701804019d5660870007018043c88c660870007008030152054087000b8380c0200c04307000300803010c02008700030640401908400870003008033c90c101170007018040180a8e0870007018043d80954087001243804018083608700180380c0200c2c087
  | 7, 2, 14 => 0x7008030106c86087000ec380c0200cf2087000300803015288608700030080301025760870000018040182466086000700803012c8540870007018040180a24087000700803014385408700070188d01808f20870007018040180a540870003008030108292ef7002a0080301080860070007008034b0805408700030640401880101170007008030106c5408700070180401acc1e087
  | 7, 2, 15 => 0x701804019d440087000700803015305408700070085b0180836087001805c1c06010062070003008030102436087000700803011443608700070180401bf010117000701804011e40c997000701804018f010117000b8380c0200c04907000701804013980c087000700803010c0360870007090040191c3a0870007008030152c3a087000001804018241e086000b8380c0217006207
  | 7, 3, 0 => 0x700803012da9c087000700803011e454997000701804019283a11700070180401a58f208700070080301398540870007018041f0801e0870007008030124036087000701804018082c0d70003008034180812087000b83804018096c2a70007008030109c36087000b8380c02008c20670003008030105a9a08700070180449808f2087000b8380c0200daa1170003008033180840087
  | 7, 3, 1 => 0x701952018084008700070180401a3010117000700803100aaa20870012418041c80942087001bc5a04018083a08700070184e018083a087000300803013142c087000b8380401808c22a7000701804010c024087000715e0401808f208700070180429808c208700070180401b141e08700148180401944c208700070188d018801011700070180401d40400870007018040180a9e087
  | 7, 3, 2 => 0x701804019e4480870007018040b03c0c08700070180401858103a7000701804011d80c0870054c180401808400870003008030111810057000300803013f086087000701804011e43e087000b8380c0200e76d57000300803010f086087000300803011e412997000701804011e530087000b8380c0200dac11700000420401808400560003008035e0081208700070180401910c2087
  | 7, 3, 3 => 0x148180401808120870007019540180840087000003804018084408600071a604018741e0870007018043d808400d700070180401964c20870007018040186c1011700070180401c30101170003008620180840087000300802100240c0870000064040180840006000305a040180812087000b8180401809aa4370003008033083c860870012418041c8801e087000701804019581e087
  | 7, 3, 4 => 0x1006021002454087000ec18040188086087001bc5a0401809180870007018040509c2c0870003008030123086087000300803015588608700070195501808400870000038040106c0c086000311a03010808608700071500401809200070007008030b03c54087000700803011d854087000715004018083608700070180401b7466087000ec5c1c060100616700070180401c3810117
  | 7, 3, 5 => 0x30080301024660870034c180401808120870007018040180ab8087003ac1804018082c0870003008030156c86087000300803011d81208700071020420808c2087000300803ad082b20870007018041f0082c0870007008740180836087000b8380c0200c04b37000b8380c02008f2237000b8380c020801e0670007018040180ab0087000b8380c0200c403a70007018040180aae087
  | 7, 3, 6 => 0x7008030106d660870003008030106c8608700030080301430860870007008030106c109970007008023c86c46087000701804298801e08700070180401ae410117000701804019e42299700070180418808f208700070180401b9810117000005c0c0200c040960007042043400840087000300803010241e0870007018040180aba08700071d80c0200c400870003008030102504087
  | 7, 3, 7 => 0x12418041c8082c0870007018042e00c3a0870007008030108060007000b8380c020284e2070003008030108020087000701804af80840087000701804018091e087000b4080301080100d70007018040180abc0870003008030143886087000701804210800c087000b8380c0200cc211700070180401809000d700070420401808c2087000b83804018801e2a70003008034b08086087
  | 7, 3, 8 => 0xb8380c0200c04c5700070184e0180ac20870007018040180a8008700070180401d80400870007008030106c10057000705a0401808400d700254180401808120870046c5c1c0200c041d700180380c0200c3a087000709004238800c0870007018043a164407370007018048080846087000701804010240c087000b8380c020f804207000701804018dcf20870000008030102436086
  | 7, 3, 9 => 0x7018040180a860870007008030102454087000300803011e486997000b8380c0200cf20f7000300803013988608700070180401d94101170006838a80200c042070007008030e83c10007000b8380c0200cf23370007018040180ac8087000700803010803608700070180401d8c400870007018040180ac4087000700803210805408700290180401808f20870003008030108078057
  | 7, 3, 10 => 0x120180401808120870007008033c86c1e087001bc5a04010800c087000700803010c01000700070180401bb41e0870003008031002410117000710204208801e08700070420401898400870007008033c86c6608700070180401b541e087000b8180401808c2437000b8920c020e404207000b8380c0200c04567000701804250800c117000b8380c020082c067000701804019d810117
  | 7, 3, 11 => 0x701804019102c087000701804018083a0d7000701804018c026087000711a03012d85408700070180401882ce0870007008032508054117000b83804018082c2a700070180434008c2087000701804298082c08700070180401908f20870007018040180900087001481804019442c0870003008030102410007000b838d30200c041d700070180401082cc7370007008032080836087
  | 7, 3, 12 => 0x30080328882dc087000ec380c0200eda20700030096c01082d6087004445a040180840087000709c0301080540870007090040191cf20870007018040180ad4087000704204018801e0870007018040180ad20870003008026281886087000701804b400840087000300803010f01005700070180401aac1e087000701804019e41011700070180401808200870000038040186c10116
  | 7, 3, 13 => 0x7018040180880087000b8a40c0200ca220700070180401874103a7000701804018092e087000100602628a886087000701804019642c08700071c20401808360870007018040108cc20870007008036e8083608700070180401808780570007150041f008400070007008c80137054087000711a0301184540870003008030b03c86087000300803011d8860870007019310180840087
  | 7, 3, 14 => 0x7018043d910400870000008030106c860860007018040180a72087000700803b88083a087001bc0803010813608700030080301230100570007008032500836087000701804012a80c08700070080301082e0007000b8380c0200c8820700070180401928f21170007018045e2ec0c0870007018040180a6e087000b8380c0214c0420700070180401882de1170007018040e83c0c087
  | 7, 3, 15 => 0x70180401c08103a70007008035e2ec5408700070181e0180840087000306404018084008700030088b0180812087000b81804018801e4370007008030e83c54087000701804010c00c08700070080301074107f7000710204208082c087000ec5c1c06010061d700070180434098400870007018040182410117001bc5a0401808f208700070184e01808f208700070180401882e4087
  | 7, 4, 0 => 0x7018040180a7e087000b83804018083a0070007018040180841757000305a0401808400d7000701804018801a8e7000306404018093c08700070180401dd0101170003064041f00840087000b8380c0200cb220700070180401ad81e0870007018040509c3a08700070087a0180840087000700803012a85408700070180401898c208700070080301082e60870007008033700836087
  | 7, 4, 1 => 0x180380c020800c08700030080321080860870003008030102454087000701804018ccc2087000b8380c0200c2c117000700803010c054087000701804012400c087000704204018082c08700070180401808780870007018043a008c273700070180401ae01e087000701804340801e0870007018040180aec087000701804018081c0870007018041f0083a0870012418040180812087
  | 7, 4, 2 => 0x7018041008c1e08700070085c01880540870003008030102486087000711a031003c54087005e0380c0200c042070007018041008c66087000b8380401808f21b70007008025b0185408700070097701080540870007018040180a04087000b8380c0200c04ed7001bc5a04018801011700070184e0188010117000300803011e49a087000b838810210404207000701804018087e087
  | 7, 4, 3 => 0x704204018088c0870007018040180aac087000701804bc8801011700070180429944400870003008036290c10117000b8380c0200c04ab700180380401880540870007008030106c101170007008030106cda0870012418041c8083a0870007018040195cf208700030080301144120870038838040180836087000700803012405408700070180464370101170012008032388086087
  | 7, 4, 4 => 0xb8380c0200c057d7000b81804018082c437000715e0401809660870007018046b01810117000541804018082c0870007018040180860007000b8380c0200c057c700070180401882f6087000700803012d83a087000b8380c0200c04d67000b8380c0200c057a7000ec380c0200c400870007008023081854087000b838210200c0420700070180401808f2ae70003008030109c12087
  | 7, 4, 5 => 0x309c0301080860870007008030108309387000b8380c020083a06700070090101808360870007018042e00cf2087000701804010800c0d70007018040180b06087003af040c0200c042070007018040180b020870007018040180a90087000b4080301083000870007008030106c460870007018040180afe08700070180401b241e087000300803bf0082c0870003008032508086117
  | 7, 4, 6 => 0x3008c8013708608700180380c0200cf208700070be0401808f20870007018040180a1c08700070180401aa8101170007008036b0a81011700070180401a841e087000701804340082c0870007008031c808360870007018040180841857000300803010249a08700070180401808360870007018040180a18087
  | 8, 0, 0 => 0x70180401808f299700070180401809cc0870e010060210184540880e0300803010f02c0880e204180401808f20880e03008c8010800c088378701804018083a0880e03008030108010ae80e0300803010821408829070180401808c20880e0300803ad008400880e01006025b080540880e030098601808400880e030080301082920880e0300802101840c0880e0305a0401808c2088
  | 8, 0, 1 => 0x601006021010c101180e0100602100aa0a088438701804018082c08871030080301080860880e12018040191c400880e03008030152c400880e011900301080540880e03008030111c2c088000b8380c0200c046170e0300803011841e0880e0300803c4808400880e0300803c4008400880e03008031c880101180e34c180401808c20880e61c180401880101180e03008036b08010118
  | 8, 0, 2 => 0xe030098f01808400881d870180401808400880e030080301082e0088c7070180401808400880e0300803011e4c20880e204180401880101180e0300803c68082c0880e0100602100aa9c0880e03008035e0801e0880e030080a018083a0880e030080301630400880e0300803c5808400880e0300803010580c08817070180401808401d80e030098a018083a0880e2a018041f00840088
  | 8, 0, 3 => 0x30080301080120871707018040180840068290701804018801e0880e030080301082660880601006390108086088000701804018581e0871721c380c0200c04208378305a0401808400880e0300803010816608800070180401808ec0870e03008c801808f2088438701804018088c0880e03009900180840088170701804018088e2080e03008023c880460880e0305a04018801e088
  | 8, 0, 4 => 0xb8380c0200c400f70e030080301184119281707018040180840bb80e030099101808400880e030080301184100080e34c1804018801e08800000380401808360860e120180401808c208840830080301080860880e030080310184101180e011b20301080540880e0300803010829a0880e03008030108308088170701804018083a0880e0100602100a8107380e030080301080100d8
  | 8, 0, 5 => 0x601006021018486088378701804010800c0881d8b8380c0200c400880e0300802100580c08800070180401908400870e0305a04018082c0880e03008033c8801e0880e03008033c880660880e0300803011e4107380e0300803010832a0886f870180401808400880e0300803ca008400880e030080301314400880e030080301083260880e03008035e0082c0880e03008c80188010118
  | 8, 0, 6 => 0x601006021010e7c0880e03008036e80840088888701804018084008837870080301080540880e668180401808400880e010060210058540880e0300803cc8084008806011900301080860880e0300803cc008400880e030099701808400880007090040191c4008717070180401af00420800070180401808120870e0300803016584008817073040c0200c04208290701804018082c088
  | 8, 0, 7 => 0xe03008031003c100080e030080a010800c0880e03008030118736088758701804018084008800070180401928401170e03008740196440088000b8380c0200c041670e1201804018801e0880e0300803010581e0880e0300803012d85408817070182d0200c042080e34c1804018082c0880e030080310020e61188d8b8380c0200c042080e030080301082dc0880e38418040180840088
  | 8, 0, 8 => 0xe01014030108054088720b8380c0200c042080e2a01804018095608817070192c0200c0420837870180401808f208800070180464009b80870e0300803011e42c088438701804018083a0880e030080301184540880e03008030111c3a0880e0300803ce80840088001bc5a040180840087ce0701804018084008800070184e018084008724870180401808c208817148380c0200c04208
  | 8, 0, 9 => 0xe030080301080119f80601006021010e060880e03008030109cc2088170701804010800c0880e0300803010824e0880e030080301082cc0880e030080301144c20880601006021010c1073817070180401808400f817070180401b78042080e030099e018084008817071a60c0200c042080e030080301184860882487018041c8084008800030080301314860870e0300803010740c088
  | 8, 0, 10 => 0xe01006023c880360880e010060210370540880e03008031003f400880e030080301058100087e870180401808f208817070080301080540880e1201804018082c088378701804018801011800070180401809540870e030080310058101180e030080a01808f2088248701804018094208800070180401af17608717070180401808f2208000701804018741e0870e01006021007410008
  | 8, 0, 11 => 0x70180401809200870e61c180401808400880e030080301358400880e030090101808400880e03008035e0083a0880007018042e00c400870e03009a201808400880e03008031003c540880e030080301080107f80e031a20401808400880e0300803d0808400880e0300803b8808400882907018040194440088248701804018801e08800070180401808600870e03008030108242088
  | 8, 0, 12 => 0xe0300802100740c0880e0305a04018083a088000700803012d854087000701804011840c0870e0300803011e5b8088378300803010808608800180380c0200c40087060100602100588608817070180401808400080e030080a01880101180e2a0180401808c20880e03008031003c8608817070180401808f20880e0300803010830008817070900c0200c042080e03008021001b46088
  | 8, 0, 13 => 0x438701804010800c08806010140301080860880e0300802238800c0881707018040188010118248701804018082c0880e01006cc01080540880e0100602100745408800070180401b5810117d28701804018084008800070080301184540870e120180401809b40880e030080301081b6088290701804018083a0880e0100602100a9b00880e03009a401808400880e030087401808c2088
  | 8, 0, 14 => 0xe2a01804018801e0880e0300803011442c08843870080301080540880e010060223880540880e030080301058860880e030080301184100580e0334c0401808400880e0305a04018091808837870180401809540880e03008030105854088000b8380c0200c041d70e0300803010741e08800070180401808400d70e030080310370101180e0300803012d8400880e34c1804018083a088
  | 8, 0, 15 => 0x17070180401808402a80e0300803010805008817030080301080860880e0300803010822c0880e0300803010820a0880e69c180401808400880007018040180966087000701804011e4460870007018041003c0c0870e03008030109c2c08800070180401880103a70e0300802102ec0c08817124380c0200c042080e0b4080301080100080e010060210018540880e0300803011e43a088
  | 8, 1, 0 => 0x701804019841011743870180401808f20880007008031003c540870e0300803bf008400880e03008030111cf20881707018040180840438000ec5c1c06010062070e0100602102ec54088d4870180401808400880a870180401808400880e030080320808c208800000180401808120860e030085c01808400880601006021037086088d4070180401808400880e0300874018801e088
  | 8, 1, 1 => 0xe03008031003c100580e03008021001811ab80e6a818040180840088000701804018098a0870e030080301074100080e03008bc010800c0880601006021010c10ef80e1201804018083a0880007018041f00840087170701804018084e2080e030080310074101180e2f8180401808400880007018040509c400870e0300803011e40c0880e03008031003c1099817070180401808a2208
  | 8, 1, 2 => 0xe0300803011e43608837870180401808400d80e030080301082060880e03009ad018084008843870180401880101180e01006bc01080540880e030080325008c20880e204180420808400880e03008d901808400880e0305a04010800c088000701804019e41e0870e2a01804018082c0880e6b01804018084008806010060210058100580e0300803011e576088000701804019e466087
  | 8, 1, 3 => 0xe0300803208801e0880e030420401808400880e0b40803010805408800071a604018083a0870e03008031003f2a0880601006021007486088d7870180401808400880e0300874018082c0880e03009ae01808400880e030080310018101180003008030118486087290701804010800c0880012418041c808400870e0300803010801118800070180401808ac087000701804010580c087
  | 8, 1, 4 => 0x1707018043a00c042084383008030108086088d9070180401808400880601006022388086088000b8380c02008400670e03008021003c0c0880e03008035e008f20880e030080301080103a80e34c1804010800c0880e030087401080107380e0300990018082c08817071500c0200c042080e03008021001b6208829070080301080540880e0300803016c0400880007008030105854087
  | 8, 1, 5 => 0xe03009b30180840088000b8380401808402a70e01006021003c5408871070180401808c20880e03008023c8800c08800070180429808400871d8b8380c0200c0420800148180401944400870e0305a0401808f20880e030080301058100580e34c08030108054088248701804018083a08806010060210018860880e03008030131c400881707018040180ada2080e03008030108136088
  | 8, 1, 6 => 0xe01006023c880540880003008031003c860870e0300803010c03a0880e6dc180401808400880e03008035e08010118060100602102ec860880e03008030107486088db070180401808400880e0300803250801e0880e03009b501808400880e0300803da0084008817070180401808409980e0300803010745408829070180401808f20880e030080301184101180007018040191040087
  | 8, 1, 7 => 0x601006023c880120880e0305a040188010118000b8380c0200c047970e03008031c808c20880e030098a0180840088dc0701804018083a0880e0300803011e41e08800070080301074100070e03008030109c3a0880e0300803011e46608817070180401808400580e34c180401808f20880e0300803208082c08800070180401964400870e0300803011443a0880e0100602100a996088
  | 8, 1, 8 => 0x17070180401904042080601006bc01080860880e204180401808c20886f8b8380c0200c04208000700803011e43608700070180401809da0870e6e818040180840088000710204208084008700070180401809aa0877e8701804018084008829070180401880101180e030080210018100080e0311a0301080540880e6e4180401808400880e1201804010800c0880007018040185810117
  | 8, 1, 9 => 0x60b4080301080860880e030080301081e40880e0300803250082c088000b8380c0200c4011700070180401809ac08700070420401808400870e34c18040188010118710701804018801e0880e6f4180401808400880e0300817018084008800070180401809560870e0100602100a8100080e6f0180401808400880e033760401808400880e1200803010805408824870180401a5840088
  | 8, 1, 10 => 0xe03008031c8801e0880e0300874018083a0880e0300803011e4100080e0300803011e4120880e120180401808f20880e0300803c58083a0880e03008033c880101183787018040191040088000701804010740c0870e6fc180401808400880e2a01804018083a08829030080301080860880e030080301080112f8000300803010588608754030640401808400880e03008031003f7c088
  | 8, 1, 11 => 0xe030080210018540880e2041804018801e0880e704180401808400880e0100602100a811388000701804018096c087e007018040180840088248701804010800c088000b81804018084043700070080301074540870601006021003c860880e03008c801808c20880e03008030108010ef8438300803010801005869830080301080860881707018040192804208758b8380c0200c04208
  | 8, 1, 12 => 0xe030080366008400880e2a0080301080100080e0300802288800c0880e030080301074100580e030080310020001180e0300802100188608824870080301080540880e120180401880101180e030080301058101180601006023c8808608800070180401809700870007018043400840087710701804018082c0880e0300803e1008400880601006021010ed60884387018040180840058
  | 8, 1, 13 => 0x24870180401808f208817070180401808401181707018040180840d580e70c180401808400880e0300803101841e0880e03008031c8082c0880e0100602288805408806012d803010808608817388380c0200c042080e030080301184107380e0300803013f0400880e0100602100a8860880e0300803010807808800070180401080460870e030080a2080840088000711a030108054087
  | 8, 1, 14 => 0xe0300803c68084008800070180401898400870e2041804018082c08800070180401874101170e0300803011e4540880e03008c8018801e0880e718180401808400880601006021010c1000800070180401809920870e0300803010838a0880e43c1804018084008824030080301080860880e03008030108011c480e0300803208083a0880e010060213880540888307008030108054088
  | 8, 1, 15 => 0x17070180401809aa0888203008030108086088248701804018801011800030080301058100570e03008030109cf20880e2a01804010800c0880e030080a0191c400880007018040188066087060b4080301080100580e030640401808400880007018043a008407370e030080301144f2088170701804018e4042080e030080301081d00880e0300803011e4860880007018040180942087
  | 8, 2, 0 => 0xe608180401808400880e0300802100181099800070080210018540870e03008031010c101180e03008031003c1073837870180401808c20880e2a00803010805408800030080301074860870e71c180401808400880e0300874010800c08817071020c0200c042080e0300803250083a0880e0300803010821c0880e0300803100a8101180e030080301080360880e03008030108218088
  | 8, 2, 1 => 0xe728180401808400880e030080a01808c20880e2a0180401808400080e030080210018100588d870180401808400880e2a0180401808f20881707018040180840618060100602100a8860880e0100602100a8109980e030080301240100080e03008030108011ab80e03009c9018084008824830080301080860880e0300803e4008400880e010e80301080540880e03008c8018082c088
  | 8, 2, 2 => 0x700803011e4540870e0300803e6808400880e03008030108011cc806010060213880860880e0100602100a8100580e03008021001b260880e010060210610540880e0300803010741011806010060228880860880e030087401808f2088710701804018083a0881707018046400c042080e03008031003c103a8e58701804018084008800070180b0180840087000701804011e40c087
  | 8, 2, 3 => 0x2907018040500c40088060100602105248608817070180401808c2088000701804018088c0870e2a018040188010118378701804018801e0880e030080301083620880e0300803100581e0880e0300803011e5660880e0300803011d8400880e0300803011e41099872070180401808400880e2a0180401908400880e032580401808400880e030080301058107380e0300803011d810058
  | 8, 2, 4 => 0xe030098f018801011817070180401808407380d0701804018084008800070080301080360870e0300803010800a0080e0339c0401808400880e4b8180401808400880e0300803011e4100580e010064101080540880e030087401880101180007018043d808400870e03008031c8083a08829070180401808ac08806010075a0108086088000300803011e4120870007018041001810117
  | 8, 2, 5 => 0x30080210018860870e030084a010800c0885403008030108086088e887018040180840088003881804018082c0870e030080301187a00880021c180401808400570e030080a018801e0880601006021010eb20880e2041804018083a0880e0300803100202299800070180401809b408743870420401808400880e03008030108010f380e03009cf0180840088000700803100a810117
  | 8, 2, 6 => 0x601006021010c10998170701804018801e0880e030080301080119280007150040180840007000100602100a8860870e030080301080120880e010064a0108054088000701804019e4101172907018042980840088378701804018082c0880e0300803100200a11806010e8030108086088e9870180401808400880e030096c01808400880e03008021001ba40880e030080320808f2088
  | 8, 2, 7 => 0x601006021010c100580e030080325008f2088710701804010800c0880e030080a018082c0880e758180401808400880e030080301080116f8171bc380c0200c04208438701804340084008817070180401808401680e030080320880101180e03008c8018083a0880e03008030108011d580e384180401808f20880e0300803103701e0880e03008036e808f20880e030080301083a8088
  | 8, 2, 8 => 0x70180401808780870e030080301080113880e6f41804018082c0880e0100602100a8101180601006026288086088710700803010805408800030640401808400870e0300803011840c088ec07018040180840088000300803011e48608743870180401808c20883787018043d808400880e03009d701808400880e030080210018101180e03008030111cc20880e41018040180840088
  | 8, 2, 9 => 0xce070180401880101180003008031010c101170e030080301186180880e030080301074107380e03009db01808400880e204180401809cc088000b8380c0200c04d570e03008032508010118000701804019841e087170701804018082c0880e03008030108340088ed070180401808400880e0300803ec8084008806010064101080860881707018040500c0420800070180401809f8087
  | 8, 2, 10 => 0x8307018040180840088438701804018801e0880e03008030108060088378705a040180840088000ec380c0200c4008700070180401809180870e0300803011e4101180e2041804010800c08800070188d01808400870e0100639010805408871070180401808f20884387018040189840088ee870180401808400880e0300803011861c088ee070180401808400880e0300803100741e088
  | 8, 2, 11 => 0x70180401a58400870e0300803012404008800070180401808360870007018040180a180870e03008031003fc00880e030090101808f2088ef87018040180840088dc070180401808400880e0300803011e4460880e03008031003c0c0880e0300803013148608806010064a01080860880e204080301080540880e778180401808400881707018040180840dc80e03008035e008c2088
  | 8, 2, 12 => 0x71070180401880101180007018040180a1c0870e03008031c808f2088
  | 9, 0, 0 => 0xe030080301080c20880e204180401808400880e03008031c808400880e03008030108010118710701804018084008800030080301080860870e0300803250084008800070180401880101170e0300803208084008800070180401808f20870e030080301080100580e0300803010801099800070080301080540870e03008740180840088000701804010800c0870e2a018040180840088
  | 9, 0, 1 => 0xe0305a0401808400880e03008035e00840088000701804018801e0870e030080301081760880e0300803010800c08843870180401808400880e03008030111c400880e0300803010803a08800070180401808c20870e030080301081b808817070180401808400880e030080a018084008837870180401808400880e0300803010802c0880e030080301080107380e03008c80180840088
  | 9, 0, 2 => 0xe03008030109c400880e030080301144400880e030080301080860880e030080301080540882487018040180840088000701804018083a0870e030080301080100080e120180401808400880e0300803011e440088000b8380c0200c042070e0300803010801e0880e34c180401808400882907018040180840088000701804018082c087
  | 10, 0, 0 => 0x7018040180840087
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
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
  | 0, 0 => 0xfc00fffc00000000ec00000000ffff03fc03f030f0fc0f0303f0ffff000000000000000000000003f00003fff00ff003ff00fff00000fc03fc0fcf0f03f0fcfc0f000003f3c3cf3cccf38ee3e38e0000ffffffffffff13fffffffffc00fffc000000000000000000
  | 0, 1 => 0xfffffc0c3c30c3330c711c1c71fc00000000000000ec00000000fffffffc000000000000000000fc00fffc00000ffffc0000ffff03f00003ffff0ffc03ffe0fffe0000fff3ffcfffcff3feffff8fffff000000000000ef6dda0000fffffffffffff0000000000000
  | 0, 2 => 0xfcff3feff0000e38c000000000000ef6dda00000000ffffffffffffffffffffff03ff0003ffffffff13ffffffff000003f3c3cf3000e00000c30c0000fc03fc0fc000000000d80d000003f3c3cf30000000000000ffff000000000000ec00000000
  | 0, 3 => 0xffff03fc03f03ffffc9f2727f20000000000000ffc000000fffee000e38800000000ec0000db6dffff000000000fffffffff0000fc00fffc00000000ec0000db6d03ff0003ffffffffffffffffff0000fc03fc0fc0000360d80000000003f3c3cf3000e30cc20000
  | 0, 4 => 0x3c00f0c0c0380e0e00e000003f3c3cf3cccf38ee300000000fc0000000f0f0360d8fc0ffffffc0c3c30c0000c611818610000fc03fc0fc0000360d8d80d03ff0003ffffffff13ffff2492fc00fffc00000ffffc00000000e38ce38b332ca000ef6ddadb6d
  | 0, 5 => 0xfffffffff00003ffffffff0000000000000ffffffffffffffc00000000000ffffc00000000000003f3c3cf3cccf38ee3c30cffff000000000000efffff000003ff0003fffff00003ffff000003f00003fff00fff13ff25fff2ffff000c003000300c01000070
  | 0, 6 => 0x3f3c3cf3cccf30cc2e38effff000000000000ef0cc200000000fffffffff000000000db6dfffffffc00000000ef6ddadb6d000003f3c3cf3000e30cc2c30cffff000000000ffffc000000000000fc03fc0fcf0f0360d8fc0ffffffffffffff000ec0000db6d
  | 0, 7 => 0xfffffffffffff000ec000000000000fc03fc0fcf0f000000fc0f000003f000000cccf30cc2e38efffffffffffff000ef6dda0000000003f3c3cf3ffffffffffffffffffc0c3c30c00000000000000000000000000f0f03f0fc0000fffffc03fc0fc000ef6ddad80d
  | 0, 8 => 0x3f000000cccf00000e38ee38ce38b332ca000ef6dda0000fc00fffc00000000ec0000c30c000003f000000cccf38ee3e38e0000fffffffff000000000ffff000003f3c3cf3cccf00000e38e0000fc0000000f0f000000fc0ffc00fffffc0fc000ef60d8db6d
  | 0, 9 => 0xffff000000000fffff6dda000003f00003fff00fff03fffcfff00000ffffffffffff109225ffff1c73e07730dc90f01362d9d89dfc00fffc00000cccfc0000fbeffffffffffffffcccf38ee3e38efffffc03fc0fcffffffffffc0ffc00ffffc3cf3fffff8ee3ffff
  | 0, 10 => 0x3f3c3cf3c0ce38ce2e30ee38c0383030c2000ef6ddac30cfc00fffc0000000003ffff0000fffffc0c3c30cfff1cf33d3cf300000003c00f0f0f03f0fce00effff03f3c3cf3fffffffffe38e0000000000000cccf38ee30000fffffc0c3c30c000ef6ddadb6d
  | 0, 11 => 0xfc00fffc00000ffffc0000db6dffff03f3c3cf3000ef6ddac30c03f00003fff00000036dd8db60000003f3c3cf3fcff3feffe38efc00fffffc0fcf0feff0fcff6f0000fc0000000000000000d80d000003f3c3cf3c0c0380e0e00efffffffc00000fffffffffdb6d
  | 0, 12 => 0x3ff0003fffff000036dda00000000fc03fc0fcfff13f2fdfc9f000003fc03f03f0f03f0fc03f00000000000000fff109225ffffffff000000000cccffeffb0000ffff000000000f0feffdfe00001c731c74ccd35fff1092252492fffffc0c3c30cfffffffffffff
  | 0, 13 => 0xfffffffc00000ffffffffffffffc00ffffc3cf3cccff8ee3fbef000003f000000000e00000c30c0000ffffffffffffffffff000003ff0003ffffffff13fffffff2000003f000000cccf38ee3c30c000003f3c3cf3cccf3eefbe38e0000fc03fc0fcf0f03f0fc0000
  | 0, 14 => 0x3c00f0c0ce38ce2e00effffe38b332ca000ef6ddadb6d000003f3c3cf3ffff39ee7e79effffffffffffff0f03f0fcfc0f0000fc03fc0fc0000000000000000003f3c3cf3000ef6ddadb6de38c1c74ccd35000ef6dda2492fc00fffc00000000ec0000ffff
  | 0, 15 => 0xff8cffff332ca0000000000000e000e38800000000ec000000000000fc03fc0fcc0c03e0f8f80f03ff03f03c30ccccf0711ce38e0000fc0000000f0f03f0fcfc0ffc00fffc00000f0fec0000ff6ffffffffffffff000ef6ddadb6d03fffffc0000000003ffffffff
  | 1, 0 => 0xffffffffffffffffffffff000003fffc0003f03f0f000f03fc0ffc000003fffffffffc00000000e38ce38b332cafff1092252492ffff03f3c3cf3cccffeffbe38e0000000000000000e30cc20000fc00fffffc0fcffffff0fcffffffffffff332ca000ef6ddadb6d
  | 1, 1 => 0xffffe38800000000ec0000db6d000003f000000000000000000003ff0003fffffff003fffffff0e000000000000000ec00000000fffffc03fc0fcf0feffdfefc0f00000000000000000360d8000003f00003fff00ff003ffd8fff0fc00fffc00000000ec0000d80d
  | 1, 2 => 0xfff13ffff249200000003c00f0cccf38ee3e00efffffffc00000fffff6ddaffffe38c000000000000ef6dda00000000fc03fc0fcf0f03f0fcd80d000003f3c3cf33330c711c1c71ffff000fc03f0c3c0f81e0e07eff8cffff332ca000ef6ddadb6d
  | 1, 3 => 0xffff000000000000ef60d80000e38c000000000000ec000000001c731f870f1c6333e31cc6c71c03ff0003fffff00003ffffffff03fffffffffff00003ffffffff00000003ffffffffffffffffffe38ce38b332ca0000000000000ffff03fc03f03000ec0d020360
  | 1, 4 => 0xfc00ffffc3cf3000ef0cc2db6d0000fc0000000f0f03f0fcd80d00000003c00f0c0c03e0f8e00effff000000000fffffffff24920000fc03fc0fc0f0fc0f0303f0ff8cfffc00000000ef6dda0000e38ce003300c8000ef6ddad80d0000fc0c3c30ccccf38ee31c71
  | 1, 5 => 0xfc00fffc00000ffffc9225ffffffffe38b332ca0000000000000fc0ffffc0000f003fc001f000103ff0003fffffffffc0000ffffe38ce38b332ca000ec0000db6de38ce38800000000ef6ddadb6dffff000000000000000000fffffffffffffffffffffc0000ffff
  | 1, 6 => 0xffff000000000fffffffff0000e3ffe38bfffff000efffffdb6dff8cffffff2fe000ef6ddadb6d1c00fffc00000fff100000ffff0000000000000fff1092252492e3ff000000000000efffff0000000003f3c3cf3fff1092252492e073e388ccd35000ec9225db6d
  | 1, 7 => 0xfffffc0c000003330c711c1c71fc00fffc00000ffffff0fcfffffffffffffffff000ef6ddadb6de38ce3fbf3efbcccffeffbfbef00000383030c2000e30cc2c30ce38ce3ff33fcb000ef6ddadbfde38c03f3c3cf3000ef6dda00001fff1c77ffffffff13ffff2492
  | 1, 8 => 0xffff000000000cccf38ee30000fffffffffffff0000000000000e38cfffffffff000ef6ddaffffe000e3fbc3cf3000ec0000db6d000003f3c3cf3cccf38ee3ffffff8c000000000000ef6dda0000000003f3c3cf3fffffffffe38e00000383030c2000ef6ddadb6d
  | 1, 9 => 0xe000e3f800000000ec0000db6de38c000000000fcfffffff000003ff0003fffffff003ff00fff003ff03f3fffffcccf3ffffe38e00000003c3cf3000038ee30000ffff03fc03f030f0fc0f0300001c73ffffffffffff109225ffffe38cff8bff2fef0feffdfeff6f
  | 1, 10 => 0x3f3c3cf30000000000000e38ce3fbf3efb000ef6ddadb6d0000000000000000ef6ddadb6dfffffffffc0fc0000000000000ff8cffff332cafffff6ddaffffe38cfc03fc0fc000ef6dda0000fffffffffffffffffc0000000003ff0003fff03ff003ff03fff0
  | 1, 11 => 0xfc03fc0fcfffffffffffff0000000000000f0f03f0fcfc0ffffffffffffffcccffeffbfbef0000e003300c80000360d8d80d1c73007400d010f01002010090e000e38b030c2000ef0cc2db6d03fffc03ffffff0f03fffffc0f00000003fc0fc00003f0fc0000
  | 1, 12 => 0x1c731c00cc034fff1092252402e000e38b300c8000ef60d8db6dffff03fc03f030f0fc000003f0e38ce38b332cafffffffffffff1c00000000000fff1000000000ffffe38b332cafffffffffdb6dffffffffffffffffff6ddaffff1c001c74c0c31fff1082212492
  | 1, 13 => 0xfffffffff00000000000001c731c040c104fff1092252492ffffffffffffffff1092252492000003f3c3cf3fffff8ee3ffffffff000000000ffffffffffffffffffc0c3c30c30300701c1c0103f00003ffff3ff003ffe3fff01c731c040c1043330010040410
  | 1, 14 => 0x3f3c3cf3fcff3feffff8f03f00003fff00fff03fffcffffffffe3fbf3efb000ef6ddadb6de3fffffffffff000efffffffff0000fff3ffcff000000000000000730000ccd350000092250000e000ff8800000000ec0000db6dffffff8bff2fe000ef6ddadb6d
  | 1, 15 => 0xe38c000000000000ef6dda000003f00003fffffff003ff00fff0ffffffffffffffffffffffdb6de38cff8bff2fe000ef6ddadb6dffff03fc000000f0fc0f0303f0fc00000000000ffffffeff000000730000ccd35fff1092252492000003f3c3cf3cccf3ffffe38e
  | 2, 0 => 0x1c74ccd35fff1092252492ffff0003ffffffffffffff000003ff00000000000003ffff0000fc00fffffffffffffc0000ffff0000fffc00000000000000ffffffffff8f3f3ce000ef6ddadb6dffffffffffffff0feffdfeff6f0000fffffffff000000000ffff
  | 2, 1 => 0xfc00fffc00000fffff8ee3ffff1c73000000000fff1092250000fc00fffc00000ffffc0000fc0f1c001c7400000fff1000002492fc00e38800000000ec0000db6d03ff00003c30c00000711c00000000000000000fff000000fff0e000ff8bfc0fc000ec0000db6d
  | 2, 2 => 0xe000e38b030c2000ec0000db6d00000000000003330c711c1c71e38cff8f3f3ce000ef6ddadf7dfc00fffc00000ffffc0000e38e000003f3ffcffcccf3feffe38effffe3ff33fcb000ef6ddadb6dfffffffc00000fffffffff0000e3ffe38b33fcb000ef6fdbdb6d
  | 2, 3 => 0xfffffffffffff000ef6ddaffff03f30003fff35ff003ff25fff00000fc0ffc3fcf0f03f0fcfc7fe38c0003332ca000ef6dda0000fc00fffc00000ffffffffffffffffffffffffff000ef60d8db6d03fc0003fffcaff003ffdafff0e38ce3fbf3efb0000000000000
  | 2, 4 => 0x3ff000003f03000000f03000003f00003ffffcff003fffcfff00000000000000000ec0000db6dffffffffffffffff1092250000e38ce38b332ca000efffffdb6de38ce3fbf3efb000ef6ddafbef0000000000000000000000ffff000003f3c3cf3000000000e38e
  | 2, 5 => 0xe38cff8bff2fe0000000000000fffffffc00000ffffc0000ffffffffffff332ca00000000000000000000000000ffffc0000fffffffffffffffff000ef6ddac30ce000fffffffff000ec0000fffffffffc0c3c30c3330c00001c711c731c7400000fff1092252492
  | 2, 6 => 0xe3ff0003fffff000efffff00000000fc03ffffff0f03f0fcfc0ffc00fffc00000ffffc0000ffff1c73007400d01fff1092252492000003fc03f0300000000003f00000e003300c8000ef6ddadb6d03ff0003fff00ff003fffffff0ffff03f003c030f0fc0f030380
  | 2, 7 => 0xe3ffe38bfffff000ef6ddadb6d0000e38b332ca000000000db6dfc00fffc00000fff10000024920000000000000fff1092250000000003f3c3cf3cccffeffbfbef1fff000000000fff13ffff0000fffffffffffff000efffffdb6d03ff0003fffff0000000000000
  | 2, 8 => 0xfffffffffffff000ef6ddad80d000003ffc3ff3cccf38ee3e3feffffffffffffffff1000002492e38ce38bff2fe000effdfedb6de000fffc00000000ec0000ffffffff000000000ffffff0fc0000fc0ffffc000ff000fc0003000fe38cffff332ca000ef6ddaffff
  | 2, 9 => 0xe38c000000000000ef6dda0000038c0003332ca000036dda000000001c74ccd350000000002492e38ce38bf3efb000efeffbdb6dfc00fffc00000cccf00000e38ee38cff8bff2fe000ef6ddaff6ffffffffffffff000000000ffffe3ffe38b332ca000efffffdb6d
  | 2, 10 => 0xff8ce38b332ca000ef6ddadb6de38cfffffffff000ef6ddadb6d03ff0003fff0cff003ff1cfff003f00003fff00ff003ff00ffffffff000000000fffff8ee3000003f00003fff00ff003fffffff0000003f3c3cf3000038ee30000000003f3c3cf3cfcff8fe3e3fe
  | 2, 11 => 0xfc03fc0fcf0f03f0fcffff1c731c74ccd35fff10922500000000000000000fff1000002492ffff000000000fff1092250000e000e38b332ca000ec0000db6d0000fffffffffcccf38ee3ffff000003f3c3cf3000000000e38ee38ce38bfffff000ef6ddadb6d
  | 2, 12 => 0xfffffc0c3c30c3330c711c000000000000000000f0fc0f0303f0e38c0383030c2000ef6dda00001c730070c0c31fff1092252082000003f3fffffcccf38ee3e38efffffffffffff000ef0cc2db6d0380000333200000036dd8db60000003f3c3cf3f0f03f0fc0000
  | 2, 13 => 0xfc00fffffc0fc00000000000000000fc0c3c30c0000000001c710000000000000cccf38ee3e38e0000ffffffffff0f03f0fcffff0000fc03fc0fc000000000fc0fe38ce38b332ca000ef6ddaffff1c001c74cc034fff10902424920000fc03fc0fcf0f03fffffc0f
  | 2, 14 => 0xfc03ffcfff0f03fefffc0fe38cfffbffeff000ef6ddadb6dffffffffc3cf300000000000001c731ff7cfdf7fff109225249203ff0003fffff00003ffff0000fffffc0c3c30c0300c01001c71fc00fffc00000f0f000000fc0f000000000000000003ffff0000
  | 2, 15 => 0x1c731c74ccd35fff1000002492ffff000000000f0f03f0fc00000000000000000000ef6dda0000e38c000000000000ef6ddadb6dfffffc003c00c3330c711c1c01e000e38800000000ef6ddadb6d00000003c00f0f0f03f0fc00000000000000000fffffffffffff
  | 3, 0 => 0xfc00ffffc3cf3ffffc0000ffffe38ce38b332caf0feffdfedb6dfc00ffffffcff0000000000000fffffffffffff00003ffff0000ff8cfffff3efb000ef6ddadb6d0000000000000fffffffff0000e3ffe38b3f3ce000ef7ddedb6d00000003fffff0000000000000
  | 3, 1 => 0xfff3ffcfff0f03f0fcfc0fffffe3fbf3efbffffffffffbefe38c03f3c3cf3cccffeffbe38efffffffffffffcccf38ee30000e000e3fbc3cf3cccff8ee3fbefe000ff8bfc0fcf0feff0fcff6fe38ce38b332cacccffeffbdb6de38c000000000cccffeffb0000
  | 3, 2 => 0xfff000000fcff00000ff8ffffffffffffffc0c0380e0e00effff0000000003330c711c0000ffff03f3c3cf3cccf38ee3e38effff0000000000f0fc0f0300001c731c74ccd3500000000000000000ff83ff0fef0fe3fcfeff0fe38cfc03fc0fcf0feffdfefc0f
  | 3, 3 => 0xfc00ffffc3cf300000000000000000fff3fc0fcfcff3f0fcff8fe38ce3fb332cacccff6ddafbefffff03f3c3cf3fffffffff000000000070c0c31ccc1082212082fc0003f3c3cf3fffff8ee3e38ee38ce38bf32fac0cefedfafb6ffc00ffffc3cf3cccf38ee3e38e
  | 3, 4 => 0xff8ce38b332cafffff6ddadb6dfc0003f000000ffffc0000e38efffffffffffffffffffffffc0fe38cfffbffefffcfffffffffef000003f003c030c0f00e030380fffffc03fc0fcf0f03f0fcfc0fe000e3f800000cccfc0000fbeffc00fc0c000003330c00001c71
  | 3, 5 => 0xffffe38b332cafffffffff0000e38c000000000f0feffdfe00000000fff3c3cf3fcff38ee3ff8ffc00ffffffcffffffffeffffffffff03fc03f030000000000000ff8c000000000fffff6dda0000ffffffffc3cf3fffffffffffffffffffff332cafffffffffffff
  | 3, 6 => 0xfc00000000000fffff8ee30000ffff0383030c2fffffffffc30cffffffffffffffcff3feffff8fffffffffffffff0f000000fc0fe000ff8800000f0fec0000ff6fffffff8bff2fefffffffffff6ffc0003fc000000f0fc000003f0fffffffffffffcccf00000e38e
  | 3, 7 => 0xfc00ffffc00f0fffff80e0ffffe38ce008302080000c61181861ff8cfffc00000fffff6ddafffffc00000000000ffffff0fc0000fc00e38800000ffffc0000db6dff8cffffff2feffffffdfeffffffffffffffffffffff8ee3ffffffffe38800000fffffffffdb6d
  | 3, 8 => 0xfffffffffffffffffff0fcfffffc00ffff030c2fffff0cc2fffffffffffffffff000e30cc2c30cfc000000000000000000000000fc00ffff300c8fffff60d8ffff0000fff3ffcffcccf38ee3e38eff8cffff332caffffc0000fffffffffc0000000ffffffffffc0f
  | 3, 9 => 0xfc03fc0fcfcff3fefffc0ffc00fc0000000ffffc0000fc0fffffffffffffff0f03f0fc0000fffffc03fc0fc0000000000000ffffffffffffffffffffffffffff8cfffff3efbfffffeffbffffe38cff8bff2fef0f03f0fcfc0f0000e3f3f3cfbcccf3eefbfb8f
  | 3, 10 => 0xfc00fffffc0fcf0f03f0fcfc0ffc00fc03fc0fcffffff0fcfc0fffff03f3c3cf30000000000000fffffffffffff0000360d8d80dffff03f000000fffffffffe38ee38c038803202000ec0d020360fffffff3ffcfffffffffffff8f00001c00cc034f0f0090242402
  | 3, 11 => 0xffffffffffffffffffffffe38efc00fffffc0fcffffc0000fffffffffc03fc0fcfffffffff0000fffffffffc0fcfffffffffffffe38cff8b332caf0fef6ddaff6fffff0003c00f0fffffffffe00ee38ce3fbf3efbcccf38ee3e38effffe003300c8fffffffffd80d
  | 3, 12 => 0xfc003c00c30300701c1c01
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe40fffd55750ffffd2548ffffb6d5036c03f030f0d80f0303f0ffff9242aa8afaaa92dab7000093f0492ffff00ff04bff00fff0492afc93fc0fcf0f27f0fcfc0f249527f3c3cf3cccf38ee3e38e00006dbd55750000000000b6dafe40fffd55750aaa900000b6da
  | 0, 1 => 0xdb6ad80c3c30c3330c711c1c71fe40924000000ffffd25484925fffffffffffffaaa92dab7b6dafe40fffd55750ffffd2548ffff93f06dbfffff0ffc6bffe0fffe6dbffff3ffcfffcff7feffff8fffff9242aa8affffffffff4925fffffffffffffaaa92dab7b6da
  | 0, 2 => 0x6dbf9242aa8affcff7feff4905e38c82022208a555ef6dda492500006dbd557505556d2548ffff01bf0002aa8af00002dab70000249527f3c3cf3cccf38ee3e38e492afc93fc0fcf0f27f0fcfc0f249527f3c3cf3888928aa3a28affff9242aa8affffffffff4925
  | 0, 3 => 0xb6d5036c03f030f0d80f0303f092406dbd55750ffc692540fffee200e38911240555ed2548db6dffff9242aa8affffffffff4925fe40fffd55750ffffd2548ffff01bf0002aa8af5556fffff4925492afc93fc0fcf0f27f0fcfc0f249527f3c3cf3cccf38ee3e38e
  | 0, 4 => 0x2493c00f0c0c2380e0e00e249527f3c3cf3cccf38ee3e38e492afc93fc0fcf0f27f0fcfc0fdb6ad80c3c30c3330c711c1c71492afc93fc0fcf0f27f0fcfc0f01bf0002aa8af00002dab70000fe40fffd55750ffffd2548ffffe38ce38b332ca555ef6ddadb6d
  | 0, 5 => 0x6dbd55750000000000b6da00000000000005556d25484925fe40924000000ffffd25484925249527f3c3cf3cccf38ee3e38effff9242aa8affffffffff492501bf0002aa8af00002dab7000093f0492ffff00ff04bff00fff09240000c003000300801000070
  | 0, 6 => 0x249527f3c3cf3cccf38ee3e38effff9242aa8affffffffff492500006dbd55750000000000b6daffffffffffffffffffffffffff249527f3c3cf3cccf38ee3e38effff9242aa8affffffffff4925492afc93fc0fcf0f27f0fcfc0fffffffffffffffffffffffffff
  | 0, 7 => 0xffffffffffffffffffffffffff492afc93fc0fcf0f27f0fcfc0f249527f3c3cf3cccf38ee3e38effffffffffffffffffffffffff249527f3c3cf3dddffafebebafdb6ad80c3c30c2220050141450492a9002a80acf0f27f0fc4805fffffed3fe8ffffffffffffd2f
  | 0, 8 => 0x240027f141450cccf10440e38ee38ce38b332ca555ef6ddadb6dfe40fffd55750ffffd2548ffff249527f3c3cf3cccf38ee3e38e00006dbd55750000000000b6da249527f3c3cf3cccf38ee3e38e4800fc9154050f0f252048fc0fff6afffffd7fcffffff5fcffff
  | 0, 9 => 0xffff9242aa8affffffffff4925dbfad92ffffacfff6ffffcfff500006dbd55750000000000b6da5559e0e730dc95a53762d9d89dfe40fffd55750ffffd2548fffffffffffffffffeeef3def7f7defffffed3fe8ffffffffffffd2ffed5ffffd7ff3fffffafebffff
  | 0, 10 => 0x249527f3c3cf3cccf38ee3e38ee38ca383230ca555ef6ddacb2dfe40fffd55750aaa900000b6dadb6ad80c3c30c3330c711c1c71492ab493e80fcf0f27f0fce80fffffb7f3ebcfffffffffffebaf24950242828a3cccf38ee34104db6ad80c3c30c7776d755c5d75
  | 0, 11 => 0xfe40fffd55750ffffd2548ffffffffb7f3ebcfffffffffffebafdbfad92ffffacfff6ffffcfff56dbfb7f3ebcfffcff7feffeb8fff6afffffd7fcffffff5fcffff4800fc9154050f0f252048fc0f249527f3c3cf3c8cb38ae3e28effffffffffffffffffffffffff
  | 0, 12 => 0x1bf0002aa8af00002dab70000492afc93fc0fcf0f27f0fcfc0f492a912ea97acf0f27f0fc4ad500000000000000000000000000ffff9242aa8affffffffff4925ffff9242aa8affffffffff49251c731c74ccd35aaa1092252492db6ad80c3c30c7776d755c5d75
  | 0, 13 => 0xfffffffffffffffffffffffffffed5ffffd7ff3fffffafebffff240027f141450cccf10440e38e00006dbd557505556d2548ffff93ff492ffffafff04bffb7fff0249527f3c3cf3cccf38ee3e38e6dbfb7f3ebcfffcff7feffeb8f492afc93fc0fcf0f27f0fcfc0f
  | 0, 14 => 0x249526d3c28f3cccf38ee3e10efffff3cbbbaeffffffffffdb6d249527f3c3cf3cccf38ee3e38effffffffffffffafb7fafffedf492afc93fc0fca0a02d0b4b40a249527f3c3cf3dddffafebebafe38c8e366659a555ef6dda6db7fe40fffd55750ffffd2548ffff
  | 0, 15 => 0xffccffff777daaaa924892b6dae200e38911240555ed2548db6d492afc93fc0fcf0f27f0fcfc0f252a27f16945ccccf15454e38e492afc93fc0fcf0f27f0fcfc0ffe40fffd55750ffffd2548ffffffffffffffffffffffffffffff01bf6dbffffff00002dab7b6da
  | 1, 0 => 0xffffffffffffffffffffffffff4895fc9156853f0f252a4bfc0ffe40924000000ffffd25484925e38ce38b332ca0008248929248ffffb7f3ebcfffffffffffebaf24950242828a3cccf38ee34104ff6afffffd7fcffffff5fcffffffffffffffffffffffffffffff
  | 1, 1 => 0xfffff3cbbbaeffffffffffdb6d249527f3c3cf3888928aa3a28a93ff492ffffafff04bffb7fff0e200820000000555ed25484925fffffed3fe8ffffffffffffd2f492a9002a80acf0f27f0fc4805dbfad92ffffacfff6ffffcfff5fe40fffd55750ffffd2548ffff
  | 1, 2 => 0x249526d3c28f3cccf38ee3e10effffffffffffffffffffffffffefbf9242aa8affdfffffff4925492afc93fc0fcf0f27f0fcfc0f249527f3c3cf39999eababaaab9240249fc03f0c3c2b81e0e07effccffff777dafffff6ddaffff
  | 1, 3 => 0xffff9242aa8affffffffff4925e38c82022208a555ef6dda492538e63b870f1c6666e31cc6c71c01bf0002aa8af00002dab7000001bf6dbffffff00002dab7b6da00000000000005556d25484925e38ce38b332ca0008248929248b6d5036c03f030f0d80f0303f0
  | 1, 4 => 0xfed5ffffd7ff3fffffafebffff492afc93fc0fcf0f27f0fcfc0f492ab493e80fcf0f27f0fce80fffff9242aa8affffffffff4925492afc93fc0fca5a4ad5b4b52affccffff777dafffff6ddaffffe38ce283320ca555ef6ddad92d24954a4e96ba3cccf38ee35554
  | 1, 5 => 0xfe40fffd55750ffffd2548fffffffff3cbbbaefaaa92dab792486c0f92400000f00394001f000101bf0002aa8af5556fffff4925e38ce38b332ca555ef6ddadb6de38ce38b332ca555ef6ddadb6dffff9242aa8afaaa92dab70000ffffffffffffffffffffffffff
  | 1, 6 => 0xffff9242aa8affffffffff4925e3bfe38bbbaef555efffffdb6dffeeffffff7feffffffdfeffff1c407dfd55750aaa100000b6da00000000000000000000000000e3bf8202aa8af555efffff4925249527f3c3cf3888928aa3a28ae233e38999a65555edb76ddb6d
  | 1, 7 => 0xdb6ad80c3c30c3330c711c1c71ff6afffffd7fcffffff5fcffffffffffffffffffffffffffffffe79de7fbf3efbdddffeffbfbef20842383030c2444e30cc2c30ce38ce3af337ca555ef6ddadbfde79da7f3e3cfbdddffeffbebaf1dff1c76eedbfaaa12dab72492
  | 1, 8 => 0xffff9242aa8afeeef3def74104fffffffffffffaaa92dab7b6dae38cefbf777da555ef6ddaffffe695e7fbd3ef3dddffafebfbef249527f3c3cf3cccf38ee3e38effcc92422208afffff6dda4925249527f3c3cf3dddffafebebaf20842383030c2555ef2dcacb2d
  | 1, 9 => 0xe600e7f951650dddfd2548fbefefbf9242aa8affdfffffff492593ff492ffffafff04bffb7fff025bf27f3ebcffcccf3def7e38e00950002828a3000028aa30000b6d5036c03f030f0d80f0303f01c737dfdddf75aaa109225b6daebaeff9bff2fef5feffdfeff6f
  | 1, 10 => 0x6dbfb7f3ebcffa8a92dab7a28ae79de7fbf3efbdddffeffbfbef00000000000005556d25484925fffffffffffffaaa92dab7b6daffccffff777dafffff6ddaffffebaefe93fe0fef5feffdfefd2fffffffffffffffffffffffffff93f5492ffff03ff04bff03fff0
  | 1, 11 => 0x492afc93fc0fcf5f6ff5fcfd2f00000000000005052520484805ffffffffffffffffffffffffff4108e083300c85052760d8d80d1451006400d010a01002010090e284e38b132c2555ef2dcadb6d49bffc93fe8fff0f27fafffc0f012a0002a80ac00002d0b40000
  | 1, 12 => 0x1c731c50cc835aaa1092252402e308e38b312c8555ef65d8db6db6d5036c03f030f0d80f0303f0e38ce38b332ca555ef6ddadb6d1c40104000000aaa1000000000fffff3cbbbaeffffffffffdb6dffffffffffffffffffffffffff1c511c74c4d31aaa1082212492
  | 1, 13 => 0x6dbd55750000000000b6da186218040c1042220010040410fffffffffffffaaa92dab7b6da249527f3c3cf3dddffafebebafffff9242aa8affffffffff4925db6ad80c3c30c32304701c1c5193f5492ffffa3ff04bffa3fff0186218040c1042220010040410
  | 1, 14 => 0x249527f3c3cf3dcdf7aeebeb8f93f0492ffff00ff56fff48fff5fffff7fbfbeffffffffffffbefe3bfefbffffff555efffffffff6dbffff3ffcffa8a92dab7b68a00330000888250000092250000ea00ff9955250f5fed2548ff6fffffffdbffafffffffffffff6f
  | 1, 15 => 0xe79d8242a28abdddffeffb492593f0492ffff00ff04bff00fff0ffffffffffffffffffffffffffebaeff9bff2fef5feffdfeff6fb6d5036c03f030f0d80f0303f0ffff9242aa8affffffffff492500330000888250000092250000249527f3c3cf3cccf38ee3e38e
  | 2, 0 => 0xc34445100000000002492ffff9242aa8affffffffff492501bf0002aa8af00002dab70000fe40fffd55750ffffd2548ffff00006dbd55750000000000b6dafbeefb8f3f3ce777ef7ddedf7dffffffffffffffffffffffffff00006dbd55750000000000b6da
  | 2, 1 => 0xfed5ffffd7ff3fffffafebffff1c73104088825aaa1092250000fe40fffd55750ffffd2548ffff1c401c7444510aaa1000002492fe40f3c911240ffffd2548db6d012a00002800c0000050140000da40d92d55700fff6d2548fff5eb2aff9bfd2fcf5feff5fcff6f
  | 2, 2 => 0xe284e38b132c2555ef2dcadb6d00000000000001110c21080821e38ceb8f373ca555ef6ddadf7dfe40fffd55750ffffd2548ffff25bf27f3ebcffcccf3def7e38ef7dde3ef33fcb5f5ff6fdbdbfdffffffffffffffffffffffffffe39de38b33acb555ef6fdbdb6d
  | 2, 3 => 0xffffffffffffffffffffffffff93f3492ffff25ff04bff25fff0492afc9ffc3fcf0f27f0fcfc5fe38c82022208a555ef6dda4925fe40fffd55750ffffd2548ffffffffffffffffffffffffffffff93fc492ffff8aff04bff92fff0e79de7fbf3efb88892cab3b2ca
  | 2, 4 => 0x95000002803000000a03000093fa492ffffacff04bffb4fff000000000000005556d25484925fffffffffffffaaa92dab7b6dae38ce38b332ca555ef6ddadb6de38ce7bb736da555ef6ddafbef00000000000000000000000000249527f3c3cf3888928aa3a28a
  | 2, 5 => 0xebaeff9bff2fea0a82d8b6b64afffffffffffffffffffffffffffffffffffffffaaa92dab7b6da00000000000005556d25484925ffffffffffffffffffffffffffe200efbd55750555ed2548ffffdb6ad80c3c30c3330c711c1c711c731c74ccd35aaa1092252492
  | 2, 6 => 0xe3bf8202aa8af555efffff4925492afc93fc0fcf0f27f0fcfc0ffe40fffd55750ffffd2548ffff1451006400d010a010020100900000012c0170000000000002d04108e083300c85556f65d8d92d93ff492ffffafff04bffb7fff0b6d5036003c030f0d80f0303a0
  | 2, 7 => 0xe3bfe38bbbaef555efffffdb6d00006189112400000000009248fe40fffd55750aaa900000b6da00000000000000000000000000249527f3c3cf3dddffafebebaf1dff1042aa8afaaa12dab70000ffffffffffffffffffffffffff01bf0002aa8af00002dab70000
  | 2, 8 => 0xffffffffffffffffffffffffff249527ffc3ff3cccf38ee3e3defffffffffffffaaa92dab7b6dae3aee38bbb2ee555effdfedb6de200efbd55750555ed2548ffffffff9242aa8affffffffff4925240526d000053000900003000ae38cefbf777da555ef6ddaffff
  | 2, 9 => 0xebae9202aa0aef5feffdfe4925018c00022208a000024892000000000c34445100000000002492e39de38bb3aeb555efeffbdb6dfe40fffd55750eeef10440f7dee38cef9b772da555ef6ddaff6ffffffffffffffaaa92dab7b6dae3bfe38bbbaef555efffffdb6d
  | 2, 10 => 0xffccf3cb332cafffff6ddadb6de38cefbf777da555ef6ddaffff93fa492ffff0cff04bff14fff093f0492ffff00ff04bff00fff0ffff9242aa8affffffffff492593f0492ffff00ff04bff00fff0249527f3c3cf3888928aa3a28a249527f3c3cf3cdcfb8fe3e3ae
  | 2, 11 => 0x492afc93fc0fcf0f27f0fcfc0f1c731c74ccd35aaa109225249200000000000000000000000000ffff9242aa8afaaa92dab70000e200e38911240555ed2548db6d24956fffd7ff3cccf38ee3f7de000025b141450000000000a28ae38ce38b332ca555ef6ddadb6d
  | 2, 12 => 0xdb6ad80c3c30c3330c711c1c7100000000000000504805000120e38ca383230ca555ef6ddacb2d1c731470c8c35aaa1092252082249527f3c3cf3cccf38ee3e38effffffffffffffffffffffffffc388c10b332885556f6dd8db656dbfb7f3ebcfff8fb7faffea8f
  | 2, 13 => 0xff6afffffd7fcaaa92d0b4b6da0000480c14300000000000145000000000000004446104404104492afdbffd7fcf0f27f0fcfedf00006c9154050000000000b40ae38ce38b332ca555ef6ddadb6d1c621c74cc534aaa1090242492492afc93fc0fcf0f27f0fcfc0f
  | 2, 14 => 0x49bffc93fe8fff0f27fafffc0fefbffffbffefffdfffffffffeffffffffffffffaaa92dab7b6da3cf73ff7cfdf7aaa929aa7a69a01bf0002aa8af00002dab700009240480c143000300801001470fe40fffd55750fafb52048fedf00000000000000000000000000
  | 2, 15 => 0x1c731c74ccd35aaa1092252492ffff9242aa8affafb7faff480500000000000005556d25484925e38c82022208a555ef6dda4925db6ad8003c00c3330c711c1c21e200e38911240555ed2548db6d492ab493e80fcf0f27f0fce80f00000000000005556d25484925
  | 3, 0 => 0xfed5ffffd7ff3fffffafebffffebaef38bbb2eef5feffdfedb6dfffffffffffffaaa92dab7b6dafffffffffffffaaa92dab7b6daffddfffff7ffbfffffeffbffff00000000000005556d25484925e3aee38b3b2ce555ef7ddedb6d00000000000000000000000000
  | 3, 1 => 0x6dbffff3ffcfff8fb7fafffe8ffffff7fbfbeffffffffffffbefe79da7f3e3cfbdddffeffbebaffffffffffffffeeef3def7f7dee695e7fbd3ef3dddffafebfbefeb2aff9bfd2fcf5feff5fcff6fe79de3cbb3aebdddffeffbdb6de79d8242a28abdddffeffb4925
  | 3, 2 => 0x6c00fff155450fcff52448ff8ffffffffffffffeaeb3daf7f6dedb6a90002800c3330c711c0821ffffb7f3ebcffeeef3def7e38eb6d50240028030f0d80f0301201c731c74ccd35aaa109225249269aeff93ff0fef4fe7fcfeff0febaefe93fe0fef5feffdfefd2f
  | 3, 3 => 0xfed5ffffd7ff3aaa928aa3b6da6d2afff3fd4fcfcff7f4fcff8fe78ce7fb736dadddff6ddafbefffffb7f3ebcfffffffffffebaf04110470c0c318881082212082fed5b7f3c3cf3fffffafebebafe38ce79bf32fad5defedfafb6ffed5ffffd7ff3eeef38ee3f7de
  | 3, 4 => 0xffccf3cb332cafffff6ddadb6dfe40b7f141450ffffd2548ebafffffffffffffffffffffffffffefbffffbffefffdfffffffffef2495036003c030c0d00e030380fffffed3fe8fffafb7fafffc0fe600e7f951650dddfd2548fbefda40d80c143003330c21081c71
  | 3, 5 => 0xfffff3cbbbaeffffffffffdb6debae9202aa0aef5feffdfe49256c95fff3d7cf3fcff7aeebff8fffffffffffffffffffffffffffb6d5036c03f030a0900a0302d0ffcc92422208afffff6dda4925ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 6 => 0xfed59242828a3fffffafeb4925ffffb3c3ab8effffffffffcb2dffffffffffffffeff7feffffdfffffffffffffffafb7fafffedfea00ff9955250f5fed2548ff6fffffffdbffafffffffffffff6fb640036c017000f0d8050003f0fffffffffffffeeef3def7f7de
  | 3, 7 => 0xfe40ffffd57f0fffffa5e8ffffc308c008302081110c61181861ffccffff777dafffff6ddaffffff6a9242a80acffffff5fc4925fe40f3c911240ffffd2548db6dffeeffffff7feffffffdfefffffffffffffffffffffffffffffffffff3cbbbaeffffffffffdb6d
  | 3, 8 => 0xfffffffffffffffffffffffffffec4ffff577d2fffff2dcafffffffffffffffffeeef3def7f7defe40924000000aaa9000000000ff48ffff757d8fffff65d8ffff6dbffff3ffcffecef3def7f78effccffff777dafffff6ddafffffffffed3fe8ffffffffffffd2f
  | 3, 9 => 0x6dbffed3fe8fffcff7fefffd0ffe40fed154050ffffd2548fd2fffffffffffffffafb7fafffedffffffed3fe8ffaaa92dab7b40affffffffffffffffffffffffffffddfffff7ffbfffffeffbffffebaeff9bff2fef0fa7f8fefe4f659de7f3f3cfbdcdf7eefbfb8f
  | 3, 10 => 0xff6afffffd7fcfafb7f0fcfedfff6afed3fc0fcffffff5fcfd2fffffb7f3ebcffaaa92dab7a28affffffffffffffafb7fafffedfffffb7f3ebcfffffffffffebafa284030803202050c80d020360fffffff3ffcfffffffffffffaf08221c10cc034a0a0090242402
  | 3, 11 => 0xffffffffffffffffffffffffffff6afffffd7fcffffff5fcfffffffffed3fe8ffffffffffffd2fffffffffffffffffffffffffffeb8cff9b772daf5fef6ddaff6fffffb6d3ea8fffffffffffe92fe79de7fbf3efbcccf3cef3f3cefffff2c3ba8effffffffffd92d
  | 3, 12 => 0x492ad8003c00c30304701c1c01
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 481 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 481 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 481 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 481 then wireAt i else 0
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
  | 5 => 8
  | 6 => 138
  | 7 => 714
  | 8 => 520
  | 9 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfbbeb12ed23f4a85af8be4d0a782cb3168a780383e7357ca2287bcd013b6d876
  | 6, 0 => 0x69c6e5cf696edc946901380068b122dc68228a716434dbc862c2c7b96162416c5d78c41b5d6f3ba95d3febd55bb5808d5ba7231758665daa57bda5c657a8074e54ebdf3c4b09e39f4a494cee4a11cd2843f0d3584300ca003f0a667b3eb25d403cded9e93b8adb3e3b0e783737a15ded36a5c21834b3083532836c8130eaa3c3307d121d2c9394cc2bf8ac102a9b8ed1294dec19274706fc27123f3326ba35f8242868b72273418221c6e5171ddd67c61c9292171b29765118a914c6171e68f214384f3713dda3851334eba1131f4d2912f62ab611cc76e710ce5bea1063bff3104ed1e60db1404509ec091c05c092c902edc79c01dded3201c6b55201b1e652
  | 6, 1 => 0xf02812f5ec61e99eeb3ab525e97bcfe3e916c66de839ab62e806fee3e4c531f4e2f4c0f1e0ee79e6da609967d8314848d809d7f2d76bc312d7216dded482d852d4205aa1d38245c1d0a562c9cfb81d42cdc0f243ccd20387c95510f2bf88f8bbbe650d77bd55330dba7b9026b96bb5bcb3360cd1b3149fb2af88d621ad4d589eacaf43beab9f58d0a74b81dea676a436a66b05d09d809c609caba17e9c65bfc19b9f7c3893a88e239298b3b990a38c429082a71c8ffa1e2d8cc63b558c1ca8a48bb660eb890e09fe88798d7d84cc56cd83c33e817bba24e279f22cdb76fec1c775eee75d7505cc42711c4ef16f2448f66eb06af06ead52ac6dbd49546bcfc121
  | 6, 2 => 0xff044a4bfede3ffbfdf46fe1f991b22bf79d59d7f70a65c3f6bf1681f4248f8ef4119046f1d612c3
  | 7, 0 => 0x14a27132142b739813feeb2a13e7346713b0044513a9910b13563346134094ce1335302c12f79db512244500122108601217d218120d0f3e11ed677b1193db2310efa38f1002ae950fd0eae90fa5401f0eb4685e0e43e6f20e150fb00db144a60d69f8b30d16d6460cbe7aec0c7697f70c51f0e90c33e2950be626c50b9cd77b0b802fe30ae507220a2436050a15f3e7091783d608c240fe0858b50d0827b3a107c502a807b230c6074f5184073101d606a079db061fa530060a6a3f05e1da6e0562d82e04c274a204bc7839045ad59204597f0c039d8bc80346024902dd727602af43b6023627df0209e45301d9bbc601261974010131ed00ddacaa002bd691
  | 7, 1 => 0x29e3487529689b0729018c1128c747de2891e9e2284616bb2773b8db27684ea127658a05274706fc27006b9226fe810e26ce026126c083d6265113e626089d1525b09a1424e08d72249ed5922449b05c23f4142323d66c012398168023622185233bb589221f1fc421e82cbc21dba33e21b89a862192358f20cdd001209f5c862095c482208cfc252086e9f020452ef71fcd69481f88a60e1f413d501dfeaf6b1df8bd821db97ebd1d9eec041cfaceec1ceaccc41c9b82401bd7173a1b688d7e19d3a8dc19a3b79719a372361931313f1911519b1838238b17c0edac176dceee173fb097173823b117319cfa16db87d516d9da46168b646614e9bf2214e7194f
  | 7, 2 => 0x3ee733033e43a00d3e29e5f33e06d4c33df1af803d79f0be3d6446dd3d0e808a3ccbed2f3c8b15413c3132a73bdd40a63bac22e33b6cdcb23ae77a163acbca7e3a3fb75d398723eb390fc9263900664637c2a592373c43c537235dc337230fee3582d5673575812335541c58354007b03535c06535179ab53516e8f534ee810e341521d8336bcf10334882123347b6d533153461328181fc32806625327e91ab32607e9c30fdb59830be6335309f5c53309e59c23029bc5c2ffba8bc2ff1a14d2fc206492f4f3ae72e06bcc32db8c1c32d88ec4d2d2626e52cd8c6212cc663a72cb4dc712bb7946e2abcd6762a9d14172a7509e22a6d5a422a52b6292a465337
  | 7, 3 => 0x5bff5dc45bd210fe5b5bdba75b2b97465ae63bb05a42c99259d3124059b96e7759b50b9858e63e39588dd5fc57725e5657105f87569d4a9c5670b7aa55601229548979ee5443542b53fe502253f4d42853a6c7425302960f5240eff9520dc3fd51bceae651b27c0b518a81b5517d032a5105728150d3f8895091884c508cb8124ff74e764fbbe0534fa2223c4f29e0d14f10b6a24deb8f024da104644d51dbb64cb0d6d94ca055284c76b6584b96cca04b5bdbda4b01ae4b49c2e741487a7262463e2f8c46250cd245d30e8d45cf858c44902830446036eb43f0d35843c02be1427d6d00421dfd19421a610e41f4a30541c9edef40ab192b404389863fd4d7e6
  | 7, 4 => 0x77f3687c776d562d7675243f755e06ef753cd87c74c31e33743ee0ce740f8717739dd0d7735aef77725d131271b92228716180467154dd3a708c04e0705096567011791f6f81f2e56ec677196ead79656ead52ac6d9071996d5cf94d6cf2dada6ce4cf136cd6c8606bc734426ba53ddb6ac3d55b6ac05b686a91573a6a7398016a05eb4569df90866889e07367886c836747949566dbb40166a7d9e966645d6366545b9665cee4de65a07173653b971b6534f21a6451957a642d229563e67dd563e0daa362e40f5e62ccf2c461ba7c19612176f45fc444005e0501665dc8ebe65d8b50955d2738d75cd78c065cc5affb5cbea7345ca815a85c37febe5c13339a
  | 7, 5 => 0x8e7adc4b8e112fb38de891008d6196138ce575f98cbb457b8c82decf8c5bedf68c3df0498bbbbc3d8b7973b78a9f34e18a6c67b389fbe1cc89c8886b896c9c9e88856b3a88798d7d886a1e11882df26787bc1b07879cb8be86f6840a868e90528643783e857a9b808538d30884ed9e7284e4168c84b16c75848f919483d55b4e83bda70983b1fbbd837e504a83134f6282bdd06b8159c9f08146080f812d36fe806bd0107f34ac6f7ed72b9e7df65ff57d71db577d6d98b07d58310d7d475ee27d3698b97cea26557c35fc257bc7bc8f7b92d5907b694c667b4e07a07b2df68d7ae5581c7a5ea19079f6d08479ae6361786ac26e785591a878273e6278183167
  | 7, 6 => 0xa46ae2b5a454e127a450281ba443ff5ca3d3bf86a3bfc2f4a357bc29a2d4b0bba20951b7a1c4a359a11191f4a00a0aa4a00816c69f55cc2d9e937c8b9e88e1079e57715f9e2165459e176ecb9dbfc3e49d1992669cc7ef319c8707669c115c8e9b69b2ca9b4066ff9a98a4469a8f70539a3e7239999e74a49969f8b9991a769d97acbdb19757991a96ec295d96d95f6596c9855e96b6da3896a41741966adc7196566bc095f926e795c5ea9c958548aa957ed42b94cd206b94c45f1a94c26a9993c9d5c892b9fb5e928f3749912ca47d9126458f9110daea90eb63549066cae3901edd42901b65d28ff1716e8faa386b8f0e14ce8f0439188eec82708eac1c1c
  | 7, 7 => 0xba2a447db9f1baf6b98de3f4b98cfd61b9375b9fb82e4e91b7e78a32b7dea3f0b7a1f54db78e6097b73af671b72c1aa2b6783b91b659775cb63c00ebb56e394bb55bb435b4b86120b44b4698b4098ec8b398956eb3360cd1b335e757b2a2f343b298a124b28eac9cb288bb04b2470776b1e2dbb3b1bad7c1b14d27d4b096b845b0772396aff5525cafaa1dc6afa095e0af6debc9af4c8f80af18598aaf12edf9aee3f1d5ae42d19aad6ea043ad116071aca577b9ac0bd50bac013418abc0a075aba17a17ab983b43ab658904aa2adcf2aa0b4670a95088d8a9430d46a92d13a9a8b2df49a82e5aaba616e4bfa5a74b17a56db6dba51066fda4bc5e18a49e2640
  | 7, 8 => 0xcf007eb0ceb9b6ddce7c4248ce514290ce143b7dcdd53e1bcdb5eb8acdb430fbcd96c8f0cd3d5fe9cd0cb0fbcd0b20feccf611f9cc76e58bcb5fe99bcb503a95c9c41893c9bb2ccdc952a32ec945605bc9288a81c8f6e72fc8cf80afc8bc9a67c7e3b267c7adb006c76de763c731dc37c5fce653c5464492c52ebadcc4a68e92c49de94bc45af3f8c439c78cc3569fdbc31dbbbfc2f55353c2d8d9ffc2c60f4ac19e8ce4c18604b2c1816788c16f202fc16ce0f6c1609695c1275bc5c11c134cc041c7fec03691f8bfec47b6bebb03bdbe86551cbe31eb63bdaed146bd767ab2bd3559e1bd0af0f5bc7877c8bc6a13d8bc42ac35bc2492bebba7e2a8ba9cd7cb
  | 7, 9 => 0xe5cf861ae59e1bbbe53031e4e4e67999e4ae3a4ae49b19a4e4802607e3c85480e358905ce3006fe2e2a40986e29b2344e1e899f6e1c859c1e1776341e0f8803fe0277a65df005d97dedfcd84debbf3e3debad3e1dea25165de6f68a2ddac1979dd5f7297dd4ce9d6dd0386cadcc2863adc9f5b07dbe3fa87dbbbd8b2db6325dcdb57c61adb38df51db33a2eadb2c0f0edaeafa2fda05f54ed9a07129d975f546d9540efed8c49050d82b1f97d7f2c462d7c9d0fdd761f70dd71d3c72d6699a20d654ba97d600ba5dd5fe0f03d53a5323d4faffb6d441a246d43ff3dcd40d082cd3beedddd1d3190cd174ff90d10b98f4cff89383cfcce651cfa4cb5dcf1008b0
  | 7, 10 => 0xfb7b65c8fb4c1dc1fb44f4a7fb449628fa72eb9afa6d2ca9fa5e78defa0eb0fff9ff19d6f9fde3c6f95211d0f905cab7f87f3635f8534844f76ac41ff72cb833f72bad68f6fc1b32f5ef30d3f5d07cd1f5aa601df5a78aebf53ae9b1f51d4c03f477ac21f473714bf469caf3f4119e02f23e4f98f22a66b7f1ee5b8bf0f93e04f0efa983f0befecff08e2ed0f05528faf01e2c64efeb3a30efc8a02fef5f6388eefdf988eee682d4ee9f484bee4424d3ee42a838edf7ac00edb1d2a7ed853575ed828e9eed347e47ec833143ec5cc121ebbf6fd7eb72ee97eb5b6847eab87239ea410a85ea27aeb4e9003228e8bdf12de7c77049e603d098e5fdd998e5e4a01d
  | 7, 11 => 0xffe094c3ff26c921ff17005dfefc7330fedb5971fe2600bafdd56a8efcb73987fca1b367fba17b77
  | 8, 0 => 0x2240676921fceae320d44a1520c162cc209f67771f598dcd1f233dd11dedaf2f1dc4a91f1b5837d81b23c1681aea0a4d1ac0a6871a8e34071a017ca419056fde18d249fc17d0b1b81795e897168f19c1166637bb165c07191499daaf145fd9fd134c04e313172ba712dcf802127e08431203cd3d12034bf411f56dd811aa665d11337061100673930fccaf800f3fa5900f1efb710ebc67fb0e0815b50dd52f760d82bce40c5d09e50a1fa6d609d68ccf089092cb0833f08107a4118e074f616d072f7f9a06a7e25c068a022605dedabf053879fc04f8aa7204d926380449746d03b7b653039fa6b50373a72902aad2c502364b0c011ae94c00e490f200274461
  | 8, 1 => 0x4674aa7a454ab35b4518904744fac76444bce07c44121afd43007ac442b3a25d4273a13c4210a9cf4127055141063c8740fbaa5140c7e70740bb73743ff68f7c3f6bf1183f565a033ef803273eeef4383ea9d6383e95daab3d4653de3c4fa8a53c1a0eb13b7a38d33ae77a163ad1ad2e3ac240543a93fdb63a5d6d8d3958a0f33799a41a378e462f37839df336a4a3bc3674907335a63ddb353ad8eb352c5bc1335439d7326090e231cd2cc2316461b0315793512dbc729b2d8fa4172cfa0dc62c75d4d22b7606152b6edaf1299e18fb294fefd22946da27281f5435264ef7d72629e4ba25050bbd24ebbc02248ae71723ba19b02337f35b22a83ace22628db6
  | 8, 2 => 0x687693c6686b79bd67fd978d67faecc967c38335670c27f966b03c996673a3f365b7cff065a9e55465a3f96a659bd6d4658d4dec64fe0ced63edca6b63e0daa363c0dad362fdb38362c0d36d6256236e623d59bb61ea5a3f61acaf4061aab76f615fcb7160e2837260800df65fe8db155ed814615e10b92b5d9313835d2be6265c435a695be9bf4c5b5f44915ab1743c5998ce0d586cdc5d57d4acff57071c3855eec6f455ca6f1f5531749d54faa4b653064a725169f3c250a5f51e4fb656414f47666b4f23b3f54ef8d9b44e8b04ec4d654bd94d1f0d0a4bc1e32f4b7de2204b68370a4b53c2cf4a3e12424999d4f8493fdda948812873485d33564732c7a1
  | 8, 3 => 0x86ca8c498679d8ee8552cf178529b7e684a4eb0984554d6184515c6283f51b858379858d82912c5381a96b4a81825f168162dfe3814747358059a2527f4e6f717f3218677e66cd0b7df89e587dbe67387d7af2fe7be224367b71e4607b4f81ea7b42f7367a73dcc57a72d5957a4a86af79eac4a47947844077e7dc9d77666fac7665f6b4762e800a7610422375a3384475835276757c98e97506df3b74c2d76b74b531aa748f851c73f5bfea73f2d57473effae773ce2ab6736600f472de8bd9724be98d716e180b703826c06ffad12e6fe334a96fdeeb236efb5b9c6ece9a516e9f6f316d7021b16be756ea6bdfc9916ae51d006a43e06669a020e9687be4eb
  | 8, 4 => 0xa787170ba69ea38aa54897d8a4c18116a46f7ccda4219285a3a5a005a390573ea381d7eaa2dc573ea22ad984a1227608a0cdf1f5a02f27bea01ea3699f1e214a9ea809f79e6b37349e3da5289db428559d9b0b2d9d99e6009d88b8ae9c2db8489b53d3019b2729919af4a6149a6fb1559a6434249a2e810c99f3538199d191d899a889eb988a940b980b9786971d1063971b78fa971b0b0c95cf9faa95beaa3695a5e40294964da393ef512a93ed392e93bd736392e93b1e92e0a5cc92b76c1d926d21cf92239134916cbbed904481bd8f07ff298ed83cbc8e6174548d217f1f8cf9d90f8cbc55858ca426748c564a1f8aebb8cd887fc31787eccaff873a7812
  | 8, 5 => 0xc6961c3bc5d12534c520b378c401c7bcc3c94e1ec397ce49c319c056c28895cfc2838668c23db30dc11ea7c2c0b1d38bc01f313fbffa6377bf932072bf604b5fbf203be4beaa9bedbea0b357be91cc00be46a967bd803bb0bd29a123bc99bf6dbc493651bc1bf5eebb73ec4ebb57e24fbafd5248baf6b536bac7e909ba6412eaba5dd02cb9a9397fb91eec95b8d96746b8c5c946b87c35b6b873dd03b6ad522db68da774b5f3d32ab38e477eb36f1e86b359fd8cb3294770b2840b19b2716118b270e6dfb1c03c6db1b9b89cafe6373aaec60e88aec42586ae13f666adb40031ad2b887facd12ef0ac905a35ac857047ac03c689ab8d39dcab8343f3a7d6ccb2
  | 8, 6 => 0xe39c45fae2b31bb3e2699555e1e9a166e1b418c1e04b7191dff6d8e6dfdc66f4df632782df333469ded08536ddcd5c28dd4e61d9dcdb46dbdcae7700dc730046dbcd82d2db1f1e4fda3bba91d9ce1a0cd980a4dad8bf007fd8a178c2d85ec19bd7a55292d7202886d56ac50dd4e71ac7d4555e61d4289873d4029aa7d3c2bc15d3803890d35e22d2d3360f72d303e22ad2f20251d2ef6187d2cc32a8d220727dd12c9509d0a04b2cd037d80ccfa4eee7cf7e006acf539ec1cf2bfc21cd2c68a3cd087d4bccf7257bccaea0ebcbf8a2e1cbf52518cb078035caff024acaea6e3dcad798a1caa8a944c9ebfcccc9dc7472c949d226c8d4d1d4c7b2b977c712a95c
  | 8, 7 => 0xfb6d6566fad91c3efa7fc083f9cf5244f9305a69f891dd94f7e6f7f4f7965a78f7705476f6ba45b7f6b1a46cf6288c93f617cac1f60d202bf5e2e823f5d284e5f50052a3f4ea3e47f4d53b27f4a87c20f49d0e79f498f3c6f4985f28f4062968f3b5d1abf39a63bcf3481209f284aa95f27bd459f2301733f1551f9cf11ca230f0cb414af0af7675f08bbb4af07ed1b1f023cf4befced22eee9ef714ee48f08aee40ed3bee18f3a5ed529dd5ed407379ed143264ecdca221ec628b55ebd29a6deb9a0147eb94363ceb6e52dfea6b2033ea52f08fe98519f3e955a311e92179cde6ede709e682d354e605e7c2e5b9d19ce5b3348ae4ee52bee48b24f7e3db6be9
  | 8, 8 => 0xff4ee851ff1600c5ff11ddb5fea82cddfe1aa226fdae81a5fbdf11d5fb8c9ad2
  | 9, 0 => 0xd54d50f2b777c4cf8cbb457b6aa6156163e0daa34328eb013d421e4436c21e23343d60ba31caa44b2eaf12402a92cbe415d5932112859ef011f2fca40542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8e1a8ca980800dc45195401001b88a32a80200450dc655004004e228caa008011c35195301001b88a32a80200470d4654c0400
  | 6, 0 => 0x1b80a8a860000150d8054c00006e32a60180000c536015300002380a9aa6000037195300c00006a32a601800011c654c0300001b06c82a60000650c0434c00006c2300a980000d846015300002380a82c6000037019048c00000b2300a9800000a360153000003c6c02a60000164d8054c0000051b00a9800010d36015300001a88c1aa6000072115450c0000091b00a980001cc455143000003c6c02a6000073115450c00004e02a09180000dc054543000000c8c02a6000016118054c0000e622a8a1800010c6510d300
  | 6, 1 => 0x1a8ca9806000047195300c00004e9b00a980000d946015300001306c02a6000047015320c00006c22a0a9800000e460153000001c8c02a6000037019150c000086328869800005d36015300000148c02a6000016518054c0000052300a9800011c0550d300001386c02a6000045195400c00008e02a2a180001843010d300001b8ca9806000045195400c00006a32a601800011c654c030000138caa006000037015048c00008e9b00a9800001236015300002380a81c6000027195300c000086328869800000a46015300
  | 6, 2 => 0x3c8c02a60000260d8054c00008c22a0a980000dc655003000002c4c02a60000620c0434c00000f1300a9800009936015300001b80c8a860000018d8054c00002c1b00a980000dc0541630000238caa006000036119054c0000031300a980000dc054c9300000b04c02a6000035118354c00008e32a80180000d826015300001b8caa006000037195400c00006e0324a180000dc05406300000b06c02a6000047015150c00002a2300a9800011c054c5300001324c02a6000037195300c00008a32a80180000d846015300
  | 6, 3 => 0x1308c02a60000028d8054c0000071300a9800001e36015300001b80a8a86000035118354c00006e03209180000d536015300003988aa286000026518054c00006c2300a9800000646015300001b80a82c6000007918054c00002c2300a98000118464153000002c6c02a6000007918054c00008e02a649800000a360153000003a6c02a60000078d8054c00004c2300a980000dd46015300001b80a80c60000160d8054c0000031b00a980000583601530000238caa0060000304d8054c00004c1b00a9800001636015300
  | 6, 4 => 0x32300a9800009c05454300000b08c02a6000036098054c000060a300a980000d846015300001b8caa006000037015048c00004c2300a9800011c05416300
  | 7, 0 => 0xc00001b00a900000000390d200000000000000200000c030480000001a86a9000000000000001000000901c4000000000000008000000000000800000000000100000802284000000058054800000000000000800000545420000000000000040000094254800000000000000800000290d2000000000000004000000000000c000000c0a900000000000000300000c02124000000058054800000002405100000006111520000000600a840000001180548000000000000008000000000001
  | 7, 1 => 0xc022a400000000000000c00000b20a90000000055002000000000000002000000000000c000002a05100000000550d200000008c1aa400000000000000400000000000100000000000010000064804400000000a0388000000000000018000046015200000000a82440000000000000040000000000008000000000000000000000000400001180548000000014071000000046015200000000000000400000000000040000000000008000000000003000000502c40000000c0048800000022a801000000000000001
  | 7, 2 => 0x40000180454800000000000000000006010c200000000a990400000000000000c000032a801000000046015200000008aa284000000054434800000000000000800000540e200000000b02a400000000000000c000001462900000000485420000000c002c40000000060088000000000000010000000000002000000a81c400000000000000400000324a1000000063109200000000a814400000019540080000001b28a100000000000000200000000000060000000000000000022a0b1000000000000001
  | 7, 3 => 0x8aa284000000000000008000021886900000000490d20000000c018a400000011800880000000a8071000000036015200000000000000200000d80548000000308849000000036015200000006c02a40000000d800880000002300a9000000036015200000002a004400000000000000c000000c6490000000364152000000000000004000000000000c000000000000800000000000100000c421a40000000d805480000002300a900000003601520000000050a8400000000e3148000000000000008000061416200
  | 7, 4 => 0x6000011530080000000040b1000000000000001000006a1aa400000001203880000002300a90000000000000010000000000006000000000000c00000240b1000000005015200000000a8a8400000018032480000002300a9000000000000001000000000000400001883548000000000000008000000000001000008c02a400000000000000400001b00a900000000480a200000000a8a84000000000000004000002a629000000040101200000004002a400000011805480000000000000080000150c8200
  | 7, 5 => 0x8c02a40000000c90588000000000000008000000000003000008c1aa40000000000000040000000000010000026015200000000320040000000194508000000000000010000000000000000000a824400000001530080000000000708000000000000020000000000000000000000000c0000004609000000046015200000000a82440000000c4314800000000000001000000000000100000c021a400000000000000800000246410000000400c9200000002a18a400000000000000400002300a9000000006412200
  | 7, 6 => 0x2000000000000800002300a90000000000000030000000000006000000000000000001b00a900000000000000100000c21aa400000019443480000000000000080000018c120000000c282c4000000180430800000018086900000000000000300000000000060000012150800000000000001000000181620000000c002c400000000600880000001b00a9000000000000003000000c928400000000000000400001b20910000000655002000000000000002000000000000c0000024629000000046015200
  | 7, 7 => 0x502a400000008120080000000280a900000000000000100000c01924000000000000004000021886900000004540e2000000000000002000000000000c000000000000800000501520000000c01aa400000005515080000002000b100000000000000300000000000020000000000008000022a05100000000000000100000c2a10400000011800880000000000000080000654c020000000c2212400000000000000c00001b00a9000000036002200000000000000200000191508000000188629000000000000003
  | 7, 8 => 0xca98040000000580548000000000000008000001900200000000ca28400000000000000c00002300a900000004601520000000c021a40000000000000040000000000010000030416200000002008240000000c0018800000000000001000000000000300000000000000000115054800000000000000800000540e20000000c282c400000000000000400000040b10000000064122000000000000006000000000000400000000000100000300c9200000000000000400000000000000000200609000000026015200
  | 7, 9 => 0x62180400000018435480000002300a9000000005454200000000000000000000000000000000308869000000000000003000000000000600000190388000000014011000000000000003000008c02a400000001a150800000000c0b10000000000000020000000000000000001935080000001b0429000000061508200000006c02a4000000000000004000022a2a1000000000000000000000000000400000000000040000000000010000000000002000006c02a400000000235480000002300a9000000000000003
  | 7, 10 => 0x60182400000000000000800000000000100000038c9200000000000000600000551508000000000000008000040016200000000902a400000000000000c000000000000800003001620000000ca21a400000000000000400001920510000000018d52000000000000002000000000000800000000000180000000000000000000000000000000000000c0000188629000000000000001000000000000400001180548000000000000018000006454200000008a82440000001803248000000000000018000003802200
  | 7, 11 => 0xc41aa400000000000000000002006a90000000000000010000042908400000000000000000001b00a9000000000000003000000a9924000000054008800000000000000800000180e2000000000000002000018505880000001b00a9000000000000001000000c824400000011805480000001b0209000000000000001000006c12a400000000000000400002300a90000000204802000000000000006000000000000000000340a9000000026015200000000301440000001940188000000218869000000000000002
  | 7, 12 => 0x20000000000008000002c6a9000000000000003000000900440000000543248000000210849000000060105200000000000000400000d805480000000000000080000029002000000000000000000000000000000000000000000000654c0200000000a80c4000000058054800000000000001000000000e100000000000000200001804348000000032091000000000000003000000000000600001190548000000080209000000000000001000006000c400000000000000c0000000000008000000000001
  | 7, 13 => 0xc8a840000000000000080000014609000000003816200000000001c2000000188414800000020882900000000080e20000000000000040000012324800000000c0110000000000000030000000000004000009805480000000000000080000028162000000000000004000000000000400000320710000000000000000000005004400000018c41480000001320a90000000068542000000000000004000010003880000001b2801000000000000001000000c9a840000000c0304800000030a84100000000090d200
  | 7, 14 => 0xc002c400000001a05480000001300a900000000180a20000000ca00c4000000118054800000000000000800000000000100000800a8400000000000000c000002a0b1000000036015200000006a180400000001a0548000000000000018000026015200000000321a400000018425480000000000000080000000000030000007182400000001201880000000000000180000350d5200000006002c40000001944348000000000000000000032002200000000000000200001844348000000000000010000000000003
  | 7, 15 => 0x100048800000000000000800001601520000000c41aa4000000006320800000002c2a1000000006454200000004290840000000000000000000000000008000063115200000002a004400000000000000000003006a90000000300d5200000000301c400000018505880000000000000180000460d520000000030044000000118054800000002a6090000000360152000000042908400000000000000c00000000000180000654022000000064990400000000000000400000000000080000008c5200
  | 7, 16 => 0x600000c03048000000200071000000000000002000000318a400000001205880000001300a900000003000e200000006c1024000000012008800000000000000800000000e1000000000000004000010842480000003008290000000000000030000005200400000000000000400002300a9000000000000002000000a80c400000000000000400000a8609000000016015200000000000000600000c002880000001b00a9000000000000003000008021a40000000000000000000032091000000005406200
  | 7, 17 => 0x702c40000000000000040000310829000000046015200000008220a40000000000000000000000000018000000000001000004c02a400000000a05880000000000000100000360152000000000000002000000000000c0000000000000000000000001000000000000600000d80548000000000000010000002816200000006c02a400000000000000400002006410000000048c1200000000000000200001884348000000034601000000062115200000008001c400000010d0588000000032071000000000000003
  | 7, 18 => 0xc00003000b10000000000000020000000000002000009425480000002002a100000003601520000000000000040000000000000000002a0b1000000060109200000000000000200000d430080000003088a900000003005420000000c212a400000000a35480000003188a9000000000000003000000000000200000150588000000034801000000004806200000008018a40000000c805880000001b22a1000000046015200000000000000400001844348000000000000010000000000002
  | 7, 19 => 0x4000000000000c00000000000000000054d52000000080024400000018c454800000030062900000003010d200000000501c4000000000000000000002c2a100000000645420000000c622a40000000d805480000001800910000000600d52000000000000000000000000000c0000000000010000000000003000000000000200000d80548000000000000010000000000003000006c02a4000000098054800000032a01100000003141620000000649904000000100450800000001c6a9000000016015200
  | 7, 20 => 0x2000001500880000001b00a90000000300c82000000000000002000001903880000000000000180000150d5200000000000000400000000000080000000000000000000000002000000000000000000d805480000000240b10000000610d5200000006001c4000000000000004000002a051000000000000001000000000000200000d805480000000000000080000000000030000042990400000000000000400001b00a9000000045402200000006001440000001884548000000000000018000036015200
  | 7, 21 => 0x400000d8054800000022a0310000000300c52000000000000000000001235480000001b00a90000000324c82000000000000004000000000000400000326a100000000000000200000c421a40000000980548000000000000008000000000003000008c02a400000000a15080000003088a9000000060115200000000000000600000000384000000000000018000065500200000006c02a400000000000000400001300a9000000000000001000000a81c400000001a30080000003108a9000000060016200
  | 7, 22 => 0x2008090000000455142000000000000006000001a400800000031a0b100000000000000300000c018a400000000e150800000032a601000000000000003
  | 8, 0 => 0x4840000000000000180000000000030000000000002000000000000c00000000000100000000000010000000000004000000021440000000000908000000000000020000000000006000000001840000000006a0800000000000003000000000c2000000000314400000000020080000000000000200000000000020000000150400000000000001800000000000200000000000040000000048400000000000000800000000000300000000000060000000048400000000000000000000000a100
  | 8, 1 => 0x2a200000000005440000000000b0800000000012100000000000c20000000003044000000000000000000000000002000000001c20000000000284000000000000010000000000000000000020820000000004244000000000000008000000105100000000001c2000000000400400000000000001800000010c100000000000000200000000000080000000600800000000000002000000000000200000000284000000000800800000000002100000000000000400000003144000000000000018000000041100
  | 8, 2 => 0x12a2000000000000000000000009080000000000000100000000000020000000400400000000000000800000000a10000000001aa200000000035040000000000000080000000c510000000000000000000000000004000000000000000000001510000000000a82000000000304400000000000000000000000e100000000000000400000000000080000000000008000000000003000000002a200000000001840000000000000080000000841000000000000006000000000000c0000000000010000000104100
  | 8, 3 => 0xa820000000004244000000000000008000000000002000000000000200000000544000000000000000000000114100000000000420000000004144000000000000018000000000001000000000000400000000000040000000848800000000000000000000012820000000003004000000000000008000000000002000000002c20000000000000080000000000018000000014100000000000000000000000000080000000070800000000000001000000008220000000000000080000000000010000000000000
  | 8, 4 => 0x6000000000000000000006488000000000000000000000024200000000000840000000002a88000000000000030000000000002000000000000c00000008408000000000061000000000004200000000000000800000000000080000000021000000000108200000000000840000000008a88000000000541000000000000000000000041040000000004288000000000121000000000000006000000032040000000004208000000000000010000000000006000000003840000000000b0800000000000003
  | 8, 5 => 0x19020000000000000080000000000010000000054100000000000420000000000504000000000808800000000000001000000000000400000000000000000000070800000000100100000000000c20000000000000040000000200800000000000000000000018220000000003004000000000000008000000095100000000000c200000000000000c000000000000800000000610000000000000000000000000004000000060080000000000a10000000001a8200000000035440000000000000080000000c0100
  | 8, 6 => 0x19220000000004004000000000640800000000015100000000000000000000000000080000000000000000000000003000000000000600000000000040000000000018000000002100000000021a20000000000000040000000000000000000100100000000020020000000000084000000000840800000000002100000000000000400000000000040000000010800000000015100000000002c20000000004504000000000000018000000002100000000002a200000000000000c0000000070800000000000001
  | 8, 7 => 0x20000000018400000000000000800000008110000000000a820000000000484000000000000008000000006100000000001c2000000000154400000000000000000000000610000000000a820000000000084000000000010800000000012100000000002c2000000000018400000000000000800000000a100000000000000600000000584000000000070800000000016100000000020020000000000000000000000010800000000006100000000020220000000001504000000000000018000000094100
  | 8, 8 => 0x4000000000000800000000b0800000000054100000000021a200000000040040000000000000080000000000000000000000006000000040040000000000b0800000000000003000000010a200000000000000400000000308000000000541000000000128200000000040040000000008088000000000161000000000200200000000000000c00000000000080000000c0100000000000c200000000020040000000000a8800000000000001000000020020000000000584000000000000010000000114100
  | 8, 9 => 0x40000000058400000000000000000000010d1000000000200200000000000000800000006288000000000000030000000200200000000032440000000000908000000000c91000000000188200000000000000000000000b08000000000000030000000000006000000000000800000000a08000000000c01000000000200200000000005840000000000000180000000000030000000000002000000005840000000008408000000000000000000000180200000000000000c00000002a88000000000c0100
  | 8, 10 => 0xc200000000030040000000000b080000000000000000000000000020000000018400000000000001000000010810000000001802000000000000008000000000000000000000e1000000000000000000000043040000000008008000000000c01000000000024200000000000000400000000b080000000008110000000000000020000000214400000000000001000000000a100000000000420000000000000080000000050800000000016100000000000420000000000000000000000000000000000002100
  | 8, 11 => 0x20000000000008000000060080000000000e1000000000014200000000004840000000000000080000000000030000000000002000000000000c000000000001800000000e100000000001c200000000000000800000000000000000001041000000000000002000000000000400000006008000000000c91000000000014200000000000000c00000004a080000000001510000000000000040000000300400000000000000000000000000300000001002000000000028400000000000000000000000a100
  | 8, 12 => 0x60000000454400000000000001000000000a100000000018820000000000084000000000000018000000012100000000000000600000000000080000000000008000000000003000000021a20000000000000040000000800800000000015100000000000c20000000000000040000000000010000000000003000000018020000000003004000000000800800000000000002000000000000000000002544000000000010800000000015100000000002a20000000000000040000000000018000000054100
  | 8, 13 => 0x484000000000070800000000015100000000000000000000000000040000000070800000000000000000000002420000000000284000000000090800000000000001000000000000600000000384000000000050800000000006100000000008020000000003004000000000050800000000000001000000010a2000000000038400000000000000000000000000300000000a82000000000028400000000005080000000000000000000000a8200000000035440000000000b0800000000054100
  | 8, 14 => 0x4000000005440000000000000080000000541000000000000002000000000000800000006408000000001051000000000190200000000005440000000006288000000000000030000000200200000000000000400000002a080000000010c1000000000014200000000005440000000000708000000000000010000000000002000000020040000000004088000000000151000000000082200000000000000c00000000a8800000000080100000000001420000000000384000000000050800000000016100
  | 8, 15 => 0x2a200000000000000c00000000a8800000000000003000000000000000000001504000000000090800000000000002000000002420000000000000000000000600800000000000001000000002c200000000015040000000000308000000000d5100000000000c200000000003840000000000000080000000021000000000182200000000005440000000000000100000000000010000000000002000000015040000000000000180000000c0100000000000000200000004544000000000070800000000000003
  | 8, 16 => 0x6000000000000800000002a0800000000012100000000022a20000000003104000000000000000000000012100
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_336 : ∀ i, 336 ≤ i → i < 343 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 336 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 343 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336)))))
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
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1133 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 1120 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1133 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544)))))) (range_split (range_split (range_split (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)) (range_split (range_split z7_624 z7_640) (range_split z7_656 (range_split z7_672 z7_688)))) (range_split (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 (range_split z7_816 z7_832))))) (range_split (range_split (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896)) (range_split (range_split z7_912 z7_928) (range_split z7_944 (range_split z7_960 z7_976)))) (range_split (range_split (range_split z7_992 z7_1008) (range_split z7_1024 z7_1040)) (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120)))))))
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
private theorem z8_704 : ∀ i, 704 ≤ i → i < 707 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 704 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 707 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336))))) (range_split (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416))) (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512)))) (range_split (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split z8_576 (range_split z8_592 z8_608))) (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split z8_672 (range_split z8_688 z8_704))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 46 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 46 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340266728945372189242524222035935100928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [11, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [16, 13]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110725__k11_aux

theorem PEqualNP.Outside.V_meta_110725__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266728945372189242524222035935100928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266728945372189242524222035935100928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110725__k11_aux.upper, PEqualNP.Outside.V_meta_110725__k11_aux.lower⟩
