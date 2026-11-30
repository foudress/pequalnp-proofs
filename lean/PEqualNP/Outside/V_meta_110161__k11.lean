import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110161__k11_aux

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
def goal_116 : Nat := 0xffffffffffff0000f0f0000000000000ffffffffffff0000f0f0000000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffffff0000ff00000000000000ffffffffffff0000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffffffff88008800aa00aa0000000000ffffffff88008800aa00aa0000000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffffffc0c0f0f0000000000000ffffffffffffc0c0f0f0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffff0000ff00aa0000000000ffffffffffff0000ff00aa0000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffffff0000fff0000000000000ffffffffffff0000fff0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffc8c0c8c0aa00aa0000000000ffffffffc8c0c8c0aa00aa0000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffff8800ff00aa0000000000ffffffffffff8800ff00aa0000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffff0000fff0aa0000000000ffffffffffff0000fff0aa0000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffffc0c0fff0000000000000ffffffffffffc0c0fff0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffc8c0fff0aa0000000000ffffffffffffc8c0fff0aa0000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_116
def pairsG : List (Nat × Nat) := [(16, 80), (20, 52), (20, 84), (32, 96), (36, 52), (36, 100), (48, 52), (48, 112), (64, 80), (64, 96), (68, 84), (68, 100)]
def r1sG : List Nat := [16, 20, 20, 32, 36, 36, 48, 48, 64, 64, 68, 68]
def r2sG : List Nat := [80, 52, 84, 96, 52, 100, 52, 112, 80, 96, 84, 100]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74853297446992, 74921748484192]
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
  | 0, 0 => 0xf80c7c36f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafa5d7c76fad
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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

def isoMv_120 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_iso isoMv_120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116

namespace S_107
def pairsG : List (Nat × Nat) := [(9, 41), (11, 43), (11, 75), (32, 96), (33, 41), (33, 97), (34, 98), (35, 43), (35, 99), (40, 41), (40, 104), (42, 43), (42, 106), (64, 96), (65, 97), (66, 98), (67, 75), (67, 99), (72, 104), (73, 75), (73, 105), (74, 75), (74, 106)]
def r1sG : List Nat := [9, 11, 11, 32, 33, 33, 34, 35, 35, 40, 40, 42, 42, 64, 65, 66, 67, 67, 72, 73, 73, 74, 74]
def r2sG : List Nat := [41, 43, 75, 96, 41, 97, 98, 43, 99, 41, 104, 43, 106, 96, 97, 98, 75, 99, 104, 75, 105, 75, 106]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [73817792391520, 38531280625705]
def xsM : List Nat := roots_107.map (· &&& dom_107)
def goalM : Nat := goal_107 &&& dom_107
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb21bdc1b
  | 5, 0 => 0xd9cde658
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f0000000f0000000f00a0a00000a0a00000a0a00000a0af0f0000000000000f0f00000000c0c00000c0c00000c0c00000c0ca0000000a0000000a0000000a00f0f00000f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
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
  | 0, 0 => 0x3e0f039b41b7003ff18e6718c0003ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8f4bbb4bb7adfff7ae6719c854bfff56c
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

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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

namespace S_118
def pairsG : List (Nat × Nat) := [(6, 70), (16, 80), (18, 82), (20, 52), (20, 84), (22, 54), (22, 86), (32, 96), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (48, 52), (48, 112), (50, 54), (50, 114), (64, 80), (64, 96), (66, 70), (66, 82), (66, 98), (68, 70), (68, 84), (68, 100)]
def r1sG : List Nat := [6, 16, 18, 20, 20, 22, 22, 32, 34, 36, 36, 38, 38, 48, 48, 50, 50, 64, 64, 66, 66, 66, 68, 68, 68]
def r2sG : List Nat := [70, 80, 82, 52, 84, 54, 86, 96, 98, 52, 100, 54, 102, 52, 112, 54, 114, 80, 96, 70, 82, 98, 70, 84, 100]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [72662897680464, 72663099002950, 72731349890144, 74853331125840, 72783157933136, 41877044744244]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2fd7830
  | 5, 0 => 0xe7fc9dafa7c324640acab954083fb1d3
  | 6, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00ab40014001400140014001400140014220022002200220022002200220022000055000000550000005500000055aa00aa0000000000aa00aa0000000154000001540000015400000154000280028002000200028002800200020550055005500550000000000000000
  | 0, 1 => 0x28002800280028002800280028002d50055004400440055005500440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x325905832605732655365405
  | 6, 0, 0 => 0x326505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff0079e47332cbfe1f8100ffc000781f8003cc3fe0000
  | 0, 1 => 0x7fc30c39ffe5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5514722f9e4f332cb6c158192ffd424fa9fa917cd3ff55d7
  | 0, 1 => 0x6e830d7dffed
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
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd7cad21ba2c26e8c72717b5f0fcc1fc5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_116 roots_116 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 7 := by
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

theorem low_118 : Lower dom_118 roots_118 goal_118 7 := S_118.noCircuit

theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2020202020202020202020202020202, 40, 41)] (by decide +kernel) (by decide +kernel) low_120

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 48, 52)] (by decide +kernel) (by decide +kernel) low_120

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000f0f00000f0f0, 66, 70)] (by decide +kernel) (by decide +kernel) low_107

namespace S_123
def pairsG : List (Nat × Nat) := [(9, 41), (11, 43), (11, 75), (16, 80), (17, 81), (18, 82), (19, 83), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 96), (33, 41), (33, 97), (34, 98), (35, 43), (35, 99), (40, 41), (40, 56), (40, 104), (42, 43), (42, 58), (42, 106), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (64, 80), (64, 96), (65, 81), (65, 97), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105), (74, 75), (74, 90), (74, 106)]
def r1sG : List Nat := [9, 11, 11, 16, 17, 18, 19, 24, 24, 25, 25, 26, 26, 27, 27, 32, 33, 33, 34, 35, 35, 40, 40, 40, 42, 42, 42, 48, 48, 49, 49, 50, 50, 51, 51, 64, 64, 65, 65, 66, 66, 67, 67, 67, 72, 72, 73, 73, 73, 74, 74, 74]
def r2sG : List Nat := [41, 43, 75, 80, 81, 82, 83, 56, 88, 57, 89, 58, 90, 59, 91, 96, 41, 97, 98, 43, 99, 41, 56, 104, 43, 58, 106, 56, 112, 57, 113, 58, 114, 59, 115, 80, 96, 81, 97, 82, 98, 75, 83, 99, 88, 104, 75, 89, 105, 75, 90, 106]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [73886778085472, 81476237942864, 46399660707896, 80372431479376, 73886780303712, 73784101523531]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc7361e66
  | 6, 0 => 0xe8ecd955d717d1f4569c0c2d41e4e9c0
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0fc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00f000f000f000f000f000f000f000ff0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000c000c000f000f000c000c00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0000000000000000f0f0f0f0f0f0f0ff000f000f000f000f000f000f000f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0xa438106943861638617064361506
  | 7, 0, 0 => 0x4386106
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
  | 0, 0 => 0xffff800007fffe0f87871c786600ffff81f807800007ffff800000007f8007ff8e000007e078061ce66601b6657ffff800000000
  | 0, 1 => 0xe0f87fffff86600007ffffffffff00007e07f87
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d6a80000557ce4f87871c786600dfd5016807892957ffffaa83494affa407ff8f6202afe97a873ce66613b6657ffffd5496d57c
  | 0, 1 => 0xf6fd7fffffae700002ab692a83ff202afe97f87
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 5, 0 => 0xe02d6806
  | 6, 0 => 0xcd1a0691c71ce7d4c2852d109f9a64967dacd9be61c9809d60d528e8595bf14b530637b920203355
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x9a145
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 2 => checkCutEntry dom_107 roots_107 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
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
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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

namespace S_125
def pairsG : List (Nat × Nat) := [(9, 41), (13, 45), (16, 80), (17, 81), (20, 52), (20, 84), (21, 53), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 96), (33, 41), (33, 97), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (40, 41), (40, 56), (40, 104), (44, 45), (44, 60), (44, 108), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (64, 80), (64, 96), (65, 81), (65, 97), (68, 84), (68, 100), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109)]
def r1sG : List Nat := [9, 13, 16, 17, 20, 20, 21, 21, 24, 24, 25, 25, 28, 28, 29, 29, 32, 33, 33, 36, 36, 37, 37, 37, 40, 40, 40, 44, 44, 44, 48, 48, 48, 49, 49, 49, 64, 64, 65, 65, 68, 68, 69, 69, 72, 72, 73, 73, 76, 76, 77, 77]
def r2sG : List Nat := [41, 45, 80, 81, 52, 84, 53, 85, 56, 88, 57, 89, 60, 92, 61, 93, 96, 41, 97, 52, 100, 45, 53, 101, 41, 56, 104, 45, 60, 108, 52, 56, 112, 53, 57, 113, 80, 96, 81, 97, 84, 100, 85, 101, 88, 104, 89, 105, 92, 108, 93, 109]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [75957120819280, 48709713350752, 54065672497464, 54207271489632, 83683767050576, 80372350334032]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xd61221bdce189fc0b1faa86dab927ca7a22344f85ee3a7ef159f1e9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccc0c0c0c0c0c0c0c22222222222222222222222222222222cccccccc00000000cccccccc000000033332222333322223333222233332222cccc0000cccc0000cccc0000cccc00033003300330033003300330033003300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333333330000000000000000
  | 0, 1 => 0x333300003333000033330000333300000000cccccccc00000000cccccccf33333333333333333003300330033000000000000000000cccccccccccccccf3333333333333332222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5216c063216b0653a16069532166532180653276065432106
  | 7, 0, 0 => 0x5321606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff038f8f0f2cccce00e6cccb0000fffff0000ccccfc0e6ffff0000fc000fffcff0003f00ff03f0f0038f8f0f2ffff000000000
  | 0, 1 => 0xffff03fff0003ffff00000ffffffff03f00ff030000fffffffffffffe00e6cccb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffb7cfdfafecccce09e6cccbaaaafffff5553ddddfdbeeffff5555fd248fffcff004bf22ff03f0f0278f8f0f2ffff92495aaac
  | 0, 1 => 0xaaaa02db70003555500000aaacffffdbfb7ffaf00006db6a5553fffff2df7eeef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
  | 5, 0 => 0x62bf36f6
  | 6, 0 => 0xeeaae7c2e15f7ebec3e03a50b31c75feaed23dd28b63455073bf584e328aca9e1cc4b5b913568186
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x25492
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55005500550055005500550055005500, 48, 56)] (by decide +kernel) (by decide +kernel) low_118

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (9, 41), (11, 43), (11, 75), (13, 45), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 41), (33, 97), (34, 98), (35, 43), (35, 99), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 41), (40, 56), (40, 104), (42, 43), (42, 58), (42, 106), (44, 45), (44, 60), (44, 108), (46, 47), (46, 62), (46, 110), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 80), (64, 96), (65, 81), (65, 97), (66, 70), (66, 82), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (68, 70), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105), (74, 75), (74, 78), (74, 90), (74, 106), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109)]
def r1sG : List Nat := [6, 7, 9, 11, 11, 13, 14, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 33, 34, 35, 35, 36, 36, 37, 37, 37, 38, 38, 39, 39, 39, 40, 40, 40, 42, 42, 42, 44, 44, 44, 46, 46, 46, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 67, 68, 68, 68, 69, 69, 69, 72, 72, 73, 73, 73, 74, 74, 74, 74, 76, 76, 76, 77, 77, 77]
def r2sG : List Nat := [70, 71, 41, 43, 75, 45, 78, 47, 79, 80, 81, 82, 83, 52, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 41, 97, 98, 43, 99, 52, 100, 45, 53, 101, 54, 102, 47, 55, 103, 41, 56, 104, 43, 58, 106, 45, 60, 108, 47, 62, 110, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 80, 96, 81, 97, 70, 82, 98, 71, 75, 83, 99, 70, 84, 100, 71, 85, 101, 88, 104, 75, 89, 105, 75, 78, 90, 106, 78, 92, 108, 79, 93, 109]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [56243725422644, 50711925319721, 81497780791627, 54065706183480, 84881961472096, 73801282113607, 84861210288169, 41013165639264, 84796314509393, 43015392285748, 73835641851974, 84787724699216, 81561953708384, 56273319242040, 80475326919776, 84796314771537, 84787607258704, 50711973417016, 43015226482985, 40807613293097, 80372381922384, 84830422585440]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 4
  | 6 => 134
  | 7 => 836
  | 8 => 517
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd5f768d5b3e3f6589e28985f1d281a3c
  | 6, 0 => 0x7b9672c27abdd54471de0502703ddb966fb00c236f8505336ef49c936e96e2516e0e06ee6742f09e65b1c75f62f87f2861190ac95db7610e5c0c814d5b8844e5597f1330594311d456594c9c565162f84f87a9514a251640494a9b8348599ce04267b6d241c463bd41b9bd14410d2739406d34f53cac987d3c79ee663ae6a3e93acdbf393a2937e638028fc73701c3713512a0e431e1b69f3070743330331c872fc39c5c2fb5c3b12db3087c29001aec2811a3c326d7f3bb23ff7aec2073550b1e59c2781b170dd219be66e219513bd017376304168247c7150b290b1219b4431071c0e00e5d01b60db029df0b364cf7068b6eee05b96dd701ec086f00fd2301
  | 6, 1 => 0xf252d971f1ca006eef5bb779ec0c95a4ebc75e12ea458708e8b85151e7a6e098e59ce5cce5408967e34db345df4548b4df17760eddbc1001dcf0a085dacce8dcd867de77d4818c7bd341098fd3310f6fd25b9705d240e5b3cefa1eebcdda77a4c9f92327c6798274c2c06c11c0662217bf8d8499bf71a1f9be43a54ebb48a983b9d26644b6ef4b12b47fbb78b2b60bc7b0977c42aec49d23ab1af015a9bf6b2ca55a897ca3a60817a058d654a01e92219fb81be29ca120499bac5bda9b41eb6b960ba72e949d63f893f1777f93a5e6349354430f925ca032915396898cdb9e1986cacc088580cc98840586cc83c78824816d3e2a7efa5e287d5ceba47bb21fd5
  | 6, 2 => 0xfd98077dfaaa03b7fa451e10f82212e5f5fe0fe4f2c731c9
  | 7, 0 => 0x11614ffe110d860010d0e74110c2f505106f59aa0ff491300f9d2ef00f951dac0f4dab8f0f1efc4f0e9ae28d0e7231730e3a65150e150fb00dcd9cad0d4999a70ce2456e0c902a490c5d80320c495abd0c3a54940c09eee00bec25030b9faaee0b7defd80b4428630b37ca880af91c830aef4fad0ab151050a731c6f0a35e04f0a16031a0a03363809ff173d09fcc31209928d3a093394830877477e07df2d3d07b3f6a507a8ba9d0781f07a0703f3cf067e8d70065386dd064eee3f05d95f52055a94d30534315804f632b004daee2e049e4094044817e303688d6502bd11b1029be8b601ee28b0019d61e401701e9d01520e1400bd33700033d29f0016ae53
  | 7, 1 => 0x255ab8c62507996624cb278a2490f63623daaaca22b8d01121b89a86214d3cad21491ba6213c928e212b7e1e20ae554020784d89204dcd232040fe8020173dd7200418631f83d1e61f0aba111e6a217b1e0eed781df8bd821caf01861c71e4881c1b4f211be5404a1be289bb1bce40da1bbca6341b5f839e1ae3db2919832d15185335d2179f56e0178e88c9174963751706bbbc16f9ee24169a057a16672ff0166030cc1651f184163e723d162a77ff15e1007b15c215b0155b231b1513d52b14e9bf22148683bf144c3f8c14415da4143a56b413b0aa6913a74aa01385109f137d159a12e3be4f124b489e1239ed7c1218da5a1218943111afeca811a7f589
  | 7, 2 => 0x351685cc34f5a8ff34ee45df34dbcbf634ceb49e346607f8343c79b933dabf4633d488923375498133444f0033153461328181fc327dfa05318250eb30fc9c9530ea050630be63352fbed9f72fa77c282f54374e2f3605002edc79862ea2529b2dfeff862dba14ed2d72c6fd2cf7359b2cc663a72cb0f75e2c5fa0942c11c3112bf013192bba257a2ba9d5592b92157d2b895bc02b87e9732b2f50872b00135a2a79db8b29e3487529ce02d529a0a3a42962a4fc295b615628e7344628c575b728b48a2f28b46a212853830228453d9727daf61927a6ab2b279c0d672773b8db275e02f4273ffb7f27085b0226b72d6c2686edaf263cde682634f4c426041914
  | 7, 3 => 0x4c430bcc4b8650974b5bdbda4b4d97c54afb74aa4ac5b9a74aa28d594aa167104a77870c49a8dea7498de1cf48fb6fdc48471d164800f8fb47c2e0ae476eb6fa46250cd24612929c45d495dc45553f884434ab20434e2aa4428bfec1426d23c9426a40324234e4024208250f41fd432741ee1c4e41c196ce417fc09440a42f694077b8d43fd212853f939def3f8a892c3f77bde43f67d1eb3f674cd43f61959f3ea0d5ee3e0eeced3d3953f53d2edc593ced208a3c766e513af7f12a3a6dfa2b3a64419f39ac2e7f399419c3390d6cb538b4604b389ff05238552e72385043c438087fa737b3f192377e35a0371bbcba36c9134d367d70b23674f5543652973f
  | 7, 4 => 0x62fa3f29623649a86221ed7b61ecd3a161b05537615a61ae612176f460c2b5c860b4ef9f5ff631175ed23b835ec9502f5e79d2f75e7334735e1f4b115d94d62e5c8a03075c851c6a5c6f06355c5e381e5beaa7ec5bce6d9b5bbae5095b2f385c5a9eb6445a9addfb5a91c5055a2ad2705a25d20559b96e77593190ac58f7d6e858b8d074587d303457b3b768577b60b056cf2e8f56706fb255645e6454f92f2554d6a6b054c4408554afdd6d54adaf9553fe5022539f99d6530a146a52b2bba4528bda6c5127d968511e4df0510e3f3a50216f3b4f9b58fd4f902fbe4f475a144f0922304ee0a3f94ed3e7264e13becf4d974eeb4d9065bf4d2da6704c940c4e
  | 7, 5 => 0x75220ce474e005d27487145074569684742d5f6d73dba24373c7988b738999e37375947c737288607353198472e9199272dac8d2721be5d971bc317e71bb686171865e397165b75e713c407e712f4fe970e76e86708c04e0706079157047e444702172806e9fc14b6e354fdb6e295eb96dd17aba6d2332576cf2899a6ce793366c84b2156c1996f76c11d7556b47c2456b3c4b4b6b34f9f16b2507356b1610486b12ba756aeacc3e6acca3e36a3df4676a2a681b6a09992e69c0783c69944ca76937a9b768f20d47685cccf86768140267479495670e1cb866ad9f40668ca77765f7add96546d6d46526cf0a646f49c663f6989a63da696663686534630f3999
  | 7, 6 => 0x88eb1ddf884a06e7880948ff875bae1686d2dcde86815118864f6fe98639d35d861c2e0f85c8c2718505c93884f4cfc884eed7ce849f6e4b84948c63848f9194847892e484634d4483631c4282ee6445828bbd5d82649a208259ad8b8150ff1980fa3ff280dbab6280b0623380a42742809451947ffcc4f07f6643967f570ff07ebd748f7ea82eef7e9d75847e01dd267dd44e6d7dc3de7e7d0d2faf7c4de4f57c0960437b6994847b3c80897b2246947b205a2c7b0f8c157b0c71ee7afe81e179f31e1879bc33b4796f7775794318fc79166a9a78dc266778bfda4378a437e778804a33786ac26e76f257057664c19b76382ba3761b00327603029975b65fd3
  | 7, 7 => 0x9afabf3e9add7a5d9a552cae9a3e72399a1ae87b99f2fabf99dcb4f399d4205d99d39a8b9997dd09992c23bd9907b8ee98c009e3981c1dba97826af9975b89c197558bde971b8fdd96c848689669c25c96673857965f42d896482b6395e6026195c3dd1094b45690943b823793fd4e3493e5cbe99304209c923a28c491f8e42991efb2f691d10b0191c74ca491a1805b91a06b6c91922c24917a4b4e913b183990fc68cc901e67d38fe0a3e08f9568fc8f8198448f7116658f4736618f2421718ef38f198ec54b3f8db848208d32f1478cd964bb8ca18a9e8c1c911a8be6761c8bd4864e8b26a4c38aa5a0ec8a3541e589b5f81089a68d6f892ffc6e89087250
  | 7, 8 => 0xafa095e0af9c5338af750a15af6debc9aee092f6ae46bcf3adf88a58ade04cb2adc1bc9cadbe34a5ac65e7a8ac5bd2c7ab192b4baa991a96a9ff5d3ea9f31830a9f11df6a9e134e3a881cff4a84b7043a8069e47a76b286fa6a8f0bfa611727ba5f12649a5eb437ea544fc09a500c3e0a5007c70a4dddfcfa4b936b7a49337c9a3ff13cfa314a13ba1b1b3b8a14e09a6a0ba5741a0a291f7a08d7b9ca03c146ba03607f4a02c1f6aa01590729fd130d69fb7ebb69fad2b389fa729839f774de49f73db939ef5815a9ef1b5419eecf1c19eddb0b79ed2da6d9e522e459e2701e89e1e2fe69dab915d9d4cdf899cc227399cc20a7c9c00885b9b05a1269aff38ec
  | 7, 9 => 0xc4a27a40c47e3942c47709d4c3eaac78c3b556bcc38757b6c33fde0ec2d18c7bc27469e5c2366b3dc22a4911c1dcdf04c10ff2eac0c99b53c0659019bff03c62bfdc2143bf57f4fcbea16afebe70644dbe181a78bdcc3961bda6d551bd9c8963bd166e26bc21c0afbb34bab4bb1f6992ba8d4357ba2102eeba0592fbb9375b9fb8a17599b89a4bd5b7b5fe2fb78a7264b6d3c395b6a0808bb697a195b6925245b633bef0b626b41db60cddb8b55bb435b530286ab5179399b4b86120b48a66c7b378ead8b2df2d80b2d0ee38b2b322e4b25f9167b1f69d32b1556ce9b13fee63b111bd77b0cb3c40b0c05a58b026f193b01c0696b0040d53afc40f18afba7b93
  | 7, 10 => 0xd411b917d40d082cd4035e0ad3e17c61d3c8e790d3a72901d39f0defd341098fd2c617f7d28a48fcd256b5f8d202a09cd1cf9a3bd1a91410d15ac8aad0e5cc5ed0e504acd03ecdc3d02e5931d0298d22cf755041cf007eb0cefcf6b9cedfd476cecbb142cead288fce9f144ace7c4248ce763cc4ce6bcf8ace4da72fce0d269dcd7b9949cd3d5fe9cd2dcdf1ccb2b244cc88d239cc731093cc57ed5fcc3dd6abcb82671bcb80df74cb214f4fca9d5ba4ca8794b4ca78034cc9ba31ecc945605bc87af868c805a4b1c76058dbc7568cb5c71ad989c713eeedc620ae6ec61fa058c5e1a1b0c5bf53d9c5ab5ab7c56630fac55a2346c53386e3c518da20c5117161
  | 7, 11 => 0xeab89a10e9d2a346e956365ee913cc9ce8f0a037e7d97a98e73ec648e6753491e603d098e5dd8716e5d3c32de5661d35e4d20265e4ca5c76e46b8901e45caeaee441dd62e3efa473e2a40986e238abade20e9720e1e899f6e182e072e18005fce17c80c5e144e1cae08e32fbe083d6cadf8a22f0df26918edeea97d0de8d753ade50faa1de409382de297fe9de096a95dd93bbabdd7ff49bdd455094dd3d3700dc40dd8fdc198727dbe64988db3971b1db2135bedac23ca4da17b84ad9f0c788d98405e5d8b3a6c1d889e4bdd8233b4ed74b9fccd6ecf6dfd66f72fcd64c5e49d62b2b33d600bbaed5fe0f03d58069dad57e535cd4c22faad45cea96d4279a42
  | 7, 12 => 0xfc792c06fc5978d2fc1d4b35fc098cb2fbc6e395fa979d7ffa7c244ef9eac5a8f9b12052f9573119f93ef24ef92eead1f8d54773f874c9fbf8718d19f8489a2df8333437f7f5358ff7c4f1aef7aedcd5f7ae3510f7a09d8df78595cbf766e720f59aeb95f55cc17ef4f61812f4959a9af483539cf41d8411f3aafd0ef2c866d9f2affc07f28d7bd8f273dbfef25e5fc3f254c6eff2467e6df1ee5b8bf1e57f38f1a4fc3bf19ff405f0b3f493f05a6807f01e968aefdfcd40ef62260bee573222ee3d5444ee26a438edb1d2a7ed8889f2ed5c2079ed2790bbecfba301ecf4ddb2ecb0f16cec1a55b1ebc656c8eb477ce2eb47452aeb1cbbc8ead19e9beac536a7
  | 7, 13 => 0xff797c13ff6ee95eff3a73d5ff206256
  | 8, 0 => 0x1cf51ab41bfa5e071b7a5e6c1afe2ed51ab0bdc01a69146e19d9378519adf713198c707319056fde17f479d3179e9253177f261c168f19c11634e8be155b231b14e4c6381472a59a1467593813e066d313e03d4013b9b29913b0aa6913a622901398ef5012afea60120d0f3e12034bf411afeca81134d98b10cf47f7105fae6e100673930fd78a7a0f6354fd0f5b4b4d0f4b63b70cd5cba30ca67d530c5d09e50c3965cf0b15f2c70b0609310b006cfe0ab35a530a7b81a90a79ceff0a6e173a0958a757090539cd072f7f9a0703f3cf06eb5efe06313f6305133d14039fa6b50335e21d02c61e3b029f3d0302073845018e46f801701e9d01203cb50028e6e6
  | 8, 1 => 0x3d0801793bef7fd43ab9038339d18c6139a40a08394fb8b438b598033758d8c13670394335ca05f6351f28e73517af453415ef49340a2dc33380ffa7330faf92326090e2321af598316461b030f8a76830be63352ee480802ecb0af82e8161812de250752dba14ed2d9c2f0a2d0d3d162c6d94d32c54b4db2c3f58a52c05ae5b2b61d0852b57d14a2b1fd4852adb030f2a4383fa2a23fcd82a134ad929cf964b2993b03c292cd5a028d33cda2770017726e769e82603f20d25eb3ab625050bbd24582c84242898c823d8dc0a22643afd224ab55921491ba6213adaef20d53b2f20d44a152073dbac204a08291f6c42e51f62a8161e9031351d6b14241d29cf89
  | 8, 2 => 0x5c09abb45bd7019d5b5f44915b104e755b0a368f5ad63cb15a3189ca5a2ad2705a10bfd658afec955863acf8582b812f57f54dac57b36da45709eed656dcfc7456bc14ea546fb41b52f4ce4052da947052c74340529792315287781552307e335214412e4fd860234f3dc68f4ef8d9b44beff0934b7de2204a1c65924982a83a497468f248c49ed048812873485d335648262bfc4824f9f147aa8650479eb2bf476eb6fa4763d5124747e7a84729fcca46a7880d460f7327454ab35b451c491b451b37f944a1f9124483c76c4464ac9d431145a44210a9cf416b83fa4129e34b40cb005240bb73744005044c4004bb263fa2db913ea9d6383e70b6583db6d5af
  | 8, 3 => 0x781bbe887761408c7718055977039448768084537656ba3b763302ef75f5044775ae762f74e40e3c7433b9e773e2a59b73d65445739aba4d733d97b772b08f167289c442728000f8726fb1a86ffb47d66f3bee466e99fac66def1a866ddf9bf86d7021b16ccea5ed6c53776b6c3fb0cc6c2af9786af684036aad1ab56990f2506905f1de67fe436467887f6666a00faf6633c4bb65a3f96a641f14036342d33f62fb681962e151656256236e61f6fab761c4ca0961aab76f619d587e61437d3a612176f460de9ed75ffebdc45fe8db155f74f2955ed814615ec4e5225e76f40d5e46c38d5e10b92b5d220a4f5cf92bd15cd9d4965cc31b125c99a7b05c851c6a
  | 8, 4 => 0x98a02c339856c76d973ed5bb973ed327971d1063971b78fa95a94f0e9462b9ff93ef512a924c0e44913b1839904481bd9016997d8fd5b8278f7e85b78f76f72b8f0d1f5a8e53f6198e51afca8d9263128d8d8c8c8bf9ac1f8b46ae338b0f80e88af104c38addefd28abc432d8a31c0758a2e6d01891d8b73878f7c00873a781286c21144869920c38679d8ee863e8dca85f394f385d3cf8784c7ef0684554d618379858d8335bccb8326c83f8319792382912c5380bf2f2980761e00805cdfa17f4e6f717edfe1557e439ce07dc3de7e7dbe67387be7163e7b6994847b4f81ea7b0410d47a915ed17a55ec897a4a86af79eed83c7947844078dc266778bbf1df
  | 8, 5 => 0xbcfc50b1bceb6dddbcd86f7ebccc0212bca76cc7bbfe3380bb004d94ba7e2584b9b6b765b917cd8fb8a6039ab7f3667ab7687b7fb6e81122b6b9fdb8b5ae34cbb3a73663b38388a0b3294770b2eae545b270e6dfb1b9b89cb1835a13ae320383ac857047ac65906aabfe9dd5aba938e9aba72f48aaab0016aa83b7faa8fc6209a86d7689a7451c10a7325707a6980beaa6132c8fa53e5d47a51d260fa4dddfcfa46d1040a44f8f04a3a5a005a2dc573ea2856c09a23a47c4a22ad984a1227608a0996627a0580e3aa01ea3699fdffdca9f7083209ee876949e7fde839e5286c59d74f3089d4346a79c702a6a9b35b8879a1ae87b99f3538199563c299953801d
  | 8, 6 => 0xdb9cc1d4db6181a4db194a79da67937ed980a4dad96314cbd92f797bd90dbaecd8bf007fd866e599d86244efd8233b4ed76b586dd7575791d744e4e4d64c5e49d63718a9d4f48d21d3dcceafd3c2bc15d303e22ad18f0176d134612bd08ef8b3cf7e006acf1e1ca8cee4c0d7ce21b05ace077de0cdfdc547cd75390ecd3d5fe9cc498e70cb9ed109cb29cfb9cb0bf4d2caada87dcaa8a944ca78034cca6f605dca5fb61ac9a9074bc93813c2c8056c20c7d6cdfec74fc98cc5abd254c4c3a943c45d8fa7c404d970c35c2706c3031b4ec2938dd3c2797b39c24a4dcbc2054b3fc1c7c6d9c15b53dbc01f313fc007f3c7bf45b7d7bef6fdbcbe9151c1bd919daa
  | 8, 7 => 0xfd95197efcfd74c7fc566e63fc53be82fbd7cab9fb615ed6fa3b72c5f891dd94f8213c27f7e6f7f4f7c4f1aef7705476f5d284e5f52ca743f4eb2b32f4e5aef1f3af6996f2d80fa1f2a17b2cf28e22a6f2806609f2301733f1551f9cf0c94cbff0c136c1ef83ac5cef463ff4ee5c5056ee573222ee43f5cfec628b55ec4d3744ec49cb77ec02065ceb9a0147e956365ee92f5526e7b46f4be7489cb8e715d5c7e6c9add1e6b6c017e6666fb2e646e807e5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e2e68686e144e1cae0d994a5dffc3c88df80c0bcdf7e4a35df333469deea97d0ded08536de2301cddd2676c2dc73032bdc63cb42dbfc84aadba8f6f6
  | 8, 8 => 0xffa59132ff958801ff8781e4fe1aa226fe02d276
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c45d8fa7c2f82f95be137c31b777c4cfb398956eabfe9dd5aa83b7faa11191f4904481bd85e9baae7be7163e63e0daa35e7a48b85c4f4d0e4d8b8bdc4328eb013dd5d1c136c21e2330be63352efa42272a92cbe425b09a1419d9378514675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00aa00ff00aa00ff00aa00ff00aa00ffffffffffffcccc0000000000000000fff0ccc0fff0ccc0fff0ccc0fff0ccc0ffffffff00000000ffffffff00000000ffffaa00ffffaa00ffffaa00ffffaa00ffffccccffffccccff00cc00ff00cc00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffffffccccffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000ffffccccffffcccc0000000000000000ffffaaaacccc8888ffffaaaacccc8888f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00ff00ff00ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xffffccccffffccccffffccccffffccccffffccccffffccccffff0000ffff0000fffffffff0f0f0f0fffffffff0f0f0f0fff0fff000000000fff0fff000000000ccccccccccccccccccccccccccccccccaa00aa00aa00aa00aa00aa00aa00aa00ffffffffffff0000ffffffff00000000ffffffffcccccccc0000000000000000
  | 0, 3 => 0xaaaaaaaa88888888aaaaaaaa888888880000ffff0000ffff0000ffff0000ffff000055ff000055ff000055ff000055ffffffffffffff0000ffffffffffff0000ffffccccccccccccffff000000000000ffffccccffffcccccccccccccccccccc555555555555555555555555555555550000000000000000ffffffffffffffff
  | 0, 4 => 0xff00ff00ff00ff00ff00ff00ff00ffffffffffffff0000ffff0000ffff0000ff00ff00ff00aa00ff00aa00ff00aa00cccccccccccccccc0000000000000000ffffffffffffccccffff0000ffff0000ffff0000ffff00000000000000000000ff00ff00cc00cc00ff00ff00cc00cc00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 0, 5 => 0xffff0000ffff0000ffff000000000000ffffeeeeccccccccffffeeeeccccccccff00ff00cc00cc00ff00ff0000000000f0f0f0f0c0c0c0c0f0f0f0f000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0cc00cc00cc00cc00ff00ff00ff00ff00c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0ffffffffffffccccffffffffffffcccc
  | 0, 6 => 0x3333333333333333333333333333333333333333333333330000000000000000ffffffffffff00000000000000000000ffffffff00000000fff0fff00000000000000000ffffffff00000000ffffffffffff0000ffff00000000ffff0000ffffffffffffccccccccffffffffcccccccc0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 7 => 0xffffffffffffffff00000000ffffffff00000000ffffaaaa00000000ff00ff00ff00cc00ff00ff00ff00cc00ffffffffffffffffffffffff00000000ffffffffff00ff00ff00ff00ff00ff00ccccccccccccccccffffffffffffffffff00aa00aa00aa00ff00aa00aa00aa00ffffffffccccccccffffffff00000000
  | 0, 8 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaaffffaaaaffffaaaaf0f0f0f0f0f0f0f0f0f0f0f000000000ff00aa00ee00aa00ff00aa00ee00aa00aaaaaaaaaaaa8888aaaaaaaaaaaa8888f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0ffffffffccccccccff00ff00cc00cc00fffffffff0f0f0f0fff0fff0f0f0f0f0
  | 0, 9 => 0xffff0000ffff0000fff00000fff0000000000000cccccccc00000000ccccccccffffffffff00aa00ff00aa00ff00aa00ffffaaaaff00aa00ff00aa00ff00aa00ffffaaaaffff8888ffffaaaaffff8888ffffffffccccccccffff0000cccc0000ffff00000000ffffffff00000000fffff0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0
  | 0, 10 => 0x3333000033330000333300003333fff0fff0ccc0ccc0fff0fff0ccc0ccc0ffff0000ffff0000ff000000ff000000ffffffffffffffffff00ff00ff00ff00ffffaa00ffffaa00ff00aa00ff00aa000000000000003333ffffffffffffffffaa00aa00aa00aa00ff00aa00ff00aa00ffff000000000000ffff000000000000
  | 0, 11 => 0xffff0000ffff0000ffff0000cccc0000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a000000000333333330000000033333333fff0fff0fff0fff0fff0fff0fff0fff0ffffffffccccccccccccccccccccccccffff0000cccc0000ffff0000cccc0000ffffffff0000000000000000fffffffffffff0f0fffff0f0fff0f0f0fff0f0f0
  | 0, 12 => 0xffffffffffffcccccccccccccccccccc33333333333333332222222222222222ffffffffffffffffffff0000ffff0000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffffffffccccccccffffffffffffffff00000000ffffcccc00000000ffffccccffffcccc00000000ffffcccc000000008888888888888888aaaaaaaaaaaaaaaa
  | 0, 13 => 0xff00ff00ff00ff00ff00ff0000000000ccccccccffffccccccccccccffffccccffffffffffffffffffffaaaaffffaaaaccccccccccccccccccccccccffffffffffffccccccccccccffffccccccccccccffffffffffffaaaaffffaaaaffffaaaaccccccccccccccccffffffffccccccccffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 0, 14 => 0xcccccccc0000000000000000fffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000ffffffffffffffffccccccccccccccccccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaa00ffffaa00aa00aa00aa00aa00ffffffffaa00aa00aa00aa00aa00aa00
  | 0, 15 => 0xcccccccccccccccccccccccc00000000f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffffff00ffffff00ff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaf3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f00000aaaa0000aaaa0000aaaa0000aaaa
  | 1, 0 => 0xff00aa00ff00aa00ff00aa00ff00aa00005555000055550000555500005555ffffffff00000000ffffff0000000000ffffffff00000000ffff00000000000000000000ffffffffffffffffffffffffcccccccccccccccc8888888888888888ff00ff55ff00ff55ff00ff55ff00ff5555555555444444445555555544444444
  | 1, 1 => 0xf0f0f0f0f0f0f0f0f0f00000f0f0000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c000000000333333330000000000000000ffffccccffffccccaaaa8888aaaa8888ff00ff00ffffffffff00ff00ffffffffffffaaaaffffaaaa00000000000000000000cccc0000cccc0000cccc0000cccc000000000000000000ff00ff00ff00ff
  | 1, 2 => 0xfffffffffafafafaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f00000f0f00000ccccccccccccccccffffccccffffccccccccccccccccccccc0c0c0c0c0c0c0c033333333333333333030303030303030ffffaaaaff00aa00ffffaaaaff00aa00ffffffffccccccccaaaaaaaa88888888ffffffffffffccccffffffffcccccccc
  | 1, 3 => 0xffffffff00000000aaaaaaaa00000000aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ffffffffffffffffaaaaaaaaaaaaaaaa000000000000ffff00000000ffffffffffffffffffffccccffffccccffffccccf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ccccc8c8ccccc8c8ccccc8c8ccccc8c8fffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 4 => 0xcccc0000cccc0000000000000000fffffffffffffffffff0fff0fff0fff0ffffffffffffaaaaffffffffffffaaaa0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00005555000055555555555555555555ccccccccccccccccccccffffccccffffff00ff00ff33ff33ff00ff00ff33ff33ffffffffaaaaaaaaffffffffaaaaaaaa
  | 1, 5 => 0xcccccccccccccccccc00cc00cc00cc00ffffaaaa00000000ffffaaaa00000000ffff0000ffff3333ffff0000ffff3333ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000f0f0f0f0f0f0f0f0f0f0f0f00000000000033330000000000003333
  | 1, 6 => 0xf0f0c0c0f0f0c0c0f0f00000f0f00000ffffff00ffffff00ffffff00ffffff00aaaaaa00aaaaaa00aa00aa00aa00aa00ccccffffccccccccccccffffcccccccc0000000000ff00ff00ff00ff00ff00ff00000000555555555555555555555555000000000000ffff0000ffff0000ffffc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
  | 1, 7 => 0xcccc0000cccccccccccc0000ccccccccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffcccccccccccc000000000000000000003333000033330000000000000000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffccccffffccccffffcccc00000000aaaaaaaaaa00aa00aa00aa00aa00aa00aaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 1, 8 => 0xffffccccffffccccffffffffffffffffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffff33333333ffffffff00000000000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccccccccccccccccccccffccffccffccffcc00cc00cccccccccc00cc00ccccccccfffffafafffffafafffffafafffffafa
  | 1, 9 => 0x333300003333333333333333333333333333333333333300330033003300000033333333333300003333333333333333333333333333333300003333000088888888cccccccc88888888ccccccccffffffffccccccccffccffccccccccccfffffffffff0fff0ff00ff00ff00ff00f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0
  | 1, 10 => 0xffffaaaaeeeeaaaaffffaaaaeeeeaaaa00ff00ff00cc00cc00ff00ff00cc00cc0000ffff0000cccc0000ffff0000ccccffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffffffffffffffccccffffccccffffffffff00ff000000000000000000ffffffff00000000ff00ff0000000000
  | 1, 11 => 0xf0f00000f0f0f0f0f0f00000f0f0f0f0ffffffffccccccccfcfcfcfcccccccccffff0000ffffccccffff0000ffffccccaaafaaafaaafaaafaaafaaafaaafaaafffffffff00000000f0f0f0f0000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffccccccccccffffffccccccccccff00ff00ff55ff55ff00ff00ff55ff55
  | 1, 12 => 0xf000f000f000f000f000f000f000fffff0000ffff0000ffff0000fffffffffff0aaa0fff0aaa0fff0aaa0fff0aaa0ffffffff00003333ffffffff00003333ffffffffff00ff00ffffffffff00ff00ffffffffffffccccffffffffffff0000cccccccccccccccccccc0000cccc0000f0f0f0f0fffff0f0f0f0f0f0fffff0f0
  | 1, 13 => 0xffff3333ffff3333ffff0000ffff0000ffffff00ffffff000000000000000000aaaaaaaaffffaaaaaaaaaaaaffffaaaa0000000033333333ffffffffffffffffff00ff00fc00fc00ff00ff00fc00fc00ffffccccffffccccf0f0c0c0f0f0c0c0fffffffffffff0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaaff00aa00ff00aa00
  | 1, 14 => 0xffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000f0f0fffff0f0f0f0f0f0fffff0f0f0f0ffffaa00aa00aa00ffffaa00aa00aa00aaaaaaaaaaaaaaaaaaaaaaaa88888888ffffeeeeffffeeeeffffeeeeffffeeeeffffffffffffffffffffffffccccccccffffffffcccccccceeeeeeeecccccccc
  | 1, 15 => 0xffffffffffffff00ff00ff00ff00ff00ffffffff0000ccccffffffff0000ccccfffcfffcccccccccfffcfffccccccccccccccccccccccccccfcfcfcfcfcfcfcfffffaaaaffffaaaaffffaaaa00000000ccccccccccccccccddddddddddddddddffffffffffffffffffff000000000000000000003333333300000000ffffffff
  | 2, 0 => 0x333300003333ffffffffffffffffcccccccccccccccccccc8888cccc8888fff0fff0fff0fff00000000000000000aaaaaaaa88888888aaaaaaaa0000000000005555555555550000555555555555ffffffffccccccccf0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00ffffffffffffffffccccccccffffcccccccccccc
  | 2, 1 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000ffffffffffffaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaa000000ff000000ff00ff00ff00ff00ffff33ff33ff33ff33ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000
  | 2, 2 => 0xffff0000ffff0000ffff00000000ff00ff00ffffff00ff00ff00ffffff00bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa00ff00ff00ff00ff00ff00ff0000000000000000333333333333333333333333ff00ff00ff00ff00ff00ff00cc00cc0000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 2, 3 => 0xffff000000000000ffffffffffff00000000cccccccc00000000aaaaaaaaaaffaaffaaaaaaaaaaffaaffffff0000ffffffff00000000ffffffffffffffffaaaaaaaa0000000000000000c0c0c0c0ccccccccc0c0c0c0cccccccccccfcccfcccfcccfcccfcccfcccfcccf33303330333033303330333033303330
  | 2, 4 => 0xfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000fafafafafafafafafafafafafafafafaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeccccccccffffffffccccccccffffffff00003333000033330000ffff0000ffffffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000
  | 2, 5 => 0xaaaaaaaaffffffffaaaaaaaafffffffffffffffffcfcfcfcfffffffffcfcfcfc00000000555555550000000055555555000000000f0f0f0f000000000f0f0f0f00000000000000005555555555555555ffffffccffffffccffffffccffffffccffccffccffccffccffccffccffccffccffffffffeeeeeeeeffffffffeeeeeeee
  | 2, 6 => 0xff00ff00ff00ff00fffffffffffffffffffffffffffffffffafafafafafafafaffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff000000000000000000f0f0f0f0f0f0f0faaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffeeeeeeeeeeeeeeeef0f0f0f0f0f0f0f0ffffffffffffffff
  | 2, 7 => 0xffffffffffffffffffffffffaaaaaaaafffffffffffffffffcfcfcfcfcfcfcfcfffffffffafafafafffffffffafafafafffffcfcfffffcfcfffffcfcfffffcfc000000ff000000ff000000ff000000ff00000000000000003333333333333333fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 2, 8 => 0xfffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00f0f0f0f0fffffffff0f0f0f0fffffffffffffff0fffffff0fffffff0fffffff00000ffff0000ffff0000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00ff
  | 2, 9 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffffffaaffffffaaffffffaaffffffaaffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x200c1201032810100700819408030280400a040180802005
  | 6, 0, 0 => 0xe01010070080048e000208c1201070898000404084400e00300008090507c3c006000102e090087400c000e06c1201070018000404008021200300008030480434006000101009008640cc000c0102e0803805800040b0200e010030002a080a04c240060004410090083820c0007820120107035800040401c0200063000080b0402414006
  | 6, 0, 1 => 0xc408070087800c00040d002130900180008048283e3300300008090084c1c326000c40808038c000c00020bc120107041800180205c060900b000082e0401c020060001006160480400c00020205a2c07001800040b024560e0030000808150a41c006000a008080380400c0002020020e138198000401824020006300008261280426006
  | 6, 0, 2 => 0xc41007008cc00c001f8201201098398003e0401c021300300030040401c2630600010103d008380cc0014010060900801800110b024020e00300078261d804260e6000100e011b87800c001d060080803805800310202072010030007008048041c3560e01006090080048e00020200e3718001800040401c02001b30000816048041c356
  | 6, 0, 3 => 0x600808108281cc000c0200e01098cd800170401c0233003000080804804860660006008080380448c000205c060918001800041781c0213003000080803908260060001010410084800c0002020801309001800110182402130030003004040e402136000200e011b8cc00c0002098120107019800180201c02130f300008080382826006
  | 6, 0, 4 => 0x1010050084800c000212c10090500180017018240233003000084a048041c226000101009240380cc000c010102a1483980038040248e0e00300092090084c1c00600010103d2403800c00020200e47098018000404084020e03300008460402402066000101201070780cc00020200e45098018003102020880100300008080483860066
  | 6, 0, 5 => 0x200e13180cc00c001e0200e010983580004038043c00123000081701950020060001010530084c00c00020200e3000091800040401c0200083000a40404024020e60006008082880426c00188101007050018001c28024020e03300010090083866066000109e010984800c000401c0233270018000404134021300300008082600426006
  | 6, 0, 6 => 0xe808080380400c000c01010090507d8000404024020e0330001007008cc00246000441009008380cc0002020b01309001800041301c0213003000080804804240660001010070095c00c00040e40213198018000423020420a0030000821050383c0060001c02130f0cc00c0002020ac0109001800040195402130030000808109201c006
  | 6, 0, 7 => 0x1010070097400c0002020122007019800040b80cb801003000080304804ae006000f04c092384c1cc0002020120a070198000413024020e063000080803804b6006000102e030488000c00020207a2007001800042d024020e03300010090084c1c59600020420a070cc00c00020207a0a070018000404024021f0330007026048041c006
  | 6, 0, 8 => 0x18020200e011bb0003004040245260600010be090083820c001c0101007008018001818810100700b00008080397826006
  | 7, 0, 0 => 0x102e080491c1c007000c408081083860007000c40846040246000700010ca08048041c0c700010100900990ba007000101009070c00036700010160804804260070018c0808048041c007000c40809070c03c00700010100900838c40070001010090096c2400700010103b0084c1c007000c4c208048041c007000f05e090084c1c0d7000c408080482832007000105c460402402007
  | 7, 0, 1 => 0x1a40808048041c0070001012010707800367000e8300404024026070001010090086824007000e83004040241c3070001010091583800247000101009009a00024700010100910038ae00700060080804914260e70001010090086400107000a00808049201c0070001010090096c1c0070001010090099c1c0070000008080380400246000e0100900838000d700010100900838cc007
  | 7, 0, 2 => 0x102e460401c02007000108c08048dc60007000108c08048040036700010100900848ba0070001010090084ce0007000102e08378041c0070001010540084800247000201201370386600700010da0803804260070001006080480400247000101009009b01c00700010d6080480424007000c40821008383c007000c40846048043c00700010d426048042600700010120e1b8c03c007
  | 7, 0, 3 => 0x10070084c660060001012010c878002470001010093b04c1c757000f010092284c1c0d7000108c08098c04e0070006062040402402127000101007009d02600700020020e138cc9c007000e83004048041c1e7000101054009cc1c00700060087204024021370001010090084ce20070006008080491c260e700010260e1809c3c00700060080815004260e7000c408460408402007
  | 7, 0, 4 => 0x60080837804260e7000a03850048041c007000a01009008386600700020122b0983866007000101009008381a0c70001010090084cf40070001010093c83800367000201201099a066007000f010090084c320d70006008080480426787000108c09008dc3c007000000808108281c006000201201070cc00777000e00808048042400700010100900838ba007000e830042302012017
  | 7, 0, 5 => 0x10ca090084c1c35700060080804804fe0e70006008080480424377000f010092384c1c0d70001010093f038ba00700020a8010984866007000c40808050384e007000101009008386a2470002012130c8c0660070000c10090084c6600700010107d0084c32007000108c010989c3c00700010100909838f80070006008460401c0213700060620404024020e7000c4080804804f6007
  | 7, 0, 6 => 0x21410090084c1c0070007108090084c1c00700060620404024021f7000c47808048041c0d70001010010709c00107000f0106f0084c1c0d700010ca090084c322270020c780804804260e70002402130c87866007000600808048041c82700010100900848000c7000108c0840804260070001012010987c3c0070001010090087cba007000c4080804805000070001012010f1e000247
  | 7, 0, 7 => 0x60100900838664e70001010070084c008a700044100900838002470002402130f1e06600700060080909838601e7000600808048041c89700010100e1809c00247000c41009070c06600700010100900838000c7000101005048041c007000c408083e8041c007000f01009009fc1c0d70001010010984910007000108c080084d0e007000c40808048050c007000102e080488032007
  | 7, 0, 8 => 0x201201070cc0036700010100905038ba0070006008170402402127000c408081e8041c007000101009008dd0c007000102c080480424007000c40865048041c22700010020e1387800247000101009008391800700010108b0084c24007000c41201070786600700044ca090084c1c00700010100900864ae007001187c0804804260070006008460402426307000f01009008386e0d7
  | 7, 0, 9 => 0x60084604804261e70001010010989d0c0070001010210504c1c00700070a0090084c24007000101009098391e007000104c090084c32007000e00808168041c007000c4080804a381c00700010100900838008d7000f01001098384e0d7000108c080089c00247000c410210083866007000c48c080480466007000101009009d01c0c700020120e1b8c06600700010107d008386e007
  | 7, 0, 10 => 0x1012014a0383c00700020120109838660070002012010c8cc002470001010090083926007000104c092384c1c00700010ca09008386e227000112408048042600700024020e1b87866007000e83008048041c33700060081704024020e7000102e0804804f6007002400808048041c00700020260e1809c66007000101009008392200700060620404024140e7002402208048041c007
  | 7, 0, 11 => 0x1006082a00426007000e80808048043200700010b801098483c0070011810010989c66007000c40808048041c06700024020e0f22466007000108c080480532007000113016048041c007000600808048041c1070001010090084d2e007000108c08048052800700010ca01098384e22700004260e1387866007000201296098386600700060089504024020e7001181009008dc66007
  | 7, 0, 12 => 0xc40808508041c0070005c1009070c0660070028010090084d3e007000c40808048053c0070001010090084d3a8a7000102e08048050c007000e80808150041c0070e010100900848002480002012010983938007000113608048041c0070006008080483860247000c4080804a681c007000f02e08048041c0d7000102e08100384e007000c40826048041c00700060080804804267b7
  | 7, 0, 13 => 0x101009008395000700010100910038000c700060084604024022470001012010707800a770001010a60084c2400700294080803804260070005c12010707866007000f010090084cf60d700010103b0084c32007000104c09008386e007000600809008383c24700010100909839480070001010010709cae0070001010090084d4600700010100900a881c0070002012010987c66007
  | 7, 0, 14 => 0x20020e138cc00247000104608048041c007000115a08048041c007002b0120109839560070001010090096c320070001010090084d54007000601009098386033700010103b2384c1c0070006008083e804260e70001010090983952007000a0080804804240070001010091584c24007000104c01098384e0070005c8c0804804660070006008080480426867000102e081e8041c007
  | 7, 0, 15 => 0x60081704024400e7000c4080b0402402007000e80808008384e0070001010090084d64007000101201098396200700060080804805600e7000101056048041c007000608c080480426337000600808048055e0e7000115c080380426007000c408081d8041c007000c408080480486007000601201098383c3370001010092396c1c00700020120a0983866007000a00808048041c007
  | 7, 1, 0 => 0x606204040240219700010103b008386e007000a00808048043e00700010100900ad01c007000105e0900838002470002012014a03866007000105c08048041c0070002012200983866007000c40808048486000700010100900864ba007000102e26048041c007000f00808048041c107000101001098396600700010d6080480432007000102e08048041c0670001010090086832007
  | 7, 1, 1 => 0x116c172302402007000600808048041c4e700060082604804260e7000a0085a048041c0070001010090084cc80070001010090084800367000108c080491c2600700010107d0084d6a007000108c080384c60007000c40809008483c007000e0080804804320070001010092384cf400700010106f098386000700020b8010984866007000101247098383c007000600808048041c577
  | 7, 1, 2 => 0x7008080380426007000c4084604024020070001012013f8383c007000101201090dc3c0070006010090083866247000c4080804804f4007000e830040402402127000bc1201098386600700010103b0084d720070001010012d8384e007000108c070084c3c007000c40809008383c007000600808048043237700010de01098383c0070006008b80402402137000102c0804adc1c007
  | 7, 1, 3 => 0x1010010d0384e007000700816048041c0070001012010907912007000102e081d8041c0070001010090083800bc7000102e080480486007000e8300404024020e7000f04c090084c1c0d7000101201072083c007000102e0804aec1c007000117408048041c007000108c0804804fe00700010100900864000c7000a00808048281c007000c408080487c600070004410090084c24007
  | 7, 1, 4 => 0x1010093f04c1c007000606204040041c277000707008048041c007000102e080484860007000101001099e84e00700010e408048040024700010100923838002470001010075f00426007000a00808048801c0070001010010709cba0070001010090083800bd700020120e180cc9c00700010d608008384e007000c408090087c3c007000101009009e86e007000108c080480504007
  | 7, 1, 5 => 0x1181009008cc9c0070018c300404024020e7000c40808049201c0070001010810084c1c007000600808048a4260e70002012450983866007000000808048283e006000e00808008384e00700010100900b081c00700060081704024021970006008081d804260e7000102c08048043200700024020e0f0cc9c007000201201608386600700011800803804260070002012015f83866007
  | 7, 1, 6 => 0xc4080804b201c0070031c0808048041c0070001010090084d8c007000c40809050383c0070006008080380426007000600808008386e27700060080804804b60e70006008080484c243070001010070084d0c007003140808048041c007000108c08038040024700070a0090084c32007000f04c090084c1c007000102e09008483c00700020120109839880d7000201201070cd86007
  | 7, 1, 7 => 0x102e08108041c0070001010010709c000c70001010ca048041c0070005408082e04c24007000102e0804804f4007000f0103b0084c1c0d7000c40808108281c007000c408460402414007000c41009008486600700060d20404024020e70202108090083800248000101009070c0001070001010c90084c1c007001c810090084c660070001006082e004260070002012470983866007
  | 7, 1, 8 => 0x101009008399c00700060086b04024020e7000f010090096c1c0d70011810070084c66007000706250048041c007000c41009008386600700060080804804340e70001012010707800107000101009008399a00700020de0109838660070001010090083998007000201201099e0660070002012010732c6600700060080804804266070006008090084c241e7000f810090084c1c007
  | 7, 1, 9 => 0xf0100909838600d7000108c08048c000247000700803048042600700060080810804260e70001010d00084c24007000600846040240213700060080804804267a700010120e1807800247000101009008399e0070006008090084c1c1e70001010210083800107000101201099ec3c0070002012013f83866007000201201090dc66007000600808048041c5d7000108c080480400107
  | 7, 1, 10 => 0xf01201098383c0d7000108c09008780024700010100109839ac00700010120107079aa007000c410090087c660070035008d304804260e70001010090083820227000600817040041c27700011a408048041c0c700060700404024020e700070a009008386e007000102c08008384e007000101009098c10c00700010d408048042600700020120107208660070001010540084c1cd17
  | 7, 1, 11 => 0x105e090084c240070001010090084db80070005410096d84c1c00700024260e1807866007000f08c0804804260d700010100909839b4007000101201098790c0070002012010722466007000f010090084cf40d700011b208048041c0070001010d80084c1c007000c408d704024020070001010095d838ae007000a0080804804320070001010091584c3200700070a001098384e007
  | 7, 1, 12 => 0x38c10d00084c1c007000c4080804804d0007003880808048041c00700060080804805c20e700060080804804e60e70000062040401c020060002012e00983866007000104c3b0084c1c0070005c10090084866007000f008080380426007000600808048041c0c70002012df0983866007001181009098c06600700060080804804242470001010096f0041c0070037410090083866007
  | 7, 1, 13 => 0x108c08048056000700011cc090084c1c007000101009070c0ae007000108c08048055e007000c408080486460007000c408030402402007000104c090096c1c0070005c1009008386600700010da0804804268a70001010e50480426007000c410090503866007000101201580383c007000c40808048ac1c0070011812010987866007000101201578383c007003900808048041c007
  | 7, 1, 14 => 0x201201070cc00107000101009158386e007000104c09098386000700060081604024020e70005410140484c1c007000101009009a06e007000101009008380006700010100900ba81c007000e80808048a41c0070006010090084c24337000000808038046e0060001010097484c1c00700010100974004260070209810090083800248000c408082a0042400700010100109849ce007
  | 7, 1, 15 => 0x10102b098384e00700010107d008380024700060385004804260e7000101001099a04e0070006010090084c1c33700010100900a1800247000108c0804804ae007000101054008486e007000201201099ec660070001010090084c3a007000100608048046e007000101009008640036700010100900ac13a007000f01009008381a24700010120107078ae007000c40809008643c007
  | 7, 2, 0 => 0x10ca0900b841c2270001012010c8dc3c0070001010540084c1cee7000c4080804804c8007000108c260480426007000c4085f048041c007000e830040402402197000104c090084cf400700020120109bb466007000102e080483948007000101201070789c007000a0c208048041c007003b00808048041c007000c40808758041c007000a00808008384e00700020120e180cc00247
  | 7, 2, 1 => 0x11e4080380426007001181009008cc00247000e83004040a8020e700010ca09008384424700024020e0f0cc00247000e8080804804c0007003c40808048041c107000101009010041c007000e8080804838600070004410090084c320070001010a100838ba007000c4080900878f000700010100900bc01c00700011de08048041c007000108c08048049c0070001010092384c24007
  | 7, 2, 2 => 0x102e03040240200700010103b098386000700010101b048041c007000e808460402402007000c40808070c04e0070001012011b878f000700011e8080480426007000c408080380426007000e80809008383c00700020fa010983866007000c4080804805e600700020120109a18660070000008170401c020060001010092384c1c0070001012010c8791200700010103b0096c1c007
  | 7, 2, 3 => 0x10100e1b8c04e007000107601098383c0070001010092d838600070001010010709c0036700010100900839f0007000201201580386600700020120157838660070000030040401c02136000c408010709c3c007000c4080804a581c00700020120109839eef670019412010983866227000c42208048041c007000102e082a00424007000102e0804864600070001012f5098383c007
  | 7, 2, 4 => 0x6008082a004261270006008080484c323070006008030402402137000441009008386e00700010100900be81c007000108c081d80426007000c40808049f81c00700010103b0084cf400700071f2090084c1c00700060500404024020e7000600808048ac260e7000104c090083800247000c40846040044e00700060080804804266870005c10091003866007000102e09008643c007
  | 7, 2, 5 => 0x1010fd048041c0070006008090084c321e7000108c08008dc4e007000108c0804804b60070001010090096cf400700010100900bf01c007000201201090cc9c007000441001098384e0070002012010715c660070001010550084c24007000c41009008646600700010020e1b89c3c0070001012012d8383c007000101213090c03c007000e83004040041c27700011f6080480426007
  | 7, 2, 6 => 0x10120107078ba007000120008048041c00700010104a048041c007000102e0803804260071c010ca08048041c008000606204040241c3070002012010c8dc66007000c4080804828240070001010210983860007000101009099e860007000981201098386600700010020e13879120070001010ff0084c1c007000101009070c0ba007003f80809008383c007000101096098384e007
  | 7, 2, 7 => 0xe8100900838660070001010090084e06007002815c08048042600700010100900c081c007000a008081e8041c007000606204048041c1e700010103b0083800247000104201098383c00700010102100838ba007000108c0804804ba007000113626048041c007000101201099e83c0070006008090084c3c7870001011010084c1c007000102e08070c04e007000e008080483860007
  | 7, 2, 8 => 0x102e46040044e007000e008460402402007000108c08048060c00700010105400abc240070001010540084c1d0570000008170182402006000102e010709c3c00700060620404084020e70006062042302012017000e008080480608007000e00809008383c007000600808048386e3070002068090084c1c007000600808048041c367000102c0900838002270001010090084800107
  | 7, 2, 9 => 0x600846040240237700060080804804260e70001010098484c1c007000c40808048283e0070001010090084e10007000c410010709c6600700060220804804260e70006008080480432247000105e090084c32007000c4080800839ac007000600809008386e1e70041c0808048041c007000c40808048801c0070001010090083800107000101009070c0000c70006008080983860277
  | 7, 2, 10 => 0x600809008383c897000a00808048041c0670001130082e04c240070001010010983a1600700010120107078000c7000600801098384e1e700060080804a58260e7000c408082e00424007000201201070ccc400700010110a0083800367000c4080804839b400700010100a098384e00700010120109078002470005c100900864660070002076010983866007000102e08048043e007
  | 7, 2, 11 => 0xf010090084c1c35700020020e1b89c66007000108c0804804e60070002012012d83866007000201213090c06600700010107d0084c240070001218080480426007000000808048041c0660001010090084d00007000101009009d01c1070005408080380426007000101201708383c007000108c0804804000c7000101201398383c0070006008460400426277000f010090084c240d7
  | 7, 2, 12 => 0x2402130907866007000105e09009fc1c0070001010070084c660070001010090084d0c0070006010090084c3233700060080804804261f7000c4082f048041c007000f010090084c1c0d7000600817040241c307000101020098384e007000105e6f0084c1c007000101009009e800247000102c08048386000700010100900839aa007000108c0804805c20070001010090087c00107
  | 7, 2, 13 => 0x1010090084e200070006008172302012017000547008048041c007000105e09008386e007000108c160402402007000102e0804880240070001010098784c1c007001ac100900838660070002012010d038660070001010090083a1c007000600817048041c1e7000102c09008383c0070001010090084e1a0070031c300404024020e700010ca090084c242270003c0808048041c007
  | 7, 2, 14 => 0x60080804828260e700010100900848ae007000600808008384e247000606208048041c3370001010092384c32007000105e01098384e00700020420109838660070001006090084c0022700010100905038001070011810090084c66007000201201099e866007000102e0304804260070001010810084d0c007000c4084b04024020070002402130707866007000201201070ccba007
  | 7, 2, 15 => 0x1010010983a28007000601009008386e33700010100900838ae007000e00808048b01c007000104c090084c240070001010090083a26007000102e082e00424007000c40808049141c00700010106f2284c1c007000c40808890041c0070001012010983a22227002955c0804804260070005c10010709c660070001010140084c24007000a008080480486007000e010090083866007
  | 7, 3, 0 => 0xe0108c080480400248000201201070cc000c7000601001098384e3370001010090083a30007000c408720402402007000201201090cc00247000c408080491c1c0070000008080384c600060001010090084c1c06700060080804805280e700060080804880260e70001012010983a2e007000700808048041c06700010ca080380426007000222c01098386600700010100900c5400367
  | 7, 3, 1 => 0x8070084c3c00600010105409848600070001010400484c1c007000e80808048042400700010e4081c804260070001010a10084c1c007000101045098384e0070001006080484c60007000c4080804804f000700010100900c641c007000201201708386600700020120139838660070006008082e00426127000a0080804838600070001010073b00426007000104c090084c1c007
  | 7, 3, 2 => 0xa00808108041c007000a008460402402007000e80808048041c0070001012130c8c03c00700060082f04804260e70001006090084c3c0070001010090084d3b1b7000105e090084cf6007000a00809008383c0070002012018d0386600700010e408048046e007000101009238386e007000c408460401c020070002116010984866007000c40808378041c00700070a0090083800247
  | 7, 3, 3 => 0x486400804804260e70014012010983a3e007000108c08038046e00700010103b0084c240070001010097a84c1c007000602e08048041c3370001010070084c000d70005810090083866007000c4100900c781c0070001010090084e3a007000101009208041c0070002012010c8cc9c00700010e4080084c4e007000101047098384e0070002012010983a3800700010a801098483c007
  | 7, 3, 4 => 0x1010095d84c1c0070001010090083a440070001012015a0383c007000e8300404024520e7
  | 8, 0, 0 => 0x202012760084c240080202012d00084c1c008000101001070dc4e0070001010090096c1c007000101009098486000718810100900c901c0080219410090084c24008718201201098386600802020120109838011b802020120109838ae0081881010090084c320080202012019184c1c008000102e08048043200700010103b0084c1c00702020120109839ee00802020a0090084c32008
  | 8, 0, 1 => 0x44a4120109838660089401010090084c1c008000101009008681c0070226010090083800248528108c0804804260080211810099280426008000101201098483c007020224e090084c1c0080219410094b04c1c008188101050048041c0080202402130707a4c0081e0102e08048041c0085002012010983866008020264a01098383c0080219410090084c1c0080006008080480426197
  | 8, 0, 2 => 0x202012010983a5800802020120109848000d8000108c080480426007188108c08048041c0080c0f0080804804260e80202012010983a560080001010090084cf40070202013250084d3a0081e01010090084cf600802020a009008386e008000101201098383c007024a810090084c1c00800010100900838ba0071d01010090084c1c0080202012010983a2200800010d608048041c007
  | 8, 0, 3 => 0x600808048041c3770202012010986400228021181009008386e0080205c10090084c3200818810100900a741c0084c0201201098386600802020120109838000d80202012010983a5a008021195c080480426008188101001098384e008000102e08008384e0070202012010983800358000e00808048041c00702020a001098384e008022d810540084c1c00800060620404024020e7
  | 8, 0, 4 => 0xe010100909838600081d0600808048041c008023c82e08048041c0087181010540084c1c0080202012014e8386e00800010100900838000c70202012014e839040089801010090084c1c0080006008080084c1c2770202012012d84c1c008000101009008480024702020120109cbc1c008970c40808048041c0080205c100900c901c008188101054048041c00802020120109839ce008
  | 8, 0, 5 => 0x6a060080804804260e8000201201098486600702020120109838ba008021b410090084c1c0080202012019884c1c0080881010090084c1c0080e0101201098383c008021ac10090084c1c0080202012013a04c24008040264a0109838660080202012010d04c1c0080c010100900c90260e818810100900838002280c012400804804260e8188102e08048041c00802020a809008386e008
  | 8, 0, 6 => 0x202002130709c00228020201201098643c0080205c1001098384e00800070a0090084c1c00700020120109838660070a81010090084c320080c0c4080804804260e8020201201070dc002289081010090084c1c00800060081704024020e702020127600a501c008000102c08048041c0070e0108c0804804260080c010105004804260e80205c8c08048041c0081881010090083800108
  | 8, 0, 7 => 0x188101009008383c0080c01010090084d3a0e802020120109838000c80a8c40808048041c008023008c080480426008040240213070cd560080c010100909838600080202012010983a660080211810095f004260080205c1054048041c0080c0108c0804804260e80202012010986466008020257c01098383c00899060080804804260e80c01010d304804260e80205c100900a741c008
  | 8, 0, 8 => 0x788c40808048041c008020201201070dc3c008000000808038042600602020120109838008a802021f2090084c1c0089a81010090084c1c0080a8101009008386e00802020120109839880080c0108c0804804260089a01010090084c1c0080211810090084d0c00818810100900838660080e010ca090084c1c0080c010105404804260e80c0101201098383c0080e01010090083800248
  | 8, 0, 9 => 0x10060804804260070e020120109838660080202002130709c3c0089b81010090084c1c0080c01010090084c1c2280226010090084c240080219410090084c32008020201201070dc66008000a00808048041c0070001010091584c1c0070202012010983a3e0080c0102e0804804260e80001010090084cd00070202013360084c1c0080a8101001098384e0080202012470084c1c008
  | 8, 0, 10 => 0x202012010983800d18000c4080804838600071e01010090983860008022d8105c0084c1c008040257c01098386600818810ca08048041c00802020a80900abc1c0080a8102e08048041c0080c010100900838002489c81010090084c1c008000101201098643c0079c01010090084c1c0080202012760084c320080202002130709c660080001010540084c240070001010090986460007
  | 8, 0, 11 => 0x101009070dc60007000101009008380036702260105c0484c1c0080c054080804804260e81e0108c08048042600802020124709838000d8021941009008386e008000c40809008383c00718810105c048041c0081e0101201098383c0080205c100900838660080226010093b04c1c008940c40808048041c00800010120109878f000702020120109864000d81881010093b0041c008
  | 8, 0, 12 => 0xe8300404024020e71401010090084c1c0084181010090084c1c008000101013070c04e007140700808048041c00802020fa090084c1c0085281010090084c1c008020201276008386e0080c01010090084c1c1e8021941001098384e0080c020120109838660080202012010983a740080202012010983a4c008000c40808108041c007021c810090084c1c008000c408460402402007
  | 8, 0, 13 => 0x22b810090084c1c008000108c080084c4e00700010120107079120070202012010983a76008040240213070cc00f680001002130709c3c007000108c08048046e0070205c100900838ae0080004410090084c1c007000101009008640024702020ec01098384e00818810100900838000d8000101201070dc3c00702020b809008386e0080202012016d84c1c0080c01010090084c1c338
  | 8, 0, 14 => 0x102e09008383c007024a82e08048041c0080205c105c048041c0080202028090084c1c0080205c10093b0041c00802118100900c9026008000201201098646600718810100909838600080202002130709c000d8000102e0804838600071e01010090083800248020240324098383c0080202012013a04c320080205cca08048041c008024f010090084c1c008020201201070dc000d8
  | 8, 0, 15 => 0xc01010093b004260e81e02012010983866008188101009009d01c0089e81010090084c1c0080e01010090084c240080202012010983800ee81881010210084c1c008188108c0804804260080006008080484c1c307000102e4604024020070211810090983860008023c88c0804804260080c010ca0804804260e8188101201098383c00818810100900838ba008188116c08048041c008
  | 8, 1, 0 => 0x422c12010983866008718c40808048041c00802020133e0084c1c008000600846040240213702020a80909838600080e01010090084c1c0080006008090084c1c1e70c010105c04804260e80202012134e838600081d060080804804260e80205c100900838000d8022d81009008386e008021181201098383c0080001010010709c00247000c41009008386600702020120109c781c008
  | 8, 1, 1 => 0x10105c0084c240070234810090084c1c008718101009008386e0080205c1009098386000818a800808048041c008021181054048042600802020a00900838002480002002130709c66007021501201098383c0080c01010090084c1c0d8020201201070cc9c0080211810090084d3a008020200274098384e0080202402134e8383c008000201201070dc660070218410090084c1c008
  | 8, 1, 2 => 0x600808048041c2470205c8c080480426008000105e090084c1c0070211810090083800248500101009008386e0080205c1201098383c008188101129048041c008022d82e08048041c00804024032409838660080c01010090084c240080226010090084c3200898060080804804260e89a8c40808048041c0080230010090084c1c0089f81010090084c1c0080202076090084c1c008
  | 8, 1, 3 => 0x23020120109838660080c0101009009d0260e890860080804804260e8718102e08048041c00802020a8090083800248a081010090084c1c008188113008048041c0080202012014e838002480c0116c0804804260e818820120109838660080005c100900838660070c01010090084c1c0080202012010983a800080414012010983866008020201201098390c0080205c1009009d01c008
  | 8, 1, 4 => 0x202012010700044248020201213070c0660080c38c080804804260e80a8101201098383c0080402402134e8386600818810105a048041c0080202012010983801058500102e08048041c0081e01010090084c1c0d8022601009008386e00802024021307078014380205c100900838000c80006010090084c1c3370202284090084c1c0080202012010983800f681e020120109838000d8
  | 8, 1, 5 => 0x211810090084c66008040268a0109838660080c280080804804260e8000c408080480424007020240213070786600800010e40804804260071e01010090084c240080001010092384c1c007188101009928041c00802098120109838000d80205c1129048041c0080251010090084c1c00802194120109838002280a8108c0804804260080415012010983866008022601001098384e008
  | 8, 1, 6 => 0x56020120109838660080a810100900838002480251810090084c1c00802194100909838600080202116090084c1c0089b860080804804260e80202108090084c1c008000101009008486e0070c010112904804260e8000108c080380426007000c40808048041c0070202012010983910008040240213070cc002280b820120109838660081e01010090084c1c008140c40808048041c008
  | 8, 1, 7 => 0x202012012d838000d802024ec01098383c008000108c080484c600070205c1009928041c0080248010090084c1c008000201201070cc9c00702118ca080480426008000101213070c03c007020201201070cc002480e01010090084c32008021941201098383c0080251c10090084c1c00802020760109838000d80c011300804804260e80202012010707800248000c40808048043e007
  | 8, 1, 8 => 0x102e08048041c0070e0c40808048041c008023c810090084c1c008000c40808048281c007000108c090084c3c00702118105c0480426008020201213070c0000d86a01010090084c1c0080402402130707866008140102e08048041c008021701201098383c0081881010090084c240080211810093b00426008000102e0804804240070a8201201098386600802020a0090084c24008
  | 8, 1, 9 => 0x2194100900838002480e0101009008386e008024f02e08048041c008020201201099e81c0089901010090084c1c008020214c090084c1c008000101009008380010702194100900b841c0080211810090084c000d8020201201099e8000d8020201201098380075802024021307078000d800060080804804261270252410090084c1c0080c010100992804260e8a401010090084c1c008
  | 8, 1, 10 => 0x108c0804804002471e0105e090084c1c008000101201070780024702020b8090083800248022d81009098386000802020b809009cc1c0080209810090084c1c00802020127600838002480e0101001098384e0081881010090084c3e0080402403230983866008000101009070c0002471881010095f0041c008040240213073dc660080c01010090084c3200800060080804804260e7
  | 8, 1, 11 => 0x4024ec010983866008021b48c080480426008022d88c0804804260080202013450084c1c008020217c01098384e0080202012010984800228000201213070c06600700010107d0084c1c007022d81201098383c0080205c10090084c240080c0c40808048041c0080001010090084d0c007020201274098386000832820120109838660089701010090084c1c008000f010090084c1c0d7
  | 8, 1, 12 => 0xc0101001098384e008000102e08048801c0070011810090084c660070205cc208048041c0080c0101009008386e008021181009009d02600800010ca090084c1c227718101009098386000800024021307078660070417012010983866008020201201098393e008020240274098383c0081881010090504c1c0080e0102e08048041c008025288c080480426008020201201070001a248
  | 8, 1, 13 => 0x402402139783866008500101201098383c008020225209098386000800010100900838ae007000c4080804804320071e01010090084c32008718108c080480426008023482e08048041c008022b010090084c1c008040240213070cc000d80205c10095f0041c00850010100909838600080c070080804804260e81e01010092284c1c008718101201098383c0080202012010983800108
  | 8, 1, 14 => 0x211811290480426008a581010090084c1c008188f00808048041c008000201201070cc0024702020120109848660081e010106f0084c1c008024a41201098383c008000101009008646e0070c0102e08048041c008020201201098483c0080c01010095f004260e8500108c080480426008000104c090084c1c0070202012010983801438022d8100900838002480a81010090084c24008
  | 8, 1, 15 => 0x2020b8540084c1c0087881010090084c1c0080205c10091004c1c0080a81010093b04c1c00804024027409838660080e0f010090084c1c0081e0101009008386e00871810100900838002480e010a0090084c1c0080202012010983866008000e80808048041c0075b020120109838660080253010090084c1c0085001010090084d3a0080211810090084c008a81e0101009009fc1c008
  | 8, 2, 0 => 0x5001010090083800248000c40808008384e0070a810105c0484c1c0081e0101001098384e008020201201099a01c008
  | 9, 0, 0 => 0x202013250084c1c0080226010090084c1c0080202252090084c1c0085001010090084c1c0087181010090084c1c00800020120109838660070202012013a04c1c008022d810090084c1c008000101009008380024702020120109838000d8000108c080480426007000101201098383c00702020b8090084c1c0080202012760084c1c00800010100909838600070219410090084c1c008
  | 9, 0, 1 => 0x60080804804260e70211810090084c1c0081881010090084c1c008000102e08048041c00702020a0090084c1c0080202012019204c1c008000101001098384e007000101009008386e007000c40808048041c0071e01010090084c1c0080001010090084c320070c01010090084c1c0080202012be0084c1c0080e01010090084c1c0080001010090084c1c0070001010090084c24007
  | 9, 0, 2 => 0x202012010983866008020201201098383c0080a81010090084c1c00802020120109838002280205c10090084c1c00802020a8090084c1c00802020120109a741c008
  | 10, 0, 0 => 0x1010090084c1c007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe03800000000000000ffff000de01e003f8000000000000000000000f0000000038e3e003fffffc3b600000001fffffffffe000000000e0380000fff0000000fffffffde01e003f800071c00007fff800763f007e000003f03ff03fc03fc3c7fffffffe0000000000000000000
  | 0, 1 => 0x3c007f0ffffffffff000000000701ce3c671c000739b66666656f800000000000000000000000000007800fe0000000000000000000000000780fff000e736f0f0f0ccd000000000007e07fe0780078070ffff80000003ffc0003fffc003f800000001ffe0000001ffffffe00
  | 0, 2 => 0x3c007f0fffe38f838fffffffed81e003f87ff80000007ffffff803f007e003fffffffffffc03fc3c600000000001fffff8000000000003c007f0fc0e38f838f0f0f0cedf01c0000000000000066660006f000000003fffffffffc00000000007800fe00000000000000000000
  | 0, 3 => 0x780e38000e736c0c0c08cd7fffffff8007ffffff80000007fc7f1ffffc003ffffffc00000008600000001ffffffffffffffffe0003c007f0fff000000000000000001e003f87e071c7c1c787878676c7f18e1cc71fffc6324cccccd48200000001fffffffffffffffffff
  | 0, 4 => 0x1fffffff000ffff0000fff01800000007ff80000007ffffff80380e000000000000003fffc0037807800fe0000000000000000000003c007f0fff0000000fffffff0000000000000000000000000000000f000000003ffc0003c3c0003b000000000001c01f001fe01fe1c3
  | 0, 5 => 0xfff000000000000000001e003f87fff1c7f9f787878676c0f000000003ffc000000000000000000000001f81ff80000000000fc01f800000fc0ffc0ff00ff0f181e000000007ff80007fff8007f000000000003f03ff03fc03fc3c607800fe1fffffffffffffffffdb
  | 0, 6 => 0xfc3ff80f03f1c707c70f0f0f3127e1ffc078000000000000000000000000000000000000000000000000000000001fffff80000000000ffffffff0000000000fffffffff800000000007ffffff80000007fc0f001fc3ffffffffffc3c3c33b607fc0fffffe07e007e01fe01e1c
  | 0, 7 => 0xffffffffffffffffff000000000000000007ff800739b00000000000f000000003ffc0003fffc003b1fffffffffffffffffe000000000fffe0000000fff0000ffff000fe01e003f87fffffffffffffffffff80e00000000000000333300037807800fe1fffffffffe000000000
  | 0, 8 => 0xfc01f800000fc0ffc0ff00ff0f1f01ce3c67ff800739b7ffffffefbf007e000003f03ff00000000001c07000000000000001f9f8001bc00000780e38000e736ccccccacd7000e0000007007f807f807f878c0f001fc0003ffc0003c3c0003b1f803f000001fffff81fe01fe1e3
  | 0, 9 => 0xffffff00001e003f80000000000787878676f80e000000000000003fffc00379c07000000000000001fffe001bc00000780fff000e736fffffffcd01e003f87ff80000007878786003ffffffffffc00000000000003fe00000000001f81ff81fe01fe1c3
  | 0, 10 => 0xfc3ff80f0001c707c700000001201e000000007ffffe0787878076c000000000000000003fffc00001fffffffe001ffe0001fffe001fce03800000000000000ffff000de7e1ffc07ffffffffffffffffffff80e000000000000003fffc0037800000001ffe0000000000000000
  | 0, 11 => 0xfff0000000f0f0f0c007e00fc0000000073807f807f868bf0ffe03c00000000003c3c3cc49fffff000001fffff81fffffe1ff03c007f0fc0e38f838f0f0f0ced800000007ff80000007878786000000000000000000003ffffffffff803f000001f81ff81fffffe1e3
  | 0, 12 => 0x3c007f0fc0e38f838f0f0f0cedfe1ffc0781c00003830606061093ffffffffffc0000003ffffffc01f87fff1fc70001ce6d9f9f9f7be03c007f0fffffffffffffffffff81e003f800000000007fffffff6c00000003fff8e3e0e000000000000000f01c70001ce6d9999995be
  | 0, 13 => 0xfffe0000000fff000000000000001e003f87e071c7c1c7fffffff6fffffffffffc0039cdbfffffff7c07800fe1f81c71f071fffffffff03c007f0fffe38f838f0f0f0cedf01ce3c67ff800739b7ffffffef80f001fc3ffffffffffc3c3c33b7c0738f19c70001ce6d9999995be
  | 0, 14 => 0x3c007f000000000000000000007fffffff8007e07fe07f807f878ff007e0000000000000000000001fffffffff81c71f071e1e1e19db03c00000000e38f800f0f0f00edf01ce3c67ff800739b66666656fb80e000000000000003333000379c070000000000000019998001bc
  | 0, 15 => 0x3c007f0fc0e38f8380000000007e1ffc078007e07fe07f87ff9f9ffff80000003ffc0003fffc003f807fc0fffffe07e007e000000000e039c78ce38000e736000000000701ce3c671c000739b66666656fbf0ffe03c003f03ff03fc03fc3c7c0738f18000001ce6c0000001be
  | 1, 0 => 0x1c78cfff000e7360000fff010fe31c398007ff8c64800000010400000003fffffc000000000000000000001ffe0000000000000000fffffffffffffffffffffffffff81e003f87000007018606060466bfff8e1cc003ffc6327fffc003fa078000e038fffe3192606060841
  | 1, 1 => 0x3fe07fffff000000000ff00f007e0000000007e07fe07f8078078ff0ffe03c000000000000000000007800fe1c70001c06199999959affffffff000fff0000ffffffffff01ce3c6000000000000000000000f001fc00038e3e0e00000003b600000001ffe001fffe0001ffe03
  | 1, 2 => 0xfc39ff8ce38000e736ccccccadf7e00fc0000000000007f807f80000f001fc3fff8e3e0e3fffffffb607800fe0001c01f001e001e01c3fc3ff80f0001c007c00f000f010701c00007ff800739b7fff8006f00f001fc38e00039cdb03030233407800fe1ffffffffffe1e1e19db
  | 1, 3 => 0xe38000e7360000000007000e3c071c000739b66606646ebffffffff8e00039cdb333332b7dfffffffe0000000001fffffffff03c007f0fffe38f838fffffffedfe00fc000007e07fe0780078070c00001e03f03803e0c3c3c3c33b7f803f001ffff81ff81fffffffe3
  | 1, 4 => 0x3c007f000000000000000000007fffffff8007ffffe07fffff87ff80e71e33fffffffffffffffff7c07800fe1ffe070007001fe01e181fc638731c7fff18c933333352081e003f87e07fffffff8787867ffffffe03c003ffc0003fffc3cff9c0738f19ffffffffff9999995be
  | 1, 5 => 0x3c007f0000e380000f0f0000ec000000007ff800739b0000000003f0ffe03fffc0000003ffffffc49ffffffffffe0000001fffffffff000000000000000000fffffff00701ce3c67ff8007fffe6667ffefc0ff81fffffc0fc00fc03fc03c39f87ff01e0000000000000000024
  | 1, 6 => 0xff00ff0007fff00007fffff80007ffffffff380e00000000000000333300037807800fe1f81fffffffe1e1e19db0001fffffff000ffff0000fff018fe31c398e3fff8c64999999a907fffffffc003ffffffc0000003fe00000f01c01c01f061e181e11db
  | 1, 7 => 0x3c007f0fc00000000f0f0f0cedffe0fff87e07fc7ffc7ff87fe7ec0f001fc00000000000000000001f87ff01e0000000000000000000fc3ff80f000fc7ffc7ff00ff0f381e003f87fff1c7c1c000000000380e000000000000003333000379c0738f19ffe001ce6dfffffffbe
  | 1, 8 => 0x3c007f0ffffffffffffffffffff01cfffff1c0007fffe6666656fff0ffe03ffffffffffc000000000000000000000000001fffffffff03c007f00000000000f0f0f0ced81e003f87fff1c7ffff8787fff6c0f001fc00038e00003c3c3c33b7f873ff19ffff81ffedfffffffff
  | 1, 9 => 0xfc3ff80f03f1c707c70f0f0f3127e1ffc078000e380000787800093f0ffe03c00071c1f1c3c3c3cc49f87ff01e07e00000001e1e1e60003c007f0e00000e030f0f0f0ced81e003f87e07fffc1c787878676fffffe000003ffc0003fffc003f9c0038000001f81ff81f801f81e3
  | 1, 10 => 0xe039c78cfff000e736fcfcfcedf000003f87ff8007fff800078600c0f001fc0003ffffffc0000003b600000001fffffffffffffffffff00000000fff0000000fffffff007fffffffffff1c7c1c7fffffff6ffff80000000000000000000000000000000001ffe0000000000000
  | 1, 11 => 0xfc01f8000000000000ff00ff0f181e003f87e07fc7ffc787878676c0f001fc3ffc0000003fffffffb7c0738fffffe001ce7f999999fbe00000000000fc0ffc000000000001e003f87ff81f801f80780060600f001fc3ffffffe0e3c3c3c33b7fffc70e6001ffe0001fffe66bfd
  | 1, 12 => 0x7fffff000003f000000f00000000007ff80000007fffffffff80e700000000039c03fffffc37df87ff01ffffffffffe000000024fffe0000ffffffffffffff000fe01e003f87ffffffffffffffff8000f001fc3f000000003c3c3c3001f803f000001f81ff81fffffffe3
  | 1, 13 => 0xfc3ff80ffff0000000fffffff007fff00000000000000000000000380e71e338e00039cdbfffffff7df87ff01ffffffffffffffffffffffc00000000fff0000fff0000fc01e003f80007007c007f807f870ff007e000003f03ff03fc03fc3c7c0738f180000000001fffe001bc
  | 1, 14 => 0xffffffff0000000000fffffffffffffffff80000000000000000003f007e000003ffffffffc03fc3c7c0700001ffe00000019998001bce039c78ce38000e736c0c0c08cd71fce3fe7fff1c7f9f7fffffffffffffffffffffffffffc3c3c33b607800fe1ff1c71fe7de1e1e19db
  | 1, 15 => 0xfffe0000000fff0000ffff000fe01e003f87fffffffff800000076c0f001fc3f03fffffe3c3c3c33b607800fe1fffc7ff07fe1ffe1fdfe039c78cfff000e73600000000001e003f87e3ffffc7cf9f9f9ef6fffffffffffc0000000000000001f87ff01e0000000001fffffffff
  | 2, 0 => 0xfc3ff80ffffffffffffffffffff81e003f87e00007018787878666bffffe000000000000000000000000000f01c70001ce6c0000000001fc63873000fff18c933333352081e003f80007e07fe0780078070ffff80000003ffc0003ffffffffe07800fe1fffc71f071e1e1e19db
  | 2, 1 => 0xfc01f800000fffffffff00ff0fffe1ffc0781f8e383e3800000000380e71e338e00039cdb333332b7dc0738f19ffe001ce6d9999995be0001fffffff000ffff0000fff01fffffc078007ff80007fff8007f3f007e000003f03ff03ffffffffe3f8c70e638fffe3192000000000
  | 2, 2 => 0xffffffff000fffffff0000000007fff00000007ff80007ffffffff3f0fffe3f8e00039cdb333332b7c0003ffffffe001fffe000000000fc3ff80f03f1c707c70f0f0f3127fff00000007ff8000787800076000000000003ffffffc0000003ffc0738f19c70001ce6dfffffffff
  | 2, 3 => 0xffffffff00000000000000000ff800000007e071c7c1c000000000380e7ffff8e00039cdb3333fff7ffffffffe0000000001fffffffffe039c78c000000000000000000001e003f80007007c00787878676c0f001ffffff8e3e0ffc3c3c3fb7f87ff00000038e0f801e1e1e024
  | 2, 4 => 0xfffffff0fc0ffffff8ffffffcff800000000007ffffff8000000003f0e7fe338e3f03ffdbff33febffc7f38ff9ff1c71fe7df9f9f9dfffffffffffc0e38f838ffffffffffe1ffc078007ffffff80000007fc00000003ffffffffffffffffffe00000001fffffffffe000000000
  | 2, 5 => 0xffffffffe38000e736fffffffffffe0fff87ffffffffffff87fe7ec7f18e1cc0000000000cccccd48207fc0ffe000000000001fe01e1c000000001c7fff18c9333333520ffff03f87ffffffc1c7ffffffffffff81fc3f03fffe0e3ffffc33ffc7f38ff9fffffffffff9f9f9dff
  | 2, 6 => 0xfffe0000ffffffffffffffffffffffffffff1c7e07ffb7fe67fd7fffff81fc3ffffffffffffffc33fffffff001fffffffffffffffe1ff00000000fff03f003f00ff00f0e701ce3c67ffffffffffffffffffffffffffffe38e3fcfbf3f3f3bfff803f001fffffffffffffffffff
  | 2, 7 => 0xffffffffffffffffffccccccadf7ffffffffe07fc7ffc7ff87fe7eff0e7fe33ffffffffffff33febffff83ffe1fffff1fff1ffffffffb0001ffff000000ffff0000000018000000001f8e383e38787879893fffffffffffffffffffc03fc3c7fffffffffffffffffffffe001fc
  | 2, 8 => 0xffffffffffffc0ffc0ffffffff1ffff00007fffff80007fff8007f3fffffffc003f03ff03ffffffffffffff001ffffffff81fffffffffffffffff00000000000000000007ffffffffe07fffc1c7ffff867fffff80003ffffffffffffffffff80003fffe00000000000001ffe03
  | 2, 9 => 0x1fffffffffffffe0001ffffffffcfc01f800ffffffffffffffffff1ffffe3c67ffffff39b7ffffffff800000003fffffc0000000000001ffffffffffffffffffffffffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe97a01004926db2112ffff000de7fffffffc924924a56d555557d4dbf6b6641b6faebe943fffffc3b7244a4895fffffffffeaaaaaa0ace97a9325fff6db6b52fffffffde37ed6ffaedb75d581c7fffd57f6ff207e240927f03ff03fc03fc3c7ffffffff249249295b555555f53
  | 0, 1 => 0xffffffffffffffffffffffffffff03ce3c671c124f39b66666656fa4894912a49249252b4000000000dfb5bfeb2490412051555555f53a16947a8fff6dbef76f5f5f5cdf5a40b448124fe07fe07a807a878ffff8040124bffc844bfffc003f89225244bffe9249481ffffffe00
  | 0, 2 => 0x6fdadff5fffebafa78fffffffedb7ed6ffafffe596d347ffffffd4ffa97f36bfffffffffffd57fc3df244a4000db7fffffa4aaaaaa0ac27c84ff0fc0e38f838f0f0f0cedf03c0080208124908966660006f36cded9bfffffffffffffffffd596fdadff5249249295b414141953
  | 0, 3 => 0xa0694788e38249e736c4c4c48df5b76b6ed0005b6dadf80000007fc5a15b36800249252b4000000087b66f6cdfffffffffffffffffeac27c84ff0fffcb2da68f5f5f5ca9b7ed6ffaff271c7c1c7d7d7d7f6c7e18e1cc71f6d86324cccccd48200000000db6db6d6a4aaaaaa0ac
  | 0, 4 => 0x1feffb6d000deed0000fff01ed9bdb37fffedb6f76fffffff803edf8040124bffc844bfffc003784f909fe12010412051414141953fffffffffffdb6deedfffffffa9a4894912c9200000005555557802dfb0040124bffc844bd7d4003f8d901b120493d01f481fe01fe1c3
  | 0, 5 => 0x49129225fff4924a40fffffff0053f4a7fc7fff7dffbf7afafae7fedfb0040124bffc844bd7d4003f96902d120493f81ff81ea01ea1e3fd93fab5b6dfc0ffc0ffaaffff193e4008024977d90897afa8007f092012240927b03ed03d403d43c7fffffffffffffffffffffffffff
  | 0, 6 => 0xd837b00f03f1c707c70f0f0f3126c1bd807812082024285050518036cded9be49249252b6aaaaabc01244a4895fffffffffeaaaaaa0ac6ddadbb50000000000aaaaaafa9a4894912c9212490895555557ab2dfb5bfebffffffffffd7d7d73fe06fc0edfb6c07e007e01fe01e1c
  | 0, 7 => 0x6ddadbb56db6db6b52fffffffffc91292257fffffffffaaaaaa82b3fff8040124bffc844bfffc003f9fffffffffffffffffffffffffffffff254adb6fffb5bfffff000fe13e427f87edf7dfdbd7afafae7ff81e00401249b6c844b7774003796fdadff5ffffffffffebebeb9ff
  | 0, 8 => 0xfea5fcdab6dfe4ffedff00ff0f1f4bdebd6fffb6df7bb7ffffffefbf207e240927f03ff03fc03fc3c7c2f00200924db64225fbfa001bce079c78ce38249e736ccccccadf7640ec48124f607fa07f807f878edfb5bfeb6dbffed6ffd7d6833fffd4bf9b5fffffffffffeabfe1ef
  | 0, 9 => 0x49129225fff4924a40fffffff0012e425d80000000000505050654fedfc952b6dbffed6fffffc00379d2f60a11b6cdb74a6dfffe001bce97bd7adfff6dbef76fffffffdf5bf6b7fd7ffedb6f76fafafae54c93212643ffd24929015555542a7f903f120493f81ff81fe01fe1e3
  | 0, 10 => 0x9025200a00014505870000000125bf6b4c836dfffffe97afafa87fd244a48976d92480003fffeabc01ffffffffb6dfff6b7fffff55fffe97a9325db66db2112ffffaafde0000000036db6db5a92aaaaa82b381e00401249b6c844b77740037800000001ffe9249480aaaaaa000
  | 0, 11 => 0x49129225fff4924a40fffffff007e40fc48124fe07fe07f807f878d204a40140000000000282828c01fffff320db7fffffa5fffffe1ffb7ed6ffafe4f3cfcbdf0f0f0ced808001107ffa4925207afafae0024894912a49249252b4000000001fb27f56bffffa5ff81fffffffe3
  | 0, 12 => 0xfffffffffe4f3cfcbdfafafafedec1bd80781e0a283c38707071893fffffffffff6db7bb7ffffffea7d0f7af1bc70493ce6d9d9d9d7beb7ed6ffafffffffffff5f5f5cffb6ed6dda80000000005555557d4c08001103fffaebe9e155555411040908f01c30493c6658989891be
  | 0, 13 => 0xfffe0100492fff2112ffff000fe37ed6ffafe071c7c1c7d7d7d7f6fffffffffffffffffffffffffffe4f909fe1f81c71f071e1e1e19db27c84ff0fffebafa78f5f5f5cedfdbffbf7fffffffffffffffffef89f213fc3f6fbefedebd7d7d73ffd2f7af5be78493ce6dddddddfbe
  | 0, 14 => 0x25c84bb00000000000a0a0a0ca9ffffffffdb6ff27ff6ffd57fffcffa97f36a49249252b6a802a8287fffffffffc9e79f97bf5f5f5fdb27c849906c0e38f810f0f0f00edf03ce3c67ffb6df7bb6eeeeed6fba5ea4c974d0924844bbbbaabf79e4fa4a95a696db6b7f9998001bc
  | 0, 15 => 0x27c84ff0fc0e38f838f0f0f0cedfe49fc4a924fe07fe07f857f9f8ffffa4c976dbffc844bfffeabff806fc0edfb6c07e007e01fe01e1ce079c78ce38249e736ccccccadf793ef3e779e5b6fbdfe6666656fbf2dfe27c9b7f13ff17fc2bfcfc740d28b100004934a6c0000001be
  | 1, 0 => 0x1d6adb6d000ce640000fff010b421429000492084480000001064894912bfffffffffd555554159244a4895fffb6dbddaaaaaaa0006ddadbb56db6db6b52fffffffff93e427f8780514781c707070676ffff8a54924bffcc66ffffc003fa2f0850e438fb6c3192626262841
  | 1, 1 => 0x37e076fdb6036002d00ff00f087e40b448124fe07fe07f807a878d204a40140000000000282828c00dfb5bfebe79451e471ddddddfdbfffedbb5492fff2112ffffaaffff4bdebd6c9200042125555557c489b2137400028a2c0e00000003b60000000049200094800000aa000
  | 1, 2 => 0xfefdffdef3cb6df7bfeecceeafffe40fc48124ec06f607f807f850c9f213fc3f6faebe9e3d7d7d73b64f909fe1681c41f051e141e19d3d837b00f02d1c407c50f0a0f31074bd82847ffb6df7bb7fffaa86f2dfb5bfebcf2db7deff9393933fffffffffffffffffffffffffffff
  | 1, 3 => 0x9225244af3cb6df7bf4444440567034e3c471c124f39b66626646fbffffffffcf2db7deffbbbbbbffe499093200000000000000000153ffffffffffffbefefdfffffffedfe40fc48124fe07fe07f807f878c97213ec3f03863e0c3c3c3c33b7fb27f56bffffa5ff81fffffffe3
  | 1, 4 => 0x26c84dd000082090280000000a9ffffffffffffffffffffffffffffedffdfbffffffffffffffffff7c06b40ecbb6c074007001fe01e18168428520c3db618c911111102093e427f87e073cfc9d78787867fffffa441524bffc844bfffc28ff9e4fbcf9dffffffffffbbbbbb5be
  | 1, 5 => 0x27c84ff0d80e38b038f0f0a0cedc01082047ffb6df7bb2aaaaa82b1244a4897ffd2492903ffffffc00dbb5b76bffe9249481fffffff53491292250000000000aaaaaaf00703ce3c673c924f7bb66666ed6f805680c9524806c004803fc03c38000000000000000000000000000
  | 1, 6 => 0x6c80d890249c80da40ff00ff0a1ffff4992ffffffb5a97ffffffff381e20c130c0924844b333222b796fdadff5f81efbfb7fe1e1e19ff0000dab52490004a400000fff0186c10c18861a490420199999a9049321264000092484480000003fe49909f21c81c11f061e181e11db
  | 1, 7 => 0x25c84bb0fc04104800f0f0f0ca9ffe4fff87e4ffc7ffc7ff87fe7ec9f213fc249208240a28282832a7204a4014000208090a000000000fca5f89a249fc5ffc7ff00ff0f3b7ed6ffaffff5d7d3c7fffffff6f81e414230c092694db333000379c0f38f19df6db7deedbbbbbb5be
  | 1, 8 => 0x6fdadff5fffefbfb7affffffffff03cf7ef71c124fbdfe6666656ff68ded13ffffffffffd7d7d7cd5800000000000000000000000000027c84ff09008209028a0a0a0ca993e427f87e4f1c7d3c78787ae76c9f212ec12038e08043c3c2833b7fbf7ff7bffffb7ffedfffffffff
  | 1, 9 => 0x9025200a01b1c707c70505050126c1bd80781b0e382c3878785189360dec03c000514161c282828c49b06f601e07e30c0d8a1e1e1e60025c84fb0e00208e030e0e0e0ceddbf6b7fd7fb7fffedffafaf867fffffff76b6dbffed6fffffea83ffe903d120493f81ff81fa01fa1e3
  | 1, 10 => 0xe179c7acfff6dbef76fdfdfdedf0000b77d5b68006f7680007ae00edbb5b768002db6d6fc0000003fe9225244bffedb6d6a5ffffffeac000000006db4924a405555550007fffffffffffdf7f7effffffff6ffffc952a49249252b6aaa8002a1244a4895b6dfff6b7eaaaa000ac
  | 1, 11 => 0x6c80d8902494804a40ff00ff0a1dbf6b7fd7f6ffe7ffefaf87ae7edb76b6ed7ffd2492903ffffffea7c0f38fdfe78493ce7f999999fbe9225244ab6dfe4ffed55005505001b603b56db01f801f807a806072dfb13fc3ffffffedebd7d7d73fffffc3262925ffe4225fffe44bfd
  | 1, 12 => 0x66f924000002d000000f0024894912fffa4925207ffffff803a5ef4601b6db6fbd4bfffffc37d244a4895fffffffffeaaaaaa0acffff254affffffffffffff550fe7ffffffffffffffffffffffffffc9f213fc3f030c360a3c3c3c32a7fb27f56a493f81ff81ff55fffe3
  | 1, 13 => 0xd937b22ffff5964ec5fffffff007fff4992c9249200005555557d43a5ef5eb78e09279cdbbbbbbbf7c9025200adb6db6d6a4bebebe6acffec0100492fff2112fff5000fe37ed6ffadb6f507d347fd57fff4ffedffbfedb7f93ffb7feabfffc7d2f7af5bb6cdb74a6dffff55fbe
  | 1, 14 => 0xffffffff92492494adaaaaaafa9b6ed6dda80000000005555557d4ffa97f368927fb7fffffc03fc3dfc0f00201ffedb6d6a5bbbaaa1bce079c78ce38249e736ccccccadf77fdeffeffff7dffbf7ffffffffffffffffffffffffffffffffffff6fdadff5ff9efbff7fe9e9e99ff
  | 1, 15 => 0xffffb76fdb6fffb5bfffffaaffe5b76b6ed7fffffffffaaaaaa87fedfb5bfc3f6ffffffebd7d7d73fe4f909fe1fa5c77f075e1ebe19dfe97bd7adfff6dbef76fffffffdf13e427f87e1f5d7c3c78f8f8e76ffffffffffff6db7bb7ffffffea69025200a0000000000141414600
  | 2, 0 => 0x9025200a6db7df6fd755555505613e427f87e071c7c1c787878676fffffe6400024925202aaaaa82a740d28f11c70493ce6d8989891be1f8638730009241089222222520dbf6b7fd5b6ff27ff6fad07ae7cffff8040124bffc844bfffc003f96fdadff5ffff7dfdfbebebeb9db
  | 2, 1 => 0xfc81f890249fc9ffd2ff00ff0f7ec1bd80781f8e383e38787879893edffdfbfcf2db7deffbbbbbbf7de4fbcf9dffffffffffbbbbbb5be00016cda249000deed000055001ffffd887a5b7ff92cbffff851ff3f207e240927f03ff03fc03fc3c63f0c70e638fb6c3192666666a41
  | 2, 2 => 0xb6ed6dda000b6db5bf0000000ffffff4992a497ff90897fffd57ff3e1ffde3f8f0d379edf3b3b3af7c0003fdff6da001bdda0001ffe034812900501b0c303420f0f0f3127fff00802497ff90897fff8007f0000000000009248448000000159c0f38f19c70493ce6d9999995be
  | 2, 3 => 0x24c8499000000000000000000a9c91292257f279e7e5ea82828022381e77ef78e09279cdb3333bbf7edbb5b76b2480000001555555f53f27de7ce92492494ad888888a8912e425d81207007c00785078674c9f213ffff938e3e0f7c3c3c3fb7b06f600003638e0f841e1e1e024
  | 2, 4 => 0xfffffff0fdbffffffaffffffcffc91292250005b6dadf80000002b3f3e7fe739e7f27ffdbff33febffcff39ff9ff1cf3fe7df9f9f9dff6fdadff5fc0e38f838fafafafedc81290050001a692cb80000002b24894912bfffffffffd55555415800000000db6db6d6a4aaaaaa0ac
  | 2, 5 => 0xedfbdfbde38249e736eeeeeeffffff6fffd7ffffffffffffaffe7fc360860c4000000000088888948202b4064a0000000000015401e10000000000c349208401111110007fff6ffafffffffdbd7ffffffffffff93fc3f4bfffe4ebffffc33ffeffbdffdfffffffffffbfbfbdff
  | 2, 6 => 0xfffe01006dbfff6b52ffff550fe7ffffffffbeff6fffffff77ffffffffdbfebffffffffffffffd73fffffffbb5fffffffffffffffe1ff0000000049201b0012005500006703ce3c677db6df7bb6eeeeed6fbffffffffff3df7fefffbfbfbffff903f120db7fb7ffa5feabfe1ef
  | 2, 7 => 0xfffffffffffffffffffffffffffffffffffff6ffe7ffefffd7fffeffbf7ff7bffffffffffff77febffffb7ffebfffff5fff1ffffffffb00016cda00000094ad0000000018000000000d86181a10282828093ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 2, 8 => 0xfffffffffffff6ffedffffffff9ffff00807fffffb5a97fffaa87f3f76feed4927f03ff03feabfffe7fffff76bffffffffa5fffffffffb6ed6dda00092494ad0000000a9ffffffffffb7fffedffffffd7ffffffeddbfffffffffffffffffff80001b56a0000000000000155e03
  | 2, 9 => 0x1fffffffffffffffffffffffffffffb7feffffffffffffffffffff7ffffebd6fffffff7bb7ffffffffa48900003fffffdad49555554159fffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 333 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 333 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 333 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 333 then wireAt i else 0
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
  | 5 => 3
  | 6 => 108
  | 7 => 809
  | 8 => 687
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb44fe3c07b356f3c26944610
  | 6, 0 => 0x932ba7cd91ce773f914d7e718ee5be638de4a6018ca18a9e88f4729688d53ea8815a7afd7a36e588779cbb53761c603a73187e0b72a9809b711d73a66c8ef23265dea3e36593046764bbbd9a6458e7ed6360bd34630cbe4b5f12261f5ea01e925c4f2d535b203e1a58eb675c56226b98532cb10b51775ac5514164324f6aa4cd4e6c99324d7192b64953b4ad482b6c2f46435e3c44adf7ea4483c76c3f849cf8393cb7cb37e2bb07291d5f2b28ffb0741be984721abee1f51aaad91919a84a20165781a41433c33c141bb807119b943111614ffe0e65cc8d0dbcf7b10cd35b910b3be7c5085a0a3d076c7c30065386dd061a405d05f6bbac047958ca041fcc3e
  | 6, 1 => 0xfef41777fed91156fe724246fb0c773cfa76ed8cf99bf9e2f8ce2a07f77cc70ff2dcf5f3f2affc07efee59c5ef680235ee843f1fecf4ddb2eb725283e768ec66e2aba4c0e1adce11df9518d8df295f8cd78f67f3d699153ecfc397b7cf063c7fca45c703c713eeedc389734fc20c212ac1bdee8fc02136febebbf161bb6bb953ade04cb2abc571e3a780fe4da608fdbea5007c70a2993d119f1192599b21124d9ab33d7c99b96ccf95fcfd8c943b8237
  | 7, 0 => 0x1338119412f79db512a0fbbf1297dbf8128de7e8126be41312373fbc12344f2212244500120d0f3e11a83f7a11279cb4105fae6e10215d4f101631ce0ffd77280ff995ac0f682ec40f63c4990f6354fd0f3ec5f50e657e930da73adf0cf334f70cebf57e0cbe7aec0ca67d530c51f0e90c18f2de0b6c7e5f0b6370810b5267ab0b35b8ad0aec1de60a6e173a09451ef709380fd408d256430891d3ec08188a68076ca8b506efe27e0693111506702c4b05f4b6be05bb124b0551fde504f27c6e04c274a2039d8bc80393a405031c44c00313303702d6b59702a5da070285c8da01dfc60501d9bbc601c8edaf018e46f800e3454100ddacaa002483ea00173993
  | 7, 1 => 0x2557a55d24d1ae5b23f4142323d66c0123cbd7ca236cd5f9231042d722ee6797228314d12280519e2277646122508b892116864820e5525020d44a1520cdd001208cfc25205b4efb20525893202c095d2014f6c61fc36eba1f23ed1d1e7de7211e78be8a1e6fda161e54eed61e502afe1db0efb71d79596f1d5524821cf51ab41cbc460c1cadccc41c355ec21bf5e1041b6db82a1b06643c1afada881a05dbac193520121931313f19011df918fa93691815c0da180efdfb17f479d3177f261c17650aec175808f01735268416d9da4616c7f71f1626f008160187df15bdb9671557faf4153fddbe153bfe3614a27132149189b61467593813cca60e1381e6ae
  | 7, 2 => 0x34fe19b3349f4f66347febe233fed9d133aaa62733a2557d338ca33332f050173293c93d32607e9c325fc7243245056c31cb1f3230f8a76830e893b330c187483096061d30166e862fc5c9d62f996bda2f8cbdb42f3b37e52f33278a2e8bd2fe2e2e78a52e2d98992e1b1a982d9ecf902d3c4e342d0d3d162ce16d0d2c89e7172c51623f2c46766c2c1954252b6bd6b12b6264c42b57d14a2b41ce8e2b03cfe62ae907422acad5e52a23497e29689b0729118cb728fb3b4428a985ec287f38ec28727a44285c4dd9284b8a6b283e332628370b722829122c2800a8b1277030e4274327e326bde4b62690bff9268b5817268122ff265d765725b09a14259602d1
  | 7, 3 => 0x4b96cca04afd9c0d4af7ca634ad8304c4a35a3c04a1e2fb049dd75b7497468f2494aa0a14924730148eba98648a084564891d0b5487a7262485aadf047bfe5134763d51246ef871d46a7880d465e16164640145345d30e8d453b51c8449cab7f4483c76c446036eb444248e843fcd50743ca99a44313e07742b7951a4238d4a841d1236f41b9b3a141a332174128b8584062af313ffaff393fea01423f0ca2f23ef440913ee014d13ed82e5f3e7a741d3e06d4c33da1925e3d6d90453cf239d73cc63f523be1bdfc3bdd40a63bb7bdcc39a231d3398a6ff0395d73d2393e2975393cb7cb3782deef375a48f836e9b4de36c2c610367e9fd235a094a83580e82b
  | 7, 4 => 0x6275014361f528b461c4ca0961b2090b6107235260e0af3a603d677f6039df88602730d05f57bf115e7a48b85e0501665dd1373a5d2738d75cc31b125c5bc6d95c13b8715bd7019d5bc1c96e5af9d14a5a82492a59a76ea1595a399758990b0c57b36da4577cac46575c89275705487256d22b9056b5173b56b3e7e056a319c956832d61566cd1dc55e5f96d5525312454ab2a7e5498acb3546fb41b54323c2253e2c529536da2d1536a91e252ffcd5b51faa84251d60f3151d1fa4751b27c0b511fbe8b50f773b750f65963506bb8a34fe2b4ad4fddbd464fb93aca4f3dc68f4eddeff44e04f6154daf738d4d00fea84cdeec904cafc42b4c83a5fa4c7b214e
  | 7, 5 => 0x7b1569587add95107a4dbe1a79ceda537908a76b788830f1787a557c776d562d774daf85765476527618654275ae762f759330d2757ec6317567283f7516bf6674e40e3c73e0f25573439d7772fb49e772bf37277289c44272562a0c724ed3ca710a37f76fc629b76fb3b7ec6dff6f096df22b9e6def1a866d5cf94d6cf2dada6ccea5ed6b7f01cc6b606f4e6b56f87a6b04a4196af397156a96cf4869bc5eab6903158268d49d9f68631a7e6841a67f683c854e67fe6ecb67fe4364679e922067887f6667506bad673ef0156672b208665459e065a550f965a3f96a65a07173653b971b650c1ec564e7d4c564e4a61b641f140363e0daa362fb6819628166f9
  | 7, 6 => 0x8df3f5888deb1aab8d6c3d408d3346fe8c8f94688c1de0528ba28f498b02c9b08b00c48f8aba84428aa6c8a88a6c67b38a11c34589a8159289943981898c180c8985c13e896d434e88db1f0e881bae098812a9be87ef607b8739ef8786edd94586d476138676cf7185ab29b385325e868494ef128470c927846045eb84554d61842f35f4842ce8478418d0d183f37ebe83b5fb2483a1def08395fa12837e504a82f8317e81d34bb5817ed1328168d1ec8159c9f0809a223980761e007f7740317f6653577f16c98d7f03fa247eeebb767ed72b9e7eb23ee67e5bbcb07e5349947e36f1407e0913087d573e807d033f977b92d5907b4e4f277b4e07a07b286e4b
  | 7, 7 => 0xa4711767a450281ba407a841a39b1c5ea3120dc9a2d4b0bba2d128c4a2836283a11e80c9a11191f4a0ab992ea0331f3ea00a0aa49fc3045b9f6208409ee8402f9eb668fa9e6d2d9b9e57715f9dbfc3e49d693aad9d68ba619d2c109c9d1992669d0b531e9cb6c4159c542b6c9c115c8e9b0d9c679a9a9c9d9a323d8799ffa31e99f3d263993a630598f0df7498ede31198d5e95c980446f197ad9c0c9791c134972ba97397258909956f33f794825f8b93f25271937bc7e493745b2a936d051b922dcc2591a80fb19181ceca91755c6c916f5921915e54919113a2ba9112bb2190faa97290f27a009004c8ca8fe4f7088f71a4c18f0d1f5a8ec5d16a8e51afca
  | 7, 8 => 0xb95c4acbb8e1ccfeb8d0c4b4b8adcae5b83022a8b8160f6db7d46b43b7ae08a2b7a1f54db777c4cfb7599c14b6783b91b5f12616b5f03dbbb5e76f9bb5ae34cbb5582c3eb4a9bec8b3f5b8e0b398956eb335e757b2de4f3db27856c8b1d6f7a8b10c4537b0f7444bb03607c1b01c31fdae532b4aae42d19aadab6a14ad2eddccac9d4b7eac65906aac013418abfe9dd5abc4f88bab8d39dcab4a57d0ab40e85faafa63baaabf32c1aa7b3ef3aa1d5a1caa0b4670a9873909a95aa311a8dc3fafa84df81ca84c7657a8492c8aa7e08a16a76d6ab2a7243d11a6980beaa6935b48a668c145a6620a5da626a7f1a5efcd55a5b70c88a53e5d47a5196083a4e9eed6
  | 7, 9 => 0xcd679067cd5ae5fbccf611f9cc478247ca4e20e1c9c9b956c994b0ecc8c84686c8bc9a67c8bb1e6fc81f2730c7d6cdfec639282cc6380503c61e73d1c61d2677c5c05a0ac52bd675c45d8fa7c412c2bac3781d1dc3031b4ec30144a4c2aac395c2938dd3c244f79fc2346079c22fc1bdc219e298c1ef4465c1e6d52bc18604b2c1609695c1498822c1275bc5c11c134cc0e62d03c07bc497c047c27ec03691f8c00c683dbfee87bcbfe9d392bf9eb5febf9a88d3bf6c937fbef6fdbcbe8be309bdaed146bd8f8998bd816734bd57b953bd343ab3bd0f724abcd86f7ebc1a0e58bbfe3380bb43bf1abae25455bace1b3bba7e2584ba4cdd92ba1050b3b9a197a3
  | 7, 10 => 0xde96f6d5de6f68a2de495e59dda7b50cdd777b33dc9f5b07dc536908dc0f8a94dbef145fdb8b9fa6db8828b0db620d20db57c61adb126aabdae8fa02da8eb38fda7d8061da2b0fa7da222d67da208f12d9ec8cf9d9c529f5d969bdaed9653f2fd9520ee0d92f797bd90dbaecd8c49050d8c02ba6d83d9c09d7afbafdd79fc674d73a597fd72631afd70c6e5bd679cc0fd654ba97d63718a9d633f60ad5c22955d58d2b10d4d97a80d4a27a0dd46a395dd3dcceafd39c51fed34f0269d2abcf64d140bed0d126340dd10cbcb7d0f8e240d02833bad008803ed0070b00cfb91ec9cf8088dccf7276c2cf1008b0ce7c240dce46616dce143b7dcdd53e1bcdd1fc9c
  | 7, 11 => 0xf264f621f10f8f43f0efa983f0eb88a8f0b138d6f040f900ef20aaeeef189e53eefdf988eee682d4eece64ceee9f484bee70aa8cee67cfafee5c41c7ee0f2c2aedacc351ed755617ed0991efecf599b6ec63bf3bec35844cebadf43beb7388ebeab87239ea86bbdde9ba1903e99abfefe965b42be95de944e92f5526e8bdf12de8b96856e88adf22e7e1bd1ee7d16894e776c717e69c1567e668c321e5cf861ae4fa7372e485ba91e3d9d697e36e83d1e2e68686e2e25028e2bad37ce2269ec9e17f25fde172a024e13de105e123dac1e07e1902e02ea024e0277a65e01c9ac7dfdd4bbcdfcc4edcdfc005fcdfaac59fdf7e4a35df358e02df2f56a6de98d7ab
  | 7, 12 => 0xffd52eb8ff958801ff4f8afffed634b2fed42663fe8e9fb3fe49696bfd9c6aa0fd5d2f32fd4ed7b7fd3b8b21fd31deb4fd1e2335fcead502fb8547f4fb7b65c8fb44f4a7faa06856fa2ef616f99bf9e2f9494da8f93ef3d4f900f0f7f8f9f519f85763bff80362d7f7ea53a7f7410804f6a6a6fdf68d021cf5ef30d3f59009adf4d3bca8f494a606f48dc47df4737d4cf3c280c9f380d692f3288bb9f295e96df28e22a6
  | 8, 0 => 0x1526407d14a557e0143b447a13d5d67113753dcd13741cbf136fccfe13172ba712859ef0127e084311f56dd811f2fca411aa665d10fb98ac100ddd370fc3b1df0f3fa5900f0eb80d0ebf39420e0815b50dcb36fc0d1f0d050d0d0f390c96cc030c8c6ab90c773f860c51f0e90c0d30c80bfe0a830a944c7d0a7c280e0a39349c0a1fa6d609d68ccf09b19a35098434f4092d7b5908f35af2089092cb084ce4640833f081082f42f207db97c807c4f17b069910f8068a02260650719205dedabf0542e9eb053879fc04f8aa7204d9263804c063540455b2390449746d03b7b65303976f4402364b0c0225911701dbcf080177affb011ae94c00ddf2a300274461
  | 8, 1 => 0x2e4d59812dc2dfc42dbc729b2d8ab2772d85324f2c75d4d22c6412602c1b908a2b7606152b6edaf12b6276682b25da452a92cbe42a709c1529c14690299e18fb298a64c9294880552946da2728e43b1e28c93b4a281f543527b71d742795f4ba2629e4ba25b09a14254a64ef252c39f924ebbc02247c3e7f2406283b23d66c0123ba19b0237cdf752374e4992337f35b22a83ace227957f7209f677720413c611fdf7d941f598dcd1f233dd11e1f0c7f1dedaf2f1d6cc1251d12c60c1cca14431c4f9d401b2c93f61b23c1681a3c9bce1a19358c19cec221191da05118d249fc1884162217beeb921795e897165c071915ecdf7b15d5932115c9f8f415837862
  | 8, 2 => 0x455186bb44fac76444cc331244bce07c43ce3f714328eb0142a966054273a13c426ce24241f729fd41bedf3841a5e61041579f7d4127055141082a1640fbaa51404f1c0b404bf1993f465bba3f3c68383f2081f13ef803273e95daab3e1d5bad3dd5d1c13dc259163d64d1663d5b38783d4653de3d421e443cecc7523c82caf53c5a87423ac240543a909cad3a5d6d8d39b9f00639b588833958a0f338e13390386f3fd637db8c59379bce5137839df3375cae6736c21e2336b8da2f36703f8936650291360b263135758c3a353ad8eb34f24128343d60ba32f7a626322fe9df31caa44b31b11721315b8c38315793512efa42272ed6cecf2eaf12402e5ad0f4
  | 8, 3 => 0x615fcb71611f4c9560e283725faa0f485f0070025e7a48b85df356535df314645d9313835d16d8ca5ccd19515c4f4d0e5c2d31435b9300ff5b642e405b03cc9f5abc8ed05ab1743c5aa362225a9e160e5a659f515a04d7e259ad0f6d586cdc5d5843cc1457071c3856f6dacc56e8bb2356cab36255ca6f1f5566f34b54faa4b6547a381d53f686ff53f2a6e153af9a6d53a138d5536d36bc52d9dbb35288adbf5259d3f651e8ca485169f3c25146eedb4fb656414f47666b4f23b3f54ea4dd984d8b8bdc4d654bd94d60ad1d4d1f0d0a4c976bcf4c197ce34b8bd0864a65ae6f487a726248729a8747b97a1f475dbbe84732c7a14719203d4674aa7a462a81b7
  | 8, 4 => 0x7432ac4a73f5bfea73f2d57473f1f2d173c806ee737eae2a730253f4723112c2722f1a60716e180b712eded37124643070c409cc709f29e0709007b3701cc08b6ff842d26fe334a96f7703606efb5b9c6ecbe70b6e9f6f316e6019a66dc9ac696db13d6a6d9071996d097f346ce1db266ccba2d86c7230226be59fe46bdfc9916ba28d866b6945db6aa615616a971b296a49ed7c6a2305c369a020e96992b6f7698745fb687be4eb686b79bd67fd978d67c38335670c27f9668492776673a3f365bf9eef65a9e55465a07173658d4dec6589e6d0650d018564ea79b1642c250c640b0b2163e0daa363c0dad36379968f6341849a632cf89862e4a824623d59bb
  | 8, 5 => 0x8a4c2110890870db887fc3178754b390873e4523873abcfc86ca8c4985e9baae855fe176848e7339847d64f584515c628418d0d18324efd282f60cfb82bdd06b8269d18281a96b4a81825f168162dfe380f86743808328c38059a252800163fe7fe33ba27fd0a08c7f3218677eb1fcf27e66cd0b7e29b6107e1a41d17df89e587d8efbe07d7af2fe7cd1c3137c5b23ec7c5139427bf5a68f7be224367ba151157b9511f57b71e4607b34b1e67b0689127ae5581c7a7d51517a72d5957a11fe8b79eac4a479e8677d796de2c7789c2ad678684b4e77666fac775fe21d76f5200b76ccd572769239d8765248257610422375a33844757993917506df3b744b2fc6
  | 8, 6 => 0xa8249728a7da70eca7d86a90a7b45779a787170ba729c84aa6c36e48a69ea38aa570bcdca4b1058ea3bc95ada31aba40a1f93924a11191f4a08a9f8fa02f27be9f9d36f59f665d639f1e214a9e6b37349e57715f9e2ebeaa9dbed3489d99e6009d7dd3be9d5b548d9c2db8489b2729919af4a6149a6fb1559a2e810c9a24df7599e605dd9980045f980b9786971576b396bfd52d95a5e40294ba15be93ed392e92e0a5cc92b76c1d9247594f92271bc392251e769222e770916cbbed90ca03d590bdf7528f7b7f1a8f50254b8f2bc7448e6174548dbb17a38d7050208cf9d90f8cf5db518ca08ee28c564a1f8bfe1f158bd5dd3d8b313f378a80765f8a59084f
  | 8, 7 => 0xc1a17268c1905420c11ea7c2c0b1d38bbf203be4beaa9bedbe46a967be137c31bd343ab3bd29a123bca839f7bc61b383bc493651bbe65413bb73ec4ebaf6b536bac7e909ba6412eaba5dd02cba1050b3b95c4acbb94a71c2b91526ddb8e99161b8acea46b777c4cfb7304f88b6b87180b5f3d32ab5c96880b54ee1f2b398956eb36f1e86b359fd8cb2f317fab2c3d893b288bb04b21132e4b1c03c6db1b07a29b12b8a76b0ba412eafe6373aafb0ccd5aec60e88ae42d19aae0840e0adb40031ad2b887fac905a35ac6a2aeaac36fad4ac0707d9ac03c689ab8d39dcab8343f3aa8f5ebaaa179779aa0ea173a9dcb0daa9873909a9167427a87d0737a854886d
  | 8, 8 => 0xd70629ebd6d9413cd5a17579d56e1b5dd54d50f2d544fd3ed4950c5cd4555e61d4029aa7d3770f2dd33ae6d7d3360f72d2ffd68cd2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed220727dd170931fd0a58c92d0a04b2ccfe6bf07cfa4eee7cf2bfc21cd2c68a3cd221a8ccd087d4bccf611f9ccaea0ebcbf8a2e1cbc2a3a1cb644391cb4cccc0cb22ca65cacc134fca4e20e1ca247a61ca0f6bfbc9317ce4c88e04d1c7b2b977c7a1eb60c78ef939c749d4ecc712a95cc6961c3bc665ab70c65c11b6c57106b6c56e85b2c4fea445c401c7bcc3fbbc62c3c94e1ec3b2d527c397ce49c31a71ffc30c1d85c2f82f95c2838668c25b793ec24ca125c1c961a3
  | 8, 9 => 0xf110d2ecf0cb414af0ca0198f07ed1b1efa70086ef56e089ef3c85c6ef20aaeeedc89cd9ed4cb68ced407379ecd2ff23eb6e52dfeb387d72ea52f08fe9c11186e9b0e5b2e98d012ee955a311e90c618ae7a23e5ee7919837e7484ecae682d354e60659a2e5b9d19ce5b3348ae548998ee4f1973be4c3df4fe48b24f7e4491768e39c45fae2b31bb3e28d7487e2699555e25122e0e1daa23be1b418c1e1693461e11b01c6e052c65fe02ff8c6dff6d8e6dfdc66f4df632782df3590d5dec9a6b6de635fcddde4342cddcd7784dd4e61d9dcdb46dbdcae7700dc11c6f9db22e5a3da40aaa2da3e4308da3bba91d9d7a6ccd9ce1a0cd98aad38d8a058a1d7a55292
  | 8, 10 => 0xffdc5800ff4ee851ff11ddb5fea82cddfe120a71fdcbb131fdae81a5fc481500fbdf11d5fbb7c077fbb07c3ffb8c9ad2fb7f6cb6fb7dff07fb692170fb443382fb10db2cfaea3f8cfad91c3efa8ae9a3fa15893bf98822def9305a69f7e43a7df6ba45b7f6b1a46cf65a6128f649ea54f5fca222f589f083f50052a3f4ea3e47f4d53b27f4ae1d67f4a87c20f42190f3f3f7ad9df3b5d1abf39a63bcf3481209f2d2750bf2becd6af29f9c74f2721ab8f2355aabf1b3c92ff16dda4d
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faac905a35aa179779a31aba409222e7707b9511f56aa615616992b6f7586cdc5d475dbbe83f2081f13d421e44343d60ba31caa44b2eaf1240227957f715d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1420e00304404000000080000007001822060001841c000000180000006002022078041481c00800800000210000182200000284031082903e20c12070001020c0001840308809018001210000018204000000000040880620c12010010020c000404000007080000000040000000a001004028840900510c1200
  | 1 => 0xc2182406004004050a4010080084107000042020004841c008288380085103001882020005040c002a083800801070021020200200404000b083800c11070000c2020003841c000308180000008000242020025440c0007080800c51070002c202000000240005080800021030002c2060004840c000708180000002
  | 2 => 0x12a202002144040005081800551010028820e0000841c006008100104101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x80
  | 6, 0 => 0x203c18b1e2050f143840a002848d001060b0a2050012203860a10182
  | 6, 1 => 0xc40203204ca09260028a02109860e34403063c48a0a2090d1644300
  | 6, 2 => 0x2c385121238914262418a08247822a2c003181c211123000f1024514
  | 6, 3 => 0x2c4c20628286032648491
  | 7, 0 => 0x14291934470909082829a4280b993e745101438f1d380ca1b3464c17
  | 7, 1 => 0x546450a124d4993881420408502730808201499283486509c1460b04
  | 7, 2 => 0x5eb032e186cc145a7071c408049d14b141d5460219564c50a3c64c20
  | 7, 3 => 0x1478e1d149d02f1c354b2146461914485196220b9d14b05303628c27
  | 7, 4 => 0x5848518468999e402419c303149d1cc851232288260a9118e26c4ea6
  | 7, 5 => 0x3a7908618385186c74329048158c30747353075a191e48a093a74c2f
  | 7, 6 => 0xca0dab468030528250183a8828a261850a388090a146c9993031812
  | 7, 7 => 0x28282b520290194019190087500c40150046e70e9914510133ac8199
  | 7, 8 => 0x14d9d094021c8514e101c402851d3a2159d2ee04a13080c060aa4c1c
  | 7, 9 => 0x40654b0584c9044cb8c8c146498914753a61c81a0c429098a7281304
  | 7, 10 => 0x50810ac30ecf0a2671a1b526451c528181314b491c1829dae3c6502f
  | 7, 11 => 0x2e90e9336d490348f14b11c102324018bb51c8100a08a0b8a388818a
  | 7, 12 => 0x56f8e8a3ad1d1c404cc144a295ad1475b0532c853d38e9604144928a
  | 7, 13 => 0x38710102418d9c402161944650263a50520366102b1c11da10860c85
  | 7, 14 => 0x261020a6c007260a60ca31480d9812320207e75398748d01c149d620
  | 7, 15 => 0x143820b18482131464b863a290191504e0a3248e8e14751a51888485
  | 7, 16 => 0x2428e9d68289058428e942464eac40745204080b8a402850a468049d
  | 7, 17 => 0x3a5cc134010c3b4a28c864229c974cc961d14888a70c296973274420
  | 7, 18 => 0x3eec51d4090a1940b1019082cda00c80d1c326580556c848c5c4ce9c
  | 7, 19 => 0x4e70ca61451b180a109a3844d5981428e9940e501840805133a7ca05
  | 7, 20 => 0x14c4a0406797a116e5120528098936e44935f0d694144ce095094514
  | 7, 21 => 0x1270f27407c40952302181464a09142072318c4c1342e900a3479295
  | 7, 22 => 0x4c80909182901c141538c507050e4028c2112ac5272465d2d4081020
  | 7, 23 => 0x6280caf1904e98387100a30621263a9c2b614d04ac3a856136c30b8a
  | 7, 24 => 0x185450a0618e03564c5395878c054481da9580d02056311190c2852b
  | 7, 25 => 0x22261dc980a0501d
  | 8, 0 => 0xa716466a64e9d3a74e19431621c1464e9d3880e9c3674ca054ad69f
  | 8, 1 => 0x3a29d20329cd8e1428e9c1428e193a84e1c3a2940a148ce1d567503b
  | 8, 2 => 0x3a7501d387128a8e285043829a194628e36608101260b8e9c6264199
  | 8, 3 => 0x3274c8a3a185191429a9914890a032d0e0a4064e99147510a327969d
  | 8, 4 => 0x322901c646453b3228c053229dba4ec4c993874c8a142850a3ac8e1c
  | 8, 5 => 0x38705193a74c8a40d101d4074c9c42750203a64e383229b1c3a28e9c
  | 8, 6 => 0x8a81b20322852f1480e21149450438289a55c116a03a88e9c3abce8a
  | 8, 7 => 0x1484cc24464ba632c05193a5d6a05c2899e14744995274e194065014
  | 8, 8 => 0x4060cb9322891c3864e1c15142191228e24149db343a645197291394
  | 8, 9 => 0x387451b388049a32ed0203274519447100a0831a9c5864b8a0680e42
  | 8, 10 => 0x3c7519d760c6203281499387450a144dd27407052b7274d9f14bc51d
  | 8, 11 => 0x407060a3a60c9d2708c993aa141d3828a1d52105193a8919d3428c99
  | 8, 12 => 0x566589a1474e9d3a94484146451c48e502832753144060ca0622900a
  | 8, 13 => 0x48a0ca938d210c40c90195e64b8a3a70e9c38644a77460e8c3e28e9c
  | 8, 14 => 0x2428c933a28cb938c452c3274c0e327051e091450a4074f2932813a3
  | 8, 15 => 0x4280e923265699327cc8a38b450e1470a1d3a6851b3228e1c382901d
  | 8, 16 => 0x3290499148140a567591c4018cab3264e9d4264e170a105203281023
  | 8, 17 => 0x3264eab14d93061874c9960658a03a642a05c705368a64c9d3270e99
  | 8, 18 => 0x14889a9149051d3a8851214158201480e9d5cbcda52eb47043264fb6
  | 8, 19 => 0x3270eb53ce851d14a4e9b245ccc2402850a30bdd9d31147184678e35
  | 8, 20 => 0x325d01d3a74e8a602a28a647171d4065c8a6464c863a90e9b3274e0a
  | 8, 21 => 0x28e860a60ea53428c1d748cc99
  | 9, 0 => 0x74e9d3270e99326451c3270e8a3a28e1c326450a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 4 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 5 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 6 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 7 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 8 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 9 => checkCutEntry dom_121 roots_121 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 134 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 134 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
private theorem z7_832 : ∀ i, 832 ≤ i → i < 836 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 832 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 836 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720))) (range_split (range_split z7_736 (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))))))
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
private theorem z8_512 : ∀ i, 512 ≤ i → i < 517 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 512 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 517 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 39 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 39 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938202571068856274929057792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110161__k11_aux

theorem PEqualNP.Outside.V_meta_110161__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938202571068856274929057792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938202571068856274929057792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110161__k11_aux.upper, PEqualNP.Outside.V_meta_110161__k11_aux.lower⟩
