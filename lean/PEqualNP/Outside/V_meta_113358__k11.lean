import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113358__k11_aux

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
def goal_116 : Nat := 0xfffffffff0f00000f0f0000000000000fffffffff0f00000f0f0000000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffff000000ff00000000000000ffffffffff000000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0xecc0ecc0ecc0ecc00000000000000000ecc0ecc0ecc0ecc00000000000000000
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffffff0f0c0c0f0f0000000000000fffffffff0f0c0c0f0f0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff00000fff0000000000000fffffffffff00000fff0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xfff0a000fff0a0000000000000000000fff0a000fff0a0000000000000000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffff00cc00ff00000000000000ffffffffff00cc00ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfff0ecc0fff0ecc00000000000000000fff0ecc0fff0ecc00000000000000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffecc0ecc00000000000000000ffffffffecc0ecc00000000000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffff0a000fff0000000000000fffffffffff0a000fff0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffff0ccc0fff0000000000000fffffffffff0ccc0fff0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffff0ecc0fff0000000000000fffffffffff0ecc0fff0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_116
def pairsG : List (Nat × Nat) := [(20, 52), (20, 84), (32, 96), (36, 52), (36, 100), (48, 52), (48, 112), (64, 96), (68, 84), (68, 100), (80, 84), (80, 112)]
def r1sG : List Nat := [20, 20, 32, 36, 36, 48, 48, 64, 68, 68, 80, 80]
def r2sG : List Nat := [52, 84, 96, 52, 100, 52, 112, 96, 84, 100, 84, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74921750574176]
def xsM : List Nat := roots_116.map (· &&& dom_116)
def goalM : Nat := goal_116 &&& dom_116
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7a7e36cf
  | 4, 0 => 0xaa8f48d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x110000001100000011000000110000800080008000800080008000800084400440000000000440044000000020000000200000002000000020000110011001100110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 117 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_116 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_116 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_116 == dom_116) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_116 goalM u ys) : RunD dom_116 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_116 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_79
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (10, 74), (11, 75), (13, 77), (14, 78), (15, 79), (66, 70), (66, 74), (67, 71), (67, 75), (68, 70), (69, 71), (69, 77), (72, 74), (73, 75), (73, 77), (76, 77), (76, 78)]
def r1sG : List Nat := [6, 7, 10, 11, 13, 14, 15, 66, 66, 67, 67, 68, 69, 69, 72, 73, 73, 76, 76]
def r2sG : List Nat := [70, 71, 74, 75, 77, 78, 79, 70, 74, 71, 75, 70, 71, 77, 74, 75, 77, 77, 78]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [76155294927430, 80553274328650]
def xsM : List Nat := roots_79.map (· &&& dom_79)
def goalM : Nat := goal_79 &&& dom_79
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x8d990af8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff00f0f0000000000000f0f0cccc000000000000ccccaaaa000000000000aaaaffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 80 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c07cc70e601fbcdb2d7ff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7e57ce75e737fbddb2d7ffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_79 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_79 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_79 == dom_79) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_79 goalM u ys) : RunD dom_79 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_79 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_79 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_79 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_79 roots_79 goal_79 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_79 goal_79 := by
    have h0 : isConstB dom_79 goal_79 = false := by decide +kernel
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

end S_79

theorem low_79 : Lower dom_79 roots_79 goal_79 6 := S_79.noCircuit

namespace S_118
def pairsG : List (Nat × Nat) := [(6, 70), (20, 52), (20, 84), (22, 54), (22, 86), (32, 96), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (48, 52), (48, 112), (50, 54), (50, 114), (64, 96), (66, 70), (66, 98), (68, 70), (68, 84), (68, 100), (80, 84), (80, 112), (82, 86), (82, 114)]
def r1sG : List Nat := [6, 20, 20, 22, 22, 32, 34, 36, 36, 38, 38, 48, 48, 50, 50, 64, 66, 66, 68, 68, 68, 80, 80, 82, 82]
def r2sG : List Nat := [70, 52, 84, 54, 86, 96, 98, 52, 100, 54, 102, 52, 112, 54, 114, 96, 70, 98, 70, 84, 100, 84, 112, 86, 114]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [90375075542112, 41877077516340, 90324004528198, 74861922104404, 55071451013172, 74921782167136]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd5405391
  | 5, 0 => 0xe7fc9dafdf12941fc5df0295a7c324648bc3d1d60acab954083fb1d3
  | 6, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00ab40014001400140014001400140014220022002200220022002200220022000055000000550000005500000055aa00aa0000000000aa00aa0000000154000001540000015400000154000280020002800200028002000280020550055005500550000000000000000
  | 0, 1 => 0x50005000500050005000500050005aa008800aa008800aa008800aa0089400000014000000140000001400002a802a80220022002a802a80220022000000005500550000000000550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x325c053b260536a505932605265805732655365405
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
  | 0, 0 => 0x3fff8701e7f06ccb21f87e1003ff0781e078000c3fff8000
  | 0, 1 => 0x1e3f860f1bf2f800007b06fff3ff801f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x15452f4be7f0eccb2178561a97ff57a1ea795a5d3fffd575
  | 0, 1 => 0x142d060f7bf6faa0aa7baffff6ad0015
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfc9718a9
  | 5, 0 => 0xd7cad21ba2c26e8c72717b5f0fcc1fc5
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xf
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) := h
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
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 48, 52)] (by decide +kernel) (by decide +kernel) low_120

def isoMv_93 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_93 : Lower dom_93 roots_93 goal_93 6 :=
  lower_iso isoMv_93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79

def isoMv_122 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_122 : Lower dom_122 roots_122 goal_122 7 :=
  lower_iso isoMv_122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc00000000cccccccc, 68, 70)] (by decide +kernel) (by decide +kernel) low_93

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff000000000000ffff00000000, 64, 96)] (by decide +kernel) (by decide +kernel) low_79

namespace S_125
def pairsG : List (Nat × Nat) := [(13, 77), (20, 52), (20, 84), (21, 53), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 96), (33, 97), (36, 52), (36, 100), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (64, 96), (65, 97), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (76, 77), (76, 92), (76, 108), (80, 84), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113)]
def r1sG : List Nat := [13, 20, 20, 21, 21, 24, 24, 25, 25, 28, 28, 29, 29, 32, 33, 36, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 48, 49, 49, 49, 64, 65, 68, 68, 69, 69, 69, 72, 72, 73, 73, 73, 76, 76, 76, 80, 80, 80, 81, 81, 81]
def r2sG : List Nat := [77, 52, 84, 53, 85, 56, 88, 57, 89, 60, 92, 61, 93, 96, 97, 52, 100, 53, 101, 56, 104, 57, 105, 60, 108, 61, 109, 52, 56, 112, 53, 57, 113, 96, 97, 84, 100, 77, 85, 101, 88, 104, 77, 89, 105, 77, 92, 108, 84, 88, 112, 85, 89, 113]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [76060067902560, 80389728395341, 54070505985080, 89185821417556, 83752353871200, 52966767283508, 54001988296756, 76025708427360, 75991616402516]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 6
  | 6 => 45
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfc30b6af74f11e636cf79c664a71794d129e54f409abec4c
  | 6, 0 => 0xfd5160f5f23c4207e9b1ff7ee04a872dd7ca5fdad61221bdc57e3c9cc568cf9fbdc46414bcc574f4b5cae217b4cbf2f7ab927ca7aa2f3cf5a418ba4d9245cfde91a37d288c700fe185f13fbb856292767df7bdbe78a78b39731430b76f868d206ea831c66e867880668cf6836422a2ec62bf36f66248cd755b719aa55ae2ed6044bcb20b4406d36a3cc3300e3b42634e30e16dc227d1060b230fc9071fd7840e1a3d0cf5159f1e9e0a89ffb009a8cf5e00cc62f9
  | 7, 0 => 0xf2c48082f0619e8fd61221bdce189fc0c3e03a50bcf88b7eab927ca7aa938d87a916c3b2a3933c6a82fe92577f48a6dc73bf584e7330ab0966f7d17c62c57de85c5491135588ceb150560ced4962669d328aca9e159f1e9e13fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccf03030303030303030303030303030300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333000000003333333300000000cccc0000cccc0000cccc0000cccc00033002200330022003300220033002200c0c08080c0c08080c0c08080c0c080833333333333333330000000000000000
  | 0, 1 => 0x8888888888888888cccccccccccccccf3332222333322223333000033330000cccc0000cccc0000cccc0000000000022222222222222222222222222222222cc00cc00cc00cc00cc00cc00cc00cc0333333333333222200000000000000000000cccc0000cccc0000cccc0000cccc0000000333333330000000033333333
  | 0, 2 => 0xcccccccccccc8888cccccccccccc888b3332020333320203333202033332020888888888888888800000000000000000330033003300330033003300330033cccccccc80808080cccccccc808080833333333222222223333333322222222444444444444444444444444444444473332222333322223333222233332222
  | 0, 3 => 0x444444444444444400000000000000033300000333000003330000033300000808080808080808080808080808080800000000111111110000000011111111000044440000444400004444000044473333333222222220000000000000000cccccccc88888888cccccccc000000033332222333322222222222222222222
  | 0, 4 => 0xcccccccccccccccc888888888888888b3303330333033303330333033303330cccccccccccccccccccccccc0000000333333333300330033333333330033000000888800008888000088880000888b3333333333333333333000033330000cccc0000cccc000000000000000000033332222333322220000000000000000
  | 0, 5 => 0x33333333333333333030303030303030ccccc0c0ccccc0c0ccccc0c0ccccc0c33333333333300003333333333330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1032c6294408624050c21880147103086510308501440c20405
  | 6, 0, 0 => 0x1160cb18061c40cb30561d21032c6610b19124061c40cb19560cb191200610330550064c40cb18061102c624064840cb14064032c620061c40cb19161100cb18063c40cb180610e0cb180610d2c63006
  | 6, 0, 1 => 0x1032c601f611e2c630061c40cb19d61100c218061032c6700610b30524064842c624060cb30520061032c66c061032c601a66440cb18061032c6600610b18901560cb18801565c40cb18060040c21805
  | 6, 0, 2 => 0x1c44032c663c71032c6610b1898c062c630920061222c6321610b18c24061100cb14061032c602061c42c6309610b19d24061c32c630860cb19d20061c40cb18c6
  | 7, 0, 0 => 0x40cb19d01840cba8630071290cb18c01e81032c630071032c69cc01c01032cc14060121032c601840e62c630071032c630901c01032c601569440cb18c01d21032c630071032c630085c01032c644060044032c601a41032c63007
  | 7, 0, 1 => 0x44032c630071220cb18c01c010b18c24060032c630801801032c630061c40cb18c01c01c40cb18c6
  | 8, 0, 0 => 0x1032c63006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fffffffc0e0f807879e1ffc7c1fe1e1878000001ffffe000fc0007e0007ff801c0006601fe10003801818787fffffe00000000
  | 0, 1 => 0xe07397fffffffff1ce5f8001ffefc0007e000000381ce5c666599903fc001fe07f87f1ce40000000003fff81fff8007ffffe00001fff
  | 0, 2 => 0xfc7397fffffffff00e1fe061fffe0739000000003f00fff807e01e000387ffffe06781ce5fffff9991f8c68e666999bf1ce5fe665fff
  | 0, 3 => 0x1f8c68000000000000000001ffe000380181860647e31a00000666038c680666800381ce400000000e07397ffff8003f1ce5c6665999
  | 0, 4 => 0xffffff199966640fff807ff9fffffffffffff80000ff01ffffffe100739019990007ffffff8001ffefc000000000003f1ce400000000
  | 0, 5 => 0x3ffffe07879e1fff83e7fe1e7ffff0001fffffffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x36aaa2aa89e4f84f879e1fd86c1ec1e1878249297ffffeaaafd2527eaaa7ff927d2096e81fe12593a13a1a787ffffff25557555
  | 0, 1 => 0xe0f3977bbb6eeff7dedfeeedffffd2527eaaa7ffb83ce5c66659994bfc825fe07f87fffff2555755502dad815558005b6d6800001555
  | 0, 2 => 0xfffffffffffffff6de9feae9fffe0f39411114446d00df6807e01eb2dbdfffffeaefcbef7fffffbbb1f0c68e666999bf7dedfeeedfff
  | 0, 3 => 0x1f0c6884449111b4948daaa9ffe20938118186064341080000044402084804448003cbef725557111f2fbdfffffeeeff7dede6665ddd
  | 0, 4 => 0xffffff9dddf775bfff8dfff9fffffffffffffffff6ffb7ffffffeb00d29011110007ffffffffffffffd252480005553f7ded24445555
  | 0, 5 => 0x3fffff6fd7ff5fffb7e7febe7ffffdbdffffffffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 43 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 43 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 43 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 43 then wireAt i else 0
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
  | 5 => 8
  | 6 => 46
  | 7 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa496a5b8807e88977b6b89c56e99d7ee62bf36f6547c790a4098f1c13193ac52
  | 6, 0 => 0xf11d51c2e7bcb50ae269e89cd7801811d5ff1043ce189fc0c3e03a50bff9652caa938d87a426f42b96a7afdc954d41447e417bfd7d9a8d127d69107976eb40fe746d3b2273bf584e7330ab096fd08d8f6b6a8dd4663b838f62fb93fc5c5491135a72ab8553a46f2143459c033fe498da3e8d54623c5dacc634ca3c1f345f24ad328aca9e3178ef1d2c07dfb32bfbe48723fd6e6c2253daa82034d4b712a98a23111bbd090c33af110b3484ef0656eec804958a0f037808f0
  | 7, 0 => 0xf0d71c25d19c27b9bdf274118bf79fb68b1f343287b8ef6b68cbee9b459f7b623979f2f73012a4f72b929a811a9e14f319fc30e90fb02c82
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1000038020000006008080000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x483408
  | 6, 0 => 0x8289141454944288aab68b62
  | 6, 1 => 0x2d16cb6ab68
  | 7, 0 => 0x251658ac005
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 45 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 45 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050505050505050505050505050, 48, 52)] (by decide +kernel) (by decide +kernel) low_122

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (10, 74), (11, 75), (13, 77), (14, 78), (15, 79), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 98), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 96), (65, 97), (66, 70), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 70), (68, 84), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101), (72, 74), (72, 88), (72, 104), (73, 75), (73, 77), (73, 89), (73, 105), (76, 77), (76, 78), (76, 92), (76, 108), (80, 84), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115)]
def r1sG : List Nat := [6, 7, 10, 11, 13, 14, 15, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 69, 72, 72, 72, 73, 73, 73, 73, 76, 76, 76, 76, 80, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83]
def r2sG : List Nat := [70, 71, 74, 75, 77, 78, 79, 52, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 98, 99, 52, 100, 53, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 96, 97, 70, 74, 98, 71, 75, 99, 70, 84, 100, 71, 77, 85, 101, 74, 88, 104, 75, 77, 89, 105, 77, 78, 92, 108, 84, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [76155294927430, 91479033132128, 83920528688714, 83760977884512, 56209636873268, 91462187901002, 76000239432789, 90487600794438, 56278186285108, 51811421020212, 91462187638854, 80562098947661, 56209466810421, 91427493787744, 56209634385976, 91393468162132, 90358046733664, 76060099495520, 83696819658844, 51811353714740]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 13
  | 6 => 79
  | 7 => 459
  | 8 => 274
  | 9 => 27
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfa17ce3bf83dc917e2bbd1f7cb864d7ac956c950c850fbd3ae83938d9b3ffcfa82546fa971f03d3e2ea04e9e2b5f70ea039e4c4a
  | 6, 0 => 0xcb51ff23ca1dc11fc4e5d74ec2c7c3d2bff84f55baf04d14afbfa0e1ae1288acad657754aceec0e2a877a9d6a7c5677ea52b02a0a0ee6614a0661ae49d76b8779c01c64996fccee29489dd77917b06bf8e10c5718cf2f2068aac4a4f8a89df7588056a0d8732e838819fcc2a782592517594a951630cc3566293b964603364105f2e76765dced1a85b6e7c545a9535ca524ba1964ec75b104b7e7a9549ace6e248d767cc463bb6e344976bda432c37ed3fb69c7f3701c37131a914c3309969092fea4be82cae798e2853381d2757aaad23bd55f51c972d3a1a36d7e6144f87bc13bbe22811cc76e7106b6195101a4d490ba679d908d43d6003f2e8b5015b92cf
  | 6, 1 => 0xef8da361eedb47b7ee3abab7e870057ee7999eafe61deaa9df4548b4d2e074c6d2843dbad25e1e0bd156d095cea29d38cc91e8d9cc69489ccb7a2250
  | 7, 0 => 0x1a5e9e63198234671908964718b820461651f184162a77ff15e1007b15dbdfb81513d52b14eea7e713db80c413cca60e137d159a13525e1412e3be4f11a7f5891101aadf10ffcc9c10d0e74110c61fff10c2f5051092fa65107ee145106f59aa0ff491300f944e600f4dab8f0e9ae28d0e933fab0e7231730e3a65150e262e370e150fb00d943bdc0cea597a0c495abd0c3a54940c09eee00befe3130b37ca880b2a7c4d0af91c830ac3c2f009fcc31209f6888909e9056909928d3a08ff05a5089a90f10898c72f0821da9d07c812d807b3f6a507a8ba9d079c6dbe06e6a5af0538722e04f632b004daee2e02bd11b1029be8b6024d75cf019d61e400a9a475
  | 7, 1 => 0x38d0ce5138b4604b389ff052389fd38f384b60d237f4cfd0371bbcba36c2c6103652973f357a787a34f5a8ff34dbcbf633d4889233153461328181fc327dfa05318250eb308a6b40303956f42f8cbdb42f4f3ae72f30353c2edc79862ea3725f2dfeff862d8b008d2d72c6fd2cc663a72bf013192bba257a2b92157d2b895bc02b87e9732adb17f52a79db8b29e348752931c0292853830227db75e5278b7ca5275e02f42686edaf2634f4c425f32dae251ff9a024b4402b23daaaca22cbbd5722c02b9a222f34b621fdbf2521e86689214d3cad213c928e2040fe801e0eed781d5524821caf01861c1b4f211be289bb1bc4a2331afada881aa9c63c1a9649ed
  | 7, 2 => 0x53fe502253d021ab53b74a9a52b2bba4528bda6c5263eb3151c81e6e5171e0265053c1a24fdab0ff4ee0a3f94ec9c2a14ec637de4de81f684daf738d4d9065bf4d7ce0cc4d3320ad4c940c4e4c83a5fa4bda97b44b5bdbda4b582f4a4b4d97c54aa16710498c6bec490b198948471d164612929c45e9f25f45791cda4434ab2043e2c85b436df6ca434e2aa4428bfec14234e4024208250f41ee1c4e41c1df4a417fc094415ec5b04077b8d4406732c93fa7cfbb3f61959f3ec585cf3ea0d5ee3df663cb3df1af803d3fa6333ced208a3c766e513c63d1cb3c0a1c683b8dcaae3b3596cf3b3123a53af7f12a3a8e268839c9e25339ac2e7f395b1a333912ee54
  | 7, 3 => 0x75ad674974e005d273cf131873a2ad457375947c7372886072226be571ee1d667165b75e71153f28709b34bc70607915705bd5bb6eabb4126e93a4626e295eb96d2332576cf2899a6c1996f76b34f9f16b12ba756aeacc3e6ac2dd036929db1068f20d4767fa4b4f6747949566e9484066dd5caa66b815de6609cdbe65905c476546d6d4653df48665392d3d63f6989a63356393630cc35662fa3f296252acaa61d0533a61b05537614187b8603cf8c25f9f1b625ed23b835e79d2f75d501d965bf0fa2a5bbae5095b7021465a9eb6445a9addfb5a51b0685a3f1ea559e6eac6595a8fb5593190ac57b3b76856650c9955d15a34556ef3b354f6dd8c54c44085
  | 7, 4 => 0x99dcb4f399d39a8b99a96ef6975b89c196ec295d96482b6395e60261942e9fbc93f85ae693e5cbe9939971f69254013c91d10b01919a97cf9176385891594fe8913fc5b291371a8090fc68cc9043bc18901e67d38f2421718e6ecdf28e0c591b8dc931fe8d0962348b34b7658aa5a0ec897430fa88bac78d884a06e7883da61f868ac88b864f6fe9856969d5849f6e4b848f9194842f8c8e83bc0cd483bb23a982b2c30f828287ca82649a208150ff1980fa3ff280526dbb7f3c4e7c7e8f65687dc86ce17d78da657d0d2faf7caee35a7c0960437b2246947b0c71ee7afe81e179bc33b47911f3f078d828ae78bfda4378a437e7788a254d7856e10176030299
  | 7, 5 => 0xc2cf61aec2b11c0dc2366b3dc17e92afc10ff2eac0c99b53c0b0cb9fc0659019bfdf6843bfdc2143bcb49530bbb9ffc1ba3ba995ba0d184db94cd0e8b9375b9fb89a4bd5b633bef0b60cddb8b5371cfab48a66c7b4098ec8b3dfc361b3d61c99b25f9167b24ac5edb19a106ab12085a2b0cb3c40b0040d53afba7b93ad11fbb1ac82173dac574cb8ab1e6490aab301afaa706fdca9f43ad6a9e134e3a999d69aa92d13a9a84b7043a8069e47a75ba966a736751fa6eefa16a5f12649a56f79faa544fc09a500c3e09fd19a899f7181e09f215fbd9eeef80b9e522e459e0341399d83418f9d16f8909bea5c069b05a1269a588ae19a552cae9a3e72399a16eac2
  | 7, 6 => 0xf51b9b1bf19ff405f175da40effe0a6fef8eb8f4eea9d791ee67cfafee26a438edde4b17ed861738eb477ce2e8b7b78ae6904ae3e6753491e603d098e5d3c32de504e0f9e4205b86e293de15e238abade18f4f1fe02fe6a6de50faa1de409382dd2b985edc71d6f2dbe64988dac23ca4d9f0c788d8233b4ed7b762f6d7835ce7d74b9fccd723b091d66a4724d5da16e7d57f5945d5272566d4ac1b9bd31f1a50d2866056d1cf9a3bcfe8be1fcf765337cf755041cf5b3da7ce85770ace6bcf8acdedf9b9cc88d239cbaf31f0cb82671bcb37e1d1ca9d5ba4c9691da0c945605bc8c84686c5eadf37c5e1a1b0c54a0c4bc4cca68cc4a27a40c47e3942c38757b6
  | 7, 7 => 0xff3d0c90fdc784e3fc792c06fb9fd784fa979d7ffa06cc4ff7ae3510f78595cbf766e720f6be1b59f665e77a
  | 8, 0 => 0x30f8a76830ba657c2eeb9d9e2de250752dba14ed2d137bb42c54b4db2c3f58a52b61d0852b57d14a2adb030f28f77bf6283e12892603f20d25cf8ed224582c84242898c823d8dc0a22e5603922643afd216a7a5e21491ba620d53b2f20d44a151f62a8161d6b14241d29cf891bfa5e071ab0bdc01a69146e19adf71317f479d3168f19c1155b231b14e4c6381472a59a144d75e413e066d313e03d4013b9b29913b0aa691398ef5013525e141212504611afeca810cf47f7105fae6e0f6354fd0f4b63b70ca67d530c3965cf0b006cfe0ab35a530a6e173a0a4627ff072b44210703f3cf05133d14039fa6b50335e21d02b2e7c0018e46f801701e9d0028e6e6
  | 8, 1 => 0x5b0a368f5a2ad2705a10bfd658afec955895d9fb57f54dac57b36da45709eed656bc14ea55b5695755b0691a546fb41b53580fea52f4ce4052da94705297923152307e334f3dc68f4ef8d9b44d2c78994bda97b44b7de220497468f24881287348262bfc47aa8650476eb6fa46a7880d454ab35b451c491b451b37f94464ac9d4424224d431145a44129e34b40cb005240bb73744097b5904005044c3fb6052e3fa2db913ea9d6383e70b6583c47a3c83bef7fd43b44520b39def1f939d18c6139a40a0838b59803379bce513758d8c135ca05f6351f28e73517af4534a6bbf3348ca959340a2dc333fa8a6f3380ffa7330faf92326090e2321af5983158e5f7
  | 8, 2 => 0x98a02c33973ed5bb971b78fa93ef512a913b183990f3b9b08f7e85b78e51afca8d0962348b0f80e88a31c075887d9a7e881954fa878f7c0085f394f385d3cf8784554d618379858d8335bccb83197923815e91d780bf2f297dc3de7e7caee35a7b6994847b4f81ea79eed83c78dc26677761408c768084537656ba3b74e40e3c74202eff73d65445731551ac72b08f167289c442728000f8726fb1a8710a51966ecdba586def1a866d7021b16c7d91a16bd100ab6af6840367fe43646633c4bb65a3f96a6342d33f6256236e6252acaa61437d3a612176f45fe8db155f09e6af5ed814615ec4e5225e46c38d5e10b92b5d220a4f5c99a7b05c851c6a5b104e75
  | 8, 3 => 0xe6f73c5ce56d3d5be5439b84e4fa4eb6e144e1cadf7e4a35deea97d0ded08536db6181a4db194a79d8bf007fd86244efd8233b4ed7575791d702bf77d64c5e49d4f48d21ce984a8acd75390ecd1d64afcb0bf4d2caada87dcaa8a944ca78034cc57678aac4c3a943c2938dd3c2797b39c2054b3fc15b53dbc01f313fbc96a868bb314856bb004d94b917cd8fb8a6039ab88be143b7f3667ab3294770b2de2e72aa2928b5a8fc6209a7a34756a7699ab9a7325707a53e5d47a437b696a2dc573ea2bcd0bba2856c09a23a47c4a22ad984a1227608a09a03439fdffdca9f7083209e7fde839e5286c59c702a6a9b35b8879a1ae87b999d40fd99563c299953801d
  | 8, 4 => 0xfe02d276f7c4f1aef52ca743f4eb2b32f2a17b2cf0c136c1f02010b5efd70c9eee5c5056ee573222ee43f5cfed235708ec02065cea5ac554e956365ee92f5526e7b46f4be715d5c7
  | 9, 0 => 0xf7e6f7f4f4ea3e47dec9a6b6d292fa8ecd3d5fe9cbc2a3a1c45d8fa7c2f82f95abfe9dd5aa83b7faa11191f4904481bd867a87587be7163e5e7a48b85c19f3643dd5d1c136c21e2330be63352a92cbe419d9378514675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffff00000000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f00000f0f00000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffccccffffcccc0000000000000000
  | 0, 1 => 0xffffffffffffaaaaffff0000ffff0000ffffffffffffffffffff0000ffff0000ff00ee00ff00ee00ff00ee00ff00ee00ffffaaaaffffaaaaffff0000ffff0000ffffffffffffcccc0000000000000000ffffffff00000000ffffffff00000000ffffffffffffccccffff0000ffff0000f0f0f0f0f0f0e0e0f0f0a0a0f0f0a0a0
  | 0, 2 => 0xaaaaaaaaaaaaaaaa0000000000000000fffffffffff0ccc0fffffffffff0ccc0ffff000000000000ffff000000000000ffffffffaaaaaaaaffff0000aaaa0000ffffffffffffeeee0000000000000000ffffaaaaffffaaaa0000000000000000ffffccccffffccccffffccccffffccccffffeeeeffffeeee0000000000000000
  | 0, 3 => 0xccccccccccccccccccccccccccccccccffffffff000000000000000000000000ffffeeeeffffeeeeffffeeeeffffeeee0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff5555ffff5555ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e000000000ffffffff00000000ffffffff
  | 0, 4 => 0xffffffffcccccccc000000000000000000000000000000000000ffff0000ffffff00ff00ff00ee00ff00ff00ff00ee00aa00aa00aa00aa00aa00aa00aa00aa00ffffffffccccccccffffffffccccccccffffaaaaffffaaaaffffaaaaffffaaaaff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 5 => 0x55555555555555555555555555555555ffffffffffffffffffff00000000000000005555000055550000ffff0000ffff00003333000033330000333300003333ffffffffaaaaaaaa0000000000000000ffffffffaaaaaaaaffffffffaaaaaaaaffff0000ffff00000000ffff0000ffffff00ff00ff00ff00ff000000ff000000
  | 0, 6 => 0x33330000ffff0000ffffffffccccffffccccffff0000000000000000000000000000ffffffffffffffffffff0000ffff5555ffff0000ffff5555ccccccccccccccccffffffffffffffffeeeeeeeeeeeeeeee0000000000000000ffffeeeeffffeeeeffff0000ffff000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 7 => 0xffffffff0000000000000000ffffffff0000ffff0000ffff0000ffff0000ffff0000333300003333ffffffffffffffffffffeeeeffffeeeeaaaaaaaaaaaaaaaaffffccccffffccccccccccccccccccccffff2222ffff2222ffff2222ffff2222ffffffffffffccccffffffffffffccccfff0ccc0fff0ccc0fff0ccc0fff0ccc0
  | 0, 8 => 0xffff0000ffff0000ffff000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffffccccccccffffffffffffffffffffffffffffeeeeffffffffffffeeeeffffffffccccccccccccccccccccccccffffffffaaaaaaaaffffffff00000000ffffaaaaaaaaaaaaffff000000000000ffffffffffffeeeeffffaaaaffffaaaa
  | 0, 9 => 0x555555550000000055555555ffffffffeeeeeeeeffffffffeeeeeeee00000000333333330000000033333333ffff0000ffff00000000000000000000aaaaaaaaafafafafaaaaaaaaafafafafffffccccccccccccffffccccccccccccaa00aa00aa00aa00ffffffffffffffffffffffff00000000ffffffff0000ffff
  | 0, 10 => 0xaaaaaaaaaaaaaaaaffffffffffffffff00000000aaaaaaaa00000000aaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaa00ffffaa00aa00aa00aa00aa00fffffffff0f0f0f0f0f0f0f0f0f0f0f00000000055555555ffffffffffffffffffffffffaa00aa00aa00aa00aa00aa00ccccccccccccccccccccccccffffffff
  | 0, 11 => 0xffffffffeecceeccffffffffeecceeccaaaaaaaaaaaaaaaaaaaaaaaa000000000000aaaa0000aaaa0000aaaa0000aaaafff00000fff00000fff00000fff00000fffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000ffffffffffffaaaaffffffffffffaaaaffffffffffffffffffffffff00000000
  | 0, 12 => 0xffffa0a0a0a0a0a0ffffa0a0a0a0a0a0ffffccccffffccccaaaa8888aaaa8888ffffaaaaaaaaaaaa00000000000000000000222200002222000022220000222200005555000055550000555500005555ffffffffffff0000ffffffffffff0000ffffaa00ffffaa00ffffaa00ffffaa000f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 0, 13 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ccccccccccccccccffffccccffffccccf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffffaaaaff00aa00ffffaaaaff00aa00a0a0a0a0a0a0a0a0ffffffffffffffff0f0f0f0f0f0f0f0f0f0f00000f0f0000ffffffffffff0000ffff0000ffff000000000000333333330000000000000000
  | 0, 14 => 0xffffffffaa00aa00ffffffffaa00aa0000005555000055555555555555555555fff0fff0fff0fff0fff0fff0fff0fff0ccccccccccccccccccccffffccccffff000000005f5f5f5f000000005f5f5f5fffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffaaaaffffffffffff0000
  | 0, 15 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000f0f0f0f0f0f0f0f0f0f0f0fffffaaaaffffaaaaffffffffffffffff0000000000003333000000000000333300000000ffffffff00000000ffff0000ffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffffffffff00ff00ff00ff00ff00ff00ffffffffffffa0a0ffffffffffffa0a0
  | 1, 0 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafffffff00aaaaaa00ffffff00aaaaaa00ffffffffffffaaaaffffffff00000000ffffffffaaaaaaaaffffffffffffffffffffffffaa00aa00000000000000000000000000555555555555555555555555ffffaa00ffffaa000000000000000000
  | 1, 1 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaa00005f5f00005f5f00005f5f00005f5faaaaaaaaaaaaaaaaaaaa8888aaaa88880000000000005555000000000000555500003333000033330000000000000000ffffffffeeeeeeeeffffffffccccccccffffccccffffccccffffcccc00000000aaaaaaaaaa00aa00aa00aa00aa00aa00
  | 1, 2 => 0xccccccccccccccccffffffffcccccccc0000aaaa0000aaaa0000000000000000ffffccccffffccccffffffffffffffff55555555555555550000000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffccccccccccccccccccffccffccffccffeeeeeeeeeeeeeeeeffffffffffffffff
  | 1, 3 => 0xaaafaaafaaafaaafaaafaaafaaafaaafffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffffffffffffffccccffffcccc0000555500005555ffffffffffffffff000033330000333333333333333333330000fff00000fff00000fff00000fff0ffffffffa0a0a0a0ffffffffa0a0a0a0
  | 1, 4 => 0xffff0000ffff0000ffff0000ffffffffffffffffffffaaaa000000000000000000005555000055550000000000000000ffffffffffffffffffffaaaaffffaaaafff0fff0fff0fff0fff0fff000000000fff0aaa0fff0aaa0fff0aaa0fff0aaa0ffffffff00003333ffffffff00003333aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 1, 5 => 0xaaaaaaaaaaaaaaaaaaaaaaaa8888888800000000aaaaaaaa00000000000000000000111100001111000011110000111100000000111111110000000011111111ffffaaaaffffaaaaaaaaaaaaaaaaaaaafffffffffff0fff00000000000000000ffffccccffffccccf0f0c0c0f0f0c0c0ffffaaaaffffaaaaff00aa00ff00aa00
  | 1, 6 => 0xff00ff00ff00ff00ff00ffffff00ffffffffaaaaffffaaaaffffaaaa00000000ffffffffeeeeeeee0000000000000000ffffeeeeffffeeeeeeeeeeeeeeeeeeeeccccccccccccccccddddddddddddddddffffffffffffffffffffffffaaaaaaaaffff000fffff000fffff000fffff000f00000000555555550000000000000000
  | 1, 7 => 0xffffeeeeffffeeeeffffccccffffcccc55555555555555555555555500000000000000005555555500000000ffffffff00005555555555550000555555555555ff00ff00ff00ff00ff00ff00ffffffffffffffff00005555ffffffff00005555ffffececffffececffffececffffececfff0fff0aaa0aaa0fff0fff0aaa0aaa0
  | 1, 8 => 0xffffffff0000000055555555555555555555000055550000cccfcccfcccfcccfcccfcccfcccfcccff0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c00000ffff0000ffff0000ffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffccccffffffff00000000ffffffff55555555ffffffff00000000
  | 1, 9 => 0xffffffffffffffffff00ff00ff00ff00000f000f000f000f000f000f000f000ffffff0f0fffff0f0fffff0f0fffff0f0000000000f0f0f0f000000000f0f0f0ffffffffff0f0f0f0fffffffff0f0f0f000000000000000005555555555555555ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffffffffffff
  | 1, 10 => 0xffffff00ffffff00ffffff00ffffff00ffffffffffffffffffffffffccccccccfffffffffff0fff0fffffffffff0fff0fffffafafffffafafffffafafffffafa00000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0fffffffffffffffffffffffffcfcfcfcfffffffffcfcfcfc
  | 1, 11 => 0xfffffffffafafafafffffffffafafafaffffffffffffff00ffffffffffffff00ffffff00ffffff000000000000000000ffffffccffffffccffffffccffffffcc00000000ffffffff0000000000000000ffffff00ffffff00ff00ff00ff00ff00ffffffffff00ff000000000000000000ffffffffffffffffffffffffff00ff00
  | 1, 12 => 0xfffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff000000000000000000000ffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40306001751615030601076000a140306005000a090306135000a0903061250011040d060750011040306105000a0f0306005000a0e0d06005000a0c03060b5000a09030807500040306050050004030201005
  | 6, 0, 0 => 0x110c030618076000a111a0306136000a0306012600600230a1a2506076000a0e030201006000a0e030624006000a0e03060017600230a1a0306136000a22090306076001a21201f011e600110403011c076001d11040306076000a0903011c076000a111b030607600111a031918076000a110f0306076
  | 6, 0, 1 => 0xa0e03062f006000a09030624076000a09030607176000a2e030601006000a1103062d076000a111a0d19076000a0e030605006000a1a0d062c076000a11140306076000a1a03062b006002a0a0e0306006160a1a030601077000a111a2506076000a03061f01296001104280601076000a1a030627126
  | 6, 0, 2 => 0xa03060137076000a0e0306010b6000a3603060107600110403060507600350a111a0d06600040306012c076000a111a1930076000a11340306076000a0c03062c07600330a1a0306326000a1a0d0607006000a11310306076000a0e060130006000a110c0306076001104030624076001104030607176
  | 6, 0, 3 => 0x3d0a0e0306016000a1d0e030600600040306010700600390a1a2506076000a0c030607006000a0e03063c00600390a1a0306136000a0c03063b076000a113a0306076000a11280201076000e0403060100600390a1a0d0607600110403062f076000a11150d06076000a0903062f0760a1538030601077
  | 6, 0, 4 => 0xa11410306076000e03060118006000a110e0306126000a110e0d06076000a4009030607600390a0c0306076001a03061f013f6000a110d063e076000a220e0306006000a3a03062c076003511040306016000a110e030610600350a09030601600350a110c03066000a1a03060b176
  | 7, 0, 0 => 0xa1a03061f4b077000a4a1a03060717700111a030646180770049350a1a03061f700350a1a03201f017000a1a03062f07277000a1a03063b0717700481a03061f01077000a4703061f4607700230a221a031c077000a0e1a03060100700450a1a03060107700230a03011c3e0770044390a1a0306077000a1a030643240770023420a1a0306077
  | 7, 0, 1 => 0xa1f011c303e0770035230a1a0306177000a341a03061f077000a1a0306244d077000a1a03061f51077000a111a210601077002a0a1a03062c077000a1a0306500107700390a0e030601077000a4a1a030624077000a1a031f1c4f077000a1a03063b2407700354e230a1a03067000a1a03064d071770033350a1a03011c7000a0e03061f054c7
  | 7, 0, 2 => 0x351a03061f4618700350a5c03061f017000a1a035b1f015a70035590a1a03061f700581a03201f011e7003357350a1a03067000a03061f3e4f077000a221a1f1c300770035230a1a030624700350a1a03061f5670033350a0306013e700350a551a03061f700110e04030601077000a1a03061f5407700350a1a03531f01700520a1a03061f077
  | 7, 0, 3 => 0x332a0a1a0306077000a1a0306070017700420a111a0306077001a03061f18072b700611a03061f18077000a22061f303e077000a1a031f0160077005f230a1a030607700230a1a03065e077000a1d111a031c077001a0403061f05077000a03021f013e07700581a03061f2f1e700570a1a03061f07700350a1a03061f5d70033350a221a03067
  | 7, 0, 4 => 0xa1a03062c6407700232a0a1a063007700000a0e0306010060035420a1a03061f700231a03011c18077000a1a3803060107700230a1a030663077000a1a06013007277000a11221a031c077000a0e03061f2f4c70003061f2f3e18077000a1a03062407007000a1a03531f46077000a1103011c3e077000a1d1103063e07700620a0c03061f077
  | 7, 0, 5 => 0xa6903061f2f0770057350a03061f3e7000a1a0306010768700581a061f01301e700621503061f0717700350a111a0306247000a671a03061f077001a0403061f2f077000a1a03060166077000a1a03062f2c07700350a221a031f1c700350a111a03061770057350a1a031f1c700000a111a0d0607600350a031f011c3e7000a1a03061f07657
  | 7, 0, 6 => 0x350a6e1a0306017000a110e03011c077000a1d110e0306077000a111a036d01077000a1a28021f01077001a03061f184f077000a6c1a03061f077006b0a1a03061f0770033351a03060118700230a0c1a0306077000a111a03065e077001a1f011c301807700350a2203061f3e7000a1a061f306307700621503061f24077000a1a031f016a077
  | 7, 0, 7 => 0xa1115030607177000a1a03061f71127000a111a030663077000a11220e030607700700a1a03061f0770035232a0a1a0306700230a1a036f01077000a47031f011c07700350a1a03061f5e7000a1a031f1c0712700330a1a03062f07700221a061f301807700350a1a030601277000a0e061f01304c700061f01303e18077001a03021f0118077
  | 7, 0, 8 => 0x780a1a03061f077001a04061f013007700770a03061f3e077000a1a0601302c077000a1a03061f760770a477503061f0107800394e0a1a0306077000a03061f053e077000a03061f3e07127000a1115030624077000a1a03067401077002a0a111a0630077000a1a03061f7307700111a03011c18077001d111a03061807700230a721a0306077
  | 7, 0, 9 => 0x2a0a1a03060700700352a0a1a061f307000a1a03061f7f07700351a031f011c187000a1a031f017e07700390a1a030624077000a69061f0130077007d0a1a03061f07700350a1a03061f637000a1a03064607277000a1a0306017c077001a03061f017b07700390a1a03060717700581a03061f5e1e7000a1a03067a1f077000a1a79061f2f077
  | 7, 0, 10 => 0x83350a1a03061f700581a03061f461e7000a1a03063b2f077000a03201f013e077000a1a03061f072b700330a1a060130077000a1a03061f07827000a1a03061f810770035221a03061f1870057351a03061f187004e230a1a031c077003503061f013e187000a091a030601077000a110c1a0306077000a1a03061f07807000a1a0306432f077
  | 7, 0, 11 => 0xa1a211f011c077000a851a03061f07700351a0403061f01700350a1a0306012c70035230a1a03062f700230a03063e07177000a110e280601077000a11721a030607700352a0a111a0306700590a1a031f1c077000a1a03062f4d07700350a0c1a03061f7004e230a03063e07700840a1a03061f077000a551a031f1c077000a4a1a03062f077
  | 7, 0, 12 => 0x771a03061f180770033350a1a03062470057230a1a0306077000a1a79061f88077000a1a0643013007700350a721a03061f7001a03061f0518077001a03061f18071270033350a1a030617700350a871a03061f700350a6903061f017000a0e03061f464c70003061f463e18077000a1a03061f8607700110e0306011807700230a0306243e077
  | 7, 0, 13 => 0xa1a0601304d077000a6903061f46077000a111a03068d077000a4a1a06013007700000a0903060107600000a110c0306076000a1a063b0130077000a1a03061f4f077000a1a03061f8c077000a1a030601078b7001a0403061f46077000a1a0306462c077008a230a1a0306077000a891a030601077000a1a03062f07007000a111a03063c077
  | 7, 0, 14 => 0xa110306243e077001a03061f01921e70045350a1a0306017001a03201f0118077000a1a0306910107700350a111a03062f7000a1103063e071770090330a1a03060770035230a1a060130700001104030601076000a1a061f8f3007700570a1a061f300770044230a1a030607700420a03061f3e077000a1a03061f8e077000a150306012c077
  | 7, 0, 15 => 0x230a1a280601077000a1a0601300700700570a111a030607700350a03061f3e17700231a030624180770035970a1a0306017000a03061f3e07967000a1a4103061f07700950a1a03060107700231a03061807177000a0e1a03061f12700350a1a03064301700230a1a03060794700330a1a030646077000a1a03061f9307700621503061f2f077
  | 7, 1, 0 => 0xa111503062f077000a0c03061f074c700350a1a03061f8f70057350a1a03061f7000a1a0306019a077000a03061f5e3e07700350a1a0306014d7000a221a03060727700350a4a1a0306017000a03061f01990770023980a1a030607700350a1a03063b017000a0306013e072770a1a7503060107278000a1a79061f4607700350a03061f243e7
  | 7, 1, 1 => 0xa4703061f07177000a03061f3e6307700421a03061f1807700390a1a03062f077006215061f0130077000a1d111a0d06077000a0f1a03061f0770033352a0a1a03067000a110e030624077002a0a1a1f1c30077009e0a9d03061f01700350a111a0601307000a9c1a030601007000a110e03060717700440a111a0306077009b0a1a03061f077
  | 7, 1, 2 => 0xa1a03061f07a5700980a111a0306077000aa41a03061f1270a1aa303061f01078000a1aa203061f07700a10a1a030601077000a1103060126077000a111a2806010770035a00a1a03061f7000a1a03061f07127000a1b1a03061f07700350a1a03060100700111a03061807177000a111a030607947000a1a03061f9f077002a0a061f303e077
  | 7, 1, 3 => 0xa221a03062c077001a03061f5e18077000a1a03061f01aa700230a03062f3e07700350a1a28061f017000a1a030601070b7000a1a0306a901077000a111506013007700230a1a0306072b7000a1a03a8061f077000a0c03061f3e07700351a03061f18177000aa703061f0107700350a1a03061f947000a1d1a03062c077000a1a03061f07a67
  | 7, 1, 4 => 0x230a1a0306af077001a03061f6318077001a03061f1807ae7000a1a061f30072b7000a7203061f3e077000a111a0306ad0770033350a1a03062f700352a0a03061f3e7000a1503060107007000a1a03531f07177000a110e03060100700390a1a06013007700230a1a0306ac0770035621503061f017000a1a061fab300770035980a1a03061f7
  | 7, 1, 5 => 0xb20a1a03061f2b7000a111a0306072b7007d350a1a03061f7002a0a110e030607700230a1a03064f07700350a11150306017000a1a791f011c077000ab103061f01077000a0e28061f014c700330a221a030607700230a1a011c3007700421a03061f071e70033570a1a0306077002a1a061f301807700330a0306013e077000a1a03061f07b07
  | 7, 1, 6 => 0x350a03061f2f3e7001a0306012c1807700231a03062f1807700350a1a03061f2b7000ab61a03061f077001a0428061f0107700230a1a030607b57000a1a0306b43b077000a1a0306b301077000c1a03061f18077000a110e03060507700350a119d03060170035390a1a030601700350a1a03061fab7000a1103062f3e077000a0e0306012c077
  | 7, 1, 7 => 0xa111a03064f077000a1a03060727177000a221a03064d07700570a03061f3e07700350a03061f3e5d7000a1abb061f01077000a112e030601077000a111a011c3007700ba0a1a03061f077000a0306013e4d07700352a1a03061f187000ab9111a0306077000a1a03063c07007000a1ab803061f077000a1ab7061f01077000a1a021f0130077
  | 7, 1, 8 => 0xa111a030607107000a1a03061fbe07700350a1a03061f4f7000a4703061f2f077000a1a1403061f077003d0a1a030601077000a1d1a03060700700350a1a1f011c307000a4703201f01077000a1a03061fbd0770035230a221a03067000a110e03062f077005735230a1a0306700331a03060118077000a1a03061fbc0770035230a0306013e7
  | 7, 1, 9 => 0x351a03061f2f1870003061f3e1807177000a03061f3e0794700350a1d111a0306700230a1a03060507700230a1a030607127000a1a03061f2d077000a0e03063b01077009033350a1a03067000a221a030607007000abf111a030607700580a1a03061f2b7000a0306013e070070a1a750306010700800581a03061f1e17700111a03062f18077
  | 7, 1, 10 => 0xa0e0306010700700830a1a03061f077001a0403061f071770035231a030601187000a1a03062c0717700571a03061f18077000a1a03061fc207700350a11221a030670057350a111a0306700351a03061f1856700350a110306013e70095350a1a030601700c10a1a030601077000a1a03061f63077000a0e03061f4c17700c00a1a03061f077
  | 7, 1, 11 => 0x1a03061f1807947000a1a0306c50107700350a110e030601700330a1a03060717700390a1d1a03060770a111575030601078000a111a03c401077001a0306011807007000a111a030605077000a111a030607127000a03061f01c3077000a1d11150306077000a6903061f0717700230a1a032001077000a1a21201f01077000a03061f01264c7
  | 7, 1, 12 => 0xa1a03064307177000a111a03066407700c8c71a03061f017000a1a03061fc60770035111a030601187000a03061f3e072b700350a4703061f017000a1a03061f712b7000a4703061f5e07700350a1a03061f05700350a1a03061f127
  | 8, 0, 0 => 0x590a221a03061f07800000a03061f243e077000a0e1a03021f0107800580a111a030601078002a1a03061f01180780000350a1a03061f2f700000a03061f3e0717700350a1a03061f4607800000a1a03064301077000a0e1a03061f2407800c91a03061f0118078000a1a03061f01072b8000a0e1a03061f0717800000a111a03062f07700000a1a79061f01077000a1a1503061f2f078
  | 8, 0, 1 => 0xa1a15061f0130078000035230a1a0306017000a1a03061f01cc078000a1a03061f24071e800cb2a0a1a03061f07800230a221a0306010780035580a1a03061f018000a1a03061f01ca07800000a1a03061f8f07700580a1a03061f5e0780000570a1a03061f077000a1a03061f071e17800000a1a0306014d077000a1a03061f012607800000a4a1a03060107700000a1a03063b01077
  | 8, 0, 2 => 0x33350a1a030601078000a1d111a0306010780000230a1a03064607700c90a1acf061f0107800580a1a03061f4607800000a1a0306010700700d10a1a03061f010780000350a1a061f0130700d0230a1a03060107800230a1acf030601078000a1a03061f01ce078000a1a03061f2f074c800230a1a0306710107800cd1a03061f0118078000a1a03061f014f07800000a111a060130077
  | 8, 0, 3 => 0x621503061f010770000980a1a03061f07700002a0a1a031f1c07700c80a1a03061f010780000350a111a0306017002a0a0e1a03061f07800350a1a1503061f018000a11221a030601078009e350a1a03061f01800001a03061f2418077000aa41a03061f0107800001a03061f180717700000a1a03061f0794700350ac71a03061f018002a0a1a03061f072b800620a1a031f011c078
  | 8, 0, 4 => 0xad4221a03061f07800350a1a031f011c078000a1a03061f01d3078000a1a03061f01d2078000a111acf03060107800350a221a03061f018000a1a03061f2f1807800002a0a03061f3e077002a0a1a7503061f0780057350a1a03061f018000a0e1a03061f0507800350a1a9d03061f018000a111a03067101078000a1a061f0130074c8000a1a03061f2f3e078002a0a1a035b061f078
  | 8, 0, 5 => 0x350a1a03061f467000a1a2e03061f01078000a1a03061f019207800350a221a03061f07800d50a1a03061f0107800000a1115030601077000a221a03061f630780057350a1a03061f07800620a0e03061f0107800350a1acf03061f01800350a03061f013e078002a0a1a03061f4f07800350a1a03061f7101800000a111a030646077000a1a1503061f4607800cb230a1a030601078
  | 8, 0, 6 => 0xcb0a111a03060107800000a03061f2f3e07700d80a1a03061f01078002a0ad71a03061f07800000a1a03061f072b7000a1a061f01301807800000a611a03061f077000a1a061f01303e07800350a1a03061f014c8000a0e1a03061f2f0780000390a1a03060107700000a1a03061fab07700cb0a1a061f0130078000a1a0353061f0107800d6230a1a030601078000a1a03061f0107128
  | 8, 0, 7 => 0x580a221a03061f0780000230a0306013e07700230a1a7503060107800580a03061f013e078580a1a7503061f01079004e230a1a03060107800000a03061f3e5d077000a1a03061f2f071e8000a1a03061f0107d98000a755c03061f01078000a1a03061f46074c80000230a1a03011c07700002a1a03061f1807700580a1a031f011c078000ad71a75061f0107800230a0e1a030601078
  | 8, 0, 8 => 0xa061f01303e077000a111a0306012c078000a1a5b061f013007800000a1a03061f4f07700350a1a03061f01188000033350a1a030601700000a1a1f011c3007700c90a1a75061f01078000a1ada03061f0107800590a1a03061f0107800350a1a03061f013e8000a0e1a061f013007800351a03061f0118078000a551a03061f010780000230a221a03060770035cb0a1a03061f018
  | 8, 0, 9 => 0x620a1a03061f0717800350a0e1a03061f01800001a03061f185607700230ad71a03060107800000a110306013e077000adc111a030601078000a111a750306010780a1a157503061f01079000a1a03061f461807800001a03061f2f18077000a1a061f0130071e800000a1d111a0306077000a1a03061f463e078000a110e1a03060107800000a221a061f30077001a03061f011807db8
  | 8, 0, 10 => 0x1a061f013018077000acf03061f013e07800350a1a03061f011e8000a221a03061f7107800592a0a1a03061f078000a03061f71013e0780000350a221a03061f7000057350a1a03061f70000350a03061f013e700350a1a7503061f018000a2203061f013e0780000231a0306011807700581a03061f011807800620a1a03061f24078000a1a03061f0107dd800000a11221a0306077
  | 8, 0, 11 => 0x221a03061f011807800c8350a1a03061f01800de0a1a03061f0107800350ad71a03061f0180000111a03060118077000e1a0403061f01078000a1a03061f016307800000a4703061f0107700000a1a03061f07127000ad7111a03060107800d1350a1a03061f01800350a1a03061f0717800000a110e03060107700b20a1a03061f0107800232a0a1a030601078000a221acf03061f078
  | 8, 0, 12 => 0x580a1a03061f07178000a0e03061f01074c800cb0a221a03061f078001acf03061f0118078000acd1a061f013007800004e230a1a030607700cb0a03061f013e078001a03061f710118078000a1a03061f0107e18002a0a111a030601078000a03061f013e07e08000a111a030601070080000351a03061f0118700df2a0a1a03061f078000a1a03061f0107db800581a03061f01071e8
  | 8, 0, 13 => 0xa1a1503061f07178000a220e1a03061f07800620a1a03061f2f078000a0e03061f013e0780000420a1a03061f077000ae41a03061f01078000ae31a03061f0107800352a0a1a03061f07800b22a0a1a03061f0780039230a1a03060107800000a5c03061f010770000590a1a03061f07700352a0a1a03061f01800000a551a03061f0770000230a1a030607177000ae21a03061f01078
  | 8, 0, 14 => 0x580a4703061f010780000232a0a1a030607700350a1a03061f2f078002a580a1a03061f078000a1a03061f8f0107800570a1a03061f01078000a1ae603061f0107800000a1a030601072770000350a1a03061f17700e50a1a03061f0107800000a2203061f3e077000a221a7503061f078009e0a1a03061f0107800390a111a030601078000a7503061f013e07800000a111a030607177
  | 8, 0, 15 => 0x2a0a111a030607700000a0c1a03061f0770035620a1a03061f01800580a1a03201f010780000221a03061f1807700000a0e03061f014c7000003061f013e18077001a7503061f0118078000aa4221a03061f078000ad7221a03061f078000ad703061f013e0780035230a1a03060107800000a1a03061f63077000e1a03061f0118078000a1a03061f074c1780000581a03061f011e7
  | 8, 1, 0 => 0x2a0a1a03061f71078000a221a03061f071280023580a1a03060107800350a111a030601078000a1a03061f18071780000352a0a1a03061f7002a0a221a03061f07800000a6903061f01077000a1a03061f0107e08000a1a03061f3e07178002a0a03061f013e07800001a0403061f0107700000a1a0306012c0770000230a1a03062f07700580a1a03061f2f078000a9c111a030601078
  | 8, 1, 1 => 0xa1a03061fab010780000330a1a030601077
  | 9, 0, 0 => 0x350a1a03061f01078002a0a1a03061f077620a1a03061f01078000a1a03061f24077000a1a03061f071772a0a1a03061f01078c90a1a03061f01078001a03061f01180770ad71a03061f010780a1a03061f01071e8000a221a03061f077000a03061f013e0770a1a7503061f010780a1a035b061f01078000a1a031f011c0770a0e1a03061f01078
  | 9, 0, 1 => 0xa1a03061f01180780a1a03061f013e0780a1a03061f01074c80a1a03061f710107800350a1a03061f0170a221a03061f01078000a111a0306010770a1a1503061f0107800230a1a030601077580a1a03061f01078000a1a03061f2f077
  | 10, 0, 0 => 0xa1a03061f01077
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffc00000000000000000000780fe00001fe01fe1fe01ffcf8e03c78e2e380000000cccccc000000000007ff800000000000000000ffe0000003fffc003fffc03e000780fe000000000001fe01fe038e03c78e2e38ccccccaccccccb5ffe00007e000000000000000000
  | 0, 1 => 0xfff0f1e38bffc0000003fffffc07fffffffffffe0000001fffffe000003c0000000fcfc000ffff00f9ffe1e3c717ff80000007fffff80fff00003f0000000000000000000000000001fffffffffe00000003ffc0000fcfff0000000ffffff00000003c0000066006607f807fd2
  | 0, 2 => 0xe380f1e388000000000000000000000000001ffffffffffffffffbc000000000fff000000000000001c701e3c717ff800000066666600fff0f1e3f8000000000000000007ff878f1c4000000000000000003ffc0000fcffff0f0f0cffffffdfffe1e3c7f000000000000000000
  | 0, 3 => 0xfc000003f3f03c3c3c33c3c3c378000000000000000000000000003ffc3c78feffffcfcfceffffffffffe1fc07ffff807f807807f800cffff0e1c77ffc0000003fffffc07ff8000001ffe0000001fffffe00000007800000fc00fc0ff00ffe7fffffffff80000000007fffffff
  | 0, 4 => 0xfc000003f0000000000000000000000000000001ffffffe000001fc0003c0000000ffff000ffff00f80001e0000000666600066660058fc000003f3ffffffffffc3c3c37fff878f1c5fff9999995ffffff68003ff8000000ffff00000000000001e03f800007f807f800000000
  | 0, 5 => 0x1c7f0e1c7471ccccccd4cccccd2ffffffffffffe000000000000000003c3871d000fffffff000000fe001ffff81800078787980000010e380f1e3880000000000000000071c078f1c5ffffffffff9999996bffc000000000fffffff000000fe001ffc00000000000007fff8000
  | 0, 6 => 0xffffc0c003ffffffc000003ffff80001f9ffe000000000000000000000000fffffffffffffffffffffe1c38efff80000007fffffa5fc000003f3fffffffffffffffffffc078f1fc000000000000000003ffc3c78fefff0000000ffffff01ffe003ffffff80007ff80007f83
  | 0, 7 => 0x3fffffff8007fffffe001ffffffe000001fc003ffff03ffffffffffffffffffffe1e3c7f71c66666656666665afff00003f3f03c3c3c33c3c3c37fff878f005ffe1818185fffffe43ffc0000fcffffffffffffffffde00000000000078787807fffffef
  | 0, 8 => 0xfff0000003ffc00000000000000000000f00000198019819801994bf000000fcffffffffffffffffffffe1e3c7f7ffffffffffffffffffc000003f3f03c3c3c33c3c3c37f1c078f1c5fffffffffe000000038e03c78e2fff000000000000001ffe1e3c7f7ffe6666657fffffda
  | 0, 9 => 0x1c7f0e1c740000000000cccccd2ffc078f1fdfffffffffff9f9f9fc0ffffff0300000000000f0f0f21ffe000000000000000000000000fff0ffe3ff8e3333332b33ff32f7e000001f9fffe1e1e19e1e1e1bc0003c0000fffffffffffffffffe0000000007fffffffff8000007f
  | 0, 10 => 0xe380f1e38bffffffffffffffffff1c078f1c400000000019999996b8e03c78e2fffccccccaccccccb5ffe1e0000000666600066660058000f01fc00003fc03fc3fc03ff98e3f870e3bfffffffffffffffffc0003c0000000cccc000cccc00b1f8000007e7e078787867fffffff
  | 0, 11 => 0xfc00f003f3fffffffffff3f3c3ff1c078f1c5c719999994000000000003c78e2000cccccca000000b400000000000000000007fffff80fffffffffc003fc03fc3fc03ff9800780fe00000000000000000003ffc3c78e2ffffffffffffffffb5fffffffffffffffffff80000000
  | 0, 12 => 0x1e003fff300330330033297ff80001f9c7181818119999992b8e03c78e20000000000000000000001e3c01000060606100000010000f0e1c74000cccccd40000012fff8000001fffffffffffffffe03ffc3c0000fffcccc000ffffffb1ffe1fc07ffff807f80780000000
  | 0, 13 => 0xf01fc00003fc03fc3c003c31fe000001f9fffe1e1e19ffffffbc003c07f00000f000f00ff00ffc60001e00007ffe6666657fff8058000001e003ffffffffffffffffffff87f01ffffe000000001fe0003ffc000000fff0000000ffffff0007fffff81800000000000000000
  | 0, 14 => 0xf00003ffffffffff333002c0007870e3a38e666666a66666694003ffff00000ffffff0fffffffff8000007e7e07fffffff878787ffffffe1ffc0000000000cffccd6fff800f001fff9801981ffffff4bfffffffffe38ccccccaccccccb5ffe1e3c717fffffffffffffff80
  | 0, 15 => 0xe380f1e38bfff3333fff3333fedfff87f01ffffe01fe01e01fe0033ffc3c78e2fffffffffffffffffe001ffff81800000000000000010fffffffffc0000000003fffffc071c078f1c4001fe01fe198019948003ff8000000ffff000ffff00f9ffe003c007fffffffffffffffd2
  | 1, 0 => 0xe380f1e38bfff333332bfffffed71c07ff1ffc7199ff99f9999997b8e03c0000fffffff000ccccccb1ffe1e3c717fffffffff80000000e380f1e38bfffffffffffffffff800078000000000000000000000071fc3871d1c733333353333334bffe1e0000000000000000000000
  | 1, 1 => 0xe380f1e38b8e3333332b333332d0007ff0ffe00067fe67e000000b78e03c78e2e38c0c0c08cccccc94001e1c38e800000000000000025000ffffc0c000000000000000007fc078f1fdffffffffffe1e1e1bfffc0000fcffff0f0f0c000000000001e0000000666600066660058
  | 1, 2 => 0xfc000003f3ffffffffffc3c3c37800078f1c4000000000000000003ffc0000fcfffffffffffffffffe38fe1c38e800000000000000000e380f1e38b8e3fffffff333333f80000000000000000001fffffffff000000fcffff0f0ffff0f0ffdfff01e3c7f7fffffffffffffffff
  | 1, 3 => 0xfff0f1e3fffff333333f333332d7ff8000001fffffffffffffffffc000000000fff0000000ffffff01fffffffffffff8787867fffffef000f0e1c77fffffffffffffffff8007fffe0607e1e1e1e61e1e1e40003ffff00000ffffff0000000fe000003c007fffffffffe6006652
  | 1, 4 => 0xfff0000003ffc0000003ffffffffff878f1c4000000000000000000003c3871d000000000000000001ffffffffffffe6666657fffffda000ffffc00003fffffc00000000000078f0000019999981ffffff68003ffff03ffffffffff00000021c701e3c717fffffffffe666665a
  | 1, 5 => 0xe380f1e38b8e3333332b030302571c078f1c4000000000000000000003c3870100003030310000000000fe1c380800000000001818180fff0f1e38b8e3333332b333332d0007fffe00000000000000000003ffc0000fc000f000f00ff00ffc7ffe1e3c7100066660007fff8058
  | 1, 6 => 0xffe0000003ffffffffffc03ffff878f1c5fff999999400000003fe03c78fe000000000000000001ffe1e3c7f7fc7e7e7e77e7e7e7ffc000003f3f1fcfcfcf7cfcfcf7ffffffffffffffffffff9999996bffc0000fffff000000fffffff0038fe1c38e800000000000000000
  | 1, 7 => 0xfff0f1e3fbfffc3c3c33ffffff78e3f870e3a38e666666a0000000071fc3871d0000000000fffffffe38fe1c38e800199999a999999a5000ffe0000003fffc003fffffff8007870e3bfffffffffe00000097ffc0078fcffffcf0fccfffffffe0001e3c000007fffff86666665a
  | 1, 8 => 0x3fffffffffc00000000e3f870e3a38e000000066666603ffc0000ffffff0f0f0ff0f0f0de001e000000007f807807f807ff3000ffffffc003ffffffc000000071c078f1c5c719999995ffffffffffc0000fcffffffffff0000000038fe1c38effffffffff80000000
  | 1, 9 => 0xfffffffffc003fffc003fffc03e7ff80001ffffe000001e00000003fffc07f00fffff00ff0ffffffe7ffe1fc07f8000000000007f800c000f01fc03fffffffffffc03ff9800000000038e666666a66666694003ff8000ffffffffffffff00f80000000007fffffffffffffffff
  | 1, 10 => 0xfffffe0003ffffffc003ffffffe7fffffffffffffffffffe1e1e1bc003ffff00ffffffffffffffffffffffe3ff17ffffe67fd7ffffffb0000fe03fc00003fc03c00000060000000001ffe01fe01e01fe0030003c07f00fffffffffffffffffff81e03ffe7ffffffffffff87fff
  | 1, 11 => 0xe38ff1ff8bffffffffffff33ffdffffff0001fffffffffffffffff3fffff8000000000000000000001fffffc07e7fffffff867ffffffffffffffffc000000000000000007fffff0000001fffe001fffe01f0003ff8000000000000000000001fffffffffffffffffffffff807c
  | 1, 12 => 0x7ffffffffe001fffffe1fffffffffffffffffffffffffffffffff01ffffffffffffff807f87ffffff3000ffe0003ffffffc003fffc03e7ffffffe01ffffffffe1fffffffc003ffff00000000000000000000001ffffff800000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffe492aaaaabeaaaaabf924f90fe48493fe01fe1fe01ffcf8e07c78e2e38ccccccaccccccb5249112249ffffffffffaaaaaa80492ffe412124bfffc003fffc03e124f90fe48493fe01fe1fe01ffcf8e07c78e2e38ccccccaccccccb5ffecad5fe49250505065555556f
  | 0, 1 => 0xfffdfdfbcffffffffffffffffed7ffffffffffffffffffffffffffd249fd9048492fdfd000ffff00f9ffebebd717ffeeeeeed7fffffdafffedfbffe492aaaaabeaaaaab7c924448927fffffffffeaaaaaa03fffb7efffffffffffffffffffde493e43f92124ff807f87f807ff3
  | 0, 2 => 0xe381f1e38a082222222a222222d7fff6fdfffffffffffffffffffbe490000000fff555555055555501e793f3e79ffffffffffeeeeeedafffffffffe492aaaaabeaaaaabffffafaf5c524911111155555556bffd95abfcffff5f5f5cffffffdfffefefdff49254545475555557f
  | 0, 3 => 0xfc021227f3f03c3c3c33c3c3c37c924448927249555555e00000003ffdfdfbfeffffdfdfdeffffffffb6c1bc06dedb007f807807f800cfffe4e9c77ffddddddd7fffffd2fffa224401ffeaaaaaa1fffffe00925c87b24249fd00fd0ff00ffe6db6eeddb600000000005555557f
  | 0, 4 => 0xfe4a9b37fe492aaaaabe8282837800000000000000000000000000124bff9048492ffff000ffff00f88203e0820208666600066660058fe4a9b37ffffffffffffd7d7d77fffafaf5c5fffbbbbbb5ffffff6924bff9048492ffff000ffff00f8493e43f92124ff807f87f807ff3
  | 0, 5 => 0x1c7e0e1c7471ccccccd4cccccd2fffffffffffffffffffffffffffc00282851d00022222250000004a001352a01800050505180000010f3c9f9f3ce492aaaaabe222222d79e4fcf9e7ffffffffffbbbbbb6bffd1122009240000000aaaaaa00925ffc8242497fff8007fff807c
  | 0, 6 => 0x1204000000000000000000087ffb2b57f9fffebebeb9ffffffbc0000000006db555555055555501ffec8d1867ffaaaaaa87fffffa5fc021227f3f6fd7d7d73d7d7d77ffc1f9f3fd241515151d515151ffffdfdfbfeffffdfdfdeffffffff6da0037dbdb680007ff80007f83
  | 0, 7 => 0x924889124e492aaaaabc00000000005ddbbfe001555555e000001fc0026a54036db5f5f5f355555521ffefefdff79e76767677777777ffff656aff3f93c3c3c33ebebeb7fffaf2e405ffebababa5fffffe43fffb7efffffffffffffffffffdedb6cad5b636dfafafa87fffffef
  | 0, 8 => 0xfff4448803ffd5555543fffffc0104090f04041198019819801994bf92a6cdfffffffffffff5f5f5dfffffffffffffffffffffffffffffe4a9b37fff93ebebebfc3c3c37f9e4fcf9e7ffffffffffbbbbbb6bcf07c78e2fffddddddaddddddb5fffffffffffffffffffffffffff
  | 0, 9 => 0xc36060c3000000000008888892ffe5fdfbfffffffffffffbfbfbfc06d59320000000000000a0a0a21ffe889100492000000055555500eba1f7e3ab8e3333332b33bb32f7f210913f9fffebebeb9ebebebbd0407c10406dbdddd550dddd55b1249112249ffffffffffaaaaaa80
  | 0, 10 => 0xe381f1e38bbef777776b777776d30c0b870c000000000011111116bcf07c78e2fffddddddaddddddb5ffebe992069a666600077775558b6dfa9fededb7feabffffc03ff9861b030618db6aaaaaa0eeeeee974d27e54d3d34eeeeaafcccc00b1f804244fe7e078787867878786f
  | 0, 11 => 0xff4bfb77fffffffffffff7f7d7ff1c0f8f1c5c719999995999999680006c58e2000888888a000000b4db688910036daaaaaa87fffff80fffffffffedb7feabffffeabfffdb6fd4ff6f249555555f540155cffff7f7ef3ffffffffffffffffb5fffffffffffffffffffffffffff
  | 0, 12 => 0xb2c121e083fff755774375577697ffb2b57f9e79c9c9c99ddddddbfcf07c78e2924888888a888888b4000342801000040404100000010000a0a147400088888940000012fffe66cd27fffffffffffffffe03ffd7d3240fffdddd550ffffffb1b6c1bc06dedb007f807807f800c
  | 0, 13 => 0x249f21fc90927fc03fc3fc03ff9fe010913f9fb7ebebeb9ebebebbc927c87f24249ff00ff0ff00ffe7b6cbea8617ffeeeeeed7fffaad8208121e081b6f755774375577696db06f01b7b6c01fe01e01fe0033fff336693ffffffffffffffff00036ac9900000000000005050510
  | 0, 14 => 0xd349f9534fffffffffff777556c0005050a3a186666666a22222295b6fffff6c6dbffffff0fffffffff804244fe7e078787867878786f4d36560d3000000000008aa8896fffab2f441fffbaabba1ffffff4bffffffffff3ceeeeeefeeeeeefffffbfbf79ffffffffffffffffda
  | 0, 15 => 0xe381f1e38b9e7333376b333376d24902b009092400aa00001fe0033ffd7d7ae2fffddddddaffffffb40002408000000000000000000106db776edb00000000002aaaaabff9e4fcf9e76dbff55fffbb11bb6b6dbffd4dbdb6ffffaafffff00f9fffbdbf59ffffffffffffffffd2
  | 1, 0 => 0xe381f1e38bbef777776b777776d71c0fdf1f7c7199dd99f9999997bcf27e3040fffffff550ddddddb1fffbfbf79ffffffffffffffffdaf3c9f9f3cfffffffffff777776d69a4fca9a7249555555f1110016030d81830c0c311111103333334bffebe9920492444400055555558
  | 1, 1 => 0xf3c9f9f3cfcf3bbbbbbf333332d00054d0bbe000455445e000000b78e07c78e2e38ccccccaccccccb40004040860000000000000000250009a9500c000282828c00000087fe5fdfbfffffffffffffbfbfbffffd95abfcffff5f5f5cffffffdf8603e2861618666644566660058
  | 1, 2 => 0xfc021227f3f6fd7d7d73d7d7d778000d8b1c400111111140000016bffd95abfcffff5f5f5cffffffde38fc1c38e882111111291111125e381f1e38b8e3333332b333332d0000000000000000000000000003f008489fcfc9f0f0f5cf0f0f5dfff07e7cff7fdfefefef7efefeff
  | 1, 3 => 0xf3c1f1e3cfcf3333333f333332d7ffa224401ffeaaaaaa1fffffe000000000006db555555055555501fffffffffffffffffffffffffff000a0a1475b6ddddddd555555528004d4a8060361e1e1e60a0a0a40002eedd6c000aaaaaa0000000ff659353e59ffffffffffeeaaeed2
  | 1, 4 => 0xfff4448803ffd5555543fffffc07ffefefde7249555555f5555556800282851d00022222250000004bfffffffffffffffffffffffffff6dbffffdb1b6ffffffc3fffffffb6dafaf4c0db7bbbbba1ffffff6a4926a5493ffffffffff55555521c703e3c7177deeeeeed6eeeeeda
  | 1, 5 => 0xe381f1e38b8e3333332b333332d30c0b870c0000000000111111168002020401000020202100000000006808100000000000001010100fff5f5eb8bcf3333332bbbbbbad7fffffffff249555555f555555ffffd95abfcb6df5a0f5cffaaffdfffebebd716db6eeec457fffd55a
  | 1, 6 => 0x492ffe412124bfffc003fffc03e7ffafaf5c5fffbbbbbb5ffffff6bff2fefdff924aaaaaafa8a8a8ffffefefdff7fe7e7e7e77f7f7f7ffc021227f3f0fc7c7c73c7c7c77ffffffffffffffffffffffffffffffd112293fff555555fffffff00186c0c186000000000011111125
  | 1, 7 => 0xfff7f7effbffff7f7f7bfffffff8e3f070e3a38e666666a6666669430d81830c00000000002222224a187c1c38e800111111291111125492ffe412124bfffc003fffc03e4925458b3ffffffffffeaaaaaa97ffdddfbfcffffdf5fdcfffffffec313f3e3036dffffff86eeeeeda
  | 1, 8 => 0x1b6d555554155555400e3f070e3a38e666666a66666697f908489fffe4f0f0f0ff0f0f0de493e41d92124ff807a87f807ff3000bbb77fc002aaaaabc000003ff1c0f8f1c5c7199999959999996bfffb7efffffffffffffffffffdf3cfd1e3cfffffffffffbbbbbba5
  | 1, 9 => 0xffffffffff6dbfffeabffffeabfc920000127248000001e00000003fffd97f24fffff55ff0ffffffe69240ac02400000000000055000cb6dfa9fedffffffffffffd57ff980000000001862222220222222036dbffd4dbffffffffffffff55f9249112249ffffffffffaaaaaa80
  | 1, 10 => 0xfffffec923ffffffd543ffffffe7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebff37ffffeeffd7ffffffb00009a036c00002a803c0000006000000000092400aa00000aa0000927c87f246dbff55ff0ff55ffe7fdbf77ffffffffffffffffaffff
  | 1, 11 => 0xf7dff9ffdfffffffffffff77ffdffffffedb7fffffffffffffffff3fffffb248924aaaa000aaaaaaf9fffffddfe7fffffffae7fffffff6db776edb00000000002aaaaabfffffff6491b6dfffe001ffff55f36dbffd4db924aaaaaafaaaa00f9fffffffffffffffffffffffffff
  | 1, 12 => 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb6ffe4123ffffffd543fffd57e7ffffffed9ffffffffe1fffffffdb6fffff6c000aaaaaa0aaaaaafe001776eff80055555578000007f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 231 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 231 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 231 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 231 then wireAt i else 0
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
  | 5 => 1
  | 6 => 40
  | 7 => 774
  | 8 => 601
  | 9 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xaa86be91
  | 6, 0 => 0xfab68ca2f4c312b7f2501007ec7971eeeb0b72a2e9af4e44e3229bfcdb50ad3ad7b87e9bd0a9f8bec602076abf5600d8b38c9353b30010a5b2ca0d119dc6f839960ba72e92a274eb9021ed858a93f8048760c55e85cf10488400591f73b0c97d6cc9bac267fa4b4f63356393605659bf4e08d8df44c97c22426926ce3012ec2524b4402b21fdbf251d93cff51880c9e4170d969f13ded7810f0178780b7dd99c
  | 7, 0 => 0xffd77280ff995ac0f9bb3750f951dac0f950e8e0daa57250d753e220d3721ed0d16ba5e0cf472090cf334f70c902a490c51f0e90c22cb6f0c18f2de0b4428630b35b8ad0aec1de60ac27edd0ab151050a731c6f0a35e04f099da5100891d3ec087b508f0877477e0853a23f08439c0e081ffc5a08188a6807e64fbd076ca8b506a874ac06931115064b52160645cb3f05f4b6be05f3e1be05c9580405bb124b055a94d30551fde504f27c6e04e2684b044f8bc20439375003b4ae7b039d8bc80313303702e3c52702d6b59702c0323a02af43b60285c8da02225ac90217f6ea01d9bbc6018444850173efe301701e9d00ed565700bd3370002483ea00173993
  | 7, 1 => 0x1db0efb71d79596f1d0e612b1c71e4881c4519d01c0f84c21bf5e1041be5404a1b8667f21b6db82a1b06643c19fed26a19832d151939f47c1931313f190d62d619011df918fa93691885cd541874ded0185335d21815c0da180efdfb179f56e0178e88c917815830177f261c1779615f17650aec175808f0174963751735268416d9da461666cf1b166030cc1626f0081622a10b161547e0153e33c3153bfe36152e33751527cf5b15230a39148683bf14675938144c3f8c13b0aa691385109f135e157512a12680128de7e8126be413124b489e12344f22122445001218da5a120d0f3e11a83f7a1170a814111f0228110d860010f0ded7102d929410215d4f
  | 7, 2 => 0x2ae9074229ce02d529c92c4f299da0842993a3d42982ed882962a4fc28fb3b4428e7344628727a44283e128928370b722829122c27daf619279c0d6727848d532773b8db276fbca327658a05274327e3272ca48627085b0227081a182690bff9268b5817268122ff265d7657263cde682604191425c8bcd825b09a14259602d1255ab8c62559c8a3252993fe2490f63624226c1b2409cb5223bd7fd6231042d722b8d0112273fc4021b89a8621491ba62141864721168648210836ed20cdd00120ae5540208cfc25205b4efb2014f6c6200418631f83d1e61f23ed1d1ebf99781ea4bd111e8a09ba1e6fda161e6a217b1e502afe1e40eba91e2849d61e15127d
  | 7, 3 => 0x3a12801f399419c3390d6cb53904278737b3f192378487de3782deef377e35a03757743e375409f436e9b4de36c9134d3674f55435d2ac5935b23fc7352a87163524f82634ee45df34e5111d347febe2346607f83449995d33abf1fe33a2557d33444f00330fd5ca32f95b2332e4f5e43278888632607e9c31fd01b23164e7e83146bc5e312906ef30fc9c9530ea050630e2f8b830c1874830be633530ba657c30b918ee30430d2f30166e862fbed9f72f677db32f3605002f22e00e2ea2529b2e8bd2fe2e7439b22e51cea52e2d98992dc2b55f2d457aa52d3c4e342d0d3d162cf7359b2cb0f75e2c5dc26f2c51623f2c46766c2c3751c52be875e42b6264c4
  | 7, 4 => 0x4ea8df604e13becf4e04f6154deb255e4d5727714d0eb2024cdeec904ca8ccdc4c5c6bea4c350c634bf6ce9c4afb74aa4af7ca634ad77a584ac391134aa28d594a7a9e7b4a77870c4a300e0d498de1cf4981728e497468f249180ac048eba986485aadf0483e998a47c4005c47bfe51347b536f446b64bf346a7880d467018b646250cd246168c2a45d495dc45d1dfad453b51c8448c154e444248e842c2937d42b7951a4238d4a841ebe01041c196ce40ace5ed406abf2a4062af313ffaff393f939def3f8ec7693f8a892c3f674cd43f0ca2f23ee014d13ed82e5f3ea2494b3e8e1e313e7ea2cb3e0eeced3da1925e3d6d90453d3953f53cf23fa03cc63f52
  | 7, 5 => 0x6107235260c2b5c860b4ef9f6039df885fc198275f97c6c95f1c13215f153dc55ece81bf5ec9502f5e7a48b85e0501665ddd122b5d448e255c6f06355c5e381e5c19f3645beaa7ec5bd7019d5bce6d9b5ba7b3515b3d4abd5b2f385c5ab414e25a697d1c5a30249f5a25d2055a18f8a059fde2ca59cd48ea59a76ea1594ce299587d30345829c5eb5821f3d657b36da4577b60b05758950457105f875595cf5455645e6455253124539f99d6536a91e2530a146a522f72ed51f84f4f51f7db0251b27c0b5127d968511fbe8b50e33109506bb8a3502950cc50216f3b50163bdf50145d9c4fe2b4ad4f9b58fd4f6d14b64f10191a4f0922304eddeff44ed921a5
  | 7, 6 => 0x74d11cd37481677e7480cfe8744c28c07447234b742d5f6d7318b350731551ac72562a0c721be5d971c4e78171bc317e71bb6861718e101470abd6ca708c04e0705687a37047e4447034ea246fb786d66fb3b7ec6f6c091b6ed9ebf36d778bd56c84b2156c7d91a16c51769d6bd7c96d6b606f4e6af45aa56ac05b686a2a681b6a0863af69a3cd406974e50a697306c769395a2a68d49d9f6889e0736841a67f67f50e0767cc0688679e922067887f6667681402673f4c28673ef015670e1cb866ad9f40661cab1866076d5265f834e66526cf0a64e4a61b63e0daa36368653463316245630f3999630a18df62ccf2c46221ed7b61fd510f61f528b4612176f4
  | 7, 7 => 0x8d321c798cd964bb8cadea3e8c8f94688b9d7ae68b00c48f8a6c67b38a222c1b8a11c345898c180c8985c13e8812a9be880948ff8746381b86d2dcde867a8758861c2e0f857a9b8085325e86847892e484634d44845e76be842f35f48418d0d18395fa1282f8317e82ee64458266625e8255a15a81f5383481d34bb581c1eef5816a332c80b06233807220477ffcc4f07f6653577f6643967ed72b9e7e36f1407d7fd5b67d2177ed7cff4c067cc47f257c8e66227c7cab337c23b9497bd4fcb57b2d98fc7b286e4b7b205a2c7b0f8c157a5ba0b4796f77757923b56e78af36c17897571878804a3377f5cd54776d562d7618654275fda0f175b65fd3755d61e3
  | 7, 8 => 0xa4e9eed6a4b936b7a497090fa314a13ba30fcab5a3058112a2d4b0bba2836283a16164ffa14e09a6a11191f4a0ba5741a0b572eaa09a0343a08d7b9c9fdc60179fd130d69f73db939ef5815a9ee8402f9ed2da6d9d693aad9d1992669cc227399cc20a7c9cbdc6f39c6c5b109c444d279be130f59b92527f9b75d31c9ae143e99ad50d4099f2fabf9966416898c5d5839886f9ef981c1dba97826af997558bde96bd264c96908a2096673857965f42d895ec4d459537cc96952370f7938c8ace937bc7e49329b46891f8e42991a709bb915e5491912e894790faa97290f27a009063591e9004c8ca8f7116658f0d1f5a8ec54b3f8e51afca8d8fe7568d32f147
  | 7, 9 => 0xbea16afebe8be309be7605d9bda6d551bd8f8998bd343ab3bc9c0c5fbbfe3380bb34bab4bb3314deba4cdd92ba2d1138ba1050b3b9042b79b8e1ccfeb8adcae5b88be143b87b23b3b83022a8b80069d2b7e32fddb78a7264b5f18713b5f12616b5e76f9bb530286ab5179399b5049979b4374c41b3d4c4eeb3a760c3b2e5cbcfb2de4f3db20a6775b1a6cc0fb195638cb0eb5c7fb0a24d24b026f193afa095e0ad2eddccacc4bd5cac970a52ac65e7a8ac5bd2c7ac2a84c5abfe9dd5ab40e85faa7e99a0aa5056b2aa05fb8da9873909a920185fa84c7657a76d6ab2a76b286fa7699ab9a73cfccca7243d11a67bea5ba637c91aa5bf1129a53e5d47a5196083
  | 7, 10 => 0xd8c49050d8b3a6c1d72631afd66f72fcd58069dad545c405d52267b9d5221d85d4d97a80d4a27a0dd45cea96d4035e0ad3e17c61d3cffe8dd3c8e790d39c51fed39206b0d2f411f7d2abcf64d202a09cd1a91410d140bed0d10cbcb7d0e504acd0dc7e4fcecbb142ce46616dce183ed9cdf784aecd7b9949cd5ae5fbcd3d5fe9ccb0237dcc669e25cc3dd6abcc15e770cb761153cb56767fcb214f4fca78034cca3cf40bc76058dbc6bad0f8c57678aac55a2346c53386e3c47709d4c45d8fa7c41caaeec412c2bac3f6374ac3eaac78c3a8dce3c2cd0c77c244f79fc22a4911c1ef4465c1dcdf04c1d8c557c0f11e14c0e62d03c03691f8bfe9d392bf1368ba
  | 7, 11 => 0xfb9b0fd5fa7ade33f92eead1f8e60afef7f5358ff7c4f1aef7b57b24f75b0221f7215584f68d021cf6767b64f607d149f59aeb95f4f61812f4d3bca8f2c866d9f11e3425f0c90269f0b3f493f05a6807efc10a88ef875debeece64ceee573222ed5c2079ed11b001eca9b022eb7388ebeb6b3dcfeac73b67eab87239ea5ac554ea0dd1fae9d2a346e8b96856e88adf22e7d97a98e759c3afe668c321e6311454e575d4bfe56d3d5be5661d35e4d3fea7e33c7419e13c0a65e0c3e70de08e32fbde97e035de8d753ade096a95dd777b33dd3d3700dcc11cffdc40dd8fdc0f8a94db8b9fa6db8828b0da795a91da208f12d9ec8cf9d9521e35d92b7bc2d8de652f
  | 7, 12 => 0xffed5e5cffdf9f6afed634b2fe5521f7fd9c6aa0fc5978d2
  | 8, 0 => 0x12afea60127e084312034bf411aa665d1134d98b100ddd37100673930fd78a7a0fc3b1df0f5b4b4d0f3fa5900f3ad1d20f0eb80d0e0815b50d1f0d050d0d0f390cd5cba30c96cc030c8c6ab90c773f860c5d09e50c0d30c80c00dc9d0bfe0a830b15f2c70b0609310abeb7b10a7b81a90a39349c0a2c15650a1fa6d609cffd820958a757091c8009090539cd08f35af2089092cb07db97c807c4f17b074f5184072f7f9a06f8520306eb5efe06d864de069910f8068a0226060e483705dedabf04d92638048b09aa0455b23903b7b65303976f44029f3d0302364b0c022591170207384501dbcf080163536b01203cb5011ae94c00ddf2a30067243900274461
  | 8, 1 => 0x294880552946da27292cd5a028e43b1e28d33cda281f543527dc96a02795f4ba2770017727335ae826e82b0126e769e8265163082629e4ba254a64ef252c39f925050bbd247c3e7f2406283b23d66c01237cdf7523771c992374e49922cbe4a5224ab559213adaef20fe59dd209f67772073dbac204a082920413c611f6c42e51f598dcd1f3737ef1f233dd11ebe6d631e4a28f41dedaf2f1de9b2d51d6cc1251d12c60c1cf51ab41cca14431c4f9d401c21cf931b7a5e6c1afe2ed51a80a4a91a19358c19cec221198c7073191da05119056fde1884162217beeb92179e92531783eafc165c071915ecdf7b15837862143b447a13d5d67113741cbf13172ba7
  | 8, 2 => 0x3d4653de3d421e443d0801793cecc7523c82caf53c72e43a3c5548163b6203c23a909cad3a3de66b39b9f00639b588833958a0f3394fb8b438e13390386f3fd63804dfb9375cae6737599ab236b8da2f36703f893670394336650291360eea82360b2631357b370535758c3a351f4ba534f241283415ef49331bd8e2330fd5ca3271372f31b11721316461b0315b8c38315793512efb36e42ee480802ed6cecf2ecb0af82eada9342e8161812e4d59812dbc729b2d9c2f0a2d8fa4172c76797b2c6d94d32c6412602c1b908a2c05ae5b2b7606152b6edaf12a7f57d22a709c152a4383fa2a23fcd82a134ad92a03bd0c29cf964b29c146902993b03c298a64c9
  | 8, 3 => 0x59ad0f6d587c4011586cdc5d5863acf85843cc14582c6ced5566f34b54b439e8547a381d5464510053af9a6d53a138d5536d36bc5288adbf5214412e51e8ca485193eedc5169f3c25148bef55146eedb4fb656414f47666b4f23b3f54d60ad1d4d5b0f1f4d1f0d0a4c976bcf4c5c6bea4b8bd0864a65ae6f498946894982a83a4979bcf248c49ed048729a87484a46c94824f9f1479eb2bf4747e7a84729fcca4719203d460f7327455186bb44cc331244bce07c44a1f91243ef3faf42a966054273a13c4210a9cf41f729fd416b83fa41579f7d41082a1640fbaa51404f1c0b4004bb263f96d4a93f465bba3f3c68383ef803273e1d5bad3dc259163db6d5af
  | 8, 4 => 0x6e9f6f316e99fac66dc9ac696d097f346ce1db266c7230226c53776b6c3fb0cc6c2af9786bdfc9916ba28d866b70b38d6990f250698745fb6905f1de687be4eb686b79bd6820446d67fd978d67c3833567887f66670c27f96673a3f365cf86ba65c297b665bf9eef6589e6d0650d0185642c250c641f140363e0daa36379968f6341849a62e4a82462e1516561f6fab761c4ca0961ba2ea661aab76f611f4c9560e2837260de9ed760b4fdac606bdc575ffebdc45fdbcaf95f74f2955f0070025df356535d9313835d16d8ca5cd9d4965ccd19515b9300ff5b03cc9f5ad63cb15abc8ed05aa362225a9e160e5a659f515a4f1bf45a3189ca5a126cd75a079d6d
  | 8, 5 => 0x84c7ef0684515c628338b34d8326c83f82bdd06b82912c5381a0fddb80f86743808328c380761e008059a2527fd0a08c7f4e6f717f3218677f19460a7ee8f9c37e439ce07e29b6107df89e587d8efbe07cd1c3137c5139427be224367b34b1e67b0689127a915ed17a72d5957a55ec897a4a86af79e8677d79478440789c2ad678684b4e7824a81777cb5356775fe21d7703944876f5200b76ccd572765248257610422375f50447756a51b373f5bfea73f1f2d173e2a59b73c806ee739aba4d737eae2a733d97b7730253f4722f1a60712eded37124643070c409cc709007b3706ee542701cc08b7014b70e6ffb47d66ff842d26fe334a96f7703606efb5b9c
  | 8, 6 => 0xa854886da7b45779a729c84aa637c91aa6132c8fa570bcdca46d1040a44f8f04a3bc95ada250b03aa1893cd7a0996627a08a9f8f9f665d639ee876949e80c2f39e6b37349e57715f9e2ebeaa9d7dd3be9d74f3089c2db8489b2729919af4a6149abe4f1999e605dd9856c76d980b978697c1956c971d10639676bde995a5e4029501a085948b20549462b9ff92b76c1d924c0e449247594f923e8a8f916cbbed904481bd8fd5b8278f50254b8f2bc7448f0d1f5a8e6174548e53f6198d9263128d8d8c8c8d6196138d4cfa1f8cf5db518ca08ee28bfe1f158bf9ac1f8af104c38a80765f8a59084f8a4c211086ca8c4986c21144869920c385a5fba6855fe176
  | 8, 7 => 0xc541960cc404d970c3fbbc62c3b2d527c35c2706c30c1d85c2838668c25b793ec1c961a3c1c7c6d9c1a17268c1905420c0b1d38bbf6fd654bf203be4be46a967be447e4cbda79e73bd343ab3bd29a123bcfc50b1bccc0212bcb08eaabca76cc7bc493651bbfe3380ba193071b9b6b765b95c4acbb8e99161b6b9fdb8b6b87180b5f3d32ab5c96880b54ee1f2b4e46663b4ca53c9b3a73663b38388a0b36f1e86b288bb04b270e6dfb1c7f7b8b1c03c6db1835a13b0a24d24aec60e88ae97cbcaae42d19aada8e087ad512624ac857047ac36fad4abd1ae2faba72f48ab24231eaaab0016aa8f5ebaaa0ea173a9dcb0daa9873909a9167427a87d0737a86d7689
  | 8, 8 => 0xe8083267e79942e3e7484ecae6c9add1e6b6c017e682d354e591dc4ae4f1973be2a438f4e0d994a5e0ad28e6e052c65fdffc3c88df80c0bcdf632782df3590d5de635fcdde2301cddd4e61d9dd2676c2dcdb46dbdc63cb42dc11c6f9dba8f6f6d9ce1a0cd980a4dad8a058a1d70629ebd63718a9d6324223d6069045d58cc4afd56e1b5dd3dcceafd3c2bc15d395ba5ad33ae6d7d2ef6187d2e7ae7fd2cc32a8d20732cdd18f0176d134612bd0a04b2ccee4c0d7cdfdc547cdf784aecd6a2309ccf611f9ccb1442ecc498e70cbf8a2e1cb9ed109cacc134fca6f605dca5fb61aca247a61c9a9074bc8056c20c7b2b977c749d4ecc665ab70c5b466f5c5abd254
  | 8, 9 => 0xffa59132ff4ee851fcfd74c7fbd7cab9fb8c9ad2faea3f8cfa3b72c5f8213c27f7e6f7f4f4ea3e47f4e5aef1f4d53b27f3f7ad9df28e22a6f2721ab8f1c13b9ff0c94cbfefa70086efa22a00ef20aaeeed4cb68cecd2ff23ec49cb77eb387d72e955a311
  | 9, 0 => 0xf98822deddcd7784cd087d4bc56e85b2be137c31b398956eb2f317faaa179779a31aba407b9511f563e0daa35c4f4d0e586cdc5d4328eb013f2081f13d421e44343d60ba31caa44b2efa42272eaf124025b09a1415d5932113753dcd12859ef006b831c80542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3080800000000000000024202004540a200000328a10000000000014008080c400000000a1010000080884000c1350800000c9a840000460d52000002c6a1000000a35080000a2102403d46050d300000046a1000014420481000c01aa40000404d420000000828828000000000c00401a840000350142000000000001000d535080000001022080000000006000246a100001883548000000102203c8304d4300
  | 1 => 0x20209100000c10488000000182210003040e20000328091000000e048800000d182400000080e200000000b0800000a04880000ca2024000000084101001820310000006048800006c900400000180e20000000050820000a038800008c8284000000000001002020710000000038410000001c210000584020000000608820000000001c00000000100004814200002024a90000000000010000000c2080002806200
  | 2 => 0x3009100000c115480000200244000063115200000aa071000004003880000001082080000812200001820510000101028800000002c21000610d52000002c0910000115100800000d20240000000d41000022a8a10000181434800006a900400000580e2000010009100000d5050800000b02a400000600e200000000908200016018800000b22a4000005880200003008a90000000048420000001c2020005814200
  | 3 => 0x2c6090000195404800000b01440000000c1100000000708000181430800006082a40000354022000002a07100000c1454800008a81c400002000e2000023220100000160088000007028400002651420000232401000005504880000ca18240000360852000002c4a9000005945080000809aa4000040485200001b220100000c1058800000b202400006500e200003020b100000d945080000001822020036414200
  | 4 => 0x428800000010040000000142000000014100000000108000000200400000000c21000000d5100001aa0910000085048800008a8044000061115200002020a900000c1354800006090a400003540e2000010a0710000101454800000022820000654c1200002020b10000115050800000020220000058d52000002c42900000950188000000024200004350c2000002a091000011504880000ca004400003540a200
  | 5 => 0x92200000000a108000008a88000000424400000020a2000000006100000002488400000154400000012a2000000015100000008688000000430400000019220000000c5100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x714110a13040712110510070f070e0d0c0b07010a0908070506050403020101
  | 6, 1 => 0x160a160b07071507
  | 7, 0 => 0x2b2a07172928272604172524221f231e222221201f1e1d041c041b1a19041817
  | 7, 1 => 0x37302c3601350b29341a2e3332222231222222040430262f2e15152d2605042c
  | 7, 2 => 0x1e42412c07172c22403f2c043e041a04173d05273c252c3b3a013901381a0529
  | 7, 3 => 0x3d224b1a044a184941473d1d48412c47212c461d04263c45442d1e3522431a01
  | 7, 4 => 0x533f5204511a25264c222050042250254f22181d1a1a174e3d344d1a2c4c052c
  | 7, 5 => 0x2657561a2c220447322c2525223904552e2c252a360447552c271d044f221e54
  | 7, 6 => 0xb5c3e5b2c473a25275a1e580b06073a253d252f25291e1e040759582f044255
  | 7, 7 => 0x141a6122042c3d46255525041a2c221a60185f293a0704215e251a5d1a1e0418
  | 7, 8 => 0x3668071a1e22262c36252c04673855266665640441052663226362422a4c5327
  | 7, 9 => 0x2c0726220d2c2a612c2c42042a045a076c6b1e1a25250555262626476a612669
  | 7, 10 => 0x53261f290761220404054126041f2c471e701e6f1e225c4134176e6126612c6d
  | 7, 11 => 0x781a772c7157580118764b472f18757424531e1a04670473612c721a71012622
  | 7, 12 => 0x47a5d6c4e2c253d1d012c7b016c2c7a6a215d0407181e1b0b796325742c2537
  | 7, 13 => 0x1a04047e04041842261a222c1a2c1d7d5f1d280117601a073e7c6d2f2904223a
  | 7, 14 => 0x148473042283252c410422042a6029221722824b2d1a4f241d0781807b421a7f
  | 7, 15 => 0x1487512f2626252b42861e3d1a4004511a2229043c2b851e412604040626273a
  | 7, 16 => 0x42392c2c044f7b07262c1a152604043d26221f171e6241552c26043704262c88
  | 7, 17 => 0x1e38073e3f482f274006583a258907340406382504251f040707552256351a04
  | 7, 18 => 0x42518b71042c62204818341a04141e2a05143d48251e26480460268a5f072605
  | 7, 19 => 0x7262c58262542851a1a613c1e25172725042604040434296104185a24042555
  | 7, 20 => 0x463727141614c8d048c3d551a371a1e1e2525070b5f26041f04652c26252607
  | 7, 21 => 0x225c1d041b639363614292911a844126042501908f3d054c8e040126257f2c53
  | 7, 22 => 0x8153942607242671262504340729251a3f855c261a6d04051d2c0755472c2c3e
  | 7, 23 => 0x7234581a0437296c4e382b26047a2684269897960404261a1a07049581241e1a
  | 7, 24 => 0x4255615f2604
  | 8, 0 => 0x2c891a251e2c25259d2c2c9e299d9c2c1e2c262c3d9b1e9a8526041a8599891f
  | 8, 1 => 0xa222a19d372c858925a01e25292c22012c222c559f1e7c851a0422189b2c2a9e
  | 8, 2 => 0x222522a3892c9c222c372537897c9b1a2c2604269d2c1804042c1d254126372c
  | 8, 3 => 0x2c2c412250252225379c2c042c224222a57c991e1e2c2622a4a49e9d8d9a2c1a
  | 8, 4 => 0x89229d2222222c9a3725509b25a6229c0422250722229e42a4040422a2299a25
  | 8, 5 => 0x1e9d041e2c1a9e9c261a9a2522049b259c259c9b417c37251d2225222c7b3725
  | 8, 6 => 0x250442892c850437a82c2c22257b9e2522aa2ca92625a8291a2c262625a79aa3
  | 8, 7 => 0x5899b047b25269eac22262522a8377b892c2c29229d2c27ab9d182c997b252c
  | 8, 8 => 0x61379b1a7b899f7b25a325251a22044217252c1a2217261a18277c229d9822a2
  | 8, 9 => 0x477c2c172226ab7b9b2c26ad8d2c1a252c252c227bac25a2890522372c7c1e7c
  | 8, 10 => 0x26a525222c85613d1f7ca41e3d7c2c7b26070525262625229e25371a422c2622
  | 8, 11 => 0xa2252c851e9d507b9a859b851a55252ca622257c559b477b25372204a1279d37
  | 8, 12 => 0x25a9a49d85059b22371a260137257c7c892525261a267b852622269b2c982c27
  | 8, 13 => 0x557b2c250426611a7b9c9850172c07042c2c25411a1e471f8585371d7ba5251e
  | 8, 14 => 0x2c22267b9f1aa92f1e1a1a251a2c25041e2298377c9c049e85267c7b25263704
  | 8, 15 => 0x9c0425177c222526550429262f0425992c9c251f1a018d1a2c852c851e3d7b2c
  | 8, 16 => 0x857b9f852525261e259f042c851a25a12589981ea3259804261a041e2685251d
  | 8, 17 => 0x899c9b1a1a1e1a5525048942377c2a2c221a1e7b18043d8d259d1f257c899c89
  | 8, 18 => 0x891eab854126ab1a857bab252585259c9b7c891e7b3d1a172c
  | 9, 0 => 0x1e1e1e1e1e1e1e1e25251e2c251e1e221e221e2c1e2525221e22
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 2 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 4 => checkCutEntry dom_118 roots_118 7 s ws hint
  | 5 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 6 => checkCutEntry dom_79 roots_79 6 s ws hint
  | 7 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 8 => checkCutEntry dom_126 roots_126 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
private theorem z7_448 : ∀ i, 448 ≤ i → i < 459 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 448 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 459 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)))))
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
private theorem z8_272 : ∀ i, 272 ≤ i → i < 274 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 272 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 274 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 27 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 27 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920920238688967833227559436288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113358__k11_aux

theorem PEqualNP.Outside.V_meta_113358__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920238688967833227559436288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920238688967833227559436288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113358__k11_aux.upper, PEqualNP.Outside.V_meta_113358__k11_aux.lower⟩
