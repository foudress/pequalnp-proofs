import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101533__k11_aux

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

def dom_112 : Nat := 0x10001000100010001000100010001
def goal_112 : Nat := 0xffffffffffff0000ffff000000000000ffffffffffff0000ffff000000000000
def roots_112 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffffffff00ffff000000000000ffffffffffffff00ffff000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffffc0ffc0c000c00000000000ffffffffffc0ffc0c000c00000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffffffffffa0a0ffff000000000000ffffffffffffa0a0ffff000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffffffc0c0ffff000000000000ffffffffffffc0c0ffff000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffffe0ffe0c000c00000000000ffffffffffe0ffe0c000c00000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffffffe0e0ffff000000000000ffffffffffffe0e0ffff000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffffffa0ffff000000000000ffffffffffffffa0ffff000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffffffc0ffffc00000000000ffffffffffffffc0ffffc00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffffe0ffffc00000000000ffffffffffffffe0ffffc00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_112
def pairsG : List (Nat × Nat) := [(16, 48), (16, 80), (32, 48), (32, 96), (64, 80), (64, 96)]
def r1sG : List Nat := [16, 16, 32, 32, 64, 64]
def r2sG : List Nat := [48, 80, 48, 96, 80, 96]
def mpG : Nat := 0x3f
def pool6G : List Nat := [35254171619376]
def xsM : List Nat := roots_112.map (· &&& dom_112)
def goalM : Nat := goal_112 &&& dom_112
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xca5d4b37
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4000400000000000400040000000200000002000000020000000200010001000100010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 113 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_112 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_112 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_112 == dom_112) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_112 goalM u ys) : RunD dom_112 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_112 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_112 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_112 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_112 roots_112 goal_112 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_112 goal_112 := by
    have h0 : isConstB dom_112 goal_112 = false := by decide +kernel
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

end S_112

theorem low_112 : Lower dom_112 roots_112 goal_112 4 := S_112.noCircuit

theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1000100010001000100010001000100, 64, 72)] (by decide +kernel) (by decide +kernel) low_112

namespace S_110
def pairsG : List (Nat × Nat) := [(6, 70), (8, 72), (10, 74), (12, 76), (14, 46), (14, 78), (32, 96), (34, 98), (36, 100), (38, 46), (38, 102), (40, 104), (42, 46), (42, 106), (44, 46), (44, 108), (64, 72), (64, 96), (66, 70), (66, 74), (66, 98), (68, 70), (68, 76), (68, 100)]
def r1sG : List Nat := [6, 8, 10, 12, 14, 14, 32, 34, 36, 38, 38, 40, 42, 42, 44, 44, 64, 64, 66, 66, 66, 68, 68, 68]
def r2sG : List Nat := [70, 72, 74, 76, 46, 78, 96, 98, 100, 46, 102, 104, 46, 106, 46, 108, 72, 96, 70, 74, 98, 70, 76, 100]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [72628537548872, 74827661461574, 72628604657734, 74956409816648]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3ec13632
  | 4, 0 => 0xd0dc501da67ecfbd783a47c2573e838245cebba20d1b220c
  | 5, 0 => 0xf4e039d6a67ecfbda59fed9b938520e75b7c8c2505ba5ed8
  | 6, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2a2a00002a2a00002a2a00002a2b54000001540000015400000154020200000202000002020000020200000000055550000000000005555aaaa000000000000aaaa0000000155000001550000015500000155020000000200000002000000020005555000055550000000000000000
  | 0, 1 => 0x5050000050500000505000005050888800008888000088880000888814140000141400001414000014160200000000000002020000000000000000000000000555500005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | 4, 0, 0 => 0x365905036504326505083654036704065404
  | 5, 0, 0 => 0x36cb05036504836cb536c5056cb40536ba05
  | 6, 0, 0 => 0x36cb05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff9ce00f83e000631ff003f00ffc000fe3f000030ff0000
  | 0, 1 => 0xe0c7391c36b51f38c600060000ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdba9ce49fa3e2456316d002f92ffd06dfe3f005230ffadef
  | 0, 1 => 0xe4d7393c76b51b28c6005610005210
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 7 := by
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

theorem low_110 : Lower dom_110 roots_110 goal_110 7 := S_110.noCircuit

theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x220022002200220022002200220022, 68, 69), (0x300030003000300030003000300030, 65, 69)] (by decide +kernel) (by decide +kernel) low_112

def isoMv_118 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117

namespace S_111
def pairsG : List (Nat × Nat) := [(5, 69), (6, 70), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 76), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 104), (41, 105), (42, 46), (42, 106), (43, 47), (43, 107), (44, 46), (44, 108), (45, 47), (45, 109), (64, 72), (64, 96), (65, 69), (65, 73), (65, 97), (66, 70), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 69), (68, 70), (68, 76), (68, 100)]
def r1sG : List Nat := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15, 15, 32, 33, 34, 35, 36, 37, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 44, 45, 45, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 68]
def r2sG : List Nat := [69, 70, 71, 72, 73, 74, 75, 76, 77, 46, 78, 47, 79, 96, 97, 98, 99, 100, 101, 46, 102, 47, 103, 104, 105, 46, 106, 47, 107, 46, 108, 47, 109, 72, 96, 69, 73, 97, 70, 74, 98, 71, 75, 99, 69, 70, 76, 100]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [73732360921162, 73861260265541, 74831956428870, 42946508376110, 73835037476962, 49543593222190, 47447632332846, 73732428024390, 47344553123886, 74935035643974, 74827577640268, 73732428030022]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 4 => 3
  | 5 => 13
  | 6 => 69
  | 7 => 25
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6ca6b7074647642d4411c61c
  | 5, 0 => 0xf3373692e5c89d27c1034726801b7ec27e7691666e696e6069549b6355784c534bdcd5b73ca125a12b52b7381fdeefca0b4657e1
  | 6, 0 => 0xe2156b58d842899dd4bb51d0d3ebc1eacf1b691fcad3f032c33d4affc2c8eaacc03f0e69b6d2e491b49b1c7db04454caa7424183a60e9a319cc53eab9a4b67f2915b5d1c90b01bad8e9527448a468328887b281584aa63cb820ae9c2735bf56272de74f77149eb6071347ed76fc8dcee6e24c9856cadb89e5f3f1f335e23ec4a5c8c9323551bab095374c16b4f1df9b84e5fee6e4c2160114b6feba84b32e38d4a9106df49064b7e459a9f66417935273d226d743bb6c6f539af9e6038e5260335f5d5c834254caa2721e01d26e999bf1e8b60f91c2ef2491b6d42a21762f5481700baa216518e2d11d6fcd1102117ad0da3eced05052e5e03679b170071c7a9
  | 6, 1 => 0xfdc7a790fb4c14f3ef5b7809e8da52a5e7210da9
  | 7, 0 => 0xfca45aa7ee17d85be50ac2afc853e5fab1606fc2acb924e5a8489e0aa3f1d65796692c988db902a27ef30aa0796ac1ab6f70099964cd9134552177dd459ad3663cb3cd0b2e54f1832c92a79027bad6fd204bc7c71c7fdeee1a971b4c0ff5fcaa0bb7c113
  | 8, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000eeee0000cccc0000cccce0e00000e0e00000c0c00000c0c0e0e00000e0e00000e0e00000e0e0ffff000000000000cccc00000000ffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000e0e00000c0c00000c0c0ffff0000ffff0000000000000000
  | 0, 1 => 0xc0c00000c0c00000c0c00000c0c0f0f00000f0f00000c0c00000c0c0eeee0000eeee0000eeee0000eeeeff00000000000000ff0000000000cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ff000000000000000000f0f00000f0f00000f0f00000f0f0
  | 0, 2 => 0xffff0000ffff1f1f00001f1f00001f1f00001f1ff0e00000f0e00000f0e00000f0e000ff000000ff000000ff000000ffcccc000000000000cccc00000000ffff0000ffff0000cccc0000cccceeee0000eeee0000000000000000f0a00000f0a00000f0a00000f0a0
  | 0, 3 => 0xffff0000aaaa0000aaaa0000aaaaffff0000ff000000ffff000000000f0f00000f0f00000f0f00000f0f00000000ffff000000000000ffffffff0000ffff0000ffff00000000ffff000000000000000000000000cccc0000cccc0000c0c00000c0c03333000033330000333300003333
  | 0, 4 => 0xffaa0000ffaa0000ffaa0000ffaaffff0000aaaa0000ffff0000aaaaf0f00000a0a00000f0f00000a0a0eeaa0000eeaa0000eeaa0000eeaafcfc0000fcfc0000fcfc0000fcfc1111000011110000111100001111ffff0000f0f00000ffff0000f0f0f0f0000000000000f0f000000000
  | 0, 5 => 0xffff0000ffff0000f0f00000f0f0f0f00000f0f00000000000000000ffcc0000ffcc0000ffcc0000ffcccc000000cc000000cc000000cc00cccc0000cccc00000000000000000000000055550000000000005555afaf0000afaf0000afaf0000afafccc00000ccc00000ccc00000ccc0
  | 0, 6 => 0xf0f00000f0f00000f0f000000000cfcf0000cfcf0000cfcf0000cfcf3030000030300000303000003030cccc0000cccc0000cccc00000000aaaa0000aaaa0000ffff0000ffffffff0000aaaa0000000000000000ff000000ff000000f0000000f000ffff0000eeee0000ffff0000eeee
  | 0, 7 => 0xffff0000ff000000ffff0000ff00eaea0000eaea0000eaea0000eaeaffcc0000ffcc0000cccc0000ccccffff000000000000ff0000000000fff00000fff00000f0f00000f0f0ffff0000ffaa0000ffff0000ffaaeeee0000eeee0000aaaa0000aaaa3f3f00003f3f00003f3f00003f3f
  | 0, 8 => 0xffff0000ffff0000ff000000ff00f0000000f0000000f0000000f000ffff0000cccc0000ffff0000ccccffaa0000aaaa0000ffaa0000aaaafaaa0000faaa0000faaa0000faaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x60830040414200406080804
  | 5, 0, 0 => 0x30414c005005c1820a2d400304149005000c10b2c01400304545805000c28b2801400304149805000c1082445400304407805000c10d1c01400210342005182058a0025800304203805
  | 6, 0, 0 => 0xc10b52740300060842814018027042059c00c001821e28e806009818216740300060842516018003042120b00c00182463c5006002058a28700300060840b44018021048058a00c00182102cf806007810816280300042c51d3801801b042058a34c0018210645006
  | 6, 0, 1 => 0xc40a30500300062188b14018003103459400c00b83102c5146000c1081a4c0300600c1081601800304bc58a5cc01083043c5006000c10a30740300069c1081e0180035a2160a00c001821a2ce806005c1821628eb00060841214ad800304205aa00c001881e28a006
  | 6, 0, 2 => 0xe8182102c0300665c182102d800304205b900c001821029c006000c13716280300060858e1401800304d851d00c0010816105006060840b14004b80060840a6a0180030421a0a00c01302102ce00600cc182102c0300069c10830018017069c10816c00182102c0326
  | 6, 0, 3 => 0xc10816008b00060840d3001803f182058a00c00b8304205186000c1087c3c03002e0c1081a2d8000060828b00a0018210f85806000c1087a280300060878a00b98003042068f00c00b83042078a60009e0816280300060840d2401800304205a900c00182762c5006
  | 6, 0, 4 => 0x18210145806000e082102c0300060a008160180030421b0a00c001821a145806
  | 7, 0, 0 => 0xc1081e280303043040b1401d083042058a00e0e202102c5007060840b14700383042058a3a01c182462058a00e001a7042058062e0c10816280380062058a28019f83042058a00e0c1081628c007060840b1400d380060858a3a018182110c58a00f08182102c5007
  | 7, 0, 1 => 0xc108163c5007060841216280383042058a00b9c182102c50056e001821028c006060978816280380060840d16018017060840b14c0c108164c5007
  | 8, 0, 0 => 0x182102c5006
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
  | 0, 0 => 0xff81e799e66000000781e060001807c1f0700001e7980000001ffffe0000001ff801ff8000000781e06fffe00000000
  | 0, 1 => 0x781e06f00000781e060ff99f7ddf770001ff8000000fc01e799e660e3999655955000000000000f001e07e1f87
  | 0, 2 => 0x1fffffffffffe7f83e0f80001e07c1f87fffe007fe00700001e798000fffe1e799e660ff8000000000001e0641f85
  | 0, 3 => 0xe39996559550001ffffe0000ffe1f81e078fffe00001fffffffffffe0000000000000000fc000781e06f03fe1866199
  | 0, 4 => 0xe39ffe55ffd0e39fffff9550001e07e19050e399f655f75ffc1fe7f9fe7f00660822088f001ffffff870001e07e0000
  | 0, 5 => 0xffffe07e1f87f000000000000fc1fff99ffe00001e001e600fc000000000f1c6000006aa0fff9fe5f97d00001e781e66
  | 0, 6 => 0xf001e07e00000ffe1ff9fe7ef001e00601810fc01e7980000e39ffffffff0e38000000000001e0001f800ff9ffffff77
  | 0, 7 => 0x1fffffff80e39997d5f570fc01e799e660001ff800000f001e07e1f870e39fffffffd0ff999655955ffffff87e1f9
  | 0, 8 => 0xffffff801ff80001e0001f800fc1fffffe660e39ffe559550e39f9655fd5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbffdffffff773249aa7c1f073249aa7c1f078925ffffea008925ffffea004493ffa81ff8b249ea7e1f07ffff55d7f5ff
  | 0, 1 => 0x2240aa781e06f249ea7e1f873ff9bf7ddf770001ffa80a002fc0be799e661e3999655955cdb755d7f5f8f249ea7e1f87
  | 0, 2 => 0xaa280a00cdb65583e0f87249ea7c1f87bb6c0057e0070900be798a00ffffffffffff3ff91555d5775209ea6c1f85
  | 0, 3 => 0x9f3dddf7f955cdb7fffffff80db61581e07876da000015ffffffffffffff892555d7e0002fc0be799e66d03f41866199
  | 0, 4 => 0x5ebbffed5ffd9f3dfffffb559209ea7e1b051eb9bf6d5f75ffc9fe7f9fe7c00640822088fb6dffffff878001ea7e0a00
  | 0, 5 => 0xfffffffffffff249405615876fd3fff99ffe0480be281e602fc01451946660c2000004aa1fbf9de5f97d26c0be781e66
  | 0, 6 => 0xf249ea7e1f872ff6bff9fe7ed009400601812fc0be799e661e39bb6d5b559f3d55d7f1554493ffa81ff8bffdffffff77
  | 0, 7 => 0xcdb7fffffff83e79bb7d5f576fd3fff99ffe8925ffffea00f6dbfffe1fffdfbffffffffd3ff99d75dd77ddbf5587e1f9
  | 0, 8 => 0xffffffffffff4001ea281f80afe5fffffe661e39ffed5b555e39fb6d5fd5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 69 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 69 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 69 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 69 then wireAt i else 0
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
  | 5 => 9
  | 6 => 29
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe13d5677cf8fc972c33d4affbea47e5eb97640b693786f146d790af94ab5dc4b421711ef
  | 6, 0 => 0xf51cb83fecdc5c7ce7ae1ed4e6bb5d6cdffc7207d28dd89cd1754b1fcbcf6e03be60d498bc5504e7a82800e3a524069896eaee8e93ec975d8166842f806f17c278edba69752a1b05704ef00d5e5363c95b2ea9d549331d914701a5d141f785613f282cc53506198d29963fd70f75349505d64693
  | 7, 0 => 0xc522ccacc224757bb0028674ad042f43a54a46d99bd5827098d72b3f8d034d138166842f57a7aa6b4ec968ed39b575da36d61ca9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1210000008400000a10000018400000e10041100800004010040140800484020016100800000000085100801000a200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x766543210
  | 6, 0 => 0xb2c2bc6bc66b662222a9a9a229826
  | 7, 0 => 0x2222222222222
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 69 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 69 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 25 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 25 → Z 7 i = true := (range_split z7_0 z7_16)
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

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 68, 69)] (by decide +kernel) (by decide +kernel) low_118

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 68, 69), (0x30303030303030303030303030303030, 65, 69)] (by decide +kernel) (by decide +kernel) low_120

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (8, 72), (10, 74), (12, 76), (14, 46), (14, 78), (16, 48), (16, 80), (18, 50), (18, 82), (20, 52), (20, 84), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 48), (32, 96), (34, 50), (34, 98), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (64, 72), (64, 80), (64, 96), (66, 70), (66, 74), (66, 82), (66, 98), (68, 70), (68, 76), (68, 84), (68, 100)]
def r1sG : List Nat := [6, 8, 10, 12, 14, 14, 16, 16, 18, 18, 20, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 32, 34, 34, 36, 36, 38, 38, 38, 40, 40, 42, 42, 42, 44, 44, 44, 64, 64, 64, 66, 66, 66, 66, 68, 68, 68, 68]
def r2sG : List Nat := [70, 72, 74, 76, 46, 78, 48, 80, 50, 82, 52, 84, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 48, 96, 50, 98, 52, 100, 46, 54, 102, 56, 104, 46, 58, 106, 46, 60, 108, 72, 80, 96, 70, 74, 82, 98, 70, 76, 84, 100]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [72748796626504, 41911438037040, 72697324134470, 72697258586194, 41911404480558, 72731683866694, 48499884446256]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 3
  | 5 => 11
  | 6 => 25
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7e3d943a6c67c0966b915611
  | 5, 0 => 0xe8ed791be549d233e5071ef8d55cd9cbb6832713a6962eab88757fdd72a830375cdc7f9d334865301b031c8f
  | 6, 0 => 0xff280f89eb478e99e9573059d0616469bc4450c1abe7c3929723e79b93a27af190c14e078262d16c7275d9045de9309555be0dc4520e2b324c19e6b83710dbd634efbed12f2285752cc3c1982669a1e0260603dc1d8a736a0794ed70062913b10114de3f
  | 7, 0 => 0xfb022fcecaad8994c9dcc0d1c4b9451aafb03a389f0900429ea5623e9c410ec277c76deb4900c2cb3b20f4e134e3af23297cd64f17d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaa0000000155555555555400015554000155540002a802a802a802a802a802a802a802a8055555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000155555555550155015401540154015402020202020202020202020202020202055555555555555550000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aa54545454545454545454545454545456aaaaaaa80000000000000000000000055555555550055005500550055005500aaaaaaaa8080808000000000000000000000000000000001555555555555555400000002aaaaaaa800000002aaaaaaad5555555555540405555000055550000
  | 0, 2 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b55555555555555555401540154015402aaaaaaaaa802a802aaaaaaaaa802a80555555555050505055555555505050502222222222222222222222222222222355555555010101010101010101010102828282828282828282828282828282844444444444444444444444444444444
  | 0, 3 => 0x2aaaaaaaa22222222aaaaaaaa222222255555555555555555050505050505050aaaaaaaaaaaaaaaa808080808080808155555555010101015555555501010102aaaaaaaa8282828282828282828282855555555555555554444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1105081407314284188205
  | 5, 0, 0 => 0x419640500c2f48140731630500cae48140a20c2f5028832b94071942d50106c0814832840b6028650a5404314205
  | 6, 0, 0 => 0x1061781404195c051c60f4818832e020620ca148194419420620ca10358658852065107183d86585d20620ec5081aa4194206a1065081944196336510658858e32c60d6
  | 6, 0, 1 => 0x328520520d918018832ec206028832854e419420650cb1825b44194206218b18018832e6006
  | 7, 0, 0 => 0x41c60f0310658c12070106585c0ca20cb1801c832c6006b90762c6007a90658c00e0010650814032c609030144196306e90658c00e720cb1801c0419601031065e46007
  | 8, 0, 0 => 0x832c6006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 29
  | 5 => 34
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffff0000000000003fffc0001fe00ff00f8007fffc000000000000ffff00007f803fc03e00001c0c0c0c7ff8000000000
  | 0, 1 => 0xffe01ff00ff07ffff8fcfcfce0000000000000007f803fc03e0000000000000007fffffffffffe0000fffffc0000003fffc0
  | 0, 2 => 0xfe3e0f0f0f1bffff803fc03e001ffffff00fbc07ffffc3c39f0fc633333328000070303031f01c1f0f0f0e43c0e73333335
  | 0, 3 => 0xf1ffffccccd7fff07c3c3c39ffe01c0c0c0c4007ffff03031f01c1f0f0f0e7ff8e73333335
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffff336defffffc0223fe40ff00fa227fffd555504449295ffff02eeffdabfe03f11049c0c0c0c7ffc94aaaaaaf
  | 0, 1 => 0xddc01bf00ff07bbed8fcfcfce889252a000002aaffdabfc03e999252a8080840036b55555507760000aaaabf776defffffe1
  | 0, 2 => 0xee360f0f0f1bffffdabfeabfaabffffff55fbe67ffffd7d79e0f863333332a665b7ab03031f11c9f0f0f0e47c1e73333335
  | 0, 3 => 0x9f9ffffddddd7fffb7ebebebffff6deaeaeafe667ffff57571f99edfaf0f0e7ffdf7bbbbbbf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 30 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 30 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 30 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 30 then wireAt i else 0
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
  | 5 => 25
  | 6 => 61
  | 7 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xed009683ddfcbeaad96531d9cf3184ebca06f55fbbc32437b980684faa9e86b99c410ec29333cc018fe0a6f78f150b1e8cfc79175c9ff3bc58979bae4cb2fb543efde61a35bab07533ba845d275976631c191a851bc741a30f7399d80a9e4fad0517c4e0
  | 6, 0 => 0xf29f43afeb5b560ceabe106fe7bafe93e67bf2ebd5de26c6d53f521ecf097fc5c9c0d1a6c7deb9d6bcd9f177b8e040dcb6958f96b440a0ffaffe837bae5a0ed7a83d884ca419e321a3403be3a05686409f9ab879988d61159466a0058eac80a88ea3d2b88870eb76870511b7767e311274da41bc6806fd8b659ff4e564bb3f0464803cb05e051e6d58dc2370569c1d0c5204903b4f1910f24d2160bd47d0e34d461c086945d0e9943632302c35b99190321fc6b130b9a6972e3c06b329bc49472616285c233de51b1fd30ae51d37a65c194e51961635a51414e06d2411eec1c60f9e98f90bd32a6308e7202204f3b3ee03b9f89f
  | 7, 0 => 0xef1d8f74dd5a9d66be7047f6a95904f9a6db65159eb586be91edaff86b3ea21163fab46e635d6ed160b05f565f44859745cf79b544996c48407e1838317f9f3e2faee1db2ebb9d352cdfff61183a16db14e06d24112cbf7701993be9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x610000010400000a1000003840000121000000000c0002100000000000040100d1100800484020040028800004010300000005000e200161008000000002
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x62888310cc23802628c2520c0010020
  | 6, 0 => 0x310d421cd001684018b2200862d484240348008
  | 6, 1 => 0x4421d0238004011020d60820632340f00100
  | 7, 0 => 0x25295a5295a520024094800b1a569
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 1 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 2 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 25 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 25 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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
def pairsG : List (Nat × Nat) := [(5, 69), (6, 70), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 76), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 48), (16, 80), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (64, 72), (64, 80), (64, 96), (65, 69), (65, 73), (65, 81), (65, 97), (66, 70), (66, 74), (66, 82), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (68, 69), (68, 70), (68, 76), (68, 84), (68, 100)]
def r1sG : List Nat := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 64, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 67, 67, 67, 67, 68, 68, 68, 68, 68]
def r2sG : List Nat := [69, 70, 71, 72, 73, 74, 75, 76, 77, 46, 78, 47, 79, 48, 80, 49, 81, 50, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 48, 96, 49, 97, 50, 98, 51, 99, 52, 100, 53, 101, 46, 54, 102, 47, 55, 103, 56, 104, 57, 105, 46, 58, 106, 47, 59, 107, 46, 60, 108, 47, 61, 109, 72, 80, 96, 69, 73, 81, 97, 70, 74, 82, 98, 71, 75, 83, 99, 69, 70, 76, 84, 100]
def mpG : Nat := 0x7ffffffffffffffffffffffff
def pool6G : List Nat := [73766723924048, 74935052420422, 47447632332846, 45188481438256, 72697340971334, 73852603228232, 49612312698926, 41911438037040, 71593468768849, 49646672431150, 73861260265541, 73835307610210, 74900692682054, 74935035643974, 43015227852846, 47413272600622, 48499901289264, 73801081892947, 41877061587248, 43015227986482, 34218527698992, 73801147500614]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 16
  | 6 => 111
  | 7 => 543
  | 8 => 360
  | 9 => 34
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfe50727ff926575dee06013ee956e9d4e1a92b0bb3bff742ae08ae629f31f4c38f0c6aac895521cc7e2827bf70a729c25187048a47f551633bb0f1770d262676
  | 6, 0 => 0x93da41a393c35d6b91e5426b8fb953138e0c148b8ce2f8cf861802ab84a97bf87e9d6fd57e13a0867dbe984e7d782c7c7aa7367d7a008d9d79f7baa779dd73d6754a81d271d5d9666f30488c6b51192b6765fec862a79e4c5fdecb975ecc84b25bc297b35a9a28ac5a645e02594311d455d385af555ff246533b6f2c51a063ae4fcc1d144fc2e37c4f26c2714ded72124da1b00b4a219f0048599ce0479dd110431ea8aa429a10f4417084373eead9303cb3309936f34edf362483b93606ffe630c3e1532dcd1b852c69c825292a12a52684b6cc24a85cc023b6d04521b6fc1017f6bf5a167f8a5114cba2790ebd72550e71d34b0e5294d8076e9b6e03d0d771
  | 6, 1 => 0xff269b00fe614312fe097982fb51c20afa8213b1fa34493bf75b44eff52c4fddf276b81ff063fc1bebc75e12e876e6f2e540efa2e41ccdc4e043ab3cdfe509fddf4548b4db69d5e4da83b0bad2f73a7ed2b14bd8d2a3806dd285fc9ad2546c31d12d4ba0ced21c77cd64059bcd42de07cae70214c6e64333c59694abc405e489bb0b0970babbaaacb96108cfb77d42edb640615fb44cc998b2a7c5bdb1c02771ada80879ad884170a67a8fc8a3c9a130a2e963509c70aa1197d0bebe
  | 7, 0 => 0x1e0400751df8bd821c71e4881b995e601b291ace1a3cd7d11939f47c18f6745818b820461885cd54187aa23a17bbf6e5179f56e01779615f1749637516aed34e1626646715e1007b14e9bf2214bc4ede14918ffc13f3707213ca8429132f3bae13093ac912adf9cc1247350610f0ded710d0e74110c2f505101329a210042c160f68de4b0e3a65150e262e370bf89b9b0b37ca880ac3c2f00abbba0d0a731c6f0a25bfb809e8b8d7089a90f107b3f6a50703f3cf05d3c34605a057010472b37b0424c20d03b4ae7b03afe778037b898703037fac02b50720027938940223612702225ac902039a1e01f493e501db18260173efe301701e9d013e243700ed5657
  | 7, 1 => 0x365c1b0336269e4a351075923504a780347ab70e346062ab32385ea9315b24cc30e893b330c18748304603d9300cc5472fa77c282fa0901b2f54374e2eff09682e7439782e31ebd12de1a7bd2cc663a72bebff812a7dbc5d29e3487529c92c4f299da08428e73446289969d02831dca627fd4f11274327e327341340272ca4862701554826d21f01265d76572604191425fe02b425b64e9e2559c8a32525f79c251ff9a0246cacb8240b6d202409cb5223a94f69238673892378220f236c03ce234d7525233d998e2304fb0d229214d421be36b520bfad6f20ae55402014f6c61fb56d7a1fb278471fa8382e1f58caf81f3f09f71edcc3e71e22fe391e15127d
  | 7, 2 => 0x58712b43584c301f57b3b76857973c49578f333a566de424563011c75596417f54adaf9554ac18085452cfc05410e65d5374d844523ac7af51feac8751f574195127d96850da0ef2505c8c7950447e7d4fcd1ab84fabcb124f9b58fd4deb255e4d974eeb4d7ce0cc4d6c88044cc6422d4c0247bc4bf834c04b4d97c54afb74aa4a77870c4a256f29498c6bec493c11254800f8fb47b536f446dbfe324642f66b46168c2a44b37bcb436df6ca434e2aa4428bfec1426d23c94234e40241ee1c4e4128b85840ef33fa40adb8bf400fc7a63f8ec7693f3f760b3ec585cf3ea2494b3e53053f3e0eeced3dc122773d45f12b3cf23fa039f0f12a39319ee838fb62d7
  | 7, 3 => 0x786ac26e7708dc6a75cbffee754e146e744c28c073dba2437332ee9472ac70c7720d509e71f2eda571bb6861710571fe708c04e070607915705255ab703e3a6a703d20ac6ff9f4c36f18b6bf6e36c65d6dd17aba6cfe579d6cf2899a6cb6ebe16c5f0b096c30ddd46bc2002f6b5c883c6b34f9f16b12ba756b0090816acca3e36a4db41f6a09992e6946fb2769297754685310e8683535fc67ff72a867f50e07678286006747949566fc8cd366e948406566451d6403b65763e658c1637cb39063686534630a18df61b207b26181971b60d2c7b560c2b5c85fb94ce95e3388f15d1b37b95be1c1aa5bc1c96e5a9addfb5a9269665a1e2c7e5a170aed5970d25d
  | 7, 4 => 0x96c8486895ca15ba93cbe0d29258c1369210642891e919b991d10b0191b217d3917a4b4e9162ab09912e894790faa97290e847ba9063591e8f6d02cd8f5a87fa8ef38f198ebddac68e8f709d8dc931fe8d289ce68cd964bb8cadea3e8be6761c8b6ea78d8a8258948a36db3189f3052f8951777288b31da2880cee86880948ff86a4b7d6861c2e0f853f3a01852758b6851e1c9a8395fa1283337b93828287ca81a4018580ea67357fcfd85c7f570ff07f1a61ac7ebd748f7ea358697e1cc0b37e0913087dadb6747d56409e7d0d2faf7cff4c067c09507f7c06d0a07b9f24317b3cfa317b205a2c7ac0487e79f31e1879decae4796f77757923b56e789f8271
  | 7, 5 => 0xb5663557b54488cab5371cfab4b41887b32dd002b2ab907ab20a6775b13fee63b1108cb0af7f5f1daf750a15adf88a58adcaebecadbefb81adadf519ad4b575dad23050bad166f31acbd1471ac82173dac65e7a8ac132a3daaca58e6aa4ede5da9ff0213a9e134e3a9db4af4a92d2baba833fadca7d8b92da7596435a6eefa16a5ecd2b1a586cc79a56f79faa5577d20a4f850d4a4dddfcfa497090fa49337c9a44775c2a3e62296a36ba4d3a30fcab5a1d49452a1b458e3a0c6f4779f7181e09f56dc099f3780289f3403d49e5a14da9e2701e89d5e80fc9d16fe069cb2a2349c9822559b92527f9b0709fd9a018e79994f0535984822e4971569a296e4dc7b
  | 7, 6 => 0xd045cd86cff07d63cfe00e55cfd519a2cf765337ceb75b5dce9ae0cdce4da72fce26e691cd679067cd2dcdf1cc9c318dcc8bc1fbcc669e25cbaf31f0cb761153cb03894cca3a5173c9505111c945605bc7778c84c61e73d1c56630fac5330afec5186684c3aba13ac39c7124c33a5035c3246cf4c22a4911c1d8c557c1ae50e5c0f11e14c0c99b53bff34b80bfcc71d9bf83f7c1bf40bc43be18fa4fbd9f2fcabd3de92cbcf52ed7bcf1d5a9bcb8b0f6bcb49530bcb4949dbc6486b8bc346a2ebc315068bc21c0afbbe8989fbbd7c7acbbc3745abb34bab4bb144307bace1b3bb9279b05b875425cb77241e9b73dbb3eb6d3c395b6a0808bb5e996d6b5b8f130
  | 7, 7 => 0xee7470cdedb1d2a7ecc37b31ec4c176cec1a55b1eab89a10ea5587dbe9dfdecfe9df6642e9d2a346e984d8d0e8a85c02e8773174e7d97a98e6609b19e5ca3d2be5abbc3ae580e850e49e3efbe485ba91e4205b86e3f14ce3e3d9d697e35afae6e23cc773e0b26669e08e32fbe02fe6a6e02ea024e01c9ac7dfc005fcdea08034de562c78de50faa1dda7b50cdc198727dbbe72bfda89dfb6d9c529f5d9521e35d94d033ad7fe70a0d7a4e8f7d72631afd71006a7d6dbf9d0d545c405d4b3a06fd486754ad40d082cd3e17c61d3c5372bd3bf3db6d39afbadd3462c4fd28a48fcd25c038fd25b286bd1b7c9a9d144a0a0d0f9b3c2d0f91e54d0dc7e4fd0a2f2ec
  | 7, 8 => 0xff0e5f39fef68ba2fe880d49fe097982fe0093cffcec1601fc792c06fc6a6169fbc92630fb5e3d05fb0e9d19faa06856f9b12052f8e60afef8dfb671f8b68fc1f874c9fbf860be5ef85763bff55cc17ef53d71f8f4959a9af48dc47df4694b06f44badfaf447d024f40e2feef30616abf26ec657f05a6807ee9fdb0d
  | 8, 0 => 0x2eeb9d9e2ecb0af82de250752dc2dfc42d9c2f0a2b1fd48528e43b1e28e371b927dc96a0278bc274265163082617efd52603f20d25cf8ed225050bbd24b74147237cdf7522643afd20e76f1520d53b2f20d44a152073dbac1f1de2f31e4a28f41d6cc1251cf51ab41ca7503e1c92f1f71c4397801c21cf931bcad3701a80a4a919056fde15ecdf7b1526407d14e4c63814d87607144d75e4143b447a13e03d4013b0aa6913525e141134d98b100673930ea43b7c0dadfa5a0dac57240c6f7aa80bfe0a830a1fa6d609362f25091c8009090539cd07a8ecb8072f7f9a0703f3cf06e1b52404da4117039fa6b5030285c30207384501701e9d01203cb5011ae94c
  | 8, 1 => 0x5c09abb45bbbe13e5b104e755ad63cb15a659f515a4f1bf4595bcad8587c401156d70d6f56bc14ea566fec935627727b5464510053ad0ab153580fea52f4ce4052d7e4e852c7434052877815527b42665259d3f651b693ab5193eedc5148bef54fd860234ef8d9b44d5b0f1f4c5c6bea4bda97b44b9d19a84b7de22049d14abc485d335647b4076a479eb2bf4750e849454ab35b451c491b43ce3f714210a9cf41a5e610416b83fa4129e34b411db98440bb73743fb6052e3ea9d6383e8e344a3c72e43a3c47a3c838b598033758d8c136703f8936650291360b263135d77e8e34fd8f9434f24128348ca959331bd8e23271372f31aa84b73158e5f730ef0df9
  | 8, 2 => 0x80761e008028538a7f4e6f717f1aac2e7eb1fcf27e64327c7e439ce07dbe67387caee35a7c5b23ec7bc5fc4b7b4f81ea7a915ed17a7d515179fe75a0796de2c778bbf1df789c2ad67824a817781bbe887761408c771805597646b1b375ae762f7546e97a744b2fc67432ac4a7261ed79709f29e07014b70e701382ee6e9f6f316def14606ddf9bf86ddf391b6dc9ac696d7021b169f7689d6990f250698745fb694327da6845dcd7679d2e7c6633c4bb65c297b6655ad61765386bc5650d0185640b0b21632f3cb562e4a8246256236e6252acaa61ba2ea6619d587e61437d3a5ffebdc45fe8db155fdbcaf95e76f40d5e2929975d220a4f5cf92bd15ccd1951
  | 8, 3 => 0xaba938e9ab8d39dcaaf8f363aa2928b5a8836763a87d0737a7451c10a6b6a45ca69ea38aa5979a20a4dddfcfa477a994a44f8f04a22ad984a0580e3aa01ea3699e57715f9d99e6009d7dd3be9d74f3089c8471599b2729919abe4f199a24df759a1f04419a1ae87b99f3538199e605dd999d40fd99563c299953801d9856c76d9838f144980b978697a08bf0973ed5bb9570bdbb94a40e89948b2054924c0e4492251e7690bb5efa9016997d8f0439188d1ef3018c2c63ac8bf8ef468b313f378ab1aaa88a59084f8a31c075887fc3178836d176873a78128679d8ee862c0e788517eb8784554d618366f5eb8335bccb82ef922682bdd06b82912c5381544ac5
  | 8, 4 => 0xda67937eda117184d9997548d92f797bd909a4cbd76b586dd744e4e4d64c5e49d6324223d56e1b5dd3e96be5d395ba5ad2ef3c3dd220727dd1d1994ccfd519a2cf2a06eacee4c0d7cdfdc547cd1d64afcd1adb1fcaa8a944c9a9074bc95ae30ec954b4f9c93813c2c88e04d1c78ef939c665ab70c50d2899c4fea445c4852277c397ce49c28f7a3bc24a4dcbc1162fb5be9151c1bda4d002bcfc50b1bcb08eaabca76cc7ba09eb20b861b16fb7687b7fb7304f88b6b87180b655f301b63c66bbb521d7e2b4c678f3b2de2e72b2aee19fb270e6dfb23cd91ab1b9b89cb1969067b12b8a76b0ba412eaf29480eaf1e1cf4ae5f719fae42d19aad59fbe6ac857047
  | 8, 5 => 0xfea82cddfe9888c1fe2600bafe1aa226fcfd74c7fc53be82fbd7cab9fb8c9ad2fa3b72c5f9eda84ff855826cf7e6fda7f65cc7a3f4e5aef1f4d26aa8f43ab31cf2301733f0ca0198f0c1a738f0144d17efd70c9eefa22a00ef8f5aa1ef463ff4ee573222e945017fe8083267e6b6c017e4fa4eb6e3e7eb29e3db6be9e11b01c6dffc3c88dfdf8bdfdfdbee33dfae7212df333469ded08536dd836026db9cc1d4
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fe2409462d54d50f2cd3d5fe9cd087d4bc56e85b2b777c4cfb398956eb34acaf8ac905a35aa83b7fa904481bd867a875885e9baae6992b6f7475dbbe84328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf124019d9378511f2fca40ebf39420c51f0e906b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffffffffffffffffffff0000000000000000f0e0f0e0f0e0f0e0c0c0c0c0c0c0c0c00000000000000000ffffffffffffffffffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0e0e0e0e0c0c0c0c0c0c0c0c0
  | 0, 1 => 0xffffffffffe0ffe0ff00ff00ff00ff00ffffffffffffe0e0ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccff00ff00ff00ff00cc00cc00cc00cc00e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0cc00cc00ff00ff00cc00cc00ff00ff00
  | 0, 2 => 0xff00ff00ff00ff00ff00ff00ff00ffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000000ffff0000ffff0000ffffccccccccffffffffccccccccffffffffc0c0c0c0f0e0f0e0c0c0c0c0f0e0f0e0ffffffffffffffffffffffff00000000ffffffffffff0000ffff0000ffff0000c0c0c0c0e0e0e0e0c0c0c0c0e0e0e0e0
  | 0, 3 => 0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffffffffffffffffccccccccccccccccccccccccffeeffeeccccccccffeeffeeff00ff0000ff00ffff00ff0000ff00fff0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffffeeeeeeeeccccccccccccccccffffffffffffff00ffffff00ffffff00ccffccffcceecceeccffccffcceeccee
  | 0, 4 => 0xcc00cc00cc00cc00cc00cc00cc00cc00ffffffffaaaaaaaaffffffffaaaaaaaafffffffff0f0f0f0ffffffff000000001f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1fc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0efefefefefefefefcccccccccccccccc0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff000000000000000000000000
  | 0, 5 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffffffccccccccccccccccccccccccf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffff00ff00ff00ff00ff00ff00ffffffffaaaaaaaa0000000000000000ffffffffffffffffcccccccc00000000000000000000000000000000ffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 0, 6 => 0x33333333333333333333333333333333ffeeffeeffeeffeeccccccccccccccccfffffffffffff0f0fffff0f0fffff0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffeeeeeeee000000000000000000000000ffffffffffffffff0000000033333333000000003333333300000000
  | 0, 7 => 0xffffffffffffccccffffccccffffccccfffffffff0a0f0a0fffffffff0a0f0a0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0ffffffffffeeffeecccccccccccccccc00000000111111113333333333333333ffffffffeeeeeeeeffffffffeeeeeeeef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0eeeeeeeeeeeeeeee0000000000000000
  | 0, 8 => 0xccccccccccccccccffffffffeaeaeaeac0c0c0c0c0c0c0c0cccccccc00000000cccccccc00000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a000000000000000003333333333333333ffffffffffffff00ffff0000ffff0000ffffffffe0e0e0e00000000000000000f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0
  | 0, 9 => 0xffffffffffffaaaaffffaaaaffffaaaaffffffffe0e0e0e0e0e0e0e0e0e0e0e0cccccccc33333333cccccccc33333333ff00ff00ff00ff0000ff00ff00ff00ffffffffffff00ff00ffffffffff00ff0000000000eeeeeeee00000000eeeeeeeecccccccccccccccc3333333333333333ffffffff00000000cccccccc00000000
  | 0, 10 => 0xcccccccccccccccccccccccc00000000ff00ff00ff00ff00ff00ff0000000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffffffff0000000000000000ffffffffffffffffffffffffcc00cc00cc00cc00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 0, 11 => 0xcccccccccccccccccc00cc00cc00cc00ff00ff00ffffffff00000000ffffffffcfcfcfcfcccccccccfcfcfcfccccccccff00ff00ff00ff00f000f000f000f000ffffffffeeeeeeeeeeeeeeeeeeeeeeeefffffff0fffffff0fffff0f0fffff0f0ffffff00ffffff00ffff0000ffff0000ffaaffaaffaaffaaffaaffaaffaaffaa
  | 0, 12 => 0xffffffffff00ff00ffffffff00000000ff0fff0fff00ff00ff0fff0fff00ff000000000055555555ffffffffffffffffccccccccccccccccccccccccffffffff00000000555555550000000055555555aaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaafafafafaaaaaaaaafafafafffffffffeeeeeeeeffffffffaaaaaaaa
  | 0, 13 => 0xf0f0f0f0f0f0f0f00000000000000000afafafafafafafaf0000000000000000ffffffffccccccccffffffffccccccccffffffffff00ff000000000000000000fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffaaffaaffffffffffaaffaafffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000
  | 0, 14 => 0xffffffffffffffffffffffffeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffffffffffffffc0c0c0c0c0c0c0c0ffffffffaaaaaaaaffaaffaaaaaaaaaa3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ffafafafaaaaaaaaafafafafaaaaaaaaa0f0f0f0f0f0f0f0f0f0f0f0f00000000ffff0000ffffff00ffff0000ffffff00
  | 0, 15 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0f000f000f000f000f000f000f000f000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaf3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffffff0fff0fffffffffff0fff0ffaaffaaaaaaaaaaffaaffaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0
  | 1, 0 => 0xf0f0f0f0f0f0f0f0ffaaffaaffaaffaafffffffffffffffffffffffffff0fff0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffffffffffff00ff00ff00ff00c0c0c0c0c0c0c0c0ccccccccccccccccafafafafafafafafafafafafafafafaf
  | 1, 1 => 0x33333333333333333030303030303030f000f000ff00ff00f000f000ff00ff0000550055005500550055005500550055cfcfcfcfcfcfcfcfccccccccccccccccff00ff00ff00ff000000000000000000ffffffffffaaffaa0000000000000000ffffffffeeaaeeaaffffffffeeaaeeaaf0f0f0f0f0f0f0f0ffffffffffffffff
  | 1, 2 => 0xffffffffeeeeeeeeffffffff00000000f0f0f0f0f0f0f0f0f000f000f000f000faaafaaafaaafaaafaaafaaafaaafaaaffffffffffaaffaaffaaffaaffaaffaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc000000000000000000ff00ff00ff00fffff0fff0fff0fff0f0f0f0f0f0f0f0f0ffaaffaaffaaffaa0000000000000000
  | 1, 3 => 0xffffffffaaaaaaaaf0f0f0f0a0a0a0a0eeeeeeeeeeeeeeeeffffffffffffffffffffffffeaeaeaeaffffffffeaeaeaeaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa33333333222222223333333322222222aaffaaffaaaaaaaaaaffaaffaaaaaaaaffffffffeeeeeeeeaaaaaaaaaaaaaaaaffeeffeeffeeffeeffeeffeeffeeffee
  | 1, 4 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffccffccffccffccccccccccccccccccccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffffffc0c0c0c0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000f0f0f0f0f0f0f0f0f0f0f0fffccffccffccffccffccffccffccffcceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa
  | 1, 5 => 0xcccccccccccccccc0000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0ff00ff00aa00aa00ff00ff00aa00aa000000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaaffffffccffffffccffffccccffffcccc00000000555555555555555555555555
  | 1, 6 => 0x111111111111111111111111111111113030303030303030303030303030303000ff00ff00aa00aa00ff00ff00aa00aaafafafafafafafafaaaaaaaaaaaaaaaaccffccffccccccccccffccffccccccccaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00ff55ff55ff00ff00ff55ff5500000000111111110000000011111111
  | 1, 7 => 0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeebbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaff33ff33ff00ff00ff33ff33ff00ff00ccccccccccccccccccffccffccffccffcc00cc00cccccccccc00cc00ccccccccafafafafaaaaaaaaafafafafaaaaaaaaffffffffffaaffaaaaaaaaaaaaaaaaaaf000f000f0f0f0f0f000f000f0f0f0f0
  | 1, 8 => 0x33333333333333333300330033003300ffffffffffaaffaaffffffffaaaaaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffaaaaaaaacccccccc88888888cccccccccccccccccccccccc88888888ffffffffffccffccffffffffffccffcc0f0f0f0f0f0f0f0f0f000f000f000f0011111111111111110000000000000000
  | 1, 9 => 0xf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffffff00000000f0f0f0f000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaff00ff00ff00ff00ff33ff33ff33ff33f0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffffaaaaaaaaff00ff00aa00aa0000000000f0f0f0f000000000f0f0f0f0
  | 1, 10 => 0xffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0ff0f0f0f000000000f0f0f0f000000000ffffffff00000000ff00ff0000000000aaaaaaaaaaaaaaaafafafafafafafafaffffffaaffffffaaffffaaaaffffaaaa00000000ffaaffaa00000000ffaaffaaccccccccddddddddccccccccdddddddd
  | 1, 11 => 0xcccccccccfcfcfcfcccccccccfcfcfcff0f0f0f0fff0fff0f0f0f0f0fff0fff000000000555555550000000000000000000000000055005500000000005500550f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f000000000000000000550055005500550000000000000000ffffffffaaaaaaaaeeeeeeeeaaaaaaaa
  | 1, 12 => 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000ff00ff00000000ffffffffff00ff0000000000ff00ff0000000000ffffffffffaaffaaffffffff00000000ffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ccccccccc0c0c0c0c0c0c0c0c0c0c0c0
  | 1, 13 => 0xffffffffffaaffaaff00ff00ff00ff00fffffffffaaafaaafffffffffaaafaaaff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00000000ff000000ff0000ffff0000ffffffffffffffccffcccccccccccccccccccccccccccccccccccfcfcfcfcfcfcfcffffffffffcfcfcfcfffffffffcfcfcfc
  | 1, 14 => 0xccccccccc8c8c8c8ccccccccc8c8c8c8f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f00000000cccccccc00000000ccccccccaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbcccccccc88888888cccccccc88888888ff00ff00ff00ff00ff00ff00fffffffffffffffffafafafafffffffffafafafa
  | 1, 15 => 0xccccccccccccccccfffffffffffffffff0f0f0f0fffffffff0f0f0f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff3333333333333333333333330000000000000000000000000f0f0f0f0f0f0f0fffffffffffffffffff00ff000000000000ff00ff00ff00ff00cc00cc00cc00ccffffffffcccccccc0000000000000000
  | 2, 0 => 0xc0c0c0c0ccccccccc0c0c0c0cccccccc00ff00ff00ff00ff00ff00ff00000000ffffffffffffffffe0e0e0e0e0e0e0e000000000333333333333333333333333aaaaaaaaaaaaaaaaafafafafafafafafffffffffe0e0e0e0ffffffffe0e0e0e00000000000ff00ff0000000000ff00ff00000000333333330000000033333333
  | 2, 1 => 0xffffffffffeeffeeffffffffffeeffeeffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ccccccccffccffccccccccccffccffccff00ff00ff00ff00ff00ff00aa00aa0033333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00
  | 2, 2 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0000ff00ff00ff00ff0000000000000000ffffffffccccccccffffffff000000000f0f0f0f000000000f0f0f0f0000000000ff00ff0000000000ff00ff0000000000ff00ff00ff00ff00f000f000f000f0
  | 2, 3 => 0xfffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffffffffffffffffaaffaaffaaffaaffffffffffffffffffccffccffccffccfffffffff000f000fffffffff000f000ffffffffcc00cc00ffffffffcc00cc00fffffffffffffffffcfcfcfcfcfcfcfc33333333333333330000000000000000
  | 2, 4 => 0xffffffffffffffffffffffffccccccccfffffffffffffffff000f000f000f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x80213038194001208804120c50001006020082940002008400e06500008120b03819406020782418066018081e0d0601980002008140e065018380209060198060e00834180660001006020482d40002008000e06500008020a0381940002048200e06500010060200815400040180802005
  | 6, 0, 0 => 0x802090f01c0cc001309404011181980003010043c24033000241100834461660000c0401110840cc000900802090608180003010043e1e0330000401068740e06600008380d060580cc000200c04010d8318000001808120b03280006020086800066000483211068302cc00018081a180b819800120083418160ab0000401048500e066
  | 6, 0, 1 => 0xc042c048300cc0001808021e050198000401808022f11b0002411008345c166000482201068a018c00010045a0c0b01980012088b01a0c0b30000401060900e0660000c04010001856c00018080209150198001100834181614b00004010f8300e0660000c2201048300cc000180802090a01980002068a0160703300004010489c0e066
  | 6, 0, 2 => 0xe80602008e40cc00010041a1e038e18000401808120c0bb000080301004123760001006020083434c00010041a3603819800121a844020c0b300006020086c3c0660000802281a01c0cc0009044020d060cd80003010041a1e193000620200834181660000c0401048c00cc00018080209170198001208804181610b0000602068682e066
  | 6, 0, 3 => 0x1006020091046c0301004120c03105c00030100412430330002442008341816601808020d0601882e000200c0401140e58000301004802e03300000030100414065000487e11008342cc0001808020d11019800260180802000330007c030100446066000100602008f418c0001004360c0381980003010041a3c03300006020083476066
  | 6, 0, 4 => 0x8020d268580cc001d00c040d0581980003010041a180330000602068302c4c60000c04090f05c0cc002580c0409138198000200834284a03300004011788c0e0660000c04010685892c00018080209240198000401808020923b00006020086842066000000602008000ca0001808020d2301980002068a0100703300008030100412456
  | 6, 0, 5 => 0xc04090f02c0cc00010041a0c0b1498000401808021f063000060200824a20660000c04010690c70c000102418170381980004018081a2805b00008030100412276000000602008140ca0001808020c0b14180002008246e070330004c12088041a0c6000100602008243cc00010041a1a038198001227844020d06300006020093818066
  | 6, 0, 6 => 0x200c0401068d9800120883418160bb000060200834340660000802092281c0cc0009044020d0b0dd8001208960020d06300004012208c0e0660004822010695c2cc0009044ac0d0605980002008a0720703300024110095418166000100401048300ec00090440254060598000401808020c123000080301004a6236
  | 7, 0, 0 => 0xc0401068243c06700098060200834be06700008020d06058bc06700010060200830721670000c04012e85842067000081a230b05c0e06700098060206830160670000c0401068a09006700010060200834a60c70001006020083450477000000602008246e066000081a5c060580e0670000c04010696c180670000c042c068302c0670000cb459008302c067000e806020083042067
  | 7, 0, 1 => 0xe80602008344e067000100602009541816700194060200834180670000c040d140782e0670000c0401069902c0670000c040106084c60670012c0602068a04e0670000c9e110083418067000e80602008343c06700008020d061880e0670000c040106830c206700010060200950181670000c0401068b82c067000000602048302e06600180060200834180670009806020091046067
  | 7, 0, 2 => 0x1a80602068302e0670000c040106058e20670001006022b03418167001c0020d060580e0670000802230b01c0c6f70000c0401068300c6e7001b406020082418067000480401068302c6c7000081a0c040580e0670009806023580446067001a80602008346e06700098061100834180670000c0401348302c6870004804012a0302c20700010ce0200834181670000c0466068302c067
  | 7, 0, 3 => 0xe806020087c18067000480456068302c207001dc2402008341816700000080301004120c60000c0401069d8ea0670000c0474008341806700008020d220300e06700098060200834e606700008020d0601c0c2b7000100602008a0182170001004010688c2c077000100659008341816700010060200834ae1670000c040106868180670004804012a8302c207000080272068300e067
  | 7, 0, 4 => 0x8020d140dc0e0670000c04012a88c2c06700008020d062000e067001ec06022e0302c06700010060200834501e700098060200834fe0670004804010695c2c207000100602359f81816700008020d3e8300e06700010060200834183870000c04013e0586e06700008020d048300e067001ec06022c00446067001e806020088c2c0670001006023c8041a0c7000980602009e018067
  | 7, 0, 5 => 0x1006020083450277002240602008341806700220060200a1c18167000480401068586e20700218060200834180670004804580083418207000e80401068300e0670000c0401428302c06700210080301004182170020c060200834180670000c0401069d83c06700098060216034180670000c04820082418067000000602008a0720660001006020083502167001ec0602118582e067
  | 7, 0, 6 => 0x602008248a0660012c06020697c2c06700010060200834188d70000818161085c0e06700010d403010041a0c7000000602009104606600048040d060582e207000980602068dc2e067000980602008345c0670000802161b8840e06700008b001060840e0670000c040106a302c067001b406020682c2c06700009040d060580e8b72580c0401068300c8a8000081a280605c0e067
  | 7, 0, 7 => 0xc040106831340670000c040106831320670000c0498008343c0670025c06020083418067000080296060580e0670000c040d1407816067000080295068300e0670000c04941603418067000080293118580e0670000c040d06059248b700098060200a441806700008020d0601c0c9070000c0401068591e067000081a8e060580e0670000c22012a8302c0670000c0401068a0a2067
  | 7, 0, 8 => 0x9420d138580e067001a8060200834460670000c04010687940067001ec06020082418067000104c03010041a37700008020d3b0300e0670000c040106a7c18067002780803010041a0c700274060200834460670000c2201068586e0670000c2258008341806700010060200835380c7000100401068a018077001ec0602009101806700010f60301004461670000c04010683136067
  | 7, 0, 9 => 0x10060200834be16700098060200a9c42067002100802008341807700010060206830161670000c04012a8b82c0670000c04012a8a01806700008020d530580e0670000c0401048300e067000980602008354a0670000c040106a902c067000104c0301034181770000c0401068314606700010040106058420770000c042c2a8302c0670000c040106059440670000c220d060582e067
  | 7, 0, 10 => 0xc042c068586e0670000c04581603418067000980602008343caf7000093001068300e06700008020d141140e067000984a02008341806700008020d570580e067001a8060256834180670000c040d0605958067002ac0803010041a0c70000c040155034180670000d5259008342c0670009806020087c1806700008020d538580e0670000c040106831500670000c020d060582a067
  | 7, 0, 11 => 0x9806020688c2e06700008020d140500e067000100611008341816700098060206970180670000802230b0840e0670000c0458008345c0670000c0401062d0420670000c040106acc2c0670000c04012a830660670004804010688c2c2070000c0401068300c8a700010060200835640c70000c04b100834180670000c040106831600670000c3211068302c06700008020d1408c0e067
  | 7, 0, 12 => 0xc0401068cc6e067002100602008346e0670001006020083418b7700008020d0b2d80e0670000c04011407842067000482201068302c207000100602008342c737000e8060200824180670000c0401348241806700008020d062800e0670000c04010685886af70000c040d170582e0670000c0401069742c06700010060200834ec2370000c0401068316a0670001006023580446167
  | 7, 0, 13 => 0x9806020088c0c6f700008020d5d8580e067000000602068a016066000000602008244e06600220080301004461670000c0401048300c2070000c0401068780c387000100602008310021700010060200834fe1670000c040d060cc2e06700008020c1c8580e067002100602068302e0670000c0401062e8420670000c04010683172067000000602008243c0660000802b8060580e067
  | 7, 0, 14 => 0xc040106059820670000c0401068300cc07000e8da02008348a067000104c03010041a237000482201068302c06700008020d062fc0e06700008020d06058522070000c22010688c2c0670001006022c0041a3770000c0401068317c0670000c0401068300c3270000c04bd068302c067000080254060580e0670000c040106af02c067001a8060200830420670001006021603418167
  | 7, 0, 15 => 0x8ac0d060580e06700010060200a4418167000100602008a0120c70000c04010683188067000980602008358606700048042c068302c2070030806020689c2c067001ec0602008a0460670000006020087c180660004806110083418167000080255060580e067000100602008345e0c7000100602068586e177000100602008345c167001ec060200ab82c0670001006022c03418177
  | 7, 1, 0 => 0x80269060580e6f70000c0401650302c0670000c04010487818067000100602008341833700098060241034188b70000c04016483418067000080228060840e0670000802230b01d9006700164020d060580e06700008020d2b8580e06700000060200830480660000c0401068598e0670031806020083418067000480401068b82c207000480401068a0182070000c04016282418067
  | 7, 1, 1 => 0x98060200a4c46067000480401068306620700008020d140780e0670001006020083418cc70012c0602008241806700008d67e060580e06700008020d0601c0c387000980602060842e06700008f201068300e06700048042c068302c0670000c042c0688c2c0670000c0482068302c6c7000000401048300e0660004804010605842207000980602008dc420670000c04cb068302c067
  | 7, 1, 2 => 0x12c04d4068302c06700010060200b4c1a0c70000da4590083418067000110603010041a0c700008020d0601da2067000100602008354a1670000c040106b40180670000c222c068302c0670000c0401068a02806700008020d1409c0e06700098060200a58180670000c040d062682e0670000c0401678302c0670000c0401068dd360670000c0401670302c067001ec0401668302c067
  | 7, 1, 3 => 0xc22010605842067000000602008346c0660000c049400834180670019c0482068302c0670000c04010688c660670000c040106b60180670000dae01068302c06700210060200834460670000c2201068b82c06700008020d062340e0670000c2201068a0180670000802d506059ac06700010060200a9c2c217001ec4c0200b5418067001a80401068300e067002180803010041a0c7
  | 7, 1, 4 => 0xf8060200834180670000c0401118580cda70001006020688c2c17700010060206970181670000c220106830660670000c0401068680c2b7001b44c02008348a067001ec0401118580e067000980602008354c0670000c0401068dc0c2b70001006022c0041a2370000cb282068302c0670000c0401068300cd97000104c0301004182170000c0401068a054067000980602508344e067
  | 7, 1, 5 => 0xc040106b7c2c0670000802de060580e0670000c0401068300cdd7000980602008355c067000000602008343c3860000c04012a8302c0670000c04010696c5c0670000c042c068b82c0670000c042c068a0180670000c040106831b80670000c6a11008302c067000980401068dc0e0670000c040106059b6067000980602008354e06700008020d4e0300e0670000c040d0605c0c2b7
  | 7, 1, 6 => 0x6020086c180660039006020083418067000081a0c058580e0670038c060200834182b700008020d06059c4e17000e80602068302e06700000241100834181660000c0401068a0600670000c0401068796e0670000c042c06058420670000c0401068a05c0670000c040d598582e067000e80602008346e0670000c04012ab802c0670000c0401118580c68700098040d0605c0e067
  | 7, 1, 7 => 0x3a006020088c2c067000100602738041a0c700010060200834182b70012c06024b0302c067000100602009c81a0c700008020d06059cc0670000c0401068dcc60670000c042c06830660670001006020088c2c6f70000c0401068a0ea0670000c0401170584206700008020d2f8580e0670012c4c0272834180670000c040106831680670000c040d0605d6a0670009806020088c42067
  | 7, 1, 8 => 0x3b8060200834180670000c0401060cc420670000c040106af86e06700010060200834120c7002100602008304206700044020d060580e0670000c04bd068586e067003b4060276034181670000c020d06059d60670000c046606058420670000c040106ba82c067000980602008356c0670000c0401068b8660670000c040106ba42c0670000c040d0605cc606700010060200834880c7
  | 7, 1, 9 => 0x98060200950180670000c04f1068302c067002740602008341806700010060200834503770001006020083418807003c0060200910180670000c0401140243c06700008020d3b08c0e0670000c04ef00834180670000c0401068317406700008d601118580e0670009806020083072067000104c02008341807700318ce0200834180670000c0401060840c6e700010060200834fa0c7
  | 7, 1, 10 => 0x8020d3f8580e0670000c04010688c0c2b700098ce0200834180670001006020605842177000980602009541806700008020d0a059e8067000100602008586e21700008020d062dc0e0670001006022c00418217000100602068a01817700008020d0601c9406700008020d0b1cc0e0670000c040106831e60670000c7e11008342c067000107403010041a0c7000e8060200835e4067
  | 7, 1, 11 => 0x210080301034181770000c04013e0302c06700008b001068dc0e067001ec06020088c2c06700048060200834182b700010060200a541a0c700098060200835ee06700008580d060580e0670009806022b0341806700010060200a4c461670000c04017b0302c0670000c04f5068302c0670001006020083418907002100803010041a377000100602008341863700008020c400840e067
  | 7, 1, 12 => 0x8020d178300e067000081a161b85c0e06700008020d170580e067000980602009a4186f700008b00d0605c0e067001b406020087c180670000c8401068302c0670000c0401068782cf870009406020088c2c06700008020c1a0580e0670009804010688c0e0670000c04ca060582e06700010060200a5818167000980659008341806700098060200834ae0670000c04014605842067
  | 7, 1, 13 => 0x1ec0602009d8460670000c040106831fa067000100602508344e1670000c040106859f806700010060200834ec0c7000080291060580e0670000c040106059f66f7000980602359f818067000080228048300e06700098060200834340670012c04fa068302c06700010f60200b54181670000c040d06059f2067000e8060200834460670027806020083418067000e80602008348a067
  | 7, 1, 14 => 0xc04010683206067001e806023f0302c067004080602008341806700009ca0d0605a02067002ac06020083418067001ec060200858e606700010da02008348a167000100602008354c167001b40602008e42c0670000c04010688cc606700008020d060cc0e067002100401068300e06700008020d2285a00067003fc0602008348e1670000802fe06059900670001006020082418067
  | 7, 1, 15 => 0x100602008345023700010040d060582e0770001006024c0041a0c70001006020083450457000100602008355c1670000c040d0605a0c0670040806020082418067001a8960272834180670000c04018282418067000100401068586e077000100458008341807700008020d063300e067000100602008354e1670000c04010685a080670000c0401068a086067000000602008bc46066
  | 7, 2, 0 => 0xc04010685a140670000c0455060582e0670001006020083418a070000a120d0605a1006700008020d838580e067001ec0602008bc180670000c04012a8586e06700010960272834181670000802a70b0840e0670000c0401060840c2b70000c045800954180670001006020088c2c2170000c040111859ac067001ec4c03010044606700008020d528580e0670000c04011407872067
  | 7, 2, 1 => 0xc040d0605a200670022006020088c2c06700008b0010688c0e0670000006020083434066000100602008342cb670043c060200834180670043a1a02008341816700008020d860580e067000980401060840e0670009806028583418067002100803010041a23700008020d0f0580eaf7001b40401069202c06700098240200834182070004806020082418067
  | 8, 0, 0 => 0x10041a0c0b01c0caf8010041a0c0b05c0e06801808020d0605a220681300c040106831e40680180802d4068302c0680000c0401068bc180670000c040d0b0dc2e0670000c0401068b82c0670000c0458068302e067000980602008344606725808020d060580e0680000c0458008346e06701808020d0a0302c0680000c042c068302c06701808020d06059c4068010041a0c138580e068
  | 8, 0, 1 => 0x3680c040d060582e0680200c0401068302c2183680c0401068586e06801808020d06059ac0683680c045800834180683d89806020083418068010041ad5060580e06802048060200834181680000c0401068306606700210060200834180677f80c0401068302c06801284020d060580e0680200c04010688c2c06801808020d060a82c0680000c0401488302c0670000c04011402418067
  | 8, 0, 2 => 0xc040106a942c0672580c0482068302c06801808020d06058600684400c0401068302c068000100602068302c17701808020d170302c06801808020d0605a240681300c0401068304606801809040d060580c8b8000100602008342c3770001006022c0041a0c701808d601348302c0683d80c04013f0302c0681300c0401068308a0680000c040106831980671300c0401068300e068
  | 8, 0, 3 => 0x9806020083042067021b4060200834181688700c0401068302c0680000c0401068782caf701808026906ab82c06801808020d0605a0006801809040d060582e0680900c04010688c2c0681300c040172834180680000c040153858420671300c0401069101806801808020d061d42c0680200e1a0200834181681300c0401068300c2b8018090401068586e06801808b0820083418068
  | 8, 0, 4 => 0x1300c0401068300c2081300c040106830c60680200c0401060584206801808020d06059f6068010041a0c0b01c0c6f80200c0401068302c3780200c040106a1c181680000c040d118582e0670000c040d2e0302c0673d80c04016a8302c0681300c046b00834180680200c0401068a0180681d098060200834180680000c045800834460671300c040134834180688980c0401068302c068
  | 8, 0, 5 => 0x7680c0401068302c0680000c0401118580c6f701808020d0b0dc0e06801808b001068300e0683d80c040d060582e068018080255068302c0683680c04010688c2c0686100c0401068302c0683680c0401069142c0683d80c0401068586e06801808020d06058520683d80c045800834180683d00c0401068302c06842010060200834180680200c0482008341816801808020d060580d148
  | 8, 0, 6 => 0xc0401069f41806701005260d060580e0680180904010697c2c0680000c040106824180672580c04e5068302c0680180802fa068302c0681300c040106878180681300c0401069f8180688b00c0401068302c0688a80c0401068302c0680900c0401068a0180680000c040106910180670000c0401068300c2b70001006020083446167018081a0c0b05c0e0680000c04013903418067
  | 8, 0, 7 => 0xc04010b0dc420670000c04580083042067021ec06020083418168018080255060580c2080000c0482068302c8b70000c040d140302e0672589806020083418068000e8060200834180671300c0401068304e06801808020d060580c6c80000c0401068a06e0670000c040106831000671300c0401068300c8b80180904010688c2c068000980401068300e0670900c04010605842068
  | 8, 0, 8 => 0xc04014988c2c0670000c0401068300c9070200c0401068308a16801808d20d060582e0680000c040106830c60671300c0401068300caf801808020d668302c0680200c0401068302c0783b80c0401068302c0680000c040c0b0842e0671300c0401068302e068018080269068586e06801808b001348341806802008020d060580e06801808020d0605886068018081a0c0b05e22068
  | 8, 0, 9 => 0x8b80c04010688c2c0683680c040106058420683380c0401068302c068001ec04016a8302c067018081a0c0b05c0c2081300c040106b541806801808020d0b0dc0c20801808020c0b0840cda801808b001068300c2083680c0401068a0180680000c04014b0302c067010041a0c0b01c0ce181300c04a100834180680000c04014a8341806701808021e060e42c0680200c04010683046168
  | 8, 0, 10 => 0x1808020d061202c0680200c0401068308e168018090401068a0180680200c0401348341816809008020d060580e0683680c0401068782c06801808020d118580e068000100602008302c21701808020d060580d1880000c04a10689c2c067018080269060580c6f80000c0401069d81806701808020d0b0dc6006800010060200834500c73d80c04010688c2c0680200c04017283418168
  | 8, 0, 11 => 0x8020d0b0dc0e06700008b001068300e06701424020d060580e0680000c040106a9c2c06701808020d0f0586e06801808b0010687818068018080319068302c0680180904010605842068002100803010041a0c73680c04010689c2c0682580c040d3f0302c0680200c046b00834181687f81006020083418168001b40401069142c0670000c040106a982c067010041a0c0b0840e068
  | 8, 0, 12 => 0xc040111858420672580c040d060582e06844010060200834181680200c040176034181688d00c0401068302c068018085801068302c0682580c0401068586e0682580c045800834180680000c0401068a046067000081a0c0b05c0e0670000c049800834180670200c0401068302c2080000c0401068a08a0670000c040106ab82c067018081a1e060582e0682580c040d0609c2c068
  | 8, 0, 13 => 0x1808020d118580c2080200c0401069f8181681300c0401568341806887010060200834181683512c060200834180680000c0401068596c0673d80c0401068a01806836808020d060580e068018081a0c0b05c0d1488d80c0401068302c06801808020d0605a020680000c040106831400670180802690688c2c0681300c0401068300c6f83d80c0401069fc2c0680012c04e5068302c067
  | 8, 0, 14 => 0xc04012a0302c0670200c0401068304e168010041a0c0b01d900680900c0401068302c20835098060200834180680200c0401068302c8b801808020d140300e0683d80c040106058420680000c0401060e42c067000100401068302c0770180a3801068302c068010041a0c0b0dc0e068780980602008341806801808020d060580ce1809008020d060580c2080200c04010687818168
  | 8, 0, 15 => 0x1808020d06059240680000c0456068302c067018081a1e0602c2c06871898060200834180681300c040149834180680200c0401068302caf801005fc0d060580e0680019c0401068302c0670200c0401068302c17801808020d061442c0680000c04012a8302c06701808020d3a88c2c06801844020d060580c20801208020d060580e06801808020c0b0840e0680212c06020083418168
  | 8, 1, 0 => 0x2580c04010688c2c0680000c0479008341806702098060200834180681d00c0401068a0180680180a1201068302c06800000060200824180667681006020083418168018080269068a0180680000c0401348302c6f70200c040106b54181680000c0401140304206700008020d118580e0670000cb201068302c0670000c04010695c2c06701808020d0f08c2c0680200c04a10083418168
  | 8, 1, 1 => 0x10041a0c0b01e10068001a80602008341806701808020c0b0840c20801808020d060580cda83d808020d060580e0680000c0401068a04e06701808020d170580c20801808020d140300c20801c340401068302c0681d1b4060200834180680000c0401068a03c06701808580d060580c20801808026906058420680000c046b3f0302c0670000c0401068300c387258480401068302c068
  | 8, 1, 2 => 0x1300c04010683042068010041a14060580e068010041a0c0b3880e068130480602008341806801808020d628a0180680180a3e01068302c06801808020d060cc0c20801808020d8f0302c0683500c0458008341806801808020d060580c688010041a0c118580e06801808020c0b08624068010041a0c228580e0680180a3a58008341806801808020d0b0dc0d1880000c0401068311a067
  | 8, 1, 3 => 0x180802fe068302c068000980602068302e0672580c0401068a01806800008020c0b0840e0670180904014b0302c06801808021e06058420687400c0401068302c068000480401068302c207000980602008346e067010041a0c0b01de80680000c040106a701806700008020d140300e0670200c0401068302c6f801005ca0d060580e06801808020d1407818068001ec06020088c2c067
  | 8, 1, 4 => 0xc2201068302c0673d80c04010608c2c0683689806020083418068010041a0c0b01c0c2080900c04012a0302c06801808020d060580cf880200c040d060582e0680000c04010697c2c0670200c0401068586e0680000c040d0602c2c06701808d20d2e0302c0680200c045800834180682580c04010605842068011ac020d060580e06801808020d900302c06801004d20d060580e068
  | 8, 1, 5 => 0x900c0401068586e0680900c045800834180680000c0401068316e0671300c048200834180680000c040106858e60670900c04010695c2c068018094201068782c0681280c0401068302c0680900c0456068302c06801808020d0f0580caf80000c0401069d8460670000c046b0088c2c067000104c03010041a0c71300c0401068306e0688b80c0401068302c0680200c04014983418168
  | 8, 1, 6 => 0x10041a0c0b01c0c8b80000c040106200420670000c0401069fc2c0670900c040d060582e0689080c0401068302c0683d80c0401348302c068010041a1e060580e068010041a7e060580e068
  | 9, 0, 0 => 0x1808020d6a8302c068018094201068302c06801808020d060580caf801808020d060582e0682580c0401068302c06801808020d0609c2c06801808020d060580c8b800008020d060580e06701808020d0f0302c06801808020d3f0302c06801808020d060580c20801808d601068302c068018080269068302c0680000c040106058420670000c0401068a0180670180802e5068302c068
  | 9, 0, 1 => 0x1808020d060580e0683d80c0401068302c0680000c04010688c2c067018090401068302c068000100602008341816701808020d060586e0683680c0401068302c0680000c040d060582e0670000c0401068586e0670000c0458008341806701808020d06058420680900c0401068302c0680200c0401068302c0680009806020083418067018080293068302c06801808020d060580c6f8
  | 9, 0, 2 => 0x1808020d0608c2c06801808020d061142c068
  | 10, 0, 0 => 0xc0401068302c067
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 58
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
  | 0, 0 => 0xfffff000000003fffffffffffffffe00000000000000000000000000003f000f000f000f03000007fffffffffffffffffff00000ffffffffc0000000000000000000000007fffffff800000003fffc0000ffff0000ffc0000000007e001e001e001e06
  | 0, 1 => 0xffff00003fffc0003ff000000000000007fffffff8003e0003f003ff00ff00ff00fc383fc001f87e1e1e1e1e1e1e660000003f000003c3c00003cc0000000001f800780078007818000038003fc00fc00fc00f838000001f800001fffe0001ff8
  | 0, 2 => 0xfffff0000ffffc0003fffc00e0f0f1c719c666666666666557fffffffffffff00000000ffffffff81f87e1e1fffffffffff000000000fc003fc03f003f0ffffffffffffff8000000000000000000000000ffffffff0000000000007e001f801f801f07
  | 0, 3 => 0xfc00ffc03f003f003e0fffffe07e1f8787878787879981ffe00fc3f0f0fffffcfcffffffffffff800000001fffe00700000fc00ff003fc03f003f0e0fff007e1f87878787878799800003fffc0000ffffffffffc03ffc01f87ffffe1e1f9f9e67
  | 0, 4 => 0x3f000003c3c00003cc00f0f1ffffffffe66666666557e0003ffffffff000000000007ffff8fff807fe07fe07fe0f8000000000fc003c003c003c0c0fffe07e1f8787878787879981fffc0ffc00ff00ff00ff03c0000000000000000000000000
  | 0, 5 => 0xfc00e3003fc033003f0a0ff0007e1f8787878787879981fffff003ff0000ff00ff03c000007fff80001fffe0001ff80787800000000000000000001ffffe07e1f8780000000000000000000000000fffffffffff83ffc71fe7f9f9f9f9f9f9f77
  | 0, 6 => 0xf807ffc0f03c3c3c3c3c3c3320fff007e1f87878787878799be0003f003ff00fffffffffc3fc00000007e001fe01fe01f8707878e38ce3333333333332aa0fff000000000000000000003fffffffffffff00000000000000007e0781e1e00000000000
  | 0, 7 => 0x7f8003f0fc3c3ffffffffccc00001ffffffffff8066007e1400003f003ff00ff00ff00fc383ffc01f87e1e1e1e1e1e1e66f8007fc0f03c3c3c3c3c3c3320fff1fffffffffe7e7e7e7ddfe00000003f000f000f000f0303ffc00000000000000000000
  | 0, 8 => 0x3f0fc3c3c3c3c3c3ccc0f0f00001f800780078007818000000fc3f0f000000000000000007e007fe019801980190500000fc0f03c3c3c3c3c3c33200000000000007fffffff80000000000000000000000000000000070007f801f801f801f07
  | 0, 9 => 0x7878e38ce3333ffffffff2aa00001c001fe007e007e007c1fe01fc0fc3f0f00f0f0f0f0cc8000000007fffe0001fffe00700000ffffffffffffc0003ff00fff0000000007e7e7e7e7ddc1fe03f03c0f0f0f0f0f0f0cc8000001f87e1e000000000000
  | 0, 10 => 0x7f8003f0fc3c00000000000000001fffe0000000000000003e0003f003ff00ff00ff00fc3fc0007e007fe000000000000000000fc00ffc03fc03fc03f0e00000000000007fffffffffffffffc0fc00000f0f00000f307c00001ff801fe01fe01fe078
  | 0, 11 => 0x7f8003f000003c3c00003cc1ffffe000000007ffffffffffc1fe000ffff0fff0f0f0f0f33000007e0000001fe000001f8007ff8e3fcff3f3f3f3f3f3eeff0001f801ff807ffffffffe1c0000000000000ffffffff00003c3c7ffff1999ffff9999ffd
  | 0, 12 => 0xffffffffc0000000000000001fffe007fffff80007fe3e1e1ffffffffffffffffffff83fc001f87e1e1ffffffffffff8787000000000ccccccccd540f0f1c719c6667fffe6667ff41ffff8e338cccccffccffcbe83ffc7ffffffff99999999955
  | 0, 13 => 0xf8000000000000000000000000fffe000000000000000000001fe03fffffffff0f0f0f0f330000000000000000000000000f8000ffffffc03fffffc03ffe0f0f1ffffffffffffe6667ff7ffffff003ff00ff00ff00fc3fc00000000000000000000000
  | 0, 14 => 0xffffffffffffffffffffffffe0f0f1c719fe667e667e667d5fffffc0003f000f000f000f0303c3c7ffff199999999999955fffffffff03ffc3ffc3ffc3f20f0f1ff19ffe66666666665541fffc0ffc00ff0000000000000000000000001ffffffffff8
  | 0, 15 => 0x3f0fc3c3c003c003c0c00001f80000007f8000007e001e1e38ff3fcfccccccccccaafc0007e07ffe1ffe01fe01f87f8000ffffffffffc03fc03f0ff0001ffffffffffffff807ffc1e1e3ffff8ccccccccccccaafc0007e007fe0198019801905
  | 1, 0 => 0xfc00ffc03fc03fc03f0e0f0f1ffffffffffffffffffffe0003f003ff00ff00ff00fc383c3c7fffffffffffffffffff07878fffffffff333333332abffffffffe00007fff80007fe0000000fc3f0f0f0f0f0f0f3303ffff1fff19ff99ff99ff97d
  | 1, 1 => 0xf807ffc0003c003c003c0030200001f80000007fff80007fe3e1e1c000073330000333300103fff81f87e1e1e1e1e1e1e6600000000000000000000000000f0f0000000000000000000001e1e3fffffffffcfcccccfbafc0007fffffffffffffffffff
  | 1, 2 => 0x7ff8ffffffffc00000000001f0001f80000007f8000007e001e1e3fe338cccffccccccfea83c3c7ffff1999ffff9999ffdfff80fff0fffc3ffc3ffc3fce000000001ffff80007fff801fe0003f003ff00ff00ff00fc383c3c00000000000000000000
  | 1, 3 => 0x7878fc00ffc033003300320a0fff1fffffffffffffffffffc1e1e3fffffffffcccfcccfab83c3c71fe71999f9f99999f7500078fc0f03c3c303030302220f0f1c719ffffe666666665541ffe38e338ccccccccccccaa83ffc7fffff9f9fffff9f9fff
  | 1, 4 => 0x7fff03fffc3ffc3ffc3ffcfc0ff0007e1f878787878787998000000fc3f000f0f0f000f330000000007e001e001e001e0607878e38cfffff3333ffff2ae0fffe07fe007f807f807f81e01fe03fffff0f0fffff0f0fff03ffc71c67199999999999955
  | 1, 5 => 0x7f80000000000000000000000ff000001f80078007800781800003fffc0000cccc0000ca87ffff80007fffe0001fffe00707878fffffffffffffffffffe0f0f1ff19ffe66666666665541fe000fc3f0f0fffffffff337c3c38e398e666666666666aa
  | 1, 6 => 0xf80071c0300c0c0c0c0c0c111f0001f80007800780078006041e1e00003ffff0000cccc00283ffff1c6719999999999995507f8003f0fffffc3c3c3c3ccc0f0f1c7f9fe7e7e7e7e7e7ddfe1e1ffffc0000ffff3333ffd7c00380000000006060606088
  | 1, 7 => 0x7ff8e38ce3333f3f3f3f3eee0f0f1ff1fc7e7e6666666655400003fffc0f0fffff0000ffc03fc001f87ffffe1e1ffffe6707f8003f000003c3c3c3c3ccc0f0f1c7ffc67fe666666665541e1e38e338ccccccccccccaafc0007e0000001fe01fe01f87
  | 1, 8 => 0xf807ffc0f000003c3c00003300f0f1ffffffffe66666666557fffff8ff3fcfcfcfcfcfcfbb83c3c01f87e1e18181818184407f8003f0fc3c3030303030880ff01fffffffffffff8787ff81fffc0ffc000000ff000003c7c00380000000000000000000
  | 1, 9 => 0xf8000fc0fffc3ffc3ffc3ff3ff0001f801ffffff807ffffe1c00003f003ff000000000000003c3c71c6719999999999995500000ffff03c3ffffc3c3fff3f0001f801ffffff807f807e1c1e1e3fffc0000cccc0000ca87c000000000001fe01fe01f87
  | 1, 10 => 0x3ffffffffffe0fffe00000000007f807f81e000003f003ff0000000000000000007fff800000000000000007878ff8cfff33ff33ff33fae0f0f1c719c6667fffffffe5541e1e000000000ffffccccffefffc381f87e1e1e7e7e7e7eee
  | 1, 11 => 0x7fff03f0fc3c3c3ffc3ffcfdf0001f801ff807fffff807fffe1e1c00000000000000000007c3c38000000000000666600207fff03f0003c003c003c00c00fffe00000000000000000003e1e1c000000000000000000003c3c71fe7f9f999999999955
  | 1, 12 => 0x7878ffffe3333ffff3333ffbffffe000000007ffffffffffc00003fffc00000000000000003c3c7fffffffe00000000000ffffffffffffff333333332abffffe000000007fffffffffffffffc00000000000000000000000000007e001e001e001e06
  | 1, 13 => 0x7878ffff00003fffc0003ff00f0f1ffffffffffe666667f5400003fffffffffffffffffff800007fff80001fffe0001ff8fffffffffffffc00000003ffe0ff0007e1f8787878787879981fe000ffff0fff0fff0fff3f7ffc07ffffffffffe1ffe1fe7
  | 1, 14 => 0x780003f0fc3c3c303c303c8df0001f801ff807ffffffffffc00003fffc00ffffff00ffffc03fc0000000001e1e1e1e1e6607878ff8fe3f3f3f3f3f3f3ba0f00007e1f87860606060611000003fffc0000fffffffffffffc3c7ffffffffff99ff99fd7
  | 1, 15 => 0x7f80ffffffffffffffffffffffffff801ff807ffffffffffc1e1e38e338cccffffffffffffc03ffe0781e1e000000000000000003ff003fc03fc03fc0f1ffffffffe0000000000000003ffffc0003f0f00000f0f000303fc000000000000000000000
  | 2, 0 => 0x7f800000fc003c3c3c3c3ccdffffe0001ffff800000000003fffff8003fc00fc00fc00f83fc03ffe0781e1e1e1e1e1e19907878e3ffe33ff33ff33ff2fa00001fffffffffe007e007c1fffffc000000000000ffff003fc03f8000000001e1e1e1e199
  | 2, 1 => 0x7ff8ffffffffffffff3f3ffe00001fffffffffffffffffffc00003ffffffff0000000000003fc001f87e1e1ffffe1e1ffe00000ffff00003333000032a1f0001f81e0787878007800607ffffffffc0000fffffffffff80000000000001fffe0001ff8
  | 2, 2 => 0xfffffffffc003c003c0dfffffffffffffff807f807e1ffffffffffffffffff0000ffc7ffff8000000000000000000007f80ffffffffc000000000000000007fe007f800000000000000000003ffff000000000007ffff80007fe000001fe00007
  | 2, 3 => 0xfffffffffffc03fffffc03fffffffff801ff80000000000003fffffffff8cccffffccccffeffffffffffe1e1ffffe1e1ffe00000ffffffffffc000003f0000001fffffffff87800007983fffffffc3fff0fff0fff0ff3fc03f80000000000000000000
  | 2, 4 => 0x3ffffffffffffff0f0f0f0f337fffffe0000001fe000001f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7bbbb000000002aaaaaaaabfffffff249525555555555557fce2222d243f800fa00f800fc38000036dab6aaaaaaaaaaaa0084444ffffffffd5555555540084444924a92aaffffffff800084447fffc9000ffff0000ffc4c4445a487f401f001f001f07
  | 0, 1 => 0xbddddffffb6aabfffea003fffbddddb6dfb7ffffffffffd41fe2223f243ff00ff00ff00fc38bfc013f87e1e1e1e1e1e1e6621111b7fa24003ebe80003ff0311114921fc007c007c007c1c622239243fc00fc00fc00f839088893f812001f5f40001ff8
  | 0, 2 => 0xdeeee0000dbffc0003fffc00e1f0f1c719c666666666666554e66649240900000000000fffbffdd93f87e1e1f5f5f5f5fff388882490fc003e803e003f0ffffffffffffffffffffffffff1999b6dbf6fffffffffff0000c44412487e001f001f001f07
  | 0, 3 => 0x98888fc90ffc03f403f403e0ffffff6ff5fd7d7d7d7d7d7ffcffee49fc3f0f0fafaf8f8fffad5557fff92000aaab5554a0738888fc90ff003fc03f003f0f3fff96ff5fd7d7c7c7c7c7ddf9dddfffffffffffffffffffc4fff613f87ffffe1e1fbfbe67
  | 0, 4 => 0x110027f024003c3c00003cc11f8f9ffffffffeeeeeeeeed57f3333ffffffffff55ff55fc3f3bbb8db7807fe07fe07fe0f8108802490fc003c003c003c0c3ffff4ff5fc7d7c7d7c7d7dfc1dddc0dbc00ff00ff00ff03c4222249254955400000000000
  | 0, 5 => 0x28808fc90e7003fc033003f0b2ff896ff5fd7d78787878799a0cccff243ff0055aa55aa53c52aaaffffdb555fffe0001ff88fc7c924a92aaa222222222abfffff6ff5fd7d7d7d7d7d7ffc0000000000000000000000000fffc73fe7f9f9f9f9f9f9f77
  | 0, 6 => 0xe807fd80f03c3c3c3c3c3c3327fff36ff5fc7c7d7d7c7c7ffffbbbbfffffffffffffffffc3bc44412487e001f401f401f878fc7cf3cef3bbb333333332ab3fff9249525555454545455ddeeeedb6d5b555fffffffffffc00226c0781e1e0a0a0a0a000
  | 0, 7 => 0xd7fe6fffffffffffffffffccd59899ffffffffffaaeeaafe1462223b243fd00fd00fd00f83dfffedbfd7f5f5f5f5f1f1fff600034805014141c1c1c1c1113fff9fffffffffefefefefddfe2222d243fa00fa00fa00fc38fffc41244915151515151577
  | 0, 8 => 0x25b06c141414141414013f9f96db5fd557c447c447d5c110009fc3f0f050505050500444047e487fe01ba01ba01b050000048050141414141414001ceeefb6dfb7ffffffffffd7e273332492a4aaaa800a800a83cc4447a487fc01f801f801f07
  | 0, 9 => 0xcfe7efbeffbfffffffffff2ab39999edb5ff557e007e007c1db10ec9fc3f0f05a5a5a5a5cc90888c92524aab5554aaab5f8a5555ffffffffffffd5557ff037770000000005454545455dc5fe01291645a5a5a5a5a5a33422225bfd7f5f4a0a0a0a0a00
  | 0, 10 => 0x17f8027f0fc3c3c3c3c3c3ccc42223fffe48007fff80007fe3f3333fb6bffaaff00ff00fc3fc4447e487fe01fe01fe01f8708808ec90ef4037403740360b0888924952555000000000003ffffedfeadaaafafaaaaaffffc4444892c94ab54ab54ab587
  | 0, 11 => 0x17f8027f0b4283c3c28283cccf7777249400005555555557fc5ff109ffff0fff0f5f0f5f3310888ff6d12001ff540001ff89fffcf7feffbfbf3f3f3f3eeff7777ffffffaafffffffffffd8cccf6dbd2555ffffffffafc17cbcfffff3999ffff9999ffd
  | 0, 12 => 0xa5555ffffffffffffd5557ff04aaabfffe487fffff802affe1c0e0db6d5b555777777777550bfc013f87e1e1e1e1e1e1e6670383000000000888888889545f2f3c719c6667777666677f43edef8e338ccccceecceecbecfffe7fffffffffbfbfbfbf77
  | 0, 13 => 0xf8888900092802a802a802b0e1feff049504554455445545f65ff13fffffffff5f5f5f5f3352aaac92549555555400015f8f9999ffffffc03fffffc03fff5fafbffffffffffffeeeefff7ffffffb6bffaaffaaffaaffffe66649254955554015401587
  | 0, 14 => 0x7bbbb6db56d557ffffffffffe3f1f1cf39fe667e667e667d5fffffedb6bfaaafaaafaaafffc7e3e7ffffbdddbbbb9999b55ef77fdb6f03ffc3ffc3ffc3f31f0f1ff39ffe66ee66ee66d541dddc0dbc00ff00ff00ff03c31999a492a4aabffffffff5f8
  | 0, 15 => 0x14c8027f0fc3c3c143c143c0c40001f92048007f8000007e003f1e39ff3fcfcdcdcdcdcdaafc4667e4fffe1ffe0bfe0bf87fccccffffffffffd57fd57f0ffbbbbffffffffffffffaafffc3e1e3ffff9cccddddccccdaafc4447e487fe01fe01fe01f87
  | 1, 0 => 0x6c906d401540154014005f2f3ffffdeeeffffeeeefff7f7777fb6bffaaffaaff00fff87c3c77def7bbbbbbbbbbbb550f878efbdef777777777776abfffffffff6d557fffd5557ffc4220096c3f050f050f050f0307fbff1f7f19ff99ff99ff97d
  | 1, 1 => 0xe807fd80a03c283c283c2833242223f92048007fd500007fe341a1800006333000033330010bffb93fd7e1f5e1f5e1f5e7e21111924a00002aaa80002bf15fafb249525555555444457f63f5f3fffffffffdfdddddfbafc4447edaffeabfeabfeabf87
  | 1, 2 => 0x9fffcffffffffff7f7f7f7eeff1111f9216d007f8055007e1cbe1e3fe739cccffccccccfead7ebefffffbdddffff9999ffdfff88fff0fffc3ffc3ffc3fce00000000092aa80002aaa8003e6667fb6bff00ffaaff00fff97cbcc92541111555511115fd
  | 1, 3 => 0x8fc7cfedaffeab762376236aa3fff1dffbfefefefefefefdde7f3f3fffffffffdddfdddfab87cbc73fe73999f9f99999f758807cd80f03c3c343434342231f8f9c719f7ffe6666eeee5567fff3cf3bceeeececececebb9fffcffffff9f9fffff9f9fff
  | 1, 4 => 0x17ff727fffc3ffc3ffc3ffcfc6ff236ff5f8787d7d78787ff8466009fc3f000f0f0f000f334a6625b6d7f555e001e001e060f878e38ceb777333377772aa06666024a002a807f807f81e0dfe47fffff0f0fffff0f0fff0fffc71e6799d9d9d9d9d9d77
  | 1, 5 => 0x17f80024090282828282828cc2ff004da1f85078507850799804043fffc9000dddd0000da82d555000024aaa0001fffe0078fc7cfffffffff777777776ab1f8f9ffbdfff76ee66ee66d55dfecffffff5f5fffffffffff381c1861886222666666666aa
  | 1, 6 => 0xe0007180300c0c0c0c0c0c111d0011b00007800780078006063b1b000036fff0000dddd00287fbff1e7719dd99dd99dd97d97fc427f0fffffc3c3d7d7ccc1f0f1cf79de6e6e6e6e6e6d55c4e4ffffc9000ffff2222ffd3000180000000004040404088
  | 1, 7 => 0x1fbf8e38ce3333b3b3b3b3aef1f0f9f71fc7e7e6e6e6e6e55684557fffc9f0fffff0505ffc0bfc013f87ebebe1e1ebebe6613b8027f024003c3c28283ccc1f8f9c7dfc67fe66ee66ee556bf5f7cf3bceeeeeeeccccefebc4447e4812001fe015401f87
  | 1, 8 => 0xe807fd80f028283c3c28283335fafbffffffffffffeeeefff7fffffdffbfefefefefefefffc7e3e5bfd7f5f5b1b1b1b1b5517f8027f0fc3c3c3c3c3c3ccd6ffabfffffffffffffafafff81dddc0dbc00aa00ff00aa03c7000388010040404040404088
  | 1, 9 => 0xf8888fc95ffc17fc17fc17f0ff1111f921ffaaff807faafe1e11113fb6bffaa5500550050017cbcf9e771999dddd9999dfd21111ffff25417fffc1417ff1f9999f921ffffff807faafe1e3f1f3fffedaaadddd8888daabc44400000000154015401587
  | 1, 10 => 0x42222492549557fffffffc00006666000000000055005501e200003f243ff0055005500500422227fffdb554aaaa0000a000f878ef9cef733773377336aadf6f7f7dfd6eefffffffff7f4ae4e400000000aaaa8888afebbfc193f87e1e1e5e5e5e5eee
  | 1, 11 => 0x17fb327f0fc3c3c3ebc3ebcfdf3333f921ff807fd57f807ffdc0e0c0000000022222222255281410000000000000444400207777036a003e803e803e80f00eeee049400550055005501e341a18000042220000222200147e3e7bff7fdfdb9b9b9b9b55
  | 1, 12 => 0xf878efbde7333777733336aab55540000000000005555001c00003fffc90005555000050057ebefffffffffffffbbbbffdffffffffffffffffffffffffffffff249525555555555557fdeeeec00000000aaaaaaaaaff8a64013687e141e001e001e06
  | 1, 13 => 0xafd7dffffb6aabfffe2223ffb5f8f9ffffffffffeeeeeeff5484447fffdb555ffff5555ffc0000036da92000aaaa0000a009cccc2490b6aa80000000140f6ffab6ff5fd7d7d7d78787ff85fe009fd7f0f5f0f5f0f5f337ffe67ffffffffffebffebfe7
  | 1, 14 => 0x17c8027f0fc3c3c343c343c8df1111f921ff807f807f807e1c84447fffc9055ffff0055ffc09dc0000000001414141414660f878eb8de3737373737372aa0f8004fe1f87868686868691084447fffc9000ffff0000ffc7fe7e7ffffffffffbbffbbfd7
  | 1, 15 => 0x17f806ff5fd7d7d7d7d7d7ccdf7777f921ff807fd57fd57ffc3e1e38e338ccccccccccccaaf403fec0781e1e1e1e1e1e1990000001250015401540154001fffffffff6d557fffd5557fff7bbb800036afa0000fafa003cbfe249254955541414141466
  | 2, 0 => 0x13b802490fc003c283c283ccdbdddc0001b7ff80007fff801ffffffdb6bfeaafeaafeaafffb401da40280a0a1e1e1e1e1990f878e3ade3377337733772ab39999fffffffffeaafeaafc1d6aaa8000000000000aaaa003b401d80000000014141414199
  | 2, 1 => 0xbfffdffffffffffffff7f7fff08889ffffffffaaaaaaaaa80000001b6d5b555555555555001bfc893f87e1e1f5f5e1e1ffe21111ffff24003fffc0003ff1d0099b01e0787878287828605eeeeffffc9000ffffaaaafff90888800000001555400015f8
  | 2, 2 => 0x94cc4fffffffffd557d557c0dfffffffffffffffffffffffffffffffffffffffffffffffffef7770000495540001555400797fc4fffffffffd7d7d7d7ccc0888806de007f802a802a80021111000036fff000055550006f77700006df540001ff54007
  | 2, 3 => 0xfffffffffffeabfffffeabfffffffffdb5ffd57fd57fd57ffffffffffffdeeeffffeeeeffffffffffffff5f5fffff5f5fffa4444ffffffffffd555557f010aa89fffffffffafaaaaaf983fffffffebfffafffafffaffff403fc8050141414141414199
  | 2, 4 => 0x3fffffffffffffffffffffffffffffff6d5b555ff555555fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 99 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 99 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 290 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 290 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 290 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 290 then wireAt i else 0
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
  | 4 => 2
  | 5 => 39
  | 6 => 273
  | 7 => 1419
  | 8 => 857
  | 9 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x8c29fed56776723f
  | 5, 0 => 0xffd26bbdf7608b5cf08d2e32eeb899c0ec48638ee4b138fcdd4f11ddd8406624d49c19fdd2546c31ca67fa02c59113c4c2f7d714bc515a48a3c9a1308cd87d7985eacc5284a97bf88080a0cc7b17c8d16ea2dcbf6c2d64fe6791baf75f9bff1951f5d5cb4a0524b73fdf4dba33eb2d3932d5b0932e7c62662695de5625eb565d25aca4211c79614214cba279133c03fd0fb1ce6a0d67b24100a82d34
  | 6, 0 => 0x3de594733adb88f239612757395c42e53661a60134ab517e33e1a92e32e02d9531ace6b82f77003d2e3b8a562e0fe1b32d4696472c516c032bd443292b82beca2b5471202a9f2e242a181f0f295a656928f9eed828ec7d1928de678728cf1e5e2710494026b1d4f725c904c324e7e54424a89ec0244c40bc2386738921b11b4a20f70210207f95ed203985391d5983a01d2df3651bac900b1b995e601b95a8cd1b5bd4e318e4bc6017732fc21755abef1523c42d14356e2813e1615313df903c12128d5c11c8c6f611b8116d114ab13710e1548610ccb2f6104b1ffd0edbb5ef0d9fba0f0c731f18086c4f2a07b4f4470586da78049d3f0901afa98300b9ef37
  | 6, 1 => 0x771d5db576e725f675dc5cec754f465875365fd07292d57d722be208720d509e6f5bd1446f4984276f21c41e6f0290df6efe44076ee35fbe6ed669926e8fa5fc6e23ce5d6bba07706b6554296946fb276849d95d6650784a648ab0c1646e0b55640fa34563e658c161c5871c60b422355ca5a6585c8268895c80f62c5b4f39a65b260ee25b04066f5ae44bcb5a17328f59ff1187591dcedc56e69fc65678317455c49659558b7e1154d3217a5324856f51ebb0514fbc4f624d69671a4c81ff314a2ee4ee4775c16f466328b5461f86fb442bbc2a44080a7c43f64a5543c04f8b435f44f94333f26e42dc2bb140f947624024560a3ef1114e3e99ef9e3e3b2c00
  | 6, 2 => 0xb50a0bc5b41757c7b3fff7e1b2f4e86ab2b34314b23cd91ab148e787b020c880afa0ba90af29a3c0adaf8a63ac35ae1dabd27ad9ab04141faaaf99b4aa110f20a9a14844a8c19dc8a5cf3f4da4f850d4a4cdf08da405676da30371a7a2c58063a19b404da155dd3ea03537ac9f8524c59e26720a9e1963d59c15fe829a95fbee9a93a91899f9181f99e2a94d9849629e982e68c095ca15ba93f671c692536bc1910e3eb78f302f3a8ee50f218d39a9fd8a09173488a9c74c886685e78825974287f17d2287c5f24d8447952d84337d0583ac0907839f0c8083598e0b820b23a47f1a61ac7e14a6897d0990a27c7908b67c1ede3b7c1613647829318677b67174
  | 6, 3 => 0xf06d0a5defaf7a15ef22fb52ee6498c1ee44b0fcee0a9cd7edc57de0ec46a98feb72806ee960ffe6e7fb1037e5f5bf4ae5dfe8a0e3577f2ee2f4e97fe0d09429e03d5a5bdf9716b0df365da7dedc1d86de1fd813dcadae41dca06e13db3f6172db3cfd82db367a72da551fb1da34ae72d98d3daed95d6038d8a9f0f8d6b1ad86d508d98ed4f0b6d8d3bbc07fd32434c2d28a05a2d207ab2cd1b2a824d119cee2d0346c72cf93217fcf10f9f6ce5732aacb7f4510ca780349c9c592fbc8d94fc8c7060e22c6971bc3c5a43acac55d643bc3d0fb9dc2bf8f6ec1c50b69c12c87e8c001f978bd956c02bd39890dbcc06180bc10ad00bba7e04abb85375db9acf019
  | 6, 4 => 0xfe6fd30efd7a1b6bfcdabfd6fc9ed011fb9606b0fa90a3adf9e93853f9e6706cf88f3b00f774ac69f729c9a7f6f7a8dcf6962f43f43e5c13f29a0980f1ef1f68f1930277
  | 7, 0 => 0xa8682730a7485a10a35e04f09ecdd2d09e815d90990f8f6097a41080967e0a0093deaba0915a7cb0891d3ec087b508f085d631f080ed28007abb53c07a8ecb8076ca8b50758499e07335960071117ef06e51c2a06d864de06b831c806a874ac067b72fa06702c4b060dadcc05e56fe505c44035057d9fd90573648d056cba43055a94d305362ebb052e909a050b8a700508f76c04ddda7904c274a204b3b9c5049c212e047e33be046c56c70453a71604311bd2043080580377120702d6b59702c0323a02af43b6024d8ff10247ab310218019b01f65bcb01d9bbc601cdf95c01c6afaa018444850104198300e3454100d9abd000bd337000a7770100957acb
  | 7, 1 => 0x14d103b114a271321495e0e6149189b6147d5226143cdd4213cdcef513870ab2137d159a135c295e13525e1412f79db512b98e1e124f981e124bb9ea12373fbc1202920311ed677b11b8257d11a83f7a11949130118e29a2115dfbf9115b715011542e0c113bba2e1101aadf10c61fff10bcb16e10a7b39f10a1038e107ee145106f59aa1000900b0fee7d350fa5fd120f9bb3750f944e600f03be340ef3b7fd0ef32bf10e150fb00df16a640dcbec5d0dac57240da73adf0d69f8b30d63f2d70d2eb4f20d05d0f30cea597a0cb169890c902a490c8fadbe0c7fd7a60c7697f70c51f0e90c09eee00bfbc2280ba052fb0b918e6c0b8ad0ed0b3b99760aec1de6
  | 7, 2 => 0x20b5faaa20a24590208e2214208cfc25202c095d1fc4db351fb8a6361f9e8a101ebf99781e94f7dc1e502afe1e4bb9171e40eba91dd37b561d9d66c01d8d418b1d74b63d1d55b3d21d54a8761d1043301d0202471cbc460c1cb72b1e1cadccc41c8bd1f21bf5e1041bc6b7121bc4a2331bb5f8361b8667f21b7ea7731b647bc21b4ae3291b0c98891afeb1ca1ad303bf1abab8251a7698891a17114719d25a4c19c33557195e111b190d62d618fa936918f54d5418ee90b7187ebe001874ded01823ad11181c0ca317bf34b4175808f0173526841733f6151719d9ef16d2a80516658c1a166030cc161db57d15c96317157ca56d15432df715323cde152e3375
  | 7, 3 => 0x2d4018832d3c4e342d36a8552d25a52d2d1f897c2cf997152cbf2b5e2c6000622c2975fb2bd80c312ba14e5f2b87e9732b60a86c2b46e2812b2ee6b12b03cfe62adb17f52aafe87f2a8749b32a84f4352a5563c929ecf39b2993a3d4294e8bb3294bd3cc293a71f928a985ec287f38ec28727a4428655aa3283e1289282aaa3b278bc2742780561127658a0526e44d4726cf67d32634f4c42604df5825fbf88525c954782595279025463403252993fe25165e1b2501d77b24e08d7224d1ae5b249782d9244f795623daaaca23a126b0237db971236cd5f9230c2f3f22ee6797227764612273fc40226f8be6224572c0221f48e12202999221811b9d21607633
  | 7, 4 => 0x37535db637445f6f37246ae436c9134d36c2c61036b1bf2b36823e5536633b5d3652973f356865c834fe19b334fd8f9434dbcbf634b8b30934b5acc034b1ebf2346620e934126f5e33a2557d3394978f338d7ef433444f0033442022332632b2328d535f328d461d328181fc32607e9c3229cf8a31a93f0431932a86312906ef311bc6c130fdb59830fc9c9530fbe4e330ea050630cc821c30bea46a30be633530ba657c309c92d93084f21b2fb9dcdc2fa12ac32f9746aa2f8b44352f6b9e072f497c342f30353c2f1dd3912ebf4c122eb007202ea2529b2e5488252e51cea52e44bd4a2e17c79a2e10974f2e08965c2d8901cd2d7813492d46e0c92d450468
  | 7, 5 => 0x452a8d1e44b6d06644976d784494f466446036eb445891644434ab204417dafc4410d9a143eda43a43ea1d8f43d6326943c3903843ab37434385b1bd43463cbe4345535f432590b942e4dc3642d1484942d0432442bf322f4255a6e04240d68e41c1df4a41c1ca59412ec88440f8443e405c40e33fed202b3fc90f903fb322fb3f80208d3f7e3d6c3f61959f3f0d98863f0ca2f23ea0d5ee3e60d2653d306db33d21c0753d1524cf3cf65b663ca515ab3c1464d73c0ba7ee3bb7bdcc3bb55a9d3b56b80b3b38293d3af5cbb63a8e26883a6769953a5394253a2def2539ac2e7f395d73d23943548b393d1a3838dddf433804dfb937b3f192377b65ae37754f5e
  | 7, 6 => 0x4fdc9dd44fdab0ff4f27baa24ef52dab4eddeff44ea8df604e93eef04e6491014e50438c4e4689044e04f6154d8ff10f4d616e574d5712744d3320ad4d11f1314cef0acb4cdeec904c83a5fa4c73c2354c6ecdb04c5c6bea4bf6ce9c4bf005174bec6c984bda97b44ba522554b7e2cae4b55cbb84b1ddb444b17522e4af6c6034add0e754adc668a4ad4bf8d4abd17144aa582d64aa167104a5451374a1e2fb04a0c7ab649f3b1cf498dfb81495d7fa14910688248ce6b2848908484484b38dc48471d16480d3d3747eb8b9b47e4215547a1cc1a479248a74715622e46ec3db946e3fac846bbdc06462bb23745f0d75245cce87f45c6b7f845c1d8e3459003fa
  | 7, 7 => 0x5b3fd6e45b2f385c5a5319465a30249f5a25d20559e968a859b96e77598fc8a55982fb3858e63e3958d5cd7658d23770587c40115821f3d6580d98ac5801c42a57896fd05760a783573d22f156d087e556c64e4356b5173b56b3e7e056996fef56887ab056351a405627727b55645e6454e2d8f754bedd22549842355476faa35442c4755439f5e05402e19b53fe502253da855c53ba1c82539ee862539de95c530a146a52f5349d529eb812527b42665258715f524925a4522f72ed51faa84251bceae65136c8c4511a28bf511534a550ffbcde50ce9b0e50bcc399509bc787508cb81250703bbc50577f395053c1a250506ad3504dfd115048f40850163bdf
  | 7, 8 => 0x6482279c646477416444381b6401096263e0daa363c74c19632f8c2e632f3cb562f2ad8e62ec72d162d1bbfe62c30789629bae85628166f961ecd3a161b2090b6143415060e19d6760ad96c660a4918560690db5604efb1b600664d45ff72cc25fe2f2035fd6473d5fc444005fa49b895f97c6c95f57bf115f153dc55ef28c9d5ec9502f5ec709475e4d2a625e3f459e5e21f32a5e139cfb5e0501665ddcb2805d8ee80a5d81b6995d6411ef5d557ca95d4a518f5d3a967d5d378f395d2738d75d1cf2565d1647795ce7a7d85cbea6015cb26b3c5ca274f65c8581a55c6f06355c4423e25c2735735c19f3645c13b8715c00def55beec3b25bd03aab5bb89768
  | 7, 9 => 0x72e6cfca72b66a1272b1571272921c83728c1df772378e61722e46e571d703ac719afeef71483d0f70d5566e70bbaed670833a4e706e7105705096566fd3356a6f73b4f66f61bd9c6f4ed3d16f25ea806ee14a5c6eaa77906e290c286df22b9e6de78ef06d9e99316d438a076d42913b6d1c5fc06cf638bd6cec2fac6ce927626c8448876bd1049d6bc734426b828e3b6b7f01cc6af45aa56af397156a7398016a40920269fc764669745b9668c6a11268735a406825a1bc679d2e7c678a2830675e6a28673ef015672a9d2f66dbb401668de60a6683e52d666162a16615e6486613982b6602c52a65b72dbc653df48665371b5d64e4a61b64bc79c5649f9cbd
  | 7, 10 => 0x7ffcc4f07fefb15a7f43c67b7f1aac2e7f16c98d7e69d7817e36f1407e1641fe7e09bf007e014e3d7deab6337d2cd0197d2405427d0b10b77cf842807caee35a7ca12ef67c8e66227c5a822b7c4788747bf5e21c7bde63107bd798057b35cfc17b22aca07b2002ac7b16cca47af6e92c7a36134c7a33cbf279fe75a079f6d08479a807f878eeca5b78c7996a78af36c1789757187856e101783dceec78273e62781936597753c4ef772f27b177238cbc7713c9a176f5b2c976ea53cb76b53c2b76abe47e768628ac765476527567283f755d61e3750cc31e74faee9b748ce2ca746f70fc7447234b742d5f6d73f9fb9573cf13187352e457731551ac730835df
  | 7, 11 => 0x8acf34678abe55c88ab8e2888a6a919c8a60965c8a2888ea89b5f810898c180c892a42ff891e3ecb89187f7188de689b88cdd0f988a6db06889b9f368850a225883da61f88383cfb8824f9828775b44a877072c3876543ae875bae1686edd94586d2dcde86c4cffe86c318a28698f625867a8758860a47fc8608a67785c6760c85416ee384e4bebb84b54a5f847892e484677fe984606b24845e76be8422344c841b593184046abc840254fe83fff40483f258eb83bdb7d783bc0cd4836a57f8830fccba82eac36982bdd06b82b6e30482995f31828b3a6182483f678215a08081d3c32f81c1eef58159c9f08150ff1980fda7b1809a2239805b98378026a2c2
  | 7, 12 => 0x9b890ca29b4af1969a9adfa99a71029c9a6816749a63a1d99a2a8d2f9a1f044199d39a8b998905879963d7dd993a630599341ec89932bd7e98c5d58398a714d897bb0c79979656a29757845f97457b0a971df7bf970f0a47969f2afe96908a2095c8b3d795b9ba5f957a44989574a0109546dfa19509619594a40e89943fa7b693dbdd1893d14b0e93bf7cb49362da32933d92a992eba43c928f374992581d029254013c923e8a8f91a1805b919a97cf9184e97890e1406c90c8e0b990c20f4b9091892090660a748f6852a28f4736618e0bc07a8da787ef8d9a8b918d7c80688d4403b68d39a9fd8ce6217b8cdd274a8cc22f808c84b1748bca30fa8b9e1cbb
  | 7, 13 => 0xa637c91aa62644baa6122c92a5df2d46a5b7b460a57dbc0da4f2a2eda4e4364da4cde5cda4a9a228a49e2640a488fc3ea46037bda416d481a3f275a7a3d1e73ea3c6529da3bb63e1a3b10deea33a4476a28f9fb3a232fd31a22fb625a1e887fea1af4b50a17419bfa13bc272a121793ba0fd57dfa0c698b2a09acbaca0517a1a9ff356169fdc34809fd19a899f93ba689f365de99ef1634f9eefbd1d9eeddbd39ee8402f9ee33ce79ecddde99e57715f9e4081b29e1bb3ea9e0341399dede79d9dbfc3e49d94ea5e9d693aad9d6834e89d577f529d3b690a9d2c109c9d1eedb49d1992669d16f8909cf143809cc457d79ca3790a9c442cd59c1426b59be78a53
  | 7, 14 => 0xb1ea7882b1cfdef2b17be717b12eba5eb0fc4edab0eb5c7fb083ae49b01a02feafbc9eafafbbc9e8afa095e0af9c5338af52cb6aaf4220a6af39fd97aef18a41aec71e04aec19b9faeb14435aeac7f4fae457934ae42d19aadea923fad29ffa9acd920eeacc4bd5cacbe40f2ac9b84a2ac93430fac916bceac574cb8ac523555ac2d1129abe451f8abbef497ab8d39dcab739c09ab1e6490aafa63baaad8e8e2aa7b3ef3aa4dffc0aa1d5a1caa06d6bfa9de97f6a9cf8fa6a9c19100a9be5ca7a964a337a884c648a84c7657a7d3d57ba7beda6da75735b5a6e34638a6b6a45ca6a991daa6988a60a6971700a681b707a67bea5ba66ecf14a6426de3a640357b
  | 7, 15 => 0xbb3418a8bae60d6cbae25455bacbd0f8ba9baf43ba28122bba1b9cc9ba0d184db9cc8326b9b17a84b980fefbb97fde1ab918c9e5b9042b79b9012b50b8f8f515b8f1c043b89f86c5b88be143b8326cf4b7eeb56eb7b5fe2fb7ae08a2b7abe818b7a1f54db799c0c8b78a7264b777c4cfb7599c14b754e947b745e89db739b4d9b72f2cf1b7071ed1b6c626e1b6c1a914b6bf8d3bb6a4277fb6960dfbb655f301b6235b58b5d52153b5a4d64fb55bb435b530286ab51290e2b50de9bfb471f2e3b3d4c4eeb3c8953ab398956eb374fb76b35d4953b35499ecb34acaf8b3498545b30675b2b2f7f76ab2e6f780b2e488ceb2df2d80b2b65ccfb23cd91ab1f69d32
  | 7, 16 => 0xc6ac3bd8c61b2b47c5ff8353c5f8d7a5c5d78b1bc57678aac506b13dc49e94e4c46b04dbc465a25dc44e8db7c43be9b6c40f28ddc403ad38c3e9993ec3db220fc3d729f2c3d27677c3c4dcd5c3abf1b9c3a56837c36abd8dc35c18e2c2ed7ad7c2cf61aec2cd0c77c2935150c28f7a3bc283dc0cc24e5a2fc219a844c1ef4465c1dcdf04c18604b2c17e92afc1609695c15db5ccc153693cc10feb56c0ad224fc0659019c04b1454c03691f8c00243fabfee87bcbf0d2c90be6838b1be455becbe32d5b9be1ecd1cbdb777b3bdaa5c44bda6d551bd967b26bd816734bd339cbebc9c0c5fbc4b637fbc389642bc0d3be1bbd88bbfbbce3566bb8b5491bb64e91d
  | 7, 17 => 0xd1a91410d168923cd15ac8aad14c61b5d1379ea7d108534dd0f96014d0dafc25d09a36e9d0916c12d008803ecfebd0e4cfb91ec9cf007eb0ceb2a2c4ce85770ace849c83ce843374ce46616dce143b7dcdf784aecdc1954ecdb5eb8acd955fcccd7b9949cd3d5fe9cd1e72efcd0520bbccd33dd8cc864a19cc63f5ddcc5bda13cc3ff22ccc3ce952cc2a1858cbedf5bbcbc5e90bcb994274cb214f4fcad384d9cabc25a9ca82e4d1ca6dabcfca631999ca4314b5c9f72772c9f7080bc9e741a6c9e265edc9dbe0cfc9949b77c96865f5c952a32ec8c84686c886f41bc8844109c861f688c8595042c831047bc819e380c80e3263c7e261f9c7b1a5d8c7885508
  | 7, 18 => 0xdd6ea5dadd2b985edd17d239dca9fd68dca64ce1dc71d6f2dc414afbdc185a64dc16dd87dbef145fdb8b9fa6db89aee9db8828b0db640746db234179db126aabdb069c0ddb028047dafe5c63dae8fa02dae1bdf2dac79d07da9b2f8cda1b9afdda07c6e1d9c7c937d9a0bd29d962ace9d9541a87d8de652fd8c55910d8b3a6c1d8aed5b3d8708105d818a4a0d8124109d7d4e6b9d79fc674d74fbb92d74b9fccd71e4fb4d6fde017d6cee20ad6867c52d654ba97d633f60ad62b2b33d5fe0f03d5b7f70fd58ba655d53cc987d53a5323d4f2ea0cd49d8724d4872c3ad445b925d4035e0ad3984e2ad31eb0b6d2f411f7d2dea27dd2b1965ad227c0c0d1d4c5da
  | 7, 19 => 0xea3aecf0e9d6bf0ce9ae5f60e988f496e95de944e8bdf12de8b96856e875cb50e85339ade84d65d8e83af8b5e8314373e804970ae79e3c28e73c13c8e6e25abfe6904ae3e65dfd23e618b202e603d098e5fdd998e5fce83be5c5779be5ba54d6e5840e29e54c9494e4d7559fe4d20265e453c108e42b15fce40dfedee403b329e3e75bade3e3aaefe3ba8fd6e3873068e329c42fe2d72b5fe29b2344e25d25b7e24d3f82e24be533e2409462e20e9720e1e899f6e18ef674e11b01c6e0c3e70de0a5088ee05786c3dfdf8bdfdfd6b952dfbf0fc1df3f092bdedfcd84dec90c15debbf3e3de62d2f5de495e59de4894d4de105676de096a95ddbba01fdd7740f2
  | 7, 20 => 0xf62094b1f6016e92f5fd26dcf5ef83e5f5ef30d3f5e03c05f5c285e8f5ae10bff5aa601df4f981c9f4e6690cf4cd8230f3e928d1f3e65ab9f3cf99bdf3634fc7f32470e6f3077764f27a756bf2426102f2132242f20aa59bf1ee5b8bf1750b6bf16413b5f148d0fef0efa983f0e53804f0c1a738f022ec49f010dfdaf005b4c0efea4737ef80ee1cef47096bef2a6966ef11549ceefdf988ee9f484bee994dd7ee95e064ee630395ee5ea42fee5c41c7ee587d50ee232b98ee0f2c2aedc161b4edb5ee6ded0991efecd6a87fec9982bdec953893ec8f77e9ec4ed445ec296628ebba8284ebadf43beb9028f0eb7388ebeb6ffff9eb31f22aea8b5e8fea7e5a58
  | 7, 21 => 0xfee102d9fed42663fed01455fe9888c1fe955fedfe8c67cefe628cd4fe611dbdfe32c0e0fe2600bafe1ca0f2fe172c6afe0ccb4cfdc961f4fdbbc1f2fdacc1effd77de46fd3cf676fd3b8b21fcef2995fca4eae2fc23983dfb4b1ffcfb48fb2efb48ea22fb44f4a7fb3c0fc5fb0084e5faf72a31faec58acfab9d6acfa9bb945fa979d7ffa88a085fa860c56fa4d8e88fa06cc4ff9ceb346f9c94e43f9a9375ef9a492cff979884bf949493bf905cab7f8f19e41f8d693c7f88a64e1f87395f0f83a85fff7fd7f57f7efff24f7af1987f7ae3510f75ce064f73d8acdf72cb833f7215584f71e18f8f6bee892f6819ca5f678f018f66e5f27f65f197bf64e45d9
  | 7, 22 => 0xffdf9f6affc23aeeff9e5649ff8bcad1ff7f6ccdff68985bff5e4a71ff3d0c90ff3a2508ff2af262feff169f
  | 8, 0 => 0x1203cd3d12034bf41201c57111f56dd811aa665d11a74fbc1148f4dd1133706110fb98ac10bf01891088948f1082a12f0fd78a7a0fccaf800f3fa5900f3ad1d20edacd9f0e6e27760e24f7b50e0815b50df015170dd52f760dcb36fc0d82bce40d0d0f390c773f860c6a0e1c0c5d09e50c0d30c80c00dc9d0b006cfe0ab35a530a7c280e0a6e173a0a39349c0a332f510a318f150a2c156509de22d1098434f4089092cb0833f08107db97c8074f616d072b442106f85203068a022606561d7e053879fc04c06354048b09aa0449746d0437229602aad2c5029f3d0302364b0c0163536b012c952500e490f200e40cbc00e34df100ddf2a30067243900274461
  | 8, 1 => 0x292cd5a028f77bf628c93b4a28c111d3287751382770017727335ae826e82b01263c19f42629e4ba25eb3ab6254a64ef24ebbc0224582c842406283b23c8f7f123771c992337f35b23282c2e22e94729224ab559217a73ff216a7a5e209f677720413c611fbbfa2b1f714bb31f6c42e51f598dcd1f233dd11ebe6d631eb998df1dedaf2f1d29cf891cb620801c726da01c4f9d401b7a5e6c1b5837d81b23c1681aea0a4d1ac0a6871a69146e1a19358c194af0fa18f6971717f479d317beeb921795e8971783eafc16a9a7d6168f19c11674c538165c07191634e8be15c9f8f413c77ffc1398ef5013741cbf13172ba712afea60127e084312621fea12125046
  | 8, 2 => 0x3c1a0eb13bef7fd43b6409d33b6203c23b20111c3ac240543a93fdb63a6fbaaa3a5d6d8d3a4adc8f3a3de66b394fb8b4392c4c5d38e1339038ce8fc038bf9366378e462f37839df3375cae6737599ab23739210536b8da2f367490733670394335ca05f6357b3705353ad8eb351f4ba5351f28e73517af4534a6bbf33415ef49340a2dc33380ffa7329b60fb326090e231cd2cc2316461b0315793513152d1b930290db42efb36e42ee480802e8161812e5e87332e5ad0f42e33970b2dba14ed2d85324f2d4e2c012d3767d92d137bb42c76797b2c54b4db2bacdc4f2b6edaf12b61d0852af013f42a7f57d22a709c152a4383fa2a03bd0c29bd37e2298a64c9
  | 8, 3 => 0x4d625a1e4d3988b54d2c78994d1f0d0a4ceeee9e4c3413564c197ce34beff0934b8bd0864b68370a4b1a6c944a3e12424a225d60498803884982a83a493fdda948f2133348c49ed04881287348729a8748262bfc47e83f48479fc9944732c7a14729fcca4719203d467d24f3465f8381462a81b7460f7327451cc42c451304ac44a1f91244542e9c4424224d43ef3faf43007ac442f46acb4273a13c41bedf384157e95441579f7d41533fe141063c8740fbaa5140e84f8e40cb005240c24e17404bf1993ff68f7c3f96d4a93f6bf1183f3c68383ef803273e95daab3e70b6583d5b38783d421e443cecc7523ceb48163c98140b3c82caf53c7335f03c554816
  | 8, 4 => 0x641f140363e0daa363457f72632cf89862af0649623d59bb61ef8f4561ea5a3f61cbcfb861c4ca0961aab76f6176ff93615cecf96123ef4760de9ed75f42f66a5f0070025e46c38d5e10b92b5dfdfb1f5df314645d9313835d2960755d16d8ca5c2d31435b642e405b5f44915b0a368f5ac0cf515abc8ed05a3189ca5a04d7e259e3bf54592756c658d9d41758afec955863acf8582b812f5709eed657071c3856f6dacc56cab36256be7b5a5628883b5531749d54faa4b654acda40547a381d52da947052d9dbb35288adbf528823fa52307e335169f3c250f2b44d502479b54fa6d10e4f8c4ec84f67b15a4f47666b4f23b3f54eaf31d84ddd2f934d654bd9
  | 8, 5 => 0x74b531aa74a06e047433b9e7741abbac73f2d57473d6544573c806ee739aba4d7349f806731551ac72b23c1772973ea3726fb1a8723112c2722f1a6071e3484c71a5fb01716e180b712eded3706ee542704437e3702538916ffb47d66ff842d26fe1d9f36fdfd4706fdeeb236fbcfbd86f96aa0c6f3bee466efb5b9c6ecdba586def1a866ce1db266ccea5ed6ccba2d86c7230226c2af9786c21c35c6bdfc9916b6945db6aad1ab56a43e06669f47773696c7d4d68cac957689a8b93687be4eb686b79bd67fe43646734e6cc670c27f9668492776673a3f366337e2b661c891c65cf86ba65bf9eef65a9e55465a3f96a658d4dec6589e6d0657e3cb1648b31c7
  | 8, 6 => 0x83a7510f83a2a3aa8379858d8338b34d8245fc6c81a0fddb81825f16815e91d7814eb243813494a080a4cea98059a252802e6610800819bd800163fe7fd0a08c7f3218677f19460a7e66cd0b7e29b6107e22d36f7e1902957ddf8e827dc3de7e7da9a8a77d8efbe07d7af2fe7cd1c3137c5cd0ed7c5139427c493b477c29ac4f7bf5a68f7be224367b6994847b560a617b36ec387b34b1e67b0410d47adff66a7a73dcc57a72d5957a55ec897a4a86af7a2aab2279fcbc3979eac4a478ef5fed78668a14781b5a2d77e7dc9d77a9b5ef775fe21d7703944876f5200b76ce82737610422375f5044775a3384475835276757c98e9757993917524f88675001a6b
  | 8, 7 => 0x93ed392e936e5d7d92e93b1e92e0a5cc92c712f792b76c1d9292db56925f47ca9247594f91d4f78c916cbbed913ca0a8913b183990e558af90ca03d590bff9e990bdf752906cc8fd9052b663904481bd8fd5b8278f76f72b8f2bc7448ed83cbc8e8a72468e51afca8e2c693f8e158a828dbb17a38d8d8c8c8d7050208cf9d90f8cac0e998c9532ee8bd5dd3d8b44b64e8af104c38a80765f8a2c30a989b41fc089aaf21e88d9bf0888d988be888cc9de887d9a7e884553b487d44ae6878f7c00878bfb77873abcfc86ae6631869920c3863e8dca85d3cf8785a5fba685618e7785096e7584cb225e84a4eb09848e7339847d64f584515c62841082cd83f51b85
  | 8, 8 => 0xa8249728a81cf1a1a81a4110a7da70eca7b45779a7a52599a787170ba7699ab9a7325707a6c36e48a641cd3da637c91aa6132c8fa5e1048ba595d4a4a54897d8a4c972f6a445f1fca4219285a3a5a005a390573ea2dc573ea2bcd0bba23a47c4a1f93924a1227608a0d911b69fe86e8d9fdffdca9f9d36f59f7083209f665d639ed6f20d9ea809f79e87d3649e80c2f39e7fde839ddc40279dbed3489d88b8ae9d5b548d9d4346a79d1eedb49cf57c319c5f7a039c2db8489af4a6149a6fb15598a02c33988a940b97c1956c973ed327971b78fa971576b396c7ac3d96bfd52d95f6170295dafd7595cf9faa9575775e94ba15be94354ce09422854893ef512a
  | 8, 9 => 0xbb57e24fbaf6b536bac7e909ba7e2584ba6412eaba5dd02cba193071ba1050b3ba0fad65b94a71c2b91526ddb8fca74cb8e8ed7ab8d96746b87c35b6b873dd03b7f3667ab6e81122b6ad522db6074455b5f3d32ab5c96880b55cf615b4e46663b4ca53c9b428e0a8b3a73663b36f1e86b2fefee4b2eae545b29d1a79b02a5e0aafe6373aafb0dd90af18598aae97cbcaae13f666adeac070adb40031ada8e087ad512624ad0ecbffacd12ef0acade3f4ac905a35ac88f15aac36fad4ac0707d9ac03c689abdbde47abd1ae2faba72f48ab8343f3ab5143c1ab24231eaaab0016aa8f5ebaaa7a4ec3aa0ea173a9dcb0daa8f285a3a8b166afa86d7689a854886d
  | 8, 10 => 0xcf2bfc21ce88a557cd8669b3cd75390ecd6a2309cd087d4bccf611f9ccb1442eccaea0ebcbeb459bcb9ed109cb56f0a8cb510693cb4cccc0cb4a5d35cb0bf4d2caea6e3dcad798a1caada87dca5fb61aca247a61ca0f6bfbc89dcc01c8056c20c7ca2bc0c7b2b977c7621f24c6d1527ac6961c3bc5d12534c5bd75a7c5abd254c57678aac550af1cc541960cc4c3a943c3c94e1ec31a71ffc28895cfc2797b39c23db30dc2054b3fc1c961a3c1c7c6d9c188a4c0c01f313fbffa6377bf932072bf604b5fbf45b7d7be46a967be447e4cbe3cff8dbdadf2e6bda79e73bd803bb0bd29a123bceb6dddbcd86f7ebc61b383bc493651bc358b80bbe65413bba1d803
  | 8, 11 => 0xe4c3df4fe48b24f7e39c45fae2b31bb3e2699555e25122e0e1f7d916e1daa23be144e1cae079795be052c65fe02ff8c6e0197569dff6d8e6dfdc66f4dfb3e33cdf80c0bcdf632782df3590d5df3041e7deea97d0dd999779dd5b127fdd4e61d9dd2676c2dcdb46dbdcae7700db9620ccdb22e5a3daaf06cdda79ad23da3e4308da3bba91d9b0c9aad980a4dad962ace9d8a058a1d85ec19bd7575791d7202886d714b7dfd6cc961cd5a17579d5785759d553ab03d4f48d21d4a1fb70d4950c5cd46d5c29d4029aa7d3803890d3261dd9d303e22ad258d557d18f0176d1866965d170931fd134612bd12c9509d12c1989d0a04b2ccfe6cf45cf7e006acf56029b
  | 8, 12 => 0xf60d202bf5fca222f5d284e5f589f083f50052a3f4a87c20f4802d3af43262c4f3efffe7f3e99500f3af6996f3481209f2d80fa1f2d294c6f2d2750bf1c13b9ff16dda4df1551f9cf110d2ecf0cb414af0c94cbff0c136c1f09436cef062e301f02010b5efced22eefa70086ef56e089eef0d408edc89cd9ed77f201ed4cb68ced407379ec49cb77eb9a0147eb937f53eb6e52dfeb6b4fc6ea35130de9ece1f0e9c11186e9b49d18e9b0e5b2e98d012ee955a311e90c618ae905cf20e87f2d23e7f270b6e7b46f4be7919837e7489cb8e6f73c5ce6c9add1e6666fb2e646e807e6004226e5b9d19ce5b3348ae591dc4ae5443967e5439b84e4f1973be4ee52be
  | 8, 13 => 0xff4ee851ff42f187ff1600c5fdcbb131fdae81a5fd7c02acfd04dd5bfcd07d12fcb712e5fc481500fbfa4a8afba678c4fb7f6cb6fb615ed6fa8ae9a3fa46cffdfa15893bf9f4cbb4f9cf5244f98187cef7e6f7f4f7e43a7df7705476f6ba45b7f6b1a46c
  | 9, 0 => 0xf4ea3e47dec9a6b6ddcd7784dac79d07d292fa8ecbc2a3a1c45d8fa7c2f82f95be137c31b2f317faad4d2290aa179779a4c8726fa31aba40a11191f49222e7707be7163e7b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc3dd5d1c12a92cbe4227957f715d593211467593813753dcd12859ef0120d0f3e0a79ceff
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x85100123000000005840200001d91011430000041360553020009c104c43020001626041302000d9455143000005526041302000000000000300000210402000000041040200001c8604c530200059101143000009c10406302001c5058403003651510114400000151000a3000011910054300001d4464403002805d651014020000000040106870412605540200000000401030000000000004000191001230000000260412052805d650c1402000000000410628041360554020000000000001285d446440400385d446440400
  | 1 => 0x1c542440300000161000a300000000540a2000004016012300001c840484302000000004110500000620412050000010002200001051001230000000060122000009910114300000001601520000055650413020005d650c1302000d91011430000000414402000005d65101302000004551420200016068403000009c1040e3020009c1041230200115101143000004004854300000411001230000041260553020009c10504302001c8304843020001e2604130200000054402000000000040107001c8605053020000065440200
  | 2 => 0x104552020000040412202000006050420200000620d52020000026041202000164144030000016100123000000004814200001051000a300001152604130200000068402000004002812300001c141440300000dd6510930000000054062000001610054300000161044030000000464402000001621440300000000541420000105068403000000000000006000001001520000000260152000001e100123000004065105300001c016514300001c54644030000000000000000000005814200000001000a2000000010012200
  | 3 => 0x690120200000454842020000000040100000000181220000000631152020000016002200000000180a202000003040a202000003040620200000354d4202000001040e20200000214402000000000084100000006111520000000464d420200000104c420200000604c42020000060505202000000580a200000001649420000000068c12020000026514202000006210120200000000000070000010406202000000640a202000006050d202000004140a200000004040e20200000164d420200000425082000000000000005
  | 4 => 0x1651420000000600852000000005412200000004044020000000028122020000005905200000000000a100000006011520000000324c8202000004040620200000650412020000002812200000000580220000000621152000000010054200000001041220200000604c82020000045514200000001044020000000000161000000021484202000002549420200000059012020000042484202000001640a2020000010006200000001040a2020000005812200000006050c20200000650c1202000000280e202000000180e202
  | 5 => 0x12100000003040e2020000001812202000003041220200000600552000000026055200000000080a20000000365142000000061095200000006041620200000254402000000036055202000004150420200000254062000000000014100000006110920200000404842020000036494200000000580a202000000580620200000314c420200000610d5202000002100a2020000060484202000004540a2000000006406200000006009520000000058412020000046494200000004540220000000425082020000010484202
  | 6 => 0x114100000004544020000000365142020000010412200000000580e20200000620c12020000026055202000000581220200000000021000000021012202000000180a20000000610c9202000000651420000000064d42020000026006202000004040a2020000021412200000002651420000000064542020000060105200000004350c202000000684120200000165142020000006884202000004540a2020000005915200000000381220200000604c52020000010515202000001050420200000324842020000061095202
  | 7 => 0x6500220000000101142000000015454202000000580620000000204802000000065501202000004150420000000154402000000000094100000001540a2000000015402200000002100e20200000058c1202000001545420000000611152020000045412202000000010110000000414062000000000812200000000000610000000065142020000000806200000006500a20000000254942000000016412200000006510920000000264d420200000000000020000025412200000006211520200000001041000000004854200
  | 8 => 0x5841200000004540e2020000045406202000003051520200000154122000000005885200000002540a20000000254022000000000109100000000641220000000154062000000005815200000006510d2020000040515202000002148420000000650122000000005402200000004541220000000160122000000061416200000000588420200000424402000000060508202000002109420200000651012020000036095202000004141220000000058552000000045406200000004050020000000304842020000006494200
  | 9 => 0x8510200000001091020000000105100000000008010000000000c81020000000012102000000009410200000000d51020000000115100000000009510000000000c110200000000c5102000000008410200000000161020000000006102000000000a102000000004110200000001151020000000100100000000008510000000000551000000000105102000000000e10200000001011020000041402200000000591520200000000d410200000654122000000026412200000000001510000000058952000000005854200
  | 10 => 0x10d10200000000c4102000000005510200000001081020000000054100000000011410200000000c91020000000095102000000004110000000000541020000000108100000000010c10200000000811000000000104102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 52 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x200
  | 5, 0 => 0x7808100e0500c1608050201005010301a08030301002058281008048200e06028100602
  | 5, 1 => 0x400405018201802
  | 6, 0 => 0x108842200f8203c080e808381b0406810190c05c04080405c2c150a04c2408088201004
  | 6, 1 => 0x7020122e1682010080402c162c1580828041508c52040409050271309448230108c1019
  | 6, 2 => 0x40800437178086c350402c6833040201008040bc102204020640818870240b180bc1002
  | 6, 3 => 0x10207c08118207a0813020103c01044041c04020763a010b02e271c88c36081c0603414
  | 6, 4 => 0x240788e460105c4a02228201044218202e0821018104104094040b200087e2511068642b
  | 6, 5 => 0x10e858210e1000c120b820102f04008101b1102c944c0c02032080412c040225124100b
  | 6, 6 => 0x11284e08108084e082505ca60229020342228940044f04138103b15820100610890304d
  | 6, 7 => 0x4024b2330405044432c05c3217198ec1057130ac6408041584c0812020aa0b059507632
  | 6, 8 => 0x2c20010100809008080211088105a0406c124a
  | 7, 0 => 0x351a4105b341a0040833928946630128ca0201190c66230980945f25178ba082e0b8b602
  | 7, 1 => 0xb820f2023c128ee0801020ec7530020e87339020e2703790c866e36928106c1d020946b
  | 7, 2 => 0x4097d0c8533211068230204d608302001068218c0fe7e3c9f482683e1ecca022e9e8d076
  | 7, 3 => 0x37a49228b480082e8f4723518432d980108b331a0b68a0b85c2e822d8e908894421c107f
  | 7, 4 => 0x40c010084ea71360804020da0835020109a2e26498984b8b92c954a1f0045c0ba0cd093
  | 7, 5 => 0x412150a721a985c963710d42a55210d4602041bcd0484802010a23c285409f4f1f08222
  | 7, 6 => 0x418086b021ab4804c579a15c98251acd0ab200215a6831ab0ca0855a48041e21aa886a9
  | 7, 7 => 0xb9a1745b342e494082d808d0b8042dc10b35b18154625a92810685a1296668592c48662
  | 7, 8 => 0x611a17ac1601a11294219f49408439281080302fd7c4a0baf57843042ec824a040c10e74
  | 7, 9 => 0x4320102e6385c2e4a63128d06062b08104a37a40044a2ab01404a040218a6821aa188c3
  | 7, 10 => 0x331291cb067b3810cd20020100804021961e662a50e630b8e9509b65a2594a921b241008
  | 7, 11 => 0x68b509c305c929a60869020ee1e30129905b012ac046068a4da0685b32810bc5a24590a8
  | 7, 12 => 0x3637532dc6cb61b2603e92894cc6da2db4d96c35d92224bac0e04a040c0c0686b1295ed5
  | 7, 13 => 0x3034004e6711f1ca4a042bdc84a0416d1c4a2038dc4173bb85c0680137cd0086f008b617
  | 7, 14 => 0x752d81002250201608353a5d07d301a004e425128d0da7396c2e803432410893a2f8ca7c
  | 7, 15 => 0xbbc0040249880f64a251a0b6ca77b5410a577020e20224390104a76821d86a38821d660
  | 7, 16 => 0x78820944a013d0daac7998094856b244044375980ceb669389e4f146820867b468201067
  | 7, 17 => 0x4ab50100821be094f741a45ec60301e5ba8a3016d3c082d80804020badc86d63aa28ccf5
  | 7, 18 => 0x7d9c0104a723e898686da50d00b43b6810cd5f25ccc682fa21580879be410b86925d4c02
  | 7, 19 => 0x25408d7013440174ff04008b6653002010d03c9813e787f3f5ca087e1a0aa0804008b6d4
  | 7, 20 => 0x3016c86ed8233810683ea99faca250095408043a0950352330d00830179d6085b2057e41
  | 7, 21 => 0x75821e8a63441810b946a21a64a7982c108c0125010d28282094080108202bb3405cc068
  | 7, 22 => 0x25244942e301552c431a008464a342de0e6162218d04a111d4046f7524094db60981100b
  | 7, 23 => 0x3ebb21255500093608340095a170f022100231b09026b5418136bd171818260219b01040
  | 7, 24 => 0x49928ba5b8492810344210d548c05c34b70c252d1a0aa5a0b9f022348c0107a83c2e140b
  | 7, 25 => 0x57808d0022da78940887020dcea34020106836ba0ce08011981072348220c6883c2c105e
  | 7, 26 => 0x119e20662042546a821928100860aa5124a3043c860204180d0996aa7cf25e3c174105b
  | 7, 27 => 0x2182004083036916605b930d0c8342081076491d4047f34020d06e250f51a7a340218268
  | 7, 28 => 0xbae8fe60012d9f25b34424944a04180940279170d0680b9019060182b810ca4c1291eed
  | 7, 29 => 0xb821f6775244894080102c04dd0102005114782142b04b9a0d0f1349988282343160eb0
  | 7, 30 => 0x800082e4a729995ab189b68c080649297c852f021da4a2517486a85796c046d7e020fadd
  | 7, 31 => 0x1188ec752d90cd0025a02148084390df26e3010c8660042020515251a1929421820c114
  | 7, 32 => 0x75a516c025eaa179164085c86875d8201008729a1565f76ad810025fa98f00872aa0e4b3
  | 7, 33 => 0x4a2d9404a47a3222d71a05d88023d85d6641611dc10826018810703fbb50b170f180d002
  | 7, 34 => 0x408d80080baa558f30410c86082d981a44a5e9217860043890e0830c04105c182197cdd
  | 7, 35 => 0x6a1f1b6e834021107d3429010cd8c36c108e01281424a21b14d060562101055623d1e4c2
  | 7, 36 => 0x25334908725128688434128c04a250215a7b43b4410680432c10086a464944354008947a
  | 7, 37 => 0x12d9a09604210751b303f634433910cc0436cb60104a1a10cc002014203cd752a4094f1
  | 7, 38 => 0x51b1094d88302094d121c2c809f8f008d0435e2e8c10101388106034421fa0268c7638f3
  | 7, 39 => 0x60022440290a481120251d00408219c63e435c3d0040234020d4088307810c5343b004f4
  | 7, 40 => 0x3eb364af10b820c0682a98248f2301a010020148d729b7e02480083032d5c98043ec104a
  | 7, 41 => 0x30298c0ed254202e83341ec10088885c86602da4e02084541804408118087003e9c50ad6
  | 7, 42 => 0x6c1a52a6083a5216ce5d820be0830021ac5b8442486f1933b52a684b23c10083e9299851
  | 7, 43 => 0x438a4eec251c0e8b5419a0d04a04181564a251294a432542c04082192928633002116d9
  | 7, 44 => 0x2312a4a6f1297243698101060
  | 8, 0 => 0x72231af2d344b0944a341a010d7464ad332a21bb1d8082535ddee494384872921bb25002
  | 8, 1 => 0x44d094684c820fa68304cc107d779a0d0439505e64089890daeec982301002344be5cbf
  | 8, 2 => 0x4008e64a4635c10082192a75393048a5339344a2652998b92704a9acde64ec98cda6adf
  | 8, 3 => 0x5fafdc80899a3244739da6654bf21cc1d860764c666996b9f66e4a964c0fabf4c9825f38
  | 8, 4 => 0x464ca7d2921ca4c07d3045e7b314c8226b32988226b289e4ca66e499021aebf913dcfa43
  | 8, 5 => 0x3023285419f505d940044b57f3a011f67402722fc86b1344b4873f9c2648728462fe513f
  | 8, 6 => 0x98cd518d73050286e499b927443041a2641798981c2027210c113225264d13d99980faef
  | 8, 7 => 0x304c2504a97cda8b2b761a0944a3e90dd868254ea52bf991825e689902288b1a14ae6728
  | 8, 8 => 0x9a9f4c12e9d519bed704390d06001128c099a398260089f020fb2fa34cc104a9650886e4
  | 8, 9 => 0x9890e90d7254c66a68a4cc405350102254085fcca52600410e673099bb28f2ea44c26340
  | 8, 10 => 0x5f982604a7248a8673984fcd0174cb927a43984a65e997610e5f2997d08c1296b80a534a
  | 8, 11 => 0x34181d9358bcca612a99afe4a7da3cc487359d4f1c92d3eca004bfa59a087229dd19eebf
  | 8, 12 => 0x254ca640892cc5d9357226691319d4d62f33a5cecd14d304f6746094caa6c4304022993c
  | 8, 13 => 0x3012a70ec304bc95289a9825f41a6d1086bf4610c9529a29808732a64c4d08c302c4c143
  | 8, 14 => 0x304d2653c5fb90047d21cb2674446528c137344c2534b984e256600452494e12190e6868
  | 8, 15 => 0x34128864a999289533929f533259d4ce94df6bccc048c9d52e766825390d12e3435c104a
  | 8, 16 => 0x41a0d128010225268984c53335341a004605f8225f4da6820044a3005c8699a61f41132
  | 8, 17 => 0x6b9f4954aa02fc11284652692439d488e660761a011343451e6f3e044a667459f5117e08
  | 8, 18 => 0x4ca6487280400805179792810087602266d74cd09af3a30502793a724e6813399bde748c
  | 8, 19 => 0x344c0c1300135e5731a082252023e9a0d008a34c804b17650a5f2f0126675429ccc0d04a
  | 8, 20 => 0x464bdaf2e04514d147344c9193a2551e606825519d8e14cd31de680151a6129041f5d84a
  | 8, 21 => 0x4c9826c8c97b5c8728044ce62e49ab5c2edf9810d1948724e49548041a2513f21820108c
  | 8, 22 => 0x14c804d7011a27408341f41060014b894080423262f7981f4044a72521c932044a2533f
  | 8, 23 => 0xa6008c0bfa6494d0d79d5257e6025494c129a5cea764a9d00a9a68a5cec1060251f4faec
  | 8, 24 => 0x342fc046894cb8113d76181c86096264fa68044dc114d944ea7eec25264052897cc9194d
  | 8, 25 => 0x344c2714a252666335971f668689f35daf2d9b4d086e46bcc9c92f5f822893a044a66144
  | 8, 26 => 0xe4300201129a1cc68b350400a728c971a266603ecc66abfa54e8c099
  | 9, 0 => 0x72390864321b91c84321b91c8e42190c86e42190c86432190dc8437239086e421b91c8e4
  | 9, 1 => 0xe4
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 9 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 4 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 5 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 6 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 7 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 111 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 111 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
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
private theorem z7_528 : ∀ i, 528 ≤ i → i < 543 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 528 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 543 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))))))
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
private theorem z8_352 : ∀ i, 352 ≤ i → i < 360 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 352 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 360 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 34 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 34 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938462891525470778027933696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101533__k11_aux

theorem PEqualNP.Outside.V_meta_101533__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462891525470778027933696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462891525470778027933696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101533__k11_aux.upper, PEqualNP.Outside.V_meta_101533__k11_aux.lower⟩
