import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100749__k11_aux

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

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffa0a0a0ffa00000f000000000000000ffa0a0a0ffa00000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffccccccff000000f000000000000000ffccccccff000000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffecececffa00000f000000000000000ffecececffa00000f000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_125
def pairsG : List (Nat × Nat) := [(21, 85), (24, 88), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (37, 101), (44, 60), (45, 61), (45, 109), (52, 60), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (69, 85), (69, 101), (72, 88), (73, 89), (76, 92), (77, 93), (77, 109), (80, 88), (81, 85), (81, 89), (84, 85), (84, 92), (97, 101), (100, 101), (104, 120), (105, 109), (105, 121), (108, 109), (108, 124), (112, 120), (113, 117), (113, 121), (116, 117), (116, 124)]
def r1sG : List Nat := [21, 24, 25, 28, 28, 29, 29, 37, 44, 45, 45, 52, 53, 53, 56, 56, 57, 57, 69, 69, 72, 73, 76, 77, 77, 80, 81, 81, 84, 84, 97, 100, 104, 105, 105, 108, 108, 112, 113, 113, 116, 116]
def r2sG : List Nat := [85, 88, 89, 60, 92, 61, 93, 101, 60, 61, 109, 60, 61, 117, 60, 120, 61, 121, 85, 101, 88, 89, 92, 93, 109, 88, 85, 89, 85, 92, 101, 101, 120, 109, 121, 109, 124, 120, 117, 121, 117, 124]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [49603875788860, 124370262768728]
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
  | 0, 0 => 0xfff000ffe03e03e03f87f07c07cf1dfb18b1cc3ff931936bcdb97fffffc0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff042ffea3f53ef7fb7fafcafcf7dfb5af5cd7ff973b76bcdb97fffffea4d7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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

namespace S_126
def pairsG : List (Nat × Nat) := [(24, 88), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (42, 106), (44, 60), (46, 62), (46, 110), (50, 114), (52, 60), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 98), (70, 102), (72, 88), (74, 90), (74, 106), (76, 92), (78, 94), (78, 110), (80, 88), (82, 90), (82, 114), (84, 92), (86, 94), (86, 118), (96, 98), (100, 102), (104, 106), (104, 120), (108, 110), (108, 124), (112, 114), (112, 120), (116, 118), (116, 124)]
def r1sG : List Nat := [24, 26, 28, 28, 30, 30, 34, 38, 42, 44, 46, 46, 50, 52, 54, 54, 56, 56, 58, 58, 66, 70, 72, 74, 74, 76, 78, 78, 80, 82, 82, 84, 86, 86, 96, 100, 104, 104, 108, 108, 112, 112, 116, 116]
def r2sG : List Nat := [88, 90, 60, 92, 62, 94, 98, 102, 106, 60, 62, 110, 114, 60, 62, 118, 60, 120, 62, 122, 98, 102, 88, 90, 106, 92, 94, 110, 88, 90, 114, 92, 94, 118, 98, 102, 106, 120, 110, 124, 114, 120, 118, 124]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [85891531694680, 85959982733410, 50707698964540]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x239d0cbe
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x155540001555400015554000155540002a802a802a802a802a802a802a802a8055555555000000005555555500000000aa000000aa000000aa000000aa00000141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x26a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03f00ff03f0f00fcf0f3fffc000fffc0000000f003fccb8e20eebc0036dbcddf2ffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3f6cff63faf1bfcf6f3fffe493fffd4aa1b6cf663fccb8e25eebc55f6dbcddf2ffffffa99eb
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(21, 85), (23, 87), (24, 88), (25, 89), (26, 90), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (37, 101), (38, 102), (39, 103), (42, 106), (43, 107), (44, 60), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (50, 114), (51, 115), (52, 60), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (66, 98), (67, 99), (69, 85), (69, 101), (70, 102), (71, 87), (71, 103), (72, 88), (73, 89), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 88), (81, 85), (81, 89), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 92), (86, 87), (86, 94), (86, 118), (96, 98), (97, 99), (97, 101), (100, 101), (100, 102), (104, 106), (104, 120), (105, 107), (105, 109), (105, 121), (108, 109), (108, 110), (108, 124), (112, 114), (112, 120), (113, 115), (113, 117), (113, 121), (116, 117), (116, 118), (116, 124)]
def r1sG : List Nat := [21, 23, 24, 25, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 37, 38, 39, 42, 43, 44, 45, 45, 46, 46, 47, 47, 50, 51, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 66, 67, 69, 69, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 82, 83, 83, 83, 84, 84, 86, 86, 86, 96, 97, 97, 100, 100, 104, 104, 105, 105, 105, 108, 108, 108, 112, 112, 113, 113, 113, 116, 116, 116]
def r2sG : List Nat := [85, 87, 88, 89, 90, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 101, 102, 103, 106, 107, 60, 61, 109, 62, 110, 63, 111, 114, 115, 60, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 98, 99, 85, 101, 102, 87, 103, 88, 89, 90, 106, 91, 107, 92, 93, 109, 94, 110, 95, 111, 88, 85, 89, 90, 114, 87, 91, 115, 85, 92, 87, 94, 118, 98, 99, 101, 101, 102, 106, 120, 107, 109, 121, 109, 110, 124, 114, 120, 115, 117, 121, 117, 118, 124]
def mpG : Nat := 0x7ffffffffffffffffffffffff
def pool6G : List Nat := [87063807736933, 91513794880088, 119088006652517, 65109310658620, 31250974729048, 94899120986197, 58400068756028, 65005728129596, 94687775774040, 91393602902101, 51811522532668, 87063807868514, 115694326670936, 87064275870309, 124370296454744, 86995358071896, 87098434282069, 94760387500134, 115651578192485, 60676401092668, 81613761111384, 85891531694680, 82717570841688, 87064275870293, 60607615359036, 91617279238744, 94898298706005, 65108807342140, 94683480941400, 84787710999640, 31250974599768, 87115345713250]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 2
  | 5 => 38
  | 6 => 414
  | 7 => 2136
  | 8 => 1279
  | 9 => 62
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc83dc3155ee12e78
  | 5, 0 => 0xee14f63aede4dcb8e7988274e7497a56e0ad4686d88baa62d8726c71d6f77679b9c70b2bb4b1ef6cb2e30a3fa39733069bdd9731945d0a1289dcb3428617fc178567c6a87751369370a661a96d0e89026cd0dfc3692251185d0f3cf95b5b7cc34cc0ae81491b768447cbf6d146a81e4c328111eb2a919ce02a15d59a236449791e0e74b21cdbd73c1be7b1631ac27e8813b9d163112d9af1
  | 6, 0 => 0x232f8d6f21fe232b2161d70f202af72b1fc7b3f71f8e1c2a1f59f2e01f4951721d83fd181ca379b11c347afb1bc898e31b4fce381a6be9501a3c22a31a17f5721862c5a817f6bf5a17e5054717d2312d16cef6ae16cc0cac15a2072c15772796156ec5da15649bf9148a05c4133958aa12f62ab611cc76e7117b6eb21063bff3101026180ff44ca10f16fb550ec867210dfdc9e40ddb1fed0db140450d64ae770c28f2e30bfc75700ba5e8ac0a3af7420a2f024c0a0218dd09d210e409a901a9091b1741077ea35706a6be3806589d0805ac400b04becb9e04b83f8c047c4d1003eb20ac03cabfe0026791d901e21a6a01c6b55201b1e65200eeac4f003fdc58
  | 6, 1 => 0x4f7313a14ec126b24e41ef6b4cc88b5f4c88d5734c1e56634bf0f9c84b6013fd4a722e714a219f00494bada3483f270246d9b8fa462912604546ebfe442b01ba43fb3d234305c2944239d1c8420df0fc406b17813f1eecde3de5acac3d2129203c7165e53b96a0e83b8f33c43944079d38ceb779386e5ce637e1ea7f377f6d1d3701c3713651b677364602ee358a0947342bad8732ecdc4832836c81328111eb32554d22322e2de23153fac4314696aa3101187d30d6b87e2ec17a0f2df728ae2cddbd622ccd673c2ca52ab82c0753bf2be842d32a9f0b382a82de7429d6479c2807207426abcacb2684f6ec260a61cb2530044624cb1ca123f56fbb23b3b0ee
  | 6, 2 => 0x7950d1e778e1058f789afcba78166260776689a2774a7128769b4f5c766cf60e756cf26375026df274becc95742dc26973c9cf5c724b46b4711d1cd77009635a6e81aa7e6df7c40b6c1df2636ba6a15b6b829f3a6a7c5df869efa3fe6859781e67d056d0677234e066c0178465dbb6056559c1f76497634c638b36cd628b6c5f61f71ba261e3f17d61a5ff1f619946db60c3d75e60c31eb85fac076c5edc44f75eab05c45e64741f5e0cd01e5d3febd55cd8c3a45c711a155c646bbf5b5da3775ab6fbef5a75ad375960bc74594311d4591270ca58318af1581fcdba57ba96f9575830ea55ce26b85466ff0f543f391b52d2be7d522fdf42522f30925054b51f
  | 6, 3 => 0xa2cc6d9da2bbe303a22b3cbfa169a27d9ff08aee9fd1ce299f75ba349efdc6609ee68e8d9e6ab0ee9be9def69bceddc99bcc4e0f9a94ac4e99f787af99f20ff79939a0399846e5fc98146bbe9647a358959aff44954b3926952b680d94133e9892cdc50f92079ca791d9678a8ffa129f8fe938f78f91ed798f78a00f8ed6a7a98d3f8ef98cf978fa8cdb9e198c9852738c88c9908c6b83428c2bacff8b72df238ac62d718abe5c558920f373890e09fe8886724487dd490a874ac22a8666e3e185e062078541c41283772c8d8348b743826426708141153a812efffb808fc40d8001d9a57f54d1e87efe8c727ebb9ab77dd076e67dc390fe7bea158a79e308f8
  | 6, 4 => 0xc564f4c9c4b40703c4590881c405e489c3623d29c34f7e96c341d715c31dc0d4c276134ec18e893ec11ed75ac10b2404c0d4d7a2c001035dbf5f408abf446e33bf2e0c2ebf191d62bf089801beab4df6be7b06cfbe67bfb3be20813cbd528f69bcc2567bbbdce0babbd88afcbb564d3cba572ba8ba1a5619b9d21d47b9cd5992b96108cfb798594bb6db1f9ab66b2eb1b57adba9b50617d7b3d276a7b37d4853b36cc8c7b2e9cdd0b28f1c64b2536edab21a17efb200099eb1c169a5b1c02771b19bac48b0634b72aff791afaebf6d90ae853c4cae7bb9a6adf4fb33a9a1fc8da87b7224a84d7033a7f283d3a7659d22a72e3c89a6dae61fa6b3a0d2a6aae1be
  | 6, 5 => 0xee98f09bedf48bd6edd5ee33edb3357ded547d35ed00ef65ecd3b1d3ec9cbcbeea4c6719e9dc5c54e8dffbfae8857db3e839ab62e7ac0757e785b8cee704dad0e6faec14e6980d39e5a6f9b2e564a16ce508611de37095e1e34217c4e3157cc8e2f4c0f1e27f8fbee236de59e235484ee1afe99ee0fafd02e05d2cebdf459989df4548b4deec1ce2de1b51dbdcd1d533da79a21dd9dbb24ad88f3543d883713ed7c5639fd771c69dd4c542b9d37b79b5d32ee758d314e09fd2bf7b37d232ae7ed1c40c12d12d4ba0d0da5483d082643acf8ef8ecce2b2e36cdbc9594cd75a81dcd05934acbcbe275cb78c11acab14746c9439cb4c8285a26c5cf0c20c57362db
  | 6, 6 => 0xffae8cebff68ba9efed3f6a6fd71814efc8ff7dbfc74ac1afbef4b77fb8a9c1afb1b04e3fa9e76eafa9a7e07fa830bc2f9a9a6aaf8ee72bff8876c37f77367f5f759c8b8f74b0d6af67f8808f646d690f5d78a13f5c80888f5606d22f490ecd5f2f3070ef122a658f11927f1ef56230def3b1d47eea976f8
  | 7, 0 => 0x858b50d084fcf620843c3ca080ed2800802870e07c502a807b3f6a5077c039807778738076ca8b507689f950758499e0752c675072f7f9a072b8fbc070a751206eb86ba06e6a5af06cb4f9006702c4b0650a42c061fa53005f79f4605f3e1be05d95f520562d82e05576b58053fd1390538722e05315133052b320004efe59204de04dd04c8ed3704c274a2048b09aa045ad5920453a716044817e30444882204359a7403d1490503b6601303ac647f03ab2eb503a207df037872b202ff5ee202d6b59702c3a51a02af43b60268c7ad02225ac90218019b0209e45301db182601d9bbc601c0a2e7012bbe9a010f314d0104198300e3454100bd3370008cadbf
  | 7, 1 => 0x10ffcc9c10e7aa0c10d7525610c2f5051092fa650ffd77280ff44ca10facef040fa5401f0f4dab8f0e41fd320e41ea2f0e204cb00e150fb00e0131d90d8014360d69f8b30d3721ed0d3044cc0d1cb5990cd5dd230cd582ae0cb37f490c965ca70c51f0e90bda75390ba5e8ac0b9faaee0b802fe30b5267ab0b37ca880b27aa5a0b0790860ad0f4b90a91bd830a8910280a6e173a0a6cb8d80a5779500a4627ff0a43a2c80a40403c0a3ba75e0a35e04f0a16031a0a15f3e70a03363809f56c9e09ec861709e8b8d709a901a90998f67109928d3a098f4acd0975d7d209717e680941860209380fd4090bc32608ff05a508f2a5d908c240fe089a90f10891d3ec
  | 7, 2 => 0x1874ded0186738501815c0da1806591117f731ec17f3691517bf34b417b81d93179f56e01776e90c17756428176dceee175808f017319cfa172d951b17291e961720c06616fee69616f4d72516db87d516ac241d169ee89416672ff0166030cc165ad6cc165248d915ff762c15e7beba15e1007b15c9631715a2072c1557faf4153e33c315383566152e337514e9bf2214a27132146ac20b1451c2091403919013f3707213db80c413cca60e137d159a13525e141335302c12c267c912a986431297dbf812373fbc12244500122291eb1217d218120d0f3e11dd249b11af082f11a581a2119c0cd81171bb40115dfbf9115b86231129b4bb110d86001101aadf
  | 7, 3 => 0x200418631ff036351fb56d7a1f5c86281f53d4e01f4709081ed15e401ec5cdd51e8a09ba1e4bb9171e14bd7d1e0615001df8bd821df150721de9b2d51db97ebd1d48f2521cfffb461cfbd5e31cf51ab41cbc460c1cb7cc3f1caf01861cadccc41c71e4881c355ec21c1b4f211c0f84c21c0da5871bfb7b761bf9dfd31bf5e1041be5404a1be51b771bd7173a1bc4a2331ba8c3501b77b3c31b688d7e1b56186d1ae869901ac69b8f1abab8251aba81ea1aa030a61a8ed1bd1a8af6b41a7a4d4019f6988819edad7f19dea58d19a4fbc219a3b79719a37236195f3bea195324bb193f3be6193520121931313f190d62d619011df918e4ea4e18adc9f5188ddd57
  | 7, 4 => 0x264a7f212604191425fbf88525c8bcd825c807b925a9658c259602d1258e4f9925615580254d36b025490c782546f25f252993fe251ff9a0250a137524eb135124c6e28524a7126b249ed592246cacb82457c97323f4142323dc85f723dab2aa23daaaca23daa7b4235fd2db2341c0f2233bb589231f235d231151c22304fb0d22ee679722b6f43822a62f72227764612273fc40221d024921fc1be721b89a8621af3d442192358f2182218f2174f9112165feb721330ddb211c5a1e20daacc320d44a1520cd6dc520c57e8d20b16fa020ae554020a9d5a3209f5c862095c482208cfc252086e9f0205f05c3205b4efb204a2fe5203127332014f6c6200b1fe4
  | 7, 5 => 0x2d62ead42d457aa52d3aff422d36a8552cd3970b2cd197e92cc663a72c76e7bc2c5b9b5e2c5210522c0bc31d2be875e42be83dee2bbf38c12b895bc02b6264c42b57f9062b4fb9e82b46e2812b4332852b40d7532b2ee6b12aff62512ae907422adb17f52a9d14172a994cca2a8b64882a7f57d22a6230c02a5c92ff2a46533729e34875296f7d68296ceded29689b072931c02929018c1128f77bf628e7344628cc5aa928c747de28b48a2f28ab0abf28a985ec289455042878674028727a44283e12892822d25f28124cda27c49a3a278b7ca5278a5c50278056112773b8db2772f399277030e4274327e327006b9226bde4b626668a43265d76572650a4c8
  | 7, 6 => 0x347febe2347ab70e3441319e33fed9d133af252d33ab5f9133a2557d33a0c5fd335a973e3350d63c33488212332092d73315346132efd1de32d8423c32b82aad3293c93d328181fc327dfa05325fc7243204fa4d31ce7703318250eb317f65343164e7e8311bb38730f8a76830ea050630e893b330c1874830be6335309f5c53307aa7fa3056d5993051f2103029bc5c2ffe65202fce003c2fbed9f72fb9dcdc2fa77c282fa440a72f996bda2f8cd8d72f4f3ae72f3605002f2ce4cc2ee22eff2ea3725f2ea2529b2e5e87332e5aef112e44bd4a2e31d6302e30869a2e2d98992e17c79a2dfeff862df7d7e62dcef4e22da842c72d9f33e42d8fa4172d657482
  | 7, 7 => 0x3b8dcaae3b7246d03b614e5e3b56b80b3af7f12a3ae7c3353ae77a163ad276f63ac53c603aa6996f3a3fb75d3a15bdcf3a12801f3a049dd639f0b0df39d4aad939c3ebeb399d3ed8395d73d239529d45393e29753927368d39170b0e390fc926390150a338fe7c8638cfb0da38ceb77938cb1471386bca8c386169bc384608913845b19638153caa377e35a0373c43c537235dc336d70d0736c87d1936c2c61036bc555f36b8760236b585e236b1bf2b36ae2358366f70bd365a7f0e3652973f3649fda23621d650361b784d35e429ae35d2ac59358a09473582d56735541c583535c065352c5bc1352a8716351f4d2534fd8f9434f5a8ff34b1ebf2349c32e3
  | 7, 8 => 0x44a83e8944a775204484f4a6446036eb4424224d43fe618743f9addb43f68e9f43ed5e4243c39038438a343e434e2aa44345535f432d4a3a42e5da054292ce41428bfec1427f1bbf42652395424cb66c424ae69e4246abff421a610e41dca50e41d1236f41ba6c9041af5a8141add9084168482f4128b85840e9057b40e77b5b40b38b23406ff8b6406732c94062af314043898640383abf3faf4df33f66c3a93f61959f3f1eecde3f0ca2f23ec2225c3ea5f0a53e7ea2cb3e43a00d3e1bb26b3df1af803dbcd7213dab0aa53da1925e3d6d90453d4e2d983d45f12b3d3953f53d2e7dc53d0b30453cabcc2d3c763adf3c2e3a943c2cc8ec3c1464d73bdd40a6
  | 7, 9 => 0x4cd089404cb89b3b4cb0d6d94cafc42b4ca055284c83a5fa4c5cf5284c44d5cc4c1276ec4c0a60d84bf6ce9c4be803844bdc2bbb4bd606374bcddd2b4bb054c54ba9c4c84b96cca04b5bdbda4b49022a4afbefe14adab48d4ad8304c4ac391134abd17144a8523904a77870c49ddea4d49dd75b7498c6bec4982a83a4974c047496638ed495d7fa1494dc8ea492d7257491384b748eba98648d96bda48d1af4748a6f85548a0f85a485aadf048471d16483e998a47a038ad4740aba646e07fd846ccef2a46c41dad468b8dc1463a581f4634331746250cd246235d2a45cf858c45cebaee4598f8e745744023455f45b645553f88454df6fc450872be44e8105f
  | 7, 10 => 0x54ff352254d1cc665497707f549072755476faa3546c81005442c4755422d80d5410e65d54101a5e53fe502253f79ead53da855c53b74a9a537e628e5359c2aa533d8a495336fdd7532dee8452effc0552b0354c529eb8125283bea752747b555249aa2d522f72ed5205269551f3d5ae51d1e6ce51bceae65141d9ee511e7b25511c35dd51187d6150ffbcde50bcc3995091884c50833f63507963dd50460de85025c54b50216f3b50163bdf50145d9c500371b34fdc9dd44fc893494f9dc3754f9b58fd4f3dc68f4f3155844f0792e54ec417a04ebd87044e8b04ec4e50438c4e04f6154deb8f024d76db8b4d5727714d34ddb04d3320ad4d00fea84cdeec90
  | 7, 11 => 0x5bf9ce315bf685265bf3cfaa5beaa7ec5bea40a25be9bf4c5bd7019d5bd210fe5bc1c96e5bb5aa935bb265c85bac8a5f5b70dd165b5bdba75b2f385c5b21f82e5b0e71645af9d14a5ae63bb05acaf7bb5ab41cee5a9e3d925a659f515a3f1ea55a25d20559fde2ca59e7324659d3124059b96e7759b2f5d35998ce0d595a8fb5593190ac5908c12d58ee558458bae348588f44ed585f81d5582e95fb5821f3d65801c42a57896fd0577cac46571ac8f057105f8757070c4f56fefd6556b5173b56b3e7e056b38935569d4a9c566cd1dc56650c99563011c75627727b55eca32755e5f96d55d15a3455cf124055ac02c1556ef3b35566d9d9550f26235506e367
  | 7, 12 => 0x64e4a61b64ccd9fd647e4f74643bb936642b931f63d7187c63d279b563d02d0763a10d9563794d076351347a630a18df62edcbef62e1516562d1bbfe629bae85627e36556236c44d61f799d661e3f17d61dffa8f61c56d4a61c4ca09619ef2b8614187b8612176f4612073696107235260b4ef9f60afac87607aee0f602730d05fe8db155fd6473d5fbd65735fb177df5f7e12cc5f57bf115f543a115f37d0405f0410315ef5e3255ef28c9d5ee901c75ee1b02f5e849fe05e7a70745e21f32a5e0501665dfd2e695de5ef405ddd122b5dd98a345dd449385d9bce225d81b6995d448e255d2a089a5cbea7345c8581a55c6f06355c4483305c4423e25c09abb4
  | 7, 13 => 0x6dc9ac696dc6791a6dbdcfcb6d85dfee6d82a8a26d5cf94d6cfe8d256cf2dada6cf2899a6cec92016ce793366c8e4d4f6c8448876c4f90426c3955c36c0ef7276bdbbe3f6bc734426b9f19b56b9178b06b7f01cc6b7def1f6b4ae2e26b47c2456b34f9f16b181bb96b12ba756af397156ac05b686ab70fe66a5d6d8d6a55685369aae2a569840b4f6974e50a697306c768c9207468c8a28a68afb552687693c667f50e07679e9220679d2e7c6782860067506bad66e94840669225b26688032766545b96662ec6246602c52a66028f3c65f834e665c90ccd65a3f96a65a37ef765a07173657582666566451d654f566d653b971b6534f21a6522b22b64e7d4c5
  | 7, 14 => 0x758df98c758401bd7567283f7559116d753cd87c750cc31e74ffc07c748abf9d7480cfe8747e9d507473effc746f70fc746f14e6743ee0ce73a2ad4573728860736600f4735349eb73528da17318b350730cbc5172fb49e772cc7d5d72c5d43972b66a12725d1312725cb801724f2b1f72311bb1722e46e5720aae9771deeb4971a14ffc719d5243719cff2c71809d01715f0c547154dd3a711d1cd770e818fb70dfdc7e70d40c7e70b1481870abd6ca709b5362709007b3708c04e070509656703d20ac702138a76feafa706fc74e8e6f4173fa6f0d31046ed9ebf36ec677196eb8d1a76eb3f09e6eabb4126e93a4626e7d88a06e295eb96def1a866de78ef0
  | 7, 15 => 0x7d71db577d65015a7d58310d7d475ee27d3b79e17d2177ed7d0061bb7cc503b47caee35a7c8e66227c5a822b7c4de4f57bf5e21c7bf4613e7be6b32d7bd4fcb57bc7bc8f7bc4c7417bb24fc07b92d5907b87862a7b72c8097b6994847b4e07a07b3f20127b2246947b205a2c7b1c5cd87af6e92c7acfe91f7a9af9cf79f6a0b579f31e1879a807f8794784407911f3f07900302378c5b32378af36c178a2fe2178975718788830f1786ac26e785591a8783dceec781831677816723377f5cd5477e1fdbd77dab3ce7799965377805b8c776d562d7755539a76ffd32076f2570576d780d676b79a6b76aa4bf8768628ac760eb67b75eb62dc75b65fd375ae762f
  | 7, 16 => 0x85ab29b3857a9b8085325e8685070f1484f45e3c84e4168c84b54a5f84b16c7584931988848f9194847892e484554d61841fb4a583fc51d983d55b4e83bdb7d783b4117e83b3d1098395fa12838fa9fc8386b1e283772c8d836a57f883420aeb8338b34d83134f6282c7909582af60f18266625e82649a2082483f678215a08081ab1ba0818ecbb6817774a2816145a28159c9f08142ead88141899c81123de180c26a0880b0623380761e007fefb15a7fd9683d7f7740317f6643967f4cf4837f1ebabe7f0d5c5f7f01dd537ebd748f7eb5b3787e89b94e7e5e499c7e36f1407e1641fe7e09bf007e0913087ded75287dd0fff87dbea5f77d96e0037d7f39fa
  | 7, 17 => 0x8e112fb38df3f5888dc931fe8da15e9c8d4523778d44168d8d32f1478d31ab898d2739828ce575f98cbb457b8c53b7df8c384a368bef4d348bee0bd78bbbbc3d8b7232308b7186288b4ec28a8b313f378af0edc38abe55c88a9f34e18a702b0889fc154189fbe1cc89b93b5d899abba3898eedb2898c180c897e9e5c8973e9a4890870db88f3d1a288dc4f8288895147886a1e11884a06e78822531b88177ad2880cee8687ef607b87e6404787e5582a87bd0df287bc1b0787629a46875bae168754db4c8746381b86f6180f86cc72ee86a6bff686a577988698f625868e9052868ac88b8687d549867d885d8645f25585d9911b85c8c0fd85af16cb85ad787d
  | 7, 18 => 0x97e1972497cef76497bb0c79979656a297457b0a97332a1496ec295d96c9855e96c3850396b6da3896a4174196908a20960ed42695ac9039957ed42b9575994b95738f3a94cd206b94b5fc8c949cb6d393dbdd189393c6f5937bc7e492cbdb9a92addc80928f3749927e86e49254013c9248a43491d10b0191c827d0919a97cf91945fd991890c5591748ace91704221912d4e19912ca47d9113a2ba9110daea910866ae90faa97290f6c0a690c20f4b90bc028e907f14049079741d907799548ff1716e8f9a66c78f89be728f4736618f212ce38f1c361b8f0d1f5a8ec5d16a8ec1da9f8ebddac68e8f31768e7adc4b8e51afca8e4a8ecf8e446f9c8e2367cb
  | 7, 19 => 0x9dede79d9dbfc3e49db3b2ca9d94ea5e9d735a129d65f69e9d487c209d1992669d0baa739cf785229cbee8b19cbc98229ca0039b9c9763979c975c789c8253ef9c6c5b109c542b6c9c4501d19c39a28a9c16ef6f9c1267809c115c8e9c0cd8479beccdd89bada4e99bab27c59ba2ed9c9b7d68289b6c60a19b69b2ca9b680f909b0e5f319b0985389aff38ec9afd2e339abd2e659a9a9c9d9a94ac4e9a8db0ae9a74c3bf9a71029c9a5d01ff9a5a1d339a552cae9a3d755e9a1ae87b9a0adbb499f0740999d72d4099d39a8b99a96ef6999e74a4993a6305991a769d9907b8ee98eee11398d5e95c98c5d5839886f9ef9876011e981c1dba9805368397fff7a5
  | 7, 20 => 0xa5ecd2b1a5df2d46a5b70c88a5a74b17a5894e32a586cc79a556f62fa52edc54a51066fda4dd9dcda4d55030a4d02f53a4cecc16a4cde5cda4a9a228a476667ba47572e7a458f83ba454e127a450281ba44f2b4aa443ff5ca41cfef3a3d3bf86a3c6529da357bc29a356fa03a2d4b0bba2d128c4a29e7d11a249654ba23c6f93a20951b7a1ff49c0a1c4a359a1bba7cca17419bfa14e09a6a144e972a13bc272a1237ddaa0fe42e3a0c97d86a0c6f477a0ba5741a0aa0458a0a21810a03607f4a00816c6a0033c269fdc60179fa9bde39f7e5b969f73db939f473ef19f2dd7079ef5815a9ebf4db09e9ddfd89e88e1079e5a14da9e57715f9e522e459e18a131
  | 7, 21 => 0xac5bd2c7ac564c50ac52b293ac523555ac2c6002ac2a84c5ac262f19ac20b071ac131e25abf13d3aabe451f8abd1ae2fabb50bbfaba17a17ab983b43ab8d39dcab392a54ab2b35feaafb48bcaafa63baaae7b580aac1d3c5aa98bc22aa95e791aa886d96aa858678aa5056b2aa1f6845aa1d5a1caa0b4670a9f47e91a9c70475a9be5ca7a9b3cc2fa9a9145ba999d69aa964a337a95088d8a93de178a92d13a9a8dbced6a8b53967a82e5aaba80d0559a7f3b0e2a7df69cca7a52599a7a34756a7642426a74de5aaa73751cba736751fa6dfbf41a6d67604a6b9f95aa699e0a7a6971700a67bea5ba66ecf14a6672961a638dc61a616e4bfa610798ba5f12649
  | 7, 22 => 0xb2df2d80b2de4f3db2b73e45b2a1d77eb29ae7e9b2789a5bb26f6bf1b25f9167b25936aeb2590934b2451aecb2115aa0b2050e1db1e2dbb3b1d82ae6b1d6f7a8b1ce3c7ab17be717b163bc1fb14d5fabb134eff2b12b8a76b10fec96b0a26912b09778cab096b845b05ddf64b03607c1b032b5edafe89d7eafe2b6a0afddf874afc067caafbc9eafafb0dd90afa095e0af7c2f46af6debc9af607fceaf473628af2f0684af2ac814af1f112caef18a41aedc33f9aec80526aec2a81dae996afaae92901dae68b58cae322b3fadf88a58adc0bf04adbefb81adadf1bbad5ae6cdad49e388ad3a037dad3007c6ad0898b4acf5c393acc4bd5cac9d4b7eac65e7a8
  | 7, 23 => 0xbbc864ccbbc3745abb8b5491bb3418a8bb08f23ebaf17080bace1b3bbaa00935ba7e2584ba2a447dba1d6aceba1a5619b9b1511cb966b376b951b987b94cd0e8b9375b9fb9113bbdb9012b50b8c36772b89a4bd5b864182bb84bc6d0b82e4e91b7e78a32b7ae08a2b7abe818b7a1f54db78e6097b777c4cfb7774a5cb754e947b739b4d9b72c1aa2b71eda74b71603e4b7103733b6b87180b6a0808bb684474bb678c9cab6783b91b66b2eb1b659775cb63c00ebb5f57ea1b5f18713b5f12616b5e07078b5a4d64fb5a3bbd3b57b861fb574d8fab56d9259b55bb435b5582c3eb54488cab50cda0bb4b86120b434effcb42bb93eb4098ec8b3839ff3b33107d2
  | 7, 24 => 0xc4a048c2c45af3f8c4552337c4427a68c41ba014c4198dc8c3d239f0c34f2e97c3246cf4c31ddb72c31dbbbfc3013315c2f55353c285137dc257be03c24e5a2fc1ef4465c1e6d52bc1e4520dc1d7e97bc1a7f180c19e8ce4c19d24fac18604b2c17e92afc16f202fc1609695c1322c55c0c99b53c0c41093c07bc497c0684832c05b82abc05b6139c047c27ebff84702bfee87bcbf9f4a40bf96f89dbf83f7c1bf7ad17dbf6134c6bf5f408abf3fd4d6bf16cc31bebb03bdbeb062d7bea2e00ebe9910eebe80d422be4a9776be14056cbe0edd4dbdb05b7abdaed146bda6d551bd816734bd67066dbcf52ed7bc6486b8bc53f60abc346a2ebc2492bebc1792bd
  | 7, 25 => 0xcc5c9d4fcc478247cc3dd6abcc32499bcc15e770cb82671bcb7e32e3cb761153cb7526edcb5fe99bcb3ef343cb214f4fcb03894cca9be243ca148ff1c9f0a1b0c9ebfcccc9d6be69c9b8d592c994b0ecc952a32ec945605bc91f10f5c8c84686c8bc9a67c8b0bf57c8677298c861f688c83e3575c825cba5c7e7b523c7dde41ec7d6f5bac7bf2e41c7adb006c7a5d554c75d741fc74f970ac731dc37c7272ac9c671ebdfc65ac91bc647bb61c639282cc61e73d1c5ff39a1c5ee5549c5c6048cc5ba0898c59b4121c57678aac571c750c56630fac55a2346c54c0438c5464492c537b917c53386e3c5321e52c506b13dc4e94653c4a55fa2c4a27a40c4a1cf13
  | 7, 26 => 0xd234f3ead22c0c31d202a09cd1fb5ae4d1e7c978d1d3190cd1b788efd17678aed174ff90d168923cd14c61b5d12d17d1d10a9143d0f9b3c2d0e77031d0d19668d0ced0ddd0af28cfd0942b99d07f9071d07db22ed045cd86d0328d07d02833bad008803ecfdb168ecfcce651cfb91ec9cfa4cb5dcf4d4a37cf4c4c6acf407144cf1008b0cf007eb0cefcf6b9ced100d5ce98c8f3ce860bb7ce85770ace2d735ace21b05ace143b7dcdea06cecdd53e1bcdb88d33cd9e3242cd97494dcd88a925cd679067cd3d5fe9cd37f8cbcd2dcdf1cd203388ccf20270ccd5d24dcccb1e18ccba9fc1ccb0237dccab5ddbccaad94dcc9c318dcc88d239cc669e25cc63f5dd
  | 7, 27 => 0xd90d20c5d8c49050d8c02ba6d8b3a6c1d8ab8c6dd8a943e7d85153c2d8211faad8083958d7f97c04d7f2c462d7d4ee3dd7b762f6d7a57b10d79fc674d786c149d74b9fccd739dc77d72631afd723b091d71d3c72d6e6c563d6cf9d79d6cee20ad69e9c4fd69cffafd67fb7add66a4724d654ba97d64c5e49d633f60ad600ba5dd5fe0f03d5d02e6bd5cb5d14d5c87293d5be59ddd5669d3bd56132d8d5221d85d4e71ac7d4ac1907d4a27a0dd4a25d6ad4550fcad43ee6d4d42cda16d4149cced40d082cd3dcceafd39c51fed3984e2ad37de3dad37a674fd314e09fd2fc7aced2f06e18d2d081b0d2bf91f9d2bdc401d2b03036d275bea4d25ed2d9d240b5b8
  | 7, 28 => 0xe02ea024e0277a65e01c9ac7dfd5d471dfc005fcdfb0ad65df7e4a35df75648adf5d562adf358e02df32c877deea97d0dedfcd84de92ec96de83f0e0de6f68a2de50faa1de4f43d2de096a95dde744e3dda7b50cdd749ccbdd6ea5dadd455094dd1950dedd18b4c9dcc2863adc9f5b07dc8abbcedc8733d7dc730046dc3e8f5edc203b73dc198727dc185a64dbef145fdbbbd8b2dbb49797dba99926db8b9fa6db8828b0db80ec10db6325dcdb57c61adb424db0db3988a3db19108ddb125583daf1cd85dae8fa02dab1d0d2daa84752da706628da600f6bda39738fda208f12da05f54ed9ec8cf9d9c529f5d9baf25ad969bdaed9541a87d9384a3cd92f797b
  | 7, 29 => 0xe84fa8d4e825346ae81a3faee7f9ecdfe7bf7392e776ca17e73c13c8e696a1f6e668c321e619fd63e603d098e5eb0704e5d3c32de5abbc3ae592816be575d4bfe567925ae53031e4e4d8d7a5e4d7559fe4d3fea7e4cb9d88e4b06ecde4adf424e4ad3b7ee4a1cf69e49b19a4e485ba91e4687303e44e0aebe43165f4e42b15fce411372be3fe676ce3e35d16e3d9d697e3d48edae3cd5a8ae3ae8bf7e358905ce329c42fe3006fe2e2a5312be2a40986e293de15e24d3f82e2279065e1e899f6e1db59c8e1d7d1d1e13de105e13c0a65e123dac1e10476d7e0f8803fe0d06929e0c2e06ae0958d46e06867e6e062fcdbe05786c3e0466f40e032c682e02fe6a6
  | 7, 30 => 0xee667abeee5ea42fee5c41c7ee587d50ee50e382ee42a838ee10966dee0f2c2aee0badebede0a3acedc280a3edb1d2a7edaa811fed853575ed7fca7aed046031ecfb6a2aece553b0ecc76811ecb8e4d4ecb0f16ceca7257eec953893ec8630b2ec84c87cec581153ec44e646ec1a5c24ec1a55b1ebf8487bebcdba36eba62559eba35667eb7388ebeb6391cceb477ce2eb31f22aeaf3ab7deae39d92eae1bf4fead661aceac73b67eab89a10eab25453ea993233ea86bbddea72a264ea5ac554ea4dbb54ea4cc358ea410a85ea2c7e8aea267ae4ea0dd1faea010cc7e9d2a346e99e7b6be95de944e8d49d57e8bdf12de8b96856e8975068e8881260e875cb50
  | 7, 31 => 0xf55246cef523895df51b9b1bf4df953bf4c76597f4b52652f4a87c20f4a5a048f494a606f48dc47df4752f4af4628877f42db7bff4216b0bf4182a96f3ebb465f3e928d1f3d3eb8bf3b3e885f38b7a51f3667e36f35e7998f33ec79ef31cbe89f2f00546f2c866d9f2a5904bf293406af28e22a6f264f621f256d183f25253aef25056e8f1ee5b8bf1e5d68df1deea0af1cc1a80f1a46b17f16413b5f14e7f90f0eb88a8f0ca90eaf0c94cbff0c21ffbf0b3f493f0af8180f0999919f0980234f0771b39f02e46a4f02a01e2f008d9a9effe0a6feff34a12efd50b66efb97255ef9d6152ef5f6388ef5ca711ef2bee39ef222639eefdf988ee9f484bee8ec002
  | 7, 32 => 0xfcc3d6bdfcb73987fc792c06fc6c8787fc6a6169fc5978d2fc38c45cfc09642efbdf11d5fbb3eaeffb9fd784fb99fcd1fb7b65c8fb763187fb50a668fb4c1dc1fb48fb2efb44f4a7fb3c0fc5fb3a3182faa06856fa7ade33fa72eb9afa6d2ca9fa67561afa16eee0fa0eb0fff9ff19d6f9dc8960f9a492cff95093e6f921b10ff905cab7f8e643b8f8b68fc1f8876c37f87f3635f85ab196f85763bff7f195c1f7e9b01ef7c4f1aef7aedcd5f7ae3510f7a0f4e2f778a92bf77333cbf766e720f75ce064f75b0221f6fc1b32f6cd4f05f6be1b59f6a6a6fdf6819ca5f67a3747f65f197bf64e45d9f617cac1f5ef30d3f5ed564ff5d07cd1f5c63c0bf5a78aeb
  | 7, 33 => 0xffef333fffed5e5cffe836c7ffe094c3ffdf9f6affd52eb8ffb09ff9ff8e117aff7013abff68985bff49b02fff26c921ff15095eff0e5f39fedb5971fed01455fe9888c1fe3e28e3fdd433f4fdac0e7dfd9c6aa0fd3b8b21fd0886c5fcd3209d
  | 8, 0 => 0xc3965cf0bfe0a830b0609310abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109d68ccf09c00ece09b19a3509362f25092d7b59090539cd08f35af208f2a5d9084ce464082f42f207db97c807c4f17b07a4118e078c230207778738074f5184072f7f9a072b442106f8520306a7e25c069910f8068a022605dedabf05576b580542e9eb04f8aa7204c06354048b09aa0449746d03b7b65303a207df039fa6b50335e21d030b9f2e02c61e3b02b2e7c0029f3d0302211b0c0207384501dbcf08017be39a012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x1ac0a6871ab270b81a8e34071a8a871e1a69146e1a3c9bce19d9378519cec22119adf713194af0fa191da05119056fde18f6971718d249fc17beeb92179e9253168f19c1165c071915ecdf7b15dc6f6415c9f8f41526407d14e4c638143b447a13e03d4013d5d67113b9b2991398ef50137f559c13741cbf13525e1413172ba712afea601297dbf812859ef0127e084312125046120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f7100673930fd78a7a0fc3b1df0f5b4b4d0f3ad1d20f0eb80d0ebf39420e5a47ce0e0815b50dcb36fc0dadfa5a0d82bce40d7d6c860d3268a60c7be21b0c773f860c5d09e50c51f0e9
  | 8, 2 => 0x2788a41f2770017727335ae826e82b0126bb1858263c19f42629e4ba2617efd52603f20d25b09a14258b0893254a64ef25050bbd24c6e285248ae71724582c84242898c82406283b23d66c0123c8f7f123771c9922cbe4a522a83ace227957f722628db6224ab559216a7a5e213adaef211ed87820fe59dd20e76f1520d53b2f20d44a1520c162cc209f67772073dbac20413c611f6c42e51f598dcd1f521a9e1f3737ef1f233dd11f1de2f31ec5cdd51e1f0c7f1e0615001dedaf2f1de9b2d51dc4a91f1d6cc1251d48f2521d29cf891cf51ab41cca14431cb620801c4f9d401c429a3b1bfa5e071baa89ce1b7a5e6c1b5837d81b2c93f61b23c1681afe2ed5
  | 8, 3 => 0x340a2dc333fa8a6f33af252d3380ffa7335439d7330fd5ca32f7a626326090e2321af59831e4c1ee31caa44b31a90883316461b03157935130f8a76830ef0df930be63352fa0f73f2efb36e42efa42272ee480802ecb0af82eaf12402e8161812e5e87332e5ad0f42e4d59812e1d54c32de250752dc2dfc42d9c2f0a2d8fa4172d85324f2c76797b2c75d4d22c54b4db2c07c3d52be60a062b7606152b6edaf12b6276682b61d0852b1fd4852adb030f2a92cbe42a7f57d22a709c152a4383fa2a23fcd82a134ad92a03bd0c29cf964b29c1469029bd37e2299e18fb2946da27292cd5a028f77bf628e43b1e28d33cda28c93b4a28c7ba93283e128927b71d74
  | 8, 4 => 0x3fb6052e3f96d4a93f6bf1183f3c68383f2f8ff33eaffdf93ea9d6383e95daab3e8e344a3e70b6583dd5d1c13db6d5af3d79f0be3d6e44253d64d1663d5b38783d421e443ceb48163c82caf53c5a87423c5548163c4fa8a53c1a0eb13bef7fd43b7a38d33b7246d03b6409d33b6203c23ae77a163acd677c3ac240543ab903833a93fdb63a5d6d8d3a4adc8f39def1f93958a0f3394fb8b4392c4c5d38e1339038b59803379bce513799a41a37839df337599ab23758d8c136c21e2336b8da2f36703f8936650291362d840b3621d650360eea82360b263135d682b2357b3705352c5bc1351f28e7351a71ab3517af4534fd8f9434fa3e9534f241283415ef49
  | 8, 5 => 0x4c976bcf4c3413564c197ce34beff0934bb054c54b8bd0864b7de2204b53c2cf4a3e124249f943504982a83a4979bcf24974c04748c49ed048812873487a726248729a87485d335648262bfc47fa03ff47b97a1f47aeab8247aa8650479eb2bf475dbbe84747e7a84729fcca4719203d467d24f34674aa7a466ebc01465f8381462e36a1460f732745f2116545c4a49d4553225e455186bb454ab35b451c491b44fac76444a1f9124464ac9d4424224d43ef3faf4328eb01431145a443007ac442b3a25d42a966054273a13c426ce2424210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b40fbaa5140bb7374404f1c0b404bf1993ff68f7c
  | 8, 6 => 0x5ab1743c5aa50f235a659f515a3189ca5a04d7e25998ce0d58d9d41758afec955843cc14582c6ced57d4acff57897d185709eed656fefd6556f6dacc56cab36256bc14ea5627727b55cccda355b5695755b0691a55802c59555817c95531749d54faa4b654e22ead54b439e85497707f548865cf547a381d544945c953f2a6e153af9a6d53a138d5536d36bc52f4ce4052d9dbb352d7e4e852c743405288adbf528778155259d3f65214412e51e8ca4851b693ab5184b1505169f3c25146eedb50a4bc874fd860234fb656414f47666b4f3dc68f4f23b3f54f0792e54ef8d9b44eca5aec4ea4dd984e8b04ec4ddd2f934d8b8bdc4d654bd94d625a1e4d1f0d0a
  | 8, 7 => 0x65a07173658d4dec6589e6d0657e3cb1653f8376650d018564ea79b1648b31c7640b0b2163edca6b63e0daa363c0dad363794d07632cf89862e4a82462e1516562df2e226256236e623d59bb61cbcfb861c4ca0961aab76f619d587e615fcb7161437d3a612176f4611f4c9560de9ed7606bdc576068b1075ffebdc45fe8db155faa0f485f9c88fb5f42f66a5f0aed525f0070025efc72495ee1b02f5ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d220a4f5d17cb925cf92bd15cd9d4965ccd19515c99a7b05c4f4d0e5c19f3645c09abb45be9bf4c5bd7019d5b642e405b4549cd5b104e755b03cc9f5b0107145abc8ed0
  | 8, 8 => 0x70c409cc709f29e0709007b3706ee542703826c06ffb47d66ff842d26fe72bac6fe334a96f08a1796efb5b9c6ee24f846ecdba586ecbe70b6e9f6f316e6019a66def1a866deb298d6ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ce1db266ccba2d86c9dac1a6c7230226c6fb5386c53776b6c3fb0cc6c2af9786c21c35c6c0355d96be59fe46bdfc9916bd100ab6ba28d866b6945db6aad1ab56aa6156169a020e96992b6f76990f250698745fb696c7d4d6905f1de68cac957689a8b93687693c6686b79bd6820446d67fd978d67faecc967c38335679d2e7c670c27f966b03c9966a00faf668492776633c4bb661c891c65b7cff065a9e55465a3f96a
  | 8, 9 => 0x7c5139427c35fc257c29ac4f7bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a73dcc57a72d5957a4a86af79eed83c79eac4a479d6d6de796de2c77947844078bbf1df789c2ad678684b4e781bbe887761408c775fe21d7703944876f5200b76ce82737665f6b47656ba3b763fb6b17610422375ae762f75a33844757c98e9757993917546e97a7506df3b748abf9d744b2fc67433b9e77432ac4a74202eff741e585273f2d57473effae773d6544573c806ee739aba4d736600f472f0848b72973ea3723112c2722f1a60716e180b712eded37124643071219ea5
  | 8, 10 => 0x88d9bf0888895147887fc317887d9a7e8836d17687eccaff87d44ae6878f7c00873e4523873abcfc873a781286b12f5d86b0ee8f869920c38679d8ee866a8faf863e8dca85e9baae85a5fba685618e778529b7e685096e7584f45e3c84cb225e84c7ef0684a4eb09848e733984833e2e84554d618379858d8338b34d8335bccb82bdd06b82912c538245fc6c81a96b4a81825f16817a4a49816091638147473580f8674380bf2f2980761e00805cdfa18059a252800163fe7fe33ba27fd0a08c7f4e6f717f3218677f19460a7f07cb617eb1fcf27e66cd0b7e439ce07e3282a17e29b6107e29734e7e22d36f7ddf8e827dbe67387cd1c3137caee35a7c9d6db9
  | 8, 11 => 0x96f806e596bfd52d9676bde9961097e395f6170295beaa369575775e9501a0859462b9ff943c37c09422854893ef512a93808039936e5d7d92e0a5cc92b76c1d926d21cf925f47ca924c0e4492271bc392251e76920cf37f916cbbed913ca0a890f3b9b090bff9e990bdf75290bb5efa904481bd9016997d8fd5b8278fac9e2b8f7e85b78f0d1f5a8ebcff4e8e51afca8e446f9c8e2a5d028d9263128d8d8c8c8d7d2b808d7050208d6196138cf9d90f8cf5db518cbb457b8ca08ee28bfe1f158bf9ac1f8bf8ef468bd5dd3d8b44b64e8b313f378af699a08af104c38abc432d8a80765f8a59084f8a31c07589e55ab8896c6154891d8b73890870db88f3d1a2
  | 8, 12 => 0xa443ceb6a4219285a3d3bf86a3bc95ada3a5a005a34e479da2dc573ea2bcd0bba2856c09a250b03aa22ad984a1f93924a1798e48a1227608a11191f4a0cdf1f5a0996627a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9f9d36f59f7083209f665d639ed6f20d9eb0b8559e7fde839e6b37349e57715f9e3da5289e2ebeaa9ddc40279d99e6009d7dd3be9d74f3089d5b548d9d4346a79cc887c49cc2dcc39c975c789c702a6a9b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a24df759a1ae87b99f3538199e605dd99a889eb9980045f99601a5b99563c299953801d98a02c33988a940b9856c76d980b9786973ed5bb971d1063971b78fa971576b3
  | 8, 13 => 0xb07cfb78afe6373aafb0dd90afb0ccd5af18598aaedf1bd4aec42586ae42d19aae13f666ae0204a9adeac070adb40031ada8e087ad3efc7bacf5c393acd12ef0ac905a35ac857047ac0707d9ac040c56ac03c689abd1ae2faba938e9aba72f48ab8d39dcab8343f3ab623f55ab5143c1ab31a285ab24231eaae6729eaaab0016aa913bfaaa8f5ebaaa83b7faa9dcb0daa9167427a8b166afa87d0737a854886da850758ba8249728a7d6ccb2a7b45779a7a52599a7a34756a787170ba7451c10a7325707a707e295a6ca2c42a6c36e48a69ea38aa641cd3da6132c8fa5e1048ba5b90342a5979a20a595d4a4a54897d8a4c972f6a4c3c76aa4c18116a46f7ccd
  | 8, 14 => 0xbdadf2e6bda79e73bd29a123bceb6dddbcb2b5c1bca76cc7bc61b383bc493651bbec2fc5bbe65413bb73ec4ebb314856bafd5248baf6b536bac7e909ba84f501ba7e2584ba6412eaba5dd02cba193071ba0fad65ba0d321fb9b6b765b9797ea2b94a71c2b91eec95b917cd8fb91526ddb8a6039ab893fc46b873dd03b7f3667ab777c4cfb7304f88b6e81122b6c6f64cb6b9fdb8b6b87180b6ad522db64c94f2b6074455b5f3d32ab574d8fab54ee1f2b5416367b4bc9425b428e0a8b3a73663b398956eb38388a0b36f1e86b359fd8cb3491b5db3294770b2f97e81b2eae545b288bb04b2840b19b270e6dfb1c7f7b8b1b9b89cb1835a13b12b8a76b0ba412e
  | 8, 15 => 0xcb4cccc0cb0bf4d2caff024acaea6e3dcacc134fcaada87dcaa8a944ca6f605dca247a61c9ebfcccc9c2ec3ac95ae30ec93813c2c88e04d1c8056c20c7bf2e41c78ef939c74fc98cc749d4ecc712a95cc6ac745fc665ab70c647bb61c5d12534c5abd254c57e8c6bc57678aac56e85b2c541960cc4fea445c4c3a943c4724e40c401c7bcc3fbbc62c3de79fcc3c94e1ec397ce49c3951c46c35c2706c31a71ffc2f82f95c25b793ec24a4dcbc24687fbc2054b3fc1e4520dc1c961a3c1c7c6d9c1a17268c13ca045c1162fb5c0b1d38bc05ae385c01f313fbffa6377bf604b5fbf043721be91cc00be9151c1be46a967be447e4cbe3cff8dbe33af47be137c31
  | 8, 16 => 0xd7575791d744e4e4d7202886d70629ebd702bf77d6d9413cd64c5e49d6069045d5a17579d5785759d56e1b5dd56ac50dd5615f69d54d50f2d544fd3ed4f48d21d4e71ac7d4a43cbbd4950c5cd46d5c29d4555e61d4289873d4029aa7d3e96be5d3dcceafd3c2bc15d3770f2dd35e22d2d3360f72d3261dd9d303e22ad2f20251d2ef6187d2ef3c3dd2e7ae7fd292fa8ed220727dd1bae1c4d170931fd134612bd0cad57cd0a58c92d0a04b2cd08ef8b3cfe6e6c3cfa4cb5dcf7e006acf2bfc21cf0f4546cee4c0d7ce88a557ce21b05acdfdc547cd8669b3cd75390ecd3d5fe9cd12eb77ccf611f9ccaea0ebcc498e70cbf52518cbc2a3a1cb9ed109cb56f0a8
  | 8, 17 => 0xe548998ee5439b84e4fa4eb6e4f1973be4ee52bee4c69a9de48b24f7e4491768e3e7eb29e3db6be9e39c45fae3006fe2e2b31bb3e2699555e24d3f82e1daa23be1b418c1e18cd7c5e145aa89e11b01c6e0ad28e6e079795be052c65fe02ff8c6e0183b01dffc3c88dff6d8e6dfdc66f4dfdbee33df995cf2df7e4a35df752a01df632782df333469df3041e7deea97d0ded08536dec9a6b6de2301cdddcd7784dd836026dd2676c2dcdb46dbdcae7700dc730046dbcd82d2dba8f6f6db9cc1d4db22e5a3db1f1e4fdb1011a3dac79d07da67937eda3e4308da3bba91d980a4dad92f797bd909a4cbd8bf007fd8a058a1d886ad6cd85153c2d7a55292d76b586d
  | 8, 18 => 0xf2becd6af29d48ebf28e22a6f2721ab8f2301733f1c13b9ff1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff09436cef07ed1b1f02010b5efced22eef8f5aa1ef602a22ef56e089ef463ff4ee9ef714ee48f08aee43f5cfee40ed3bed529dd5ed4cb68ced235708ec628b55ec49cb77ec02065cebd29a6deb9a0147eb6e52dfea5ac554e9ece1f0e9c11186e9b0e5b2e98d012ee98519f3e955a311e917f60fe90c618ae8975068e8509b6ce815afe5e7b46f4be7ab06f8e7a23e5ee79942e3e7919837e7484ecae6ede709e6dd75bfe6c9add1e6b6c017e646e807e60659a2e5ca1755e5b9d19ce5b3348ae567925a
  | 8, 19 => 0xffa59132ff42f187ff1600c5ff11ddb5fea82cddfe9888c1fe27bbcafe2600bafe1aa226fe02d276fdcbb131fdae81a5fd7c02acfcfd74c7fcd07d12fc959272fc6c8787fc481500fbdf11d5fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb6d6566fb443382faea3f8cfa551912fa3b72c5fa15893bf9305a69f921b10ff891dd94f886cad6f8213c27f81e769cf7e6f7f4f7cc7253f7c4f1aef7705476f6ba45b7f6b1a46cf65a6128f617cac1f6028035f5fca222f5e2e823f5d284e5f5a78aebf589f083f50052a3f4ea3e47f4e5aef1f4a87c20f49d0e79f43ab31cf412b20ef3f7ad9df3e99500f39a63bcf2d80fa1f2d2750bf2cdd8a2
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd8cbb457b85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcececec00000000fcececec00000000f0a00000f0a00000f0a00000f0a00000ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f00000f0f00000f0f00000f0f00000ffff0000ffff00000000000000000000ececececa0a0a0a00000000000000000
  | 0, 1 => 0xececececa0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffff0000f0f0f0f000000000cccccccc00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000f0f00000f0f00000ececececa0a0a0a0ececececa0a0a0a0ff000000ff000000ff000000ff000000
  | 0, 2 => 0xffffffffffffffffecececec00000000fcfcfcfc00000000a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffa00000ffa00000ffa00000ffa00000f000f000f000f000f000f000f000f000ececececececececececececececececffff0000ffff0000ffff0000ffff0000f0f0f0f000000000f0f0f0f000000000
  | 0, 3 => 0xffffffff000000000000000000000000ffffffff00000000f0f0f0f000000000ececececa0a0a0a0cccccccc00000000f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0ffffffffffff00000000000000000000131313135f5f5f5f131313135f5f5f5fffa0a0a0ffa0a0a0ff000000ff000000cccccccccccccccccccccccccccccccc
  | 0, 4 => 0xf0f0f0fffffffff0f0f0f0fffffffff00ff00ff00ff00ff00ff00ff00ff00ffffffffff00000000f0f0000000000000fcecececfcecececfcecececfcecececffcccccc00000000ffcccccc00000000f0f0f0f0f0f00000f0f0f0f0f0f00000ffff0000ffff0000f0f0000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 0, 5 => 0xffff0000ffff0000ffff0000fffff0a0a0a0f0a00000f0a0a0a0f0a00000fcfcfcfc00000000fcfcfcfc00000000e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0aaaaaaaaaaaa0000aaaaaaaaaaaa0000f0f0f0f0f0f00000f0f0f0f000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ecececec00000000ecececec00000000
  | 0, 6 => 0xff00ff00ff00ff00ff00ff0000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000cccccccccccccccc000000000000000000000000ffffffffffffffffffffffffffff0000ffff0000ffff000000000000ececececa0a0a0a0e0e0e0e0a0a0a0a0ff00ff00ff00ff00f000f000f000f000
  | 0, 7 => 0xff00aa00ff00aa00ff00aa00ff00aa00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaa0000aaaa0000aaaa0000aaaa0000cccccccccccccccccccccccc00000000cc33cc33cc33cc33cc33cc33cc33cc33ffccccccffcccccc000000000000000000000000ffffffff00000000ffffffffaaaaaaaaaaaaaaaa0000000000000000
  | 0, 8 => 0xff000000ff000000ff00000000000000ffffffff00000000ffff000000000000cccccccc00000000cccc000000000000f0f0f0f0f0f0f0f000000000000000005f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f00000000ffffffff0000ffffffffffff33333333333333333333333333333333aaaaaaaaaaaa0000aaaa0000aaaa0000
  | 0, 9 => 0xffffffff00000000f000f00000000000ff00ff0000ff00ffff00ff0000ff00ffffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffaaaaaaffaaaaaa0000000000000000a0a0a0a0a0a0a0a00000000000000000ffffffffffff0000ffffffffffff00000ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 10 => 0xf0a0a0a0f0a0a0a0f0000000f0000000aaaaaaaaaaaa00000000000000000000ffffff00ffffff00ffffff00ffffff00ffccccccff000000ff000000ff000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000ff00ff00ff00ff0fff0fff0fff0fffffffffffffffff000000000000000000cccccccc000000000000000000000000
  | 0, 11 => 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffffffffffff0000ffffffff00000000ffaa0000ffaa0000ffaa0000ffaa0000aaaaaaaaaaaaaaaaaaaaaaaa00000000cccccccccccc0000cccccccccccc0000ccccccccccccccccc0c0c0c0c0c0c0c0fffff0f0fffff0f00000000000000000
  | 0, 12 => 0xcccccccccccc00000000000000000000ffccccccffccccccffccccccffccccccaa55aa55aa55aa55aa55aa55aa55aa5500ffffff00ffffff00ffffff00ffffffa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a50f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffff0f00000f0f00000ff00ff00ff00ff00f000f00000000000
  | 0, 13 => 0xa0a0a0a0a0a0a0a0f0f0a0a0f0f0a0a0fffffffffffffffff000f000f000f000ff00ff00ff00ff0000000000000000000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffffffffa0a0a0a0ffffffffa0a0a0a0ffff0000ffff00000000ffff0000ffffa0a0a0a0a0a0a0a0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 0, 14 => 0xf0f0f0f0f0fffff0f0f0f0f0f0fffff00ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f55555555555555555555555555555555555555555555ffff555555555555fffffff0fff0fff0fff00000000000000000ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0ffccccccff000000ffccccccff000000
  | 0, 15 => 0xaaaaaaaaa0a00000aaaaaaaaa0a00000ff00f000ff00f000f000f000f000f000ff00ff00ff00ff00f0000000f0000000ffff0000ffff0000ff00000000000000f0f0f0f0f0f0f000f0f0f0f0f0f0f000a0a0a0a0a0a0a0a0f0f0f0f0a0a0a0a033333333ffffffff33333333ffffffff000000000000ffffffffffffffffffff
  | 1, 0 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0f0a0f0a0f0a0f0a000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00faaaaaaaaaaaaaa00aaaaaaaaaaaaaa000f0fffff0f0fffff0f0fffff0f0fffffffff0000ffff0000f0000000f00000005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f
  | 1, 1 => 0xaaaaaaaa00000000aaaaaaaa00000000f0f0f000f0f0f000f0f0f000f0f0f000f0f0a0a0f0f00000f0f0a0a0f0f00000cccccccc00000000c0c0c0c000000000aaaaaaaa55555555aaaaaaaa55555555fffffffff0f00000fffffffff0f0000000000000ffffffff0f0f0f0ffffffffffff00000fff00000fff00000fff00000
  | 1, 2 => 0xf5f5f5f0f5f5f5f0f5f5f5f0f5f5f5fff000000ff000000f0000000f00000000000ffffffff00000000ffffffff0000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0f0f0f0f0f0f0f0f0f000f000f000f000cccccccccccccccccc00cc00cc00cc00ececececa8a8a8a8ececececa8a8a8a8cccccccc88888888cccccccc88888888
  | 1, 3 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaacccccccccccccccccccc0000cccc0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aa00aa00aa00aa00aa00aa00aa00aa00f0a0a0a0a0a0a0a0f0a0a0a0a0a0a0a0ff00a000ff00a000ff00a000ff00a000a0a0a0a0a0a00000a0a0a0a0a0a00000cccc3333cccc3333cccc3333cccc3333
  | 1, 4 => 0xffffffffaaaaaaaaffffffffaaaaaaaaf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffccccccccccccccccffffffffffffffffaaaaaaaaaaaaaaaa5555555555555555eeeeeeee00000000eeeeeeee00000000ff00ff00ff00ff00ff000000ff000000ff00f000ff00f000ff00f000ff00f000
  | 1, 5 => 0xaaaaaaaaaaaa0000aaaaaaaa00000000fafa0000fafa0000fafa0000fafa0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffff00000000fafafafa00000000fcfcfcfc00000000f0f0f0f000000000f0f0f0f0a0a00000f0f0f0f0a0a00000ececececececececfcfcfcfcfcfcfcfcf0a0e0a0f0a0e0a0f0a0e0a0f0a0e0a0
  | 1, 6 => 0xcccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ecececececa0eca0ecececececa0eca0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0f0f00000f0f00000f0f00000ff00cc00ff00cc00ff00cc00ff00cc00aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0
  | 1, 7 => 0xa8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80000ffff0000ffff0f0fffff0f0fffffff00ff00ff00ff00fa00fa00fa00fa00ff00ff00ff00ff0000ff00ff00ff00ff0000ffff0000ffffffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 1, 8 => 0xffff0000ffff0000fafa0000fafa0000ffff0000ffff0000ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000fffffffffffffffff0f0f0f0f0f0f0f0999999999999999999999999999999990000ffff0000ffff0000ffffffffffffffffffff00000000ff00ff00000000000000ffffffffffff0000ffffffffffff
  | 1, 9 => 0xcccccccc80808080cccccccc80808080aaaaa0a0aaaa0000aaaaa0a0aaaa0000fffffffffffffffff0f0f0f00000000000ffff0000ffff0000ffff0000ffff00ffffffff00000000ff00000000000000ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc33333333cccccccc33333333ffaaaaaaffaa0000ffaaaaaaffaa0000
  | 1, 10 => 0xff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0aaaaaaaaaaaaaaaaaa00aa00aa00aa00fff00000fff00000f0f00000f0f00000ff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000ffffffff0000000000000000fffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 1, 11 => 0xffffffffffffffffffffffff00000000aaaa5555aaaa5555aaaa5555aaaa5555fafafafa00000000fafafafa00000000ecececececececec00000000000000000000ffff0000ffffffff0000ffff0000f0000000f0000000f0000000f0000000aaaaaaaaaaaaaaaaaaaa0000aaaa000000ff00ffff00ff0000ff00ffff00ff00
  | 1, 12 => 0xafafafafafafafafafafafafafafafaf3333333333333333000000000000000013131313131313131313131313131313ffffcc00ffffcc00ffffcc00ffffcc00ffffffffffffffffff00ff00ff00ff00ffffffffff00ff00ffffffffff00ff00ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000
  | 1, 13 => 0xfff0fff0fff0fff0fff0fff0fff0fff0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccccccccccccccc8888888888888888ffff0f0fffff0f0fffff0f0fffff0f0f33333333333333332222222222222222fffff0f0fffff0f0fffff0f0fffff0f0ececececececececa0a0a0a0a0a0a0a0afaaafaaafaaafaaafaaafaaafaaafaa
  | 1, 14 => 0xaaaaaaaaafafafafaaaaaaaaafafafafffffffffffffffffffff0000ffff0000fffffffff0f0f0f0fffffffff0f0f0f0ffff0000ffff0000ffffffffffffffff33333333000000003333333300000000eeeeeeeeaaaaaaaa0000000000000000a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffff00000000ffffffff0000ffff
  | 1, 15 => 0xfff00000fff00000ff000000ff000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaa3333333333330000333333333333000088888888888888888888888888888888ccccccccffffffffccccccccffffffffffffaaaaffffaaaaffffaaaaffffaaaa
  | 2, 0 => 0xf0f0f0f0f0f0f0fffffffffffffffffff00ffffff00ffffff00ffffff00fffff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f555505550555055505550555055505550ccccccccffffccccccccccccffffccccff00ff00ff000000ff000000ff000000ccccccccccccccccccccccccffffffff50505050505050505050505050505050
  | 2, 1 => 0xf0f0f0f0f0f0f0f0f0000000f0000000eeaaeeaaeeaaeeaa0000000000000000ffffffffffffffff000000000000ffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaa8888888888888888ff00cc00ff00cc00ff000000ff000000cccccccceeeeeeeecccccccceeeeeeee00000000000000000f0f0f0f0f0f0f0f
  | 2, 2 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0fcfcfcfcccccccccfcfcfcfcccccccccf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0afafafafafafafaf00000000000000000f000f000f000f000f000f000f000f0003030303ffffffff03030303fffffffff0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0
  | 2, 3 => 0xff00ffffff00ffffff00ff00ff00ff00f000f00000000000f000f00000000000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f000000003333333333333333ffffffffffffffff50505050505050500000000000000000
  | 2, 4 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffffffffffffffffccccccccccccccccffff0000f0f00000ffff0000f0f00000ffffffffffff0000ffff0000ffff0000ffaaffaaffaaffaaffaaffaaffaaffaafefefefe00000000fefefefe00000000
  | 2, 5 => 0xfffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f000ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000cccccccccc00cc00cccccccccc00cc00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffaaffaaffaaffaa0000000000000000
  | 2, 6 => 0xff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000ffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000cccccccc0c0c0c0ccccccccc0c0c0c0cffffaaaa00000000ffffaaaa00000000ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00
  | 2, 7 => 0xf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffffffccccccccffffffffcccccccccccccccc00000000cc00cc0000000000ff333333ff333333ff333333ff333333ccccccccffffffff00000000ffffffffffaaff00ffaaff00ffaaff00ffaaff00ffaa0000ffaa0000ff000000ff000000
  | 2, 8 => 0xaaaaaaaaaaaaaaaafafafafafafafafa05050505050505050505050505050505fff0fff000000000fff0fff000000000aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaaf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0dddddddd55555555dddddddd55555555fffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 2, 9 => 0xffffffff0f0f0f0fffffffff0f0f0f0fffffffffffffffffff000000ff000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e00f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f55555555555555550000000000000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaf0f0f0f0f0f0f0f0ffffffffffffffff00000000fcfcfcfc00000000fcfcfcfc
  | 2, 10 => 0xfcccccccfcccccccfcccccccfccccccc33333333ffffffff00000000000000000f0f0f0f0f0f0f0f0f0f00000f0f00000000000000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a000a000a000a000ee00ee00ee00ee00ee00ee00ee00ee00ffff0000ffff0000fff00000fff00000ccccccccddddddddccccccccdddddddd
  | 2, 11 => 0xcccccccc00000000ffffffff0000000033333333333333333030303030303030ccccccccffccffccccccccccffccffccff00ffccff00ffccff00ffccff00ffccf0f0f0f0f0f0f0f0f000f00000000000111111111111111111111111111111115555555550505050555555555050505000ff00ff00ffffff00ff00ff00ffffff
  | 2, 12 => 0x55550000555500005555000055550000ffff0000ffff0000000000000000cccccccccccccccccc000000cc000000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0cccccccccccccccc8080808080808080ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffffffffffffffffffaaaaaaaaaaaaaaaa
  | 2, 13 => 0x333333003333330033333300333333fffff0f0fffff0f0ffff0000ffff0000f0f00000f0f000000000000000000000fff0f0f0fff0f0f0fff0f0f0fff0f0f01155115511551155115511551155115555555555555555555500550055005500faaaaaaafaaaaaaafaaaaaaafaaaaaaafff0ff00fff0ff00fff0ff00fff0ff00
  | 2, 14 => 0xeeeeeeeeaaaaaaaacccccccc00000000aa000000aa000000aa000000aa000000ff00aa00ff000000ff00aa00ff000000ccccccccccccccccfcfcfcfcfcfcfcfceeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaa0000ffaa0000ffaa0000ffaa0000ffaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaa0a0a0a0a0a0a0a0a0a00000a0a00000
  | 2, 15 => 0xff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc0000000000ff00f000ff00f000ff00f000ff00f003030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00ffccccccffccccccff000000ff000000ccccccccccccccccccccffffccccffff
  | 3, 0 => 0xffffaaaaffffaaaa0000000000000000ffffffffaaaa0000ffffffffaaaa0000eecccccceecccccceecccccceeccccccff000000ff00ff00ff000000ff00ff00fffff0f000000000fffff0f000000000ffffffff0000ffffffffffff0000ffffffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000
  | 3, 1 => 0xffff0000fff00000ffff0000fff00000ffffaa00ffffaa00ffffaa00ffffaa00ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000fffffffff0f0f0f00000000000000000cccccccc00000000ffffffffffffffffccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 3, 2 => 0xff555555ff555555ff555555ff55555500aaaaaa00aaaaaa00aaaaaa00aaaaaaff000000ffff0000ff000000ffff00000000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccff00000000000000005555555555555555ffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000
  | 3, 3 => 0x55555500555555005555550055555500cccccc00cccccc00cccccc00ccccccffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f00000003333000033330000333300003333aaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc0000ffccffccffccffcc0000000000000000
  | 3, 4 => 0xaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeef5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffee0000ffee0000ffee0000ffee0000f0f0a0a0f0f0a0a0f0f00000f0f00000a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaae0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0ffff0000ffff0000cccc0000cccc0000
  | 3, 5 => 0xccccccccfffffffffffffffffffffffff0f0f0f000f000f0f0f0f0f000f000f0ffff0000ffff0000ffff0000cccc0000afafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000ccccfffc0000fffc0000fffc0000fffc000000ff00ffffffffff00ff00ffffffffff
  | 3, 6 => 0xffff0055ffff0055ffff0055ffff00555555555555555555fffffffffffffffffafafafafafafafafafafafafafafafa00000000000000003333333333333333ffeeffee00000000ffeeffee00000000ffffa0a0ffffa0a0ffffa0a0ffffa0a00f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5faaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 3, 7 => 0xffffffff00000000ffccffcc00000000ffffffff03030303ffffffff030303035050505050505050f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f000f000f000f000ffffeeeeffffeeee0000000000000000cc000000cc000000cc000000cc000000ccccccccffffffff00000000000000000fff0fff0fff0fff0fff0fff0fff0fff
  | 3, 8 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0f0f0f0f0f0f0f000f0f0f000ffcc0000ffcc0000ffcc0000ffcc0000ff00ffaaff00ffaaff00ffaaff00ffaa55555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaa5f5f5f5f5f5f5f5f0000000000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0
  | 3, 9 => 0xfffff000fffff000fffff000fffff000aaaaaaaaaaaaaaaa00aa00aa00aa00aaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffff0000ffff0000ffff0000ff0000000055ffff0055ffff0055ffff0055ffffff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccff0000ff000000ff000000ff000000ff00
  | 3, 10 => 0xff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00fcfc0000fcfc0000fcfc0000fcfc0000aaaaaaaaaaaaaaaaaaaaffffaaaaffffffffccccffff0000ffffccccffff0000ff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000cccccccc
  | 3, 11 => 0xffffffffff000000ffffffffff0000005555555555550000555555555555000000ff00ff00ff00ff00ff00ffffffffff00000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0fffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f00ffffccccffffcccc0000000000000000
  | 3, 12 => 0xffff00ffffff0000ffff00ffffff000011111111555555551111111155555555f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a033333333333333333333000033330000fa00fa00fa00fa00fa00fa00fa00fa00ff00cc00ff000000ff00cc00ff000000f0f0f0f0f000f000f0f0f0f0f000f000ffffffff00000000ffffaaaa00000000
  | 3, 13 => 0xffffffffffffffffff00ff0000000000afafafafafafafafffffffffffffffffff00f000ff00f000ff000000ff000000ff00ee00ff00ee00ff00ee00ff00ee00aaaaaa00aaaaaa00aaaaaa00aaaaaa0033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc000000fff00000fff00000fff00000fff0
  | 3, 14 => 0xccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccaaaaaaaa00aa00aaaaaaaaaa00aa00aa0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000ccccccccfcfcfcfcccccccccfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0fffffffff0f0f0f0ffffffff
  | 3, 15 => 0xaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ffffffffffffffffff00000000f0f0f0f000000000f0f0f0f0ffffffffffffaaaa0000000000000000ff00ff00ff00ff00ff000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 4, 0 => 0xff00ffffff00ff00ff00ffffff00ff00ff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0000000000000ffff000000000000ffffffff0000ffff0000ffaa0000ffaa0000ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ffeeee0000eeee0000eeee0000eeee0000
  | 4, 1 => 0xff00c000ff00c000ff00c000ff00c000ff000f00ff000f00ff000f00ff000f000f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaacccccccc88888888cccccccc00000000
  | 4, 2 => 0xaaaaaaaaaaaaaaaa8888888800000000fffffffffff0fff00000000000000000ffeeffeeffeeffee0000000000000000cccccccccccccccceeeeeeeeeeeeeeee0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffa0000fffa0000fffa0000fffa0000cccccccc00000000ccccccccccccccccff000000ff000000ff00ff00ff00ff00
  | 4, 3 => 0xffffffff00000000ff00ff00eca0eca0eca0eca0eca0eca0eca0eca0afafafafafafafaf0f0f0f0f0f0f0f0fb3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b30f0f0f0f0f0f0f0f0f0fffff0f0fffffaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa33333333330033003333333333003300
  | 4, 4 => 0xffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaefffff0f0ffff0000fffff0f0ffff000000000000ffffffff00000000f0f0f0f000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaffffeeee00000000ffffeeee00000000
  | 4, 5 => 0xffaaffaa00000000ffaaffaa00000000ff00ff00ff000000ff00ff0000000000fffcfffc00000000fffcfffc00000000cccccccccfcfcfcfcccccccccfcfcfcff0f0f0f0fff0fff0f0f0f0f0fff0fff0ffffff00ffffff00ff00ff00ff00ff000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f00000f0f00000f0f00000f0f0000
  | 4, 6 => 0xff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0a0a00000a0a00000a0a00000a0a00000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffff000fffff000fffff000fffff000f0000aaaa0000aaaa0000aaaa0000aaaa
  | 4, 7 => 0xff00ff00ff00ff000000000000000000000000555555550000000055555555ccccccccccccccccddddddddddddddddaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee3333333300000000ffffffff00000000fff0f0f0fff0f0f0f0f0f0f0f0f0f0f055555555555555555050505050505050ff00aa00ff00aa00ff000000ff000000
  | 4, 8 => 0xccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcfaaaaffffaaaaffffaaaaffffaaaaffffffffffffffffffff00ff00ff00ff00ff
  | 4, 9 => 0xcccccccccccccccc00cc00cc00cc00ccff00000000000000ff00000000000000ffffff00ffffff000000000000000000ff008800ff008800ff008800ff008800ffffffff00000000ffffcccc00000000a0a0a0a0a0a0a0a0a0a0a0a000000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 4, 10 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000fffffffffff000000ffffffff00000000ffaaeeaaffaaeeaaffaaeeaaffaaeeaaff00ff00ff00ff00ff00ff00ffffffffffffffff00000000ffaaffaa00000000ffaaaaaaffaaaaaaff000000ff000000
  | 4, 11 => 0xf0f0f0f000000000f0f0f0f00000000fafaaaaafafaaaaafafaaaaafafaaaaa00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ffccccccccccccccffccccccccccccccff00ff33ff00ff33ff00ff33ff00ff33
  | 4, 12 => 0xff00ff00ff00aa00ff00ff00ff00aa00f0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0ff0fff0fff0fff0fff0fff0fff0fff0ff0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000f0f0f0f0a0a0a0a0f0f0f0f000000000ffccccccffcccccccccccccccccccccc
  | 4, 13 => 0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffff0000aaaa0000ffff0000aaaa0000eeaaeeaaeeaaeeaacc00cc00cc00cc00ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffff0000ffff0000ffcc0000ffcc0000
  | 4, 14 => 0xfafafafaaaaaaaaafafafafaaaaaaaaaffffff00ffffff00ffff0000ffff000033333333222222223333333322222222cccccccccc000000cccccccccc000000ffffffffffffffff0f0f0f0f0f0f0f0ffffcfffcfffcfffc0000000000000000ff000000ff0000000000000000000000ffffaaaaffff0000ffffaaaaffff0000
  | 4, 15 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffffff00ffffffffffffff005454545454545454545454545454545433333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000ff00ff00ff00ff00ff00ff00aa00aa00
  | 5, 0 => 0xffff0000ffff00ffffff00ffffff00ff00cc00ff00cc00ff00cc00ff00cc00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc000000000000000000ccccccccccccccccf0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050
  | 5, 1 => 0xcccccccc00cc00cccccccccc00cc00cc0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf000fffff000fffff000fffff000fffff0000000000ff00ff0000000000ff00fffff0fff0fff0fff0ff00ff00ff00ff00abababababababababababababababab
  | 5, 2 => 0xff00f000ff000000ff00f000ff00000000ff33ff00ff33ff00ff33ff00ff33fff0f0000000000000f0f0000000000000ffffffffffffcccc0000000000000000eeeeeeeeeeeeeeee00000000000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a
  | 5, 3 => 0x55005500550055005500550055005500ff55ff00ff55ff00ff55ff00ff55ff33333333000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaaffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000
  | 5, 4 => 0xffffffff00ff00ffffffffffcccccccccccccccc0c0c0c0c0c0c0c0ca8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a00000000000000000ffffffffffff0000faaafaaafaaafaaafaaafaaafaaafaaa0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5
  | 5, 5 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00f0f0f0f0f0f0f0f000000000000000033333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aa
  | 5, 6 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffff0000ffff0000aaaa0000aaaa0000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0
  | 5, 7 => 0xffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeecceecceecceecceecceecceecceeccffffffffaaaaaaaa000000000000000000ff00ff00ff00ff00f000f000f000f0fffffcfcfffffcfc0000000000000000aaaaaaaaaaaaaaaaaa000000aa000000ffffffffffffffff0000ffff0000ffff
  | 5, 8 => 0xffccffccff00ff00ffccffccff00ff00fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000eeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfccc
  | 5, 9 => 0xffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffcccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0ffffffffccccccccccccccccccccccccf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 5, 10 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ff00ff00ff00ff00aa00aa00aa00aa00fff0fff0f0f0f0f0fff0fff0f0f0f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff0000000044444444444444444444444444444444ffffffaaffffffaaffffffaaffffffaa
  | 5, 11 => 0xffffffffaa00aa00ffffffffaa00aa00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f000f000f000f0000000000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff033330000333300003333000033330000ffff0000ff000000ffff0000ff000000ffeeffeeffeeffeeffeeffeeffeeffee
  | 5, 12 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffa0a0a0a0a0a0a0a0ffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffccffccffccffccff00ff00ff00ff00
  | 5, 13 => 0xfcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcffffffffaaaaaaaaffffffff00000000ff00ff00ff00ff00cc00cc00cc00cc00ff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa
  | 5, 14 => 0xffccffcc00000000ffccffcc00000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00ffffffffffffffffcccc0000cccc0000
  | 5, 15 => 0xfffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffcccc00000000ffffcccc00000000ffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfc
  | 6, 0 => 0xffaaffaaffaaffaaff00ff00ff00ff0055005500550055005500550055005500ffffaaaaffffaaaaffff0000ffff0000ffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0fafafafafafafafa000000000000000022222222222222222222222222222222fffffffff000f000fffffffff000f000
  | 6, 1 => 0xffffffffffffffffaaaaaaaa00000000ffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fcfcfcfcfcfcfcfcccccccccccccccccff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffcc
  | 6, 2 => 0xeeeeeeeecccccccceeeeeeeecccccccc30303030303030303030303030303030ffffffffffffffffaa00aa00aa00aa00ffff8888ffff8888ffff8888ffff8888ff00ff00f000f000ff00ff00f000f000ffffffffffffffff8888888888888888ffff0000000000000000000000000000fafafafafafafafaaaaaaaaaaaaaaaaa
  | 6, 3 => 0xf0f0f0f0000000000000000000000000fafafafafafafafaf0f0f0f0f0f0f0f0fffffffffffffffffffff0f0fffff0f055555555000000005555555500000000fff0fff0ff00ff00fff0fff0ff00ff0055550000555500005555000055550000ffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00
  | 6, 4 => 0xfcfcfcfcfcfcfcfc0000000000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaafaf0faf0faf0faf0faf0faf0faf0faf0ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee
  | 6, 5 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffcccccccc0000000000000000fc00fc00fc00fc00fc00fc00fc00fc00ff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccffffffff00000000aaaaaaaa00000000ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfc
  | 6, 6 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffffffffc0c0c0c0ffffffffc0c0c0c0fffafffafffafffafffafffafffafffaeeeeeeeeeeeeeeeecccccccccccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x801c0601500400c02004005
  | 5, 0, 0 => 0x3084180801f500011020100240550001100c1e0240550001100c100740550001100c07070055000040201c0601b50001100c100240550001100c1006805500004064020600550101100c0e004006000170440305815500004050130480550001100c1003c05500004020020240550200e0340c02c0560000400c0a024055
  | 5, 0, 1 => 0x1100c2d0b0055000230200e0ac055000080a80c02c0550001100c160540550001100c290a00550001100c0909c0550001704403040095010110200e0140060101100c02014006000110400909805500003094180800150100803809014016000110200707005500004020240180550100300809014016000230202202c055
  | 5, 0, 2 => 0x230200e02c1b50001100c1e0c40550001100c10014005000040443002405500003040090bc055000040202e060055
  | 6, 0, 0 => 0x4020020480b0158000100803818100056000040283006020015800010080881802c1b6000110201c060390158000103f0f8180f4056000040202a0600b0158000c8030383c02c1f6000040440e0ec0b0158000101100c0e0e83860000302818080390158000d8030381806c386000320dc0e0600b07d8000d8350381802c1b60000402002080050d18000cc3200c0e0600b6
  | 6, 0, 1 => 0x1701003054180bd8000101100c1c0600560004600c0e02c41005800118030384502c01600011078300600b1118000100808818014386000320381802c2607d80400c0203020014017000170101100c1810d80002002060200e40560000404430060200158000101404c18080056000030381802c4200580001011038090980560003200c0e02c4107d8000d8030381802c1b6
  | 6, 0, 2 => 0x1100c4f060200158000444e0381802c056010080380c08005005c00010111341304805600004044080384c0d1800010080380c02c1b600004020220600b01580001011020240700560001100c1e0600512d800128230200e02c056000040200207018015800010110600b124056000460381802c26005800044371201802c1f6000040200e0602006d8000c8470381802c1f6
  | 6, 0, 3 => 0x3200c0e0605b07d8000d8030385a02c1b6000040440805418015800010030285902c446000170101100c0e025800010030080b160346000040440815c1801580000c1e060200bc056000040200e0601b159800010550201c06005600004044540380b01580001008038010d03860001100c2d14c200158000101106020148056000040200e0600b1458000c8030380b07c506
  | 6, 0, 4 => 0x4038180ac64015800010080381801456600004044080383a0e18000101100c1818c05600004020180ac620158000202d0081802c05600004044301642001580001003184180800160001100c100b00c01580004410030200980560000404460060200158000440317c101780560005d0200e0300b015800044030402808005600004170080701801580005c0404403054346
  | 6, 0, 5 => 0x400c0e0600b1a98000c8030380c02c1f60004600c0e060200058000100302818080056000690101100c680618000440307820014346000360200e0600b06d8000001100c10024055000040200e02c1b19d800010660200e0ac0560101100c0e02405005c0001003084180800560003200c0e0602007d80001011038181940560001704403054180e5800010080885a02c056
  | 6, 0, 6 => 0x40381802c6406d800010080600b1881b60001107830060200158000101104c0b1c8346000110dc0e0605b07d8000100800818080056000041c40300818015804044700200e01438700017044030400c081800118030380c02c016000170101100c6f061800010111b8180806d6000040440807018015800044030600b1b0056000030780a0600b1118001ac1100c0e0a0056
  | 6, 0, 7 => 0x40207b0600b01580005c04044031e81860001100c10080790158001e0040200e0600b600004044300482001580001011054180980560001100c1002418015800010080600b1dc05600004044760381802d800044031d41802c05600004198080380b06d8000101100c151040560003600c0e0607406d80001008038181cc056000040200e0ac050d1800044030302009c056
  | 6, 0, 8 => 0x4220130608701580005c04044032181860003600c0e02c4106d8002141100c0e0600b600004044840600b015800010080381820c05600004020180808201580001003204180800560001100c100308001580001008038181fc0560000400c0a16420015800010111f818080056000040202206074015800010111f418080056000031f00e0600b07d8000200e0602b0e4056
  | 6, 0, 9 => 0x40208e0602001580005c0404403054186000040208d0600b015800044030788c08005600008040020300b01580004403040090800560000404403070410158000101100c09188056010080380d0600b015c0001008028180800560001100c0e0608b0158000d80e0600b0981b60008a020100600b0158000440306020224056000040200e02c1b0d1800010110c020104056
  | 6, 0, 10 => 0x10111c40804018015c00128040201c060056000030780a060200158000100800818250056000040440303805001800044030400c21c05600004044932480b1b58000101100c0e2440560004600c1802c620058000200e0600b0e41b6000041c40800818015800044030a49023c056000040202202c4101580001003038090bc056000040441c060260158000c8030600b1881f6
  | 6, 0, 11 => 0x170101100c1c061800044030a40c23c0560000400c0e2600b0158000101400c0e0480560001100c100300512d800010112581808005600004044030609701580001003028120800560003600c220600b06d80005c040443006020600004044030540c01580001008038180ac1b60001100c2a0300b0158000100a258180800560001100c1e0602001580000c0e0600b254056
  | 6, 0, 12 => 0x3600c0e0300b06d8000100302820104056000040200e0602b01580004403038090e40560000427c080381806d80000c10030200bc0560004600c0e02c010d18000d803038180801b6000040200204820015800118030389e02c01600017010080881802d8000105c27418270056000040440326c180158000109a008180800560003200c0e02c1f0d18000100803818264056
  | 6, 0, 13 => 0xa70440303828015800010032981802c056000a500c0e0600b0158000d8030381806c566000040202206020015800290040440305405600004044030700c0158000101100c0e060a360001100c292881801580005c0404408054186000040281808026015800118a10381802c016000040440807041015800010110c00c08005600004280020602001580000c0e0841802c1f6
  | 6, 0, 14 => 0x40443002c440d1800010082b81808005600004044032b42c015800044032b018080056000040203e0603d015800044032ac20014346000040201c0603d0158000100807006060056000040200e0601b0e1800010082a81802c05600004020220300b01580004403078590800560000404430060800158000101100ca905405600004044032a0180158000100800820104056
  | 6, 0, 15 => 0x40440306043015800010082c81802c05600017010110201c0618000d8030380b06c6760008800c100300b0158000101100c0e03c056000040440806097015800010112c4a806005600017010030281808180001008008182c00560005d0200e0600b07d800044030b40e178056000040200e1682b015800010080381802c1b6000110201e0602001580001008038182bc056
  | 6, 1, 0 => 0x170101100c15105800044030941808005600004044300600512d80000c0e0941802c016000040449302c6d0d18000101100c0e06805600004044032d80b0158000101100c0e2d40560001701008008180818000101100c9d048056000040443f07018015800044030400c2d0056000040447104c18015800044032cc0c0800560000400c150602f015800010110209b060056
  | 6, 1, 1 => 0x40440e0600b2ed80011803038180043860001100c10080051418000101100c0e024056000170101105418099800010110201c0300560000428002060940158002e84600c0e0600b600004044032e41802d800010080385a02c1b60001100c2d2e00b0158000c8030381807c3860003600c1802c6206d80004403078120800560000400c0a030200158000101100c0e02cb76
  | 6, 1, 2 => 0x113040e0606d0e180000c0e0600b3001b6000040881802c6401580001011198030700560001100c10030bf015800044030b4532f80560000400c1c0602f015808038100300b0140170000400c18080bd0158001e03600c0e0600b600004044bc06020015800010080080c0800560000404403054050d18000c8030381802c1f6000040c0180802f0158000100302818200056
  | 6, 1, 3 => 0x1100c15060390158000441e0602009805600004198080880b01580004403038c902c0560000402002060800158000108804c18080056000043200803818015800010030280b1103460000400cc706020015800304c60381802c6d60004600cc50600b0058000101100cc40240560001100c1e080410158000101100c0e30c0560004600c0e0600b00580000c0e0600b3081f6
  | 6, 1, 4 => 0x404403070050d18000101100c1802cd06000040201c0600500580004403040cf080056000110dc0e0601f0e18000100803818338056044030380d0300b015c00010110c02001434600004044030381d01580004403334180801f60003600c0e02c1b0d1800044c124c1802c6d6000040381802ccc01580004403040090300560000332c0e0600b00580004403040ca2d0056
  | 6, 1, 5 => 0x1100c0e0600b3458040201006020014017000170101100c1503180004403070180e405600017044030781808180001003028180144b600004170030381201580004430060200e4056000040200e0607406d800010080880b014346000040440300809015800044032ac18080056000040200e0ac41015800044030400c0800560001100c0e040090158000101100c6f060056
  | 6, 1, 6 => 0x40201c0602f0158000101100c5f0b00560000402022060990158000101100c7a0600560000400c1802cd601580001008008180144b60003600c0e0602b06d800044c1038183546d6000320200e0600b07d800020220600b0e40560000402002060be01580001011070181900560000400cd4060200158000101100c130240560001134c0e060d20e1800010110200e024056
  | 6, 1, 7 => 0x404419038180158000101100c0e1303460000419808008200158001ac1100c100480560001100c1e030200158000101100c290480560001701008038180ad8000101100c24070056000040200e02c4106d800044030400902c0560004600c0e060d90058000100206020190056000460200e0600b0058000440e0600b36005600004044660201c015800010d70381802c056
  | 6, 1, 8 => 0x404403054180158040440304020014dc70000400c0a080050d18000c803038181d01f6000040440315c18015800010110c05902c4460000436c030381802d800290170101100c1560001100c1e060800158000c8031201802c1f600004044713681801580004403040ca080056000040440321818015804044030341808005700004020220602b015800020cb0381802c016
  | 6, 1, 9 => 0x40200e0302b015800010110fc9d0600560000400c0e060de0158000109f020220600560004600c0e06074005800010033140b0043460001102010030200158000105c00c3e060056000041700307018015800010110201c0143460000400cc52780b005800044033740c08005600004044030400901580005c04044032a4156
  | 7, 0, 0 => 0x4044e30600b1886d70000400c0e0600b0bc1b7000040440e060b4098057000040447100c0e060057000170101100c0e054187000e2044d303818080057000110201802c620e405700011038300600b0e4057000040440e0f00b098057000043840e0600b38005700004044080380c0143870000404403038740145070000400c0e178180bc05700004044033100b104447000df0c8030381802c1f7000110380c02c260e4057
  | 7, 0, 1 => 0x4044030380b3a40570000404403038183a005700004044c40600b09844700004044030606201438700004044350600b1880570000400c0e060e70bc057000040440302c62014e6700004044033105908005700004044030380b39405700017044030381e0600b7000040440302c791880570001100cc10380b01434700004390080381802c0570000404408038180800570001100c2d038181d0057000110381802c640e4057
  | 7, 0, 2 => 0x400cc60600b188057000f0044030381802c057000780101100c0e0600b700004044ef04c0b10405700004044030a4ee060057000040440e02ced098057000043b0080381802c057000170101100c0e08034700004044030380b3ac05700004044030600b1dc057000040440304c18080057000043a8030080c02c057000040c80303818080057000040444d04c180800570000400c0e030200bc05700004044030f8181d0057
  | 7, 0, 3 => 0x43d8080381802c01700011198080380b0e405701008038100600b014018000f504403040ca02c057000f4010080381802c057000080381802c2f0e4057000170101100c480600b700004044030608018805700004044030380b3cc05700004044031201816c057000e2044d30380c02c057000040440303818014f270000400c0a0600b188057000040440e02c410980570000400c0e060f10bc0570001100c2d038ee02c057
  | 7, 0, 4 => 0x4170032741802c0570001100c0e060fc0e4057000000d8030381802c1b600004044030380c364057000a405c040440302c62700004044030380b3ec05700004044031ec1802c0570000400c0e02c790bc0570000400c08038180ac0570001100c0e3b8fa0e405700011038f902c260e4057000043d8030381836401700004044080380c02c057000043e03f038180f40570000404403038183dc0570000438c0e0600b0bc6d7
  | 7, 0, 5 => 0x400c0e3501802c057000040446600c0e0143870004a0d803038180ac057000040c8030380c02c057000170101100c0e0607470000400cff0381802c0570001100c0e0602b0e40570000400c0e0602f0143870000404403038901d0057000113bc030400c02c0570000400c0e028183f80570000400c0b104620bc057000fd0101100c0e02c057000040d40e0600b0bc0570000400c0e02c2f014e6700004044080389202c057
  | 7, 0, 6 => 0x1070101100cc40600b70000400c0e060800bc05700017011060381802c2f700004044034141802c0570001100c10060200141f70000404403088181d0057000170101100c680602070000427c080381801401700004044030600b18805700004044030381841005700000010110c0180800560001100c0e40c0b0e405700004045020381802c05700004044031d06201434700004044030390102c057000040440803818400057
  | 7, 0, 7 => 0x170108800c0e0600b700004020020600b18805700004170030380b014347000df044031201802c1f7000a4430170101100c0e7000a40101100c0e02c347000000101100c1c06005600004044030390b014347000040450a0381802c057000a405c0400c0e02c2f70000404408310180800570001100c0e4240b0e4057000170101100c0e0480b7000040600b188260bc057000040440306020420057000040449f00c0e014347
  | 7, 0, 8 => 0x40446600c0e02c0570000400cad14c0b0bc05700004044034401802c05700004044030602020805700004044a0038181d00570000400c0e0600b0bc05700004038020600b190057000040440843c1802c0570000400c290600b0bc0570004a010080380b1040570000404408038f902c0570000404403038180150e70001100c0e0781808005700004044030381802d0d70000400c0e1d02f014347000170440303818080397
  | 7, 0, 9 => 0x40440312018080057000040440303818015187000170101100c0e10438700017010110dc0e0600b700004044370381816c05700004045170600b4580570001100d150380c02c0570000404403450180800570000404403038180151370001111803038183640570000400cc50600b0bc057000df04403038181d01f70010c0101100c0e06005700011118080381802c0570000404403060204480570001100c0e0600b444057
  | 7, 0, 10 => 0x1100d200381802c0570000404403274180143870000447c0e0600b0bc0570008a044030401802c0570001100c0e0780c02c05700004044034781808005700004044030380b06c3470001100c181d0620e40570000400c0e4740b47005700017044030380c02c3970001100c2d0380b104057000040440e0600b46c05700004044030600b4680570000400c930600b0bc05700000010080881802c05600119044030380b0e4057
  | 7, 0, 11 => 0x170101100c0e060b4700004044030281808005700004498030381802c0170000404408038180144c70000404403038e701434700004045250381802c05700004044030392442c347000040200e0600b07c017000170101100c0e0f00b700004044030f80b104057000040440e02c260145070000448c080381802c05700004044030383c16c05700004488080381802c05700004198080380202c057000040452100c3e060057
  | 7, 0, 12 => 0x41540e0600b190057000e2044d30392b02c057000110b40e0600b09805700011020cb0381802c05700004044080387410405700004044034a80b4a405700004044032741827005700004044030380b4a0347000170101100c150600b7000043e0030603d188057000040440349c1802c05700017010110381809838700004154080600b188057000ba010080381802c0570101100c0e0341802c0580001127c03038180e4057
  | 7, 0, 13 => 0x170101100c0e02ced70005c00c0e0600b0e405700004044b10600b18805700004044034b81808005700004044032341802c05700004044080392b02c057000110200e02c39014347000040443e0600b098057000040440e0600b4b40570001100c100080c02c0570001100c0e0610b0e4057000044180e060200bc05700004044030608718805700004044031200c02c05700004044030381802d2c70001100c0e040ca02c057
  | 7, 0, 14 => 0x4044030380c1d0057000040200e06005004387000040449f02018188057000170101100c0e02c41700004045314c00b18805700004044034bc18080057000043d803038181d001700004044030385b1040570003337c1100c0e0600b700004044e30380b1b434700003038181d02f0e405700004044030389e014387000040447000c0e02c0570001100cc407818080057000040440323818080057000f500c100600b0bc057
  | 7, 0, 15 => 0x136044030381802c057000044d403039340143870001100c0e178180e405700004044030880b10405700004044034cc0b18805700004154660200e02c0570001704403038f902c39700004044032741802c0570000422003038180800570000404403038921d005700132044030380c02c057000040440304018080057000df044370381802c1f7000040449f038181900570000404403038050d038700004044350380b014347
  | 7, 1, 0 => 0x17010110381802c2670000400d38038180143870000400c020600b0145870000400c0e0280b014347000df044030383c02c1f7000040440e2400b098057000a4010110200e02c05700004044031841802c447000040440e0605b09805700004045370381802c0570000400c080381802c1b70000400c0e060870bc0570000400cc60380b014347000040440e0607438005700017010113bc130600b7000044180e0300b0bc057
  | 7, 1, 1 => 0x13d044030300b1880570000427c08038180bc057000040440e1780c098057000044c40e4c00b0bc05700004044370381808005700004044662c40e02c057000040440800818080057000040440b188260143470004a0d8030381802c1b7000042c40e0600b0bc0570001100cc10393c02c0570001100c0e0600b0e41b7000040453b0200e02c05700004044030380b4e8057000044e4080381802c057000040440303880014347
  | 7, 1, 2 => 0x40200e0600b01401700004044031680b18805700004044a00380b104057001440101100c0e06005700004044030614318805700004044035081802c0570001100c0e030200e40570001100cdd0380c02c05700017010030600b1882f700004220030380c02c057000040440303941030057000040446627c0803805700004044220600b0980570000400d400081802c0570000400d3f0600b4f80570001100c0e060e70e4057
  | 7, 1, 3 => 0x40440331012080057000df044030380b1041f70000404403039240d038700004044a1038180143870000404403038f91d005700004044030081825005700004044033149e02c0570001100c0e0600b520057000040440351c0e06005700004044030602051805700004044030a40b014347000110200e0400c02c05700004044030383c0800570010c05c040440306062700011514030380c02c057000170101100c15060057
  | 7, 1, 4 => 0x404403038180154b70001100c0e02c790e405700004044033101808044700004044370380c02c0570001111803038181d00570000404403060620144b7000040440e52818098057000040380b0982f0143470000404408060e718805700004044033140b0143470001138c0e0600b0e46d70000404408038ca02c057000a7044030388f1040570000400c7c0381802c057001490101100c680600b70000404403060be188057
  | 7, 1, 5 => 0xdf0440e0600b0981f70000404403038203b4057000040440324c0b01434700004044035341802c0570004a0d803038180143870004a0d8350381802c0570001100c0e060390143870001100c0b104620e405700004044030386d0d0387000110d40e0600b0e40570001100c0e02c39014e6700004044030600b5300570013d00c0e0300b0bc0570000400d380381802c0570001100c1e0600b0800570000404403060d5188057
  | 7, 1, 6 => 0x33180e0600b0e405700004044030380c2d0057000040440324c1854c05700004044710200e06005700017128040200e0600b700004044031640b18805700004045210395206005700004544030381802c0570010c05c0400c0e0602f7000a70440e0608f09805700004044030395002c0570014f044030380c02c0570000404403038201040570000400c0e1680b0bc0570000400d4e0381802c017000040200e0080b014347
  | 7, 1, 7 => 0x4044033100c02c4470000400c0e0602f0144b7000170101100c0e02c507000040440e0c018014387000040440e0600b560057000040440355c0e02c057000110600b188260e4057000043a803008182500570001100c0e3e4200e405700004044030380b0155670000400c0e060be0bc0570001100c0e060800e4057000040440e03026014387000030380a0600b0e405700004044030600b5540570010c0101100c0e061547
  | 7, 1, 8 => 0x690101100c0e060057000030380b1042f0e4057000040440e06020098057000040440e06064014387000040440356c1802c057000040440804c180800570000404403038180ac1b70000400c0e060d50bc0570000404403038593f8057000a405c1100c0e02c3970000404403038fa5680570000404403038185640570004a010080881802c05700004044ef04c1808005700004044a10381802c057000040440806062014387
  | 7, 1, 9 => 0x457c1100c0e02c0570001100c290600b0e405700004044080380b3cc057000040440803818250057000040380a0c01802c05700004044030392b1d00570001100c0e1d03901434700004044030382c06005700004044030380b57805700017044030b40e0600b7000f5044030400b01434700004044030395d02c05700004044a13141802c057000043d8030380b10401700004045210389c104057000045700e0600b0bc057
  | 7, 1, 10 => 0x43e0030383d0143470000e0600b0982f0e40570001100cc50600b0e405700004154080380b01434700004044030390010405700004044030382802c0570001701162044030380b701003020100081802c0580000400c18080620bc057000170101100c3e0600b70004a0d8030381802c0570000400c0e1640b0bc0570001100cad14c0b0e4057000040440e0600b5846d70001100c0e0600b0e4057000040440803818580387
  | 7, 1, 11 => 0x400c0e0603d59c0570001100c930600b0e4057000040200e0600b015667000040440303887014347000040440e0300b09805700004044660200e014387000e2044d30600b18805700004044080396502c05700004044035901802c05700004044030382058c05700017010110200e060747000040200e0602f014387000043d80e0600b09801700004044ef04c0c02c0570000404506038181d0057000040440e02c41380057
  | 7, 1, 12 => 0xdf044030380b07c507000040440e0600b19005700004044035a40e060057000040440e061000980570000404403060d91880570000001003028180800560000404435038180ac05700008038020600b0e405700004044b10380b01434700004044080600b1880570001100c0e0600b108057000040440331020104057000040440e0c01802c057000a40101100c0e1d0057000040440e2480b098057000045a0080381802c057
  | 7, 1, 13 => 0x404403078180800570000404408038183f8057000170101100c0b188347000044d4b10393402c057000045b8030081802c0570000427c5c00c0e060057000040200e0600b0156d7000040c8030600b18805701003038020300b014018000040456c3681802c0570000400c0c02c620bc0570000404403038185ac0570000404403038185a8057000170101100c0e2400b7000040449f0200e014347000170101100c0e0605b7
  | 7, 1, 14 => 0x11118030384502c0570001100c0e0400c1d0057000e234c0e0600b0bc0570000400c0e0600b5c805700004045312c40e02c0570000400c0e0602f5c40570000404403314185c0057000040443f038181d0057000170101100c220600b700004044c406020098057000040200e02c3d10405700000010110201c0600560004a0100803818080057000170101100c0e1780c70001138cc10381802c6d700004044030380b5bc057
  | 7, 1, 15 => 0x400c0e060d90bc05700004044660200e02c05700004044035e40e02c0570000404403038ca1d005700004044030397802c057000040440303977030057000040200e0600b0bc057000040200e0600b0ac057000040440303820014507000040449f038185d805700004045750381802c0570001100cc10381801438700011118030380b104057000040440300812080057000170101100d740380b7000040440803973060057
  | 7, 2, 0 => 0x111180e0600b09805700004044030600b5f80570017d044030381802c057000f800c0e0603d0e4057000550200e0600b0e405700004044030380b014dc7000170101100c0e52818700017010030380b0bc3470001100c2d038180800570000404403038183f0057000040440e0600b5f005700003304c60381802c057000040440e3e40b0980570010c010110200e060057000040440314c0b5ec057000040457a0381802c057
  | 7, 2, 1 => 0x1190101100c0e01438700004604030381802c0570001100c0e0600b6000570001729c1100c0e0608f7000112c40e0600b0e4057000a7044030389023c0570000404403038be014347000040457f0381802c057000df044030381816c1f70000001008008180800560001100c0e060870e405700004044030390302c05700004044030f8180800570010c05c040440303834700017010112800e0600b70004a010080380c02c057
  | 7, 2, 2 => 0x17044030600b1883970001100c2d0380c02c05700004044030380c2fc05700004044080398502c05700004044034fc18080057000040449a03818080057000116100e0600b0e40570001100cc10381802c0570000404403038d50143470001100c0e13c1802c05700183044030380c02c057000170101100c0e0303870001127c08038180e4057000114c40e4c00b0e40570000404403038050d04b700182010080381802c057
  | 7, 2, 3 => 0x404403038743cc0570001100c2d0385302c057000040440803812080057000040440e1d041098057000170101100c0e0602070018a0101100c0e02c05700004044030389008005700004044030f80c02c057000040458900c0e02c057000040440e0600b14805700004045170602009805700004044030381862005700004044130600b01472700004044030380b61c3470001100c1e0600b18805700186010080381802c057
  | 7, 2, 4 => 0x4638080381802c0570000404408038050d0387000040440308818080057000040440304c12080057000040440e4ac0b098057000110380b0983901434700004044080380c1d005700017010110200e02c4170001100c0e078183f80570001100cc124c1802c05700004044033741808005700004045060380b1040570018d00c0e0600b6300570001100c100600b0158b700004044030806201434700004044700200e02c057
  | 7, 2, 5 => 0x4044030399302c0570000404403038ca2d00570004a0d8030385a02c05700004044030380c16c0570001100c0e1680b0e405700004044030381864838700004044030082010405700017010114840e0609c700004044030381802d917000030381e0600b0bc05700004640030381802c0570001700c0e0600b0bc3970000463c030381802c05700004044082741802c057000041700303818014387000040440804018080057
  | 7, 2, 6 => 0x170101100c0e061007000040443f0380b104057000a4010110380b09805700004045210fc0e06005700004044030381866038700004045970200e060057000043a8030080b0143470000400c0e0802f0143470001100c0e060be0e4057000040440803818658057000170101100c0e2480b7000036540e0600b0e40570018200c0e0600b6500570010c05c1100c0e060397000040440306074188057000170101100c0e0300b7
  | 7, 2, 7 => 0x4044030381806c38700004044020602009805700004044080389e02c0570000400c0e4d00b66c05700004044350381802c1b70000400c480600b0bc05700017010110381802ce07000044181802c620bc05700004044030380903005700004044032a81802c0570001100c0e060390144b7000040459a00c0e06005700004044030880c02c0570000400d990381802c05700004044a003818080057000040449f00c0e060057
  | 7, 2, 8 => 0x1100c0e1640b0e40570000400c0e060740bc0570000404403038d901434700004170030381802c057000170101100cc4060207000040440e02c6467805700004044080380b014347000040440339c4118805700004674030381802c057000040459c0381802c0570000404413060200146d700004044030389e36405700004044030480b188057000df04403038180801f7000e2044d30380b0143470001100c0e060d50e4057
  | 7, 2, 9 => 0x404403368180800570000404408038180154b70001100c0e061a20e40570000404403039a1060057000044d4080393402c0570001100c5f0401802c057000040200e061a002c0570000427c080380206005700004044030381867c057000040c8030380b0143470001100c18080620e405700004220030600b18805700011038100300b098057000040440e1801802c057000040446600c0e1d005700004044030f8180f4057
  | 7, 2, 10 => 0xa7044030380c23c05700004538080381802c0170000400c0e1841802c0170000400c0e0480b0bc05700004045a504c1802c05700004044e3038181b4387000df044030380c02c1f700017010080381802c3d700004044032b818080057000040441839c6209805700004690030381802c057000170101100c0e3e40b7000110200e06039014387000040440e3280b098057000040440368c1801438700004044a00380c02c057
  | 7, 2, 11 => 0x438cc60381802c6d700004044031841808005700004044030381802c1b7000046a4030381802c057000e20440e0600b6a00570000404403038cf080057000040440310462014387000040443503818014387000170101100c0e69c1870000404403038050e0e6700004044370600b1880570000404403698180154b7000040440e0c05902c057000170444600c0e0600b7000040440303879014387000040440803820104057
  | 7, 2, 12 => 0x4044030f00b1880570000400cc60381801438700004044080392402c3470000404403039603b4387000043d803038180800170000404403061ac18805700004044030381839c0570005d044030381802c1f7000ea00c020600b0e405700003038180802f0e405700004044030385a0ac057000040440855c0e02c0570000404403038186ac0570001100c0c02c620e4057000040440304c201040570000400c0e6a80b0bc057
  | 7, 2, 13 => 0x17011b004403038187000040440368c1802c057000040441306020098057001af0101100c0e02c05700004044036b81802c057000041549f0200e060057000040381802c643800570000404418188260143870000404403038920800570000404403060b41880570000404403039601043870000400c0e0281801438700004044a10381836405700004044030389410405700004044030380c080057000046b4030381802c057
  | 7, 2, 14 => 0x40440e02cf3098057000040440302ced188057000040440e06094098057000116cc030381802c057000046c803008180800570000400c0e0841802c05700004044e30381802c6d70001100c0e060d90e4057000170101100c0e1d04170000400c0e1042f014387000040440e060203800570004a0d8080381802c057000040dc0e0600b0bc05700004044030600b6c4057000110200e0600b0e4057000a405c0404403038387
  | 7, 2, 15 => 0x170101100c0e4ac0b70000404403274181d0057000046dc030381802c05700017044030380b0e4347001b6010110200e06005700004044350381802c05700004044030380b014e6700004044086d41808005700004044030380b6d0347000043d8030380c02c01700004044030a41801438700004045210380c27005700004044032b40e178057000040440e061600983870003200c0e0600b0e4057000030380c02c2f0e4057
  | 7, 3, 0 => 0x1701011038181d02670001100cc1038183540570001100cf902c620e405700004038180982f0143870000404403314180143870001100c0e02c39015b97000040200e0600b0141b700004044ef0600b6e00570000400c0e060b40bc05700004044660393002c05700004044032c81802c0570000404403310183f84470000400c0e0f00b0bc0570001100c0e0780b01434700004044032b453014387000040440302c41188057
  | 7, 3, 1 => 0x40441802c62098057000040440324c18014387000040443f0f81802c0570000427c5c0200e0600570000404403038f90800570000400cc40600b0bc4470010c0101100c15060057000040440e0300b38005700017010114180e0600b700004044085a40e0600570000404403038fe1040570000404403040120800570000400c0e0281802c05700004044030380c4000570000400cc60381802c05700004044e324c1802c6d7
  | 7, 3, 2 => 0x170101100c020602070000400cc624c1802c057000040200e060740140170000005c04044030541860001100c100300b01444700004044030381802dbb70000400c0e02c410bc05700004044033100c080057000111180303818080057000a405c04044030380b700004044080380b5bc05700004044030389e1d00570000400c0e02ced0bc057000040200e008180143870000404466039ba02c05700004044031200b014347
  | 7, 3, 3 => 0x43bc130600b0bc057000040440303818015c1700004044037001802c05700004045790200e02c0570006b044030401802c057000116fc030381802c057001be044030381802c0570000404403039bd06005700003038f902c2f0e405700004044030a41802c05700004044036f0180143870010c0101100c0e1040570000404408038182c0057000040440303874014347000040440e060fe098057000040440e1b81802c6d7
  | 7, 3, 4 => 0x404408038180ac05700004044660380b098057000f5044030401801438700004044030381870c057000f6118030381802c0170001704403038100300b7000040381802c260bc057000044180e02c2f01434700004044033141802c0570000405003038180800570000404403061c2188057000040200e0300b0f405700017010110fc0e0600b70000404408038ee3e8057000a704403038a2060057000044d403039341d0057
  | 7, 3, 5 => 0x4044033101820005700004044030392b0800570001100c0e0803901434700004220030380b014347000041540803818014387000040451f0381802c05700004044030600b71c057000040200e0081802c057000170101100c1839c62700004044037181802c057000040440324c1802c057000170101100c0e3280b7000044d5c500c0e02c0570010c010110381809805700011118030380c02c057000047100e0600b0bc057
  | 7, 3, 6 => 0x4044037341802c05700004044033341802c44700004044b103818014387000110381e0c01802c05700004730030381802c0570000400c0e0600b72c0570004a0100e0600b19005700004045ca0381802c0570001100c480600b0e405700004044036f01802c0570000404403039c902c0570000404403039241d034700004044a1038181d005700011304080381802c057000044180e0600b7200570004a010080600b188057
  | 7, 3, 7 => 0xf5044030401802c05700004044030380902c0570000404403040201040570000474c080380c02c0570001100c0e0300b09c05700004044370380b01434700017010110200e06020700004045d20381802c0570001100c0e0600b7441f700004044030385a02c1b70001100c0e02c39740057000040450603818080057000040453103930014387000040440302c620145070000473c080381802c057000040440e06026738057
  | 7, 3, 8 => 0x4044030600b7640570005d010080381802c057000040440303818760387000040440e0600b75c057000040440e048200980570000400c0e0600b75805700011498030381802c1f700004021d50381802c0570001100c2d0600b188057000170101100c13060207000a40101100c0e08005700004044030381875005700004044032740b1040570004a0d803038181d00570001100c0e060740e4057000170101100c18188387
  | 7, 3, 9 => 0x1100c0e0480b0e40570006b0101100c0e048057000040441006020098057000040440e098050d0387000f405c040200e0600b700119010110200e02c0570000004403078180800560000404403038b4014347000040440e03074098057000170101100c0e02cf37001060381802c2f0e4057000170101100c0e0609470004a010660200e02c05700004154080381802c05700017010110380b104267001da044030401802c057
  | 7, 3, 10 => 0x4044b10381802c0570001100c0e0400c080057000040440e060741900570000400c020600b770057000040444d00c0e04805700004044033100b1103470000476c0e0600b0bc057000040443f038180800570013d044030380c014387000040440806074188057000040449d0600b09805700017010110200e0300b700004044032b4b802c057000040440e0c0181d00570000400c0e02c2f01450700004045060380c02c057
  | 7, 3, 11 => 0x1df044d30381802c05700004044032400b18805700004044030605b18805700004044030080c08005700004045840381802c0570000404403038ca080057000040440303818778057000040449f0200e0600570008800c0e0600b0e4057000040200e02c41014017000030b40e0600b0bc057000040440e0600b77405700004044030385a01438700004044350385a02c0570001701003038180bc387000173f404044030380b7
  | 7, 3, 12 => 0x4170080381802c057000040449f038182700570001100c0e0400b1e405700004044031780c188057000040440e2780b09805704403038100300b01401800004044037941802c05700004044030380b790057000040440378c1808005700004044080381842c05700004045e20380c02c05700004044e3038183546d70000404403784180800570000400c3e0600b0bc057001e0044030381802c057000170101100c1802c627
  | 7, 3, 13 => 0x4044030380b7a805700004045e90381802c057000040440e02c260143470000400c0e0600b7a005700004044080381867c0570000479c030381802c0570001100c0e1043901438700004044660200e1d0057000170101100c0e060fe700004044ef04c0b014347000110dc0e0600b0e405700004044a003818250057000040440303818798057000040200e060740bc057000040443f0380c02c0570000404403038410154b7
  | 7, 3, 14 => 0x4045ed0381802c0570000404403038e908005700004044080385e06005700004045ec0381802c057000040440e1f41802c057000040200e0600b7ac05700017010030381802c2f7000044d40e4d00b0980570000400c0e2400b0bc0570000400c0e0605b0bc0570001100c0e0f00b0e40570000404403038203940570000404403038590143870000404403030e71880570000400cc603818354057000040440836818080057
  | 7, 3, 15 => 0x4044080381802c1b700004044030081820005700004044a00600b18805700004044a10380b1040570000400c0e1780c0bc0570003200c0e0600b0141f70000400d950381802c057001ee0101100c0e0600570010c05c04044030381870001103818098390143870000404403528181880570000400c0b1882f0143470001100c0e060b40e40570001701011198030380b700004044030381850c057000040440e060260154b7
  | 7, 4, 0 => 0x4044032741823c0570001100cc1038181d005700004044080381839c057000df044030600b1881f70001100c0e7c80b0e4057000040442300c0e02c0570000404403038203cc05700004044037c41802c057000040440e0804109805700004044032b4532f80570001100cc40600b0e44470001100df0060200e40570000400c220600b0bc0570000400c0e0285902c057000040440e1f81802c0570001100def0381802c1f7
  | 7, 4, 1 => 0x45b0030081802c057000040440304c0c080057000040200e0600b208057000047cc080381802c057000040440e4900b098347000040c8030381802c1f7000043a803008180143870000400c0e2041802c0570000404403030620143870004a0d8030380b1040570001100c0e02c410e405700004044031b81802c44700004044080380c080057000a7044030608f1880570001100c0e02ced0e4057000080381802c39630057
  | 7, 4, 2 => 0x4a010080380b014347000040440e7dc0b7d8057000113bc130600b0e405700004044030380c014f2700004044030380c2500570000001008038180ac056000e2044d303818014387000040440e061f5098057000040440306020188057000042800e0600b0bc057001b60101100c0e10405700004044036d4201040570004600c0e0600b014017000f4011f400c0e0600b700004044c40c01802c4470000400c0e528180bc057
  | 7, 4, 3 => 0x1190101100c0e1d005700004045f90381802c057000a700c0e0608f0bc057000170101100c0e048207000040440803818014387000040440802c41188057000040440e0c00b10405700004044080380b014e670000404403694180800570004a0d80e0600b098057000df00c0e0600b0bc1f7000110381802c260e405700004044080380b1e405700004044030380c5803870000404403060e77e0057000040440324c18354057
  | 7, 4, 4 => 0x4318080381802c057000170101100c0e0d03870101100c080380c0143880003600c0e0600b07c017001b60101103818098057000170101100c0e030747001fc0101138c0e0600b700004045b506020098057000040c8030381801438700004118030381802c0170000400c0e0302f014387001220d8030381802c057000040440e02c411900570001100c0e0600b2240570001100c0e0300b7ec05700004044030381802dfa7
  | 7, 4, 5 => 0x43a8030081802c0570000400c0e060200bc05700004804030381802c05700004044030300b188057000040200e8001802c0570000404403038187fc057000170101100c9d0600b70001100c2d0380b01434700004044037f81802c057000043d8030600b18801700004045210609c1880570000404408038182000570000404403038187f4057000040200e0281802c057000170101100c10060207000030600b1882f0e4057
  | 7, 4, 6 => 0x4044030380c3f8057000040441802c62380057000040200e2381802c057000e2044d30381802c0570001100c0e0788c02c057000040440306100188057000040200e02c410bc0570001100c100300b080057000113040e0600b0146d7000a405c04044080380b70000404403310180144b7000040440304c1820005700004044030f80b01434700004044032480b188057000040446600c0e08005700004808030381802c057
  | 7, 4, 7 => 0x4046060381802c05700004044038141802c057000175100404403038187000044840e0609c0bc057000040200e0600b8100570000480c030381802c057000170101100c0e2780b700004044030382b1040570001100c480600b0141f700004044082b45302c05700004044080381802c05700004044080a41802c0570000417003038181d0057000040200e3b8180f4057000040440303818348387000040440803874014347
  | 7, 4, 8 => 0x40440e3b8fa09805700004044036981802c0570010c0101100c0e0300570000400c0e2480b0bc05700004044033141836405700004044030602009c057000170101100c0e02c34700004044030385b0143470004a0200e0600b0e4057000170101100d470381870000481c0e0600b0bc05700004044083141802c057000040c8030381802c057000040444d04c1802c0570000400c0e0300b0bc05700017010080381802c017
  | 7, 4, 9 => 0x1100cc10380b104057000040201802c3d18805700004044030880b01434700004044030c0180800570000400c0206020014017000040381802ce00bc057000170113500c0e4d00b7000040440e0602b09805700004044033e40b1880570001100c100600b82805700004044030380b015b97000170101100c0e0620970001100c0e02c39014507000040440303a080143870000400c0e061000bc057000040440824c1802c057
  | 7, 4, 10 => 0x113040e0600b098057000040460f0381802c057000040460e0600b1880570001100c3e0600b0e4057000170101100c0e0804170000400cc4060200bc0570000400c0e0600b30805700011118030600b1880570001100c0e0781801438700004044030600b834057000040381802c3d1900570001704403038180e438700004044038301802c0570000482c030381802c0570000404403038181d01b7000170101100c0e0614b7
  | 7, 4, 11 => 0x170101100c0e8500b700004198080380b0f405700017010110381808026700004044e3038181d06d700004044030600b84c05700004848030381802c05700017010112840e0600b7000110200e060740e40570000400c0e3e40b0bc05700004044a00380b014347000f5044080401802c057000040440312018014387000170101100c0e8440b700004044032741808005700004046100381802c057000030381e0281802c057
  | 7, 4, 12 => 0x1100c0e2400b0e4057000170115f044030380b70001100c0e0605b0e405700004044030381802e167000043e008038180f405700004044031d0411880570000404435038181d0057000040440303874014e670101100c1006020014018000a7044030388f0143470000404403038150600570004600c0e0600b0bc0570000404403038741e4057000df044030380b07c34700004044030381802e1570006905c0404403038187
  | 7, 4, 13 => 0x4044034ac0b18805700004044080381821c0570001100c0b1883901434700004044032740c02c05700004044030389e0800570001100c0e0621a86405700000010080381802c1b600004044030380b8600570001100c0e0781802c05700004044300600b014447000110dc0e0600b0141f7000040452127418270057000171283600c0e0600b700004044030400c08005700017044030381802c39700004044030380c85c057
  | 7, 4, 14 => 0x1b605c0404403038187000170101100db506020700004044030621d1880570000404403008182f8057000040440303a1c0800570000400c0e028181d005700119010110380b098057000044180e0602f0143870001100c0e1780c0e4057000040200e060200140170000400cc6038181d0057000040380a2581802c0570004a01008038180ac0570000400c080881802c05700004044030600b86c057000040449f00c0e104057
  | 7, 4, 15 => 0x40440e4c00b88c05700004046220381802c057000040440e0622109805700004044030390b1040570000404403008180144b700220044030381802c05700004044030380b1c834700004044181d06209805700017010110380c02c267000110c8030381802c1f7000040440304c1821c0570004a0d8030881802c0570001100c0e0600b87c057000040440303a1e0600570000404403038200143470001100c220600b0e4057
  | 7, 5, 0 => 0x4894030081802c05700004044033341808005700004220030381801438700004044030881826405700017010110381802c647000043d8030389e02c017000040449f038180980570001100c0e0600b8900570000400c0e1d0410bc05700004170030380b104057000044d4030393408005700017010110201802c6270001701011038300600b700004044031201802c057000a405c040440303874700004045060600b188057
  | 7, 5, 1 => 0x43a8030600b2080570000404403060208a0057000112800e0600b0e405700227044030381802c057000040440e0610b098057000043d8030380b00434700004045210389c01434700004044032b4531d0057000040440306226188057000040200e0300b0140170000400c0e4ac0b0bc0570001100c0e528180e4057000030380b0bc3901434700004044030a4181d0057000040440e2581802c057000a40101100c0b188057
  | 7, 5, 2 => 0x4044030380c0154b700004044030600b8a4057000043b0030600b8a0057000040443f0600b18805700004044030380b1041b700017010080381802c2f7000040440303900014347000044180e0600b0bc0570000404437038180143870013d044080380c02c05700004044031a01808005700004038181d0260bc0570000404403314181d0057000041700e0600b09805700004044030401820005700011118030381802c017
  | 7, 5, 3 => 0x40440303a2c02c0570000404403038e7104057000170101100c0e3b8fa7000040200e008181d00570010c05c04044080381870001100e2b0600b0e405700004044080380b6780570001100c0e0303901438700004044080385a02c0570001100c100300b188057000048a8080381802c057000040440e02ce00143470001701011198080380b7000040440324c181d005700004044030392408034700004044a103818080057
  | 7, 5, 4 => 0x4044230200e02c0570000400c02060200bc057000040440331020014347000a44300404403038057000040200e0600b8c0057000170101100c0e0602b70000404408038182f8057000043180e0600b0146d700004044033280b18805700004044030383c014387000040440e17818098057000118bc030380c02c05700004488030381802c017000040462e0381802c057000118b4030381802c057000a4010030380b0bc057
  | 7, 5, 5 => 0x40440e060e70980570004a0109f0200e060057000040440304c180144b7000048c4030381802c057000040440331018110387000110200e02c410e40570000404403088180ac057000043d8a10381802c017000040440803818354057000040440303828080057000040440e0600b0981b70000427c03038180f40570000404408038180144b70004a0d803038180800570001100c0e060200e405700004220030381802c057
  | 7, 5, 6 => 0x17044033040e0600b70001134c0e0600b014d27000040200e0600b8cc057000f504403040181d0057000040200e02c3d0143470000404403038ed01438700003038100300b0bc057000040440e0302009805700004894080381802c057000045b0080081802c05700011118030389e02c05700004044038c82001434700004044e30380b1046d7000040fc0e0600b0bc057000040440317c0e17805700004044a10380c02c057
  | 7, 5, 7 => 0xf600c0e0600b0e40170000400c0e0600b8d0057000114840e0609c0e40570000400c0e3280b0bc0570000400cc40281802c44700011118030380b01434700004045ae0600b0980570000404403060206e005700004044080602018805700004044030382c030057000040440e0c01808005700004044030384101438700004020100081802c05700004044350380b10405700004044080385902c05700004044370381802c057
  | 7, 5, 8 => 0x40463803818014387000043b0080600b1880570000400cc60380b1040570001100c0e2480b0e40570000415408038181d00570000404403038186b00570001100c0e3e4390143870018a05c04044030380b70001701011624030380b70000404403060e81880570004a0d8030380c02c057000040440e060201900570001100c0e0300b0e40570000400c1839c620bc057000040200e0600b8dc0570001100c0e0600b8da357
  | 7, 5, 9 => 0x4044030609418805700004044930600b0146d7000040440e06026014387000040440b104620980570000404403038188e4057000040440e02c26014e6700004170030381823c057001b60101100c0e03005700004044036d40c0800570001100c0e061000e4057000040449f00c1c06005700004044ef04c18014387000040440e02c79098057000040200e0600b3800570000404403038801040570000400c0e0280b104057
  | 7, 5, 10 => 0x40200e060200bc0570000404531039301d005700004044080300b188057000048ec1100c0e02c057000040440e0c00c02c05700004044033101802c44700004044037c018080057000042800e0081802c0570000404408038187f405700004044b1038181d005700004044038e81802c05700004044030616018838700004044030381c060057000040440302cf318805700004044030541802c057000110381802ce00e4057
  | 7, 5, 11 => 0x170101100c181d06270001100c0e0608f8f80570000400c181882f014387000040440e060800980570004a010080381802c1b7000040380a0600b098057000040200e0600b630057000040440303a3d02c057000040440e0300b19005700004044660200e0800570001100cc4060200e4057000043180e0600b0980570000400c0e0623c0bc057000043a8080081802c0570000404403039f202c0570011905c04044030380b7
  | 7, 5, 12 => 0x40200e0881802c057000040440e0600b9023f70000400c0e02cf30bc0570000400c0e060940bc0570001100c0e3e40b0e405700004044030401821c057000040380b104260bc05700004044033140b104057000170101166803038187000170101127c03038187000a405c040440e02c267000040440303820014dc700004044031b81808005700011118a10381802c0570000400c13060200bc05700004044030a40b104057
  | 7, 5, 13 => 0x170101100c0e0610b7000040c8080381802c057000040200e0300b0bc0570001100c0e3e40c02c05700004044290600b09805700004044ef04c1802c057000040440303a4202c05700004044c40c0180800570000400c0e062418c0057000040440e1d026014347000000101100c0e02405600004046380381802c057000040440803818364057000080381802c3d0e405700004220030381821c0570000400c0e061600bc387
  | 7, 5, 14 => 0x4044c50600b0980570000400c0e02c2f914057000f504403040182d00570001100cc1038180800570001701003038181d02f7000170105c00c0e0600b700244044030381802c057000040200e0080b10405700017010110200e02c3470013d044030380c1d00570000404403060fe18805700004044ad14c0b09805700004046430381802c057000040440e0600b09805700004045060380b014347000040440324c0b104057
  | 7, 5, 15 => 0x24b044030381802c0570010c0101100c1818805700004044031201892805700004044930600b098057000040446600c0b18805700004044030082001434700249010119200e0600b70001100c0e91c0b0e40570000400c1802c620bc05700004044470381802c0570004a0100803818014387000000c8030381802c1f600004044030380c0ac05700004044030385a1d00570001100c0e0785902c05700004046460381802c057
  | 7, 6, 0 => 0x4044030201c0600570001100c2d038180143870000404403500180800570001100cc10380c02c057000040440e02c2693c057001df0464e0381802c057000040443f0380b0143470001100c0e1d0410e4057000f5044030400b1040570000400c0e060fe0bc057000040440303818708057000040440306062015137000040200e0600b0164d7000170101100c0e178187000040464c0381802c057000040440303805140387
  | 7, 6, 1 => 0x170101100c0e03020700004044030881802c1b700004154080380b10405700004044030f8180143870000404403038591d00570001100cac0381802c05700011944030381802c057000170101100c0e060e770001100c0e4ac0b0e4057001190101100c0e08005700000118030381802c01600004044039400e0600570001100cc10389202c05700004044030a81802c0570000404403038185dc0570001100c0e2ac0b014347
  | 7, 6, 2 => 0x4044130600b9540570000404403038871040570004a010080381802c05700254044030381802c057000040465300c0e06005700004020ae0381802c0570000404403274ee06005700011038181d0260e40570010c01003038180bc05700004418080381802c057000f5044100600b0980570001100d2e0401802c05700004046520381802c05700004198030380b0bc057000043e0030383d104057000040440339c62014347
  | 7, 6, 3 => 0x4045db0381802c057000043e00e0603d0980570000400c0a0600b014447000040449f0200e10405700004044030482018805700004046580381802c05700004044030a41823c057000110200e0781802c05700004044030381895c05700004044030081202c05700004044b10380b10405700004044300600b08005700017044080381802c397000114180e0600b0e40570000404403040180144b700256044d30381802c057
  | 7, 6, 4 => 0x40440303074188057000042840e0600b014017000170101100c0e060387000040440803820014347000170101100c0b10462700011970030381802c05700004044030389001438700017010110d40e0600b700004044030381896c057000170101100c0e02ce670001100e5a0381802c05700004044ef04c1821c0570000400c0800818080057000040465900c0e02c057000a4044030380b0e4057000170101100c0e02c797
  | 7, 6, 5 => 0x17010033180e0600b700004044030f81802c05700004044350881802c057000040440397818080057000a70101100c0e04805700004044030701802c05700004044081201802c057000040440304c200143470001100cad0b45302c0570000404403188050d03870001100c2d0381802c057000043a803008181d00570001100c0e3e40b9740570001100c02060200e4057000041700303818080057000040440e06087098057
  | 7, 6, 6 => 0x404408038181d00570000400c0e048200bc057000040440303a6002c0570000404403039600d03870014f044030600b97c05700017010110600b188267000040440303894014347000040c8031201802c057000110fc0e0600b0e40570010c05c0404403054187000170101100c0e060807000e2044d3038181d005700017010030380a0600b7000045881100c0e02c057000040449f00c0e030057000040440308818014387
  | 7, 6, 7 => 0x479c0e0600b09805700004044032780b188057000170101100c0e1d03470000400c10060200bc0570000400c0e0bc050d0387000040c803038181d00570000404403038180801b70001100c1839c620e40570000400c0e030740bc057000040449a0381802c05700004170030380c02c05700017010030380b1042f70001100c0e3280b0e4057000044845c0381827005700004044030380c42c057000040440398418014387
  | 7, 6, 8 => 0x170101100cad14c0b7000170101100c0e0600b7000040201802c6201401700004044039901802c05700004044a0038180143870000400c9d0600b0bc057000170101100c290600b70000404403698181d00570001100c5f0400c02c0570003600c0e0600b0141b700004044030a49002c0570101100c080401808005800004046630381802c0570000404403038189880570010c05c04044030384170000404403310181104b7
  | 7, 6, 9 => 0x4044039a41802c057000170100e0600b0982f7000170101100cc50600b70000404403038410144b700004044030380b0143a7000049a0030381802c057000df044030381807c387000040381802c64014017000040440302c620143470013d0440e0300b09805700004020020600b01444700004046670381802c05700004044039981802c05700004044080381202c0570000404403038be10405700004046650600b448057
  | 7, 6, 10 => 0x4044030380c02c1b70000404403060620154b700004044035d00e02c057000110200e060200e405700004220080381802c0570010c05c040440e0602670001100c0e2cc0c02c057000044d4034d00b18805700004044033105902c447000040440303809060057000040440e1680b0980570000404403038d510405700004044030881802c0570000404403038189ac057000043e01100c9d0600570026a044030381802c057
  | 7, 6, 11 => 0x1100c13060200e40570000404403038201e40570000400c0e2780b0bc057000049b0080381802c0570101100c0e030200140180001701008038020600b700004044039841802c057000040440e060be098057000040450a0380b0143470001100c181883901438700004044e3038180806d700004046532c40e0600570000404403038fe014347000170101100c930600b70000427c08038180f4057000040d8030381802c1b7
  | 7, 6, 12 => 0x110380b104260e40570000400c0e02c2f014347000ba010f600c0e0600b7000040440e060d509805700004198080380b014017000049c0080381802c05700000044030400c0800560014f044030300b188057000040440308041188057000040443503818080057000040466f00c0e060057000040440303820014e67000040440e060260144b7000040440e0600b9b805700004044030380c39c057000040440303a6d02c057
  | 7, 6, 13 => 0x40c8370381802c057000110200e0300b0e40570000404403038010d03870000400c0e028180800570000404403060209cc05700004044030381802e7270000400cc6038180800570010c0101100c0e01434700004044a00381802c0570000404408038410143870001100c0e061600e4387000043e0030f8180f40570001100c0e02cf30e405700004044030381802c5170001100c0e060940e4057000040454e0381802e717
  | 7, 6, 14 => 0x1704403038181d0397000049d8080381802c057000173d41100c100600b700003038180bc3901438700004044080383c02c05700004044030380b9d405700004044180806209805700004045ef0381802c6d7000a7044030a41823c05700004044e30380c02c6d7000040440803a7402c0570000400c0e0602f0154b7000040440e1640b098057000df044030381802c1f700004044034900b18834700004044a10600b188057
  | 7, 6, 15 => 0x4044080381c06005700004046780381802c057000043a8030080b104057000040c8030383c02c0570000400c0e080410bc05700004044038ac1802c05700004044030380c01438700004044350380c02c057000a405c0404403038207000040449f0201c0600570000404408038182d005700004044039dc18080057000043d803038180043870001100c0e078181d005700004044e30389202c6d700004044030381806c567
  | 7, 7, 0 => 0x4044032b453080057000e2044d30380b1040570000400cc60380c02c057000040440e0600b9e4057000040454e0381802c6d700004044030a4180800570004a010080385a02c05700017010f800c0e0603d700004044083101802c44700017010550200e0600b700004044030600b4204470001100c0e0941802c0570004a0d8030600b18805700004044030389201438700004044088e81802c0570001100c1802c620e4057
  | 7, 7, 1 => 0x40440c02c6209805700004044030380b9f00570001100c0e060fe0e40570000400c0e4900b0bc347000042840e0600b0bc0570000400cc60389202c057000119ecd30381802c057000170101100c0e0608770000404403120181d0057001b60101100c1818805700004044080380b3b4057000040467a0381802c05700004044030380c200057000040440e060e00143870000400c0e0280c02c0570006b0440304018080057
  | 7, 7, 2 => 0x40440303818a04057000110200e3e40b0e4057000040c8030380b104057000170101127c0803818700017010114c40e4c00b7000040440303818a0005700004044300600b18805700004044039fc1802c0570000404403038d91040570027e010080381802c05700017010112c40e0600b7000043a8020600b0980570000403818080260bc05700004044033141808005700004044080380b1040570000404403038189f4057
  | 7, 7, 3 => 0x1100c0e0300ba1405700004046840381802c057000a40101100c0ea0c0b70000404403040200143470001100df00600b7ec05700004044030a40c02c057000043d8030381802c01700011198030380b0e4057000040200e008180800570005d0d8030381802c0570005d044030380c02c057000030381802c2f0e4057000f5044030600b09c057000040441802c62190057000040440324c180800570000404403a081802c057
  | 7, 7, 4 => 0x40380c02c260bc05700004044033140c02c057000043d8033141802c017001b601003038180bc0570000400db5060200bc057000044180e060740bc057000040440e060d90980570000404403038f90143870008a010080381802c05700004044032740b0143470000400cc40281808005700004046070381802c057000040440e0c0183f80570001100c2d038182f80570001100c0e0400b0145070010c04403038180e4057
  | 7, 7, 5 => 0x4044030380b160347000040440303818a2005700004044660200b188057000174f41100c0e0300b7000040440324c0c02c057000046c8030081802c057000040449f0fc0e060057000040201802c620bc05700004038300600b0bc057000040440e0600b3800570000400c0e0600ba1c05700017010110380b098347000111180303818014387000040440303818400057000040440e0600ba18057000040c80e0600b098057
  | 7, 7, 6 => 0x4044033101808005700004044bc0381802c05700004044660380b190057000040440324c9202c0570000422003038181d005700004044033b8fa188057000f50440304018080057000040200e0080c02c0570000404403038090800570001100c2d0081802c057000040c8470381802c0570001134c0e0600ba28057000040200e0600b4f8057000040381802c640bc057000040468904c1802c0570000404403060e7080057
  | 7, 7, 7 => 0x4044038c81808005700004044030600ba3805700004046500200e06005700004044030885a02c0570001100cc40781802c447000041540803818080057000170101100c0e060be7000040200e02c050043470004a00c0e0600b3000570000400c0e0600b2f405700004044371201802c05700004044030602b1880570000400c0e0600ba34017000040440303818a30057000170101100c0e1680b70000400c0e0600ba2c057
  | 7, 7, 8 => 0x1100cc10600b18805700004044b10381808005700004020ad0081802c0570001100c0e0780b1040570001100c0e030740e40570000404403038050d14b7000f5044030400c02c05700017044030380b10439700004198080380b0bc057000170101100c0e060d57000040440343c1802c0570000404437038181d005700004044031203c02c0570000404403038f902c0570001100c0e048200e4057000170101100c0e0604b7
  | 7, 7, 9 => 0x1100c9d0600b0e405700004044030383c1d00570001100c0e0405e0300570000400c0e0600ba48057000040453103930080057000040456c04c1802c0570001100c10060200e405700004220030401802c05700004044030392b0143870001100c0e0e4050d0387000040440e0600ba4405700254044080381802c057000040440306062a400570000400c0e3b8fa0bc057000040440ea3c0b09805700011118030381802c057
  | 7, 7, 10 => 0x43e0030380c0f40570000400c0a0600b08005700004154080380c02c05700004044080380b01450700004044030381802e947000042200e04c1802c057000170101100c18080627000110d8030381802c1b70001100c100600c08005700004044030380b06c677000040460e0381802c05700011118033141802c057000170101100c0e1640b70000404403038fa0169370000400cc70381802c0570000400c0e0602b0bc057
  | 7, 7, 11 => 0x4044030380c21c0570001100c0e06039a680570000404403310181d0447002990440e0600ba6005700017010110200e06038700004046970381802c0570001100c0e02d3a0e405700004044031200b104057000110381e0600b098057000040450603818014387000040440303a4702c057000170440e0600b098397000040440e0600ba5805700004044a10389e02c05700004046590200e02c0570000404403a5418080057
  | 7, 7, 12 => 0x400d3f060200bc057000040440e0802601434700004044080701802c057000033040e0600b0bc057000a40101100c0e014387000040440345c18080057000046c01100c0e0600570000404403038ed1d005700004044b10380c02c05700004044a10380b01434700004044030380b0169d70000404403038180144c7000110202d0381802c0570000404403a701802c057000040469b0381802c05700004050030381802c057
  | 7, 7, 13 => 0x1701003038180802f700004044480600b098057000170101100c0c02c6270000417003038ee06005700004044032cc18080057000080381802c390140170013d044030380c0800570000474c080381802c057001190101100c0b1880570001100ccb0381802c057000040440303874104057000040449f0200e0300570001100c0e2780b0e4057000040440e0609ca7c05700004044080f81802c057000040440e0600ba78057
  | 7, 7, 14 => 0x4044ef04c181d0057000040440303818874057000040440303aa5014347000044180e02c410bc057002a40101100c0e0600b70000404403a8c1808005700004044030600ba8805700004044030385a0800570000400ea10600b0bc0570004a0d8030380b0143470001100c0e3e4740e4057000040440803a6002c0570001100c0e02c3901434700017010ea00c020600b70000404403040182d00570000404403a801802c057
  | 7, 7, 15 => 0x40440e062a9aa00570001100c0e3341802c1f70001100c0e060390154b7001b60101100c0e01434700004044036d4200143470001100c0e0600ba9c057000040440e060740980570001100c0e0400c0143870013500c0e4d00b0e4057000173881134c0e0600b700004044030380c798057000040440302c62a98057000040452100c0e048057000040449f00c18188057000040443f03818014387000040440e06064658057
  | 7, 8, 0 => 0x1100c0e080410e405700004220030380b104057000040440802c62014347000040440e0c00b014347000170101100c0e060d9700119010030380b0bc0570000404403aa81802c05700004020020600b0800570000404403038ca01438700004044030610b18805700017010110200e0600b700004044370383c02c05700004044080389002c05700004044080381816c05700004044030602097c05700004045060381802c057
  | 7, 8, 1 => 0x4044030600b9ceae70010c05c04044030380c700004044030380bab4057000000101100c1506005600004044080881802c057000040440e0480b09805700011ab00e0600baac057000040440e02c6401434700004044080385e030057000a40101100c0e02c0570000400c181d0620bc057000170103200c0e0600b700017010030380c02c2f700004170030600b18805700004044080380b0143a7000040c8030381816c057
  | 7, 8, 2 => 0x4044031781818805700004044370380b1040570001103818080260e4057000042200e0600b0980570001100c0e4900b0e4347000043bc8804c1802c05700004045e20381802c057000112840e0600b0e4057000040446627c0303805700004044030380c2f8057000043a8a00081802c0570000404403ac01802c0570000427c03038180bc0570000404403038590800570000404403abc18080057000040440300818080057
  | 7, 8, 3 => 0x4044080394a060057000040200e02c2f014347002b7ad81100c0e0600b70001100c0e0400c02c0570001100c0e5740b0e40570003600c0e0600b81005700004044030380c3540570000400c0e0610b0bc057000040443f0381802c0570000404403ad41802c057000040440303818ad0057000040466f0200e0600570000404403acc1802c0570000404403ac81802c05700004044030380c0144b7000040200e0600bac4057
  | 7, 8, 4 => 0x40440303020188057000040440e1042601438700004044030382b014347000df044080381802c1f70004a01008038181d0057000040440e0600baec05700017010118400e0600b70000404403038b41040570000404403060e718805700004044030381802eba7000040440803818ae40570000400cc50600b0140170000400c0e0600bae166700004044030389235405700004044030600b1881b70001100c0e2ac1802c057
  | 7, 8, 5 => 0x43a80300818080057001b604403038180e40570001100c1e0600b014447000a7044080381823c0570010c0101100c0e0603870001100db5060200e40570000404403038f3014387000043e05c00c0e060057
  | 8, 0, 0 => 0x4044030381802c05af20000101127c030381802c05800004044030381802d9b016000010f604403038180143880013d0101100c0e060740160000101100cad0380c02c0580000404403038f90600b01600001003038189040b0bc05800004044080381802d760160000101100e770381802c05800004044030381802e3601600004403038184c00b0e405800004044030600b1d0620160000118e044030381802c058000040443600c0e06074016000010110381802c62098058
  | 8, 0, 1 => 0x10110380b10426015c0005c04044030381808005800004044033100e060050e200001135044080381802c0580000400c0e0600b1d02f016000010110381802cfa0980580000404403038c50600b016000000040440304c18080057000040440334c0e0600b016000010114c4030380b01434800004044036d41802c6201600000004044030606201438700004044032b40e14c0b0160000101100c0e0a41802c05800000010110200e06020015c003881100c0e0600b0e4058
  | 8, 0, 2 => 0x404403038b80600b016000010033100e0281802c0580000404403038a20600b0160000101100c0e0600ba6005800004044030381002c050d20000101100cc10381802c058000043e01100c0e0607401600000004044080380c02c05700004afc1100c0e02c050d20000101100c0eaf80b0143480000404403038930600b01600000004044030381858038700004044080381802c050060000101100c0eaf41802c058000000101100c0e02cf3015c00000040440303818250057
  | 8, 0, 3 => 0x43d81100cc50600b016000044030381802c390143480000400c0e0600b0bd940160000101100c0803818014388000a7044030381802c3901600001135044030393402c0580000404403038186800b016000010036d40e0600b0bc058000043d81100c0e0600b016000000170101100c0e0607470000001003038180bc050e1c000101100c0e0607410405800004044030385e0600b016000010113bc03038180143880001100c0e0600b098390160000101100ec00381802c058
  | 8, 0, 4 => 0x4044030381858074016000010ea044030380b014348000000101100c0e060fe015c00010030381802c2f8c005800004044033100e0600b0160000101100c0e0300b080058000f504403038100600b0160000101100c0e3b80b104058000040440303818b0c0b0160000101100c0e060e702c058000040452100c0e3b8180160000101100c0eb081802c058000170101100c0e0300b01600005c04044030381802c3d800004046c100c0e0600b01600000004044030600b188057
  | 8, 0, 5 => 0x40443600c0e02c41016000000040446600c0e02c05700004044030200e0600b0160000101138c03038181d00580000404403038180141f0e20000000400c0e0600b0bc05700004044030600b18805112000012c5044030381802c05800004044ef00c0e0600b01600001011038ee0600b09805800004044038c80e0600b01600029004044030381802c058000e20440334c0e0600b0160000101100c0e0600ba34058000114c4030381802c39016000b1004044030381802c058
  | 8, 0, 6 => 0x4044360381802c260160000101100c0ea541802c058000170101100c0e0600b18a00004403038100600c02c05800004044030381802c056620004f404044030380b10405800004044030381802e0a01600004403038100600b0e40580001737c04044030381802e000128110d8030381802c05800004044030381802d9201600037c04044030381816c0580000404403b180e0600b01600005c0404403038184d00b800000430040440303818015c0001011484030600b188058
  | 8, 0, 7 => 0x4046c700c0e0600b0160000101100c0e00818014388000f5010110200e0600b0160000101100c0e0600b015288000ea044030381802c390160000101100c0e02c7401434800004044030381802c0507e000010034fc0e0600b0bc05800004044030381802e3e0160000101100d170381802c05800004044030381802eb80160004f4040440e0600b0980580000404403039240610b0160000112100c0e0600b0bc0580000400c0e0600b0bc051120000101100c0e0600b0141b8
  | 8, 0, 8 => 0x4044080381802c2f0160000101138c0e0600b0146d8000000101100c0e03074015c000101100c0e0600b9540580000005c04044030380b105c000101100c0e060740154b80000404403a8c0e0600b01600005c04044030381802cfa80000404403b200e0600b0160000101100c0e06074014018000000101100c0e04820015c00010f8044030380b104058000040466500c0e0600b016000010f80452100c0e0600580000404403038b30600b0160000113504403038181d0058
  | 8, 0, 9 => 0x5c040440e0600b099c00010110200e0600b0e4058000040440e0600b104260160000101100c0eb241802c05800004044ef00c0e060870160000101100c0e0621a02c058000043e0110381802c260160000101100c0e0300b0f4058000046c81100c0e060200160000101100e480381802c05800004044030381802e5f01600000004044032741802c05700004044036d40e02c050d20000000404403040180800570014f0101100c1802c620160000000404403038050d0387
  | 8, 0, 10 => 0xa405c04044030380b0160000101100c1802c8f188058000000101100c0e2780b015c000101100c0e0600b90005800004044030381808062016000010550440303818014388000040440303aaf0600b0160000101100c0e0081802c0580000404408038180300b0160000101100c0e5800b104058000df0101100c0e060200160000101100c0e5800b3b4058001df0101100c0e0600b0160000101100c0e0613408005800004044030381802cf301600052404044030381802c058
  | 8, 0, 11 => 0x474c1100c0e0300b01600005c0404403038ee0600b8000040440303924060050e20000101100c0e04c18014388000df0101100c0e0300b016000011cf044030381802c058000040440e0616002c260160000101100c0e062ca02c05800017012b6044030381802e00000004044030380b014347000040452100c9d0600b016000044030381802c740e405800004044e300c0e02c41016000000040200e0600b01401700004044080381814c0b01600012804044030600b188058
  | 8, 0, 12 => 0x5d0101100c0e0600b0160001280400c0e0600b0bc0580000404403038180146d0e2000012cd044030381802c0580000400c0e0600b23c2f0160000101100c0eb301802c05800004418030381802c2f016000010ea00c0e0081802c0580001100db50381802c390160000001100c0e0603901438700004044e30381802c260160000101100c0eb2c1802c05800004044037540e0600b0160000101100c0e0300b188058000000101100c0e0600552dc00000044d4030393402c057
  | 8, 0, 13 => 0x44d41100c0e02c410160000101100c0e06130014388000040452100c0e02c050d200005c040443600c0e0600b8000040446600c0e0600b0160000101127c080381802c05800004b401100c0e0600b0160000101100c0e0600b01671800004044030380b014440d20003d0170101100c0e0600b800004044030381802e85016000012cf044030381802c058000041541100c0e0600b0160000000404403038201040570001100c0e0600b0e6190160000101100c0eb381802c058
  | 8, 0, 14 => 0x44030381802c39015c00010f8044030f81802c058000e20101100c0e060050e20000101100c0e4901802c058000f50101100c0e0607401600005d3d0101100c0e0600b80000404403038130600b0160000101100c0e02c4101401800000010110381808026015c000101100cad0600b1880580000404403038181d2d10160000101134c080381802c058002b70101100c0e0600b01600000004044030392402c34700004044033100e1640b01600000004044a10381802c057
  | 8, 0, 15 => 0x10c05c04044030381802e000010f6044030381836405800000010110380c02c26015c0005c04045f400c0e0600b8000043d8110200e0600b016000001b60101100c0e060057000000101100db506020015c00010110381802c260140180000404403038181d02f01600001011170030381802c05800004044030381802c051b60000101100c0eb4c1802c058000044d4110381802c260160000101100c370381802c058000001283600c0e0600b015c00b4804044030381802c058
  | 8, 1, 0 => 0x1100c0e0600b0e40511200005c04044030381802c4180001100c0e0401802c0507e000000040440e0600b190057000a70101100c0e060050e200005c0404403038680600b80000404403b500e0600b0160000101100c0e0602601438800000010110201802c62015c0005c043e01100c0e0600b8000040440303812060200160000101100c0e060740e40580000001011038300600b015c000101100c0e3b818080058000f50101100c100600b016000010032b40e0600b0bc058
  | 8, 1, 1 => 0x4044030600b080620160000101100c0e062d702c0580000404403038ee0300b016000010110d8030381808005800004044030381802ed6016000044030381802c3963005800004046d500c0e0600b0160000101100c0e060531d0058000170101100c1802c620160000101100c0e0600b77005800004044083100e0600b0160000452100c0e0600b0e4058000040440303818014340e20000101100c0e0600b420058000e20101100c0e0600b0160000101100c0e0600c1d0058
  | 8, 1, 2 => 0x4044030381802c260160003d40404403038182d005800004044ef00c130600b0160000000404403038ee3e80570013d0101100c0e06020016000010110200e0600b01438800004044030381802d1201600005c0404403038185800b800004044030381802c8201600000004044660200e02c057000047cc1100c0e0600b016000010114c4030381801438800000010080381802c2f015c00010113bc080381802c05800004046d800c0e0600b0160000101100c0e0600b015d88
  | 8, 1, 3 => 0x10c05c0404403038180160000101100c0e04018014388000040468900c0e0600b01600001011b64030381802c058000040443600c0e0300b016000010110200e0600b270058000170101138c030381802e0000101100c0e1201802c05800004044030381802c058fe00005c0400c0e0600b0bc058000a70101100c0e0600b01600012804044030380b014348000000101100c0e0602b015c0029c04044030a41802c05800004044030380b23c050d20000101100c0e4501802c058
  | 8, 1, 4 => 0x4044080381802c0507e000010f80440303818080058000040440334c0e060740160000101100c0e8001802c058002dc0101100c0e0600b0160000001100cc10381802c05700004044030380a0600b0160004f404044030380c02c058000f50101100c0e02c410160000101100cc60381802c05800004044030381802dd10160000101100d2a0600b188058002db0101100c0e0600b016000010030381802c200bc05800004044030380b106da0160000101100c0e4781802c058
  | 8, 1, 5 => 0x40456c00c0e0600b0160000101100d2f0381802c0580000404403038ee0603d016000010ea04403038180143880001100cc40381e0600b0160000101100c0e2381802c058000f5010110381802c260160000101100d2e0381802c05800004044030381802ede0160000101100c0e02c410bc05800004044030381802c0561e000000170101100c0e06020700004044030381808041016000010114c4030381802c058000040452600c0e0600b0160000101100c0e0600b016dd8
  | 8, 1, 6 => 0x1100c0e0600b23c3901600092404044030381802c058000170101100c0e0600b006000010f8044030380c02c05800004044032b40e02c050d20001280400c080381802c058000043d81100c0e060740160000101100c0e02c410e40580000404403038100600b0160000101100c0e0600b8100580001701135044030381802e0000101100c1802c624a405800004afc1100c0e0600b01600001011b80030380b014348002df0101100c0e0600b0160000101100c0e062be02c058
  | 8, 1, 7 => 0x400c0e0600b0bd3e0160000101138c03038180800580000404403b880e0600b0160000101100cc4038181d0058000000101127c0303818015c000101100c1802c3d188058000040440e0600b09839016000010110200e0081802c05800004046e100c0e0600b01600077c04044080381802c058000000101100c181d062015c000101100c0e061600800580000005c04044030380c02dc001281100c0e0600b0e4058000040440e0600b0982f016000001190101100c0e02c057
  | 8, 1, 8 => 0x40440317c0e0300b016000b9004044030381802c05800004044030200e06074016000010110381814c0b0980580000001003038181d02f015c00010113bc03038181d0058000000105c00c0e0600b015c00b8c04044030381802c05800004044030380c5800b0160000101100c0e0600b51805800000010110200e02c050d1c0000004044030381842c057000043a81100c0e0600b0160000101100e4e0381802c05800004044d30381802c051b600001011038180300b098058
  | 8, 1, 9 => 0x404403038189040b016000010f804403038180f405800004154110200e0600b01600037c04044030600b188058000040440e7dc1802c2601600000004044030385e0600570001100cad0381802c390160000101100c184d00b18805800004044e300c0e2480b01600038804044d30381802c058000170101100c0e02c050d2000010030391d0600b0bc05800004044037bc0e0600b0160000101138c030380c02c05800004044033100e0600b112000010030381802c3d0bc058
  | 8, 1, 10 => 0x4044030381802c0534a00000004044030381839c057000044845c00c0e0600b016000010ef220030381802c058000040440303818080050060001280404403038180ac05800004044035380e0600b016000010113bc030401802c058000040440334c0e02c4101600001011198080381802c058000044d41100c0e0602001600000004044030381802c1b700004044036d40e060050e2000010110381802c26aa005800004044080381802c059c60000101100c0e02c20014348
  | 8, 1, 11 => 0x4044032800e0600b016000010110200e0600b0146d8000000101138c0e0600b1b5c00010f6044030380b104058000044d41100c0e0300b016000000110200e0600b0e405700004044d30381802c2601600037c0400c0e0600b0bc0580000400c0e0613402c2f0160000101100c0e062e60800580000404408039240600b016000010110200e04c1802c0580000404403038181d00507e00000004044030380c08005700004044ef038130600b01600001011b94030381802c058
  | 8, 1, 12 => 0x404408038184c00b0160000101100c0e0600b6d005800004044030381802d94016000010110381802c26a6005800004b9c1100c0e0600b0160000101100db50381802c058000000101100c0e060050e1c00000040440302c4118805700000010110d40e0600b015c0000004044030380b014e6700004044030600b3e86201600000004044030380b1e4057000173d404044030381802e0000103600c0e0600b01401800004044030380c02c05006000010030381802c620bc058
  | 8, 1, 13 => 0x404403038020607401600038804044080381802c05800004044034540e0600b0160000000404403038182000570001100c0e0600b080390160001ac04044030381808005800000010030380a0600b015c00010118a8030381802c058002e80101100c0e0600b0160000000400cc60381802c05700004044033100e02c4101600005c04044030381802c2f8000043d8110381802c260160007f004044030381802c05800004044030381802d7b01600005c1100c0e0600b0e4058
  | 8, 1, 14 => 0x40452100c0e060050e2000010113100e0600b09805800004044030200e02c410160000101100c0e0600511038800000010030380b1042f015c00010113bc030380b10405800004044030381e0600b0160000101100c0e5481802c058000170101100c0e0600b0e6000000a405c04044030380b70000400c0e0600b3e82f016000ba404044030381802c058000040444d00c0e06020016000010110200e061ba02c058000330101100c0e0600b016000000040441802c62098057
  | 8, 1, 15 => 0x101100cc50600b015c000101100c0e02c9c10405800004044ef0381802c26016000010e1044030381802c058000040452100c0e0609c01600005c04044030381814c0b800004044030380b0f4050d200001225044030381802c058000000101100cad14c0b015c0001011ba8030381802c058000000101100c0e0600b015c00010f80443f0381802c058000000101100c290600b015c000101100c0e02c41014388000170101100c0e0600c02e000000040440303874014347
  | 8, 2, 0 => 0x1008038020600b015c00010ec044030600b188058002ec0101100c0e060050e20000101100c0e0f81802c05800004044080381802c050d20000105504403038181d0058000000101100c930600b015c00010110381802c26014388000a7010110200e0600b0160000101100c0e0600b8dc05800004044033b81802c62016000044030381802c3901635800004044080381802c260160000101100c100081802c058000040440303818bac0b016000000040381802c260bc057
  | 8, 2, 1 => 0x4045310200e0600b016000010ea044030081802c058000040440303813060740160000101100c0e060200bc05800004044034fc0e0600b016000010110d8030600b18805800004bb41100c0e0600b01600001011484030381802c0580000400c0e0600b0bdc80160000101100c0e0600b01444800004044030380b1040507e0000101100c1802c62016ae8000040440e0600b2702601600001132044030381802c05800004044030381802ce00160003d4040440303818080058
  | 8, 2, 2 => 0x4403038181d039015c003d404044030380c02c0580013d0101100c1802c6201600095804044030381802c058000003d41100c100600b015c000101100c0e0600b016938000040440e0600b0980507e0000101145c0e0600b09805800004044030381802e2301600012804044030381802c1b800004044030381802d8c0160000101100eef0381802c058000df0101100c0e02c050d200001003038ee0600b0bc0580000404403039240607401600001011bb8030381802c058
  | 8, 2, 3 => 0x10f800c0e0603d015c000101100c0e02c413cc05800000010550200e0600b015c000101100c0e0600c0800580000404408038100600b01600001011514030381802c0580001100c0e0600b0f439016000bb004044030381802c0580000404403038220600b016000010115b0080381802c0580000404403038181d0051b6000010030200e0600b0f4058000040440303818080390160000101100cdd0381802c058000170101100cd30381802e0000101100c0e02c62014348
  | 8, 2, 4 => 0x4a0101100c0e060050e20000101100c0e0300b0e4058000e20101100c0e0607401600012804044350381802c05800017010f6044030381802e0000101100c1802c628a00580013d010030381802c2f01600000004044b10381802c057000040440303818bc00b0160000101100c0e0605308005800004044030380202c4101600000004044030381821c0570000404403038184c074016000010110c8030381802c058000040d8030381802c2f0160000101100c0e0300b0bc058
  | 8, 2, 5 => 0x1100c0e0613402c3901600001011038130600b0146d8000043a8110200e0600b0160000101100c0e0600b0164d800004044089380e0600b01600001011038020600b0980580000005c04044030600b189c0001011bc8030381802c0580014f0101100c0e0600b0160000101100c1802c4118805800004044030381802c0539a0000101100ef10381802c058000000101127c0803818015c0000004045310393002c057000043e01100c1802c620160000101100cc40600b014448
  | 8, 2, 6 => 0x4f41100c0e0300b015c000101100c0e3681802c0580000404403038181d02601600001055044030380b104058000043e0030381802c2f016000bd404044030381802c05800004044030380b0141f142000044030381802c620e405800000010110380b098050d1c000101100c0e062f402c058000170101100c0e0628302e0000101100c0e0600b300058000170101100cc40381802e00037c1100c0e0600b0e4058000040440e0600b90026016000bcc04044030381802c058
  | 8, 2, 7 => 0x404403038181d0050d200000004044030385a02c057000040440334c0e0602001600001011bdc030381802c0580004a0101100c0e0600b01600005c04044030200e0600b800004044030381802e9f0160000101100cae0381802c058000040450600c0e0600b01600000017010030381802c2f70000404403bd80e0600b01600005c04044ef00c0e0600b80000400c0e0600b1042f01600029c0404403038181d005800004044030616002c62016000290170101100c0e0600b8
  | 8, 2, 8 => 0x11ab0030381802c3901600005c04044030381802c9c8000000101100c0e0600512dc00be404044030381802c05800004044030392402c410160000101100c0e04c0b1040580000404403be00e0600b01600001011538080381802c05800004154110381802c260160000101100c0e1841802c05800004044032b40e060050e20000000404403038182f805700004044e300c1802c6201600005c04044030381802c38800000430170101100c0e061c000101100c0e3e40b0e4058
  | 8, 2, 9 => 0x101100c0e1640b015c0001011039240600b098058000040440e04c1802c260160000101100c3f0381802c05800004044030380b104051b60000101100cd30380c02c058000043d81100c0e06020016000010110200e0600b1d00580000400c0e0600b0bd1c01600001003038185800b0bc05800000044030380b10439015c00012fa044030381802c058000040453100c0e060740160000000404403038183540570000404403038ee02c050d2000044030381802cfa0e4058
  | 8, 2, 10 => 0x44d41100c1802c620160000101100cad0381802c05800004044033100e06020016000010110381802c260146d800004044086d40e0600b0160000101100c0e0600b45805800000010110200e060050e1c000101100c0e060051104b8000040443600c0e02c050d200001011b80030381802c058000040440303810060740160000101100efb0381802c058000000440e0600b09839015c00010e300c0e0600b0bc058000000101100c1808062015c0005c04044030381802c1f8
  | 8, 2, 11 => 0x4044ef00c0e0602001600000004044030300b188057000170101100e480381802e00005c040440303818014388002fe0101100c0e0600b0160000101100c020600b014448000040440e0613002c26016000bf404044030381802c0580013d0101100c0e02c050d20000101100c1802c62014018000040467b00c0e0600b016000010f6044030380c02c05800004045060381802c2f016000012fc044030381802c058000e20101100c0e02c410160000101100c0e1780c02c058
  | 8, 2, 12 => 0x44d4030381802c2f0160003d40404403038ca02c058000170101100c0e0081802e0000101100c0e5281802c058000003881134c0e0600b015c000101100cc40380c02c0580001100c0e3b81802c39016000010ea04403038181d0058000040448800c0e0600b016000388040440e0600b0980580014905c04044030381802e0000101100c0eb0c0c02c05800004044030200e06020016000012ff044030381802c05800000010ea00c020600b015c000000400c0e060200bc057
  | 8, 2, 13 => 0x4044030381802d67016000000170101100c0e02c34700004044030200e0300b016000000040c8030381802c05700000010030380c02c2f015c00010113bc030380c02c058000043e01100c0e02c050d200029c04044030380b104058000049c01100c0e0600b0160000101100c2d0381802c058000000101100c0e060d9015c000101100c0e02c410980580000400c0e0600b0bc0500600000004044080381802c0570000460c1100c0e0600b016000010119b0030381802c058
  | 8, 2, 14 => 0x4044080381802c0511200001303044030381802c0580013d044030381802c390160000101100c0e0600b017028000040440e0600b098058fe0000101100c0e0300b270058000a7010110381802c2601600001276044030381802c058000f60444600c0e0600b0160000101100c0e060200141f800004044030380b10701016000c0004044030381802c058000170101100c0e0600b0160000101100c0e0600ba28058000110d8030381802c390160000101100c0e0300b014388
  | 8, 2, 15 => 0x4046c700c0e0300b016000010114c40e0600b098058000040470700c0e060050e20000101100c0e0300b0141f8002990101100c0e0600b0160000101100c0e0600bc18058000040440303818aa40b01600001305044030381801438800004044030396002c050d200012804044030385a02c058000040440304c1802c0511200005c041541100c0e0600b800004045210200e0600b0160000101100c0ec101802c058000040453100c0e02c41016000010110381802c26014348
  | 8, 3, 0 => 0x5c1100c0e0600b0e5c0001011c20030381802c0580001100c0e0600b104390160000101100c0e0600b40005800004044036d40e060740160000101100c0e0081808005800004044030381802c058d600037c1100c0e0600b0141f8000f8044030381802c390160000101100c0e4a81802c058000170101100c0e4901802e00005c0404403038130600b8002b705c04044030381802e0000101138c030380b0143480027e0101100c0e0600b0160000101100c0e0400b104058
  | 8, 3, 1 => 0x40440303b0a0600b01600005c0404403038184c00b80001100c0e0600b0e5fb01600037c04044030381802c1f800004044030600b1882f016000010ea044030380b10405800004c141100c0e0600b0160000101100cc40600b080058000000101100c0e080050d1c00010030381802c2f015668000170101100c0e0600b1b600001011038100600b0980580008a0101100c0e0600b0160000001100c0e0781802c0570000404403c240e0600b0160003d404044030600b188058
  | 8, 3, 2 => 0x4044030380b014010d20000101100c1802c620e4058000040440378c0e0600b01600005ce20101100c0e0600b800004044032b40e060be0160003d40400c0e0600b0bc058000044d41100c0e02c050d200004403038185800b0e40580000404403039e10600b0160000101100c0e060e71880580000404403038020300b0160000101100c0e0600b01472800004044030381802d3e01600000004044031201802c057000040470700c0e0600b01600029c04044030381823c058
  | 8, 3, 3 => 0x4044032b4020600b0160000101100c1814c0b18805800000011060381802c2f015c000101100c0e4741802c058000044d4114c4030380b016000010110200e3681802c05800004c301100c0e0600b01600037c040440303818014388000043d8030381802c050060000101100c0e061340143880001138c030381802c390160000101100c180300b188058000041541100c0e06020016000010ea0440e0600b098058000000101100c0e06074015c0001011c2c030381802c058
  | 8, 3, 4 => 0x1729c04044030381802e00029c04044030389002c058000041541100c0e0300b0160000101100c0e06074014448000170101100c0e0600b09a0000101100c0e0631002c0580000400c0e0600b0bc390160000101100c0e4901808005800004044030381802f0f0160000101100c0e0630e02c058000040440303813060200160000101100c0e0600bc34058000040440303818188050e200000004044030381202c0570004a010110200e0600b016000010110200e0600b23c058
  | 8, 3, 5 => 0x400c080381802c050060000101100c0e0600b017118000df0101100c0e0600b016000010030381814c0b0bc05800182010030381802c2f0160000101100c0e060200146d8000170101100c0e0600b0d200005c04044030381802d548000046c81100c0e0600b0160000101100c0e02c74104058000040452100c0e0607401600001003038180300b0bc05800000044030381808039015c0000004220030381802c05700004044030600b9cc62016000044037c00e0600b0e4058
  | 8, 3, 6 => 0x4044030381802c6201600005c040453100c0e0600b800004044036d40e02c4101600001314044030381802c058000040440e0600b1d02601600000004044030384101438700004044030381802d61016000044030381802c3901401800000010110dc0e0600b015c000101100f130381802c05800004044030381802f12016000011d3044030381802c0580000404403039240300b0160000101100c0e061300800580000404403038130300b0160004d41100c0e0600b0e4058
  | 8, 3, 7 => 0x4044030081802c20016000010116d40e0600b098058000000101103818098050e1c000101100c0e0600b568058000000101100c0e060b4015c000101100c0ec5c1802c05800004044082b40e0600b01600000004044030383c02c05700004044030381802f160160000101100c0e0300b0146d800004044036940e0600b0160000101100cd30600b188058000e20101100c0e060200160000101100c0e0600bc5405800000044030380c02c39015c000101100c100600b014448
  | 8, 3, 8 => 0x101100c0e02c41015c003d404044030380b0143480000400cd30381802c2f0160000101100ca10381802c0580001138c033040e0600b01600001319044030381802c058000e20101100c0e0300b016000010f6044030600b188058000000101100c0e02ced015c0001011c60030381802c05800004046ac00c0e0600b0160000443600c0e0600b0141f80024905c04044030381802e00001011118030381802c058000000101100cc40600b111c0005c0404403038100600b8
  | 8, 3, 9 => 0x10110381802c26015c000101100cc40600b18805800017010ea044030381802e0000101100c0e0600bc7005800004044030380b0bc050d200000004044ef04c1802c057000040471b00c0e0600b0160000101100c0e3b818014388000040440303818080050d20000101100c1839c0b1880580000004403038f902c39015c000101100c0e0600bac405800004044030381802f1a01600029c040440303818080058000040440303818080260160006341100c0e0600b0e4058
  | 8, 3, 10 => 0x10030600b1882f015c00010113bc030600b188058000040452100c0e02c410160000101100cc4038183f8058000040453100c0e0602001600029c04044030380c02c05800004044030380b0e4050d20000101100c0e0300b09805800004044030380b1040511200005c04044080381802c0580004a0101100c0e06074016000010e10440e0600b098058000043d8030381802c2f0160000101100f1e0381801438800004044030381802c270160000131d044030381802c058
  | 8, 3, 11 => 0x43901100c0e0600b0160004f4040440303818014388000040440e0600b09805112000010033100e0600b0bc058000040440304c1802c20016000012b6044030381802c058000040440e0600b098e00160000101100c0e0600b0171f800004044030381802c640160000101100c1802c6201438800004044030381802dc8016000010110d8030381801438800004044080381802c200160000101100c080600b1880580000404403038300600b01600001003038020600b014018
  | 8, 3, 12 => 0x400c0e0600b0bc050e200001011198030200e02c05800004044030381802c05aba000010030200e0600b0bc0580000404403c780e0600b016000010ef00c0e0600b0bc058000043b01100c0e0600b016000010114c4030380c02c05800004044030389d0600b016000010ea044a00381802c058000f5044030381802c390160000101100c1802c9c18805800004044030381006020016000010114840e0600b0980580000404403038120600b0160000101100c0e3b81802c058
  | 8, 3, 13 => 0x400c0e0600b2702f016000010f80440303818014388000000101100c0e02c05141c0001011994030600b1880580001100c0e0600b0e6ab0160000101100c0e0400c02c05800004c801100c0e0600b0160000101100cad038181d0058000040443600c0e0600b016000010f6044030381802c01800004044030600b1880507e00404403038100600b014019000f40101100c0e0600b0160000004a010080381802c057000170101100c0e0600b1d2000044030381802c2f0e4058
  | 8, 3, 14 => 0x4044030600b18a5f01600001322044030381802c0580000400c0e0600bae02f0160000101100cd30380b01434800004044032b40e3b80b01600004403038180300b0e405800000044030b40e0600b015c0041c04044030381802c058000170101100db50381802e00038804044030392b02c0580000005c0404403038180e1c004f404044030381802c058000040440303818104050e20000101100c0e02c41014e68003210101100c0e0600b016000010ea0440303818080058
  | 8, 3, 15 => 0x4044030380b23c410160000101100c0e0632402c058000040452100c0e0608f0160000101100c020600b188058000040440303818580050e200043004044030381802c058000040472300c0e0600b016000010f6044030389e02c05800004045f400c0e0600b0160000000404408038181d0057000043a81100c0e0300b0160000101100c0e3341802c05800004044030381802c0562e000044030381814c0b0e40580000400c0e0600b0bc0507e00000004044030f81802c057
  | 8, 4, 0 => 0x101100c0e1780c015c0004403038f90600b0e405800004044030381802da8016000000040440302c620143470001100c0e0600b8d8390160000101138c0303818014388000170101100c0e06074016000000170101100c0e0600b7000000101100c0e2400b015c0000004044030381816c0570000404403038680600b016000010f6044030380b01434800004044080381802c3d016000010f8044030381802c0580004a0101100c0e02c410160000101100c0e0600b8a0058
  | 8, 4, 1 => 0x404403038181d30601600005c04044030381802c448000ba0101100c0e0600b0160000101100c0e0616002c0580001100cd30381802c390160000101100c0e0600b07c018000040452300c0e0600b01600001122044030381802c0580000404403c940e0600b01600001003038020600b0bc05800004044030381802dfb0160000101100cc40380b0143480000438c033180e0600b01600000004044030881802c0570004a010110381802c26016000010110381802c8f098058
  | 8, 4, 2 => 0x10112800e0600b015c000101100c0e0300b1d005800004044030381802c05c9e0000101100c5f0381802c05800004044030200e02c050d2000010f6044a10381802c0580001701011484030381802e00000004044030394a06005700000010030380b0bc050d1c00010113bc030380b01434800004044038c80e02c050d200037c04044080381802c05800004044036d40e060200160000101100c0e0632602c058000041541100c1802c62016000010110200e0613402c058
  | 8, 4, 3 => 0xf6044030381802c39016000ca004044030381802c058000040440304c1802c62016000000a7044030381823c057000040440303818014010e20000101100c0e060744000580000037c1100c0e0600b07dc0001135044030381801438800004044032b40e02c410160000101100c0e0600b6e00580001100c0e0600b0e65d016000010110200e0600b18805800004044030401802c200160000101138c030381802c05800004044030380b014340e200037c040c8030381802c058
  | 8, 4, 4 => 0x40440e0600b099f6016000010114e4030381802c058003290101100c0e0600b01600000004044030381808005700004044037c00e0600b0160000101100c1802c627e005800004044030600b188051b6000010112b40e0600b09805800000044030600b18839015c000101138c0324c1802c05800004154030381802c2f016000010110381802c2645805800004044036d40e0300b01600000004044030380c01438700004044030380b270050d20000101100d240600b188058
  | 8, 4, 5 => 0x1100c080381802c3901600038804044030600b188058000040472b00c0e0600b016000000030381802c2f0e4057000113bc030381802c390160000101100c0e0600b01401800004044030381802f2a01600001135044030381802c05800004044030386e0600b01600001003039240600b0bc0580000400c0e04c1802c2f0160000101100c184c00b18805800000010110200e02c41015c00010110200e0600b3e805800004044030380b0141f0d2000044033100e0600b0e4058
  | 8, 4, 6 => 0x4044030d40e0600b01600001011484030381808005800004044030381802ee601600000004044030389202c057000a70101100c0e3b8180160000101100c0e060200144480001100c0e0600b0e4050e20000101138c030381802c6d8000000101100c0e0300b015c0005c04044030380b1040580000400c0e0600b0bc051b60000101100c0e0600b0172c800004044c4038300600b0160000101100c0e0600b0154b800000010f600c0e0600b005c00000040452103818270057
  | 8, 4, 7 => 0x4044030381802c0516200005c4a0101100c0e0600b8000df0101100c480600b01600005c04044030381802c8f8000e2010030381802c2f016000010110200e0600b19005800004044030600b189120160000101100c0e0080b01434800004044030381802c05cba00005c040440e0600b0980580000404403cb40e0600b016000000040440e0600b3800570001100c0e0600b2703901600001003038184c00b0bc058000000101100c0e06100015c000101100c0e02c20104058
  | 8, 4, 8 => 0xdf0101100c0e0607401600012804044030881802c05800004044035000e0600b0160000101100c0ecc01801438800004044030600b188050d20000101100c0e061341d00580000404408038ee0600b01600001011484030380c02c058000046341100c0e0600b016000044030381802c390141f8000a70101100c1802c620160000132f044030381802c05800004044030380c02c05112000010110381802c2009805800004044030600b18826016000000040440331018080057
  | 8, 4, 9 => 0xa7010030381802c2f016000010110d8080381802c058000040453100c1802c62016000010030381802c260bc058000000444600c0e0600b015c003d40404403038180143880000404403038181d06201600001011714030381802c05800299010110381802c2601600001011134030381802c058000040473100c0e0600b016000000040200e0600b0f4057000040440e062a902c260160000000404403038f902c0570001100cad0b40e0600b0160001ac04044030381802c058
  | 8, 4, 10 => 0x4044030381302c050d20000101100c0e0603901438800004044030401802c62016000cc804044030381802c058000040440303b300600b01600004403038020600b0e4058000170101100cad0381802e000010115a0030381802c0580013d010110200e0600b0160000101100c0e0600b0156680000400c08038020600b01600001135044b10381802c0580000400c0e0600b0bc050d20000101100c0e0602f014388000041541100c0e02c050d200004403038188680b0e4058
  | 8, 4, 11 => 0x2d20101100c0e02c050d200000004044030392b02c05700000044030380b0e4050d1c000101100c0e06074c68058000df010110dc0e0600b0160000101100c0e0600c014388000f50101100c0e0600b0160000101138c0303818354058000040462f00c0e0600b0160000113100c0e0600b0bc05800004044039780e0600b016000010ea044030381825005800004044030381802c055b60000101100c0e4900b014348000000101100c0e1d041015c000101100c0e0600bb68058
  | 8, 4, 12 => 0x4cd01100c0e0600b01600000004045060381802c0570000400c0e0401802c2f0160000101100c0e02c41c3405800004044030381802c2f01600037c04044030383c02c0580000001011038181d026015c00010f8044080381802c058001da0101100c0e0600b0160000440334c0e0600b0141f80000404403038181d31c0160000101100c0e0605301438800004044030380b0146d0d2000ccc04044030381802c05800004044030380b0f441016000128040440303818080058
  | 8, 4, 13 => 0x101100c0206020015c0038804044030380b01434800004044030381802f35016000128040d8030381802c0580004a0101100c0e0300b0160000101100c0e0600b0e405800004044030380c02c8f016000000a40101100c0e02c05700055044030381802c390160000101100c0e0600baac058000040440e0600b0f4260160000105500c080381802c0580000005c04044080381802dc04044030200e0401802c059000043a81100c1802c62016000010110200e0600b104058
  | 8, 4, 14 => 0x1860101100c0e0600b0160000001100c0e0400c02c05700004044030380b10462016000000040443f0381802c0570001100c0e4901802c39016000010ea00c0e0600b0bc058000045b81100c0e0600b01600004403038130600b0e4058000170101100c0e0600b082000010110200e0616002c0580000404403038ee0607401600060804044030381802c058000040449f00c080381801600037c04044030380b104058000040453100c0e4c00b0160000101100cb10381802c058
  | 8, 4, 15 => 0x29c04044030380b0143480000404403039f70600b0160000101100c0e0600b9cc05800004044030380b098050d2000044030381802c390146d8000000101100c1839c62015c000101138c080381802c058000000101100c0e3280b015c0037c040440e0600b098058000040440303818cdc0b0160000101100c0e02c41c58058000040440e0613402c260160000101100cd303818014388003360101100c0e0600b0160000101100cad03818080058
  | 9, 0, 0 => 0x1100c0e0600b0e40570101100c0e4901802c0580101100c0e04c1802c05801055044030381802c05800004044030380b0143470101100c0e0081802c0580101100c0e0600b0141f80101100c0e0600b2700580101100c0e0600b0143880101100c080381802c0580000400c0e0600b0bc057010113bc030381802c0580101100cc40381802c05800004044030600b188057010f6044030381802c0580101100cd30381802c058
  | 9, 0, 1 => 0x101100c0e0600b23c05801011484030381802c0580101100c0e0600b01444800004044030381802c0570101100db50381802c0580000404403038180143870101100c0e0600b1d0058010ea044030381802c0580101100c0e0401802c058010114c4030381802c0580101100c0e0600b01434829c04044030381802c0580101100c0e0600b09805838804044030381802c0580101100c0e0613002c0580101100c0e0600b0146d8
  | 9, 0, 2 => 0x4f404044030381802c058010110d8030381802c0580101100c0e3b81802c058000040440e0600b09805700004044030380b1040570101100c0e0600b3e80580101100c0e0600b18805837c04044030381802c0580101100c0e0613402c0580101100c0e0600b0f40580000404403038181d00570101100c0e0600b08005805c04044030381802c05800004044080381802c0570101100cad0381802c05812804044030381802c058
  | 9, 0, 3 => 0x101100c0e0605302c0580101100c0e0600c02c0580101100c0e0600b0e40580101100c0e0600b0bc0583d404044030381802c05800004044030380c02c0570101100c0e0600b01401801135044030381802c0580000404403038180800570101138c030381802c0580101100c0e0616002c058000170101100c0e0600b70101100c0e0600b104058010f8044030381802c058
  | 10, 0, 0 => 0x4044030381802c057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c3f7fbf8000000000000000000660000ff0ffffffffffffff000000000007ffffc00000001fffffffc00000ff00003ffe03fc01ff07ff9c0000f8000000007f0000ff0ffc001fff0000000000000000000000001980d800000000000
  | 0, 1 => 0x3301b0033198a6607c1c18f807f03e007f3f9cff0fff831fff0000000fe7f3800000000000000001e1e3f1ec0001c1c3039b365bb33359ab6657fe000fff80000007f0000ff0c00000000cc06cf0fdfeff98180000000000001fe000003ffc
  | 0, 2 => 0x3ffffffffffe0000000000000787fffff000000000000cc06c00fe7f39fe180000000000001ff980003fff00e000003f80000001fc07f8000000e7c7ef3ff87eff7ffccffc001fff00000ffff8001ffff070600000000001fcfe70000
  | 0, 3 => 0xfffff80000000000000000001fffff00000000007f3f9c000000000000cc06cf0f1f8f6000000000001980d80198cc53fc3ffffffffc0000000000000001ffffffff99fc98781008033f000000000cc06cff000001ffe0000039f1e3ce7e1e3f1efc32
  | 0, 4 => 0x1f1f3ffffffffffc06031fffffe01ffff8003f807fc01f000fffffe0000000000fe00000000000039f1fbcffe1fbfdffff300000000000003ffc7e3d8001c1c18f8000000007f3f9cff0ffc001fff0000000fe0000000000000001980d80198cc53303
  | 0, 5 => 0xfff8003ffffc0001fff8000000000000000000663314ff0f8383000000000f0fffffe000000000001980d801f8fc733031c1c303980000333359ab6657c1c18f8000000007f3f9c000383830000cc06c00fe7f3998180000000000001e1fbfdfc000
  | 0, 6 => 0xff00003ffe03fc01ff00001fe000000000007fffc000000003fc000000000ff007fc1ffe0000039f1e3ce600000000000000007ffffffffffffffffffffe000fff800007fffc000000000000000cc06c00fc7e39981807f80001fff000000fe03fc0
  | 0, 7 => 0x1c0000336403fc019a07ff9c0000f8066036007f3314ff0c700000e600000cccd00019958000039f1e3ce7e1e3f1ec000ff00f8c1fc7833c039e32786200000e7c78f3980000000000000001ffffffff00000001fff8e0e181cd9b2dc00000000000
  | 0, 8 => 0x3fc000000001fffff000000007fffc00000000000000000000f0f18000000707063e01fc0f800000000000ffffffffccfe4ffc06031807800000ffffffff80003fffffffffffe3070e18c0f0e07081e68e0e181cc00001999a000332b
  | 0, 9 => 0xfffff8000000000001fc0000001fe0fff8003fff803fe0000c03fc0000fffecffcc7fe9fff8e0e181cd9b2dc00000000000000000003301b000000000001ffffffff800007fffffffffff807f1f0001ffcfffe00f801ff07063e01fc0f801fcfe70000
  | 0, 10 => 0x3301b000000007f803838607300000000000000003fffc1ffffff80ffffffc1fff80000000000001fe000003ffc000007003c01c003c1e0c7805fe01ffff8003fffffc07f00fffffffffffff80000000000000000000000000000000000000
  | 0, 11 => 0xe0e0c7c03f81f3c3fffffff863838607366cb77e7eff7fccafffffffff00000fffffffe0000e00001cc00001ff9a0003fff1c1c3039b365bb33359ab000000000e7c000007878fc7bf0c800001cf8f1e7300f07831e017ff063ffffc0f800000000000
  | 0, 12 => 0x73e0000000000000000000000e7c78f39fff8fc7bfffb8c733f19cd911cc32e6939947ffffffffffffe01fffffc00303030806731bb4cf3399ae62e3e3e707f80fc1ff80c06300f3fffffffffffff00fe0001fe1807f80001fff000000fe00000
  | 0, 13 => 0x3301b003f998a7f87fffffffffffff80003f80ff0003fc0000fff80000000000000f8f9fe01fc0f9fe03018ffc3fffff8003301b3fffffffe607fe000fff8000000003fff000000000000cc06cfffffffffff8000000000000001fcfe73fc3
  | 0, 14 => 0x1f1f383ffffffffc060318079fe01ffff8003fff803fe0fff3838300ff01f8300fe7f3801e71f1e7e3264d22666532a4cd4e3e3cfc67ffffcccca65499a9c1ff8f807fffe00000000000000000000cc06cffcc6629fff80000000000001ffe3f1efffc
  | 0, 15 => 0x1c1c300000000333359ab660601c000007f00000003f80ff0003fc0000fff8000000001fe07f8003ffe00001fe000000000e0e0c7c03f800003f9fce7f860000000066036007f3f9ccc0ffffffffffffff0f0e0709fff800000001ffffffffffffffff
  | 1, 0 => 0x1c00003365b333319aa6656000000006603600663f94ff0c00001fffffffffffffffe0000ff01c1fffc0060003fe0ffc01c1c3039b3640333359ab66563ffff07ffffffff80ffff00f3fc001fff0000000000001fe07fffffffe67f27fe6733accfc
  | 1, 1 => 0x1c1c300000000333359ab0001c1c00f807f000007f3f80ff0f80001f000000000fe6629fe18000000000000001e0f0600001c1c37c64c9a4733359ab19a9ffffff80000007fffffffff0c00001ffffffffff0180c7ffff00003e0000001fffc0003fff
  | 1, 2 => 0xffffffffccfe4ffcce6758078000000000000000000000ff0003ffffff0000000007ffffff8e00001cd980d9999acc5332be0e0c7c03f81f00001fc07f8000000e7c78f39f8003c60f0c0000000e0cd86ef0fdfeff9918000001c1830c5e1e3f1ef022
  | 1, 3 => 0x1c1c3039b365bbff359ab7ffe00000e7c78f39f878c000f0c803800000fe06c00cc7f29fe1800e000019b2019800cd03328000000003301b0033198a660600000000660007f803300fff0000000000000000cc6629981807fff9f01c319e1e30e13c32
  | 1, 4 => 0xfffff839b365bbfffffffe657c03e7f8000fc1807f0063ff0ffc000000fffffffff80000000000039f1e3ce7fffffffffff1c1c3039b365b8ccca65499a838386000000007e7eff7f000003fc0000fff80ff000001ffe007000001fc001fe00fe03ffc
  | 1, 5 => 0x1c1c303980000333359ab0001f8000ff300000667f8000ffaf83831ff8ffe7ff0ffffffff9fffffc0000000199feff78000e0e0c00000000003f9fce0001c1c1800000000007f3f9ccc0c00001cf8fde7ff0ffffffff9800000001f80d80198fc53fc3
  | 1, 6 => 0x73e3c79cc3c381c2079a3e3e7e03f80f807f83c18f03800000000fde6cf0fdfefff998e0e18001980d9999acd5b303e0e0c7003c01c003f9fce7805c1c18f8000000007f0000ff0c00000000f1e00ff0078c1ffe000000001980d99998cc5332b
  | 1, 7 => 0x3301b303359ab66060000007066c376066b356cc8c03ffe000fffffff01fffe01e007f80001fff019800ff03fe800ff00003ffe0003fe00f800601fff0007fffffffffffffffc7c7ce0ff01f8300fe7f39fe1800003801f80f801f8fc73f03
  | 1, 8 => 0xff0007ffc0000333fc0007fd7fe000fff800007f800000fff383831f00fe07c00fe0001fe1fffffffffffffe01fcfe73fc3e3e3c8f870e38b0f0d86961cc01fff0007ffff80003fffffffffffe00000000ff007fc0000007ffffffffffe0000fffffff
  | 1, 9 => 0x300183c3c7e3de00438000073000006666b314ccaffffffffffffff00fe7f380007fff83ffffff0001ffff80003fffff800000003fc00000000000000e00780387878fc7bf008000003070e18cf0f1f8f61e68e0e181cc00001ff9acd5bfff
  | 1, 10 => 0xf8000001fffc0000ffff83fc1807fff03e7f80ff9c00f07070c0e6cd96ecc006681994700003e000000001fc0003fc300ff0000000003fc01ff00001fffff0007ffc0000000000003ffffe0000000000000001ffff07063e01fc0f9fe03018c03c
  | 1, 11 => 0xfffffffffffffffffffff800039c7907319348e6668ca9ccaff3f3c00000000ccff7fbc0000000039f1fbcfe0000000000000fff8003ffffffffe0007ffe000000000000000000000ff007070c0e6cd96ecccd0001995ff807c001fff0001ff007fffc
  | 1, 12 => 0x1f1f383ff37fbfff379bbe67ffffff183870c6000000000003ffffe307021800f0201000667f8003fffe3c01fffff183ffffffffffffffffffc01ff07ff9fffff0007ffc07ffffffffff3fc03ffff0007fffff803ffffff8003ffe0000001ff0000003
  | 1, 13 => 0xe0ffc7c03ffff3fff9ffe7ffe38386e7f7efbffe7eff7ffcec00001cf8f1e73c0c160a58117f8f9fffe03f07ffff018fffffffff8c1c3863030301820613ffc18fffff03e7fffff9cfffc00001cf8fde7f00cc66299818e0f981cd9bfddff9acddb33f
  | 1, 14 => 0x1c1c303ff37fbf33359ab667ffffffffffffffffffc000ffffffffff00fe07cfffffffffe1ff8003ffe00001ffffffffffffffff8000000003c381c200003838607366cb70000000000000070c000cd96e00cc66ad981fffffc00000001fffffffc000
  | 1, 15 => 0xe00007c0000003fc000007ff83838607366cb700663314cc0c00001cf8f1e73ffffffffe190e0e181cdfffdd999acd5bffffffff8c1c000003c381c2079a0000007060c316060b052c08800001fffffffff0f1f8f7fffff8e1bfff9b2ddffffcd5bfff
  | 2, 0 => 0x1f1f383fc07e0fffffffffffe01fff0007ffffff803ffffff3838f3f00fe6fd00fe7f7bfe1f071e3e0064d20666432a0cd4000007fffc79cfc3c7e3dfffe01fe0000000007f800000fff000001cf8f1e73f0f1f8f7ffff07063e006402000643220cc0
  | 2, 1 => 0xe0e0c7c03f81f000000007f80383860737efb7000000000003fffffffffffff000000000000e0e181cd9b2ddfffffffffff1c1c3039b365bb030582960440000000078f007f800000fff000001cfefdf7ff0f1f8f7f9d80000000000001fe03018c03c
  | 2, 2 => 0xffe0ffffff81fc03fffcfff87c0018f800003e007f001c000f83831cf8f1e73f0ffffffe19007003801fc0e001e0fe63fc21f1f383ff37fbc00000000000003e000000fc07f80006000f07c7cfffffffff0f000001ffff07063e01fc0f801fccc53fc3
  | 2, 3 => 0xfff8003ffffffc01ff07ff801c000000000000003f80000003fffcf8ffffff0f1ffffe19000000001e3ce60000f1ec000ff00ffffc001fc03fffff80063e3e707f80fc1ff80c0630003ffffe3070e18cffffffffffff07063e006402000000000000
  | 2, 4 => 0xe0e0c7c03f81f003f9fce7f87fffffffffffffffffc000000003fce000fff83ff007fc7ffe7fffffffffffffe1e3f1efc32ff0007c0000003fffe0007f87ffffffff800007fffc000fffc73fcc0e6fffeeffcd7fedffffe7e7800000001f9fffffc000
  | 2, 5 => 0xffffffffffffff33fdfef7fd7ffffff807f03e007f3f9cff0ffc7fffff01fff00ff80fe001ffffffffffc0f800000000000000000003c7803c3c7e3df8603e3e7e7ff8ff9fff8fc7bf0f8000000f801e03f00180c60180e7f981cdfffdc00000000000
  | 2, 6 => 0xff00003ffe03fc01e307ff9fffff000000007fffffe00003fc001ffff1e73fffff8f7fff8000039f000001e1e30003c320000003e00780fc3c7e3d8061fe386000000007ffff356000003fc1cf8ffff3fff1fff7fff000000001e3c01e000f183c30
  | 2, 7 => 0xe0ffffc03ffffc03f9fffff8601c180007f03e00003f9c0003fffffcf8f1e73ffffffffe1900000000000001e000f180000fffff8c1c38633fc381c27ffa00000ffffffff80000000fffc73fc00e6fff80ffcd7fc1fff8e00001cc00001fe000003ffc
  | 2, 8 => 0x1c1c3039b365bb33fdfef7fd60606100c8034099804021005383ff000000000fffe7ff80000e0e181cd9b2ddffffffff32b1f1c303ff365bbff379ab667fc1c18f8078038007f3f9cff0f8f8f3f1932691f3f3f9f666a7ff063ffffc0f801fcfe73fc3
  | 2, 9 => 0xfffff83fc07e0ffffffff8079fffffffffffffff800000fff383831c00fc07c00fe7f39f81ff8fffffe03f27fe6701ac03ce3e3cfc64c9a4400000000000383860737efb77e66bf76fcef83831f00fe07cfffffffffff800003ff1ffcfe00000003ff3
  | 2, 10 => 0x73e3c79cfc3c7e3dffe5fffffffffffff8000000000007c7ce0ff01f83ff01800001e00000000000001999acd5b32b000000003301b000019806600003800007ef807e003f60fce3fc001fff00000fffe0001fff800003ff3e7de7e1e3f1efcf6
  | 2, 11 => 0x3fffffff8001fffff183870c6000703840f0400001cf8ffff3f0f1f8f7fff007f80001fffe7fe00ffefffce0e0c7c03f81f00001fc00001c7c79180810400181008003138f8f3f0032010333299526607f807ffffffffe01ff007c003
  | 2, 12 => 0xe3c8000c9a440000654800001fff0007ffff80000000000000001cf8f1e73f0000001e18707003e01fc0d801fcfe53fc30000073e3c79cc0301808600400000e7c78f39fffffc7bfffc000000000000000ff803e001ffffffffffffff999acd5b32b
  | 2, 13 => 0xfffff8c1c3863000381c20003ffc18fffff03e7fffc000ffff80001f000000000000000000707063e01fc0f9fffcfe73fffe3e3cfc64082440cca0448189c7c79f8c9934899800ca033507070c0e6cd96ecccd66adff5f07f83e01fff01fffcff83fff
  | 2, 14 => 0x1c1c3039b365bbc3c7e3d8000000000000000066000000cca00070000000000ff006681ffe0000039f1e3ce7e1ffffffff31c1c3039b365bbf3359ab7e7601fe60007fff700003ff600007070c0e6cd96e000066ac000000000001980d801980003303
  | 2, 15 => 0xff00003ffffffc01ff07ff83e3e707f800007f80c06300f3ff83000000000fffffffe0007f8063ffe000f801ff00700031f1f3801c006003c00000001801f800007fc807f803fc0fff000001cf8f1e73ff000001ffe0000039f1e3ce7e1e3ffffc32
  | 3, 0 => 0xff1c37fff365b800000000001fffff073000007fffffffccac00001cf8f1e73fcf1f8f7f9d000000001fff01fe000003ffcffe0c000000003fffffce0001fffff0007ffffffffffff0003fc0000e600000ffff8001fff800003fffffffe00000003fff
  | 3, 1 => 0xff0007c0000003fffe0007ffffe380fffe6c807ffff340fffffc001ffffffffffff8001fff800003ffe0000000000003fffffffffc03f81f00000000000000000000000007ffffffffffc00001cf8f1e73fff1fff7fff0e0e181cd9b2dd99ffcd7f32b
  | 3, 2 => 0xe3e3cfc64c9a47fcca654fff83838607366cb70066b356000c00001fff00000ff000001fff807ffc000000000000fffc000000007fffc79ffc3c7e3df866000000000000019994ca93353ffffe0e6fffee000000000007f8003ffe00001ffff000332b
  | 3, 3 => 0xe3e3cfc64c9a4400ca654800000000e7c78f398078fc7b000bfc001fff00000ffff8001fe1807f80001fc001fe00ff83ffc00fff80003863000001c200003838607366cb77fe6bff6fffffc001fff00000f0ff8001ff9807f839f1fffe600000000000
  | 3, 4 => 0x1c1c3039b365bbf3f7fbffe77c7c79f8cff37e807f3f9cff0f83ff1f00ffffc00fe7f39fe18e00039fc00001fffb0003fffe00007c03301b003f80007f860000007366cb700663314ccac00000000fc06c00cc7e29f81ff8003ffe00001e1e30003c32
  | 3, 5 => 0x7fffffffffffffffffffc1c18f800003e007f3f9c000ffc001fff00000ffff8001e190f8f9c1ff9bfdf999acd5b32b1c1f3839b37fbf33359bbe6560000000078f39f878fc7b000380001ff800000ffff8001fffff807ffffffffe01ff007ffff
  | 3, 6 => 0xff00cfffc00047fffe004ffffc7c79f8c99348fffffffffffff3f3dfe6ff97eccff7fbdff5800000000000001e1c0e103cd1cff3000000003fff7fff8001fe000fffe60367ffff314fffc7fffe0ff33f93ff0199d601e0e0e181cd9b2ddffffcd5bfff
  | 3, 7 => 0xfffff800000003ffc7ffd8001fffff003800c07fffffff003383831f003201000fe7f39fe1807000001fc0d80000fe03fc0ff1c37ffff7dfc00000000000000000000000078000000f0c000001ffffffff000000000007f8fffffe03fffffff01fc03f
  | 3, 8 => 0x1c1f3039807e0bfc040310079c1c18f807f03e007f3f80ff0c00001cf800000fff18001fff007f98001fffddfe00ffdbffce3e3cfc64c9a44c0c261498203e3e707366cb77fe6f377ccafffffffff33f9300000000000007003801fc0f801f8fe73fc3
  | 3, 9 => 0xffe007ffff8003fffffc07ffe3838607366cb700668016000f83830000fe06c00fe7f39fe1ff8003ffe00001ffff0003ffce3ffffc67ffffc00cbfff800001ff90007ffc8ff803fe9fff000001cf8f1e73f0fff8ffe19807f80001fff000000ff80000
  | 3, 10 => 0xff0037ffc001b803fe00b000601fff0007ffff80003fe0000380001ff800000f0ff8001ff98e0e181cd9b2dd999affff32bff0007ffc00003ffffe3dfffe01fe00007ffc07f803340fff0000000000000000000001fff8000039f1e3ce600000003c32
  | 3, 11 => 0xfffff800000003ffffffffff9c7c79f8c8000019994ca93353fc03ffff0007f00ff803ffff800f9c00003f060000018c00000ffc0003ffff3fc01ffe7ff9ffffff807f03e7fffffff00007c7ce0ff01f83ff0000c001e7f8003fffe3ce600000000000
  | 3, 12 => 0xff00ffffc00003fffe00fffffc7c79f8c9934881810080335003800000cc06c00cc7f29981fffffc60e1c3181e1c00003cd00fc00003fe4033001fe07fd000000000000007f803c60fff383830000fe00000fe7f39fe07ffffc00000001ffffcd58000
  | 3, 13 => 0xfffffffffffffffc01ff000003e3e707fe6ff7fffffffffffc03800000fe000ff000001ffe000e00001fbe01fe00fd83ffc1c1c0039b3640333359a06657fffff183870c6078003800f3003fc0000fff80f0007fc1ff8007fe0001ffff80000fff0000
  | 3, 14 => 0xff00fffffc79ffc3ffe3ff86600000e7c000398078c01b00087070c0e60006ecccd66ac00180000000000001ffff0003fffffff07ffc00003ffffff07ffe00000ffc7ff3ff878fc7bffcf83831f00fe07c00fe7f39fe0707063fffffffe01fcfe73fff
  | 3, 15 => 0x1f1c383ff365bf33379abe657c1c18f807f03e007fff9fff0c7070c0e6cd96ecccd66ad995ff807fffe000fffffffffffff000007c03f81f000000007f87ffffffffe6cb700000000000003fc0000fff80ff0000000000e0e181cc0320598020108028
  | 4, 0 => 0xfff8003ffe03fc01ffffff801c000007ff007f803fe0fff380001f00fc07c00fe7e39fe1800000001ffffe00000000000ff0007ffc00003ff340007ffffe000fff800007fffc063fffffc001fff00000ffff803ffff8e00039fc00001f9fb0003f3b
  | 4, 1 => 0x3c0003fc01e007ff8003e000000fc07f800060fff07c7ce0ff01f83ff0180c7ffff07063e01ffffe01fcfe73fc3ff0007ffc00003fffe0007ffe0000007f80fc18000000000f000000000cc06ccccd66ad9958000001c1830c5e1e3f1ec000
  | 4, 2 => 0x1c1c3039b365bb03058290001ffffff807fffe00000000000073fcdcfefffff000000000000000039f1e3ce7f9fbfdfff3b1f1f383fc07e0ffffe03f807ff8000ff3000007fff8000fffc0000000000000f0f1f8f7e1900000000000001fe00ff83ffc
  | 4, 3 => 0x7fffffffc00000007ff8000000007ef3678663f74fccc7c7ce0ffcdfefff0180c601e7ffffc60f9c3d81f9cce533cf1f1f383fc07e0ffc07fff807838386ffffffffe666b356fffc000000e6cd96e00000001995fffffc0001c3001e1c0e103cc
  | 4, 4 => 0xfffff800000003fffffce00003838607f66fb7fe66f377ccefff831fff00000ffffff39fff800003fffffffe00000003fc3ff00f8c1c000300038002000201fe00007ffc07f803fe0f0c07000c0e6cc06e00cd662d981ff8e1800000001fffffdfc000
  | 4, 5 => 0x1cff3000000003ff35ffb000001fe0000000007f803fe0000383ff000000000fffffffe0000000039ffe3fe7e1e3f1efc3ee0e0c7c03ffff003f9fce7ffffffe0ffffffc07f803fe0fff07c7ce0e601902ff0180c60140f80001fe00001fe03000003c
  | 4, 6 => 0xf8000001fc000000f8001fffffffffffff80000000fffc00001ffffffff00000000000007ffc001ffffe0000fe700000000000000000003300006607c1c18ffc7ff3f807f3f9cff0ffc00ffff00003ffff8007fff800e180019b2dc0000cd58000
  | 4, 7 => 0xff00ffffc001fc0000000000000000f8c9934880000000335000001cf8f1e73f3f3f9f7e7b0e0e181cdfbeff999afdff32bfffff800000003fffffff8001c1c18f807f03e007f3f9cff0f8f8f3f193269100321910660000e000019b201fe000003ffc
  | 4, 8 => 0x7ffffffffc3c7e3df86401fe00007ffc07f803ffffff000001cf8f1e73000078f60007ffffc00000001fffffffc00300ff00003ffe03fc01fc07ff800000e7c78f39fff8fc7bf0f873ffe0e6fffffcccd7fff995fffffffffffffe01ff007c003
  | 4, 9 => 0x73e3c79cc03c600d800400000000000007f8000000003fffc1ffffff800000000000000000000183001fe00c103ffcfffff800000003ffffe3d8000000000006603600663314000003fc0000fff80fffffffffff80000000000001fe00ff83ffc
  | 4, 10 => 0x1c1c3039b365bb3f3d9eb67dffffff0007ffc07fffffff00007c00e0ff00003000180060007ffffc00000001fffffffc0001c1c3039bf7dbbff35fbb7ffe01fe00007ffc07f803fe0ffffffffe00000000ffcd7fec0000e0e181cd9b2ddfe000003ffc
  | 4, 11 => 0x1f1f3800000003fc060318001f8386ff366cb7667fb356ffac00001cf8f1e7300000001e197ffffc00000001fffcfff00001c1c3039bfffff33359ab6657fffff00000000787fffff000000001cf8f1e73fff1f8f7e19007ffc001fff19fe00ff93ffc
  | 4, 12 => 0xff0000336403fc01ff07ff9c000000066036007f3314cc0c7ffce0fffff83ff01ffc7ffe707063e01fc0f801fcfe73fff00ff00003ffe03fc07ff1fff9c7c79f8c9934899994ca9000383830000cc06c00fe7f380000000039f1e3ce7e1e3f1efc32
  | 4, 13 => 0x1c1c3039b365bbff359ab6657fe01ffff8003f807fc000000c00001cf8ffffff0f1f8f7e197f80001cc00001ffff000332b1c1c3039bf7dbbc001e307861fffff000000007fffffff00f383831f00fe07c00fe7831fe1ff8003ffe00001ffe30003ffe
  | 4, 14 => 0xfcfcf039b365bb33fdfef6657fffe0ffffffc07fffc000ffffffffe0060c10c0f0e070818480000000000001e1e3f1efc30fffffffffffffffc060318079c1ff8ffc7ffff8000000000000000000000000000000000007f8e1bffe00001ffffcd5bfff
  | 4, 15 => 0xe0e0c7c03f81f003f9fffff87fffffffffffc07fffffffffff83831f1832611303299526687ffffc60e1c3181e1c0e10000fffff8003ffe03fc01ff07ff801fe00007ffc07f803fe0fff3fc03ffff0000000ff803e001807f80001fff01fe00ff83328
  | 5, 0 => 0xfff8003ffffc03fffff8007fe000fff80039807fc01b000c000003070e18c000000001e6807f80001e3c01fe00ff83ffc00000000000003c3c7e3df865c1c18f807f03e007f000000007070c0e6cd96ecccd66adffff1f063e326402066653220cd4
  | 5, 1 => 0x73e0001cfc3c7e3d80043e3e7fff99fc9ff80c06333f0000000000000000007ffe0000e0e181cd9b2ddff9bcddf33f1ffff83ffffffc0007fff800000000fff8003f80000000000f83ff1f00ffffcff007fc1ffe0f8f9c1cf9b3dd9f9acd5b32f
  | 5, 2 => 0xe00000000003fc01fc07ff9ffffffff870ff807fc39f000f800000000000000fe00000007ffffffffe3ce6000000000001c1c373fbf7dfc0000000000001fff0007ffff80003fff0003fc03ffff0007f00ff803e0000e0e181cd9b2dd98020108028
  | 5, 3 => 0xe300cfc640004400ca0048001ffc7ffff9937f807fccbf000fffffe0000000000000000000707063e01fc0f801fcfe73c0200ff00003ffe03fc01ff07f803838607366cb700000000ccafffffffff0007ffffffffe001ff807c0000000001ff007c000
  | 5, 4 => 0x7fffffffc03fe00ffffe00000e7c78f39f800c06300c0000000e0cd86e00cc662998180000000000001fffffffffff1cfc3039bfe5bb3335feb7fd63e38607f80c817f80c04200f383831f00ffe7f00fe7ffffe1f07063e33fcdfa01fcfe73fd7
  | 5, 5 => 0xe00007c03c01c003f9e0c7f863e3e707f80fc1800000000003ffffe3000e00c0f0e07081e0807f83fffffffffe00ff83fff000000003ffe0000000007ff9c1c18f807f03e00783f98ff0bfc73ffffcd97fccffe6bf9958e00181cc000dc019a0058003
  | 5, 6 => 0xfffff800000003ffffffffffe00000000000007fffffff000383831f00fe07c00cc7f29fe1f1f1e7e3264d2266650000cd4e0e0c7c03f81f003f9fce6607c7c19f8cff03e807f7f9dff0ffc001fff00000cccd0001995f07063e01980d801fcfe73fc3
  | 5, 7 => 0xff0007fffc79cffffe0007ffe38386e7f7efbfe666b356ccac00701cf8fdf73fcf1fef7f9d7ffffc1cd9b2dc00000000000ff00ffffc001fc03f800e0007ffc18ffffff3f8000000000007070c0e6cd96ecc0000019947ffffffffffffe0000fffc000
  | 5, 8 => 0xff00003ffe03ffc7ffdfff9f9f9ef807f03e667fbfdeff0ffffc1fffffff3fffffff7fffffffff9fdfbefffffffffff3bffffffffffffffc3c7e3d800038000e7f78f39fe7efc7bfcef83ff1ff8ffffffffffffffff8070039f1ffce7e1e3ffefff2
  | 5, 9 => 0xffffffffffffffffff9ab7fffffffffffffffffe7eff7ffceffc001cf8f1e73fffff8f7e190e0e1b9cdfb2fd99fafd7bf2bff0007fffc79cfc3c7e3df865fffffffffffff80783c18f00bfffffcf8f1e73f0f1f8f7e19707063fc1ff0fd81feff7bfe3
  | 5, 10 => 0xe0e0c7c03f81f003c1e0c780401fe00007ffc066003340cca383ff1f00fe07cfffe7ff9fe1f07063ff1fc0f9e1fffe73ff31c1c373fb365bbf3f79ab7e77fffffe7c78f39ffffffff000000001c1830611303098526087fff9bffffffddffffffdbfff
  | 5, 11 => 0xfffff800336403fffffffe651c1c18f807f03e00663314cc0c03800000fe000000000000007fffff9f1fffe7ffffffffffeffffffc03ffff3ffffffffffffe00018380000078700000f37fc00000000000ffff8001ffe0e7f9b9fdffffffffbfffffff
  | 5, 12 => 0xff1c3039b365bbffff9ab6657fffffffffffff80663314cc0ffc001cf800000ffff8001e197ffffffffffffffffffffffc3ffffffffffffffffffffffff9f9f9efff7ffbffe7fffffffec03fc1c00ffff0fff07ff1fff007f839f1fffe7fe00ff83ffc
  | 5, 13 => 0xe00007fe3c79cfc3ffe3dffe639fe607366cb77fe6bff6ccafff831fffffe7fffffffffffffffffc1cd9b2ddfffffffc00000ff00003ffe03c001e30786001fe00707fff17fe0bff2fffbfffffffff1e73ffffffffffffffffffff9b2ddfffffffffff
  | 5, 14 => 0xff0000000003ffc7ffd8001c1c18f807ff3e787f3ffcffcfffffe0e6fffeeffffffffffffffffc00000001e1e3f1ec000fffffff9bfe5fbfffffffffd7fffffffffffffffe6bff6fffc03fc0000cd900ff007fc19947fffffffffffffe1e30003c32
  | 5, 15 => 0xfffcf7ffffe5fbfffffef7ffffffff00078f007ffffffff0c3fffffffffffffffffffff995fffffffffffffffffff1efffffce0c7f9bf81f333fdfce7fd7fe000000000007ffffc7b0003ffffe0e0c1862ffffffff8117fffffffffffffe1ffffffff3
  | 6, 0 => 0x1cff3039bfffbbfc01ff07ff801c600001934019800ca03353fc70dfffcd96effff8001fff807f839f1fffe7e1e3f1efc32ff0007fffc01c3ffffe0c7ffff9f9eff37fcbf0000000000007070c0060c10c0c0c0608184fffffc001fc001fffffffffc0
  | 6, 1 => 0xffffffffffffff33359ab0001ffffffffffffff8003c60f0c003fc00000e1800f0007001e67fffe3fffffff9fffffff3fff00ff073e3ffe03ffc7ff07ffdc1c18ffc7ff3ff878fc7bf0c803fc0000f1e00ff007fc1e187fffffffffffffffe3ffefffe
  | 6, 2 => 0x1c1c373e3c79cff3f7fbff865c1c1818007006000703840f07fffffffffffffcc0066819947f8003fff830c5ffffc14bfff00ff00003f8003fc01ff07f81fffffffffffffe060b052c08bfc00000000000000000000007e7e7bfcdff2fd999acd5b32b
  | 6, 3 => 0xe0e0c00000000000000000001f9f9eff37fcbf007f3f9cff0ffffffffffffffffffff39ffff1f1e400000000666532a4000e0ffc0003ffe03fff9ffe7ff9c6000f8c80000199940003353fffc0000fff80ffffffc1ffe0e7f98001fff01ff9affdbffc
  | 6, 4 => 0xe0e0c7fe3ff9fc0000000000039fe60737fff76666b356ccaf83f31f00ff97cccfe7fb9ff5fffffc1cd9b2dd999acd5b32bfffffffffffffffff9ffe7ffffffe0000000007fffffe00003ffffffffffffffffffffffffff8e1bffffbefffffffdfffff
  | 6, 5 => 0xffe0c7c03f81f3fffffce7f87fffffe7c78f3980000000000003800000ffe00f0007fc1ff8007f80000000000000000000000ff073e3c79cfffc7ffdf865fffff000000006666b3560003fffffcf800000ffffffffe197fffffff1ffcffffffffffff3
  | 6, 6 => 0xff1c37fff365bb33359ab6657ffffffffffffffffffffff0cbfffffffffffffcccd0001995ffffffffffffffffffff83fffffffffffff81f3ffffffffffffffffe00780387ffffffff00bf3ffdfe6ffffeffff7ffdfff8e0e1b9fdfbeffe1e3f1efc32
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xededfc242a516fd7fffffaa81510007912b0122aef1580ff0ffffffffffffffaaa9d4ff55ffffffe121528b7fffffffd54092ff02937ffe03fd59ff07ff9d1000f912b0122aff1580ff0ffe481fff56ba4aaa9800155fb6b6feb65da8ff4153a9fe203
  | 0, 1 => 0x6d6dfd6cbb51ff93b7dbfe607d1d1cf917f03e2aff3f9cff0fffeb9ffffebfcffffff39fffa2a2ce121428a7e1e3f1ed4003c3c7179b365bb33359ab6657ff240fffab5d27fffd580fffdb5b7f5b2ed47ff4fdfeffb81c9490149aad701feac5603ffc
  | 0, 2 => 0x15558ac02a80dadbf84854a2dfaffffff5500a0a18522cc06c55de6f29ba1dd4901edead749ffbc5603fff80e802803f80015559fc07f80dadbfefd7ef3ffa7eff7ffccffe481fff56ba4ffffab01ffff47472001500b0abfcfe71540
  | 0, 3 => 0xfffffc242a516eaaa753f8001fffff84854a2dffffffff5501b5b7f5b2ed47ff0f9fcffb01d45431e45bc0d8abbcde53fc3fffffffffffffeaaa753fd57f25240526895c00581008023f2eae98f6fdebecffde6f29fffa2a2cf9f1e3ce7e1e3f1efc32
  | 0, 4 => 0x17171bffd5fe9ea806031d57eda01fad90003f8054c01f000ffffff090a945bfffffffeaa076f6ffff5ffcffebffffffff3d7d79c2428514fffdfefdaa81d1d1cf917f03e2aff3f9cff0ffe481fff56ba4ffffab01fff941430a45980d88998cc53303
  | 0, 5 => 0x6df8002a516c000153f80015150c7916f0362aef3794ff0fb7b7f090a945bf5fffffeaa0343472a45d80f8a9f8fc737033c3c7179b365bb33359ab6657d1d1cf917f03e2aff3f9cff0fa3a39522ec07c55fe7f39ba1b6b6fe121528b7e9fbfdfd500
  | 0, 6 => 0x92ff02937ffe03fd59ff07ff9ff240848000007fffd58055024bfc0a4dfff80ff567fc1ffe22a2cf9f1e3ce74143a1ee832000003dbd5ae915558ac07fffff240fffab5d27fffd580fffdb5b7f5b2ed47ff4fdfeffb81c97f8149bfff01feacff83ffc
  | 0, 7 => 0x92be029377ee03fd59be07ff9d150cf916f0362aff3794ff0cf04005e644924cccd2201995a2a2cf9f1e3ce7e1e3f1efc3228456252bc7833c161e327863afaf3f7efbff9d550e87baaf800000f6f56ba40000000155f9e1e38bcd9b2dd1112895a22b
  | 0, 8 => 0x9292029355ae03fd58ac07ff9fffff84854a2dffffffff550115167090a1453f0f1f8f6a00747473e45fc0f80150a872a83d7d79eb74cfe4ea8864359178000007b7ab5d200000000aafeeae983070e18c0f0e07081e69e1e38bcd9b2dd999acd5b32b
  | 0, 9 => 0xfffffc242a516ffffffffaa8125fe029154a127fab3fe0550eebfd8f6ffffecffde7fe9fffdf5f39fdfbf7dd5512895aabf28286148b301b0022110a4407ffffffffffffffffffffffffde85f956f01ffcaaa800f801ff47473e45fc0f8abfcfe73fc3
  | 0, 10 => 0xa8a863c8b781b15779bca7f867878e2f366cb74444a25688affffc1ffffffa4ffffffc1fffebebcf5bbeffa7ffeff7efffc404087083c01c143c1e0c7804da01fad90003f8054c01f000ffffffffffffffaaa9d4ff55fa2a2ce121428a74143a1ec000
  | 0, 11 => 0xededffecbfd1ffd7fffffff86fafbfafb76ebffe7eff7fdcafffffffffffffffffffffffffdf4901fdead749ffbe5603fff3c3c7179b365bb33359ab66568a8b3e7c78f39f878fc7bf0c915167cf8f1e73f0f1f8f7e197ffd73ffffd7f95553a872abf
  | 0, 12 => 0x45459f3e3c79ce828743dd065afaf3f7efbff9fffbfdfbfff944f23054cd911cc64e69399436b6feb65528fe0153a9fc0032b2b694ef31bb59b3399ae62e2e2e306e80fc1d500c06300f3ffffffffffffffffffffffffc97f8149bfff01feacff83ffc
  | 0, 13 => 0x28286148b301b15779bca6e87ffffffffffffffffffffffffe4bfc0a4dfff80aa0054c155e0b8b8df64ae84f5403018ea83fffffd6cbb51fffffffffee87ff240fffab5d25554c000aafca0a18522cc06c55de6f29ba180000000000000aaac5601540
  | 0, 14 => 0x17171837407e0ea8060318078da01fad90003faaffd59f550fa3a3904da8bd855fe7f38abe61e1c743264d22666532a4cd4c3c38e864c9a44ccca65499a9f5ffcfb7ffffe55542a7caafeeae98f6fdebecffde6f29fffebebcf5bbeffa7ffeff7efffc
  | 0, 15 => 0x3c3c7168b341bb33359ab660725f40526ff5c07fab3f80fff24bfc0a4dfff80ff567fc1ffe7fc903ffead749ffff5603fffe8e8e7c8bf81f157f9fce7f865050c291660362aef3794dd0eeae98f6f5ebac0f0e07095ff80000000000000aaac5601540
  | 1, 0 => 0x383c6159b365b333319aa66565050c291660362aef3794dd0c00000f6f56ba455562b01fffc2f40d521fc006aaaffe0ffc03c3c7179b365bb33359ab66562efff06ed4fedd500ea7f00f3fe481fff56ba4ffffab01fffebebcf5ba67f27766733accfc
  | 1, 1 => 0x3c3c702022412b33359ab2201d1d00f917f0122aff3f80ff0fa2a19f22de06c55fe6f29fe1a2a2ce121428a7e1e3f1ed4003c3c72a266cb2b33359ab3329ffffffd97fa3fffffffffff0c00000f6f56ba40000000155ffd4903edead749fffc5603fff
  | 1, 2 => 0x57579c37487e4ea886435807925240526ab5c07fab1580fff001b7ef6ffffff000054ff55f9e1c30bcd992d9999acc5332be8e8e7c8bf81f157f9fce7f868a8b3e7c78f39f878fc7bf0c9b5b7f5f2edc7ff4fdfeffb91a2a2ce9e1c38e7e1e3f1ef422
  | 1, 3 => 0xbebe73fbf7efbbff7dbeb7ffe8a8b3e7c78f39f878fc7bf0caa3a18f22fe06c55de7f29fe1881e000899b2019888cd03328a8a86148b301b15779bca6e8725740526ef5c07fab3780fff0a0a18522cc06c44cc6629981a294339f0b1451e1e35813c32
  | 1, 4 => 0xfffffd7dbb75fffffffffeed7d10a3f912ba13aaff15e3ff0ffe48109000000ffffab00aa022a2cf9f1e3ce7ebeff7efd723c3c7179b365ba666d36b4cd6fafbf84854a2dfe7eff7f54024bfc0a4dfff80ff567fc1ffe497d0149bfd701feacfe03ffc
  | 1, 5 => 0x3c3c7179b365bb33359ab6657f9200ff32b4926eff9580ffafb7b7fffaffe7ff5ffffffff9fffffe121528b7fffffffd540ededfc242a516fd7fffffaa81d1d1ca917603e2aff3f9cdd0db5b7fdfafde7ff5fffffffb9d47431e45fc0d8abbcfe53fc3
  | 1, 6 => 0x45459f3e3c79ce969f4fdd2e4a4a50e12f80f82d783c18f039b5b7fdfafde7ff4fdfefff999e1e38b459a0dd999acd5b303e8e8e7083e01e157f9fce7a85d1d1cf917f03e2aff3f9cff0e4b5c0a4df7f80ff567bc1ffe1c1c30acd992d99998cc5332b
  | 1, 7 => 0x2c2c7168b341bb13359ab66065858e2f166c376266b356cc8c01b7e000a945b000054fe000497f8149bfff01feacff83ffc92ff02937ffe02a801530557800dbf00054a2daaab3fff55005c5c60dd01f83ff57abc6abe343473a45f80f8a9f8fc73f03
  | 1, 8 => 0xff9207ffd5ae93fffeac07fffff240fffab5d27fffd580ffffa3a39f22fe07c55fe7f39fe1fffffffffffffffffffffffff868611b870e38b0f0d86961cc00dbf00054a2d80002a7f0003fffff090a945bfffffffeaa00036fdedfffffe0000a9feabf
  | 1, 9 => 0x45459d2c3851cfc3c7e3de8047870c2f3664b66666b314ccafffffffffffffffffffffffffb6b682b65528480153a980003fffffc242a516ffffffffaa808a8b3e5878a39f878fc7bf00915167397a75d7f0f1f8f6b46df5f39fdfbf7ddffbedf5bfff
  | 1, 10 => 0x9292fa9355af6ffd58acffff82ef5c06ed45ec5500ea1c00f0f0f1c5e6cd96ecccd66ad995fd4903edead749fffc5603fff92ff00002a5003fd59ff02a81fffffd6efffedd554ea7faaf3fffff090a945baaa9d4fe000747473e45fc0f80150a872a83
  | 1, 11 => 0xffffffffffffffffffffffffe78a312f33269ae6669929ccaff3f3d080a905addff7fbcaa036b6ffbf5fbcff4153a9fea33006df8002a516d5559fffaa81010005002b0002aab1580ff00f0f1c5e6cd96ecccd66ad995b6807f5baad7b60153007eabc
  | 1, 12 => 0x3f3f797ff37fbfbb379bbe67f7574c183870c6050402040a364a480205021800b0201000667feb83fffeff49fffff783fffffffffffffffffffffffffffffffffd6efffedfffffffffff3fe4bffff56bffffffab3ffffb68002b640004801530000003
  | 1, 13 => 0xfaffe7dbfffff3fff9ffe7ffefafbfeff7efbffe7eff7ffced15167cf8f1e73e0e1f0f7c197fcb8fffeaff4fffff578ffffbaba60c1c386303830182071bfff5cfffff5fe7fffff9cfffdb5b7fdfafde7fe4edf6ffd999f1fb8bdf9bfdddd9acddb33f
  | 1, 14 => 0x3c3c717bf36fbb33359ab667ffffffffffffffffffffffffffffffffb2ff47ffffffffffe1ffc903ffead749ffff5603fffbaba60000200203c381c20280fafbfafb76ebfd454ea7f88aca0b1c522cd06e44cc66ad981fffffe121528b7fffffffd540
  | 1, 15 => 0xfa9207dbd5ae93fff8ac07ffe7878e2f366cb76666b356ccad15167cf8f1e73f5f7fbf7eb91e1e39fdfbf7dd999acd5bbbfbaba60c1c386303c381c2079a0808227060c316060b052c08915167ffff7ff7f0f1f8f7f5fffdf3bfffbf7ddffffdf5bfff
  | 2, 0 => 0x17171837407e0ffd5eaf1aaf925fff526fffedffab3ffffff3a3a7bf22fe47d55fe7f7bfe1e161c341264d20666432a0cd445459ffffdffdfc3c7e3dfd7f25fe0526fffc07fab3fe0fff115167cf8f1e73f0f1f8f7e196060434006402022643220cc0
  | 2, 1 => 0xe8e8e7c8bf81f157f9fce7f8678fae6f77efb75444aa76a8effffffffffffffaaa9d4ff55f9e1e38bcd9b2ddbbbedf5b76b3c3c7179b365bb232592b645725ae0526fbfc07fab3de0fff115167dfef5f77f0f1f8f7f1d8000000000000000000000000
  | 2, 2 => 0xede8ffecbf81fd57fffcfff86d001ca910003e0054001c000fb7b7fcf8f9e7bf5ffffffeb9607443c41fc0e0abecfe63fc23f3f797ff37fbeaa2713bc47e242e002680fc05500006000f048480f6f56ba40a00000155ff47473e45fc0f8abfcfe73fc3
  | 2, 3 => 0x92fffa937fff6ffd59ffffff901d00000540002aab3f80550115b7fcf8f9e7bf0f1fcffe190022cc001428a60000a1ec0006d00fd6c8001fc02a600f80062e2e306e80fc1d500c06300f2eae983070e18c5f5e2f08be6e060434006402000402020880
  | 2, 4 => 0xe8e8e7c8bf81f157f9fce7f87ffffffffffffffffffffffffe4bfc6a4dfff83ff567fc7ffe7ffffffffffffff5f3f9ffebfff9207ec958093fffeac07f87ffffffffffffffffffffffffefbfdcfeffffeeffdf7fedffffefefe121528b7fbfffffd540
  | 2, 5 => 0xfffffffffffffffffffffffffffffffd97fa3fffffffffff0db417f5b20147f00a980fe001ffffffffffffff5553a9feabf45459e363c794fc3c7e3df860aeaf3e7ef8ff9fd78fc7bf0f8141460d801e03a00180c60185f7fb9fdffffdd5512a9daabf
  | 2, 6 => 0x92ff02937ffe03fd59ff07ff9fffff84854a2dffffffff5503ff5e7ffff7ff7fffffbf7fffa280039f0a1441e1e35003c3245459c3628794fc3c7e3da861ff7ce848448257ffff7d655035ffe7efdffff3fff7fff7fff002281091e3c01e0a0f183c30
  | 2, 7 => 0xe8edffc8bfd1fd57f9fffff8600d1c0005402c00002a1c0003fffffcf8f9e7bffffffffeb922a2ce121428a7e1e3f1ed400baba62d3d7ae33fd78bc27ffa8a8b3ffffbffbd050e87baafefbfc0feffffa4ffdf7fc1fffdf4901fdead749ffbe5603fff
  | 2, 8 => 0x3c3c7179b365bb777dbeb6ed60606100c80340910040210053ebff9000a9458fffe7ff8aa01e1e38bcd9b2ddbbbedf5b76b3f3e717ff36fbbbb379ab667fd1d1cf917f03e2aff3f9cff0f1f1e7a99b36d3f3f3f9f6e6a7ffd73ffffd7f9fffffe73fff
  | 2, 9 => 0xfffffc376a7f6ffffffffaaf9fffffffffffffffffffffffffa3a39d22fc07c55fe7f39fa1ab8bce1ba03f27544301ac03cc3c38e864c9a448882414912878fae6f77efb77e6ebf76fcefa3a39f22fe07c55fe7f39fe1800001ed4ad44800000002ab3
  | 2, 10 => 0xc5c59fbe3df9cfd7dfefdffe57574c7b7af5d605040204aafc5c5c60dd01f83aa0180c601e000000000000008888440110028286148b301b1133198a660620fa04267ef807e2a3f60fce3fe481fff56ba4ffffab01fffa2a2cfdf3e7de7e1e3f1efcb6
  | 2, 11 => 0x45459c2428514fd7dfefdaa817574c183870c6078703840f3515167efdf7ff3f0f1f8f7f5f497fcd49bfffa7feacffefffce8e8e7c8bf81f157f9fce7f8705040100810400181008003130f0e3a10324113332995266036807eb64000fe0153007c003
  | 2, 12 => 0x4188000810440000414800000dbf00054a2d80002a7f000115167cf8f1e73f0f1f8f7e19747433e45fc0d8abfcfe53fc345459f3e3c79cf8387c3df0648a8b3e7c78f39fafbfdfbf5c80000000000000000000000007fffffffffffffdddbedffbbf
  | 2, 13 => 0x2828604082003000201020003fff5cfffff5fe7fffff9cffffa2001f225602400a80001541fd7d73edffd7f9fffcfe73fffc3828c844082440c8a044818987871d0c9934899994ca93352f2f1cfe6df96edddf6fadff5fd7f83edffff49fffcff83fff
  | 2, 14 => 0x7d7dfd7dbb75ffe3e7f3fec56202000222248066221100cca24af80a4ddfb80ff566f81ffe22a2cf9f1e3ce7ebeff7efd723c3c737bb76dbbf375bab7e7600dae00054a2500002a760000f0f1c5e6cd96e888944ad115941430a45980d88998cc53303
  | 2, 15 => 0x92ff02937ffe03fd59ff07ff82e2e306e80fc1d500c06300f3fffff090a945bfffffffeaa0368072b64000f801530070003121200014006002800000001925fc0526ffdc07fab3fc0fff35f5e7efdf7ff3fff7fbf7fff22a2cf9f1e3ce7e1e3f1efc32
  | 3, 0 => 0xffbe77fff7efbaaaa712b557ffffffafb76ebfffffffffddad55567cfcf5f73fcf5faf7f9d49490149aad701feac5603ffcfffae4242a0163fffffce2a81fffff84854a2dffffffff5503fe481fff56ba4ffffab01fff800001edead74800000002abf
  | 3, 1 => 0xff9207ffd5ae93fffeac07fffff7c0fffefdd27ffff7c0fffffe481fff56ba4ffffab01fff800001edead74800000002abfffffffecbfd1feaaa753fd5068a8b384850a29fafbfdfb550115167cf8f1e73f5f7fbf7eb91e1e38bcd9b2dd999acd5b32b
  | 3, 2 => 0xd3d38e975dbe47fddaed4fff85858e2d1448370044a256000e4a480f6f56ba4ff562b01fff8036fc001528b60000a9fc00045459f7ebc79dfc3c7e3df8660000000000000088904801103fffffffffffffaaa9d4ff55fffc903ffead749ffff5603fff
  | 3, 3 => 0x41418c04081044008241480008a8b3a5850a398050e87b000bfe481fff56ba4ffffab01fffc97f8149bfff01feacff83ffc00286000020020000010200007878e2f366cb76eefb7d6ddaffe481fff56ba4ffffab01fffebffcfdfbfffe75543a9eeabe
  | 3, 4 => 0x3c3c7179b365bb7375bab6e57d7d7df9dff37ebbff7fbdff5febff9f6fffffcfffe7ff9fffffc903ffead749ffff5603fffe8a867c8b781b157f9bca7f865050c2b3664b622663314ccaca1a18d22fc06c54dc7e29f81ffc903ffead749f5f35003ebf
  | 3, 5 => 0x45459ffffdffdfd7dfefdffffd1d1ca915403e2aff3f9c550ffe481fff56ba4ffffab01fff9f9fbcbff9bfdfdd9bcddf33f3c3d7979b375bf33359bbe6568a8b384850a29f878fc7b5003fe481fff56ba4ffffab01fffb6807fffead7fe0153007eabf
  | 3, 6 => 0xff928fffd5aed7fffeac4ffff87871d0c99348bbbb5da97753f3f3dfe6ff97eddff7fbdff5800000000000000a0c0600140fffffc242a516ffffffffaa81ff74cfffef5f67ffff794fffc5d5e60dd21f93aa0190d601e1e1e38bcd9b2ddbbbedf5b76b
  | 3, 7 => 0xfffffc242a516ffffffffaa81fffff84ad4aedffffffff553303021a003201055763b10ee0547431e45fc0d8abbcfe53fc3fffffffffffffeaaa753fd57e000004242850078281400f0c115167ffff7ff7a0a1d0f755fbf8bfebfe03fff555301fc03f
  | 3, 8 => 0x16171033407e0aa8040310079d1d1cf917f03e2aff3f9cff0f5e481efd56ba0fff7ab01fff497fb949bfff95feacffdbffcc3c38e864c9a44c8c261499287e7ef2fb66eb7f766f377ccaf5f5e7add33f93aa2190d645e747473e45fc0f8abfcfe73fc3
  | 3, 9 => 0xfffa07ffffae93fffffc07ffe7878e2f366cb74444a25688afa3a39f22fe07c55fe7f39fe1ffc903ffead749ffff5603fff416dfc042a516c008353f800125ff1526fffc8ffab3fe9fff115167cf8f1e73f0f1f8f7e19003680001528000000a980000
  | 3, 10 => 0x6d00756c8001b802a600b000600dbf00054a2d80002a7f0003b6001ffa56a24f5ffab01ff99e1e38bcd9b2dd999acd5b32bffd79ffffdffdfffffefdffff25fe0526fffc07fab3fe0fff000000000000000000000000022a2cf9f1e3ce74143a1ee832
  | 3, 11 => 0xfffffeb77fff6fffffffffff987871d0c9934899994ca93351b403f5b20007f00a9803e00180028c000028060000018c00092ffe2937fff63fd59ffe7ff9ffffffd97fa3fffffffffff0c5c5c60dd01f83aa0180c601e7febcffffeffef5553a1eeabf
  | 3, 12 => 0xff92ffffd5affffffeacfffff0504050489140018100802352a3a18522ec06c55de7f29ba1dd5d3060e1c3181e1c0e103cd90fc02913fe4037559fe07fd125ae0526fbfc07fab3de0fff3a3a39a00fe05855fe7f39fe07ffffe121528b7fffffffd540
  | 3, 13 => 0xffffffffffffffffffffffffe7e7ef2ffe6ff7ffeff7f7ddfe4be80a4dfeb80ff567f01ffe497f8149bfff01feacff83ffc3c3c0179b3649333359a066577574c183870c6078703840f364bfc0a4dfff80ff567fc1ffe0036f0001528b00000a9f0000
  | 3, 14 => 0x6d45ff7ebc79ffc3e7e3ff8668a013a58000398050c01b0008f0f1c5a28906ecccd66ac88180000000000000aaac5601540ffff07fffffe93ffffff07ffe8a8b3ffd7bf3bf878fc7bfacfa3a39f22fe07c55fe7f39fe1f47473edffd7f8abfcfe73fff
  | 3, 15 => 0x3d3c797db365bf33379abe657d1d1cf917f03e2aff3f9cff0efaf9cfefdfbeeeecd66adddfb6807eb64000feabff567d543000003c895809000000005507fffffffffffffd554ea7faafe4bfc0a4dfff80ff567fc1ffe0a0a081880320510020108028
  | 4, 0 => 0x92fffa937fff6ffd59ffffff925fe0526fffc07fab3fe0fff3a3a39f22fe07c55fe7f39fe18000000000000000000000000ff9207ffd5ae93fffeac07fffff240fffab5d27fffd580fffffe481fff56ba4ffffab01fffbe8803bfca9649f9fb5403f3b
  | 4, 1 => 0x92d202937dae03fd59ec07ff9252e0526abfc07fab15e0fff05c5c60dd01f83aa0180c601e747473e45fc0f8abfcfe73fc3ff9207ffd5ae93fffeac07ffe00000026805c00000000000f0a0a18522cc06c44cc6629981a2a2ce9e1c38e7e1e3f1ef422
  | 4, 2 => 0x3c3c7179b365bb232592b6457fffffffffffffd554ea7faafffffffffffffffaaa9d4ff55fa2a2cf9f1e3ce7e9ebf5efd3217171837407e0ea8060318079fd240ff7ab5d27fff9580fffd15167090a1453f0f1f8f6a0049490149aad701feac5603ffc
  | 4, 3 => 0x3dbd5ae900000000557e50dac6b57ef367a6e3f74fcccfcfde5ffcdfefaa89c4ef11fdd5d30e4f9c3d89f9cce533cf17171837407e0ea80603180787878e7f7efdf76666b356eefc000005664492400000001115dd5d3040a1c3101e1c0e103cc
  | 4, 4 => 0xfffffc242a516ffffffffaa807a7af2ff66fb7f666f377ccefffeb9ffffebfcffffff39fff800001edead74800000002abf280060408000300020002000325fe0526fffc07fab3fe0fff0b0a1c5a2cc06e44cd662d981fffffe121528b7fffffffd540
  | 4, 5 => 0xbeff70202a512bff7dffb2a8125fe0526fffc07fab3fe0fff3fffff090a945bfffffffeaa022a2cf9fbe3fe7e1e3f1efc3ee8e8e7dbffaff157f9fce7ffffffe0ffffffd27fffffe0fffc5c5c60d401d03aa0180c60140b89001ba017015403000003c
  | 4, 6 => 0xf80000016c000000f8001fffffffffffffd554ea7faafc00000f6f56ba40000000155f8036fc001528b60000a9fc0002800014891009113308806607dbdbfffd7ff3ffaffffffffcffe487fff56ba7ffffab07fff8016380011209400008958000
  | 4, 7 => 0x6d00fd6c8001fc02a600f8006000005048914000000000225115167cf8f1e73f1f3f9f7e391e3efcbcddbaff999aedff32bbaba60000200217d78bc22a81f5f5cfb7ff5fe7fff3f9cffff0f0e3a19326913332995266a495f0149bbf701feacdf03ffc
  | 4, 8 => 0x45459ffffdffdfc3c7e3dfd7f25fe0526fffc07fab3fe0fff115167cf8f1e73a0a1d0f74197ffffe121528b7fffffffd54092ff02937ffe03fd59ff07ff88a8b3e7c78f39f878fc7bf0c8f1f7e5e6edd7fcccd76ff995ffffffffffffff5553a9feabf
  | 4, 9 => 0x45459f3e3c79ce828743dd06525240000000007fab15805503fffc1ffffffa4aaa9d4c155fc94b0149baf701feacd703ffcfffffc242a516ffffffffaa805050c2916603622663314cc0e4bfc0a4dfff80ff567fc1ffe00000000000000aaac5601540
  | 4, 10 => 0x3c3c7179b365bb373d9eb66d7fffffd6efffedfffffffffff01400609000003000180060007fffff5bbfffb7ffffffffffcbeff73fbffffbbff7dffb7fff25fe0526fffc07fab3fe0fff3fffff090a945bfffffffeaa05f5f39fdfbf7ddffbedf5bfff
  | 4, 11 => 0x1717182400500ea8060318001f978eff36fcb76effb7d6ffac00000c6850a20000000014197ffffe121528b7fffffffd5403c3c7179b365bb33359ab6657fffff84854a2dffffffff55035f5e7cf8f1e73fff7fbf7eb9497fb149bfff11feacff93ffc
  | 4, 12 => 0x92ff02937ffe03fd59ff07ff9d150ca91660362aff3794dd0e5ffc6addfff83ff57ffc7ffe747473e45fc0f8abfcfe73fc392ff02937ffe03fd59ff07ff987871d0c9934899994ca93353a3a39522ec07c55fe7f39ba1ebebcfdfbeffe7f5e3f1efebe
  | 4, 13 => 0xbebe7179b365bbff7dbeb6ed6da01fad90003f8054c01f000d15167cf8f1e73f0f1f8f7e197fc902bec89249ffff560376b3c7d737bbf7dbbe365f3b7c77fffff84854a2dffffffff5503a3a39f22fe07c55fe7f39fe1ffc903ffead749ffff5603fff
  | 4, 14 => 0xfcfcf579bb65fb77fdfef6ed7fffe0ffffffd27fffffe0fffeeae981060c10c0f0e07081a4a2a2cf1b1e3ca7e1e3f1efc30fffffffffffffeaaa753fd57ffffffffffffffd554ea7faafe4a480a4d56b80aa00000155e7fdf3bfffbf7ddffffdf5bfff
  | 4, 15 => 0xe8e8e7c8bf81f157f9fce7f87fffffffffffffffffffffffff07063a1832611313299526685d5d3060e1c3181e1c0e103cdfffffeb77fff6fffffffffff925fe0526fffc07fab3fe0fff1b403f5b20007f00a9803e001c97f8149bfff01feacff83ffc
  | 5, 0 => 0x6df8002a516c000153f8000da013ad90003b8054c01b000c000003070618400000000146c97f8149bfff01feacff83ffc000000000000014140a002801d1d1cf917f03e2aff3f9cff0cf0f1c5e6cd96ecccd66ad995e1e1434326452066653220cd4
  | 5, 1 => 0x45459d2c2851cfc3c7e3da8042e2e356e89fc1d500c06322f00000000000000000000000001e1e38bcd9b2dd999acd5b32b056df8242a516c000753f8000000002910001200000000000febff9f6fffffcfffe7ff9fff9f1f38bcf9b3dd9d9acd5b32f
  | 5, 2 => 0x92fa02937fae03fd59fc07ff8da51fad90403f8054c21f000fa20010000000055fe2b00aa07fffffffffffff5553a9feabf7d7dff7fbf7dfea2a753fd47600dbf00054a2d80002a7f0001b403f5b20007f00a9803e0019e1e38bcd9b2dd1112895a22b
  | 5, 3 => 0x41008c0400004400820048000da83fad91023f8054c83f000eeae98000080080a080408000747473e45fc0f8abfcfe73fc392ff02937ffe03fd59ff07ff87878e2f366cb74444a25688affffff5b2a947ffffffffeaa1b6807e120000b60153007c000
  | 5, 4 => 0x3dbd5ae900000000557e8a8b3e7c78f39d050e87ba0c8b0b1c5e2cd86ec4cd66ad99180000000000000aaac5601540bcfc73f9bfe5bb777dfeb7fd62e2c206e80dc15500c04200f3a3b7ff22ff47f55fe7ffffe1f47473e57fc5f8abfcfe73fd7
  | 5, 5 => 0xe8c087c8bd81d157f9ecc7f862e2e306e80fc1d500c06300f2eae983020e00c0f0e07081e0c97f81edffff49feacff83fff0000029355ae0000000005579d1d1cf917f03e2aff3f9cff0df4f3f5f6cd97fccede6bf995960038b44000dc01120058003
  | 5, 6 => 0xfffffc242a516ffffffffaa8000000000000002aab15805503a3a39f22fe07c55fe7f39fe1e1e1c743264d22666532a4cd4e8e8e7c8bf81f157f9fce7f87d3d1df997f03eaaff7f9dff0ffe481fff56ba4eeeda201ddff47473e45fc0f8abfcfe73fc3
  | 5, 7 => 0xffd79ffffdffdfffffefdfffefafbfeff7efbff676fb7feced55f67cfcfdf73fcf5fef7f9d7ffffebeddbaff5553a9fe22b6d00fd6c8001fc02a600f8007fffffffffffffd554ea7faafcf0f1c5e6cd96ecccd66ad995ffffffffffffff5553a9feabf
  | 5, 8 => 0xd7ff9eb77fff4fffdfffdfff9f9f9efd17f83f6effbfdeff0ffffe7fffffff7fffffff7fffffffffbfdfbefffffffffff7bffffffffffffffebe7f3ffd7efaab3eff7afbbfe7efd7bfcefffffffffffffffffffffffffe2f6cfdf1ffce7ebefffefff2
  | 5, 9 => 0xffffffffffffffffffffffffffffffffffffffff7eff7ffeffff5e7cf8f1e73fffffbf7eb93e3e7bbcdfb2fdb9fafd7bf2bffd79ffffdffdfebe7e3dfd7fffffffffffffffd7cfe7ffafffffffcf8f9e7bfaf9fcffe1976767bfc5ff0fdabfeff7bfe3
  | 5, 10 => 0xe8e8e7c8bf81f143e1f0e7d0725fe0526fffc077223b60eef3ebff9f22ff47cfffe7ff9fe1f6f473ff5fd4f9ebfffe73ff37d3c777fb76dbbf3f7bab7e77fffffe7c7cf3dfffffffff5c90506381830611303098526087fffbbffffffddffffffdbfff
  | 5, 11 => 0xfffffc353b756ffffffffeed1d1d1cf917f03e22763b1cee0e03a00a00fe000000054015407fffffdfbffff7ffffffffffefffffffffffffffffffffffff75240183830c2078701800f37fe481add56b80ffffab01ffe7ffffffffffffffffffffffff
  | 5, 12 => 0xffbe757db365bbffffbeb6ed7ffffffffffffff776fb7feefffe481cf850a20ffffab01eb97ffffffffffffffffffffffffffffffffffffffffffffffffffbfbffff7ffbffeffffffffef4bfe1e6dffff0fff67ff1fff6bffcfdfbfffe7ffefffefffe
  | 5, 13 => 0xedc59ffebdf9dfd7ffefdffe77dfee2f376eb77fefbff6ddaffffffffffffffffffffffffffffffebeddbaffffffffff76b92ff02937ffe03e941f307d792dfe2776ffff17febbff2fffbfffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 14 => 0xd7ff9c242a514fffdfffdaa81d1dbcfb57ff3e7aff3ffcffcffffffffffffffffffffffffffffffe121528b7f5f3f9fd400fffffffdbff5fffffffffffd7ffffffffffffffffffffffffe4bfc0044edd00ff567fc1bb47ffffffffffffff5f3f9ffebf
  | 5, 15 => 0xfffef7ffffeffbfffffef7ffffffffc6c7cf2dfffffffff5c3ffffffffffffffffffffffffffffffffffffffffffffffffffcf8e7f9bfa5f377fdfce7fd7ffaf384850a29fffffdfb5503fffff4f0e9c7bffffffffab17ffffffffffffffffffffffff
  | 6, 0 => 0xbeff73fbffffbbff7dffb7fff058605049934019890ca03353fef9dfffdfbeeffffefadfffebffcfdfbfffe7f5e3f9efebeffd287fffdafd3ffffecc7ffff9f9eff37fcbf4454aa5eaaace0e181060c10c0c0c0608184ffffff521fe8b7fffffffffc0
  | 6, 1 => 0xffffffffffffffbbb7dbff77fffffffffffffffd7cfe7ffafe4ae802050e1800f0607001e67ffff3fffffff9fffffff3fffd7ff07bf7ffe83ffdfff07ffddbdbfffd7ff3ff87cfe7fface4bfc0848f9e00ff567fc1eb87ffffffffffffffffffffffff
  | 6, 2 => 0x7d7dff3e3e79eff3f7fbffa655150c18107006028703840f07fffffffffffffeeedf6ffddfffcb0bfffaf7cdffffd74bfff92ff02803fd003fd59ff07f81ffffffffffffff574fa7feafffe48109000000aaa980000007e7e7bfcdff2fd99daed7bbab
  | 6, 3 => 0xe8e8e4002a016002a150e0001f9f9eff37fcbf6effbfdeffafffffffffffffffffffffffffe1e1c602040822666532a4440faffe6937fff63fff9ffe7ff987040d0c89140199944803353fffc1addfff80ffffffc1ffe5f7fb959bfff95ffbeffdbffc
  | 6, 4 => 0xededfffebff9fe82a753fd5677dfee7f7ffff77766bb76eeffe3f39f66ff97cddfe7fb9ff5fffffebeddbaffdddbedff32bffffffffffffffffffffffffffffe084854a007fffffe05503fffffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 5 => 0xfffae7ecbf81f3fffffce7f87fffffe7c7cf3dd554ea7fa0ca03b40a48ffe00f5567fc1ff8497f80001528015400a980000d7ff9f3e3e79cfffdfffdfae5fffff84854a2df776fb7f4403fffffcf8f9e7bffffffffeb97fffffff5ffcffffffffffff3
  | 6, 6 => 0xffbe77fff7efbbbbb79ab777fffffffffffffffffffffffffffffffffffffffeeedf6ffddffffffffffffffffffffffffffffffffffffffffffffffffffffffffe587ca3dfffffffff50bfbffdfefffffeffff7ffdfffbebeffbfdfbefff1f3f9ffe3b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 99 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 99 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 824 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 824 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 824 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 824 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 3
  | 7 => 330
  | 8 => 185
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdbc3266b729f986d3482eb1a
  | 7, 0 => 0x2dc2dfc42dc2b55f2db8c1c32d3c4e342cb24ee02ca25c9e2bb7946e2ba14e5f2b072acb28d8faf32898237227b71d74278a8ea827658a0526cf67d32648ad6026256a522616ccf425b09a1425302d0b24e08d7223d66c0123a126b023981680228d49a2220049b521e20b2021aab8b821811b9d1fcb55db1f88a60e1dd37b561c9b82401c70dd7c1baa89ce18780cfb18046e9c16d9da461677a17614cb53df14a7a45913a9910b130cb9c812344f2211ed677b0fd0eae90f3ad1d20f352e630c7697f70b20270b0ae507220ac65b25091783d607c4f17b074f5184060a6a3f0508f76c04bc7839039d8bc802df34f902dd72760285c8da00ddacaa002bd691
  | 7, 1 => 0x5e542e935d8b50955d2738d75c19f3645b4549cd5b2b97465b2597be5aa9b19959b50b9858ff5b21583bc269545d04a753f4d42853877f1852d7e4e851b27c0b51234980508cb8125020cc434f794c924f29e0d14f10b6a24ddd2f934d599d444d51dbb64bf172314be2eb4c4a3c54124a1cc89e4970e2f849632c64487a7262471f02be44b8afa143c02be14386572442281bed421dfd1941c9edef411cef863fa462ac3e06d4c33d79f0be3d459d153c7aba583c5a87423b7ba0d23b54e5a03a1361173976f41c3757743e36e9b4de34169700341521d833e5cd29330fd5ca32f7a626327e91ab32607e9c31e4291430fdb59830cc821c2fab20bf2e51cea5
  | 7, 2 => 0x901edd428eac1c1c8e2cdb3d8d6196138c5bedf68b4205528afb01f28a6c67b389a815928955c375887a3a62882df26787c41d7085345395846045eb8422344c82bdd06b8146080f8114bdd5800163fe7f34ac6f7f19460a7f16c98d7ddf8e827d6d98b07c7c8b577c35fc257b694c667b31f1ee7b2df68d7a7d515179f6d0847966c62c787d4dbb78273e6276e2be9a758fe13d744b2fc6740f871773da92ed72ba791d722f1a6071b9222870c409cc7050e3036fea429c6da735336cd6c8606b56c2126a77f3216a73980169745b966889e0736770f19466dbb40164b2fce3640b0b2163e67dd563e0daa362ccf2c460fd27c85ffeb8735fc444005f0aed52
  | 7, 3 => 0xc11c134cc03691f8bffc32d1bec27b49bea24833be31eb63bd3559e1bc6a13d8bc09f5bcba8cc0ebba28122bb7599c14b73af671b5c738d6b5c72fceb44b4698b398956eb34a013ab2d58441b2d3af00b28eac9cb288bb04b1bad7c1af18598aae42d19aada54cd5ac013418aaa477dfaa2adcf2a9430d46a890d603a84c7657a7d3d57ba7732e94a728727da6daaecca4c3c76aa49e2640a46037bda28f9fb3a257c8cfa11191f4a0b572eaa00a0aa49fedda199ee8402f9e2165459ddb5bdd9d693aad9cfce02b9bec02c399cf7a309845fb4397acbdb19751a6df973c9ebe973c8cc797033c9d96dbb83896d95f6595c5ea9c95b92b5690e176189066cae3
  | 7, 4 => 0xf72cb833f6bc8ae0f5fe56ccf5aa601df53ae9b1f494334ef477ebd1f323f456f2eaf353f29d48ebf0efa983efc8a02fee85af4bec3446d8ec1540f5ebc13645eb5b6847eab87239ea43a18aea27aeb4e917f60fe804970ae74e6f55e6d02b6de5fdd998e59e1bbbe453c108e2989782e270f368e1f47ebbe1510ed0e11b01c6e0943642e0183b01df752a01df1e4874debad3e1dd85be9cdc3ecb7bdc2f9540db89aee9db640746db126aabdaeafa2fdac79d07d7c9d0fdd70629ebd5f63ab4d53a5323d4f9c91cd3e96be5cfd87c68cf0f4546ceb9b6ddcdb5eb8acd12eb77ccf611f9cc76e58bc9c41893c8894cafc62dc337c4a68e92c3de79fcc1816788
  | 7, 5 => 0xffa51c9eff17005dfe2600bafcef2995fcd4e632fba17b77fb762a92fb48ea22f88b93dff7bd783c
  | 8, 0 => 0x57071c3855eec6f455ca6f1f53064a7250a5f51e4b68370a4999d4f8493fdda94732c7a146710d204518904744bce07c4127055141063c8740c7e7073f2081f13ef803273ebff62d3d4653de3cecc752378e462f375cae673674907335758c3a353ad8eb343d60ba31cd2cc22f2a78582eada9342dbc729b29d9da5e298a64c9281f5435264ef7d724ebbc0223ba19b02337f35b1aea0a4d1a017ca41795e897166637bb15d5932113753dcd1207000811f56dd8113370610fccaf800f3fa5900ebc67fb0e0eabe20dd52f760c0d30c809cffd82089092cb0833f081074f616d060e4837053879fc04d926380373a72902aad2c502364b0c00e490f200e34df1
  | 8, 1 => 0xb1c03c6db074c118aec60e88ad5b52d7ad2b887fab2c30bbaa179779a445f1fca390573ea31aba409f1e214a9ea809f79d88b8ae9c2db8489b53d3019a2e810c96d0746a95cf9faa95a5e40293ed392e92e93b1e9222e7708ed83cbc8e6174548dbb17a38d6ad0bf8d4cfa1f8cbc55858c564a1f8a5c0031878bfb7786ca8c498552cf17847d64f584515c6283f51b858162dfe37e6dab6a7df89e587d7af2fe7b9511f577e7dc9d77cb5356769239d87583527674c2d76b74b531aa748f851c73f5bfea73ce2ab66ffad12e6fdeeb236dbc6b376be756ea687be4eb6673a3f364fe0ced62c0d36d61ea5a3f60e2837260b4fdac5d9313835985c237586cdc5d
  | 8, 2 => 0xff4ee851fbb07c3ffad91c3efa8ae9a3f9cf5244f98822def60d202bf4d53b27f4062968f3b5d1abf3481209f27bd459f11ca230f110d2ecf0ec9208f08bbb4af023cf4bed407379eb937f53ea6b2033ea52f08fe87f2d23e6c5ad87e682d354e2a438f4e04b7191def13f23dd4e61d9dbe4cf51d9ce1a0cd8a178c2d85ec19bd3803890d305d437d2cc32a8d20732cdd12c9509cfa4eee7cf539ec1cd087d4bcbf8a2e1cad798a1c7b2b977c6961c3bc28895cfc2838668c23db30dc11ea7c2bf932072bf203be4beaa9bedbd803bb0bb57e24fb8d96746b8c5c946b87c35b6b2f317fa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xc8100c8100c8100
  | 7, 0 => 0x1000000000000000c8100000010000000000000010000100000000000000100000000000000000001000000000100001000000000000000000000000100000000010000000001000010000000000
  | 7, 1 => 0x10000000000000010000100000000000000100000000010000100001000000000000000c810000000000010000100001000010000100001000000000000000c81000000000000c81000000100000
  | 7, 2 => 0x100001000010000100000000000000000001000010000100000000010000000000000000000000000000000000000000000010000100000000000000000000000010000000001000010000000000
  | 7, 3 => 0x10000000000000010000000001000010000000000c8100000010000000001000010000100001000010000100001000010000100000000010000000001000010000100000c81000000000001
  | 7, 4 => 0x100000000010000100000000010000100000000000000000001000000000000001000000000000001000010000100001000000000100001000000000100001000000000000000c81000000000000
  | 7, 5 => 0x1000000000000000000010000000000000000000000000000010000000001000000000000000000010000000000000000000100000000010000000000000010000100001c8100000000000100001
  | 7, 6 => 0x10000000000000010000000001000010000100001000000000000001000000000000000000010000000000c810000001000010000000001000000000100000000010000100000000010000000001
  | 7, 7 => 0x10000000000000000000000000000010000100001c810000000000000000000001000010000100001000010000100001000010000100000000000000100001000010000100001000010000000001
  | 7, 8 => 0x1000000000100000000010000000001000000000000000000000000000000000000000100001000000000100001000010000000001000010000000001000010000000000000010000100000
  | 7, 9 => 0x100001000000000100001000000000000001000000000100000000010000000000000000000000000000010000000000c8100000000000100000000010000100001000000000000000c810000001
  | 7, 10 => 0x100001000000000000001000000000000001c8100
  | 8, 0 => 0x1000000000100001000000000000001000000000000000000010000100001000010000100001000000000000001000000000100001000010000000000000010000000001000010000000000
  | 8, 1 => 0x100000000010000000000000010000000001000010000100000000000000100000000000000100000000010000100001000010000000000000000000000001000000000100000000000000000000
  | 8, 2 => 0x100001000010000000001000000000100000000010000000001000010000000001000000000000000000000000100000000000000000000000010000000000000000000100000
  | 8, 3 => 0x1000000000000000000000000100001000010000000001000010000100001000000000100000000000000100001000000000000001000000000100001000000000000000000000000100000
  | 8, 4 => 0x10000000000000000000100001000000000100000000010000100000000010000100000000010000000001000000000100001000010000000000000010000100001000000000100000
  | 8, 5 => 0x1000010000100001000010000100001000000000000000000010000000001000000000100000000000000100001000000000000001000000000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 38 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 38 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_400 : ∀ i, 400 ≤ i → i < 414 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 400 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 414 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)))))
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
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 2128 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2136 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512)))))) (range_split (range_split (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640))) (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784))))) (range_split (range_split (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848)) (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912))) (range_split (range_split (range_split z7_928 z7_944) (range_split z7_960 z7_976)) (range_split (range_split z7_992 z7_1008) (range_split z7_1024 (range_split z7_1040 z7_1056))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 z7_1120)) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 z7_1184))) (range_split (range_split (range_split z7_1200 z7_1216) (range_split z7_1232 z7_1248)) (range_split (range_split z7_1264 z7_1280) (range_split z7_1296 z7_1312)))) (range_split (range_split (range_split (range_split z7_1328 z7_1344) (range_split z7_1360 z7_1376)) (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 z7_1440))) (range_split (range_split (range_split z7_1456 z7_1472) (range_split z7_1488 z7_1504)) (range_split (range_split z7_1520 z7_1536) (range_split z7_1552 (range_split z7_1568 z7_1584)))))) (range_split (range_split (range_split (range_split (range_split z7_1600 z7_1616) (range_split z7_1632 z7_1648)) (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 z7_1712))) (range_split (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776)) (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 (range_split z7_1840 z7_1856))))) (range_split (range_split (range_split (range_split z7_1872 z7_1888) (range_split z7_1904 z7_1920)) (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 z7_1984))) (range_split (range_split (range_split z7_2000 z7_2016) (range_split z7_2032 z7_2048)) (range_split (range_split z7_2064 z7_2080) (range_split z7_2096 (range_split z7_2112 z7_2128))))))))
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
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1264 : ∀ i, 1264 ≤ i → i < 1279 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 1264 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1279 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 z8_576) (range_split z8_592 (range_split z8_608 z8_624)))))) (range_split (range_split (range_split (range_split (range_split z8_640 z8_656) (range_split z8_672 (range_split z8_688 z8_704))) (range_split (range_split z8_720 z8_736) (range_split z8_752 (range_split z8_768 z8_784)))) (range_split (range_split (range_split z8_800 z8_816) (range_split z8_832 (range_split z8_848 z8_864))) (range_split (range_split z8_880 z8_896) (range_split z8_912 (range_split z8_928 z8_944))))) (range_split (range_split (range_split (range_split z8_960 z8_976) (range_split z8_992 (range_split z8_1008 z8_1024))) (range_split (range_split z8_1040 z8_1056) (range_split z8_1072 (range_split z8_1088 z8_1104)))) (range_split (range_split (range_split z8_1120 z8_1136) (range_split z8_1152 (range_split z8_1168 z8_1184))) (range_split (range_split z8_1200 z8_1216) (range_split z8_1232 (range_split z8_1248 z8_1264)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 62 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 62 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340183326409392687724282876894734450688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100749__k11_aux

theorem PEqualNP.Outside.V_meta_100749__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340183326409392687724282876894734450688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340183326409392687724282876894734450688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100749__k11_aux.upper, PEqualNP.Outside.V_meta_100749__k11_aux.lower⟩
