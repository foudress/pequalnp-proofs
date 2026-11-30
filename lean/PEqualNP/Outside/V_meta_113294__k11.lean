import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113294__k11_aux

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

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfff00000f0000000fff00000f0000000fff00000f0000000fff00000f0000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffff00ff00ff00000000000000ffffffffff00ff00ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfffa0000f0000000fffa0000f0000000fffa0000f0000000fffa0000f0000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffc0ffc0ffc0ffc0f0000000f0000000ffc0ffc0ffc0ffc0f0000000f0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffff00ff00ffaa000000000000ffffffffff00ff00ffaa000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffff00ff00fff00000f0000000ffffffffff00ff00fff00000f0000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffff88888888aaaa000000000000ffffffff88888888aaaa000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffc0c0c0c0f0f0000000000000ffffffffc0c0c0c0f0f0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffc8ffc8ffc8ffc8f0000000f0000000ffc8ffc8ffc8ffc8f0000000f0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffc8c8c8c8fafa000000000000ffffffffc8c8c8c8fafa000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffff88ff88ffaa000000000000ffffffffff88ff88ffaa000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffff00ff00fffa0000f0000000ffffffffff00ff00fffa0000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffc0ffc0fff00000f0000000ffffffffffc0ffc0fff00000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffc8ffc8fffa0000f0000000ffffffffffc8ffc8fffa0000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_60
def pairsG : List (Nat × Nat) := [(12, 28), (20, 28), (20, 52), (24, 28), (24, 56), (36, 52), (40, 56), (44, 60), (48, 52), (48, 56)]
def r1sG : List Nat := [12, 20, 20, 24, 24, 36, 40, 44, 48, 48]
def r2sG : List Nat := [28, 28, 52, 28, 56, 52, 56, 60, 52, 56]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [26474987402268]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888800000004444000044440002200220022002201010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf831e364a7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd3ffb6daf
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 5 := S_60.noCircuit

namespace S_120
def pairsG : List (Nat × Nat) := [(8, 72), (24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 72), (64, 96), (80, 88), (80, 112)]
def r1sG : List Nat := [8, 24, 24, 32, 40, 40, 48, 48, 64, 64, 80, 80]
def r2sG : List Nat := [72, 56, 88, 96, 56, 104, 56, 112, 72, 96, 88, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [88064818438216, 88133135255648]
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
  | 0, 0 => 0xf8cc6037f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafacd6577fad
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 48, 49)] (by decide +kernel) (by decide +kernel) low_60

namespace S_94
def pairsG : List (Nat × Nat) := [(6, 70), (8, 72), (10, 74), (12, 28), (12, 76), (14, 30), (14, 78), (20, 28), (22, 30), (22, 86), (24, 28), (24, 88), (26, 30), (26, 90), (64, 72), (66, 70), (66, 74), (68, 70), (68, 76), (80, 88), (82, 86), (82, 90), (84, 86), (84, 92)]
def r1sG : List Nat := [6, 8, 10, 12, 12, 14, 14, 20, 22, 22, 24, 24, 26, 26, 64, 66, 66, 68, 68, 80, 82, 82, 84, 84]
def r2sG : List Nat := [70, 72, 74, 28, 76, 30, 78, 28, 30, 86, 28, 88, 30, 90, 72, 70, 74, 70, 76, 88, 86, 90, 86, 92]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [90220456713288, 28683171940380, 90220521080902]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500000000000055550000aa00aa0000000000aa00aa0141414140000000014141414222222220000000022222222555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xf83f80003c7ec603f931b365ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83fa8ad7dfed697f973b365ffea57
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
    [(0x2020202020202020202020202020202, 48, 49)] (by decide +kernel) (by decide +kernel) low_120

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 24, 28)] (by decide +kernel) (by decide +kernel) low_120

def isoMv_115 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_115 : Lower dom_115 roots_115 goal_115 6 :=
  lower_iso isoMv_115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

def isoMv_118 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000aaaaaaaa, 66, 67)] (by decide +kernel) (by decide +kernel) low_94

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 48, 49)] (by decide +kernel) (by decide +kernel) low_118

namespace S_123
def pairsG : List (Nat × Nat) := [(3, 67), (8, 72), (9, 73), (10, 74), (11, 75), (17, 49), (19, 51), (19, 83), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 96), (33, 49), (33, 97), (34, 98), (35, 51), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 49), (48, 56), (48, 112), (50, 51), (50, 58), (50, 114), (64, 72), (64, 96), (65, 67), (65, 73), (65, 97), (66, 67), (66, 74), (66, 98), (80, 88), (80, 112), (81, 83), (81, 89), (81, 113), (82, 83), (82, 90), (82, 114)]
def r1sG : List Nat := [3, 8, 9, 10, 11, 17, 19, 19, 24, 24, 25, 25, 26, 26, 27, 27, 32, 33, 33, 34, 35, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 48, 50, 50, 50, 64, 64, 65, 65, 65, 66, 66, 66, 80, 80, 81, 81, 81, 82, 82, 82]
def r2sG : List Nat := [67, 72, 73, 74, 75, 49, 51, 83, 56, 88, 57, 89, 58, 90, 59, 91, 96, 49, 97, 98, 51, 99, 56, 104, 57, 105, 58, 106, 59, 107, 49, 56, 112, 51, 58, 114, 72, 96, 67, 73, 97, 67, 74, 98, 88, 112, 83, 89, 113, 83, 90, 114]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [90272465182792, 55092926705713, 55092907690040, 90276759691331, 89276570361905, 89245581658208, 89168658719304]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa9507935
  | 6, 0 => 0xe8ecd955d717d1f4cd1a06916145fd4c6119fd63569c0c2d
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f000000000000f0f00000f0f00000f0f00000f0f000000000000f0f0f0f000000000f0f0f0ff0f0f0f000000000f0f000000000000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0000000000000000f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0ff0f0f0f0f0f0f0f0f0f00000f0f0000f0f0f0f000000000f0f0f0f00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0xc863106b8632168321a06893210687321066321506
  | 7, 0, 0 => 0x8632106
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
  | 0, 0 => 0xfc0000000ff00fc000ffe0ffff00000ffff0000fc0000000000003fc0ff1ee0e0e3c38f0d91c1c03336ccf5ffff000000000
  | 0, 1 => 0xe0e0ffffff0d90000fffffffff00ff03fff001ffffffc000ffe00000fffff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9200fd5525560ff00fd552ffe06d6d00000aa9f9292fffff556049494bfc0ff1ee4e4e3c38f0d93c3c27336ccf5ffff92aadaa9f
  | 0, 1 => 0xf6f6ffffff5f900006d552556000ff02aad001ffffffffffffff9292fffff5560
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
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe02d6806
  | 6, 0 => 0xff2fb71dc71ce7d47dacd9be60d528e8530637b941e4e9c037f61ac420203355
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x9169
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 2 => checkCutEntry dom_115 roots_115 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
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
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
    [(0x22222222222222222222222222222222, 48, 49)] (by decide +kernel) (by decide +kernel) low_124

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (8, 72), (10, 74), (12, 28), (12, 76), (14, 30), (14, 78), (20, 28), (20, 52), (22, 30), (22, 54), (22, 86), (24, 28), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (32, 96), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (64, 72), (64, 96), (66, 70), (66, 74), (66, 98), (68, 70), (68, 76), (68, 100), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 8, 10, 12, 12, 14, 14, 20, 20, 22, 22, 22, 24, 24, 24, 26, 26, 26, 32, 34, 36, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 48, 50, 50, 50, 64, 64, 66, 66, 66, 68, 68, 68, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [70, 72, 74, 28, 76, 30, 78, 28, 52, 30, 54, 86, 28, 56, 88, 30, 58, 90, 96, 98, 52, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 52, 56, 112, 54, 58, 114, 72, 96, 70, 74, 98, 70, 76, 100, 88, 112, 86, 90, 114, 86, 92, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [28682634146844, 90357961869408, 92548326377032, 90254880819270, 90272465182792, 92575105441844, 55087623052344, 90357960034374, 26749427402312, 92548327949920, 92556985124934, 55070510554164, 92557387784262]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 2
  | 6 => 33
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xafe3569b18622d34
  | 6, 0 => 0xfdfd1678fac886a2ef1d8f74c7967f57c2ee07b0bf1ea4f5adb1ba19ac45e05aa5fb77a3a419e3219406effe8b165ba888b80dd482877e707cb03c9e75812c71653b719e5de930955bcdb32458f9cd9d5204903b3ffaa2fb365b989034efbed130d29d682f2285752d59dd0c2cc3c1982c380f682863fb7d233de51b2297850f055a1b15
  | 7, 0 => 0xef1d8f74d37497c9d208be0ac9dcc0d1a2731a4e9ea5623e8ed503768afe4f4e77c76deb7435522363fab46e635d6ed14900c2cb45cf79b5407e183834e3af23183a16db17d70c3014e06d24129a2baa
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888000000000000000155555554000000015554000000000002828282828282828282828282828282855555555000000005555555500000000aa00aa00aa00aa00aa000000aa00000141414141414141414140000141400002222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa01554000015540000155400001554000000000000000000002aaaaaaaaaaaaaaa80005555000055550000555500005555aaaaaaaaaaaaaaaaaaaa0000aaaa000155540001555400015554000155540002a802a802a802a802a802a802a802a8000000000555555550000000055555555
  | 0, 2 => 0xaaaa0000aaab551155115511551155115511551155108888888888888888888888888888888c0404040404040404040404040404040aaaaaaaa88888888aaaaaaaa0000000001540154015401540154015401540154000000008888888800000000888888885050505050505050505050505050505
  | 0, 3 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a155555555555555555555555400000002aaaaaaaaaaaaaaaa82828282828282855555555554455445555555555445544aaaaaaaaaaaaaaaa0000aaaa0000aaab55540001540000015554000154000002aaaaaaaa22222222aaaaaaaa222222255555555404040405555555540404040
  | 0, 4 => 0x155551111555511115555111155551112aa82aa82aa82aa82aa82aa82aa82aa855555500555555005555550055555500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x18314101440c20405
  | 6, 0, 0 => 0xa141488018f10a2455007004245057018024504c20060042962500180289155200600a24550801804c4289140600d10a141498010a245440600a241408018f10a2450077004389141018034424504c600b18914101802891480076
  | 6, 0, 1 => 0x1c10a245018010914130060042c905001801091416c0600d10a5891580109155300600424550c018011a245040600424140c018064428548060042c9081018010b589140601810a245018010914c007600b24504801801162453006
  | 6, 0, 2 => 0x3442890506
  | 7, 0, 0 => 0x42891401d8f10a245040712228914101c010a589140600a24504801842a1245040710b28914101c480a245040700d10a24505847ca245040710a24504c01de10a245040710a58914101c42897450407004289141018010b2450406
  | 7, 0, 1 => 0x424504c018010a2455406004289154018010a2414006
  | 8, 0, 0 => 0x10a2450406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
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
  | 0, 0 => 0x1c1c00000000000003f00000000e0e003c3c03fe40003ffffc0000000000000fc0038380000000f801c1ce3332e3997fffc000000000
  | 0, 1 => 0xffffffc1fb800000003ff800000fffffffffc03fc0fffc007ffffffc000ffe03fc03f0003ff80000003fc0fc1fbfffc00003ffff
  | 0, 2 => 0x3fff001fc70738ffcbfe7fe3e31cccd1c66800000c0c00e611c1cfffff00003fffff00fc0f81e3e3000001c6687c7ff0f0ff006
  | 0, 3 => 0xffe0ffc3cfffe7ffffffffc0000ffff03c3c03fe47073ffffffe7fffff03fff001fc0003f0003f0001c1cfffffe39940003ffffc0e61
  | 0, 4 => 0x3fc73fcccbffe5e0e003ffcffffffc03fff03fffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c3c82222821164a4bffffd2500e4e427c3c27fe64a4bffffd250049494bfc0fcbfb93909f0f09ff93c3ce3332e3997fffe4aaae4857
  | 0, 1 => 0xdbdbffffffdffbb401b5553ffa800006d5546dea003fc0aaac0057fffffffffffffffc03f5553ffa849494bfc0fcbf9b5b400002daff
  | 0, 2 => 0x1f5f7affcbfeffc3c31cccd1c66890908c0c08e61bebefffffcb516dadad00fc0d01414100000142686c6f60f0f6006
  | 0, 3 => 0xffe4ffd7cfffe7fffffffff6d57ffffb7ebfb7ffffffffffffffffffff92aab9215f6c03f5553f7a8bebefffffebd96dadbffffdaf61
  | 0, 4 => 0x3fcf3fdddbffededed6fffcffffffd27fff53fffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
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
  | 5 => 2
  | 6 => 53
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa448ee312cbbb106
  | 6, 0 => 0xf44ab6f7e6be2a78d6936ff5d37497c9d208be0ad12e564fcfc27c90cf097fc5c9dcc0d1ae5a0ed7a83d884ca2731a4ea02cd8d49f37adce97485f958d5c9d228afe4f4e8870eb76870511b778a8109f7829dace77c76deb721a0e6b6be1709759c88df7576f6dfb55c3a7e7556cd20e4f1910f24b8d86624b190a204900c2cb46ba815145a379424541cdfd427ffe9d345918ca3238b51c29bc494724ddc68920b6c2f51f376cbd1c041e2e19bddcb4154a00fa14e06d2413df4681129a2baa10cc2e1b0794ed70062913b10474f4880114de3f
  | 7, 0 => 0xffa47019ce630649ce5d6c26c4b9451abe7047f6a95904f99eb586be91edaff87d9312506b3ea21160b05f565f44859744996c482faee1db2cdfff6127880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8
  | 6, 0 => 0x8c22514002912a0684404004
  | 6, 1 => 0x241200969008b251
  | 7, 0 => 0x12026216914da
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 4 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 3 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(3, 67), (6, 70), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (17, 49), (19, 51), (19, 83), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 96), (33, 49), (33, 97), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 49), (48, 52), (48, 56), (48, 112), (50, 51), (50, 54), (50, 58), (50, 114), (64, 72), (64, 96), (65, 67), (65, 73), (65, 97), (66, 67), (66, 70), (66, 74), (66, 98), (68, 70), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101), (80, 88), (80, 112), (81, 83), (81, 89), (81, 113), (82, 83), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117)]
def r1sG : List Nat := [3, 6, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 17, 19, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 33, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 48, 50, 50, 50, 50, 64, 64, 65, 65, 65, 66, 66, 66, 66, 68, 68, 68, 69, 69, 69, 80, 80, 81, 81, 81, 82, 82, 82, 82, 84, 84, 84, 85, 85, 85]
def r2sG : List Nat := [67, 70, 71, 72, 73, 74, 75, 28, 76, 29, 77, 30, 78, 31, 79, 49, 51, 83, 28, 52, 29, 53, 30, 54, 86, 31, 55, 87, 28, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 96, 49, 97, 98, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 49, 52, 56, 112, 51, 54, 58, 114, 72, 96, 67, 73, 97, 67, 70, 74, 98, 70, 76, 100, 71, 77, 101, 88, 112, 83, 89, 113, 83, 86, 90, 114, 86, 92, 116, 87, 93, 117]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [55092925653041, 89168203892296, 90259583938899, 29786440741916, 90362271778886, 90358364528712, 93652151124832, 55342033952820, 55091934600248, 90362659037251, 93652184549472, 76059967168072, 55074821839924, 93575832815644, 93575295033416, 90259579953747, 90525481901126, 90276759691331, 55342033756209, 90259195108438, 27853705590300, 29786978541596, 55092974798904, 55075745777713, 29889519957020, 55341043888480, 90357909766984, 89211156182112, 93558115164243, 29786978535452, 93660743152480, 90272012901448, 90259580018774, 93660808497248, 55092977879096]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 8
  | 6 => 143
  | 7 => 869
  | 8 => 540
  | 9 => 42
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf2398605e7fb14cbd7207dffa25cce1b958ec21c7636785c6f13e0aa674cf2a5
  | 6, 0 => 0x799d7605789afcba7830b3b7745efc72744965387299b26172185ae86e93f32866f8ddac66a831b864b44774633243716244b78b6010f6175e8e8cdf5d6039695cd417475c8999365c45ab5e58f4e7e658a71d705608e31e55404b4d540ceedd515af04d5137e23d50995d504b6036ab475346c2474596a1460ef18b40e10224404348043a88e5053701c37134d49a0c3493b5533319f8752e04c8482ca37a182c909eca2b01be592aa4dbc427ff83b82471af5a2210c89c20e41a8a209650141d0963481c6e78cf1bfc2181194a22f117f6bf5a175a96e9172a573513a07f24123f87c10cf07c8a07af6d1c06d5b2ce0673857c03eb20ac0382734501b2229e
  | 6, 1 => 0xe4caa4f5e39c1face3028b5ce300cea7e2ff0cf8e297fdb0e15e9d59e132146ee0abf7cedf4548b4df1fdd97dd83d2c5dd45b052dcd3f1d2db68e784da40e318d8598c76d785e5fed3bf02abd2ebf68fcf15559ccd086cf8cbef2b3ccb0cec8cc932be79c405e489c3eba9b7c1f08fbbc1c9f626bccdece7bbfb6e27baafd300b989e66ab9847a62b96108cfb38427bcb068232badca44a4ac96e17ca57d3334a57305699e311f529c22000d9b20d18d9ad8927398daeb779704884092fc1f309121f11d8eff022e8cdb9e198b2dd95d8aff165f88dbce418838bda385ed39c78591f4fc83c868fa8255721781bdb35681a4c1be80f60b827efe3e9f7ef481c2
  | 6, 2 => 0xfbaca352f91fb08ef8c4a812f8905f5ff7ebc049f74c532bf62de5adf52baaf2eed9b4cbecd76bbdebd6f890eabeb75ee8c9753ce873081ce704dad0
  | 7, 0 => 0x165ad6cc15f2029c15a62dff158ea45c1557faf414eff6b114ae1a25143cdd4213cca60e13a61972124f5b611218da5a11d316a811afeca8119c0c821014415a1010e1a30f951dac0f6c1a180f4dab8f0e977a600e1de7240e150fb00dbf61cd0d8014360cf585ee0ca2e5a90c774c3c0c3c827c0b8b2b4e0b6823d50b37ca880a35e04f0a1f6bcb0a03363809e8b8d709e815d909928d3a098da500093d2d1b0891d3ec07dca6b807392e7e06e6a5af0627bcbf05092f7504e9aea004d04f75049e4094047e33be044817e30422f81c03f4fe340350ee2d032ae224031df9da02ed78f5029be8b6024a685701d9bbc601ad74d30187ef9601511e1900a61875
  | 7, 1 => 0x28a0c1f2289969d0285a735a282aaa3b28115a82279c0d672773b8db2757fe68274f2814274327e327085b02262ff78225b64e9e255ab8c6246a0a18245d917e23daaaca23a4a0682346bf042337d4dd22776461223761b022340cba222cbc9921b89a86216c486c214d3cad211f207e20d9a620209172372039438d2027bcc81ffdbfd21fc571071f8edde81f77a6911edc385d1ec9a6f71e2ef8a01e2d3a7e1e22fe391e0eed781d8ba0af1d8159301d73a4101d3b11581c8e841f1c4848351c072f171a7a0fa119f6e38119e1f3a119d243d0196137c718f85fc118f07d3e188ddd57182b796e177f261c17730fed175f864b173e41631717804e167bf91f
  | 7, 2 => 0x38d819b038d64fbc38a4e2ad3846089138128bbe37a9b3b837a254a5377e35a036fc21a936b13bad36b12748364071483601a23235a9362d358d508a34d49a0c34b1ebf23462df5a33a14aa833153461328181fc327dfa05325fc724325e916c324f69b53245056c318250eb315b24cc30ea050630c1874830ae718d3096061d3084f21b307d7e7c2fb1afbe2fa77c282f6a5a242f650e8a2f1cdf502ef0c87f2ee83a8a2ea2529b2e87f0792e5488252dfeff862df218ee2de1a7bd2d1c51b62cc663a72c8e4ecd2b895bc02b7c21eb2b6ded562b5a57732b0f830c2b00135a2a7f876929e3487529781e6b293cc1c128e7344628b48a2f28a985ec28a55956
  | 7, 3 => 0x48471d164842a79c483e998a483633aa48171bd1481112b447fbcde9472ee203471a17ac46dbfe32462596d546250cd246007c0b4575c7ca4431e35343e418dd435478064311732d42b7951a428bfec14283469f424d1e514234e402422a4e424228bdbf41f812fb41ee1c4e4141bd054128b858410bb2a34103243540f254fc40b559bf40b4bc8040a8b003406732c94062e7653e8a9b433e4b1ee13dfd546b3df1af803dc122773d6d90453d6d39193d3953f53d2edc593d286cf33d0349933cdeb8cc3c9a4dfb3c97ebba3b869eb03b614e5e3b291b803af99c2c3af7f12a3ade35843aae1c583a12801f39c4b5a939a50596396a3b8239692c9c395d73d2
  | 7, 4 => 0x5e0842b65dd6adce5dc02c935d21bbb05ca9a8645c6f06355c6564045c5f392f5beaa7ec5b0558825abda2825aa7eeb05a9addfb59b6305d58924e1e5860b066584af1d857efe95c577b60b056f6b93456d14dbd56cf2e8f56996fef5687a0ed566e4b1d566de42456444d3855ca1a565517ad0b54e2d8f75458475653b74a9a535bbafb530a146a52c314aa526b372a5172d67050f6596350da0ef2508f844a50196fce4ff126864ff0fb434f9b58fd4f475a144eff78564eed048a4e4481e94e3a08e74e13becf4e04f6154d974eeb4d8ac0554d3882744d00fea84cafc42b4bc4016c4b8c3c5a4b5bdbda4afb74aa4a2d75e24a00e84449dd75b7487f7835
  | 7, 5 => 0x7379a37f73728860734fbd4b73405c5672e9199272b15712724551d5720bcf6a7179f9f87163b769708c04e0703e3a6a6fe64a186fdf32616fb1d58c6f6568216f0540f06e9fc14b6e93a4626e10f9cd6e0c1c056cf638bd6cf2899a6c5f0b096c11d7556be9d66b6b7f01cc6b35032c6b1610486b12ba756af41e736ab608506a5d6d8d6a2a681b69be3a4969b3e9f468f20d47686064eb67506bad6747949566e9167165f834e665776d1f654ca8196546d6d464c5137064c51053646f49c664271bc163f6989a63e896a2637762ff62f2ad8e627501436274322f61e772176119dcfd60ae44c55ff310fc5fce97245fc99ec35f8e52905f6610775ea0f005
  | 7, 6 => 0x8313ba4f82753b78825d30518215a08081b213738189031a8159c9f080dbab6280b06233806297bd80564e058021e1647fdbfd9b7fb9f8d37f842a1f7f22958b7f1142b37ebd748f7e5e347a7dcc12ce7da9d3b97d5c09437d475ee27d2cd0197d08963b7cf320f27cc8de507c71808a7c4de4f57c37ac1e7bf4613e7b4e07a07b4a25ea7b3cfa317b205a2c7b0c71ee7a181bda79f31e1879bc33b4798cf91f7913f1917907e91679069f8778c7fc7178c6271b78a437e778823e4678804a33780ab24777c5541b776d562d7753994a77210dc976f25705769638647678ce5c7613468f760fdc2075be4e0675ad6749756c207974d9a5b073eeb32873ec8ea5
  | 7, 7 => 0x99bc7fb098c73ed098c193d09886f9ef9854f47e9850753697e462b797b27a7e97b148d097558bde974e9e3496ec295d96c848689699079e963183f795e5debd946ee2fd93ce17f793cbe0d2938b9485937ccbb89360934e92cbdb9a92cbce0392b8bc0c9248521c91fd473891dd75ad91b6f8a09162ab09913362cd90809dc79003479a8fd9e90b8fb8619e8f6822cc8f4736618e9086588e8f31768d3765298d3009928bd8e1a98bce22d18a2cffa389d75b74897c1f5d8876fd148840e7ca87ef607b875bae1687076b2386f9c67086db18588654e1e885f82c1385aa619d8575d730856ec31984de186f848f9194847892e4842f35f483af9dc3835e0f33
  | 7, 8 => 0xac482b2eac2a84c5ac16f3faabc92984abbdb91cab739c09ab4ce308ab40f1f2aabf6592aa9420a4aa8b77f5aa8645b2aa5056b2a9f31830a9e134e3a9c9ca00a994c2c5a92d2baba92d13a9a8d2cb49a881cff4a8069e47a7a23777a7568edfa6f2a527a6b7216ca5f12649a55672b6a4cb275da4c2c051a47cfc61a43abacaa3d9a470a2d7f20ba2c5ab50a2836283a2349ef6a1e98882a10115e7a0c6f477a0ba5741a08d7b9ca03607f4a00dc0f39f9cf68e9f138b6d9f07a1fc9eecf1c19ee33ce79e4136a69dede79d9d7261319d5946cc9d4cdf899ceb3ece9cea299f9c2486ca9c115c8e9b86401d9b680f909b56ddee9b3dfa729aff38ec9a552cae
  | 7, 9 => 0xbbd88bbfbb70eca8bb623642baa380d7ba9ef381ba5aac42ba525109ba29e291ba28d21aba2102eeb9ef4e69b94cd0e8b9279b05b9113bbdb8d0c4b4b8adcae5b86782c3b84bed37b737dee4b736e016b72391ebb6a0808bb649e7f9b6225a98b5b984eeb55bb435b54488cab530286ab50de9bfb50cda0bb4e8c1a0b4b86120b46fb9e6b46c039fb46b8c97b42f5aa3b424d3eab41882f0b4098ec8b31b28dbb309e63fb2ab907ab140fac8b12eba5eb0cd8b2ab08b6749b0632387b032edd5aff6235bafd62177afa095e0af9c5338af82b266af750a15af6debc9aee092f6ae8de99eadf88a58adc1bc9cadbe34a5ad49e388ad1f73d9ac9d4b7eac5bd2c7
  | 7, 10 => 0xcf3b5497cf007eb0cefcf6b9ce70edc0ce143b7dcd3f3d95cc731093cb214f4fcaeb44edcad91de0cad384d9caa26b02ca9d7a77ca8794b4c9f7080bc9e741a6c945605bc93799a9c8b17495c84da014c84616bcc825cba5c748471ec70c0ed0c6be4b16c639dd84c5bbbe75c5ab5ab7c5687563c56630fac55f6b4ec5219c52c5186684c4c30ea2c4a27a40c49001a6c41d7a56c3eaac78c38757b6c3514d54c25d84bbc2317474c1dcdf04c1894602c1574155c0c41093c047c27ec00f83d5bff03c62bfdc2143bfc350b4bf3c3761bf24537dbecbed58bea16afebe8be309be28f1fcbe237df3bdcc3961bcb84041bc7cbc86bc4da2e7bc46b224bc21c0af
  | 7, 11 => 0xe13de105e0631591e02ea024e0268d43df75648adf675661deb1878edea3d2bbde8d753ade770fafde50faa1de297fe9dd455094dd449dc7dcecf692dca41f50dc198727dbef145fdbbbd8b2dba15c51db3aeb6fdb2e107ddae8fa02daa64b17da89dfb6d9ec8cf9d9a3840dd988d2ead969bdaed9653f2fd95125ffd916e86ed8465216d82d9777d7afbafdd7a4e8f7d6ccf68dd6632f34d654ba97d653a14bd63069a2d56bb1fbd4918872d46a395dd431df5bd428b06cd41b73c1d40d082cd3c73abbd3bf3db6d382c126d275bea4d227c0c0d20c4d3ed202a09cd1d9204fd1439c32d12c5fbfd111d838d0f7e3fad0a890fed065c1dad020475ccfe00e55
  | 7, 12 => 0xf6a6a6fdf67d34d1f639bf58f6344dd9f5b61dfbf57e4a84f55d9fe3f494a606f48dc47df447d024f3ca416ff3ca1819f30b003af2c866d9f2a33805f24d3dedf1103c20f0b3f493f0ad1ed9efc1d85fefbd8ddaef5f6388ef59e4f5ef452113ef345f47ef29b2a9eed4678eee763e2eede7aa4cedd8a7d4edb1d2a7ed853575ecac5dd8ec5c8745ec1a5c24ebc656c8eb2bf637eae07d5bea2a57a9e9d2a346e984d8d0e951c824e8a85c02e8a59ddce6ac7296e69d1a69e63821b6e61f7211e5f107d1e5d3c32de4bd3646e4900f68e485ba91e4603d67e45caeaee442af43e3bfddb6e2a40986e2939deee27f78bfe24042b0e238abade1e8ffd1e1da975c
  | 7, 13 => 0xff797c13ff4bb2c3ff3a73d5fed7e13afeb3b67dfe777c2bfdce4572fdacc1effd9c6aa0fd807afcfd115b82fc6db308fc6a6169fc671ccbfc5978d2fc1899c9fbe50d2bfbccd141facfa180faa06856fa6d2ca9fa4c12d7f9dc8960f93ef24ef926833ff914e6e4f8e64c69f8e4b3acf8e0138ff874c9fbf850f8dbf81030b9f7d161a3f7b27914f7b1bb2af7a0e262f6d0cfe9
  | 8, 0 => 0x22643afd211ed87820d44a15209f67771fdcceb81f62a8161ee09f861d6b14241cf51ab41ca7503e1c92f1f71c726da01bcad3701ac0a6871a69146e19cec221191da05119056fde177f261c168f19c1166078f4155b231b1526407d14e4c63814d8760713e03d4013d5d67113b0aa691363b45d12afea601297dbf812621fea12034bf41201c57111afeca81147512f10cf47f7105fae6e100673930f5b4b4d0e5087eb0dac57240c5d09e50c3965cf0bfe0a830b0609310a944c7d0a1fa6d6084ce46407e8d250072f7f9a0703f3cf06e4b05406e1b5240681adb404f8aa72040b5797039fa6b5030285c302c61e3b01701e9d011ae94c00fde3970061b503
  | 8, 1 => 0x41cdcf1041bf3ebf41bedf38416b83fa41579f7d4129e34b411db98440bb7374404bf1993fa2db913f3c68383ea9d6383e70b6583db6d5af3d0801793b6409d339d18c61394fb8b438fa1ff638bf936638b59803379bce513758d8c13640714835fd66493415ef493380ffa732a3cb59326090e231fa58a8316461b030f8a76830ef0df92f407caf2ecb0af82e33970b2df218ee2dc2dfc42d9c2f0a2d8fa4172d85324f2d3767d92c54b4db2c07c3d52c05ae5b2b1fd4852a68cb132a23fcd82a134ad929cf964b299e18fb295c36c628e43b1e28a0c1f227b71d7426e769e82603f20d25eb3ab6256fb55b25050bbd24b7414724582c8423d66c01227c5c63
  | 8, 2 => 0x5f09e6af5ed814615e76f40d5e46c38d5e2929975e10b92b5d220a4f5ccd19515c5f392f5c09abb45bd7019d5bbbe13e5b104e755aec5f875aa362225a659f515a3189ca5a2ad2705a10bfd659e3bf5458afec955843cc1456dcfc7456cab362561caa3e555817c954faa4b6546fb41b536d36bc535bbafb5320374052f4ce4052c74340529792315287781551e8ca4851b693ab50a3d09e4fd860234ef8d9b44d1f0d0a4bc1e32f4bb054c54b8cf7014b7de2204a54e61649a5800148f2133348c49ed048812873487a7262479eb2bf4750e8494747e7a84729fcca467d24f34674aa7a454ab35b451c491b451b37f944a1f91244542e9c431145a44210a9cf
  | 8, 3 => 0x794784407922f37978dc2667781bbe8877d546257761408c77545ac1771805597715c2df7706904b76f5200b75ae762f753f1f66751a8a69744b2fc673d65445739aba4d733d97b772b08f1671d18b37712eded371246430709f29e0709007b3705be07b700d6a296fefbffa6fba63286e9f6f316e3f7d4d6e1c139a6ddf9bf86ddf391b6d7021b16ccba2d86c7230226c53776b6ba5f3e66ba28d866b6945db6b35032c6acc2b266aad1ab569a020e9694327da68cac95768afc7f866c3c21666a00faf6633c4bb65a3f96a639ff5ea63203f7e6256236e623d59bb61c4ca0961aab76f6176ff9361437d3a612176f460de9ed75fe8db155fcb7c025f9c88fb
  | 8, 4 => 0x924c0e4492251e76913ca0a890f9253c90f3b9b09016997d8f0d1f5a8ebfc4d98e8a72468cf9d90f8cf5db518bf9ac1f8b46ae338b313f378a59084f8a2e6d018a2c30a9892a4b0588d05816887fc317887f6e968836d176873e4523873abcfc873a781287229b2986b3f4e8869920c38679d8ee863e8dca862c0e78855fe17684c7ef0684a4eb0984554d61843c13038418d0d18379858d82bdd06b82912c5380f8674380761e008028538a7edfe1557e64327c7e439ce07e29b6107dbe67387d4fed507c6652a27c5b23ec7be224367baf2bcd7b71e4607b6994847b4f81ea7b34b1e67b338a227adff66a7a7d51517a4a86af79fe75a079fcbc3979e8677d
  | 8, 5 => 0xb7f3667ab78bf1b0b6e81122b6b9fdb8b63c66bbb56f8e82b4c678f3b38388a0b36f1e86b3294770b2eae545b1aaea36af93f7f8af890e33ae5f719fae42d19aae168aa7ac857047aba938e9aba72f48ab5143c1aaab0016a9167427a8fc6209a7b45779a6b6a45ca69ea38aa6132c8fa4dddfcfa4a1cf37a3bc95ada3a5a005a2dc573ea22ad984a1893cd7a1227608a0cdf1f5a0580e3aa01ea3699fdffdca9f9d36f59f0c4dd99ee876949d5b548d9d4346a79cf57c319c702a6a9b2579739a1ae87b99f3538199e605dd9909164598ede3119749932f971d1063971b78fa96bfd52d95a94f0e93ef512a9315886a92e0a5cc92b76c1d9292db56928887e5
  | 8, 6 => 0xd5aec1f7d56e1b5dd553ab03d49761c3d48b0d4ad4555e61d4289873d3e96be5d3dcceafd3c2bc15d303e22ad27afe95d2353266d22a196ad170931fd157a9bfd134612bd08ef8b3d051f780d00db63ccf7e006aceb0de56ce21b05ace077de0cc498e70cb9ed109cb510693caa8a944ca78034cca6f605dca30b375ca247a61c954b4f9c8feaf3ec8056c20c749d4ecc712a95cc5c05a0ac50d2899c4c3a943c4852277c404d970c397ce49c25b793ec24a4dcbc1c7c6d9c1b2fdc6c0b1d38bc01f313fbf604b5fbe9151c1bdbf2075bdadf2e6bcfa3e40bceb6dddbc61b383bbfe3380bba2bd47bac266c8ba7e2584b9b6b765b98e4a38b8a6039ab816bc4a
  | 8, 7 => 0xf4e5aef1f4d26aa8f4abbd70f47a2888f2d80fa1f2becd6af2a17b2cf28e22a6f2355aabf1551f9cf14b696af09436cef06af465ef463ff4ef20aaeeee936416ee573222ee4e9137ed74c877ed4cb68ced11c5d7ec628b55eb9a0147eb96dffceb6e52dfea5ac554e9b0e5b2e96c5f67e7a23e5ee7923154e7474b58e60659a2e5439b84e4ee52bee3db6be9e28d7487e2699555e1a07cc2e11b01c6dff6d8e6dfb16006dfae7212df7e4a35df632782df333469df3041e7deea97d0ded08536dd2676c2dba22175db9cc1d4db22e5a3db1011a3d980a4dad92f797bd8bf007fd86244efd7e537bfd7db7475d76b586dd7575791d744e4e4d64c5e49d6416443
  | 8, 8 => 0xff958801ff8781e4ff11ddb5fea82cddfe1aa226fdae81a5fd6c77f0fcfd74c7fc9a46a4fc5a1117fc566e63fc53be82fbd7cab9fbb7c077fb820572fb688e2afaea3f8cfa7de376fa3b72c5f9eda84ff98187cef891dd94f88aecd1f7c4f1aef7705476f6968bb6f5d284e5f50052a3
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2c2f82f95b777c4cfb398956eb34acaf8abfe9dd5aa83b7faaa179779a4f402a5904481bd85e9baae7be7163e4d8b8bdc4328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe429b90324279c9ff625b09a1419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffccffcc0000000000000000ffffffffff00ff00ffffffffff00ff00fffffffff0f0f0f0fffffffff0f0f0f0ffff0000ffff0000ffff0000ffff0000fffafffafffafffafffafffafffafffaffffffffffffffff0000000000000000cccccccccccccccc0000000000000000
  | 0, 1 => 0xffff0000f0f00000ffff0000f0f00000ccccccccccccccccccccccccccccccccffffffffff00ff00ffff0000ff000000ffffffff00000000ffffffff00000000ffff0000ff000000ffff0000ff000000ffaaffaaffaaffaaffaaffaaffaaffaaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 0, 2 => 0xffaaffaaffaaffaaffaa0000ffaa0000f0f0f0f0f0f0f0f0f0f00000f0f00000cc33cc33cc33cc33cc33cc33cc33cc33ffccffccffccffccff00ff00ff00ff0000000000ffffffff00000000ffffffffffffffffffffffffff00ff0000000000ff00ff00ff00ff00ff00ff00ff00ff00fafafafac8c8c8c8fafafafac8c8c8c8
  | 0, 3 => 0xff00ff0000ff00ffff00ff0000ff00ffffffffffffccffccffffffffff00ff00ffffffff00000000ffff000000000000fafafafafafafafafafafafafafafafac8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c800ff00ff00ff00ff00ff00ff00ff00ffffffffff00000000ffffff0000000000ff00ff00ff00ff00ff000000ff000000
  | 0, 4 => 0xfafafafafafafafafafa0000fafa00000000000000000000ffffffffffffffffc8c8c8c8c8c8c8c8fafafafafafafafaffff0000ffcc0000ffff0000ffcc000033333333333333333333333333333333ffaaffaaffaaffaaffaaaaaaffaaaaaa00000000ffffffff0000ffffffffffffffffffffccccccccffffffffcccccccc
  | 0, 5 => 0xffffccccffffccccffff0000ffff0000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffffffffff00ff00f0f0f0f0f000f000ffffffffccccccccffffccccccccccccfffafffaffc8ffc8fffafffaffc8ffc8ffccffccffccffcc0000000000000000ffffffffccccccccffffffff00000000ffffffffffffffffffff0000ffff0000
  | 0, 6 => 0xfffa0000fffa0000fffa0000fffa00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffccffccffccffccffccffccffccffccffccffccffccffccf0c0f0c0f0c0f0c0cccccccccccccccc0000ffff0000fffffff0fff0fff0fff0fff0fff0fff0fff000550055005500550055005500550055ffff0000ffff00000000ffff0000ffff
  | 0, 7 => 0xff00ff0000000000ff00ffffffffffffffffffff00ff00ff00ff00ffffccccccccccccffff000000000000ff000000ff000000ff000000ff000000ffffffffcccccccc0000000000000000fffffffffffffffff0f0f0f0f0f0f0f00000ffff0000ffff0000ffff0000ffffff00ff0000000000ff00ff0000000000
  | 0, 8 => 0xffff00000000ffffffff00000000ffff0000ffff0f0fffff0000ffff0f0ffffffffffffff0f0f0f0ffff0000f0f00000ffffffffffccffccff00ff00ff00ff0005050505050505050505050505050505ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ff00ff00ff00ff00ff00ff00ff000000cccc3333cccc3333cccc3333cccc3333
  | 0, 9 => 0xfffafffafffafffa000000000000000000ff00ff00ff00ff00ffffff00ffffffff00ff00ff00ff0000ff00ff00ff00ffffffffffffffffffffff0000f0f00000ffffffffccccccccffff0000cccc0000ffffffffffccffccffff0000ffcc0000cccccccccccccccccccc0000cccc0000ffccffccffccffccffccffccff00ff00
  | 0, 10 => 0xffffffffffccffccffffffffffccffccfffafffaccc8ccc8fffafffaccc8ccc8ffccffccffccffccffccccccffccccccffffffff0000000000000000ffffffffffffccccffccccccffff0000ff000000cccccccc33333333cccccccc33333333ffccffccffccffccffcc0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000
  | 0, 11 => 0xffffffffffffffff0000ffff0000ffffcccccccccccccccccccccccc0000000000330033003300330033003300330033ffccffccccccccccff00ff0000000000003300330033003300ff00ff00ff00ffffff0000ffff0000ffff0000f0f00000fffafffafffafffafffa0000fffa0000ff0000ffff0000ffff0000ffff0000ff
  | 0, 12 => 0xccccccccccccccccccccffffccccffff00000000000000000000ffff0000ffffaaaaaaaabbbbbbbbaaaaaaaabbbbbbbb00000000333333330000000033333333ffaaffaaaaaaaaaaffaaffaaaaaaaaaa3333333333333333000000000000000000000000ffffffff00000000ffff0000ffffffffffccccccffffffffffcccccc
  | 0, 13 => 0xccccccccccccccccccccccccffffffffaaaaaaaaffaaffaaaaaaaaaaffaaffaaccccccccccccccccffffffffffffffffff00ff00ff00ff000000000000000000ccccffccccccffccccccffccccccffccfffffffffafafafafafafafafafafafaffffffff00000000ffffffff0000ffffffccffccffccffccffc0ffc0ffc0ffc0
  | 0, 14 => 0xcccccccc000000000000000000cc00cc00cc00cc0000000000000000f0f0fff0f0f0fff0f0f0fff0f0f0fff0ffffffff0000ff00ffffffff0000ff00ffaaaaaaffaaaaaaffaaaaaaffaaaaaaf0f0fffff0f0fffff0f0fffff0f0fffffffffffffffffffffafafafafafafafa00000000cccccccc00000000cccccccc
  | 0, 15 => 0xffff0000ffff0000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccffffccccffccccccffffccccffccccccaaaaffaaaaaaffaaaaaaffaaaaaaffaa3333333333333333ffffffffffffffffffff000000000000ffff000000000000ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8
  | 1, 0 => 0xffff0000ffff000000000000000000000000ffff00ffffff0000ffff00ffffffffff0000ffff00ffffff0000ffff00ff00cc00cc00cc00cc00cc00cc00cc00cceeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffff00cc00ccffffffff00cc00ccffffffffffffffffffffffff00000000ffffffff000000000000000000000000
  | 1, 1 => 0x500050005000500050005000500050000ffff0000ff000000ffff0000ff00ffccffccffccffccffccff00ffccff00ffffffffccccccccffffffffcccc0000ffff00ffffff00ffffff0000ffff0000cc00cc00cc00cc00cc00cc00cc00cc00ffffffffffccffccffccffccffccffccff33ff33ff33ff33ff33ff33ff33ff33
  | 1, 2 => 0xcccccccccccccccccc00cc00cc00cc0033333333333333333030303030303030ffffffffffff0000ffff0000ffff0000ffccffccccccccccffccffcccccccccc0f0f0f0f0f0f0f0f0f0f00000f0f0000f0f0f0f0f0f0f0f0f0f0f000f0f0f000cccccccc00000000cccccccc00000000ffccffccffccffcccccccccccccccccc
  | 1, 3 => 0xccccccccccccccccffffccccffffccccffffffffffaaffaaffaaffaaffaaffaaffffffffff00ff00ff00ff00ff00ff00ccccccccccccccccc0c0c0c0c0c0c0c0000000000000000000ff00ff00ff00ffffffffffffccffccffffffffccccccccffffffffff00ff00ffffffff00000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 1, 4 => 0x333333333333333333330000333300000033333300333333003333330033333300003333000033330000ffff0000ffffffffffffffccffccffffffff0000000000000000003300330000000000330033ffffff00ffffff00ffffff00ffffff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffffffffff33333333ffffffff33333333
  | 1, 5 => 0xff00ff00cc00cc00ff00ff00cc00ccff33ff33ff33ff33ff00ff00ff00ff00ffff0000ffff0f0fffff0000ffff0f0f000000000f0f0f0f0f0f0f0f0f0f0f0fccccffffccccffff0000ffff0000ffffffaaffaacc88cc88ffaaffaacc88cc880f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cffccccccffccccccff000000ff000000
  | 1, 6 => 0xcccc0000cccc0000cccc0000cccc000000003333000033330000333300003333000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffff0000fff00000ffff0000fff00000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffcccccccccccccccccccccccc
  | 1, 7 => 0xffccffccffccffccffccffcc00000000ff00ff00ff33ff33ff00ff00ff33ff33ffffffccffccffccffffffccffccffccffffffffffffccccffffffffffffccccffff0000cccc0000ffff0000cccc0000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffccccccccccccffffcccccccccccc0000000000ff00ff00ff00ff00ff00ff
  | 1, 8 => 0xffffffffffffffffffffffffffff0000ffffccccffffccccffffccccffffccccffcc0000ffcc0000ffcc0000ffcc0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000fffff0f000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffff0000ffff0000ffff0000ffffffff0000fafa0000ffff0000fafa0000
  | 1, 9 => 0xffffffffffffffffffccffccffccffccffffffff33333333ffffffff00000000000000000000000000000000fffffffff0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00
  | 1, 10 => 0xffccffcc00000000ffccffcc000000000000ffff0000f0f00000ffff0000f0f00033003333333333003300333333333300003333333333330000333333333333ffaaffaaeeaaeeaaffaaffaaeeaaeeaaccccccccccccccccffffffffccccccccffffffffffff0000ffffffffffff0000ffffffffccccccccffffffffc0c0c0c0
  | 1, 11 => 0xffffffffffffffffffff0000ff000000ffffffffffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffffffffff00ff00ff00ffffff00ff00ff00ffccccccffccccccffccccccffccccccff00ff00ff00ff00ff00f000ff00f000ffffff00ffffff00ffff0000ffff000033333333333333333300330033003300
  | 1, 12 => 0xff00ffffff00ff00ff00ffffff00ff0000000000ff00ff0000000000ff00ff00ffffffffc8c8c8c8ffffffffc8c8c8c8fffff0f0fffff0f0f0f0f0f0f0f0f0f000000000ffccffcc00000000ffccffccfffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffccccccccffffffffcc00cc00ffffffff00000000ffffcccc00000000
  | 1, 13 => 0xffffffffffffffffffffffffcccccccccccccccccccccccccc88cc88cc88cc88ffffffccffffffccffffffccffffffccff00ffffff00ffff0000ffff0000ffff00ff00ff00ff00ff00ff000000ff0000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffff0000fcfc0000ffff0000fcfc0000ffff0000ffaa0000ffff0000ffaa0000
  | 1, 14 => 0xff00ff00000000ffffffff000000003333333300000000ffffffffccccccccccccccccffccffccffccffcc000000ff000000ff000000ff000000ffaaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0ccffccffccccccccccffccffccccccccf0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 1, 15 => 0xffffffffccccccccf0f0f0f0c0c0c0c0ffff0000ffffffffffff0000ffff0000000000ff000000ff0000ffff0000ffffcccccccccccccccc0000cccc0000ccccffffffff00330033ffffffff00330033cccccccccccccccccfcfcfcfcfcfcfcf000000000f0f0f0f000000000f0f0f0faaaaaaaaaaaaaaaaffaaffaaffaaffaa
  | 2, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffff00ffffff0033333333333333333333333300000000ff00ff00cc00cc00ff00ff00cc00cc0000000000000000000f0f0f0f0f0f0f0fffffffffff000000ffffffffff000000ffffffffffffccccffff0000ffff0000ff00ff00ffccffccff00ff00ffccffcc
  | 2, 1 => 0xffff000000000000ffffffffffffccccccccff00ff00cc00cc00bbaabbaabbaabbaabbaabbaabbaabbaafffffffffffffffffffffffff0f0f0f0ffccffccff00ff00ffccffccff00ff00ff00ff00ff00ff00ff00cc00ff00cc00ffff0000ffff0000f0f00000f0f00000ffffffccffffffccffff0000ffff0000
  | 2, 2 => 0xfffffffffcfcfcfcfffffffffcfcfcfcfffff0f0fffff0f0fffff0f0fffff0f0fffcfffcfffcfffcfffcfffcfffcfffcf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ccccffffccccccccccccffffcccccccc0000ffff0000ffff0000000000000000aaaabbbbaaaabbbbaaaabbbbaaaabbbbccccccccffccffccccccccccffccffcc
  | 2, 3 => 0xfffffffffff0fff0fffffffffff0fff033330000333300003333000033330000ffffff00ffff0000ffffff00ffff000000000000ffff000000000000ffff000000000f0f00000f0f00000f0f00000f0ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffff0000ffffffff000000000000000000000000ffffffff00000000
  | 2, 4 => 0xffffffff0000000000000000ffffff00ffffff00ff00ff00ff00ff0000ff00ff0000000000ff00ff00000000ffffffffffffffffff000000ff000000ffffffffffffffffffffffffff00ff00ffffffffffffffffffffccccffffccccffffffffffffffffffff000000000000ffff0000ffff0000ff000000ff000000
  | 2, 5 => 0xffffffffcc00cc00ffffffffcc00cc00fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffffffff0f0fffff0f0ffffffaaffffffaaffffffaaffffffaaffff0000ffff0000ffff00000000000033333333000000003333333300000000fffffcfcfffffcfcfffffcfcfffffcfc00ff000000ff000000ff000000ff0000
  | 2, 6 => 0xfffffffffafafafafffffffffafafafaffffccccffff0000ffffccccffff0000fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00ffffffffffffff00ffffffffffffff0000ff00ff00ff00ff0000000000000000ffeeffeeffeeffeeffeeffeeffeeffee0000000000000000ff00ff00ff00ff00
  | 2, 7 => 0x33003300330033003300330033003300fffffffffffff0f0fffffffffffff0f0ffffffffcccc0000ffffffffcccc0000fffffffffffffffffff0fff0fff0fff0fffffafafffffafafffffafafffffafaffffffffffaaffaaffffffffffaaffaaffffffffffffffffffaaffaaffaaffaaffffcc00ffffcc00ffffcc00ffffcc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x34100e038054000d090241c075000301e110800540005078081c015060341409008018000c05828120650001406080381940a040180802006
  | 6, 0, 0 => 0x7444180483802c000603c04110700580018048380e2100b000401d0c0240e0160000c3e090701c02c000282c100e038058001e0600c140900b0141803050240206700074301c0483802c000603c221c0d8058000c018240e1a0330003218048380e016000302e110b03802c000600c1215038058000c018282209033000060a0a02426016
  | 6, 0, 1 => 0x3006100486802c001307430090701d8000c088241c0718300018030505012016000305e0a0a02402c000600c222e0381981803088705a0e00b800581d0c0240e01600030062b0882402c040600c221c008a9c520c14028220900b8001818138241c0160009818030889412c00060902209038198001d0c0240e2300b0003a0a0c0241c016
  | 6, 0, 2 => 0x742c0e0386802c000600c22071b0198000f088701c1300b0003a110b01c460160007414110b03802c00130300611080258000c078d4221c00b00022160701c42016000803a110b01c02c000603c221c00801800050600c140903300018030887068016000302209038cc02c050200c640700801c000c01850123100b01418030102402007
  | 6, 0, 3 => 0x74300e038d802c000604412400380580003040380e3f00b0001803050f8122a6060f4223c0481c02e001307422160701d8000c14044383a0030000a030401c4601602830060a0480476e29060bc141104805c002c0e8442c0700b0a418030887074017000302209038e40cc050200c221c00801c000d1c0241c0700b00018370882436016
  | 6, 0, 4 => 0x7430092481c02c000600c900a0480580047088241c0700b0003a17088241c01600030221c0711802c050200c140900801c00260280c100e03b01418280502402007000308a110e03802c000600c14440480580005078c81c0700b000180f0883886016000306e110490802c0001844120709819800041480c221c00b0003a41048380e016
  | 6, 0, 5 => 0xc22100484c02c000e8241c07270058000c018241c0726b000180301050120160003050110802402c0006130221c070058000c0584412070330000a04018081c0160003096180481c02c0013030060a0a0258000c25044120700b0000a0f088701c016000302210048e402c050600c1409008a9c001d1a860120700b0003a180481c02006
  | 6, 0, 6 => 0x145012048380ec00100301e110e0058000c06828120e00b0003a180b0380e016000746a110b01c02c00028201c071c8058180d088240e010038003a110b01c020060007422162481c02c00018441252038058000507828120e00b014182f050240200700074a2110481c02c000e844a00e0380581837088241c0127b814180b0502402007
  | 6, 0, 7 => 0x7422270483802c002b8140608038058000c01958220900b000180a0a02472016000301e1c0706802c00028a0100e038058080c0180822010038003a550c0240e0160001406080380400c0001844120e039518000c07844382300b000184b088580e01600030060a0a0d802c000614c22090380580005018e01207033000080c0184420016
  | 6, 0, 8 => 0x280cb809038058080c0184438011db8004c0c07844380e600030500a0a02402c0c018f4141104805c000c01844203a00b000180305024b60160003006110e0240cc0006168221c07005800051480c140900b000180b1a828120160015c180b0502402c041480c223a03805c000c2c844120e00b0001858048380e016
  | 7, 0, 0 => 0x30061104994c80170003006630882446017000300611038d802627000a022090701cc201702030063e088701c018001801803088240e01700030061c1d0383401700044120e0397c2601702030060a0882402008000801811038d872017000981803040441c0770003006092f01c34017000a03a090701c3401700030220903974720170003050550c0240e017000981803088241c437
  | 7, 0, 1 => 0x302207118d872017000301a11048380e017000302209038e4026270000c2209071b826017000301411070d872017001b44c0c018440e367000b0501d088240e017000003a110b0380e016000307c090701c726c70003022093581c72017000300611350241c017001a40611048380e017000300668088240e0170003022093381ccc017000305011138241c0170003016110701c6c017
  | 7, 0, 2 => 0x10180308870360170000c12070d04ce0017000305073088241c017001b44c0c088240e3970003022750701c720170600c041104838024f8000301c071b06872017001d022090701c720170003006730882402007000309811048380e01700080180308824620170003006110e1c81c01700030061138824360170003006110e024023b70000c14110484ce0017000300611049bc0e017
  | 7, 0, 3 => 0x3022093f01cfa01700030f80b088240e017000801803088240e067000302209071ec72017001e806110481c2601700030221c048e40200700014f23c048380e0170003006110488c620170003022160701c720170003006140881c6c01700030067808870120170000c22090384c0277700030060903868027670003006110481cc8017000141803048386201700030060a0a02402007
  | 7, 0, 4 => 0x8018030882506017002081803088240e017000801824088240e01700030060a08824023b7000305011048380e5f70003028110481c72017000306a110e0247201700098180308870740e70000ce61104838260170008018280881c6c017000a41803088240e01700098501d088241c0770020406110e0241c807000a4182f088240e0170003050110481cba01700098187f1a84412077
  | 7, 0, 5 => 0x443809070e4260170003050110388c6c017000101803010441c01700030500a088386c017000000a03040380e0160003022090701d0c0170003016110481c02007000300651088240e01700098180331844120e700030060903868023b700030060a088d80200700098fe11048380e13700030f803088240e01700010180f088701c017000310a11048380e01700030220903a1072017
  | 7, 0, 6 => 0x9818110701c6c39700030500e038d834017000301411048e402007000145203088240e017000306a094501c72017000301635088240e017000300689088240e0170003006880481cba0170003006071b0680200702830063c0481c02008000800611038d8260170015c180b088240e0170283006320481c020080003050110e0241c8770000c220903974260170003022090701cbe667
  | 7, 0, 7 => 0x15c1803088240e0170000c1411070d82601700030fe110e0241c0170003022094801c72017000300611048391e017000801828088240e8770003012070d0e4020070003022090701d1c017000306a0a08824720170000c7c090701c266c7000802209038e42601700030508d088240e01700204060a088241c8070009806110481c26707002301828088240e0170003116090701c34017
  | 7, 0, 8 => 0xc1c071b068260170003006110481cb60170003006110701d26017000306a0903868720170000c3a110e0241c017000305011490380e0170009818030481c34847000801803088b80e0170003050110e024020070020406090701c34807000305e35088240e0170002c22090701c260170000c2207118d8260170000c22090384c026270008022094881c720170003050110e02492017
  | 7, 0, 9 => 0x30060a088252e017000bc22090701c260170003022160701ccc0170003006110481d2c017000312a110e0241c01700080187f088240e0170009818034a04412077000305014088240e01700030500a088241c877000441207118e4260170003050350887012017000282209070e426017001b44c03088240e1370003022090701ccc017000981803088241c3170003006110e0e836017
  | 7, 0, 10 => 0x3006094b81c340170003006110481d460170000c221c0484c020070003050090701c34877000241c070d0e4260170000c22160701c2601700031443c0481c020070003050180e0241c01700030501104839420170028018110481c7201700098189f018441207700030069e4e8241c0170003022094e01c720170003006090701d366c7002693203088240e0170003022980701c72017
  | 7, 0, 11 => 0x1b41803088701201700030500a088240200700030220907284cc0170003006110481d4c0170000c28110481c260170000c6a110e02426017000305055088240e0170009818030881c6c00700030500a088249201700030fe0a088241c01700080180f088240e0170003022090701cbe0170003022090701d4a017002901803088240e017000a0221c04838260170000018030505012016
  | 7, 0, 12 => 0x3050350504412017000300602088e81c0170008050110481c260170009818031a8440e367000300611540240e0170003050092481c340170000c220903a10260170003006110499c0e01700030fe090701c340170003050110481d4e0170000c3a110481c460170000c3a0a088241c0170283006110e02402008000981828088380e3670008018280c0240e0170001470090701c72017
  | 7, 0, 13 => 0x30500a0c0241c0170001018110e038720170008018030e024340170000c22090701cc2017000801803550441201700030060a08824e0017000301e110481c46017000301e0a088241c0170000c3a090701c34017000312a0a088241c0170028878090701c260170003006110e024022a70009818110481c720070003006110701d520170003050220c0241c0170003050090386802007
  | 7, 0, 14 => 0x300609038695e0170003006ae088240e01700030060903868e00170009806110701c6c13700030069d0e0241c017000315a11048380e0170003006110701d58017000301e090701c3401714830060a08824020080000c14110484c02007000312a090701c34017000981835088240e3970000c6a094501c260170003050350481c340170003050180481c4601700030220903aac02007
  | 7, 0, 15 => 0x9822090701c7213700030061c0488c34017000316411048380e017000300611352c41c0170003006110e02560017000a0120e038682601702830060a0882402008001b4180305044120170003010110701c720170000c22094801c260170003050114c0380e0170000c12070d04c020070000c6a0a08824260170003022090710c72017000a022090388c26017000a014110483826017
  | 7, 1, 0 => 0x8018030884012017002041803088240e3b700030b411048380e0170003006090701d70017000781803088240e0170003110110481c720170001406380481c020070003022095b81d6c01700030060a08824022a7000313e7f088240e017001b418030481c340170003022090701d6a0170000c6a0903868260170283006110481c02068002d022090701d6601700014400c0182812017
  | 7, 1, 1 => 0x3006110481cba0170003022b10701c720170003006110e024c8017000305011090241c07700031720308870120170028006110481c2601700030060a4e8241c017061e4223c0481c0200800014180305024460170015c0a031c0240e01700030060903868022a70000c22094e01c260170000c22980701c260170008018030502434017000145038048380e01700030060a0a0241c017
  | 7, 1, 2 => 0x203006110481c023b800098180f088241c077002f018bb088240e017000742218048380e0170009818281a8441207700030061104838ca01700030060a0488c34017000a03a110701c6c01700098400c018443809700030060a0882560017000101828088701c01700080180308ae80e01700030060a08824840170026422090701c72017000101803088700200700098061d088241c077
  | 7, 1, 3 => 0x9818030887012237000985011048380e13700030221c1d038720170003006350882486017000305008088380e0170003022092f01c72017000317a03088240e017000301611048380e0170009806110481c2600700030501104838860170003006080881c020070009818280c0241c0770003006095801c3401700030060a048387e017000a4180308870120170001018031a84438017
  | 7, 1, 4 => 0xc22090710c260170003172030481c34017000801803088258401702830063e0e0241c01800030c61104838720170003022090701d8201700030068d088240e0170009818030e0241c1a700030060a08824c8017002301803088240e017000980635088240e1370003180110e0241c01700031720305044120170003006bf088240e0170001006110e038260170003006be088240e017
  | 7, 1, 5 => 0x3192090701d900170004412071c84ce0017000980a0c01828120e70015c1803088701201700098400c018240e1a70031c3a11048380e017000318cc5088240e0170003006090731034017000a418030504412017000a03a11048380e8770030c5011048380e017000300437088241c01700030060903868c801700098400c0182822097000300635050f8120170000c22071b04ce0017
  | 7, 1, 6 => 0x30221c04838cc017003381803088240e01700030061104839420170020818030481c34017000a03a11049240e017000300611070d8620170000c22090701d9a807000981803050441223700080180308b300e0170000d10110481c26017000319611048380e017000300614088240e017000a418030481c3401700030061104b280e017000305e14088240e01700030063508ac40e017
  | 7, 1, 7 => 0x305022088241c01700099a40c01844120770003050110e0e81c01700030060a0882492017000300611038d8023b7000302209070c47201700030060f088701c01700344f2110e0241c017000801828088580e0170003006110e0e8020070009818030481c461a7000981803050241c1a7000a03a110481c020070003012070d21072017003401803088240e0170003006cf088240e2a7
  | 7, 1, 8 => 0x15c18030504412017000a03a18048380e0170003006092481c3401700030221c04838be017000318c0a088256e0170003006110481d4e0170003006630882402007000801803698441201700030061c0486c340170008018110481ccc0170003006112e0240e0170008018030c0240e0170003006350887074017000305e0a0882402007000a03a35088240e0170003128110481c72017
  | 7, 1, 9 => 0x3050da048380e0170036422090701c260170000c22092f01c26017000981803088240e64700080180301044120170003006110481db00170009818b901844120770015c06d7088240e0170003050110b01c460170003022090701dac017000305e0903868020070003006110481daa01700030500a088581c017000302209038e4023b7000305063088241c0170003006110481da8017
  | 7, 1, 10 => 0x141803010241c0170020406110701c6c8070008018110481cbe01700031be11048380e0170003022090388ccc01700030141104838cc0170003006180481c4601700030060a08825bc0070003050dd048380e0170003050160701c3401700031b803050241c0170000c221c1d038260170003022071b0e4020070015c18030481c340170009818036d84412077000318c095b81c34017
  | 7, 1, 11 => 0x305828088240e0170283006110e0e81c01800030504b088240e0170003022094183872017000300602088244601700030120e03868cc0170003006096f01c3400700098520c018441207700344f2110481c4601700344f20a088241c017000306a11038d872017003841803088240e017000150203050241c017000a022090384ce0017003805011048380e0170003022090701d56017
  | 7, 1, 12 => 0x3050110701c6c877000441c071b0e4260170000c22090384dc6017000141803088240e06700031c403088701c017000300611048c4020070003022090388cbe01700030141104838be017000140803190380e0170003050090386908017000101803088388601700344f2090701c340170020422090701c728070028006110481cc8017000141638048380e01700031ba090701ccc017
  | 7, 1, 13 => 0x3050112481c6c01700031d00a088241c01700030fe110701c6c01700000180f088701c0160003022094b81c720170000c12070d2102601700031ce090701c720170000c14090704dcc0170600c2209168380e01800098180308870121b700394180308870120170203006110481c022a800030120e03868be017000305094088240e0170003006110e3901c0170003050110483862017
  | 7, 1, 14 => 0x3006110e024ba017000801803398441201700030069e088241c0170283006140481c020080003006320a0240e017000300635088240e0670000c3a110701c6c017000305011750380e017000981828088581c0770015c1803088240e06700098ae0c0184412077000305011038d80200700098187f08870120e70000c2209070c42601700031d211048380e0170280cf2110481c02008
  | 7, 1, 15 => 0x3050180701c6c017000141803398241c01700098400c3f844120770007422090701c72017000303a18048380e017000140679050241c017001e8180305044120170003022090701dd8017000304835088240e0170000c22090384c023b7000981811048380e6670009818030c0241c077000312a110701c6c0170015c1824088240e0170003050090701dd60170003050350881c6c017
  | 7, 2, 0 => 0x30060a08825dc017000140803088701c0170003006094501cba0170003016110e0241c0170283006110481c023b8000302209038e4e0017000a0220e038d8260170003006110e02402627002040635088240e807001e818030481c3401700031dac5088240e017000300673088244601700098180301044120e70008018110e024720170000c22071b04c0200700099a279088241c077
  | 7, 2, 1 => 0x801803050446c01700030221c0488c7201700030060a08824ba0170008018031f0240e6c7001b44c0c01844380970003006111d03886017000305011780380e0170000c220941838260170004412071c84c02007003bc1803088240e3b7001b418030881c6c01700098187f05044120e7000981811048380e5f7000305041048380e0170000c6a11038d82601700080180308824ca017
  | 7, 2, 2 => 0x80180a08824720170003006097881c34017000305018048380e877000141803050386c01700030063d088240e017000801803038d8340170015c1803088b80e0170003022f00701ccc01700030060903868ba0170003038090706872017001b418110481c72017000305035088240e877000300611038d8022a7000d42209038e42601700080180b088240e01700098187f048380e1a7
  | 7, 2, 3 => 0x30061408870120170000c3a110481c020070003016110481c4601700030160a088241c01700080182f088240e01700030060a0888c6c017000305017088241c01700030060a088240262700030063e088240e2a7000302209073cc72017000300611048d00e017000302209038e4022a70000c3a11049240e0170003022f20701c7201700030069d0701c6c01700030f218048380e017
  | 7, 2, 4 => 0x3016090701c34017000a03a110b0380e017000300607118d834017000313a090701c7201700030060208824360170003006115801c6c01700030060903868026270003006110481dec01700014180a04838720170000c22094b81c260170008018090386872017000801803088580e0170009818037a8441207700030fe35088240e0170003078090701de8017000a022090701c26877
  | 7, 2, 5 => 0xa022092481c260170007422090701ccc017000301e35088240e017000312a35088240e017001fc22090701c26017000001803088240e0660000c3a18048380e0170003050180481c02007000305e0a088241c0170000c22090701dee017000305018049240e0170003014110488c720170008018280887012017001b44c0c0182822097000301e110481c020070000c3a35088240e017
  | 7, 2, 6 => 0x3050110e024460170001418030a0240e017003ec1803088240e017000305e090701c340170003050350c0240e01700030061104be80e017000a022090384c0200700074223c048380e0170003006110e039f201700030120711868720170009818037c044120e70003022095801c72017000301409070687201700098180339844120e700098189f3f84412077001b44c0c018240e1a7
  | 7, 2, 7 => 0x3022ba0701c720170003c22090701c26017003f822090701c2601700030221c390387201700030060a0a0441201700030061c0486802007000a06a110481c260170003006110481dc6017000300644088240e017000300611038d8c80170008006110e024260170003006dd048380e0170003022090701dfa017000302209038e5f80170003172030881c6c0170008018a21e0240e017
  | 7, 2, 8 => 0xa418030881c6c017000302209038e4c80170003006894e8240e0170281006110481c0200800080182805044120170003006140481c3401700030064b088240e0170003172110481c72017000a030090701c260170203006111d01c0200800098400c018440e367000981803088240e5d70009818110e0241c3970283050110481c0200800030501c0483834017000300611073106c017
  | 7, 2, 9 => 0x981803050441c367000801901088240e017001b406110481c260170000e00110481c26017000141828050241c01700030061104bfc0e01700098400c088240e3970008018280481c340171483006111d0240e018000141803050240200700030220907310720170000c221c0488c260170203006320881c0200800031b6110481c7201700031443c0481c460170203050111d0380e018
  | 7, 2, 10 => 0x9818030701c6c1a70000c22090384c022a700030060a04868020070600d3a110e0241c01800080060a0882426017000313e03088240e0170003006354e8240e017000140803050241c01700030500a08824460170001418031a8281201700098180b088241c077000a418110481c720170000c380907068260170009818030881c46367000300648088240e0170015c0a0c0182812017
  | 7, 2, 11 => 0x283006110481c022a80009818090701c34397000981803088581c0770003006110e0e9380170008006094881c3401700014060a048382601700080060903868260170009818110481c463970003050090388c3401700030507f088241c07700098180a088241c397001a45011048380e01700030500a048383401700080180308a600e017000302209073087201700080060a0882522017
  | 7, 2, 12 => 0x30060208824840170000c1409070682601700280180305044120170003006090701dd601700030060a088253801700098182808870120e70003022092481c72017000304811048380e0170003050111d0240e007000003a18048380e0160015c18030881c6c017001a422090701ccc01700030221c0486c72017000303a110b0380e01700098180308870120070000c14110488c26017
  | 7, 2, 13 => 0x306e110e0241c0170003006110e03a060170028018030481c34017000140612048380e0170015c18110481c7201700030220e038d8cc0170003006094e01c340170003050db088240e01700408f211048380e0170003050110481cc80170009818030a04412077000318cbb088240e0170600cf20a08824020080009818031a84438097000317228088240e0170000c12071186826017
  | 7, 2, 14 => 0x3006110481e0a0170003022096f01c720070003030090701c7201702830060a0483802008000a41828088240e0170009806110e0241c1370001406380481c4601700010400c01844380170000c22ba0701c260170009818a21e0241c0770003050090701c9c017000300635088258801700344f2110701c6c0170015c1803820240e0170008018e9088240e01700098400c1404412077
  | 7, 2, 15 => 0x3050110b0380e87700098182805044120e70000c22094881cc801700030041104838720170000db6110481c26017000801803088248601700030220e038d8be017000321035088240e0170000c22090384cc801700098180305044120070003006110483a0e017000105203088240e017000300611780380e0170003022090397df8017000305011280380e017000320c18048380e017
  | 7, 3, 0 => 0x3006110e2c41c0170003022090701ccc877000308a11048380e017000981828048380e1a70000c70090701c7e01700030070b050241c017000a406110481c2601700030510a048380e017000645011048380e0170009818030481c340070003006110e4241c0170009818031a828220970001018030887046017000984003088240e137000305051088240e01700030f2110b0380e017
  | 7, 3, 1 => 0x180308840120160015c1828088240e0170000c3a110b0380e01700098180308a601c0770003050110b01c020070003006090710c340170003022090701c8c0170009806110481c4613700098060a088241c1370003050110b1240e0170000c220907308260170003006080881c460170009818031a8240e1a7000306e0a088241c0170003050110e024360170001018030e03834017
  | 7, 3, 2 => 0x283016110481c020080000c22092481c26017004301803088701c01700030220903998020070003006110481d5e0170003006180481c020070000c221c0486c260170003050110701d26017000305035088580e017000a03a110e0241c017000813203088240e01700030060a44044120170003022092481ccc017002681803088240e0170009806090701c34137000300618049240e017
  | 7, 3, 3 => 0x1e818110481c720170008018d9088240e017000a022160701c2601700080501d088240e017000305002088241c0170015c06110481c260170283006110e024360180031822095b81c26017000980a031c0241c07700030060a08ac41c017000306a110481ccc01700030060208824020070003050180b0380e01700344f2110481c020070003006880481c34017000bc22090384c02007
  | 7, 3, 4 => 0x141e11048380e01700030e6110483872017000300611870240e01700031b83c048380e01700098187f088380e367000a022090701c4201700030061104c344601700014180b050241c0170003006b10701c34017028305e110481c020080003022090397c0200700030220903a9402007000300700088240e01700080180308870740170003030090701ccc01700344f235088240e017
  | 7, 3, 5 => 0x28a406110481c02008000a03a110481c4601700030060a08824bc0170003022090701cbf127000a03a0a088241c0170000c221c0484ce00170003006110483a220170000c22098801c26017000301e32088380e017001e422090701e1e017000306a110481cbe01700098080c01844380e7000300611038d8ba01700044120e03998260170000c22096f01c260070000c30090701c26017
  | 7, 3, 6 => 0x3006118a0380e0170003006110e0e8460170003022098981c720170000c041104838260170003050110499c0e017
  | 8, 0, 0 => 0x305e03088240e01004000ae0c018d4220903806000000600c12071186802e0000030061104ac00e017000305035088241c0700c000000c01828120e0d005c00200600c221c04838030000600c6a110481c0200800030067908870120e00c0000a03088241c0709806000000600c14110488c02e000600c22090701d6c0180000018034e8241c0700b8000611048391407098060000c14044120e0386803000000141803050241c017
  | 8, 0, 1 => 0x31da03088241c0700c0141803088241c0700802400000600c22090399002e00064585011048380e018000300611048380e6600c000000c5c80c220903805c00031a844120e0384c030000645806110481c02008000004c0c018443809073800000c01845740e03805c000c01c5422090701c03000060a006110b0380e0180000c22090701c26010040001811048380e39598060000c6300c22095b81c0300001844120e0386826018
  | 8, 0, 2 => 0x300611048380e5f00c000400c018241c070d006000001483006110481c02e000600cf2090701c3401800030063e08870120e00c00000261003006110481dc00200600c22090388c030000600c22090701df201800080180305044120e00c0004c810600c22090701e000d1019e422090701c030000003006110483988017000322c031a844120700c00018033c844120711806000000600db6110481c02e000600cf20a088241c018
  | 8, 0, 3 => 0x1418031f0241c0700c002040c01844120e03806000001303006090701c34e000600c120e0388c340180003006110e0241c0143c0022e200600c2209038060000c6300c221c048380300010030063e088240e018000004c0c01844120711b80000260600c141104839c000c018c8223a0701c030000600c14110483846018000001803088241cc200b800180385844120e038060011601844120e0384c0300006044e4090701c72018
  | 8, 0, 4 => 0x3441811048380e3900c00018b901844120e038060000c64844120e038e4030000003050110b0380e01700030063e048380e1a00c00000570600c220903805c00000631822095b81c02e001003006110481c0287800098191801844120e03c000400c6300c22090380600000060bc22090380400e000600c7c110481c4601800030060a1f044120e00c001a20c018441c071b006000000600c22092481c02e000003006110e02436017
  | 8, 0, 5 => 0xa41803088241c0700c0000a0c05844120e0380600026100300611048380f0000600c14110483802878000001811048380e6600b800000c0184412de03801c000c0184474094e01c03000000300618048380e017000318c03088240e2300c00018c601828220907006000260600cf211048380f0000600db611048380e018000801803088240e011dc0001803088241c07320060000c01808221c04838030008c8300611048380e018
  | 8, 0, 6 => 0x10400c01844120700c0000611048380e138e0060000c0184438090704c030000600c040a088241c018000981803088380e3600c0001803088241c078d8060000c01844120e03c0c030000003022090701cbe0170003006110e0241c3900c00018118d0241c071c806000260600cfe11048380f0000600c6a110481cba0180003006090701c340143c000000c01808220907005c000c6300c120e038680300000344f211048380e017
  | 8, 0, 7 => 0x3006356b844120700c001a20c018d42209038060000c0184413090701c030000203006110481c46018000300611900241c0700c0001803088241c0766806000040600c141104838030008f8300611048380e0180003006110481c471e00c001a20c14044120e038060000c0182c22090701c0300013030063e088241c078000981811048380e3900c001a20c01844120700802000200600c2209038e403000064740611048380e018
  | 8, 0, 8 => 0x3440611048380e1300c0001803048380e1a1c806000003d03006110481c02e000600c22090388c2601800030060a088241c1300c0001803088241c078780600026063180611048380f000060bc0611048380e018000300614088240e01004000080c018241c070d0060000c0184562090701c03000778801803088240e0180003006110481c463900c000180305044120e1c8060000c01c8422090701c030002b8300611048380e018
  | 8, 0, 9 => 0xc231a048380e1300c000400c1400c2209038060000c018f822094b81c0300006044127e0701c72018000300611090241c0700c0000026061fc22090701dc010c0600c22090701c03000918300611048380e018000300609072440e1a00c00018031a846340903806000000600ce6110483802e00060a006110e0241c0180003006090701c341300c000192214044120e038060000c1404634090701c030000600c14110483922018
  | 8, 0, 10 => 0x305003088240e2300c00000200604412071c805c00200600c64110481c03000060a0060a088241c018002041811048380e3900c0001811048396e071c806000200600c223a0481c030000600d7611048380e0180009818031a844120700c000180308c90120e038060000c0184470090388c030000008018030881c6c0170003144031e0241c0700c000000c0184412072e805c0000060443809070e402e004083006110701c6c018
  | 8, 0, 11 => 0x141803190241c0700c000180393044120e038060000c0184474090388c03000130300611048380e39800030060a088e8120e00c0001828018241c070d0060002601844120e0384c030000600c120e0386a4a01800000180b088241c0700b800000c018440e231b005c00000600c220903804c4e0000030060a088386c01700098080c01844120e03c000180308870120e00a02000200600c223c0481c0300000030063e048380e6c7
  | 8, 0, 12 => 0x300611048380ef400c0000611048380e1300c9e00000060241c070d0e402e00000305e11048380e01702030063e088241c0700c80018031d0241c070d0060000c0184478090388c030000003022090388c72017000300632088240e2300c000000c05044120e1c805c00260600c22090701c27000001b44c0c0184412077002f01803088241c0700c000000c018380e360d005c000c01b3c6a110481c0300002830063c048380e018
  | 8, 0, 13 => 0x2641803088241c0700c0001803048380e1a00a020000c01844120e03974030000600c22090701e38018002041803088240e0100400018a2018443809070060000c01844e4090701c030000600cf2110701c6c0180000018030a044120700b800000c018d4221c04805c000c9480c22090701c0300006044120e038e59001800030060a088241c014040001803088241c079400600000060a0221c0483802e000003006110e02402007
  | 8, 0, 14 => 0x801811048380e3900c000400c01844120732006000200628806110481c030000000c221c048382601700030072b088241c0700c0001879088241c071c8060000c01844120711ca80300000031443c048380e0170020418031a844120700c00018030887012de070060000c018d422095b81c03000000801828088240e017000981803088e0120e03c001020c14044120e03806000000600c220903a1002e001003006110701c6c018
  | 8, 0, 15 => 0x18030481c3401003800000c018d4141104805c00001000c22090384c02e001303006111d0241c07800014180308870120e00c0010203088241c070980600000060a022090388c02e0010030061104b780e0180003050110c0241c0700c000000c14028220907005c0003088241cb70384c03000000981803088380e36700030501d088241c0700c000000c01828220900801c00000600c6a094501c02e00130305003088241c078
  | 8, 1, 0 => 0x18031a8240e1a00b800080c07844120e03806000200600c22094501c030001303006111e0241c078000325a28088241c0700c000180364844120e03806000001303022090701c72e00130300632088241c0780003022090701c463900c000000c140241c070d005c000c9600c1411048380300000080061104a440e017000314403088240e2300c000000c01844129003805c000c5100c141104838030001003006110481c026c8
  | 8, 1, 1 => 0x300679088240e0100400018030a044120e0380600000018241c070d04c02e000600c6a110e0241c01800001400c01844120700b800183e088241c071c806000000600c22094e01c02e000600c12de0701c340180003022090701c727d00c0000003088240e2309805c00000182822090704c02e00028801803088240e01800030060a08825bc0e00c000180308cb8120e038060000c5100c120e03868030000600c7c110701c6c018
  | 8, 1, 2 => 0x30073105044120e00c000400c14044120e038060000c019e46a110481c03000130300611980241c0780031c1828088241c0700c0025e0c01844120e03806000200600c220903804010000600c220e038d80287800030069d088241c0700c0001803089c43809070060000c141e422090701c03000064880611048380e018000141803088240e2300c00018c6018441c071b006000050600c141104838030001003006110481c34018
  | 8, 1, 3 => 0x800611048380e1300c0001803048380e1a00cca0000c6c80c22090701c03000000981828088241c077000a0061d088241c0700c0001803088241c071f806000001303006110481c00e00061e4223c048380e01800030060a088241c010040001803088240e230d0060000c088241c071c8050f0000631822090701c720180008018031a844120700c0000005018e0120e03805c00050600c120e03868030002b8801803088240e018
  | 8, 1, 4 => 0x4c03088241c0709b800180367844120e0380600003088241c071184c03000060a07c11048380e018000001803040441c0700b800000c01844120e21805c000c018f822090380401000998300611048380e018000300635048380e1a00c000400c8b00c22090380600026062880611048380f0000009818031a84412077000300635088240e2300c0001803048380e1a008020000c018d414110483803000000101803088701c017
  | 8, 1, 5 => 0x326a03088241c0700c000063e088241c07098060000c630a022090701c030000645806090701c34018000300734088241c0700c0001803088380e360980600026028300611048380f0000203022090701c72018000318c03088240e01004000000c01a20220903805c00200600d76110481c030000600c220e038d872018000322c03088240e2300c0001916018282209070060000c088241c071c806250000600c6a3e088240e018
  | 8, 1, 6 => 0x501d088241c0700b8004c0c018d422090701e0000c01844120e03a6c0300001844120e0384c02878000326c03088241c0700c0018c03088241c0709806000b406044120e038e4030005e0801803088240e018000302209072440e3900c000009901844120e03805c00260600c22090701c3500006044120e038e42601800000180308ac41c0700b80018031a844120700a1e0000c01844127e0701c03000063180635088240e018
  | 8, 1, 7 => 0x325a03088241c0700c000080c018d422090380600026064580611048380f0000600c2209038e402008000150203088241c0700c000080c14044120e03806000000600cc6110483802e000203006110481c02008000302238048380e3900c00018dc01844120e038060000c1400c220e038d8030050600c22090701c0287900000180308870740e00b80018031ab14220903806000000636422090701c02e00000300611049780e017
  | 8, 1, 8 => 0x306411048380e3900c00018031a8441291038060000401844120e0384c030000600c6a110481c26018000327003088241c0700c001a20c018443809070060000c088e8120e038e4030000600c120e0386a500180000006110481c267000b8001828088241c07098060000c018d42209038e40300000030220e038d8720170003006110481c2601004000190614044120e038060000c14044120e038e4030009b83006110e0241c018
  | 8, 1, 9 => 0x4e8180305044120e00c0001828088e0120e038060000c088241c071c8050100006044120e0397c720180003006111c0240e01004000000c01a50220903805c000c01ce414110483803000638300611048380e018000001803088241c3100b801a2200600c22090380600003088241c0709b9803000060a00611048380e8780003006110701c6c014040000611048380e3909806000000600c12070d21002e000604478090701c72018
  | 8, 1, 10 => 0x312a03088241c0700c0001803088e81207008020000c1400c6a110481c030000003050110701c6c017003441803048380e1a00c0000a033c844120e03806000000600c22071b00400e001003006118d0240e018000305003088240e01004001a20c01844120711806000d10600c141104838030000600e7811048380e018000001803088240e011db8001828018441249038060000c9d80c221c04838030000600cfe11048380e018
  | 8, 1, 11 => 0x305032088241c0700c0000611048380e13380060000c01828231a04838030000600c6a111d0240e018000305011048380e6600c0001803088f01207008020000c1400c30090701c0300000030061104a0c1c0170000018110481c72010038001803190441207008020000c5100c220e038d803000060a0223a048380e0180003007151a844120700c000000c018d422071b005c000c0183c22090701c030001303006110e0241c018
  | 8, 1, 12 => 0x3022096f0380e3900c00018031a8441207008aa00003088e8120e0384c030000600c120e0386908018004f41803088241c0700c00018038d0241c070d00600000018441c071b04c02e000628822090701c7201800098400c01844120700c000000c1a84412071c805c000c7680c6a110481c030000600c22de0701c6c018000a00611048380e1300c0022e0c01844120e03806000004080c22090701d00e00060a0223c048380e018
  | 8, 1, 13 => 0x99a20c01844120e03c0000a0c088241c071c806000260600c120e0386803000100300611820240e018000302209072280e3900c0141803088e8120e03806400000600c22094b81c02e0006044120e038e4026c8000300635088240e014040004c0c0182822090700600000060a022090701d0ee000184478090701c26018000141803088380e3600c00018034a044120e0380600000088241c071c84c02e00018c822090701c26018
  | 8, 1, 14 => 0x1895088241c0700b80018a214044120e0380600000060a06a110481c02e0006044120e038e40200800000400c01844380900b80018a2018441207008020000c018d4220e038d8030004083006110e0241c0180003022090701c343900c00000030e844120e03805c000c01b1422090701c030000003050110481c02007000300611720241c0700c000000c14044124903805c0000061fc22090701c02e00063880611048380e018
  | 8, 1, 15 => 0x204180308824bc0700c00018031a84412de03806000000600c221c0488c02e00000a022090701c26017004f81803088241c0700c000520c01844120700802000204083006110481c030000000c22090384c02007000801803088256e0700c0001835088241c071c80600000060a030090701c02e000600c22090701e3c0180003144031a844120700c0004c0c0184634090701e000000600c2209039c002e00000301e11048380e017
  | 8, 2, 0 => 0xc22096f0380e1300c0001916088241c071c806000570283006110481c030000008018030504412017002d01803088241c0700c0000a0c14044120e03806000810600c22090388c0300040830060a088241c01800030060a088241cb700c0000a0c01844120700802000000600c38090706802e00001b41803088240e017002880611048380e1300c00000031a844120709805c000c8300c22090701c030000600c22090388e7e018
  | 8, 2, 1 => 0x400c018240e1a00b800080c018c8220e038060000c0184412070d0040100001844120e0384c026c8002041803048380e1a00c0001803048396e070d006000050200c22090701c03000778300611048380e0180001418031a844120700c000000c018441207008a9c000c6300c22980701c030000203006111d0380e018
  | 9, 0, 0 => 0x600c2209072280e0180600c22090701c026c80000c22090701c260170600c22096f0380e018062880611048380e018000300635088240e017000305011048380e0170003006110481c020070600c22090701c028080600c223c048380e0180003022090701c720170600c6411048380e0180600c223a048380e0180003006110701c6c017060a00611048380e0180600c2238048380e018
  | 9, 0, 1 => 0x600cf211048380e0180003006090701c340170003006110481c4601700030060a088241c017000801803088240e017408300611048380e0180600c2209072dc0e0180003006110e0241c017130300611048380e0180600c231a048380e018688300611048380e018064580611048380e0180600c6a11048380e0180600c22090701c020080600c22090701c34018028300611048380e018
  | 9, 0, 2 => 0x600c2209072440e0180600c22090701c260180600c22090701c72018020300611048380e0180600c22090701c02878063180611048380e0180600c7c11048380e018000981803088241c0770600c22090701c46018100300611048380e018
  | 10, 0, 0 => 0x300611048380e017
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe039c070033333336e38e33e65503c00780000000000000000000000000003ffffffffffff0007ff8fc01f803fffffffff000ffc7f86fffe0003fc0000000ffffff8000fc39f87003ffffff6fffffffffffffffffc000000000000000000003c007800000000000000000000
  | 0, 1 => 0xfc000003fc0000000000ffc000003c00783c3c3c3c38fc0fc3786700000003fc0000000fff000000000000003fffffffff000000000000000003fc0000000fff0000000e039c07003ffff336fffe33fffdfc01f80003fc03fc0000ffc7f86fc01f80003fffffc0000ffc7f86
  | 0, 2 => 0xe039c070000000000fffe338000fc01f800000000000000ffc0000fc3ff87c3fc3c03c7fc003cf86003c0078003fffc000fff0007ff8fffffffc000000000fffffffffffffffffc03fffc00000000000000000000003fffc000fff0007ff80000000003ff33ff6e00fc37847
  | 0, 3 => 0xfffffffc03fffc000000fff800703c00783ffffffffffff0007ff800000003fc00000000000000000fc39f87003ff33ff6e38fffffd70000000003c303c30e00fc37847fffffffffc0003fff000fff800700000003fffffc000000000000000000000000000000fff0000000
  | 0, 4 => 0xfc39f870000000000e38fff800000000003fffffffffffffffffff0000000003ff33ff6e38fffffd703c00003fc0000000ffffc30000fc3ff87c3c3c3c3c703f03c8798e039c070033333336fffe33e655fffffffc03fffffffffffffffff03c00783ffffffffffc0fc37867
  | 0, 5 => 0xfffe0783fc0000000ffffff80000000000003fc03fc0000fc07f860000000003fc03fc00000007f8003c00783ffc3c3c38fc0fc378670000000003ffffff6ffffc37fff03c00780000000000000000000003c00783fffffffff0000000000fffffffffc0000000ffffff8000
  | 0, 6 => 0xfc380000000000000ffffff800003fe07fffc03fc03ffff003807903c00783c3ffffc38ffffc37fff03c0078003fc03c00000fc07f8603c0078003fffffff0000007ffffc01f80003fffffc0fffffc7ffe1fc63f8ffc0000cc90001cc0002fffe000003fffffff0000007fff
  | 0, 7 => 0xfffffffc000000000000fff8007fffffffc03fffc000fff0007ff803c00783fc0000000000000000000000000000000000fff000000003c007800000000000000000000fffffffc03fc03fc0000ffc7f860001fffc03fffffff0000007fff0000000003fffc0000000000000
  | 0, 8 => 0x1fffffc00000000000007fff03fffffc03ffffffffff003fffffc01f803fc0000000000ffc000003c0078003fffc000fff0007ff803c6078ffc00cc0091c700000280000000003c3c3c30fc0fc378670000000003fffc000fff000000003c1f87fc03c3c3c7fc0fc30798
  | 0, 9 => 0xfc39f8700000000000000000000fffffffffffffffff000fffffff00000003fc0003fff000fff8007fffffffffc0000000000ffc000003c00783fc0000000fc0fc3000003c00783fc0000000ffffc3000003c00783c00000000fc0fc3000003c00783c3ffffc38fff0007ff8
  | 0, 10 => 0x3c00783fffffffffffffc37fff0000000003ffffff6fc0fc3786703c00783c3c3c3c38ffffc3786700000000000000000ffffffffff03c00783fc0000000fff0000000fc3ff87fc3c3c3c3803f03c879803c00783c00000000ffffc30000fc01f80003fc03fc0000ffc0000
  | 0, 11 => 0xfffffffc03fffffff0000007fff03c00783c3c3c3c380000000000fc3ff87c3c00003c700003c800003c0078003fffc0000000000000fc3ff87ffc0003fff000fff8007fffe0003fc0000000000ffc0000fc39f870000000000ffffff80000001fffc000003ffffff0000007
  | 0, 12 => 0x3c00783c3ffffffffc0fc37fff0000000003fffffff0000007ffffc3ff87c033333336e3fe3fe7ddfc3ff87c00000000003f03c8798e039c07003ffff336e38e33e655fc3ff87c0000000000000000000fffffffc000000000ffffff800003c00783fffffffffffffc37867
  | 0, 13 => 0x3c00783c3c3c3c38ffffffffffe039c070033333336fffe33fffd03c00783fffffffffffffffffff00000000000000000000000000003c00783c3ffffc38fc0fc37ffffc39f87003ff33ff6e38fffffd700000003fffffffff0000007fff03c0078003ffffc00ffffc07ffe
  | 0, 14 => 0x3c00780000000000000000000003c007800000000000000000000fc01f80003fffffc0000ffc7ffe00000003fffffffff0000007ff8e039c070033333336fffe33e655fc01fffc03fffffff000ffc7ffffffffffc03ff33ff6e38fffffd703c00780000000000fc0fc37867
  | 0, 15 => 0x3fc0000000ffffff800003c1ffffc3ffffffffc0fc37fff0000078003c3c3c38000000786703c00783ffc3c3c38ffffc37867e039c07003ffff336e38e33fffdfc3ff87ffffffffffffffffffff00000003fc000000000000000000000000003ffffc30ffffc37fff
  | 1, 0 => 0xfffe00000000000000000000000fffffffc03fffffff000ffffffffffffffffc0000000ffffff800703c00783c00003c38000fc30007e039c07003f3f3336ff8e33fe7503c00783fffffffff000fc30007fffffffffffffffff0000000000000000000000000000000000000
  | 1, 1 => 0x3c6078ffc000000900000000000000000003fffffff0000007ff803c00783c3fffc000ffffc37ff803c00783ffffffffffc0fc30000fffffffffc0000000ffffff80000000000003c3c0000fc0000786003c00783c3ffffc38ffffc37ffffc3ff87c3ffffc3c7fff03cfff8
  | 1, 2 => 0x3c0078003c3c0000fc00007860fc3ff87c003c003c000003c0780fffe0003fc0000000ffffff800003c00783c3ffffc38fc0fc3786703fe07fffc0000000fff0038000fc01f80003fc00000000ffc7f8000000003c3c3c3c38000000000003c00783c3c3c3c38fc0fc37867
  | 1, 3 => 0x3c00783ffc3c3c38fffffff867e039c07003ffff336fffe33fffd0000000003fffc000fff0007ff803c0078003c003c00000fc0780600000003fc0003fff000fff800703c00783ffffffffffc0fc3786700000003fffffffff0000000000fc00000003c003c00000ffc7806
  | 1, 4 => 0xfc3ff87c3c000000003f03c8000fc3ff87c3c3c3c3c700003c87980001f87c03fffffff0000007fff03c00783fffffffff0000000000fc3ff87c00000000000003c8000fffe0003fffffc000fffffffff8e039c07003fffffffe38e33fffffc3ff87ffffffffff03f03c8798
  | 1, 5 => 0x3c00783fc0003fff000fc30007fc3ff87c03fffc000fff0007ff8fffe07fffc0000000ffffff807903fe07fffc03fc03ffff003807903c1fffc03fffffff0000007fff0000000003ffff336fc0e03786503fe0783fc03c0038fff003806103c00780000000000fff0000000
  | 1, 6 => 0x3c00003c00000000fc0fc300000001f87c003c3c3c700000007980001fffc03fffffff0000007fff0001fffffffffffff0000007fff0000000003fffffff0000000000fc000003fc0000000fffffc0000fc01f80003fc03fc0000ffc7f8603c00783c3c3c3c38fc0fc37867
  | 1, 7 => 0x3c00783c3ffffc380000000000fc3ff87c03fffc000fff03cfff803c00783ffffffc38ffffc37ffffffe0783ffffffffffffffff86703c00003fc0000000fc0fc30000fc01f80003fc03fc0000ffc7f8603c00783ffc3c3c38fc0fc37867fffffffffc0003fff000fff8007
  | 1, 8 => 0xfffffffffffffffffffffff8000fffe0783ffc3c3c38fffffff86703c00003c00000000ffffc30000e039c070033333336e38e33e65500000003fffc03fc00000000000e039c070033333336e38e33e6550001fffc03fffffff0000007ffffc380003fc0000000e38fff8000
  | 1, 9 => 0xffffffffc3ffffc38ffffc37ffffc3ff87ffffffffff000000000000000000000000000fffffffffffc00000003fc03fc0000ffc7806fffe0003fc0000000fff000000003c00783ffc3c3ffffc0ffff8670001fffc03ffffffffff0007fff0000000003fffc0000000007ff8
  | 1, 10 => 0x3c3ffffc3800000000000001f80003fffffff0000007f86fc3ff87c3c00003c703f03c8798fc3ff87c003c3c3c703f03c8798e039c07003ffff336ff8e33fe7503c00783ffffffffffc0fc37867fffe0003fffffffffffffff800003c00783fffffffff000fc07806
  | 1, 11 => 0xfffffffffc0000000fff0000000ffffffffc3c3c3c38fc0fc378670000000003ffffffffff0007fff00000003fffffc000fff0007ff803c00783c3c3c3c38ffffc378670000000003fc00000fff0007f80fffe0003fc0000000ffffff8000fc3ff87c003c3c00003f0000798
  | 1, 12 => 0x3ffffffffff0007ff800000000000000000fff0007ff800000003fffffffffe00fc37847fffff80003fc03fc0000ffc7f8603c00780000000000ffffc37ffffc01f803fffc03fc0000ffc7f8603c00783ffffffffffc0000786000000003ffc3c3c380000000000
  | 1, 13 => 0xffffffffffffffffffc0fc3786703c0078003c3c3030fc0e037865fffe0783ffffffc38ffffffffff0001fffc03fffffff0000007ffffffffffffc0000000000fff8000fc01f80003c003c00000ffc7806ffc00003fc0000000fc0fff0000e0380003fc0000000fffe338000
  | 1, 14 => 0xfffffffc000000000fffffffffffc3ff87c000000000ffffffffff03c00783c3ffffc38ffffc37fff0001fffc000003fff0000000007e039c07003fffffffe38e33e655fc01f80003fffffff000ffc7f8603c00783ffc3c3ffffc0fc37867fc01f80003fffffff000ffc7fff
  | 1, 15 => 0x3c0078003fc03fc0000fc07806fffffffffc0000000ffffff80000001fffc03fffffff0000007fff03c0078003c3c3c380000007867fc3ff87ffffffffff00003c800003c00783ffc3ffc3fffffc3f87f03fe07fc000000000fff0038079e039c07003ffff336fffe33fffd
  | 2, 0 => 0xe039c070033333336fffffffffffffffffffffffc000fffffffff8fc3ff87c3c3c3c3c700000000000000000003fffc000fc0000786000000003fc03fc03ffff003807900000003ffffffffffff0000000fffe0783fc0000000ffffff800003c0078003fffc000ffffc37fff
  | 2, 1 => 0x1fffc0000000000000007fff03c0078003fffc000fc00007860e039c070033f3f336e3fe33e7ddfffffffffffffffff000ffc7f8600000003c3ffffc38fff0007ff80000000003c3c0000fff0007860fffe0000000000000000ffc0000fffe0783fc0000000ffffff8000
  | 2, 2 => 0xffc1ff83ffffffffffc0fff7fe7fffff803fffc03fc0ffffffff86ffc1ff83c3ffffff8ffffff7ffffc01f87c03fc3ffc7000ffc7f9e03c00783c3ffffffffc0fc378670001fffc0000000000000000000e039f87c033f3f3f7e38e33e7dd03c00783c3c3c3c38ffffc37fff
  | 2, 3 => 0xfc01f803ffffffffffffffc7ffefc3e00003c000000003f03c8000fffe0003fffffc000ffffff8000fffe0000000000000ffffff8000000007fc0003fc03f0000000079ffc1ff83c3ffc3ff8fc0fff7fe7fffe0003fffffffff000000000000000003fffffffff0000000000
  | 2, 4 => 0xfffffffc0000000000000000000fffe000003fffc000fff0007ff800000003fc0003fff0000000000fffffffc000000000fff0000000ffffffffffffffffffff0007ff8ffffffffffc3c3c38fffffff867fffffffffc00000000000000000fffe0000000000000fff0000000
  | 2, 5 => 0x3ffffffffffc00007860ffffffffc3ffc3ff8fc0fff7fe7fffffffffffc03fc0ffffffff86ffffc073ffffff336fffffffffdfffe0003fc00000000000000000000000003c3c3c3c70000000000ffffff83ffffc3ff8ffffffffe7fffe0003fc0000000000fff8000
  | 2, 6 => 0xfc39f873fffffffffe38fffffd7fffe0003ffc3c3c38ffffff8000fffff803fffffffc0fffffffffe03c00003c3fffc000ffffc37ff8fffe0003ffffffffffffffffff8fffffffc0000000000000000000e3f9c7f3c3fffff3efffff3ffff0000000003fffc000fff0007ff8
  | 2, 7 => 0x3c3c00003f0000798fffff803fffffffffffffffff8603c00003ffffffffffc0fc30000fffffffc03fffffc0fffffc7ffefffff873ffff33ff6ffffffffd7e039c073ffffffffffffe33fffdfffffffc03ffff336fffe33fffdfffe0003ffc3c0000fffffff860
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe079c0f0473333336e38e33e655fffffffe22aaaaaad924902557fdb37b66fffffffffffff6fdfff8fea5fd4bfffffffff6dbffdff86fffe0003fd5555552ffffffaa80fdfbfbf5dfffffff6fffffffffffffffffe22aaaaaad924902557f27c84f920282828289009025067
  | 0, 1 => 0xfea40003fd55555526dbffdaa8027c84f93c3c3c3c38fc0fc37867db37b66fffffffffffff6fdfff89225244bfffffffff4924a98000db360003fd5555552fff6fdaa80e97bd2f557ffff336fffe77fffdfc81f9008bfc03fc0249ffc7f86fc81f9019bfffffc06dbffc7f86
  | 0, 2 => 0xe97bd2f557ffff336fffe77fffdfc81f9008bfc03fc0249ffc7f86912522492fc3c03c7fc0268f8606fdadfb713fffe828fffb567fff6ddadbb4000000000b6db567fffffffffff33fffeaaddb6902557f4912922513fffc000fff2547ff8b4e969d0cfff33ff6e50febf847
  | 0, 3 => 0x24c8499113fffc0004929020007fffffffffffffffffffffffffff9225244bfffffffff4924a98000fcf9f9f0cfff33ff6e79fffffd724c84990c3c303c30e40fc37847b6ed6ddaec0003fff000dab80079225244bfffffffff4924a980004912922513fffc000fff2547ff8
  | 0, 4 => 0xfcf9f9f0cfff33ff6e79fffffd700000001dd55555526db6fdaa8024c84990cfd713d72e59ffffac7fffe0003fd5555552ffffffaa80d837b06c3c3c3c3c703f03c8798e97bd2f557ffff336fffe77fffd6ddadbb4000000000b6db567fffb7ed6fdbffffffffffd2febf867
  | 0, 5 => 0xfffe4f93ffd7d7d7afffffffae7fc81f9008bfc03fc0249ffc7f86db37b66eabfeabfedb6d6fc7ff8b7ed6fdbffffffffffd2febf867fdfbfbf5dfffffff6ffffffffff6fdadfb602aaaa828924902557fb7ed6fdbfffffffffd92dabd067fffffffffffffffffffffffffff
  | 0, 6 => 0xfdfa0001dd5555552ffffffaa80037e06ff7403fc03fdb600380796fdadfb7d3ffffc38ffffd77fff6fdadfb683feabc28b6dfd67fff27c84f920282828289009025067fd93fb259bfffffc0fffffc7ffe16842d0aa80000cc90001880002fffe00022000000009249020000
  | 0, 7 => 0x24c849900000000000009020007ffffffff33fffeaadfffb567fffb7ec4f93ffd7d7d7ad92dabd06749120001115554000fff2542a80b7ed6fda22aaaaaad9009025067fffffffeabfeabfedb6dffe7fff0001fffc02aaaaaad000000557f0000000113fffc0004920000000
  | 0, 8 => 0x9224dbb7fd55555524924a9d57f015bfffc02aaaaaad924002557ffea5fd4bfffffffff6dbffdff86ffffffff33fffeaadfffb567fff0306060f3000cc009186000002825c84b91c3c3c3c30fc0fc378674912922513fffc000fff2547ff827c9b06fc16969695fc0fc32d18
  | 0, 9 => 0xfdfbfbf402aaaaaa4924902557fb6ed6ddaec0003fff000dab800749129224ceaaa95529244a9d578fffffffffffffffffffffffffffb7ed6fdbffffffffffd2febf867fffffffffffffffffffffffffff27c84f93c3c3c3c38fc0fc378676fdadfb7d3ffffc38ffffd77fff
  | 0, 10 => 0xfffffffffffffffffffffffffffb5e96bd1dfffffff6fd2febf8676fdadfb7d3ffffc38ffffd77fff9225244a22aaaaaad2492542a80fffe4f93ffd7d7d7afffffffae74a129427c3c3c3c384ad49507986fdadfb7d3ffffc38ffffd77ffffc81f9008bfc03fc0249ffc7f86
  | 0, 11 => 0xfffffffe22aaaaaad924902557f27c84f93c3c3c3c38d80d835067902520482c00003c7000028800027c84f9313fffe828d92902506790252048ec00017d70004a98000fffe0003fd5555552ffffffaa80fdfbfbf5dfffffff6ffffffffff49136dd9115556aadfff2542a87
  | 0, 12 => 0x27c84f93c3c3c3c38fc0fc37867000000000000000000000000000e87bd0f4473333336e3de37e7dd4812902400000000002d0140798e079c0f157ffff336ebae33e655d837b06c20282828502400005186ddadbb4000000000b6db567fffffff6fdbffffffffffffffffae7
  | 0, 13 => 0x27c84f93c3c3c3c38fc9fd77ae7e97bd2f4473333336f7de77fffd27c84f93dfd7d7d7afdbffffae74912922402aaa8000924000557827c8dfb7c3ebebc38fc0fc37d7ffefdfdfaefffbbfffe79fffffd79225244bfffffffff4924a980006fdadfb793ffffc28ffffd67fff
  | 0, 14 => 0x25c84b90000000000900902506726c84d920000028280009020007fc81fb248bfeabfc0249ffc7ffe9225b66ffffffffff4924a9d578e97bc0f1577777336fffe77eed5fc81fffc8bfeabfed249ffc7ffffffffffeefffbbffff7dfffffff25c84b90000000000b40b427867
  | 0, 15 => 0x1dd55555526db6fdaa8027c9ffffc3ebebebdfc0fc37d7f00004f900282828280000005067fffe4f93ffd7d7d7afffffffae7e079d2f447bbbb336e38e33f77dd837b06dfd7d7d7d76ff6fdaf9892240003fd55555524924a980006ddadbb5d3ffffc30ffffd77fff
  | 1, 0 => 0xfffe0002200000000924902000024c9fffc02aaaaaad000902557ffffe4993fd5555552ffffffaa8726c84d92c00003c38000d830007e179c2f147f3f3336ff8e73fe75b6ed6ddbfffffffff492dab8007fffffffffffffffffdb6dabd57f9225244a22aaaaaad0000000000
  | 1, 1 => 0x204040a20000000900000000000001b66c02aaaaaad00000055786fdadfb7d3ffffc38ffffd77fffb7ed6fdbffffffffffd2febf867ffff6ddbfd5557fffffffffaa870100020103c3c0000fc02407860fffffffff3ffffebdffffd77fffd937b26d3ffffc3c7fff27cfff8
  | 1, 2 => 0x27c84f9303c3c2828fc0b427867d837b06c283c283c502d03c0798ffff244bfffffffffffffffaa8027c84f93d3ffffc38fd2fc37867037e06ff7403fc03fdb60038079fc81f9008bfc03fc0249ffc7f8602000403c3c3c3c3848048100006fdadfb7c3ebebc38fe4fc37d7f
  | 1, 3 => 0x27c84f93dfd7d7d7afdbffffae7fb7ff6ff77ffffbbffffe77fffddb37b66f33fffeaadfff2547ff827c84f9283c283c28b40fc2786700000000cc00015520004a98000fffffffffffffffffff6febfd7fdb37b66ffffffffffdb64a9d578fc8049008bd403d40249ffc7a86
  | 1, 4 => 0xd837b06c3c3c3c3c703f03c87989025b06c2c28283c700002885180001b06c0028282850000000518fffffffffffffffffdb6dabd57f000000000000000000000000000fffe9227fffffd552fffffffff8e079c0f0473333336e38e33e655da37b46ffffffffff4bf4bd8798
  | 1, 5 => 0xb6ed6ddaec0003fff000dab8007d937b26d33fffc285fff2547ff8fffe02b7fd5555552ffffffaaf9015a02b5540154012db6003807927c9fffe02aaaaaad900902557fa16942d157ffff336fd2e63f865037e06937403d403adb600380616fda4f9313d7d6828fffb567ae7
  | 1, 6 => 0x27c80003c14141410fc0fc328000001b06c00282828500000005180000dbb4000000000000000557f9225fffffffffffff4924a9d57f0001244802aaaaaad0000000000ffb60003fd5555552fffffdaa80fea5fd4aabfeabfed249ffc7f86b7ed6fdbe3ebebebdfc0fc37867
  | 1, 7 => 0x6fdadfb7d3ffffc38db6d83557f4912922513fffc000fff2547ff8fffedfb7ffffffd7affffffffffffff6fdbffffffffffffffffae7b7ec0003fd5555552fd2feba800fd93fb248bfeabfc0b6dffc7ffeb7ec4f93ffd7d7d7afd2febf86724c84990cc0001552000dab8007
  | 1, 8 => 0xffffffffffffffffffffffffffffffe4f93ffd7d7d7afffffffae76fda0003d15555410ffffd72a80f27de4fa67bbbbbbfe38e33e6559225244bfffffffff4924a98000e97bd2f447bbbb336f3ce33f77d9225fffe22aaaaaad000000557ffefc0003fd5555552efbfffaa80
  | 1, 9 => 0xfffffffff3ffffebdffffd77fffda37b46ffffffffff4b64a98518000000000000000002492542a80fc8169008bfc03fc0249ffc7a86fffe0003fd5555552ffffffaa8027c84f93cfc3c3d7afc0febf8674913fffd13fffeaadfff2547fff0000922402aaa80000000005578
  | 1, 10 => 0x2000403d3ffffc3849248100000001fd4802aaaaaad0000005506d837b06c2c00003c702d03c87984813b06c00282828502d0140798e179c2f157ffff336ffae73fe7527c84f93dfd7d7d7afd2febf867ffff244bfffffffffffffffaa80b7ed6fdbffffffffffd2febf867
  | 1, 11 => 0xfffffffffffffffffffffffffffffffffffe3ebebebdfe4fc37d7f4912922513fffc000fff2547ff8db369227fffffd552fff6fdfff86fda4f93d3d7d7c38ffffd77ae74912922513fffc000fff2547ff8fffe9227fffffd552fffffffff8d837b06c303c3c28503f0140798
  | 1, 12 => 0x4913b66d13fffeaadfff2547ff849129224000000000b6d2547ff8b6ed6ddbfffffffffed2febf847fffff902abfc03fc0b6dffe7f866ddadbb4000000000b6db567ffffea5f903fffd57fd26dbffdff86b7ed6fdbffffffffffd2febf8679225244bfffffffff4924a98000
  | 1, 13 => 0xfffffffffffffffffff6febfd7f27c84f9343c3c3838fc0f437867fffedfb7ffffffd7affffffffff4913fffc02aaaaaad924000557fb6ed6ddaec0003fff000dab8007fc81f9008bfc03fc0249ffc7f86ffec0003fd5555552fdbfffaa80fb7e0003fd5555552fffeffaa80
  | 1, 14 => 0x24c84990000000000249b562a874812902400000000026d2542f9827c84f93d3d7d7c38fdbfd77ae700016dd8000002aad0000000007e079e4f847bbbbbbfe38e33e655fc81fd488bfeabfed249ffc7f86b7ed6fdbefc3c3ffffc0febf867fc81f9008bfc03fc0249ffc7f86
  | 1, 15 => 0xb7ed6fdaabfeabfedb40fea7867fffedbb7fd5555552ffffffffff00016dd8000002aad000000000727c84f9202828282890090250679225244bfffffffff4924a9800027c84f93d7c3d7c3afd2fc3f867015a02b40000000009240020079e079c0f1577777336efbe77eed5
  | 2, 0 => 0xe079c0f0473333336e79e77eed5fffffffffffffffffffffffffffd837b06c3c3c3c3c703602885180100020113fffc000fd22407860000000015401540124920018000db37244bffffffffffff6fdaa80ffff6fdbffffffffffffffffae76ddadbb513fffc000fffb567fff
  | 2, 1 => 0xdbb4000000000000000557fb7ed6fdb33fffeaadfd2b427867e87bd0f4573f3f336e3fe37e7ddfffffffffffffffffffffffffff4b129627d3ffffc38fff6d57ff84912922513fffc000fff2547ff8fffe0002a95401540b6dffe2a80fffedfb7ffffffd7affffffffff
  | 2, 2 => 0xffedffdbffffffffffdbfffffe7fffff903fffd57fd2ffffffff86ffdbffb7dbffffff8ffffff7ffffc81f96c8bfc2bfc5249ffc7f9e27c96fdbc3ebebebdfc0fc378670001fffc02aaaaaad000000557fe079f0fc473b3b3b7e38e33e75d6fdadfb7c3c3c3c38fedfd77fff
  | 2, 3 => 0xffb7ff6fffffffffffffffdfffed83600003c141414203f03c8280fffe0003fffffd552ffffffaa806dda0000000000000b6db562a80000006fc0002a802d0000000079ffc9ff93cbffc3ff8fc9fff7fe7ffff244bfffffffffdb6dab800000000001dd55555524924a98000
  | 2, 4 => 0x6ddadbb4000000000924902557ffffe922733fffc000fffb567ff89225244aec0003fff0004a98000ffffffff33fffeaadfffb567ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb6dabd57ffffe0003315554000fffb562a80
  | 2, 5 => 0x9325264bffffffffffd26e9f860ffffffffebffebffdfedfff7ffffffffffffffffffffffffffffffffffd2f7ffffff776fffffffffdfffe0003fd5555552db6dab8000902520483c3c3c3c70120288000ffffff93ffffd7ffaffffffffe7b6ec0002ec0001552000dab8000
  | 2, 6 => 0xfefdfdfbfffffffffefbfffffd7fffe0403ffd7d7d7affffffaa80fffffb27fffffffd2fffffffffe6fda9227d3fffd410ffffd77ff8ffffb66fffffffffffffffffff8b6ed6dda200002aad0009020007effbdff7d7fffff3efffff7ffff000000011155540006db2542a80
  | 2, 7 => 0x48129024103c3c00003f0140798fffffd4bfffffffffffffffff86b7ed244bffffffffffd2feba800ffffffffbbfffffedfffffe7ffffffff9f3ffff77ff6ffffffffd7fb7ff6ffffffffffffffefffffdffffffff77ffffbbfffff77fffffffe0203ffd7d5552fffffffae0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 320 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 320 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 320 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 320 then wireAt i else 0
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
  | 5 => 2
  | 6 => 54
  | 7 => 875
  | 8 => 692
  | 9 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfcec35c2d15613a6
  | 6, 0 => 0xff40c7abfaad1b2ff6ee4ca9f1493a41eef20231ecac5dd8e2e20b16d722280fd6e2333dd6804541d321ff41d24657f5c09e0f93bdc819e6bb152a14b714d03db41882f0a4136fd1951d741e90f416788f7407018f6822cc8676dff8802aa9d07d33dfb977d4484375f2c74e711cfa9d6a6788f166ead25562d8a44d6171dc7c60d319805c0cefae5b64e6e1574ee93951a7c6ea519c297b4a53f7a94a50551d4a46ab31466de46c3f4120793f066e72396dfba532bde88b2b1c56f4201a841c1edc385d18f8d4e5173c2c29153ec22a0e5d17100b0671e0
  | 7, 0 => 0x1120de3e111cee1b1112ecc4110d860010d0e74110b7f35f105fae6e101329a20ffd77280f5ad0bb0f34d85c0e657e930e3a65150db699dc0dac57240d43c8db0d3e6d8d0d1c85c60c51f0e90c3637b50c110c300b9cd77b0b6bd9df0b57c2f90b5267ab0ae507220ac65b250a74d4000a106d0709ff173d09451ef708ff05a50868d31f085d631f07a8ba9d0703f3cf06d3820c06a58873067b72fa06702c4b064eee3f061c45b50508f76c04c274a204bc7839046c56c704311bd203afe778039d8bc8036ac18802f1115b02d6b59702c625c802bd11b10285c8da01f65bcb01dd62fe01c0a2e7017a7d8201701e9d01520e1400e3454100ddacaa00957acb
  | 7, 1 => 0x1f83d1e61f5fd1561f4709081f3b8bc11f0aba111e7de7211e6a217b1e4bb9171e2164a41dfae3f81d18c2e81cbc460c1caf01861cadccc41c9b82401c71e4881c355ec21c1b4f211bf5e1041bbca6341b5f839e1ad317441acc24da1a42a17d19f69888195744361931313f19011df918fa936918c949bb185335d2181c0ca317bbf6e517a19428179f56e0175808f01749637516f583e716e500d9168d29e016658c1a166030cc160187df15e7beba152a4a5f1515ef101513d52b14d1eced13db80c413a74aa0137d159a133d416c132f3bae1305d17812ed1ad71297dbf81273900f124f981e12373fbc12210860120d0f3e11ed677b11887d461164664f
  | 7, 2 => 0x3033d2f02fbed9f72fa68c182f996bda2f60310a2f4f3ae72f3b37e52f3605002e7c20bb2de73c532d8fa4172d81fb0b2d3c4e342caa9bf32c89e7172c51623f2c2916912bc41b672ba14e5f2b87e9732b7899f42b2ee6b12aa57fc82a79db8b2a4b887b29b903242891e9e227e6ad5c27c6d074279c9ff6278b7ca527805611277030e4276fbca3269d16b82688b8172604191425c1039625b09a14259602d1256fb55b24dd3c4724c2e8a524b2ba81247802a923f4142323d66c0123aa150623a126b023958748231151c222ee6797226f8be6222e29c8219409bf21833ea120e5525020ae5540208cfc252086e9f0203dc7d22014f6c6200418631f92c6f0
  | 7, 3 => 0x453b51c8449f38c6449cab7f446036eb443990f34434ab2042d14849422010ac41ce606a412de94d411cef8640d6706b403b1c193fbaa9753f883c963f61959f3ea0d5ee3e5784fc3e5292743e3916a43e0eeced3dba3af33d9558c63d45f12b3cc63f523b8dcaae3b6da7023a6dfa2b3a6769953a3f04ee398ac868393e2975393070e1390d6cb538e0563c3806f51936ff062336b1bf2b3674f554366830343652973f35d2ac59352a871634f8f66034f5a8ff33d4889233c7430733a2557d33a1d4ea338ca33333689a1a3278888632607e9c325058e8323d584731d7d8ed31aadfd9318571bc3171993f314c36ec30e893b330e2f8b830cc821c30be6335
  | 7, 4 => 0x5aa9b1995a5319465a3f1ea55a25d205591952a0587d3034585f81d557b3b7685772d45e57105f8756d087e556b3e7e055e5f96d5584b28754afdd6d5476faa353c3432c53ab03fa5339be9452dcf23652c8e4ad528bda6c519b33e6515a4f2d5127d968510967b850eeb69a50a3d09e508cb81250546cb05025c54b4fc893494f3155844f27baa24ee0a3f94ee0995c4e282d064d9065bf4d63dae54d5727714d0c2ab44c87408b4c5802a94b4d97c54b4b224f4add0e754ad8304c4ad4bf8d4a77870c498de1cf48fb6fdc4841fa0348398da947d49624477d641f46c36d3546c0e4b8467995be4669aeff4640145345d30e8d45d1dfad459003fa45553f88
  | 7, 5 => 0x6b22d03f6b00bbd16af397156acca3e36ac05b686a7269af6a6f5ec86a24140c69fc76466903158268ca45766899a5226889e073688663cd679e9220677ff6d766ad9f40668cee176682dd5d662ec62465d1794365cb6ba365b6965d6526cf0a64e9940364e7d4c564e4a61b63e67dd563e0daa363da696663b18318639ff5ea6368653462f7163562ccf2c462c8132c62a06cac6201cc4d61434150612fa23b612176f46107235260dab30760c2b5c85f95ade25f57bf115f4173ee5f25781d5eeead255ec60b925e1f4b115e0501665d6411ef5d378f395d2738d75d1647795cf3b5ca5c8a26f95c5f2fc45c1e4b0b5bd7019d5bce6d9b5bc1c96e5b9ca7bf
  | 7, 6 => 0x83273451828bbd5d82649a2081a4018580ea6735809a22397f570ff07f19fcc57f16c98d7e36f1407e0913087db005917d6c15fc7d0d2faf7cf9946c7c5a822b7c23a1f97b2246947a9ea1747a7436d379fe75a079f6d084798cbedd796f7775796ca7a07969fa1e79166a9a788830f1780e3b13771fa4c4770b5dba7708dc6a7703b2f77679e2cb7567283f74e74fc974d11cd3744bcde374379a2073dba243737128997318b35072fb49e7729ab36a71fe96ed71bb6861717a4b48717509e270833a4e70607915702f31106fdf0f3f6f61bd9c6ed9ebf36ed607c66ea2cc196e3170506e295eb96e1c139a6d835fa16c8eccdd6c6df3a36c1996f76b828e3b
  | 7, 7 => 0x9791c134975b89c19743c19997047a5c96d95f6596cabf279667385795c3dd1095b92b569582dc1d955bf977933f964992ce3a7a929de29c9258c136920711b691a5c6ba91a06b6c915390679113a2ba910cf41090faa97290b1d74c908c724c9066cae3902b9f3f8fcb74758f8a8fbc8f212ce38ef38f198ecc3aa18ec5d16a8e33c89f8deb1aab8dd487ef8d32f1478c5bedf68c3f7de58a6c67b38a5d4af889a81592898d9a64898c180c8985c13e89263f2e88de689b880948ff8709dc008698f6258645f255861c2e0f85ab29b3859142d4852758b6851dd61e84d7d89f84677fe9842ce8478418d0d183fff40483b60a8a83b3d1098395fa12837e504a
  | 7, 8 => 0xa9cf8fa6a97b9667a9170ac9a8ba78a9a8b0567ea865ba7da75a26aba6b6a45ca6b39975a5b7b460a5b5c75aa544fc09a52e01a8a4f402a5a4e4364da4dddfcfa4d6c719a4b44592a4b31deca4a691d2a4081fafa2d4b0bba1fd5e51a1d88848a1bba7cca14e09a6a0fc0317a0d51631a0d0ad3ba0a291f7a05b8b699f73db939f473ef19f0c4dd99ef5815a9ee1b6779e522e459d3b690a9d1eedb49d1cd3b69d1992669cc20a7c9c8b4a339c6159889b78c7539ad328379a8f70539a4e8b9a9a08239c99d39a8b99c19466998ff080995eded0993fbe53993b1e98993a63059907b8ee98ede31198d1428798b6c509981c1dba97acbdb197a53138979656a2
  | 7, 9 => 0xbd339cbebcd10156bbfe3380bbc864ccbb907953bb80b701bb34bab4bb119da2bb08f23ebae5d9d9bace1b3bba80a4a1ba79e0acb9375b9fb89f86c5b89a4bd5b8644173b81bab46b7ae08a2b7a1f54db78e6097b777c4cfb745e89db72f2cf1b6c19e31b6783b91b60cddb8b5e76f9bb5c72fceb5a4d64fb5a40fa5b5a3a737b55e57c8b5582c3eb50a61c8b4d485ceb4851212b4541452b398956eb374fb76b357b0b5b354735fb34acaf8b2e488ceb2df2d80b2dc7041b1ea7882b1d6f7a8b1a32fb5b17be717b144e0aeb026f193af52cb6aaf2f3b9cae74378cae5f719fae42d19aae168aa7adc0bf04aceb1a79ac65e7a8abfe9dd5ab4ccaebaa1d5a1c
  | 7, 10 => 0xce4da72fce3ec4abce360b06ce29dc8dcde0cba1cd955fcccd886acdcd679067cd3d5fe9ccfc7b30ccb9dda5cc478247cc446739cc3dd6abcbc5e90bcaf4f3c1caed72a9cabfb922ca82e4d1ca78034cc9c41893c992ca3bc96865f5c8783d8cc861f688c799ca83c6b0a363c6418e2dc61e73d1c616139fc5d24de4c5c05a0ac5bf53d9c53386e3c52bf8d3c52be3f0c4c92326c465a25dc43be9b6c3d0f86dc3b5201bc37cf984c33fde0ec1d96180c1b2fdc6c18604b2c1609695c1498822c1275bc5c11c134cc059dc97c03e47a5c03691f8c015d66abff9f808bfee87bcbf1aa1a9be631552be3c2c7cbe26d1a1bda6d551bd8603efbd816734bd482c64
  | 7, 11 => 0xe0574793e01f75dbdf8698c3de2ff72edda7b50cdd9a92e1dd777b33dd3d3700dd1950dedd0d29b9dc9f5b07dc3d052adc16dd87dc08d4c8db57c61adb126aabda9b2f8cda7d8061da706628da6b6eeed9c529f5d8c02ba6d8726130d79fc674d7974617d77898e0d76c6fbcd74b9fccd739dc77d72631afd6ecf6dfd6dfe4e7d6d5ce41d64aff8ed633f60ad61e9a62d600bbaed600ba5dd58069dad57f5945d55aab20d53a5323d4d97a80d4279a42d3f0c7d1d3e17c61d39c51fed3847fa5d353a125d34f0269d31ed56bd28a48fcd2218c4dd1d3c1d7d1681c77d126340dd10f2d3ad0463fbbd02833bad008803ecf910f34cf7c1695cf1008b0ce98c8f3
  | 7, 12 => 0xefc08131ef7299a1ef55f99cef4b4c25ef20aaeeee9f484bee936416ee587d50ee573222ed755617ed145c1aed10be9eecfba301ecdf4bdaecd6a87fec84cd3dec2fe475ec1a55b1eb9028f0eb7388ebeb4741f8eac536a7eab87239ea5ac554e96c5f67e8bb2120e87e4c4ee857d366e7d97a98e7c9cc5ee7923154e7911db5e7474b58e7014dfae6bd7ad1e69ebdf2e668c321e6422b07e6264571e618b202e604cd1ce5fdd998e5fd3d0de5a5399fe59e1bbbe53cb0e6e51ad043e4b2b810e487e7a9e459506ae453c108e3e75bade3d9d697e35afae6e33c7419e2e25028e241f56be20e9720e1a2fbf1e11b01c6e10ba643e0f8803fe0b0e007e08e32fb
  | 7, 13 => 0xff206256fee3b517fed634b2fe172c6afdc961f4fcead502fce43c25fc792c06fc5a1117fb914d86fa4d8e88fa03ea7bf9f3480af9b12052f98e71acf9494da8f92eead1f88b93dff88a04c2f87c35dcf85763bff8452433f7d28129f7c4f1aef7b43823f7aedcd5f6be1b59f66e5f27f62094b1f5e99d22f5aa601df4959a9af430bb52f4216b0bf3f755c9f383f695f367cc98f264f621f14b696af0efa983f0eb88a8f0d78ce2f06e3af4
  | 8, 0 => 0x127e084311f56dd811aa665d11a74fbc1134d98b1133706110fb98ac100ddd370fd78a7a0f3fa5900f0eb80d0ebc67fb0e6e27760e1ba54d0e0815b50dd52f760dcb36fc0dadfa5a0d35e4690c773f860c0d30c80b19813b0b15f2c70ab35a530a7c280e0a7b81a90a6e173a0a39349c0a332f5109362f25092d7b59090539cd089092cb0878a5cf0833f081082f42f207db97c8074f616d069910f8068a02260650719206313f6305dedabf053879fc04d926380449746d03adfa42033360f9031a46c5030b9f2e02dc474402aad2c5029f3d0302364b0c0207384501dbcf080191971401203cb50102193100e34df100ddf2a3009a68d50028e6e600274461
  | 8, 1 => 0x2d4e7c4a2c75d4d22b7606152b6edaf12b6276682b61d0852adb030f2a709c152a4383fa29c14690298a64c92946da27292cd5a028d33cda28c93b4a277001772629e4ba254a64ef24ebbc02242898c82406283b23c8f7f123ba19b02337f35b22e9472922e2f89f22a83ace224ab5592227758f20e76f1520d53b2f2073dbac200b12611f6c42e51f598dcd1f233dd11e4504de1e1f0c7f1dedaf2f1d6cc1251d29cf891c4f9d401c28a1b01bfa5e071b7a5e6c1b23c1681afe2ed51aea0a4d1ab0bdc01a3c9bce194af0fa18d249fc17beeb92179e92531795e897165c071915ecdf7b15c9f8f4143b447a13e066d313aaf2721398ef5013741cbf13172ba7
  | 8, 2 => 0x460f7327455186bb4518904744bce07c43ce3f7143007ac44273a13c41a5e610416d3a764127055141063c8740fbaa5140c24e17404f1c0b4004bb263ff68f7c3f50d7483ef803273edf9d383e95daab3e8e344a3d64d1663d5b38783d4653de3d421e443cecc7523cc3a4413c82caf53bef7fd43bec44403ac240543ab903833a9b4ae03a5d6d8d3a4ff259392c4c5d378e462f37839df3375cae6736b8da2f36703f8936650291360b263135d682b235758c3a353ad8eb351f28e73517af4534f24128340a2dc333fa8a6f32c6f131321af59831a9088331579351307e3de2304d10ac2f6adf782f30908e2ee480802e8161812e61dab42e5ad0f42de25075
  | 8, 3 => 0x5cf92bd15cd9d4965c99a7b05b9300ff5b642e405ad63cb15abc8ed05ab1743c5aa50f2358d9d41757fb0ff157f54dac5709eed657071c3856f6dacc56bc14ea5628883b55deacc354acda40547a381d5400471053f2a6e153af9a6d5398c6f2530624a652d9dbb35288adbf5259d3f65214412e5169f3c25146eedb511d5b664fd261444fb656414f47666b4f3dc68f4f23b3f54ee79c974d654bd94d6518eb4d60ad1d4c976bcf4c197ce34beff0934b8bd0864b68370a4b1a6c944a558d7649e3d24e498803884982a83a493fdda948729a87485d335648262bfc47e83f4847b97a1f47aa8650477d573b4732c7a14719203d465f8381465611ed462e36a1
  | 8, 4 => 0x6ffb47d66ff842d26fe334a96fc23a426f7703606efb5b9c6e6019a66def1a866dd35ccc6dc9ac696d9071996d097f346ce1db266c3fb0cc6c2af9786c21c35c6be756ea6be59fe46a971b2969f477736990f250698745fb696c7d4d68f2e2c1687be4eb686b79bd67c3833567226952670c27f966ef426166e9ba7566d67f93668492776673a3f3661c891c65a9e55465a07173658d4dec6589e6d0657e3cb1650d018564ea79b164cd5747640b0b2163e0daa3638c7ff96341849a632cf89862e4a82462e1516561f6fab761ef8f4561ea5a3f619d587e615cecf9611f4c9560e283725ffebdc45f0070025ec4e5225dfdfb1f5df356535df314645d931383
  | 8, 5 => 0x8335bccb8326c83f8269d1828245fc6c81cf418481825f168162dfe3814eb243813494a080bf2f29805cdfa18059a2528033a9f37fe33ba27fd0a08c7f4e6f717f3218677eb1fcf27e66cd0b7e5546467e1902957d7af2fe7cd1c3137c5139427c493b477bf5a68f7b560a617b0410d47a915ed17a73dcc57a72d59579eed83c79eac4a4796de2c778cb407b78bbf1df789c2ad678684b4e775fe21d7703944876ccd57276aedd4d769239d87656ba3b7610422375a338447583527675799391755088bc7546e97a74c2d76b74b531aa74a06e047433b9e77432ac4a73f2d57473c806ee72f0848b72ddcc4d726882b6723112c271e3484c716e180b704c1f88
  | 8, 6 => 0x9c2db8489b2729919af4a6149a6fb1559a2e810c9a24df7599563c299953801d98a02c33986b230f9856c76d980b9786973ed5bb971576b396c7ac3d964ebfe195f6170295dafd7595cf9faa95a5e4029575775e9462b9ff93ed392e936e5d7d919acc22916cbbed90c4429e90bdf752904481bd8fd5b8278fb8059a8f7e68f48f7b7f1a8ed83cbc8e9eb3de8dbb17a38d9263128d8d8c8c8d7050208d6196138d2ca4e58cac0e998ca08ee28c564a1f8bd5dd3d8b44b64e8af104c38abc432d8a80765f8a31c075891d8b73890870db8870e3ea87d44ae6878f7c00878bfb7785f394f385618e7785096e75847d64f584515c6283f51b8583eba4b283a7510f
  | 8, 7 => 0xba6412eaba5dd02cb94a71c2b917cd8fb91526ddb8fca74cb8d96746b87c35b6b7bcff6cb7687b7fb7304f88b6b87180b5f3d32ab5ae34cbb3a73663b359fd8cb2c3d893b270e6dfb1c7f7b8b1b9b89cb1b07a29b1835a13b12b8a76b0ba412eafe6373aafdf0f0daec60e88ae13f666adeac070adb40031ac905a35ac0707d9ac03c689ab8343f3aaa5def9aa8f5ebaa9dcb0daa87d0737a854886da8249728a787170ba7451c10a7325707a5979a20a54897d8a46d1040a44f8f04a445f1fca390573ea2856c09a1f93924a0996627a08a9f8f9f7083209f665d639f1e214a9eb37de09e7fde839e6b37349d99e6009d88b8ae9d7dd3be9d74f3089d1eedb4
  | 8, 8 => 0xd12c9509d0a58c92d0a04b2ccfa4eee7cf83d0f6cf2bfc21cf1e1ca8cee4c0d7ce88a557cdfdc547cd75390ecd087d4bccf611f9ccaea0ebcb4cccc0cb4a5d35cb1b126ccb0bf4d2cad798a1caada87dc9a9074bc99aa012c93813c2c88e04d1c7b2b977c78ef939c74fc98cc6fce2b0c6961c3bc665ab70c5abd254c4fea445c401c7bcc3c94e1ec3b2d527c35c2706c34e16adc31a71ffc28895cfc23db30dc2054b3fc1c961a3c1a17268c188a4c0c13ca045c11ea7c2bf932072bf6c4192beaa9bedbe46a967be3cff8dbd803bb0bd43e831bd29a123bcfc50b1bcb47917bca76cc7bc493651bbec2fc5bbe65413bb73ec4ebb57e24fbaf6b536bac7e909
  | 8, 9 => 0xe98d012ee955a311e92f5526e90c618ae8518078e7b46f4be7919837e7484ecae6c9add1e6b6c017e646e807e6351d4ae5b9d19ce5b3348ae548998ee4f1973be48b24f7e4491768e3e7eb29e39c45fae2b31bb3e1daa23be1b418c1e1424fc0e052c65fe02ff8c6e00c7aa9dffc3c88dfdc66f4dd94fcd8dd4e61d9dcdb46dbdcae7700dbadbba2dba8f6f6db9620ccda67937eda40aaa2da3e4308da3bba91d9ce1a0cd9915874d94d664ed8a178c2d8a058a1d85ec19bd85dc771d7cb2525d7a55292d7310320d5a17579d544fd3ed4faffb6d4950c5cd46d5c29d4029aa7d3803890d3770f2dd33a43c5d3261dd9d2ef3c3dd2e7ae7fd2cc32a8d220727d
  | 8, 10 => 0xffa59132ff4ee851ff42f187fe02d276fdcbb131fc481500fbfa4a8afb8c9ad2fb7f6cb6fb10db2cfa8ae9a3fa551912fa15893bf9cf5244f9305a69f8213c27f7f9260df7e6f7f4f7a2ccccf6ba45b7f6b1a46cf65a6128f60d202bf5fca222f589f083f586699ef4ea3e47f4d53b27f4ae1d67f4a87c20f4873ac1f39a63bcf3481209f2d2750bf2b6077af26ad793f110d2ecf0cb414af0ca0198f0c94cbff07ed1b1ef56e089ee96c862ee43f5cfeda38237ed407379ec49cb77ec02065ceb937f53eb387d72eb2abf7be9b49d18
  | 9, 0 => 0xfbb07c3fd292fa8ecbc2a3a1be137c31b2f317faac905a35a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d475dbbe83dd5d1c12eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3020b1018010102880c006a9a840600651012030002c051018000002840400c0a1040600000000090000000004000000184040000102203c462501303ea31280981800990108040000218203c460509303c43086a981f5181424c0f0a84a106060000000001000000000280118354804008288040718610d5303000000000100000000018000000000600000000048c3106a9818018041480400000000009d60105301
  | 1 => 0x22a011018010103880c000d20240600620d520300000090808000002840c00c022a40600204d520300014091018010101880c004081c4060040515203002306a9018011545080c000010a202003541420300000070808000e04880c00001aa20200600d52030001c0a1018008101880c00000a82020000081106001aa05101800d501880c0003024406000000000700000828808000a05080c00030284060036481203
  | 2 => 0x20808000001840c004ca2840600058c1203001aa071018010104880c00ca102406006150120300000000050001645480c00809024060062501203001aa809018010105080c000c0244060063105203001b28a10180000510404008c828406002041220300182051018018535480c0009028406003641420300182011018018c05880c008a81440600000161010002c809018018025480c006a82440600404c1203
  | 3 => 0x22a0a1018001601880c000d02840600405002030018207101800c101880c008a81c4060042414203002026a9018011501880c00ca81c40600008062030021a861018001802880c000a828406006050920300182601018008102880c000b00440600068d5203003086a9018018132080c008c9aa406006050c203003126a9018000000002c000501c40600164942030031a809018000602880c00010144060006514203
  | 4 => 0xc071018001620480c000b0244060005814203003026a9018010942080c008c804406006005520300102429008010100880c006a82c406000580e203000324a101800000084040001024406002048020300192641018009905080c00caa024060030412203001aa011018000203880c0060902406004541220300318849018019400880c00609aa4060025494203001820a1018008145480c006aa2a4060006881203
  | 5 => 0x428818000010440c00000aa206000010810300000600818000042440c000020a20600000c9103000000a8818000035040c00001822060000115103000004a8818000004840c000002c2060000100103000000a0818000032040c0000004206000010110300000070818000035440c0000102206000010c1030002c6a9018018430480c006c9284060046481203002324a1018005945080c004c8044060061508203
  | 6 => 0xc510300000400818000025040c000021a2060000114103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x100
  | 6, 0 => 0x100404040f0e0c0a0b040a0d010c040c0b0a0408040a09080701060502040302
  | 6, 1 => 0xa03040e010107010401140b0a130112040102040b11
  | 7, 0 => 0x4061c1707011b160401181a0504061718011907070418061706181717160515
  | 7, 1 => 0x2d062c2b040c1704042a291704280627260125042405232221181820071f1e1d
  | 7, 2 => 0x423043917381a243725360606353401330432310416300604062f052e180606
  | 7, 3 => 0x172d061643181742044140241d3f1817042e2f3e3d013c3b06060c070c0c043a
  | 7, 4 => 0x240c304a0407492448042c47460c180618182f24072407110504450606441704
  | 7, 5 => 0x24491129520718043c040618184424513150184f074e38044d4c4b072d413306
  | 7, 6 => 0x558440404571706562617011f044c073106551718540704412d06533b0c182e
  | 7, 7 => 0x18180561246006180101185f0c5e11325d5c3b04040406041e5b045a0b245906
  | 7, 8 => 0x30073d316968672c5f0b0b666564293a0417630718042450240404240c176217
  | 7, 9 => 0x1807416d010406046c3c07243b044d060707386b044324240406044618150b6a
  | 7, 10 => 0x46e050448060605042c2717062f0b2d2206361b04070506071548480417040b
  | 7, 11 => 0x6c3671043c042d073754240405040c01046b240670170404246f2f18053e0418
  | 7, 12 => 0x3162762d17240617752f297404172f0c06040404061724070773720c060c0404
  | 7, 13 => 0x7b5a041704060424180c3b2f7a0406240579062d061878170677172906040404
  | 7, 14 => 0x40c4604187e050b05242418310b172d0617177d07042904067c18045e063b0c
  | 7, 15 => 0x243e0411188317041823312d821704071e362904013b8180183b0c246b17047f
  | 7, 16 => 0x6188a241f063a166204043b07890548048806871761777486066f8504050484
  | 7, 17 => 0x60a04070c8e72060c060c8d07050617042724063165068c17041a8b481f0404
  | 7, 18 => 0x242407188b0591151804051b7e040b04079004040724040618338f77173d7204
  | 7, 19 => 0x15045117240417070718046e9507059427687c1a0637069344225a2318061892
  | 7, 20 => 0x4d042404240b074e060c049272371a991e180606050406980707189791061696
  | 7, 21 => 0x17010495240604449d040624079c0b245f040504180c069b9a180b04170a0c06
  | 7, 22 => 0x2d0124a0070704770418231c4d17040606170104240704239f9e244e06040c04
  | 7, 23 => 0x424040c040417178b041aa10607060506060615441615043304049d06444344
  | 7, 24 => 0x401a426170b0c0717180470181e0121040b18a30404040c01a2061817270417
  | 7, 25 => 0x250724045106110617042406171561068e04a53933041817042a070604072c0b
  | 7, 26 => 0x150117262351181811170b0704659fa70406171804040718a606443c0524040c
  | 7, 27 => 0x472230406171704042f06
  | 8, 0 => 0x18aa18af0cadab3a0cac0c05180ca93106ae04adac1817abaa1704055ea9a81a
  | 8, 1 => 0xb3183a240418060cac18ab1815240c05ad0431b1182d17b204abb1adb0172917
  | 8, 2 => 0xaab23a06a9af0c0407b1aab6ad0cb505acaf06ab2f04180c44043bac04b4045e
  | 8, 3 => 0x2dafb8062904aab2b7ab050cb20424b13ab205045e0618183a5e0cada9170404
  | 8, 4 => 0x240c060718b205b03b0444240505b1b20cb1aa0cabbb06a90c31bab904aa0c04
  | 8, 5 => 0xbd0c0505230cbc17a918050c0bab170caa05180c04af0c183a180c0cb124a904
  | 8, 6 => 0xcae1aabbfb5060c172fbebd5e1615a9b9055e18b204040624aa06180caf0707
  | 8, 7 => 0x417a8ac5e172f060606a9acc0ad0c0406aa063a04afab070c062417040cabaa
  | 8, 8 => 0x5e0506060cad070644afaa0c050c23ad04af1706181707ab0517b2c106ac2405
  | 8, 9 => 0x17b20c0c17c229b2040c05ac06abb7bc180c230b040c3aa9050cb8063abda9aa
  | 8, 10 => 0xba3ba917041706b923aa18041ab305242404af18065e0cba0c0407311615c32d
  | 8, 11 => 0x4170c1aaa04180b06ab17a924afb217b1041607150cb1af0617245e040c3aab
  | 8, 12 => 0x23180c18afad17050106170544c3b2c40704c40c0c06b418ac060c050518a906
  | 8, 13 => 0x18041a06290c0404b2a90444041615aa060b05183aaf1804a93a04adb11701aa
  | 8, 14 => 0x3a060c172f04b1ad0c17b10406ac171818042404acb20c1811070c04183b173a
  | 8, 15 => 0xcad16c106150c18ba170c0c5eac1706ac17170423170c443a01050c07075ead
  | 8, 16 => 0xab0cacb50cbe0c1804b1ab310618182d055e3a29041a1701170c065e06180706
  | 8, 17 => 0xc2f0caf0c3aac170617b1ad050cad0b06c005b1172d043b180c170c0517b104
  | 8, 18 => 0x24a9040617ac5e0705aaa9051a0c0607afaa24af052424b1182401c244041817
  | 8, 19 => 0x6bfac3a31b424bb17175e2d3a0704b10c290406b2ad0607b20607040604182f
  | 8, 20 => 0x3a06180c2f04ab05233a310418ad042d050c04ad293baa040c18b2ab18ac2406
  | 8, 21 => 0xaf1806b61616153bb1ac18060618061704b20606
  | 9, 0 => 0xc050505050c05050505050c0505050c050c0c0505
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 4 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 5 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 6 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 7 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 8 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 9 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 10 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 11 => checkCutEntry dom_94 roots_94 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 143 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 143 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
private theorem z7_864 : ∀ i, 864 ≤ i → i < 869 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 864 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 869 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 z7_528))) (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)))) (range_split (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864))))))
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
private theorem z8_528 : ∀ i, 528 ≤ i → i < 540 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 528 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 540 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))) (range_split (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)) (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 42 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 42 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920871971528723189927300300800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113294__k11_aux

theorem PEqualNP.Outside.V_meta_113294__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920871971528723189927300300800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920871971528723189927300300800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113294__k11_aux.upper, PEqualNP.Outside.V_meta_113294__k11_aux.lower⟩
