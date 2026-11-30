import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_103204__k11_aux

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

def dom_106 : Nat := 0x505000005050000050500000505
def goal_106 : Nat := 0xffffffffff00ff00cc00cc0000000000ffffffffff00ff00cc00cc0000000000
def roots_106 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_116 : Nat := 0x110011001100110011001100110011
def goal_116 : Nat := 0xfffffffff0f00000ffff000000000000fffffffff0f00000ffff000000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffffcc00c0c00000ffffcc00c0c00000ffffcc00c0c00000ffffcc00c0c00000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffffffff0f00000ffff0000a0a00000fffffffff0f00000ffff0000a0a00000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffff00ff00ffffcc0000000000ffffffffff00ff00ffffcc0000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffffff0f00000ffff0000c0c00000fffffffff0f00000ffff0000c0c00000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff0ff00ffff000000000000fffffffffff0ff00ffff000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffcc00e0e00000ffffcc00e0e00000ffffcc00e0e00000ffffcc00e0e00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffff0f00000ffff0000e0e00000fffffffff0f00000ffff0000e0e00000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffff0ff00ffff0000a0a00000fffffffffff0ff00ffff0000a0a00000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffff0ff00ffffcc00c0c00000fffffffffff0ff00ffffcc00c0c00000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffff0ff00ffffcc00e0e00000fffffffffff0ff00ffffcc00e0e00000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_106
def pairsG : List (Nat × Nat) := [(8, 72), (10, 42), (10, 74), (32, 96), (34, 42), (34, 98), (40, 42), (40, 104), (64, 72), (64, 96), (66, 74), (66, 98)]
def r1sG : List Nat := [8, 10, 10, 32, 34, 34, 40, 40, 64, 64, 66, 66]
def r2sG : List Nat := [72, 42, 74, 96, 42, 98, 42, 104, 72, 96, 74, 98]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72611290308680, 72713966864480]
def xsM : List Nat := roots_106.map (· &&& dom_106)
def goalM : Nat := goal_106 &&& dom_106
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x52bf0afa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000000000000a0a0000000140000001400000014000000140202000002020000020200000202505000005050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 107 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_106 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_106 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_106 == dom_106) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_106 goalM u ys) : RunD dom_106 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_106 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_106 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_106 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_106 roots_106 goal_106 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_106 goal_106 := by
    have h0 : isConstB dom_106 goal_106 = false := by decide +kernel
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

end S_106

theorem low_106 : Lower dom_106 roots_106 goal_106 5 := S_106.noCircuit

def isoMv_116 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_116 : Lower dom_116 roots_116 goal_116 5 :=
  lower_iso isoMv_116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106

namespace S_62
def pairsG : List (Nat × Nat) := [(6, 22), (10, 42), (14, 30), (14, 46), (16, 48), (18, 22), (18, 50), (20, 22), (20, 52), (24, 56), (26, 30), (26, 58), (28, 30), (28, 60), (32, 48), (34, 42), (34, 50), (36, 52), (38, 46), (38, 54), (40, 42), (40, 56), (44, 46), (44, 60)]
def r1sG : List Nat := [6, 10, 14, 14, 16, 18, 18, 20, 20, 24, 26, 26, 28, 28, 32, 34, 34, 36, 38, 38, 40, 40, 44, 44]
def r2sG : List Nat := [22, 42, 30, 46, 48, 22, 50, 22, 52, 56, 30, 58, 30, 60, 48, 42, 50, 52, 46, 54, 42, 56, 46, 60]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [48439112380458, 41893348644400, 30847196082198]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555500000000aaaa0000aaaa000154015401540154028282828282828284444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffc000003ff0f03e0ece318d0d8c6f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeb5aab7ff5f4be0ece35ad5d9cef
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x220022002200220022002200220022, 20, 21)] (by decide +kernel) (by decide +kernel) low_116

theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050000050500000505000005050000, 32, 48)] (by decide +kernel) (by decide +kernel) low_106

def isoMv_118 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117

def isoMv_124 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122

theorem low_63 : Lower dom_63 roots_63 goal_63 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 20, 21)] (by decide +kernel) (by decide +kernel) low_62

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 20, 21)] (by decide +kernel) (by decide +kernel) low_118

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 20, 21)] (by decide +kernel) (by decide +kernel) low_124

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 22), (8, 72), (10, 42), (10, 74), (12, 76), (14, 30), (14, 46), (14, 78), (16, 48), (18, 22), (18, 50), (20, 22), (20, 52), (20, 84), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (32, 48), (32, 96), (34, 42), (34, 50), (34, 98), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (40, 42), (40, 56), (40, 104), (44, 46), (44, 60), (44, 108), (64, 72), (64, 96), (66, 74), (66, 98), (68, 76), (68, 84), (68, 100), (70, 78), (70, 86), (70, 102), (80, 84), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114)]
def r1sG : List Nat := [6, 8, 10, 10, 12, 14, 14, 14, 16, 18, 18, 20, 20, 20, 24, 24, 26, 26, 26, 28, 28, 28, 32, 32, 34, 34, 34, 36, 36, 38, 38, 38, 40, 40, 40, 44, 44, 44, 64, 64, 66, 66, 68, 68, 68, 70, 70, 70, 80, 80, 80, 82, 82, 82]
def r2sG : List Nat := [22, 72, 42, 74, 76, 30, 46, 78, 48, 22, 50, 22, 52, 84, 56, 88, 30, 58, 90, 30, 60, 92, 48, 96, 42, 50, 98, 52, 100, 46, 54, 102, 42, 56, 104, 46, 60, 108, 72, 96, 74, 98, 76, 84, 100, 78, 86, 102, 84, 88, 112, 86, 90, 114]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [77026583797832, 48439112380458, 41902441902102, 37495302395440, 77155432816712, 77086309369940, 77129463640160, 44083781965360, 90272263201864]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 8
  | 6 => 40
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe7671befcad836f18bb9f2115cf346f1551428bf3daecd6d2e8c652a0ef4b3f4
  | 6, 0 => 0xfdfd1678fb8257c8f61df846d53f521eccbbaca8c5920f95c4dc8e76c349234baffe837badb1ba19abe7c392aa1c55f2a408a560965515879482782b8ca359f98870eb767ebd19ab7962983277c76deb753dfea7606222845de93095572f81a65204903b4c14425a4683e52e437cc8c93f58c65f3a9f44d4365b98902f2285752cc3c19828d2f14a27436743233de51b1ef64d291b5ec6e90794ed70052925b2
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d19f0900429ea5623e989b57019629d1cc8ed5037677c76deb7435522363fab46e635d6ed1606222844900c2cb44996c484121a4993b20f4e134e3af2317d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402aaaaaaaa8282828222222222020202055555555000000005555555500000000aaaa0000a0a00000aaaa0000a0a000011111111111111111111111111111111002a802a802a802a802a802a802a802ad5555555555555550000000000000000
  | 0, 1 => 0xa0a0a0a000000000a0a0a0a44444444444444444444444444444446a802a802a802a8022002200220022005050505050505050404040404040404000000000aaaaaaaa00000000aaaaaaaa00000000000000015555555555555556aaaaaaaaaaaaaaaa22222222222222244444444404040404444444440404040
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa000141400001414000014140000141400002aaaaaaaa82800002aaaaaaaa8280000000000005050505000000000505050500a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b555555554141414155555555414141400002aaa80002aaa80002aaa80002aaad0505050505050505050505050505050
  | 0, 3 => 0xaaaa8888aaaa8888aaaa8888aaaa888955415541554155415541554155415542aaaaa802aaaaa802aaaaa802aaaaa8054545454545454545454545454545454aaaaaaaa88888888aaaaaaaa8888888955555555555555555555555400000002aaaaaaaaaaaaaaaa82828282828282800000000000000001111111111111111
  | 0, 4 => 0x155555555555400015555555555540002aaaaaaaaaaaaaaaaa802a802a802a8055555555550055005555555555005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10318e01441cd30050c608b014a103182510318901440c6200510718501440c20405
  | 6, 0, 0 => 0x1900912c0610740934064841c204065441c608061c608b500648418244061c640e2c062841d008161c60932c060040c60805107409040628419009164841c6380610640944062841c640e61071823c06
  | 6, 0, 1 => 0x107093040610640e440628719008b64840c608061c64092c06117196080629210718264841c6240610718e4c06107582040610718930061c64022c064841c620064841c608061d00812c061071963806
  | 6, 0, 2 => 0x2841c609361c65822c061071894c0611008144062841c65826107190600610719624064871822c06
  | 7, 0, 0 => 0x8041c640201c010719608064841c640201c47c7190080700719008b01841de19008071171c640201c4747190080701210718201802841c6402610719c40201c010719024066c41c640201da107190080710719940201c01071900806
  | 7, 0, 1 => 0x41d0081018010640244068841c640201c0107190380610719024201c41c64022c070041c609301841e11900807
  | 8, 0, 0 => 0x1071900806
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
  | 0, 0 => 0xfc000000fffc000003f003fc0fe03f0039c0003840003fffc0000000000000e0e0038e300e70706edffff03ff00fc07fffc000000000
  | 0, 1 => 0xfc0f00001f1c3871cff18f8f912000000001c03b00fc00e00000e1ffff0000fffffc0003fffffffffffff039c1c1bb40e000e70000e1
  | 0, 2 => 0xffff0000fffc0000000003838000000ffffe0e0000fc00003838f1fc0f1c1f1f1c380fc3ffff838f103ffffff0003fc0fc38f83838f1
  | 0, 3 => 0xff8c039cffffb40fc3ff83ff8fffc00fc00fffffb8ff38ff3f3efde38cffff1c1bb7fffffffc00000ffffe3e0e0e3c40003f18f8f912
  | 0, 4 => 0x3f003fffffff00fffffc00ff03f80003fffffc0fe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd204929fffc852257f213fc0feb7fab7deacbbd6492bfffd25544b5204929edfc878e309e70f0eedb76a037b00fc07fffe494a4a09a
  | 0, 1 => 0x4805000012002871cf618f0f1124895b484be03f89fc28f0292af16db50000b6aaec0001b6b5b5f65ffffb7debebbfe8e209e70b0ee5
  | 0, 2 => 0xffffdb7bfffeec9481048393a21b76affffedfd9496c0000292ab1d80f1c1f1b143adfebffffb7ff502dfb6d60003789fc38f8393af1
  | 0, 3 => 0xffac6fbdffffb5bfd7ff93ffafffdb5fdadffffff9ff39ff3f3efdf3ceffff7d7fb7ffffffff6f5defffff3f2f6ebec0001208505100
  | 0, 4 => 0x3fdabfffffff65fffffed6ff83fb6b7ffffffd5fe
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
  | 5 => 4
  | 6 => 47
  | 7 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfd5da108a7111e3f28d2f14a1c436730
  | 6, 0 => 0xfba11f5bfb022fceef1d8f74e0379701dc71c598d3864eabd37497c9cf097fc5cbfa0de6c9dcc0d1c4481111b9965a73b6213bcdae5a0ed7a7c69533a44baa91a419e321989b5701938cfe1e92c0d0b08d5c9d228329b9df7a337a0e7541fa4074da41bc72d87951721a0e6b67d0031b66e4770a5e9aa09259c88df751a432014d2160bd4900c2cb47d0e34d4121a4993238b51c321fc6b12c0bc92f29bc494728dd5a3c20b6c2f51fd30ae51f376cbd14e06d240b71c0cb0114de3f
  | 7, 0 => 0xffa47019ce630649c4b9451abe7047f6afb03a38a95904f9a6db65159eb586be91edaff88a8e20287d9312506b3ea21160b05f565f44859745cf79b5407e18382faee1db2ebb9d352cdfff6127880699183a16db112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x4114908438814a3899263444
  | 6, 1 => 0x98289450a18
  | 7, 0 => 0x128637024c90096a9
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 5 => checkCutEntry dom_116 roots_116 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 40 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 40 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(5, 21), (6, 22), (7, 23), (8, 72), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 76), (13, 29), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 48), (17, 21), (17, 49), (18, 22), (18, 50), (19, 23), (19, 51), (20, 21), (20, 22), (20, 52), (20, 84), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 29), (28, 30), (28, 60), (28, 92), (32, 48), (32, 96), (33, 49), (33, 97), (34, 42), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 42), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (64, 72), (64, 96), (65, 73), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (80, 84), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115)]
def r1sG : List Nat := [5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20, 20, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 28, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 44, 44, 44, 45, 45, 45, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 80, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83]
def r2sG : List Nat := [21, 22, 23, 72, 73, 42, 74, 43, 75, 76, 29, 77, 30, 46, 78, 31, 47, 79, 48, 21, 49, 22, 50, 23, 51, 21, 22, 52, 84, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 29, 30, 60, 92, 48, 96, 49, 97, 42, 50, 98, 43, 51, 99, 52, 100, 53, 101, 46, 54, 102, 47, 55, 103, 42, 56, 104, 43, 57, 105, 46, 60, 108, 47, 61, 109, 72, 96, 73, 97, 74, 98, 75, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 84, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [78130407170120, 30851507819798, 31143262242900, 38840586999088, 49542919501866, 48499025188656, 42946575616554, 76060232933449, 78233287012448, 30954587041814, 78233304576096, 91376086574152, 77026600640840, 31091924033620, 48499968251184, 78233083725920, 37495319237936, 49594644443157, 42998114312240, 27682223251504, 41842768955690, 30954083980592, 30954587034902, 45187605599792, 90324359779632, 78181879668808, 78130407235656, 31091521374292]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 4
  | 5 => 46
  | 6 => 290
  | 7 => 1273
  | 8 => 692
  | 9 => 48
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd99d911879e9b7982ad1cc1007e9bfd7
  | 5, 0 => 0xf5c7488af0e10751eec6d032d5fce532d2841481cf76cc0ccef2c28acdeceeecc9c91227c9046de0c041aae0bfeb2317bd152ca9bc627b7fb7d87eb5b33d6810ad47bdfd8f446d698bbfeaac7c45710a7a7587ec78327db774c039e172ecf1376c56d7216733296166a981465704761f53bb1b4e51416270488938d9397de87e309e041a2a9ff6d62a1ad0db240196361e54405b1acc94871a512e8414da5bbc11addd8510fb2c5b0f8217d907d618ec02a371a500d04340
  | 6, 0 => 0x3de1867a3dcc30113d4c050f3c310b0d39ddf9c638b66c7837b9c7703701c371362483b933d355733303094331d078973037d1bf2fd008392fb1e2882ecd47d52e344c082dfd641b2dafdc872da9c48b27fa0bfe26828a2d254cc17525179b7a22982726214584a01e0d78d21de969a81d07a5341cd49ec31b32835c19b4189818f551bf18a55a421836ffeb17f6bf5a1793a9a317732fc216fd85f216c976ef161e61011359f4d011b8116d10fbd71d0f5200600f1df2fb0f05d95f0df0ff9c0cdec9380b4e81420b486a3c0b3ec39a0b33cd9607a1d2ec07693adb06b4c6d0063ef39705abd04c057cc5ec042487e0032fb6a502d8d1920142c3df0003386e
  | 6, 1 => 0x6f0855926ec96d886db16cfe6d63b24d6d3088766caac0b46ca05fec6c859b126b5e258d6aea3e2769e74acf695affb766efa1fb66aa1c4c64f17178647295c763b6a3d761424c205fd774765ebf4fed5e5e5ff45da880b95d5c59b85d54dc6b5aec16415a88d73559c951585942ba78591270ca58380dce576bd4e956db806755f8534555638b175395649d5270239e51f6a62751be27ed51a906f3514490d8508704e74feaf9884eb368954d591d704d01c3974cc6ccd14c99830b4c723dfc4a219f0049a0632047a7269447967222478f415146d28857452fd41444d9bf7844c33c1b44a390a542f0603841497c3a40e40cba40c88c0b3f34e5bf3ed38836
  | 6, 2 => 0xa5b00e10a2d5d196a2a45512a2548b82a1ebe4f6a05c18b89ff0f6639fb1fd849f3a991a9ebf66bf9e4179e19e23f6f79e0cb5959d82d8899c8afaa19c70aa119b3868ae99a3a928985ede2697387d5796015a039341eb5792c0967e927011b5912ac48390ccb4f0909a64e19060f2d88da313378cdb9e198b7178068b3a1f9888989ec6886c064f8864916187a639c687a10f2f8648f6eb861047c9848f08a2841d8f1d83a3378b8292472d813a184c8063f1867f7a4c357de819367d4e838c7c3eae507bfd2bad7b90cd8b7b3bef287ab62766797c3ef17978593f79358723789afcba7827446b7807237375a55f5e736e1bd372ddde51720da31a70eea77f
  | 6, 3 => 0xd9136872d896663bd72e80acd6ef1f1fd6b646afd62de177d58ea666d3f39baed36b7c71d2a3806dd28958ded232792ed1812ad1d12d4ba0d0ecd6edce9688ccccdc0303cc6cf721ca53ac06c9359543c8e932f1c64746cac48591abc405e489c39c81fcc336c39ec30b8830c30186e1c1cc4e5bc1c93952c1437190c0fe34c7c0d5dfb7c0c07e70c0a6624ac007acd7bf845a6cbf54d88bbe5d8c0cbe09da81be026128bb0b0970bab47366baa851beb96108cfb82a0bb1b7b18010b7554ff3b68969d3b577a973b56f7daab4825139b44cc998b36067a0b34873a3b1c02771b15fdbddadf4fb33acbe46a6a98f3d71a97365d6a95cbc66a818f029a662bf3a
  | 6, 4 => 0xfffe7a71ff508744fe24ca90fc7c58c0fb956e04f645a314f62b73d5f5ae14f4f4968db0f3ea27b2f3d116f8f30eb118f26ab961f1a39fc1f17813f6f12c51efecc34582ebe43ec4e9b9ffdee7aa6519e704dad0e521ea7be4311474e32aafe8e2c9a293e18cdc65e0aadcb8e043dddadf4548b4de20b584dcfd423ddb9f20e3db0ea8a5da4b2cc5
  | 7, 0 => 0xd683f020d5877940cb1462a0bf89b9b0babf4c40b4e86960ac3c2f00abbba0d0a8a9ccb0a899ff40a5fd68b0a35e04f0a25bfb80a11968d09cbe13e09c44ee9098f4acd095f58b00926aba608b11dd4089a90f10891d3ec087b508f0877c8980853a23f080ed28007f339ec07d0f22207c28202079d593f06a874ac066f4cbf05b0d54a05abd04c05a057010593684105018f9104cf7e7604c274a2049c212e049854cd0481648f044d57ac0424c20d03afe77802d6b59702c0323a02793894024a6857022361270217f6ea020a08be02039a1e01844485017c02240173efe301520e1401452fa9010c7b6f0104198300ed565700e3454100c1f6e4008fd607
  | 7, 1 => 0x1ab40ebc1a7e1d461a3cd7d11a1deb0b19c33557196e624e1960133a1939f47c191b9f8b1907aba91885cd5418696a6817e090d0177db411175e0d31174d79111749f11a173fb09716af967416aed34e1622a10b158ea45c15611b67154ba2b41506ec0b14e9bf2214cfd3fa1490d0991479277d143138881429d1bb13feeb2a13fc2c511385109f1360813613093ac912d43c9012a578e812542bc4122a507612263e7811925abc112d10cb111164b510f0ded710a1038e107ee1451066cc86101fb9ab1000900b0fa5fd120f68de4b0f22631f0eeb83030e9f10b40e9ae28d0e977a600e6fa2b50e68cf550e5616c60e5432af0e3120a60e150fb00e05841f
  | 7, 2 => 0x245a8f77240b6d202409cb5223daaaca23cb1bc32356d75e234d7525233bb5892304fb0d22ee679722e17af522d2918722776461226f8be6224692d0223b41332239875a221de1df21be36b521363e4a211b53ae21146e2c210ec1492109cec120bfad6f207819f8202b73212014f6c6200418631ff503dc1febec621fd917271fca32a51fb56d7a1fa8382e1f83d1e61f732c101f5c86281f58caf81efb0e661eb180e11e8d2ca81e52e8751e40eba91e22fe391df8bd821d74b63d1d58f43d1d20e8041cfaceec1cf746f51cbc460c1cba06f41c98c68b1c8014c21c67affa1c3ec4721baa94c31b61e0a31b594fd71b5765041b32835c1b1bdf051af3733b
  | 7, 3 => 0x2fe1a3912fc6405a2fbed3822f3605002eff09682ea2529b2d9d0b282d13142b2d054bb12cc663a72c9062f22c8965cb2c09cb8b2c080e622bfd326e2bf73dc12bdfc8002bdfa4212ba205482b895bc02b60a86c2b51879f2b39d87c2b2f939b2ad8a0572a6230c02a0608cc29ffda8d29e3487529d4d7cb29c92c4f299da0842994a218296c0c4f293bf0c228f4c9af28e7344628d519c928a985ec2839bed8282aaa3b27fd4f1127e6dd3527b63e6b275bfc032757f5d62743af6f274327e3272ca4862701554826d21f01264fdc932604191425b88c3f258993a225771f2b255e07d72559c8a3254897bf254128a7252081eb24f5ea6824a7126b246cacb8
  | 7, 4 => 0x3d306db33d2edc593cf23fa03cdabede3cca3eb23cbb17803c1464d73bac22e33b997b553b4f2ebc3b141afc3ab1f0823a4c804a3a24e77839fa21cc39f0f12a39c0a7043990b6dd395d73d2390150a338fb62d738d8314e381509df37ccf38237754f5e37737a393765cffc3760f952365c1b033636a40f3620580035fecd0835d31eca35b2263134c0a98034b8b309346062ab343c0d4d3413512934126f5e33abf1fe33a2557d338cd1a73315346132f95b2332c06a06328181fc327dfa05320abe7131fd01b231d426d331b3a3773154b12131400f67311dc934311bc6c130e893b330e7574830e72e5730d041a030cb4cad30c1874830ae3fcc304603d9
  | 7, 5 => 0x47ea749447e3a13447b536f4472b46ac471a17ac4715622e46eb99b446dbfe32466de16746168c2a4610c55145f6b3fe45846e9c45553f884517e74444d248dc449dfa5c440471d343fd673643bbf7bb43929960438943f4436df6ca433bbc6042ebcd40429fb53d428bfec1428814b94286ca78427d6d00424d1e514234e402422a4e424201beb641ee1c4e41d6f37d4183e57e41551bd74128b8584119e2ab41108cbc40ec952a406c6a28405f465d4058f17e400fc7a63fc5c2233fbf0a293fb540213f8ec7693f5170263f3f760b3f2e5e1d3ec585cf3e9e3d9f3e9ab4e33e8587293e4b1ee13e1326ac3e0eeced3dff59f23dbcd7213d6d90453d45f12b
  | 7, 6 => 0x523ac7af522f72ed52262e38520bfec051ea0e2251a1b0b4518a81b55171bdfd5149e0dc513ee1765127d96850d6549e508fed59505c8c7950577f395044b8934ff89ab04fe731ea4fcd1ab84f69438b4f594f494f475a144f27baa24e93eef04e54faca4e50438c4e2ccf5f4e1e257b4dfdcfab4deb255e4db234114dab52544d974eeb4d6c88044d4ed7674d3e1ed84cf7253d4ce7ac624ce54f2e4cc0c8394cafc42b4c4c2cf64c37c6724c1cf3cc4bc468224b526d134b0bb0284afb74aa4af1a7444aea76fa4ac903a54ab6d73b4a9762b84a50ca294a3ef61a49fd1e3349f2ed7049ebee5d494dc8ea493c1125491384b748dfe10848471d1647fa2491
  | 7, 7 => 0x607cbed16024a0b25ff672b95f8c3e265ef794da5eb213725e6694185e248cf35dc52a045da93c4e5d557ca95d378f395d36b9835cc566b45c69f2f15c631f915bf97f805be1c1aa5bc1c96e5b415c655a9addfb5a7d058d5a53194659b96e7759a5019b58d237705883f030584c301f5844321257efe95c57ef206b56f9ffcb56e7dcee56d087e556c89f9256bc9d1656b5c9b656ab2ee3567e1b07566922df563011c755f8534555e5f96d5596417f55170b4054e2d8f754c96c0c5462dc165455a1155410e65d540c3a395402e19b53fe502253d021ab53cbd6885392541d53387eaa5312a09a530a146a5300cffb52fb8e9552f901465292a5095290a2e2
  | 7, 8 => 0x6e93a4626e6c0d696e5368f06e3b7b5f6e0f47026e0aa3406df680d76d9ea9106d71e4736d0af16d6cfe579d6cf2899a6ccbd1216c7b64d06c30ddd46c27a52b6bd1049d6baf74966b5c883c6a09992e69ca816569a3cd406946fb276931d89668fe19c468d99ab168cee2c2689060b36861f12768619d0b681958196811d69167f50e0767e2435a67dfa94067d199da6792fae06782860067479495669c6e56669befb8669967ef668de60a666ff89a665b36656622f0a96615e64865cb6ba36566451d6444381b63f6989a63e3c095637cb3906368653462fa3f2962f2ad8e62f27fa762e40f5e62551a036204a61d61e357fc61dfb50661b207b260d2c7b5
  | 7, 9 => 0x7c5a822b7c3097d47c0960437c06d0a07b7c66037b3cfa317b34023b7b0d64677ad042277ac5a4297ab8a1e47ab87c387a874ba97a0183e779decae479bc33b47923b56e7907e91678c5c47778c3b67878bfb35978a92ffc78a61d1978a547dd7884c5e078804a3378756459786ac26e7828a364781586c276d6541976c16138766d0f6d75ab53c27552461274ca009b74a65cec739f1818737492f27332ee9472be6508727c2282727926fc7228baab721be5d97200dd8a71f2eda571f0a60171e9d2a171d4fb0671bb686171b223f2713c407e7131f8f070eea77f708c04e07084176670603ae8705ddad5705a60a27010a7b36f620e026f18b6bf6efde4a6
  | 7, 10 => 0x881f9cfd880948ff87af6dbb877b587e875cc5a7875bae16873df43686fba0df86e7af4486a4b7d6864c545385bdddab8592eb8c858efad4854557c0853f3a018539c4c284c913ff848f9194847892e4845e76be845a7d6583fe0d7283f8cc0c83f5178d8395fa1282baf9bc828287ca8255a15a821dbf8b8215a08081fa09f281ddb13e81c5efae81c1eef581a40185814e4b0480e9e49e80b9885780b0623380acc0b2806ee8a5801ede1180199cab7fbbfeb07f708b5d7f1d90c67eff407b7ec7e80d7ebd748f7eaf71887ea358697e8e2aa37e6066327e1cc0b37e0913087dadb6747d8657017d16a8c67d0da3e17cff4c067cdb7df67c98be587c626784
  | 7, 11 => 0x96c8486896bb73419667385796625070965f42d896416d5295f7641a95e0fb9795ae6ec9957fab2194f7d82194ec519f94750ca2944b299c93bac9fa938157f1937ebed8936090b09329b46892d2e28792a543ce9248a43491e919b9916abb3b91424d99912e89479113a2ba90faa97290d33b049094177790864efd9063591e901b65d28ef38f198e91dd1f8e6ecb168e0bc07a8dee3e7e8dd168fd8dc931fe8d28ae598cd964bb8cadea3e8c9991558c95051f8c394d238c2d8d838bbaf12b8b6ea78d8b6e4a548b25e5298ad8f9228a8258948a3541e589f3052f89e8d54489497ef888d88a2d88b9864e88b31da28850a225884a06e7883da61f883a1e28
  | 7, 12 => 0xa2af6169a2a3d085a278eba3a25afe33a21bb82fa1ebe4f6a1808c45a1805d3ea14c6bb9a149a62ea1237ddaa0c6f477a0c698b2a0906a74a03ce3bda016c1979ff356169ed39f909ed032089ecfa8da9e5494c79e40d3f99e176ecb9e0cb5959e0341399d8b78239d6834e89d5e92749d40f3989d16fe069d11ba299cec36ec9c9822559c8253ef9c2a058a9c1c79df9c1426b59bf3f6df9b7673659b11dea19a90102d9a8eaf199a552cae9a3e72399a383f6a99e6ba9599c3a88c99beb85e99be6726998d9e2a99890587995eda829921bf1c98d76559985889a89856b995984822e49841accc974009a1973910e49736616197202e20971569a296e4dc7b
  | 7, 13 => 0xafe31f8eafe2a5d9afa095e0af9c5338af98cc79af750a15af533944af24759caee8ea19ae532a38adcaebecad5e4d20ad3a037dace5c93aacbd1471ac9d4b7eac82173dac76ca47ac65e7a8ac5bd2c7ac523555ac30baf6ac1622fbac132a3daba21d90ab6b9f0dab395542aa9420a4aa908ed3aa4ede5daa393c06a9ff0213a9f31830a9e134e3a9db4af4a9c85e5ca9be5ca7a98b533fa92d2baba90571e8a8b36feaa833fadca71f4004a70604ffa6eefa16a6971700a681b707a60106a0a5f636afa5ecd2b1a5ea3998a5df2d46a52e01a8a5037e37a497090fa44775c2a3fbf24ea3b43106a39afd0aa3115b7ca30fcab5a2ee4973a2c9a55ca2c9a4c2
  | 7, 14 => 0xbdc8b6d7bd816734bcf52ed7bcb49530bcb4949dbcafb1cdbc346a2ebc21c0afbc1730b5bbe8989fbbd88bbfbbd7c7acbbc864ccbbc40b66bbbb1634bb878fc6bb8708cfbb70eca8bb4a70cabb34bab4bb144307bacbd0f8baa00935ba75b50cba0d184db9375b9fb9279b05b8f8f515b8980e8cb88c586ab874fc83b7b18010b7a5b791b77c9d72b6f86a00b6b254fab5e996d6b5cbea16b5b8f130b57cd63cb55bb435b5582c3eb5333062b530286ab4963ff4b422b83bb3dd09e5b3dc40a1b3d61c99b3ac33e9b3370593b32dd002b2c32d25b2ab907ab23aac22b20a6775b2050e1db1de10d1b14b1425b0a89646b061f5bdb0420868b01e943baff5525c
  | 7, 15 => 0xcb529d26cb37e1d1cb214f4fcb03894ccad1201bc9f7080bc9e74de4c9926f81c97b1a82c9505111c94813a0c945605bc84197abc83d4718c7b683f0c7acca24c7a5f6c4c7778c84c764c3e1c727df38c67f23bdc67ed741c61e73d1c56630fac537b917c5330afec510b864c4ecb374c45e17b7c43be9b6c42598aac3f1ae28c3e0e389c3c6c763c3aba13ac39c7124c2ad4645c29ff45cc23759ecc1ef4465c1dcdf04c1d8c557c1b9050bc1ae50e5c17df125c1609695c12a3f9ac0ff2c16c0c99b53c09cab98bff34b80bfcc71d9bfc17119bf87f530bf83f7c1bf6b2baebf57f4fcbf40bc43bf198673be86551cbe4300a2be3fb74cbe3316a8bdd57c3c
  | 7, 16 => 0xd7fe70a0d7bedce9d7a4e8f7d72631afd71006a7d6e66c72d6bbc577d68be18ad633f60ad600bbaed5a9bdf7d57702f0d52afe11d4b3a06fd44bf036d40d082cd40980f8d3e17c61d3cffe8dd3c5372bd3a10dfcd39f0defd364ee95d33e7a6bd3393905d3208cfbd2bdedd3d2a55aa0d27dc9bcd25b286bd240b5b8d23122e5d2306997d2218c4dd1a91410d14ba1afd144a0a0d0f91e54d0a2f2ecd0916c12d0743fe4d0364520cffc681ccff07d63cfc1de9bcf007eb0cefcf6b9ce9ae0cdce4da72fce26e691cdefde81cded4e43cd74111fcd679067cd274301cd12cf75cd02cf7eccb985a7cc7f1d10cbedf5bbcbaf31f0cb774feacb761153cb6777e5
  | 7, 17 => 0xe5ea07ace5d87284e5d3c32de5abbc3ae592816be4b5c37de49e3efbe485ba91e4281d62e3fe676ce3fc4305e3d9d697e3aa4360e36442f3e2ecde1be2deccfee2dba97ae2a2270fe26f5cdee25b2778e25b181be210a2ede20b6187e1e14b26e1366727e0951d45e08e32fbe02ea024dfc005fcdf6f5b10df58acbddf0df2f6df086da2df0681a5dedefa8ade02e232dda7b50cdd6b91dedd5737c6dd4c2fc8dd455094dd3d3700dd287543dd17d239dcc20703dc9f5b07dc7b0814dc44bed7dc40dd8fdc33cd8bdbfee40adbef145fdbebb762dbbe72bfdb158bf6dad3b4f7da89dfb6da46d51ed9ec8cf9d9c529f5d9521e35d8c02ba6d82b1f97d8034276
  | 7, 18 => 0xf498790ff4959a9af494a606f48dc47df48c562bf46e1d1ff3f85725f3704b79f2f00546f273dbfef264f621f2437fedf23e7812f1efce62f1b5788ff19ff405f16f41caf12c51eff08b36edf05a6807efeb3a30efb70a12ef241b62ef1f99efef04a3ddeee6eacdeed2b9b3ee8e459fedfdd0efedb1d2a7ed8889f2ed003f12ecfd6279eca9b022ec4c176cec0c0acfebfa5a3aebc656c8eb881cc9eb85c85feb3b43d4eaf38a52eab89a10ea72fa38ea14b0c9e9d2a346e8ce0b23e8a85c02e89f477be89a20e1e888ff55e84f7ceae7f9ecdfe7d97a98e7bdf8c8e7b8b762e79e3c28e777f027e734feb3e7132e1ee6609b19e6503b9ae64b1501e5ffc96d
  | 7, 19 => 0xfffe7a71ffcb5020ff7afe4bff797c13ff58e65ffee102d9fec1960bfe8323fafe399fe7fe0fb265fe05eb91fdf433aefd4d8980fd44abd8fd1ec5d8fcf7da3dfcf69d4efc821ce0fc6db308fc67ec09fc671ccbfc5978d2fc2a0446fbc92630fbc6e395fb7aca63fb626c70fb5e3d05fb48fb2efae590ccfae01976faa06856fa873b4ffa3c768df9b12052f9335969f92ad7e5f8e60afef8d54773f8b68fc1f8aa079bf874c9fbf86b858cf85763bff7f60feef7d7dc52f7a033a5f783f96ff7716ffdf636bc91f62f1631f5d72480f4f61812f4edef26f4cad83af4c404daf4a67251
  | 8, 0 => 0x1d29cf891cf51ab41c92f1f71c8ec7671c4397801c21cf931bcad3701a80a4a91a69146e19056fde1827512417e236e61783eafc175364fb16d70eee168f19c116410bfc15ecdf7b1526407d14e4c638144d75e4143b447a13e03d4013b0aa6913741cbf12afea6012034bf411a74fbc10cf47f7105fae6e100ddd37100673930f6354fd0ea2ab780dadfa5a0dac57240cf90b1c0c6a0e1c0c5d09e50c3965cf0bfe0a830b0609310a1fa6d609362f25091c8009090539cd08cc3565076dbcc5072f7f9a0703f3cf052a6dd704e2615e039fa6b5031edf8a02c61e3b02794b780207384501701e9d0163536b01203cb5011ae94c0067243900274461001a2430
  | 8, 1 => 0x331bd8e23271372f326090e2316461b03158e5f7313229d330f8a76830ef0df930bd7041306723463061e1e0304d10ac2fed1c872eeb9d9e2ecb0af82e8161812e5ad0f42e4ff8b42dc2dfc42d9095e52d85324f2d5eedfb2d194d4a2d137bb42cfa0dc62cb507312c54b4db2b1fd4852b18875c2ad6a3842a6571862a23fcd82a134ad929cf964b28e43b1e28d3e30728d33cda28c111d327dc96a027b71d74265163082617efd52603f20d25eb3ab625cf8ed2251245d025050bbd2491b93824582c842456a36323d4433c239cfdf3237cdf7522643afd21d1e5fa211ed87820e76f1520d44a152073dbac1f5f298b1f1de2f31ebe6d631e52e8751e4a28f4
  | 8, 2 => 0x4d5b0f1f4d54562f4d2c78994c5c6bea4b9cd3284b7de2204a80849f49d14abc48ecdfec48c49ed048812873479eb2bf4747e7a84729fcca4719203d46a7880d467d24f345f6b3fe45c7f056454ab35b451c491b451304ac44a1f912438943f4431145a44210a9cf41a5e610416b83fa4129e34b40bb7374404bf1993fa2db913f6bf1183ee651823ea9d6383e70b6583e01a1153d6ce5633d4090303c72e43a3c47a3c83b6409d33b20111c3991c42d394fb8b4392c4c5d38b598033842a06a38334b8d382406ff37933a553758d8c136703f8936650291360b2631351f4ba534f2412834a6bbf3348ca959342ef2dd3415ef4933e46e523380ffa7333debc0
  | 8, 3 => 0x6256236e6252acaa61da8d7c61c4ca0961ba2ea661aab76f619d587e6182ff09616e6cfb61437d3a60de9ed75fe8db155fdbcaf95f42f66a5f2c42f95ed814615e76f40d5e46c38d5e39d9dc5e10b92b5df314645d7a95f95d2251fb5d220a4f5cf92bd15cd9d4965ccd19515c5e68305c2d37a15c09abb45bc117205b9c324c5b104e755a659f515a4f1bf45a3189ca595bcad858afec95587c401157273c3756d70d6f566fec935627727b555817c9551c322b5464510053580fea52f4ce4052da947052d7e4e852c74340529774c2527b42665259d3f651b693ab5193eedc5148bef5511cac565024b8534fd860234f67b15a4f18773d4ef8d9b44e54faca
  | 8, 4 => 0x7a4dbe1a7a4a86af79fe75a0799058d5796de2c778bbf1df789c2ad67824a817781bbe8877a9b5ef7761408c7718055976f5200b7610422375ae762f7579939174a65cec74a1af3c744b2fc6740f0c9873d65445739aba4d737e3fee72f0848b72e8399172b23c177261ed79723112c2709f29e0709007b3702538917014b70e6ffb47d66ece9a516e9f6f316ddf9bf86ddf391b6dc9ac696d7021b16c6fb5386bc50eb06aef6af06aad1ab569f7689d69a020e96990f250698745fb697b9b7e6921447668d49d9f6845dcd76734e6cc66a00faf6633c4bb66337e2b65cf86ba65c297b665a3f96a65a071736589e6d0650d0185640b0b2163e72fb762e4a824
  | 8, 5 => 0x92251e7691890b86913ca0a890bb5efa9016997d8fd5b8278f76f72b8f0439188e158a828d9f7cfb8d7050208ca426748c2c63ac8bf9ac1f8bf8ef468bd5dd3d8b313f378b1197d98ac9c9408a59084f890870db887fc3178836d176873a7812872eb1a786f6d099869920c38679d8ee863e8dca8494356b846c584a845f52cd84554d618379858d82ef922682912c538269d18281a0fddb815e91d781544ac580f8674380a4cea980761e00805cdfa1800a23d07f4e6f717ee6df907eb1fcf27e439ce07e29b6107e29734e7dd906fd7dbe67387cc55b347c6652a27c5b23ec7c35fc257be224367b6994847b560a617b4f81ea7b34b1e67a7d51517a4f0517
  | 8, 6 => 0xaaf8f363aaab0016aa2928b5a990779ba90a9eb1a8cdcb30a8836763a7b45779a7451c10a6b6a45ca69ea38aa693bdeea6132c8fa5979a20a53e5d47a5131d6fa50c4a0fa4dddfcfa4d49b60a443ceb6a35d48d6a2dc573ea22ad984a1f93924a12d1aaea1227608a0580e3aa01ea3699fdffdca9e80c2f39ddc40279d99e6009d7dd3be9d74f3089d4346a79c8471599c8387569c702a6a9c5450049b3bcf879af4a6149ac5a49b9abe4f199a412a469a24df759a1ae87b99f3538199e605dd999d40fd9917c93398ede3119856c76d98183d3a980b978697c1956c97ac1cb997a08bf0971b78fa971576b395244d06948b2054943c37c093ef512a924c0e44
  | 8, 7 => 0xbe9151c1bdfb7090bdadf2e6bda4d002bd29a123bceb6dddbcb08eaabca76cc7bc99bf6dbc61b383bc25a7b5bc234ea6bad1e529ba9d028bba7e2584ba6412eaba09eb20b94a71c2b91fb8a3b8a6039ab861b16fb7f3667ab7304f88b6ec6992b6e81122b6cc9902b6b87180b6ad522db63c66bbb4e46663b4ca53c9b4c678f3b3a73663b36f1e86b3294770b30751c1b3030af2b2eae545b2de2e72b2aee19fb270e6dfb1969067b1835a13b12b8a76b0def860b0ba412eb08cb4d5af3dcd76af29480eaea6f46eae9e95c5ae97cbcaae5f719fadeac070adb40031ad59fbe6ad512624ac857047ac4113c9aba938e9aba72f48ab8d39dcab5143c1ab31a285
  | 8, 8 => 0xd76b586dd7575791d744e4e4d64c5e49d6324223d5d1d8d7d5a17579d56e1b5dd53e2f9dd4a2d4acd46d5c29d422d79ed3e96be5d395ba5ad303e22ad220727dd1f2a976d1d1994cd18f0176d134612bd0343197cfa4cb5dcf7e006acf2a06eacee4c0d7cdfdc547cd6a2309cd1d64afcd1adb1fcce12fccccb1442ecc5e2bf6cb9ed109cb64243acb61fcc4caa8a944c9dc7472c963e4c0c95ae30ec949d226c8ddcc02c88e04d1c8056c20c78ef939c74fc98cc665ab70c6160ec4c550af1cc4fea445c4d96a24c4c3a943c467ff31c42f1e97c3b68ee5c3a8c66bc39c7c4bc397ce49c2e1d632c24a4dcbc1d0a481c1c7c6d9c068b8e9c01f313fbf05185f
  | 8, 9 => 0xee4e9137ee18f3a5ed4cb68cec06ed34ebba85faeb9a0147eb9773f1eb94363ceb6e52dfeb629153ea35130de945017fe86b9dcae81538b7e8083267e7ab06f8e7919837e71ca81ee6c9add1e6b6c017e65117a9e6351d4ae605e7c2e5e6e061e5b3348ae591dc4ae57b7d34e5439b84e4ee52bee48b24f7e3db6be9e3c899bae27ec387e2699555e267e2dce231d891e1e9a166e19a597ce06c94e1e05891e7dffc3c88dff6d8e6dfdf8bdfdf7e4a35df632782df333469deea97d0ded08536dd836026dd2676c2dcae7700dc3c4b8bdc27e956db9cc1d4db1011a3da67937eda3bba91da117184d9d02d79d9997548d980a4dad92f797bd8bf007fd8a058a1
  | 8, 10 => 0xffa1947eff8781e4ff350b83feb4916afea82cddfe9888c1fe751494fe2600bafe1aa226fdf39789fdcbb131fd6648a9fd3f6a72fcfd74c7fc566e63fc53be82fc481500fc278b8cfbd7cab9fb8c9ad2fa873b4ffa7fc083fa3b72c5f9073b8ff855826cf8213c27f80e543ff7e6fda7f7705476f5d284e5f5cfbdb3f4d26aa8f498f3c6f44cb708f43ab31cf3a764faf2d80fa1f2d76f2bf2301733f1551f9cf062e301efd70c9eefa22a00ef8f5aa1ef56e089ef463ff4eef0d408eeeb9debeee682d4ee9ef714ee936416ee573222
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2c2f82f95b777c4cfb398956eac905a35aa83b7faaa179779904481bd867a875885e9baae823aeeab7be7163e6992b6f751755fe34d8b8bdc475dbbe84328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71b37b02519d93785158a5a4a12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000ffffffffffffffffffff0000f0f00000ffffff00fff0ff00cccccc00ccc0cc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000ffff0000f0f00000ffff0000e0e00000ff00ff00ff00ff00cc00cc00cc00cc00ffffffffffffffff0000000000000000
  | 0, 1 => 0xcccccccccccccccccccccccccccccccc000000000f0fffff000000000f0fffffffff0000ffff0000ffff0000eeee0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0ffffffffe0e0e0e0ff00ff00ff00ff00ff00ff00ff00ff00ffffffff00000000cccccccc00000000fffffffff0f00000ffffffffe0e00000
  | 0, 2 => 0xffff0000ffff0000eeee0000eeee000000ff00ff00ff00ff00ff00ff00ff00ffccccccccc0c00000ccccccccc0c0000033333333333333333333333333333333fffffffff0f00000fffffffff0f00000ffffffffffffffffffff000000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffff0000aaaa0000ffff0000aaaa0000
  | 0, 3 => 0xffffffffffffffffffff0000aaaa00000000000000000000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0e0e0e0e0ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffccccccccccccccccf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e00000ffff0000ffff0000ffff0000ffffffffffff00000000ffffcccc00000000
  | 0, 4 => 0xffffccccf0f0c0c0ffffccccf0f0c0c0eeee0000eeee0000eeee0000eeee000000000000000000000000ffffffffffffffffccccf0f0c0c0eeeecccce0e0c0c0ffffff00fff0ff00ffffff00fff0ff00ffff0000f0f00000ffff0000f0f000000f0f0f0f0f0f0f0f1f1f1f1f1f1f1f1f00000000ffffffff00000000ffffffff
  | 0, 5 => 0xff00ff00ff00ff00ff00cc00ff00cc00ffffffffaaaaaaaaffffffffaaaaaaaa00ff00ff00ff00ff33ff33ff33ff33ffffffffffffffffffffff0000ffff0000ff00ff00ff00ff00ff00ff0000000000f0f00000f0f00000f0f00000f0f00000ffffffffffffffffffffffff00000000fffffffff0f00000ffff0000f0f00000
  | 0, 6 => 0xfffffffffffffffff0f00000f0f00000fff0ff00fff0ff00ccc0cc00ccc0cc00f0f0a0a0f0f0a0a0e0e0a0a0e0e0a0a0f0f00000f0f00000e0e00000e0e00000fffffffff0f0f0f0eeeeeeeee0e0e0e0ffffffffffffffffffffccccccccccccffffffffffffffffeeeeeeeeeeeeeeeeffffffffaaaaaaaaffff0000aaaa0000
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccccccccc0c0c0c0ccccccccc0c0c0c0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaff00ff00ff00ff00ee00ee00ee00ee000000ffff0f0fffff0000ffff0f0fffffffff000000000000ffff000000000000ffffffffffffffffffffaaaaaaaaaaaa
  | 0, 8 => 0xfffffffff0f00000f0f00000f0f00000fffffffffafafafaaaaaaaaaaaaaaaaaccccccccccccccccccccccccc0c0c0c0cccccccccccccccc0000000000000000ff00ff0000ff00ffff00ff0000ff00ffeeeeeeeeeaeaeaeaeeeeeeeeeaeaeaeafffffffff0f0f0f0ccccccccc0c0c0c0ffffffffffffffffffffccccffffcccc
  | 0, 9 => 0xfffffffff0f0f0f0fffffffff0f0f0f0ffffccccffffcccceeeecccceeeecccc000000ff000f00ff000000ff000f00ffccccccccccccc0c0ccccccccccccc0c000000000000000003333333333333333ffffffffffffffffccccccccc0c0c0c000003333000033330000333300003333ffffffffeeeeeeeeffffffffeeeeeeee
  | 0, 10 => 0xcccccc00ccc0cc00cccccc00ccc0cc00ffffffffccccccccffffffffccccccccfcfcccccf0f00000fcfcccccf0f00000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaf0f00000f0f00000ffff0000f0f00000ffff0000ffff00000000ffff0000ffff00000000555555550000000055555555ffffffffffff0000ffffffffffff0000
  | 0, 11 => 0xffffffffffffffffccccccccc0c00000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0000000000000000cccccccccccccccccccccc00cccccc00cccccc00cccccc00ffffcccceeeeccccffffcccceeeecccc00000000000000005555555555555555ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000
  | 0, 12 => 0xfff0ff00fff0ff00fff0ff00fff0ff00f00ff00ff00ff00ff00ff00ff00ff00fccccccccffffffffcccccccceeeeeeeeffffccccffffccccffffccccffffccccffffffffffff0000ffffffff0000000000003333000033331111333311113333ffffffffffffffffcc00cc00cc00cc0000000000000000001111111111111111
  | 0, 13 => 0xff00ff0000000000ff00ff0000000000ffffffffff00ff00ffffffff00000000ffff0000fff00000ffff0000f0f00000cccccccccccc0000cccccccccccc0000cccccccc00000000cccccccc00000000ffccffccffccffccccccccccccccccccffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00
  | 0, 14 => 0xfffffffffff0fff00000000000000000ffffcc00ffffcc00ffffcc00ffffcc00fffffffff0f0f0f0aaaaaaaaa0a0a0a0ffffffffffffffffffffcccceeeecccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaacccc3333cccc3333cccc3333cccc3333fff0ff00fff0ff00fff0ff00f0f00000ffffffffff00ff00ffffffffff00ff00
  | 0, 15 => 0xffffffffffffffff3333333333333333ccccccccccc0ccc0ccccccccccc0ccc0ffffff00fff0ff00ffff0000f0f00000eeeeeeeee0e0e0e0eeeeeeeee0e0e0e0cccccccccfcfcfcfcccccccccfcfcfcfffff00000000ffffffff00000000ffffffff0000fcfc0000ffff0000fcfc0000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 1, 0 => 0xffffccccfcfcccccffffccccfcfccccc00003333111133330000333311113333ffffffffffffffffffffffffaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffff00000000ffff000000000000cc00cc00ff00ff00cc00cc00ff00ff00ffffffffffff0000ffff0000ffff0000cccc0000cccc0000cccc0000cccc0000
  | 1, 1 => 0xff00ff00ff00ff0000ff00ff00ff00ff333333333f3f3f3f333333333f3f3f3fffffffffffffffffcccccccc00000000ccccccccffffffffccccccccffffffff00000000eeeeeeee00000000eeeeeeeeccc0cc00ccc0cc00ccc0cc00ccc0cc00cccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 1, 2 => 0xffffffffffff0000ffffffffaaaa0000ffffffffffffffffff00ff0000000000cccccccc33333333cccccccc33333333ffffffff000000000000000000000000fafafafafafafafaeaeaeaeaeaeaeaeaffffaaaaffffaaaaeeeeaaaaeeeeaaaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffff00f0f0f000ffff0000f0f00000
  | 1, 3 => 0xffffffffffaaffaaffffffffaaaaaaaaff00ff00ff00ff00ff00ff00f000f000ffff00fff0ff00ffffff00fff0ff00ffffffffffffffffffffffffffeeeeeeeefffffffffcfcfcfcccccccccccccccccf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffff0ff00fff0ff00f0f00000f0f00000ffffffffeeee0000ffffffffeeee0000
  | 1, 4 => 0xffffffffeeeeeeeeffffcccceeeeccccaaaaaaaaafafafafaaaaaaaaafafafafffffffffccccccccccccccccccccccccffffffffff00ff00ff00ff00ff00ff00ff0000ffff0000ffff0000ffff0000ff3333333330303030333333333030303011111111111111111111111111111111ffffffff0000000000000000ffffffff
  | 1, 5 => 0xffffffffcccc0000ffffffffcccc0000ffffffffeeeeeeeeeeeeeeeeeeeeeeeeffffcccc00000000ffffcccc00000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000fefefefefefefefeeeeeeeeeeeeeeeeeffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 1, 6 => 0xffffffffffffffffcccccc00cccccc00aaaaffffaaaaffffaaaaffffaaaaffffffffffffeeeeeeeeffffffffaaaaaaaa0f0fffff0f0fffff0f0fffff0f0fffffe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ff00ff00ffffffff00000000fffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f0ffff0000ffff00000000000000000000
  | 1, 7 => 0xf0f0000000000000f0f000000000cccc0000cccc0000cccc0000cccc33333333333300003333333333330000f0f0f0f0f0f0f0f0f0f00000f0f00000ffffeeeeffffeeeeeeeeeeeeeeeeeeeef0f0f0f000000000f0f0f0f000000000fffffffffff0fff0fffffffff0f0f0f0afafafafafafafafafafafafafafafaf
  | 1, 8 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaafffff0f0f0f0f0f0fffff0f0f0f0f0f0000f00ff000f00ff000f00ff000f00ff000000000f0f0f0f000000000f0f0f0fffffaaaaaaaaaaaaffffaaaaaaaaaaaaf0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f000f0f0f000f0f0f000f0f0f000ffffffffffffffffeeeeeeeeaaaaaaaa
  | 1, 9 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0fffffffffffffffff0f0f0f0a0a0a0a0fafafafaaaaaaaaafafafafaaaaaaaaaffffeeeeeeeeeeeeffffeeeeeeeeeeeeffffccccccccccccffffccccccccccccaaaaffaaaaaaffaaaaaaffaaaaaaffaaffffff00ffffff00ffffff00ffffff00fcfcccccfcfcccccfcfcccccfcfccccc
  | 1, 10 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0aaffaaffaaffaaffaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0fffff0f0fffff0f0fffff0f0ffffffffff00ff00ff00ffffff00ff00ff00ffffffffaaaaaaaaffaaffaaaaaaaaaafefefefeeeeeeeeefefefefeeeeeeeee
  | 1, 11 => 0xfcfcfcfcfcfcfcfcccccccccccccccccfff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000ffffffff00000000ffffff000000000000000000f0f0f0f000000000f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f0f00000fcfcfcfca8a8a8a8fcfcfcfca8a8a8a8
  | 1, 12 => 0xcccccccccccc8888cccccccccccc8888f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffff0f0f0f0fffffffff0f0f0f0faaaaaaaaaaaaaaaaffffffffaaaaaaaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffff0000ffffffffffff0000ffffffffff000000ff000000ff000000ff00000003030303030303033333333333333333
  | 1, 13 => 0xfffff0f0fffff0f0fffff0f0fffff0f00f0f0f0f0f0f0f0f0f0f00000f0f0000ff00ff00ff00ff00fc00fc00fc00fc00fffffffffff0fff0fffffffffff0fff0fffffffff0f0f0f0fcfcfcfcf0f0f0f0030303030f0f0f0f030303030f0f0f0ffffffffff0f0f0f0ffff0000f0f00000ffffffffeeaaeeaaffffffffeeaaeeaa
  | 1, 14 => 0xffffffffffffffffffffffffccccccccffff0000ffff0000cccc0000cccc0000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0000000000000000000ff00ff00ff00fffff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff0000ffff0f0fffff0000ffff0f0fff00ff00ff00ff00ff33ff33ff33ff33eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
  | 1, 15 => 0x33333333222222223333333322222222ffffff00f0f0f000ffffff00f0f0f000aaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000ffffffff00000000aaaaaaaaffff0000fff00000ffff0000fff00000ffffccccffff0000ffffccccffff0000ffffffffffffaaaaffffffffaaaaaaaaffffccccffffcccccccccccccccccccc
  | 2, 0 => 0xfffffffff0f0f000fffffffff0f0f000ffffffffaaaaaaaaf0f0f0f0a0a0a0a0fafafafafafafafaaaaaaaaaaaaaaaaa0f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c03030303030303030303030303030303ffff0000ffff0000ffff0000f0f00000fffffffffffffffffffffffff0f0f0f0
  | 2, 1 => 0xff00ff00ff00ff00ff00ff00aa00aa0000000000000000000000000055555555ffaaffaaffaaffaaeeaaeeaaeeaaeeaaffffffffaaaaaaaaeeeeeeeeaaaaaaaabbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa000000000f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffeeeeaaaaeeeeaaaaffff0000fafa0000ffff0000fafa0000
  | 2, 2 => 0xccccffffccccffffccccccccccccccccccffccffccffccffccccccccccccccccfff0ff00f0f00000fff0ff00f0f00000000000000000ffff0000ffff0000ffff000000ff00ff00ff000000ff00ff00fffffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffaaaaaaaaaaffffffaaaaaaaaaa00000000ffff000000000000ffff0000
  | 2, 3 => 0xffffffffffaaffaaffffffffffaaffaaff00ff00aa00aa00ff00ff00aa00aa000f0f00000f0f00000f0f00000f0f0000ffff0000ffff0000aaaa0000aaaa00000000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaafafafafaaaaaaaaaffffff0000000000ffffff000000000000000000000000000000ffff0000ffff
  | 2, 4 => 0xaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeffffff00aaaaaa00ffffff00aaaaaa00fff0fff0fff0fff0ccc0ccc0ccc0ccc000000000111111110000000011111111fffffffff0f0f0f00000000000000000fffffcfcf0f0f0f0fffffcfcf0f0f0f0fcfcfcfcececececfcfcfcfcececececff00ff00ff00ff00ff00ff00cc00cc00
  | 2, 5 => 0xf000f000f000f0f0f0f0f0f0f0f0fffffffffff00ff00ffffff00ff00ff00ffffff00ffffff00ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000afafafafafafafafaaaaaaaaaaaaaaaaccffccffccccccccccffccffcccccccc33333300333333003333330033333300ff00ff00ff00ff00ffffff00ffffff00
  | 2, 6 => 0xf0f0f0f0f0f0f0f0fffffffff0f0f0f00000ffff0000f0f00000ffff0000f0f00000000000000000eeeeeeeeeeeeeeeeafafafafaaaaaaaaafafafafaaaaaaaaf000f000f0f0f0f0f000f000f0f0f0f0ff00ff00f000f000ff00ff00f000f000ffffff00ffffff00cccccc00cccccc00fffffffff0f0f0f0ffffffffa0a0a0a0
  | 2, 7 => 0xffff0000ffff0000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffffbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaff33ff33ff00ff00ff33ff33ff00ff00cc00cc00cccccccccc00cc00cccccccc
  | 2, 8 => 0xffffffffffffffffccc0ccc0ccc0ccc00000000000000000ffffffffaaaaaaaa00003333333333330000333333333333fffafffaaaaaaaaafffafffaaaaaaaaaffffffffffccffccffffffffffccffccaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00fcfcfcfcfcfcfcfcecececececececec
  | 2, 9 => 0xffffffff00000000f0f0f0f000000000f0f0f0fff0f0f0fff0f0f0fff0f0f0fff0ff00fff0ff00fff0ff00fff0ff00ffffffccccffffccccffff0000ffff0000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0fffffffff0f0f0f0fffff0f0f0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f000003333000033333333333333333333
  | 2, 10 => 0xfffffff0f0f0f0f0fffffff0f0f0f0f0fff0fff000000000fff0fff000000000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffff00000000ff00ff0000000000ccccccccddddddddccccccccddddddddf0f00000f0f0f0f0f0f00000f0f0f0f000ff00ff00ff00ff00cc00cc00cc00ccaaafaaafaaafaaafaaafaaafaaafaaaf
  | 2, 11 => 0xffffffffffffffffeeee0000eeee0000fefefefeaaaaaaaafefefefeaaaaaaaaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaefffffffff0f0c0c0fffffffff0f0c0c0aaaaffffaaaaffffaaaaaaaaaaaaaaaafffffffffffffffffcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00000ffff000000000000ffff00000000
  | 2, 12 => 0xffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffeeeeaaaaffffffffeeeeaaaa33333333000000003333333300000000f0f0fffff0f0f0f0f0f0fffff0f0f0f0ffffeeeeaaaaaaaaffffeeeeaaaaaaaa000f000f0f0f0f0f000f000f0f0f0f0fffffccccaaaa8888ffffccccaaaa8888
  | 2, 13 => 0xff00ff00000000ffffffffaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeffffffffffffffffffaaffaaaaaaaaaaafaaafaaafaaafaaafaaafaaafaaafaa000000ff000000ff000000ff000000ffffffffffaaaaaaaa0000000000000000fffffffffffffffffafafafaaaaaaaaaffffffffffffffff00000000ffffffff
  | 2, 14 => 0xf0f0f0f0f0f0f0f000000000f0f0f0f0ffffffffffffffffeaeaeaeaeaeaeaeaf0f0f000f0f0f000f0f00000f0f00000ccccccccffffffffccccccccccccccccfff0fff0aaa0aaa0fff0fff0aaa0aaa0000000ff000000ff0000ffff0000ffff33333333333333332222222222222222fcfcfcfc00000000fcfcfcfc00000000
  | 2, 15 => 0xf000f000f000f000f000f000f000ffffffffffcfcfcfcfffffffffcfcfcfccccccccc88888888cccccccc88888888ff00ff00ff00ff00ff00ff00ffffffffffffffffeaeaeaeaffffffffeaeaeaeaf0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffccccccccffffccccccccccccfffffffffafafafafffffffffafafafa
  | 3, 0 => 0xc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0ccccccccccccffffccccccccccccffffcfcfcfcfcfcfcfcfccccccccccccccccccccccccc8c8c8c8ccccccccc8c8c8c8f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a000000000cccccccc00000000ccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa
  | 3, 1 => 0xf0f0f0f0fffffffff0f0f0f0fffffffffffffffffafafafaffffffffaaaaaaaaffffffffffff0000cccccccccccc0000fffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffff00000000000000000f0f0f0f0f0f0f0fffffffffeeeeeeeeccccccccccccccccffffffffaaaaaaaaffffaaaaaaaaaaaa
  | 3, 2 => 0xf0f0f0f0f0f00000f0f00000f0f00000ffffffffffffffff0000000055555555aaaaaaaaaaaaaaaaafafafafafafafafffffffffe0e0e0e0ffffffffe0e0e0e00000000000ff00ff0000000000ff00ffffffffffffffffffe0e0e0e0e0e0e0e0abababababababababababababababab00000000333333330000000033333333
  | 3, 3 => 0xfffffffffffffffffffff0f0fffff0f0f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcfffffffff0f0f0f0fff0fff0f0f0f0f0cccfcccfcccfcccfcccfcccfcccfcccf33303330333033303330333033303330ffffffffffffaaaaffffffffffffaaaa00ff00ff00ff00ff00ff00ff0000000000000000333333333333333333333333
  | 3, 4 => 0xffffffff0f0f0000ffffffff0f0f0000ffffffffffffffffffccffccffccffccaaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffffffffffffffffffffcccccccccccc0000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00ffffffffffffffffeeaaeeaaeeaaeeaa
  | 3, 5 => 0xffffffffff000000ffffffffff0000000f0f0f0f000000000f0f0f0f00000000ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fffcfffcfffcfffcfffcfffcfffcfffc00ff00ff0000000000ff00ff00000000fffffffff0f0f0f0fffffffff0f00000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3
  | 3, 6 => 0x33330000333300003333000033330000fff0fff0fff0fff0ff00ff00ff00ff00ffffff00ffff0000ffffff00ffff00000000000000000000f0f0f0f0f0f0f0f0ffffffffccccccccffffffff00000000ffffffffffffffffffaaffaaffaaffaaffffffffffffffffc0c0c0c0c0c0c0c00000000000000000ffffffff00000000
  | 3, 7 => 0xf0f0f0f0f0f0f0f0000000000000000ffffeeeeffffeeeeffffeeeeffffeeeeffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffffffff000000ff000000ffffffffffffffffffffffffff00ff000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 3, 8 => 0xff00ff00ff00ff0000000000000000fffffffff000f000fffffffff000f0000000000000000000ff00ff00ff00ff00ffffffffcc00cc00ffffffffcc00cc00fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffffffffcccc0000cccc0000fffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00
  | 3, 9 => 0xfffffffffffffffff0f0f0f00000000033333333333333330000000000000000ffffffffffffffffffffffffffff000000ff000000ff000000ff000000ff0000fff0fff0ff00ff00fff0fff0ff00ff00fffffff0fffffff0fffffff0fffffff00000ffff0000ffff0000000000000000ffffffffffffff00ffffffffffffff00
  | 3, 10 => 0xfffffffff0f0f0f0ffffffff00000000ffffffffc0c0c0c0ffffffffc0c0c0c0fefefefefefefefefefefefefefefefe0f000f000f000f000f000f000f000f00ffffffffffffffffffffaaaaffffaaaafffffffffffffffff000f000f000f00000f000f000f000f000f000f000f000f0fffffffffffffffffff0fff0fff0fff0
  | 3, 11 => 0x30303030303030303030303030303030fffffffffffffffffafafafafafafafaffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1028120040401c02004018180a0440180802004
  | 5, 0, 0 => 0x600e0a0d001400070d004400050004c3e0a078014001e09840140f50000c0e1d0080140013090281e1c50004c240a0d811400030d0043200500060140c0b801400130803c2c0050004c200a0a8014001308028280050004c240a0883d400100503c1c0050000c1a0c008014000b0181c02005
  | 5, 0, 1 => 0x4c600a07801400120503c080e50000c0e2f0d0014001317048140f50000c0e1a168014062c158a836046000a4500a0781140003138284c0050004c140f020954001308028360050000c4606078714000303828480050000c46060d8114000301028360050000c441100801400030380442005
  | 5, 0, 2 => 0x4c70120503d40003038dc6c0450000c0e35008014001e0181c340150002c0e0a048014000311014080050000c0e340080140003038cc020050004c6412050114000803828360050004c240f0205940003110c4020050004c240a0a811400130902808145
  | 6, 0, 0 => 0xc0e0c0d00400c000188c441b020018001e018881e040b30000612050a808146000b80622050f400c00098b80e0a0d8018001e0188814040a30000630050a81e0060000c440a078f000c0001888140f0e00180003038283409003000262e0503c320060004c720f0205800c000181c761a07801800030503c383a00300026390505408006
  | 6, 0, 1 => 0x7826390503c08c00018c8240a15011800031102836042230000e430603c080060000c440a210f400c000183022010c80180003110288204003000140f020e8400060000c0e2f060c400c00019000e0a0d0018000303844023f00300006231103c380060000c0e1a0d85800c0001848540f020598000311028621b0030000622050f808006
  | 6, 0, 2 => 0xc440a2601000c000188814042580180003110289404003000060a06098920060004c90070503c00c00118881e041000180029038288e0f0230003c0303828341b6000b806220506c00c000181c1817008018000303828681b00300006220503c8c0060000c0e0a1986c00c0001888144502001800220503c0820003000262e160281e006
  | 6, 0, 3 => 0xc0e0a1a86c00c0017088140f100018000311028a80f00300006221e8102c0060000c0e0c1b01000c000f00ca60a0781180003038683601003000060a0603c085260001c18110088000c000980c240a0781180003038c4340100300026070503ca2006001409e100503c00c0003828184e1000180013090281e040030000622078109a006
  | 6, 0, 4 => 0x1c145e0781000c000f00c440a2e8118000303828aa11003000062205170080060000cb6070605800c0001888140f2d0018001803828181100300006222c83c085860000c44110785800c00018e0240a1503d8004801888140f00300006220515c080060000c440a0885000c031601c560c0d811c005603828aa040030003c030383062016
  | 6, 0, 5 => 0x4c5c070503c00c0001888141c0a001800031106c08160030002639050441e006000780622050f408c0001834140c0d801800033208814110030009e63160281e0460013c06070513800c000580c0e0a0d8018000303828186200300c0e0a15044c20070000c0e0c0098000c0001888140f288018000311888ae0400300c0e0a1517c08007
  | 6, 0, 6 => 0xc202a0785800c00098e4141b02001800030802854140030000622349a0080060000c240a150441ec000181c340f0b0018000311028620f0030003c032d81c140c60004c5c073383c00c000f00c440a0883d800030382834140030000622078702c0060000c0e660781000c000181c5436020018000705030ca200030009e030384402006
  | 6, 0, 7 => 0x7806220503c38c001103c0816100018006e368281e04003000062205044d60060000c240a1506c08c000004c240a07811400000181c34010028005c030503c740060000c0e0a1983c00c0011028081410001800030506836190030003c0311028360460004c720a0787000c0001888146c020018005611028d6040030000622051a808006
  | 6, 0, 8 => 0xb806231103c00c000188836010200180607158a836040038a4062c050a8360470004c522c0503c08c000f00c200a1503d80003110281e73003000060705074360060000c140c3901000c000181ce20f0200180003118181e04003000e0223783c08006000780607050681ec0001848142a078718001e01990140c1330005c03110281e006
  | 6, 0, 9 => 0x1c141a0d88000c000980c200a0780180012050a81e041030000607050f4f00060000c0e2a0880400c000181c141a3580180003038681e010030003c220503c082060000c440a07810eec000183062010c801800033b028541100300006220503cea0060000ce8070503000c000187c142a0780180003038c4023f0030000622051081e006
  | 6, 0, 10 => 0x4c5c100503c00c000182808141d0018004f14a04140f023000062705200080060000c442b0781000c000188814043f8018000311028fc04003000067d0503c08006001b8440a0781000c000181c143d3a8018000311028f80f0030000622051ec08006018b0562a0781000e003d028180f020018000311028223d0030000679050f408006
  | 6, 0, 11 => 0x4c5c070505000c000188814110d801800030382818860030000e0c18804400060000c440f0205800c000181c141b1080180003110287a1c0030002685038281e0060000c44840503c00c00018881415020018000b0181c140f00300026830503c080060000c440a0205000c000183c08161d0018002e038281e0e0030000e0c08a0840006
  | 6, 0, 12 => 0xc0e0c2705800c00110287a041000180607050a8228d00380006071d868360060001c140c4622c00c130181cce8a02001c001e018281e041d300006070503008896000600e0a060c400c000181c14880200180003438881411003000262e0383c2c006000a5060a1503c08c000188c44040a00180003110282268003000262e038282a006
  | 6, 0, 13 => 0x16c0e0a0608000c0014888140f022518002e01888141400300006070624c020060000c0e0c4900400c000f04c5c070503d8000311029220f003000440a0883c400060000c500a0781000c002400c0e0c0080180003480281e040030010a03110281e0060000c0e0c078111ec00018881404470018001e01888140f02300006220506c38006
  | 6, 0, 14 => 0x88141b0208000c0027a600e0a07801800031103c02040030009e97038281e0060000c0c220506c08c003801d2c0c0d8118002e018881e160030000e0a06254080060000c142a078104ac13018b0ce0f02001c004f0181c62010030003c03118881e046001405c220503c00c0001840142a0d8018000009840140f002800060705068d0006
  | 6, 0, 15 => 0xc449e0781000c0001a74440f02001800030399c6e0f0e30000e0a0d03c400060000c4e070504400c004e00c0e0c0080180064050304c20003000060705068364460000c440a4d81000c000f00c0e0c08805800220503c3820003000262e1c8281e0060000c0e671b86c08c000181c140f0226985c0303829320f0038000606110281e1c6
  | 6, 1, 0 => 0xc0e0a0d12c00c2e3701c142a07801c0003518301e040030000640050302e0060000c143d020e800c000188814045100180003110281ea10030009e032d81c140060004c5c220503c00c0001888145d0200180007050301e045030005c0309028540f600040142a0788000c002813c240a0781193e6e03828540f0038003c2e01888140f6
  | 6, 1, 1 => 0xc440a07aa000c000188c441107801800030506c083a0030009e03320284c006000e4140f0203800c0001a9c0e0a060018000303830622d0030000623110f4080060000c0e2a1880400c0001888140f53001800030382834010030000622020502c0060000c440a5281000c000188814110780180003050441e3a00300006225203c08006
  | 6, 1, 2 => 0x311028360400300026390501028006
  | 7, 0, 0 => 0x780607588281e0470000c0e0a0604412007000b8062c050301eb070000c440a078f40800700078060705030225d7000b8140c07864400070013d5e070503c080070000c0e0a062b81e007001595a0705030080070013c06070503d500070001c14ac07810400070000c140c2a03c320070012006070503c7e0070000c0e0a5581028aa70001c142a0d810400070000c0e0a062a41e007
  | 7, 0, 1 => 0x780607050301eb670000006220503c38006002d40607050301e0070000c0e0a2e0107e007000b80e0a0606c400070000c0e0a079687e0070000c0eab078102caa70000c140c08850320070007806070503c08b470000c0e0a06150360070000c440a07810009470000c0e0a062cc360070001c140c07811640070000c0e59078107e5870000c0e11078fc2c007000b806070603c02007
  | 7, 0, 2 => 0xc0e0a060117a0070013c06070503c780070000c700709028180f7000000664050304c0060000c0e0a0603d4c0070000cb20c07810325870000c181107858320070000c0e0a5e0441e0070000c0e0a062ec1e0070013c0e0a5d0f408007002e406070503c080070000c0e0a0606d700070000c0e0a062dc0800700078060705174083f700120060a0603c320070001c142a0787040007
  | 7, 0, 3 => 0xcb607050301e00700078060a06174081970000d020a1503c080070000c0e0c0886c2c0070000c0e67060441e0070000c140c2e010320070000c0e0a078fca2007001c0060706044d00070000c140c0796832007000789e0303828081470000c140c088657c0070000c14040a0fc320070012006070503036007000000607050681e006001400610050301e0070000d5a070503022007
  | 7, 0, 4 => 0x610050a81e0060000c800705030220070000cc807050447e00700120060705030d00070000c0e0a0624c360070000c0e0a1e811880070000c0e0a06248360070007806c303828180f70000c14c20781032007000780607053041e047000789e030383c081670000c0e0a063001e0070013c5c03038287a007000785c0303828540f70000c1e041f858320070001c140f020817e007
  | 7, 0, 5 => 0xc0e0a0606ca20070001c140c07b1c400070000c0e0a0e0507e0070001c180f4101040007000b0142a0781040007003180e0a07810400070000c0e0c078118a00700078060705030087f70013c0607050c4360070000c0e1b020fc2c007000b80622050301e0070013c0607050f808007000b80681050301e0070013c0e0a5d0441e0070000c140c07864a20070001c140c0212c40007
  | 7, 0, 6 => 0xc0e0a5e06c080070000c0e0f0e0fc2c0070000c0e0a1503d420070001c14cd0603c400070000d98cb03828180070000c140c07b28320070000cc80a06044320070013c066405200080070000d92220503c08007000780607158301e0470980c0e0a1b83c080080004c5c07050a81e0070000c0e0a06170380070000c0e0a640a8220070000c0e0a15174080070000c0e0c1d83c38007
  | 7, 0, 7 => 0x13c0607051087a0070000c0e670606c080070000c0ed1050301e0070013c060705104080070000c0e0a680301e0070000c440a0d83c080070000c0e0a07a99880070001c140c6783c400070000c140c0e050320070000c0e0a063381e007000780607050441e3f7000b8060705030ba007002140607158301e0070000c0e0a0883d8800700028180f5b064400070000c181b0205832007
  | 7, 0, 8 => 0x4c5c03038281e0070000c180f0e058320070000c0e0a5e03c380070000c0e69340107e0070000c0e670622808007000b806070535c1e0070000c0e0a150f4080070000c14d30883c320070000c440a07810005870000c0e0c07b582c0070000c0e0a6ab50380070000c0e0a1883c7e0070013c06070506c0844700000440a07810400060000c0e0a69810280070013c06d20383c08007
  | 7, 0, 9 => 0xc0ea41503c080070001c140c2a03c400070000c0e0a6d0102800700141060a0603c080070013c0e0a5d06c080070000c0e0a6c810280070001c140c5983c400070000c0ed3078102c0070000c440a079a008007001409e390503c080070013c0e0a078104000700078060a060441e19700078060742028180f7000a40e2b0603c089470000c0e0a6c0301e0070000c0e0c188ec36007
  | 7, 0, 10 => 0xd92e10606c080070000c0e0a06011c000700078060705030221b7001c006220503c080070000c0e0a062a5be0070000c140c1883c32007000b80639050a81e0070013c06070503c8c007000b80607050307a0070000c0e0c0d8702c0070000c0e670603c380070007806076f3741e047003700e0a0603c080070013c060705114080070021406070503028007000b80e0a07881b6007
  | 7, 0, 11 => 0xc0e1005030280070000c0e0a0638c36007000b80607520301e00700078060a078107e1970021406070603c2c0070000d0e220503c080070001c140c08850400070000c0ed9078102c0070001c140c07ae040007001580e0a358107e0070000c0e1205030220f70000c140f02065880070000cd20c34010320070000c0e0a350107e0070000dc40a1503c080070013c5c030503c32007
  | 7, 0, 12 => 0x1c181107858400070007806070503022687003a00607050301e0070000c0e0a0d81188007000a40e0a06010289470013c5c0303828360070000c0e2a020502c007000b8060705031ce0070000c0e0a1529408007001200e0a0603c4000700270060705030360070000c0e0a730441e0070013c0e0a5d03c3800700394060705010280070000c0e0a360107e007003900607050301e007
  | 7, 0, 13 => 0xc440a07810004470000c0e0a7583c080070001c140c07968400070000c0e0a07811d40070001c14040a0fc40007003940607078102c00700158140c35810320070000c0e100603c2c0070000c140c350103200700158060706004080070000d92e10603c380070000c440a078102c0070000c0ee90503c080070007806070506c083f70000c0e0a06045be0070001cb20c0781040587
  | 7, 0, 14 => 0xdde0a150441e0070013c062205010280070000c0e69061a0380070000c0e0a07811dc0070000c0e0a089ac7e0070000c0eed0606c080070000c14d30d81032007003b006220503c080070018c062c050301e0470000c140c36010320070000c0e67150441e0070001c140c2e01040007000a40e0c078102c9470000c0e0a060c4d0007000b80607060502c007000b80607050314a007
  | 7, 0, 15 => 0x13c06f20503c080070000c0ef10606c080070013c0622078102c0070000c580a0601028b070000c0e0a06044c20070002818040a064400070000c44690503c0800700078060a0606c081970007806070503c383f70001c1e041f858400070000c58670603c080070000c0e0a0610408007000780e0a06174082070181c142a07a34080080000c0e0a07871880070000c0e0a063c036007
  | 7, 1, 0 => 0xc0e0a1503d50007000b8060705031f0007001580e0a061ac380070000c0e1205030360470013c06070513008007003dc0e0a06024080070013c060705010960070000c140c089ac320070001c14d56a010400070000c800a063d8080070000c14d307870320070013c060705128080070000c0e0a7a8441e0070000c0e0c07811e85870000c0e2a078118a007000b80607053cc1e007
  | 7, 1, 1 => 0x13c06fb0503c080070001cce0c07810400070007806070534c1e0470000df40705030220070000c0e0c0886c020070013c06070503d8e0070000c0e0a7306c08007001900e0a0604440007003e40607050301e007001c00e6f078107e0070000c0e0a061b0380070000c580c078102cb07000b806cb038281800700078060a0603c38197000301e040b064400070001c14bc0781040007
  | 7, 1, 2 => 0xc0e0a7303c38007000790a0303828180f7001c0de0c0781032007000780607053641e0470000c0e0a0603dfe0070000c0e671506c080070013c060a07ad8320070001c140c0e050400070000c0e0a079cc7e0070000dfc070503c080070013c0607053341e0070000c0e12050301e1c70000c0e0a0603dfa0070001c140c07881f80070000c0e0a15228080070001c181b0205840007
  | 7, 1, 3 => 0xc140c079cc320070000c0e0a0781206007000780e0a060441e207001c00e6f0606c080070000c0e0a060c4364470000c0e0a06098360070000c0e0a6a012040070001c180f0e058400070013c07010503c08007000780607050a8081470000c0e6715228080070000dde0a1506c080070040006220503c080070000c0e0a1503c780070000c0e1b008107e0070013c06070533c1e007
  | 7, 1, 4 => 0xc181b0081032007000785c0303828181470013c06071e8102c0070001c140c7183c400070007806071503c081670000c0e0a064181e0070000c0e0a064142800700079ca03038281e0470000c0e671503c380070000c440a06010280070000c0e0a0883d680070000d020a060102800700078060708028180f70000c0e0a078120800700325c20c078104000700078060705031220f7
  | 7, 1, 5 => 0xc440c078102c0070000c0e0a064241e0070000d020c078102c0070000c0e0a150f8080070001c140f0208188007000b80708050301e0070001cd20c34010400070000c0e0a078101c0070041c06070503c080070013c5c070503c400070013c0607051501e0070000dde0a1503c380070000c0e0a4b030360470013c0607052cc1e0070001c140c1883c400071480c58070503036048
  | 7, 1, 6 => 0xc0e0a06434360070013c060705044280070000c0e1f050301e0070013c06070503d700070000c0e0a06430360070000c0e0a0601096007000785c03038301e1670000c0e0a06128080070000c0e0a150c436007002145207050301e947000780e0a078107e207001c00e6f0603c380070000c0e0a0642c280070000c0e0c07c142c0070000de40a0603c080070000c0e0a0781214007
  | 7, 1, 7 => 0xc0e0a608441e0070013c06070883c2c0070000c0e0a890441e0070001c140c7803c400070000d620a07810320070000cec0705030220070000e2207050301e0070001c140c350104000700029a60f0206440007000b80607050307c0070013c9003038281e0070000c580a1503c08007000789e03110281e04700388140c0781220007002140607878301e0070000c0e0a0603e1c007
  | 7, 1, 8 => 0x4c060705054080070000c58671503c08007002e4dc070503c080070013c060705170080070000c0eb10506c08007000b8066405031000070004c060705010280070000c0e0c07812260070013c06070503cb400700000060a078107400600140720a061b0080070007806070603c020470001c140c36010400070000c0e0c0d8043800700078140c07810322070013c06072c83c08587
  | 7, 1, 9 => 0xc0e0c07812360070000c0e0a8d0301e0070000c4e070503c08007001c232070603c080070001c14040a081b60070001c240a0603c082070000c0e0a0d81168007000789e0303828ba0470000c140c40010920070000c142a07812300070000c140c8b810320070000c0e0a1506c08447000780e0a0606c082070000c0e0c8b0102c0070000c0f150503c080070000c140c0781228007
  | 7, 1, 10 => 0xb806d2038301e0070013c06070503ca20070001c140c089ac400070000c0f200606c080070013c060a02050320070001c14e60781040007001b80e0a078107e0070000d92077983c080070000006220503c080060000c0e0a5c0507e0070000c720a15010280070004c0607078102c0070000c0e0a0606d6c0070047c06078f0301e007000b806070503e3a0070000c0e0a0647028007
  | 7, 1, 11 => 0xc0e0a0603e480070000c0e0f5c0fc2c007018b00e2b0603c080080000c722a078102c0070040006070503c092370000e44070503c080070000c0e0c07c702c007000780e0a0603c382070001c140c6f810400070000c0e0a021fc7e0070000c0ea406010280070001c1e040b081b60070013cc6070503c08007000b8060705030364470000c0e0a908301e0070000c0eb10503c38007
  | 7, 1, 12 => 0x780728038301e047000780607050324e0f70001cce2a07810400070000c0e0a558441eaa70000c0e2b078107e0070000e4c07050301e007000b80607110281e007001405c39050301e0070013c060f02058320070000de40a07811880070000c15120781032007000b8060a1503c32007000b806070503db60070000c0e0a06494080070000c0e0a07871680070000c0e0a060c496007
  | 7, 1, 13 => 0xd860705030360070000e5a0a078107e007000b80607052b01e0070000c0e0a6086c080070013c06070d8102c0070000e580a078107e007000b80607050a8360070013c06073383c080070000c0e0a07cac7e00700000262e038281e006003bc142a07810400070000c0e0a064a808007000789e03038287a047001b8140c07810320070013c066403828220070000c0e0a0601252007
  | 7, 1, 14 => 0xc0e0a06068360070001c140c079cc400070000c0e0a06010964470000c0e0a060c4020070000c0e0c528102c0070001c140c079e0400070000c0e0a078125e0070000c560c07810320070000006231103c080060000cc80705031420070013c060705070280070001c140c08a30400070000e5c070603c08007000780622050301e0470001c140c1303c400070000c140c021fc32007
  | 7, 1, 15 => 0x13c0607050c41e0070000c0e0a06070fe0070013c06070538c1e007003dc060706004080070000c580a0781168007004c00607050301e0070001c181b00810400070013c06c97083c080070000c0ef10601096007000789e0303828220f70000c1411078fc320070000c0e840503c7e0070000c0e2b0606c080070013c06230383c080070000c0e0a6083c380070013c0607078702c007
  | 7, 2, 0 => 0xc0e0a07cd07e0070000c0e0a088681e0070000d9607060102c007000782603038281e0470001c153307810400070000c0e0a062a0280070000c0e0c7c0102c0070000d080a0603c32007000000607050309c0060000c0e2b0603c38007003b006079903c080070000c0e0a064c4080070000c0e0a15010960070013c0607349a008007000780607050301ea170000c0e0a0886c7e007
  | 7, 2, 1 => 0x7806070503d703f70013c0607053c01e0070007a6e03038281e047000780639050a81e0470013c0607051a808007000780607050307a0470000c0e0c07aa02c0070013c060a078126c007000780e0a0781040db7000780607050326a0f70000c140c0886c320070000c0e8405030360070014006220503c08007000b8060705030960070000c0e0a089a07e0070001d620a0781040007
  | 7, 2, 2 => 0xc140c089a0320070000c0e0c188ec1e0070000c0f390603c080070001c140c9c010400070013c0607051b0080070000d9807050301e00700000060706044020060001c140c07ad840007000789e030503c081970000c0e0a2383c080070000c580a6083c08007000b8062c050a81e0070000c0ede6e86c08007000b806c6038281e0070001c140f022d0400070013cac07051ac08007
  | 7, 2, 3 => 0xc0e0a0603e7c0070000c0e0a064f4080070000c0e0a060c4120070000c0e0a698441e0070000c0ede6e83c380070013c0e0a0205040007000a40e83050301e0470013c0607090281e047000600e0a0606c080070000c0e0c7b004080070001c140c07cf0400070001c140c07812769470000c0e0a060dc36047000789e0303828360470000c0e0a0603e740070000c141b020fc32007
  | 7, 2, 4 => 0x13c0e0f02058400070000c140f0e0fc320070001c15120781040007000b80e0a1503c400070000c0e0a0603e840070000c0e0a151501e007000005c03110281e00600078060706010281670013c060705044d60070000c0e0a0605c360070000c440a6a83c080070000c0e0a07812820070181c14961503c080080000c0e0a065001e00700120ac0705030d600700078073f050a81e047
  | 7, 2, 5 => 0x13c0622050f4080070001c140c021fc400070000c0e0a0d8707e0070000c0e0a15044280070000c0e0a0781188007002700607050301e0070000c0e675583c080070050c0607061a0080071700c0e0a1503c005880000c0e0a6c8441e0070000c0e0a060dc1e1c7000789e03038281e1c70030c0e0a0603c400070013c06070537c08007000a40681050301e0470001c14c10781040007
  | 7, 2, 6 => 0xa40e0a060441e9470000c140c078126c007001c09e073783c080070000c0e0a0d03c380070000c0e591503c085870000c0e2a0883c2c0070013c0607050981e0070021406070503c7e007005180607050301e0070000c0e0a060128a0070000c0f44050301e0070001c560c07810400070000c0e0c1886c2c007003940607050441e007001200607050a81e0070004c06390503c08007
  | 7, 2, 7 => 0xc0e0a4883c7e0070000c800705030620070000c0e0a06012900070001c1411078fc400070000c0e0a1517008007004b4140c07810400070013c06070503cf00070000c140c0d870320070000c0e0a020523a0070000c0e0a0651c080070007806220503c080070000c0e0a1503cb40071480c0e0a1506c080080004c52070503c080070027c0607050301e0070007806cb0382818047
  | 7, 2, 8 => 0x13c06790503c08007000a40e0a078107e9470000c0e0f024742c007000b80607050507e0070000c240a1503c0800700214060a0603c320070000c0ef10603c080070001c14ab0781040aa70000c0e0aa483c08007000780607050a8ba0470000da40706010280070000c0e0a6986c08007000b806072c8301e5870980c580a1503c080080013c06070503ce60070000c0e0a061381e007
  | 7, 2, 9 => 0x21406070503036007000785c0303828185d700028181107864400070001d080a0603c400070000c0e0a6c86c080070000c0e2205010280070000c0e0aa586c0800700140720a06010280070000c0e0a1503ca20070013c0607051081e0070000c142a02050320070000c0e0a02051b6007000b8060705030b80070000e94070503c080070013c06070d804080070013c0622050441e007
  | 7, 2, 10 => 0x4c06220503c080070000c0e22078102c00700140720c078102c007000a4140c0781032947000b8060a06050320070013c06070503cea0070000c540f02058320070000c0e0f02059b60070000c0f4d1503c080070001dbcdd07810400070000c0e0a6983c38007000b80607078fc2c0070000c580a060441eb070000c0e0a18868360070000c140c4883c320070000e980a1503c08007
  | 7, 2, 11 => 0xc0e0a0603c082570013c0e0aa783c08007000789e070503c082070000c0e2a0d8102c0070000c0e0aa703c08007000281e041f864400070013c06070503c087770000c0e0a6c83c380070039406070506c08007000b8060705355a80070000c0e1005030360070000cc80705398220070000c0e0a06244360070000cc807050a8220070980c0e670503c080080001c140c0886c40007
  | 7, 2, 12 => 0xc0e0a0604518007000b80607338301e0070000c0e0a1b8a8360470001c141b020fc400070001c140c089a0400070001c155207810400070000c0e0c07bf42c0070013c06070503d6c0070000c0e0a15070280070000c440a060f4080070000c0e0c0d812a20070000c0e0a06051fe0070000c0e0f008107e0070000c0e0a0603ea0007000b8060c0785832007000b80607052f01e007
  | 7, 2, 13 => 0xc0f0f0603c38007001c00f540603c080070013c0607050447a007000780607050a8220f70000c180f008103200700078060705030621b70013c06220506c0800700079c80303828180f70000c0e2a078702c007000780607050307c0470000c0e0a0654c1e0071480c580a1503c080080039406070503c380073700c0e0a1503c080080000c0e0a0604492007000b806070606c2c007
  | 7, 2, 14 => 0x13c06220503c380070000c580a6c83c08007000b806c9708301e0070013c06c3038281e0070000c0e69151a0080070000c0e0aaa83c080070000c0e0a064301e0070000c440a060441e0070000c0e0a150c41e0070000d020a060441e00700078066405031000470001c14ba07811880070000c0e0a1b8a81e1c700028181b02064400070001c140f0e0fc400070013c5c07052e81e007
  | 7, 2, 15 => 0xd020a078107e0070007806d2038301e0470013c0f560503c080070013c060705010fe0070000c0e0a0631c2800700028180f0e064400070000c440a9903c080070013c0607051f8080070000c580a15010280070000d8c070501028007000a406220503c080070004cac070503c080070007806070503c091d70013cdc070503c080070013c0607051f01e0070013c0607051ec08007
  | 7, 3, 0 => 0x7806070503c08db70000c582a078102c0070000c0e0a66830280070000d8c07078102c0070013c06071583c08007001580e0a151ac080070000c0e0a151a8080070000c142a07812b0007000785c03038281e3f70001c14d30781040007000b806070503d880070000eae070503c080070000c0e0c07804380070000c0e0c0212c2c0070000c0e0a060451a007000b8060734830d0007
  | 7, 3, 1 => 0xb8060705030d40070001c14d90781040007000b8060a6983c320070000c0e0a0606cc00070000c0e0a0633c280070013c072d0503c080070000c140c07d6c320070000c0e0aad564080070000c0e0a151b008007000780607110281e04700078a039050301e0470000c0e0c07b1c2c0070000c140c5b050320070013c060a1e8103200700078060a1503c081970001c140c0d87040007
  | 7, 3, 2 => 0xc0e0c6783c2c0070057006070503c080070001c142a0205040007000b8060705030d80070000c0e0a60970080070000c0e0a2e8107e0070000c180f5b058320070000006220501028006000785c03050301e197000780607052b01e0470000c0ecd0603c2c0070004c0607050441e007000780607050a836047001585c0705030d6007002140e0a0603c400070000c0e0c00d6408007
  | 7, 3, 3 => 0x1c540f0205840007000b8060709028180f70013c060a0883c320070013c0607420281e007003940e0a0781040007000000622078102c006000785c0303828181b70001c200a0603c400070000c720a150441e0070000c0e0a15044d60070000c0e0a07d747e0070001c140c4883c400070000c0e0a07a847e0070000c0e0c1886c020070000c440a0606c080070001c141107881b6007
  | 7, 3, 4 => 0x13c060705044360070000c0e0a061ec080070000c440a0603c380070000c0e0a062e0280070000c0e0a07812c2007000b80607053981e0070000c0e0a062b94a0070000c0ea4060441e0070000c140c2e810320070000ec007050301e0070000c0e0a0657c1e0070013c0607050f438007000b80e0a0605040007000780607050a81e1c70000c0e0aaf0301e0070025c0607050301e007
  | 7, 3, 5 => 0xc156307810320070000c0ea4078107e0070000c0e0a060454a007000b80607338a81e0070000c0e0c07ae02c007001c00e6f1503c080070000c0e0c950102c0070013c440a07810400070004c060a078103200700120060705030280070000ec407050301e007000b8060705031be007000b80e0c07858400070000c0e0a1e8107e0070000c140c07a8432007002600607050301e007
  | 7, 3, 6 => 0x2140607050301f6a70000c0e0ab48301e0070001c140c07812d1677000b0140c0781040b070000c140c1e810320070004c06070506c080070000c0e0a06168280070012006070603c2c007000b806ef050a81e007000281e040c881b60070013c060705044d00070000c140c07d9832007005940607050301e0070000c0e0a06046c8007001c0060706170080070000c0e0a0606d42007
  | 7, 3, 7 => 0xc0e2a0d804080070015806220503c080070000c0e040a0fc2c0070000d480c07810320070000026390503c080060000c0e0a528107e00700078062c050a81e0470007806c6038281e0470001c141b02081b60070000c0e0a4c83c08007001c05c07378301e0070000c0e0a1503ce60070000c0e0a07db07e00700078060705030084b70001c180f00810400070000dc20c07812d6007
  | 7, 3, 8 => 0xc0e0a062edf00070000c440a07810012370000d9607050302200700078060705334180f700078060706174081670001c140c07812de0070000c0e0a06045f00070000c0e0a06050a20070000c140c07db8320070004c06070503c380070013c060a0d810320070000c0e0c0d8105a0070000c0f6d050301e0070000c0e0a0dae07e0070000c720a1506c080070000c0e0c079682c007
  | 7, 3, 9 => 0xc0e0a06052e20070000c440a07810280070013c060a07870320070000c0e0a3d811880070000c0e0c07858a20070000c720a1503c38007000780607050319e0f70000c0e0a060f4380070000c18040a058320070000c0e0a5e01028007001400612050301e0470000c140c52810320070001c140f0e081b6007000b806070606c0200700078060a0603d6c1970013c0e0ab803c08007
  | 7, 3, 10 => 0x612050a81e04600088140c07810400070013c0607050111c00700204140c07810400070000c0f3906010280070000cc807060442c0070001c140cba010400070013c06070506c380070000c0f73050301e0070000c0ebc078102c0070000c140c07812e400700120066403828180070013c0e0a1e810400070000c0e670601028007000780e0a1503c08207000003c03110281e046
  | 7, 3, 11 => 0x13d0a03038281e0070013c0e0a5d010280070000c0e0a0603e68007000785c07050301e2070027cdc07050301e0070000c0e0a065d81e00700078060705030a80f70000c0e0a07aa07e0070000e5a0aba83c080070000c0e0a064e8280070000c14f3078103200700078060705031660f7000600e0a0603c080070001c140c07c14400070000006070506836006000b80607588281e007
  | 7, 3, 12 => 0xc0f7c0603c080070000c0e0c8686c02007005ec0607050301e00700078060705030221470000c44590503c080070000c0e0c0081096007000780607050301eb870000c157a07810320070000ef2070503008007005e006070533c1e007003940e0a07811880070000c0e0c0e0502c0070004c062c0503c080070000c0e0a2a83c080070001c140f02082ee007000b806070503d68007
  | 7, 3, 13 => 0x13c52070503c089470013c5c030382828007000780607060441e1670001c140c07881160070001c140c2e810400070000c0e0a060c4280070013c0607080281e0070000c0edd07812fe0070000c140c07aa03200700078900303828180f7005f806220503c0800700120060705032fa0070013c0607052441e0070013c0eba078102c0070013c0e0a0883c400070000c64070503008007
  | 7, 3, 14 => 0x13c5c030383c2c007000b80607054481e0070004c0e0a07810400070000c0e0a15010fe0070000c0e0c1883c2c00700078060705030b80470001c140c460130400700078060705010283f70000c0e0a0603f020070001c140c07a8440007001b80e0a1503c08007001409e2e038281e0070000c0e0a02051880070000c0e0a078f07e0070001c140c07e00400070181c142a0798408008
  | 7, 3, 15 => 0xe4142a07810400070000c0e30050301e00700078060a06010281970001c140c1e810400070001c140c07c70400070000c140c078f0320070000c0e2b1503c08007000a4062c050a81e0470000c0e0ac183c38007000b8dc07050301e0070000c14d30205032007000780607078107e1670000cc8220503c080070000c0e0f02059880070000d96070503038007000b80607053041e007
  | 7, 4, 0 => 0x1d480c0781040007000b80607158301e0070000c0e0a0883e3a007000b8065b03828180070013c0607078040800700078060705355a80470000da60f02058320070013c062c0503c08b070000c0e0a1886c7e0070000e5a0a1503c080070013c140f02064400070000c0e0a1f0107e007000780607050301e5170000c0e22050f4080070001c140f5c0fc40007000b8060705030fe007
  | 7, 4, 1 => 0xc0e2f0606c080070000c0e0a73010280070000c140c1f01032007005f80607050f4080070000c0f49078102c007000b8072d050301e0070000c0e0ac28107e00700078066403828181170000c0e0a188681e0070000da407060441e0070013c0e0a0d810400070000c0e0a6d03c080070000c0e12050300814700078060c078102c197000780607052f01e047000b806070503308007
  | 7, 4, 2 => 0xc0e22050441e0070001c140c528104000700140720a060441e007000b80607052ac1eaa70000c0e120603c081670000f1007050301e0070000cc80705030620070000c142a0883c320070000c0e0a0883db60070000c0e84050a81e0070000c140c1886c320070000c0e0a15054080070007806070606c081670001c140fc3810400070000c0e0a0661808007000780607338301e047
  | 7, 4, 3 => 0xb8060705033120070013c060a0781074007001c00e960603c08007000789e07052e81e0470000c0e0c07812a20070000c0e6715010280070000c0e0a15044360070013c06070526c080070000c0e0a0d8107e4470000c0ee6078102c0070013c0e0a0787040007000000607060c4020060000c0e0a0d06c1e00700120060705030d600700078060705030381470001c18040a05840007
  | 7, 4, 4 => 0x1c140c7c010400070013c06074f03c080070000c0e0a15044d00070000c140c0d810324470013c06810503c0800700078060705031c60f70000c0e0a7586c080070000c0e0a060f8380070001c14f307810400070000c0c220503c080070007806c9708301e0470000c0e0a0781314aa7000b806076f3741e0070000dde0a15010280070007806070603c381670000c0e0c6f8102c007
  | 7, 4, 5 => 0xda4070606c080070000c0e0a06634080070000c0e0a06010fe4b70007806070503c08c4700078060734830d0047000789e2e0181c140f70000c0e0a061e0280070063006220503c080070000c0e0ac583c080070032c0e0a06010400070000c64070902818047000b8060a078fc320070000c0e0a0d8123a0070000dde2a078102c0070013c06070503e0a00700078060705030620f7
  | 7, 4, 6 => 0xc0e220506c0800700140720a0606c080070000c0e0a078723a0070000c14ac07810320070000c440a07810400070000c142a0d810320070000c0e0a0d811b60070007a8c0303828180f70000c0e0c079e02c007000b806070506c7e0070001c140c07aa0400070001c140c35813200070001c158f07811b60070000c46220503c08007006380607050301e0070000cc80a0620038007
  | 7, 4, 7 => 0x13c06070503d420070000c0e0a5606c080070000c140c0781230b070000c0e0a0603f2a00700078060705030d80470000da4070603c38007006500607050301e0070001cde0c07813260070000c0e0a066481e0070000c0e0a0603f220070000c440a079ac0800700078ac0705030d604700078060705031e00f70013c0607051740800700078060a6983c081970000c0e671b83c08007
  | 7, 4, 8 => 0xd8c07050441e007000000622050f4080060000c0e220503c3800700140720a0603c380070000c0e0a6c9b0080070000c0e0a06013300070000c142a07870320070000c0e0a07871b6007001b992070603c080070013c06231103c080070000d020acb83c080070000c0e0a0603f2c0070000c0e0a0604496007000b8060a0606c320070013c06070501144007000780607050324e5d7
  | 7, 4, 9 => 0xc7007050301e007006680610050301e00700078060705030226b70000c0e0a062d8280070000c0e0a0212c7e007000780607053981e0470013c06070503e380070000c0e0a5603c380070000c0e0a1506c380070000c0e0a02051680070000c0e0c07813320070000c0e0a0603cc0007000b80610050a81e007000780e0a06010282070000c580a150441e0070001c140c078f040007
  | 7, 4, 10 => 0x1c140c1886c40007000000622050441e006000780607338a81e0470001c140c1f010400070000c0e0c07ad82c0070000c440a3783c0800700388142a07810400070000c0e0a060c4d60070013c06075203c080070000c0e0c1883c020070000c0e0f022d02c007002140607050a81e007000b806070534c1e007000780e0c078102c2070000c0e0a06013360070000d060a1503c08007
  | 7, 4, 11 => 0x13c060705294080070000c0e0a890102800700190140c400104000700078e007378301e047000b80607050a828007000780607050304c0f700000065b03828180060000f3e0a1503c080070000c159e07810320070000c0f9d0503c080070007806ef050a81e0470000c0e0a152441e007000b80607053641e0070001c142a0883c400070000c140c0212c320070000c0e0a0667008007
  | 7, 4, 12 => 0xc0f12078102c007000b806071503c2c0070001f440c07813420070001c140f0247440007000b9ca03038281e0070000c580a1506c080070000c0e0a066801e0070000d8c070506c080070004c5c07050301e0070013c06070503d4c0070000c0e0a64030220070000d860705030280070000c58220503c080070000c0e0a60810280070013c0607020502c007000a40e0a1503c08947
  | 7, 4, 13 => 0xc0e0a66830360070000c0e0a0668c08007000b80607878301e0070000c0e0a2a03c7e0070007806070606c020470000c0e0a06070960070001c140c0d810404470004c06070503c08007003480e0c0781040007001580e0a06024080070000c440a5583c080070000cec0a1503c08007000b85207050301e9470000d86070603c2c0070000c0e0a06011440070000c0ec1078102c007
  | 7, 4, 14 => 0x1c440a07810400070000c0e0a0633c360070013c06cb03828080070000c580a1503c3800700028540f02064400070000d8c070503c380070013c0607053e0080070069c06070503c080070000c0fa606004080070000c0e0a0603f4a0070000c0e0a0603ecc0070000c44de0503c08007000e4140c07813480070000c140c0dad832007000b80e0a078fc400070000c0e0ab183c08007
  | 7, 4, 15 => 0x6220506c08006006a406070503c080070004c06073383c080070000c0e0ad403c080070000c440a07811880070000c0e0a088507e0070013c5c03110281e007004dc06070503c080070000c0e2a0780408007
  | 8, 0, 0 => 0x60706010281600380000030382818a502001c004f0181c140f1e8100100001bbc0e0a0603c38008001c00e0a0603c0820004000004f0181c141b02001c000303828180f02124010002780c0e0a07811880080000c0e0a062301e04004000000303a90180f02001c002e0181c140c07801610000181c140c07812d00080001c140c079a008200040005c033201c140c0780200003038301e041f858010002780c0e0a7083c08008
  | 8, 0, 1 => 0x60705031f0040038000607050303604258020000303828180f46810010000000c0e0a7983c080070000c0e67050a81e04004000060705030220f002aa0000303eac140c0781001000018b00e0a5e03c080080001c140c078104000224000060a0603c0819ac00200007050301e040b080010000181c140c0781354008000b80607050301f7d004000060705550180f02002000002780c0e0a0787000e002780c0e0a0781000948
  | 8, 0, 2 => 0xc0e0a1503c08200040003c0303828180f020fe000560181c140c02050010000181c140c07811880080013c5c0303828180f0040000e0a062e81e04100020001e1480c0e0a0603c090000000c0e0a0603d50007000780607050301e8002400006071c82818040a00200003d681c140c07810010000181c15ac0603c080080000c0e0a0603c091800400000036581c140c02001c004f0181c142a0781001000039a4140c0781040008
  | 8, 0, 3 => 0xc0e0a0603c097f004000001e0181c140c02051c000303b7814ab07810010002780c0e0a0d83c080080013c0607053741e040040005c0303828180f35802000000181c140c078f000e001700c0e0a0603c40008003bc0e0a0603c0820004000ac03038301e040b0020004f01b240e0a07810010000181c142a079ac08008000b80607050301e19004000060705030360102002000851480c0e0a0603c010000181c720c078102c008
  | 8, 0, 4 => 0x14006070503c083f004000e04f0181c140f02002000036481c140c2e010010000181c146f1503c08008000000607050307c04003800e00303964180f020020004f0181c140f3401001000d780c0e0a0603c080080000c0e0a0603c0964004000001e0181c180f02059c00030382818a507810010002780c0e0a07810005880000c0e0a0603c09ae004000a00303828181107802000002781c140f0208000e001700c0e0a0603da8008
  | 8, 0, 5 => 0x140060a0603c081900400006cb03828180f020020000303964180f0205801000018b00e0a1503c080080000c0e0a063e01e040040000607053541811078020002e0181c146f0603c010000000cc80a0620008007000b80607050319e0f0040000607050301fb1020020001e01ec00e0a0603c090002b00cc8070503008008000b80607050301e00b54000000303828541107801c000303964140c02050010000000c0e0a060c436007
  | 8, 0, 6 => 0xc0e0a6a83c083f004001d84f0181c140f02002000000181c140c0d81088e002800c0e0a0606c080080000cc80705030081400400000036901c180f02001c000303829562a07810010001700c5807050301e0080000c0fb2050301e1c0040009e03038281e04001120001e0181c720a0603c090000181c140c07813200080000006070503c091d0038009e03038281e040b0020000303828181b04810010003180c0e0a0603c08008
  | 8, 0, 7 => 0x78060705030220f004000902e0181c140c0780200003038301e040b00161000019900e0c078102c008000b80607052ac180f004000000303888140f02001c0000280e4140c0781000e00d980c0e0a0603c080080013c0607348281e040040000003050a81e040c801c00000181c140f0236c00e000181dbc0a1503c080080000c0e0aad0303604004000002e0181c140f1f801c001e2b00c0e0a0603c090000181c140c0205000b08
  | 8, 0, 8 => 0xc0e0a1503c08004a4000002e0181c140c0d801c000303829aa0c0d810010000181c140c07813140080001c140c0781040005540003c0303828180f020520001e0181c140cda03c090001700c0e0a708301e0080013c0607052e81e04004000002e01828180f0c801c002e0181dbc0a0603c010000000c0e0a5603c080070000c14d50603c0819004000000303828541b02001c001e0181e7e0a0603c090002800c0e0a0603c38008
  | 8, 0, 9 => 0xc0fb6050301e040040010a0303828180f0e0020001e0181cb20a0603c090000f00c140c07810320080000c0e0a060c4360f004002004f0181c140f020020000303829aa0c07870010001700c0e0a0603c00948000b80607050301e5100400007b503828180f020020004f01bbc0e0a07810010000000c0e0a1503c380070001c140c078104110004000060758828180f020020001e0181c140f020fc01000019000e0a0606c08008
  | 8, 0, 10 => 0xe9807050301e04004000000316028540f02001c000001b180e0a0781000e002780c0e0c078102c0080000c0e0a890301e040040005c0303828182a07802000030382818040a064010000000c0e0a06010960070000c0e12050301e04004002860303828180f02002000560181c140c35810010002780c0e0a06010280080000c0e0a0603c093b004001d80303828180f02002000030382818040a6dc010002800c580a0603c08008
  | 8, 0, 11 => 0xa4060705030220f0040000607050a8360f020020002e01b240e0a0603c010000000c0e0a0633c1e0070000c0fa605030360400400006070603c0816100020000001828180f5b06400e000000c0e0a668301e0070000d9207050a81e04004000a007050301e041000200003038301e040b064010000181c140c02050400080000c0e0a0603c09a40040003c033201c140c0781200003038281e041fee0010000000c0e0a0603d8e007
  | 8, 0, 12 => 0xd92076f0301e04004000000303828185407801c000705354180f02080010000181c142a079a00800800000060705031660f003800e003039bc180f0200200003038292c0c07810010001700c0e0a0606c1e008000b8060705031ba0f0040a4062c03828180f020024000303828540f02000b10008000c0e0a0603c080080000c0e0a060441e3f0040000007050a81e0410001c01b90181c140c07810010000000006220503c08006
  | 8, 0, 13 => 0x789e0303828180f024000000303964180f02161c00000181c18110785800e00018b00e0a0601028008001c05c0303828180f0040005203050301e040c802000002400c0e0a0603c00e002780c0e0a0781000aa8000b80607050301e6800400000030382818110a001c00000181c140c07ae000e000181c15ba0603c08008001c00607050a81e040040005c0303828180f00162000001701c140c0788000e001480c0e0a078107e008
  | 8, 0, 14 => 0xc0e0a5583008140040003c0303828180f020660000303828181b020fc01000018b00e0c078102c0080000c0e0a0603c09020040000607050a81e0400112000000181c140c2e01000e000f01c140c07810400080000c0e0a0603c084b0040000607050301e04ac00200003038301e040b6a8010000000c0e0a0603cb4007000a4060705030360400400000030382808141f801c000303828181b40010010000181c142a078102c008
  | 8, 0, 15 => 0xc0eab0603c0816004000000303828180f28801c00290181c140c07870010000000c140c0205032007000b80607050301e0022400006076f02818040a0020000303828194f07810010000181cd20a1503c080080000c0e0a0603d001c0040003c0303828180f02082001bd0181c140c07810010000000c0e0f020fc2c007000b80607050301e160040000607056f0180f02002000000f00c0e0a0617408e000181f760a0603c08008
  | 8, 1, 0 => 0x6070606c081600380000030399c180f02001c00560181c140c0883c010000000cc80705030220070000c0e0a0603c096b0040000e0a0603c08200059e00003df01c140c0883c010000181c720a060441e008000b8060734828180f00400000030603c08160c801c00000181c14bc0781000e000181dbc0c078102c008000780607050301ed4024000000303829aad402001c000303828180f0e0fc010000f00c0e0a0603cd6048
  | 8, 1, 1 => 0xc0f56050301e040040000003038301e1c0b001c001e0181c146f0603c090002b00c0e0a078107e008001b80607050301e04004000004f03829740f02001c0003038301e040b001290000181c14c80603c080080000d9207053041e04004000000303828181c0a001c0003e081c140c07810010001700c0e0a062e81e0080000c140c0781033c000400006070503008140025200003038281e041f8037f0002813c06070503c08008
  | 8, 1, 2 => 0x6070503c08c400380006071c828181b02002000000181cd20c3401000e000013c5c03038281e00700078062c03828180f024000ac03050301e040c8020004f0181c14d507810010000181c140c07f080800800000060705030620f00380006c9038301e0400162000000181c140c7183c00e000181c140c15010280080000c0e0a060102964004000000364b84180f02001c002e01bbc0e0a0603c0100000078060705030220f7
  | 8, 1, 3 => 0x60705031e00f00380006c90382818040a002000000181c140c3501000e000000c14d307810320070001c140c078107e200040000607050301e09020020001e0181c140c07974090000181cb20a060441e008000780607052ac180f024000e0036481c180f020020002903828180f02080010002b00c0e0a0606c080080001c140c07a0008200040000607060a81e040b002000000f00c0e0a078107ee000181c140f020507e008
  | 8, 1, 4 => 0xc0e0aad0301e0400400006c9038301e040b0020000303828183707810010000f13c06070503c080080000c0e590503c083f004000ac0303828180f0e0020004f01888140c07810010002b00c0e0a061a00800800000060705030d8040038003c0303829c20c07812000000f00c140c0781032e000181c15c30603c080080007806076f028180f024000060a0603c08140c802000002b01c140c3581000e000181c720a0603c38008
  | 8, 1, 5 => 0xe0c078102c200038000659050301e040c802000000181c140c089ac00e000181c181b078102c008000000607053981e04003800060705030220f002c20019a1700c0e0a0603c010003800c0e0c079a0080080000c140c0781032be004000066403828181107802000000382818040a08000e0001ab40e0a0603c0800800000060709028180f0238000fa2050301e0410002000000f00c0e0a0606c08e000181c140c0d81028008
  | 8, 1, 6 => 0xe007378301e04003800000303828182607801c000303829902a07810010003800c0e0c078102c0080000006ef050a81e040038003c030382b8a0c07812001c40181c140c07810010000181d480a0603c08008000000607338a81e0400380006072c828181b02002000032001c140c07810010003800c0e0a06010280080000cc8070503c083f004000001e0181c140c07871c00000181c140c6f81000e000181c140c0787028008
  | 8, 1, 7 => 0xc0e0c078102c00e3c000000303830360102001c00039681c140c0781001000e300c0e0a0603c080080000c0e0a0603c09930040000e39050301e0410002000033201c140c0d810010000000c0e0a0603ce6007000a4062c03828180f024000000303828180f3c001c00030382ae00c07810010000181cb20a0603c38008000b80607050301e005540000664050301e040c8020004f0181c140c1e810010000f00c0e0a060a81e048
  | 8, 1, 8 => 0x5e05c0303828180f0040009e030382a640f02002000000181d620a0781000e000f00c0e0a0606c1e0480013c5203038281e040040003c030382818dd078120000303828181107864010002780c0e0a07a0008008000b8060705478180f004003900303828180f02002000030382818ba0205001000019900e0a0603c380080013c060705030220f004000a00303828186c020020001e01b240e0a0603c090002b01c140c0781040008
  | 8, 1, 9 => 0x1c140c0781040db004000520303828180f02252000037781c140c02050010008f8b80607050301e0080000c0e0a1b8a81e04004000060a0603c081900726000000181c140c07ad800e000000c0e0a07811680070000c0e0c5d03c0816004000260303828180f020020000303828181107880010002800c0e0a1503c080080013c06070503c083f004000001e03828180f02081c000303e98140c078100100003828180f0205040008
  | 8, 1, 10 => 0x9e030383c081600380000030382a240f02001c00001700c0e0a1503c00e000181c14d51503c080080013c060705030360400400007ca03828180f02002000072c828180f02080010000181c140f358107e008000009e0303828081400380006ef038301e040b00200003038281e041f880010000f1c00607050301e0480013c060a0603c0819004000a02e0181c140c07802000030382818df07810010000f00c0e0a0603cd0048
  | 8, 1, 11 => 0xc0e0c0d83c0204004000c807050301e0410002000851700c0e0a0603c010000181c140c0d810400080013c0607050301e1c00400000030382818043f801c002e0181c14d50603c0100001828180f35810320080001c158f0603c0820004000006e03828180f02001c001e0181c140c078102d0000181c140c0d810320080000c140c0781032200040000607050301e61020020000001b0c0e0a0603c00e000000c0e0a6083c08007
  | 8, 1, 12 => 0x607050441e3f003801ee0303828181b020020001e0181c142a07810010001700c0e10050301e00800000072d050301e040038000607053cc180f020020000303828de0f020fc010000181c140c0db50080080000c580705030220f0040003c03039a4140c078120000303828180f0e064010000181c140c07811e80080001c140c0781040005840000003038ac180f02001c00037d01c140c07810010000181c140c0d9ac08008
  | 8, 1, 13 => 0x3880e0a0603c0820004000060a378301e040c802000036901c140c07810010000181c140c07b50380080013cac03038281e04004000062c038281e041f8020001e1700c0e0a0603c010002400c0e0a060441e0080000c0fa2050301e040040000607052ac1811078020000303a0c140c07810010000000c0e0a5583c08aa70000c0e0a0603cd61c0040003c030382818ba078120004f0181c720a07810010000181c140c0787040008
  | 8, 1, 14 => 0x120ac0303828180f0040000607050300814002aa000130181c142a0781001000018b0140c078103200800000060705030221b003800079f03828180f020020000303829560f020fc010000181c146f0606c080080007806ef03828180f0240009e03038281e040048e000000181dbcdd0781000e000181f960a0603c08008001c05207050301e04004000000305030220f0c801c000303b78140c0883c010000000c0e84050301e007
  | 8, 1, 15 => 0x13c0e0a0603c082000400000030382836041f801c00033b01c140c07810010000000c0e0a06044d00070000c0e0c078102c00554000060a558301e040c80200003038281811078012900001ec00e0a0603c080080000c0e0a378301e1c00400006070603c0816e60020000303828181b7b01001000018b00e0a0606c08008000003c4f0181c140f0238009e03038281e040a00200000018281e041f86400e000181dbc0a078107e008
  | 8, 2, 0 => 0xc0e0a060102800e74002fc4f0181c140f02002001cd0181c140c07810010000181c140f02081b60080000c0e0a70830360400400000030503036040c801c00000181c140f0e0fc00e000181dbc0a0606c080080001c140c0781041a10040009e0303964140f0200200003038281e041f80129000018b00e0a0603c380080001c140c0781032200040000607052ac181b02002000036f028180f02064010002780c0e220503c08008
  | 8, 2, 1 => 0x1400607050300814004000000303829a60f02001c004f019900e0a07810010000181fa00a0603c080080000c0e0a708301e1c0040000003050301e1c0c801c00030382819cf07810010000181dbc0a0603c38008000a40607050a81e040040000e0a0603da8041000200003050301e040c801290000181c140f020ff5c0080000e3207050301e040040000e0a0603cd604100020000303829560c07870010000181c140c150441e008
  | 8, 2, 2 => 0x607050a80814003800060705030221b078020000303b78140c1f0100100001a040e0a0603c08008000010a0303828180f003800000303829b20f02001c00500181c180f02058010001700c0e0a0603c7e0080001c140c4603c08200040000e0a0603c096810002000036481c140c0883c01000170a40607050301e0080000c0e0a060c4220f004000000303828181b0e001c002e0181c140c07a00010002780c0e0a0781000b08
  | 8, 2, 3 => 0xc0e0a0d83c083f0040005807050301e04100020017e0181c140c0781001000000a40e0a0603c08947000005c030382818140038000003038a81e040b001c000303829aa0c020500100003828180f020830400800001ca03038281e04003800000303840140c07801c000303829580c07810010000181c140c1506c0800800000060705031220f003800000705030220f10001c00036481c140f020fc0100003828de0c0781040008
  | 8, 2, 4 => 0xc0e0a067481e04004000060a0606c1e040c80200003038281e68020fc0100001b240e0a0606c08008000009e03110281e040038000e0a558301e0410002000af0181c140c07810010000181c158f0603c080080000c0e0a078107e002c4000002e0181c180f0b001c000303828182a07870010003800c0e0a060441e0080000c0ed50603c081600400000070503c083f10001c000364828180f02064010000181c180f0205ba2008
  | 8, 2, 5 => 0x13c06070503c0819004000060a0603cd0040c8020000003828181b0208000e0001f4c0e0a0603c380080000d9207050301e1c004000060705030620f0e0020018c2780c0e0a07810010000181c140c6e86c08008000780607050300814004000060a0603c081900162000000181c180f0081000e000000c580a0603c08b070001c14e10603c0820004000e003038281e041f80200000050301e040c88000e0003b78140c0781040008
  | 8, 2, 6 => 0xc0e0a078107e002240009e03038281e6b02002000037101c140c078100100003828180f02080009480000c0e0a0606c1e1c004000062c05030540f02002000030382818dd07870010000181c140c0d9a0080080000c0e0a078107e160040005c03038e4140c078020004f0181c140f02080010000f1400607050301e048001c0060a0603c081900400006070503c083fea0020001e0181c180f02058010002b00c0e0a1503c08008
  | 8, 2, 7 => 0xd922c050301e04004000e00303828180f0e00200003050301e040c800890000181c140c0dd6408008000009e03038287a040038000607348281e041f802000000f00c0e0a1503c08e000181c140c079a0380080000c140c078102c190040000607050a81e040a002000030382818ba0883c010002780c0e0a07b5008008001c006070503036040040000007050301e1c10001c00561700c0e0a0603c010002800c0e0a6c83c08008
  | 8, 2, 8 => 0x6300607050301e040040009e0303828de0f02002000290181c560c0781001000019a4140c07810320080000dde0705030220f004000001e1700c0e0a0603dc002e0181c140c0785001000eb00c0e0a0603c080080001c140c1503c08200040003c0303829aa0c07812000030382baa0c0883c010000181c140c0d8102c008000000607050301f05003800060733828180f020020000001888140c0781000e000000d020a0603c08007
  | 8, 2, 9 => 0x2603038281e04003800060734828180f0e002000290181c140c02050010000181c140c5d06c08008000000607050301ea1003800a0031c828180f020020004f018b00e0a07810010001700c0e59050301e008003240e0a0603c082000400007d803828180f02002000000181c140c2e81000e000181cd20a0606c080080000c0e0a0603c3816004000004f0181c141107801c01d70181c140c07810010000181cb20a1503c08008
  | 8, 2, 10 => 0x1c140c0781040002c40000003038281eb81f801c0000018e4142a0781000e000000c0e0a060f408007000a406070603c0816004000000303828180f8e001c00030382818040a768010000181c15d90603c38008000000e0a0781040db003801ee0303828180f02002000033201c14e607810010002780c0e0a5583c080080000c0e0a06010283f004000066403828540f020020000705030360f02080010000382818dd0781040008
  | 8, 2, 11 => 0x9e030503c08190038009e0303b78140f02002000037781c140c0d810010000181c140c5d03c38008
  | 9, 0, 0 => 0x1c140c07810400070181c140c0d83c080080181c140c6e83c0800801b240e0a0603c080080181c140c1503c080080000c0e0a0603c380070181c140c07810009480000c0e0a0606c080070181c14e10603c080080000c140c07810320070181dbc0a0603c080080181c14ab0603c080080000c0e0a078107e007018b00e0a0603c080080000c0e0a060441e0070181c146f0603c08008
  | 9, 0, 1 => 0x181c140c07a00080080f00c0e0a0603c08008000b80607050301e0070181c14d50603c080080000c0e0a1503c080072800c0e0a0603c080080181c140c0781000aa80013c06070503c0800701bbc0e0a0603c080080181c140c5d03c080080181cd20a0603c080080181c140c07810004480181c140c078102c0083800c0e0a0603c080080181c140c079a0080080181c140c0781000588
  | 9, 0, 2 => 0x181c140c07b50080080181c140c079ac080080181c140c07810400080181c140c07810320082780c0e0a0603c080080181c140c0781000b08019900e0a0603c080080181cb20a0603c08008000780607050301e0470181c140c07810280082b00c0e0a0603c080080181c720a0603c080080000c0e0c078102c0070000c0e0a06010280070181c140c078107e0081480c0e0a0603c08008
  | 10, 0, 0 => 0xc0e0a0603c08007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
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
  | 0, 0 => 0xfff0000000000000ffffffc0000ffffffff00000000f001e00000000000000000000000fc0003f1e0e38e38cce38e338c0e3819b8d9500000000ffffffff0000000000000000000000000000000000000000000000000000000fc0003f1e0ffffffff0000000000000000000
  | 0, 1 => 0xfc0fc0f0000fc3f00fc01e3f1e6ffffffff000000000ffe1fffffffff00000000000000ff81f80000000fff00fc0ffc00f001e03fe07000fff00ffffffff0000003fc0700000000fff00000fffe003fff800000000000fc3f00000000000000000000ffffffff00000000000
  | 0, 2 => 0xfff00000000000000ff81f80000ffffffff000fffff0001ffc000700000000000fc3f00000000000003f03f0ffff03c0ff03fe1c0e1900000000fffffffff001e000000ffffffff0000000000000000000ff8ff8fce38ff3fc0ff81fbfdf7e3800000000000000e381980000
  | 0, 3 => 0xffffffff000000000e38198000000000000fffffffffffffffffff000fff00fc0ffc000000003fc07ffffffffe38e338c0e3819b8d95ffffffff000fc3f00fc01e3f1e6000fff00e00ff0000000003fc07000fffffffffffff0000003ffff00000000000fc3f000000000000
  | 0, 4 => 0xfc000000fc3f0f001e03f006ff800000000000000ff81f8000000000000fffffffffffffffffff000fc000000fc3f00000003f00600000000fff00000ffffe03fff80000000000000000f001e000000fff000ff1ff00fffffffffc03f8ffffffff00000000fffffffffff
  | 0, 5 => 0xfffe003f1e0e38e38ccffffffff0e3819b8d95fffffffffffffffff03fffc0e1fffffffff00000000ffffffc000000000000fff00000000000000000000000000000000f001e000000ffffffffffffffff000000000000000000000000000f001e000000
  | 0, 6 => 0xffffffff00000000f001e00000000000000000000000fc0003f1e0000e3800e00e300000000038c05000000000000000000000000000000fff00e38ff3fc0000003fc07ffffffff000fc3f00fc01e3f1e6ffffffffe38ff3fc0ff81fbfdf7e38e38cc000000000e381980000
  | 0, 7 => 0xfff000ff03f003ff0ffe1fc01f8000fc000000fc0000fc0003f1e6000fc000000fc3f00000003f006e38e38cce38e338c0e3819b8d9500000000e38000000ff8003fdf0ffffffffffffffff0ffe1ffffff000000000000000000000000000ffffffffe38e338c0e3819b8d95
  | 0, 8 => 0xf001e000000e38fffcce38e338c0e3819b8d95fc0fc0f0000fc3f00000003f006fc0fc0f00000000000000000000fffffffffff000000001ffc0007e38ff8cce38ff3fc0e3819bfd97000fff00000fc3f00000003f006ffffffff000fc3f0ffffffff1e6
  | 0, 9 => 0xfff00fffffffff001e03fe07ffffc0f0000fc3f00ff81fbf1e6ffffffff000fffff00001fc0007fc0fc000000fc3f00fc01e3f00600000000fff03c0ff03fe1c0e19ffffffff000fc3f00000003f00600003f0ffff03c0f00000000e19ff8ff8fcffffffff0ff81fbfdf7
  | 0, 10 => 0xfc0003f1e0fc0fc0f0ffffffff0fc01e3f1e600000000000fc3f0f001e000000e38e38cce38ff3fc0e3819b8d950000000000000000f001e000000fff00000ffffffff0000003ffff1c71c73300000000f1c7e64726afff00000ffffffffffffffc0000
  | 0, 11 => 0xffffffff000fc3f000000000000fff000fffc0ffc000ffe1fc01f800000000000fc3f00fc01e3f1e6fc000000000000000fc01e3f1e0ff8fc0f0000fc3f00ff81fbf1e6000000001c71cc73f1c7e64726afffffffffff00000fffe003fff8000000000000000000000000000
  | 0, 12 => 0xfff00000ffffe03fff8fff000fffc0003fff0001fffe00ffffffff000fc3f00ff81fbfdf7ffffc0f0000fc3f0ffffffff1e6fff00000ffffffff0000000000000003f0ffff03c0ff007e040e19ffffffff000000000fc0003f1e0000000001c700c03f007e040208
  | 0, 13 => 0xfff000000000000000000000000ffffffff000000000000000000000000000f001e000000fc000000000fc3f00fc01e0000000000000000fc3f000000000000fc0fc0f0000fc3f00fc01e3f1e6fc0fc0f0ffffc3f0fffe1e3fffe00000000000000000fc0003f1e0
  | 0, 14 => 0xfff000000000000000000000fff0000000000000ffffffff1e0000fff00e38e338c00000038c05ffffffff000fc3f00ff81fbf1e6ff8ff8fce38e338c0e3819b8d95fc003f0ffff03c0f0fc01e00e1900000000fff00000f001e00000000000000fffffffffffe003fff8
  | 0, 15 => 0xfffffffffff03c0ff03fe1c0e19000fc000000fc3f00fc0003f1e60000000000000000f001e000000000ff800e38ff3fc0000003fc07ffffc0ff000fc3f00ffe1fff1fe000fffff000000000000003fffffc00000000000000ffc1fe00000000fff00e00e300000000038c05
  | 1, 0 => 0xfc0fc0f0000fc3f0ffc1fe3f1e600703f0ffff03c0ff007e040e19ffffffffffffffff0e3819b8d95e38e38ccfffe338c0e3819b8d950000000000000000000000000000000000000000000fffe003fff8fff0000000000000ffffffc0000fc000000000000000fc01e00000
  | 1, 1 => 0xfffff0001ffc0007fff03ffffff03c0fffffffc0ff9ffffffff000fc3f000000000000ffffffff000fc3f0fffffffffffff8ff8fc000000000ff81fbfdf700000000000000000fc0003f1e0fc0fc0f0fff03c0ff03fe1c0e1903ffc00f03ffc00f003e01ff01e
  | 1, 2 => 0xfff00000ffffffff0e381980000fffffffffff000000000000000003f03f0f000fc3f0f03fe1c0e19000000000000000000000000000e38fffcce38ff38c0e3819bfd97fffe38cce38e338c0ff81fb8d95e38e38cce38e338c0ff819bfdf50000000000000000f001e000000
  | 1, 3 => 0xe38e38ccffffffff0e3819b8d9500000000fff00000f000003fe00ffffffff000ffffff001ffc0007ffffffffffffffff0ff81fbfdf7fc0ffff0000fc3f00fc01e3f1e6000fff0003f003ff0ffe1fc01f80000000000000000f001e000000ff800000ffffffff0ff81f80000
  | 1, 4 => 0xff8ff8fc000fc3f00ff81fbf1e6fffe38ffe38e338c0ffe1ff8dfdfc0fc0f0000fc3f00fc01e3f1e600000000fff00000fffe003fff8000fffff000ffffffffe000000700003f00fff03c0ff001e000e01007007031c700c03f007e0402080000000000000000fffffffffff
  | 1, 5 => 0xfc000000ffffffff0fc01e00000ff8ff8fce38ff3fc0ff81fbfdf700000000000fc3f000000000000000fff00fc0ffff0f001e03fe07fffffffffc0ffc00f001e03fe07000fff000000000000000000000ff8ffffce38ff3fc0ff81fbfdf7e38e38cce38e338c0e3819b8d95
  | 1, 6 => 0xffffffff000000000fc01e3f1e0e38fffffffffffff0e3819bffffff8ff8fcffffffff0e3819b8d95ffffffffffffffff0ffe1ffffff000ff800e00ff0000000003fc07ffffffff00000000fffffffffff000fff00fffffc00f001e03fe07fff000000000000000000000000
  | 1, 7 => 0xf001e000000000fc0f0000fc3f00000003f1e603f00000fff03c0ff03fe1c0000000fff0000000000f001e000000fffff8fce38ff3fc0ff81fbfdf700000000fc0ffc0000000000000000fff00fffffffff001e03fe07fffe38ffe3fe33ff0ffe1ff8dfd
  | 1, 8 => 0xfffe38cce38e338c0e3819b8d95000fff00fc0ffc00f001e03fe07ffffffff000fffff00001fc0007fff000ff000000000ffe1fc01f8e38e38cce38e338c0e3819b8d95000fff00fffffc00f001e03ffff00000000fc000000f001e03fe00ffffffffe38ff3fc0e3819b8d95
  | 1, 9 => 0xe3800fc0ffc0000000038c05fffffffffc0ffc0000000038c05e38e38ccff8fff8c0e3819b8d95ff8ff8fce38ff3fc0ff81fbfdf7fc0fc0f0000fc3f00fc01e3f1e6e38e38ccfffe338c0e3819bfffdfff00000fff00000ffffffffff8fc0fc0f0000fc3f0ffc1fe3f1e6
  | 1, 10 => 0xe3800fc0ffc00f001e038c05ffffffffe38e338c0e3819b8d95fc0ffff0fc0ffff0ffc1fe3ffe7000fc000000fc0000000003f006000ffffffffffffff001e03ffff00000000fff00000fffe003fff8e38e38ccfffe338c0e3819b8d95ff8ff8fcff8ffffc0ff81fbfdf7
  | 1, 11 => 0xfc0ffff0000fc3f00fc01e3f1e6000fff00fffffc00ffffe03ffff00000000fc000000f000003fe0000000000fff0000000000000000000fff0000000000f001e03fe07000fff00fffffc0ff001e03fe0700000000fc0ffc00f001e000000e00e38c0fc0ffff00e001838d85
  | 1, 12 => 0xfc0e00c0000fc3f00fc01e38184000fc000000fc000f001e03f006fff000ffffffffff0ffe1fc01f8e38e38ccffffffff0e3819b8d95e38ff8cce38ff38c0e3819bfd97ffffffff00000000fffffffffff0000000000000000fffe000000003f0000ffff03c0ff03fe1c0e19
  | 1, 13 => 0xffffff00fc0ffc00ffffffffe07fff000ff000000000ffe1fc000000000000fc000000ffc0003ffe0000fff00ffffffffffffe03ffff000fff00fc0ffff0f001e03fe07fff000ff03f0000f0ffe1fc01f8000fff0000000000f001e000000e38e38ccffffffff0ff819bfdf5
  | 1, 14 => 0xffffffffffffffff0fc01e3f1e6fff00000000000000fc01e00000000ff800e00ff000f001e03fc0700000000000fffff0001ffc0007000fff00fc0ffc00f001e03fe07fff000ff00000000ffffffc01f800000000fff03c0fffffe1ffff9ff8e38cce38e338c0ff81fb8d95
  | 1, 15 => 0x380380cfff03c0f00380180c1100000000fff00000f001e03fe00e38e38cce38fffff0e3819b8d95ffffffff000000000e3819b8d950000000000000000ffffe000000fff00000000fc3f0ffffffc0000fffe38ccffffffff0e3819b8d95ffffc0f0000fc3f00fc01e3f1e6
  | 2, 0 => 0xfffffffff001e03fe00e38e38ccfc0ffc0000000038c05e38fffcce38e338c0e3819b8d95fff0000003f003ff0ffe1fc0000fff000f0000003f00ffe1fc01e003f0000f03f0000f003e01c0018fff0000000000000f001e000000fffffffffffffffff001e03fe07
  | 2, 1 => 0xfff000000e380038d900000000000000000f1c7e64726ae38e38cce38e338c0ff819bfdf5e38e38cce38ff3fc0e3819b8d95e3fe3fcfe38e338c0e3819b8d95fff000ff03f003ff0ffe1fc01f8ffffffffe38e338c0ff81fb8d95e380000000000000fe39f980000
  | 2, 2 => 0xfc0fffff000fc3f00fc01e3f1e6ffffffff000fc3f00fc01e3f1e600000000fff00000f001e000000000fffffffffffff0000003ffffffffffff000fffff0001ffc0007000fff00fc0ffc00f001e03fe07e38e38ccfffe338c0e3819b8d95fff0000000000000ffffffc0000
  | 2, 3 => 0xe38e38ccfffffffffffe19bfffd00000000fff000000e380038d90fff00000000000000ffe1fc0000fff00000000000000e381980000ffffffff000fffff0001ffc0007e38e38ccff8fff8c0e3819b8d9500000000fff000000000000000000000000ffffffff0000003ffff
  | 2, 4 => 0xe38e38cce38ff3fc0ff81fbfdf7e3800000fff000000e3819b8d90000fff00000fc0000fc0003f1e60070070300000000f007e040208000fff000000000000000000000000fff00fc0ffff0f001e03fe07fc0ff8f0fc0ffff00fc01e3fde700000000fff000000fc0003f1e0
  | 2, 5 => 0xfff000ff03f003ff0ffe1fc01f800000000fff00000fffe003fff8fff0000000000000ffffffc0000fff000ff00000000ffffffc0000fffe38ffe38e338c0e3819b8d95fc0fc0f0000fffff0fc01e3f1e603f00000fff00000f03fe1c0e1800000000fff00000ffffffffff8
  | 2, 6 => 0xfff00fffffffff001e03fe07000fff00ffffffff0000003fe0700000000e38ff3fc0ff81fbfdf7e38e38cce3fe33ff0e3819b8d95000fff00fc000000f001e03fe0700000000fff00000f000003fe00fff00000000000000fc01e3f1e0000fff00ffffffff00000038c05
  | 2, 7 => 0xffffffc0000e38e38ccffffffff0e3819bfffffc0fffff000fffff0fc01e3f1e7ff8ff8fce38e338c0ff81fbfdf70000000000000000fffffffffffe38e38ccfffe3f8f0e3819b8d9500000000fff03c0ffffe003fff8fc0fc0f0000000000fc01e3f1e6
  | 2, 8 => 0xffffffff000fc0000fc0003f1e600000000ffffffff0e3819b8d9503f03f0ffff03c0ff03fe1c0e19e38e38ccffffff8c0e3819b8d95fc0fc0f0fffffffffffe1e3fffee38fffffe38fffff0e3819b8d97fff0000003f000000ffe1fc01f8fc0ffff0e00ff3f00fc01e3fde7
  | 2, 9 => 0xfc0ffc0000000000000000ffffffc0ffffff001e03fe07ffffffff000ffffff001ffc0007ffffc0f000000000ffffffc0000000fff00000fc000f001e03f006000fff00fc0ffc00f001e03fe07000fff00fc0ffffff001e03fe0700003f0ffff03c0ff03fe1c0e19
  | 2, 10 => 0xfff00fffffc00f001e03fe0700000000fffffc0000000000000000ffffffc0ffc00f001e03ffff00000000fff0000000000000000fc7fc7f3000fc3f0ffc7fe7f3ee000fff0000000000f001e03fe07ffffffff000fc3f000001e00006fffe38ffe38e33ff0e381ff8d95
  | 2, 11 => 0xffffffff000000000ff81f80000e38e38ccff8ffffc0e3819b8d95ff8e38fce38e33fc0ff81fb8df5000fc000fffffffff001e03f006e38fffffe38e338c0e3819b8d95fffffffffc0ffff0ffc1fe3ffe7000fff00000fc0000000003f00600000000ffffffff00000000000
  | 2, 12 => 0xffffffff0000000000000000000e38e38ccffffffff0e3819b8d95ff8e38ccffffffff0ff81fb8d9500000000fff03c0f00000000000000fff00fffffffff001e03fe07e38e38cce38ff3fc0e3819b8d95fff000ff000003ff0ffe1fc01f8e38e00c0000fc3f00e3819b8184
  | 2, 13 => 0xffffffff00000000fffffffffffe38ff8fce38ff3fc0e3819bfdf7fffffffffffe338c0e3819b8d95e38e38cce3fe338c0ffe19b8dfd000fffff000fffff00000000007e38e38cc0000000000000000000ffffffffff8fff8c0e3819b8d95ffffffff00000000fffffffffff
  | 2, 14 => 0xfff0000000000f001e03fe07ffffffffe38ff38c0e3819bfd970000000000000000f001e000000ffffffff000fc3f00fc01e3f1e6000e3800fffffc000e380038d95000fffffffffffff0000003ffff03f03f0fe380300c00380180c1100000000fc0ffff000000000000
  | 2, 15 => 0xfff000ff000003ff00001fc0000fc0ffff0ffffffffffc1fe3ffe7e00e00c0000fc3f00e00183818400000000fff00000fffffffffffe38ff8ccffffffff0e3819bfd97000ffffffc0ffc00f001e03fe07fc0fc0f0000fc3f00fc01e3f1e6e38fffccfffffffffe39f9bff97
  | 3, 0 => 0xfff00000fc000f001e03fe07fc0fffff000fc3f00fc01e3ffffffffc0ff000fc3f00fc01e3f1e6e00fc0c0000fc3f00e00183f186000fff00e00e3000f001e038c05fc0fc0f0000000000fc01e3f1e6e38fffffe38e338c0e3819bffffffffffffe38e338c0e3819b8d95
  | 3, 1 => 0xfffffffffc0ffc00fffffffffffe38fffccffffffff0e3819b8d95fff00000000fc3f00fc01e00000ffffff00ffffffffffffffffe07000fff00fffffffff001e03ffff0000000003f003ff0ffe1fc01f8ff8ff8fc000fc3f00fc01e3f1e6e38e38cce38e338c0e3819b8d95
  | 3, 2 => 0xf001e000000ffffffff00000000f1c7e64726ae38e38cce3fe33ff0ffe1ff8dfd000ff800ffffffff0000003fc07ffffffff000000000001ffc0007ffffffffe00ff0000000003fc07e3fe38cfe3fe338f0e3e19f8d9d03f03f0f00000000f03fe1c0e19
  | 3, 3 => 0xfffffffffc0ffc00ffffffffe07000ffff0fc0ffff0f001e03ffe7000fff00fffffc00f001e03fe07ffffc0ff000fc3ff0fc01fff1e600003f00fff03c00f03fe000e19fffe38ccfffffffffffffff8d95ffffffff000fffff0000000000003f03f0ffff03c0ff03fe1c0e19
  | 3, 4 => 0xfff00000ffffffff0ffe1fc0000ffffffffffffc3f0fffe1e3fffee38e3fcffffe3f8f0e3819b8f9d000fffff000000000000003ffffffffffff000fc3f00fc01e00000fffffffffff00000fffffffffff0000000000000000fffe003fff8ffffffffe38e338c0ff819bfdf5
  | 3, 5 => 0xfffffffffffe00000000000000003f003ff00000000000ffffc0f0ffffc3f0ffffffffffefc0ffff0fc0ffc00f001e03fe07fc0ffff0fffffff0fffffe3ffff00000000000fffff00000000000000fff00fffffffff001e000000000fff0ffffffc0ff001e03fe1f
  | 3, 6 => 0x3f0000000000000f03fe1c0000000fff00fff00000fffe003fff8fff00000fff00000ffffffc000000000000fc0ffc00f001e03fe07fc0fc0f0ffffffff00000000000fffffffffffe338cfffe19bfffdffffffff000fc0000000003f00600000000ffffffff00000000000
  | 3, 7 => 0xfff000ff0000000000000000000fffff8fce38ff3fcffffffffdf7ffffc0f0ffffffffffffffff1e6fc0fc0f0fc0ffff00fc01e3f1e6fff00000fff00000fffe003fff8ffffffff00000000fffe0000000fffffffffffffffffffe003fff8fc0000f0000003f00fc01e001e0
  | 3, 8 => 0xffffffff000000000000000000000000000fffffffff000003fe0000000000fff00000fffe003fff800000000ffffffff0fc0003f1e0000fff00fc0ffc00ffc1e03ffe7ffffffff000000000fc01e00000fffffff0fc0ffff0fffffffffe700000000fff000000000003fff8
  | 3, 9 => 0xfffffffffc0ffc000000000000003f03f0f0000000000000000000ffffffffffffffffffffffc0000fff00000000000000001ffc000000000000fffffc00fffe003fff8ffffff00fffffc00fffffffffff000fffff0000000000000000000fff00000ffffffffffffffffff8
  | 3, 10 => 0xfff00ffffffff00000000000000fc000ffffffff0000003f006ff8ffffcff8ffffcfff9ffbfff70000000003f000000ffe00001f8ffffffffe38e338cfffffff8d95fffffffffc000000f000003fe00000fff00000ffc000001e000007fffffffffffffc00ffffe03ffff
  | 3, 11 => 0x3f00fc003c00f001e000e01ffffffffff8fff8cfe39f9bff97fffffffffff00000ffffffffff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff4920049249525ffffffc9407ffffffffdb6dbf6fffffffedf5ffff6db55b6d6c1b0afe55e3fbfee38e38cce38e338c1e3839b8d95924924aaffffffff449295520a0b6d4920049249525f6dbffc940749224955b6d24090afe4003fbf8ffffffff92492a4a89250024b58
  | 0, 1 => 0xfc0fc0f0249fc3f02fc05e3f1e6492249550000000009240024b58fff4920049249525ffffffc9407249fff00fc0ffc00f249eabfe07b6dfffaafffffffff6dbffffea749224955fff24090fffe003fff8924924aab6dfebfa048014120a0b6ddb6aafffffffff6dbffdb4a7
  | 0, 2 => 0xfff4920041049124bffd7f89407b6ddb6aa000dbf6f0001ffc0007b40d80a0249fc3f026c05e1b0a603f03f0fdb603c0fd03fa1c0e19b6ddb6aafffffffff6dbffdb4a7ffffffffdb6dbf6fcdb79564b58ff8ff8fce79ff3fc3ff87fbfdf7f3c41000492495255ebabdc8405
  | 0, 3 => 0xffffffffdb6dbf6fdfbfbdecf5d000000006db6d5b576daffdb4a7249fff00fc0ffc00f249eabfe07fffffffff3cf3bce9f3d39bcfddffffffffb6dfebfaafe55e3fbfe249fff00f40ff800b2496abfe07000b6dffb6db6ada00000036bf8924924aaffffffff449295520a0
  | 0, 4 => 0xb6dfd2a06dbfd7f5f6dbffff4a7ff849000410491243ff87f89407000000002492409032486a9b4a7b6dfd2a0659fd3f4b6d97fbf4a7fff6db55fff6d5b5fffffffffffb6d4920049249525f6dbffc9407db6000ff0bf007ff4db695401f86db6db5500000000bb6d6aadf5f
  | 0, 5 => 0x49224955fff24090fffe003fff8f3cf3ceeffffffff5ebabdfadb5b6ddb6aa492dbf6f501bffc0407ffffffffdb6dbf6fffffffedf5f49224955fff24090cdb60036bf82494920048049400f249ea89407ffffffffffffffffcdb79576bf8b6ddb6aadb6dbf6ff6dbffc9407
  | 0, 6 => 0xffffffffda4dbe4afb6deaadf5f6db6db55b6d6c090afe54a3fbfe249eba00e00eb000b2496ab9c072494920040049000b2496a89407b6dfffaaf7dffbfeb6d97fbfea7ffffffffffffffffeff7df7fbfefffffffff7dffbfebffd7fbfffff3cf3ceedb6dbf6f5ebabde8d15
  | 0, 7 => 0xdb6000ff03f003ff0db615401f86c0fc050249fc0902fc04a3f1e6b40fc0a0249fc3f026c05e3f0a6ebae79ddf3ce338c9f3c39bcfdd49224955f7d24090bffc003fff8492b6dffb6db6ada09240036bf8924000004924952544929540000fffffffffbefbfefdfbfbdfcfdd
  | 0, 8 => 0xb6ddb6aada4dbe4af249ea89407f7dfffeef3cf3bce9e3939bcf95fc0fc0f0249fc3f02fc05e3f1e6fc0fc0f0000902400900002414024949200fff2409044936a920a7f78ff8ece79ff3fc3ef87fbfdb7b6dfffaab6dfebfaa6c15e3faa6fffffffffffffffffffffffffff
  | 0, 9 => 0xb6dfffaafffffffff6dbffffea7ffffd2f0659fd3f4bffd7fbf5e7000924aa00092a4a00000000000fc0fc0a0249fc3f02fc05e3f0a60000000049201405501aa1c0401ffffffffb6dfebfaafe55e3fbfe00002d0f9240280a00000000a18ffcffcfeffffffff7ffaffffdf7
  | 0, 10 => 0xfc06c0502496c1b02fc05e3f1e6fe4fe4faffffffff6fd2df7f1e6b49d92a06c9fd7f0f6c9fe9b4a7f38f38ece79ff3fc1eb83dbadb52494920049249525f6dbffc9407fff4920024924090892500120a00c30c31100000000a145420524afffdb6aaffffffffffffffdb4a7
  | 0, 11 => 0xffffffffb6dfebfaafe55e3fbfe49292455fc0ffc0049248012158000000002496c1b026c05e1b0a6fc06c0502496c1b02fc05e3f1e6ffcfd0f06dbfd7f57ffaffff5e7000000000c30c43160c2c643022fffffffffffb6adaffff003fff8492249559240000089240024b58
  | 0, 12 => 0x6db6db55fff6d490ffffeabffff924249aafc02436ff248157fe00fdbfdbf5249fc3f0bfed7ebffffffffd2f06dbfd7f5ffffffff5e7fffdb6aaffffffffcdb795520a000002d0f9a602c0b40028040a18ffffffffb6db6adaafe5003fbf8000000000820040140028040000
  | 0, 13 => 0xfff24090449200120a0db6b6dffffffffffcdb69576bf8fff4920049249525ffffffc9407fc0d80a0249fc3f02fc05e1b0a6900900a0249fc3f0048014120a0fd2fc9f5b6dfc3f0afe45e3fbfefd2fc9f5ffffc3f0fffe5e3fffe48024050249240902fc0003f1e0
  | 0, 14 => 0xffffffff92492a4a89250024b58fff6d2506db6d5b5ffffffff5e7b6dfffaaf3cf3bce961939bce85fffffffffffffffffffffffffffff8ff8fce38f33cc1f3839bcdd5fc04ad0f9244a92a2fc05e09a1e6db6db55fff6d490ffffeabffffdb6b6dfffffffffffffe957fff8
  | 0, 15 => 0xffffffffdb693e4fd93fa1e4f59fc0fc0f0249fc3f02fc05e3f1e6fff6db55db649525ffffffedf5fb68ff8a8e79ff3fc36d87fbfca7fd2fc0f5249fc3f02fe45e3f1fe924249554924952544929564b58fed4920049249525ffdbffc9407249fff00f00f3800920928bce05
  | 1, 0 => 0xfedfd2f06dbfd7f5ffdbffff5e700302f0f9240280a80050000a18ffffffffffffffffdfbfbdfeffde38e38ccfffe739c5eba39badb5924924aadb6dbf6f449295400004922495524924090bfec003fff8fffdb6aadb6dbf6fffffffc9407fc048000000481202fc05e09006
  | 1, 1 => 0x49224955924495258924ffe4b5f4bf03f5fdb603c0fd93fa1c0f59ffffffffb6dfebfa8da51436bf8fdbfdbf5249fc3f0bfed7ebffff6d86d854000000003b686aadd576c06c0502496c0902fc04a3f1e6fc0fc0f049291645591aa1e4541276fc00f276fc00f22764b7f01e
  | 1, 2 => 0xfffdb6aaffffffffdfbfbdda4a5fffffffffffb6adacdb70036bf891b91ba5249fc3f094ad3492eb9924924aa92492a4a00000000000e79fffccf78ffb8cbe797bbff97fffebacce38eb3acbffd7fb9d97eb8e78dce79e739c3ff839bfdf5b6d6db00db649525f6dbffede07
  | 1, 3 => 0xfbef7dffffffffffdfbebdfeffd49224955fff24090fffe003fff8b6ddb6aa492dbf6ff6dbffc9407ffffffffffffffffffffffffffffedffffab6dfebfaafc15e3fbe6249fff0091b929b584931564aa06db6db55da449400fb6deaadf5fffcdb4aaffffffff7ffaffdb4a7
  | 1, 4 => 0xffcffcfeffffffff7ffaffffdf7ebae38dde38e338c1f3c39b8dddfe4fe4fab6dfebfa2fc05e3f1e6db6b6dfffffb6adafffe003fff8492924aa49292a4afffe000940002d03f0adb603c0fd01ba1c0e010070070318600c03c0078040208924924aa92492a4a32486a89407
  | 1, 5 => 0xfe4da4aaffffffff6fd2df5b0a6ffcffcfef7dffbfe3ff87fbfdf7924900a06dbfd7f5449295520a0b49fffa0fc9ffff0f6c9febfea7fffffffffe4ffe4afb6deabff5f249fff009009280080010024a00ff9ffffcf79ffbfcbff97fbfff7f3cf3ceef3cf3bce1e3839b8d95
  | 1, 6 => 0xffffffffb6dfebfaafe55e3fbfee38f7dfff7df7bde1e3839beffdffcffcfeffffffff5fbabdfedf5db6b6dffb7fb6bff0db61576bf8248ff800e40ff00032486abfc076db6db5592400000bb6d6aadf5f249fff00fffffc90f6dbeabfea7fff492000000000089250000000
  | 1, 7 => 0x2494920000000000b2496a89407000b40f0249b42d0000000361e003f0360adb603c0fd03fa1c0401249fff00d80dbc00f249eaade07fffffafce79ff3fcbffd7fbfdf700092400fc0ffc0040008012000ffffffffffffffffffffffffffffbee38ffe3fe33ff1fbe3df8dfd
  | 1, 8 => 0xfffebacce38e338c9f3d39b8d95b6dfff00fd2ffd25f6dbffffe07924924aa00092b6f00001540000492000550000000009240000158f3ce38ccebaeb7ad5ebabdf8d95249fff55fedffc90f249eabffff2496db00fc06d400f249eabfe07fffffffff7dffbfe9fbd3dbeffd
  | 1, 9 => 0x208f3c00fc0ffc005208a8bac05fffffffffe4ffe4adb2da8bef5de38f3cccff8fff8c5e38b9bad95ffcff8fcefbff7fd7ffaffffdf7fe4fc0f06dbfd7f56fd2df7f1e6e38e79ddf7de739c1e3839beffdfff6db55fff6d5b5ffffffffffffc9fd2f06c9fd7f0ffc9febf5e7
  | 1, 10 => 0x249fbe00fc0ffc00f249eabbc07f7dfbeeee38f3bce1e3939b8d95fc9ffff0fc9ffff0ffc9febffe7240fc000240fc00022404a3f006249ffffffedffedaf249eabffffdb624955fff6d5b5fffe957fff8f3cf3ceeffff7bde5eba39badb5ff8ffcfcff9ffffc7ff8ffbfdf7
  | 1, 11 => 0xfc9ffff0b49febf0afc15e3fbe66dbfff55fffffc90ffffeabffff00024900fc024000f248003fe00924924aaffffffff449295520a02496db0000000000b2496aade0726dfff0aff6ffc0ff25bebffe07249db600fc0ffc00f249ea9b407f08f3ce0fc9ffff05e88bcbada5
  | 1, 12 => 0xfc0f80e0249fc3f02fc05e3b1a6249fd2006c0fd400f249eabf407db6924ffffffffff4db695521f8e38e38ccefbef7bd5ebabdfadb5e78ff8cce78ff38c3e787bbfd97fff6db5549249525ffffffedf5f4920000049200000fffe00094000360000f4b60140f503ea1c0419
  | 1, 13 => 0xffffff00fd2ffd25ffffffffe07db6000ff0360036f0db6154015849224955fed24090ffec003fff8fffffffffffffffffffffffffffb6dfffaafedffffaf6c9febfea74b60005f0360000f09360140158b6dfffaadb6dbf6ff6dbffede07fbcf7cfeffffffff7ffabdffdf5
  | 1, 14 => 0xffffffffffffffffeff7df7fbfefff4920000048120afe55e09006249ffa00ec0ff400f249eabfc0700000000000495250000ffc00076dbfff55fe4ffc00fb6deabff5ffff4925549249525ffffffc955f49224955fff25495fffea1ffff9ff8eb8cce38eb3ac3ff87fb9d97
  | 1, 15 => 0x3c03c0edb603c0f503aa1c0c11b6d6db00fff6d5b5f6dbffffea7f3cf3ceee38fbfef1e38bdf8d956db6db55000000009b2d28acf5dfff4920049249525ffffffc9407fffd92a06dbfd7f5ffffffdb4a7ffffbeeeffffffffdfbfbdfadb5ffffd2f0249fc3f0afe55e3f1e6
  | 2, 0 => 0xb6dfffaafffffffff6dbffffea7f3cf3ceefe4ffe4a5a28a8bad15e79fffccf38f3b8c9e3939bcf95db6000aa03f003ff0db615400a0db6000f001b003f50db615401e00360000f0360000f00360140018fff4920049249525ffffffc9407fffffffffffffffffffffffffff
  | 2, 1 => 0x49224955fff24090dfbe003eff8000000000000000020404201002ebae79ddf7de739cbffc39bfffdf3cf3ceef7dffbfe1eb83dbadb5e3fe3fcff3ce3b8e9e3d39b8f9d4920005501b001b50db615401f8fffffffff3cfbbeebffd7fbdfdff7d4920049249525fefbffc9407
  | 2, 2 => 0xfc0fedffb6dfebfa2fc05e3fbfefedff6fa249febfa2fc15e3f1e624949200fff6d490f6dbea9b4a7000249552492409000000036bf8249db6aa00092a4a00016a80007b6dfffaafe4ffe4af249eabfe07f3ce38ccfffef7bd5ebabdfadb56db4920000000000bb6d6a89407
  | 2, 3 => 0xfbef7dfffffffffffffebdffffd41020844fff240905eba003adb0db600000012001250db61540000fff49200410411049f3d398840524949200000495250001ffc0007f3cf3ceeffcfffce5e38b9bad9592400000fff6d5b5449295520a00000000024924090000000120a0
  | 2, 4 => 0xe38e38cce79ef3bc3ef87fbbdb7f3c61844fff6d5b55ebabdfadb56dbfff55b6dfe890afe54a3fbfe003003010000000080050000208b6dfffaa92492a4a80010024a00b6dfffa0fdbffff5f6dbffffea7fc8ffcf0fc9ffff07fc8febfde749224955fff24090eff6003fbf8
  | 2, 5 => 0x924000aa01b003ff049215400a0db6b6dfffffffffffffe957fff8fff6db55db649525ffffffedf5ffff492ff4b64976fffffffc955ffbee38ffe3ce33ce1f3c39b8dddfe4fe4fa249fffff2fc0df7f1e603f01b05db601405d03fa1c0e1949224955fff6d5b5fffefffffff
  | 2, 6 => 0x249fff00fdbffdb5f6dbffffea7000b6daab6db6ada00000036aa0000000006596d1b436d87f9b4a7f3ce38eee3fe33ff1eba3df8db52496db00fc024000f2496abfe0700024900fff24090f6da003fea0fff6db55b6d6c1b0afe55e3fbfeb6dfffaaffffffffd69bbdfeea5
  | 2, 7 => 0x4924952576daffc9407e38e38cce79e739c1e3839badb5fc0fe4fa249febfa2fc05e3f1e6ef8ef8dce38e338c3f787bbddd7000000000000000032486a89407e3ce3ccefbee3f8f5e3ab9f8d954b626d5ffff27c9ffffe817fff86c06c050249240902fc04a3f1e6
  | 2, 8 => 0xffffffffb6dfeadaafe54a3fbfe000000006db6d5b5569abdda4a501b03f0f9240280a902d2080e19e38f3cccffffff9c5ebab9badb5ff6fedfffffffffffffedf7fffee38f3ceee38f3bce1e3839b8d95db60005503f001b50db615401f8fc9ffff0f49ffbf0bfc97ebffe7
  | 2, 9 => 0x924924aafe4ffe4a40008012000249fffaafc0ffe4af249eabfe07b6ddb6aa480dbf6ff249ffc9407ffffd2f0492d9765ffffffed547249fff00fc0ffc00f249eabfe07b6dfffaaff6fff6ff6dbffffe07b6dfffaafc0fff6ff249ffffe0700002d0fdb603c0f501aa1c0e19
  | 2, 10 => 0xb6dfff00fffffdb5f6dbffffea700092400fffffc90449280120a0249fff55fc0ffc00f249eabff5f924924aafffb6ada449200120a0fc3fc3f1249fc3f0afc55e3f3ee2496db0048049400f249eaade07b6ddb6aa000dab6a00015e00006f3ce38eee38e33ef1e383df8d95
  | 2, 11 => 0xffffffffd34dbb6ebffd7fadf5ff38f3cecff9ffffc5eb8bdbadb5fb8e38fce39e33fc1fb83db8df5b6dff6aafffffffff6dbffff4a7e38f7dfff3cf3bce1e3839bcfddfffffffffedffffaffedfebffff249fff00b40fe800a2414a3fa06000924aab6db6ada000000120a0
  | 2, 12 => 0x6db6db550000000089250024b58e38f3ceef7df7bde1e3839badb5ffcfbceeffffffff7ffafffbdb70240240adb603c0f40128140000249fffaafedffedaf249eabfea7f3cf38ecefbff7fd5ebabdfadb5db6000ff0000036f09241540158f3cf10e06dbfd7f55ebabdfa5a5
  | 2, 13 => 0x249492000000000032496a89407e38f78fce79f73dc1e3839bedf5ffffffffffff7bdedfbf39beffdebae38dde3fe339c1fbe39b8dfd000924aa00092a4a00000000000f3cf3cee92492a4a08200020910ffffffffffcfffcedf3db9befddffffffff92492a4abb6d6aadf5f
  | 2, 14 => 0x249fff0090092800b2496aade07fffffffff7cffbcebf7d7bbffdf2496db00d8049400f249eaade07fdbfdbf5249fc3f0afe55e3fbfe618f3c44fffffc905ebaa8badb5000924aa249b6ada000000120a003f03f0fd340380e903d2180e19900924a0fc9ffff0448094120a0
  | 2, 15 => 0x924000aa0000036f00001540000fedffffaffffffffffdbfffffe7f00f00e0249fc3f00e801c3a1a449224955fff24090fffe6abfffff7cffceeffffffff7efaffffdb7249ffffffe4ffe4af249eabff5ffe4fe4faffffffff6fd2df7f1e6f7dfffeefffffffffefbfffffb7
  | 3, 0 => 0x249fdb00240fc000b2496abfe07fc0fc9f5249fc3f02fc05e3fbfeff6fc0ff26dfc3fa2fe45e3f1fef40fc0e0249fc3f02ec05e3f1a6249fff00f80fbc00f249eabde076c06c050000000002b404a2d146e38e79dde38e338c1e3839bcfddefbefbdde38e338c9f3d39bcfdd
  | 3, 1 => 0x6dbfff55fc0ffc00fb6deabff5ff7dfffeeffffffffdebbbdfefb5fffdb6aab6dfebfaafe55e1b0a6ffffffaaffffffffffffffffea7249fff00fc9ffc90f249eabfea70000000001b001b5049215400a0ffcffcfeb6dfebfa2fe05e3f9f6f3cf3ceefbefbfef5ebabdf8d95
  | 3, 2 => 0x249db600d80dbc00f249ea89407ffffffff92492a4aa9654225b5ae38e38cce3be33bd1eba3df8db5b6cffcaaffffffff76daffffca7249492000000000000016a80007fffffffff64ffa4abb6d6abff5fe3ee38cfe3ee338f1e3e39f8d9d01b01b0500000000902d2080e19
  | 3, 3 => 0xffffffffff6fff6ffffffffff5f249ffff0fc9ffed0f249eabffe7b6dfffaafffffedaf6dbeabfea7fe4fc0fa249fc3ff2fc05f7f1e601b03f05db603c00d03fa080e19ffffbeeefffffffffffffffbdb7b6ddb6aa000dbf6f0001954000001b01b0549201405d03fa1c0e19
  | 3, 4 => 0xdb6924aaffffffff4db695520a0ffffffffffffebfaffff5e3fffee38e3dcff3ce3b8e1e3839b8f9d000249550000000000000024b58ffffffffb6dfebfaafe55e3fbfe6db6db55fff24090ffff6abffff4922495500000000bb6c002df58fffffffff7df7bdebffd39bfffd
  | 3, 5 => 0xdb6924aafffffffffffe955b4a0924000aa03f003ff049215400a0ffffdbf5ffffd7f5ffffffffffffc9ffff0fc0ffe40fb49eabff47fdbffff5fffffff0fffffebffff924924aa000dbf6f00009540000b6dfffaafffffffff6dbffffea7249fff0ffe4ffc0af249eabfe1f
  | 3, 6 => 0x3f0120049201405d03fa1c04016dbfff55fffb6890ffff003fff8fff49200fff6d5b5ffffffdb4a7000000006c06d4007248ea9b407fe4fe4faffffffff4d9295761e0ffffffffffff7bdeffff39bfffdffffffffb64fea4aab654a3fb5e000000006db6d5b5449295520a0
  | 3, 7 => 0xdb6000ff0240024a09240000158fffffafcefbff7fdffffffffdf7fffff6faffffffffffffffff5e7fc0fe4f0fc9ffff06fc0de3f1e6fff6db55fff24090ffff003fff8ffffffffdb692a4affff002df58ffffffffffffffffffff957fff8d80000f0009003f00d8014001e0
  | 3, 8 => 0xb6ddb6aa00092a4a00010000000924b6daafffffffff6da957fea0000000006db2409076da001b4a0da4b64faffffffff6fd2957f1e06c9fff50fc9ffc90ffc9eabffe7ffffffff924dab6aafe55e2db5efffffff0fdbffff5fffffffffe700024955b6d2409000000036bf8
  | 3, 9 => 0xfffffffffe4ffe4ac9258036b5803f03f0f9240280a80250000a18fffffffffffffffffffffffffffb6d49200000495250001ffc0007492b6d55fffffc90fffe803fff8ffffff55fffffdb5fffffffffff000b6dff92492a4a00000024b58fffffffffffffffffffffffffff
  | 3, 10 => 0xb6dfffaaffffffffc4939576aa0b64fe4aaffffffff66d2df7f0a6ff9ffffcff9ffffcfff9ffbfff74920005503f000900db600001f8fffffffffbefbfeffffffffdfdffffffffffe4b6a4afb6d003ff58249db600000dbc000001ea80007fffffffffffffedaffffeabffff
  | 3, 11 => 0x903f00d8003c00d009a080e01ffffffffffcfffceff7dfbbffdffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 475 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 475 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 475 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 475 then wireAt i else 0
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
  | 5 => 23
  | 6 => 213
  | 7 => 1264
  | 8 => 732
  | 9 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xec7ec951e4044ca6de6c774cc94c9208c637348cc615302ac591b082c1437190a9db7805a55af67892a61dcb8b1984ac8032bae36caac0b46ca05fec6babc2646885d371607d2f744d669fce26db5687189ad0fa0aa2941d08b6387b
  | 6, 0 => 0x58633aad5792809656e69fc6553bf52e5348bdc64e54faca4d835e754d6f88404b35f95849ebee5d44a28a86436b5046418b56a9409b92a23f9015443ed85e503d2f31c23d1748713cef628d3c56413c36d08c1134a0e33f34456ae333d19fc8311ba8342fea1fbd2e9842742cf472b02b433e082b42d6f62adbc6fa2adba3452a9d14342a26fd1929fbbba029ca7a2a29209a8727ee10e527942bf4273a14b3270b31dc25eb4ac925cad8321bda37d71b2e85a31a2dc23f18d2a75a17d30e221779f82c15137ca714f377f912526b2d1131a3fa111eb44210ccb2f60ce8c2ee0c81b2f20b6395ed0a11968d0944bef208f0e5810548f0b00331bee302e8fef7
  | 6, 1 => 0x96d5b8ec95236d44921945c09123c94d90abe9418ffe208c8fe1d7028fb27d6e8cdad0618b85b21b8a091734895c6056891e68e5886685e787e3e4d687dd0fa5871ca5ae86c8702b86946e96814c93af7fdbeee47beb1c977916dfd178139d2277d5b63a76e53cd57585b800741f1245739490047210d8e571273c877078b6156ee078716c63f92b6ba6388a6a8e4b916a7e43f7697f45a76946fb27688e61f86853aea966f8971d666a02436508e83264c1de4163bcad9962f27fa76181dadc5f80e3455ddb09555dcf7bb75d89965d5d8971d35cd60da05cbf5f945ca33a875c4808005c17a0445b88dcbf5af02d3f5ae44bcb5ac14a6859a5019b597edc38
  | 6, 2 => 0xe5ec747ce5723185e4d84ca6e3915700e378c12ee29b7d54e16045b8df9991cddf1c9c47dd20b77edcdc8779dbc56947db6d5e2bdb63c9aadb3d6ce6dacc8cffda9c6dabd95aa2fbd8e763bed7827b66d634ea11d5cf886ed57702f0d4f0b6d8d487e9abd2c856c1cf93217fcf59e732cf0f02fecd708399cc4f04edcbc215a6ca93ac71c78c077cc68c11acc3d6cd10c07acbcbbf6f1fddbf16f4d3bbbb1634bb8708cfb83dcb28b7309c16b50a0bc5b48c8f75b41757c7b122341aafa0ba90af98cc79af59778faaaab21fa9ee5938a831fda4a5d7a224a5c3bba6a4dc8082a420a099a3111890a2248bc0a15bcbd2a014a8469c696d6b9b31ddd39ae834ed
  | 6, 3 => 0xfe5b9d0bfad3ce95fa450b10f9d77524f9aef1f9f9662744f93e5c48f8b7c020f4e23761f3f85725f0f64f1deeb29911eda06138ed2363ddecc983caebdf407cea936afbe944347ce8919936e867b7b0e7c226b0
  | 7, 0 => 0xdf55ab60dac57240d69f8b30d539dae0d4096dc0ced781e0cd582ae0ca660d80c51f0e90c4aed7e0c33e2950c0f1ef80b4507a70a91bd830a5779500a4866b609f9386e0975d7d20967e0a00915a7cb08ff05a50894db8b086fcdea085d631f0854b33407e8b90407afb533079798d60748f8370703f3cf06e2624606d864de06c574c406b831c806702c4b0609641005c4403505a15f60057d9fd90562d82e04bc783904b3b9c5047e33be046c56c70453a71604311bd20414915903747a5c0368d790034829b802af43b60285c8da025be6850218019b01f65bcb01dd0ad401c0a2e701701e9d0139acb000e7463600ddacaa00a77701009cca1d0049b348
  | 7, 1 => 0x1af33dff1ad303bf1aa030a61a9e5dc119f6988819c44b9919a37236196ff48c1967a0ba1958a0a71931313f1923326719011df918fa93691874ded0185335d21813dd1217c643f817bbf6e51775f570174963751700d23a16ff47ca16db87d51683187b166030cc165ad6cc158a5a4a14742edb146ac20b13cca60e137d159a13675ed8134c178f132f3bae130fd46b1302902812dfbd1b126ee6ee124f981e124bb9ea12373fbc12344f22120d0f3e11bc74d31164664f1145b3e5113bba2e112796b71101aadf10d0e741105fae6e101329a20fd4a5750fd0eae90fc1bf1f0f944e600f6354fd0f53520c0f2360c70f0d46db0ef32bf10e3a65150e07e7d7
  | 7, 2 => 0x290bafe228eb3d4b28c82b422891e9e2287b3a162879f2b52849f1e827805611275f683d268b5817265d76572650a4c825ec2acf25c134f62546340324bed15324b2ba812491b93823f4142323e7aef323d89a0723a126b0237cdf75231a64bb22bed4602273fc40222105b121f97daf21811b9d2141864720cc784520a245902095c482208e22142086e9f0205b4efb202c095d200d1e751fd4b6831fb48d941f989a2d1f93c0b81f0d534a1e4eeabc1e01f7391dff30a61db4c58e1d9d66c01d910a851d5f1f341d54a8761d1043301caf01861c71e4881c4dab911c1b4f211c159b971bf5e1041bf30c731bc4a2331bb491571b8667f21b37b0251afeb1ca
  | 7, 3 => 0x336bcf103347b6d53300750432dee43232988ce532607e9c321c086431e4291431d1dc0f31cb1f3231b8a78d31554b22313a5c54313229d330be633530ba657c30ac60643096061d308333003061e1e03020404e30166e86300dcf042fc3c1782fb9dcdc2f9746aa2f890e292f8046622f3b37e52f30353c2ebf4c122eb9c2762eb007202e9539902e51cea52e36586b2e2afef12e08965c2dbd69052d94e5da2d5eedfb2d3c4e342d1f897c2cf997152cf1b2a32ceadf432cdd6e902cc91d662cbc75032c76e7bc2c6000622c46766c2c0bc31d2bc41b672ba14e5f2b986fc92b87e9732b18875c2b0e75fe2aafe87f2a02ed9129ea6020295b6156294e8bb3
  | 7, 4 => 0x4127fb8d40b0f8cf40adb8bf4088dc53405a00c3404f96db3fd297383f9658e93f48fca23f0ca2f23f0b15ba3ea0d5ee3e9706b43e60d2653e5784fc3e5214dd3e2400eb3e1a93f73db5a0413cd24bcf3c8230a43c766e513c74cccf3c6736603c3132a73bcbb1963bc53a363bc32dcc3ba5cbe53b8dcaae3b56b80b3b5471c53a9d51493a7021c33a67699539cae2fd39c351b3393dcc743926d0fb39170b0e390a1faa3892a31837ffac0337d726b937b7f2a037246ae436f204e136e9b4de36b1bf2b363e06d3363db5123610934135d2ac5935c8ed59355ae64235595bd234fe19b334e232f43489fd6b342ef2dd341521d833f4f10c338ca3333382ae1f
  | 7, 5 => 0x4da656434d9065bf4d4045134d3320ad4d21f0954d11f1314cb89b3b4c940c4e4c5c6bea4c350c634bf7bf074bec6c984bdef1464bb902034ba522554b9524194b8ff42f4b4d97c54b0bc8984af7ca634af6c6034add0e754ad913654acb698b4abd17144a9105ab4a80849f4a01d85b49f283d149dd75b7498dfb81496804224966a7df495d7fa1493fe1984935f30748d96bda483e998a4836fc75480d3d37473d216b46c36d3546401453462bb2374611317c45da05c445c7f056455e72bd453a480944c5664a449cab7f44902830446036eb444923304434ab204417dafc43c02be1431e5fe642e0fc8442d1484942bf322f42b07a5d41fe3613412b806d
  | 7, 6 => 0x5b839fc65b0364165ae63bb05a7aa1765a3f1ea55a25d20559d13eaa598fc8a559775ad4594ea54058e63e39587c4011586024035843081a57e148c157b3b76857896fd0578360915780e503571f670657070c4f56c64e4356887ab056875f7656650c995627727b55d71e3d55d15a3455cf124055a24069551a3588549a8550547a41505476faa35463fdb55406d71e53ba1c82536a91e25342b96e533f520a533daa60530eabba52ab4345527b426651fa356a51bceae651755fe35136c8c4511a28bf50ffbcde50e7c41a50bcc399508cb81250163bdf4fd735c54fd0fd9e4f52bb704f07017e4ea8df604e6491014e565e714e04f6154dcababa4daf738d
  | 7, 7 => 0x6770f19467501ccf66c92d046643be066609321c65b6472165a07173659b0385657a267a653df48665019c1564e7d4c564e4a61b64067e8a63e67dd563e0daa3632f8c2e62fb621c62e3bf6262d50a1d62d1bbfe62ccf2c462a1485e627e3655627501436177b46f61434150610e0eaf6101f15c60c2b5c860c1d93160ad96c660a9d6ec60a49185604efb1b6026668c6008f1465fe2f2035fc39fa05f57bf115f4c422b5f2c42f95ef28c9d5e3f459e5e2af37d5e0d79de5e0501665ded0e415db06e0b5d8b50955d81b6995d6411ef5d6247a95d448e255d2251fb5d1cc4d15ce7a7d85cbea7345c8581a55c74a7ff5c34b5515c33a1f05bd404c65bc5721b
  | 7, 8 => 0x748ce2ca74818683746f70fc74262cd673fad5ba73f9fb9573dc929073dba24373991b2e737609257318b350731551ac72e8399172bf060b72b8d057728c1df772562a0c71e38252719afeef719899b9716dfdb3715faa2e711525a370d5566e70abd6ca708d871c70833a4e706e7105706079156f776f6e6f61bd9c6f4ed3d16eaed9536e62e1246e3149cd6e295eb96d97da976d9299316cb680176bfb4b7e6be78ade6baec7116b828e3b6b7413c26afe209f6af397156acca3e36ab67ff26a8fa54c6a5d6d8d6a46781069d17f0b69af6825698a675c69745b9669591b7d68da98a768d49d9f68825ff868493ead682b5ec467edfcc667be2113679e9220
  | 7, 9 => 0x82cf094782b6e3048297c9b18269d1828265d08382649a20823aeeab81d3c32f8159c9f08110468180ea673580e6c36080b9fb45809a2239800a23d07ff077797f570ff07f0181c57e1641fe7e09bf007deab6337dd0fff87dae52e77da656337d6c15fc7d13eaf27d0d2faf7ca344277c9707977c69a8ba7c35fc257bf5e21c7b4e07a07b3c6fc47af61b537ab94d377a804b167a290b277a05a1ee79fe75a079f6d08479a807f8799058d5796f777578c7996a78bfda43789757187856e101783dceec78273e6277c2d5b1775bb929773f775e7713c9a1770b5dba7708dc6a768856e276547652763e52c07635c756755bd4ce75313dfe750cc31e74faee9b
  | 7, 10 => 0x8fb89bdf8f212ce38f0e14ce8eea1bbb8ee289038dfc33d78deb1aab8da333cb8d9f7cfb8d8eda678d31ab898cd24d598c7cc56f8c5bedf68c492e8e8b85b21b8b1197d98b00c48f8afd74be8ac96ee18abe55c88ab5742a8a6c67b38a666e7d89a815928972a068896c9c9e8955c375894eb3d1892a42ff881bae0987f5ddf087ef607b87c5dd09878ee184878029b2876543ae874670d2872eb1a786c4cffe86a47f5d8698f625867a8758864a1761861c2e0f860a47fc860495ee8530b54b852758b6851dffa684931988846c584a846045eb8422344c83fff40483f258eb83e6ada883af0ef9836a6438834dc40283276b4f8327345182f8a7a782e82114
  | 7, 11 => 0x9c5cfa4a9c5450049c39a28a9be8896a9b69b2ca9b3747c49a9adfa99a8f70539a757b5a9a63a1d99a53094c99e8769b99a96ef6998c79b1996a544a993a630598ede31198da5f1e98d1428798a7d22298a714d8983f724e983e43a297bb0c7997b27a7e97acbdb1979656a29757991a9741ea3197047a5c96d51fb796c5f825969f2afe9699d7ee967bdb71958aec58957ad5039574a0109539aad994b0cd94948bb7a093dbdd1893cc4e5a93921dff93646bf0935e097d93023c1b9275fb829258c13692479861923e8a8f91bbdcff91890b86916f65b4913362cd9127c9dc9110daea90e1406c90bc018190892e689084bf17901edd428fe1d7028fcb7475
  | 7, 12 => 0xa84c7657a8050626a7df69cca7ce4ed5a71f7285a70ff54ba6d67604a6b6a45ca6774b95a66ecf14a664adcfa651fbc7a640357ba637c91aa6317da9a62644baa6122c92a60554f0a5f6ccc6a5b7b460a5ae07a4a541c22ea5131d6fa4e4364da4dddfcfa4d3afe8a4a9a228a49e2640a445b05fa37e9414a2d4b0bba2d128c4a2c66c52a2b7fc6fa2a2bdaba28f9fb3a232fd31a20951b7a1d88848a13bc272a0fd57dfa090027ba02f9283a010f3e0a000b1c99ff826e09fa9bde39f25729f9ef5815a9ee8402f9e9ddfd89e6437d89dede79d9dbfc3e49d693aad9d6738219d577f529d46d0fb9d3b690a9d2c109c9d1992669d12b76f9cbc98229c7455d9
  | 7, 13 => 0xb69bac16b665f7e0b653d341b636c3c8b5c9bb84b5a4d64fb5a174f8b53d832fb46086f6b44b4698b40e8a33b3e5304db398956eb3199e44b30c7f63b30ae19cb2f7f76ab2f71c90b2df2d80b28eac9cb203ce36b1d7143db1c24a7fb17be717b0e010e0b0b93c27b083ae49b05e22f7b0040d53af9d1730af4220a6af12edf9aecd5a69ae98a93cae5f719fadcb1738adc0bf04ad6c4fbcad269335acc4bd5cacabc3d2ac1fcc24ac124d99abf99103abbbaa1bab8d39dcab5b74a9ab15b541aafffa6caafa63baaaf3e85faacb30b6aa4fffd9aa1d5a1caa06e06baa06d6bfa9f54c86a9de97f6a9c19100a96babe1a93de178a8cdcb30a8b2df49a8879c58
  | 7, 14 => 0xc219e298c219a844c1fdc12dc1e6d52bc1af5cdcc19d0f9bc19019f2c18604b2c1816788c0e45179c0ad224fc082a4b8c047c27ec03e47a5c03691f8c0160020bfdddbd3bf9a88d3bf55d6cbbf4c849dbeb6bb41be8be309be5ac951be4758f3bdd6c696bda6d551bd8f8998bd67066dbd57b953bd5007a4bd3adb21bd071ab5bcdd7662bc9c0c5fbc1ef828bc1796e1bc0d8811bbc30386bace1b3bbaae640cba700658b9b17a84b9b0e6b0b966b376b910bf07b908a40ab9042b79b9012b50b8f8d12bb8d0c4b4b8c6f41fb89a4bd5b8428aa3b8407714b7eeb56eb7d46b43b7ae08a2b7abe818b7a1f54db77ba6d9b777c4cfb745e89db72f2cf1b6c11026
  | 7, 15 => 0xcfa4cb5dcf8fac33cf1008b0ced644e2cebd5b67ceb9c2d7ceb2a2c4ce7418f4ce143b7dcdf784aecde4a846cdd54932cdd1fc9ccdb5eb8acda6858acd97494dcd955fcccd88a925cd745317cd726d92cd5ae5fbcd3d5fe9cd1e72efcbc5e90bcbc0b069cb67d928cb64243aca8e7499ca6dabcfca0578e5c952a32ec93dc6ddc8c49cb4c861f688c81d73e1c7f327ecc784c775c6f73229c6db6c58c6ba2a7fc6ac3bd8c654369ac639282cc62dc337c5ff39a1c5f8d7a5c5c6048cc5bb06c0c5baed76c55a2a10c53bbd2ec506b13dc5032ca6c49e94e4c491dd22c47e3942c45f68f8c398714fc3376a2fc2cd0c77c2af464cc28f84f6c24e5a2fc244f79f
  | 7, 16 => 0xde8e167bde8dc344de842ec3de5dd1ffdd777b33dd1950dedc8abbcedc71d6f2dc414afbdc3ecb7bdc27e956dc185a64dc16dd87db8b9fa6db8b2296db57c61adb33a2eadae8fa02daca731edac952a4dac79d07d969bdaed962ace9d944bbf7d8efed87d8ab8c6dd86c86d8d7547389d74b9fccd7064a02d6f70c71d6cf9d79d6cee20ad6867c52d6338ffed61e9a62d613055dd5d00441d53e2f9dd4a2d4acd46a395dd445b925d43ee6d4d42cda16d409145fd39c51fed387fbd7d2f06e18d2dea27dd2ca58bcd2ba8ec5d28a48fcd1bc736dd1b7081dd1b12bfdd17678aed14c61b5d108534dd0f09988d09a36e9d07a79c9d0343197d02833bacfcce651
  | 7, 17 => 0xed3c9defed0991efec953893ec84cd3dec649995ebe9a055ebbf6fd7ebba85faeba62559eb9028f0eb8e4cddeb8d1f50eb5b6847eb31f22aeab87239ea2a57a9e9a35f3de8bdf12de8a59ddce88adf22e7c77049e776ca17e776c717e772088ce74ea068e73c13c8e70ad82de6af0601e668c321e6249c66e618b202e5fe8281e5eb0704e5d9d306e519b546e500e72fe45e84abe453c108e42b15fce3e840e8e3e75bade3e02e5be38693b2e35afae6e29b2344e24d3f82e2443485e243d4c0e23d0160e21090ece20e9720e13de105e13cfe9de0f8803fe0c3e70de01c9ac7e00806dadfdf8bdfdfbb6003df5e5e6edf293675dedfcd84debbf3e3dea88205
  | 7, 18 => 0xf85107b4f8029c7af7fd7f57f7efff24f7db01daf7bcc0f1f7aedcd5f75ce064f72cb833f70c3badf6fc0241f6f0e634f6bee892f6be1b59f6851e78f66e5f27f5fd26dcf5ef83e5f5cfbdb3f5cda1f4f5aa601df5a8419df53ae9b1f51d45bdf4e6690cf4e3d6c4f4d3bca8f4cd8230f3f424f1f3e928d1f3cf99bdf383f695f35513bef31cbe89f3077764f2fce8b4f2f19ae5f25056e8f2426102f1e4bf45f16413b5f1558e16f148d0fef0ffd9aaf0f93e04f0efa983f0e53804f0b332d3f043c8f6ef237065ef189e53ef11549cee9f484bee994dd7ee936416ee630395ee5ea42fee5c41c7ee587d50ee573222ee232b98edc8dd90ed828e9eed7f06a7
  | 7, 19 => 0xfff9a920ffa51c9eff7f6ccdff2af262feff169ffed01455fe9edf05fe9888c1fe2600bafe1ca0f2fe172c6afdf39789fde95df4fde618fefde20363fdd85e3dfd9c6aa0fd8d0b63fd5a7d4ffd3f6a72fd3cf676fd3ce2a9fcf9bf17fcef2995fcd3c5d1fccf5712fc84f220fc792c06fc6ebbb2fc64b55cfc29c4fafb762a92fb531aaefb44f4a7fb3c0fc5fb2c27e1fb15e084faec58acfa88a085fa76bac0fa4d8e88f9fde3c6f9e36ae7f9ceb346f905cab7f8b10098f87c35dcf860be5e
  | 8, 0 => 0x13172ba7127e08431203cd3d11f56dd811aa665d1134d98b1133706110fb98ac1088948f0fd78a7a0fccaf800f5790440f3fa5900f3ad1d20f2555520f0eb80d0ebc67fb0e0815b50df8ccb50dd52f760dcb36fc0dc84fe20d82bce40c773f860c0d30c80ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a39349c0a332f510a318f150a1983df0a165c0409de22d1089092cb0833f08107db97c8074f616d074f5184072b4421069910f8068a022605dedabf053879fc04d9263804c063540455b2390449746d0437229603c5ab72036a1861030b9f2e02aad2c5029f3d0302364b0c01dbcf08012c95250109c30d00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x2b6edaf12b6a57012b61d0852adb030f2a7f57d22a709c152a4383fa29c1469029bd37e2299e18fb298a64c92946da27292cd5a028c93b4a27700177276d1af3264ef7d7263c19f42629e4ba254a64ef24ebbc022406283b23c8f7f123771c992337f35b22a83ace224ab559223364cd216a7a5e20fe59dd20e98c7920d53b2f209f677720413c611f6c42e51f598dcd1f233dd11e9031351dedaf2f1d6cc1251cb620801c4f9d401c4f95081bfa5e071b7a5e6c1b5837d81b3c369e1b23c1681afe2ed51aea0a4d1ac0a6871a0a904719cec221194af0fa191da05118d249fc182316f117beeb92179e92531795e897165c071915c9f8f413d5d6711344524f
  | 8, 2 => 0x41579f7d4127055141063c8740fbaa51404f1c0b3ff68f7c3f565a033f3c68383ef803273e95daab3e8e344a3d79f0be3d5b38783d4653de3d421e443cecc7523ceb48163c82caf53c5548163c1a0eb13bef7fd43b7a38d33b772aa23ac240543ab903833a93fdb63a5d6d8d3a4ff2593a4adc8f3a3de66b39def1f938e13390379bce51378e462f37839df3375cae6736b8da2f3674907335d682b235758c3a353ad8eb351f28e73517af4534b61b21346eef69342fa729340a2dc333fa8a6f32624d2e321af59831f62cad31cf51d531cd2cc231a908833157935130dfb2f82ee480802e5e87332de250752d5db3a82d4e2c012d3e919c2c07c3d52b760615
  | 8, 3 => 0x56bc14ea5628883b55b0691a55802c59551bf51d54faa4b654e7127f54c439e754b439e8547a381d5408293353af9a6d536d36bc52d9dbb352bb119b5288adbf528823fa51e8ca485169f3c25146eedb4fb656414f47666b4f3dc68f4f23b3f54ee79c974d654bd94d625a1e4d4d1ae64d1f0d0a4d0926484ceeee9e4c976bcf4c3413564c197ce34beff0934b8bd0864b68370a4ad6c4c94a3e124249e3d24e4982a83a493fdda948729a87485d335648262bfc47e83f4847aa8650479b573f4732c7a1465f8381462e36a1460f73274601619d455186bb4518904744cc331244bce07c4424224d43ef3faf43cc671743007ac44273a13c41ee016441bedf38
  | 8, 4 => 0x6ccba2d86ca5b7746c7230226c3fb0cc6c3b3fd86c2af9786c21c35c6be59fe46bdfc9916bd100ab6ba28d866b6945db6a43e066696c7d4d6929973568cac957689a8b93687be4eb686b79bd67c38335670c27f966a83bea668492776673a3f3661c891c65b7cff065ac0cb865a9e554658d4dec657e3cb164fe0ced649c97a164981988648b31c763e0daa3632cf898623d59bb61ea5a3f611f4c95610435b360e283725ffebdc45faa0f485f0070025ec4e5225dfdfb1f5d9313835d2be6265c99a7b05c6d87de5c2fe5c95c2d31435b642e405ad63cb15abc8ed05ab1743c59d44cdb58d9d4175843cc14583a9aa15709eed657071c3856f6dacc56cab362
  | 8, 5 => 0x8166b8128160916380bf2f298059a2527fd0a08c7fc58d287fb76cb07f3218677e66cd0b7e1a41d17ddf8e827d7af2fe7d6c23487cd1c3137cc8d37b7c5cd0ed7c5139427c493b477c29ac4f7bf5a68f7b71e4607b0410d47aa961167a915ed17a73dcc57a72d59579eed83c79eac4a479925e6378684b4e77e7dc9d775fe21d7703944876c6f065769239d87656ba3b75a3384475835276757c98e97546e97a75001a6b74b531aa74a06e047433b9e77432ac4a73f2d57473c806ee731551ac72973ea3722f1a60716e180b712eded371246430706ee5426ff842d26fe334a96fdfd4706fdeeb236fbcfbd86f7703606efb5b9c6ecdba586def1a866ce1db26
  | 8, 6 => 0x95a5e4029579d74f9575775e9430861d93ed392e936e5d7d92e93b1e92e0a5cc92b76c1d925f47ca92586433916cbbed90bff9e990bdf75290af3f809073265d904481bd8ed83cbc8ea617348dbb17a38d8d8c8c8d6196138d217f1f8cf9d90f8cf5db518ca08ee28c7642ed8c711cae8c564a1f8b44b64e8af104c38abc432d8a80765f8a4c21108a31c0758a1e349e89aaf21e896c6154891d8b738900296988f3d1a288d9bf0887eccaff87d44ae6879cb8be878f7c00878bfb77873abcfc85a5fba685618e7785096e7584a4eb09848e7339847d64f584515c62843c7a3583f51b85838f1173835820f5834f78638338b34d8335bccb8245fc6c81825f16
  | 8, 7 => 0xab8343f3ab24231eaa8f5ebaaa57ed2ba9dcb0daa9167427a8b166afa87d0737a854886da8249728a81a4110a7a52599a787170ba7325707a6c36e48a641cd3da637c91aa5e1048ba595d4a4a54897d8a4df4548a44f8f04a445f1fca4219285a3bc95ada390573ea2856c09a1b7ccb9a1798e48a0cdf1f5a0879d3a9fe86e8d9f7083209f665d639ed6f20d9eb37de09ea809f79e87d3649e7fde839e6b37349d88b8ae9d68ef7e9d5b548d9cacdeca9c5f7a039c2db8489b2729919a6fb1559a64342499ef25fd99eba47299d191d899601a5b99563c299953801d98cdf0cd98a02c33988a940b973ed5bb96bfd52d969dce7696207c3895f6170295cf9faa
  | 8, 8 => 0xc25b793ec23db30dc2054b3fc1c961a3c1a17268c1905420c174ce48c1162fb5c0b1d38bc0847af0c0277fcebffa6377bf932072bf6ba5fcbeaa9bedbea0b357be46a967be447e4cbe3cff8dbcfc50b1bc493651bc1bf5eebbec2fc5bbe65413bb73ec4ebaf6b536bac7e909ba5dd02cba193071ba0fad65b9a9397fb95728e1b917cd8fb91526ddb8d96746b89cf869b87c35b6b873dd03b7687b7fb6e1f9a3b6d8d75bb68da774b6074455b5f3d32ab55cf615b428e0a8b4005fd8b359fd8cb29d1a79b2716118b1b9b89cb07cfb78afe6373aaf18598aaec60e88ae13f666ada8e087ada2c284acade3f4ac905a35ac88f15aac0707d9ac03c689aba80171
  | 8, 9 => 0xdb22e5a3da3e4308d9ce1a0cd962ace9d953f517d8a178c2d85ec19bd7202886d714b7dfd5785759d56a2110d4faffb6d4a1fb70d4950c5cd4029aa7d3803890d3261dd9d2ef3c3dd2e7ae7fd2cc32a8d1866965d170931fd14d2c02d1300d07d12c9509d0a58c92d0a04b2ccf3c511ccf2bfc21ce88a557cd75390ecd087d4bccaea0ebcbfcd68ccb82b72ccb56f0a8cb4cccc0cb10881bcb0bf4d2cb078035caea6e3dcad798a1caada87dca247a61c9d63b18c9a9074bc93813c2c871ab81c85c2247c7b2b977c77f12c8c749d4ecc6ff1725c6961c3bc5d12534c5abd254c520b378c51ebd74c4724e40c401c7bcc3c94e1ec35c2706c31a71ffc28895cf
  | 8, 10 => 0xf4985f28f3481209f2d294c6f2d2750bf2cdd8a2f1714c2bf110d2ecf0fd7c3cf0fa02bdf0f93e04f0ed0e96f0cb414af0ca0198f0c94cbff0af7675f09436ceefced22eef86a911ef7f5168ee43f5cfed407379ec49cb77ec02065ceb937f53ea1cb7a9e9c11186e9b49d18e9b0e5b2e98d012ee955a311e92179cde90c618ae87f2d23e7b46f4be7a23e5ee7484ecae646e807e60659a2e6004226e5b9d19ce548998ee5443967e4f1973be3e7eb29e39c45fae37423f2e2b31bb3e1f7d916e1daa23be1b418c1e152439de079795be052c65fe02ff8c6e0197569dfdc66f4df3041e7df2178c2dd999779dd4e61d9dcdb46dbdc6d9039dbed03a1db9620cc
  | 8, 11 => 0xff4ee851ff42f187ff1600c5fe02d276fdae81a5fd23babefcd07d12fc519ce6fbb7c077fba678c4fb7f6cb6faea3f8cfa8ae9a3fa15893bf9cf5244f9305a69f921b10ff7e6f7f4f6ba45b7f6b1a46cf6775773f65a6128f5fca222f589f083f50052a3f4ea3e47f4d53b27f4a87c20
  | 9, 0 => 0xebbf6fd7dac79d07d292fa8ecbc2a3a1be137c31b2f317faa31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e586cdc5d3dd5d1c115d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc2182400000000000001c000018262100000000601220000398828246000000119310800000ab1882980000000000000400000ca9884000000181310800000020a601000018c6010530000000c620a400000000000001800e620a05180001cc41402300000000000000a00000000000000000000000010000030012200003aa861886000067015414c00000b31882980001d56310530000382c620a600004758c414c00004c0b00a98000119430c43000021ac620a600003058c414c03aa8ca18622000000000000001
  | 1 => 0xc021a4000000016038800000020a0510000000405002000000084a104000000019250800000000000004000000000000a000006201440000000150388000000000000048005563105300000006081c40000000c101880000c0b18829800018d63105300000004c02a400000005805480000cab188298000000058c020000392c620a60000000c102880000eca186218000189631053000003cc620a600003558c414c00000020a86100000000004110800192c620a600001058c414c000000000000018008563105300
  | 2 => 0xc422a40000000850388000000000828800000046494200000000d02a4000000059450800000000060080000002140620000000ca8044000000105008800000002a091000000045514200000008c80c400000000e048800000030a841000000005812200000000b18840000000c4008800000013262100000006110d20000000030244000000019150800000001409100000004350c200000008682440000000d800880000001aa6a100000001640e20000000010244000000195430800000002a0b1000000005905200
  | 3 => 0x8618840000000d5038800000002a0110000000610d5200000002a8a8400000000203880000001aa03100000000540620000000c002c40000000020188000000300429000000016012200000000b00c400000001532480000000820a9000000000012100000002a988400000000202880000003086490000000314c4200000006481c400000004103880000001b28a100000004150d20000000c020a40000000c9018800000008203100000003649420000000608044000000000054400000002a4290000000068c4200
  | 4 => 0xa9884000000055008800000021a621000000041412200000006281440000000d50488000000000808800000041406200000006280440000000000184000000000200800000006905200000002c824400000018143080000000326a100000000010410000000648244000000059250800000008209100000000000e1000000000004200000001602880000000328a100000000580220000000c202c4000000015414800000010a0910000000054d5200000004ca284000000085210800000002c60900000004140e200
  | 5 => 0x649884000000041310800000020a6210000000254942000000086814400000008531080000000002a080000004340220000000c4a0a40000000c932080000001820a900000006150c20000000208804000000105354800000018809100000000585520000000c01924000000000058400000020a0b1000000016500200000000b18a400000018c05880000001aa62100000003100e20000000829924000000105104800000002a0a100000006250c200000006c00c40000000c130080000000aa051000000041485200
  | 6 => 0x2a8244000000016214800000031a82900000000010c100000006282440000000c90288000000082051000000000115100000006c02440000000c9008800000008201100000003641220000000428144000000105304800000010a011000000005455200000000c824400000005800880000000aa0710000000054c5200000002a80c40000000d90548000000000608800000020480200000002c82a4000000195414800000020a82100000000590d200000000a814400000000a038800000018209100000000180a200
  | 7 => 0x128200000000045040000000000a08000000000551000000000210200000000020440000000006488000000000d5100000000010a200000000021040000000004a880000000004110000000002002000000000310400000000005080000000010d10000000001902000000000350400000020a2a900000000180e200000000b1aa4000000105314800000002a869000000065412200000004c824400000010d038800000002c649000000005841200000008680c40000000d50288000000302829000000035402200
  | 8 => 0x3144000000000848800000000080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10000000000070000400060000000050200c0000010040000
  | 6, 0 => 0x68502a110000c000000040280d098482200000002000000001e0e070001a0c0002c1409
  | 6, 1 => 0xd80038000006c1a000c8001a000c800121a0c80000000000000140000012180005c2c00
  | 6, 2 => 0x344a000000048231100036000003442000a00000000d80036200f000081f0f0740000
  | 6, 3 => 0x1589c36000d8a85200090a41c280683c0019138001a00000840000130640010028241a14
  | 6, 4 => 0x6834341000008002e000001a1e00090000f000005a0f07060582b0006c000d00000560e
  | 6, 5 => 0x15800640d0883400100881c240d048c4201815800100a0c0c05e12000341e00000604200
  | 6, 6 => 0x180034068241609000001a1e088103033080600000
  | 7, 0 => 0x208382440120001a0d070602438000e47e00000f87a351e0ec723a1c8e06e36070006a13
  | 7, 1 => 0x108e4701a0680098122592892380c1208e1f23034300d229105e392190830350c0e06a0e
  | 7, 2 => 0x9084703b1b800a639068001c521c0e41a240014070001c1441c0d280e09e4e268e47021
  | 7, 3 => 0x2c834b0001c95c1a0d1784c1a000003480382b0d470001c0009e0d1c12c0055108e40054
  | 7, 4 => 0x6800725e070341a572a8dc6a5d0005c265c2d8006a2f228e00052000007a5a2712c1c18
  | 7, 5 => 0x2b19c9e2a00000263909998706500060c855319881a13308d46a600017c305007148a22f
  | 7, 6 => 0x79701c000d048006f000d46a6e368f41a002d1b01a6b3504c6a0d34800d039108387035
  | 7, 7 => 0x2f838ee35000d4ec0e001d480381a800a40e2b800a274098d4e6720c048e2001a9c02400
  | 7, 8 => 0x1b1d01e13068001c7c3d800007a0d060ce0e0c190700d3c8f8004f1a9e000351a8347200
  | 7, 9 => 0x6a2070870c218007410a1508834106102181a9341a8000084300e1c00024383f9f8ce7d
  | 7, 10 => 0x919cda3827000fe8b0984c0039001e00038070001c8a3706912181a800263944100300e
  | 7, 11 => 0x2484254000486e9148034d21e000006a362d884708f06a390035468351800068002400
  | 7, 12 => 0x280e4a4000680088001a84c00950684928121aa4c26181a92c0018000389612430001c00
  | 7, 13 => 0x4e00136214d2209c121a9546a991c0e0aa384c1309a184b8bc863822a581c521f8602600
  | 7, 14 => 0x4e0343c181c03540004f9dd3c122a0e114211b8d472123a2006a531a834f64d1c0d53a00
  | 7, 15 => 0x1a884a40d098e01a39099a400a20004c6a0e09000303850838ce4f0004c724b068e10c75
  | 7, 16 => 0x2204c0048541d0ee350729c24a61ca94700d52000aa1206a706a210003470a3068845e0d
  | 7, 17 => 0xc03472740683400383393c00703104ce835000001a0d0d2b13e0d55aa872181c2a4725a
  | 7, 18 => 0x9039640058aa10c391a8e40038070e160830c0d400af2b0487038400495c690fab4ce35
  | 7, 19 => 0x481e0d0d0e16276090d470002d8e400351c0d4dcb344800ee9f1900070350984c6a9c
  | 7, 20 => 0x48f4801ca489a395a8e41c911c238ce0d1c1d11c380703824351a83c0021548cd6877
  | 7, 21 => 0x549f0dc00448341a385c84d702f5b8d562132c8e10cb64b0341c00070841c0e418d40038
  | 7, 22 => 0x6839588e000d538180022138000680026001c0001c0d17ac400385d9d01aba3a0d4260d
  | 7, 23 => 0x3ba317c0d06af46a0e0c1d55e0e1c04ce6761cac544001a885248a00039780d488007021
  | 7, 24 => 0x683482350c03582b31a8e01a001c060983e3d0394400090e41c130680072356000000bf
  | 7, 25 => 0x1a938900d0003588390d04800c32183938180f1349e391c0481a391c2214a3552085847c
  | 7, 26 => 0x31c72c65b000700000001180d548e4eaac00314009f068481a12000342400260d51413
  | 7, 27 => 0x6b299213000e54aa4108d42400218e0000d0028ce6350025000c81a84824001c084300e
  | 7, 28 => 0x549c000415627c70002d861683f0983c1cc566000703e0b1d01a001e32c2400248e47444
  | 7, 29 => 0x1a8d41ad1109284249073419e44090e41cce4a07c706d0000070002810c00cd068348413
  | 7, 30 => 0xec000006959a838248d4d80e58849a664570e026821c22d6200268007043173487238
  | 7, 31 => 0x68841a216b8bc30350903824a96b0d568d51c83470bd06940300f0716c8835070d41a00
  | 7, 32 => 0x1c84826513b8001adc0006070db578e00076001b000381c8e1b4d95e0349a35003600012
  | 7, 33 => 0x101c2560038184501203826df1cb7800394504800180700116006e9e8c088280d562c0
  | 7, 34 => 0x7183470af068d52c762e084303809039786d1e884b40006b881c38618e49a00068346a1e
  | 7, 35 => 0x6b9ce6392b2cc1c67731900094073206a003d17c2400602d9ca3500390ee18000007057
  | 7, 36 => 0xe8fd1000000f81a0d1e03472c357038744d1eba4000f1c8d40039741ec72381a8e1847c
  | 7, 37 => 0x1c100000e06939d8431a83442420c3ac6a121c90c6a411ab146a0d06ba8000d002081c1f
  | 7, 38 => 0x1cc9c7409060000e003b528380c049900e2504892780683400001c838004906a300038
  | 7, 39 => 0x1a83824181c9581a961a8d424ee098386a00
  | 8, 0 => 0x1abc8c4121a8d41a8b072b918f1068386a960003430f02ebbd16991aa31205d070392cdc
  | 8, 1 => 0x4b3d41a35788e06a390c2646af21a8381a8c1a834c40e45bd12cae1a9c00000462b916f3
  | 8, 2 => 0x93dce0f11cb241a387b2b8c4ee45834700d64838240d000e4008c570007035068e00000
  | 8, 3 => 0x1c97470f8459c0c48c4a8001c0d380015c0d1a801e2700725872961a83516386c1647038
  | 8, 4 => 0xd4e00e79838000e072b8e00d4b3c95cf86c230b2f20716472002ebc470000698824f9
  | 8, 5 => 0xd41c0d460e5e20007034700e068d5e2352e8e532395703516fa1c2581a39799c1b895
  | 8, 6 => 0x7abd1f8961ab70245d4b0d4e0381c0e5f0381abf400fc2e8341cf9072b916621cbec7000
  | 8, 7 => 0x1c0e5dcf057049166264bc4ba8c000e4c4000c0001a8c7784918f7648e47299090346a00
  | 8, 8 => 0x2e8001c8b090d51835070e1e470780e41cf56e001e4004b0e00039068e4005d7f22c1a00
  | 8, 9 => 0x9084008c79189f6007b23000001abc4ba002e8381af978bb92c0e1c8359239458e41c62
  | 8, 10 => 0x2ebc86a387a8381a38800d472961c40400704a83a0000003cce00d1a838c4007f9c0e039
  | 8, 11 => 0x79be118fa381c0baae090381c35312b918397e8e5f61200259e4381cbc519012e8006a39
  | 8, 12 => 0xe07038073be04f2463dc1a39073606a007e0e41a12480381c621aa55e4214b0e07212
  | 8, 13 => 0x1a885e2961a8481c1209001f0f17f22cba38570d4ba3545839f61200000006207400e102
  | 8, 14 => 0x380341a001a8d4700d1a988005d1a8d4703977bc918f7790e0700d3803470127e0e0720e
  | 8, 15 => 0x1cc0070f200001fe385722c247006ab972b907189ec39000e06a0d000d470fe7c848baf4
  | 8, 16 => 0x780e46a701a8347062313d9fa96093c55c391abe470f2788381c0d8083830960c22de25d
  | 8, 17 => 0xd470ae460e1e438000d4ba0d1abc81d014b241e2381c40072961c800728b7e3e9fe5d
  | 8, 18 => 0x6bc8700045885fcfa068395c001a8e070002e8d4c4007e83870ae7898a048c06b25e835
  | 8, 19 => 0x92581c8b2e8386a0d1a8e6040e090e15c357f8e0703509001e4381a8001a90788e55c8b
  | 8, 20 => 0x1ab6000594b00024f11c0615c381c8e0e035458e400b9380e42439090003c35003c8c439
  | 8, 21 => 0x1c0d5168b782e41cf2812b9e4381c22c420006834c4381a9c118357925872121cbdc70f1
  | 8, 22 => 0x1a8e41aee09001e821000015c001a8e46a39791c072f11c0e40000092301cf1
  | 9, 0 => 0xe070381c0e070381c0e070381c0e070381c0e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 5 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 6 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 7 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 8 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 9 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 10 => checkCutEntry dom_63 roots_63 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 46 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 46 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_288 : ∀ i, 288 ≤ i → i < 290 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 290 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288)))))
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
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1273 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 1264 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1273 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624)))))) (range_split (range_split (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704))) (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784)))) (range_split (range_split (range_split z7_800 z7_816) (range_split z7_832 (range_split z7_848 z7_864))) (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944))))) (range_split (range_split (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024))) (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104)))) (range_split (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 (range_split z7_1168 z7_1184))) (range_split (range_split z7_1200 z7_1216) (range_split z7_1232 (range_split z7_1248 z7_1264)))))))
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
private theorem z8_688 : ∀ i, 688 ≤ i → i < 692 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 688 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 692 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336))))) (range_split (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416))) (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512)))) (range_split (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592))) (range_split (range_split z8_608 (range_split z8_624 z8_640)) (range_split z8_656 (range_split z8_672 z8_688))))))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920920324872160592027380088832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [13, 0]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_103204__k11_aux

theorem PEqualNP.Outside.V_meta_103204__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920324872160592027380088832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920324872160592027380088832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_103204__k11_aux.upper, PEqualNP.Outside.V_meta_103204__k11_aux.lower⟩
