import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96289__k11_aux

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

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x337733ff3377ffff337733ff3377ffff337733ff3377ffff337733ff3377ffff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0x1177ffff1177ffff3377ffff3377ffff1177ffff1177ffff3377ffff3377ffff
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0x115511551177ffff337733ff3377ffff115511551177ffff337733ff3377ffff
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x1155115511571f5f1357135f13571f5f1155115511571f5f1357135f13571f5f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_59
def pairsG : List (Nat × Nat) := [(19, 3), (26, 10), (42, 10), (27, 11), (43, 11), (19, 17), (19, 18), (26, 18), (26, 24), (27, 25), (42, 34), (43, 35), (51, 35), (42, 40), (43, 41), (51, 49), (51, 50), (58, 50), (58, 56), (59, 57)]
def r1sG : List Nat := [19, 26, 42, 27, 43, 19, 19, 26, 26, 27, 42, 43, 51, 42, 43, 51, 51, 58, 58, 59]
def r2sG : List Nat := [3, 10, 10, 11, 11, 17, 18, 18, 24, 25, 34, 35, 35, 40, 41, 49, 50, 50, 56, 57]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [65125579162371]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000000f0f00000f0f0000f000f000f000f00c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc14f93ebe6f9efffff9da79
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f83e0c631e31cdf8da39
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 6 := S_59.noCircuit

namespace S_91
def pairsG : List (Nat × Nat) := [(19, 3), (26, 10), (27, 11), (19, 17), (19, 18), (26, 18), (26, 24), (27, 25), (89, 25), (83, 67), (89, 73), (90, 74), (91, 75), (83, 81), (89, 81), (83, 82), (90, 82), (89, 88), (90, 88)]
def r1sG : List Nat := [19, 26, 27, 19, 19, 26, 26, 27, 89, 83, 89, 90, 91, 83, 89, 83, 90, 89, 90]
def r2sG : List Nat := [3, 10, 11, 17, 18, 18, 24, 25, 25, 67, 73, 74, 75, 81, 81, 82, 82, 88, 88]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [100447927075587]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 4 => 5
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe86f0d1b7e2d2be253653b0f1d22071c00f13c08
  | 5, 0 => 0xfb70a5dcf47f0e32f394248cdbfcdf458aceadd37e8536527083f37a4abce66939366dbb314a379c
  | 6, 0 => 0x7083f37a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c000000000c0c0c0cf0f0000000000000c0c0000f000f00000000000f000f00f0f00000000000000000000f000000000000000f000000c0c0000000000000c0c0000a0a0a0a000000000a0a0a0af0f0f0f0000000000000000
  | 0, 1 => 0xa0a0a0a00000000000000000000f0f0000000000000f0f0000000000000000f0f0f0f3030303000000000303030350505050000000005050505a0a0000000000000a0a0000f0f0000000000000f0f0000a0a0a0a0000000008080808
  | 0, 2 => 0xf0f0f0f000000000c0c0c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x19d404494e8429cc14288244188204
  | 5, 0, 0 => 0x1253848a9288205496070aa4a7501525385ea5385c05494e102b5253855250b00a929d605
  | 6, 0, 0 => 0x929c205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 92 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb75fffffffaef37ff00ebbcd6ebfd7bcefff00
  | 0, 1 => 0x5ee0000000007fa4500a10c4bde77ffffaf79d
  | 0, 2 => 0x7ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3346ff80c30ee37e000c0380600c03bc6ffe00
  | 0, 1 => 0xec000781c00ffe65c8f10e418623f0fc07605
  | 0, 2 => 0x7fe37
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_91 == dom_91) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_91 roots_91 goal_91 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_91 goal_91 := by
    have h0 : isConstB dom_91 goal_91 = false := by decide +kernel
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

end S_91

theorem low_91 : Lower dom_91 roots_91 goal_91 7 := S_91.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(19, 3), (26, 10), (42, 10), (27, 11), (43, 11), (19, 17), (19, 18), (26, 18), (26, 24), (27, 25), (89, 25), (97, 33), (42, 34), (43, 35), (51, 35), (99, 35), (42, 40), (43, 41), (105, 41), (51, 49), (113, 49), (51, 50), (58, 50), (58, 56), (59, 57), (121, 57), (97, 65), (83, 67), (99, 67), (89, 73), (105, 73), (90, 74), (106, 74), (91, 75), (107, 75), (83, 81), (89, 81), (113, 81), (83, 82), (90, 82), (89, 88), (90, 88), (97, 96), (99, 98), (106, 98), (105, 104), (106, 104), (113, 112), (115, 114), (122, 114), (121, 120), (122, 120)]
def r1sG : List Nat := [19, 26, 42, 27, 43, 19, 19, 26, 26, 27, 89, 97, 42, 43, 51, 99, 42, 43, 105, 51, 113, 51, 58, 58, 59, 121, 97, 83, 99, 89, 105, 90, 106, 91, 107, 83, 89, 113, 83, 90, 89, 90, 97, 99, 106, 105, 106, 113, 115, 122, 121, 122]
def r2sG : List Nat := [3, 10, 10, 11, 11, 17, 18, 18, 24, 25, 25, 33, 34, 35, 35, 35, 40, 41, 41, 49, 49, 50, 50, 56, 57, 57, 65, 67, 67, 73, 73, 74, 74, 75, 75, 81, 81, 81, 82, 82, 88, 88, 96, 98, 98, 104, 104, 112, 114, 114, 120, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [65125579162371]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 3 => 2
  | 4 => 10
  | 5 => 121
  | 6 => 673
  | 7 => 551
  | 8 => 38
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x48ac45fb2cb605cc
  | 4, 0 => 0xf8e4be8caa98fd50a5c7754c75e74de361ac4a725c97cf9558eea47250ff3c32481e4e7a27b0be1e
  | 5, 0 => 0x96875ab29527d0b09506fb1f8f9bc1b68508a38b84cbed6f84a1760a8443559e7d9393577d56b22d7d0c51a577368a0475c003f67556c8b76ff804936c88b3476be3a6066b86e73b658aa849639cae0162eeba7962395bd36204b7e05cf5f7e85add9dec59916a6d5705c5f256cfc4ce519a43aa50b09f2b4fe889cc4f43e0074a7c85a744ef1cee42a9bc28418761544149b3bf3ff6b7143d01f33a37f31c9536abd71f350b0e6334c292d4330b874f2e588c4a2b367dd42aa2a1782a89761928f7254c285f3b8b26b67f1323aa6cd0207281ea203c17f01e90a9321cb893c71b57d7ef15622d18147d5618115010500e5eccfe09e35e1209271d030425b043
  | 5, 1 => 0xff82e8cbfd46a6fafaaaa2f7fa8aeffafa860841f745a6f5f5a35223f51e2b98f4904b9bf45c52dff3ad3e97eba04f7beb1c3258ead413bde8840823e7565092e73c4fe9e6e72599e49792f3e2ff025ee10437e4dffbdb95dd5e97beda6df61fd8c5e5a3d8887494d7e936afd655a295d034d964d0148136cf1b738acb42ec82ca10abb2c9854914c95fd44fc955d01bc8da2924c85da9cdc82165a3c79ee982c40ec336c14bb27ac12fbdfab3f73a47b1755b3fb069ce11af1b6c8dab90987dab053be0a9be1d8ca7e68d78a77c6846a4a4dbbfa24a0ccba23120bba1d3e452a125f0ca
  | 6, 0 => 0x140f8686140cab4313a50aaf138e783a1368e6a613554fed12e2bb5a12c7aebf12671a6d11ccc235112c8f59109d99ee1079a9700f080d510e5eccfe0e11997c0dfcdd600de4505d0d893d1c0d5874dc0d56a6e10cfbc6e20cb8b9740cb143380cad8d160c076f2d0baed0a30b1ebdcc0b0cc51d0acd4e710a8b978c0a46f90309dc7156098a50d1093e5b76092fc9eb08c95f3008bddadf084c34d607edb598078d8f1106e3749906381e05061b319b05baf7360599f577055be6bc0559f36e04e4f99c04cef09602e4392502a7ba0a02a1904c0250c0a2024ffc3e020c306301ce527201a2cd1a016f63650150a3ec012ff42d0106864e004cd863003c01a5
  | 6, 1 => 0x2bcd0f552bb0dd5b2b97d9dc2b2528c029fdde3429c187ee2980fdca297bd6b42937382b2929769528df200327a39d002799ddc7271ea9d926ddf4c02693a7012682d3f5266201a72630013826022cde2522201a24dd35fa246c707523daaa29236e7841232b317522cbaba822715be02213d77d2191cf7420dc6f771fc3bc8b1f045aa71efe1b701e07a5031d4eb1ea1d42a4a21cd1b23f1ca4d8051bf6e47d1bd56c931b0dcc931acd47f11a8a0a2f1a38e9561a1f546919819151191d5aa6191c9f0718dc6dca18c38b01188e7333187733511861ea7b177e076716e6a9d116cf211b15e82b8515b248c71545c7d615352573151f7c2f1517db3414ba9ecb
  | 6, 2 => 0x4b8097534a8b5f5e4a7e881c4a7620ad4a2d14034a008eda4925fc52490f600648c6e59e486dc698476e9312460ee90145fa7632458f702843ac5615435caf9d4328825f42aaf96342a1262442a125e242199d0441e4e9c041e40c24403457703e69804a3de099023d99acef3cf7e42b3ccf84a23bd5cc463bbf744f3b0eb1033a15423339cdd026399b77f3396a2497392392e23895e29037ff5fd536fd4a8236b85b6636a26d7635f55bfe35d43cf1359f3a4f3522e1e434c292d4349eb34633be5aa732d7482332bec77031469165311ac2d030ce6f8e30ccc3bc3041e8452fc193cb2f2d86492efd9a262df4422a2dd847892d1433ad2c6401352bdfbe27
  | 6, 3 => 0x665ed23a663c4dee6623b1aa65b2cd9165670bb264f1669364789714640a53dc63900c8562fba50d62b20a18625b96ff6139ef086136168260d3110060c102ef608f69e0606b3f1d603460735ffe98ec5fc7fccb5f9979af5f36683f5ebc9a965e27dd905e1ed2e65d042be25cc5a1af5cb1033c5c25e6475c10c9c85bda4a105b9286915a93bbd5595ca7ad59047e4258a7baab5878ed5d58568aba57386d35550db61554e5624654d710ab54c47c1954837ddb53fa612153eaf25d530cf3a2529325f952594cdf521cd30051c63c405199e41450c2509150793f064ff999624faef8f94f3e79534efc7cb64eaaab584dfa09174ddb247a4da474924d78d07e
  | 6, 4 => 0x7d616efd7d18cb5b7d0f120e7ca873677c7ac7117c6cc4187c5872407c41fc3b7b4ceafa7b0506af7a82c5b97a1e2e1f7a1c3e0479bfbea8780a962777d7621377729d3976c2b06775d4e30375cd06c075c003f675a44ff474b9908b7464170e740b734273d7bf5c738af2ab733f24d6731afff872d5f55372c9e94f727cfbae7269a344720b1534719c2cef718365217116bef07054deae7049a8fe703a195170287d5a6f9fdae56f89c2286e13f9576dc929406d74d1d66cf970706c94b3ba6c7e25ff6c28828b6bf6ec0a6b8983c96b79bd416b37ba6b6ac9a0146a327d03697eb2c2696a9fb5688a87796811c1dc66f3b20266d3a8ba66d368e966cf1f31
  | 6, 5 => 0x9274dee192199519910f94ad910342839074b5f3906902c98fd8afc28fc6019f8fb361d38f6e46348eea02338e5b15f78dd6ad1d8dc4ad1f8d3e73ac8cbe99fd8c9519ea8c8a408f8c6510fe8c29bfa68b6017398ad6afdb8ac3dd428aa0da168a2c608689ab8fb28922bc2b88c295af88a092c988121bce8734ebee86eb059b85cc993685b37a3b85a5ba04856649888514226f84574ada8456fd5283f4a95683ea6126835a5711832d9b28832b877a8325dafc82ab8ac3827f6d3e8254204b824a1839823ab65f822bf44381e38c66818e3206817e298881630bcf813598de80de744d80d85c757fadc44f7f89baee7ee99f707ec1449f7e6915e07dacd9be
  | 6, 6 => 0xa7dea147a7c98f4aa768151aa6fe2fd0a6d0b786a6bd3141a6a361a5a5fa6d01a53c79cba48fd22fa4476123a3f0aaaea3187cc6a2de709ba2bb2a26a2a32ab8a2846f87a266b8dea1f59619a155880ba1445f73a12b8588a034361da02111349f6f322b9f37cea99f0d008d9edcd3239e17d82b9e032e1f9dcc08bc9d11a1659c93a0139c72aa449c38a8d99c2349b29be7da9c9b168cd09ac36bb79a855f199a782a8b99e6c2e498749a53983b546b97f63c1a97d4788097c03c17974ff90f970b42b896e4bf3a96b2bc109662dc61965f03e695e20205957c15d494a3b668948e9fba93e87aa993e27631939c7a6793733fa99322d269931d0be492fbb26a
  | 6, 7 => 0xbd152898bc8214a1bc01e08dbbb483f9bb90b43dbb23074abb16bc49baf6b09cbad819c4ba8886ecb97990f7b9427ab2b922b32cb8a16075b82792ccb820623eb75a4d25b6e0482bb610d4d8b601d1d1b4daf7a6b4c1226db4a37417b45e9366b4401bccb3f73a47b3f6969fb3e8af38b37edee2b33a8d37b2a72a2db253c6aab1c8c3d2b109d441b0eb547db09efd09b09daf2aafd36340afcbce73afbd469faf52e2a9af2c130baec8eeeaaea39512ae4bcb92ae29c769adee7611aca4de1dac2eb2d4ab67cae3ab0576e7aaf97316aa587e44aa1b47c1aa191633aa0c0b00a9bff3c0a95a0b4ea94a8522a945c227a93cc1d4a91523d5a8faacb4a8c5bd45
  | 6, 8 => 0xd98f681dd98a8064d8f4b324d8d99163d7d8eb20d7d40e16d7afca9ad77eb1bdd6fdbf55d631b43ed604d237d4ff43a2d30f78ebd2f55908d2b3f113d28e5ed1d258b4aad2572626d2121ea4d19084ded16a971fd0e9a0e3d0679bc1d0120a5acef6e7c1ce2d337fce0b3373cde18517cdd7b940cdd642b3cdd53615cdc7ad29cd4a0f7dcd1a0691cb8655fdcb52799acb072525cb01783fc9d56c6fc97a678fc90663aac8a875eec8657d93c7888046c7043893c69b6296c662c55ec6212cbcc59d6e1bc5832872c5308764c508faa7c4f8c126c4f47bffc44cc58bc3ae2406c22906efc1b8107ac0b6a38fc08c26f6c072df3abe58567ebe307439bd2e8383
  | 6, 9 => 0xf3b16586f351bb1af2b17cc9f2af5740f22c522cf21f3721f1f3251ef16d60a1f11e04eff0c56ec5f09c2883f080c406f049b787f017ce29efcfe9deefbe538aeebe699bee6f66a7ee5e9993ed173005ecd00df7ec7daaa9ebf2211eea5dfd7ce9f1b767e9cf4f17e9b6660fe953efb7e94bfe20e8e7d635e8df4a41e8824298e87169f6e85fb0d0e83d8330e82b9526e7e5e327e7c60e2de77c9ba2e747dedde698010ce647a74be628ff2de59ea160e57b0ba5e524e7cde40bd24ce3dceb5be2ff025ee28e32f3e1f925fae0dcd9e1e04ef02fe03847cfdfb89aacdec8e29adec80774ddd4bbbfddc842cadd556aa8dd3619fbdbf76d62da6df61fda0e06e9
  | 6, 10 => 0xff656537ff409013fed868cefec00f7cfe9ba997fe9714fffe1bd145fd5c7b0dfd56ad4afcae8785fc635e2dfbff014afbe0be6dfbd69b6efaef4929fad4f7b6fa99f3e6fa72a3bafa5c5012fa549d6efa20467cfa1a77f5f9f77045f7f66aa9f7587810f6f6d772f6b6c764f5bdfc4bf5835670f51ff801f4d9ecb7f478a77ef3ef82ca
  | 7, 0 => 0x1937359f1934d3db192b9ec019181ea5174e619716e6a9d116da8b0f16301d6615e7169a159fdd6e1591b07a157f5514155ce7de13fb3b2013f04d2b13a4c8d91368e6a612e3eec312d358fd129be2a511b09f4c111c915410877f101059f6940fe501130f080d510ec029060e3f29530e31fe6c0e2c145f0e0bfe4b0de813b90d8d18330d6fd83d0cdcbfac0cc883210c79c2e70c076f2d0bfe43fc0ba3c4df0b5cbab70ae4364a0905f7ca08d58d9a0858044206d6224f06b4283b06a815230652e92806381e0505e26ce304f9368d04c3c9810410101903b933c803691b930353fb780336bb82028facb1012ff42d00d6ba3900c7368e009879480060a4f1
  | 7, 1 => 0x34901c963482947433d950b233bd9f74339d5e0831d42deb31d2fa82317a3987316df3dd30ccc3bc307389c82fd3f9992fbdc9b62e8e2d512e36356d2e0f17ab2def25df2cf6ead22cc06d712ca8ecb52ba53df42b3a88602aa341192a64c9092a56ffdb2a4789132a43c4c42a140a4b29c701592983003f295661182937382b28dec06d287b75b5279b11302748436a26ddf4c026730b352630013825ad09a32377f69222ba1db9229b70a4224e2fc921bafd062191cf7420fec7bd20bc07e7203167f82020335520170cbb1f5d98951f5895b51ebbc7fe1e48da6c1d0f26af1cf6f1a71b1cd72c1b06a7491ac3ec721a1e1dce1a00f79619a3f21b195ac5ff
  | 7, 2 => 0x5167cd6c515430d0513237be5124d7dc50ae45ee50a43cf65069169d4fcdd1c44fbd02e44fbc899c4f246daf4efa68244eabdec14db619184d18717a4d11e3194bfb4c3b4be729fa4b992bdd49fe200c49cf3ca549b8e13a48b394a2486f17d84819b5bd47346c5b4724aab546a67193465ab115460ee90146025d4e458555534583e62945634a5d44beabab441ff440441ecddf435caf9d427b9ebf425eb76941e4e9c041600f2241224f00408bb97f3f93e2033f074be33efebc5d3cf7e42b3bf723813aeb3e263a8105d939f6e671397c1ef638de045d38c886c43817ed593808f66537abcd0537390c443733800436f5cea4363ea0bf3500f0fa34ce2f28
  | 7, 3 => 0x7779127677160731760fbadb74ba5f89741bfee37383db47737d85327373bd0372ecf2cc72e6ee54725ec27972274a8c718365217181400770ad54ce6ffe11716fb28fb96f30b1926f0a91e26edd27e56e9734406e28f4d16e1f086e6dc929406c94b3ba6c3d62636b99920d6a4add8f69fb6e686666fa1f6616008363e3779e62ce2b1d62b2378362b20a18622a531f616f50c96158986e602f6f5a60128e285fe2ec705ebc9a965eb59f145e6360a25dbcaf685bdefcb95bdbba5e5b75927c5ae762a959cd143859cb9d2757ce438557b68b4f56e4c72a56dbda3656ce974755d9716d557abcb1554acb8254c47c1952a230da529a7f2852439cf951bf836a
  | 7, 4 => 0x92ed275b9257933691b101dd90717f2f9060c6da8ff8e6528f89111b8f7fbbff8f28ea918ec1bec28e901a0d8e89078f8e6ca6268e2dc6118e0218ce8dcf4cda8dcd670d8d0ffddc8c6510fe8b7889ed8aca96658a60d5cf89fdeb398922bc2b88da8ed08860216b88071dbe87ff24d786e590be866c8d3d8662fb778638627484574ada841349d283cfc13f83b2814983944a5283467d8582e0e51181d68e2381a7a2db816b310180f08819805a002e8048d796802ffdab7f59592b7f0203f57e6092157e4a996a7e007b527dacd9be7da070c97d25e6bd7d0f120e7cea3efe7cb541097c2515ef7ae7160d7a83f2d77a82c5b979d1f5dc79b4b5e677bf137f
  | 7, 5 => 0xaec8eeeaae29c769add08d75ad4c55b8ad493005ad3b9333ad061b83ac6e6b4cac4e87a0ac2eb2d4ab4c298caad2c5a2aaa517e3a9cbd429a9b5daaca816d6f7a660fd1ba651f3fda63bc41aa56c0001a4ffe906a3443e13a33532b4a2d3fe88a2b93b3ba2b924d3a2577732a1fb9208a1445f73a108f444a09a3470a097e203a09204afa08fa2eb9f909f199edcd3239e190b949d8aec769d79396c9d20886c9c90aff19b9d1d5a9b868cc49b48b1689ab7efac9a3a991f9a09efa999f6b1b599dd9aca99ac9e5798fdd2c6980b843197ea1b9d97bbc60f970475319691d7889662dc61965ec548962fb244955680e6948258e5942378e4938d211392fbb26a
  | 7, 6 => 0xd12a0bb5d1202538d028772fcfeb68e2cf42ac47ceeffb72ce5802ebcdc2e1becd28a3efcd1a0691ccdeb539ccde6d14ccd822a0ccbae2aacc576bd1caf69941ca018d11c9e55015c9d768aec9ca08ccc9a4c1e7c9496de6c8bc1351c81a3cacc72c4052c5bd7ac7c52d7750c498b4f3c48117bec3f8c224c2e0e9d6c1dbd4e9c19369e0c12f2195bf90d5a9bf8a7398bf1e7a2ebeff8efdbe82f696bde62b99bd6f92d9bc791d33bc3a921ebc01e08dbbff4f8abbfa8f1fbb7154c2bad819c4ba756dd7b96860c7b8cd2a11b8be47cbb8a857b9b82792ccb7de0986b7d64162b7ce58d8b7a3ed4db6e696feb549f4efb37edee2b277a1dab109d441b0398f7d
  | 7, 7 => 0xf290d477f11f3858f098d230f080c406efe1089eefa21211ee9cd90bee7f9915ed813fdaed69d689ed484213ecc0d984ecb0e873ec8db53febceac3ceaff1a92eac77145eab2558fe9f1b767e9d1c694e998044ce92a5759e8e0e979e6f22dbbe6934dd7e593c427e5292cb6e47d4bd0e39f6d89e388f41be369d59be2ff1316e2f3d800e2916623e237fda9e1f8dbbee15538c5e073db88e049d22add4895a6dcf592e0dcced7c4dc60f330dc5212eddb606316da6193eada3681c8d969283bd94fd760d924799bd7d9f036d717d1f4d6553734d64caa49d4c2746ed49b89a3d481bb55d456d064d4247024d3259ac6d270ce17d25ade2cd230a453d1b83b88
  | 7, 8 => 0xffb3ebc9fe79b485fe693546fe525650fd2946c0fcb65cd8fc74f22ffc57b239fc45a9d0fba95028fa1244b6f9f77045f9d1c014f99db6f8f95820c1f941f0def8c72963f821172af81160b4f7c73f88f7aafa6df766629ef73944c0f6b6c764f68b80a2f62d43e0f5f42ca4f59f4918f4ca46dff4b6c0eaf4373054f432769ff41c5357f4168e98f3ef82caf3db2703f3cd93e8f3bf16eef3983173
  | 8, 0 => 0xe388f41bdaef8eb2da6193ead717d1f4cd1a0691c8bc1351b313b80cacf257f6a097e2039c90aff190717f2f8dcd670d8048d7967dacd9be60d528e860128e285ae762a9569c0c2d4fbd02e44b992bdd41e4e9c0418bafcc3f074be33a0d165439f6e67134901c96344d270631d42deb2a4cf9df2748436a23b408a9202033551a1e1dce17019fdc0d8d18330d6fd83d05e26ce301e41728
  | 9, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000f0f0f0f0f0000000f0f0f0f0f000000c080c000c080c000c080c000c080c00a0a0a0a0a0a0a0a0000000000000000f0f0f0f000000000f0f0f0f00000000f0800000f0800000f0800000f080000e0a0e0a0e0a0e0a0c000c000c000c00
  | 0, 1 => 0xf0f0f0f0f0f0f0f0c000c000c000c00f000c000f000c000f000c000f000c00c0c00000c0c00000c0c00000c0c0000a0a0a0a0a0a0a0a0808000008080000f0000000f0000000f0000000f000000f080f080f080f080f080f080f080f08f0f00000f0f00000f0f00000f0f0000a080a080a080a080a080a080a080a08
  | 0, 2 => 0xf0f0f0f000000000f0f0f0ff0a0f000f0a0f000f0a0f000f0a0f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cc000c000c000c000c000c000c000c00c0c0c000c0c0c000c0c0c000c0c0c00a0a0a0a0a0a0a0a0808080008080800f0c00000f0c00000f0c00000f0c0000e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a
  | 0, 3 => 0xa0a00000a0a00000a0a00000a0a0000f000f000f0000000f000f000f000000f0f0f0f0f0000000000000000000000f0f0f0f0f0f0f0f0c0c0c000c0c0c00f0f0f0f000000000f000f0000000000f000f000f000f000c000c000c000c00e000e000e000e000e000e000e000e008080808080808080808080808080808
  | 0, 4 => 0xc030c030c030c030c030c030c030c03c080c080c080c080c080c080c080c080000f0f00000f0f00000f0f00000f0fc0c0c0c0c0c0c0c0c000c000c000c00a0a0a0a0a0a0a0a0808080808080808a0a05050a0a05050a0a05050a0a0505f000f000f000f000f000f000f000f00c0c0c0c0c0c00000c0c0c0c0c0c0000
  | 0, 5 => 0x303030303030303030303030303030350a050a050a050a050a050a050a050af0f00000f0f00000c0c00000c0c00005050505050505050505050505050505f0f0f0f0f0f0f0f0c0c00000c0c00000030f0f00030f0f00030f0f00030f0f3030f0f03030f0f03030f0f03030f0ff080f000f080f000f080f000f080f00
  | 0, 6 => 0xf000c000f000c000c000c000c000c00e0a0e0a0e0a0e0a0000000000000000e0e0e0e000000000e0e0e0e00000000e0e00000e0e00000e0e00000e0e0000e0e0a0a0e0e0a0a0c0c00000c0c0000a0a0a0a0a0a0a0a0505050505050505f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0a00000f0a00000f0a00000f0a0000
  | 0, 7 => 0xe0a0e0a000000000e0a0e0a00000000e0a00000e0a00000e0a00000e0a00003030c0c03030c0c03030c0c03030c0cc0c0c0c0c0c0c0c0c080c080c080c0800f000f000f000f000f000f000f000f0000000000000000f0f0f0f0f0f0f0f30c030c030c030c030c030c030c030cf0f0f0f0c0c00000f0f0f0f0c0c0000
  | 0, 8 => 0xe0e0e0e0e0e0e0e0000000000000000f0f00000f0f00000f0a00000f0a000030f030f030f030f030f030f030f030ff0f0f0f0f0c00000f0f0f0f0f0c0000f0a0f0a000000000f0a0f0a00000000a000a000a000a000a000a000a000a00303030f0303030f0303030f0303030fe000c000e000c000e000c000e000c00
  | 0, 9 => 0xf0c00000f0c00000c0c00000c0c000000f030f000f030f000f030f000f030ff000f000f000f00000f000f000f000ff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cc0c03030c0c03030c0c03030c0c0303e000e000e000e000c000c000c000c0000f0f0f000f0f0f000f0f0f000f0f0ff0f00000f0f000000000f0f00000f0f
  | 0, 10 => 0xf0f0f0f0f000f000000000000000000c0c0c0c0c0c0c0c0000000000000000606060606060606060606060606060650505050505050507070f0f07070f0f5050505050505050f0f0f0f0f0f0f0f5050a0a05050a0a05050a0a05050a0a0050f0f00050f0f00050f0f00050f0f9090909090909090909090909090909
  | 0, 11 => 0xf0f0f0f0f0f00000c0c00000c0c0000a0a0a0a0a0a0a0a0a0a00000a0a0000f0f0f0f000000000c000c0000000000c0c0c0c0c0c0c0c0303030303030303f0f0f0f000000000c0c0c0c00000000f0a0f0a0f0a0f0a000000000000000000f0f00000f0f00000f0f00000f0f00e0c00000e0c00000e0c00000e0c0000
  | 0, 12 => 0x7070707070707070707070707070707f0f0f0f0f0f0f0f0800080008000800f0f0f0f000000000f0f0f0f0f0f0000a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0bf00000f0f00000f0f00000f0f00000f3070307030703070307030703070307f0f0f0f0f0f00000f0f0f0f0f0f0000a050a050a050a050a050a050a050a05
  | 0, 13 => 0xf0f01010f0f01010f0f01010f0f0101f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0000f0f00000f0f03030f0f03030f0fa0a0a0a0a0a0a0a0a080a080a080a08f0f0f0f0f0f0f0f05050505050505050000000000000000f0f0f0f0f0f0000f0f0f0f0f0f0f0f0f000f000f000f000000000000000000e0e0e0e0e0e0e0e
  | 0, 14 => 0xf0f0f000f0f0f000f0f0f000f0f0f000000000000000000a0a0a0a0a0a0a0a10f010f010f010f010f010f010f010ff000f000f000f000f000f000c000c00a0a0a0a0a0a0a0a0a0a0f0f0a0a0f0fa0a0a0a0a0a0a0a000a000a000a000aa0a0a0a080808080a0a0a0a08080808f0f0f0f0f0f0f0f0505000005050000
  | 0, 15 => 0x3030303030303030000000000000000f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0000f0f00000f0f00000c0c00000c0cf0f0f0f0f0f0f0f00000f0f00000f0f0000f0f00000f0f0000000000000000f0f0a0a0f0f0a0a0000000000000000f0f00000f0a00000f0f00000f0a00004040404040404040404040404040404
  | 1, 0 => 0xa0a0a0a0a0a0a0a0f0a0f0a0f0a0f0af0f00000f0f00000f0f00000c0c0000c0c0c0c0c0c0c0c0808080808080808f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0ce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef0f0f0f0f0f0f0f080808080808080800000000000000003030f0f03030f0ff0f0f0f0f0f0f0f0303030303030303
  | 1, 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cc0c0c0c0c0c0c0c0c0c00000c0c0000f0f00000f0f00000000000000000000a0a0a0a0a0a00000a0a0a0a0a0a0000f0c0f000f0c0f000f0c0f000f0c0f00f0f0f0f0f0f0f0f0c0000000c000000
  | 1, 2 => 0xc0c0c080c0c0c080c0c0c080c0c0c08a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f00a000a000a000a000a000a000a000aa0f0a0f0a0f0a0f0000000000000000f0f0f0f0f0f00000000000000000000a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0ff000e000f000e000f000e000f000e00c0d0c0d0c0d0c0d0c0d0c0d0c0d0c0d
  | 1, 3 => 0xf0e00000f0e00000f0e00000f0e0000a0a0a0a0a0a0a0a0800080008000800f0f0f0f0f0f0f0f0404040404040404a0a0a0a0a0a08080a0a0a0a0a0a08080000000000000000505050505050505f0f0f0f0a0a0a0a0000000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a5050505050505050707070707070707
  | 1, 4 => 0xf000f0f0f000f0f0f000f0f0f000f0f0000f0000000f0000000f0000000f00f010f010f010f010f010f010f010f01f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0ac0c0c0c0c0c08080c0c0c0c0c0c0808f0f0f0f050500000f0f0f0f05050000f0f00000f0f00000f0c00000f0c0000f000f000e000e000f000f000e000e00
  | 1, 5 => 0xf0f0f0f010101010f0f0f0f01010101f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c5050505050500000505050505050000000050500000505000005050000050500000000000000000000f0f00000f0ff0f0f0f0f0f0f0f0005000500050005f0f00000c0c00000f0f00000c0c0000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a
  | 1, 6 => 0xf0f03030f0f03030f0f03030f0f03033030000030300000303000003030000f0f0f0f0f0f0f0f0000000000000f0fa0a0a0a0a0a0a0a0a0a0a0a0a0a0000a0a0a0a0a0a0a0a0a0a0a000a0a0a00f000f000f000f0000000000000000005050000050500000505000005050000f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c
  | 1, 7 => 0xf0f0f0f0f0f0f0f010101010101010100000000e0e0e0e000000000e0e0e0ef0f0f0f0f0f0f0f08080000080800000000f0c00000f0c00000f0c00000f0cf0f00000f0f00000e0e00000e0e0000f000f000f000a000f000f000f000a0000f000c000f000c000f000c000f000c0000e0e00000e0e00000e0e00000e0e
  | 1, 8 => 0xe0e0e0e000000000c0c0c0c00000000a0a0a0a0a0a0a0a0a0a0a0a08080808a0a0a0a0a0a0a000a0a0a0a0a0a0a00e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0af050f050f050f050f050f050f050f055000500050005000500050005000500f000f000f000f000f000f000f000000f0f0f0f000000000f0f0f0f03030303
  | 1, 9 => 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b2020202020202020202020202020202f0f0f0f0a0000000f0f0f0f0a000000000000f0000000f0000000f0000000f1050105010501050105010501050105f000f000f000c000f000f000f000c000000000000000000f0f0a0a0f0f0a0af0f0f0f0f0f0f0f0000050500000505
  | 1, 10 => 0xf0f0f0f0a0a0a0ae0e00000e0e00000c0c00000c0c0000505050505050f0f0505050505050f0f00000000f0f0f0f000000000c0c0c0c0000f0a00000f0a00000f0a00000f0af0f0f0f0f0f0f0f0f0f00000f0f000000f000f000f000f000c000c000c000cf000f000f000f000e000e000e000e00
  | 1, 11 => 0x5050505050505050505000005050000f0f0f0f0f0f0f0f0000000005050505f0f05050f0f05050f0f05050f0f050550505050505050505050f0f05050f0fc0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f3030300030303000303030003030300e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0ca0a0f0f000000000a0a0f0f00000000
  | 1, 12 => 0xf0f0f00000000000f0f0f0000000000000000303030303030303f0f00000f0f00000f0f03030f0f0303f0f0f0f0000000000000f0f00000000f030f030f030f030f030f030f030f03300030003000300030003000300030000000000f0a0f0a000000000f0a0f0a8080000080800000808000008080000
  | 1, 13 => 0x303030303030000030303030303000000f000f000f0f0f000f000f000f0f0ff0f00000f0f00000a0a00000a0a0000f000f000f000f0f0f000f000f000f0ff0f0c000f0f0c000f0f0c000f0f0c00a0a0a0a0a0a0a0a0a0a08080a0a080800e000e000e000e000e000e000e000ef0f0f0f000500050f0f0f0f00050005
  | 1, 14 => 0x3020302030203020302030203020302a0a0a000a0a0a000a0a0a000a0a0a00f0f0f0f0f0f0f0f0500050005000500a0a0a0a0a0a0f0f0a0a0a0a0a0a0f0fe0a0a0a0e0a0a0a0e0a0a0a0e0a0a0af0f000f0f0f000f0f0f000f0f0f000f00f0000000f0000000f0000000f0000f0f0a0a0f0f0a0a0f0f00000f0f0000
  | 1, 15 => 0xc0c00000c0c00000c0c00000c0cf0f0f0f0c0000000f0f0f0f0c000000000000000000000030f030f030f030fc0c0c0c0c0c0c000c0c0c0c0c0c0c00f0f0f0f0f0f0f0f0a0a00000a0a0000f0f0f0f000000000f0f0f0f000f000f0000303000003030000030300000303f0a0f0a000000000f000f0000000000
  | 2, 0 => 0xf000f000f000f000f000c000f000c005050f0f05050f0f05050f0f05050f0ff0f0f0f080800000f0f0f0f08080000c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f00c000c000c000c000c000c000c000c00f000f000f0000000f000f000f0000a0a08080a0a08080a0a08080a0a0808c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f
  | 2, 1 => 0xa0a00000a0a00000a0a00000a0af0f00000f0c00000f0f00000f0c0000b0b0b0b0b0b0b0b0000000000000000f0f00030f0f00030f0f00030f0f0003f0f0f0f0303030300000000000000005050505050505050000000000000000f0f0f0f0f0f0f0f00000000000f000ff0f00000e0e00000f0f00000e0e0000
  | 2, 2 => 0x1010f0f01010f0f01010f0f01010f0fd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0da0a0a0a0a0a00000000000000000000303030303030f0f0303030303030f0ff000f000f000f000f030f030f030f03c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f000000000000000000f000f000f000ff0f00050f0f00050f0f00050f0f0005
  | 2, 3 => 0xc0c0c0c0c080c080c0c0c0c0c080c08c0c0c0c0c0c0c0c0c0c0c000c0c0c00d050d050d050d050d050d050d050d05a0a0f0f0a0a0f0f000000000000000020a020a020a020a020a020a020a020aa0a0a0a0a080a080a0a0a0a0a080a08f000f030f000f030f000f030f000f030000000000000000f0f0f0f0f000f00
  | 2, 4 => 0xf0f0c0c0f0f0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f000f000f000f000f00f000f000f000f00000000000000000000000000000000f0a0f0a0f0a0f0a000000003030f0f0000000003030f0f00f000f000f000f030f030f030f030ff0f00000f0000000f0f00000f0000001010101010101010101010101010101
  | 2, 5 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a50f050f050f050f050f050f050f050f5050505050505050404040404040404f0f0f0f0f000f000f0f0f0f0f000f00e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0050005000500050005000500050005003000300030003000300030003000300000000f0f0f0f000000000f000f00
  | 2, 6 => 0xf0f0f0f0a0a0a0a0f0f0f0f00000000f0f0f0f030303030f0f0f0f030303030000000030303030000000003030303f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0af0f0f000f0f0f000f0f00000f0f0000f0c0f0c0f0c0f0c0f000f000f000f00f0f0f0f0f0f0f000f0f0f0f0f0f0f00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c
  | 2, 7 => 0xf0f0f0f000f000f0f0f0f0f000f000ff0f0f0f0a0a00000f0f0f0f0a0a0000f000f000a000a000f000f000a000a00f000f000f000f000f0000000f000000f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0a000f0f0a000f0f0a000f0f0a00f0a0f0a0f0a0f0a0f000f000f000f00f0f0f0f0f000f000f0f0f0f00000000
  | 2, 8 => 0xa0a0a0a0a000a000a0a0a0a0a000a00e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0000000000000000f000f000f000f000000000000000000c0c0c0c0c0c0c0cf0f0f0f0a000a000f0f0f0f0a000a00f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0cc0000000c0000000c0000000c000000f0f0f0f0c0c0c0c0f0f0f0f00000000
  | 2, 9 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0cf0f0f0f00000f0f0f0f0f0f00000f0ff0f0f0f0f0a0f0a0f0f0f0f0f0a0f0af0f00000a0a00000f0f00000a0a0000f0f0f000f0f0f000f000f000f000f000000000000000000f0f00000f0f0000f0f0c0c0f0f0c0c0f0f00000f0f0000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a
  | 2, 10 => 0xf0a0f0a0f0a0f0a0a0a0a0a0a0a0a0af0f00000f0f00000f0f000000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0000000050505050000000005050505c0c08080c0c08080c0c08080c0c0808f000a000f000a000f000a000f000a00f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0ef0f0f0f0f0f0f0f0f0f0f0f0f0f0000
  | 2, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0af0f0f0f050505050f0f0f0f05050505f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0ef0f0f0f0f0f0c0c0f0f0f0f0f0f0c0cf0f0f0f0c000c000f0f0f0f0c000c00a0a0a0a0a0a0a0a0a0a0a0a00000000000000000000000000000000f0f0f0ff0f0f0f080808080f0f0f0f08080808
  | 2, 12 => 0xc0c0c0c080808080c0c0c0c08080808f000f000f000f000f000f0000000000f0f0f0f0f0f00000f0f0f0f00000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0ef0f0a0a0f0f0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0a000a000a000a00f000f000f000f000a000a000a000a00f0f0f0f0f0f0f0f0f0f0f0f0f000f00
  | 2, 13 => 0xf000f000c000c000f000f000c000c00c0c0c0c0c000c000c0c0c0c0c000c00f0f08080f0f08080f0f08080f0f0808000000000000f0f0000000000000f0ff0f0f0f0f0f0f0f0f0000000f0000000000000000f000f00000000000f000fa0a0a0a0a0a0a0a0a000a000a000a00f0f00000f0f00000f0000000f000000
  | 2, 14 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a8000800080008000800080008000800f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0cc0c0c0c0c0c0c0c0c0c0c0c00000000a0000000a0000000a0000000a000000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0cf0f0f0f0f0f0f0f0f0f0f000f0f0f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa0401980802003
  | 4, 0, 0 => 0x28582a034010440007401004280340102c2612401044200f4010381a0c40102c0803401024140040102400084028100e064
  | 5, 0, 0 => 0x10500e2a0328081c0714819404091405406a02088500e035010244e0703280842261280d404091089046a02108544406501084401f01a8243c15038754040b0e04c0ea090d854340750102c260703280812190c00d404160585406a0b0981c2e065
  | 5, 0, 1 => 0x1c0842a1f01a8081a370381940409108986ca211a8d030065010842a330fa80812210a8c9404311083418a02058100e0650102442000c280860211780d404110a01c0ca02048545c065010842a2d0628081613160194040e158340ea110a01c2e065
  | 5, 0, 2 => 0x2204428070328c042150b80d40a0d0a01c0ca43180842a035218c02a42032808160720819404400681c0ca211f8f82a065010840e3d03280812211e00d412210d85446a02180547603501044282c0328e8040e0681d40409038e40ca021085418255
  | 5, 0, 3 => 0x10340e4e03280812150393540409130ec06a0204930200f5010849607032808021403819474020584c0ea0204928300350104c0e49032808421503921404011085406a02108f82a365010c0421501a80812211311d404461085406a020881c8a065
  | 5, 0, 4 => 0x2980860210aa80812140400d404091089806a0210854a4065010842a5101a8246a190c01940409109400ca3a0104428075048844c1701a80860211300d4044f0a01c0ca020f04c0e06501024420c17a80812262100d412431089806a092189884065
  | 5, 0, 5 => 0x1024980003a8142c150381940a210981c0ca0e0681c2e065048782a072ba814161303819404090c8608ea0204828280350102434232b280812212a8194040e0681c06a020f0543e03501024421509280812210a951404091081006a0204854183b5
  | 5, 0, 6 => 0x10842a2d2f28e012210a831412150d1740ea38070340e065010441e1403a808423e0a80d40411080500ca02048840e5c51096c5a072b2808122109849404091085418a0204898845a5010540e59032808b014038194040e0681c0ca091085418175
  | 5, 0, 7 => 0x5301024422650102c260701a808c6150381940a210a87c06a0204884c4035010381a2c03298404210a831404090a9800ca0210854be075
  | 6, 0, 0 => 0x3500812210a81d81221038bc2e03601024d2210a88d874021081c5e256028242a071d81980409108402a0360282442150387580409109a02a076088842a070b8198040908054840660102442153380d80409108540e666010240e2f1d81987465048842a07601024421532019804210a81c54066
  | 6, 0, 1 => 0x102442153880d80409108540e7061d00812211301d81221080542e066010c44207148198740910854b6076011bc42150381980409370547603629808421503895812210a81c2e4760102442152f019804210a81cda066010245015038198040910840300660102442153601980409109ac582f6
  | 6, 0, 2 => 0x490c4207178198044c088500e066010842a1f1280d8040910854ec2c6010242a073a81980411108500e066010243c1516019804093a0540e066048842a0f0385d80411108540e066010244215398198041e0a8340e066010c4422b0681d80421058543e036010242a3b39019804090a81cd63b6
  | 6, 0, 3 => 0x10c04207178198126e2185484066010842a073e819804090c854580660102442100a819804210a81cf87b6010242a071d9e980479108540e0660102442150001d812211a854580660102442260300d8040910854f00360282442150380d804091081c5e03600008161303819404770a81c92066
  | 6, 0, 4 => 0x102442154280d8c20210854bc06601024980f0a01d80484108340e0660488506350c01980409108550403601024421503a0580409108541e076010241c1516019804091081d007f601024fc210a80d804092604028066010382a0d03819874023b82c2a07601024dc152100d8126e218842a036
  | 6, 0, 5 => 0x10d0321503819812210a81cd617601024582f1d819804210a8ac0e256108d468150381980409448500e066049b842150b80d8126e0a9082e0660102442154401d804210a8604a036011b860210a80d8740204a1c421560102506190c0198046e180548406601218421503819804091085458576
  | 6, 0, 6 => 0x102522150381980409108545870601024dc15210198040910a400e06601024428f038198040910a38300361d0082a071d895804090a83c340760102440071d8198040910a3518076010842a2b03a2d87402108545a076010842a0d4501980a09108540e06604884360717819804210a88c4a066
  | 6, 0, 7 => 0x1024429703819804090aa592a0660102442151624d804090a81c76946010842a0d03a4d87402048842a2361c0842a070f8198040910854e4066010244215039ad804094681c7656601044421516019804091085524036048842a070b9e9804090a9ac583b601024dc210a80d81215038ec2e036
  | 6, 0, 8 => 0x10244215078b180409108540e9d604884582f0b81980409108800e0361d00862210681d870091081c5e066010242a071d80d8040910855380660490c2a071d81980409108553603601024420717a69804091085458476010842a991280d804090d01c5e0660102442154c01980409108b05e036
  | 6, 0, 9 => 0x10254a1503819804a41087c5e0660102442a303819804211a0540e4761d0842a071285d80409108f00e06651024421503819804a1108540e066010254015038198049f108540e06601024428e0c019804300a81c7606601024421503a79804770f0540e066000082214038194040910a0c30476
  | 6, 0, 10 => 0x2204442150381980409108540eaa6218c04215038198121b0a81c7606630aa4421503819804090a81c76066010241c0d0381980409108541806602824421516019812214681c2e5660490c42150380d80409108b05e066028842a0d03819812210a9ac581760102550210a80d804a70a81d4c066
  | 6, 0, 11 => 0x129042150f9e9860210a81c2e0660102442155880d80409580500e0665782442150381995c09108800e0660102c2a130381980409108555a066010842a1f56019804211a01c5e066010242a3b4a80d8040910854d62c6010842a0755a2d80409108404c066010c042150380d87402108540e256
  | 6, 0, 12 => 0x1c0242a071d819804210a81d70066012dc42075b019812212d81c5e0660102498140380d804090a81c769a60488436150380d80409108540eb5601024421516275804091085568066011184215038198040910854587a601024421559819804091081c5e5a6010242a2c1d80d804093481c5eb26
  | 6, 0, 13 => 0x12902a1f1d8198a602048840e2f60108576150381980409370844c036010257415038198124c0a01c2e06601024dc2621019804091085466076010251a1a03959804090a81d720665102442151601980430108540e06604854583b0b81980431070340e06601024dc152116987009108800e066
  | 6, 0, 14 => 0x1024421f1780d87009108540e0361d008421516095804090a9280e036010242a140395d80a77058540e06601024422016019804090a8b076066011dc160717819804090981c7606601024421503af5804210a81cec256010242a1a0380d8041e0a81c4a06601004421503819804210a81d78066
  | 6, 0, 15 => 0x102442154a80d8040e0a81c4a0661d008121e0a81d80409108541a0c60102506181d8198040910a3458566010242a370381998009108540e0660485434070b819804190a81c4a06601024981403819812210a8b02e036108d42a071281980409108540ebf601025081403819812210a81d7c066
  | 6, 1, 0 => 0x1024421503b21812210ab1c0e0360102442130380d812431085458066010845a071781987409108d42a07601024421563019804340a81c7606601024421562819804a4108543e036010842a071295d80421620543e0660102442150e01d80a77108540e0660102586156101980409608540e066
  | 6, 1, 1 => 0x29808126e10855804c9048842a076010c042151601987009108540e066010242a4a0381980409108ac0e2f6520842a1f0b81987402048382a0760102442150c11d804090a81c765a6010442a140381980409108605e036010242a1a0381980407178ec4a0661d00812190a81d804091085458036
  | 6, 1, 2 => 0x1d0081207178ed81221080fc2a066010241613038198040b068500e0660000860210a80d59a09108540e0660102c2a0766019804091085596066010244c071d81980409650540e06604854b6071d8198040910a0c30036010842a8a12819812210981c2e06601024422317819804210a9784a066
  | 6, 1, 3 => 0x10842a071291d87402048842a8a60102442130381980409680540e0661d00812210a97981243108540e5a6298081215038ed8040910b3d9c066010840e2f1280d804210a81c4a9360129042150f81981221418602e06601084203e0a819812214696c0e5660108468150380d804090b0842a036
  | 6, 1, 4 => 0x1d00822210a81d8040910854bc8b61081c5e250b81980409108980e03601024801503819804090a81da2066048842a5b0380d804091301c840660102442991780d81243108980e06601084201512819804092605058066108d02a070b819804210a93c0e06604884361516019804091085458066
  | 6, 1, 5 => 0x10842ad60380d8040910855aa066048842a076a01980489058540e066028242a14038198040910a0c30066048842a070b969812690a81c2eb26010842a076981980409108543e7a601024421c0981d804210a83c0e2560102586210a80d804d210854bc8b6010c0421503969804090a87c76036
  | 6, 1, 6 => 0x102442cf1780d8040910854589a6010840e2f12819874091081c5e1760102442076d019812350c8540e06632824421503819804090a8685806601085b20d0381987402048842015601084681503819812211301c2e06610855b007128199ae02048842a07601024428d0a97980430108980e066
  | 6, 1, 7 => 0x11b82a4212819804090a8ac0e3b62982442150385d80409108402a366013744215588198040910854560c6010242a181d80d8040910855b806630808421303819804210a81ca2066049a4361503ac9870091085458066028842a071281980477058540e036010545a071d8198040910b6c0e066
  | 6, 1, 8 => 0x48842a1f0b80d804210ab580e06601025c6077101987402048840e2f6048842a0770819804090f05514066010842a07358958ee0b0a81c2e066010242a231d819804210aa484a0360102442157000d8040910855be066010851a2d039598046e108544a03601024421503b7980409108980e066
  | 6, 1, 9 => 0x1348420717a2d87402049b82a426010242214038199d009108540e066010c41a071d819804210a8b40e03601024428d11959812210a81dce06601024980722819804091084c580660102442150400d804091081dcc5662202442150381987405048842a076013944215038198421503895c8066
  | 6, 1, 10 => 0x10242a0777019804091085446036108545a070b81980409050842a0360102442150f80d8040910855da0360102428070401980409760540e06604854b61a03819804eb058540e0660102442157501980477058540e066010842a07129e9804090a81dd2066010243c1503a4d80415038ec4a036
  | 6, 1, 11 => 0x10782a070f8198040910855e80660102442153580d804090c8540e476048842a2b0385d8040910bcc2a06601024420403819804211a05458066048846a150391d812210a8602e036010250e210a81982a071d8942e066013c82a0778819804f0108543e03601024420777819804090aa6476036
  | 6, 1, 12 => 0x10842a2d038198040910854585a601024d215162c98040910855f60367d024421503819804210681df206601024428d1201d812217c0540e036010c4420d0380d804091081dee0660102420190a819812210a88c2e06601084582f1281980409050500e0660102442157b00d80409108540ef56
  | 6, 1, 13 => 0x108540e250b80d80409108545607601024421503831862210681c2e066028243c15038198040910898580660102442073b0bd804091085030036048842a5b16019804090f01c5e0660102442150c00d804211001c4a0660102442fc0381980415038ec4a0661d0242a071d85d80421418d030066
  | 6, 1, 14 => 0x48842a990b80d804d2108545a076010242a0727019804090c81c5e06601024421503bf580409108551493601084b01503819804214681c4a566048846a071781980002048844c035013c042150f8198c202108543e036010244215118198740204884582f6010841c0d03819804210a9ac58256
  | 6, 1, 15 => 0x108600077f819804210a8343e036010842a071280d8047705854580660102442071795d8c209108540e576011dc161303819886210a81c4a066010c4420d03819812210d8540eb267f024421503819804090701c5e066010545a1a038198740204884400761d0081215038ed8a602048842a2c6
  | 6, 2, 0 => 0x10244215163d580409109785e06601290421583019a0a09108540e0660102608078181987409218842a076010244283130198c2021085456076010242a078101987009108545607601024422603969804091085602036010242a1a11819804d20a81c768b60134812210a88d804093485434076
  | 6, 2, 1 => 0x102442156780d804210a81c4a0661c0c4420d03819804111081c5e0661d00860210a81d80415160ec4a0660143042150381980409108402a0f6010842a2d16019804091081c5f0b601024421535c29804211f0540e06601024421503c2580508108540e066010260e15038198040910a285e066
  | 6, 2, 2 => 0x10262615038198040910c480e066010242a0788ac9804090a81cec3b6010243c2003819804091081c820660102442071791d80510108540e06601130280712819804210aa4a1e06601024420717a4d8040910854562c601024dc190a8198421b0a81c4a06601438421503819804091081c5f0d6
  | 6, 2, 3 => 0x28842a070f819804091081cc40661d008124c0a01d804210a8b04a0360102443163c019874091086c2a076010c4420d1601980409108551515601024428333819804091083c0e2f6048d42a071d8198740204854583b6690842a070ba2d80430108540c03601024421017819804091081e28066
  | 6, 2, 4 => 0x812210a831412210da342a0760102632150381980a091081c5e0668c00812210a81d804210a81e2e0661085458250b819804090f0540e036011f842150f819842152d8b40e0661c0842a0712819804090a81c765760102460210a80d804210a81c4a9a6000081c0d03819404150d01c4a066
  | 6, 2, 5 => 0x102442158d81980409108811406601024dc210a91d80416058540e066010242a8a1d81987438048842a0760102442158d019804090a9787606601084161303819812210a81cec17601024dc211780d804090c8540e03601024dc4217819812210a96c460661d00812150d01d812211a8540e036
  | 6, 2, 6 => 0x102442151300d8040910c7c0e066013ac420d03819804110a81c760662980812210a87d812190a81c2e0660102442158300d8040910c780e066010842a2c128198040910c742a0661d02442151605d804210981c4a066010842a0712c71804090c81c30066010241c150380d804091081cd62f6
  | 6, 2, 7 => 0x102648210a81d874020488426076048842a0791819804090a81e44066010242a071d91d8c321108540e066048842a0f2e81d804091086240066010244207179e987402520842a1f60108506181281980409108540e76601024422003a4d80409038bc76036010242a071da4d8120e0a81c2e066
  | 6, 2, 8 => 0x11a42a0712ac9804211001c3e0662980812210a861804d210854588b6010864e0d0381980409070540e066010242a0f038ed8040910854465660481c5e3b0b819804090c8540e0660102442154500d804090a81e4d2560102442152f00d804090a83c0eb260102420151d81987402048842a2c6
  | 6, 2, 9 => 0x10844c0712819804210a8b44606610854b6071281980409370565c06601024421596819a58090f0540e0660102442159500d80409958500e066010242a4295019804210a8ac5a076048842a5e0b819804090a01e52066048842a079401980411108540e036010842a0712969874020488506186
  | 6, 2, 10 => 0x7402108d02a076
  | 7, 0, 0 => 0x11dc120b0a81c0ce000102442152f01980409370842a07033cc40409108540e067570081215038ec0ce3a01024421503861c0409538842a0703380a6009108540e0673b82442150385c0ce09348842a070b819c040910c102a070338000409038bc76066978081221038bc0ce0210c002a0712819c040910a382a0701b80812210a83458067
  | 7, 0, 1 => 0x11dc12210a81c0ce02049a4421503819c04210aa640e2503382442150385c0cb27010244215161e00ce00010444215038198040910854300601b80812210a81d84067960081215038ec0ce02048840e2c17819c0409108540e3b01b80842150a01c4a067010242a07210ec0ce00010244215450198740252024421503b80812210aa480e067
  | 7, 0, 2 => 0x81221080540cc020482c2a071d819c7402048842a1403bab80409108540e03701024428e0a81c0ce000102442150391d80533048842a070338081221418540e477048842a071d85c0ce000102442071780d80002048842a0749b00812210a8ac0e06701024421503a6c0ce0934884361503819c0409990842a07033809d609108540e067
  | 7, 0, 3 => 0x10842a071281806f2c0102442150380de6e02048842a0701bcd804091081c5e067010242a071dc0c0ce000102442150781d87402048842a9903b80812210a81c840370002442071785c0cc02048540e3b12819c0409108540e7c03380812210a81e6a0671d0081215038ec0ce02048842a07358b1e6802048842a0703380812210a8b40e067
  | 7, 0, 4 => 0x30808ee210a81c0ce000102442071781980409468540e3b03380812214181c5e0679d8084215038940ce02048842a2c03159c053a048842a070338244215039082e0670102672210a81c06e02048540e3b0322dc0409260540e3b03380812a8108540e067010244215038ec0ce026e824421516019c040910c9c2a07033ce00409108540e067
  | 7, 0, 5 => 0x102498210a81c06e02048842a2c61019c1221058540e1703380812210a81c8406700008126e1085406c02048540e3b4a819c0002049b82a4203300812219e0540e0670102442150389406e02049b8421516019e5e02048540e3b0338086209108340e0670102442b00a81c0ce000282442150381980409108540e800338081221058540e037
  | 7, 0, 6 => 0x1024428d0a81c06f3f010242a071d819c7002048842a070338081215038b07606701024421503bfc0cf3e01024421503819c040910cf42a07033808ee091085458067048842a071285c0ce02049a4421516019e6e02048842a070338e812210a81c2e067011dc12210981c0ce02048842a0758819c753b01024421503b8000409108540e6b6
  | 7, 0, 7 => 0x10244215038940ce02048842b4103819c040910854580659380812210a8ac1a07701024dc210a81cb4e0204884161503819c0002048842a073d300812210a81c5206701024421503aac0ce00010242a071d80da5e02048842a0701b82442150385c0c8b70493042150385c0cf4001024421503819c0409108540ee20338081339108540e067
  | 7, 0, 8 => 0x10242a07178ec0ce0204930421403819c0409108540e2c01b808124c108540e06701024421503b380ce02048540e3b78819e8602048842a070338081284108540e06701024dc211301c0ce00048540e3b0b81980409a10842a07033808126e10a0c2a067010244215160ec0ce02048842a0781819c04d2108540e25033824428d0a81c2e067
  | 7, 0, 9 => 0x2442150385c06c02048842a074a819c04d2048842a0745b80812210a90858067010842a0712a980ce001d008421503895804091085688070338000409108800e066000081215038ec0cc09108540e2c0b819c0409418540e3b033ab8040910854580670102442070f8bc0ce02048851a1503819c740269024421503b8000409108b05e066
  | 7, 0, 10 => 0x10251a150d01c0cf3f01024421503819c0409108540e2c03380812210a81e8e067010244215038bc06e0269024428d0a81dc0409108568c0703380948210a81c3e0670000812214681cacc61010842a0712819e5802048842a2c03380862210a81c4a067010244215162c40ce00010244215358b1804091085434070338e8040910d142a077
  | 7, 0, 11 => 0x10244215160940ce02048842a0788819c746101024421503b8e804091085458067048842a071785c0ce3a010c412210a81de5e02048842a074d380842150681c4a0670000812210a81c06c0252024420717819c0409108402a140338081221418540e03701024420b0a8b00ce02048842a073b019c04091081c302f033808420b0a8340e067
  | 7, 0, 12 => 0x10244215038bc0cf3601024421503819c7402048842a0d03b80812210a81de20670152412210a81c0ce02048842a2c0322dc04090b0842a07033808124c10854580670488506150385c0ce025b824420717819c04210a8340e0645b8000430108540e066010244215078500ee02a4024421503819c040910a0c0e1803380812218b0540e067
  | 7, 0, 13 => 0xa680812210a81c0ce0204d30421503819c000204930280703300812c3108540e0670129012210a81cf4e02048540e1f1d819c0409a58842a070338081221418540e067010244299038bc0ce00010242a2c1d81980409108540eac033cbc0409108545806701024421503c3c0ce02048851a1516019c0409108500e2f033808134a108540e067
  | 7, 0, 14 => 0x812210a81d34c02048842a070f80dea002048842a07033808121503860760670102443160a8b00ce02108540e2503159c04d2048842a5e03380004090a8680e0660000812210a8b006c02048840e2f0300dc040910b3c0e2f033d3c0409108540e06730808121e0a81c0ce02049a4421503ac9e9c02048842a0703380812210a8900e067
  | 7, 0, 15 => 0x10244215038200ce023b884161503819c12210a81c3e170338081221a88540e0670102442150781c0ce02188241c1503819c0409088842a0703380012210a8b02e066010842a92038940ce02048842a0770019e7602048840e2f033808dc210a81c4a067000e012210a81c0cc02520242a071d819c122146854b6070338094e210a81c4a067
  | 7, 1, 0 => 0x10244215a981c0ce02048840e2f5b019c040910b102a0703380004091085458066010242a14038ec0ce02048842a2003819c0002048842607033008122141854580670102442150386006e3a01024dc210a81dc040910d482a0703380812150a01c0cb270000948210a87c0cc023b8842a0712819c0469108540e2503380812210a8b05e067
  | 7, 1, 1 => 0x81221418600cc02049b842150300dc74023b824421503b8e80409348842a077048842a070c05c0ce02108540e25032c9c040910a342a072b38084215039f04a067010242a99038ec0ce02048842a0711819cc202048842a8a033808120a108540e0670102442150387c0ce02048842a0776819c04a4048842a0701b80812c31085458067
  | 7, 1, 2 => 0x10244215038600ce0204d54421503819c00021081c5e2503300812210a8500e037010242a14039080ce0210a342a2d03819c0409108540efb03380004211a0540e0663080812210a81d26e0210a0c681503819c04d2048840e2f03380812210a81dec06701024421503d500ce02048842a0735819c04210a81c7625033a9012210a81c2e067
  | 7, 1, 3 => 0x3080842150387c0ce091085428070b819c040910a342a230338094809108540e0671d00812210a81c76eae010842a0712819c04210a81c4a063db80812210aa640e03701024421503b980ce020488428070c019c0002048842a072d30081356108540e06701024d221468540ee0001024d21503ac9804090a81c760601bcb004090a8500e067
  | 7, 1, 4 => 0xad80812210a81c0ce0218824420717819c0409108540f5a03380812210a81eb2067010842a0712bfc0cf5801024421503819c040910856ae07033cb004210a81c4a067000e804091081c5ec091085532070b819c04b7048842a07033808120b0a8500e0670102443000a81c0cf3b010242a071d819c04210a81c84250338000409108980e066
  | 7, 1, 5 => 0x1d0084215038940ce3a9600812210a81dc0409108540f010338000477058540e066010841615038940ce3a01024421503909c040926054280703380812210a87c580670102442150a01c0ce0204b8c420717819c04210a8340e1f033800a602048842a0760102642210a81c0ce6101024420717819eb802048842a070338e95c02048842a077
  | 7, 1, 6 => 0x1024421503d880ce02108540e250322dc044c108540e2503380812210a81ec2067b000812210a81c0ce02048842a6b16019ebe02048842a0703380812210681c5e067048842a070b81806f5e01024421503819c055d048842a07033cec0409108540e0370000812210a87c06c02048842a0724819c04090a81e4c3b03380812210aa640e067
  | 7, 1, 7 => 0x812210a86006c00010540e3b12819a5e02108540e250338081215038ec0d2570129012210a8b00cf6401024421503819c04091081c5e063fb80812210ad8c0e0670102442156781c0ce00010842a2d0381980421468540e250338e80409108540e2570102442150c0b00ce02690242a071d819c040910b642a070338e804091082c2a077
  | 7, 1, 8 => 0x102443680a81c0ce02048842a1416019c04f0048842a0701b8e804091085688077010244215b381c0ce001d0081215038ed804210a81c582503380812210a84c0e0671d4bc0409108540ee026902442150380dc040910d982a070338e8040910a342a0770000812210a88c0cd6501024421503819c0002048842a2b03b0e80409260842a077
  | 7, 1, 9 => 0x812210aa6406c02048840e2f03159ebc02048842a2c03380812210a81e4c0670102442830a8600ce02048842a075b019da409108540e1703380812210a81ed40670102442154c8b00ce6101024422003819c0409180842a0703380004210a81c4a036308081215038ec0ce02048842a07b4819c0431048540e3b0338000431108340e066
  | 7, 1, 10 => 0x10842a0712c3c0ce0278024421503819cc202048842a0701b80812210a8b00c03701024421503be40ce021882442150380dc04d2048842a0703380812210f0540e067010842a07178940cf2c0102442150395dc0409370840e2f03380812150681c7606701024436b0a81c0ce3a010244215039d9c00210a81c4a170330e80409108540e2c7
  | 7, 1, 11 => 0x1d00812210a81c5ee02048842a07b6019c6209108540e17033cec040910854580670102443450a81c0ce0204884321503819c04090aa580e3b03380812210a8980e06701024421503c800ce00010842a07128198003a048842a070bb009e4090a81c76067011dc1221038bc0ce02049a4420717819c0421418540e2503380812210a81e0c067
  | 7, 1, 12 => 0x48842a0d0385c0ce02048842b6e03819c0409108540ea60338007402048842a0761d0081221418540ee02048840e2f032c9c0409108540e8a0338081221958540e067015b412210a81c0ce02048842a0722819c0409108540e5e03380812210a81e520670102442150681c06f4e010842a0712819c0409108382a070338e80409a50842a077
  | 7, 1, 13 => 0x10242a071d818ace6157024421503819c0570048842a070338094809108543e0670102442100a81c0ce02048842a0733819c04091081d002f03380004d2108540e8b60102442154601c0ce0501024421503819c0409108540f2a03380812e3108540e06730809a4210a81c0ce0218824421503819c040910dbc2a070338081221038bc76067
  | 7, 1, 14 => 0x102442151601a14e0204aa4421503819c0002108545825033008420b0a81c3e067960081221038bc0ce6196024421503819c0409108540e71033808126e0a81c76067010244207210bc0ce0269024421516019c044c088842a070338081221068500e067010260815038ec0ce02048842a0d03819c0409108540ecc033ab804091081c5e067
  | 7, 1, 15 => 0x2824420b0a81c0ce0204884160717819c0409108d02a070338000409108540e76600008121e0a81c0cc02048842a073c019c0477048540e3b03380812690a81c7606701024420717b880ce02ba024421503819c0409108552c0703380812210adcc0e06701024421503dc80ce02108540e1f12819c04f2048842a07033dc40409108540e067
  | 7, 2, 0 => 0x812190a81c0cc3a0102442150387dcc202108541a0703380812830c8540e067010c442150681c0ce02049b842150380dc04093f0842a070338e012210a8340e0670488506350a81c0ce02049b82a0721019c0409448842a070338007402048842a2c6010244207178940ce02048842a07ba819c126e218842a070338e804091081c5e067
  | 7, 2, 1 => 0x1024d2210a81c06e000102442150395d8126e108540e170338084215038604a06700008120e0a81c0cc02370c0421503819c0576048842a070338081221038bc0c8b7010249821038bc0ce02048840e2f67019c0409108540e850338081215038ec0cb273080812210a8b00ce09108540e1703159c0409108540e8203380862091085458067
  | 7, 2, 2 => 0x2048842a0797019c0409108543e0601b808126e108548406701024428d038bc0ce026e824421503819c04a4108540e25033808ee09108540e037
  | 8, 0, 0 => 0x1024428d0a81c0ce02048842a070322dc0409260842a0703380812210a81c4a0671d00812210a81c0ce0204884161503819e5802048842a0703380812210a81c840675700812210a81c0ce000102442071781980409108540e3b03380812210a81c0cb27011dc12210a81c0ce02049a4421503819c0409370842a0703380812210a81c0c567
  | 8, 0, 1 => 0x9d80812210a81c0ce02048842a070300dc040910855320703380812210a8500e0670129012210a81c0ce02048842a070c019c0409108540e1f033800040910854580660000812210a81c0cc0204885061503819c0409108540e2f03380012210a81c2e0660000812210a81c06c02048842a0716019c0002048540e3b0334bc0409108540e067
  | 8, 0, 2 => 0x409108541a070339840409108540e067010c412210a81c0ce001d00812210a81d80002108540e25033009a409108540e067
  | 9, 0, 0 => 0x409108540e066
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5ad7e7f3eee79ffffffe148c00fffb7f7ffff9eb52cf89eb73ff5ad7e7e148c00ffc2557fff814f03daabe847ebfffffffd7bf9e
  | 0, 1 => 0xfffffffd7bf9ee5397a3c3379eb02ca89e843eb5ad7e7f3cce69e0392a3c0078af7bdffbeff7fff83faabf847eb5295e7b2ee679
  | 0, 2 => 0x3daa80007ebff3ffebff77ffb5acf99ebf3ffa528781c3339eb52cf89eb73ff5ad7e7f3eee79f03daabe847ebfffffffffffff
  | 0, 3 => 0x5817a2b384669e7397e3c7379efffb7f6148c00fffffffffffffffc2557d7b814e7397e3c7379ee7397e3c7379e1084e192ae279
  | 0, 4 => 0xad6a785d33b9eb5acf99ebf3ff07c055407b814b5acf99c3b39e5ad7e7f3eee795d17b2b39566de7397e3c7379eb5acf99ebf3ff
  | 0, 5 => 0x4a53066140c00bdee99cf9d9e7f83faabf847eba528180c11186ffffffffccfeb0fc255417b8144fd357617bc14f73dfebef77ff
  | 0, 6 => 0xe5397a3c3379effffffe148c00ffc2557fff814f83faabf847ebfaffefffccfeb5ad7e7ed59d86fdbffbbfbf7fff83faabf847eb
  | 0, 7 => 0xffc2557fff814f83faabf847eb4d9353213b414b5acf99ebf3ff18c681c38c8610000001eb73ff529587a2cc461ffeefdffffbff
  | 0, 8 => 0xffffffe148c00f83faabf847eb5ad787e3ccc61fffffffffffffffc2557fff81442116630626184ad3076148c00e5397a3c3379e
  | 0, 9 => 0xf03daabe847eb1ac685c3cc861e7397e22c4461f7bdffbeff7ffb26cacdec4bebe7397e3c7379e1fc6d5c3ff875f83faaa133414
  | 0, 10 => 0xfffb7f6148c00b5acf98008000ef7b1e6d51d86a528180c33196a528181eb73ffa2e84d4c6a99207c055407b8141084e192ae279
  | 0, 11 => 0xffffffffccfeb5ad7e7f3cce69ffc2557d7b814b5acf98008000ffc2557fff814ffffffe148c001f06d483f7075f03daabe847eb
  | 0, 12 => 0xef7b1e6d51d86fffffff16ae18ffc2557fffbff5ad7e7f3eee79e0f92b7c08f8a4a53066140c00fffffffffffff4211663062618
  | 0, 13 => 0xf83faabf847ebfffffffffffff07c055407b8145ad7e7f3eee79ffffffed59d860000001eb73fffffffffd7bf9e0000001eb73ff
  | 0, 14 => 0xff3ffebff77ff00000012a627918c681c38c861e7397e3c7379e5ad7e7f3ffe7d5ad7e7e3ccc615ac6e5f3eea79ffffffed48d82
  | 0, 15 => 0x4a53066140c00faffefffeeffb07c055407b814ffffffe17bc1407c0554048800faffefe148c00f83faabf847eba528180c11186
  | 1, 0 => 0x5ad7e7ffffffff83faabf847ebb5acf992ae279f5bdfbbebf7ffffffffffffffffffffff3eee790000000033014ffffffe148c00
  | 1, 1 => 0xb5acf99ebf3ffffffffffffffffffffffffffffb5acf99e8c3ebf83faaa1004005ad7e7f3eee79f73dfebef77fffffffffd48f8a
  | 1, 2 => 0xb5acf99ebf3ff5ad7e7f3eee7918c681c38c8615ad7e7e148c00ffffffe148c005fd7f7f3ffe7de7397e3c7379eb5acf99ebf3ff
  | 1, 3 => 0xf83faabf847eb5ad7e7f16ae18ffffffed59d865ad7e7f3eee790000000c11186ffd7f7e148c00fffffff3eee79a528180c11186
  | 1, 4 => 0xe7f97f7c7bf9e0700540073014e7397e3c7379efaffefffeeffbb5acf99ebf3ffffea5d7fff996f83faabf847ebe7397e3c7379e
  | 1, 5 => 0xffc2557fff814ffeefdffffbffa528180c1118605001000110040000000033014ffffffe148c00f82ea8bf843ebfffffffffffff
  | 1, 6 => 0xfa7faeffc4feb4813022100400ffffffe148c005ad7e7f3eee795ad7e7f3eee79e7397e2040400a028080c00182f7bdffbeff7ff
  | 1, 7 => 0xffffffe148c00003daa80007ebfffffff3cce69078055007b014f83faabf847ebe7397e3c7379e188681838c06107c055407b814
  | 1, 8 => 0xffc2557fff8145ad7e7f3eee795ad7e7f3eee79faffefffeeffbe7397e3c7379ea528180c11186e7397e3c7379effc2557fff814
  | 1, 9 => 0x5ad7e7f3eee794a53066140c00ffd3777fffe1c00c00140088000000000000000e7397e3c7379e0000001ea63fbffffffe159c04
  | 1, 10 => 0x1eb727df83faabf847eba528180c11186003daa80007eb07c055407b814ffffffffccfeb18c681c38c861e7397e3c7379e
  | 1, 11 => 0xa528180c00182ffffffe148d82fd3fbabf957efa528180c33196b5ecf9debfbff4a13062140400fdbffbbfbf7ff5fc25573ff814
  | 1, 12 => 0x48080000610000000000000f83faabf847ebffc255617b814ef7b7e7d73f9e4211062040400003daa80007eb1004a09284269
  | 1, 13 => 0x4a53066140c0018c681c38c861f83faab384669e7397e3c7379efd3ffabfb77ff5ad7e7f3eee7918c681c38c861ffc2557fff814
  | 1, 14 => 0x4a53066140c005a17e6b3e6679ffffffed59d865ad7e7f3eee79faffefffeeffbf8ffabff8cfeb1806808384061faffefffccfeb
  | 1, 15 => 0x58051003b014ffea7d7fffb9e0000000284061b5acf99ebf3fffffffff3cce69ffc2557fff8750240044040800ffc2557d7b814
  | 2, 0 => 0xe7397e3c7379ea7e85d4c7b996ffc6f5ffffa7dbdeef9dfbfbff108481828c06118c681c38c8615897e3b3ae679b7ecfddeffbff
  | 2, 1 => 0x2c045406a810f83faabf847eb5ad7e7e148c00f87faaff84febffd3576148c00a528180000000ffffffe148c61f83faabf847eb
  | 2, 2 => 0x7c055407b814b5acf99ebf3ff5ad7e7e148c004a53066140c00e7397e3c7379eb5acf99ebf3ff0000000284061f83faabf847eb
  | 2, 3 => 0xb5acf99ebf3ffb5acf99ebf3ffa528781c3339e5fd7f7e148c005ad787e3ccc615ad7e7f3eee79e7797e7c73f9e0000001eb739e
  | 2, 4 => 0xfdbffbbfbf7ffffffffe3ccc6118c681c1088000000001eb73ff001102000040018c681c38c861f83b2a3f8478a0000000000000
  | 2, 5 => 0xffd7f7ffffe7dbdee99cf9d9e7a528180c11186fffb7f7ffff9ef7bdffbeff7ff00000000000000842004100800003daa800078a
  | 2, 6 => 0xffd7f7ffffc14ffd3577fffc140011020000400fffffffffffffff3ffebfc47ebf7bdffbc7b79efffffffffffffffbfffbfff7ff
  | 2, 7 => 0xffc6d5ffff875ffd7f7ffffe7de711763c7361ce7397e3c4078affffffffffc14fa3feebfe67fbfffffffd7bf9efffb7f7fffc14
  | 2, 8 => 0x5ad36773eee18fffffff3eee790000001c3339e0000001eb73ffffd3777fffe1cfffffffffffffa028281c0038affeefdffff814
  | 2, 9 => 0xfffffffffffffffc2557fff814ffffffffffffff817a2bf84669ff3ffebd7379e0000001e843ebfdbffbbf8c7ebffffffffeeffb
  | 2, 10 => 0xfffffff3eee79f83faabf84400fffffffffffff0028080000182b0ace99eae3fbe2396e3c6279affffffffffffffffffffffffff
  | 2, 11 => 0xffffffffffe7dffea5d7fff996ffffffffffffffffffffffffffffea7d7fffb9e5ad7e7f3eec1000000000003ebffc6f5ffffa7d
  | 2, 12 => 0xb584f19ebf27de7397e3c73414ffffffffffc14ffffffffffffffaffeff3eee79fffffff16ae18e7397e3062618fffffffffff9e
  | 2, 13 => 0xe7287c3c7339eb5a8791ebf39ef8bfebbfae7fb0000000000000fffffffd48f8a00048080000615ad7e7f16ae18f83faabd0078a
  | 2, 14 => 0xfffffffffffff0000601022218fffffffffffffb5acf99ebf0144011223000608ffffffffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e7f1eee39ffffffc000000fff0003ffff00000078000001e0003e7c000000ffc0003fff800c0300038007000003ffc00001e
  | 0, 1 => 0xffffffc00001ec03078380071e300c0006000c00003e7c000000c030003800700c6307fb87e71ff83f803f807e0000067b06e619
  | 0, 2 => 0x3fffc0007ffc633fe39f073e318c79860f0df000078000001e300c7806000de0003e7c000018f03c003e007c00003fff1eee3f
  | 0, 3 => 0x3803180620c630003870700fff0000000000ffffffc6000deffc0003870000c6307e000001e00007e306061e000061800e019
  | 0, 4 => 0x843f8418083e000079800e01f07c07fc07f81f318c79800001e0003e7c00e01907c3983191626c6307e387071e318c00060f0c0
  | 0, 5 => 0xce738679f0f20c63399c99e927f83f8006000c0fffc180e111c6ffffffc6000c00fc3ffc1ff83fcff3fff9fff3fc6307e387071e
  | 0, 6 => 0xc03078000001e0003ffc00000031800037ef800300f8037806e0300fe7c6000c00003e7ce111c6f9bff9bf8f7ffc033803980720
  | 0, 7 => 0x31ee8000003803180620c9b3f9b98f73f318c79800e01f39cf81c78f8e10000003fffffff7bc07be7f7c1ffcc003fff8c0
  | 0, 8 => 0x318fffc000000f83f803980720ffff87fffffe1fffc003ffffc0c6000039fe8000000663060618cff387f9fff21000078300061e
  | 0, 9 => 0xf03c0006000c03fcf87c7ff8e1c6307e078f8e1f7bc7fbe7f7df364c0646708c000007e000001e3fcfffc7ff8fff83f80007f81f
  | 0, 10 => 0xfff07e0000000318c798000000318f9e77e1ee6fffc183fffffffffc183fffffff83c67ce6e9d93fcc7fc67f8dfce7061881e119
  | 0, 11 => 0xffff8006000c00003e7f180620ffc0000000000318c79b9f0f20ffc000060f000c633ffc0000003e0ffe07f00fe300c0036006c0
  | 0, 12 => 0xffff9e7ff1fe6ffffffc000018ffc0003ffffe00003e7f9fef39c1f001f80ff01ffff867ff1fe0ffff803ffffe039cc6636616d8
  | 0, 13 => 0xfe7f803f907e0c633fff9fef3f07c07ff9fff3f0003e7f06e619ffffffce111c60000003ffffe0fffffff87071e00000037efeff
  | 0, 14 => 0xfe3ffe3ff07fe00000031eee39ffff81cf9f9e1c6307e387001e0003e7f1ffe3f0003e7c18e821000061b1ee819ffffffce001c0
  | 0, 15 => 0xce73864000000c033e7f9eef3907c07fc00f01fffffffc07f81f07c07fc000000f83fe7c000000f833803f80720318c1806010c6
  | 1, 0 => 0x3e7f9fef3ff83f803f800c0318c79800e019f1bc79be0f7df318ffff7efeffffffffc00e01900000039fff3ffffffff9f0f20
  | 1, 1 => 0x318c79860f0c0318fffc60f0dfffffffc60f0df318c7986000c0f83f80000000000038031eee20f63c7e3e707deffffffc000000
  | 1, 2 => 0x300c79860e0df39cfe7f7efef9000381c18e82139cfe7c000000ffff80000000007c3fff1ffe3fc0307e386071e39cc79860f0df
  | 1, 3 => 0xf03f803f807e00003e7c000018ffffffc6010c60003e1b1eee390000000e111c6ffc3e7c000000fffffff1eee39fffc183ff1fe6
  | 1, 4 => 0xc7f07ff87ff1f06007e007001ece707e387071ef83fe7ffeeff9318c61860f0d9fffc003fff9c0f83f803e007c0c6007e387061e
  | 1, 5 => 0xfff0003fff900ffcc79bfff8dffffc000e111c007c0180011006000000007f81fffffffc6010c0f80c003f800c0fffffff9fef3f
  | 1, 6 => 0xfe7f867ff0fe0c833803980720ffffffc00001f0003e7f1eee200003e7f1e0638c6307e0000000f83c000e001c0f7bc7f860f0df
  | 1, 7 => 0xffffffc810100000fffc0006ffffffffc00000007807f807f01ff83f8037806e0c630663870718398f81878f0e101807fc06f81f
  | 1, 8 => 0x318000060f0000003e7f1ee8190003e631eee38300fe7f7eeef9fffc7e3e717dec630180810106c6307e3870700ffc0003ffff20
  | 1, 9 => 0xce73e7f9fef3900038671e0e20ffc0003fffe0001c001c00f801fffc000e111c0c63078387071e0000003feeff9ffffffc011006
  | 1, 10 => 0x3fffe39300f8006000c0fffc7fce111df003fffc0000df06007fc07e81fffffffff807e039cf81c60f0c1c6307e306061e
  | 1, 11 => 0xfffc180e001c0ffffffc0001c6ffff983f917e6fffc180e7f9df31cc79c60f8dfce338639f0720318ff9b78f6ff07c00031ff800
  | 1, 12 => 0xfffc0000ff00000039f0f20f83f803ff0fe0ffc000007f800ce73fe79f0f3ec6300638707000033ffc00073f0000000000000
  | 1, 13 => 0xce738039f0f2039cfffc78f8fff83f803180620c6307ff87071ff83ff83f807fe0003e7f18e639318f81c78f8e1ffcc003fff8c0
  | 1, 14 => 0xc6338679f0f200003e631e0638ffffffc8101060003fff1eee3f0003e7f1eee39f9ff81ff8ffe1380f8007800e0f83fe7ff807e0
  | 1, 15 => 0x18079800f01fffc0003fff8000000003ffffe1318c78060f0defffffff180620ffc0003fff8e10640064070800c600003870000
  | 2, 0 => 0xc6307e380071efffc7fce7f9dfffc0003fff80039cff9c78f8ff318c01860f0c139cf80078f8e00003e1b18e63937cc7fc67f8df
  | 2, 1 => 0x67c06e819f83c003f807c0ce73e7c000000f87f807f80fe0fff3864000000fffc180000000ffffffc0000e1f80f803f806e0
  | 2, 2 => 0xcff07fc87f91ffffc798e1f1df0003800000000ce73fff9f0f3fc6307e39f0f3e318c7fc60f0df000000078f8e1f9ff803f817e0
  | 2, 3 => 0x318079860f01f318c7986000defffc780e111de07c3ffc000000000387f1eee21000067b1eee19c6707e7870f1e0000003ffff1e
  | 2, 4 => 0xf9bff9860f0dfffffffc78f8e139cf81c00000000000039fef3f0033ffc00073f39cf81fffffe1f830003f80700ce70000810100
  | 2, 5 => 0xffc3e7ffffe39ffff99cf9f9e7fffc1806010c6fff07e3ffff1e318c7fb66f6df39cc0006010c00843804180820003fffc00071e
  | 2, 6 => 0xffc3e7ffff800fff3867ffff200033864000720ffffe7ffffff9fe3ffe3f807e0f7bc7fb87071efffffe3fffffeffbfffbfff7ff
  | 2, 7 => 0xffcf81ffff8e1ffc3803fffe20c600663870618c6307e3800700ffffffffff800f83fe63fe07f8c633fff87071efff07e3fff800
  | 2, 8 => 0x6631eee18318ffff1eee39000000387071e000000060f0dfffc0663fffe18fffffffe7f7df0000000000000ffcc79bfff800
  | 2, 9 => 0xfffc7fbffffdfffc07fffff81ffff3fffffff3ff803803f80620fe3ffe387071e0000003f807e0f9bff9bf807e0ffffffffeeff9
  | 2, 10 => 0xc633fff1eee39f83f803f80000f7bffffffffff003c1800001c6300c61860e0d9c030663860718fffffff7efefffffffffffffe0
  | 2, 11 => 0xffffffffffe39fffc183fff9c6f9bfffffefffffffff9bffffffffc0783fff81e0003e7f1ee80000000000007ffffc061bfff819
  | 2, 12 => 0x318061860f019c6307e3870000ffff803fff800ffcfffffffefff83fe7f1eee39fffffff060618c6307e3060618fffffffffff1e
  | 2, 13 => 0xc60078387001e318078060f01ef83fe1bf8e7f900007fc00001ffffffff800700000f81c0000e10003e7f060618f83f803800700
  | 2, 14 => 0xfe3ffffffefff0000600000018ffffffff8f7ff318c79860f0000000003000600ffffffffff8dffffffffff07fe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 375 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 375 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 375 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 375 then wireAt i else 0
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
  | 5 => 5
  | 6 => 167
  | 7 => 176
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdeca3d19dae9ce308c4c8e4e355183b22d677cfb
  | 6, 0 => 0x4a1567e849d70f3f4913dfcb4819b5bd4583e62944976aba43e9740a425eb769419355b240f15ce940a71ce23ccf0bb33c38761a3be1a4353b98ea593906f89138259aae37abcd0537204782354893bd34d703a4321ebc7731d2fa82317eeb37317db8562ed04d9c2e4ad3242d0d3ff02d026a9c2c3735b52b0b1b662689aae1236adeff235fa41520203355200eea851e077b601d61d45f1c5bb5201c055b221b2408f11ac3092618379b571627f16315e7169a14e176cf111c91540fe6bc560fa875670f30fd6a0edf34d90ec029060e7ca2bc0d4befcd0d1f186409bb57d8095d6b8107095dab06d6224f055bdc8c04870c4b0180e95e0176789901071bb5
  | 6, 1 => 0xb7fffd0eb6a6a657b67eb03ab58b8b04b3e3e03fb3996be6b12d60a5af033a93aecd057fabafffeca86ad086a6ae91e2a39b1adba27ed801a23b47c4a1e63fd2a1761a739c3c45df9c1292919b48b16898810c9e982a874496a45882963a03e9933f1b9b927b31d3923e7a7c8e901a0d8e51120b8e2dc6117e50474d7d40a88f7d0720777b44655e793b3f7b775b14627665d0d97397c962738643997373bd0372c2f592704555066fb28fb96eb1f70c6eb1a0f56d9d835c6b72c9846b537dc569af1c7f66ad8ea6657972fe63a6849762487c356191650a60d528e85f1860c35e55dac35d9b7505569c0c2d5553f27c511d6c104fbd02e44eb1d2f34dc9b225
  | 6, 2 => 0xfe1ad4a9fc9d0594fc45a9d0fb8a2127fae112a9f4f5115ff4b8f68ff20c8d15f0e34746efe1089eead2cee1e5a7ebe3e544a740e4d2da8edf42654ade799624de71d26ade6f84c5dd4895a6da83d142d81bcf7ed793bfecd717d1f4d42372b7d3f27742d378e0f0cde25afbcd69f329ccdeb539c5f85444c5d2ff79c42ef2a9c2e0e9d6c19369e0bc2457f2bb243104baeda55eba5ecfedba3d4f79
  | 7, 0 => 0x5e5e55825dc9f9d05cd79dab597afee2569c0c2d4ed43b7f4eb1d2f34e9cd5044e4960d44db83a234b27b88f4762a5f946b577e64560332d454f66e144af196a4293be18418bafcc407147b03fdb71ed3ed2bc743d84af003c999f173c2bf2243ab14e073a7deab83a0d16543977a1dc384236a83752931134d4f1113458409a344d27062fac95dc2eb0c5532e0ebae82c3c2ef52a4cf9df28f4f05027c82ae425f99cd323b408a92344337223350102227ca2762013dd241ff75add1ff3cced1ec8bef21eac91451d70e6021cce6d5a197aebee17019fdc16b004e014501b7e11d9147d11647c720de7df710bc379b309eedb4305e979d801e4172800c0ee79
  | 7, 1 => 0xbae1b2adb8e5c5a5b777ed64b71ac66cb6fb7880b6970836b3997487b313b80cb1d349e6b10f9177b04fbf60b03219afaf7c3136ae84dfb4adf49517acf257f6accb9a1ba99fd440a8da9b51a74e22b7a5bc7f85a5771cdaa54f0acfa422d9b29be5b8609a5356d49a264580981a8fbf94f7694f927b31d38f084f948ea719558db77acb8d49cdd88d4448e8893b30d0881bbd8987db1dd5876d70e285dcdae6849e699d831f807982e80c8e7e1df2267d4e94aa7c3937ae7b422a8c78344e507826c0347257cebc6fc3b5cc6ec29a046e51e6666d8a14846c366ea66bf57e186b7485da67035e4964c2274763f7cd666237e4036191650a60d528e85f6186d8
  | 7, 2 => 0xfe4b6293f9512d04f87ff0f8f87e067af785d0d7f7476b78f5f9d2caf4f5115ff3e5eef2f3913db6f2e8d555f184d398f0cbf124ee22d52dedbb1116ebc56f1feb631b23eb442134eac16df2eabab195ea063cdae9937253e7793745e765e076e567c43ee136a523db34632ddaef8eb2d645b68cd5a42fe4d4e50f83d1241eead0b671f7ce6c705ecdefc06fcd99213dcce7e4cbcc3c94e0cc03978acba66481c8901368c4df7e10c4dd5b2fbde3c01fbdb330c0bd544a5abbe62fe1bb920fed
  | 8, 0 => 0xce6c705ec89013687d4e94aa5f6186d84e9cd50411d9147d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x310c020064180400c83008018868100310c0200
  | 6, 0 => 0x384000003080000901000000c2000024040000000000000e100000202000000000400050800000e1000000c2000004040000000008000000100180200000000040008080000d010000000002000284000000000800000010000000200028400006008000000000001a02000031040000000008000a100
  | 6, 1 => 0x20000000400010800000000100020200003204000003080000c41000000000200000004000000080002100000000000000000000000008000000100188200000284000064080000c4100000202000000000400000008000000100000002002404000008080250512000000000000000000000000000000001
  | 6, 2 => 0x2000000040000000000c01000000c20000000000000808000002100a00a2400000000000008080000000010000000200000005a82890000002100000000020000000400080800000000100000002000000000000000000d010000000002000000040000000000000000019020000000004000000000000000
  | 6, 3 => 0x20000000000680800000000000000000000000040000000000c81000000000200000004000308000000001001882000004840000640800000000100004200000484000009080000000010001c2000002840000000008001210000000002000000000007080000000010000000200000004000000080000000
  | 6, 4 => 0x1202000003840000640800000000000190200000184000000000800061000000000200000004000000080000001000142000000000400000008000000100000002000084000008080000d0100000000020004840000600800000000100000000000384000000000800000010000000000420400000000000000001
  | 6, 5 => 0x840000600800009010000000000000484000000000000c4100
  | 7, 0 => 0x2000284000001080000000000000000000000000000000080000001000000000000000000000008000000100000000000000000000000000c01000000000200018400000000080000000000000000000000400000008000000000000000000404000003080000000000000000000000004000000080010100
  | 7, 1 => 0x1420000000000000000000000001000000000000000000000000000000000020200000000000000000800c81000000000000000000000000080012100000000000000000000050800000000000024200000404000003080000000000001c200000000040000000800000000000000000000000000708000000001
  | 7, 2 => 0xc200000000000000000800000010002420000018400000000000000000000000000000000400000000000e100000000000000840000000008000000000000002000000000000000000000010000000200000004000808000000001000042000000000000030800000a1000000420000000000000000000000000
  | 7, 3 => 0x1c2000000000000080800000000000000002000000000000000000000000000000200000004000000080000000000142000004840000000000000000100000002000284000000000000c41000001c2000000000000000008000000000000002000000040001080000000000000000000000000000000080000000
  | 7, 4 => 0x2000084000000000000000010000000000038400000000000000001000042000000000000000000000000000120200000484000000000800061000000000000000000000000080000000000000020000000400000000000e10000000000000484000000000000000010000000200040400000000000000001
  | 7, 5 => 0xa220000340400000000080000001000000020000000400000000000000000000000000484000005080000000010000000200000000000000080000001
  | 8, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_91 roots_91 7 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 121 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 121 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_672 : ∀ i, 672 ≤ i → i < 673 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 672 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 673 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496)))) (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))) (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672))))))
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
private theorem z7_544 : ∀ i, 544 ≤ i → i < 551 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 544 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 551 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 38 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 38 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 10 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 10 := S_123.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 1, 5)] (by decide +kernel) (by decide +kernel) low_123

def target (x : Fin 7 → Bool) : Bool := (23038572702042675839120313543948705631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_96289__k11_aux

theorem PEqualNP.Outside.V_meta_96289__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (23038572702042675839120313543948705631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (23038572702042675839120313543948705631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96289__k11_aux.upper, PEqualNP.Outside.V_meta_96289__k11_aux.lower⟩
