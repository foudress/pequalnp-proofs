import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96013__k11_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x1357135f1357135f1357135f1357135f1357135f1357135f1357135f1357135f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x111f111f135f135f135f135f135f135f111f111f135f135f135f135f135f135f
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x15151f1f57575f5f57575f5f57575f5f15151f1f57575f5f57575f5f57575f5f
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0x115511ff337733ff337733ff337733ff115511ff337733ff337733ff337733ff
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x1115111f1357135f1357135f1357135f1115111f1357135f1357135f1357135f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(5, 1), (10, 2), (7, 3), (11, 3), (19, 3), (5, 4), (7, 6), (14, 6), (10, 8), (11, 9), (13, 9), (13, 12), (14, 12), (19, 17), (21, 17), (19, 18), (26, 18), (21, 20), (23, 22), (30, 22), (26, 24), (27, 25), (29, 25), (29, 28), (30, 28)]
def r1sG : List Nat := [5, 10, 7, 11, 19, 5, 7, 14, 10, 11, 13, 13, 14, 19, 21, 19, 26, 21, 23, 30, 26, 27, 29, 29, 30]
def r2sG : List Nat := [1, 2, 3, 3, 3, 4, 6, 6, 8, 9, 9, 12, 12, 17, 17, 18, 18, 20, 22, 22, 24, 25, 25, 28, 28]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ff00ff00f0f0f0f0ccccccccaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe010fc8fc573973967b67bce6ee7d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe000f80f8063863801b01bc60661d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(5, 1), (10, 2), (7, 3), (11, 3), (5, 4), (7, 6), (14, 6), (10, 8), (11, 9), (13, 9), (13, 12), (14, 12), (37, 33), (42, 34), (39, 35), (43, 35), (37, 36), (39, 38), (46, 38), (102, 38), (42, 40), (43, 41), (45, 41), (105, 41), (45, 44), (46, 44), (69, 65), (74, 66), (71, 67), (75, 67), (69, 68), (71, 70), (78, 70), (102, 70), (74, 72), (75, 73), (77, 73), (105, 73), (77, 76), (78, 76), (101, 97), (105, 97), (102, 98), (106, 98), (103, 99), (107, 99), (101, 100), (102, 100), (105, 104), (106, 104), (109, 108), (110, 108)]
def r1sG : List Nat := [5, 10, 7, 11, 5, 7, 14, 10, 11, 13, 13, 14, 37, 42, 39, 43, 37, 39, 46, 102, 42, 43, 45, 105, 45, 46, 69, 74, 71, 75, 69, 71, 78, 102, 74, 75, 77, 105, 77, 78, 101, 105, 102, 106, 103, 107, 101, 102, 105, 106, 109, 110]
def r2sG : List Nat := [1, 2, 3, 3, 4, 6, 6, 8, 9, 9, 12, 12, 33, 34, 35, 35, 36, 38, 38, 38, 40, 41, 41, 41, 44, 44, 65, 66, 67, 67, 68, 70, 70, 70, 72, 73, 73, 73, 76, 76, 97, 97, 98, 98, 99, 99, 100, 100, 104, 104, 108, 108]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [113693807411457]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 3
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc80238209923c9cf325460ec
  | 6, 0 => 0x9923c9cf8166842f6bd497412386e4fb1a971b4c
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff000000000000000000000000ffff0000ffff0000fffff0f00000f0f00000f0f00000f0f0ff000000ff000000ff000000ff00cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaa0f0f00000f0f00000f0f00000f0fffff000000000000000000000000
  | 0, 1 => 0xffff000000000000ffffffff000000000000ffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x645325453205432105
  | 6, 0, 0 => 0x4532058453276453297645327068432176
  | 7, 0, 0 => 0x8453276
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffc880000000ddff77ffffcd5d3d74f5e75f2afd2bf4afcaabc8fba3ee9ee57378f5e3d73d32a2c28b0a18afff2200880000
  | 0, 1 => 0xddfc000ffffff2203fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffc000000000ffffffffffcc0c3c30f0c70f00fc03f00f8003c03b80ee06e0333834e0d30d33f3c3cf0f38ffff0000000000
  | 0, 1 => 0xfffc000ffffff0003fff000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(5, 1), (7, 3), (19, 3), (5, 4), (7, 6), (19, 17), (21, 17), (19, 18), (21, 20), (23, 22), (37, 33), (39, 35), (51, 35), (37, 36), (39, 38), (102, 38), (51, 49), (53, 49), (113, 49), (51, 50), (53, 52), (55, 54), (118, 54), (69, 65), (71, 67), (83, 67), (69, 68), (71, 70), (102, 70), (83, 81), (85, 81), (113, 81), (83, 82), (85, 84), (87, 86), (118, 86), (101, 97), (113, 97), (102, 98), (103, 99), (115, 99), (101, 100), (102, 100), (113, 112), (115, 114), (118, 114), (117, 116), (118, 116)]
def r1sG : List Nat := [5, 7, 19, 5, 7, 19, 21, 19, 21, 23, 37, 39, 51, 37, 39, 102, 51, 53, 113, 51, 53, 55, 118, 69, 71, 83, 69, 71, 102, 83, 85, 113, 83, 85, 87, 118, 101, 113, 102, 103, 115, 101, 102, 113, 115, 118, 117, 118]
def r2sG : List Nat := [1, 3, 3, 4, 6, 17, 17, 18, 20, 22, 33, 35, 35, 36, 38, 38, 49, 49, 49, 50, 52, 54, 54, 65, 67, 67, 68, 70, 70, 81, 81, 81, 82, 84, 86, 86, 97, 97, 98, 99, 99, 100, 100, 112, 114, 114, 116, 116]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3e532e3a
  | 5, 0 => 0xe8231dec8e77c1a18c4d07f973b769025640e465269822b520c427ce169e316a0974e090
  | 6, 0 => 0xfee325e5f90f2afee1bfe3c0d3ddc970c06e211c8e77c1a166c2c4d164980b294c026c3233cd1623
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00000000ff00ff00ff00ff0000000000000000ff000000ff000000ff000000ff0000550055005500550055005500550055f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00a000aa00a000aa00a000aa00a0ff00ff000000000000000000000000
  | 0, 1 => 0xff00ff00ff00ffff00f000ff00f000ff00f000ff00f00000ff000000ff000000ff000000ff33003300330033003300330033003300000000ff00ff00ff00ff00ff00ff0f000f000f000f000f000f000f000faa00aa00aa00aa00aa00aa00aa00aaaa000000aa000000aa000000aa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0xe32905532905329d05539c05b53295529a05329805732165532405
  | 6, 0, 0 => 0x7529a6673298667532466f7532967e32966053290575329667329d667539c667532906
  | 7, 0, 0 => 0x7532966
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff8907ffc00ffffffc48000f92fe27f13e4a44810408000e6de5df2ef5bb5cd3b69dab65bb7efbf7ffffff890448000
  | 0, 1 => 0x3b7fffffffffffffff06d01d80ec1b4a32c496254900076fbb7fff1921a20d10a45bb7efbf7fff5927e23f13e4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0007ffc00ffffff800000f80fe07f03e0fe4f1c78e398c60e1c70e31831cd1b68da960000e0070060fff000000000
  | 0, 1 => 0x7ffffffe0ffc7fe3f807f01f80fc1fce32e4972569000fffffffff39f1e38f1ce701b0e3871c670000e0070060
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(10, 2), (11, 3), (19, 3), (10, 8), (11, 9), (19, 17), (19, 18), (26, 18), (26, 24), (27, 25), (42, 34), (43, 35), (51, 35), (42, 40), (43, 41), (105, 41), (51, 49), (113, 49), (51, 50), (58, 50), (58, 56), (59, 57), (121, 57), (74, 66), (75, 67), (83, 67), (74, 72), (75, 73), (105, 73), (83, 81), (113, 81), (83, 82), (90, 82), (90, 88), (91, 89), (121, 89), (105, 97), (113, 97), (106, 98), (107, 99), (115, 99), (105, 104), (106, 104), (113, 112), (115, 114), (122, 114), (121, 120), (122, 120)]
def r1sG : List Nat := [10, 11, 19, 10, 11, 19, 19, 26, 26, 27, 42, 43, 51, 42, 43, 105, 51, 113, 51, 58, 58, 59, 121, 74, 75, 83, 74, 75, 105, 83, 113, 83, 90, 90, 91, 121, 105, 113, 106, 107, 115, 105, 106, 113, 115, 122, 121, 122]
def r2sG : List Nat := [2, 3, 3, 8, 9, 17, 18, 18, 24, 25, 34, 35, 35, 40, 41, 41, 49, 49, 50, 50, 56, 57, 57, 66, 67, 67, 72, 73, 73, 81, 81, 82, 82, 88, 89, 89, 97, 97, 98, 99, 99, 104, 104, 112, 114, 114, 120, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [65125579096578]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x64dc3748
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000f0f0f0f0f0f0f0f0000000000000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x3468d6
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
  | 0, 0 => 0xfff8507ffc00ffffffc28000f92fe27f13e4e6df1df8ef9bb5c7afbd7fff5bbcfb67da76fff850428000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0007ffc00ffffff800000f80fe07f03e0c60e1c70e31831c1838c1cc701bc7b63da36fff000000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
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

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 1), (10, 2), (7, 3), (11, 3), (19, 3), (5, 4), (7, 6), (14, 6), (10, 8), (11, 9), (13, 9), (13, 12), (14, 12), (19, 17), (21, 17), (19, 18), (26, 18), (21, 20), (23, 22), (30, 22), (26, 24), (27, 25), (29, 25), (29, 28), (30, 28), (37, 33), (42, 34), (39, 35), (43, 35), (51, 35), (37, 36), (39, 38), (46, 38), (102, 38), (42, 40), (43, 41), (45, 41), (105, 41), (45, 44), (46, 44), (51, 49), (53, 49), (113, 49), (51, 50), (58, 50), (53, 52), (55, 54), (62, 54), (118, 54), (58, 56), (59, 57), (61, 57), (121, 57), (61, 60), (62, 60), (69, 65), (74, 66), (71, 67), (75, 67), (83, 67), (69, 68), (71, 70), (78, 70), (102, 70), (74, 72), (75, 73), (77, 73), (105, 73), (77, 76), (78, 76), (83, 81), (85, 81), (113, 81), (83, 82), (90, 82), (85, 84), (87, 86), (94, 86), (118, 86), (90, 88), (91, 89), (93, 89), (121, 89), (93, 92), (94, 92), (101, 97), (105, 97), (113, 97), (102, 98), (106, 98), (103, 99), (107, 99), (115, 99), (101, 100), (102, 100), (105, 104), (106, 104), (109, 108), (110, 108), (113, 112), (115, 114), (118, 114), (122, 114), (117, 116), (118, 116), (121, 120), (122, 120), (125, 124), (126, 124)]
def r1sG : List Nat := [5, 10, 7, 11, 19, 5, 7, 14, 10, 11, 13, 13, 14, 19, 21, 19, 26, 21, 23, 30, 26, 27, 29, 29, 30, 37, 42, 39, 43, 51, 37, 39, 46, 102, 42, 43, 45, 105, 45, 46, 51, 53, 113, 51, 58, 53, 55, 62, 118, 58, 59, 61, 121, 61, 62, 69, 74, 71, 75, 83, 69, 71, 78, 102, 74, 75, 77, 105, 77, 78, 83, 85, 113, 83, 90, 85, 87, 94, 118, 90, 91, 93, 121, 93, 94, 101, 105, 113, 102, 106, 103, 107, 115, 101, 102, 105, 106, 109, 110, 113, 115, 118, 122, 117, 118, 121, 122, 125, 126]
def r2sG : List Nat := [1, 2, 3, 3, 3, 4, 6, 6, 8, 9, 9, 12, 12, 17, 17, 18, 18, 20, 22, 22, 24, 25, 25, 28, 28, 33, 34, 35, 35, 35, 36, 38, 38, 38, 40, 41, 41, 41, 44, 44, 49, 49, 49, 50, 50, 52, 54, 54, 54, 56, 57, 57, 57, 60, 60, 65, 66, 67, 67, 67, 68, 70, 70, 70, 72, 73, 73, 73, 76, 76, 81, 81, 81, 82, 82, 84, 86, 86, 86, 88, 89, 89, 89, 92, 92, 97, 97, 97, 98, 98, 99, 99, 99, 100, 100, 104, 104, 108, 108, 112, 114, 114, 114, 116, 116, 120, 120, 124, 124]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [137977921601793]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 4
  | 4 => 16
  | 5 => 145
  | 6 => 837
  | 7 => 1280
  | 8 => 561
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xae3e0cfb647aa23760054fe3220f2c73
  | 4, 0 => 0xfc040261f09221c1caec7d3bc4e42927bd3f860cb602e1c0aedaedc392734c0b91f6780c7b451cad6ae2c5a2671031145a5ea4864c35cd292a84337e0abe8c12
  | 5, 0 => 0x7faf11ff7e6f16577d4cc20276b9e8bf74f54b097149165b6e1338ef6d5707a36d48e7266b63167d68b1302268ab7e7f67e256e067aa61a866feb441668596b3626e478f602b6de959ab8b7a593af1df5884817857cffa0e57029c36526abc43507ce5c74ee435894e87bc334c6124cb4c0ac007499a334f46b1526645723cd7455200fd3e5817273d4f382d3c5d320f3b7cb9df3b478ac539c4f7f2352b84fb34ea9446341d7d2a341632fa310b184d303904262b28ae3c2846426a26a43a85253d903e219679b01dcb647b1bc1a4e41872342512e520e412aa1e8d0e48cd620bfd9f490b40605f09a56f28084f2fc3056768df04d87fa000d00d6d0020097e
  | 5, 1 => 0xe9bb4621e839f128e6cb0e2fe610bfa4e465c25fe4206184e249e7e2e1769e8ddf2328e7db70f371da5d1605d9bda182d82720b4d6a033e3d507b445d4838a47d40a0082cf8ce6efcdaea684cb2711ccc814e763c7ef6023c6df9ef2c5fab263c3174189c1ceef47c1b03179b8a8bb08b1790b41acfac519ac8e7bdda8d02612a8c0f282a8b53b87a82d76a4a82499eca79d9104a5fa843ea3f78500a33e7179a2afce869e6a6c9e9dd8ae849cb2b94c9c1bfcb99ae8531697b8552b9713536496690d3195a1107393712b378e26209f8dff04bf8ce266928cd6d8a58b0fe5b78ae3b3258994f93f88c4f41985dba77983e209b781ad4018818010c97fd52c24
  | 5, 2 => 0xff2c7abefca0e329fa907689f8907dbdf8466a79f7a1402af6baaeddf53b1b96f40c5f2ff071b0a6f0407463efa78d85edf7f6ebecf511e1ece0418debc9a9acea3ceb7c
  | 6, 0 => 0x10948bc0109443d7106d891d104a686010109ab00facb26f0f7626df0f3611a40ef4365d0ee841770eb28ba10e83c1990e6bbaa00e2b9a7b0e03d39a0dbd250a0db5bbb80d32b72d0d311b290d1a83100d15612b0cf25c0b0cec81100c6b38ff0bf020b40ba8322e0b82edcd0b4d32410b07bc340ab24e9a0a9f6cc50a698c0509b8743a095b8434095607d109543a0408370621081abf4708177087079613330767dec806e553f605b37bf2057cf06a056b564f055fab50051562ce0452f23f0438412603a082a10326abe4032333c1031a4d4e030cf0e102f582a202d9047302d8acf602cfd376023af3dc0225039b01f5577a01bd7fac010d93390066b546
  | 6, 1 => 0x21059fa020ea0e6720da1cb5204219b8203cbf321ffa66221ef2a1f81e92c27e1e1af9fd1e0f24bc1df190c61dd18d001dbc4a381d26703f1cb84fd21c91f30e1c4dadb41b39d8881b0f1c9a1ae8ac171a8e903b1a7b357a19cd40b219a99688198d5ea1197da61519672100191df4a819113aa71904d268187b7661184925601823b28717adc35617ab263c17a3c0101796608517240e9616edc24216b1f3f816aa8aa6166bd7f6165baca9164f622c15a12c6b1599e3f8157c6881154a447b14c7ad1c1444832613eddab913a754dd13943bb312ffbe821275b45e12233161121a4dac1217fc4a11d9d7901188c3151117546f1111e68e10dd36ef10bac0e9
  | 6, 2 => 0x2f67bec12f60fe9c2f3c93f32f2dd0c12ee782152ee1a93c2e6ca4222e4e6f292e4ac2af2de74e252de2e52b2d724b902d2f36872cfa11502ce91e4d2ce5feb12ce1b4fb2cd543e32c6c52122c54442c2c4cf9fc2c4848fe2c132aac2c0753bf2c0016d32b8bd5e22b0279db2addc9692a94632d29b6152c28f885d528f85bdd288080872820e7722810b43a27a8c34d277c913e2765a088274f0bcf27440c17273ea49f26d219c62676cd8b2607f6a525c7c02525a1375d2591283c2586c1fc2554ab00253d903e24a151262497a8e7245c68f5242357e5241bee93239449a623778324235f753e23414f7a231b8f3a22bf15e422979e2a2170454f2142b985
  | 6, 3 => 0x4224404f41e9ba9a418e615440f3a79c40d139f240a4ea0f3fb3d70d3f72375a3f57b8f83f551e633f15dcad3e5060d23dffe60b3dd5b58d3daf9b683d6e27f13ce2d8303cc059b53c5c63db3c599af23c4832b93be3595e3bbadddb3b7f894f3b20f5b33ab9610f3a9eaab239ddb5ff39c5a81938888e363832d8af37617310373db06d3730768d36a5a140368d1464364b0599360fddbc35fe869e35da444a35891d8334c5dd3b343bb2bb33e7845b33c96fce33b380e1337e31c933727bc33246597131ed54c331d3108e31a9dbc4319f38983184c2c2317663053101134630dd65be3086683e306c79603057d38e3033738d2ffe40c32fa9fc312f778483
  | 6, 4 => 0x52a67008529e7506527afbcc523f10fe52283001520215dc51cdb86d51731f3f511fc0a45115dcff51155cbd50f8d35a507aa7e55073603c4fba176b4f87bac64f3c8d144f392c334e96d4a34e429ddf4dd49f4a4dbb99724d839e8a4cafd60f4c6441ee4c525e214bf983ee4bf7efc94bcd07474bcb5f3b4ba3a3374b5e13dd4af5305c4af142704aa183454a947ab84a636e7e4a219f0049d8ae9e492ca4ba4905583848d8e97f48a93b35482740ee48009a604799413146b1526646871d654610a9bd45f81749458ffdab4580700c44d2d6fd44c6ca8444b884da448ecf9c4480a4434430df3e4392c430438cfe6d42dc4df842950ead424f44c8424a92a0
  | 6, 5 => 0x664f8f3765ec12a8656838eb651b439464f22d6164cf586263fa22b963d2062763c5811e63bac8df62d16f3562b7794d62b25b2d62b02f1d62acbaf662ac970562365e706214dfaf61475df4613b4ce65fddc8275e0cd01e5de439365db240f05d49bc055cd23ddb5ccd64fc5bdf14d55b7258f55b5fecf95b2cfd5f5ad33d295aa7cb475a67ee2d5a62bf3559d2050759c07e3559844134592010c1591bb93a582783c15819636857fc9d3b579f7cfe574dcdfe5715d31656eb4722569d0ec1569c736b55e9021855b76a7a5585343c5531415654d88d0a54d5d31254c55d5754c3c23954303a925416e35a540c85d553e66bb053a745e953679f5452b61f15
  | 6, 6 => 0x78eea3a2782edeb1779eac86776a4e6b7691ff9f766abe6a764c849875dfcbba7577799a754b4e89753732977423543f73c2506073a873a873781a09735829057316b58e72d63cb072a1c64f725e0c2b7210083571f0c056716c4fbf7086a6397039446a7028dd3a701f68b36fd4edb76f8bce3f6f65c4196f5c6f166ef0afc16e37d03d6dda76716da8b8626d92e30d6d8bd5736d1d8a0f6d06998b6cfddea16ce9a4556cc2afcd6c90c80d6c389f056befaedc6bad959e6ba7143b6aa066e26a301bd46a16b602697fdd5d69723e5f6959a3a468349a2468286b9c68232d916804e2c267ef001c67dd0b2667d9521a67d385fe66a70fde6696a8ae66508f6d
  | 6, 7 => 0x8d88e2348ab7be1389884bae8942af458870bbf787d2520387bc75f98719cd1f87119f47869561428691f8fa85eac98e85c2a1f185b064f2859479578539898e850d9fa784f6d4338445315d834447fe830d782582f17a61827dbd8a81e3729081dc286081c2a75b81bd1d65810c17fa80da42ed80c5d58e80874597807ce8dd800751887ffe5e8e7fd94d997fd8713a7fd52c247fab6b787f7baa987ed19fd37eb8a2547e6ee6997e401d777dd5a1607dcdcce47da08b3f7d884c7e7d7d5a687d5aaca17cde3a337ccdd3037c9db97c7c6067977c18d0b97bf941d97bd4eab57b50f9a57b41f2e17b388b487a2f36a77a2bb3f979358c0a791dac28791661f8
  | 6, 8 => 0xa26647dea1e60035a11df0eea1163d2ba01ce66b9f5e6b7d9f0be79f9eb2dab89e7815459e6826f49e403c209df9c2009dd820e99d65176f9d3ec18d9cea3ab99c4c41149c2e4c029c26b9d49bbb898d9b16f8a39a5e1f419a105f6199b32a09998d25939973902e9956b0fc9855489397c57a9c97c471679763c910975ffc8e97507b9896de4ca196aeae8b967703229650284a960f758695dcda9e94e9804e94acf4f994703fa59449aad59438e4ca93d8dfae93ac8d0193a393de92cc3dda929d5f23927f03949263e1f89262dadc9206ff93910fa268909856a5909509f59046f5c38f8366cd8f77421f8f54d67d8f54cfb38e9fd4338e9ae4898e3fadbe
  | 6, 9 => 0xb81c91c8b800f085b7fd6267b71cde99b6f4d7dfb6b4a597b6772588b63a0d7ab58a4ce6b54dd6fdb4fffa01b4612ff1b4194874b3831b4db35a8298b32ef2cdb2f30387b25736a1b1c02771b0ff18bfb0473c3bb0072979afcf2e91afa84d22af4e3146ae9a596eae780740ae48b3d0ae415282adfccf10adf4fb33ad09630cabd1c2cbabb8ba06ab598ffeab07e9b3aa6d6a58aa3c0e35aa0b31dea9cdfab8a9b3d869a9363effa90f88bea8bae3f8a8b1a3a9a89c752aa82ff4ffa76ce433a75b7bdfa7122f89a6fe8980a6004f3ea5c47dbca53781c5a5345bdca50576dea5043d4fa4e5d2b4a46df90da3c56c86a3c440a0a31f5a1fa31cc9f9a2db4668
  | 6, 10 => 0xcd0468c1ccb41e1ecc8248edcc7dc42acc7babdbcc400097cbf8b5e7cb3cdd65cabe27a9ca87f3ffca78b0c6c9886a33c9727547c96bf573c8f29fe5c8e238b5c88910d9c843b8e0c7fa3dcbc7549222c74def15c6ad6f16c6accbd6c675f1d0c618da37c5b8eb7ac5b46421c50cbc1cc5030954c4a90a57c48832a8c48689bfc47fde25c3dee736c2fbd063c2ce3fb5c2339c92c22f509cc1d534c0c199d98fc12bf31dc0f5bf73c0491c2bc001035dbed0a8bfbe74452dbdb7fce8bd7afc62bc714ad9bc482433bc3ace79bbba17bdbbae0c13bb91bad1bb70d4c8bb4e088bbb1cfd09bb1b2a82bb0267e0b9d466c9b9bc9bd7b97eecebb8b46a77b8430034
  | 6, 11 => 0xe3bd0692e36a9b9ce2802713e1b2e84ae1245a84e085117cdfd7c4eadfc397f1df613bbddf3b2198deef43b4de60266eddd3b8e9ddbd47ffdd54f292dc9c8961db865011db70f371db693c2fdb4abf10db12334cdb101453da9cce0bda1686aad9ad658fd8b5bd75d8972c3fd894d57dd7a945eed79225f8d72f8974d7174b3bd6efc5cfd5f937afd5a8ed0cd55714f7d507671ed4e9965bd4948061d457632fd41e2fc3d3b2f697d3abac67d3a7ba73d2f156a1d2918123d22e9b63d1d707a3d1a7ff1dd17ddfc7d10ffc83d0b01493d08c6db9d0441c32d03f0062cf73357eceadbe3ace9d570ace8ebbf5ce18be4bcdf7d842cdf08e12cd6eb574cd2594f8
  | 6, 12 => 0xfdb489dbfd64e4e4fd0f46a2fc7d9c1bfba122b7fb92c82afaecd8adfaabb3b3faa60c9afa825d2cfa5556c0fa547143fa4eb206f9e43585f985b583f974e9eff8a05cdff872ddaef8342776f74d0bf1f6d480baf6a897cef63fc711f5f81d08f5b10d34f547c5e4f496434ff3c079a4f33b6e38f29418e5f1bd7a66f1b13dacf13becd1effe7f36eff380f7eef175dfeea87ce6edf7f6ebedc0d97ded9b5182ed527977ecbc3e46ec306204ebe01761eafab33ceaf73b02ea78aeb2ea6aee82e9dc8aebe8f7b3fee844b212e80e31f8e76ad0bfe71b83dbe6feb209e6f5c7b0e6efbbb2e6a939d0e62ebdede518849de4e31977e465c25fe42f0297e3cd5561
  | 6, 13 => 0xff6007edff5be4c9ff4341c0ff2c7abefe9050f5
  | 7, 0 => 0x8ef1d11081ede0c0800c97f07e379710796f16d079692ee079613330784607b075e184b0706cc2a06e6a5af06d91a16067db322060a6a3f0606e95705e1357505adbcb6056fed6c05494b29052a474c0529230d04c274a204bdc1ef04b58b8d04359a74041113fe04034158040002e003d8da9b03ca89aa03ba68d80398584d0375200303652a720333febc031edbc6031902ed030d8b3302e6811002bad92c02a43d8602a3fdd302a1e78b0285c8da0220a752021ea7d602134aed01ef3b3c01a5cbc70193db8c016a1bc801669038015131b6014b17eb0143d5b701316b01012077fe01190eac010daddf00e3454100c9dcec006dcd23004a845d00360278
  | 7, 1 => 0x13eb30be13a9910b137d159a135a3e86134d365e132e561e12ffbe82127d7552124b79a312373fbc120f8e5611e9a0af11e6f51911c425a311a581a21197a1fc118277eb1175bf5d115b5b56113b996a10ba723d10b6f90d108e73dc108e28961063a0030fe48a580fb6e3000fb1ac4f0fa412380fa26a3a0f5fcef50f5e5ebb0f584f640f2ad1fc0f1eb6170e9273ab0e3bf39d0e204cb00e18e35e0e150fb00e0f11910dfd01ca0df00db40da3488a0d883b0a0d46f84d0d0e50d80cfe741e0c50b1400bc4e2d70ba8322e0b7620ce0b750a1e0b67d03e0b54e87e0b4de4c60b02946b0afbdab80ae0fbde0a6e173a0a47376d0a35e04f09380fd409258b65
  | 7, 2 => 0x1ea0b5f01e9ac82f1e7e86c31dedea371dc7ef3e1d7c6f7e1d3c2d0e1d1dc5eb1d1043301cf51ab41ce5487f1ce094e61cd9793b1c91f30e1c5e9a9f1c5b8e121c5461991c463f541c37f4111c1b4f211bf5e1041bef59701bec759a1be51b771baba08a1b72da101b5800f01b28d0711b02b2151ae8ac171abe77161a9034131a483e531a48036e1a35a33b1a2f70fa1a173786195605b019155cdb190a30ae190919c818fe243518fd544d18de9e0718c6294d1869d8a0186838ef17dec20d17caacab17c4581e1762a79616cc685e16869e79166ec128166030cc161b96de1589b7d5154dc042152b014d151e496014e5f05114dc43c0144267ee143be736
  | 7, 3 => 0x2694c9cd26766aaf265f89b2265dc7ae26538ff226396f8d26089d152604191425c4919625aa78f0258bd4d22586c1fc257f77cc256e3820254d36b0254293f125302d0b24e1448824b201962449f1ae24115f1d240a95952403828123daaaca23c29ce423ad2b282373e6c5237085e42312a65422ee679722b6e41b2279f790225eb2ef22296db42217acb7220bf8fb21eddd1921e5623521c76e4921c5487121a0b47b219c27da219b2b34215878e4215296d2213bbbe820a3c296209de1762089b7d22081899f2071226f202f497a200460f81fea91591fcecfb71fcdfbc71fc053ec1fadc5b81f7e77fa1f75e5c31f1124051f10b8581f0cb2be1ed7b4ba
  | 7, 4 => 0x2ecfcbc82eb07afe2ea2529b2e93880f2e8ec48a2e8a57fe2e7379142e71887d2e67e3522e1a09662e095eb82df7d7e62dbb9ae52d920e5c2d576a722d1284ed2d1208c42cf53b742ce5feb12cc663a72ca698f22c9978162c72f1902c6d3bcb2c41870e2c33f6ec2c1e4b5d2c0e463f2befeab02b8527af2b4d2cc72b41ce8e2b2a4f652ad468722ad3cd1c2a9d14172a95d5372a7d207329fc97fd29e3487529b3e1d9299457802965f15d295bad7b2936e8d728e7344628c61b1628c5b6cf28a985ec286ff2b328679443284e3d0b2810bb4f27de9f9a27ae4b8527a1cc45278b7ca5277b69fe276f1f13270cd9d126ed78c626bde4b626b2557d26a1c28d
  | 7, 5 => 0x394612d5386c32b73852705d383f92aa38317c6a3825b034381a973838095fd837f2229037c9976b378be565376f4eb7375cb24036e9b4de36e3f0b63675ac15364427f83601daeb35fbd5a035d9535e35a6f5cd359f331e358c2a0f3572a69735249bc934bc014134b5b118349061f4345a19be3459391a34387a59341521d83405527233fc96d033ad2bb433a43e173362da7f331807bc32f825e932a90edd328181fc3261b7473252a875322bb7c5320d036a31c6aa7e31a7810e3109978c3101204b30ed730b30e893b330df926030b3a8df30a1cc8730984910308909a330166e863011443330057ae13001a8bf2fa9b2a62f9746aa2f805ca22f645710
  | 7, 6 => 0x4270bfd5421dfd194211d02241e127b1416825544154e3c041473f4b4135385240fa097e40eee6cc40cb0ceb40c821be40ad6c87406732c93fde6dec3fc732ad3f9d1bb23f8258e83f551e633f47fbeb3f3724523ef6a9d93ee819683edfd1f63e97aaae3e46ae923e37de0c3e0d8eb23df1af803dd75b083dcbf2433db7370e3db0d02f3d90fd553d730cac3d0ff77e3cfa21603cb5a1803c97ee463c5fc54d3c5a87423c5979803c4114ac3c3c3c733c2659cd3c26095c3c1464d73c10abcb3c0adfaf3bce382f3bbdec513ba8c6cc3ba030c93b8c582e3b186edd3b136e9c3a87e91e3a2dbecb3a236c593a12801f39f93b3939f398ae3993dd4b39529d45
  | 7, 7 => 0x4ba1a81c4b45b3cc4b22341c4ae2dcfb4ad973d74aa2181b4a6b854d4a17256b49aed34b4982a83a495687a6493c112548f275d848eba98648aa273e48a0f85a48a074f048471d1648404e56480b408a47f9aa1147dfcd5947af73ba478f82b6474e0f3f474304bb473b7d804729f31947025da046ec67b746c6d524468c55ec46894cd64647bf794638d314460b664c45a3a970457748874558d951453d0acb4529f22a4512f4c144f1f74244e69d1144d03bf444ce162d44bdffea449af04b4491f00a448925234481271c446e8d34446036eb442f350e440c476843d40115438e676b438de5084361a93f435e8ee64328097243228db942e5da05428bfec1
  | 7, 8 => 0x55f4771655e8acb955cf86e75589ecdf5585de3155530b18552dd42e54eeef4254beefa754be9f4854b9b1a2549402fa5473c18d543eab39542b245f540c85d553679f5453314bb5531b31dc530a042b52fe3ad952effc0552dad344528a88a15249152a520cfb1151f28b0951d646e551c3dcbe51bfa62f51b4b419519e6ea15192065251052cb450cdb20c50a069385094922c5093f1a65084a41b50502a6a5020d2d3501468924fcece8a4fbba4124f794c924f0099aa4eb8a3384e70e11d4e6690584e5f7b5c4e5099754e135ba84d93dc954d8706c24d733a484d6ce5bb4d5c25f24d25fd534d0d4c4c4cb4c2454c921ea54c6c8cef4c680dc64c3c81fb
  | 7, 9 => 0x6320b5a862d72de462d23e3a62ccf2c4628da2826281807e61fb1c56619e748c6190b9d961906aa661475df4613e3289612f52fc61037f3a60e0559460504ce85fde95985fbf91bb5ec04c755e8fdea55e1180a65e0501665dc860775dbfa55f5d95d3115d72a7d55d2d07ff5d28f4635cf017045cadf2545c09abb45bf3cfaa5bc1c96e5b7434a75b6f40065b64f2af5b48f8f85ac2e8765ab851715aad26cf5a6aeae45a25d2055a2377435a15ffd05a04736659c7dc1a59a14a02598bd127598518ea59833867597e24f6594dd89e592e2de458d6503158cec2f35867eba6577e69a05744d1d6573eac6456fb246f56e87ad456a3a95e566a881555fa010c
  | 7, 10 => 0x711a2d0a711359aa70e4ef6a708c04e06f9c264b6e94f23d6e47b9126df643806dd9501e6d9ea8cd6d342a496cec79236cd51c8c6ccee2d66c908d566c8419c36c6033e76c17c25a6bfcd44d6becb5956bcd4fc66b87d5496b3497676af397156ae6083c6ac0a9766a91573a6a74c0b46a395ca76a31f6d0699e7810699a74f46923dec7690efa2d69026d6f68e44eaa68b56da168a799566881048668703e7b68232d91680a44e467dc0ae867daed8f67d7ead867aa0557677801c7676c9ae66703978b66cac7ce66b65d4566b227d9668ae6a3663e5944660b6b3d6573b8bc656aa9cc6546fc1964cfb05664a9d9df647e3e5263a1f5bd638c302e636474a0
  | 7, 11 => 0x7d30faa97cec7fbe7cd3cedb7caaeb3d7c7bf85f7c6e9b6d7c67fb8d7c674eb07bf83c087ba106727b49d2327b49893a7b35e3317b100cba7b066cde7aec5a447ad039347ac180037a9ebdb07a9b39497a6d83e77a36a7df79f6d08479d920127959983a7951cb48793cd08f793b9700791b54cc78e7b3597887574278194d7277e2233277b2719a779190027787a82f7756b3d0775423aa7730dd5976efd18a76ba1dcf763d78367606b89175bf138075ae762f75627b47754b4e89750883f873b61c4f73732c9f73571da273434150731684ea72e1c68c729f80a57292a8c97245cb427239b36f721d79f571d8197671d572e17199e6aa719200187121946a
  | 7, 12 => 0x8a89fb078a49a06c8a1f905889ec09f789d95f7a89c1a69789bbbab3896d394c889889a28850a2258817f35d87d252038793ea2f872cd48f868e90528685351f863d1fc9862fa25f85fa301985f422c2856ed5b285325e86847892e4844cf008843e832a843582ac8406884283fb3bcc83e1293283d5d32283631c4282d1b31f82cfc28782af60f18278ac3381ad79c1819573f28193156e8159c9f08144361a8087459780821e36805cd3f88059dc05801ec1787fbaa0087fb9bcc77f7740317f3f43647f0d5c5f7ebd748f7eb8a81f7ea4c4097e7367e67e6103807e4985f77e4275977e401d777e1cc0b37e01dd267defaab37deb321a7d6d98b07d46e26f
  | 7, 13 => 0x96aedc47967703229675c104963e113b961fefa2958723359560c9d2954fec4a94b35c5a948075dc947747cc93c63ddc93c53f1393938f8d938c29849308027092d4ce4892cbdb9a9294e6439268b5fe9262083a924d38c69240c041923c4a4292165aca91ef569991b2561391b0050d91945fd9916c9fb991499f6e90faa9729075d7489058e3418ff1716e8fe15a178fd3b1708fc914828fb670ba8fa980f28f8366cd8f5456ba8f41f3568ef59ee78ee5758d8e6278b68e1bfe1e8e0bc07a8dd0d5ac8d8d70588d735dbe8d025f3b8cff3bac8ce7f2e48ca745268c53eb798c384a368c34bc188bb181648b7814848b5859888b2c31908b0b9cb98b0304dc
  | 7, 14 => 0xa5df58cea56e1dc0a5475634a500cfbca4e76e44a4a55840a47b75e3a4765a13a2d4b0bba2685d91a25ae027a25017fca1fba93ea1c04ff7a16bde93a15ceea9a14239e0a13bc272a0eb77cfa0e86aaba0b9a29ea0b3058ca0aa0458a05e25eaa0582b6ba03363029ffc60369fd36c279fbe66399fa3ab359f7437169f45b1679f2bd3a79ef5815a9ebf4db09eb96a409e51e0e49e403c209e3955a29d4343349d3c3de09d1992669cc06a8a9ca0039b9c80f8729c67d02f9c542b6c9c122b1a9bf43cc69bc3777d9bb3f8da9b120d6a9a75cb759a18538799d9f085993a630598c00d4498b737d698975ef1989449279808571b97f0b82f9763c91096f80db6
  | 7, 15 => 0xb87fe32db8665c48b81ef06eb7df36a2b7ad1ebbb7a1f54db7804647b7433cc3b7103733b70a75a9b684e97cb60269a2b55bb435b517178fb4e631c2b4b220f1b480865bb4430ea5b40f1e9bb3eb0334b3727b49b358224fb33afd41b33107d2b3287300b3269d65b297801fb2933298b279bfc5b2073419b206fe1cb1b260fdb18c4c43b1881e6eb0aefa7bb0571988b0460b44afa84d22afa095e0af8b86f5af476e04aecef058ae70d47cae15a6bbad150f22accea3c8ac2248a1ac14422daafa63baaad071b0aac99f0fa9cdfab8a9c5a68da9c144a7a94deda7a943994da935dfc1a899328fa8558974a7df1424a7a9132fa6fd5835a6c8dad4a6132cfe
  | 7, 16 => 0xca5b08ebca064b77c9ee62aac97f1f95c9515efdc90becf6c8f81b64c6bd4c63c5f4d417c5ed85c4c571303ac548aaaec526a1a9c48cc85bc47bd996c46d3a9bc435d8e7c335fdf5c2dfd697c2de1d02c2908081c22f509cc1f8332ec189d328c15f99a4c0f397f7c09caa35c067bbb5c0177112bf8619b2bf79b86abf6b8354bf07bd26beb6843cbeb1e16dbeacb8d2bea94c1bbea24833be27ee19bdb2d587bd7afc62bd2f0dafbcfb3ac6bcb37e34bc869da1bc458ba9bc2dc2bcbbdf3fccbbb3b3f2bb472c06bb360bbabb2d2161bb271563bae5cfe9bae09381badaec23ba66179eba212081b9d0a091b9a3c969b99dc288b94fde4eb945d1cfb91a7328
  | 7, 17 => 0xdbaedd89db9f3879db7f1ededb797324db600c28db4ae6eddb4abf10daa95d59d9ead5a3d9dc9cb5d8f42eced81d304dd7cfae28d7ccb2a5d7cc6cd8d756537cd74b9fccd74989c2d7444a92d7405971d62cb12bd606e056d5f4d95dd5cf0731d5a55729d5727fbdd4e9965bd49e0ef7d4191bdad3ed3d77d3a7ba73d39f7301d3933e7ad37a9b71d363d46fd2dfe35fd19c3e95d175428bd08c6db9cfd87c68cfca21dbcf8312cbcf58fd8dcee30d64ceb9b6ddcea4fd8dce8bcaf4ce3d799cce1b8f36cdbd0f34cdb0e4b8cd6eb574cd419ffecceb1c57ccda3843ccaa375fcc6abd50cbe69ed8cbbf4674cba8a419cb4e41e4ca9d3507ca70b046ca653a1f
  | 7, 18 => 0xebe7d78eebc9df1febc7ce84eb251bf3eaccdd70ea86bbddea73423cea5d1f36ea0ded4ee9fc5596e9dc2280e9d2a346e88de3d0e87bdcd7e82414a7e823f3afe7db7566e711b769e6f19e3ce646cbd3e62ebdede62cb939e626767be58afb16e5894079e549403fe4fc5cefe4cb9d88e497e09be481c211e474a3f1e444dc05e3fc4605e388ab73e3784443e36d6b55e31f9b28e2e9e552e2de5b93e262f42ce1f47ebbe16a10dee14cbadce123dac1e0d1c9b2e0a292b0e0923340df9914e2df613bbddf5e4e3fdef67b44ded6c676debbbe49de462ff7dd88e2bcdd4a099fdd396f64dd19e079dd148aa8dca5e5d2dc9c8961dc9441efdc5218f8dbcd6ce4
  | 7, 19 => 0xff9ea5caff48dedfff39d38cff2a4eafff15231afecc8879fe58cc20fda21d51fd6f3f48fd2fdf86fd2fb58efb75fe50fb21b90cfb1c4510fb097377faabb3b3fa68b696fa3f5056f974e9eff928a4a0f8d1239af8cf0298f877473af85ab196f7d7e73cf7aedcd5f796ceeff778a92bf6d49b21f677990ff641c472f61b8e6df5ff47bdf53cf951f532d999f4ad9841f4792473f431bfd3f329fba9f2cb6c44f2ca1c2ff2751aaef15dc9f0f140c46cf13becd1f0efa983f0c94cbff0a9a4b0f0a13bcef08c4f92f033d5b2efed2085efb3cd1fef936b60ef24cd55eee3184eeeac80c7edb1d2a7ed6ae00becebca60ecb2d012ec6d1331ec5b0c38ec3e0aab
  | 8, 0 => 0x13b9b299137f559c136e7e03131f731913172ba712cf045f127e084312034bf411f56dd811aa665d11a74fbc1147512f10cf47f7100673930ff546020fd78a7a0fc3b1df0f4fc88e0f4ac84d0f43a3cf0ebf39420dcb36fc0d7d6c860c5d09e50c51f0e90c0d30c80ba6a8680af6a3730ab35a530a7b81a90a6e173a0a39349c0a332f5109961dd30917082808f35af208ed0ac9089092cb0833f08107c4f17b074f616d072f7f9a06f173f906e0688e069910f8068a02260630f1ee053879fc04dcbd2404d9263804c0635404802b8e039fa6b502c61e3b02aad2c5029f3d0301b07450012c95250115f74100ddf2a300dcd76100c2c4c70055a50e00274461
  | 8, 1 => 0x2adb030f2a709c1529c1469029bd37e229b35931299a107d298a64c929652ddf292cd5a0292648f32779228e2770017726f7bebc2629e4ba2617efd52591e6462550c92d254a64ef25050bbd24582c842406283b23af9e432337f35b22f54429224ab55921eb7d3521cb364621aa93f920e0c95520d44a1520a6b9b5209f67772073dbac1f598dcd1e3e88b51dca0a4a1d7c6f7e1d29cf891cf51ab41cca14431c4f9d401c429a3b1b7a5e6c1afe2ed51ac0a6871a702cc51a69146e1a42bffd1a23b76719629407194a4e7219056fde18d249fc18c949bb18c07ed417beeb921795e89716fa6d0e15ecdf7b158cbb721526407d14e4c6381493256d13d47563
  | 8, 2 => 0x416b83fa4123d2d441063c8740c7e70740bb7374404f1c0b40240f463f6bf1183f3de41c3ef803273e70b6583e6950813e191ae13dd5d1c13dd5b58d3dbba2f33d8fa0533d4653de3cecc7523c5b53ff3c5a87423c419e953ac2405438e1339038b59803381a9738379bce51378be56537839df3375cae6736b8da2f368564fe366502913642754e360b263135c8138a35c7c45735758c3a353ad8eb351f28e73517af453415ef4933ec113e32f7a62631f8b32431cd2cc231aa0186316461b031604e1430c70ccf30be63352efa42272eefab222ee480802ecb0af82e5ad0f42e4d59812dc2dfc42dbc729b2d85324f2ca599e42b7606152b327e202b1fd485
  | 8, 3 => 0x5c09abb45b642e405b104e755ac2e8765abc8ed05a66fc105a3189ca5a2b7c73597e24f65975dd8458afec95586cdc5d580d2cd35709eed657071c38565b723355e4d37255cccda355ca6f1f54be9f485497707f5443a88852f4ce4052c7434052b0a2c652985d3150a5f51e4fd860234f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984e1079c34d1f0d0a4c3c81fb4c197ce34b7de2204b68370a4b1f15314a74d1e74a3e124249f66d314999d4f84982a83a493fdda948c49ed047aa8650479eb2bf473ca4804732c7a14729fcca4719203d467d24f346710d20460f73274553225e454ab35b451c491b44bce07c44a353f1428905764210a9cf41dca50e
  | 8, 4 => 0x7579939174b982d1748f851c7433b9e7741943f573f5bfea739aba4d737e432a73266237727795d171a4fca7717a9ce57173979170e4ef6a709f29e06ffad12e6fd1ee616ef191506ed8514c6e4fad386e114a366ddf9bf86dc9ac696d7021b16ccba2d86c9dac1a6c3fb0cc6ab6de616aae5cd36aad1ab569be7ce6699e7810699823836990f250698745fb68aea17d67c38335670c27f966a00faf66963696668492776673a3f365a3f96a650d0185648b31c7640b0b2163edca6b63bac07e63794d07632cf898631ccf3e61c4ca0961aab76f611f4c9560de9ed75fe8db155fbbd8765f69d42d5f42f66a5f3a5e8d5f0070025e10b92b5df314645c4f4d0e
  | 8, 5 => 0x92eddded92e0a5cc925f47ca924c0e4491b256139132947790ead7e590bdf75290651c6d9016997d8feb0da38fe15a178fa980f28f7e85b78e6174548e587a328d7d2b808cb73cde8c564a1f8bc764138abc432d891d8b738817f35d878f7c00874dc0b6873a781286ca8c4986b11976863e8dca863e57cd85e9baae84e6542c848e7339847d64f5843582ac83c2e0a68379858d80f2af9380bf2f298059a2527f07cb617e439ce07e0554697df89e587dbe67387d7af2fe7cacc4a47be06ce07b6994847b4f81ea7b34b1e67b0410d47af03b327a4a86af7954322b789c2ad6781bbe88769239d87635e819763302ef760a403575f7a9a875ae762f75a33844
  | 8, 6 => 0xb2f317fab1c03c6db1b260fdb1513a2ab0dd3f83afe6373aafb0ccd5af9765d9af8218c1af0d535aaedf1bd4ad2b887face34454ac0707d9ac040c56ac03c689ab8dad2da9dcb0daa9a9d96ea850758ba8249728a7df1424a7d6ccb2a7b45779a7a3524ca6478cf2a4c3c76aa3ba6c7ca390573ea2dc573ea2685d91a1f93924a1e83e69a1c2e01da1a60f25a1227608a11191f4a01ea369a011c4b79ff6a0259fdffdca9f859b959f7083209ea809f79e3da5289d88b8ae9d4346a79b6022589af4a6149a24df759a1ae87b9980045f98d62905976d57a6971b78fa971576b3971203ed96c7da3296770322966ebbb094448b3a93ef512a93bd7363936e1112
  | 8, 7 => 0xda3e4308d980a4dad8590084d83ae811d7575791d6d9413cd64c5e49d5cf0731d5a17579d5888b67d57b2f68d3d5ff7bd3803890d303e22ad29025d1d22da76ad134612bd1273473cf539ec1cee30d64cd087d4bccda3843cc9d3fa7cbf8a2e1cb0bf4d2c8b07e24c8056c20c702c5f5c6ac745fc5781e1dc5734682c4e0fe61c4c3a943c3cac511c35c2706c31a71ffc24a4dcbc1a239bcc01f313fc004294ebfff2835bec0e8aabeaa9bedbe4546ffbe33af47be137c31bdeb8dbfbd248dbdbbd8456eba926bc4ba7e2584ba66179eba6412eaba5dd02cb9dbbcf5b9c254c7b9c09a2ab8abfda2b87c35b6b7f3667ab7df36a2b4c98cf1b398956eb3031e61
  | 8, 8 => 0xfe1aa226fdcbb131fdadf9bdfd6e4288fcfd74c7fcfd077afc481500fb443382fb21b90cfad91c3efa3b72c5f8d1239af841ef46f78b49f0f6d49b21f5fca222f5d80e2cf4a87c20f4062968f3b5d1abf3481209f1551f9cf11ca230f0c94cbff08bbb4af026b321f023cf4bee7f9804ec063186eb9a0147ea804462ea52f08fe9dc2280e9c11186e98519f3e955a311e811dca0e7b46f4be5b9d19ce4a5043de49af9b4e3406b1ee2466b42e1daa23be145aa89df853e77df613bbddebbbe49dbcd6ce4
  | 9, 0 => 0xfbb07c3fddcd7784cd087d4bcbc2a3a1c03d8b37be137c31b777c4cfb398956eb2f317faac905a35aa83b7faa11191f49222e770904481bd8fa980f285e9baae6aae5cd36aa6156163e0daa35c4f4d0e586cdc5d52b0a2c64d8b8bdc47b59cdb475dbbe84328eb013f2081f13dd5d1c136c21e2330be63352efa42272a92cbe419d9378513753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccccccccccccccccccaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffaaff00cc88cc00cc88cc00cc88cc00eeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaafffafff0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccc88cc00cc88cc00cc88cc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xfffffffff0a0f000f0a0f000f0a0f000ffffffffffaaff00ffaaff00ffaaff00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fafafafa000000000000000000000000ffaaff00ffaaff00ffaaff00ffaaff00eeeeeeeeccccccccccccccccccccccccf0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0fffafff0ffaaff00ffaaff00ffaaff00
  | 0, 2 => 0xfff0fff0ff00ff00ff00ff00ff00ff00aaaa0000aaaa0000aaaa0000aaaa0000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000eeaaeea0eeaaeea0eeaaeea0eeaaeea0ffffffff000000000000000000000000aaaaaaaa000000000000000000000000fffafff0fffafff0fffafff0fffafff0
  | 0, 3 => 0xffeeffcc000000000000000000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffff888888888888888888888888ff00ff00ff00ff00ff00ff00ff00ff00fafaf0f0aaaa0000aaaa0000aaaa0000cccccccc000000000000000000000000ffffffffccccccccccccccccccccccccffaaff00000000000000000000000000
  | 0, 4 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fffffafa000000000000000000000000ffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfceaeac0c0eaeac0c0eaeac0c0eaeac0c0ffffffffaaaaaaaaaaaaaaaaaaaaaaaacc88cc00cc88cc00cc88cc00cc88cc00
  | 0, 5 => 0xffff0000ffff0000ffff0000ffff0000aaaaaaaa555555555555555555555555eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0aaaaaaaa00000000aaaaaaaa00000000ffffffffffffffff0000000000000000ffff0000aaaa0000aaaa0000aaaa0000ffffffff00000000cc88cc0000000000
  | 0, 6 => 0xffffffffffffffffffffffff55555555555555555555555555555555ffaaffa0ffaaffa0ffaaff00ffaaff00cccccccccccccc00cccccc00cccccc00ffffff00000000000000000000000000ffffffff00000000ffffffff00000000ffaaff00ffaaff00cc88cc00cc88cc00cccccccccccccccc0000000000000000
  | 0, 7 => 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffffffa0a0a0a0a0a0a0a0a0a0a0a0fafa0000fafa0000fafa0000fafa0000ffffff00ffffff00ffffff00ffffff00333333333333333333333333333333330f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcccccccccccccccccc88cc00cc88cc00ffaaffa0ffaaffa0ffaaffa0ffaaffa0
  | 0, 8 => 0xfafafafaf0f0f0f0f0f0f0f0f0f0f0f0ccccccc0ccccccc0ccccccc0ccccccc0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffeeffccffeeffcc0000000000000000005500ff005500ff005500ff005500fff0f0f0f000000000f0f0f0f000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffa0a0a0a00000000000000000
  | 0, 9 => 0xcc88cc88cc88cc88cc88cc88cc88cc88aaaaaa00aaaaaa00aaaaaa00aaaaaa0000550055005500550055005500550055a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffffff888888880000000000000000ffaaff0000000000ffaaff0000000000cccccccccc88cc00cccccccccc88cc00ffaaff00eeaacc00ffaaff00eeaacc00
  | 0, 10 => 0x88888888888888888888888888888888ececececececececececececececececfafafafafafafafafafafafafafafafacccccc00cccccc00cccccc00cccccc00ffffffcc000000000000000000000000555555ff555555ff555555ff555555ffff0aff00ff0aff00ff0aff00ff0aff00fffffff0000000000000000000000000
  | 0, 11 => 0xfafafafa00000000fafafafa00000000ffaaffa0ffaaff00ffaaff00ffaaff00cccccccc333333333333333333333333ffaaff00eeaacc00eeaacc00eeaacc00ffeeffccffeeffccffeeffccffeeffccffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa05555555f5555555f5555555f5555555fffffffff00000000f0a0f00000000000
  | 0, 12 => 0xffffffffcc88cc00cc88cc00cc88cc00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0000f000f00ff00ff00ff00ff00ff00ffc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffbbff00ffbbff00ffbbff00ffbbff00f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0feeeeeeee000000000000000000000000ffaaff80ffaaff80ffaaff80ffaaff80
  | 0, 13 => 0xfcf8fcf0fcf8fcf0fcf8fcf0fcf8fcf0ee00ee00ee00ee00ee00ee00ee00ee00fffafff0000000000000000000000000f0a0f000f0a0f000f0a0f000f0a0f000ffff0000cccc0000cccc0000cccc0000ff00ff00cc00cc00cc00cc00cc00cc00aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fffff0f0aaaaa0a0aaaaa0a0aaaaa0a0
  | 0, 14 => 0xfffaff00ffaaff00ffaaff00ffaaff00ffffff00cccccc00cccccc00cccccc00c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3aaaaaaaa888888888888888888888888fff0fff0fff0fff0fff0fff0fff0fff0fffffffff0a0f0a0f0a0f0a0f0a0f0a0fff0fff0ffa0ffa0ffa0ffa0ffa0ffa0ccc8ccc0ccc8ccc0ccc8ccc0ccc8ccc0
  | 0, 15 => 0xeeeeee00eeeeee00eeeeee00eeeeee00aaaaaaaaaaaaa0a0aaaaa0a0aaaaa0a0fffff0f00000000000000000000000009999999999999999999999999999999966666666666666666666666666666666000000000f0f0f0f0f0f0f0f0f0f0f0feeaaee00eeaaee00eeaaee00eeaaee00fffffff0ffffff00ffffff00ffffff00
  | 1, 0 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000fafafafafafafafa00000000000000000f0f0f000f0f0f000f0f0f000f0f0f00fffff0f0ffff0000fffff0f0ffff000000ff00ff00ff00ff00ff00ff00ff00ff0000ffff0000ffff0000ffff0000fffffafafaf0fafafaf0fafafaf0fafafaf00055005f0055005f0055005f0055005f
  | 1, 1 => 0xffff5555ffff5555ffff5555ffff5555ffffff00ffccff00ffccff00ffccff00eeeeeeee00000000eeeeeeee00000000eeee0000eeee0000eeee0000eeee00000f0f00000f0f00000f0f00000f0f000000ff00ff00ff00ff00cc00cc00cc00ccffffffff00000000a0a0a0a000000000fffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 2 => 0xff00ff00ff00cc00ff00ff00ff00cc00ff00ff00ff00ff00cc00cc00cc00cc00fffff0f0fffff000fffff000fffff000fffff0f0ccccc0c0ccccc0c0ccccc0c00000000000000000ffffffff00000000ff30ff30ff30ff30ff30ff30ff30ff30fffff0f0ffffa0a0fffff0f0ffffa0a0eeee0000cccc0000cccc0000cccc0000
  | 1, 3 => 0xee00ee00ee00ee00ee00ee00ee00eefffffffff0a0f000fffffffff0a0f000ff0fff00ff0fff00ff0fff00ff0fff00f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffff0000ffff5555ffff0000ffff5555bbbb0000bbbb0000bbbb0000bbbb0000ffffffffffffffffaaaaaaaaaaaaaaaa
  | 1, 4 => 0xffff5050ffff5050ffff5050ffff5050fffffffff0f0f0f000000000000000000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fcccccccccccccccccccccc00cccccc00ffff0000aaaa0000ffff0000aaaa0000ffffff00cccccc00ffffff00cccccc00ffeeff00ffeeff00ffeeff00ffeeff00ffffffffffffffffff00ff00ff00ff00
  | 1, 5 => 0xfffff0f0aaaaa0a0fffff0f0aaaaa0a0ffff0000ffff0000fafa0000fafa0000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a005050f0f05050f0f05050f0f05050f0ff0f0f0f0f000f000f000f000f000f000aaaaaaaaaaaaaaaa0000000000000000ffffffff000000008888888800000000ffffffff303030300000000000000000
  | 1, 6 => 0xffffffffffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000ffff0000ffff0000cccc0000cccc0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0affffff00ffaaff00ffaaff00ffaaff000000000000000000ffffffffffffffffffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffffff00000000f0f0f0f000000000
  | 1, 7 => 0xffaa0000ffaa0000ffaa0000ffaa0000ffffff0000000000ffffff0000000000cccccccccccccc00cccccccccccccc00ffffccccffffccccffffccccffffccccf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ff00ff00ff33ff33ff00ff00ff33ff33aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ffff0000ffff5555ffff5555ffff5555
  | 1, 8 => 0xf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0fffff0f0fffff0f0fcfcf0f0fcfcf0f0ffffffff00000000aaaaaaaa0000000000003f3f00003f3f00003f3f00003f3fffff000088880000ffff000088880000fffffff0fffffff0ffffff00ffffff00
  | 1, 9 => 0xffffffffffffffffffaaff00ffaaff00ffaaff00ffaaff000000000000000000fffffffff0f0f0f0fffffffff0f0f0f000000000777777777777777777777777ffff0000eeee0000eeee0000eeee0000fffffff0fffffff0fffffff0fffffff000000f0f00000f0f00000f0f00000f0fffaaffaaffaaffaaff00ff00ff00ff00
  | 1, 10 => 0xf0000000f0000000f0000000f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affffaaaaffffaaaaffffaaaaffffaaaaffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffcc00000000ffffffcc00000000fffff5f5fffff5f5fffff5f5fffff5f5f0f0f000f0f0f000f0f0f000f0f0f000ffffffffffffffffa0a0a0a0a0a0a0a0
  | 1, 11 => 0xffff0000ffff0000fffff0f0fffff0f0ffffffffcc88cc00ffffffffcc88cc00000000ff000000ff000000ff000000ffffff0000fffff0f0fffff0f0fffff0f013131313131313131313131313131313ee00ee00cc00cc00cc00cc00cc00cc00ffffffffcccccccc0000000000000000ffffffff00000000cccccccc00000000
  | 1, 12 => 0xfafa0000fafa0000aaaa0000aaaa0000cccccccc00000000cccccccc00000000fffff0f0fffff0f0ffffc0c0ffffc0c0dddddddddddddddddddddddddddddddd44444444444444444444444444444444ffffffffa8a8a8a8a8a8a8a8a8a8a8a8ffff0000ffff3333ffff3333ffff3333ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8
  | 1, 13 => 0xffffffffffffffffccccccccccccccccfefef0f0fefef0f0fefef0f0fefef0f0fffffcfcfffffcfcfffffcfcfffffcfcccccc0c0ccccc0c0ccccc0c0ccccc0c00000ffff0000aaaa0000aaaa0000aaaaee00ee00cc00cc00ee00ee00cc00cc00ff00ff00fc00fc00fc00fc00fc00fc00fffffff000000000fffffff000000000
  | 1, 14 => 0xffffffff0c0c0c0c0c0c0c0c0c0c0c0cffffff55ffffff55ffffff55ffffff55bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222f3f3f3f3000000000000000000000000ffff0000ffff0000aaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0fffff0f0fffff0f00000000000000000
  | 1, 15 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffff0000cccc0000ffff0000cccc0000e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0ffff0505ffff0505ffff0505ffff0505ffff5555ffff0000ffff5555ffff0000ffff3030ffff3030ffff3030ffff3030fffff0f0fffff0f0fafaf0f0fafaf0f0ff33ff33ff33ff33ff33ff33ff33ff33
  | 2, 0 => 0xffffffff33333333333333333333333333333333000000000000000000000000ffff0000fcfc0000fcfc0000fcfc0000005f005f005f005f005f005f005f005ffafaf0f0fafaf0f0aaaa0000aaaa000011111111333333333333333333333333ffffe0e0ffffe0e0ffffe0e0ffffe0e0f0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5
  | 2, 1 => 0xf0f00000f0f0000ffff0000ffffffff0000ffff0000cccc0000cccc00000000aaaa0000aaaa0000aaaa0000aaaaffffffa0ffffffa0ffffffa0ffffffa005050505050505050505050505050505b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3ff00ff00cc00cc00ff00ff00cc00cc00ffffffff00000000ff00ff0000000000
  | 2, 2 => 0xeeee0000eeee0000aaaa0000aaaa0000ffffffffff00ff00ff00ff00ff00ff00f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0fafa0000aaaa0000aaaa0000aaaa0000ffffffffffaaff000000000000000000ffff0000ffaa0000ffaa0000ffaa0000ffffffccffffffccffffffccffffffccffffff00aaaaaa00ffffff00aaaaaa00
  | 2, 3 => 0xffff0000cccc0000cccc0000ccccf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030aaaaaaaa55555555aaaaaaaa555555551f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1fffffffff11111111111111111111111111111111111111111111111111111111fe00fe00fe00fe00fe00fe00fe00fe00
  | 2, 4 => 0xffff0000fafa0000fafa0000fafa0000fffff0f0ffff0000ffff0000ffff0000fffff0f0ccccc0c0fffff0f0ccccc0c003030303030303030303030303030303ffff4444ffff4444ffff4444ffff444400005f5f00005f5f00005f5f00005f5f00ff00ff00cc00cc00cc00cc00cc00cc0000ffaa0000ffaa0000ffaa0000ffaa
  | 2, 5 => 0xffaaffaaff00ff00ff00ff00ff00ff0000000f0f0000ffff0000ffff0000ffffcccccccccc88cc88cc88cc88cc88cc88aaaaa0a0aaaaa0a0aaaa0000aaaa0000fffff0f0fffff000fffff0f0fffff000fffafff000000000fffafff000000000f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1ffff0000ffaa0000ffff0000ffaa0000
  | 2, 6 => 0xffff0000ffff0000fcfc0000fcfc0000ffff1111ffff1111ffff1111ffff1111fffffafafffffafafffffafafffffafaffff0000ffff0000ffff0000aaaa0000ffffffffffaaff00ffffffffffaaff00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0000000aa000000aa000000aa000000aaf0f0f0fff0f0f0fff0f0f0fff0f0f0ff
  | 2, 7 => 0xff00ff00fc00fc00ff00ff00fc00fc00e0e0e0e0a0a0a0a0a0a0a0a0a0a0a0a0ffff0000ffff00008888000088880000ffee0000ffee0000ffee0000ffee0000ffccffccffccffccffccffccffccffccaaaa8080aaaa8080aaaa8080aaaa8080cccccccccccccccccc88cc88cc88cc880000fafa0000fafa0000fafa0000fafa
  | 2, 8 => 0xcccccccccc00cc00cc00cc00cc00cc0000000000eeeeeeeeeeeeeeeeeeeeeeeeff00ff00ff00cc00ff00cc00ff00cc000000ffff0000ffff0000aaaa0000aaaaffff0000ffff0000ffff0000cccc0000fffff0f0fffff0f0ffff0000ffff0000fffff0f0fafaf0f0fafaf0f0fafaf0f0ff00ff00ff33ff33ff33ff33ff33ff33
  | 2, 9 => 0xffffffaaffffffaaffffffaaffffffaaeeeeeeeeececececececececececececcccccccc888888888888888888888888f0f0fafaf0f0fafaf0f0fafaf0f0fafaff00ff00ff00ff00ee00ee00ee00ee00ffff0055ffff0055ffff0055ffff0055ff00ffaaff00ffaaff00ffaaff00ffaaf0f0f0f0f0a0f0a0f0a0f0a0f0a0f0a0
  | 2, 10 => 0xffff0000888800008888000088880000ff11ff11ff11ff11ff11ff11ff11ff11ffff0000eeee0000ffff0000eeee0000fffff0c0fffff0c0fffff0c0fffff0c0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffff55555555555555555555555555555555000000000000000000000000f0f0f0f0f0f00000f0f00000f0f00000
  | 2, 11 => 0x55555f5f55555f5f55555f5f55555f5ff0f0f0f0f0f0a0a0f0f0a0a0f0f0a0a0fffffafafffffafa0000000000000000ffffffff000000000c0c0c0c00000000eeee0000cccc0000eeee0000cccc0000ffaaffa0ffaaff00ffaaffa0ffaaff00ffffff00ffffff00cccccc00cccccc0000000000fafafafafafafafafafafafa
  | 2, 12 => 0xffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0ffff0000ffff3333ffff0000ffff3333ff00ee00ff00ee00ff00ee00ff00ee00ffffccc0ffffccc0ffffccc0ffffccc0aaaaaaaa88888888aaaaaaaa88888888fffff0a0fffff0a0fffff0a0fffff0a0000f0000000f0000000f0000000f0000ffffffff808080808080808080808080
  | 2, 13 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cccccccccccccccc3333333333333333f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffffffff303030303030303030303030fffaff00fffaff00fffaff00fffaff00eeee0000aaaa0000aaaa0000aaaa000000000a0a00000a0a00000a0a00000a0a77777777777777777777777777777777
  | 2, 14 => 0xaaaaaaaaa8a8a8a8a8a8a8a8a8a8a8a8fffa0000fffa0000fffa0000fffa0000fffff0f0ffffa0a0ffffa0a0ffffa0a0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0ffffffff050505050505050505050505ffffff00ffffff00ffaaff00ffaaff00ffffff00ffccff00ffffff00ffccff00ff80ff80ff80ff80ff80ff80ff80ff80
  | 2, 15 => 0xff00ff00ff00ff00ff00ff00cc00cc00ffffff00aaaaaa00aaaaaa00aaaaaa00ffff5555ffff0000ffff0000ffff0000000000005f5f5f5f5f5f5f5f5f5f5f5fffffffff88888888ffffffff88888888f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e000000000555555555555555555555555ffffffffcc88cc88cc88cc88cc88cc88
  | 3, 0 => 0xffffffc0ffffffc0ffffffc0ffffffc0ffffffffffffff00ffffff00ffffff0000000000333333333333333333333333ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc00000eeee0000eeee0000eeee0000eeee0a0a00000a0a00000a0a00000a0a0000fafafa00fafafa00fafafa00fafafa00fffaf0f0fffaf0f0fffaf0f0fffaf0f0
  | 3, 1 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8bbbbbbbb333333333333333333333333aaaaa0a0aaaa0000aaaa0000aaaa0000eeeee0e0eeeee0e0eeeee0e0eeeee0e0ff00ff0fff00ff0fff00ff0fff00ff0fffffffffffffffffffffffff00000000eaea0000eaea0000eaea0000eaea0000fffff0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 3, 2 => 0xffff0000ffcc0000ffcc0000ffcc0000fffff0f0ffffc0c0ffffc0c0ffffc0c0ff00ff00ee00ee00ee00ee00ee00ee000f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5f0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eff88ff88ff88ff88ff88ff88ff88ff88ffff8080ffff8080ffff8080ffff8080fefe0000fefe0000fefe0000fefe0000
  | 3, 3 => 0xfffffffffffffffff0f0f0f0f0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffaaa0ffffaaa0ffffaaa0ffffaaa0fffffffffffff0f0fffff0f0fffff0f0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffff0000ffff0000ffcc0000ffcc0000
  | 3, 4 => 0xffffffffaaaaaaaa00000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffffffffffffffffff00ffffff00ffffffff00000000ffffff0000000000ffffffffffff0000ffff0000ffff0000fffffffffcfcfcfcfffffffffcfcfcfcffffffffccccccccffffffffccccccccffff0000ffff0000ffff5555ffff5555
  | 3, 5 => 0xffaaffaaff00ff00ffaaffaaff00ff0000000000ffffffff0000000000000000ffffffff00000000ffffffffffffffff0000ffff0000cccc0000ffff0000ccccffffffffff00ff00ffffffffff00ff00ffffaaaaffff0000ffff0000ffff0000eeeeeeeeeeeeeeee0000000000000000ffffffff00000000ffffffff0000ffff
  | 3, 6 => 0xffffffff00000000ffffffff55555555ffffffffffffffffffff0000ffff0000ffffffff33333333ffffffff33333333fffafffafffafffafffafffafffafffafffffff0fffffff00000000000000000cccccccc88888888cccccccc88888888ffffffffaaaaaaaaffffffffaaaaaaaafffffffffcfcfcfcfcfcfcfcfcfcfcfc
  | 3, 7 => 0x55555555000000005555555500000000f3f3f3f3f3f3f3f30000000000000000fffffffffffff0f0fffffffffffff0f00000000000000000fffffffff0f0f0f0aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffffffffffff3030303030303030ffffffffc0c0c0c0ffffffffc0c0c0c0eeeeeeeeeeeeeeeecccccccccccccccc
  | 3, 8 => 0xffffffffffffffffffffffffccccccccffffffff00000000ffff000000000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cccccccccccccccccc00cc00cc00cc0000000000ffffffff00000000ccccccccfffffffffffff0f00000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffffffffffffff8888888888888888
  | 3, 9 => 0xffffffff00000000ffffffffaaaaaaaaffccffccff00ff00ff00ff00ff00ff00ffffffff11111111ffffffff1111111100003333000033330000333300003333ffffffffff00ff000000000000000000fafafafaaaaaaaaafafafafaaaaaaaaaffffffff0c0c0c0cffffffff0c0c0c0c000000005f5f5f5f000000005f5f5f5f
  | 3, 10 => 0xfffcfffcfffcfffcfffcfffcfffcfffceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa00000000cccccccccccccccccccccccc00000000cccccccc00000000ccccccccf0f0f0f0f0f0f0f0f000f000f000f000ffffffffa8a8a8a8ffffffffa8a8a8a8f0f0f0f0f0f0f0f0f0f00000f0f00000aaaaaaaaaaaaaaaa8888888888888888
  | 3, 11 => 0xffffffff00000000ffff000000000000000000005555555555555555fafafafaf0f0f0f0fafafafaf0f0f0f000000000000000000000ffff0000ffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffffffeeeeeeeeffffffffeeeeeeee00000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffff00000000000000000000
  | 3, 12 => 0xffccffccff00ff00ffccffccff00ff00fffffafa00000000fffffafa00000000ffffffff555555550000000000000000ffffffffffffffff0c0c0c0c0c0c0c0cccccccccc0c0c0c0ccccccccc0c0c0c0ffffffffffffffff555555555555555555555555555555550000000000000000000000000f0f0f0f000000000f0f0f0f
  | 3, 13 => 0xf0f0f0f000000000000000000000000ffffffffffffff00ffffffffffffff00ffffffffffff0000ffffffffffff0000ffff3333ffff3333ffff3333ffff3333ffffffff00000000ffffffffccccccccffffffffffffffff00000000aaaaaaaa000f000f000f000f000f000f000f000ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 3, 14 => 0xffffffffffffffffcc88cc88cc88cc88ffffffffffffaaaaffffaaaaffffaaaa00000000000000003333333333333333000000000000ffff0000ffff0000ffff00000000ffffffff00000000aaaaaaaa00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
  | 3, 15 => 0xfff0fff0fff0fff0ff00ff00ff00ff000000000000000000aaaaaaaaaaaaaaaaf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0cccccccccccccccccccc0000cccc000000000000000000007777777777777777ffffffccffffffcc0000000000000000ffffffffffccffccffccffccffccffccffeeffeeffeeffeeffeeffeeffeeffee
  | 4, 0 => 0xffffffffffaaffaaffaaffaaffaaffaaffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffccccffffccccffff0000ffff0000fffffffffffffffffafafafafafafafafffff0f000000000fffff0f000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0
  | 4, 1 => 0xff00ff00ff00ff00ff33ff33ff33ff33ffffffffffffccccffffccccffffccccfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0033333333000000003333333300000000ffffffffffffffff0505050505050505fefefefefefefefefefefefefefefefeffffffffffffffff0000000000ff00ff
  | 4, 2 => 0xcccccccccc00cc00cccccccccc00cc00ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffc0c0c0c0c0c0c0c0c0c0c0c0ffffff00ffffff00000000000000000000ff00ff00cc00cc00ff00ff00cc00ccf0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0
  | 4, 3 => 0xffffffff00000000ff00ff00ff55ff55ff55ff55ff55ff55ff55ff5500330033003300330033003300330033ffffffff3333333300000000000000000f0f0f0f0f0f0f0f0000000000000000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffffffff000000000f0f0f0fffffffffffffffff0000000033333333
  | 4, 4 => 0xaa88aa88aa88aa88aa88aa88aa88aa88ccccccccc0c0c0c0c0c0c0c0c0c0c0c0fffffff0ffffff00fffffff0ffffff00aaaaaaaaaaaa0000aaaa0000aaaa0000ffffffffffffffffffaaffaaffaaffaaaaaaaaaaaa00aa00aa00aa00aa00aa00cccc8888cccc8888cccc8888cccc888800000000fafafafa00000000fafafafa
  | 4, 5 => 0x808080808080808080808080808080800000000000ff00ff0000000000ff00ff00005555000055550000555500005555ffffaaaaffff0000ffffaaaaffff0000aaaa8888aaaa8888aaaa8888aaaa8888ffffffffffffffffffffffffaaaaaaaafcfcfcfcccccccccccccccccccccccccfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0
  | 4, 6 => 0xeeeeeeee00000000eeeeeeeeffffffffeeeeeeeeeeeeeeeeeeeeeeeefafafafaaaaaaaaaaaaaaaaaaaaaaaaafffffffffff0fff0fff0fff0fff0fff0ffff8888ffff8888ffff8888ffff8888ffffccccffff0000ffff0000ffff0000cccccccccccc0000cccc0000cccc0000ffffffffffffffff00000000f0f0f0f0
  | 4, 7 => 0xffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffff3333333333333333fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f00000000000ff00ff00ff00ff00ff00ff0000000000000000f0f0f0f0f0f0f0f0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefffffffffafafafafafafafafafafafa
  | 4, 8 => 0xcccccccccccccccc8888888888888888fffffffffffffffffffff0f0fffff0f0eeeeeeeecccccccceeeeeeeeccccccccfffffffffffffffffcfcfcfcfcfcfcfc0000000000000000ccccccccccccccccaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaa00aa00aa00aa0000000000aaaaaaaa00000000aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2c0a024c0801c0630140400cc02004003
  | 4, 0, 0 => 0x700a05809402c05028214014200001f402c050781d40700706c064014040001a402c050640340140100018405c070580640201501c00402c070181440141301c12402c070241140400f01c0040380201c00402c070340c4
  | 5, 0, 0 => 0xe00501c0004943702c0501c3650d40501c0004941c014340003350c8050c4000c142f0700501c2e5070050781607540b0142d01c125014070100004940b0b0070ac2a5070070a40904540b014070a00050700501c2709940b014190001a50940501c2404941c08c22000125
  | 5, 0, 1 => 0xdc0501c0010d41c0140a0841650c8050800011140501c3610c12502c0501c000754320141301c2a502c4201c410a940b014070004050703f01c000f943702c050003b502c0501c0003141c0f4070340c50f0170540700140b014360ec125070070903a04940b01439000125
  | 5, 0, 2 => 0xe00501c3604941c014460005050f0050784f04940501c4e134125070070580d03142f070071301250bc1c0280002540b014070004b512805124000a94050003b10c1251200501c0004941c11c0709c125070051182404940b0140711412502c070003a04940501c31000125
  | 5, 0, 3 => 0x1680501c2404941c0140716412502c051600700140b0141e15c1250e0050003b04940b014070901250703f1580004940b15407034125070051500014d4370e00501c00502c0501c060494250140714812502c0503c0700140b014010001250700501c2414145101407000125
  | 5, 0, 4 => 0x2c000ec3a04942f070070006250700501c271854370940501c4e51800501c0004940b17c070342a50dc0b01c000e945e014070001250bc1c0140017542f05c1501c3650145c01c0004940b0080700012502c070d83a04940b0540700014516c050800004941c01407090125
  | 5, 0, 5 => 0x5c1501c0005941c0140a09c12502c0501c6700141c01c1602411501c000e84304940b014070003e502c6601c0004940b014070001f50bc1501c0019540b08c6400012502c2c01c0004940b014070841150bc17054000ed40e01407000185094051383b04946301407000125
  | 5, 0, 6 => 0x701501c0006d41c014240ec1250e0070003a04940b1bc070001250e005078070494051b80709c1251680501c4e0494370700501c24502c070000904940b014070006d502c0501c0304941c01c160181450406c01c000494051ac6a0001a502c0501c6904941c014071a0115
  | 5, 0, 7 => 0xbc1701c001e94051e40700012518c050003b04941c0140709c0c50dc0b0140700147805c1501c0051dc0501c0004940b0140700061502c051580004940b014070d8125070051d80006942f070750001250bc1c01c091d142f1cc7201c0050bc7101c000f940b01470000125
  | 5, 0, 8 => 0x700506403059417054070008250bc7105407001438014070901250703f01c0604940b0140a0001250708101c0d04940501c00200125094071383a04940801407000125094051fc0704940b014000ec1250bc1701c0001941c014071f87d50bc1c0147c04942f070051ec125
  | 5, 0, 9 => 0x501c0010c125
  | 6, 0, 0 => 0xbc1c000090ec1260dc8f0700501c0062381c014070001260bc1c01c00024116070052340709c2a60148c1b807000126014071ac6a0001260dc1c01c000e88b60bc0501c002281260700501c002248262201c21c070001260c81c01c16034866070070003a2141260703d014070d81262100501c0020c1260f01c014360ec126
  | 6, 0, 1 => 0x2c070003a0a81260dc3c070050003b60700501c940001260f01c014070000c60c89302c0501c0060bc38014070001260bc070000920c1260700501c0009c12602c0501c000ec1260bc92014070001260f00501c001341262441c0140700012602c0501c210001260bc1c0141e0745762441c0b0070001260700501c90000126
  | 6, 0, 2 => 0xbc1c01c9b0d812623c1c014000ec1262681c014070001260700501c990001260bc6e1980700012602c0501c980001260705501c0d208126070000ec3a22c1260bc97014070001260bc0501c960001262541c014070001260bc1c014070840660940501c4e0a81260dc1c0f40501c0060703f014070d81260f01c01407000406
  | 6, 0, 3 => 0xc80501c3610c2a60bc1c078570e81260bc1c01c001e814601c000e88b20c1260bc1c014070d861602ca0014070001260700501c030581260bc0501c0027c1262780b014070002a622038014070001260f025014071381262741c014070001260703f05407000126220051b8070001260c81c01c161149c60bc1c014560d8126
  | 6, 0, 4 => 0xc80b01407000a660703d014000ec1260bc1c01c002941260bc1c01c000181460dc1c0fc0501c0060dc2f0700501c3662200501c960001260f01c014a400012628c1c014070d81262881c014070001262841c014070001260700501c001a01260bc17014000ec12623c0501c0020c12607007000160241260f01c014070001d6
  | 6, 0, 5 => 0xf40501c0020c12602c0501c000481a60bc0501c001941262bc1c014070ac2a6070ae014070001260bc1c014072b41260700501c002b01260dc2f070051580060dc2f070070009b60bc732ac070001260c80b01407260aa607005078572081260c80b014070004460bc1c014072a43660bc1c014000eca8629c1c01407000126
  | 6, 0, 6 => 0xbc1c0141e15c4b62e01c014070001260dca30700501c0060c80b01c000e82a6070071ac000e81260bc1c014070847460dc880700501c3660c80501c310002a602c0501c002dcb660700501c002d41260bc1c054ab01c0060bc1c01c002d01262cc1c014070001262c83202c0501c3662c41c014070d81260bc1c2c0070009b6
  | 6, 0, 7 => 0xfc0501c0020c1260700501c242d82a62f81c014bd0002a60c81c014460902a60bc1c0009b0ec1262f01c014540001260bc25014071a412607081014070001260bc1c2ec070001260bcba014070001262201c014072b41260c80b014071142a605c0501c000581260703f014000ec1260bc1c014072e41260bc1c014360ec126
  | 6, 0, 8 => 0xbc1c0140a0d8126000380140700012528c1c014000ec1260700501c003081263041c014070001260bc051580020c1260bc070009b20c1263001c01407000126070070d83a2081262201c014360ec1262fc1c01c000e81260c8050003b10c2a60c848014070002a60bc1c014000ec6160dcb10700501c0060701501c00208146
  | 6, 0, 9 => 0x28c0501c0020c1260bc1c014002a43b60f0c8014070001260f01c014070004b60bc1c31c070001261e01c014070001262200501c6a0001260bc1c318070001262200501c3620c126070070004e0e81260bc0501c0020c616070051fc070001260bc1c31407000126070c40140700012602c0501c0030c2a60dc2f070050003b6
  | 6, 0, 10 => 0x70070001626c1260c80b01407000d060dc1c01c000e88260dc88070050003b62201c014070000c60c8cf01407000ce63340b014070001260c82f070071302a60bc0501c002a48362c83202c050003b62c41c014000ec1260bc25014071381260bc1c01407000cc60700532c070001263281c014070d8126070070003a324126
  | 6, 0, 11 => 0xbc1c01cd80009b60700501c0035c1260700501c000586160bc1c01c003581263541c014071381262c40501c0020c1263501c014070d81260bc1c014a400012634c1c014540002a61cc1c014070901260c83c0141e13c2a60c80501c4e1342a63481c014070d81263281c3440700012607005158000581260bc1c014070001d6
  | 6, 0, 12 => 0x2c0501c002d81260dcca0700501c0060bc1c014e438c1260f025014070d81260bc1c01407000e263841c014070001260bc1c014e000012637c1c014070001263780b014070002a60940501c003741263701c014070001260700501c760001260dc88014070008360bc1c0140036c1260bc05028da0001260c80b01407000d96
  | 6, 0, 13 => 0x700501c410581260700501c000901260c838014070d82a60bc1c01c210e81160c81c01c1626caa602c0501c64000126070000ec3a2081260bce9014070001263a01c014460002a60700501c00058a960700501c0039c12602c0501ce60001260708c01c000e81262201c014070001d63941c014070001260bc1c014190d81a6
  | 6, 0, 14 => 0xc825014071482a62c832014070004363a01c014070902a60c80b014ef0003060700501c21208116070ee014070001260bc050280020c1263281c014000ec1263b41c014ec0001260f01c014070005360dc3c0940501c00601c000e883208126220050003b20c1260700501c003ac1260bc053a8070001260dcd40700501c006
  | 6, 0, 15 => 0xbc1c01c000e8f7628c1c0b0070ac2a60c80b154070342a63501c014000ec1260dc8f0700501c3663d81c014070001260f01c014460001260bc1c014f53d01260bc1c014000ecf3602c0501c002d82a607007000f226c1260c81c014073c4f0607023190002081260700501c002081261680501c002081260702c01c00208126
  | 6, 1, 0 => 0x3f01c014070001263ec1c014070d81260700501c000f88260c80b014070902a63500501c0020c1260700501c270d81263e81c014070001260bc051b8070d812607005028000581260f025014000ec126070f9014070001260706601c002081260700501c240a81260f01c154070341260f0f8014070001260c81c0fc560002a6
  | 6, 1, 1 => 0xbc1c400070001260c80b0141e15c2a62201c014070004b60bc051b80700061623c1c014360ec1260bc1c3fc070002a60bc050640020c1a60c838014000ec2a60700501c0006c1260bc0501c960d8126070550140709c1263f81c01c000e812600025014071381250bc1c01c003f41260000b01c000e81250f01c01407090126
  | 6, 1, 2 => 0xbc0501c00410126070230fc070001260bc1c0147201c00623c0501c3620c12602c0501c00048aa60dc1c014070002760dc2f0146e01c0060c80b01407000b760002f05c1501c0051cc0b014070001260700501c210a41160f01c0141e15c1260700501c0040c1260bc1c014004081262201c014070002664041c01407000126
  | 6, 1, 3 => 0xc81c014071642a607005064000581a629c1c014070d8126070070003a4341264301c014070001264305a014070001260dc2f014072580060700501c3622c12602c05234070002a60bc1c01c0d42c1264041c198070001260bc1c0150a0001263f9090140700012602d08014070002a60bc1c0140041d0660710501407000126
  | 6, 1, 4 => 0x2c0501c200001260700501c0045c1260c85b014200002a60bd16070050280060bc1c454070001260700501c004501260700501c270481160c80b014070011364481c014070001264441c014540001264401c014070001260c81c014070902a60c85a014070902a60700501c0043c1260700501d0e00012602c0501c00048ce6
  | 6, 1, 5 => 0xf01c014070005060dc1c014070008b60703d014070000c616c0b014070001260bc1c014574641260700501c002141260f01c01c360e81261e017014070001260bd18014070001260c80b01c360e82a6070070003a3741260bc1c0141900c00607005000270ec1260bc051b8000ec1260f01c054070001460bc92014000ec126
  | 6, 1, 6 => 0xc860014070002a60dc3c070070003a602c0501c000a812602c1c014070d81260bc1c478004741260bc1c014074702a60bc1c01c0046c1260bc0501c6a0d81260bc1c014070011a607005264000ec12607005028900001260bc1c014460001260703f01c000341260bc05258000ec126014070002720c12602c0506407000126
  | 6, 1, 7 => 0xbc734581501c00623c1c01c000e81260bc0501c004841260700501c004801260f00b014070001260700501c0047c126070050003b22c126070050788c15c1260bc1c014070d84060146e01c000581262c8320e00501c0060dc2f070050d83b60bc1c014070901260bc1c014070d80c607007000092081262201c01446000126
  | 6, 1, 8 => 0xdc0b0700501c0060bc1c014070743662201c014070901264981c014070d812602c053bc070001260705f0140709c2a64941c014070001260bc1c0141e15c12601407258000581260700501c2b09c1260bc1c19000490126014070008b20c12648c1c014070001260dc2f014071a80060dc2f014070d88360700501c00488126
  | 6, 1, 9 => 0x700501c004b81260bc1c0786615c1260bc1c0141e0001d60bc1c0152d0001260bc71014070001260700501c004b01264ac1c014070001260703d01c000e81264a80b014070002a632825014070001260bc1c4a4070001264a01c014070001260c8250144e0ec2a607127014070001260f01c0003b0e81260c80b0003b0e82a6
  | 6, 1, 10 => 0xf01c0b0070001260bc734c8070001260c80b08c640002a607007000290241260c80b0b0070002a60f01c014070841160700501c004c412607130014070001260bc051a8000ec1260bc050d83b20c1260380b0140700012602c0501c0013812605c0501c002081260f12f014070001260dc1c014070583662201c0141e15c126
  | 6, 1, 11 => 0x7005058360ec1260c80b198070002a607137014070001264d81c014070001260dcdc0700501c00602c0501c0010c1260bc1c014000ec4060703f01c000e81264d41c0140709c1260bc1c01c360e81260bc1c014000ec0c64d01c0140700012602c1c014000ec1260f01c08c640001264cc0b014070001260f05a01407000126
  | 6, 1, 12 => 0x28c1c01c000e8126014071a800058126014070583620c1260bc1c014000743b63340b108070002a62201c01c360e81264981c014000ec1260c8070003a10c2a60bc1c01c000e86160bc1c015390001260f01c014070003e60700501c004e01260bc0501c0020c4060f01c198070001260dc2f014000ec8360bc0501c0020c0c6
  | 6, 1, 13 => 0xe00501c0009c12607141014070001260bd40014070001264980501c0020c1260001c014070901250bd3f0140700012602c15014070001260bc1c01c004f812607005158002081260700501c002a53d60dc2f070070003a63d81c014070d81264f01c014070001262201c014070005064ec0b014070001260700501c004e8126
  | 6, 1, 14 => 0xdc88070070003a60700501c0010c1262c83202c070003a60bd45014070001260700501c005101260700501c0005840650c1c014070001260dc1c014000583b60700501c000580c65081c014070d812602c05108070001260700501c002086160bc1c01c002a43a60c80b014071a42a60700501c003241260bc0501c00074836
  | 6, 1, 15 => 0xbc1c014190014d60700501c290d81260714c014070001260700501c000581d60bc0552c070001260bc1c0003b0e81265281c014070001260bc050646a0001a65241c014070001260700501c002a48260bc1c520070001260bc1c0141951c0060dc0501c000588360c8101b0070002a62c8320940501c4e60bc1c0154601c006
  | 6, 2, 0 => 0x2201c11c07000126220070003a20c1265501c014070001260bc7101c000241260f0f8014000ec1260708c198070001260700501d0e0d81260bc1c028000e81260bc1c54c070001260bc5a014070001260bc1c01407549516014000583b20c1262201c540070001262201c0003b0e812653c1c014071381260bc1c0154e000126
  | 6, 2, 1 => 0xf0250141e01c1260bc1c5600501c00602c55014070001262201c0140700012607005028002081262201c0b0070001260700501c000755762201c014070841160bd56014070001263e81c014000ec1265081c014000ec1263281c01c000e81265541c014070001260dc1c01407000296070550f40703412602c0501c000d8126
  | 6, 2, 2 => 0xc8380141e01c2a62201c198070001260c8051b80709c2a60bc1c01c000e95c60c85a014071382a60dc0b014070001260400b014070001260bc1c01407000f760dc1c014074380060700556c070001260bc1c0140a0840060f01c01c0002412607005088070001260c95a014070002a60bc1c014070003e60c81c01559000306
  | 6, 2, 3 => 0xc805438960003060c83801c000e82a6014070002920c1260bc1c014070016060f01c014340001260c80b1bc070002a60700501c001481260bc1c064000e81a602c0501c360a81260700501c0057c1260000b014070001250bc1c08c660001260bc1c578070001260c81c0140709d5d607005000290ec1260f02501c000e8126
  | 6, 2, 4 => 0xbd65014070001265901c01407000126014074380020c1260bc1c0b00758c2a65881c014070001260bc73070070003e60f017014070001260940b0140700012648c1c014070d81260dc2f0705501c0d607005064002081a60700501c005841260c81c014240ec2a607005438000ec12623c1c01c360e812602c0501c00048116
  | 6, 2, 5 => 0xc80b014490002a60700501c005a81260bc1c0141e15c6160e01c01407000126070050780709c1262bc1c014070001260bc1c0141e1d01260700501c004341260700501c005a41260bc1c0141e5a012659c1c014070001260c80b014700002a62c80b01407000b660401c014070001265981c014070001260dc0b014070002a6
  | 6, 2, 6 => 0xbc1c01c210241160bc5501c0d20c1260c82f070050016e602c050003b0a81260bc1c054070d814607007000270e81260bc6e01c000e81260c80b014070d82a60700501c6b0d81262201c5b4070001260bc1c1540d0ec1260dc2f070050785762f01c014ec0001260bc1c014070016c60c82f070750002a65ac1c01407000126
  | 6, 2, 7 => 0x3541c0140709c1262fc1c014070d81263281c014460001265c41c014070001262741c01c000e81260f01c014070006160700501c1601812602c5f014070002a60146e01c002081260bd70014070001262201c5bc070001260f01c014560001260bc07258000e81260bc1c01c000340c60c80b014560002a60705f0f4070342a6
  | 6, 2, 8 => 0xc8051e4070002a60bc1c014340001260bc1c01c000f80960bc050785720c1265d41c014070001260700501c4e0d81260dc2f070070d83a62201c01c000241260705501c160341260bc1c064070000960c863014000ec2a601407258002081260bc1c5d0070001260bc1c014070017365c81c014070001260dc1c014071ac006
  | 6, 2, 9 => 0x70050781615c1260c8250147f01c2a65d81c014070001260bc1c054000ec14601407000430a81260c80b014000ec2a6070051ac000ec12602d16014070001260dc1c014070d88260dcbf0700501c00602c23014070001260c82f070051f02a63281c014070901260c82f070051ec2a60700501c3632412623c1c01407000126
  | 6, 2, 10 => 0x7005230070d81260c80501c002002a60bc170141901c0065f41c014070d81260bc1c014070017c60bc1501c0020c1460dc1c01407000c965ec0b014070002a60bc1c5e8070001260bc1c014075e4116014071ac0020c1260bc1c014075e00060bc1c0d83b0e81260c82501c4e0e82a60bc1c014075dc1260dc1c014070004e6
  | 6, 2, 11 => 0xbc1c08c640d81260bc5a014070d812602c0501c000341260c838014070902a602c1c01c000e81260700501c006081260f01c0140a0001260718101407000126070050d83b2081262fc1c014000ec1266001c014070001260bd7f014070001260c81c204070342a60700501c005f81260bc071a8000e81260bc070d83a20c126
  | 6, 2, 12 => 0x7007058360e81260dc1c0148c01c0060bc1c08d840001260700501c0060c1260bc1c014560001260f00501c4f000126070050003b3241260701501c00058146014071a800208126014070d8832081260700523007000616070050004e0ec1260dc2f070000ec3a60bc1c01c000e80c60703f0140700012602c051b007000126
  | 6, 2, 13 => 0xbc1c014071f81260dc2f070231900060dc2f1680501c0060bc1c01c000743a60c825014070902a628c1c014070001260bc1c014070f83660c81c08c220002a601407000833241260dc1c014000ec8260700501c002080c62201c014070d81263281c014070005060bc1c198070d81260bc170701501c0060dc2f01c000e8836
  | 6, 2, 14 => 0xdc2f0706601c0060000b014070d81250bc000ec3a20c1262c41c014070001260700501c0007482607005230000ec1260dc1c01c000583a60f01c014190001a62201c01407000616070050646b0001a60bc1c198070006166181c014070003362201c344070001260dc0501c0020c8260bc0501cda0001260bc1c014006141a6
  | 6, 2, 15 => 0x7188014070001260bc231900020c1260c80b0142d01c2a60bc0501c2120c116014000ec832081265d41c01c000241260bc050786e15c1260bc1c054070000960bc1c014000ec1260bc5a014000ec1260148c01c0020c1260bc73070560001260bc1c014210ec1162201c014071f812661c1c014070001260dc880700501c006
  | 6, 3, 0 => 0xbc1c014006381260bc6601c0020c1260e00501c000a812601c000583a20c1260700501c006341260bc1c014000f83b60700501c36434126070056300700012602c0501c000e812662c1c014070001262201c014000ec1260bc1c198000ec1266280b014070001260003702c0501c005070000583b0e81260700562407000126
  | 6, 3, 1 => 0x3501c014070001263481c014070001260dc1c014070010d62201c0140a0001260bc1c01c0064c1260000b014000ec1250f192014070001266441c0140700012602c0501c0015c1260700501c3637412607023190000581261680501c000581260bc0501c000f883607190014070001260700501c210581160bc1c0141e63c126
  | 6, 3, 2 => 0x700501c0055c12602c050780700012665c1c014070001266581c014070001260dc3c0700501c36602c0501c0004814602c0501c0004818607007000290e81260dc1c01407000dd60700501c4e0341260bc1c154070340c60700501c000583e60bc05654070001260bc1c01c006501260706601c000581260bc1c01c090d8126
  | 6, 3, 3 => 0xbc1c014000ed6c601407000834341262201c014190001a60c81c01c240e82a60bc1c0141e13c1266741c014070001266701c014070007d623c1c014070d81260dc2f070070000960bc1c66c076681262201c664070001260700501c161a41266601c01407000126070070d83a22c126070050003b4341260c838014070002a6
  | 6, 3, 4 => 0xc80b014360ec2a60940501c00138126070050003b3741260000501c0010c1250bc17014070d8126
  | 7, 0, 0 => 0xbd160700501c00045c2f07005028070001270bc1c08c050003b049c323481c014070d82a73343c0700501c00049c2f07005360000ec2a7684fe0700501c00049c323281c344070002a70c81c01456000160a9c32070070001626c2a70c9a00700501c000a9c320bc1c67c000ec9c72c8320f01c014000edc3224c880700501c0073343202c0501c000a9c2f0719e01407000127
  | 7, 0, 1 => 0xbd09014070002a049c320bc1c01c003582a70bc1c3bc070003a049c323541c014071382a70c8b101407000830a9da20bc1c014070001270c81c014000583b049c2f4581c014000ec127014070001620c2a049c323501c014070d82a70bc1c014070d99a049c320bc1c014a40002a72c8320703d01407001c321cc1c014070902a70c83c0700501c00341c88070070003a0a8127
  | 7, 0, 2 => 0xc82f07005380000a9da50f01c014070001270bc230140700083049c2f014073600020c2a72201c0140726000049c320bd9f01c0020c9c70c82501407000dd0a9c320f01c01407000d970c82f07005000db0a9c370bc1c014070000d70c81c0f40501c00219c1c17c0501c000582a70f1a40700501c000a9c8868c1c014070001270700501c000ac16049c320700501c0035c2a7
  | 7, 0, 3 => 0x70053bc0700082049c3202c0501ce60002a70c81c230070003a0a9c882801c014070001275ec2f070050003b0a9c320bd09014070001270001c014070002704983c0700501c002d81270002f0146e01c000498320700501c00059a976a02f0700501c000a9ccd0bc1c01407001a770c80b01407000b60a9c320bc1c014e438c2a70bc1c01c000e9a6049c320f025014070d82a7
  | 7, 0, 4 => 0xc82f0700501c36219cb20bc1c014000ec1270002f014072580004997b0bc0501c0020c2a70c81c01407104160a9c320700501c000902a70c81c01407001ac0a9c3c0700501c640001272c8320703f01407001dab0bc1c01c000e81276a82f0700501c00049cb20c82f0700501c3670c80b01407190000a9c32070000ec3a2082a70bc1c0141e15cb60a9c3c0700501ce6000127
  | 7, 0, 5 => 0xc8ed070053b0000a9dad0bc1c01c000e82a74982f0700501c00049c322201c01407260aa70bc1c014070007a049cb20c82f070051580072c8320bc1c01c0026dc3201c000e8832082a7070230140700016049c32220050003b20c2a70700501cd8000160a9c2f070050000d0ec1270c81c67c0700016271dad2c82f0700501c3670bc1c01407000d0049c322201c01407000a67
  | 7, 0, 6 => 0xbc0501c0003483049c2f0700501c000181270bd2f0700501c00049cb20c8880700501c3670bc1c6c00501c00049dab0700501c002081270c83c6bc0501c000a9c1c01407000290a8127220bc0700501c00049c880700501c000481a70c8ca070050003b0a9c2f07005064070001a72c82f0140700083049c320700501cf20d82a74581c0140700016049c2f0700501c360a9ae7
  | 7, 0, 7 => 0xc83c07005118000a9c320bc1c014f53d02a76282f0700501c36049c2f070070003a0483070c81c01c003c89b0a9c323281c01407001b37000370bc1c014070d98b20c8a30700501c0070bc1c014076c800049c3207023190002082a76c42f070070003a049dab0bc1c01407000a670c85a01407000820a9c880700501c002dcb670c81c0b007000820a9c320f01c014ef000307
  | 7, 0, 8 => 0x6c41c0140700082049c320706601c002082a70bd3b070070003a049c320f01c154070342a70c83c3e00501c000a9c1c01407438000a81270bc1c01c360e8b60a9c2f0705501c000341270bc1c014070d83a049c2f1681c014070001270c8d4070050003b0a9c2f6d01c014070001276b41c01407000820a9c323d81c014070002a70001c014070008b04997b0700501c000582a7
  | 7, 0, 9 => 0x700501c000580d049c323f01c014070002a76dc2f0700501c000a9c323ec1c014070d82a70f1b60700501c00049c2f0701501c000e81270700501c00208120c1c323500501c0020c2a76d42f070050003b049c320700501c270d82a76c42f0700501c00299cb20c8b10700501c0070c82f0146e01c360a9cb20700501c000581270c83c094050003b0a9c880700501c00048f07
  | 7, 0, 10 => 0xbc1c66c0501c00049db128c1c014070ac2a7000320940501c4e0a981c014070d8822d82a73341c10807000820a9c000f01c01c000e81260bc1c0140715c36049cbf0700501c002d82a70bc1c01c2100009049c3222109014070002a76e42f0700501c00049c2f070056e0070001270bc1c0141e234570a9c000c80b01c000e82a60c83c0700501c240a9c320700501d0e000127
  | 7, 0, 11 => 0x6f42f0700501c00049c3223c1c014360ec2a70dc2f0700501c000e9c2f07055014070000c72201c01407000c30a9ccd0bc1c014070001276f0320bc1c01407001d3b0700501c002081270c82f01407258360a9cb20c82f070050003b70bc1c01407000e3049c32070550140709c2a70bc1c01407001bb049c000bc1c014360ec1260c8fe070070003a0a9c320bc1c014000edba7
  | 7, 0, 12 => 0xc87302c0501c000a9c000bc0501c6a0001260002f014070d8830498320f01c0141e15c2a70c81c01407001030a9c2f0700501c00700a970bc1c0140700168049dad2c82f070050003b70bc1c014070d9bf049c320bc1c014000edbe70bc1c0141e00057049c1c014070004e2d82a7070150140700082049c2f0711e014000ec1270bc1c014ef01c0030dc320bc1c014000ec867
  | 7, 0, 13 => 0xc82f0146e01c006a5c3207005000f20ec2a70bc1c0540501c21001c3202c0501c000a8aa70c83c0700501c002ddc2f070050003b0a9ae70bc1c154070342a049c880bc1c01c000e81274443c0700501c00049c1c01407000c92d82a76942f0700501c00049c322201c01407001c27070051080700082049cb25ec2f0700501c0070bc1c0140700074049c2f0700501c00704127
  | 7, 0, 14 => 0xc82f07005428000a9c370bc1c014070005770c8fe4240501c000a9ccd2201c014070001270bc1c01407001c30a9c0002c1c014070001260c83c0700501c0069dcb20c81c01c000e88272c8322201c014000eddad2c82f014070008370c82f01407001040a9c32070230fc070002a70f01c01407000122a9da10bc1c398000e82a70c82f0140700083219c3223c0501c3620c2a7
  | 7, 0, 15 => 0x2f0700501c00101832070070003a4342a70c90c0700501c000a9c3c07005234070002a70bc1c0140771000049c324305a014070002a70c80501c003c8830a9d8a0bc1c014000ec1270bc0501c0020c2a6b9c320700501c3622c2a70c82f0700501dc00d9c000dc2f070050003b60002f0700501c000319bd2201c014070001270c82f070070350b0a9c2f0700501c36048147
  | 7, 1, 0 => 0x6841c014e6000820a9c3202c0501c000a81270c91107005150000a9c324401c014070002a70bc1c014000ec3a049c320700501c0043c2a70c8880700501c00365cb20c888014070008370bdc60700501c360a9c2f0700501c0015ca975082f0700501c00049c2f07005078070d81270c80b014070002a339db10bc1c0142b0ec2a70c8a70700501c360a9c2f0700501dc5000127
  | 7, 1, 1 => 0xbc1c0141e15c2a049c320bc92014000ec2a70c80b01407080000a9db10bc0501c2b20c2a77242f070070003a0a9c880700501c002d81270bc1c01407001c80a9d8a0bc0501c0020c1270bc1c4219f01407001c2f070050003b474127000370bc0501c0020d8b20c8ca0700501c0070001c014070583604982f070000ec3a2d82a771c2f0700501c00049c2f0700554007000127
  | 7, 1, 2 => 0xbc1c0140700185049c2f071ca014070001270002f0700501c0007582f01c000e8832d82a70bc1c01c000d83a049dab0bc1c01407000d976b4b20700501c00059c1c0148c01c002d82a7001260700501c00049832070070003a3742a72201c0140739800049c2f07047014070001270bc0501c000e883049c3207005000270ec2a70c82f0146e0003b0a9da10bd09014e60002a7
  | 7, 1, 3 => 0x2c8323501c01407001c1c0141901c6b000127070050003b208b60a9dcd0bc1c014070002a70bc1c01407001cc049c1c01407000160a9ae70bc1c0140015c3b049c2f0700501c005e41276842f0700501c36049da10bc1c01407001cb70c85b02c0501c000a9c320bc1c014574642a70c81c01407000850a9c2f01407360960002a70c83c070070d83a0a9c2f0700507807000617
  | 7, 1, 4 => 0xbc1c01407001d0049c323f81c01407000d970bc1c08c64000b60a9dcf0bc1c014070002a70bdce0700501c00049c2f0700501cec0001270bc5a01407000b60a9c2f0705501c000e81270c82f07005118000a9c3c07005064070001273a03c0700501c000a9c370bc1c0141e01c0070c81c0fc070000d0a9c320bc05258000ec2a70bc1c0142c01c00049c32014070002720c2a7
  | 7, 1, 5 => 0xbc1c0140708436049c2f3e01c014000ec1276c42f0700501c00365c2f0700574c070001276c41c014070ac160a9c2f0700501cf50001270002f014000ec8304998a0700501c000581270140700083208b60a9c1c01407000362081270bc0501c0015c83049c000dc1c014070001662c8320f02501407001dd20bc1c014070002a70bc1c015d101c00049c3207005264000ec2a7
  | 7, 1, 6 => 0x70550140700082049c2f0700501c360ec1270bc1c015d601c00049c370bc1c014077540070bc1c17c070000d0a9c2f070051980700012707007000160e8b60a9c3202c1c014070d82a70700501c6b0002a049cd50bc1c014070d81270700501c000583a049c322201c014ef0003070bc1c0540501c00069c2f0700501c007501270dc2f070070003a049c320bc1c478004742a7
  | 7, 1, 7 => 0xbc250700507807049c320f01c01407001d870bc1c01c360e82a049cb20c88f0700501c3670c81c014000ec8b0a9c2f75c1c014070001270002f070070003a049832070050788c15c2a70c8051b807000160a9c2f070050003b0481472201c01407000b60a9c880700501cec0001270dda10bc1c01407001c320bc1c014070902a70c88807005118000a9c2f0706601c002d82a7
  | 7, 1, 8 => 0xc9230700501c000a9cb20c81c01407000f270001c014000583b04982f01407000830481477682f0700501c00049c2f0700501c980d81270700501c0005857049d4f0f01c014070001270c81c01407001220a9da30bc1c014070d81270c88f070070003a0a9c2f7181c014000ec2a70bc1c015d901c00049c370700501c002081270bc1c0141e0003b049c320700501c004802a7
  | 7, 1, 9 => 0xdcd50bc1c01407001c3202c053bc070002a70bc050780700083049c886d81c014070001270dc2f0700501c21001c2f070070003a0481170bc1c01407001dc049c324941c014070002a70c82f07005078570a9d7b0bc1c01407001c070dc2f0700501c0076dc3201407258000582a70c81c014070ac270a9c320bc1c01c000e9cb70c82f07064001240a9c32014070008b20c2a7
  | 7, 1, 10 => 0x501c000588304982f0700501c007781270000b01407000b60a982f071dd014070001270bc1c01c980009b049c370bc1c014070003b700088070070003a04982f0941c01c000e81270f01c014ef01c00049c2f2801c014070d8127070052348c01c000a9c1c014070d8820a81270bdc601407000830a9cbf0700501c000a81274442f0700501c00049c322201c014070902a7
  | 7, 1, 11 => 0x700501c0020812045c320bc1c01407789e170c82f0701e198570a9c320700501c00209cb70700501c001382a049c320700501c004b02a70dc2f070070003a0a9c320703d01c000e82a70c8ca0940501c000a9da10bc1c014000ec1273f81c01407000b60a9c320bc1c4a4070002a70bc1c01407001e0049c2f0700501c0077c2a70c83c070000ec3a0a9c320bc1c0b007001a77
  | 7, 1, 12 => 0x1420700501c000498881cc1c014070001270dc2f0700501c98001c1c01407000160481470c82f014360ec830a9c320bc1c014070d9e570c80b014070004e0a9c000bc1c014070004b60700501c003242a049c320bc1c01407001e470c82f0700501c36299c2f0700501de30001270c88807005078570a9c3768c2f0700501c0070bc1c2c0070003a0a9cb20bc1c01c000e8b67
  | 7, 1, 13 => 0xbde70700501c00049c2f0700501c360481a7070050780700016049c880700501c00048aa70c81c01407001310a9c2f0700501c210001176ac3202c0501c000a9c880700501c000487d72c8320700501c0009dc3c0700501c001381272c8320bc051b807001c322201c01407000b77798880700501c000a9da10bc0501c0020c1270c81c4c00501c000a9c250700501c00208127
  | 7, 1, 14 => 0xc82f070072609b2a9cb20700501c00208b670bc1c2346601c000a9c2f0716d014070001270c80b070050003b0a9c320f01c08c640002a74cc3202c0501c000a9c320f05a014070002a70c83c0702c01c000a9cd50bc1c014000ec1270dc2f2801c01407001c2f05c1c014070001270dc1c01407000820a9c2f070057a0070001272f02f0700501c36049c2f07005084000ec127
  | 7, 1, 15 => 0xc9360700501c000a9c320f01c014bd0002a73542f0140700083049c1c014070010d2d82a70bc1c0003b0e82a049c3202c0501c0010c2a70bc0501c2100083049c320703f01c000e82a70c9350700501c270a9c320bc1c01c360e82a72201c0148d01c000a9cb20c82f014072580070bc1c01407001e9049c320bc1c01407778aa72201c4200501c000a9c1c014b001c002082a7
  | 7, 2, 0 => 0xc81c01407001380a9c1c0148c01c000a81277ac2f0700501c000a9c2f07005260000ec1276841c0140700016049c000700501c000a41266c43c0700501c00049c320f01c198070002a70bc1c014070003e049c3207005058360ec2a70bc1c01407000b67a9da30bc1c014000ec1275ecc10700501c000a9db10c80b014070002a70bc0501c000ec83049c2f0700506407000127
  | 7, 2, 1 => 0xc8a3070070003a0a9c32014070583620c2a70bca0070050003b049c1c01407000dd2d82a7070050003b2082a049da30bc0501c0020c1277b8be0700501c000a9c322201c01c360e82a77b42f070070003a049c2f0705f01c000e82a70bc1c01c000ac3a049c372f02f0700501c0070c82f070054e4000a9dec0bc1c014000ec1270bc070003a20c2a049c2f070055bc07000127
  | 7, 2, 2 => 0x1c014074380004981c01407084000581270c82f070070003a6a5c8807005064070001273a0880700501c000a9c3207005158002082a70bc1c08c640002a049c2f1680501c000a81270bc1c0b0070002a049c323d81c014070d82a70bc0501c9800083049cb20c81c014070008b70f01c014070d8b60a9c324ec0b014070002a70c81c014070013a0a9ccd0f01c108070002a7
  | 7, 2, 3 => 0xc80b0144201c000a9c320bc1c014000eca670705f01407000820a9c1c014070002b2081270bc1c015f001c00049c2f0700501c001a41270700501c000583b049c3c07005344070001270bc1c0140700009049c320700501c003242a70f01c0540501c00049c2f070070003a049ef701407000832082a049c320e00501c0009c2a70bc1c0140730c360a9c000c81c014070902a6
  | 7, 2, 4 => 0xbc1c66c0501c36049cb20c83c070070003a72201c014070002a049cbc0bc1c014000ec1270c81c01407000430a9c320700501c00209a970bc1c014000ec12069c2f0706601c000a812707007000160e82a049c320700501c005102a753c2f0700501c00049c3c07005108070001270bc1c01407001f2049df10bc1c014070001270c82f0702c01c00049c325081c014070d82a7
  | 7, 2, 5 => 0xc82f07005001f50c1c2f4581c01c000e81270c82f0700501cd00d9c322201c01407001d870c9490700501c000a9c2f070053bc070001270700501c9800016049ccd0bc1c014070d81270bc1c014070003e0a9cb20c82f070050d83b70bc1c08c070003a049c2f0700501c3638c1270bc1c01cd80003a0a9c320bc0501c0020ca670bc1c01407001f4049c2f0700501c007cc2a7
  | 7, 2, 6 => 0x70230140700082049c1c01407360002082a70002f0705501c0d04988f0700501c002d82a70c82f0700501c36365cb20c82f014070d8837070070003a22cb60a9c320714c014070002a70bc1c01407001a6049ca00700501c000581272f02f0140700083049c3c2201c014070001276183c0700501c00049c2f01407000830481a70c82f070000ec3a0a9c325281c014070002a7
  | 7, 2, 7 => 0x7d82f0700501c00049c322201c0003b0e82a70c94f0700501c4e0a9c320bc1c014073c42a70c81c0140700016299c2f0700501ce60d81270bc1c0140700152049cb20c80b0700501c0070bc050786e01c00049c88070053bc070001270000b014070002a04982f0700501c001381274581c0140700082049c2f0700501c0063c1270bc1c014070d8b6049d7b0bc1c01c000e82a7
  | 7, 2, 8 => 0xc80b01407000360a9cb20c81c014070583670c88801c000e8830a9c2f07005000c30ec2a70bdf80700501c00049c320f0f8014000ec2a75ec1c01407000820a9c1c01407000160481a70c82f0700501df7001c320708c198070002a70c81c01407438360a9c2f0700501c640d81272c82f070070003a049c373342f0700501c0070c805000160ec830a9c2f0700501c00324127
  | 7, 2, 9 => 0xbc1c015fd01c00049c2f0700501dfc0001270c82f0700700045271c320bd56014070002a70bc1c0140761000049c323e81c014000ec2a70c942070050003b0a9c323281c01c000e82a70002f070050785704983c0700501c000d81270c82f0700501c007edc32070550f4070342a70c83c0700501c007e9c2f0700501c360495176842f070056c8000a9c2f7e41c01407000127
  | 7, 2, 10 => 0xc94201407000830a9c1c014070000d2081270c81c0142201c000a9c3c07055014070001270f01c01407000120cdc320f0250141e01c2a70bdff0700501c00049c320bc1c014ef0d83070c80b1540501c000a9c2f0700501c007f81270bc0501c0030c830a9c2f0700501c030001272c81c0140700082049c880700501c003241276c42f0700501c00049c322201c014073c42a7
  | 7, 2, 11 => 0xbc1c014d101c00049ccd0bc0501c0020c1270bc1c0540501c00049cb20c82f014000ec8370dc3c0700501c00049cb20c8df0700501c0070c81002c0501c000a9c320bc1c014003403b78042f0700501c00049c370bc1c014071900073342f070050003b049c1c01407260003c81270700501c004342a049c2f0700501c003d01270bc1c01407001e2049e000bc1c01407000127
  | 7, 2, 12 => 0xf01c014070d82a049db60bc1c014070d81270700501c0030c160a9c320700501c001482a70002f0701501c0005182f070070003a8141270c81c014070015f0a9c1c01407000dd0a81278102f0700501c00049c2f0700501c4f0001270001c014071ac0004982f07203014070001270c82f01407000d020dc2f070070009b2d82a76f6020700501c000a9c320f02501c000e82a7
  | 7, 2, 13 => 0xbc1c8240501c00049c8807015014070001270c82f0700501c00821c2f07007000090a81270c81c0150e0003b0a9c3223c1c01c360e82a70bc1c014640003b049c2f81c1c014070001270bc1c1545f01c0d0a9c3c0700501c003741270be060700501c00049c884ec1c014070001272c8320bc1c01c000e9c2f07005390070001270002f070070d83a04982f07005398000ec127
  | 7, 2, 14 => 0xbf0700501c00049a0c0bc1c014070001270bc1c01c000e82a6b9c320700501c00058d070bc1c014070010b049c2f0700501c0041c1276d42f070050020b0a9ccd0700501c000581270c82f0700501c00829cb20c81c014000583b70c82502c0501c000a9c3248c1c014070d82a76182f0700501c00049c2f014073980020c1276b4b20bc1c01c000e9c3c0700501c00048117
  | 7, 2, 15 => 0x2c832014070001620de0e0bc1c014070001270c8100700501c000a9c370f01c014070002a72c8322201c01c000e9c2f0700501c36048aa70ddb60bc1c01407001c325981c014070002a70bc1c014070001d15de0d0bc1c014070001270c82f0700501c362ddc325901c014070002a70c80501d0e000830a9c2f014071900020c1270001c014070d88204982f1cc1c014070d8127
  | 7, 3, 0 => 0xc8380700501c000a9c2f07108014070d82a76282f070070003a049c2f1cc1c054070001270c81c0141e01c270a9c322bc1c014070002a70001c014070004e04983c070052c0070002a76b4b20700501c00209c000dc2f070070003a60c82f83c0501c000a9cb20c82f4240501c0072c83c0700501c002d9c320700501c005a42a70c82f07005079680a9c3259c1c014070002a7
  | 7, 3, 1 => 0xbc1c014f50003b049c320bc1c1540d0ec2a70c8bc070053b0000a9c1c0140739800058127094bf0700501c00049c2f070050780715c1270c82f014ef000830c1c2f0700501e100001270001c01407000c904988f0700501c000a81276c42f0700501d630a9c1c01407000820a9ae70dc2f0700576407001c1c01c000e88b0a81270bc1c0148d01c360a9db10bc1c01c2b0e82a7
  | 7, 3, 2 => 0xf01c014000ec2a049c3c0700501c540001276d82f070050003b049c3c0700501c0004a1270c8a30700501c0069ddb10700501c2b2082a76281c0140700082049c2f070050003b0490670c81c01c0009c3a0a9c2f0700501c000d81270c82f1b8070003a0a9c000dc1c014070008260dc2f1cc1c01407001c1c01407190000581270c82f01407002110a9c322201c5b4070002a7
  | 7, 3, 3 => 0x684fe07005398000a9cb28502f0700501c0070c81c014ef000160c1c2f0700501e130001276d82f0140700083049c320146e01c002082a70bc1c0140700124049c2f07005064070d81270c83c07005158000a9c320bc07258000e82a70bc1c1540501c00049c000bc1c0003b0e81260703d014070002a049c2f07007000570e81270c82f15407034830a9c1c014070003a208127
  | 7, 3, 4 => 0xc82f070050003b2ddc00070050003b2081260bc73070050003b049da10bc1c016170002a70bc1c0141e06400049c1c01407000572081278582f0700501c00049c323541c0140709c2a70c8bf0700501c360a9c323281c014460002a70002f01c000e88304983c0705f014070002a70001c0148c01c000498322741c01c000e82a70bc1c8540501c00049c880700501c000d8127
  | 7, 3, 5 => 0x703f014070002a049d7b0bc1c0141e15c2a70c82f0141e15c830a9c2f0700501c360a81270002f07023190000498320700501c4e0d82a70bd920700501c00049c000bc1c014070001260002f1680501c000498320705501c160342a70002f0702c01c0004982f070050003b048aa72201c1540501c00049c2f070052ac070001270002f0700501c2104583201407258002082a7
  | 7, 3, 6 => 0xbc0501c0020c122a9c2f7181c01c000e82a70dc880700501c00049c2f0700501c003741270dc2f0700506407001c2f0701e01c000e81270bc1c0148d0003b0a9c2f0700501c001041270c82f0700501c00861c320700501c363242a70c88f0700501c000a9c320bc0501c0020cb770bc1c420050003b0a9c0001407000832081260c82f070070009b2a9c2f0704201c007802a7
  | 7, 3, 7 => 0x2201c014070d82a049c002201c014070001263b42f0700501c00049c1c01407000820481470bc0523407000830a9c3c07023014070001270002f0706601c0004982f070070003a04a1b70c82f0721a01c000a9c3202c23014070002a70001c01c000583a04982f07005664070001270c82f0700501c00865c2f07005158000a81270f02f0700501c36049c323281c014070902a7
  | 7, 3, 8 => 0xbc1c014190003b049c2f8781c014070001275ec3c0700501c000a9c880700501c000481170c81c01407000162ddc730700501c00058127328730700501c00049c320bc1c0d83b0e82a70bc1c0140751c00049c32070050781615c2a70c81c01407564000a9c2f0700501c00874127070050780700082049ca30700501c000a81270002f0700501c000f98320bc1c014000ee1c7
  | 7, 3, 9 => 0xbc1c0140754836049c32070050d83b2082a70c8bf070050003b0a9c2f0700501c008802a72c41c014070002a049c000000b014070001250710801407000160a9ced2201c01407000127220250700501c00049c320bc070d83a20c2a70c81c0148c01c360a9c2f0700501c0087c2a70dc3c0bc1c01407001c2f070050003b82c1272c8320bc1c15407035c3228c1c01407000127
  | 7, 3, 10 => 0xbc1c01c000ec3a049c320bc1c08c640d82a70c82f1680501c360a9cb22201c01407000b670c80b014070000d0a9c3202c1c01c000e82a70c82f0702c01c360a9c2f0700501c0053412723c2f0700501c00049c2f0700501c008881273542f070070003a049c2f0141901c0020c1270bc1c0140788400049c372201c014070002a70c81c6040501c000a9c2f07007084000e8127
  | 7, 3, 11 => 0xc81c01c160d83a0a9da30bc1c01c000e81270c82f07023610000a9c1c01407084002081270c81c01407001830a9c2f0700501c008901270c83c0140713c000a9c32070050003b3242a70c80501c3620c820a9c2f070050003b0a81270bc1c0140715000049c32070050004e0ec2a76842f4240501c00049c3c0700501c000341270be230700501c00049c3202c051b0070002a7
  | 7, 3, 12 => 0x3342f0704201c360a9d7b0bc1c014070001278502f0700501c00101c000700501c004341260ca250700501c000a9c2f0700501de20d8127070070003a2082a049c2f0702301c640001272201c014000ec2a049c1c0141901c000581270c80501c0020cc90a9c322201c014070d82a70bc1c014070004d049c1c014070003b2081270c82f0706601c360a9c3c0bc1c014000ec127
  | 7, 3, 13 => 0xc9870700501c000a9c2f070070003a0481a70003c0700501c3604982f07005108070d81270bc1c0140700227049c000c80b014070d82a60c82f0003b0e8830a9c000700501c003741260c81c0148c0003b0a9cca0700501c000a81272201c17c0501c000a9c2f07015014070d81272200501c0020c2a049c320bc1c3bc070009b70bd3b0700501c36049c2f0700501e26000127
  | 7, 3, 14 => 0x2f07007000090498d40700501c000a81270c82f0141e1b8570a9dad2c83c0700501c0070c82f168050003b0a9e2a0bc1c014070001270bc1c0162901c00049c320bc1c0b0000ec2a70bc1c8a00501c00049c320148c01c0020c2a70c82f1cc1c158000a9c2f07005390070d81273283c0700501c00049cbc0bc1c01c000e812723c1c0140700036049c2f0702301407000127
  | 7, 3, 15 => 0x2201c08c0501c00049c32070000583b0e82a70bc1c014070022b049d7b0bc1c014070002a72c9eb0bc1c01407001c320bc231900020c2a70f025014070002a049c1c01407000820481a70c82f0b007000830a9c370bc1c0540501c0072202f0700501c36049c3c0700501c000a9ae70c8050003b20c820a9c370bd3b0700501c0074d42f0700501c00049c1c01407084000a4127
  | 7, 4, 0 => 0x4d4880700501c00049c2f0700501c008b41270c81c014070d90d0a9c3207005630070002a70c80b014070003a0a9c320bc1c014072604570c98b0700501c000a9db10f01c014070ac2a70c888070050003b0a9d8a0f01c01407000127221160700501c00049c000dc3c0700501c0060bd160700506407001c320bc1c198000ec2a78b02f0700501c00049d8a0c80b014070002a7
  | 7, 4, 1 => 0xbc1c01407000b68c1c2f1cc25014070001270bc1c014070022f049d7b2201c014070002a70bd3b070050003b049c320bc1c0141e63c2a72c42f0700501c00049c8f0700501c360a81270008f0700501c000498320bc6601c0020c2a7070550f40501c00049c00070070003a22c1260bc1c014000ecf4049c3201c000583a20c2a70f01c014070003a049c2f0700501c008b8127
  | 7, 4, 2 => 0xc8d20700501c000a9c000f01c014000ec1260c82f07007001930a9c2f07005108000ec1270f01c0140700057049c000c80b014000ec2a60c83c6480501c000a9c3202c0501c0015c2a70002f05c0501c000498320700501c363742a70bc1c054050003b049c3207023190000582a70c85a01407000160a9c2f1cc1c08c070001270dc880bc1c01407001c2f07007000c30e82a7
  | 7, 4, 3 => 0xdc2f0700501c000d9c2f3201c014070001270bc1c0140041c3b049c320700501c4e0342a76d42f0700501c00049c880bc1c014000ec1270dc2f0700501c36049c2f0144201c0020c1270c81c19807000160a9ccd0bc1c01c000e81270bc1c014070019a049c2f07055014070d81270700501c0030c820a9c000703d014070001260bc150140700083049c2f0700501e31000127
  | 7, 4, 4 => 0xc81c01c360e88b0a9c32070050003b4342a70f01c0141e01c00049c000703f01407000126070150140700016049c880bc0501c0020c1270002f0700501c3604983202c05078070002a70c81c01407000d0209c3c0700501c000481470bc73070070000d049ccd0700501c002081274ec1c0140700016049c1c01407000270a81270bc1c0140700205049c2f0146e01c000a8127
  | 7, 4, 5 => 0xc825014070004e0a9c32070050003b3742a70003201407000430a98000bc1c014070006160c80501c0020d0d0a9c2f0700501c360481170002f07005158000498320bc1c0141e13c2a70c99d0700501c000a9c1c0144201c000581270bc1c4780501c00049c3223c1c014070d82a70c82f0719b01d9a0a9cca0bc1c014070001270c81c01407058690a9c370bc1c1540501c007
  | 7, 4, 6 => 0x2c82f0700501c362d9c1c014070008b0a81270c8052306e01c000a9e320bc1c014070001270c81c01c000e8850a9c370bc1c014070d82a70c81c0f40501c360a9c000dc2f0700501c0060700501c6400082049cca2201c01407000127000a30700501c000498320f01c014360ec2a73502f0700501c00049c2f07005000360ec127000880700501c3604982f0941c014070d8127
  | 7, 4, 7 => 0xbc550140700083049c3202c0501c000ec2a70dc2f070050003b049c2f0700501c004641270f0d50700501c00049c2f1cd1601407000127000b10700501c0004983c0700501c210001270c83c014070004d0a9c2f0700501c004741270be1e0700501c36049c2f8d01c014070001270bc1c154050003b049e330bc1c014070001270bc0501c000d883049c3c0bc2501407000127
  | 7, 4, 8 => 0x2f070050003b0498370bc0501c0020c1270f01c01c000e82a049c320703f014070d82a70bc1c0140700057049c2f4581c0540501c00723c2f0700501c36049cb20c8fe0700501c0070bc1c014078d400049d8a2201c014070001270bc05064071a800049c3c0700501c000ec127000372201c014070018370bc250700501c0070c82f0e00501c000a9c320700501c0009c2a7
  | 7, 4, 9 => 0xbc1c014000ec12045c2f014071a8000a81270bc0501c3620c2a049c320bc0501c0027c2a70c8880e00501c000a9c320f025014071382a70bc1c014070001d049c32220051b8070002a70c82f07005158360a9c3223c1c014000ec2a70c82f1b86601c000a9c320705501c0d2082a70f1a30700501c00049c32070000ec3a22c2a70700501c0005836049c2f070050d83b0a8127
  | 7, 4, 10 => 0xbc0501c0020c12045c0b0700501c000a81270bc1c01407002370a9c00070070003a20812600088070050003b04982f1cc1c01c000e81270bc25070050003b049c1c0141e230070001272201c0140700057049c3223c0501c0020c2a76702f0700501c00049c320bc1c078570e82a70bc1c0163601c00049c3201c000e88b20c2a7070550140700016049c2f3e01c01407000127
  | 7, 4, 11 => 0x1cc1c0140700082049d9c2201c01407000127000ca0700501c000498320700501c002b02a70bc1c0153201c00049c3207005078572082a70bc1c0140700027049c2f072380140700012700088014070008304982f07005158070001270bc1c0141e01c00049cb20bc1c014000ecb670dc2f070050003b0a9c320703d014000ec2a70dc1c0140700016049c000bc1c0140a000126
  | 7, 4, 12 => 0x700501c0005812045e3a0bc1c014070001270bd160700501c36049c2f0700501c000742a70bc1c0140775400049c2f0701e198070001278e42f0700501c00049c2f07023014070d81270bc1c0141901c00051cb20bc0501c0020cb670f0bc0700501c00049c3c0700501c000481a70c8b10700501c360a9c370bc0501c0020c2a70c83d01407000830a9c1c01407058360a8127
  | 7, 4, 13 => 0xbc050003b20c2a049c320fc0501c0020c2a70dc1c01407000160a9c2f0701901c000e81270003c0940501c000498322f01c014540002a70c82f0940501c690a9c250700501c000581270c81c2040501c000a9c2f070230141e0001270c81c0fc050003b0a9c880700501c0009c127000d40700501c000498320bc1c014072e42a70c82f070050d83b0a9c880700507807000127
  | 7, 4, 14 => 0x70050640700082049c32070051fc070002a7000320e00501c000a98370bd160700501c0070bc1c014070003b049c320700501c003082a70bc1c0163b01c00049c320bc051580020c2a70dc2f0702301407001c32070070d83a2082a70c888070050d83b0a9c322fc1c01c000e82a70bc1c0140708400049cb20700501c00058b670002f070050640006982f0700501c0076c127
  | 7, 4, 15 => 0x2201c014070003b049dec0bc1c014070001270c8b1070050003b0a9c2f0700501c008f01270c82f0940501c4e0a9c3c0bc1c01c000e8127220d50700501c00049c880700501c210001270bc1c0141901c21001c323281c014070d82a70c81c01c000e8c90a9c322200501c3620c2a70bc1c01c000e82a049c2f0700501c0d0d81270c81c01c001383a0a9c0023c1c014070d8126
  | 8, 0, 0 => 0xc82f0700507807001a980c82f0700501cec0002a80c82f0705501c000e82a8335b10bc1c014070002a86ac2f0700501c002d82a80c82f0700501c007302a80c82f07005000570ec2a8684320bc1c014070d82a80c82f0719f014070001280c82f071ca014070002a80002f2801c014070001270c82f07007000360e82a80001c01407000820a81270bc730700501c000a81280c8880700501ce60002a80c82f014070003a20c2a8
  | 8, 0, 1 => 0xc82f07005758070002a8000bc0bc1c014070001270002f0700501c000481a70c8d50bc1c014070d82a80c81c01407000160e82a80c82f0700501c007502a80c82f3e01c014000ec2a8000320bc1c01407260aa70c82f0700501cf50002a8000320bc050003b20c2a75ec2f0700501c0015c2a8628320700501c000582a80c81c01407000362082a80c82f014070005720c2a8000320bc1c01407000a670c82f0700501c007402a8
  | 8, 0, 2 => 0xc82f0700501c980d82a80c81c014070001615c2a80c94f0f01c014070002a80bc1c0141901c000a81280c82f0719f014070002a80c82f07005078000ec2a80c82f0941c0141e01c2a80c82f75c1c014070002a8000320bc1c01c000e82a70c82f0700501e170002a80c8880700501cec0002a80002f0700501c002dcb676c42f0700501c002d82a80c81c1540501c002082a8000b20c82f0700501c3670c82f0700501c360ec2a8
  | 8, 0, 3 => 0xc82f0700501c007782a80c82f071dd014070002a80c82f070072600026c2a8000322201c01c000e82a70c82f0941c01c000e82a80c83c070053bc070002a80c82f2801c014070d82a80c9110bc1c014070002a80c82f070050023e0ec2a80c82f0141e01c0020c2a80c82f0723d014070002a80c8886d81c014070002a80c82f0700501c007702a80bd3b0700501c002d82a80003207005000160ec2a7768320bc1c014070002a8
  | 8, 0, 4 => 0x6c4320bc1c01407001a780f02f0700501c000a81280c83c0700501c001382a8684320bc0501c0020c2a80c8250700501c002082a8000325081c014070002a70c8881cc1c014070002a80c81c01407000820a89c80c82f0700501de30002a80002f0700501c0030c2a72c8320bc1c014070003a80c8880719f014070002a8684320bc1c014000ec2a80c82f0700501c007802a80003c0700501c002d82a700032014070001620c2a7
  | 8, 0, 5 => 0xc82f07005064070002a80c8d50bc0501c0020c2a8000320bc1c01407000d070bc1c014ef01c000a8128000cd0bc1c014070001270c82f0700501c007a42a8000b20c82f070050003b70c82f0700501c360a9e182c8320bc1c014070005780c82f0716d014070002a80c8d50bc1c014000ec2a80c8bc0bc1c014070d82a80c82f79c1c014070002a80c81c0141e01c000582a82202f0700501c002d82a80c8880700501c000a8aa8
  | 8, 0, 6 => 0x2f0700501ce60001270bc1c01407000362d82a80c82f2801c014000ec2a87b4320bc1c01c000e82a80c82f070070002b0e82a80002f0700501c002d81270c9ec0bc1c014000ec2a80c83c0700501c000a83080c82f07005260000ec2a80c82f070053bc07000128684320700501c000582a86c4320f01c014070002a8000320bc1c01407000d97000b20c82f014070008370c8880700501c000a81280c82f014070003b20c2a8
  | 8, 0, 7 => 0xc9f10bc1c014070002a80bc1c01407000b69002a80c81c014070002b2082a80c82f070057c0070002a86ac320bc1c01407000128000b20c81c014070001670c82f0700501c001a42a80c81c01407000160ec2a80bc1c1540501c002d82a80c83c07005344070002a80002f0700501c640001272c8320bc1c0141e01c0080c82f0719f014070003080c82f014072600020c2a80c82f0700501e3f0002a86ac2f0700501c000a8128
  | 8, 0, 8 => 0xc83c2201c014070002a86c4320bc1c014070001280002f0700501c002d82a70c82f070053bc070002a80c81c01407260000582a8334320bc1c014070d82a82c9a10c82f0700501c0080c82f0702301c000e82a80c82f0700501c3638c2a8000320bc1c014ef0003070c82f0719b014070d82a80c8bc0bc1c014000ec2a86c42f0700501c000a81280c94f0bc1c014070002a80c83c07005108070002a80c82f0700501c007c82a8
  | 8, 0, 9 => 0x2c8320bc1c014070003b8001b60bc1c014070001272c8320bc1c0163b01c0080c82f0141e1b8070002a80c888070053bc070002a80c82f0700501c001382a80c82f0700501c0063c2a82c8323542f0700501c0080c82f0700501c362d82a80c81c08c0501c002082a80bc1c0540501c000a8128000320bc1c154070342a70bd3b0700501c000a81280c82f0700501c006982a80c8a00700501c000582a80c8bc0bc0501c0020c2a8
  | 8, 0, 10 => 0x6ac322201c014070002a80c82f0700501dfc0002a80c82f0700501d840002a82202f0700501c000a8128000320bc1c0141e15c2a70c83c0700501c000d82a80c82f7e01c014070002a80c82f0700501c640d82a82c8320bc1c01c000e82a8000000bc1c01c000e81260c82f0700501c003242a8000880700501c002d82a70bc250700501c002d82a80c82f0700501c009042a80c82f0700501ce60d82a80003c0700501c000a8127
  | 8, 0, 11 => 0x334320bc1c014000ec2a80c81c01407260003c82a80c82f0700501c003d02a80c82f0700501c007882a8800320bc1c014070002a80c81c014070000d2082a80c83c07055014070002a80c82f7fc1c014070002a80002f0700501c00048aa70c82f0700501c007f82a82c8320700501c002082a80c8880700501c003242a8000320bc1c01407000b776c4320bc1c014070002a8000000700501c002081260002f1cc1c01407000127
  | 8, 0, 12 => 0xc82f070050003b2d82a80bc1c01407000360a81280c82f070053bc070003082c8322f02f0700501c0080c82f070070003a8142a80ca040bc1c014070002a80c82f0700501c4f0002a80c82f07203014070002a80bc1c67c052c0070002a8334320bc0501c0020c2a80c82f07015014070002a80c82f0700501c009082a86c4322201c014070002a80002f07005234070002a7804320bc1c014070002a80002f07108014070002a7
  | 8, 0, 13 => 0xc82f0700501c0042c2a8334320700501c000582a80c82f014073980020c2a80002f07005064070001270c82f07209014070002a80c82f01407000832d82a80c82f07005190000ec2a80bc1c1540501c000a81280c83c0700501c003742a80c82f8181c014070002a80c8884ec1c014070002a80c82f07005390070002a8000320bc1c01c360e82a70c82f07005398000ec2a87b42f0700501c002d82a80c9b60bc1c014070d82a8
  | 8, 0, 14 => 0xc81c01407398000582a80c8252fc1c014070002a80c82f070050780715c2a8000320700501c003242a7000320bc1c01407001d870c81c01407000162d82a8628320bc1c01c000e82a80bc1c08c0501c002d82a80002f0700501c000a8127000320700501c001382a70c82f0700501c360a8aa8834320bc1c014070002a80c82f014071900020c2a8000320700501c362082a70c82f1cc1c014070d82a8830320bc1c014070002a8
  | 8, 0, 15 => 0x320bc1c0003b0e82a70c82f07007000570e82a82c8cd0c82f0700501c0080002f070053bc070001270c81c014070003a2082a80c83c0700501c540002a80c9b60bc1c014000ec2a80c83c0700501c000aa128000880700501c000a81270bc250700501c000a8128628320700501c002082a80c82f0700501c000d82a80c81c01407190000582a80c82f0700501c360a81280c82f070053d4000ec2a80003c0bc1c01407000127
  | 8, 1, 0 => 0x320bc1c0b0070002a70c82f070050003b0a8aa80c88807055014070002a800032070050003b2082a70c82f1cc1c014000ec2a80c81c01407000572082a8858320bc1c014070002a8000320bc070003a20c2a77b4320f01c014070002a80c83c0700501c000ac2a80c82f07215014070002a80c8880700501c000d82a80bc1c014070000d2d82a80c9b60bc0501c0020c2a80c82f0700501c004902a80c82f07055014070002a8
  | 8, 1, 1 => 0x320bc1c198070002a70c82f070050003b0a81280c82f070070003a0aa1b80003207007000160e82a70c83c0bc1c014070d82a80c82f01407000830a8aa80c82f0700501c003742a86ac320bc1c01407001cb80c82f0701e01c000e82a80c82f0700501c001042a80003201407000832082a72c8320bc1c014071900080c8840bc1c014070002a8000320bc1c08c640002a70c82f6481c014070002a8000320bc5a014070002a7
  | 8, 1, 2 => 0xc81c01407000160a8aa80002f4ec1c014070001277b4320bc1c014070001280c8730700501c000582a80c8ca1cc1c014070002a8684320bc1c01c000e82a8000cd0bc1c108070002a70c82f01407000830a81280c82f0700501c008742a87b4320bc1c01407001d880c81c0141e01c002082a87b42f0700501c000a8128000322201c014070002a70c8ed0bc1c014070002a80c83c07023014070002a8001b10bc1c01407000127
  | 8, 1, 3 => 0xc82f070070003b0e82a80bc1c08c0501c000a81280c88f0bc1c014070002a80c8d50bc1c01c000e82a82c8320f01c014070002a80c82f0700501e210002a8684320700501c002082a8000000f01c014070001260002f0700510807000127000000c80b014070002a60c82f070053bc070009c80c8ed2201c014070002a80c8880941c014070002a80002f07015014070001270c82f070050003b82c2a80c82f8781c014070002a8
  | 8, 1, 4 => 0xb20c81c014070008272c8320bc730700501c0080c81c014070003b2082a80c82f07007260000e82a87b8320f01c014070002a80c83c0bc1c014000ec2a8000880bc1c014070001272c8320bc1c0140790c0082c8320bc1c67c0501c0080c82f0700501c540002a80c81c01407000160a8128684320bd09014070002a80bd160700501c000a81280c83c0700501c000342a8000b20c82f070070003a70c82f88c1c014070002a8
  | 8, 1, 5 => 0xc82f07005108070d82a80c82f0700501c0089c2a80002f0700501c000d8127000320700501c003742a70c8a00700501c002082a80bc1c014070000d0a81280c81c01407260002082a80c82f4ec1c014070d82a85ec320bc1c014070002a80c82f07244014070002a8000320700501c004342a70c82f0700501de20d82a80c82f2801c01c000e82a80c82f0702301c640002a80bc1c014ef01cd80002a80c82f0700501c001342a8
  | 8, 1, 6 => 0xca2c0bc1c014070002a80c88807023014070002a80c82f0700501c008ac2a8000370bc1c014070001270c8880bc1c014070d82a80c9350bc1c014070002a80002f07055014070001278a8320bc1c014070002a86ac2f0700501c000ac2a80c82f4581c014070002a80c82f07005390070d82a80c8ca0f01c014070002a80c8bc0bc1c01c000e82a80c88f0700501c000d82a80c82f07023014070002a8000320f01c014070d82a7
  | 8, 1, 7 => 0xc82f1cc25014070002a80c82f4ec1c014000ec2a80c8b10bc1c014070002a86842f0700501c002d82a80003223c1c014070002a70c81c1543d014070002a800032070070003a22c2a70c82f070050003b3d02a80c83c0700501c000e82a80c82f0700501c008b82a80c9352201c014070002a80002f0700501c360a8127000000bc1c014070001260c82f0700501c008b42a86c42f0700501c000ac2a8628320f01c014070002a8
  | 8, 1, 8 => 0xc82f0144201c0020c2a8334320bc1c01c000e82a8000b20bc1c01407000b670c82f07055014070d82a8000370bc1c014070002a7000320f01c014000ec2a77b8320bc1c014070002a80c82f07005108000ec2a82c8322201c014070002a80c83c0700501c0015c2a8000002201c014070001260002f0941c014070001270002f0700501c000481172c8320f02f0700501c0080c82f1cc1c08c070002a80c8888081c014070002a8
  | 8, 1, 9 => 0xc83c07005078070002a80bc1c01407000570a8128000320703f014070002a70c8880bc0501c0020c2a8000320bc1c014070d82a72c9ab0c82f0700501c0080bc1c1545f014070002a80c82f1cc1c01c000342a8334320700501c002082a80c93b0700501c000582a80bc1c01407260002d82a80c82f0700501c008142a80c82f3201c014070002a86d4320bc1c014070002a80c8880bc1c014000ec2a80bc1c014070003a0a8128
  | 8, 1, 10 => 0xc83c0bc25014070002a80c81c01407190002082a80c8ca2201c014070002a80c8d40bc1c014070002a80c82f07005000360ec2a8000322201c014070d82a70c82f0941c014070d82a80c81c01407398002082a80002f0705f014070002a70002f01407000830a8127000320bc1c014560002a70c81c0144201c000582a80c82f0711e014070002a80c8ca0bc1c014070002a80002f070050003b0a81270c82f07007398000e82a8
  | 8, 1, 11 => 0xc82f0700501c0015c2a80c88f0bc1c014070d82a80002f0702301407000127628322201c014070002a80c83c0700501c000ec2a80c82f1540501c0020c2a80c82f0700501c004642a80c83c3541c014070002a8000322c41c014070002a70001c01407000160a81270c82f07005914070002a80c82f8781c014070d82a80bc1c0141e01c000a81280c82f07055014000ec2a80ca330bc1c014070002a80c82f014070003620c2a8
  | 8, 1, 12 => 0xbc1c014070003b0a81283542f0700501c000a812800032070070003a2082a7000322201c014000ec2a70c82f1cc1c01c000e82a80c82f0941c014000ec2a80bc1c01407084000a81280c81c0141e230070002a80c8880700501c0015c2a80c81c1540501c000582a80c82f3e01c014070002a80ca460bc1c014070002a80017b0bc1c014070002a70c81c01407000160d82a8000320bc1c014000ec2a70002f4581c01407000127
  | 8, 1, 13 => 0x8e8320bc1c014070002a80c82f0701e198070002a80ca390bc1c014070002a80c82f07023014070d82a80c82f070070003a0a81280c83c2f01c014070002a80c8730700501c002082a868c2f0700501c000a8128000323281c014070002a70ca462201c014070002a80c82f0700501c0009c2a8000322200501c0020c2a70c82f07005158070002a80c82f07005078070002a80002f0700501c000341270c82f2801c67c0501c008
  | 8, 1, 14 => 0xc9a30bc1c014070002a86ada10bc1c014070002a80c82f0700501c0d0d82a80003223c1c014070d82a70c82f0700501c000ec2a8000000bc1c014070d81262f02f0700501c000a81280c82f0700501c0091c2a80c82f0700501c210002a8000320f025014070002a70c81c01407000820a81280c8250700501c000582a80c82f070230141e0002a80c8880700501c0009c2a8000323501c014070002a70c88807005078070002a8
  | 8, 1, 15 => 0xc82f070070003a6982a80c82f08c0501c0020c2a80002f0700501c000e8127685b10bc1c014070002a86d82f0700501c002d82a80c82f0700501c366682a80018a0bc1c01407000127000000dc2f0700501c0060c82f07023014000ec2a8334320f01c014070002a8684323f81c014070002a80c8880700501c000ec2a80c9ec0bc1c014070002a80c83c0bc1c01c000e82a80c8883541c014070002a80002f0700501c000a9ae7
  | 8, 2, 0 => 0xc82f0700501c360e82a80c82f1681c014070002a80c82f6d01c014070002a80002f0700501c00048147628320bc1c014070d82a80c82f014070000d20c2a8334320bc1c014070001280c8882f01c014070002a8000000bc0501c0020c1260c81c08c0501c000582a80c82f070050000d0ec2a80c82f0700501c003402a80c83c0700501c640002a8000000bc1c014000ec1260002f0700501c0015c127000320700501c0009c2a7
  | 8, 2, 1 => 0x320bc0501c3620c2a70c82f0700501c005a02a80c82f070050780015c2a80c82f0711e014000ec2a80c93b0700501c002082a80c82f0700501c0038c2a8000320bc1c014360ec2a70c82f0719b014070002a8000320f01c01c000e82a70c82f0700501c570d82a80c81c01407000160342a8000000700501c000581260c82f4ec1c01c000e82a80bc1c01407190000a81280c82f0705501c000342a80002f0700507807000127
  | 8, 2, 2 => 0xc82f070050003b4742a80c83c0700501c000a8128000320700501c160d82a771c320bc1c014070002a8001a30bc1c014070001270c82f070050003b0e82a80c82f07005078070d82a80002f070070003a0a81270c82f0700501dc50002a8628320bc1c014000ec2a80002f0700501c000ec1270003202c1c014070002a7000d50bc1c014070001270002f0700501c210001270c8880bc1c01c000e82a80c9110f01c014070002a8
  | 8, 2, 3 => 0x628320bc0501c0020c2a8
  | 9, 0, 0 => 0x320f01c014070002a70c82f07005108070002a80c82f4ec1c014070002a80c82f0700501c000a83086c4320bc1c014070002a86ac320bc1c014070002a80002f0700501c002d82a70c82f070053bc070002a80c83c0bc1c014070002a80c82f0700501c000a81280c82f0700501c000a8aa8000320700501c002082a70c82f1cc1c014070002a80c82f0719f014070002a8000320bc1c01c000e82a70c9b60bc1c014070002a8
  | 9, 0, 1 => 0x320bc1c014000ec2a70c82f0700501c0015c2a80c82f0700501c000e82a8628320bc1c014070002a8000320bc1c014070d82a70c82f0700501c000342a82c8320bc1c014070002a8000000bc1c014070001260c82f07023014070002a8000322201c014070002a70c82f0941c014070002a8000320bc1c014070002a70c82f07055014070002a80c82f0700501c000d82a80002f0700501c000a81270c8880bc1c014070002a8
  | 9, 0, 2 => 0xc82f0700501c640002a80c8bc0bc1c014070002a80c82f0700501c000ec2a80c8d50bc1c014070002a8000320700501c000582a70c82f07005078070002a8000320bc0501c0020c2a7
  | 10, 0, 0 => 0x320bc1c014070002a7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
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
  | 0, 0 => 0xabaaf88fb31f7a3ecc7de9ed9ef2a6af3b86670cae199c32b19319734cca74f169e5d3c5a7979cb9cbedf9ad5b76b4d56ddad353db39affffff7adef5f5eb7bd7d73773efffffff9e6f3cbe79bcf2f397396aeabe23ecc79a8fb31e6a7b6734a9abcef1bde3ebc6f78fae6ee7d
  | 0, 1 => 0xfffffff3cde603cf37980e72e407fffffffffff35fffffcd7fffe69104485431286550c4a1958c98cbbbefde441088011042200000000f6fcd6fdfffa6bf7ffe9affffcd7fffffd7ddafbd5f76bef4f6cf7b34cca54b1296552c4a5958c98cbfffffffffffcd7fffff35ffff9a
  | 0, 2 => 0xff3f7bff21fe2bfc87f8afc8fc52a60423c6f0020f1bc00839b8043ffffffcf379e5f3cde7979cb9cb9a6652040008001000200000000f6fdf7fdfffbfff7ffeffffffffffffff910422004410880000000153579c802100020084000000001fffffffffffffffffffffffffff
  | 0, 3 => 0xfffefe2208440088211000000007ffffffffffffffffffffffffffffffffcaa6955c2a9a55704944b9e478a5fa43f457e90fd15f91f8addf3ad7ade0441eb7811073700855d57c0100020004000800000003fffffebeed7deafbb5f7a7b67bdedf9ac401080010042000000000
  | 0, 4 => 0x54d1a578dea1d5e37a87573763afffbf79104220044108800000003dbf7dff7ffefffdfffbfffffffea9abcef1bde3ebc6f78fae6ee7defbbf9dff7bfff7fdefffffffffeef1567def83a9f7be0ea7bbc353fffffdeb7bd7d7adef5f5cddcfb4551a11b6634d46d98d353db39a
  | 0, 5 => 0xffc084fffe0043fff8010fff0082a6af3d294a5054a52941464460bdbf7dff7ffefffdfffbffffffff9a6652a5894b2e9e2d3cac64c6554d5e720084001e37bc7d0000007ffffffffffffe44108800000003ff0211eb780107ade0041cdc021fffffe441088057ddaf34000000
  | 0, 6 => 0xddf7bbff77deeffffffffd5950c439087050e421c1464460bdbf7dff7ffefffdfffa6bffff355755f11f663cd47d98f353db39afffcd62208400088210000000007fffff91042201fffffff8000003dbf35bf7ffe9aadbb5a6a7b67355755f11f663ef01000200000000
  | 0, 7 => 0xddf3adfbdfa7d7ef7e9f5f77e7affffffb96672cae599cb2b193197770213ef78010fbde0043ddc021fff9adfffff4d7ffffd35ffff9a545507704ce085c13382161261099666b161d2c345874b0d0c68c6aaeabe23ecc7de8fb31e6a7b6735edfbeffbfff7ffefffdffffffff
  | 0, 8 => 0xddf7eff3cde797cf379e5e72e72d5d57c47d98fbd1f663ef4f6cf7953579de37bc7d70cce1958c98cbfffdfdfffffef11042200000000090329020005940800165000032e6999481000201a78b4f2800000153579dc33386578def1f58c98cbfffffee599cb291042200000000
  | 0, 9 => 0xa2a8f08db31b7a36cc6de9ed9ef2a6a633c6f7830f1bde0c39bb860240820080010002000400000000cc3262a9c9533aa7254ced74d67ffffff2a9a557088211000000007b7e6b10042001fbfff4d0000002aeabe23ecc79a8fb31f7a7b6735edf9adfbfeb4d7efffd35fff39a
  | 0, 10 => 0x80e008921170224845c12512e77ddfceffbdfffbfef7fffffffff77dfbfef7fdfdfbdff7f7ddfdfb5751a11f6634d47d98d353db39afffefe22084400882110000000055959cc39087cf0e421f3c64479fcbf35bf4efe9afd3bfa6bf37f35fffffe441088011042200000000
  | 0, 11 => 0xddf7ef22084403ef7fdfd0000007b7efbfefffd35fbfff4d7fffe6aaeabe149129215244a485849843edf9adfbfeb4d7effad35fff39afffefeffffff7bfffffdeffffef7b1eb9fef2fddffbcbf77ffd7fbeaca8621c8438287210e0a322305fffffe441088079e6f300000000
  | 0, 12 => 0xffffffafbb5e6abeed79a9ed9cd669994e9e2d3cba78b4f2f397394030210037807500de01d40dc0eb12445107020e241c083890c10c4f6fcd6fdfffa6bf7ffe9affffcd66999487190e341c6438d0c68c6bfffffc882110022084400000001edf9edfbfff6f7efffdbdffffde
  | 0, 13 => 0xefbbf9dff7bfff7fdeffffffffff91e297e90fd15fa43f457e47e2bfffffc882110022084400000001886001a38b44068e2d101ce5c80ffc084afba0042bee80109ed008791e295690ad155a42b454e44e2950558de313c6d78c4f1b5cc9cdbffe75af5bd4babd6f52eae6ec75
  | 0, 14 => 0xfffcd6fffffa6bffffe9affffcd7ffe6b57ddad355f76b4d4f6ce6a6598ba8e251c4a3894712182188a9abce5134a2e144d28b824a25cff3f7bffe5ffbfff97fefffaff7fffffff9e6f3cbe79bcf2f397397fcfdefff97fefffe5ffbffebfdf5755f11f663ef47d98fbd3db3de
  | 0, 15 => 0xfffcd6fffffa6bffffe9affffcd2a6af3bc6f70eaf1bdc3ab9bb1d7ffceb48820100220804000000000101c0112422e044908b824a25cff7f1ff76dee8fddb7ba3edaed180000006190c34186430d0c68c6bdbf35bf7ffe9afdfffa6bffff35fffffffffffcd7fffff35ffff9a
  | 1, 0 => 0xcd3329d3c404034f169e5e720006efbf7fdeffbfa44108800000000cb3358b0e961a2c3a5868634635ffe75bfffc0887fffd3ebffe0100dc3ad02de05d40b7817503703a801fbd8000ffde0003ff78007fbf77dfbfef7fdfdfbdff7f7ddfdfa120410040008001000200000000
  | 1, 1 => 0xffea9cffff0e4bfffc392fff8c97ffe6b7fddfd35ff77f4d7f6fe6bfffffc8821100fffffffc000001ff8109fffc0087fff0021ffe01032c0842c3a0040b0e801018d00806e1d6816f02ea05340aa0128153fffffc882110072cce594000001ffe75bffff4faffffd3ebfffcf5
  | 1, 2 => 0xf23c52fd215a2bf487e8afc89c5791e297e90fd155a42b454e44e2bffceb7fffe990ffffa643fff921ffe75b5f760ea57dd83a93db0d40000000000000377deeff0000007b1ea9feb2fd57facbf55fed7eafffceb7fffa975ffffa7d7ffd8ebff81095f7400857dd00213da010
  | 1, 3 => 0xdc3ad02de05d40b7817503703afffffff9e6f301ffffffff397203cbf35bf4efe9afd3bfa6bf37f359a6653a78b4f281000200000000cd3329d3c5a7954b12965632632ffe0427fff8525fffc0087ffc649530211e37801078de0041cdc021fffffffffffffbd6f7afae6ee7d
  | 1, 4 => 0xffe28cffff0643fffc190fff8487ffffff9e6f3ca44108800000000cb335ab4ed69a2c3a586a7367355755f11f663ef47d98f353db39affc0847ade0043fff80107370087ffe6b57ddad35fffff4d4f6ce6bfff35bffffe9afffffa6bffff35fffffffffffffff94ff15f91f8a
  | 1, 5 => 0xfff3ad7adea5d7fffe9f573763affe0427fff0021f7bc0087bb804153579de37b87578def1f5cdd8ea4418a40840b0502102c1411030acd3329d301a6034c06980e40e402a6af3bc6f78fa40108000000003fffffc88211002a9a5570000001fffffee499c9091042200000000
  | 1, 6 => 0xfffffffffffffc8821100ffffff8000006efbddfe00000007fffffc00fdec0007fef00015f3800279c6599ac5034a0c140d283020a218fffcd6fffffa6bffffe9affffcd00000000000001bbef77ffffffffff8ab3fffc1d4ffff0753ffe1a9fffffe441088079e6f3ca000000
  | 1, 7 => 0xf6c084fdfe0043f7f8010fff0087ffe6b11042001fffff4d0000002aeabe23ecc79a8fb31f7a7b6735ffd5f9fffe3ef7fff8fbdfff3decd3329d7e5af9f4f169e5efaef3f91e297eb2fd57fa43f457ed7ead53579de37bc7d78def1f5cddcfbff8109fffe1497fff8525fff192
  | 1, 8 => 0xcd3329d3c5a7974f169e5e72e72e69994e9e2d3cba78b4f2b19319734cca74f12965d3c5a7979c98cbffe75bffff4faffffd3ebfffcf5ffffff22084401eb7bd7d000000000ea980007c560001f158003cafff0210aa68010fffe0040494021fffffffffffffffffff35ffff9a
  | 1, 9 => 0xfffffffffffffffffff9affffcd7b7e6b7efffd3440108000000003ffffffcf379e5ffffffff9cb9ca000001aacb551eab2d547db5da3ffc084fffe0043fff8010fff0087ffffffffffffffffffffffffffc003148000160a00005828000615edfbeffbfff7ffe94fd15f91f8a
  | 1, 10 => 0x19666b161d2c345034a0c0828863ff579ffffbc7dfffef1f7ffdcfbffa34bfffd43affff50ebffec75fffefe22084403fffffde0000007ffddeffffd7efffff5fbffff7df34c0034f16880d3c5a2039cb901fffffffffffffb96672cac64c65
  | 1, 11 => 0xffc084fffe0043fffe8f5fffe7affffffd7ddaf35fffffffcf6ce68000ca40000165000005940000cbff8109ffff47affffd1ebfffcf5104406200840008021000000000791e295690ad155a42b454e44e2bfffffebeed7de22084400000001fffffe441088057ddafbc000000
  | 1, 12 => 0xddc084fbde0041eb7801073700855d57c010002011f663ef0000003ffceb7fffe9f5ffff0753ffe1a95755f11f663ef47d98fbd3db3deab2a1887210e0a1c843828c88c17fffffbd6f7afaf5bdebeb9bb9f7ff0213fffa831fffea0c7ffd8635755f11f663ef47d98fbd3db3de
  | 1, 13 => 0xfffffffffffffebeed7de9ed9ef7ff9d6ffffd3ebffff4faffff3d7ffeff7fffefffffffbfffffffff5745511f660ea47d983a93db0d4003f7b0000f5b40003d6d000736f91e295690ad15fa43f454e44e2bc8f14bf487e8afd21fa2bf23f15fffffe44108807ffffffe000000
  | 1, 14 => 0xffffff2e3a5c68b8e971a18d18d7fff6f7fffff35fffffcd7fffe6953579de37bc7d78def1f5cddcfaa8aa0ee099c10b8267042c24c21dd772f2208440088211000000007fe0427fff0020f5bc00839b804153579de37bc7d78dee1d5cdd8ebffe75bffff4fa91040200000000
  | 1, 15 => 0xcd33290e321c6b4f169e518d18d7fe04257dd0021fffc0084f6804334cca74f169e552c4a5958c98cbff9129fffc1097fff0425ffe112ffea9cfffe0443fffc392fff0087fe8c2ffff5063fffd418fffb0c7ffceb7fffe9f5fbdfa7d7ddf9ebecfaaffadbf55feb6fd57fb5fab
  | 2, 0 => 0xffffff724ce485c933921612610aa2a839004200040108000000003ff0213fff8010fffe0043ffc0201385180434088010d022000a010ddf3adfbdfa7d5eb7811073700800000028225042a089410b093087ffceb7fffe9f5ffffa7d7fff9eb9a6653afcb5f3ebf2d7cfdf5de7
  | 2, 1 => 0xc52000058280007eef000ff7ffe0427fff00215f740084f6804000558c0003c6d0000f1b4001cdbfffbeffffff7ffffffdffffffff2208100420080810802020880812a2a93b86670cae199c32b193197c8f14ab48568afd21fa2a722715fffffe44108807f94ff14000000
  | 2, 2 => 0xffc084fffe0041eb780107370087fffffff94ff15fe53fc57e47e2b34cca74f169e5d3c5a7979cb9cbbb8108f5bc0083d6f0020e6e010fffffffffffe6888211000000007fe0427fff0021fffc0087ff8043fffbfbfffffdeffffff7bffffbdfff9acf5bde0c7ffffd34e6ee18
  | 2, 3 => 0x3f7b00015f3800057ce0009e76ebb97f9e6f3cbe79bcf2f39739510440541128215044a085849842a9abcf4a529413c6f78fb19118232ccd62c3a5868b0e961a18d18d7fffff9104220044108800000000000000000000000000000000001e478a5fa43f457e90fd15f91f8a
  | 2, 4 => 0xffc084fbde0043ef78010f770087ff9d6ffff0221fffc0887ff8043ffceb6beec1d4ffffa7d67b61a820880c401080010042000000000ffea9cffff0e4bfffc392fff8c900172d0000af140002bc50004e28370eb40a68154029a05500940a8007ae60003f778000fdde001fef
  | 2, 5 => 0xf6fdf7fd29fa2bf4a7e8afc8fc50006290000fdde0003f778007fbeaeabe23ecc7de8fb31f7a7b67bca9a34af1bd43abc6f0020e6e010fff3adffffa643fffe9f5fffe487fffff91042201fffffff800000334cca74f169e5d3c5a7979cb9cbff8109fffc0087fff0021ffe010
  | 2, 6 => 0xffc084fffe0043fff8010fff0087fe0427fff0021fffc0087ff8043ffdfbfffffdfdfffff7f7fffdfbff8109fffc0087fff0020e6e010fffffffffffe6bfffffffffffcd621890e8e2d1cba38b472f3973940004840000065000001940000cb9a6653a78b4f2e9e2d3cbce5ce5
  | 2, 7 => 0xf23c52fd21fa2bf487e8afc8fc5669994a96252caa5894b2b193197ff0213fff80102a9a0040494021ff8109fffc0087fff0021ffe010fbbefaffb3ff7bfecffdefedfef2a60523c6f00a8f1bc02a39b8152aeabe23ecc7de8fb31f7a7b67bc006ed60003ef68000fbda001eed
  | 2, 8 => 0xabaaf88f211e2a3c8478a9c89c50000006efbddffbbef77ffffffffc8f14bf48568afd215a2bf22714007ef60003ff780007ada000e6dffc084fffe0043fff80109ed0087ff9d6ffffd3ebfffc0887ff8043ffceb7ef7e9f5fbdfa7d7ddf9ebe478a5facbf55feb2fd57fb5fab
  | 2, 9 => 0xfffdf7fffffbffffffefffffffffffffffffffffffffffffffffffeaeabe02a4855c0a9215704944b99a6ed7a78bef6e9e2fbdbce5eedf23c52fd21fa2bf487e8afc8fc57fe1467fff0221fffc0887ff8043c8f5cff487eeffd21fbbff23fdf9a6653a78b4f2e9e2d3cbce5ce5
  | 2, 10 => 0xffc0842a9a0040aa68010125008791e297e90fd15fa43f457e47e2bff0213fff8010fffe0043ffc021ffe559ffff4ea7fffd3a9fffcd4cd3329d3c5a7974f169e5e72e72ffffffd394a7054e529c1464460aaca8600800100020004000000019a6653a78808069e20201ce4000
  | 2, 11 => 0xab2e5a87215e2a1c8578a8c89c5669994e9e252cba7894b2f393197ffdfbfffffdfd22084400000001fffffe4410880171d2e34000000ffc084afba0043fff80109ed0087b7efbfefffd35fbfff7fffffe6bfff35bffffe9aafbb5a6a7b6734000001b3af67eecebd9fbeefefd
  | 2, 12 => 0xf6f1a5fdffa3d7f7fe8f5fffe7affe0427fff5063fffc0087ffb0c7c8f14bf487e8afd21fa2bf23f15ffd5f9fffe3ef7fff8fbdfff3de54d5e7289a5171e37bc7d12512e7ff8d2ffffd1ebffff47affff3d40302100068010001a0040014021fffffe45108a211442288040044
  | 2, 13 => 0xcd2228d3c507134f141c4e7286255d57c47d98fbca489490b09308736cfa76f5edfddbd7b7f7ddfdfbfffffee499c90b9267242c24c21fffcd6fffffa6bffffe9affffcd7fe0423d6f0020f5bc00839b8040001108000140800005020000411fefe3feedbdd1fbb6f747db5da3
  | 2, 14 => 0x54d5e778def1f5e37bc7d73773effe0427fff0021fffc0087ff8043ffceb7fffa975fffea5d7ffd8eb9a6653a78b4f2e9e2d3cbce5ce5ffffff26284c0898a13020880817ffe6b7ffffd35fffff4d7fffe6bfff35bfeefe9afffffa6bfb7f35e478e5fb43f677ed0fd9dfd1fce
  | 2, 15 => 0xf23c52fd21fa2bf487e8a9c89c57ffe6b3d6f7830f5bde0c39bb863ffaa73fff8110fffe0443ffc0200000011a6634d46998d3539b39affffff2a9a5573fffffff12512e669994e9e2d3cba78b4f2f397394000002148428285210a0a322305ffffff5f76bef57ddafbd3db3de
  | 3, 0 => 0xfffefeffffff7bfffffdeffffef7fffffffffff35fffffcd7fffe6800000141128215044a0858498435654f11f423e747d08f9d3d13ce003f7b0001ffbc0007fef000ff7886042140d00205034008082804377d31bef7fc98fbdff263ddfd31ffe75bffff4faffffd3ebfffcf5
  | 3, 1 => 0x4491e158d6b1f5635ac7d73773eaa6af3b8267042e099c10b093085534695e37801078de0041cdc021ffe75bffff4faffffd3ebfffcf5f23c52fd21fa2bf487e8afc8fc57ffffffffffffffffffff8000003770213ef78010fbde0043ddc021ffe75bffff4faffffd3ebfffcf5
  | 3, 2 => 0xffc084ffba0043fee8010fed0087ff9d6ffff83a9fffe0ea7ffc353c8f14bf487e8afd21fa2bf23f146599ad5a76b4d569dad3539b39a32ccd62c3a5868b0e961a18d18d795e797ed9fdbdfb67f6f7f6ff7bff0293fff8054fffe0153ffc0a9ff8109fffc0087fff0021ffe010
  | 3, 3 => 0xffffffffffffffcf379e5e72e72f7ddfce9e2d3cbbfef7fff397397ff579ffffbc7dfffef1f7ffdcfbffffffffffcfafffff3ebfffcf5ef3b39d7e5af9f5f96be7efaef3c491044180830106020c042042033444874f12865d3c4a1979c98cbff8109fffc0087fdd0021fda010
  | 3, 4 => 0xffffff7adef5f48821100000000086263140d28305034a0c0828863ffffffffffffffffffe6bffff35fffffe44108807fffff34000000fffffffffe4443fff9110fff0087ffffffffffffffffffffffffffffffffebeed7defffffffe7b67bdff8109fffc0087fff8525fff192
  | 3, 5 => 0xf6fdf7fd29fa2bf7ffefffc8fc50000006efbddfe00000000000003fffffc8821100fffffffffffffe007ef60002be70000ffde0013ceffffffff29fe2bffffffffc8fc57feaf3ffff2021fffc8087ff8043fffffffffffff22084400000001fffffe44108807ffffffe001fef
  | 3, 6 => 0xffffff22084403fffffff8c88c17ffffffffffffffffc8887ff8043fffffdc933921fffffffd849843ffffffffffffffffffffffffffffffffffffffffc882110000000055d57c05490ab91f663ef0928973fffffdeb7bd7dfffffffdcddcfbfffffffffffffffffffffffffff
  | 3, 7 => 0xab2a18020004021c843820000006ebb97f9e6f3ca44108800000003ffffffffff9f5fffffffffff9ea00000000000006efbddffce5ce554d5e77808f021e37bc7d7007047ffffffffffffee499c90b093087fffffe8e251c4fffffffe182189fffffffffffffd7ddafbd3db3de
  | 3, 8 => 0xfffffffffffffffffffff9ed9ef7fffff91042201fffc8880000002268ba22e4c5dc8b9317725965b95755f11f663ef47908f1539138a000000ddf7bbfc00000009ed9ef7ffffffffff3ea4410880000000153579de37901078def1f5cdc021fffffffffffff954d2ab824a25c
  | 3, 9 => 0xffffff22084403fffffff73773efddf7d7f90ff15fe43fc57e47e2bfffffc8821100fffffffc000000002a060001c1080007042000c21ffffffff29fe2888211000000006efbf7bd6f7afbf7bfefeb9bb9f7fffffcb8e971afffffffc6346340000011a6634d0000000139b39a
  | 3, 10 => 0xffbffbfff7ffffffdffffffffffffffffbd6f7afbfffffffb9bb9f400000236cc6de8db31b7a7b67bc0000011b6636f000000013db3decd3329d3c5a7974c06980e40e407fffffbd6f7afbfffffffb9bb9f734cca74f169e5d3c404039c8000a9abcef1bde3e944d28b824a25c
  | 3, 11 => 0xddf7bbfc0000000fff008000000000000010a42141464460b77dfbfcf379e5fbdff7f79cb9ca00000000000000000ddde001fef00000058d6b1f5635ac7d73773efffffffffffffffffffffffffffc00000347168e5d1c5a3979cb9cbfffffffffc88811042200000000
  | 3, 12 => 0xfbbefaff21fe2bfecffdefc8fc57ffbf791042201ffffefe8000003fffffe9ca538222084400000001fffffffffffff971d2e3431a31aabaaf8838107123ecc7de8608627fffffffffffff4e529c1464460aaca8621c8438202000400000000000000186430d0000000031a31a
  | 3, 13 => 0x32ccd62008400080210000000007fffffffffff35fffffffffffe6bfffffffff9110ffffffffffc021ffab0ffffdc18ffff7063ffec31ffffff22084403fffffff9ed9ef7ffffffffffffe441088039bb9f40302100068010001a00400140219a665307020e269e2d3cb0c10c4
  | 3, 14 => 0xfffffffffffffebeed7de9ed9ef7fffffffff7afbfffdebefffb9f400000000000005044a08584984200000000037778000ddde001fef000000ddf7bbfc000000073773e8000002822504200000003093087ffffffffffffffffef5f7ffdcfbbbefdff7bfefefdeffbfbeefefd
  | 3, 15 => 0xff3f7bffe5ffbffc87f8afc8fc500000000000000b1ad63eb9bb9f724c8a34e069c4d381a7139839895755f11f663ef47d902213da010000000000000035596aa3edaed1ffff7f7fffffbc44108800000003fffffffeeffdeffbbff7bfb7fbdfffffffffffffffffffffffffff
  | 4, 0 => 0xffffffffffffffffffffffffffffd9f3d7fd0ff9dff43fe77f47f388a234030c861a0c321868634635ffd5f9fffe3ef7fff0221ffe010ffffffffffffffef7fdfdf77f7efff9d691040201ffff4fa8000003fffffffeeffdefffffffffb7fbdffffffffdbff7ffffffffff5fef
  | 4, 1 => 0xf23c52fd21fa2bf597eabfdafd5ffffffffffafbdfffebef7ffcf7bfffffffffffffffffffff9cb9cbffffffffffffffffffffff91f8a54550720084001c1338210000007ffffffffffffe4c50981044040bffffffffffffffffffffffffffffffffffffffff9104220006e075
  | 4, 2 => 0xabaaf88f211e2a3ecc7de9c89c57fffffffffafbdffffffffffcf7bbeefe63ecc7dedff7bffe7b67bdfffffee599cb2fffffffec64c65ffffffa38947128e251c48608627ffe6b7ffffd3444108000000000370eb40a6815402de05d40940a99a665307020e241c083890c10c4
  | 4, 3 => 0xddf7bbfc0000000fc8fc57d9f2d7f90ff15fe43fc57e47e281104140130021004c0084048043fffffee499c909104220000000032ccd62c3a58688021000000000669994e9e2d3cbafcb5f3f7d779ffffffffffffff22084400634635fffffffffffff91042200c24c21
  | 4, 4 => 0x5094e27892f171e24bc5c72572e55d57c41c0838907020e24304313fffffffffff9affffffffffff34a9abcef1bc8083c6f2020e6e010fffffffffffffffffffffffffffaa6af3bc047810f011e043803822ae03823ec845c8fb211727b44b8000001b3af67e80000001eefefd
  | 4, 5 => 0x20008001100200044020022000000006b00ea000000001b81d400a860000438200010e08002305ffabcffffc8087fff78fbffe01054c0e478de1171e37845c73712e7ffffffffffffffffffffb9bb9f7beefe63ecc7de8fb31f7a7b67bddf77f3a78b4f2e9e2d3cbce5ce5
  | 4, 6 => 0xddf7bbfc0000000ffffffffffffffffffffffffffffffffff77dfbdeb7bd7d7adef5f5cddcfbffffffffdbff7fff6ffdfff5fefffc0e4fffe1173fff845cfff12e7ff57e7fff0221fffc0887ff8042aeabe23ec81108fb204427b4021fffffffffffff91042201ce5ce5
  | 4, 7 => 0xfffffffffffffe8e251c48608627ffffffffffffee499c90b093087beefe77fdefffd3c5a7979cb9ca00000001ac03a806b00ea06e0750000000000000347168e5e72e72ffffffffffffffffffffffff8043ffffffffffffffffffffffffffffffffff7bfefefdeffbfbeefefd
  | 4, 8 => 0xabaaf88fb31f782a4855c12512e7fffffffffffffffffcfaffff3d7fffffebeed7defffffffe7b67bdfffffffffffffffffffffffffff0000000000000236cc6de9ed9ef2a6af3bc6f78faf1bc80839b804153579de37bc7d7808f021c01c10000000b1ad63e80000000e6ee7d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x380f803b007780ec01de06c06f000073800000000000000000000330cc030f061e0c3c187831c31c1e078000000000000000000000000380ff380e7074e039c1d30330efe1f8061e0c3c187830f063863800e03e00000000000000000000000001ce701ce0e9c07383a60661d
  | 0, 1 => 0xffffffc00180030006000c00c007ffffffe07fc01f81ff007c1fc000000000000000000000000000019867ce000000000000000000000f03c00fc0ff803f03fe00f83f8001c07f81d803bc07600ef036037b30cc00000000000000000000001f87e01f81ff007e07fc01f07f00
  | 0, 2 => 0xfc3f00fc01f803f007e00f80f800000001c070000701c0001818003ffffff0f061e0c3c187831c31c1986600000000000000000000000000000380e7000e039c003033007fffff800000000000000000000000039c000000000000000000001f87e01ff9fff07fe7ffc1fe7fe0
  | 0, 3 => 0xf3bcf800000000000000000000001c07f9ddf3bbe777ceef9b79b7ffffffc000001c00000070000039e07801f803f007e00fc01f01f00cc3300380e0000e03800030300001c07c0000000000000000000003fffffc0ec01de03b007781b01bde07800000000000000000000000
  | 0, 4 => 0x380e0000e0380003030007ff9f38000000000000000000003c0f39ff03fe1dfc0ff877e0fe3a000000701ce001c073800606600cfb3f8c3f187fb0fc61fec7cc7f0000001dc70380771c0e01b18303fffffce039c1d380e7074c0cc3a000000000000000000000000000
  | 0, 5 => 0xffc000fffe0003fff8000fff000000073e3f8c7c58fe31f167e678800039ce039c1d380e7074c0cc3b986600000000061e0c3c00000000000e700000000e039c1d0000007ffffffffffffe00000000000003ff0000e038000380e0000c0c001fffffe000000000000000000000
  | 0, 6 => 0xfffffffffffffffffffffffff8c63f8c7c58fe31f167e678bc0f003f03fe00fc0ff803e0fe000701f0076000001d800000d8000fffc000000000000000000000007fffff80000001fffffff8000003c0f003f03fe00000000000000000701f007600ef00000000000000
  | 0, 7 => 0xcc3300fbcf8783ef3e1e0f73c707fffff8000000000000000000003300003ef38000fbce0003dcc001fff801fffff007ffffc01ffff00fc7f07fc4ff887f13fe21f93f9099e67f9e1f3c3e787cf0f9c79c7c0e03e00ec01de00000000000001e07801f81ff007e07fc01f07f00
  | 0, 8 => 0xcc33e7c3c187830f061e0c70c7001c00001d8038007600e0036030000039ce039c1d00000000000001e779f1ff7ffef000000000000000fc3ff03f007fc0fc01ff07c07fe619800000000187830f0000000000039c0000000380e7074000001fffffe000000000000000000000
  | 0, 9 => 0xe000000070000001c00000e0000001c073800701ce0018198003f0c600fc01e203f007881f01c4679830086010102180404118102ffffff000000700000000000000781e0000000001f81ff0000000000e03e0000000003b00778000001e07800701c0007e07fc00606000
  | 0, 10 => 0xe000000070000001c00000e01c07c01d803bc07600ef036037b30cf9fef3fdfdfbcff7f7dcfdfa070000076000001d800000d8000fffcf80000000000000000000007fffffe3f8c7ff8fe31ffe7e67ffc0f003f03fe00fc0ff803e0fe01fffe00000000000000000000000
  | 0, 11 => 0xcc33e700000003ef3fdfd000000781e007e07fc01f81ff007c1fc000e03e3f13fe21fc4ff887e4fe43e07800701c0001c070000606000f3bcf8ffbfff7bfefffdefeffef781e007e00fc01f803f007c07c03ffffff1fc63ffc7f18fff3f33fffffffe00000006000c000000000
  | 0, 12 => 0xffffff00000000000000000000000000001c0038007000e003003000f03fc0ff81ff03fe07fc1fc1fe00000007000e001c003800c00c0fc7c00fc4ff803f13fe00f93f806619801e1f3c3e787cf0f9c79c7c0e03fc000000000000000000001e07801f81ff007e07fc01f07f00
  | 0, 13 => 0xcc3300c3c187830f061e0c70c700000001c0038007000e001801803f0fc0000000000000000000000180600180030006000c001801800ffc00003b000000ec000006c000781e000000000000000000000000000000e001c0038007000c00c01ffe600701c0001c070000606000
  | 0, 14 => 0xfc3c00fc0ff803f03fe00f83f807ffe0001d8000007600000360000c1301cfe39fc13f8e7f04f8cf820001ce000000e0000003800001cfc3f00ffc1ff83ff07fe0ff0ff07fffffe000c00180030006006003f0fc03f007e00fc01f803e03e0000000007000e001c003800c00c0
  | 0, 15 => 0x380003bbe7000eef9c0036f3000000739c070000701c0001818003ffcc00000000000000000000001f8ffc1888311e6220c47992193c03801f3bbe770ceef9dc336f3618000001e1f3c3e787cf0f9c79c7c000000e039c00380e7000c0cc01fffe01fffff007ffffc01ffff00
  | 1, 0 => 0xcc3300c3c000030f061e0c700006619f3fde7fbfa00000000000000cf3000f0f9e003c3e7800e3ce01ffe601fffc0007fffc3c1ffe0000fc3ff03fe07fc0ff81ff07f07f801fff8000fffe0003fff8007fff30cc03ef3fde0fbcff783dcfdc01f87fe07e00ff81f803fe0f80ff
  | 1, 1 => 0xffff18ffff8f8bfffe3e2fffcf17ffe007fd8fc01ff63f007f67c000e03fc00000003bbe777c000000070000777c0001ddf00006de00033c0003c3e0000f0f800038f00007e1ff81ff03fe07600ef036037bfffffc000000000000000000001ffe601ffff0f07fffc3c1fff8e0
  | 1, 2 => 0xf03c00fc000003f007e00f80000781e007e00fc0000000000000003ffcc03fffe000ffff8003fff001ffe60007600e001d803800d80c000000000000003fffffff0000007e1f807e20fc41f883f107c87c83ffcc03fff8000ffff8783ffc000070000076000001d800000d8000
  | 1, 3 => 0x380ff03be077c0ef81df06f06fffffffe000c001fffffffe006003cff003f0ffe00fc3ff803e3fe0198660187830f000000000000000cc3300c3c1878000000000000007fe0007fffc7c5fffc0007ffe78bf10003f138000fc4e0003e4c001fffffffffffff9c07383a60661d
  | 1, 4 => 0xfff300ffff8783fffe1e0fffc707fffffe1e0c3c000000000000000cf33fffffffff3c3e787ffffffe0701f007600ef01d800000d8000ffc000380e0003fff80003030007ffe0001d80001fffff000360003cef003feffe00ffbff803fbfe01ffffffffffffffe00fc01f01f00
  | 1, 5 => 0xfff300380e0003fffe1e03030007fe0007fff0001f79c0007b9800000039ce038000380e7074c0c0006799fe0860f0f82183c3e11871fcc3300c00180030006000c00c000000739c07383a00000000000003fffffc000000000000070000001ffffff808301000000000000000
  | 1, 6 => 0xfffffffffffffc0000000ffffff8000007ffffffe00000007fffffc00fffc0007fff000007780001bc6799fe701ce0e9c07383a60661dfffc00fc0ff803f03fe00f83f8000000000000001ffffffffffffffff0003fff81c0fffe0703ffc181fffffe000000061e0c3c0000000
  | 1, 7 => 0xf00000fc0e0003f038000f830007ffe0000000001fffff0000000000e03e00ec000003b007781b0001ff81f1fffc0ef7fff03bdffe0decc3300c7f18f8b0f061e0cfccf1781e007e27fc43f803f007c9fc8400039c000001c380e7074000039ff8001ffff1f17fffc7c5fff9e2
  | 1, 8 => 0xcc3300c3c187830006000c00c0066198061e0c3c187830f0000000330cc030f00000c3c187831c0001ffe601ffff0f061f8c3c18f98e0ffffff00000000e039c1d000000001fff8000fc7e0003f1f8007cffff00000000000fffe0000000001fffe01ffffff07ffffc01ffff00
  | 1, 9 => 0xfffffffffffffff03fe00f83f80781e007e07fc0000000000000003ffffff0f061e0ffffffff1c31c0000001ffffff1ffffffc7ffffe3ffc0003bbe0000eef800036f0007fff807fffffc1ffffff07ffff800033fc0001e1f0000787c000e3fe079cff81ff0efe00fc01f01f00
  | 1, 10 => 0xff0000007c000001f00000f99e67f9e1f3c3e701ce0e9819877ff039ffff9c1dfffe7077ffcc3bff8001fffc0007fff0001ffe000fffcf800000003fffffde0000007fff8c7fffc7c5ffff1f17ffe78b30c0030f06000c3c180031c3001fffffffffffff80000000000000
  | 1, 11 => 0xffc000fffe0003fffe1e0fffc707fffff80000001fffffff8000000000ffc00001ff000007fc0001ffff8001ffff0f07fffc3c1fff8e0fc7f07fc4ff887f13fe21f93f908000000000000000000000000003fffffc0ec01de00000000000001fffffe000000001d803bc000000
  | 1, 12 => 0xcc0000fbce0000e03800030300001c07c0000000007600ef0000003ffcc03fffe1e0fffe0703ffc181fffff18fe31ff63f8c7fd9f99fe03801803b007080ec01c206c0617fffff80000038000000e0000073ff0003ffffe21fffff887fffe420001c007000ee01c003b80c00dc
  | 1, 13 => 0xfffffffffffffc0ec01de06c06f67d9807dffc3c1f7ff0f07bfe383ffcfe3fffe1feffff87fbfff1fc07000007600e001d803800d80c0003fff000070740001c1d00030e800000000000007000e000000003c0f0030006000c0018003003001fffe0000000007fffffc0000000
  | 1, 14 => 0xffffff0030007800c001e00c00f7fff8c7fffffc5ffffff17ffff8bf1ff9ff13fe3dfc4ff8f7e4fe7a00000e701ce009c073802606601fc7f070000000000000000000007fe0007fff0000701c000181800000039ce039c1d380e0000c0c001ffe601ffff0f000000000000000
  | 1, 15 => 0xcc33003c3e787f0f061e038f38fffe00001d80001fffc00003600000000000e001c000000000000001ff9831fffc1017fff0405ffe102ffff18fffe0003fffe3e2fff0007ff9807fffc041ffff0107ffe083ffcc03fffe1e0fbcf8783dcf1c1f8fe0ff89ff10fe27fc43f27f21
  | 2, 0 => 0xfffffffc4ff887f13fe21f93f90fe3f838000000000000000000003ff00030fc0000c3f000031f00001f87fe07fc0ff81ff03fe0fe0ffcc3300fbcf8780e0380003030007e3f807e27fc43f89ff10fc9fc87ff0003fff81c0fffe0703ffc1819866018fe31f163f8c7c59f99e2
  | 2, 1 => 0xcff0000787c0007fff000fffffe0007fff00000760000036000000039c0001c1d00007074000c3bfff801fffff007ffffc01ffff0033cc180430080810c020208c0817e3f83fe27fc43f89ff10fc9fc87c0f0000000000fc01f800000001fffffe00000007e00fc00000000
  | 2, 2 => 0x380003bbe0000e0380003030007ffffffe00fc01f803f007c07c0330cc000e001c0c3c18780180181980000701c0001c070000606000fffffffc0ff80000000000000007fe0007e070001f81c0007c18003fff3e3fffffdeffffff7bffffbdfff800701ce007ffffc00606600
  | 2, 3 => 0x3fff0000077800001de00006f7e3f83ffe7ffc3ff9fff0ff9ff8730cc030106020c04180830430400001cf8fe31f11c07383b9f99e2fffffffc7ff8fff1ffe3ff9ff9fffffffe220c44188831106486483f1fc031106220c4418883243241806001f003e007c00f801e01e00
  | 2, 4 => 0xffc000fbce0003ef38000f730007ff9807fff0001fffc0007ff8003ffcc000ec01c0ffff87801b018060980e781cf009e073c02706701ffc018fffe070bfff81c2fff061001fff8000fffe0003fff8007ffc3f0ffc0ec01de03b007781b01bc0079ce0003f0e8000fc3a001f1d
  | 2, 5 => 0xf03ce7fc01f803f007e00f80f8000067f8000fffe0003fff8007ffc0e03e0000001c00000070000038000000701c0001c070000606000fff300ffff8003fffe1e0fffc007e1f8000000001ff9fff00000003f1fc031f063e0c7c18f833c33c1ff8001f81c0007fff0001f06000
  | 2, 6 => 0xffc000fffe00030fc0000c7c0007fff807fffc441ffff1107ffe483ffcf9fffffdfdfffff7f7fffdfbff8001fffc0007fff0000606000fffffffc0ff803ffffffff83f806018006000c0018003000600600000039c000001d0000007400003b9867ff87830ffe1e0c3ff8e18ff
  | 2, 7 => 0xf03c00c0018003f007e00c00c000000000000000000000000000003ff0003fff800000000000000001e70001ff7c0007fdf0001fde000f3bcf8ffb1ff7bfec7fdefecfef0000001c070000701c00018180000e03e00ec01de000000700000380067ce0003efe8000fbfa001efd
  | 2, 8 => 0x380f80000000000000000000000000001ddf3bbe777ceef9b79b7fc0f003f000000fc000003e00000007ffe0003fff8000383a00061dffc000fffe0003fff800006c0007ff9807fffc3c1fffc0007ff8003ffcc03ef3e1e0fbcf8783dcf1c1e07801f89ff10fe27fc43f27f21
  | 2, 9 => 0xfffce7fffff877ffffe1dffff8e81c07f81d803bc07600ef03603780e03e0000001c000000700000399867cf8783efee1e0fbfb8e1efdf03c00fc01f800e001c003003007fe18c7fff03c5fffc0f17ff838bc0f39ff007e1dfc01f877e03e3b98660180030006000c001801800
  | 2, 10 => 0xffc0000000000000000000000007e3f807e20fc41f883f107c87c83ff0000eef8000fffe0000dbc001ffe001ffff0e07fffc381fff8c0c03000c38187030e061c0c60c607fffffe3f8c7c58fe31f167e678bfffc60000000000000000000001986601878000061e000018e0000
  | 2, 11 => 0xffffffc7f1ffff1fc7fffcfcfffe6198061e0000187800006380003ffcf9fffffdfd00000000000001fffffe00000000018003c00000003800003b00000eef800006c000781e007e07fc01f81ff007c1fc03fff003ffffe0003b000001b0000000001f79fefefde7fbfbee7efd
  | 2, 12 => 0xf03000fc0f8003f03e000f83c007fe0007ffffc43fffc0007fffc87c00003f001c00fc007003e00c01ff8001fffc0e07fff0381ffe0c00000e700000070e039c1d00000e7ff8007fffc001ffff0007ffe0000f000000f8000003e000003c001fffffe000000000000000000000
  | 2, 13 => 0xcc0000c3c007030f001c0c7006001c07c01d803bdf89ff10fc9fc8730cf830f061fcc3c187f31c31f9ffffff80830106020c041821820fc3c00ffcff803ff3fe00ff3f8001c0001c070000701c000181800000039c0001c1d00007074000c3bfffe3fffffff1ffffffc7ffffe3
  | 2, 14 => 0xe700000070000001c00000e7e00007fe70001ff9c0007f98003ffcc03fff8000fffe0003ffc00198000187800e061e003818e00c0ffffff0430080810c020208c0817ffe007ffffc01f81ff007c1fc03fff003fec7e00fffff803fb3e01e07801f803f007e00fc01f01f00
  | 2, 15 => 0xf03c00fc01f803f007e000000007ffe001c073800701ce001819803fffc63fff8000fffe0003ffc000000001fffffffffffffffffffffffffff00000073fffffff00000e66198001c0038007000e003003000000031fc63e2c7f18f8b3f33c5fffffe000000e0000003800001c
  | 3, 0 => 0xfffc00ffffff03fffffc0ffffe07ffffffffffc01fffff007fffc00000003f13fe21fc4ff887e4fe4200000007000e001c003800c00c00000ff0000777c0001ddf00036f8000001c070000701c000181800330c003ef3fc00fbcff003dcfc01f86601ff9f0f07fe7c3c1fe78e0
  | 3, 1 => 0xe000000070000001c00000e7e3ff3fe27fc43f89ff10fc9fc84000000e038000380e0000c0c000070000777c0e01ddf03806de0c0f03cfffc01f87ff007e1ff80f8ffffffffffffffffffffff8000000000000ee380003b8e0000d8c001ffe60187e30f061f8c3c18f98e0
  | 3, 2 => 0xffc000ffb00003fec0000fec0007ff9807fff0381fffc0e07ff8303c0f000e001c0038007000c00c006799fffffffffffffffffffffff0380ff383e707ce0f9c1f30f30ff81e707e00fc39f803f0e7c07c73ff0003fff8000fffe0003ffc0019f0001f7fc0007dff0001efe000
  | 3, 3 => 0xffffffffffffff0f061e0c70c7067d9fc61e0c3c187e30ff6386383ff0003fff9c00fffe7003ffcc01ffffffffff0f07fffc3c1fff8e0ffff18c7f18f8b1fc63e2cfccf166198061e0c3c187830f063863833000030f00000c3c000031c0001ff8001fffc0007fd80001fd8000
  | 3, 4 => 0xffffff380e707400000000000000000739c07383a701ce0e9819877ffffffffffffffffff803fffe01fffffe00000007ffffc00000000fffffffffe0003fff8000fff0007fffffe1f8c3fdfffffffe3e63fbfffffc0ec01defffffffc1b01bdff8001fffc0007fffc7c5fff9e2
  | 3, 5 => 0xf03ce7fc01f803f03fe1df80f800000007ffffffe00000000000003fffffc0000000fffffffffffffe007ffe00000ef0000fffe0000defffffffc01f803ffffffff80f807fe073ffff0001fffc0007ff80000e03fceef9ddf00000000000001fffffe00000007ffffffe001fff
  | 3, 6 => 0xffffff00000003fffffffcfccf17ffffffffffffffffc0007ff8003fffffff13fe21ffffffffe4fe43f87fcfff9fffeffe7fffbfe7ffdffff00ffffff80000000000000001c07c0000003807600ef0000073fffffce039c1dfffffffcc0cc3bffffff87e30ff61f8c3fd8f98fe
  | 3, 7 => 0xffff18000000031fc63e20000007e3f83ffe7ffc200000000000003fffffffffe1e0fffffffffff1c000000000000007fffffff8e18e00000e738007000e039c1d3003007fffffffffffff80830106086083fffffc0e001c0fffffffc1801800701fe777ceef81d803bc0d80de
  | 3, 8 => 0xfffffffffffffffffffff06c06f7fffff80000001fffc00000000000003800e001dc038007701801b80701f007600ef00000000000000000000fffffffc000000006c06f7fffffffffc3c00000000000000000039ce038000380e7074c0c001fffffffffffff8000003800001c
  | 3, 9 => 0xffffff00000003fffffff30330ef9de7c7e00fc01f803f007c07c03ffffff1106220ffffffff243240007e0e0003f108000fc42001f21fffffffc01f80000000000000006619f39c07383bf79fefe9819877fffffc00c001efffffffc03003c000001fffffff80000001ffffff
  | 3, 10 => 0xffbff8fff1fffbffc7ffeffcfff01c07f9c07383a777ceef98198740000000ec01de03b007781b01bc00000007600ef000000000d80decc3300c3c187830006000c00c007fffff80000039fffffff800007330cc030f061e0c3c000031c00000001ce701ce0e8000003800001c
  | 3, 11 => 0xfffffffc0000000fff000000000000000018fe31f167e678b30cf9f0f061e0fbcff7f71c31c000000000000000000fffe001fff000000380e7074e039c1d30330effffff9ddf3bbffffffff9b79b7c0000030f061e0c3c187831c31c1fffffffffc00000000000000000
  | 3, 12 => 0xf3bcf8fc01f803fec7fdef80f807ff9f380000001ffffefe8000003ffffff1fc63e200000000000001fffffffffffff8018003c01801e0380f8038007000ec01de0600607fffffffffffff8fe31f167e678bfffc631fc63e200000000000000000000787cf0f8000000071e71f
  | 3, 13 => 0x33ccff0000000000000000000007ffffffffffc01fffffffffffc03fffffffff8000ffffffffffc001fffe0ffffff10fffffc43ffff21ffffff00000003fffffff06c06f7ffffffffffffe000000018198740f03fc00f801f003e007c03c03f98660007000e061e0c3c00c00c0
  | 3, 14 => 0xfffffffffffffc000001c00000e7fffffffff383bfffce0efff98740000000000000fc4ff887e4fe420000000003fff8000fffe001fff000000fffffffc000000030330e8000007e27fc4200000007c9fc87ffffffffffffffffe7077ffcc3a0001ce771ceee9dc73bba6c66dd
  | 3, 15 => 0xfc3f00ffc1ff83f007e00f80f8000000000000000701ce0e981987700c0030e061c0c38187031831800701f007600ef01d800000d800000000000000003fffffe3fffff1fffe7c7fffffbc00000000000003fffffffec7fdeffb1ff7bfb3fbde779ffff7ffefffdfffbffdffdf
  | 4, 0 => 0xfffffffc0ff877f03fe1df83f8ef81e007fc0ff81ff03fe07f07f000e03e000c001e0030007803003dff81f1fffc0ef7fff0001ffe000ffffffffffffffef3fdfdf73f7efff98000000001ffff0f00000003fffffffec7fdefffffffffb3fbdffffffff83ff07ffffffffe1fe0
  | 4, 1 => 0xf03c00fc01f803f13fe21f93f90ffffffffff03bdfffc0ef7ff837bfffffffffffffffffffff1c31c1ffffffffffffffffffffff01f00fc7f0700000003f13fe210000007ffffffffffffe0860101046040b3ecfffefffdfffbfff7ffdffdfffffffffffffff800000000fe0ff
  | 4, 2 => 0x380f8000000000ec01de0000007fffffffff03bdffffffffff837b3ecfe00ec01dec3f187f81b01bdfffffe00000007ffffffe000000ffffff038007000e001c00600607ffe007ffffc00000000000000003f0ffc0ec01de03fe07fc1b01bd98660007000e001c003800c00c0
  | 4, 3 => 0xfffffffc0000000f80f807fff8c7ff8ffc5ffe3ff17fe7f88310c1c0138021004e008404c043fffffff89ff108000000000000033ccff3c3e787c000000000000066198061e0c3c18fe31f167e678bfffffffffffff00000000e3ce3ffffffffffffff80000001f27f21
  | 4, 4 => 0xe038007070e001c1c30030e01c07c01c0038007000e00300303fffc03ffffe00ffffff83fffe000001ce701c0001c070000606000fffffffffffffff03fe1df83f8e8000739c0038007000e0018018000e03800ec001c03b000701b0038000001f79fefe80000001ee7efd
  | 4, 5 => 0x1ff03fe000000003f83fc00fc6000063e200018f880033c5ff81cffffc0007fff383bffe0000000e0380e0070e03801c30300e7ffffffffffffffffffff98198773ecfe00ec01de03b007781b01bd9f67f187830f061e0c3c18e18e0
  | 4, 6 => 0x3bbe777c000000036f36fffffff9ddf3bbe777ceef9b79b7f30cf9ce039c1d380e7074c0cc3bffffffff83ff07fe0ffc1fe1fe0ffc0e0fffe0073fff801cfff00e7fe07c7fff0001fffc0007ff80000e03e00ec000003b000001b0001fffffffffffff800000018e18e0
  | 4, 7 => 0xfffffffffffffc0e001c00600607ffffffffffffff89ff10fc9fc873ecfe30fc61fec3c187831c31c000000007fc0ff81ff03fe0fe0ff000000000000030f061e0c70c707fffffffffffffffffffffff8003ff03fffff9ddffffe777fffcdbffffffff79fefefde7fbfbee7efd
  | 4, 8 => 0x380f803b00778000001c00000e7fffffffffffffffff0f07ffe3800e03fc0ec01de3bbe777c1b01bdfffffffffffffe1f8c3fd8f98fe000000000000000ec01de06c06f0000739c07383a701c000181800000039ce039c1d38007000c00c00000000701ce0e8000000060661d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 584 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 584 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 584 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 584 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 10
  | 6 => 319
  | 7 => 829
  | 8 => 404
  | 9 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe38c55d1d36c1650d2acc301ca6758c69e403c205fb39c655dbc7af74c6441ee48009a601fd6fe53
  | 6, 0 => 0x2d31d6882c938e5a2c41870e2c2e37492b5a561c2ac7bcee2965f15d2936e8d728a69e0e2694c9cd262d3c31257f77cc2543a80a24d5b6322442c067240a9595239fa1fc226492632081899f2071226f1fb1cf201f91b9481e48b8e81c7827cf1c37f4111bef59701b1d986a1aaad30e1a3bc87116cce821144267ee1415167112ed8338120b5280110bba411002470a0fae8b060f17ebf10dc82a970d3ab3950b7c7a5c0a82e1e5086801560824eef807851fe3077a422e075e184b06e0476406996a2c0544f3720488d1f50481051d04564bd70445e4a70445bf970435f60b039d948c0322712102a79466025c9ed0022f814801bc23b1018e12f70144a8ae
  | 6, 1 => 0x5cff1b125cce0ea85cc270995c76882b5af58b1b57803abd56e49ed756c808a055e7bf535504e594534715ec5163568f5034f49e5017bf4d4f98a4ef4f8dbb724f633d254e400ab04d8706c24b72b10849bb2aa148c14f144884ec5b474b5480456c188545599196453f4e4a44fdc66144d6210744c9e4ff44c9c4484491f00a44325af043d4011542f3af26427de21a42408ef94152373d3fd4df563fa24b683f6324a93f5eb8b03ee819683eddc8633e9f65613e3ecc343d2d0c9e3bbdec513a1865cf38c897413828c412381a973837f47d133659fb2632f825e93238d29a322bb7c531f3d4a8306cabac2e9578e22e4979ee2e3fdbbf2e2935a52d624bfd
  | 6, 2 => 0x907ba3328fd3b1708faf24248fa980f28f41f3568e1bfe1e8de2ca2c8d8d70588bb181648b5859888ab776498a93f27b8688ba40867257e885eb3203844f811983fb3bcc83bbd5568303697b811d6b297e6103807e5b0c067d5bb3d47d50db947b066cde7aeaf00379e4071a78fd83ff78786a7a77a17fc17766a98d76d3090f7633127f7602fc8b74b116dd7480d261737e432a731684ea727795d172670d4d721d79f56f86439c6f27913a6e9cc2376d6f550c6cce71ec6ccc6cb26c44236b6b8564a16a1bd8e969d0afea690e73bd679a80e466818612667a9493658dcea5625cc47f60d23086604892315ef887145ec04c755e9a32505daeafdb5da44465
  | 6, 3 => 0xcf05e013ce672360cdcaf3d5cdc31686cd723fb6ccda3843cca1928ccc32c4a6ca7db7bbc9b68decc8f33022c82d1bd4c81da609c48cc85bc45d5ba6c335fdf5c25236dbc15f99a4c052b854be106fccbdba61cebcb37e34bbb7d100b9a3c969b96a04ebb5170046b48e04ccb480865bb3e1c87cb3aee696b0aefa7baf9e019dadbe410fab991e03ab444898a7a37001a716adefa6e41cb2a6e15845a5b1cd35a4cc9d9ca3efe4b1a229cc2fa16828f69fa3393c9ee1599f9eda3e3a9e9eb2779e314b409bad0aa199ad031799a54a02979990f6976e4b899746956e96a133a09650e8fd9560c9d2947747cc94175cf691b0417491146ef790b07b1490ad4c6a
  | 6, 4 => 0xffb21234febc0afdfe6ce9d2fdfa4cb9fc7086a9fbf56eb9fbf0da09fb41271dfaf69d69fab38b0bfa8dba71fa1db397fa09768bf6648892f641c472f4e493b4f40e5804f2712866f201ce7bf1bebc1df0239a47ef9ffe2dee91f905edb7eab4eca2ab3aec446ae6ec1068cdec063186ebc7ce84eb32da83ea12e756ea0ded4ee94e99ffe823f3afe80a8f2ee806b6f7e69670dbe66b3adde646cbd3e6395c54e6304799e4ffc479e484834ee39d32fae3406b1ee3039cc0e2b2365ae27e3441dec754ecdd448d66dc0af58bdb74ef8edaa24109d9896553d865f1cdd7aa3d25d759efe9d66da984d643b699d5cf0731d4b29d54d2dfe35fd1f7edac
  | 7, 0 => 0xd7cbf100d69f8b30d0c48db0ca895110c729d7e0c6a32600c52c6710c51f0e90c2bd6c40c1417e00bbf7f350bba84c90ba50d430b6203410b4468b70b3dd0500afc95d40af6a3730a924d050a9154d709eba81c09e6949509961dd309892e360917082808a3ed2a0891d3ec08771d4f08730c6c07c4f17b079911de072f7f9a06fe7dbd06eb8bf206db22e906cb4f90069a088d06702c4b0630f1ee063039cd060460e00596c05b054d2ac904a90c4d0487a6ce0468fef004597f0c042767ea040c6d2103d149050387ae6402e8ced502d6b59702c3a51a027a56cc0232ae4b01f13a9d01693039012a05b80115f74100dcd761006590fa005db2ab003debbf
  | 7, 1 => 0x1c92a7e71c885ade1c7d8b481c71e4881c5cdd1d1c05c4071bd09ae21bcc339a1b97787d1b82ae311b0dfab41aefe2661a8af6b41a7c3e5219c7f55219a372361990eb471935201219013eb019011df918c949bb17e67a6017aac0af1736f92e172523e51720c06616fa6d0e16b53bcb1686e5971633c682158990ee15798c011555a77d1508e6ce14e0527214d507d914a557e01493256d13d9a519139612611388bc5a1354ee36131f7319131522141310f51912e2719812d6bf121292542012728f7312244500120d0f3e117bdad91164664f115fcf3511113fdd10ffd7921053cb461019c3b40ff546020fb091780f64ec490e470e660e323ba40e0c416c
  | 7, 2 => 0x2b6264c42b178ea02aff62512adea7142adc9d852a794e062a23a6d42a205bc92a1f190429eeef35299a107d297727f429689b07293c3f45290ee1cc279ef905278066c62779228e274327e326f25c77265d7657260fbfd425de2f8a25b167462597f8932572fba82550c92d254cb66e250c0ae524f900b8246c4e4f23e9e27623af9e4322f79af422853e742282ec06227a4abb227764612223077721be607321af3d442190652b2174f91120e0c95520d44a1520c8f8f220b2e4962086e9f020858d8a205e06a12014f6c6200418631f7df99e1f470b361f3c79491ebb6f221e9b1b5a1e3e88b51e3ac1071df284521d2104111cbc460c1caf01861c93e799
  | 7, 3 => 0x3dbba2f33da1925e3d6d90453d45cd6e3d3515db3cfc16b03bd1da953b9555cf3b8a2cb03ad75e5c3ab8dfc33a6d5d7939c52856399dd5c5394b633339298712386169bc37d9126a377d400336eb656b36ceaf8036b48a06368564fe365cf2cc3644ce5d3642754e361da6be357a40843550415f34e65c2334cde01c3495353d347febe2332fe0c53315346132f7a62632d18c01321b92e73216c07e31e6098c3171993f313674c3310b903a3105685930f9ca4a30c1874830be6335306a8434306435cb305d900f30121abc2f3605002f2ce4cc2e69e6642e46a4be2e3762df2dcfde942dc2dfc42da475572ce8e3042cad37412c5edd722bf18d352bb7946e
  | 7, 4 => 0x4f3dc68f4f3c8e674e8b8b504e41fe464d34ddb04cdf86cb4cbf4ce24cb138e54cb015644cafc42b4c30b8a94bd8d9724bd606374b34e9344ae689424a43cc5e49b6557e493567744926c53148e8708e48d5c49448d1af4748a6f855486bbba0485aadf047b59cdb474052eb4720de27470d966146b775e846b2b09c465f86aa4654d3a645976870451bc76f44145b0043dac94143bd9d4d436738a2435eeaeb42e109c042d41be8428905764257c010422ede0a41dca50e41d6b5b341a6aebd419e397041929f434128b8584105cb9d4103c663406ff8b64062af313fef207d3f3de41c3e7890af3e6f889b3e4e453f3e4c7ac73e191ae13e02b9c43dd5b58d
  | 7, 5 => 0x62c734b9623d36c261e1600e61c56d4a61c4ca0961453abf6133218160ce5c8860c6cfa560bae77760a07d9a60927ba8601628c4600607095fe8db155f93d1ef5f8fb3395f5fcfd65f25520f5e5d378e5de39be75dad683d5d2039a05cf1e7805ca815a85b5cc80e5acaf7bb5aa9b1995a77b88f5a228bb459c0a2355959b80e594906f55886daca57f32f0757b9b58e573ac32c572d880a56b5173b565b723355e5f96d55dbf12855a2e70f5566bf4a5554c4da553e767b550f807654faa8fe54ace16d5497707f5491e19953e7fa8453e2c529537fc3c352c6538852b0a2c652985d315205269551ca938251231ff2508cb8124fd24aa64faeb4754f746b47
  | 7, 6 => 0x731197eb727795d172311bb170e13696706a9f617065a5b3702d52ec6fd846c36ef191506e3c478b6e3942c26e3588916e1219f96e0ebe566de45cc86ddd217a6dc9ac696daae9df6d8785876cf2899a6cefaba06cc450a06c6df3a36c1497e86bdbbe3f6bd0eaa76bbf35cb6ba5a53a6b764f6c6b050e876ad88d516aae5cd36a8842ae6a5e80fa6a46cf3769982383690ac49368aea17d684b71446810395f6801bdd767e2b50066d86ad566d389396681a9d2665ca4056613f98e65f2ce676521474264e7d4c564e4a61b64db244e64b2fce3647e4f74642b931f640b0b2163ede77363e67dd563e0daa363d7187c63bac07e63794d0763447532631af7e9
  | 7, 7 => 0x87e6404787c3bfaf87647d7a87394e19867a1a8b8645f25585c8c0fd85c40c2985636a5b84e6542c84a9e2bc8473cb7e84137f5d83d55b4e82bf811b81f59ac0811791a080c34b0580ac21b98042de6c7f69df247f35dd0b7eea365f7ecef0c17ec91b4f7ea282027e51540e7e0913087e0554697db170977cea26557c5b9f9b7b92d5907b917a6e7b7efc907b6994847b4e07a07b18b1f67adbeb347a437de879f3e4677954322b793b496e79372d6379064dd078b0a2f17860121e78273e6277fcc63777d838fe779526a07787a428775476d5773116797615802175b65fd374972e997449cec27425d9a573da92ed737e432a73266237731a60ac7318b350
  | 7, 8 => 0x9a948d5a9a5ced4f9a552cae9a1ae87b99a96ef698d6290598c4220c98aa81759894b557983ad67197ae463397a86fe0979656a2976d57a697332a149731ec2a96d7e099966ebbb095e7053395738f3a9568c7389557bf89948a12059467848594448b3a9434200c9247c97d91728ba39155f43b91528d1f9113a2ba910829c590ead7e590e0391b90c6b33c9082f2e68fef2ab18e06000a8df3f5888db32eaf8db3008e8da15e9c8d72b94a8d6840ce8d65fecd8d479cbb8d2871c08bc764138b72b5978af816178abfe65b8a4e688e8a1c4f2a89c5d39089524669894e59f7893753b288d8404188c55e7d88b7e00c8895bfa0884dcf9587f88d8e87ef607b
  | 7, 9 => 0xafbdc1d4afac493faf8218c1af304ad2af0d535aadc0bf04ad721199acc10d92ac9d4b7eac3a2154ac22ecb4abe09f9fab91499aab293c15aad5ffa6aa7b104aaa2f735aaa1d5a1ca9f25c5fa9685905a934513da920f00ca7a3524ca769f764a6c603d9a6c33ed8a64be314a6478cf2a63b7be4a62f475da62b8d48a5b77e8ba58839a3a4c3c76aa482bdcda23c6f93a22673e6a21f608aa2024d86a1d8e872a1a99967a1a60f25a11191f4a0ed9ed5a09d3ecea0813d91a0775a48a0188c7ca013d6159f90ad3d9eda3e3a9dfaea049df9b9119df371749dede79d9dbfc3e49d36be5a9d2a89d39cf785229c8cb01b9c58ae029c54ffba9bc3ee259aeb2598
  | 7, 10 => 0xc4b90fefc45d5ba6c45af3f8c4533a5ac3b44e17c313fc70c2c952b6c2991ab9c2887b7cc1ef4465c1875085c1322c55c10e3cb7c07bc497c047c27ec03d8b37bfff2835bf6a3434bf2e94b3be4546ffbe31eb63be106fccbdeb8dbfbdc5739abd85f3b0bd132fa7bc62b79dbc41e8dfbbc864ccbb1bf235ba7e2584ba2cc741b9d141deb9b50000b983bdf2b94be876b948e646b8c27f5eb8bbdcffb804af12b7c6c564b7c2526eb777c4cfb73af671b6d46923b6c24fe5b6491caeb643162fb57cc60fb4d1172ab48e04ccb45ec901b4236763b4162389b398956eb3615525b3540f91b3031e61b2b822c7b2ad4939b2998481b17be717b0424f3cb01a02b1
  | 7, 11 => 0xe110abd7e10a09b6dfb3d40ddf2682b4df08085cde141dd7dd7a1bbddd258739dcadbff8dc9f5b07dc5c48a9db9571fcdb77d4aedb17a115dad0c3ddda6a1179d97c4d23d8ef104cd8c02ba6d87d3e58d87d1948d8590084d759cad2d7581c35d74bea42d666daf9d6580509d5e03dc8d5c56ca8d5b0e2bfd4df1a76d3e96be5d295981cd231a66ad22da76ad1113e27d0a7e05ad02833bacfea38d4cf7880cecee3608fce9ad434ce8cb071ce860bb7ce550d48ce44f224cd3de72acbf7ce0dca9be243c9f764f9c9cbe29ac952a32ec923fadcc8544c9dc7152d56c6af9efbc6a88217c639282cc61e73d1c5f615cec5a5d5ddc5734682c5677527c5321e52
  | 7, 12 => 0xfefeb5c1fece7a86feb807d6fdb35663fd6e4288fcfd077afcf53b58fbb12f74fb7b65c8f97b01bbf841ef46f78b49f0f71f96f7f6b3148cf6a03ef0f4b8e350f4a87c20f3e928d1f3c912f9f37b5fc6f33bf45bf0af8180f026b321efca6e0bef91f46def79cf7beee22cbfeedf5ed0ee05c89bed555438ed299e1ced2363d0ecbefdf7ec063186ebc309c6eb0441d2ea0f4fb6ea05a5dce88699a0e879c19fe84c7022e82a59d2e811dca0e6bf5b85e642ac31e63720efe5fd3d0de5d3c32de5a6d24de501a304e4ddcd2ce4a20d95e43c8352e418f7b3e3d9d697e34f45a2e3406b1ee28117cfe1ff8448e1bc7979e151dcc1
  | 8, 0 => 0x19cec22119532120181222f2179e9253168f19c1166637bb165c071915d5932115c9f8f4159f668314a557e0143b447a13e03d4013d5d67113753dcd13741cbf12afea6012859ef01283d478120d0f3e1203cd3d11f2fca41149201a1133706110fb98ac0fccaf800f0eb80d0e0815b50dd52f760dadfa5a0d82bce40c773f860c106c1b0bfe0a830ba50d430b22bf1c0b0609310a944c7d0a924d050a7c280e0a79ceff0a1fa6d609d68ccf09b19a35090539cd07db97c8066678db064e1a2f05dedabf0542e9eb04a55b440449746d03b7b6530335e21d027dfe6f024505f002364b0c0207384501dbcf080155671301203cb5011ae94c00e490f20028e6e6
  | 8, 1 => 0x3b0ae2ea3ab903833a93fdb63a4ef6f63a2a28183958a0f3377bcee336c21e233674907336703f89362d840b357c947034fe295634f24128343d60ba340a2dc33380ffa7321af5983211bcff31e4c1ee3157935131294131310b903a30f8a7682eaf12402df04a142c54b4db2c11e6672badc3472b61d0852a92cbe42a134ad9299e18fb2946da2728e43b1e28c93b4a281f543527b71d74279ef90526fdad392603f20d24bbdf59230d28dd22a83ace227957f72116e07c20e76f1520d53b2f20b2e496209a6c6e1f6c42e51f233dd11f1de2f31e7b260f1dedaf2f1d7eda631d6cc1251ca315511b5837d81b23c1681aea0a4d1a96e05b1a8a871e19d93785
  | 8, 2 => 0x600607095ffebdc45faa0f485f8fb3395e46c38d5d220a4f5ccd19515c8529465ab1743c5a77b88f5a659f51574bad0e56f6dacc561ff84d54faa4b654e37b6a547a381d53a138d5536d36bc53064a7252d9dbb35288adbf51e8ca484fb656414f0792e54ece85e74e7ad7994e41fe464e2b3e184d8b8bdc4c976bcf4c8095824b8bd0864881287348729a87485d335648262bfc47b59cdb475dbbe84751ba5d455186bb4518904744a1f9124464ac9d440fa0744328eb014273a13c426ce24241bedf3841a5e610419e39704129e34b4127055140fbaa51404bf1993ff68f7c3f3c68383f2081f13e95daab3e4e453f3d5b38783d421e443c82caf53c1a0eb1
  | 8, 3 => 0x890870db88c55e7d887fc31786ef7c7884515c6283f51b858335bccb81a96b4a80f867437f4e6f717f3218677f1449e07e66cd0b7e29b6107be224367ba151157a915ed17a72d59579eed83c78bbf1df775fe21d7656ba3b76104223757c98e97524f886744b2fc673c806ee731197eb723243b5723112c2716e180b712eded370c409cc709007b36ffb47d66fe72bac6ecbe70b6e9f6f316ce1db266c7230226be59fe46bdfc9916b6945db6aa6156169a020e9698f193a690ac493687be4eb686b79bd67fd978d66d67f9365a9e554658d4dec6589e6d0653f837664fe0ced63e0daa362c0d36d623d59bb61ea5a3f619f9a7f619d587e617ef66c615fcb71
  | 8, 4 => 0xb359fd8cb24b7788b1c7f7b8b1b1756eb0e519a9aec60e88ae13f666adb40031ac905a35ab8343f3ab18fe74aa8f5ebaaa83b7faaa179779a9e83c70a920f00ca9167427a87d0737a6ccf1cda54897d8a4219285a31aba40a2856c09a17540dba02f27be9e2ebeaa9d5b548d9b4c87079b27299199a889eb999eced8995f26dd99563c299953801d98f069a098e75f9c98c4220c9894b557988a940b980b9786973ed5bb96d0746a96bfd52d95beaa36931d62d092e93b1e9247c97d9222e77091fccd4b91ea8263909a114e904481bd8dec59b18dbb17a38d7050208cf9d90f8ca08ee28bfe1f158bf9ac1f8bd5dd3d8b0bc2d48a80765f8a31c07589b41fc0
  | 8, 5 => 0xe7484ecae5b3348ae48b24f7e3ba066ae39c45fae2699555e0dfeec2e052c65fe04b7191dfdc66f4df752a01ddcd7784dd4e61d9dcdb46dbdcae7700db9571fcdb22e5a3d984847ad8bf007fd8a058a1d7202886d6580509d5e03dc8d5615f69d3360f72d305d437d2ef6187d12c9509cee3608fceac2f17ccaea0ebcc1e29fccbc2a3a1cb56f0a8caea6e3dcad798a1c9c5b1c5c95ae30ec7b2b977c401c7bcc3c94e1ec2f82f95c28895cfc2054b3fc15abd81c03d8b37bffa6377bf043721be46a967be3cff8dbc61b383bc493651baf6b536b91526ddb8d96746b873dd03b777c4cfb6c6f64cb6b87180b5f3d32ab5e96aa3b5416367b36f1e86b35ddc65
  | 8, 6 => 0xfdae81a5fbb7c077fbb07c3ffa15893bf9cf5244f9aa5559f9305a69f6b1a46cf65a6128f5c7bedcf50052a3f4ea3e47f3b5534ff2d2750bf2721ab8f09436ceeb6e52dfe9b0e5b2e90c618ae879c19f
  | 9, 0 => 0xf4ea3e47c2f82f95aa179779a31aba403d421e44343d60ba2eaf1240227957f715d5932112859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4ca2840114600c9300e01928a18045180324c00008a1804000026514200002282090000000000004008a18040114600c9300
  | 6, 0 => 0x8011432480000000000020000000001000008a081000c045080000032284000006914200001828a1000001a45080c008a01c406000391420300000000008001a45080c0020a28400002151420000228621000000e45080c00032284060015514200000b28a10000002450800008a00c4060006914200000008a08100114038800000000000200000000018a3006498000000000004008a0044060026514200
  | 6, 1 => 0xc8a1018000000000400000000020000114102000000000080055450800000d2284000000914203000348a1000000000000400002a02040000000001001088a1018015024080c0028aa04000030114200000348a10180041450800002ca284000045002200000048a100001140088000008aa0406004500220000000600800000a450800006ca284000000914203001808a10000006450800008a0144060045006203
  | 6, 2 => 0x1228a1000000000000400032284000045002200000b28a1018011403880c00002282040030150200000348a100000c945080000002282040030114200001928a10000055540800006aa2840000019142030000000000800984508000000000002004500a200000008a081000c945080000032284000001914200000348a10180000000000000122840000000000010000000000800000000040020a284000000150102
  | 6, 3 => 0x148a10180114324800000122840000000000010000c8a1000011400880c0000000002001051420000000a80810000645080000052284060006914200001808a1000004145080c00602284000000114102000008a0810000e450800000ca28406000691420000228601000000000000400052284000002914203000008a0810000245080c000000000200029142030000000000800c945080c00052284000000000001
  | 6, 4 => 0x8000000000400052284060000000001000148a1000000045040800000000060000000001000b28a1018000a450800008a192400003011420000228429000000a45080c002aa2840600450c120300000000008000000000400002282040030114200001808a1000000a45080000002282040000114102000008a08100099450800008a00440600450c9200000008a08100000450408008a0144060036514200
  | 6, 5 => 0x2280110000000450408008a00c4060000000001000008a08100000000004002ca284000001914203000148a1000004145080c0000000002000000000100000000008000645080000052284060034550200000348a101800004504080062a2840000450c0203001808a1000005545080c00000000020014514200002280110180059450800000022820400001141020000c8a101800c04508000020a284000000000001
  | 6, 6 => 0x2280510000000000004000022820400600c92000001c8a10180180324800008a1924000006514203000008a0810000045040800000000020003914200000008a0810000a45080c000122840600600c9200000008a0810000a45080000002282040006914203001808a10000085450800008a1824060000114102000008a0810000045040800052284060000000001000b28a10000000000004008a0044060003914200
  | 6, 7 => 0xa8081000c0450800008a1804000000000001001008a10180114008800004c2284060000000001000000000080114018800008a1804000000114102000008a0810008145080c008a01c400000191420000000000008000000000400002282040031114200000b28a1000000a45080c008a1824060006914200002280710000080450800008a0144060000114102000008a0810000a450800008a0044000000114102
  | 6, 8 => 0x1928a100000c945080000000000020002914203000048a1018000000000400000000020002914203000348a10000000000004000d22840600450c9200000b28a1018011402880000002282040006914203000348a10000000000004008a0044000000914203000008a08100000540408008a004400004500e200001328a10000000450408002ca284000000114102000000000080000450408000000000200450c0200
  | 6, 9 => 0x41450800000000000200039142030022805101800c0450800004ca284000002914203000048a1000001a45080c000d22840600019142030022807100000c945080000602284000000000001001028a101801803248000007228406004500220300228011018011403880c00000000020001914203002280510000000450408008a00c4060045006200000148a101800c9450800008a0824000061114200
  | 7, 0 => 0x8000045040000000000020000000001000008a0800000001840000000000020000000001000148a1000001445080c00002282000000016100000008a081800004504000000000004000011410200000a8081800000000040000000002004500a20000000050800000054040c00000000020000000001000000b0818000001840c00002a02040000114100000008a0818000000000800000000020000000001
  | 7, 1 => 0x1a2a81000000000000800000000020000114103000008a081800000000000000228200000000a10000000000010000245080c00072284000000000001000008a0800000000000400000000020000114100000000000080000000004000022820600000c910000000000008000000000c0000228206000000000100000000008000e450800000001c200000291420000000000018000000000400000000020000006100
  | 7, 2 => 0xa80800001a45080c00002a02000000114100000000000000000048400000018020000000c9100000048a10180000450408000000000400000c0100000048a1018000000000400001922000000000001001928a100000000000080000000006000291420000000000000000045040c00000000020000000001000148a10000000000004000000c20600000000010010a8a1000000000000400072284000000000001
  | 7, 3 => 0x80000000004000d22840600000000010000c8a1018001a45080c0000000004000000000100000a80810000002840c000002c20600000000010000000000800000000000000228204000000000200000010818000002840c0000000006000000a1000000000001000000000040000000002000391420000000000008000000000400000000020000002100000008a08180000000004000001c2060031514203
  | 7, 4 => 0x8000000000400002a020400049502000001c8a101800000384000000228200000000000300000a80818000045040000000000020000000001000000b0800000645080000002282060000000000000000000100000000000000002c2000000000001000008a0810000045040c000000000200000000030000c8a101800000000080001228406000000000000000000008000002840000000042060025114203
  | 7, 5 => 0x8005445080c00000000000000114102000308a101800000000040000000004000000000300000000010000e45080c000002c206000391420300000000010000001840000000000020000000003000008a081800004504080000024200001611420000000000008000645080c000022820000001501000000c8a10180000450400000000000200000000020000000001000c545080000001802000000150103
  | 7, 6 => 0x108180000324400000001c20600000000020000000001000000000080000228206000000000300000000000000002840c00002a020000000c910000000010800000005840000000242060000000001000328a10180000000004000022820400000061030000003080000000000040000228204000000000100000000008000000000400002282060000000001001008a1000000000000000012a04060000002103
  | 7, 7 => 0x8a0800000004840c000002420000000c01000000000000800505408000000180200000011410200000000008000045040c000001420000000000010000000001000000000040000228204000000000300000a8080000c95408000000000002000015010300000a80818000000000400002282000000114103000aa8a1018000045040c0000000002000000000100000000008001a54080c00002282000000000001
  | 7, 8 => 0x18000045040c0064a284000000000001000008a0800000002840000002282060000000000000000b0800000030040000000000020003950203000008a08100000540400000d2284000000000000000008a080000000000040000024200000000a10300000000018000000000c0000000002000001210300000000008000654080c00000000020000114100000008a0800000000000400000000020000114103
  | 7, 9 => 0x1081800000000040000000002000011410300000000010000045040000002a0200002611420000000000008000001840c000000000200000c01000000000001800000000040000000002000011410200000a8081000004504000000000002000000a103000048a10000000058400000000000200325142000000000001800000000000000000002000011410200000000010000045040c00082a04000000150100
  | 7, 10 => 0x80000000000000000000400000000010000000000000000000040000000006000011410000000090818000054040c0000024206000011410300000000018000000000400002282060016514203000008a0800000045040c0042a28406000011410300000000000000045040c0000228200000000000100000600800000000000c000d228400000000000100000000008000000000400000000020000000002
  | 7, 11 => 0x80000450408000022820600000000010000003081800c945080000001922000000114103001808a10000000000004000d22840600000000010000000000800004504000000014200000011410300000000018000045040000000242000000000001000048a1018011430480c008aa28400000011410200000000000000645080000000000020000006100000008a0800000002840c00000000060000114103
  | 7, 12 => 0x10000000000400000000040000000002000008a0800000002840c00002282000000000003001808a10000114028800000d2284060032514200000000000080000450408000000000400001141030002a8a1000000000840c000001c20000000000010000001080000000000080000000004000000000200000000008000001840c0000000000000000000100000000010000000000800002282060000114100
  | 7, 13 => 0x18000000000c000000000400101142030000c8a1018000000000800000000020032514200000008a08000002540800000000000200105142030000000000800000000040000000004000011410300000000010000000000c004aa284060000000001000008a081800004504080000000004000191420300000000010000030040000482a040000000000000000000000800d154080c00000000040000000003
  | 7, 14 => 0x4000122840000000161030000007081800003244000000228204000011410000000a80810000045040c004ca284000000150103000008a080000000000040000228206000000000200000000018000045040c00002282060000000001000148a1018001a5408000000228204000000000100000000010000e45080c00000000020000000002000008a080000005404080000228204000000a103
  | 7, 15 => 0x50800001a45080000002282060000114103001928a1000000054040c0000000002000011410000000000008000000840000002282040006914200000308a100000000000080000228200000000a100000008a0800000654080000002282060000114100000008a0818000045040000000000020000914200000148a101800004504000005228406000000000100000000018000045040c00000000040000000001
  | 7, 16 => 0x50818009845080c0040228406000011410200000000018000645080000000000040000114103000000000080000038400000022820400301502000000000000800c94508000020a284000000000001000048a1018000045040000000000020026514203000008a08000000000004000000000200000000000000000001000000000040000000006000000000200000a8080000004504000000000002000000a103
  | 7, 17 => 0x80000000004000002c20600000000010000000000800000000040000000006000011410000000070800001254080c0000228206000091420000000010800000001840000000000060002950203000008a08000000450400000000000200001501000001c8a1000000045040c00000000040006914203000000000080000450408000000000000155142000000c8a10000000450400000002c2060000114100
  | 7, 18 => 0x8a08000000000008000000000200001141030000000001000000000040000180200000391420300000000018000000000c00000042060000114100000348a1000000045040c00000000060036514203000008a0800000a45080c000022820600301142000000c8a10180000000004000000c2000000000000000048a10000000300400008aa284060000114103000008a0800000000000800000000020000000001
  | 7, 19 => 0xc8a1000000000000800000000040006914200000008a081800000084000060a2840000001141030000007080000000000040000000002000000000200000000010000045040c000022820600000000020000c8a1000000001840000002282000016114203000008a0800000000000c00000000020020514203000348a10180000000004002ca284000000114100000048a10000000300400000d2284000000114103
  | 7, 20 => 0x1c8a1000000045040c000022820000000000010000000000800064508000000000000000000000300022a81018000045040c00000000000000000002001808a100000003004000064a284060000114100000008a0810000045040c0000228206000000000100000000008000a450800000000c20600000000010000000000800004504000000228206000000000100000000008000000840000000042060000000001
  | 7, 21 => 0x8a0810000045040c000001c2060000114102000000000000000000004000000c2060000114100000008a080000000284000001228400000000000100000000000000001840c000000c2000000000003000006488000000000000000000000600000c9100000000000080000450400000022820400001141020000064880000d94508000060228400000000a10300000000008000000000400000142060000114103
  | 7, 22 => 0xa80818000000000c0000000002000191420000000600800000002840c00002282040000002100000008a08180000540400000000000400000000030000007080000004504000000228206002051420000000600800000000000400000000020000000002000148a101800004504000000228200000000000200000070818000000840c00000000020000002103000008a0810000000000800602284000000000001
  | 7, 23 => 0x8000245080c0000000000000011410200000000008000045040c00002282060000114103000008a0818000003840c000001c20600000000000000000000800000000000000000000000000000100000000018000045040c000000c2060000002100000000308180000450408000001c200000011410200122a8100001803248000000228206000011410300000010818000045040c00002a02060000000000
  | 7, 24 => 0x10000000000400002282060000000001000008a08180000450408000000c2000002914200000008a0800000000000400000000060000006103000008a08000000450408000522840000000c9100000328a10000000000004000002c2060000000001000008a081000004504000042228400000015010200000000008000000000400001802000000114100000008a0800000001840000002282040000000003
  | 7, 25 => 0x114102000008a0810000245080000000000020000002103000008a0818008445080c000d22840000000000020000000001800003004000000228206004500a203002280510180040450800000000000000000021000000001080000000000000000000002000011410000000010800000002840000072284000000114102000008a0800000000840c00002282040000000001
  | 8, 0 => 0x64880000000000040000228200000000000300000000018000000000c00002282060000000003000000000180000048400000000000400000000010000000000800000000080000000002000000000300000000010000000000000002282000000000002000000000100000000004000000000400000000010000000001800000000040000000006000011410000000000008000004840000000000000000002103
  | 8, 1 => 0x18000032440000000000000000000001000000708180000000008000000000600000000000000000000800000000000000000000000000000100000000008000000000c0000000002000001610300000030818000000000000000000000000000003000000000100000000000000022820600000000000000000000000000000080000000006000000000200000000008000000000400000000040000016103
  | 8, 2 => 0x18000000000c0000000000000000000300000000018000000000c000000000600000000000000000000800004504000000228200000000000200000000018000000000000000000020000000001000008a0818000045040000000000020000000000000000000080000000008000000000400001141000000000000000003244000000000004000000000200000000000000000000000000000020000000001
  | 8, 3 => 0x64880000000000040000000004000000000100000000018000000000000000000060000000000000000000100000000004000000000200000c910000000600800000000000400000000000000000001000000b0818000000840c0000000002000000000300000000000000000000800002a02000000000003000000000000000000004000002c206000011410000000000008000000000400000000000000000003
  | 8, 4 => 0x50818000003840c00000000020000000001000000b081800000000000000000004000000000200000000010000000000c000000c20600000000010000064880000000000000000004200000000000300000000018000000000400002282000000000001000000000180000000008000000c20600000000000000000001800000000040000000004000011410000000000010000000000000000000000000000000
  | 8, 5 => 0x8a0800000000000400000042060000000003000000b081800000000040000000000000000000000000000000000045040000000000000000000001000000000000000000004000000c200000000000300000000000000000000c0000000000000000210000000000000000002840c000000000600000021000000000001800000000040000000000000011410300000000010000000000c00000000060000000002
  | 8, 6 => 0x18000000000000000000020000000001000000000080000058400000000000000000000030000000001800000084000000014206000000000000000070800000000000c000022820000000000010000000001000000000080000000006000000000000000030800000000000000000000000000000003000000000000000000004000000c200000000000100000600800000000000400001922000000000000
  | 8, 7 => 0x18000000000c000002c200000000000300000000008000001840000000000020000000000000000000180000000004000002c2000000000001000000308000000000000000002c200000000000300000000008000000840000000000060000000001000000000000000000004000001c20600000000020000000000000000000000000014206000000000300000600800000001840c00000042000000000003
  | 8, 8 => 0x800000000040000000004000011410300000000018000000000c00000000040000016100000000000080000000000000000000000000000000000000000800000000080000000000000000000200000000010000045040c000018020000000000010000000001800000000000000000002000000610000000000008000000000c0000000006000001610300000600800000000000c00000000020000000002
  | 8, 9 => 0xc00002a0206000000000300000000018000000000c0000000004000000a1000000000001000000000000000000002000000000300000000008000000000c000000000600000000030000000001800000000040000000006000000000000000000010000000000c0000000006000000000300000000000000000000400000142060000000000000000b0800000000000800001802000000114103
  | 8, 10 => 0x18000000000c000001420600000000000000000001800000000040000000002000000e10000000000010000000000c0000000004000000000100000000018000000000c0000000004000000000200000050800000000000000000000000000000002000000508000000000000000000000000000000020000000000000000000040000000000000000000200000a80818000000000c000001c2000000000002
  | 8, 11 => 0x108180000028400000001420000001141030000000000000000384000000000006000000000100000010818000000000000000000000000000003000000000080000038400000001420000000000000000000000000000000000000000006000000000000000050800000045040c0000228206000000000200000000010000000000800000042000000000003000008a0818000045040000000000040000000001
  | 8, 12 => 0x70818000000000c000000000400000000000000003081800000000000000000000000000e103000000000000000000000000000c200000000000300000000010000001840c0000004206000000000300000070800000000000c00000000000000000003
  | 9, 0 => 0xc000000000600000000030000000001800000000000000000000000000000000000000018000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 3 => checkCutEntry dom_111 roots_111 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 145 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 145 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144))))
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
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 837 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 832 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 837 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720))) (range_split (range_split z6_736 (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832))))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 1280 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624)))))) (range_split (range_split (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704))) (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784)))) (range_split (range_split (range_split z7_800 z7_816) (range_split z7_832 (range_split z7_848 z7_864))) (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944))))) (range_split (range_split (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024))) (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104)))) (range_split (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 (range_split z7_1168 z7_1184))) (range_split (range_split z7_1200 z7_1216) (range_split z7_1232 (range_split z7_1248 z7_1264)))))))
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
private theorem z8_560 : ∀ i, 560 ≤ i → i < 561 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 560 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 561 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560))))))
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

def target (x : Fin 7 → Bool) : Bool := (22706261425394584451865027429212296031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [11, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_96013__k11_aux

theorem PEqualNP.Outside.V_meta_96013__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706261425394584451865027429212296031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706261425394584451865027429212296031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96013__k11_aux.upper, PEqualNP.Outside.V_meta_96013__k11_aux.lower⟩
