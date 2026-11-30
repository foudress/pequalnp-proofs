import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113185__k11_aux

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

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfc00fc00fc00fc00c0000000c0000000fc00fc00fc00fc00c0000000c0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffaa000000aaaa000000000000ffffffffaa000000aaaa000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffff000f000f0f0000000000000fffffffff000f000f0f0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfe00fc00fe00fc00c0000000c0000000fe00fc00fe00fc00c0000000c0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffee00cc00aaaa000000000000ffffffffee00cc00aaaa000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffa00f000fafa000000000000fffffffffa00f000fafa000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffc00fc00f0f00000c0000000fffffffffc00fc00f0f00000c0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffe00fc00fafa0000c0000000fffffffffe00fc00fafa0000c0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_94
def pairsG : List (Nat × Nat) := [(10, 74), (12, 76), (14, 30), (14, 78), (22, 30), (26, 30), (26, 90), (28, 30), (28, 92), (66, 74), (68, 76), (70, 78), (72, 74), (72, 76), (82, 90), (84, 92), (86, 94), (88, 90), (88, 92)]
def r1sG : List Nat := [10, 12, 14, 14, 22, 26, 26, 28, 28, 66, 68, 70, 72, 72, 82, 84, 86, 88, 88]
def r2sG : List Nat := [74, 76, 30, 78, 30, 30, 90, 30, 92, 74, 76, 78, 74, 76, 90, 92, 94, 90, 92]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [96869164141642, 96817590979148]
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
  | 0, 0 => 0x7c1f0c63de63678a53effe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7c1f4fffff6b6f9ad7efff4b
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

namespace S_121
def pairsG : List (Nat × Nat) := [(17, 49), (25, 57), (25, 89), (32, 96), (33, 49), (33, 97), (40, 104), (41, 57), (41, 105), (48, 49), (48, 112), (56, 57), (56, 120), (64, 96), (65, 97), (72, 104), (73, 89), (73, 105), (80, 112), (81, 89), (81, 113), (88, 89), (88, 120)]
def r1sG : List Nat := [17, 25, 25, 32, 33, 33, 40, 41, 41, 48, 48, 56, 56, 64, 65, 72, 73, 73, 80, 81, 81, 88, 88]
def r2sG : List Nat := [49, 57, 89, 96, 49, 97, 104, 57, 105, 49, 112, 57, 120, 96, 97, 104, 89, 105, 112, 89, 113, 89, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [80440867762528, 45188581515313]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xafe63e82
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00000c0c00000c0c0002020202020202020202020202020202c0c0c0c000000000c0c0c0c000000030003000300030003000300030003008080000080800000808000008080003030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 76), (20, 52), (28, 60), (28, 92), (32, 96), (36, 52), (36, 100), (40, 104), (44, 60), (44, 108), (48, 52), (48, 112), (56, 60), (56, 120), (64, 96), (68, 76), (68, 100), (72, 76), (72, 104), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 20, 28, 28, 32, 36, 36, 40, 44, 44, 48, 48, 56, 56, 64, 68, 68, 72, 72, 80, 84, 84, 88, 88]
def r2sG : List Nat := [76, 52, 60, 92, 96, 52, 100, 104, 60, 108, 52, 112, 60, 120, 96, 76, 100, 76, 104, 112, 92, 116, 92, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [61694391640116, 92548430050400, 96878225285196]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f83c0ec6338d31836fffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad7ff6f83d2ed6b38d73976fffead9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (22, 30), (23, 31), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (28, 30), (28, 92), (29, 31), (29, 93), (66, 74), (67, 75), (68, 76), (69, 77), (70, 78), (71, 79), (72, 74), (72, 76), (73, 75), (73, 77), (73, 89), (81, 89), (82, 90), (83, 91), (84, 92), (85, 93), (86, 94), (87, 95), (88, 89), (88, 90), (88, 92)]
def r1sG : List Nat := [10, 11, 12, 13, 14, 14, 15, 15, 22, 23, 25, 26, 26, 27, 27, 28, 28, 29, 29, 66, 67, 68, 69, 70, 71, 72, 72, 73, 73, 73, 81, 82, 83, 84, 85, 86, 87, 88, 88, 88]
def r2sG : List Nat := [74, 75, 76, 77, 30, 78, 31, 79, 30, 31, 89, 30, 90, 31, 91, 30, 92, 31, 93, 74, 75, 76, 77, 78, 79, 74, 76, 75, 77, 89, 89, 90, 91, 92, 93, 94, 95, 89, 90, 92]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [32003031058974, 80380566587993, 96817641377098, 80329232162380]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 3
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7810b7284e84d931440e0fe8
  | 6, 0 => 0xb6d73b30b0c8aba183d52acc755dd7702c88a3222045feb60c971c4e02205305
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff0000000000000000ffff000000000000ffff0000cc00cc0000000000cc00cc00ff00000000000000ff000000f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaff00ff000000000000000000
  | 0, 1 => 0xffff000000000000ffff0000000000000000ffffffff00ff00ff0000000000ff00ffeeeeeeee00000000eeeeeeee0f0f0f0f000000000f0f0f0fff00ff0000000000ff00ff00fafa000000000000fafa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x983275635105432105
  | 6, 0, 0 => 0x9321e766932106d6932166321c76693b2766921a7669351769432176
  | 7, 0, 0 => 0x6932176
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff80000ffc007ff0000000078f3e00007fc001e01e783fc1981987bf315795666cae03e000000
  | 0, 1 => 0x3ff800ff000007ffff1fc1f803001df9de7ffbe1fe187c03e03e07fcff1f4007e700
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffd54afffe007ff50598b9afbf3ffe007ff509e15e7abfc598b9afbf335795666cafffffd54af
  | 0, 1 => 0x1ff800af000002ab5000000000007dfbdefffb61ea185403ffffffffffbf6007ef50
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdee9d2efdc0183aa981c673a37a98d6508bdcc87
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 72, 74)] (by decide +kernel) (by decide +kernel) low_121

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (17, 49), (20, 52), (21, 53), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 96), (33, 49), (33, 97), (36, 52), (36, 100), (37, 53), (37, 101), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 49), (48, 52), (48, 112), (56, 57), (56, 60), (56, 120), (64, 96), (65, 97), (68, 76), (68, 100), (69, 77), (69, 101), (72, 76), (72, 104), (73, 77), (73, 89), (73, 105), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 89), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 13, 17, 20, 21, 25, 25, 28, 28, 29, 29, 32, 33, 33, 36, 36, 37, 37, 40, 41, 41, 44, 44, 45, 45, 48, 48, 48, 56, 56, 56, 64, 65, 68, 68, 69, 69, 72, 72, 73, 73, 73, 80, 81, 81, 84, 84, 85, 85, 88, 88, 88]
def r2sG : List Nat := [76, 77, 49, 52, 53, 57, 89, 60, 92, 61, 93, 96, 49, 97, 52, 100, 53, 101, 104, 57, 105, 60, 108, 61, 109, 49, 52, 112, 57, 60, 120, 96, 97, 76, 100, 77, 101, 76, 104, 77, 89, 105, 112, 89, 113, 92, 116, 93, 117, 89, 92, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [61698687459377, 61767155272764, 93652253421920, 80389845835852]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf2c96240
  | 6, 0 => 0xd61221bdd2953b03ce189fc0ab927ca78b6345500437be2d
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00cf3333333333333330000000000000000cc00cc00cc00cc0000000000000000033333333000000003333333300000000cccc0000cccc0000cccc0000cccc000303030303030303030303030303030308888888888888888888888888888888b3333333330033000000000000000000
  | 0, 1 => 0x3333000033330000333300003333cccccccccc00cc00cccccccccc00cc0000000003333333300000000333333330000000000000000cccccccccccccccf3003300330033003300330033003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4821c66b4321663821a66943821643217664321656
  | 7, 0, 0 => 0x4382166
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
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
  | 0, 0 => 0x1fc1f8e03f81cfffff80000000e03e000000000000007ffff800ffc007e0007fc1e01e01e3c79b19b99019b3676e03e000000000
  | 0, 1 => 0x3ff81fff803e03e07fffffe3fffff800007ff000007fffffffe03e071fc07e3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x154158e03f81cfffffc956ad43eabea4154054395655fffffabcffd007ea957fc5e0be25e3c79b39b99139b3676fffffc956ad43
  | 0, 1 => 0x2ff8156a803fffffffffffff6a9aa000005430000036a952bceabea71fc07e3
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf476c5d5c3e03a5073bf584e3d78b30f328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444444444444444444444, 28, 30)] (by decide +kernel) (by decide +kernel) low_124

namespace S_127
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (17, 49), (19, 51), (20, 52), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (25, 57), (25, 89), (26, 30), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 49), (33, 97), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 104), (41, 57), (41, 105), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 49), (48, 52), (48, 112), (50, 51), (50, 54), (50, 114), (56, 57), (56, 60), (56, 120), (58, 59), (58, 62), (58, 122), (64, 96), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99), (68, 76), (68, 100), (69, 77), (69, 101), (70, 78), (70, 102), (71, 79), (71, 103), (72, 74), (72, 76), (72, 104), (73, 75), (73, 77), (73, 89), (73, 105), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 89), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [10, 11, 12, 13, 14, 14, 15, 15, 17, 19, 20, 21, 22, 22, 23, 23, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 32, 33, 33, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 41, 41, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 50, 50, 50, 56, 56, 56, 58, 58, 58, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 72, 73, 73, 73, 73, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 88, 88]
def r2sG : List Nat := [74, 75, 76, 77, 30, 78, 31, 79, 49, 51, 52, 53, 30, 54, 31, 55, 57, 89, 30, 90, 31, 59, 91, 30, 60, 92, 31, 61, 93, 96, 49, 97, 98, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 104, 57, 105, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 49, 52, 112, 51, 54, 114, 57, 60, 120, 59, 62, 122, 96, 97, 74, 98, 75, 99, 76, 100, 77, 101, 78, 102, 79, 103, 74, 76, 104, 75, 77, 89, 105, 112, 89, 113, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 89, 90, 92, 120]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [80380801469514, 63889120780337, 29889908001822, 80389694644313, 94807563120948, 96955080330570, 64146818818097, 43255072377440, 32088931256862, 32003031058974, 96873963675737, 29889908007217, 80389357849164, 80381106467161, 95859830042932, 95859866612836, 78267647865184, 93652218235488, 61767155272756, 42151266957664]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 8
  | 6 => 219
  | 7 => 1080
  | 8 => 762
  | 9 => 49
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xeefa2121c417dae1b60264f2425f34db2db4695426b9b0151a2f04e912bad71a
  | 6, 0 => 0x5223e59250c29bf64f51bcdd4ed969834cb5cd0f4af1c5454ad33c844ac55ce94a722e714a2b6eda496054df477c202f46f2ebeb45181e2f4399af7e414fcab9406b18f53e0b39bc3d2747403c50714d3c36bc953859e22937ee215d3701c371357a7aed3576530634ffc1cf3110484930d6b87e2e7fc1ae2c0753bf2bd259dd2a65c56e2920888b28c897682840b03e27ea60052631b94b24859d1d229b1a6f2294470f22445b181eb517ae1a0e1be31963a26517a2e57b1699ffe41588c0ca1404d44a11c0a2fc113cf01610bf5eb90f2f47b80c33a78a0960acfb061ee6bc0619c7b405ea5fdd0494af8d045f480a0207ef2c01dd4a6101b1fb2300986776
  | 6, 1 => 0x8b24c0c4890e09fe88ccd7a787d43d0885e9fb1d84b77c9a836f92b48335b9b680f48f6b7f0660f57e5740ad7e377c797d1d85017caff1177b1d2842798d8ff475552b3a73fe5ce4732ba37773036c76727bb5c972015e0a702545eb6e04f2ae6d484e216b489cab67e2c254672505ee669694b465578d28654f0aa56532fe6f64dd002d6454f41b63a2d129635b06aa62e9936162b82ee461785dc76129fc91601e514f5f8f90205ed78d075ea2fec65e53da215e38c1ca5d6788df5c3bc2f05c07793b5a59926959de662e591270ca590f8fff590af4f358c45f7957b8c1a9575de7b056b7767b5620b2f855bbc2cf541816275416692653e937c452bf9ad0
  | 6, 2 => 0xddeeb6caddba2febdd70d815dd4edb63dc3da60ddaaa4efbd9d7bf3ad8d62e86d7ed9c51d77f6030d6f0d7f4d646021cd5826156d450a112d1f7b11bd12d4ba0d0c19461cefd5ce3ca9768fcc9d2456ac9c6db22c9439cb4c8d365f5c8ad4136c57eea89c4ebd212c4ea581ac2864fbdc21ee09ac18e75d8bd75e452bd559667bd3c2ff6bb8ed1c3ba31b942b96108cfb79c13ecb725ab2bb6f1f0d6b2858c94b2854c23af262ef5aeda0e73ae466035ab17a117aa892243a9e6da72a9d20151a1b011a1a15e69019e5c47159c4dcad59aabe5bb9a7d17b497dc46f49525667592e3201b911bc24f8f37e9a88e478d618db3ba8d8cf978fa8ced32748b72df23
  | 6, 3 => 0xff55283cfed3f6a6fe87c678fe063f6afdfe1b00f8e96de0f69484aef5d78a13f5a02ad8f336732ff22e59ecef8a1e49ef4ab413edaf1a7bed8cf50cec4ee699ec0a5b8cebec6009ea44db17e704dad0e6626a66e56c5fe8e5252b7ce3286e73e168d7a3e074e610de9e2b8e
  | 7, 0 => 0x11191dab10e7060f10d0e7411055792e0faf18c30f9881540e6fa2b50e5087eb0e150fb00dd76e550dcc7ebd0db699dc0d1c85c60cfefdb80c63c9de0c4aed7e0c33e2950c0893570bf8a5f40b5dff560b4e86960aa1d79e0a6e173a0a35e04f0a2f15670a0cd57a09cf7e1109a3bfc108ff05a508de5eac08a4d8c40891d3ec0854b33407f001d107950f8f0765b01d06e6a5af06a58873067fba650668f82d06477c68062a64c905b0d54a04d04f7504c274a20467185f034829b8032b7c5c03121f5602de22e102d6b59702ca9e94029be8b60220a752020b3b2e01db182601cb171101c0a2e7016d22d90135b61100b2724200a61875006f46740041bcb5
  | 7, 1 => 0x2086e9f02014f6c61fffbe7b1ffdbfd21f0a80901ef00a5a1ec9a6f71ebb6f221e4c00cf1dfcf5671dfc94721db724be1d1043301cf31e341cdfae901caf01861c9abb011c9097a41c8e841f1c1b4f211be46c4e1baa94c31b93884a1b11a84e1a9f54d81a48036e1a42a17d1a3eddd019f6e38119f698881935201219011df918d7ba70185335d217f82e6017dcf0d817a3412917a19428175e0d311737ffdf170a52ec16d5794f16a70093166030cc1610978315e7beba15a62dff158ea45c1588e0d61545b6f71491a82d146ac20b13fdc17713f61b8c13cca60e13b7452f13870ab2134bd76912d2a8801264948511c0a2fc11b08d6d115cf0b711523d8b
  | 7, 2 => 0x2e31ebd12da28bf22d8fa4172d6e343a2cf1b2a32ce0e2382cc663a72c9b14692c9534402c76e7bc2c5edd722c4f33532c46766c2b895bc02b6ded562b6264c42b00135a29ffda8d298f04d929869ad52981196e2970dfbe293a71f928fb3b4428e7344628be2971289e16f42891e9e228108e07280bb4fa27fd4f1127de9f9a279c0d67277ca5ed2757fe68274327e32736b71326ee341926e631ac268b5817267a268c265d7657264359e6254d36b024dbb8c0245d917e23daaaca232ad979231abb22231151c22303c0fb2271615e22138c0221f97daf21f50d4021df052321bf37782155d0df20f2b3e120d44a1520beddf120a2b74020917237208cfc25
  | 7, 3 => 0x3bfd6cdf3b9b79313b8dcaae3b6da7023b41eb9b3af7f12a3abcb91e3a20587b3a12801f3a04e49639900e233969f3d6390a1faa38e0563c38679cff38329182380e21fa371bbcba370446063684790b3652973f364a8554363e06d336269e4a35f51fdb35d2ac5935aeeea33571436634ffc1cf34fd8f9434f8a72934b1ebf2347febe23449c64133f4f10c337549813315346132fd0eb532e9f3b532988ce5328181fc327dfa05325632be32385ea93233e70f31901db03154b86e3120926e30ea050630d7436830c18748308397ec2ffa5d812ff93a332fca71a22fa77c282f81dc8a2f4f3ae72f3d88d42f3605002f2bfe132efc0c8a2ea2529b2e7fc1ae
  | 7, 4 => 0x4c5802a94b8645984b5f680a4b526d134b1d24574afd03094ac55ce94aa28d594aa191504a80849f4a77870c4982a83a4975261f49701c61496638ed494aa0a1493c112548eba98648d1af4748a6f85548471d164842a79c483e998a47deb861477cf7594747644a470492d1469f8cee4699e124466e1b24463433174603dc304575c7ca44c5664a44bd3cae446036eb44119b1b43e9dcbf43c39038436c9d5f4333cf5442f682b2428bfec1427d6d00425cbab841e127b141c2a77b41353852412de94d40b4bc8040a8b003406ff8b6406732c93fbaa9753f565a033e9706b43e5784fc3df1af803de036ca3db910c83d6d90453cc63f523c58ab683c26095c
  | 7, 5 => 0x5e0842b65e0501665ca815a85c51a3b65bf9ce315b6771f65b5bdba75b5b2b705b5574845ae63bb05a659f515a25d2055a03fad359c0a23558b6388d5843081a57ec4b7057850145577b60b057105f8756b5173b568cc1dd566e4b1d56522feb5638337355fa010c55e5f96d559f2ef5556ff94e556ef3b3551bf51d5462dc1653da855c53b74a9a539ee2765340ee3e533f520a5320374052d54df252c314aa52bede4352b0354c528bda6c51e73980517d032a5149e0dc513ee58f512a4ed8510786b550d842ac501af78e4fd24aa64fb0c0464f9b58fd4f3dc68f4f2f8ef04ee0a3f94e6690584e3631694e04f6154db0bbfa4d9dd3c94d5c74de4cbfb126
  | 7, 6 => 0x6f3bc62f6f25e08c6ea2cc196e93a4626e85793c6e6c0d696db19ede6d7205746cf2dada6cb71cf26c6033e76c38d4e96be091026bbdf88e6b7f01cc6b25f0816b12ba756b00bbd16ac05b686a7ae5b86a5d6d8d6a0c04bf69fb154c69d17f0b69cebe9e69a56e2a6989a0f66931d89668f20d4768aa72556884795d6810395f67daed8f67be211367626fc1675cdf6967429e446732415f66dda01166c92d046667d36465f834e665e033c665a3f96a65a1aa9e6565243c6546d6d464e4a61b64c6542264271bc1629bae856279d816624f41de620cfb8261e77217610e0eaf60e70ced6062c1745fe8db155fe378585fce97245fb2d2c55fae29bd5f57bf11
  | 7, 7 => 0x7e1cc0b37e0913087db005917d6c15fc7d475ee27d1b52c67ce4ea477ca54b707c58bdbc7c12f6957b87862a7b6994847b5428607b32a4e67b2246947b0c71ee7a7d1bd87a4ecad67a2908687a180f4e79f31e1879a807f879945916798842d3797f781b7929fe9e77919002776d562d7713c9a176f25705769aab277679e2cb7671f94a7610b79675ae762f75ad674975990a0b7567283f7538e7a87533679174ffc07c746ee873746a552e73a8c54e7321822a7318b35072723b47722e46e571f0a601716ac3be713c407e70ed560c70abd6ca7093c980709007b3708c04e0705a60a2705705596ff9e2aa6fb0790f6fa2f1186f8996a36f884b696f70c688
  | 7, 8 => 0x8f4736618f212ce38f203fe48f0e14ce8f0c4d9d8ef811bc8ebddac68e441ff08e112fb38e0bc07a8da15e9c8d86e2c18d5206248d4c72af8d391bff8d32f1478d1a424e8cd964bb8cc75b0d8c4736428c3f7de58c3351a28bd3b9018bc33f108bbf66068ac96ee189d9ede9896f9573893cf367888e14ad8876fd148850a2258801cbff87ef607b87e6404787de59af87741d35875cc5a7875bae168706894b86b91bde8698f625868e90528676cf718658a74c84de186f84b54a5f8496e31e84518e92841491ff83b60a8a8395fa1283616f5f8327345182649a208248605482483f678225cf0181bff50580c75af880980f6f7f570ff07f4ad11a7e44617c
  | 7, 9 => 0x9ce934b19ce38a169ca707e99c6159889c54b09a9c5450049c542b6c9bf698ed9bc877d49b78c7539b7673659b3dfa729a8db0ae9a7c02f69a383f6a9a057c5799eba47299a96ef6998ff080998e81dc993a63059908ae5098c4220c98b6c5099886f9ef985575dd980a52c197b87b5b97976eaa979656a2975b89c19749932f97332a1496ec295d96999245967d22f8966ae86f965daa89963086bf95fee26795d7360a95bde2609582dc1d95558395945846b49430861d93ff3e45935d902192cbdb9a929e47d192974956922ad53c921dec9491bbdcff91a06b6c91238f3e9110daea90fd3acd90e3b91890c3e848901c17b5900d9bf08f7af9a48f79b85a
  | 7, 10 => 0xadbe34a5ad789949ad5428b2acbd1471ac9d4b7eac823f27ac5bd2c7ac16f3faac124d99abf7a0eaab951a5aaae040eaaa5056b2aa393c06aa1d5a1ca931b315a92d13a9a92095bfa910b83ca8f78aeaa8b2df49a81ac8e4a8069e47a6d67604a6b7216ca6b4d2a0a6572f44a593597ca5151a39a4d3afe8a47ea962a4001112a3f43a8ba3678678a3120dc9a2feb719a2d7f20ba2d4b0bba2d128c4a2c6791ca28cf627a2836283a232df28a147638ea0fc0317a0c97d86a0a7deefa08d7b9ca037214ba01da0619fc2967e9f73db939f5f43ea9f017de09ef5815a9ed2da6d9e5a14da9e176ecb9dbfc3e49d7261319d46d0fb9d39b84f9d1992669d12b76f
  | 7, 11 => 0xbabc7905ba7e2584ba2102eeba1fafb0b94cd0e8b9375b9fb9373e31b8f2a84ab8f1c043b8adcae5b89cd3d3b89a4bd5b895ebd7b87874a3b78e6097b777c4cfb711ff57b6e659ccb6c19e31b6a08b01b6a0808bb678c9cab6225a98b5f12616b5d0ae22b5b984eeb5a4d64fb59b6368b57b861fb56e394bb55bb435b50f4362b4d2b738b487db9fb4812493b44a1b23b4098ec8b3dd09e5b2df2d80b2bd564eb2b75b7eb2b0923cb271c022b1da8becb1c24a7fb1a32fb5b13acbfab0b93c27b03607c1b02dfc91aff6235bafda119bafc067caafbc9d27afa095e0af7b352aaf78afc3af778b0baf52a14baedbb414ae466035adf88a58adc1bc9cadc0bf04
  | 7, 12 => 0xc91f39abc91bed65c90df1b9c909674cc8807e8fc813aa97c792c82ac76bcf4ec7185bc7c6ab4321c67ed741c66834e2c6473680c639282cc5bbbe75c5687563c56630fac53d2625c537b917c4d737dbc4c30ea2c4a87a0dc45af3f8c44606acc403ad38c3eaac78c3977027c38757b6c353f05dc2f9e984c2c5603ac25dd3c5c212f17ac1fd2207c1ef4465c1d96180c19d0f9bc1894602c18604b2c15ab574c148890ac138de42c0b3447cc0b0e801c047c27ec000232dbfdc2143bf4c849dbf2e94b3becc7e94bea16afebe57f228be3080c9be1f067cbdcc3961bda6d551bcdc24c8bc8f5deebc8cd5b6bc7cbc86bbc40b66bb5dcec1bace1b3bbaca1b44
  | 7, 13 => 0xd88265d2d8465216d8236edfd8034276d7c7e918d7c0e84fd79fc674d74b9fccd739dc77d71006a7d6842d59d654ba97d61f5ae6d600ba5dd5f4d95dd4fca1f7d4d97a80d4c81b18d496b3a4d46da0e1d46a395dd43ee6d4d41d7356d40d082cd39c51fed31ed56bd28a48fcd275bea4d202a09cd1d9204fd1b12bfdd1a91410d1834255d1516c83d140e82ed126340dd10f2d3ad0e5aa67d0c6a752cfdc693acfd4ba76cf007eb0cefd5ce3cefcf6b9ceb75b5dce08cc85cd886acdcd3d5fe9cd27f3c5ccebd7fdcc9c318dcc88d239cc496e56cc2db398cc2cda98cb4ddb4bcb214f4fcb1388dccb0b16d7caf61bb6cac3a190c9a179e3c9701a01c945605b
  | 7, 14 => 0xe5fd3d0de5eb0704e5dd8716e5db0c17e5d3c32de5d309aae5a6d24de53031e4e47c4251e4721336e4607d3ae43dce63e3e840e8e3ce679fe36cade1e329c42fe2dbfd61e2443485e243d4c0e24042b0e2269ec9e20967a4e1db0a1ce1a5e8c6e1a18727e168d7a3e1477028e13de105e123dac1e0f8803fe0e1e53ee020ede8df7e4a35df6f9a27df675661df5a293cdf565032de50faa1dd749ccbdd6ea5dadd455094dceecd67dc9f5b07dc4e494fdbbbd8b2db57c61adb2e107ddb2d59dedafb4c6adaf9a3fcda9839bdda7d8061da706628da312c59da208f12d9ec8cf9d9d74a0ed9c529f5d9b38a9fd9653f2fd94a3badd8ef9a06d8b8d13ed8b84927
  | 7, 15 => 0xf0b3f493f0af8180f05a6807f028f7d4efeb3a30efd19e52efc2f81cefc08131efaa685ceee42dfdeed5d4fdeed4678eee9f484bee5c41c7ee413231ede06791edc8dd90edb1d2a7ed8889f2ed853575ed828e9eed7f06a7ed4a3ecaed30e0a1ec5b0c38ec1a5c24ec1a55b1ec0c0acfebea2dceebcdba36eba62559eb8207cdeb50b2f4eb1ba777eae07d5beacb7e44ea894b3cea5c4ebeea216b43e9d2a346e9a35f3de96b3a0fe9462736e8f75c4ae87e4c4ee87bdcd7e878840de82e1261e825493ce7e1bd1ee7ce666ee7c77049e7a49ab9e7962871e776c717e75ca57ce74bdd42e7028e7de7014dfae6c05901e6c04563e6a6da8be69994e8e61f7211
  | 7, 16 => 0xff32eff5ff0e5f39feff169ffed634b2fe427481fde618fefd9c6aa0fd8d0b63fd3d5f87fd04cf7ffc921f35fc6db308fbe50d2bfbcc198dfb9fd784fb914d86fb0291e7fa6d2ca9fa6b12bdf9f3480af9deadd5f992519bf96f133ef9573119f9494da8f93ef24ef92dde05f90298b2f8b10098f8aa079bf88aecd1f86e9ce7f84907b6f7bb82e7f7b7c216f7aedcd5f7a652a3f798f85cf79672f5f7502fe2f6be1b59f6a57ecdf642f83df5636062f55246cef5353541f4a87c20f49dd205f48b9148f3e928d1f306711df2f19ae5f264f621f22a66b7f22a077af19ff405
  | 8, 0 => 0x179e9253166078f415ecdf7b15c9f8f4155b231b14e4c63813e066d313e03d4013b9b29913a622901398ef50133beb4813172ba712859ef0127e0843120d0f3e12034bf411f2fca411afeca811aa665d1147512f1134d98b10cf47f7102bbd8d100ddd37100673930fd78a7a0fc3b1df0f0eb80d0ebf39420e5087eb0dc84fe20cd5cba30c96cc030c773f860c61d3620c5d09e50c51f0e90c3965cf0b2a663c0a7c280e0a7b81a90a79ceff0a6e173a0a4c40080a1fa6d608f35af207c4f17b074f5184072f7f9a069910f80681adb406313f6304c0635404782a1603c5ab72030b9f2e02c61e3b029f3d0301dbcf0800ddf2a300cfb35b00af7f7900274461
  | 8, 1 => 0x2d8fa4172d5db3a82c07c3d52c05ae5b2be090c12b7606152b6edaf12b61d0852b1fd4852ae4618f2adb030f2a92cbe42a68cb132a4383fa2a23fcd82a134ad9299e18fb292cd5a028e43b1e28d33cda2770017726e769e8263c19f42629e4ba25eb3ab625050bbd24582c8423d4433c23c8f7f122e2f89f22643afd224ab5592192b39b211ed87820d53b2f20d44a151fdcceb81fa9e4991f62a8161f598dcd1f233dd11ee09f861d6cc1251d6b14241d29cf891cf51ab41cca14431cb620801bfa5e071b7a5e6c1afe2ed51ab0bdc01a8a871e1a69146e1a5449f419cec221194af0fa191da05119056fde18d98dac18d249fc18c949bb182316f117beeb92
  | 8, 2 => 0x4201285241bedf38416b83fa41579f7d4129e34b40bb7374404f1c0b3fb432f63fa2db913f6bf1183f565a033f3c68383ea9d6383e8e344a3e70b6583d79f0be3d421e443d0801793c82caf53c1a0eb13bef7fd43b772aa23ac240543ab9038339b5888339a231d33969f3d63958a0f3394f0793393070e138d659e238b59803379bce5137933a5537839df33758d8c136703f89360b263135fd6649351f28e734fd8f94346eef693415ef49340a2dc333fa8a6f33dd330933c660013380ffa732f7a62632d3b47832c6f13132624d2e326090e2321af59831e4c1ee31caa44b316461b0315793512f407caf2ee480802ecb0af82e8161812de250752d9c2f0a
  | 8, 3 => 0x5a10bfd65968daf458afec9557fe302e57f54dac5790b90a56e8bb2356dcfc7456cab36256bc14ea55802c59555817c9551bf51d548865cf547a381d546fb41b53af9a6d53a138d55398c6f2536d36bc53203740530624a652f4ce4052d9dbb352c74340529792315287781551e8ca485146eedb4fd860234fd261444fb656414f3dc68f4f23b3f54ef8d9b44ee79c974ea4dd984d8b8bdc4d6518eb4d4d1ae64c976bcf4c3ede224c197ce34beff0934b8cf7014b8bd0864a80849f49e3d24e4982a83a48812873485d335648262bfc47aa86504747e7a847311ff74729fcca462e36a1460f7327454ab35b451b37f944cc331244a1f9124464ac9d4210a9cf
  | 8, 4 => 0x6bc50eb06ba5f3e66ba28d866aad1ab56aa615616a971b2969a020e9698745fb696c7d4d68cac95767e462e867c38335670c27f966d67f9366a83bea66a00faf6696369666849277661c891c65ac0cb865a9e55465a3f96a65a071736589e6d0657e3cb1655ad617653f83766341849a62fdb38362ece9106256236e623d59bb61c4ca0961aab76f6170563460de9ed75fe8db155faa0f485f9c88fb5f23f9495f09e6af5ed814615ec4e5225e76f40d5e46c38d5e10b92b5dfdfb1f5d2be6265d220a4f5cf92bd15c5f392f5c4f4d0e5c09abb45be0a0df5bd6234d5b104e755abc8ed05ab1743c5aa50f235aa362225a718fc25a659f515a3189ca5a2ad270
  | 8, 5 => 0x7e29b6107e29734e7e1a41d17dbe67387cd1c3137cc8d37b7c112c327be224367be06ce07bc5fc4b7ba151157b71e4607b6994847b4f81ea7b0410d47a915ed17a72d5957a71e2597a4a86af79eed83c79eac4a479e8677d79925e63796de2c7781bbe8877d5462577a9b5ef775fe21d771805597703944876ce827376ccd5727656ba3b7610422375ae762f75a33844756a51b37433b9e77432ac4a73f2d57473d6544573c806ee739aba4d733d97b772ddcc4d72b08f1671d18b37712eded370c409cc709007b3700d6a296f9042026efb5b9c6ec6e9996e6463096def1a866ddf9bf86ddf391b6ce1db266ccba2d86c3fb0cc6c2af9786be59fe46bdfc991
  | 8, 6 => 0x90f3b9b090bb5efa9089b001904481bd903fd50c9016997d8fb8059a8f7e85b78f2793da8e9eb3de8dd25d7f8d8d8c8c8d6196138d2ca4e58cf9d90f8cf5db518c5352438c39ef2c8bf9ac1f8bd8affb8bd5dd3d8b46ae338af104c38abc432d8a80765f8a59084f8a31c0758a2e6d01897f98c8891d8b73890870db887fc317878f7c00873abcfc87229b2986df1b5f86cc728e869920c38679d8ee863e8dca85618e77855fe17684833e2e846c584a84554d61843c13038429fe238379858d82af41db82912c538245fc6c81a96b4a81825f1680ffc97880bf2f2980761e008065600a8059a2527f3218677ee8f9c37ee18e567ed6088b7e5546467e439ce0
  | 8, 7 => 0xa69ea38aa641cd3da5131d6fa4f402a5a46d1040a3d2fef5a3bc95ada2dc573ea2ac0e11a2856c09a22ad984a1893cd7a1227608a11191f4a02f27bea01ea3699fdffdca9f7083209ee876949e937c8b9e7fde839e3da5289d5b548d9d4346a79cc887c49c702a6a9c5450049c0fc3bf9b2729919ac5a49b9aa275e79a6fb1559a6434249a24df759a1ae87b99f3538199eba47299d191d89980045f98c4220c98a02c339856c76d980b97869749932f973ed5bb971b78fa96bfd52d969dce7695f6170295beaa3695b644f095a94f0e9575775e9430861d93ef512a93b4f316936e5d7d928887e59258643392271bc392251e76916cbbed913ca0a891329477
  | 8, 8 => 0xbe46a967be3cff8dbd29a123bcfa3e40bceb6dddbcb47917bc61b383bbec2fc5bbe65413bb73ec4ebaf6b536bac7e909ba7e2584ba6412eaba5dd02cb9a9397fb917cd8fb91526ddb8a6039ab89cf869b816bc4ab7f3667ab7bcff6cb777c4cfb7304f88b6e81122b6d8d75bb6b87180b6a9a102b68da774b54ee1f2b5416367b359fd8cb2eae545b2c3d893b2716118b1b9b89cb1b07a29b12b8a76afe6373aaf7b352aadeac070ad3efc7bac857047ac0707d9ac03c689abd6dc81abb93d63aba938e9aba72f48ab8343f3aaf8f363aaab0016aa57ed2ba976233aa9663719a9167427a8fc6209a8a06769a854886da850758ba7d6ccb2a7325707a6c36e48
  | 8, 9 => 0xd4faffb6d4289873d4029aa7d33a43c5d3261dd9d303e22ad300a4b9d2ef6187d2ef3c3dd2e7ae7fd292fa8ed2093797d18f0176d170931fd157a9bfd0cad57cd0a58c92cf83d0f6cf7e006ace077de0cd75390ecd3d5fe9cd2c68a3cd27f3c5ccf611f9cbc2a3a1cb9ed109cb56f0a8cb078035cacc134fcaada87dcaa8a944ca6f605dca30b375ca247a61c9723d2ac93813c2c8f9ad78c8df9adec77abe22c749d4ecc701aeafc5abd77cc5abd254c57e8c6bc520b378c4c3a943c44606acc401c7bcc35c2706c33e8f23c31a71ffc25b793ec2054b3fc1c961a3c1c7c6d9c1a17268c1666d39c1162fb5c0b1d38bc05ae385c01f313fbf344d4bbea0b357
  | 8, 10 => 0xe9b0e5b2e98d012ee98519f3e955a311e92f5526e90c618ae8b74285e7b46f4be7ab016fe7a23e5ee646e807e5d309aae5b9d19ce5b3348ae548998ee5439b84e4ee52bee48b24f7e4326305e42de242e3e7eb29e3db6be9e28d7487e1b418c1e17f6a1ee168d7a3e145aa89e1424fc0e0cbdd21e02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdbee33df995cf2df7e4a35df752a01df632782df333469deea97d0ded08536dec9a6b6dd836026dd5b6bc8dd2d8388dd2676c2dcdb46dbdb9cc1d4db1f1e4fda3e4308da3bba91d9d74a0ed980a4dad92f797bd8bf007fd8a058a1d86244efd76b586dd7575791d744e4e4d6d9413cd6416443d56a2110d54d50f2
  | 8, 11 => 0xff958801ff42f187ff27f417ff26a433fea82cddfe1aa226fe02d276fde618fefcfd74c7fc53be82fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6faea3f8cfa3b72c5f9a74440f9305a69f88aecd1f886cad6f7705476f6b1a46cf65a6128f5fca222f5d284e5f52ca743f4ea3e47f4c26ffbf4ae1d67f4abbd70f4a87c20f43ab31cf42ebc7ef2d80fa1f284aa95f2721ab8f20aecb0f1714c2bf1551f9cf0fd7c3cf0fa02bdf0c94cbfef56e089ef463ff4eee682d4ee9ef714ee43f5cfee287bffedaebc5ded11c5d7ec7d476eec02065cebbf6fd7eb9a0147eb96dffceb6e52dfe9c11186
  | 9, 0 => 0xf4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2be137c31b777c4cfb398956eb0f7c4aeac905a35abfe9dd5aa83b7faa4f402a5a31aba40a11191f49222e770904481bd85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc4328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd15d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccc00cc00cccccccccc00cc00ffffffffff00ff000000000000000000fffffffff0f0f0f0fffffffff0f0f0f0ffffffffcc00cc00ffffffffcc00cc00ff00ff00ff00ff00ff00ff00ff00ff00fafa0000fafa0000fafa0000fafa0000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffccccccccffffffffccccccccfafa0000fa000000fafa0000fa000000f000f000f000f000f000f000f000f000cc00cc00cc00cc00cc00cc00cc00cc00fafa0000faaa0000fafa0000faaa0000f0f0f0f0f000f000f0f0f0f0f000f000ccccccccccccccccccccccccccccccccffffffff00000000ffffffff00000000
  | 0, 2 => 0xffff0000ffff0000ffff0000ffff00005555555555555555555555555555555500ff00ff00ff00ff00ff00ff00ff00ff00000000ffffffff00000000ffffffff0000000000000000ffffffffffffffffffff0000ff000000ffff0000ff000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffffffff000f000fffffffff000f000
  | 0, 3 => 0x33003300330033003300330033003300aaaaaaaaaa00aa00aaaaaaaaaa00aa00fffaff00fffaff00fffaff00fffaff00fa000000fa000000fa000000fa000000fafafafafafafafafafafafafafafafafffffffffffffffffafa0000fafa0000fafa0000fafa00000000000000000000ccccccccccccccccc8c80000c8c80000
  | 0, 4 => 0xf0f0f000f0f0f000f0f00000f0f00000ffff0000ffff0000ffff0000ff000000aaaa0000aa000000aaaa0000aa0000000505ffff0505ffff0505ffff0505fffffffffffffffffffff0f00000f0f00000fafa0000fafa0000fafa0000f0f00000ffffffffff00ff00ffff0000ff000000aaaa0000aaaa0000aaaa0000aaaa0000
  | 0, 5 => 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0ffff0000ffff0000f0f00000f0f00000f0f0f0f0f0f0f0f0f0f00000f0f00000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0333333333333333333333333333333330f000f000f000f000f000f000f000f00
  | 0, 6 => 0xffffffffff00ff00fffffffff000f000aa55aa55aa55aa55aa55aa55aa55aa55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffffffff00ff00ffffffff00000000ffffffffff00ff00ffffffffff00ff00fafa0000faf00000fafa0000faf00000cccccccccccccccccccccccccc00cc00f0f0f0f0f0f0f0f0f0f0f0f0f000f000
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00cc00cc00ffffffffcccccccc00000000000000000f0f0f0f0f0f0f0f0f0fffff0f0fffffff00ff00cc00cc00ff00ff00cc00cc00ffffffff00000000fafafafa00000000ffff0000ffff00000000000000000000ffff0000ffff00000000ffff0000ffff
  | 0, 8 => 0xfa00fa00fa00fa00fa00fa00fa00fa00ffffffffcc00cc00ffffffffc000c000ff00ff00ff00ff00f000f000f000f0000000ffff0000ffff0000ffff0000ffff00ff00ff00ff00ffff00ff00ff00ff00f0fff0fff0fff0fff0fff0fff0fff0ffff00ff00ff00ff00fa000000fa000000ffffffffffffff000000000000000000
  | 0, 9 => 0xff00ff00ff00ff00ff000000ff0000000000000000ff00ffffffffffffffffffff00ff00ff00ff000000000000000000ffffffff00ff00ffffffffff00ff00ff05050f0f05050f0f05050f0f05050f0ff0f00000f0f00000f0f00000f0f00000ffffffff00000000ffff000000000000cccccccccccccccccccc0000cccc0000
  | 0, 10 => 0xffffffffccccccccffff0000cccc0000ccffccffccffccffccffccffccffccffff00ff00ff00ff00fa00fa00fa00fa00fafaf0f0fafaf0f0fafa0000fafa0000cccccccccccccccccc00cc00cc00cc00ff00ff00ff00ff00cc00cc00cc00cc00ccc8cc00ccc8cc00ccc8cc00ccc8cc00f00ff00ff00ff00ff00ff00ff00ff00f
  | 0, 11 => 0xaaaaaaaaaaaaaaaa5555555555555555ff00ff00f000f000ff00ff00f000f0000000000000ff00ff0000000000ff00ffccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffffffffccccccccff00ff00cc00cc00fefeccccfefeccccccccccccccccccccfafafafafa00fa00fafafafafa00fa00ffffffffffccffcc0000000000000000
  | 0, 12 => 0xcc88cc88cc88cc88cc88cc88cc88cc88fe00fe00fe00fe00fe00fe00fe00fe00ffffffffff00ff00f0f0f0f0f000f000f0f0f0f0f0f0f0f00000000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a000000000333333330000000033333333f0f00f0ff0f00f0ff0f00f0ff0f00f0f0f0f0f0f0fff0fff0f0f0f0f0fff0fff
  | 0, 13 => 0xfafa0000eaea0000fafa0000eaea0000ffffffff00000000fafa0000000000005555ffff5555ffff5555ffff5555ffffccccccccccccccccc8c8c8c8c8c8c8c8ff00ff00ff00ff0000ff00ff00ff00ffffff0000f0f00000ffff0000f0f00000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0fffffffffff0fff00000000000000000
  | 0, 14 => 0xf0f0f0f0f0f0f0f0f000f000f000f000cccccc00cccccc00cccccc00cccccc00ffffffffffffffffff00ff00ff00ff00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffafaf0f0fafaf0f0f0f0f0f0f0f0f0f000ffff0000ffff0000ffff0000ffff000000ffff00ffffff0000ffff00fffffffffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 0, 15 => 0xaaaa5555aaaa5555aaaa5555aaaa55550000ffff0000ffffffff0000ffff0000ffffffffccccccccffffffffc0c0c0c0000000000f0f0f0f000000000f0f0f0ffafafafafaaafaaafafafafafaaafaaaff00ff00ff00ff00ff00ff0000000000aaaa0000aaaa0000fafa0000fafa0000ff0000ffff0000ffff0000ffff0000ff
  | 1, 0 => 0xfafafffffafafffffafafffffafaffffffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000aaaaffffaaaaffffaaaaffffaaaaffffffffffffffffffffffff0000ffff0000aaaaaaaaaaaa0000aaaaaaaaaaaa000005050505050505050505050505050505fefe0000fefe0000fefe0000fefe0000
  | 1, 1 => 0xfcfcfcfcfcfcfcfcccccccccccccccccffffffffffffff00ffffffffffffff00aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffff00000000ffffffff0000fffffffffafafffffafafffffafafffffafafafaaaaafafaaaaafafaaaaafafaaaaafffffffffffffffff0f0f0f0f0f0f0f0cccccccccc88cc88cccccccccc88cc88
  | 1, 2 => 0xfaaaf000faaaf000faaaf000faaaf000faaafaaafaaafaaafaaafaaafaaafaaafffff0f0fffff0f0fffff0f0fffff0f0fffffffff0f0f0f00000000000000000fafafafafafafafa000000000000000000ff00ff33ff33ff00ff00ff33ff33fffafafafafafafafafafafafa00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 1, 3 => 0xffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffffffffffff00000000000000000000fafafafafafa0000fafafafafafa0000ffffffffff00ff00ffffffffcc00cc0000ff00ff00ff00ff00ffffff00ffffffaaaaffaaaaaaffaaaaaaffaaaaaaffaa00f000f000f000f000f000f000f000f0
  | 1, 4 => 0xfafafaf0fafafaf0fafafaf0fafafaf0ffffffffffffffff0000000000ff00ffffff0000ffff00ffffff0000ffff00ffaaffaaffaaffaaffaaaaaaaaaaaaaaaaffff0505ffff0505ffff0505ffff0505ffff0000ffcc0000ffff0000ffcc000000ffffff00ffffff00ffffff00ffffffffffaaaaffffaaaaffffaaaaffffaaaa
  | 1, 5 => 0xfffff0f0fffff0f0ffff0000ffff0000aaaaa0a0aaaaa0a0aaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaaaaaa00000000ff00ff00ff00ff00ff00cc00ff00cc00fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0fff0fff0f0f0f0f0fff0fffafafafafafafafafafaf0f0fafaf0f0ffff0000fafa0000ffff0000fafa0000
  | 1, 6 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0055554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffff00ffffff00ffffff0000ffff0000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0
  | 1, 7 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0aa00aa00aa00aa00aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aaaaa8888aaaa8888aaaa8888aaaa8888fafafafafaf0faf0fafafafafaf0faf0ffffffffffffffffffffffff0000000000000f0f00000f0f0000ffff0000ffff0000ffff0000ff000000ffff0000ff00
  | 1, 8 => 0xff00ff00ff00ff33333333333333333030303030303030fff00000fff00000fff00000fff00000ffff0000ffff0000fafa0000fafa0000f0fff0fff0fff0fff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaa
  | 1, 9 => 0xffffff00ffffff00ffff0000ffff0000ffffffffeeeeeeeeaaaaaaaaaaaaaaaafffffffffffff0f0ffff0000ffff000000005555000055550000555500005555fafa0000fafa0000aaaa0000aaaa0000fffffffffafafafaaaaaaaaaaaaaaaaaffffffff33003300ffffffff33003300ccccccccccccccccc0c0c0c0c0c0c0c0
  | 1, 10 => 0xffffccccffffcccc0000000000000000ccccccccccccccccccccffffccccfffff0faf0faf0faf0faf0faf0faf0faf0fa0000000000000000ffffffffff00ff00ffffffffccffccffffffffffccffccfff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0fafafafafafafafaaaaaaaaaaaaaaaaa55555555550055005555555555005500
  | 1, 11 => 0x55550000555500005555000055550000fffffffffcfcfcfcffffffffccccccccffff0000cccc0000ffff0000cccc000000ff00ff00ff00ff0fff0fff0fff0ffffafafafafafafafafafa0000fafa0000ffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 1, 12 => 0xaaaaaaaaaaaaaaaa0000000000000000ffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa00ffffffffffaaffaa0000000000000000ffff0000fff00000ffff0000fff00000fefeccccfefeccccfefeccccfefeccccf5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0aaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 1, 13 => 0xffffffffffffffffaaaaaaaaaaaaaaaa0000fafa0000fafa0000fafa0000fafaffff0000ffff0000ffff0000f0f00000fafaf0f0fafaf0f0aaaa0000aaaa0000ccffccffccffccffccccccccccccccccfff0fff0ccc0ccc0fff0fff0ccc0ccc0ccccccccccffccffccccccccccffccff00000000000000005555555555555555
  | 1, 14 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0f000ccccfcfcccccfcfcccccfcfcccccfcfcfffffffffff0fff0fffffffffff0fff0ff000000ff000000ffff0000ffff0000aaaaafafaaaaafafaaaaafafaaaaafaf33333300333333003333330033333300fff0fff0fff0fff0f0f0f0f0f0f0f0f0aaaa00aaaaaa00aaaaaa00aaaaaa00aa
  | 1, 15 => 0xfffffffffffffffff000f000f000f000cc00cccccc00cccccc00cccccc00ccccffff5555ffff5555ffff0000ffff0000ff00ff00ff00ff00ee00ee00ee00ee00ffffccccffffccccffffccccffffccccf0f0fffff0f0ffff0000ffff0000ffffffffffffffffccccffffffffffffccccffff0000ffff0000ffff0000cccc0000
  | 2, 0 => 0xccccccccccccccccccffccffccffccffff00ff00ff00ff00aa00aa00aa00aa00ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffff0000eeee0000ffff0000eeee0000fffafffafffafffafffafffafffafffafafaf8f8fafaf8f8fafaf8f8fafaf8f8fafafafaeaeaeaeafafafafaeaeaeaea
  | 2, 1 => 0xf0f0f000f0f0f000f0f0f000f0f0f00aaaa0000aaaa0000ffff0000ffff000000ff00ff00ff00ff0000000000000000fffffffffffffffff0f0f0f0c0c0c0c00000000000000000ffff0000ffff0000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffff00ff00ff00ff00ff00aa00ff00aa00
  | 2, 2 => 0x3333333333333333333300003333000005050000050500000505000005050000555555555555000055555555555500000a0a00000a0a00000a0a00000a0a0000ccfcccfcccfcccfcccfcccfcccfcccfc00000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaffccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 2, 3 => 0xffff0000ffff0000ffffffffffffffffff00ff00ff00ff00ff33ff33ff33ff33ffffffffffffccccffff0000ffff0000ff00ff00ff00ff00f0000000f0000000fffffffff0f0f0f0ffffffff0000000033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00ff00ff00ff00ff00ffffffffffffffff
  | 2, 4 => 0xf0f0f0f0f000f000f0f0f0f0f000f00ff00f000ff00f000ff00f000ff00f000ccffccccccffccccccffccccccffccccf0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffff33223322332233223322332233223322cc00cc00cc00cc00cc000000cc000000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5
  | 2, 5 => 0x33ff33ff0000000033ff33ffaaaaffffaaaaffffaaaaaaaaaaaaaaaa33333333330033003333333333003300fffa0000fffa0000fffa0000fffa0000ffaaffaacc88cc88ffaaffaacc88cc8805050505050505055555555555555555aaaaaaaaaaaaaaaafafafafafafafafaff00fc00ff00fc00ff00fc00ff00fc00
  | 2, 6 => 0xcccccccccccccc00cccccccccccccc00ffffff00cccccc00ffffff00cccccc00fffffffffcfcfcfcf0f0f0f0f0f0f0f0000000ff000000ff000000ff000000ffffffffffffffffffccccccccccccccccaaaafafaaaaafafaaaaafafaaaaafafaffffffffffffffffffffffffcccccccccc00cc00cc00cc00c000c000c000c000
  | 2, 7 => 0xff00ff00ff00ff00ff00ffffff00fffffafafafafafafafafafafafaf0f0f0f0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcf0000aaaa0000aaaa0000aaaa0000aaaa00000000000000000000ffff0000ffffffffffffffffffff00ff00ff00ff00ff
  | 2, 8 => 0xffffffffccccccccf0f0f0f0c0c0c0c0fffffffffffffffffafafafafafafafa000f000f000f000f000f000f000f000fcc00cc00cc00cc00ccccccccccccccccffccffccffccffccffccffccffccffccffffffffffffffff0000ffff0000ffffffffffffaaaaaaaaffffffffaaaaaaaa0000000000000000ff00ff00ff00ff00
  | 2, 9 => 0xff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000fafafa00fafafa00fafafa00fafafa00fefefefefefefefefefefefefefefefe05055555050555550505555505055555cceecceecceecceecceecceecceecceeaaaaaaaaaaaaffffaaaaaaaaaaaaffff05550555055505550555055505550555
  | 2, 10 => 0xff00ff00ff00ff00cc00cc00cc00ccfffffffffcfcfcfcfffffffffcfcfcfcf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ccddccddccddccddccddccddccddccdd0000ffff0000fffffffffffffffffffffafac8c8fafac8c8fafac8c8fafac8c800ff00ff00ff00ff00ff000000ff0000ffffffffffffffffffffaaaaffffaaaa
  | 2, 11 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffffff00ff00ff00ff00ff00ff00ff000000f5f50000f5f50000f5f50000f5f50000ffffffffffffffffff000000ff00000000000000000000000f0f0f0f0f0f0f0fffffffffffccffccffffffffffccffcc
  | 2, 12 => 0xfaaa0000faaa0000faaa0000faaa0000ff00ff00ff00ff00ff00ff00f000f00033303330333033303330333033303330fffffffffafa0000fffffffffafa0000fffffffffcfcfcfcccccccccccccccccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffff00ff00cccccccccc00cc00fffff0f0fffff0f00000000000000000
  | 2, 13 => 0xccccccccccc0ccc0ccccccccccc0ccc0aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aafffffffffafafafafffffffffafafafa00000000330033000000000033003300cccfcccfcccfcccfcccfcccfcccfcccf00550055005500550055005500550055fafafafafafaf0f0fafafafafafaf0f0
  | 2, 14 => 0xffffffffff00ff00ffffffffff000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb5555555555555555555500005555000055555500555555005555550055555500aafaaafaaafaaafaaafaaafaaafaaafaffffffffffff0000ffffffffffff0000ffffffffffffffffffffffffff00ff00aaaa0000aaaa0000aaaaaaaaaaaaaaaa
  | 2, 15 => 0xffff0000ffff0000cccc0000cccc0000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa00003333000033330000333300003333ffffaa00ffffaa00ffffaa00ffffaa0000ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff33ff33ff33ff33ff0000ffff0000ffff0000000000000000f000f000f000f000f0f0f0f0f0f0f0f0
  | 3, 0 => 0xffffffffff000000ffffffffff00000055555555555555550000000000000000ffaaffaaffaaffaa0000000000000000ffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccccccccccccccccccffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffc
  | 3, 1 => 0xffffffff00000000ffffffffffffffffffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaff000000ff0000000000000000000000ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000ffffccccffffccccccccccccccccccccfffff000fffff000fffff000fffff000
  | 3, 2 => 0xffff000000000000fffffff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffaaaaffffaaaa0000000000000000ffff0000ffff0000ff000000ff000000000000000000000000000000fffffffffff0fff0fff0fff0ff00ff00ff00ff00ffeeffeeffeeffeeffeeffeeffeeffeeffaa0000ffaa0000ffaa0000ffaa0000
  | 3, 3 => 0xfffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000ffaaff00ffaaff00ffaaff00ffaaff00ffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaa00000000000000003333333333333333ccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0
  | 3, 4 => 0xffffffffffffffffaaaa0000aaaa0000fffffffffffffffffcfcfcfcfcfcfcfcffffffffffaaffaaffffffffffaaffaaffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaa0f0f00000f0f00000f0f00000f0f0000ffff0000ffff0000ffff00000000000000330033003300330033003300330033
  | 3, 5 => 0xffffaaaaffffaaaaffff0000ffff0000fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffcc55005500550055005500550055005500ffccffccffccffccccccccccccccccccffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccff00aa00ff00aa00ff00aa00ff00aa00
  | 3, 6 => 0xfffffffffffffffffffff0f0fffff0f0ffff0000ffff0000aaaa0000aaaa0000ffffffffffffffffaa00aa00aa00aa00ffffffff0000ffffffffffff0000ffffffffa0a0ffffa0a0ffffa0a0ffffa0a0fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ffaaffaaffaaffaaff00ff00ff00ff00
  | 3, 7 => 0xffffffffffffffffa0a0a0a0a0a0a0a050505050505050505050505050505050ffaaffaaffaaffaaaaaaaaaaaaaaaaaafaf0faf0faf0faf0faf0faf0faf0faf0fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0
  | 3, 8 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fff0ff00fff0ff00fff0ff00fff0ff00ffcc0000ffcc0000ffcc0000ffcc0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff000000ff00ff00ff000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x803c04010028201c070481541001068240aa080081c180550402c140902a820020a0481541001038180aa040180802005
  | 6, 0, 0 => 0x202407048940ac00040080e091200180008010040e0902b010100211824400070002004220382400c00040840e091000180008010040e1f0030001017050303c006000203a1c0382400c000405c36070601580008010680e090cb00010020081c30006000202e07060580ac000081c12150a0018001304008020706300010120501822006
  | 6, 0, 1 => 0xcc10320382400c000405c0e3108815800080902818110030001017180242205600020042f1702400c00040085a0916001800080b81c0c2002b0001002008ac120060001010010485400c00040080209150018000404008022900300010020701c12006000200401048a000c0009808020704851800080109c122000300010260382422056
  | 6, 0, 2 => 0x200409100f000c001a05c760708801800021d0040e09003000100206824480060002042070484472c0009810100200825800080b8280c1102b00010020382422386000cc100b0382400c001b83c2e0708801800080081c121500300010170502440056000202e07048d800c0019820020704801800080b808123500300006340b81c22006
  | 6, 0, 3 => 0x20044a0492c00c0007820042f25001800490101c902000300010012381c18006000202e07060800ac002305c0e45088018000803818224402b0002608010040e096000202e430382422c000400484090a80180008009040e0900300010120d81c120560002024070484480c000405c0c111f815800080901c121602b00010171f01c223d6
  | 6, 0, 4 => 0x2004010394400c00040085a20148018000f040080e2400300010172802422006000cc10010682400c002493c0e09100018004e0405c0e0608b00066081682440006000201409089100ac0001004123f0a001800080901c222902b0006608179281200600020020d048009ac0007820040106801800032605c0e110030001e08010b440006
  | 6, 0, 5 => 0x202e3b03844b0c00040085e2304801800082b8080e2000300010020081cac0060002004541682400c0004004aa0704801800080101c522400300010022a01c12006000202e0a060440ac00040041a090a801800330401c122400300010020081ca6006000cc1001038240ac00040b412200a801800080081c1252003000102f250242a006
  | 6, 0, 6 => 0x4c10020083412c0009820042d0488180008010040e5a00300010070604488056000202e07030780ac0009820042f2502580008010040e0600300020080100412006000202e0c088fc0ac0f040080e2310001c0049010040e0900300066080701c12006000202e59038240ac000401c12240a8018004e0405c140908b00004010383028006
  | 6, 0, 7 => 0x202e07298440ac002493c0e09088e580008011780209003000100103824ba0060001010020083000c00040040e290a801800080b81ca4111eb00010020081cb80060013810170383022c000405c14090f015800080b96c0e1126b00066080081c520060003c10010385400c0004008020a0480180013040080e0912300010170d83412056
  | 6, 0, 8 => 0x20240a048440ac000400802072400180013040040e090ab00010020098c12006000202e07060780ac00098200401038a58001319820020704b000101203818220560004c1e08010040ec00248085a091000180008010040e62003000101203824400560013010010382400c0004008c20908801800080b824226002b00010170101c125f6
  | 6, 0, 9 => 0xcc10010381800c000400802073600180008010247e24003000101703824226b600020d4021782400c0004008d20910001800080081cac1500300010010391412006000401e170106c00c000405c1409089a18000809024223f02b00004010382428006000209e010382400c000400802073380180008330040e0900300010173282422646
  | 6, 0, 10 => 0xcc100b0502400c000202004010480180008010b490200030001002009cc12006000cc10010502400c000401c1211390018000803824227102b00010020383048006000202e590381800c00040080270048018000f04008de070030009c080901c1211600008026e0382400c00040085a0c1000180008010b4126d00300010120383022056
  | 6, 0, 11 => 0x202e0a0307800c000405c36070301580008008247e1500300010021901c12006000202407048780ac000400802073b001800080b81c0c1602b0000401068242800600020ea01038249ac00010b412200a0018003304004123f00300008030b80836006000085e4a0485000c000413c5a09100018000f04008023f00300010170102422746
  | 6, 0, 12 => 0x202e7b050240ac000185cf40708801800080b9640e0c0030002608011e40e0960000c10020081c00c00040085e2d04801800080081c181500300010170d8281205600020f0070484400c000405c14090b01580033040040e0c0030001002009dc120060002004011682400c0004008020704801800080081c180026b00004070489028006
  | 6, 0, 13 => 0x2020040912001800080101c127f00300010021d8040e006000202e2f2282400c00010040e290a001800080b828222902b0001002009081200600020fc020382422c00199f42e0708801800130400802091fb000100200824f8006
  | 7, 0, 0 => 0x210607048802a007000cc101703a2022007000202e75048447e4d700020240704844ba0070003c1002088fc880070004c10020081c1211700020042f0081c120070005c0e4504844280070002004870382488007000210c07048450a007000200407062108800700021060203825040070005c041b1d01c120070004c10170101c12817000202e02060587e0070002004800d81c12007
  | 7, 0, 1 => 0x5c0407100a4280070004c10170101c126d7000cc1009088fc88007000202e073282422007002302e0203824220070002116020081c120070005c048a038242800700000101203824220560005c0e56088542800700020040706058880070004c10170101c12847000202402048447e007000202e89048442a64700020041b00834120070004c10020382440447000cc10170503022007
  | 7, 0, 2 => 0x5c0e0910054280070004c10170101c182070000010020083412006000202e0c088fc004d70002004073b0448800700000100216824400060004c10170101c12167000200411148fc8800700020041b038244800700020041b03830880070023810120382422007000cc10172c81c12007000210602038251a397000202e021d81c40007000001002179281200600020ea0704844884d7
  | 7, 0, 3 => 0x200e0c08910004d7000212a022502440007000202e024482422947000cc1017060447e00700020040103824009370003c100203928400070004c1017010ac121170004c10170106c0e0970002012111f85488007000202e0203845240070004c10020081c12007000202e1b210242a007000202e024881c1200700020040748024400070003c1017010040e007000202e0203a3c40007
  | 7, 0, 4 => 0xcc1017038183c0070003c1017010bc0e007000cc10072502440007000202e420484530007000202e020081c52007000202e024b81c1200700020042d0484488007000202e02038803e007000200496038248800700020240203830220070004c66080901c12117000202e1b2381c180070000010020382448006000401e170101c22007000cc10170081c12007000202e7503830224d7
  | 7, 0, 5 => 0x4c10830101c1220700021060203824229d7000202e024e01c12007000202e01038242a007000202e1b06824004d70003c10170106c1a007000080e0942110280070000c1017010447e0070026c10170382422007000202e0c088fc2a007000202e0203824960070005c04090b0fc28007000cc10070604488007000202e0704845340070003c10170101c2258700020040704a6488007
  | 7, 0, 6 => 0xcc10170d83412007000200e0c0885488007000214a020382422007000080e090b11028007000cc98170382422007000202e0704a902a007000202e020382440057000200e4a048802a007000cc1017038242258700021460203824220070005c041b048fc28007000cc10171781c120070003c10a20101c22007000213e070484542007000214002048807e007000213e9e048447e007
  | 7, 0, 7 => 0x202eac03824220070004c10175583412117000202eaa04844ba0070000836070491028007000202e025481c12007000cc10a2038242200700020040704844e20070002150020382422007000202e025381c12007000202e07048454c5d7000cc1017038242c0570002004012381c12007000202e07049482c0070000c10020384488007000202e021781c52007000210602038242c397
  | 7, 0, 8 => 0x202e1b068242a0070002004b10484560007000202e02039582c007000202e020381822057000cc1017050243c0070004c2e0203824401470003c10020d8040e007000cc10170d81c12057000215e02038255c007000cc10170382422407000202e1b03824a40070004c10170382422157000202e2f038242a00700020040103824400070002106020d81c12397000202e0704ab42a007
  | 7, 0, 9 => 0x3c10830101c22397000213e9e038302200700020040704845700070005cea0704844284d70001010170122812007000cc101b0081c12007000202e020d81cac007000202e0204adc7e007000202e02038256c007002d41017012d012117000202e1b2a81c12007000202e0204acd020070005c04070605828007000216407048442a0070004c1002048447e4470002004071182440007
  | 7, 0, 10 => 0x3c1017012fc220070005c04073b0442800700020041b0081c52007000001e08010040e0060002004010382448007000202e021d8447e007000202e0729844004d70004c10170101c12be70005c0411148fc280070005c041b038302800700020040704af488007000202e0704af02a007000cc10175d81c12007002e810020081c120070003c101703948220070002004070484572007
  | 7, 0, 11 => 0xcc10170394c220070004c1017010040e097000202e4f0382422007000203601038242a007000202e02158244000700020041b6201c120070005c12111f854280070004c101701030223f7000cc10830382422397000212a022502458007000202e660382422007000202ec3048442a00700020040704adc88007000202e0204845840070005c92020d81c120070030410170101c12c07
  | 7, 0, 12 => 0x20040764044880070004c10020392812207000202e07048458e4d7000cc10170384452057000cc101704844c0007000cc10175f824220070005c0e0c08850004d7000202e02038458c007000218a020382440007000202e4f1682422007000cc1017048787e007000210602038445239700020043b0384488007000202e020502422057000080e1114910280070000066080081c12006
  | 7, 0, 13 => 0x2004070488198007000202e020887c7e007000202e020382596007000202e020382594007000210607048442a3970032410170101c22007000cc1017039582200700020040747844880070001c12110a910280070005c042d04844280070004c100203830224470005c04960382428007000202402038243c0070004010170106c12007000cc101203824400070000010020081c52006
  | 7, 0, 14 => 0x34c98080b81c220070003c101701348220070003c10170101da20070004c1017010bc0e0970004c10170101c12ad7000202e0203825a0007000219e020382440007000202e02038259c0070020c92020382440007000202e0204a347e007000219a0203824220070001006170101c22007000001001038242a006000202e072282422007000cc10070487888007000202e07298442a007
  | 7, 0, 15 => 0xcc101703825a200700020040103b601200700020040704a34880070002106020382422d770005c0e0c0885428007000202e0203b5822007000202e0703044004d7000202e0704844ba0570005c920203844520070002004070887c88007000202ed5048442a007000202e072b0442a007000202e0244824406470004c10170106c1a097000cda8080b81c12117000cc10120381822007
  | 7, 1, 0 => 0x202e026d81c120070001010020d824880070003c10170d81c2a00700021b40203824220070005c040704845b2007000202e02048fd02007000202e07048802a007000202eab06824400070004c10170101c12bc70005c9207048442a007000cc10170385852007000cc1017038303c0070027d3c0704844280070003c1017038582a007000202e02050242c007000202e02048447e057
  | 7, 1, 1 => 0x20040704a0488007000202e0204a107e007000cc10120502422007000202e070b0a42a0070037810170101c220070003c10dd0101c40007000202e0704845b800700020040704881600070004c10020d8040e0970003c10020081c120070004c2e02048447e147000202e0704b442a007000200409100fc880070002004070484488057000cc10170d81c52007000200401048447e007
  | 7, 1, 2 => 0x4c101703824a4117000202e0203825d0e770004c10177301c12e57000202e020382422e470004c04070484488147000202e1b038a42a00700021c602038242200700020042f2502440007000202e0704858ba007000202e0a04844004d7000202e02049b47e0070002004e20081c12007000202e027081c12007000cc101703825c0007000202e07030442a0070003c10170101dbe007
  | 7, 1, 3 => 0x202e022f06c12007000202e0203825d8007000202e1b03824ba007000202e07758442a007000202e02060807e007000cc101703825be007000002608010040e096000202eea0101c22007000202e02038302205700020040704a10880070004c10170101ca6117000202e02048587e0070001010170106c18007000202e070502422057000202e0203ba4220070002140020081c12007
  | 7, 1, 4 => 0x4c2e020383022147000200407060808800700020040103825de0070013810170101c1211700020040103830220070005c0407640442800700020040704858880070004c10170101cac117000202e0203858c400700020040704845dc007000202e02038310200700021da0203824220070002146020382502007000202e0203b7c52007001301017038242c007000200407049b488007
  | 7, 1, 5 => 0x202e0722b20220070004c2e490101c12117000202e024381c12007000202e02038310800700020042b048448800700020041b038248800700020ea020081c12007000202e020d81cc4007000202e0a048442a007000202ef106824220070004c1e080b8080e167000cc1012048447e007000202e0704b7c2a0070005c040747844280070013010170d81c12007000202e0704bc02a007
  | 7, 1, 6 => 0x210602048807e0070004c66080b81c12167003e410dd0101c22007000202e4f038251a00700021f0020382422007000cc10177b824220070004c1e080b808360770002004077b04488007003d410170502422007000215e02038242c00700254044a048442800700020041a0081c1200700021e8020382422007000202e0203825e60070004c10170101c12207000202e0203845e4007
  | 7, 1, 7 => 0x4c10170106c0e2970004c1017038242c157000202e077e0242200700020040103824003970004c10170101c0c1170004c66080b86c0e097000202e0704bbc2ae770002146020d81c1200700021f6020081c12007000202e07048b02a007000202e7503824224d70004c10170101c2c297000202e07088a4ba00700020040704845f40070005c04070887c280070004c10170101c12d17
  | 7, 1, 8 => 0x3c1017014000e0070005c040704a0428007000202e077f824224d7000202e7a038302200700021060203824da0070002004077f044880070004c10170d81c121570005c0409100fc280070003c10af0101c22007000cc10120383022007000202e09088fc2a00700130101703844520070002150020d81c1200700021fa020382422007000202e0703044000570002004890484488647
  | 7, 1, 9 => 0x20041b0082566007000202e070494840007000202e02038253200700021060203824403970004c10170101c12df7000202e2103824220070002204020081c12007000080e09101102800700021060203830400070020c92020382422397000cc10af0382422007000200e0908854880070000802070484428007000202e028081c12007000202e0708854c400700021560d0484488007
  | 7, 1, 10 => 0x202e0203c1c220070003c1017010fd7a007000202e4f038242c007000202e07060460c007000220a0704846080070004c66080b81c22297000202402038244a007000213e9e039d822007000202ee62381c12007000cc10a50382422007000202e02038243c0570005c040704a10280070004c1e080b81c22157000cc101703824400570004c101701028121170002206020382422007
  | 7, 1, 11 => 0x1010020081c120070002216020382440007000202e4f0d81c12007000202e02038261400700020048a0081c12007000202e0203c2422007000202e020395840007000202e660d81c12007000202f080382422007000202e02008247e007000215e07048442a007000202e0a0484400057000cc100704844e2007020202e021182422008000204c0203824220070002004010382400197
  | 7, 1, 12 => 0x5c042b048442800700020040c088fc88007000202e020382622007000cc101703920220070004c10170101c122c7000cc101703c4022007000213e9e03824220070004c10170384452157000202e02048461e007000221c020382422007000cc1017048fd7a007000202e0706044010d7078202e0203c30220080005c04070608028007000cc101703818220570002106020392040007
  | 7, 1, 13 => 0x20d4020382440007000202e1b03914120070004c101701024223f70003c10172781c22007000202e02178247e007000202e0204ab47e007001302e0704844ba007000202e02038262c007000202e02038262a007000cc10070484570007000202e02048fe280070004c101703824225d7000202e07898442a00700020044a04846240070002004010382488007000202e07228242c007
  | 7, 1, 14 => 0x202e1b039582a00700020040725024da007000ce36170382422007000cc10170399c22007000202e020384634007000202f190382422007000202e0255024220070004c98080b81c12117004601017038302200700021064f0382440007000202e020382422a67000202e07240442a007000202e07880442a007000202e02038462e007000202e072b0582a007000202e091faf42a007
  | 7, 1, 15 => 0x202f1e03824220070005c0489048442864700020041b0682488007000202e0204af07e007000202e4f03844520070003c10170391422007000cc1017038182c007000223a0203824220070020c04070488028007000cc10170502422057000202e078e024220070004c1002038242244700020042f0382488007000202e020081c1800700020040704ab4880070004c10170101c22627
  | 7, 2, 0 => 0x202e4f03c8422007000202e021781c18007000202e0290025020070005d560d0484428007000cc101703825a000700020040704af0880070047c110b0101c1211700020041b008247e007000202e8922824226470004c10af0101c121170003c1017012280e007000cc10170d81c0c007000202e07338442a007000202e750382422057000cc1012038243c0070003c10170101d9c007
  | 7, 2, 1 => 0x2106020081c12007000210602048447e397000202ee604b947e007000202e0706044000570003c1017038802a007000202e0292024220070000812111f91028007000202e020502440007000cc10174501c120070048c10173a81c12117000202e1b04acc2a007000202e0203825de93700010100200824220070001010170102502007000202e072284452007000202e020384644007
  | 7, 2, 2 => 0x202e02048464e0070004c10170101e20117000202f20038242a0070002004014481c120070004c1017010247ebd70002024020382422057000202f2603830220070034c10170101c22007000202e0203c9422007000213e9e038256e007000001002008247e006000cc1017050242c007000cc1017048447e057000cc10170388052007000202e020d9c012007000202e09290447e007
  | 7, 2, 3 => 0x2004072984488007000202e02168251a0070048c10170383022007000202e07100a42a007000202e0244a3c22007000cc100704844880570004c1017014a40e097000202e022b0447e007000202f280382422007000200e09290448800700021cc0704b9488007000cc10da0382422007000cc10170d82812007000202e07048782a007000202e8a038242a0070004c10170101c90117
  | 7, 2, 4 => 0x5c9202048447e0070003c100203a1088007000cc10173d82812007000202e0704880ba0070013010170395822007000202e0203826540070003c1017010587e0070005c04010382428007000202e0704a082a0070002004010382400e770002106021781c1200700020041b0081c180070005c040c088fc2800700020049e0081c120070002156020081c1200700020041b03825dc007
  | 7, 2, 5 => 0x22580203824220070004c10172781c12117000cc1017048587e007000cc101703ba42200700021060203830223970004c10170101cce117000202f2b0101c2200700020048a0382440007000080e0c0891028007000cc10170382422e470003c10170106c7e007000cc10e30382422007000080e4a0488028007000202e02048807e0070002004072b0448800700020040103825ca007
  | 7, 2, 6 => 0x2004070488088007000202e020382422687000202402038242c007000202e0203880c4007000202e020b0a47e007000202e0703044ba0070002004010382422007000210602038257800700124040704844880070000010020081c180060013010170382440007000cc10170383022057000cc100704a1088007000202e75038242c4d70003c10020385888007000202e020382502007
  | 7, 2, 7 => 0x13866080b81c1211700021fa02038242c00700000101703818220560005c041b0682428007000cc10070485888007000202e0203825080070004c10170106c12b37000cc10170504452007000202e02038465e007000202e750d81c124d700020040704cb8880070003c10020d81c88007000202e02038465a007000cc10170d8247e007000200407420a4880070005c042f0382428007
  | 7, 2, 8 => 0xcc101b0382488007000202e0706058004d7000202e0704b80ba0070002106020392022397000202e0722cc022007000d0101703830220070002004070b0a4880070003c10f80101c220070004c10170391412117000200e094205488007000202e3e03824220070002024020d81c12007000213e1203824220070004c1e080b8080e207000202e090b0fc2a00700020040704b4488007
  | 7, 2, 9 => 0x20040704cc8880070002004010e01c120070004c10170101c121e70004c1017012280e09700020041b038a488007000200e090b05488007000202e02168242c0070004c101703958221570004c1017014800e0970003c10173a81c224d70004c66080b81c122070005c92020383022007000202e1b048fc2a0070002004070304488007000215e020382440007004c410170101c223d7
  | 7, 2, 10 => 0x21064f0382422397000cc1017088a47e0070004c66080b81c0c117000cc10170d81c180070004c10170382440157000213e020081c120070003c1017088fc2a0070004c10170101c1282700020360704854880070000836010382428007000202e0204b7c7e007000202e0a04844ba007000cc1017038302c0070004c10170101c4029700020240704844004d7000202e1b03830004d7
  | 7, 2, 11 => 0x3c1017010b4220070003c1017012580e00700020040a04844880070005c0e092904428007000213c07048466800700020040103ccc120070020c04070484428397000202402038445200700020040704b7c880070000c10170101c2c007000202e07060582a00700020040716824400070005c92020392022007000cc1017039d822007000202e7503844524d70000010170502422056
  | 7, 2, 12 => 0x202e0204bbc7ee770003c11030101c22007000202407048442a0070000c10170106c0e007000202e02048b07e007000226c170101c22007000202e11148fc2a0070002106020382440007000202e029a82422007000202e1b038302a00700020040103824004d7000cc1007088a48800700000040103824280060005c040729844280070003c10070885488007000213e9e038242c007
  | 7, 2, 13 => 0x202e0203831be007000cc101703cdc22007000dc10170382422007000cc10020081c120070005c924f03824220070004c100203825084470004c1017010242c3f7000202e09088fcba007000cc101716824220070005c04072b04428007000cc10174b01c120070001010170100412007000213e9e1582422007000213e9e0d81c120070002106021682440007000202e073b0442a007
  | 7, 2, 14 => 0xcc1012038244a0070000c101703844004d70004c10170106c123f7000cc1017038243c057000202e0203cec2200700020040704a127400700124049e038242200700020040704bbc88e770002004070488272007000202e020d824f8007000202e0704846710d70004c66080b82812117000200407048b088007000202e4f0382440007000200e1114854880070001010022502440007
  | 7, 2, 15 => 0x101017010bc12007000200409088fc88007000202e02088fcc4007000202e020d90812007000202f3f0382422007000202e2d048442a007000202e029f01c12007000cc10179e82422007000202e96038242a0070003c109f4f01c22007001301017048447e0070004c1002038242c447000cc10260382422007000200e0908910ba007000202f3c0382422007000202e07048442a007
  | 7, 3, 0 => 0x20048003824220070004c10f40101c12117000202e570101c220070013010070484488007000202e021d81c2c00700020040704882840070004c1e080b808223f70005c04070b0a428007000202e072282440007000202e9e0382422057000202e022c81c120070004c10020d81c124470005c040704b44280070050410020081c12007004601017a001c12117000200401038242a007
  | 7, 3, 1 => 0x202e021d86c0e00700020042d0484440007000202e0d048468a007000202e020682502007000202e0203a3c2c0070005c041b038a4280070005c0e090b054280070004c10170101c18167000202e072b0802a007000202e0706044ba0070004c10170101e881170002286020081c12007000213e9e038445200700020042f250242200700020040708910c4007000202e02158256e007
  | 7, 3, 2 => 0x4c101701044523f70004c10170106c0e0c7000202e02038269200700000101703830220560003c111d0101c22007000cc10170382422a67000214007048802a007000202e020081c12007000202e020382690007000202e0203d1c220070002005460081c120070004c1e080101c224470002004010682422007000214a0704844ba0070004c66080b824223f70000c1017038442a007
  | 7, 3, 3 => 0x202e3b03844004d70002004070484448007000202e020382696007000202e02038583e0070004c66080382422447000202e020382548007000cc101703818400070001010020d804120070013010170383022007000cc101755024220070004c10170101cec117000202e07a50442a007078202e020388c22008000212a02250242c0070004c10120101c121170005c36070485428007
  | 7, 3, 4 => 0x202e021781c12007000202e020d81c3e007000202f4f0382422007000202e02038269c0070004c101703830224d7000cc1017038c4220070002004010382502007000cc101718024220070004c10020384452447000212a020081c120070002106020382458007000202e02a681c120070005c040704b7c2800700020054c0081c1200700020240704844000570004c1017048447e157
  | 7, 3, 5 => 0xcc101703a3c22007000202e4703830220070004c66080b81c181170003c109501128220070002004091faf488007000202e02038242c057000216402038242200700022a0020382440007000cc101703b20220070004c1007048442a44700000080801004120060004c1017010b4121170004c1017012580e097000202e0704af42a007000202e0203824225870004c10170101c12117
  | 7, 3, 6 => 0x55810170155422007000202e020d81c12057000202e3b038442a007000202e0203d502200700021f6dd0101c22007000202e020382422407000cc101705024400070005c0e1114854280070054c10830101c12117000202e02a901c12007000202e0203ccc223d7000202e0704846a200700020040724044880070002144020382422007000202e0704adc2a0070002004078804488007
  | 7, 3, 7 => 0x4c110b0101c122070002258020d81c120070004c06080b8080e117000202e07478442a007000202e0217a24120070004c10170383022157000202e750394c224d70004c2e02038242c147000219e9e0382422007000202e0704846ae007000cc10170387852007000202e07640442a007000cc10952502422007000202e4f048447e007000200401038242c007000202e02050243c007
  | 7, 3, 8 => 0xcc10170501822007000202e025d81c12007000202e02ad81c12007000202f431d81c22007000202f5a03824224d7000cc1017048464e0070004c10a00101c122070004c109f4f01c1211700020041b0081c12007000202e0204846b26470004c110e0101c121170056010171d81c22007000cc10120382422057000cc1017038443e007000202e070682422057000202e026182422007
  | 7, 3, 9 => 0x2106020382422397000202e070887c2a0070003c10170101d020070034c1017038442a007000202e07928442a007000202e0203826be007000202e0203826bc007000202e45048447e007000202e02ae82422007000202e020d82450007000212a4a048442a0070003c1017010807e007000209e070484488007000202f5c03824220070004c2e020d81c121470002004073384488007
  | 7, 3, 10 => 0x46026080b81c18117000202e7503824404d7000202e02158242c0070001010170106c52007000202e02048787e0070003c10020388088007000202e56088fc2a007000203a020081c12007000202e02900247e0070000010020081c12006000cc1017048807e007000210602168242239700020041b04acc88007000202e0704a342a0070003c10020081c22007000202e0704878ba007
  | 7, 3, 11 => 0x2106020382423607000202e0204a087e0070003c10171f01c22007000cc100103824220070002004070484672397000202e020395822007002bc04070484428007000202e550382422007000202e4f03830220070003c10170101d08007000cc101703825020070002024020382440007000202e02100a47e0070004c10170101c12bd7000202e020384452057000200e450484488007
  | 7, 3, 12 => 0xcc1017030447e007000200407048788800700020048a0382488007000202e09100fc2a007000cc1017038465a007000200e5608854880070004c10170101c12b770002005200382488007000202e07048442a057000cc10070488088007000202e02038a502007000cc101703824226870002004071702440007000cc1012038242c007000202e0704d84220070001010170d8242a007
  | 7, 3, 13 => 0x35010170101c121170002024020381822007000202e0704a042a007000202e0706080004d7000cc10120d81c120070004c1017010ec0e1170059010020081c120070004c2e020384452147000200407100a488007000cc10170382508007000202e120382422057000202e0203d8c22007000202f022381c120070002004010384452007000202f62039482200700021cc020081c12007
  | 7, 3, 14 => 0x4c10170101d1e1170004c2e07048442a147000202e0203846ca007000202e4f0392022007000200e091005488007000202e021682440007000202e02038265c0070003c1017010ac22007000200207048442a0070005c920216824220070004c10170101d90117000202e0203a1052007000202e0722830220070002004c4038242200700020040704a0888007000202e021792812007
  | 7, 3, 15 => 0x5c04072404428007000202e0704b96d20070005c040788044280070004c66080b81c121e7000202e0704a102a007000202e0774844ba007000cc101703830400070005c04091faf428007000202e02b401c12007000202e02b381c12007000202e0200834120070003c68170101c22007000202f660382422007000202e02448242c6470000d74170101c22007000cc10070304488007
  | 7, 4, 0 => 0x4c10170101c128d70000c10170101c40007000202e07060802a007000cc101703dbc22007000202e0704dbada0070004c10170101c221f7000202e07048582a007000202e020382448007005b010020081c12007000202eab068242c007000202e0203846d6007000200409420fc880070004c10950112812117000202e07049b42a007000cc10171582422007000202e0203da822007
  | 7, 4, 1 => 0x3c10170122422647000202e022d81c22007000cc10120384452007005c41017038242205700020040704a1040007000202e2b048442a007000202e1b038242a007000213e9e03824400070004c10170101c13707000202e0203bac22007000202e0217834120070002004090b0fc8800700020240205024220070003c10830101c400070003c1017014d422007000cc10173d81c12007
  | 7, 4, 2 => 0x4c1017015e012117005dc10170382422007000cc10830382440007000202e0203826ec0070004c08080b8083609700021ba020382440007000202e0203826ea00700020041b048fc88007000202e0203826e80070005c9e070484428007000cc100a0484488007000202e02a301c129370005c04073384428007000202e0704dcc2a007005c810020081c12007000202e0203825c0007
  | 7, 4, 3 => 0x2106020388052007000202e0704846f6007000202e0704846f40070003c10175583422007000cc10174482422647000202e0203825be00700020040704846857970004c101701024403f7
  | 8, 0, 0 => 0x202e020382458007000202e07088a42a007040080e090885888008078202e020d81c12008078202e0203b60220080405c041b048447e008042542e020383022008b90202e0203824400080405efc0203824220080405c040704846fa008078202e02038242c008040080e0942044880080405c0409088587e008045f02e020382422008000cc101703844520070405c0e09088fc2a008
  | 8, 0, 1 => 0x42802e020d81c12008198202e02038243c008098202e0203824222080405c042f03824400080405f00020382422008000202e02048447e0070420c2e021682422008198202e076c024220080405c040704dfc2200804008360704844880080420c2e0203824220080004c10170101c12167000202e0704844ba0070b8080e090885428008042802e02038242c008000202e0203825dee77
  | 8, 0, 2 => 0x460c2e0203824220080405d56020382422008000202e0203844c40070405c0ed8048442a0080425506020382422008c10202e0203824220080405c040704846720080013010170382422007020202e0225024220080bd0c04070484428008c08202e0203824220080405c040704bbc2c008040080e0908912740080405c048903824220080004c10170106c0e0970405c05620382440008
  | 8, 0, 3 => 0x405c040704844009d80405cea020d81c12008098202e0203824223f80405c040704844018480004c1e080b8080e1170405c040704844f80080782140170101c2200809ae810170101c121180405c040704845d00080405c041b03825de0085d0202e02038255a0080405c041b03830220080405dcc02048447e0080405c049e03824220080405cea02038242c0080002004070484488007
  | 8, 0, 4 => 0x405c04070485800398042802e020384452008043ec2e02038242c008078202e0203bbc220080405c040704844018584a85c040704844280080004c66080b81c1211704009620704844880080405c044203824220080405c04070484684008078202e07048442a00819821401703824220080439804070484488008000215e020382422007098202e020382440008040080e090891000648
  | 8, 0, 5 => 0x405dcc020383022008c38202e0203824220085a8202e0203824220080004c101703824221570405c041b0382400398198202e0704bbc22008ab03c10170101c22008042802e07048442a0080405c05400382422008043ec2e020d81c120080405cea0704844004d8078202e750101c220080405c0407048468a0080004c10170101c222970405c040704858018680405c04960382422008
  | 8, 0, 6 => 0x4414040704844880080b808360704844280080405cea07048442a0080405c0407c482422008098202e0203b6012118078202e020384400398046202e0203824220080405c0e09778442a00807821f6170101c220080405cea020384452008b90202e02048447e0080427c2e02039d8220080405c04070484670008000202e02048fd7a007198202e7503824220080405c04077784452008
  | 8, 0, 7 => 0x202e4f03824220070405c040704a10880080405f1c020382422008078202e0203844003d8198202e070484400398046342e0203824220080405c040704844018c88f84c10170101c121180405c040704844c400819821f6170382422008045402e0203824220080427c2e0203824220080405e04020d81c120080405c0407c582422008c50202e020382422008b902004070484488008
  | 8, 0, 8 => 0x202e020d82566007b90202e020383022008020202e020d81c120085d0202e0203824400080405c0e0908854003980405c040704858880080405f200203824220080405c040704844004d8043ec2e07048442a0080405c047a03824220081982024020382422008020202e02038242c0080983c10170101c121180405c0407088a400398c78202e0203824220080405c048903b2022008
  | 8, 0, 9 => 0x405c040704846240080405c056203ccc220080bb98040704844280080405c040704846b20080b8080e090885000648098202e0203ad0121180405c041b03824880080982140170101c12118000202e0722824220070405c0407048807e0080400ac40704844880086084c10170101c121180420c2e02038251a0080003c10170101c400070405dcc020399c22008098202f0b0101c12118
  | 8, 0, 10 => 0x405c0407048442a008078202e0203844880080405d560206824220080405c04070484450008098202e0203825de118000202e0203880520070405f220203824220080405c04070484400d78000202e02038243c007000202e024501c12007000202e072b0442a0070405c0407048460c0080405c04890682422008000202e029001c12007000cc10170382440007098202e02048447e008
  | 8, 0, 11 => 0x198202e0704844880080405c04071702422008020202e0203844520080405c059403824220080405c040704847260087a8202e020382422008040080e0908acc88008000cc10170381822007b9021060203824220080405f24020382422008000202e07048802a0070405c24020382422008098202e750101c121180405c040704844010d80982004070484488008000202e020382504007
  | 8, 0, 12 => 0x202e02048587e0070405c0e0908854880088c0202e020382422008098202e0203824223980420c2e02038242c0080405c0407048472e008098202e02038302200809821f6170101c121180405f2c0203824220080405c05460382422008020202e07048442a0089883c10170101c220080427c2e02038256e0080405c0407088a4880080405c04070484401958ac0202e020382422008
  | 8, 0, 13 => 0x20040704858880070405d5602038242c008b88202e020382422008043ec2e0203825780080405c04070484502008042542e020382422008000202e020d8247e007078202e020382440008040080e090891160008000cc101705024220070405c054c03824220080405c0489038242c0080420c2e020d81c120080405c0409088807e00800020040704a1088007020202e020d82422008
  | 8, 0, 14 => 0x405c040704a1022008042802e0203824400080405c049e0d81c120080427c2e9e038242200800020041b03824880070405d56020d81c120085d0202e02048447e0080405c0e56048442a0080b80ac40704844280080782106170101c220080405cea020394c22008040080f990484488008040080e090888088008cc0202e0203824220080405c041b4481c120080405c049e038242c008
  | 8, 0, 15 => 0x78202eab0101c22008000cc1017048447e0075d02004070484488008000202e02038302c007c083c10170101c2200819821061703824220080405c041b03825ca008078202e024481c220080405dba0203824220080405c04070484400058b90202e0203825040080405c055a03824220080004c10170101c122070405c041b0382400e780405c0e0908856da0080003c1017010447e007
  | 8, 1, 0 => 0x985c040704844280080405c0407048473400800020240203824220070405c041b0382422008000202e02088a47e007000202e020d81c18007198202e8903824220080981010170101c12118040080e09088fc880080405c052603824220080405d3c0704844004d8078202e024f01c220080405c040704bbc40008000202e7503824224d70420c2e0203844520080003c10020384488007
  | 8, 1, 1 => 0x200407088a4880070405d560203844520085d0202e0203830220087c8202e020382422008000202e09088fc2a0070405c0407250242c008198202e9e0382422008000cc10070484488007198202eab03824220080405f38020382422008cd8202e0203824220080405c04890384452008098202e0203824224480420c2e07048442a008918202e0203824220080405cea020382440008
  | 8, 1, 2 => 0x198202e0203824220580405c04d8048447e0080405d3c07048442a008043ec2e0203824400080405c04070494822008000200e090885488007000202e0216824220070405d5607048442a008042182e020382422008000202e024b01c120070405dcc0203825ca008078202e0203d54220080405f3a020382440008000202e0706044004d70405d1207048442a0080405c049e0384452008
  | 8, 1, 3 => 0x427c2e0215824220080427c2e020d81c120080405c04b103824220080467c2e0203824220080405dcc020382422008078202e020392822008040080e0908912080080405c0409088fc019e80405c0e0908b942a0080405c0407048450a008000cc101703830220070427c2e02038242c0080405c0e090885400e780420c040704844400080405c040704880003980405c04070484668008
  | 8, 1, 4 => 0x2140020382440007000213e9e03824220070405c041b03ccc12008198202e0725024220080405c040704858004d80000c10170101c22007000202e07060442a0070005c04070485828007078202e02048447e0081a0202e0203824220080405c8407048442a0080405c04070484740008040080ed804844880080405c0407998242c008042542e0225024220080405c0407068242c008
  | 8, 1, 5 => 0x405c04070484401a480405c0e4a048442a0080004c101701024223f70405f460203824220080405c04076c025de008042802e02048447e0080405c04890484400648198202e02038242c0080982106170101c121180405c0409088ff440080782004070484488008078202e0203844c40080405c041b03824004d8078213e170101c220080005c041b03824280070405f42020382422008
  | 8, 1, 6 => 0x405c0407048582a008000202e02038257a0070427c2e0203844520080428004070484488008d28202e020382422008078202e0203844004d8020202e0203824400080b8080e09088fc28008098202e024481c12118198202e020d81c12008198213e1703824220080405c0e0908ce02a008078202e0203ccc22008b60202e0203824220080405c0e0d04844004d8078202e020383422008
  | 8, 1, 7 => 0x427c2e07048442a0080405c04071182422008000202e02038256e0070405cea02048447e008098202e020382422e780405c04070488088008198202e079982422008098202e024f01c121180405c040704846d2008198202e0706824220080405c040103824220080405e0a0203824220080004c10020382422447098202eab0101c121180405c0409778447e008c104c10170101c12118
  | 8, 1, 8 => 0x42802e0203830220080405c0f33048442a0080405c0e0d048442a0080405c05a803824220080405c0407088a4004d8000202e021d81c22007040080e0977844880080005c0407088a4280070405c040704e9c400080405e8602038242c008098202e020382422e58a08202e020d81c12008198202e0704844004d8040080e4a04844400080405c041b038242a0080405c05a60382422008
  | 8, 1, 9 => 0xd50202e0203824220080405c0409088fc003980405c05460d81c120080405c041b0682422008000cc1017038243c007046a42e020382422008198202e020384452008043ec2e02048447e0080405c0e0908854004d8078202e02038442a0080405c042f0382422008000202e0203a3c220070005c0e0908854280070405e86020d81c120080004c10170101c18117041d404070484488008
  | 8, 1, 10 => 0x198202e1203824220080405cea020383022008043ec04070484488008000202e02038443e007098202e020392812118078202f430101c220080b8080ed80484428008042542e02038242c0080405d8a020382422008198202e07048442a0085a84c10170101c12118ac03c10170101c220080405c0407063bc220080422c2e020382422008000212a022502422007098202e02a001c12118
  | 8, 1, 11 => 0x4185c92020382422008080202e0203824220080405c05624482422008098202e020382422008198202f4303824220080405c040704844ba0080405c041b03825020080405c04070484598008ac0cc10170382422008042542e020d81c120087a8cc10170382422008a08202e020384452008000202e02038251a0070405c054c0d81c120080405c0407088a42a008040080e090891000398
  | 8, 1, 12 => 0x260202e0203824220080405c040704847580080405c04070604400398078212a170101c220080405c040704db822008000202e02048807e007098213e170101c12118000202e0203824220570405c0407d5824220080001010170106c120070420c2e0203824400080405c040704844009380405c0e0908854010d8a08202e07048442a0080433c2e0203824220080400836010382422008
  | 8, 1, 13 => 0x405c049e0382440008020202e02048447e0080004c2e0203824221470405f5a02038242200800020040704880880070405d560203824400080405c041b038242c00800020040103824220075005c04070484428008098202e0203ccc12118098202e020383412118000202e020382502007c784c10170101c12118470202e0203824220080405e8607048442a0080405c04890382440008
  | 8, 1, 14 => 0x2020040704844880080b8080e097784428008078202edd0101c22008000202e0203824da0070405c04070484401b180405f600203824220080405c0409088fc88008042542e020384452008046bc2e020382422008040080e090891001798000202e020382508007b88cc10170382422008098202e0203824224d8d70202e020382422008198212a1703824220080405c043b0382422008
  | 8, 1, 15 => 0x98202e0203824221580405c040704b4422008000202e021582422007000202e020d81c12007078202e020d81c22008198202e0704844000580405c0407cc82422008046c82e020382422008000202e0203830400070420c040704844003980b9d404070484428008043ed06020382422008042542e07048442a008000202e02038242c0070405c04470382422008098cc10170101c12118
  | 8, 2, 0 => 0x405c0407048458e0080b8080e0908850003980405c045e03824220080405c0f3304948220087d85c040704844280080405c04072502440008000cc10120382422007198202e1b0382422008da020040704844880087c83c10170101c22008020202e020383022008098202e020382422c08046cc2e0203824220080405dcc02038242c00809d0410170101c121180405c04070485800648
  | 8, 2, 1 => 0x405c044f03824220080420c2e02048447e008078202ee60101c220080427c2e0203824400088c04c10170101c12118078202e020384400648000202e0244824226470405c3607048442a00800021060203824400070405c04f103824220080405c0407048476a008098202f430101c121180405c041b03844520080405c0e09088582a0080405c040706044880080405dcc020d81c12008
  | 8, 2, 2 => 0xb90202e02038242c008042182e07048442a0080420c040704844880080005c04070488028007b60202e020d81c12008046dc2e020382422008198202ee60382422008000202e07048442a0070405c0489048447e008098212a170101c121180405c04079982440008000202eab0682422007198202e0704844006480405c040706824400080405c0407048476c0080405c040704845be008
  | 8, 2, 3 => 0x405c040908b947e0080405dcc07048442a0080405c0e090885400648b90202e020d81c1200804009120704844880080405c041b0081c120080405c0e09088550a0080405c040704845420080405c0409088fc00e780405c040704846080080405c049e048447e0080405c04072282422008000200409088fc880070405d5602048447e0080405dcc0203844520080405c040704880004d8
  | 8, 2, 4 => 0x40080e0908b9488008046e42e020382422008000202e02060447e0070405c0562038242c0080420c2e0203824223988f8202e020382422008098202e0203824221680b8080e090891028008040080e090891000e780420c2e0203830220080405c040704844019e8040093c0704844880080405c05b80382422008042ac040704844880080405c04072b0442a008198202e020382440008
  | 8, 2, 5 => 0x420c2e0203920220080422c2e020d81c120080405e160203824220080405c049e03830220080405c0407048440094800020040706044880070405d560203830220080002004072502440007040080e0908d0888008d28cc101703824220080405c04890383022008098202e020d81c12118198202e0203818220080405c0407048802a008dd0202e020382422008000202e020081c12007
  | 8, 2, 6 => 0x40080e4a0484488008000202e020d83412007b90202e07048442a008078202e02b101c22008098202e02038242c0080004c10170101c121170405c040704bbdca008000202e021781c12007000202e02038255a007042802e020382422008b90202e0203844520080405c040704847440080405e860203824400080405c040704bbc00e78608202e0203824220080405f76020382422008
  | 8, 2, 7 => 0x202e0203825780070420c2e4f0382422008098202ee60101c121180405c041b03824009380405c040704ef4220080427c2e02048447e008198202f6203824220080405c04070485b58008098202e020382422648a98202e0203824220080405c040704bbc22008198202e0205024220080405d560203c40220080405cd4020382422008098202e020d81c120080405c05bc0382422008
  | 8, 2, 8 => 0x405f3a0203824220080405c0409088fd7a0080405c0409088fc004d800020041b0081c120070405ec407048442a0080005c0409088fc280070427c040704844880080405c0e0908855300080983c10170101c220080405c0533048447e0084185c04070484428008ab0202e0203824220080405c04070485b7c0080420c049e0382422008042542e0203824400080405cea020382422008
  | 8, 2, 9 => 0x202e0704948220070405d120722824220080405c040704844018680002106020382422397000202ee603825ca0070b8093c070484428008198202e02048447e008000080e0908910280070baac040704844280080405c040704844003980405c04077f82422008098cc10170382422008198202e0704844ba008040080f330484488008040080e0d04844880080b80912070484428008
  | 8, 2, 10 => 0x19820040704844880080405c0409088fc50008470cc101703824220080405c041b03824400080405c040704844003d8098202e07048442a008078202e021d81c220080405c05c003824220080427c2e0203830220080000010020081c120060405c0407048477e0080405c041b2381c12008000cc101703824220570405cea0203824224d8098202e020384452008040080e0908910004d8
  | 8, 2, 11 => 0x405f84020382422008260202e07048442a0080405f820203824220080405e040203824220080003c10170101c2c0070405c0e09b70442a0080405c040706044004d85d0202e02038242c0080005c040706044280070405c04700382422008a08202e02048447e008000202e0203958220070405c0e0908acc2a0080405c0409088fc2a0080405c0407048440160809dc810170101c12118
  | 8, 2, 12 => 0x202e0203858520070b8080e4a0484428008098202e02b101c12118000202e0203825a20070405f860203824220080405c04070484401798000cc1017038242c007198202e0203830220080003c10170106c0e007198202e070502422008a082004070484488008000202e0203824400070405e8602048447e0085d0202e020d81c12008040080e0908854880080405c0407048587e008
  | 8, 2, 13 => 0xa08202e0203825de0080405c04070484488008a08202e020383022008078202e02038447e008000202e020d81c52007000202e07048582a0078d8202e0203824220080405c0407060442a008e20202e0203824220080405dcc0203824400080405c040704859be008000cc10170d81c120070405c040704880006480450c040704844880080405c048a0382422008042542e020382458008
  | 8, 2, 14 => 0xb8080f3304844280080425404070484488008042bc2e0203824220080b8080e0d0484428008098202e020382422b38da0202e0203824220085d0202e020384452008198202e07048447e0080405c05c60382422008000202e1b038242a0070405c0407048474e0084f85c040704844280080405c0e09088802a0080427c049e0382422008042542e02048447e008047142e020382422008
  | 8, 2, 15 => 0x3c1017038442a0070405c04072b02422008000202e0205024220070405c041b03b60120080b8080e0908850004d85d0202e07048442a0080405c040704f1c22008000202e0203825be007988202e020382422008020202e024482422008
  | 9, 0, 0 => 0x198202e0203824220080405c040704844004d80005c040704844280070405c040799824220080405c040706824220080427c2e0203824220080405c04072502422008000202e0203830220070405c040704845ca0080405c04070484400e780405c049e038242200800020040704844880070405d560203824220080405c04890382422008000202e02048447e0070420c2e020382422008
  | 9, 0, 1 => 0x202e020d81c120070405c04070484440008000202e02038242c0070405c04070484566008098202e0203824220080405c05620382422008b90202e0203824220080405dcc0203824220080405c04070484400648000202e0203824220070405c041b03824220080405c0407048442c008042542e0203824220080405e86020382422008a08202e0203824220080405c0407048442a008
  | 9, 0, 2 => 0x20202e020382422008000202e0203824400070405c04070484400398043ec2e0203824220080405cea0203824220080405c040704bbc220080004c10170101c12117042802e020382422008078202e0203824220080405c04076c02422008000202e07048442a007000202e020384452007000cc101703824220070405c0407048447e0080003c10170101c220075d0202e020382422008
  | 9, 0, 3 => 0x405c04070484488008
  | 10, 0, 0 => 0x202e020382422007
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
  | 0, 0 => 0xff0003fc0000ff03fc0fc07e7e000000000071c7871e1c01f003cfc0007f0000000000000000000001fe0007f81fffffffffff80fcfc0000000000ffffffffff03e0079f8000fe0007e07ffe0007ffc03fc3ff30000000000000003fe7fe01fffffffffe00000000000000000
  | 0, 1 => 0xf0f003c3cffffffffff03e7979800000000000000000007fcc00000000000000003fc00003f0001f80000000001c01e1c000007c00f30cccc000000000000000ff9e58000000000000007f81fe07e0003f03c3c00f0f38e3c38f0e00f9e5e60000000001fffffffffe0000000
  | 0, 2 => 0xffffe00000fff0000000fffff80799990e666fff99926648e30d0d43fff80fffc0fc000fffc001fe01fffffffffe0000000001fffffff0000000000ffffffffffffffffff8000000007ff80000007ffc0000333378ccc8003336ccdb8e797940000000001fffffffffff8000fc
  | 0, 3 => 0xf0001fc0001c00f1c000fc1800600000f0000000666d99b71cc032bfff37f0003f03fff0003ffffffe00000000000000000001ff300000ffcde3ff2000ffdbff6ff9ffff7fffffffff80000000007fcffc003ff3000000000000000000000001e1e0078780000000000070f200
  | 0, 4 => 0xff00000000000000000fc07e007ffff000007ff80000007ffc0000000000000000000000038e60001e0067ffffffffffffffe00c00ffffffffffff0000000000fc07e0007fe60000000000000007e03f003c0007f0003ffc0000003ffe000019998000000000000001c73cb00
  | 0, 5 => 0xffcc03fc0000ff03fc0ff9fffe7ffff0000000000000007e03f0003fc000ff000000000003f01f80019998066000019806601c73cbc80ff0000000000ff00000fc07e7e07f8001fe0000660198070032323c3c3ff0f0c71c3c70f1ff061a19e0003f8001f8001f800007f0003
  | 0, 6 => 0xf0001fc000fffffffffffc0007e01999f066681fe66c664f1ccd32bf30c87cc37fff309cc278199193e0003f8001fffffffffe0000000f0001fc000fffffffffffff807f87f800000000000000007fcff0003c3c00f0f38e3c38f0e00f801e61fe0007f80001fe07f81f8000fc
  | 0, 7 => 0xf00fffc03ffff00fc03f03f8181f8000fe0007e07ffe00001f003cc3c3c00f0f000000000000000001e01fff807ffffffffffe07f03ff0000000000fc0fffc00003e007980000000000007fedffb00000003ffff80000000000000000000001ffffc00000001ffffffe00000ff
  | 0, 8 => 0x1e0000000ffd8000ff9807f00000000007fffffffff800003c3c0007f0000003fc00003f0001f800003ffffe001ffffffe00000ff0fffe03ffffc0fffc000fff807f87fff01fff81fff81ffffe03fff3c0007f00000000000003fe60001ffffff800000000000000000000
  | 0, 9 => 0xf0001fc000fc00000000fff800007fff01fffffffffffffffffffffc0007f0000000000000000000001fffc07ffffffffffffe000ff00f0033fc03ffff00fc03f006000187f800000000000000007e03f0000000000003ffc000000000000001e1e007879c70000000007cf200
  | 0, 10 => 0xf0f003c3cfff000000003e790007fff01ffff1ff871fff81f3ffcfc0007f0000003ff60003fe601fc1ff9807f800000000001ff3ff000f0f003c3ce00f0e000003e0079f8000fe000700787000001f003cc3c30000003803c3800000f9e5e6001fc0007e07ffe0007ff8003fc
  | 0, 11 => 0xcccde3332fff3324cc91c61a1a80000000007e07ffe0007e0003f03fff80fffc0000000000001fe001e18007861c01e1c786007cf2f30f0f003c3cfc0fffc00003e007987ffe01e1e71c7871e1c01f3cbcc0000780000003ff6ffdbfe601fdfe1e3ff87800000000000000000
  | 0, 12 => 0xc0c003030e00f0e303003e617980000f00007007ffc0007ffc03ffc0007f0000003fc0ff03f0001f81fe0007f80000000000000000000cc0003300000ff03300fc0647e78787fe1e180000000007e0c34303fc07f00fc00003f00fff01f807ffffffffffffe01f807e07fff03
  | 0, 13 => 0xfccc000000000000000e39fd800000000000000000000000000003ccccfffffffffffffffc71869fe1e1e007878001e187860070f2f2f0001fc00003f0003fff0007f8007f80000007ff80000007e03f0003fc000ff00003300cc03f01f991ffe03fff8000000000000000000
  | 0, 14 => 0xff0003fc0000ff00000fc0007e078780000071c787000001f3cbcffffffffffff03fff0003ffe01fe1fe0007f81ffe01f807e07f03030ffcc03fc0000ff03fc0fc07e7e07ffffe00001ffffe0000003fffc3ffffffffc003ffffffc001ffffffffc07f80001fe07f81f80fcfc
  | 0, 15 => 0xcccc1cccd0003324cc9e39e59a80000ffffffff80000007ffffc003c3c00f0f3fffffffffc001e1e1e01fff807e000000000007f03030cccde3332000ffdbff6ff9e5ff78000fe0007e07ffe0000000000033330000000000000003fe7fe01e000007ffff800007ffffff0000
  | 1, 0 => 0xffcdfffff000fffffffff9fffffffff01ffffff8001ffffffffc003fff8000000fc0000000001fe001999bffffe001fffffffc73cbfffffffffffffff0000000fffff800666600000000666d99b71cf2c03c00c870037ffc009002401800021fff800001c700000001fffff00
  | 1, 1 => 0xfff003ffce38f0e3c3803e7979ffffffe0007ffffffffffffffffc333378ccc800000000038e796000000000001fffffffffe00000fffffffe3ff2fffffdbff6fffffff07fe6f1999000666d99b7fcfff2bfffffffffc003fc0ff03f01f9f81818006061c71e1c787007cc2f3
  | 1, 2 => 0xcccc00000000ff00000ff9e5fe06666f19990007fed99b7fcf2ffbffff80ff03ffffc0ff03ffffff81fe0007f80000000000000000000ffcde3ff2000000000000000007fffffffff81f8001ffffe0ffc303ff378ffc8003ff6ffd800000001fe00066000019806601f80fcc8
  | 1, 3 => 0xffffffc000ffffffc000ffffffff8000000007e000000007ffc0003ffff800000000000000000000001ff9800000001ffb7fedff3ff00f0001fc000ffffffffff03e007987fff01fff81ffffffff8003fffc33337fccc8003fffccdb8e797fe1fe0007f800000007f80000fc00
  | 1, 4 => 0xffcde3fc0000ffdbfc0ff9ffff7fffffffff80000000000003fc03ffff80ffffffc0000003ffffe001ffffc7ffe00199b666dc73cbcaffffe1c00dfff0024009fffff80ff878000007ff80000007fffc8003ffffffffc0ffffffffc001fffffffffc6665fff99b666dfffffca
  | 1, 5 => 0xffffe03fc0fff0000000fffff800666601980000000000071cf2c00333378ccc8003336ccd80000001e0003f8001f81e1c0001fff00f3fff01fffc0fc0fffffc0ffffe7f87fff01fff8007f81fe07e03fff03ff378ffc8003fc0ff03fe7fff81ff9800001ffe0000001ff3ff00
  | 1, 6 => 0xcccde0000000ccd8000e39e5e579999006067ff98106040e30d0c43fc000ff03ffffffffffffffffe0000000000001fe07f81f80fcfc0cc0003300000cc03300e0064647ffff01ffffff80000007ffffc003fc07ffffc003ffffffff01f9fe0000007f80001fe07f8000000fc
  | 1, 7 => 0xf00003c00000ff03fc0fc0787e00000f0000000666d99b71cf2f2800337800c800003600d80e6060419998060600018186061c73cbc20ff01e3fc0000ffdbff6ff9fe7f7fffffffffffffffffff8000000000007f00fc003ffffffc00001fe00003f8000001ffffffe00000ff
  | 1, 8 => 0x3f0003fff0007f8078787fe1e180007801e07e003033ffc0000003f000000003ffff801ffffc000000000000001ff3ff000fffe03fff000ff03fc0fc07e7e7807ffe01ffff800000001fc0c00333378cccbffffffffffffffffe000000000000199b666dc73cbca
  | 1, 9 => 0xffffffc000fff0000000fffff8007e7ef1f9f000666d99b71cf2f2bffff80ff03ffc0000003ffffe00000003999a000664999200000350ffcc000000000000000e39e58007fe6f1ff9000666d99b71cf2f2bc0007f0003fffffffffff0600181e1e007878001e007800000f0f0
  | 1, 10 => 0xffffe03c3c000000000000000000787801e1e71c7ffffff81f3cbfc3ff300ffc8003fc0ffdbf01fff80000000001fffffffffffff00ff0fffe03fffffffffffff03e7ff987f8001fe00007f81fe00003c3c03ff378ffc8003336ccdb8e79795e000038001ffe664999238c0035
  | 1, 11 => 0xf333200000fff00000001c61a0007ff801ffe7fffffffff81f3cbcc3c3c000003ffc00000000f9e4001fffc07fffffe01ffffe07fff030ffcde3ff20000000000ff9ff807e666000007ff80000007fff2c03fffffffffc0000000003ffffe001f9fbc7e7dc71f9f7e7dc7ffbfb
  | 1, 12 => 0xcccde3332000000000000000007e666ff9997e07fff99b7fff2ffc000078000000333600038e60195f999bfe66400000000000000000fff0000000fff0000000ffffe0007ffe01e1e71c7871e1c7fffffcfffcc80ff03ffffc0ff03f19f9f81ffffc7ffe00199b666dc73ffca
  | 1, 13 => 0xffffffffff000ccdb336e39e5e500000f1ff90007fedffb000003fbffff800003ffc0000003f01f8001ff9807f800000000001c73cb000fffe03fffe38f0e3c3803e79798780001e007e07ffffe001f3c3cc3fff80ffff8e3c38f0e00f9ffe60000000001ffe664999238c3435
  | 1, 14 => 0xff0000000000ff03fc0fc07e7e0787801ffe71c7ff1ffc01f3cbffffc07fff03ffffffffffffff9ffe000000001ffe0000001fffff000cccdff33f000ccff33fe39e5e5f8787fe0000e3878e0007e0c3433ffc07fff00003fc0ff03f01f9f81999806664000000666dc73cb00
  | 1, 15 => 0xffffffffff000ff00000fc0007e0000001e1e7007871e1c01f003cfffff873337ffc0000003ffffe01e0003f8001c01f9f0001c7f00fbffffe03c3cffff0e3c38ffffff987f80fffff8007ffffff800003ffffff80f0f3fffffffffffffffe7ffffc00001ffe000000007cf200
  | 2, 0 => 0xf0f003c3ce3ff0e3fff03e7ff9f8000fe000000666c00071cc032bc0007ffffff03fffffffffe01fe00003f8000001fff800000000ff0fcfc00000fff0000000e3ffd807ffe6ffff97e07fffffb7ffffffc3ff300ffc0003ff0ffc3fe7fffc1f99bc7e64001ffb7fedc73fbfa
  | 2, 1 => 0xf00fffc000fff00fc00003f818186666000007ff80000007ffffc003fff80fffc00000000000000001fffffffffe001fe07f80000f0f00000000000fff0000000fffff8006666f19990007fffffff1cf2ffc3c3c00ffff8e3c38fffc0f9e5e7e0003f8001f8199b0001fff00ca
  | 2, 2 => 0xf0f0ffc3c31c70000000fc1868078019000007ff800000000300003cccc800003ffccc9332471868000019800000000000000007303000fff003ffce38f0e3ff803e7f7980000fe01f800007e01f8000000c333378fffc003336ffff8e797941e00007801c01e1c780007cf0f3
  | 2, 3 => 0xffffe00000ffffffffffffffffff8000fe0007e3fffe1e3fffc37ffffff80f0f3ffc0000003ffffe01e0003f80000000000001f8000000ff0003fc0ffffffffff000000078787fe1e18e0078e0007e0c0033c0007f0003803ff80003ff801ffe0003f8001fffffffffffffffff
  | 2, 4 => 0xf0001fc000fff00fc03f03f8001f8000000007e07f800007ffc03f03fff80f0f38ffc38f0e00f9ffe61fe0007ffe001fe07ffff80fcfc0fffe03fffffffffffffffffffff8606fe1810e0078e1837e0c2430000000000380000000000f80001ffe643ff9bffffe4ff93f8cfcfd
  | 2, 5 => 0xffffffffff0000000000fc1ff8606666fffff800666d99b71cf2f2bc0007f000071c3c70f1ff060019fff9800001f800000001fffff000c0c003030fc0ffff33603e6179f80190e006fff99926648e30d0d4333378ccc8003ff6ffdbfe7fffde000000001f81ffc0001fff00ff
  | 2, 6 => 0xf0f000000e38f0e3c3803e797987878000007fffffe00001f3cbcc3ffc00fff0003fc0ff03f01f9f80000007ffe0000007ffe0000000ffffffffffe38f0e3c3803e797986666f1ff90007fedffb71cf2ffbfffffffffffffffffffc0f9e5e60000000000001e00000000000f0
  | 2, 7 => 0xf0001fc000fc0ffffffffff807f87fe6f1ff90007fedffb7e03f3f0330000cc00003fc0ff03f0191f9e0003f8001f81fe00001fff00fc0f0f003c3cffff0ffc3f03ff9f980000f1999000666d99b000003280000000000003ffffffc00001fffffffffffe07e0007ffe000ff00
  | 2, 8 => 0xf0f003c3c000ff03fc000078787fffffffff8007fedffb7fcffff8003f8000fc0fc00000fc00006000000000001c71e1c787007cf2f3ff0f1ffc3cff8ffffc38ffff97fffffffffff8007ffffff800003fc333378cccbffffffffff8e797940000000001f81fff8001fff00ff
  | 2, 9 => 0xf0001fc000ffffffc03ffff81fff99990e666fff9992664800000003ff3780000003ff60003fe7fffc1fffbc7ffdc71fff7ffdffffffff00321cccdfff3324cc9006001a87e7e01f9f71c7871f9f01f3efcc33337ffffc003336ccdb8e797ffe66643999bffe004999200c3401
  | 2, 10 => 0xfffe03fff0380003c38000790007ff801ffe7ffffffffffff3fbfc3c0000f000003fc0ff00001e1e01e7e4079fbc7fe1c79f207cf6f300001ffffffffffffffffffffff87fe601e180007861e187fcfffc83fff80fffc0fc0000000001fe01fffffffffffff99b666dfffffca
  | 2, 11 => 0xcccde3332000ccdb336ffffffff9999006607ff99806600e30d0d03fc000ff00003ffffffff01f9ffe0003f8001f81fff8001fff0000fff3200000fff0000000fc67e007ffffffffffe000000007ffc00000000000003ffc03f00fc0fe0607fe1e3ff879ffffffffffffff2ff
  | 2, 12 => 0xcccc000000000000000ff9e58078000fe0007e07ffe0007e0003f3c3c07f0f007003c70f03f0618181ff9800001ffffffffffff3ff000fff003ffce38f0e3c3803e797987ff801ffe71c7ff1ffc7ff3fbffc0007f00038e3c38f0e00f801e7ffffc07f8000000000000000000
  | 2, 13 => 0xf00003c00e38f0e3c3803e787987ffff1fff81fe66dffff1cfff28333300ccc8000000ccd800196001ff9bc7fe5ffffffffffff3fffef0001fc0000000000000fc180060787f01e1ff1ff871e1f81f3cfcc0ccc8033340fc000332400068001ff9807f80001ffb7fedff3fffc
  | 2, 14 => 0xf0001fc000fffffffffffff800006666ff9f980067ef9fbf1cf2f3bcccc873337ffc00000007186801e666438001ffe664800038c34350ffcde3ff2000ccdbff6e39ffe57ffff000007ffffffffffffffc03ffffffffffffffffffffffe01fe199980000000199b666dc73cbca
  | 2, 15 => 0xffffe00000e38000000003e79007e666f19997e0666d99b7fff2f2800007f0f0c0003c70f1c0000019fffffc0001fff99b0001fffffca0fffe03fff0000003fc00007e0007fff01fff8ff878fffffe0ffc3000007ffffc000000000000000000000000000001fe07f81f80fcfc
  | 3, 0 => 0xf000000000fffffffffffff8000799990e666800000000000000003f3337fccc800000000000000001fe1e3ff87800000000000000000fffffffc3cfffffffc38fffffff8787801e1e7ffffffffffffffffc3f3f78fcfbffffffffff8fff7f7fffe3ffff9ff1ffffff1ffffeff
  | 3, 1 => 0xfffffffffffffffffff87801e1e7fc7871e1c7fffcbcfffffffcccbffffffccdbfffffffe00000000000000000000000000ffffffffffe38fcfbf3ee3ffdfdfffff000007fffffffff80000003ffff80f0f38e3c38f0e00f9e5e7ffffc00001ffffe00001ffffffc
  | 3, 2 => 0x1fffff0000000000000007ffff8001fe07e07f81fe07ffff3f3fffff8ccc800000000000000001ffffc00001f800000001fff000000000000000000000000ffffffffff80fffe07e07ffe0007ffc03ffff3f7ffcfbfe3ffffcfbffff7fff999800001f800000001fffcb00
  | 3, 3 => 0xffffe03ffcfffffe3ff8ffffffff807ffe01f800000000000000003f3337f0003f03fff0003fff97ffffffff8001f81fff8001fff00fffffffe3332fffffffffffffffe500000000000e3878e1e3fe0c34303c3c7fffff8e3ffffffc0f9e5fffffffffffffffffffffff80fcfc
  | 3, 4 => 0xffffffffff0000000000e39e5807ffffffffff1c7ff1ffc7ff3fbfff3337fcccbfffffffffffff97ffffffff800000000000000000000fffffffffffc0ffff336fffe5fff807f000007ff800000001fc0c03ffff800003ffc0000000000000001e1c0078600e000078e0000d00
  | 3, 5 => 0xfffffe3332fff0000000fffff8007f80000007ffffffffffe03f003fffffffffffe3ffff0e3fffe5ffe000038001f80664800038c0035ff0f1ffc3ce38f0e3c3803e7979fffffffffffffffffffff1cf2f2bfffffffffffffc38f0e3fffffe7e0003c0001f8199b0001fff00ca
  | 3, 6 => 0xfffffffffffffff03fc0ffffffe7ffff00000000000000071cf2c03fffffffffc00333600038e6019400003ffffffffffffffe00000ffffffe03300fffcc03300fffffe47fffffffe07fffffffe07fffffffffc07fff0000000000000000001f999bfe665f81fff8001fff00ff
  | 3, 7 => 0xffffffffff000cc03300e006464019800066000019806600e00d0d3f3337fccc8003336ccdb8e797941fe03c7f80001ffb7f81ff3fcfefffffffffffc0fffffc0ffffe7ffffffffffffffffffffffffffc03fffff8fcfbffff3efcfbffffff61ff9bc7fe4001fe07f81f80fcfc
  | 3, 8 => 0xfffffe3332000ccdb336e39e5e578000000007e078700007ffc03cfffffffffffffffff0003fffffffffffc07f81ffffffffffffffffcfff01fc000fc0fffc000ffffe7fff878000007fc00000007fffc803f3007fcc03f03fffcc03fff91ffe000000001f81fff8001fff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4ff004bfc0492ff03fc0fca7e7e1787813e1e71c7871e1c13f3cbcffffffffffe492aadaab6494015f9ff56b7fd7fffffffffffb5fffcafafb37ebfffffffffff6fefff9faaaafeaaa7e07ffe0007ffd43fd7ff3200001b6d552554bfeffea1ffffffffff249556d55b24a00af
  | 0, 1 => 0xafafb37ebfffffffffff6fefff9affe64000036daaa4aa97fdffd411540125501203fc00003f28a1f84a0a04a829c01e1c00004fc50f35ffcc800006db5549552ffbffa827f8025fe02497f81fe07e53f3f0bc3c09f0f38e3c38f0e09f9e5e71555625557fffffffffe921af00
  | 0, 2 => 0xffffe80000fff5549552fffffa8719990e666edb19926648e30d0d42aaa80aaac0fc000fffc0015e00eaaa9daaa800000000016de50ff00000000006db55495526daffa87ffff400007ffaaa4aa97ffffd40733378ccc8927336ccdb8e797959ff56b7fd7fffffffffffb5fffc
  | 0, 3 => 0xd0505d81401c00f1c000d8180060e666f1999124e66d99b71cf2f2bfff77f5553f6ffff554bffffffeaaa8900000d80aa90001ff750505ffcdebff26dbffdbff6ffbffff7ffffffffffffffffffffffffffd7ff3200000000000000248400005e1e04f879c71e1c78704fcf2f3
  | 0, 4 => 0x4ff0049540492ff01540fca7e7e7ffff400007ffaaa4aa97ffffd407333200000925112444b8e7968140066fffff249556d55a00800afffffffffffdb6ffb7fedfef7e7faffe64000036daaa4aa97fdffd43ffffffffffffffffffffffffffe39999000004928892225c73cb40
  | 0, 5 => 0x5ffcccbfc06dbff4bfd2ffbfffe7ffff400006db2a80aa07f7bf1413fc012ff0124bfc0ff03f29f9f839999866004939896625c73cbc84ff0049540492ff01540fca7e7e27f8025fe00007701dc0784323b343c3f60f0c71c3c70f1f6061a19600ab6802968001f800006b0003
  | 0, 6 => 0xfffffffffffffffffffffffffff8b333f0ccc93b666c664f1cd932ab30c95cc36493309cc278319193ffffffffffffffffffffb6bafaffffffffffffffffffffffffffffaffe64000036daaa4aa97fdffd40bc3c09f0f38e3c38f0e09f9e5e69fe0097f80925fe07f81f94fcfc
  | 0, 7 => 0xb00ffb403fb6d00fc03f0358181faaaafeaaa7e07ffe0007ffd43febebecdfafe492aadaab40900147601ff6807f6da01f807e06b0303a505135414fc0fffc0006fea879c555589555ffffffffffa486bc03ffffa0000249000000024940001ffffd00001248000000124a0000
  | 0, 8 => 0x55545e95506c0ffd8000ffba87f57d7d9bf5fffffffffffb7f7ffcfd5557f5553603fed0003fbca1fe00002ffffe001556d55a00000af0aaaa02aab6e4554aaad6daa82827fd525ff5a5fff81ffffe53fff3d5557f5553f03fff0003ffea1ffffffffffff249556d55b24a00af
  | 0, 9 => 0xf5555fd554fc0fffc000fffa87f800000000036daaa4aa936d7fd43d5557f5552402aad0002494015f1555625557fffffffffe921af00a00333403f92400b402d0040001a7f80000002492a80aa07e53f1422aaac4aaaffffffffffd2435e005e1e04f879c71e1c78704fcf2f3
  | 0, 10 => 0xafafb37ebfffffffffff6fefff997d7d13f5ff1ff871fff93f3ffcfd5557f5553f03fff0003ffea1febff9997f80db7fe97fa5ff7fffc2f0f027c3ce20f0e282827e2879faaaafeaaa7807d7a0005bf943fcbc34095053863c3850409f9e5e68ab5492ad695bfe0007ff9453fc
  | 0, 11 => 0x1cccde333249299926648e31a4d62a80acaa07e07ffe0007ed543f00000000000000000000000000005e1a04f869c31e1c78604fcf2f3afafb37ebffe4fffeaad6fea879bfffe53e1e71c7871e1c5bfbcbcd7ff37affc9b6fff6ffdbfeffffdffffffffff249556d55b24a00af
  | 0, 12 => 0x2d0d027434e08f0e303027e6979baaaaf6aaa7607ffc0007ffd43ffffffffffff6dbfedffb7fbdf9fe9fe0097f80001540550120000ac4dd004b740480ff03300fca6c7e28282640a00000000000480800313fc04d00fd24956d55b7f29f8a7601ff6807f6da01f807e06b0303
  | 0, 13 => 0x1fecc800006db5549552efbffa84555589555ffffffffffa486bc038cccdfffff6daeedbbb4718697e5e1e04f879c71e1c78704fcf2f3f5555fd55491baab555292557d7e7fd5000007ffaaa4aa97ed7fd413fc012ff0124bfc0ff03f29f9f9ffffffffff249556d55b24a00af
  | 0, 14 => 0x4ff004bfc0480ff02a80fca287e1787812a0a71c7870a0813f3cbcffffffffffff93fffaab7ffea1fe9fe0097f80493549552522103ac5ffcccbfc0492ff03fc0feb7e7e05555beaaa01fd55aaa90002bebc00005ffffc002aadaab4000015fffffd97f81b6dfe07f81fdefcfc
  | 0, 15 => 0x1cccc9cccd249666d99be39e5b280000bffffb6dfffffffb6d7fffebebecdfafffffffffffdbfbffe6600a948028000000000004a00035ffcdebff26dbffdbff6ffbffff7aaaafeaaa7e07ffe0006dac02bc7333200001b6d552554bbeffea1eaaa905557f80aa9555bfff5050
  | 1, 0 => 0x5ffcdfffff6dbfffffffffbfffffffff41555fffaaa5ffffffffd402aaa8000000fc00055480015e003999bffffe493ddff77fc73cbeffffffffffffffffffffffffffff8e666c1111124e66d99b71cf2d02800c85003649000900240100002ffff900001df6aa92aa5fffff50
  | 1, 1 => 0x6fff06fffce38fae3eb8b7e797ffffffffffffffffffffffffffffc733378ccc8927336ccdb8e797951555625557fffffffffe921af00fffffebff2fffffdbff6fffffff2ffe6f199936deeedbbb7fdfff6bffffffffff6dbfedffb7fbdf9fe5e1e04f879c71e1c78704fcf2f3
  | 1, 2 => 0x5ddccc95406c9ff49112ffbedfe2eee6f5bb9364ffed99b7fdf6ffbffffb2ff03ffffd2ff4bffffff99ff56b7fd7249556d55b20000ac5ffcdebff2000aa92aa492100572d7d7655f581f8001fffc80abc317ff37affc9b6fff6ffdb6c75f5c9fe0086600925ba06e81f94fcd8
  | 1, 3 => 0xffffffd554ffffffd552ffffffffaaaa400007e02aa40007ffd4143ffffe4aaae492aadaab64940000bff9b05544db7ffb7fedff7ff50fffffffffffffffffffffffffff855550155581f8001fff8002bc0073337fddd8927bbfccdb8e797de15400055000240007f80000ac00
  | 1, 4 => 0x5ffcdebfd06dbffdbfd2ffbffff7fffffffffc92555b556c92802bfffffa00003ffd552554bffffea03dddfc77764db99b777fc73cbcaffffe9400dfff556d55bfffffa8fffff400007ffaaa4aa97ffffd402aaadffffc0feaadfffc0015f5ffffffc6665fffbbb6eedfffffda
  | 1, 5 => 0xffffecbfc0fffff4bfd2ffffffe0e66661980124e62598971cf2f20733378ccc8927336ccdb0c71715eaaabfaaa9f81fff8001fff50fffff55fffd4fd2fffffc0ffffe7fa7f8025fe02497f81fe07e53f3f17ff37affc9b6fff6ffdbfeffffdbffdd00001ffeaa92aa5ff7ff50
  | 1, 6 => 0x1cccde1110249ccd9112e39e5e571999026066db18906240e30d0c53fc012ff01b6ffd2ff4bf6bfff80000000000924aa02a80d94fc500cc0043300000cc03300e0864647ffff41555fffaaa5ffffffffd413fc05ffffd24bfedffb7f29f9fe0000097f80001540550000000ac
  | 1, 7 => 0x4ff004bfc0492ff03fc0fca7e7e0a222f0888124e66c88971cf2f2840336800c892403600d80c6060439999460604938996265c73cbc25ffcdebff26dbffdbff6ffbffff7fffffffffffffffffffedaebebc00004d00fc00002d00b4000000600002ffffe001556d55a00000af
  | 1, 8 => 0x1b0001552000578068787ec1e18c3078a1e2ec083033ffd5200003f495525503ffff8a1ffffd00001ffeaa92aa5fffff504ffaa4bfeb4b6ff03fedfca7e7e5807fda01fdb6807e01f81ac0c0c733378ccc9b6f776dddbbefffb400000000004928892224c31cb40
  | 1, 9 => 0xffffffd554ffffffd552fffffffdff7ffbfdfdb6f77fddff1ef2faffffff6ffafffffffffffffffff8000003999a000444911200000255ffcc800002494449112f39e5a06fff7fdffddb6f77fddff9cf2fbb6bebf6afafffffffffff6475e185e1e04f879861e1478504dcf0f3
  | 1, 10 => 0xffffea7c3c924a0a282892500519787813e1e71c7871e1c13f3cbcd3fe212ff8926ffc0ffdbf29fff80000000000db6aa92aa4db5ff50afafb37ebfffffffffff6fefff9a7f8025fe02497f81fe07e53f3f17ff37affc8927bb6eedbce797ddc66643999bb6c664999238c3435
  | 1, 11 => 0xe333200000db611004401c61a0877ffdbfffffffffffffffff7fffebebe800003ffd5525549bfbfea015554055564fe0097ffe021af005ffcdebff26dbffdbff6ffbffff7ffff400007ffaaa4aa97ffffd41d5553b55500000000002dbca1fe7f9fbcfe7dcf3f9f7e7dcfffbfb
  | 1, 12 => 0x1cccde3332000889222482100457eeeeffbbb7e4ffff99b7fff6ffc511178444090333600038e68195ffffffffff249556d55b24a00afffffe80000fff5549552fffffa83fffe53e1e77dfaf5ebd7fffffcfbfcc92ff036dbfc0ff03f39f9f83999bc666449399b666dc73cbca
  | 1, 13 => 0xffffffffffb6deeffbbff3de5f780000b5ff90005549552000002bbffffa00003ffd552554bffffea0bff9997f80493dc97725e73cbec2fafa27ebfe3cf0e3ebd27e7979d7d289bf4a7e97ffffe037f7f3ccbc3c09f0f38e3c38f0e09f9e5e6000000000092422008801843410
  | 1, 14 => 0x4ff004bfc0492ff03fc0fca7e7e1787837ffe71c7d71f5c13f3cbfffffffffffffffffffffffffffffeaaa900001fb6aa92aa5fffff501cccdf733f249ccff33fe39e5e5e8787ec0a00e3878e0a16c0c3433ffd57fff5364bfedff03fbdf9fe3999904444492889666dc73cb40
  | 1, 15 => 0xffffffffffda4ffb6aadfef287f9282813e1e700787141413f143cfffffa73337ffdddb776fffffeebeaaabfaaa9e81fdf8001eff50ffffffea7c3cffff5ebd7affffff9a7f80bffff800555b556c80002bfffffedfafffffffffffffffffe7ffffd00001ffeaa92aa5fffff50
  | 2, 0 => 0x2f0f027c3ce3bf0e3d7a27e7ff9faaaafeaaa5a0777e00079ed03bfd5557ffffff03fffaab7ffea1fe00002faaa8001556800000000afbfefe80000fff5549552effffa87ffeeffffb7edffffffb7ffffffd7ff33affc1b6fff2ffcbfeffffc3fd9bc7f64db7ffb7feddf7fffa
  | 2, 1 => 0xb00ffb4014b6d00fc01203581818e6664000036daaa4aa977dffd402aaa80aaac090000aab40000001ffffffffffb6dff6ffdbfdefcff00000000006db55495526daffa80e666f1999124e66d99b71cf2f28bc3c09faff8e3c38faf49f9e5e7eaaabfaaa9f81fff8001fff50ff
  | 2, 2 => 0xd0f0fd83c31c70f1c3c7d81868650019000004920000000002000038ccc8422276d8cc9332471868202019900000492009002406303002faf027ebce3af0e3ff827e7f79800009a01f800005a0168000000c733378eeec927336eeff8e797945e0a04f829c21e1c78004fcf0f3
  | 2, 3 => 0xffffe80000fff5549552fffffa87aaaafeaaa7e1fffe0a17ffd77ffffffedfafffffffffffffffffe7eaaabfaaa9b01ff68001fde50ffcffab5bfebffffffffffd90d7d668787ec1e18e2078e142ec0c0033d5557f5553e03ffd0003ffca1ffeaaabfaaa9fb7fffaaa5fffffff
  | 2, 4 => 0xb00ffb403fb6d00fc03f0358181faaaa64aa07e07fa40007ffd43f0bebe89f0f38ffc38f5e89f9ffe69fe0097fd6925fe07fdbf94fcfc0aaaa02aab6ff554bfff6daffa868686ec1a10e0878e1836c0c24309414095053803c3800009f8a1e7dfe64bff9bb6dfe4ff93f9cfcfd
  | 2, 5 => 0x50504c8140000000000090100060e666fffff924f77fddff1cf2fbf43c3f60f0c71c3c70f1f6061a19fffb900001fb6aa92aa5fffff50ad8d937636fc9ffff3366feedf9d00190a006edb08922248630d044733378ccc9b6f776dddbbefffb5eaaa9daaa9f81ffd0001fff50ff
  | 2, 6 => 0x2f0f027c3ce38f0e3c3827e7979d7d7d9aa0a7fffffeaa937f7ffcfbffedfffff6dbfedffb7fb9f9fe0000005556000000555a0000000fffffffffff3cfaf7ebdb7f797f8e666f5ff9124f76dddb71cf2fbbffffffffffffffffffffffffffe4a0a04a829801e1400004dc50f3
  | 2, 7 => 0xf5555fd554fc0fffc000fffa87faffe6f5ff936dffedffb7fdffff93fc012ff0124bfc0ff03f29f9f9eaaabfaaa9f81fff8001fff50ff2f0f027c3ce79f0ebc3a27ef9f980000b1999000444911200000228000000000000000000000000001ffffffffff27f556ffff24aafaf
  | 2, 8 => 0xafafb37ebfdb6ffb7fed6ee7e79fffffffffffffffffffffffffffc002a8000ac0b400000fc00006004a0a04a829c31e1c28204fcf2f3ff5f5ffd7cff8ffffc38ffff97fffffffffffc92555b556c92802be7bbbfceeefffffffffffae7df940000000000d80aa90000db55050
  | 2, 9 => 0xf5555fd554fc9fffc012fffa9fff19990e666edb19926648c2090957ff37a5541b6fff6554bfeffffcffffbdfffddf7fff7ffdfffffffa00321cccd9242224889004001297c7c13f1f71cf871f9f13f3efcc73337bddd8927336ccdb8e797df444642911b26c00499920082401
  | 2, 10 => 0xaaaa02aab03c0003ebd000510077ffdbfffffffffffffffff7fffc3e8000fa0124bfc0ff01b29f9e05e5e44f97bc7de1c79f24fcf6f3000017ffff6dbfffffff6daffffaffe651e1836dfae5eb97fdfffc82aaa80aaac0fc000fffc0015e01fffffffffffffffffffffffffff
  | 2, 11 => 0x1cccde3332249ccdb336e7beded71999046606db19806600e30d0d13fc012ff0124bfc0ff03f29f9f9eaaabfaaa9f81fff8001fff50ffeff3200000db65501540fce7e287fffffffffff27fff556fffd43fc000000000092401200480420601fffffffffffffffffffffffffff
  | 2, 12 => 0x5ddcc800006c95549112ffbeda87aaaafeaaa7e07ffe0007ffd43ff43c1760f007083c70f036061819bffdf25557ffffffffffff7ff50efffb7fffff3cfaf7ebdb7e797fb7ff837ffe75d7ff1ffc7ff3fbffffffffffffcf3ebdfaf6dfde5ffffffd97f81249540550124a00ac
  | 2, 13 => 0x2f0f027c3ce38f0e3c3827e79798f777f1ddd93fe66dffff1cfbf282222008888024000ccd80011601bffdff7ff7ffffffffffff7fffe50504c8140000000000090100061787d13e1ff1ef871e1f93f3cfcc08888022240d800033240004800bff9b97fc4db7ffb7fedff7fffc
  | 2, 14 => 0xfffffffffffffffffffffffffff8e666fd9f9924e76f9dbf1cf2f3b8ccc8733376d8cc93324718686bc666438889b6c664888038c34351eecde3bb225bccdbff6e39f7e57ffffc9555fffffffffffffffd43ffffffffffffffffffffffffffe39999000004928892225c73cb40
  | 2, 15 => 0xffffe80000f3c5041410b7f79287eeeef19997e4eeed99b7fff6f680000560f0c0002850a140000019fffffc2221fffbbb2aa5fffffda0aaaa02aab0360003fed0005600055550155587f8285fffa406bc0000005ffffc002aadaab4000015e8aa0092a80925fe02a81f94fcfc
  | 3, 0 => 0xfffff92aabfffffffffffffffa8719990e666c92111244488200097f7777fddda402aad8892494015ffebebffaf9241556d05124a00affffffffd7cfffffffd7afffffff9787813e1e77dfaf5ebd37f7ffceffbffdfeffffffffffffbfffff7fffebffff9ff5ffffff1ffffeff
  | 3, 1 => 0x8aaab12aabffffffffff6daffa87fafa53e1e7fc7af5e1c7fffcbcfffffffdddbffffffdddbfffffffeaaa900001200000000124a0000fffffffffff7dfefffbff7ffdfffffffc9555ffffffffffedaebc03ffffa9f0f3cf3c38f0e2dfde5e7ffffd92a81ffffe92aa5ffffffc
  | 3, 2 => 0x6d55400000000000000057fffaa65fe07e97fa5fe07ffff3f3fffff8ccca49222488924940115ffffd00001fc8aa90001fff50500000000000000000000024a28287ffaafffea7e07fff5407ffd43ffff7f7ffdfbfe7ffffcfbffff7fffbbb900001f92aa92225fffdb50
  | 3, 3 => 0xffffeefffcfffffebffafffffffd807fda01fc92005a0168128000ff7777f5553f27fff444bfffb7ffffffffaaa9fc9fff8001fff50ffffffff3bbbfffffffffffffffed000000000006182840a124043400bc3c5fffff8e3ebdfaf49f9e5fffffffffffffffffffffffffffff
  | 3, 4 => 0xffffffffffb6deeffbbff3de5f7fffffffffffdf7ffbffefffbfbfffffffffffffffffffffffffffffffffffaaa9249556800124a00affffffffffffedffffbbffffedffd807f400005b6802400901ac0c03ffffa00003ffd552554b6d75e00014140050600e000078e0000d00
  | 3, 5 => 0xfffffe3332fffdddb776fffffed67fd589555fffffffffffed7fd43ffffffffffff3ffffaf7fffe5ffc222038889b00664800038c1035ff5f5ffd7cf38faf7c38b7f797ffffffffffffffffffffffdefbfbffffffffffffffffffffffffffffeaaabc2221f81bbb0001fff50da
  | 3, 6 => 0xffffffffffffffffffffffffffffffff400005b6a22488979ef2d03fffffffffed93bbfaab7cf681df15556ffffffffffffffe921afafffffec3300fffdd4b752fffffec7fffffffea7fffffffe97fffffffffd57fff52402aadaa02494015ffbbbbfeeedf81fffc449fff50ff
  | 3, 7 => 0xffffffffff924eeb7badf2d6477a19800466024919806600e10d0d3f7777fdddad27bbfccdbcf797debfe8bd7fa0da5ffb7f81ff7fcfeffffffffffff6fffffedffffe7ffffffffffffffffffffffffffffffffff9fcfbffff7efdfbffffff6bff9bd7fe4925ff27fc9fd6fcfe
  | 3, 8 => 0xfffffe3332b6dccdb336f3de5e57aaaa52a0a7e07af40007ffd43cfffffffffffffffffffffffffffffffffb7fd7ffffffffffffffffcfff55fd554fd2fffd540ffffe7fffafa400007fc2aa4a087fffc943f7557fdd53f03fffcc03fffb1ffeaaab20001f81fff8001fff5050
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 456 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 456 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 456 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 456 then wireAt i else 0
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
  | 6 => 65
  | 7 => 706
  | 8 => 543
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb5d4a40f8054e51f6642367f1d32cc6f14f7647f0c8e950eb51a969e9ae21aae5623285e0a272b6d991a8b4d67a7fa0d34680bfcaca242fc5972aadc4d737dbc2e5442ebf9176febb5571d4b8c687eeb2c1eb0dab4adcc4a104dc759bdae575985575dd91b4c06d8bb9302789d9ede987032a977c2d56747ac76772769d84e0760f3ba76984907b5bb060bf585c938f53d45b4952c62c9d4fab94764f73008b4e86bb5f4bc6804147c7d27d4542e07740c68c233986308034406e803120926e2eb3877629869ad521a5b9a01c1446ee1aa4cc2c18d0a89717a70141171b201512bfd48c10b38c300bf8a5f40aa1d79e08b93c3708a4d8c401a0cdd10045cd6b
  | 6, 1 => 0xfeaaaf92
  | 7, 0 => 0x155b231b1513d52b13db80c413b0aa69137d159a1336bf78130fd46b12ba189012468c3812373fbc12344f2212244500120d0f3e105fae6e102bbd8d0faae4700f951dac0f544ec70e657e930dcbec5d0d6cdfe80d69f8b30d16d6460cd142340c91bb880c51f0e90bf766050ac65b250a9c659f0a91bd830a5779500975d7d209380fd408d2564307c4f17b074f5184074862a9072f7f9a0703f3cf06b5a9cc0693111506702c4b060df97305b3e27405adbcb60593684104bc78390488472a0451b7250371b7ae036ac18802cd2a11028e5f840285c8da025be68501e3fbdb01701e9d01520e1400fe0bba00e3454100ddacaa00babb9b002bd69100173993
  | 7, 1 => 0x29e34875293cc1c128e9a05328a985ec282954b627b0a806279f94792792ed33278b7ca5276fbca327085b0226bde4b6267858ab264663862604191425dd4c8725ba81a2259602d1255ab8c624b64aa324b2ba8123d66c0123981680237cdf752362218522ee679722e2f89f22776461222e29c8221de1df2211e9c1214d3cad20e552502095c482200418631f83d1e61f3b8bc11f3a81811e7de7211e4bb9171d18c2e81cf51ab41cbc460c1cadccc41c8d0fad1c4774511c2ddfdb1bf5e1041b7358081acd78dd1a88e08b1a5449f41a4307a91a0cfc0419edad7f1931313f191c66b418c949bb17c643f8175f864b173278ed16d9da46165ad6cc1651579f
  | 7, 2 => 0x421ddd7141c9edef4128b85840802c954062af31403b1c193ff50f153f61959f3e9e3d9f3e87bd2c3e5292743e06d4c33da1925e3d5a2c6c3c3132a73ba4722b3b801cbc3b772aa23a28afe239a231d3399419c3395d73d2393070e138d659e23771af5f37235dc336fff84636e9b4de36463f313506e00b34c1eb7a33dd330933b070ed33a2557d335a973e32f7a6263278888632607e9c3245056c315e80933144371030e893b330e2f8b830be6335307b14fa3065364c30166e862fce003c2f9746aa2f2ce4cc2e06bcc32db8c1c32d5eedfb2d3c4e342d0125432cee312a2cdd6e902cb9b1a42c89e7172c0181db2bb7946e2b2ee6b12a9d14172a185735
  | 7, 3 => 0x5d81b6995d2738d75d2251fb5c5f392f5c09abb45bffbba95be0a0df5bc1c96e5ba40c035b2b97465a42c9925a3f1ea55a2ad2705a022caa59dc71bd5968daf4584980bf57fe302e577cac465756bf3657070c4f55de241e55801ac55560122954dbdb86548979ee546fb41b54663b8f5432c21153f4d42853a9fb20526a033a4fee32ef4fe2b4ad4f794c924f6d14b64f29e0d14edfaee24ddd520a4d6518eb4d5727714d51dbb64d3e1ed84cafc42b4c3ede224c1affd44b02bea24af7ca634a907a4b49dd75b749d14abc494534e14900642248fb6fdc474f6aeb4745b74946ec3db946c0e4b845d30e8d45805f4b449cab7f444e344d43dcc8b4421dfd19
  | 7, 4 => 0x729ab36a7261ed7972395a88720bcf6a71d18b37719899b9717cb6c07168e67070efec4270c409cc6febd4686ed607c66ec6e9996e6463096e295eb96e144d456dfc3c5b6def1a866da50fba6cf2899a6cd6c8606c6df3a36bdbbe3f6b71051d6af397156a31dc946a2a681b6903158268f996fa68ca457668810486681828b067e462e8679e92206770f1946613f98e65a07173655ad61764fbc9a264e9940364e7d4c564b2fce364900777646f49c66432002463e0daa3639ff5ea62ece91062ccf2c462720d266200f11861c4ca0961b8fef3610723526105ed1760ad96c660927ba85fd8f5d75f6610775f4b392d5f23f9495ec9c80b5ec6d6b35e2af37d
  | 7, 5 => 0x87df43fd86cc728e86706f3086475aec8597b3f085325e8684c030f2848f9194847892e4846c584a84554d6184408b86842f35f48429fe238418d0d18416e25183e2b03383d55b4e83b3d10983af9dc3837e504a82cae6eb82bdd06b82af60f181d34bb58159c9f0814e341380ffc97880f41d1480b06233804fcc118031dae5800e90317f7740317f19fcc57f16c98d7ee09cd67ebd748f7e675c5c7e36f1407e1a41d17b4e07a07b3c6fc47b1569587afe2c257ad9c9cf7a94adbc7a7bde1f7a71e2597938793f7861193e775bb9297752afe97746b30e77101fde765476527653abcc764d160f75b65fd3756ef4f474ce077f73fad5ba7340ec507332ee94
  | 7, 6 => 0x9f0120089ee8402f9ec525f09e937c8b9e5494c79e3579fd9e2165459dede79d9d1cd3b69b69b2ca9b0e5f319a552cae9a53094c9a3a2cdd9a1ae87b99d39a8b99a7df6a98d1428797acbdb1976134859757991a96cc2a199661c83b956f33f79537d78c94f64d12945ca15493e0da4193b4f31693646bf0928887e591607a009113a2ba90faa9728ff1716e8f9cdb348f0439188ef38f198eec82708eac1c1c8df2c8258deb1aab8de4625f8d852f9f8d6196138d38fc838d31ab898cbb4cb78be79df08bd8affb8b41cc588aabbf458aa6c8a88a90dac98a6c67b389a81592898c180c8971714d896d434e8959ec9e890870db88ea6e9b88e82bac880948ff
  | 7, 7 => 0xb616efc6b6149251b60cddb8b5c738d6b5a174f8b55e57c8b5582c3eb51290e2b4dfba77b4541452b3e0c6e7b398956eb2ab3aa7b1c55dbab1bad7c1b17be717b12b8a76b121f52cb0f7c4aeaf95b2a8aedcd46bae532b4aada965b3ac52b293ac370f40abfe9dd5abb50135ab5b74a9aafa63baaaab4b85a9c19100a976233aa8e34210a8b0567ea89574a1a890d603a84c7657a7d3d57ba741bc7ba729fa1aa6b39975a5d3210ea5d11986a5b70c88a544fc09a5131d6fa4f402a5a4dddfcfa48c7509a47cfc61a454e127a2c66c52a2b7fc6fa2ac0e11a20951b7a1d88848a1bba7cca1b94fa8a1af4b50a1869e26a13bc272a11191f4a0d8e4b1a00154f7
  | 7, 8 => 0xcc731093cc478247cc446739cc2a122ccc057ca9cbf93ee8cbedf5bbcb312bdcca3cff01ca299d24ca1b98ddc9f5190fc8f9ad78c8b49109c871f6cbc861f688c788cc64c77abe22c6380503c5c05a0ac5ac0a08c57f804cc52bf8d3c4e5b8e8c4b92c15c490a242c3d0f86dc33e8f23c3376a2fc28fa58bc1609695c1498822c13a6001c11c134cc07bc497c03691f8bfee87bcbf9f4a40bf9eb5febf528c2cbee87542beb18fb5be93a0cbbe3befbebddaf3d7bd816734bca87ef1bbddd3a4bbc864ccbb907953bb060491bb0557aabae5d9d9bab069ccbaa2c51eb9ef4e69b8e1ccfeb8d73c9cb89cf869b8326cf4b7ae08a2b7a1f54db73af671b6b87180
  | 7, 9 => 0xe30a9fcfe2e37376e2e25028e238abade2134819e19c86b9e11b01c6e0cbdd21e07b9efee02ea024e01c9ac7dfdf8bdfdf9f71f0df752a01deea97d0debad3e1de8d753ade471fb8de2ff72edda7b50cdd1950dedd09461fdc1e7956dbef145fdbd2b648db322c43db126aabdae8fa02daa64b17da78801ed9cf96d9d969bdaed92f797bd8c02ba6d7afbafdd729c89ad72631afd64aff8ed633f60ad63069a2d57f5945d5723b89d4a27a0dd42cda16d2a1eb78d2239776d1b7081dd12fbadcd02833bad008803ecfb5e7f5cf83d0f6cf47edd7cf1008b0ceea35c0ceb9b6ddce428ef9ce16b383ce143b7dcdd1fc9ccdcaa175cd8d080bcd88a925cd679067
  | 7, 10 => 0xff27f417fd9364acfd115b82fcead502fc792c06fc5978d2fc29c4fafaa06856f9b12052f92eead1f91d0ef5f905cab7f7cb9982f78595cbf5e99d22f5a8419df4cad83af4ba130ef4abbd70f494a606f48dc47df4668ef8f4119e02f23eb278f20aecb0f20a8c73f193e66cf0c94cbff0a226bdf08ed00df01e2c64f01d0f1beefdf988eee682d4ee587d50ee573222ee4b3756ee287bffed755617ed11c5d7ec93cc24ec53e40bebff2a3aebf9a96febe9a055ebbf6fd7ebaa6696eb5b6847eab87239ea86bbddea5ac554e9e44460e92f5526e7e545a2e731d286e71ab3f7e6b13fbde63e8b1ae6264571e5cf861ae500e72fe4cb9d88e485ba91e3d9d697
  | 7, 11 => 0xffd52eb8ff958801
  | 8, 0 => 0x1dedaf2f1c4f9d401b5837d81b23c1681aea0a4d1acd78dd1a1f67561a017ca419d9378519adf7131795e897168f19c1166637bb165c071915d593211526407d13d5d67113753dcd13741cbf12afea6012856fbd1203cd3d11f56dd810fb98ac100f19a00f597a970f3fa5900e1ba54d0e0815b50dd52f760dcb36fc0d82bce40d3268a60c0d30c80bfe0a830b15f2c70b0609310ab35a530a944c7d0a39349c09de22d109d68ccf09b19a3509362f25090539cd0833f08107db97c8078c2302068a022605dedabf0542e9eb053879fc04d926380449746d040b579703b7b653039fa6b50373a7290335e21d011ae94c00e490f200e34df10028e6e6000a0205
  | 8, 1 => 0x3cecc7523cd658e83cc3a4413c5a87423bec44403b7a38d33ad1ad2e3a9b4ae03a93fdb63a5d6d8d39d18c61394fb8b438fa1ff638e13390378e462f375cae6736c21e2336b8da2f36a4a3bc367490733665029135758c3a353ad8eb3517af4534f24128343d60ba3281b02f3242a89b31f62cad31cd2cc230f8a76830be633530290db42efa42272eaf12402e5ad0f42e4d59812dc2dfc42dbc729b2d85324f2d0125432c54b4db2a709c1529c14690298a64c92946da2728c93b4a281f543527b71d742603f20d254a64ef24ebbc0224bbdf592406283b23d66c01237cdf752337f35b22a83ace227957f7209f6777207f55311f1de2f31e7b260f1e6c691a
  | 8, 2 => 0x59241ad358d9d417586cdc5d5843cc145709eed657071c3856f6dacc55eec6f455ca6f1f54faa4b654e7127f53064a725288adbf5259d3f65169f3c250a5f51e4f47666b4d654bd94d60ad1d4d1f0d0a4d0926484b7de2204ad6c4c94999d4f8490f85aa48c7664a48c49ed0479eb2bf475dbbe84732c7a14719203d469f0ce946710d20466ebc01465611ed45f21165455186bb4518904744fde1ff44fac76444bce07c43ce3f714328eb0143007ac44273a13c426ce2424231548841a5e6104127055140fbaa5140c7e707404bf1994004bb263ff68f7c3f236fb03f2081f13ef803273ecab33a3e95daab3e27bcf73dd5d1c13dcd74d43d5b38783d4653de
  | 8, 3 => 0x748f851c744b2fc673f5bfea73ce2ab6723112c271ed8a39716e180b71246430709f29e06ffb47d66ffad12e6ff842d26fe72bac6fe334a96fdeeb236fc605806fc23a426ecbe70b6e9f6f316dc9ac696db13d6a6d7021b16d097f346c6fb5386b6945db6992b6f76990f2506905f1de687be4eb686b79bd67fd978d66f021906673a3f36633c4bb658d4dec650d018564fe0ced640b0b2163e0daa3638c7ff9637cf86f632cf89862ec7d2c62e4a82461f6fab761acaf40619d587e615fcb7161437d3a611f4c9560e28372608c27d860800df65f0070025df356535df314645d2251fb5cd9d4965ccd19515c84385a5b9300ff5b642e405aec5f875a07587a
  | 8, 4 => 0x8c376bfc8bfe1f158b313f378aecbbcc8a1e349e8870e3ea87eccaff87d44ae6878bfb77873e452386ca8c4985f394f385e9baae8552cf1785096e75848e7339847d64f5847427a684515c628418d0d1838f11738335bccb82bdd06b81c436db8166b81281544ac580f86743805cdfa18033a9f37fd0a08c7fc58d287f4e6f717edfe1557eb1fcf27e66cd0b7df89e587dd54d407d7af2fe7c5cd0ed7c5b23ec7c5139427bf5a68f7be7163e7b9511f57b34b1e67b0689127a7d51517a73dcc579e4cdcf78dc266778bbf1df789c2ad67761408c76f5200b769239d8767fbeac762e800a75835276757c98e975799391755088bc7506df3b75001a6b749a9120
  | 8, 5 => 0xafb0ccd5aed3962eaec60e88adb40031ad2b887fac905a35abfe9dd5aaa5def9aa8f5ebaaa83b7faaa179779a9dcb0daa87d0737a8249728a7b45779a787170ba7451c10a6132c8fa583c668a443ceb6a4219285a31aba40a2801d8da1f93924a1b7ccb9a08a9f8fa0580e3a9f665d639ea809f79e6b37349e2ebeaa9ddc40279db428559d99e6009d7dd3be9d74f3089c2db8489b53d3019af4a61499e605dd99a889eb9953801d988a940b971576b396d0746a95a5e4029510fdda94ba15be9474a5f393ed392e92e93b1e92e0a5cc92b76c1d924c0e449222e77090bdf7528f7b7f1a8ebfc4d98e6174548dbb17a38d7050208d217f1f8ca08ee28c564a1f
  | 8, 6 => 0xcf2bfc21cee4c0d7cdfdc547cd087d4bccf7257bccc2315bccaea0ebcbf8a2e1cb4cccc0caea6e3dcad798a1ca61dc07c8fe0049c8abfc00c88e04d1c8200e9bc8056c20c7b2b977c78ef939c74fc98cc6ff1725c6fce2b0c6961c3bc5d12534c5b466f5c56e85b2c4fea445c404d970c3c94e1ec3b2d527c397ce49c32161ebc2f82f95c2838668c24a4dcbbffa6377bf932072bf203be4bf043721beaa9bedbe9151c1be33af47be137c31bca839f7bca76cc7bc493651bc2f8825bc1bf5eebbfe3380b94a71c2b8d96746b8c5c946b6c6f64cb5f3d32ab3a73663b398956eb36f1e86b2f317fab2b08fa7b1c03c6db1835a13b0f7c4aeb0ba412eafdf0f0d
  | 8, 7 => 0xf2355aabf1b3c92ff1585dc2f11ca230f110d2ecf0cb414af0ca0198f08bbb4af031a44bf023cf4befced22eef602a22ee7ae469eda38237ed4cb68ced407379ecdca221ec49cb77eb387d72eb2abf7bea6b2033ea5ac554ea52f08fe815afe5e7919837e7484ecae682d354e5e6e061e59bb07ae4f1973be39c45fae2b31bb3e2699555e1daa23be11b01c6e052c65fe04b7191dfdc66f4df39d17bdef13f23de2301cdddcd7784ddcd5c28dcae7700db22e5a3da40aaa2d9ce1a0cd965f631d8a178c2d85ec19bd7202886d70629ebd64c5e49d5a17579d5785759d56e1b5dd4950c5cd3360f72d2cc32a8d2239776d12c9509d0c5d5bfcf539ec1cf3c511c
  | 8, 8 => 0xff4ee851ff1600c5fe4a5a22fdcbb131fdae81a5fc959272fc481500fbb07c3ffb443382fb10db2cfad91c3efa8ae9a3fa15893bf98822def91587e0f83aaf27f8213c27f7e6f7f4f79aa205f72e8184f589f083f50052a3f4d53b27f4985f28f4063ffcf3f7ad9df3b5d1abf3481209f2d2750bf2a17b2cf29d48eb
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4cd087d4bc2f82f95b2f317faaa1797797b9511f5475dbbe83f2081f1343d60ba19d937850542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x6a190400d43108000040081000801028c1024000030040db020900800c01036a1a0400000000100060081c6081200001002051820480000600818008010200180207182048000060081c608120000100204d43108000040081460812008c102400000000100060081800c01038c1024000030040db02090080080102
  | 6, 1 => 0x8c102400d81048063040900360412016a19040118204802304090065109201ca212402d43408000040081651092016a1a0400c43508000060081e5109201001002040020040a30409003604120100180206d810480400400814608120000100204c43508000060081800c01030018020794424806304090046081200
  | 6, 2 => 0x65109201
  | 7, 0 => 0x242020000000c0000002800000050000000a000284040000000000c4100001802000000000800000030010010000000002000000080000002800000010000000400200408004088000000001001802000000000400600808000000000000000000000000000002800000020000000a00400400000000280000006
  | 7, 1 => 0x2c200005004000000003000000000000420000104404008008000000005000822020003840400000028000000300024200000000000007080000c01030001c20000008404000000000000003001802060000000c0000002800c8100001882000000000c0060080800000010000000800400400008008000000003
  | 7, 2 => 0xa0000000c00000000000000000000004004244040000000800000040000000c0005840400030808000000400000004000000080000001000121008c102400000000040000001800161000012820200500400006208000000003001902000000000c0000000800811000010020400000004000708080000003
  | 7, 3 => 0x1c20000340400006a0800000e1010000000c00000011b020900800000060000000c0000000c00090800000610000190200000284000003080000d01000001420200000008000b080000c410000180202000000040000002800000010000000a0001840400000018000e101000000040000000800000030000a100
  | 7, 4 => 0x4000284000000001800000050000000000000004000708080000004001a8200000484040000000000000006c08240200028404000000080000004001282020000001000000028000000500000000000000040000000800c010300000006000000000003080800121000000000a000000080007080000c0103
  | 7, 5 => 0x188200000000140009080c60812000002c2000000000c00000010014010000000004000000040040880000000010000000c000000140000001800c41000002c202003004040040880000000030000000000048400000000280100100000000000000000c0000002800000050000420000000010006208000100100
  | 7, 6 => 0xa000000180000000800000060000000200000008002608000000003000000080000001400000000000e10100190200000000040084880800000066c0824020004840000000000008010200188200000000180000003000c810000128202000000080000000000000030000000a00000010008008000000005
  | 7, 7 => 0x60000001400000008010c1000000c202000000080020880800161010000000600000014000000280000006000242000030040400000018000a1000001c2000000840400000020000000100000008d43108000000002000000010000000c00000014000508000000006000000060000001400600800000e100
  | 7, 8 => 0x2122020000000c000000080000003000000060000000c006008180000002000042020000001400000010000a10000000006000000040000000800941010000000a0005840000000020000e1010000000600000010006008000000004001a82000000000c004088000000006000242000000000c000308000100100
  | 7, 9 => 0x400000004000000300081100001022000000000c000000280000001000000000000001400600818004110100000002000284040001080000000020000000c000084000000001000161000000000a0000000c00000018000000600004202000000100009080000000060000000800104404000000100000002
  | 7, 10 => 0xc0002840000000010000000100102200000284000040081000000030000000a0002840400000028000000600004200004244040003080800000040000000ad8104805b020900800000040000000a00000001b02090080000002001a02000000000c000000046081200002122020000000c000000000109101
  | 7, 11 => 0x2003004000000001000000060020020000048401b0209008000e100000242000000000c0007080000000010002420200058404000000080000006000000080000000c0005080800d0100000000071820480000000008000000400180200000284040000003000c41000020020000018400000708080000001
  | 7, 12 => 0x2c202000284000005080800000010000000200000000000000280000005001882000000000c0000001000061000000000a003104000000002001091010018020200000004000000280000004000000000040040000000028000000500000004004244040000002000000020000000600000018000000200000000
  | 7, 13 => 0x2420200000014000000280000005000000040000000800000028000a101000000040000000c0000001000161000000000800000014000b08000140100001a8200003004040000002c608120000000006002504040000002000000000000000000000004006408000000003001a82000000000c004088000000005
  | 7, 14 => 0x1802060000000c000000200000005000000020000000400090800001610000000006000000080000002800161010000000c0000000c000000180000000000000060034040000000018000000300000006003004040000001800000060000000000000014004a0808000a10000004202000000140000000800c0103
  | 7, 15 => 0xca212402000000080001080000000010018020200104404000000100000002000000080020440000000008000000100000002d810480400000028000210100000006004244040084880800c01010010220000000014006a080000000060018020600000004000000200000004000042000000000c004a080800d0100
  | 7, 16 => 0x60000000400000020000000500000008000000000000002800c410000102200000000100000003000000040000000c00018401b020900800c410000000000001044040001080000d410000000002000000140000000800811000000000c004004000080080000000030000420200028404000000280000003
  | 7, 17 => 0x1c200000000080040880000c8100001902000000001400000010000000600000000000000100000001800000060001c202000000040000002000021000000000c0030040c000000300000000002002000000000c0020880c60812002c980402002504040000001000061010000000400000018000708000002101
  | 7, 18 => 0x142000000000800050808000e1000002c2000020440000030808010c1000000000c000000080000003000000060000000a000000040000001801091010000c20200000008000000100000003000000040000000c00600800000000500000002001304000005080800000040010020400018400000000180016101
  | 7, 19 => 0x1802060000000c00000018001610000000006002504040000000800d41000018020600048404000b0808009410100102200000000140009080000000050000c20194424804000000180016101000000080003840000000028000e101001a82000000000c000000280006100001022000000001800000010000a100
  | 7, 20 => 0x60000000c0007080000000000000000800008400000b080800811000002420318204800000000300012100001802020000001400000030000000500000002000384040000000000000040000420000310400000b080000c01030000000c000284000000001800000030000000800018404000708000016101
  | 7, 21 => 0x190200000000140040880000000000002c200000484000060080800121010000000000008402304090000000003000000060000001800000000010010000000004003104000020880800121010002c20000000010000000280000003001022000030040c0068080000021010000000800000008000000280000004
  | 7, 22 => 0x30000e100
  | 8, 0 => 0x8000000040009080800000000002420000000000000000080002101000000040000000c0000000000000000000000000000004000000180000004000142020000000c000000000000005000000020000000400408800000000300000000004004000000003000121010000000a00000014000108000109101
  | 8, 1 => 0x6000584040000001800000030000000000000004008488080000005000000000000001800000008000e1000000000a000000000000002800000010000000000000014000b08080006100000000000000000c00000008000000000000000000000100000000800411010000000000000004000000080000003
  | 8, 2 => 0x600000004000000180000002000042020000000400000028000000100000002000584000000000000121000000000a0000000c0000001000000050000000200058400000000300000005001a820000028400000000080000001000000020000000c00000018000a1010000000400000000000000180041100
  | 8, 3 => 0x200000004002088080000001000822020000000c006008080041101000000060000000c000000000000000001022000000840400000008000000500000000000084040080080000000050002c2020000001400000028000210000000000000000040062080000000010018020200000014000000000000000
  | 8, 4 => 0x20000001800408800000000400000006000000040000000000000030000000a000000040000000800000030000420000000010000000080000001000000020000000c00000028000000100000000000000000000000800000010000000a000000000000001800000060000000000000000000000180000001
  | 8, 5 => 0x2122020003840000000028000e101000042000000000400000018000000500000002000184000060080800000050000c20200000000000000180000005000142020000000000000000000a101000000060003840000800800000000500000008004244040000000000061000000000000000004000308080109101
  | 8, 6 => 0xa000000000000002000161010000000a00000004000000080000003000000040000001000000030001610100000000000000140000000000000040002c200000384040000002800000060000000a0000001800000030000000200000002000000000007080000000010000000c00018404004088000000004
  | 8, 7 => 0xa00000004000000080014100000000040032040000010808001210000000002000000000000002800000060000000c0000000c0000000000000010000000600000000000b080000000000000000800038400000000300000002000142000000000c000308000000000000000000000000c000000180000000
  | 8, 8 => 0x40000001000000050000000000000004004a0808000000100004202000000000000000000000000001c202000000180000000800000030018820000000000000000000016101000000000004840400000008000000100180200000000140000001800061010008220200000018000000080000001
  | 8, 9 => 0x21220200000018000000000000000000000060020440000000018000a101000000020000000400000028000000000000002000000140000001800021000000000a00000018000000280000001001802020005840000000008000000100180202004244040007080800000000008220200048404008008000000000
  | 8, 10 => 0xa00058404000000000000000000000020000001400070800001210100000006000000000000001800061000000000a000000040000002000000010000000000000004000000080000001000142020000000000000028000000100000000004304000000000000000010000000000400400000000000000005
  | 8, 11 => 0x80031040000000000000a1000000000a0000000c000000000000003000000000000000000000008000e1010002c2020000001000070808000000300000000000484000000003000000020000c202000000140000000800061010020020000000018000508000000003000000020000000c000000000000002
  | 8, 12 => 0x140005080000000030000000200000014000000180000005000000000000001000000008008110000000000000000000062080000c01010000000000000008000000080002100000000000000000c00000000000000100024200000000040000000800000050000000000000000000b08000081100
  | 8, 13 => 0x1c2000000000000000000000000100180202000000100000001800000010000c2000000000c0000000800000040000000000000000000908080000001000242000000000400050800000000000180202000000080000002800000030000000c000000040000000800000000000000600000000000000000000003
  | 8, 14 => 0x1c202000000100000000800000060000000a00000000000000300000005000000000000000400000028000610100014202000000180000002800000020000000a000000040000001800000000000000000000004000000180012101000000040000000c0000000800000010000000200310400000000280100100
  | 8, 15 => 0x2000000000000000000000010000000a0000000c0000000800000050000000c00008404000508000000004000000020000000c0007080800000010000000a000000000000003000411010000000a000000000000002800000060000c202000084040000000800000010000000400058400000000100000006
  | 8, 16 => 0x40000001800c41000000000200028404000000300000002000000020000001000000008000000100000002000000040000000800000000000000600000000000000000000000002122020004840000000008000000500000006001044040001080000000010000000200000010000000000000001
  | 9, 0 => 0x1000000020000000000000008000000000000002000000040000000000000000000000200000004000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 5 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 6 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 219 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 219 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 1072 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1080 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528)))))) (range_split (range_split (range_split (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656))) (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))))) (range_split (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)) (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928))) (range_split (range_split (range_split z7_944 z7_960) (range_split z7_976 z7_992)) (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072)))))))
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
private theorem z8_752 : ∀ i, 752 ≤ i → i < 762 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 752 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 762 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368))))) (range_split (range_split (range_split (range_split z8_384 (range_split z8_400 z8_416)) (range_split z8_432 (range_split z8_448 z8_464))) (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split z8_528 (range_split z8_544 z8_560)))) (range_split (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))) (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split z8_720 (range_split z8_736 z8_752))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 49 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 49 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920320683498170367701793374208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113185__k11_aux

theorem PEqualNP.Outside.V_meta_113185__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920320683498170367701793374208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920320683498170367701793374208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113185__k11_aux.upper, PEqualNP.Outside.V_meta_113185__k11_aux.lower⟩
