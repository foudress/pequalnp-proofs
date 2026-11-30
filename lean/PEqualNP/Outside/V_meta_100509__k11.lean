import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100509__k11_aux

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

def dom_78 : Nat := 0x55550000000000005555
def goal_78 : Nat := 0xffc0ffc0ffc0ffc0c000c000c000c000ffc0ffc0ffc0ffc0c000c000c000c000
def roots_78 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffc0ffc0ffc0ffc0f000c000f000c000ffc0ffc0ffc0ffc0f000c000f000c000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffffc0ffc0c000c000c000c000ffffffffffc0ffc0c000c000c000c000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffc000f0a0c000ffffc000f0a0c000ffffc000f0a0c000ffffc000f0a0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffe0ffc0ffe0ffc0f0a0c000f0a0c000ffe0ffc0ffe0ffc0f0a0c000f0a0c000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffe0e0c0c0ffff0000a0a00000ffffffffe0e0c0c0ffff0000a0a00000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffa0ff00ffff0000f0a00000ffffffffffa0ff00ffff0000f0a00000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffc0ffc0ffffc000f000c000ffffffffffc0ffc0ffffc000f000c000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffe0ffc0ffffc000f0a0c000ffffffffffe0ffc0ffffc000f0a0c000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_78
def pairsG : List (Nat × Nat) := [(6, 14), (6, 70), (8, 72), (10, 14), (10, 74), (12, 14), (12, 76), (64, 72), (66, 70), (66, 74), (68, 70), (68, 76)]
def r1sG : List Nat := [6, 6, 8, 10, 10, 12, 12, 64, 66, 66, 68, 68]
def r2sG : List Nat := [14, 70, 72, 14, 74, 14, 76, 72, 70, 74, 70, 76]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72610822360648]
def xsM : List Nat := roots_78.map (· &&& dom_78)
def goalM : Nat := goal_78 &&& dom_78
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3d96df3c
  | 4, 0 => 0xb8cb76a6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505000000000000050508888000000000000888954000000000000015402020000000000000202055550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 79 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_78 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_78 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_78 == dom_78) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_78 goalM u ys) : RunD dom_78 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_78 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_78 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_78 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_78 roots_78 goal_78 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_78 goal_78 := by
    have h0 : isConstB dom_78 goal_78 = false := by decide +kernel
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

end S_78

theorem low_78 : Lower dom_78 roots_78 goal_78 5 := S_78.noCircuit

namespace S_94
def pairsG : List (Nat × Nat) := [(6, 14), (6, 70), (8, 72), (10, 14), (10, 74), (12, 14), (12, 28), (12, 76), (20, 28), (22, 30), (22, 86), (24, 28), (24, 88), (26, 30), (26, 90), (64, 72), (66, 70), (66, 74), (68, 70), (68, 76), (80, 88), (82, 86), (82, 90), (84, 86), (84, 92)]
def r1sG : List Nat := [6, 6, 8, 10, 10, 12, 12, 12, 20, 22, 22, 24, 24, 26, 26, 64, 66, 66, 68, 68, 80, 82, 82, 84, 84]
def r2sG : List Nat := [14, 70, 72, 14, 74, 14, 28, 76, 28, 30, 86, 28, 88, 30, 90, 72, 70, 74, 70, 76, 88, 86, 90, 86, 92]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [90271996317256, 13290042694670, 92472026220572, 92453668276294, 90254879901766, 72611091848264]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc669b861
  | 5, 0 => 0xf609eea8a3ca71e99cc75571986ab14e603784451aa9a8a31a75e0b1
  | 6, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa0000000000aa00aa000000000000000155555556aaa8000000000002aaa8000505050500000000050505050aa00aa0000000000aa00aa0141410100000000014141010222222220000000022222222555555550000000000000000
  | 0, 1 => 0x1111111100000000111111110a0a0a0a000000000a0a0a0b55551110000000015555111202020200000000020202020555555550000000055550000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x534c05531b05a34105534905834105541705653415
  | 6, 0, 0 => 0x534105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc381801ffffe0fe018c07e3003c7e6001c0cc6cc37ff8000
  | 0, 1 => 0x19c99e439fc0e7cdfc6c000c07ffff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x528201000ada7e0fe81ad2febad7dfee94bdadcecc77ffd496
  | 0, 1 => 0x11899c429680a7ddfded4a4c57ffffd6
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
  | 4, 0 => 0xec96b2c5
  | 5, 0 => 0xcc981b02b90f893e7b1311cf2e160aa0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_78 roots_78 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_78 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 7 := by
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

theorem low_94 : Lower dom_94 roots_94 goal_94 7 := S_94.noCircuit

theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000000000000555500000000, 64, 96)] (by decide +kernel) (by decide +kernel) low_78

namespace S_63
def pairsG : List (Nat × Nat) := [(5, 21), (6, 14), (7, 15), (7, 23), (10, 14), (11, 15), (12, 14), (12, 28), (13, 15), (13, 29), (16, 48), (17, 21), (17, 49), (18, 50), (19, 23), (19, 51), (20, 21), (20, 28), (20, 52), (22, 23), (22, 30), (22, 54), (24, 28), (24, 56), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (32, 48), (33, 49), (34, 50), (35, 51), (36, 52), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 56), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59), (44, 46), (44, 60), (45, 47), (45, 61)]
def r1sG : List Nat := [5, 6, 7, 7, 10, 11, 12, 12, 13, 13, 16, 17, 17, 18, 19, 19, 20, 20, 20, 22, 22, 22, 24, 24, 25, 25, 26, 26, 27, 27, 32, 33, 34, 35, 36, 37, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 44, 45, 45]
def r2sG : List Nat := [21, 14, 15, 23, 14, 15, 14, 28, 15, 29, 48, 21, 49, 50, 23, 51, 21, 28, 52, 23, 30, 54, 28, 56, 29, 57, 30, 58, 31, 59, 48, 49, 50, 51, 52, 53, 46, 54, 47, 55, 56, 57, 46, 58, 47, 59, 46, 60, 47, 61]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [24383184580636, 42997639950357, 24383185030684]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff0000000000003ffffc00ffc00ff000fc3c0fc003f03cf0f3ccf0e380fb32cab300db2d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffaa92d002abaffffffe89ffd40ff480fdbd4fc157f4bff5f3ccf0e385fb32cab309db2d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 7 := S_63.noCircuit

theorem low_95 : Lower dom_95 roots_95 goal_95 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000aaaaaaaa, 20, 21)] (by decide +kernel) (by decide +kernel) low_94

namespace S_119
def pairsG : List (Nat × Nat) := [(5, 21), (6, 70), (7, 23), (7, 71), (16, 48), (17, 21), (17, 49), (18, 50), (19, 23), (19, 51), (20, 21), (20, 52), (22, 23), (22, 54), (22, 86), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 100), (69, 71), (69, 85), (69, 101), (80, 112), (81, 85), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 85), (84, 86), (84, 116)]
def r1sG : List Nat := [5, 6, 7, 7, 16, 17, 17, 18, 19, 19, 20, 20, 22, 22, 22, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 69, 80, 81, 81, 82, 82, 83, 83, 84, 84, 84]
def r2sG : List Nat := [21, 70, 23, 71, 48, 21, 49, 50, 23, 51, 21, 52, 23, 54, 86, 48, 96, 49, 97, 50, 98, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 96, 97, 70, 98, 71, 99, 70, 100, 71, 85, 101, 112, 85, 113, 86, 114, 87, 115, 85, 86, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [91428127858736, 91427342528608, 24357918564400]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fff8000ffc0000007ff0e03e07f807c0f1e01e7878738e19b996666036dfffff80000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x95655ffffaad0ffd002aaafff5eabea7f807d2f5e0be7878738e39b996666176dfffffd555400a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 21), (8, 72), (9, 73), (12, 28), (12, 76), (13, 29), (13, 77), (16, 48), (17, 21), (17, 49), (20, 21), (20, 28), (20, 52), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (32, 48), (32, 96), (33, 49), (33, 97), (36, 52), (36, 100), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (64, 72), (64, 96), (65, 73), (65, 97), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (84, 85), (84, 92), (84, 116)]
def r1sG : List Nat := [5, 8, 9, 12, 12, 13, 13, 16, 17, 17, 20, 20, 20, 24, 24, 24, 25, 25, 25, 32, 32, 33, 33, 36, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45, 64, 64, 65, 65, 68, 68, 69, 69, 69, 80, 80, 81, 81, 81, 84, 84, 84]
def r2sG : List Nat := [21, 72, 73, 28, 76, 29, 77, 48, 21, 49, 21, 28, 52, 28, 56, 88, 29, 57, 89, 48, 96, 49, 97, 52, 100, 53, 101, 56, 104, 57, 105, 60, 108, 61, 109, 72, 96, 73, 97, 76, 100, 77, 85, 101, 88, 112, 85, 89, 113, 85, 92, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [76060000006240, 92553409284124]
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
  | 0, 0 => 0x7fff80000ff0000007ff8000007f807e07ee0f8787801c791ce6666670365ffff800000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x92957fffa5280ff402aaafffa9492aff807e87ee4f8787813d793ce6666670765ffffd55548056
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
def pairsG : List (Nat × Nat) := [(6, 14), (6, 70), (8, 72), (10, 14), (10, 74), (12, 14), (12, 28), (12, 76), (16, 48), (18, 50), (20, 28), (20, 52), (22, 30), (22, 54), (22, 86), (24, 28), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (32, 48), (32, 96), (34, 50), (34, 98), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (64, 72), (64, 96), (66, 70), (66, 74), (66, 98), (68, 70), (68, 76), (68, 100), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 6, 8, 10, 10, 12, 12, 12, 16, 18, 20, 20, 22, 22, 22, 24, 24, 24, 26, 26, 26, 32, 32, 34, 34, 36, 36, 38, 38, 38, 40, 40, 42, 42, 42, 44, 44, 44, 64, 64, 66, 66, 66, 68, 68, 68, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [14, 70, 72, 14, 74, 14, 28, 76, 48, 50, 28, 52, 30, 54, 86, 28, 56, 88, 30, 58, 90, 48, 96, 50, 98, 52, 100, 46, 54, 102, 56, 104, 46, 58, 106, 46, 60, 108, 72, 96, 70, 74, 98, 70, 76, 100, 88, 112, 86, 90, 114, 86, 92, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [90271996317256, 48490886344732, 90323535933536, 48474414794766, 90340783042656, 46344078514190, 92454205147206, 72748530801736, 88064383127112, 90254879901766]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 50
  | 7 => 27
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb5b1867f
  | 5, 0 => 0xaca266bd80ffbf7333ba845d33b04a482e50e4e1
  | 6, 0 => 0xfdfd1678f99f1dd5f8bbee54e399ed5fe0379701d53f521ed12e564fcfc27c90cf097fc5cbfa0de6c7967f57becd9765b9965a73b8444e32b82a80b4affe837baee8a837adb1ba19ac59e2bfac4fa8aaac45e05aabe60cd3a83d884ca419e3219f37adce97485f9590a725958eac80a88870eb76870511b77220ee19592b7d4e58f9cd9d556cd20e4f1910f24b11270d47d0e34d46ba815145a37942427ffe9d3238b51c2f2285752c0bc92f2541c51f233de51b1f376cbd13df46810794ed700726689d062913b1
  | 7, 0 => 0xffa47019fb022fceef1d8f74d37497c9d208be0ace5d6c26c9dcc0d1c4b9451a9f0900428ed503767d931250743552236b3ea21163fab46e635d6ed160b05f565f4485974900c2cb45cf79b544996c482faee1db2cdfff6127880699183a16db17d70c30129a2baa112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaa000000000000000141414141414141414141414141414142222222222222222222222222222222255555555000000005555555500000000aaaaaaaaaaaaaaaaaaaa0000aaaa000154015401540154015401540154015402aaaaaaaaaaaaaaaa80028002800280040404040404040404040404040404040
  | 0, 1 => 0xaaaa0000aaaa000044444444444444444444444444444446aaaa8282aaaa8282aaa80002aaa800000000000000000005555555555555555a000a000a000a000a000a000a000a00155555555400140015555555540014002a802a802a802a80280028002800280055550000555500005555000055550000
  | 0, 2 => 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a1414141414141414141414141414141622220202222202022222020222220205050404050504040505040405050404000aa00aa00aa00aa00aa00aa00aa00ab110111011101110111011101110111000002aaa80002aaa80002aaa80002aaad5505550555055505550555055505550
  | 0, 3 => 0xaaaa8888aaaa8888aaaa0000aaaa000000000000000000000001555400015556aa22aa22aa22aa22aa22aa22aa22aa2440044004400440044004400440044002020202020202020202020202020202155555555540154015555555400000002aaaaaaaaaaaaaaaaa802a802a802a8055005500550055000000000000000000
  | 0, 4 => 0xaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a141014101410141014101410141014102aaaaa802aaaaa802aaa80002aaa800015151515151515151515151515151515aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a111111111111111110101010101010102222222222222222220022002200220055445544554455444444444444444444
  | 0, 5 => 0xaaaa8888aaaa8888aaaa8888aaaa888955555401555554015555540155555402aaaa8282aaaa8282aaaa8282aaaa82850505050505050505000500050005000aaaaaaaaaaaaaaaa888888888888888911111111111111100000000000000002828282828282828000000000000000054545454545454545454545454545454
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40c20405
  | 5, 0, 0 => 0x10308b007600a2020075004209007510808100761030860456
  | 6, 0, 0 => 0x420219b1d80688086147600421918561803040c218560042025d61d8010808654760042025051d8030420615360042021921d840c218b147700c102185458010840b147600c10f086158030420218e60043421851d803042021806
  | 6, 0, 1 => 0x42062451d8420218114770040860111d8012508614760042021a41d8010215644760042028c01d8010808688760042021971d8010808684760042023961d8010808058760042021a01d8011f086147600408615e1d801087467076
  | 6, 0, 2 => 0x40c61531d801080ac14760042021aba98010615344760040c218e1d8010308600760042028c5a5801080a800760040c21561d801080a714760042063931d801080a614760042060131d801081564c760042022c01d8010218e4476
  | 6, 0, 3 => 0xc10808559802880861476
  | 7, 0, 0 => 0x1084021851dc42021851d871032021851dc4b88086147710808614e1dc4202185007700c1080861584b4808614771080a81851dc42021851ea71080861531dc420218b14771087421851dc42028c614770040c21851d842021857077
  | 7, 0, 1 => 0x420218558770042061531d80102185447600420218e1d801080860076108086ac51dc010808558763042021851dc4219086147712f2021851dc42021851e97
  | 8, 0, 0 => 0x1080861476
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 34
  | 5 => 40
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
  | 0, 0 => 0xffff0000000003838383e007ce31c1c1ce671c86c0003fffe00000ffff00007ffc000003fc01f80fcffffe0000003800000038007003
  | 0, 1 => 0x7ffc038f8f8c6638de4ffe000007ffc000003fffffffff0000e0000003800003fffe000e00000e000000383fc000001fff00
  | 0, 2 => 0x1f1f1fe7ffcc7c7c7c7c1ff831c1c0000e071c80f8000038007c03ffff00ff81fc0c00007381c701b00ffffff8003ff8383ffe1ffcff
  | 0, 3 => 0xff1c00007ffc000003fffe000ff1c1cffe67fcbfc00007001c0018e0e0e0180033800003fffe00000ffffff007e03f00000000000000
  | 0, 4 => 0xe0e0e0f801f38c00038380070e3ff0000007ffc03fffffc7ff8ffcffffe0f801f38c70700380070031c1c1c0070006070707399c721b
  | 0, 5 => 0xff1c1ce67ffc6ffc03fc01ffffcffe0e0f87fff8f83838000000e0ffff1ce671c86c7070000000000e0e00000000003f3f3f3f9c7efb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff929549025b939393e04fceb3c3c3ce671c8ee4a4bfffe92b00ffffdbdfffff592527fc81f94fdfffff6b55b53fc909093804702b
  | 0, 1 => 0x494ab6fd030f0f0c6638dc4ffe4c9daffff080001b5aadbf694040e4201253a74b4bfffedbfe94949f6205a53f7fc01252bfff40
  | 0, 2 => 0x3f3f3fe7fdccfc6c6c6c1fb03143c242ce271c8af909193a04fc6bb6b600df81ac08b0b0f381c703b00ffb6b50002ffb7b7ffe1ffcff
  | 0, 3 => 0xff3c59cefffd4800009080000297d7dffe67fdbfc2020f081c1039c0c0c0180233036f6fffffb2b94ffffffb57f53fd2526480120094
  | 0, 4 => 0xededf6f85bf3fd919393804f4ebff49db4affff536f6f6c7fb8fd4fffff6fd5bf3fcf0f0d3914703b3c3c3ca47140edf5f6fb99e72bf
  | 0, 5 => 0xff3c7deefffdeffd27fdabffffdffe4edfaffffaf939392c04d4ebffffbef779cafcf0f0421104012e4e4809001020bf3f3f3f9cfefb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 48 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 48 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 48 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 48 then wireAt i else 0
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
  | 6 => 19
  | 7 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdfbef0dac2ee07b0b6e4eb5aabe7c3927829dace75812c71721a0e6b5de9309559c88df755c3a7e75204903b365b989034efbed12cc3c19824ddc6892297850f20b6c2f51d8a736a14e06d24
  | 7, 0 => 0xdd5a9d66ce630649caad8994be7047f6afb03a38a95904f9a6db65159eb586be9ea5623e9629d1cc91edaff88a8e202877c76deb407e18383b20f4e134e3af232ebb9d3514e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x100001d11001210000001d1100000010a10000001401010e10002100401000610000000d1100000014010000000
  | 7, 0 => 0x100000000010000000000000010000100000000000000000000000000000100000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 7 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 50 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 50 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 27 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 27 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(5, 21), (6, 14), (6, 70), (7, 15), (7, 23), (7, 71), (8, 72), (9, 73), (10, 14), (10, 74), (11, 15), (11, 75), (12, 14), (12, 28), (12, 76), (13, 15), (13, 29), (13, 77), (16, 48), (17, 21), (17, 49), (18, 50), (19, 23), (19, 51), (20, 21), (20, 28), (20, 52), (22, 23), (22, 30), (22, 54), (22, 86), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (64, 72), (64, 96), (65, 73), (65, 97), (66, 70), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 70), (68, 76), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [5, 6, 6, 7, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 12, 13, 13, 13, 16, 17, 17, 18, 19, 19, 20, 20, 20, 22, 22, 22, 22, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 69, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 84]
def r2sG : List Nat := [21, 14, 70, 15, 23, 71, 72, 73, 14, 74, 15, 75, 14, 28, 76, 15, 29, 77, 48, 21, 49, 50, 23, 51, 21, 28, 52, 23, 30, 54, 86, 28, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 48, 96, 49, 97, 50, 98, 51, 99, 52, 100, 53, 101, 46, 54, 102, 47, 55, 103, 56, 104, 57, 105, 46, 58, 106, 47, 59, 107, 46, 60, 108, 47, 61, 109, 72, 96, 73, 97, 70, 74, 98, 71, 75, 99, 70, 76, 100, 71, 77, 85, 101, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115, 85, 86, 92, 116]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [91444606414944, 76034561951814, 92476334753820, 92549119284528, 42997640016149, 49646940855310, 24546192017478, 76060234747464, 49646689208334, 90271996317256, 92553409284124, 91427342528608, 41877095126320, 24546192476230, 24383184580636, 21059387875376, 45188515108144, 7813269958677, 73715181051976]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 40
  | 7 => 492
  | 8 => 461
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x2bd0eb9b
  | 6, 0 => 0xf9e6706cf2713393efaf7a15e704dad0e0d0e7cadcab9879d8cc6918d86d634ad207ab2cd12d4ba0b96108cfb2a7c5bdb1c02771adf4fb33941d481a93f671c68cf978fa7d782c7c789afcba76434fab6f54b3406d54266464f4dabc591270ca4f26c27142d65e14396127573701c371361139cf32e02d953185c4932706883e204b9eb51c1ea4de182ff273136d873e0937657f0774680c03eb20ac01afa983
  | 7, 0 => 0x28e73446289969d0282aaa3b278bc274274327e326d21f0125165e1b2457c97323f4142323daaaca2372d72e236c03ce2304fb0d22fa8dcb229214d422776461226f8be621e340002014f6c61f3f09f71cbc460c1ab409c319d25a4c19a37236194a850619011df918f67458187aa23a16266467158ea45c157ca56d14b6dbab143cdd4213870ab21247350612373fbc118e29a21090d4930e150fb00e02eb100dcbec5d0dbf61cd0c110c300a35e04f09e815d9089a90f10891d3ec07682a9a06ea8bbd06e6a5af06702c4b05b0d54a05a0570104c274a204b3b9c50453a71603b4ae7b03747a5c02d6b59702b5072001db182600e3454100c98b4100957acb
  | 7, 1 => 0x46168c2a45c6b7f844c5664a443990f3436df6ca42e4dc3642d04324428bfec1424d1e51422a4e424128b85840ef33fa406732c93f8ec7693f0028873e4b1ee13e453cd83dfd546b3df1af803d45f12b3d306db33d2edc593d1524cf3c1464d73ad32eb03a6769953a12801f3a0ea20039319ee838dddf433846089137754f5e36b1bf2b3601a23235182b3f34b1ebf23315346132ef4f81328d461d328181fc32385ea9318250eb30ea050630e893b330c187483096061d3084f21b307d7e7c304603d92fa77c282f8b44352f3605002ee83a8a2ea2529b2e5488252e31ebd12de1a7bd2d46e0c92cc663a72cbf2b5e2bebff812b2ee6b12a23f4e029c92c4f
  | 7, 2 => 0x6782860064e4a61b6181971b5fb94ce95f57bf115f4173ee5e5e39bd5e4d2a625dde03f45d6411ef5d4a518f5bf5f1cd5be1c1aa5bc1c96e5b3fd6e45a87a3155a53194658fc3f3e58712b4357efe95c57973c49578f333a5760a78356d087e556ab2ee356996fef563011c7556ef3b35517ad0b54e2d8f754c5c3a154bedd225431929653da855c53b74a9a539de95c522f72ed51bceae650bcc399505c8c79500498bf4f9b58fd4f475a144f27baa24e50438c4d8ff10f4cafc42b4c87408b4c3be6884bf834c04b1ddb444b0072974af6c6034a9105ab4a77870c4a256f2949f3b1cf48471d164841fa0347f283fa472c79c246dbfe3246401453462596d5
  | 7, 3 => 0x87ef607b87c77d85875bae1686a4b7d68639a29f8608a67785416ee384b54a5f845e76be83fff4048395fa12828287ca8269d18282483f678215a0808159c9f07f1aac2e7ea358697e0913087e014e3d7d2cd0197cff4c067cf842807c5a822b7bf4613e7b4e07a07b3cfa317b22aca079f31e1879decae479a7c3217907e91677befed677210dc97713c9a176f5b2c976abe47e765476527332ee947318b35072e6cfca72b157127203e08171614406713c407e710571fe70bbaed6708c04e0706e7105705255ab703e3a6a6e93a4626e36c65d6d1c5fc06cf638bd6cf31dd56c5f0b096b828e3b6b12ba756b00908169f72db068ba7f1367f50e07679e9220
  | 7, 4 => 0xad3a037dacc4bd5cac9d4b7eac523555ac2d1129ab739c09aa3945d7aa1d5a1ca9be5ca7a978411ba8c8c70fa6971700a5ecd2b1a5df2d46a5577d20a5037e37a488fc3ea454e127a3f43a8ba3e62296a231eccca1b458e3a1237ddaa0c6f477a010f3e09f56dc099f3403d49f1e984e9ee33ce79ecddde99e5a14da9e176ecb9e0341399dede79d9d577f529c9822559b7673659b680f909b0709fd9a383f6a9a2a8d2f999572f6984822e497047a5c96e4dc7b969ecea094a40e8993da54a192cbdb9a9162ab099113a2ba90e847ba8fd9e90b8f4736618deb1aab8cd964bb8c0c10e38ab5742a8ab1aaa8898c180c8914ae4d88d88a2d884a06e7883da61f
  | 7, 5 => 0xce849c83ce2061b1cddc2cc9cd88a925cd679067ccb4b489cc9c318dcbedf5bbcb761153cb214f4fcad384d9ca8794b4ca413250ca100e84c9f7080bc9602c56c9505111c945605bc8e03e5ec5d24de4c56630fac5186684c4566dbdc43be9b6c403ad38c33a5035c1ef4465c047c27ebf83f7c1bcb4949dbc56d4cfbc315068bbd88bbfbb08f23eb9279b05b846c6edb83e8df4b7a1f54db73dbb3eb736e016b6a0808bb5d52153b5663557b55bb435b54488cab51290e2b50de9bfb50cda0bb3e83fc9b3dd09e5b374fb76b35d4953b309e63fb30675b2b2ab907ab2966412b2050e1db1ea7882b12eba5eb01a02feafa095e0af52cb6aadf88a58ad4b575d
  | 7, 6 => 0xe984d8d0e8a85c02e8773174e85339ade83af8b5e7911db5e6422b07e6249c66e5d3c32de5ca3d2be5abbc3ae580e850e40dfedee403b329e4002b32e3fe676ce3f14ce3e3e5fccbe3ba8fd6e329c42fe2d72b5fe29b2344e13cfe9ddfd6b952de4894d4dda7b50cdd6ea5dadd17d239dc9f5b07dbef145fdb8dc863dafe5c63da89dfb6da1b9afdd9ec8cf9d9c529f5d9521e35d8fdc39bd8c55910d8c02ba6d8726130d79fc674d654ba97d633f60ad600bbaed5b7f70fd4872c3ad486754ad40d082cd3c5372bd3bf3db6d2b1965ad227c0c0d2218c4dd1d3c1d7d1a91410d0f91e54d0a2f2ecd02833bad008803ecfe00e55cf1008b0cf007eb0ceb75b5d
  | 7, 7 => 0xff797c13ff3a2508ff0e5f39fe880d49fe172c6afe0093cffca4eae2fc6db308faa06856fa4c12d7f9c94e43f905cab7f8e93144f8e4b3acf8b68fc1f7c9170cf66e5f27f5c805f0f5c285e8f53d71f8f4e6690cf4694b06f4216b0bf40e2feef3e65ab9f30616abf2f19ae5f264f621f1e4bf45f19ff405f05a6807efeb3a30ef80ee1ceeefc172edb1d2a7ed8889f2ecdf4bdaec8f77e9ec2c76f0ec1a55b1ec0c0acfebc656c8ead28c38e9d2a346
  | 8, 0 => 0x28e43b1e28e371b928d33cda27b71d74278bc274263c19f42617efd525eb3ab625050bbd24b7414724582c84237cdf7522a83ace22643afd20d44a15209f67771e4a28f41dedaf2f1d29cf891cf51ab41ca7503e1c92f1f71c726da01c4397801bcad3701b5837d81b23c1681a69146e1a0a904719056fde17beeb9215ecdf7b1526407d14e4c63814d8760713e03d4013741cbf1297dbf81203cd3d12034bf411a74fbc10cf47f710bf0189100673930ea43b7c0e6e27760dac57240c5d09e50bfe0a830a1fa6d609de22d107db97c807a8ecb8072f7f9a06e1b52405dedabf04da41170449746d030285c302c61e3b011ae94c009aa86a0067243900274461
  | 8, 1 => 0x4c976bcf4bb054c54b9d19a84b1a6c944a80849f4a3e1242488128734729fcca4719203d467d24f3462e36a1455186bb454ab35b44a1f91244542e9c43ce3f714210a9cf416b83fa4129e34b411db98440fbaa5140bb7374404bf1993fa2db913f6bf1183ea9d6383e95daab3e70b6583d5b38783b20111c3a5d6d8d38bf936638b59803379bce513758d8c136703f8936650291360b263135d77e8e35d682b234fd8f9434a6bbf3348ca9593415ef493380ffa7326090e231aa84b7316461b03158e5f730ef0df92eeb9d9e2ecb0af82e8161812e5ad0f42e33970b2dc2dfc42d9c2f0a2d85324f2d3767d92d137bb42c07c3d52b1fd4852af013f42946da27
  | 8, 2 => 0x701382ee6def14606ddf9bf86ddf391b6ccba2d86c6fb5386aad1ab569f4777369a020e9698745fb686b79bd66a00faf65c297b665a3f96a6589e6d0655ad617650d0185640b0b21639ff5ea6256236e623d59bb61c4ca0961ba2ea661aab76f6176ff93615cecf960de9ed75fe8db155fdbcaf95ed814615e76f40d5e46c38d5e2929975e10b92b5df314645d2960755d220a4f5cf92bd15c2d31435c09abb45bbbe13e5b104e755abc8ed05a659f515a3189ca59e3bf5458afec9556f6dacc56d70d6f5627727b555817c95464510053ad0ab152f4ce4052c743405288adbf528778155193eedc5169f3c25148bef54fd860234f47666b4ef8d9b44d2c7899
  | 8, 3 => 0x8a59084f8a2c30a9890870db88d988be887fc3178836d176873abcfc869920c38679d8ee863e8dca862c0e7885096e7584a4eb0984554d618379858d82bdd06b82912c538269d18281825f1681544ac5814eb24380f8674380761e008028538a7f1aac2e7eb1fcf27e66cd0b7e64327c7e439ce07e29b6107e29734e7dbe67387c6652a27c5b23ec7be224367bc5fc4b7b6994847b560a617b4f81ea7b34b1e67adff66a7a8977857a4a86af79fe75a079fcbc39796de2c7789c2ad6781bbe8877a9b5ef771805597610422375ae762f757c98e975799391744b2fc673d6544573c806ee739aba4d7349f80672f0848b723112c271e3484c709007b370253891
  | 8, 4 => 0xa8f285a3a8836763a787170ba6b6a45ca69ea38aa5979a20a477a994a4219285a3a5a005a2dc573ea22ad984a1893cd7a1227608a0d911b6a0cdf1f5a01ea3699fdffdca9f9d36f59f665d639ed6f20d9e6b37349ddc40279d99e6009d5b548d9d4346a79cf57c319c702a6a9c5450049a24df759a1ae87b99f3538199e605dd988a940b9856c76d980b9786971b78fa96bfd52d95dafd759570bdbb94a40e8993ef512a936e5d7d92e0a5cc92b76c1d9292db56925f47ca92251e76913ca0a890f3b9b090e558af90bb5efa906cc8fd9052b6639016997d8f0439188e8a72468e158a828d1ef3018cf9d90f8c2c63ac8bf9ac1f8bf8ef468bd5dd3d8ab1aaa8
  | 8, 5 => 0xd7202886d6324223d5a17579d553ab03d513ef94d3e96be5d303e22ad18f0176cfd519a2cf7e006acf2a06eace91bfbfccaea0ebcbeb459bcb9ed109cb510693cb4a5d35caea6e3dcaa8a944c992ca3bc954b4f9c89dcc01c88e04d1c7ca2bc0c50d2899c4fea445c4c3a943c4852277c3c94e1ec28f7a3bc188a4c0c01f313fbffa6377bdadf2e6bd29a123bceb6dddbc61b383bba1d803baf6b536ba7e2584ba6412eab94a71c2b8fca74cb8a6039ab7f3667ab7304f88b6e81122b6b87180b63c66bbb521d7e2b2eae545b2de2e72b12b8a76b02a5e0aaf1e1cf4ae5f719fae13f666adeac070ad59fbe6ad0ecbffac857047aba938e9aaab0016a9dcb0da
  | 8, 6 => 0xfbd7cab9fbb7c077fba678c4fb8c9ad2fa46cffdfa3b72c5f9eda84ff98187cef7e6fda7f7705476f65cc7a3f5fca222f5d284e5f50052a3f4d26aa8f43ab31cf2d80fa1f1551f9cefd70c9eefa22a00ef8f5aa1ef463ff4ee9ef714ee936416ee4e9137ed4cb68ceb9a0147eb6e52dfeb693e5be945017fe7f270b6e7a23e5ee7919837e6351d4ae5b3348ae5439b84e4ee52bee48b24f7e3db6be9e2699555e11b01c6dffc3c88dff6d8e6dfdbee33dfae7212df7e4a35df333469deea97d0ded08536dd836026dd2676c2dcdb46dbdcae7700db9cc1d4db22e5a3da3bba91da117184d980a4dad92f797bd8bf007fd8a058a1d76b586dd7575791d744e4e4
  | 8, 7 => 0xff1600c5fea82cddfe9888c1fe2600bafe1aa226fdcbb131fdae81a5fd6c77f0fcfd74c7fc566e63fc53be82fc481500fbfa4a8a
  | 9, 0 => 0xfbb07c3ff4ea3e47f1b3c92fe2409462dec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2b777c4cfb398956eb34acaf8ac905a35aa83b7faaa179779904481bd867a875885e9baae7be7163e6992b6f74d8b8bdc4328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f712859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ccccccccc0c0c0c0ccccccccc0c0c0c0ffffffff00000000ffffffff00000000ffff0000f0a00000ffff0000f0a00000ff00ff00ff00ff00ff00ff00ff00ff00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffffffffffff0000000000000000
  | 0, 1 => 0xfca8fca8fca8fca8fca8fca8fca8fca8ffffffffffffffffff00ff00ff00ff00ffc0ffc0ffc0ffc0c0c0c0c0c0c0c0c0ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffff0000ffaa0000ffff0000ffaa0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 2 => 0xfffffffffffffffff0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0cccccccccccccccccccccccccccccccc0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc000ff00ff00ff00ff00ff00ff00ff00ffffff0000f0f00000ffff0000f0f00000ffaaffaaffaaffaaffaaffaaffaaffaa
  | 0, 3 => 0xcc88cc88cc88cc88cc88cc88cc88cc88ffff0000fcfc0000ffff0000fcfc0000fffffffff000f000fffffffff000f000ffff0000faaa0000ffff0000faaa0000f0e0c0c0f0e0c0c0f0e0c0c0f0e0c0c0f00ff00ff00ff00ff00ff00ff00ff00ff0e0f0e0f0e0f0e0f0a0f0a0f0a0f0a0ffff0000ffff00000000ffff0000ffff
  | 0, 4 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa0000ffff0000ffff0000ffff0000fffff0f00f0ff0f00f0ff0f00f0ff0f00f0ffffffffff0a0f0a0fffffffff0a0f0a0cccc3333cccc3333cccc3333cccc3333f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0
  | 0, 5 => 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f33333333333333333333333333333333ffffffffff00ff00ffffffffff00ff00ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fff00ff00ff00ff0000ff00ff00ff00ff00000000ffffffff00000000ffffffffcccccccccccccccc3333333333333333
  | 0, 6 => 0xcccccccccccccccccc00cc00cc00cc00afaf0000afaf0000afaf0000afaf0000ff00ff00ff00ff000000000000000000ff00ff00ff00ff00f000f000f000f000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fff0000ffff0000ffff0000ffff0000ff
  | 0, 7 => 0xffffffff00000000ffffffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000aaaaffffaaaaffffaaaaffffaaaaffffffffffffeeeeeeeeffffffffaaaaaaaae0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0afafafafafafafafafafafafafafafafffffffffaaaaaaaaffffffffaaaaaaaa
  | 0, 8 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0faaafaaafaaafaaafaaafaaafaaafaaaffffffff0000ff00ffffffff0000ff00ffffccccffffccccffff0000ffff0000aaaaaaaaafafafafaaaaaaaaafafafaffffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000fcfc0000fcfc0000fcfc0000fcfc0000
  | 0, 9 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000aaaaffaaaaaaffaaaaaaffaaaaaaffaa00550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 0, 10 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0f000f0f0f000f0f0f000f0f0f000ffaa0000ffaa0000ffaa0000ffaa0000ffccffccffccffccccccccccccccccccfffffffffaaafaaafffffffffaaafaaafffffffff0f0f0f0fffffffff0f0f0f0ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00
  | 0, 11 => 0xffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000ffffff00ffffff00ffff0000ffff0000ccccccccccccccccc0c0c0c0c0c0c0c033333030333330303333303033333030ffffffffeeaaeeaaffffffffeeaaeeaaffffffffff00ff00ffffffff00000000afafaaaaafafaaaaafafaaaaafafaaaa
  | 0, 12 => 0x3333330033333300333333003333331155115511551155115511551155115500003333000033330000ffff0000ffffffafffafffafffafffafffafffafffafccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00fffff0fff0fff0fff0f0f0f0f0f0f0f0f033333333333333333030303030303030
  | 0, 13 => 0xffff0000ffff0f0fffff0000ffff0f0f00000000ffffffff00000000ffff0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c303030303030303030303030303030300303030303030303030303030303030300550055005500555555555555555555ffffffff00000000ffff000000000000
  | 0, 14 => 0xf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffffffffc0c0c0c0ffffffffc0c0c0c0f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0fcfcccccfcfcccccfcfcccccfcfccccccccccfcfcccccfcfcccccfcfcccccfcfffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000cccccccccccccccc0000000000000000
  | 0, 15 => 0xafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafffffffff0f0f0f0fffffffff0f0f0f0fe0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0ffffffffffffffffcccccccccccccccc00003333000033330000333300003333ffeeffeeffeeffeeffeeffeeffeeffeeffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 1, 0 => 0xccccccccccccccccccffccffccffccfff0f0f0f0f0f0f0f0f0f0f000f0f0f000ffffffaaffffffaaffffffaaffffffaaffeeffeeffeeffeeffaaffaaffaaffaa00000000000000003333333333333333000f000f000f000f0f0f0f0f0f0f0f0fcfcfcccccfcfcccccfcfcccccfcfccccffff0f0fffff0f0fffff0000ffff0000
  | 1, 1 => 0xffffffffffaaffaaffffffffaaaaaaaa0000ffff0000f0f00000ffff0000f0f0ffffffffffccffccffffffffffccffcc00000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff11111111111111115555555555555555aaaaaaaaaaaaaaaaaaaaffffaaaaffffffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 1, 2 => 0xf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ff0fff0fff0fff0f0f0f0f0f0f0f0f0faaafaaafaaafaaafaaafaaafaaafaaafcfcccfcccfcccfcccfcccfcccfcccfcc00330033003300333333333333333333ffccccccffccccccffccccccffcccccc33333333333333333300330033003300
  | 1, 3 => 0x5500550000000000550055aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0cccccccccccccccccc88cc88cc88cc8800330033003300330033003300330033ffffffffafafafafffffffffafafafafaaaaffffaaaaffffaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 1, 4 => 0xff000000ff000000ff000000ffffaaffaaffaaffaaf0a0f0a0f0a0f0a0fafafafafaaafaaafafafafafaaafaaaffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0cccccccccfcfcfcfcccccccccfcfcfcfffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000aaaafafaaaaafafaaaaafafaaaaafafa
  | 1, 5 => 0xfffffffffcfcfcfcfffffffffcfcfcfcaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000ff00ff00000000ffffffffffeeccccffeeccccffeeccccffeeccccaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeffffffffffffffffffaaffaaffaaffaaffaaffaaffaaffaa0000000000000000afaaafaaafaaafaaafaaafaaafaaafaa
  | 1, 6 => 0xffffffffccccccccffffffffccccccccf0f0f0f0f000f000f0f0f0f0f000f00005550555055505550555055505550555000f000f000f000f000f000f000f000fffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0000000ff000000ff0000ffff0000fffffff0ff00fff0ff00fff0ff00fff0ff00cccccccccccccccccfcfcfcfcfcfcfcf
  | 1, 7 => 0x5000500050005000500050005000500f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f00000000000000000f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcfccccccccccccccccf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ff00ff00ff00ff00ff0fff0fff0fff0f
  | 1, 8 => 0xccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0ffaaffaaffaaffaaffaa0000ffaa0000ffaacc88ffaacc88ffaacc88ffaacc8800000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaffffffffffff0fff0fffffffffff0fff0f0f0f0f0f0f0f0f0f0f00000f0f00000abababababababababababababababab
  | 1, 9 => 0xbbaabbaabbaabbaabbaabbaabbaabbaa33333333303030303333333330303030000000000fff0fff000000000fff0fffffffffff00550055ffffffff00550055000000000f0f0f0f000000000f0f0f0fcccfcccfcccfcccfcccfcccfcccfcccf33303330333033303330333033303330fffafffafffafffafffafffafffafffa
  | 1, 10 => 0xfcccfcccfcccfcccfcccfcccfcccfcccf0f0f0f0f0f0f0f0f000f000f000f000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f300ff00ff00ff00ff00f000f000f000f0f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0aaaabbbbaaaabbbbaaaabbbbaaaabbbbffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000
  | 1, 11 => 0xfffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffff0000ffffffffffff0000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffffffffffffffffff00000000ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fffcfffcfffcfffcfffcfffcfffcfffc
  | 1, 12 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00000000000000000f0f0f0f0f0f0f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f00000000000000000ffff0000ffff0000ffffffffccccccccffffffff0000000000000000333333330000000033333333ffffccccffffcccccccccccccccccccc
  | 1, 13 => 0xffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0fff0f0f0fff0f0f0fff0f0f0fff0f0f0000000000000000000000000ffffffff33330000333300003333000033330000fff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 1, 14 => 0xccccccccccccccccffffffffffffffffcccc0000cccc0000fffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffffffff000000ff000000fffffffffffffffffffffffff0f0f0f0
  | 1, 15 => 0xffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffccccffffcccc00f000f000f000f000f000f000f000f0ffccffccffccffccff00ff00ff00ff000000cccc0000cccc0000cccc0000ccccfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
  | 2, 0 => 0xffccff00ffccff00ffccff00ffccff00fcfcfcfcfcfcfcfccccccccccccccccc0000ffff0000ffff0000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff0000ff00ff00ff00ff00000000000000000000000000ff00ff0000000000ff00ff0000000000000000ff00ff00ff00ff00
  | 2, 1 => 0xfffffffffffffffffff0fff0fff0fff033333333333333330000000000000000ffffffffffffffffffffffffffff0000ffffcc00ffffcc00ffffcc00ffffcc0000ff000000ff000000ff000000ff0000fffffffffffffffffffff0f0fffff0f0ffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0
  | 2, 2 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff0033003300330033003300330033003300fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffffffffffffffff000f000f000f00000cc00cc00cc00cc00cc00cc00cc00cc
  | 2, 3 => 0xffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40180802005
  | 6, 0, 0 => 0xb8100e020300580807010642a0060201c0c01090018080205054101860b8102202008218080701058020060202c04150a001808070101826006020440208090018081108008020060201c040f0080180807070281a0860201c0406060018080b01028020060201c14090400180807010180a006
  | 6, 0, 1 => 0x201c5802008018080701054102b60201c1415040a980e0203004520060201c040a040a1808070109c100060201c042612801808020300448006020084615040018440403808020060200814210400180807010803e0060207804010400183a1c010282a0060201c20020d801808070d05410006
  | 6, 0, 2 => 0x201c04061780182e0405808141560201c040118801808300505410006020440408178018080b05054240060202c040a1700185a110100410006
  | 7, 0, 0 => 0x100e022000410007000fc0e020505410007000100e3e1e8205c0070005c0807010282a3c7000ec0807010282a007000100e330a82024327000100e02050547400700010040a0a8e448007000e00807010286e007000100e020a8d828007000100e0e0a820283570001c140104048520070001c14340a82052007000100e02198205c327000100e021300410007000100e10010cc2a327
  | 7, 0, 1 => 0x100e02050b8940070001004460505448007001240807010285c0070001004480082048007000100e0205054620070001084022091c10007000102a080a04848007000e00807010288e007000100e02230542800700114040a0a820480070001088020a8202800700010040817050480070001020020a85048007000100e020505486007000101c0a0a820483570001084022080410007
  | 7, 0, 2 => 0x100e022a020280070014c3a07010282a0070005c08071f0f42a0870014808070800802007000100e512802028007000100e020500478007000100e02278e428007000100e02278209c007000740e02050205c007000109a4c0a82028007000e00807010285e0070005c0e020500410297001240807050542400700010040a0a92c48007000100e3e010182a007000100e02208205e007
  | 7, 0, 3 => 0x1c040817050520070001c20020a8505200700010040a2a02048007000100e0227820280070001c1c0a0a82052357001680807010282a007001640e020500410007000100e020a96028007000100e022b854100070005c08020a82028247000100e022b0041000700148080700820240070001c040a0a8e452007000100e5501054280070014808071a0541000700010a20a2802048007
  | 7, 0, 4 => 0xe00807011842a007000100e0205020c0007000100e02198041032700010be02050205c5e700010be10010282a5e7000081408170905200700040040a0a89052007000b40807050dc100070005c0807010282a4a700010040a27820480070001c2a080a0485200700010ba0205004100070005c92040380814157000100e022e02028007000100e0205020b6007000e00807050b824007
  | 7, 0, 5 => 0x100e0205054cc00700010040a0a820ca007000100e3e1e80410007000100e0a1b8202400700010be0a0a820245e70005c3a07010282a087000100e64010282a007000282a0809090520070001c044605054520070005c0863038081408700010040a2e020480070001c04480082052007000100e0a0a820c43570001004260a82048007000100e10010286e00700110040a0a82052007
  | 7, 0, 6 => 0x10be55010282a007000102210010282a0070001cd00a0a820240070005c080701028da15700010040a0a89448007000100e020a820d8007000100e02041ac28007000100e0200820d4007000100e10010288e007000100e0205054d20070001cd002050205c007000100e02078282a0070005ca40403808020870001004010405048007000100e0205020ce007000100e020a89428007
  | 7, 0, 7 => 0xe008070102826007000100e10010285e007000100e020a8f028007000100e0213020007070005c7004038282a127000100e02050049400700010040a041ac480070005c0e020a8202829700010de02050541000700010220a0a820240070001ca20a280205200700124080701028020070001c040a0a820dc0070005c700403808142e7000100e0a2382024007000102202050205c007
  | 7, 0, 8 => 0x10f00220804100070001c040a2782052007000100e10011dc2a007001d87007010282a007000100e0205054ea007000100e023a004100070005c0807010286e087000e008070113c28007000100e0a040bc240070005c040a0a82048297000100e510109810007000740e020500410007000100e02051cc100070001c040a2a0205200700010e402131c41000700010be021305410007
  | 7, 0, 9 => 0x100e410082024007000100e0a1a170100070005c0e68010282a087001f408070100410007000100e151c85024007000100e0a0282024007000100e02051f02a007000e0080701028f6707000100e1001104020070001c040a2e020520070001c04260a82052007001640e020a82028007000100e021c8b828007000100e10010280a00700010040a38820f4007000100e79010283e007
  | 7, 0, 10 => 0x100e020a82104007000100e024082028007000e0080705004240070005c0811010282a087000e00807050d02a0070001c04010405052007000100e02050185c00700010ba020a820280070001100020a82028007000100e10050b824007000100e020a9fc28007000100e0205054fc007000100e10010281800700164040a0a820480070005c0807010288e087000100e02050582a007
  | 7, 0, 11 => 0x5c0807010280a087000107c3d0a820480070001c040a041ac520070005c080701028102f70001004330a82048327000110a55010282a007000109a55010282a007000100e84010282a00700010be0205004105e7000100e02308205c0070000814010409052007000b4080b010282a0070001c040a0a89452007000100e020502106707000100e0a03054240070014808110100410007
  | 7, 0, 12 => 0x100e02050551400700148080701170100070005c0807080282a127000100e0205055120070005c70040380814017000100e020305400327000100e020a8509400700010220205004100070005c080708008142e7000100e02052205c007000100e020521c1000700124080701054280070005c080701104020870001cd00205004100070005c08070105472147000100e024305410007
  | 7, 0, 13 => 0x74040a0a8204800700010e41001028e2007000100e0a0982024007000100e100113c28007000100e022780410007000100e3e1e84c1000700234080705140100070001004410a82118007000100e10010282600700010040a0a92848007000740e020a82028007000100e020513c72007000100e0205055160070005c0807010280c15700124080205054480070005c0807050205c127
  | 7, 0, 14 => 0x100e020513c10007000e00807010b8280070001c04330a820523270014808020082048007000100e1001028f6707000e00807070282a357000100e02008e428007000100e0236854280070005c0807488081408700010e40a388202400700174040a0a82052007000100e4f0405024007000100e0205021200070023c0807010282a007169d80e02050041000800010040a0a8211c007
  | 7, 0, 15 => 0x10be020a820285e7000100e024982028007000082a080a09052007000e008070112002007000e00844010282a007000100e020501802007000100e100500424007000100e0a1a0205c007000e00802050b848007000100e0205021240070001c7c3d0a82052007000e008070a85024007000100e021305410007000100e331a0541032700010040a3685448007000100e0a3d82024707
  | 7, 1, 0 => 0x1cd0020a820280070001c040a0a928520070005c087201028e20870005c08070113c10147000101610010282a00700010040a1b82048007000100e024b054100070005c08070102826087000100e023080410007000100e020a8212a007000100e020082028007000100e021b8202800700000080b010282a0060001022020501410007000100e020505528007000e0080a0a84848007
  | 7, 1, 1 => 0x5c7004010282a247000100e0a28021360070026808070105428007000e0080701028a800700010040a0aa6448007000100e98010285c0070005c0807080081401700010040a1e0b848007000100e02050051000700010040a23820480070005c7004038082a1470001022020a82028007000e0080728828a0007000100e020525c10007000100e0205020d6007000100e022382028007
  | 7, 1, 2 => 0x10040a040bc480070001144020a8214200700010040a0aa8048007000100e02050553e007000b4a4071e85410007000e00807010289e007000100e020aa78280070001c040a368545200700010040a0aa7448007000880807010282a0070005c0807050041012700124080b010282a007000100e100102938007000100e02040bc280070005c0807050d02a0870001014151e04848007
  | 7, 1, 3 => 0x100e020aaa0280070001004151c8504800700010980a0a8214e00700010040a0282048007000100e02052982a007000100e10010b828007000100e02528282a007000100e0e050205c357000100e0a0a8e424007000100e020082142007000100ea4010282a007000100e020282028007000100e020528c10007000100e02050e45c007000e0080701028b8007000e00807010982a007
  | 7, 1, 4 => 0x100e10010802a0070005c08020505478247000100e100112002007000100e0a1a00410007000108810010282a007000e0080205004480070001c040a0a8215a007000100eac080081400700010040a0aaac48007000100eaa010282aa97000102002050b848007000100e020305428007000100e081705024007000100e100a850240070001c040a1b82052007000e008070100428007
  | 7, 1, 5 => 0x1004610a82048007000100e91010202800700010040a0a821640070001c040a2382052007000100eb1080282a007000100e480082024007000e0080701028d600700010880a0a82024007000100e02052c01000700010040a0305448007002bc0807010041000700010140817048480070005c08075700814157000100e02230285c00700010200a0a848480070005c08074c00814157
  | 7, 1, 6 => 0xe0b207010282a0070005c08070a8202812700010040a008f048007001480e025b054100070005c0807010205c1470005c0807080082a14700010be022080410007000100e020aa2028007000100e02050556a0070001c040a040bc52007000100e3d0a82168007000109a4c050205c0070005c0807010282a3970023cb207010282a007000100eb301028100070014c0807010282a007
  | 7, 1, 7 => 0x100e10010289e007000100e55050542400700010f0022085410007000100eba0a821720070005c080701120020870000008110100410006000100eb80505410007000100e0209820280070001c04151c850520070005c0802050205c2470005c0810010282a247002dc08070109810007000100e55010285c007000100e98010280200700010040a0aa2048007001d870070102802007
  | 7, 1, 8 => 0x1c14081704852007000e00807010cc2a3270001c200a0a84852007000100e0a2782024007000100e1001028b8007000100e02130205c007000100e10010982a00700010040a0982048007000e0085d010282a007000100e025e0202800700010e4023882028007000100e0219970103270001c2002050b852007000100e025d854100070005c080a0a820242470005c08070111814157
  | 7, 1, 9 => 0x1c04610a82052007000100e1001004280070005c084d260282a087000100e020a8217a327000e008071f0f42a0070014808070111c10007000100e0e0500410357000108402208205c007000108410011042a007000100e0e050dc10357000100e0a2e02024007000100e023d82028707000100e260a8202400700010044f0405048007000100e0205004720070001c040a0305452007
  | 7, 1, 10 => 0x1480807010205e0070005c08072a80814157000100e0223028020070001014340a82048007000100e02050557e007000100e0a0a89424007000100e020a8217c0070001020020500448007000100e0104050240070005c080728828a0087000100e340a82028007000e008020a850480070001084410a8202400700010040a3d82048707000b4a4070100410007000100e640105428007
  | 7, 1, 11 => 0x5c0e10010282a2970001c040a0aa20520070005c0807010289e087000100e0230b1c10007000100e0a041ac24007000100ec6010282a007000100ec5010282a0070001022020a8041000700010040a0a821885e70000008070101802006000100e0205055860070030808071e85410007000100e1001028d60070001014010404848007000100e026080410007000100e020505580007
  | 7, 1, 12 => 0x100e02050553a007000100e0205328100070001c040a0982052007000100e0a0a8f02400700010e407010284a007000109a4c05004100070005c0e0a0a82024297000100e020502192007000100ec8010182a007000100e100101802007000747007010282a0070005c080701028b8087000100e02050f05c0070005c0807010982a087000100e0205034100070005c0e02050205c297
  | 7, 1, 13 => 0x100e550102802007000100e020533c5c007000100e02050219c0070001c040a0a8219a007001640e02050205c007000100e020505540007003300807010282a007001480807010182a007002680807010282a0070001c044f0405052007000100e9801054280070005c08070100410147000100e2c010282a007000100e0200821960070001004151e050480070005c0842011042a087
  | 7, 1, 14 => 0x100e026a85410007000100e020305402007000100e0a0a821a80070001c2002050045200700010ba02050205c0070005c080701028106b7000100e020534c10007000100e0205055a40070001c040a3d82052707000b4220205054100070005c08020500410247000100e020a821a2d07
  | 8, 0, 0 => 0x1c040a0a82052003840000e02050541012148020000403809ae0a0a820010000201c040a6b05410008000000807010280c15003800000403828102e09001c00000201c200a0a84800e000201c040a6085410008000007004038081401003800080701120140104002000000201c2002050b800e000201c040a0a820f40080001c040a0a9401029004000000403808820104001c0038021c80e0205054010000201c14150405024008
  | 8, 0, 1 => 0x2dc080701028102e0040000807010282a0865802000b70201c200205054010000bb6c0807010282a0880005c0807010282a71044000000403a44040a04001c0004038082a080a00065000023680e020505410008000100e026c8282a080040000807010282a0862002000043c01c040a008200100003944040a0a820520080005c080701028020800400008070800814060a802000000201c04610a82000e000201db0020505410008
  | 8, 0, 2 => 0xe00807010282a01004000fa04038082a080a00200004038081415042d0010000005c080701028102e7000002e0403840040a0ab80008071f0086615040020000403840040a0a8b801000290100e021e85410008000000807010282a8800380008075d008141504002000040380814dc0a820010002101c040a0a82052008000100e022085402080040016e04038282a080900200004010282a0812000650000b8100e020505410148
  | 8, 0, 3 => 0x100e0e050541012004001b60403808140104002000040380814e00a8200100000010e402051c4100070000008070113c101400380008df03808141504002000040380814156f020010005b810e4070102810008000100e0e01028102e004000080708038040a0a802000dd0201c04150405001000000100e020504c10007000100e02050982a080040005a0403838141504002000000b8100e0a0a82024e000201c1415040b824008
  | 8, 0, 4 => 0xe00807010cc1415004001c40403808141504002000001c0100e020a85000e000badc0807010282a088000100e02050205c002f40000807011202a080a0020000403840040a0a800bd000000100e02051ec10707000100e0219828b808004000087203808140817002000043901c200205054010001c010be07010282a008000100e91010282a080040000807010282a087080200004038081401040500100002108040a2085410008
  | 8, 0, 5 => 0x5c08070105410140040000807010282a084600200004038081415042f401000038081415040a4003280005c0807010282a081740002e040380814e50a822000000201c14010404800e000201c04e40505410008000000807050d02a08003800003802008141512001c00380201c7c02050540100002008900a0a820480080005c080771808141504400008070505410120017a000000201c20020500400e00021c80e0a0a82024008
  | 8, 0, 6 => 0x2340807010282a08004000a4040380814081700200004038081415043ac01000290100e10010282a008000100e0227854101400400184040380814150400200004038081408173a8010006e810be020505410008000100ee9010282a080040002e0403838040a0a822000040380814e80a820010000b810040a0a82048008000100e020539c2a08004000a4042101c0415040020000403808141573020010000201d9010010282a008
  | 8, 0, 7 => 0x10040a0a82048ee004000000403a60040a0a801c00000b8100e020500410e000201c2002050540200800000080205054782400380008077680814150400200004038282a0809090010000b810e407010282a088000100e020a820284e0040000844038081415040020000403bb0040a0a820010000201c040a2b05410008001480807050541012004000080701028102e120020000403840040a0a890010005b8100e020500410008
  | 8, 0, 8 => 0xe00807010282a5000400000040380814151c801c000403809e20a0a820010001c0100e020505400358000100e0e010280208004001b604038082a080a00200007011201415040a4010000201c04153882028008000100e0e010286e08004000700403808147b0a8020000403808660a0a820650001c0100e02050f42a008003c00807010282a08004000080705054020809002000ef0201c040a0a820010001c0109a07010282a008
  | 8, 0, 9 => 0x100e10010cc1415004000085f038282a080900200004038081415041a8010000201c040a00820005e80005c0e020505410290040000807010282a0841802000043901c040a0082001000000100e02040b828007000000807080082a140038002e520201c040a0a82200004010282a080a09001000000100e0e050541035700010be0701028102e004000085f03840040a0a802000db02008141504090010000201c7c0a1e85410008
  | 8, 0, 10 => 0x5c0807010282a01044000000403808900104001c000002110040a0a82000e000201c660a0a82024008000100e0226028102e004000000401028102e12001c00380201c040a0a800e10000201c7c02050205c008000000810010282a2400380008071f040040a0a802000f30201c040a0a82001000000100e150405024007000e00807010282a120040000807790081415040020000403808660a040b8010000b8100e020505410248
  | 8, 0, 11 => 0x1480807010280208004000ec0403808140104002000b70201c041504050010002c8100e020505410008000100e0205054109b0040000807011d0141504002000047a81c040a0a820010000201c20020505400a9800010040a0a82048f4004000080701054101400342000045101c041504050010000201c040a0a8214e008000e00807288081415004000000405054101212001c0004038f814150404801000000100e02230282a007
  | 8, 0, 12 => 0xb4084d038282a080040016e0403808147b040020000403828821504048010000005c08070105410147001f40807010282a08004000080701054102e0a002000000201ca20a2802000e000b810be07010282a088000100e020a82028a10040016e04010282a08120020000403808140104090010000201c040a0abd810008000100e0205104102e00400008070800814410a8020000002134980a0a82000e001c0108407010282a008
  | 8, 0, 13 => 0x1480811010282a080040016e0403808145004002000170201c044c0505411000168100e0a1e85410008000002e04010282a081238000807013e0141504002000170201c7c020505411000020081415040b848008000110a07080081415004000000403954040a0a801c00042681c040a040b801000000100e020515010007000109a070800814150040000e0205054101414802000170201c040a0abdc110000b8100e02198282a088
  | 8, 0, 14 => 0x100e0a3d85410120040000004038084c1504001c0004038081408170006b000168100e0a0a94010008000100e102a808141500400008020505410247d80200000038081408170a400e000001c20020505452007000000807010289e08003800080701028f608170020000403808143d040b8010000201c2002051ec2a008000100e027d0282a08004000084d038282a0809002000040380814f90a820010000201c1c020a82028008
  | 8, 0, 15 => 0xb4080705054101200400008073c840040a0a802000000210804410a82000e000217c0e0205004100080005c0807014001415044001fe040380814150400200004038082a080a000bd000023f80e020505410008000b4080701028102e0040000872038082a080a0020002d0201c200205054010000201c040a0a821fa008000100efc010282a08004000000705054101214801c00040700814150409001000000100e020517010007
  | 8, 1, 0 => 0x17c0e68010282a080040000807011301401040020001d0201c040a0a8200100000010040a0082048007000100e3e0102802080040000807010282a0880802000000201c040a0a89400e000201c200205054007080036c085f0380814150440000807010cc1401040020000403808140817048010001c0100e02050540032800010e402050541024004000a40403808140504002000170201c040a2085411000000100e020082028007
  | 8, 1, 1 => 0x100e020513c2a080040002e0403808147b0a822000170201c040a1e85411000818100e020505410008000100e5105054101200400008070800814150f80200049168100e020505401000000100e0205020d60070005c084d038081415044000080701028a815040020000403944040a040b8010000201c14150404800708000100e5108008141500400008780380814150400200004038282a080900205000021740e020505410008
  | 8, 1, 2 => 0x14808020505410240040000872038081408001c2000040380814b60a820010000201c040a0a8e428008000100e020505410ee00400008070102a0c1504002000170201c040a0a940110000201c0415040504800800010840701028102e004000084203840040a0a80200004010282a08120020b000000100e0205054780070014808070105410140040000017038081415040a5c000403c10040a0a82001000038081415040b852008
  | 8, 1, 3 => 0x109a07010280208004000700403808900a0a80200004038082a086885001000001640e0205054100070005c0807010282a080940000807010282b0904002000040380814de00820010000201c0415008202800800010e40728808140800400009080380814150400200007070081415040a401000021c8be0205054100080001084070505410120040000807010288201040020000403c1c040a0a820010000b8b40807010282a088
  | 8, 1, 4 => 0xb5b607010282a080040005a0403808140104002000042f81c041504050010000b8e00807010282a008000000807010cc2a081938000807010280208000d600000038081401040a400e0000010ba020505410007000100e0205054106b0040000807011841415040020000403808147b00820010000201c040a1e804100080005c08072880814150440000807010282a083100200072038081415040a4010000200814150082048008
  | 8, 1, 5 => 0x114407010282a08004000090c0380814150400200004038282a08090006500002008660a0a82048008000100e0a0a820250b0040000807010280208090020000403808981504050010000001004150405048007000100e3e010541014004000080701028102e000ca0000403840040a0a800650000217c040a0a82048008000121407010282a080040000807010cc2a080a00200017021080e020505411000000100e3e1e85410007
  | 8, 1, 6 => 0x100e10010282a4a0040000807011042a080a0020000403c3c040a0a82001000000740e02050541000700124080708008141500400008077680814010400200007010282a01040a4010000201c040a2782028008000100eaa080081415004000080701028102e0043a0010d0201c040a0a82001000000100e020505494007000100eba01054101400400000490201c040a0a801c000403944040a0082001000020f8040a0a82048008
  | 8, 1, 7 => 0x100e021e854101400400000380201c040a17001c000403808900a040b8010000201c2002240282a008000108407010288e08004000000403808146d0a801c00042681c041504050010000201c7c020504c1000800000a404038080208003801ba04038282a0809002000380201c040a0a8500102d0201c040a0a80410009000100e02053942a08004000084203808140104002000dd0201c040a040b8010006e8100e10010282a008
  | 8, 1, 8 => 0x1c7c0205054102900400008070102a2215040020000401028f615040900100002008143d0a82048008000100e020a94010140040000e02198282a081480200004038282a0809440010000201c04150405000358000007004038282a120038000807240282a080900200000038082a080a0a400e0002134040a0a82048008000100e0a0a82024fd0040000807011ec2a080a0020005f038081415040a401000578100e020505410008
  | 8, 1, 9 => 0x100e020a8202800384000085f0102882150400200004038082a080a048010000bb740807010282a088000b4080205054102400400008070105410145c802000170201c141504048010000200814152802048008000000807010286e080038002e040380814081700200004010282a08120006b0000201c660a1a054100080005c080708008141500400000042f808141504179c002d0201c041504050010000000814150409052007
  | 8, 1, 10 => 0x44c0807010282a080040000851010282a0812002000000b8e00807010282ae001c0100e02050545c008001d80807010282a080040002e0403808900a0a8220000403ac4040a0a820010000001022020505410007000109a5f010282a080040000802050541024001c20000403944041504050010000200814150404848008000000807010288e08003800a404038082a01040020000403808140104000650000201c05120505410008
  | 8, 1, 11 => 0x1c040a3d85410290040000842010282a0812002000048b81c040a0a8200100003808143d0a82052008003740807010280208004001b60403808140817002000db0201c200205054010000201c200205054e2008000e008070700814150040009a07010282a0814802000000201c040a040bc00e00021080e020a82028008000122c07010282a08004000080701028102e8a8020000403944040a3d820010008a0100e020505410008
  | 8, 1, 12 => 0x201c040a0a821a20080001c040a0a82052001ac0000004038082a390a001c00000201c040a0282000e006d8100e0a0a82024008000100e02050205c6b004000080705054e208090020002d2901c040a0a820010008c0100e02050541000800010e407010982a08004000a404038086615040020000403808140817050010000201c20020505428008
  | 9, 0, 0 => 0x201c040a0a820007080201c040a0a82024008168100e0205054100080201c040a0a940100080201c040a0a820003580001c040a0a820520070201c040a3d854100080201c040a1e85410008021340e0205054100080201c040a20854100080201c044c050541000800010040a0a820480070201c7c0205054100080201c04330505410008000100e020a820280070217c0e020505410008
  | 9, 0, 1 => 0x5c0807010282a0870201c040a0a8205c0085b8100e020505410008000100e0a0a82024007000100e02050205c007000100e10010282a0070201c040a0a820280086d8100e0205054100080201c040a0a9c4100080b8100e020505410008000e00807010282a0070201c044805054100086e8100e0205054100080201c040a0a82000328021080e0205054100080201ca2020505410008
  | 9, 0, 2 => 0x201c040a0a804100080201c040a0a82048008290100e020505410008000100e0205004100070201c040a0a820005e8021c80e0205054100080201c1c020505410008
  | 10, 0, 0 => 0x100e020505410007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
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
  | 0, 0 => 0xfffe0000000000003fffffe00000000f0007e0071800000000fc0e4000000000fc3f0f0000f000007c00000001ffffffff80000000000000000000000000000000000000000000007fff80001ffe000fff00000000000003f000000f000007dfffffffe0000000000000000000
  | 0, 1 => 0xe01e380fff0e3303f00061ff9cffffffffffff80001ffe000fff00000000000003f000000f000007c1c00070007e1f8607e078c00f3e0e380000000000003ffc06c00007800fe007e007fe00001fc0fc0ffc0fff03c0fc00f0ffc00e381e021c73c719c719c66671c00db8cb9
  | 0, 2 => 0xfffffffffffffffffff8000f0007e007fe00000000fc0e43f000fc00fc3f0f0fc0f1c01e7c1ffc07fe07fe007ffff80fc0fc00000000003f0fc003f03c00079f7fffffff80007fffe001fff000ffc000000000000000000fe0000001c73c719ffffc6667ff80dbfff9
  | 0, 3 => 0xe00038003f0e0303f00060079c7fe00000000000001f81ff80000000000003ffffffff0000007e0001c7000000000000071c00d80000000000000000fc000003c00001f07ff01fffe00001fe00003ffc00000078003f0038c000000007e073fffc0001ffffffff8000003ffff
  | 0, 4 => 0x3e000f000ffc03c0ffc0e007f7800000000007e000001fc0000f83fe78ff38e338ccce3801b719720003ffffffffffff8000003fffff00003ff03ff003fc003f8007e00000f0007fffffffe000000fc0e43f07f03ff03c0f0ffc0f1c7e1820003c001f801fe000007803f03f
  | 0, 5 => 0xffffffffffff03fffffc3ffffe0f81ffe07fe0781e1e07e1c7fc30400000003fffffffffff0007ff800003c001ffffc6660000003f039f001fc0003ff003ffffc07e07e00000000000007fffe001fff000fffffffffc00000000ffffffffffe1f8007e1f81e078781f871ff0c1
  | 0, 6 => 0xfc003f003f000003f00000078007ff0000000000001ffe03f0000000000000000000000000000000000000001f80000000000003f000fffffffffc00ffc00003f81f81ff800fe0000000000000000000003fff87ffc0ffc73ffffffff81f8c0003fffe0001fffffff8000003f
  | 0, 7 => 0xffffffffc000001fffff800fe007fffffe01ffffc0ffffc00000003f00000000000007e0001c73fffffffffffff1c00dbffff0ff9e3fcfffffffff8e006dc65c8000f000700071800000000e00e43fff8fff8fff8cfffff01ff1ff21c73c719fffffffff1c00db8cb9
  | 0, 8 => 0xfc000000000fc003f03c70001f071cf1c67fc671999c70036ff2e400000003ffffffff0000007ff81fffc07e0000000007fffffc00000fffe3ffe38ce3333ffc07fc7fcfffffe007e007fe01fffffffc0ffc000000000000000000fe000001ff800000000000007e07fe00000
  | 0, 9 => 0xffe03ff03fffc3fffffc7e07ff07e001f801f8001e1f8003803c03fff80003fffc0000fffffffff8000000000000000007ff800000000e39e38cffffe33338e006dfffcf8e30e3980000e666001fc90001838e78e33fffffffffff01b7fff3ff83ffe1ffe1fff87e07fe3ff3f
  | 0, 10 => 0xf0000000fc00ffc00003f80001f780000007e0000000001fc0fc00038e0000000000000fff01b000001f8007e007e1f8787e078e00f3e0e39e38cfffffffff8e006dfe5cf800fe007fffffffe001fc0fc0fc3f000fc3fffff0f0ffff1c7fffc0000000007e000007e000000f00
  | 0, 11 => 0xffffffff000000003fffffe00007fff000000000000000000000003fff8000000000000ffffff800001f8007e00001f8000007800003ef03ffc00fc0003c000fc38ff800871cf1c67ffffffffff0036e3ee400000003ffffffff000000000001fffc719c719c6667ff80ff8cb9
  | 0, 12 => 0xf03ffc0ffc0f03c3c00038ff860f8e30e398e018e66600ffc91c1180007f03fffffffff0000007fffe1fffc7ffffffc67ffff80fffff90fc003f003f0fc3c3fffffe079f0000000000007fffe001fff000ffc007f003f003ff00000fe07e07fe07ff81ff80007800000703f001
  | 0, 13 => 0xfffe03ff000000003fffffe07e07fffffff800000001ffffff0000038e78e338ff38cccff801b71f721ffc07e007e000787ff80fc0f00f001fc00fc0003c00000381f800801f000780078001e07e00700303c71871cc71cc73331c7fe48e68c000000000000000000000000000
  | 0, 14 => 0xf001fc00fc00e3000000001f81c800000007fffffffe001e00000f80007800380038c0000000070073ff8007e007e1f8787e07fe00f3e0fc003ff03fffc3fff03c7007ff7fff01f801f87e1e1ffffff03cf83f00000000000000fc0f1c000001f8007e00000000000000000000
  | 0, 15 => 0xfffe3ffe38ce33338e006dc65c871cf1fff1fff19ffc70036e3fe43ff80ffffffffffffff01f81f800003c001c001c60000000038039ffffffff03f0fc3c3f03c70079f0000fe07fe0781e1e000000fc3043fe78ff3fffffcfcffff1f7fffffffc00000001f8007fffffc003e
  | 1, 0 => 0xfc003f003f0ffffff03ffe079ff800fe007e0000000001fc0fc003ffff8e33ffff8cccffffffffff21ff3c7f9ffffc6667ff80dbfff900000000fc0f03c3c0fc38ff86087ff01ff81ff801ffffe03f03f003ff80fc00fc3f0f0ffff1f81e7dfffc07fe000000007fffffc0000
  | 1, 1 => 0xe39e38cfffffffff8e006dc65c8000fe007fffffffe000000fc0fc3f000fc3ffffffffffff1c7fffc000007fe07fe007f80000000fc00e39ffffe38cfffff8e006dc65ff8030e018e398e66638ffc91cd1838e78e33ffffffffe3801b7fffe1c73c719c719c66671c00db8cb9
  | 1, 2 => 0xfc000003c00001f780000007e007e000001fc0fc0f83ff80ffc0ffc00fffff01f81f801fffc7ffc719c67ff1c00ff8cb90fc003f003fffc3c3fffc7007ff781ffe07fe0781e1e07e1c7fc3043f000fc00fc3f0f0ffff1c01e7de07ff81ff81e000001f8003f0c0
  | 1, 3 => 0xf1c61c73000000000003f92000307fcf1fe71fe719f9ff003ee3ee40007f003f003ff000000007e07e1f8007e007e1c0607e000c00f38f03ffc0f000003c3c00038e000087fff1fffffffffffffe03fe3fe438e7ffff8e338ccce3801b719721c73c719c719c6667ff80db8cb9
  | 1, 4 => 0x1ffff0000ffffc000000001f871cf1c67e0071800000000fc0e438e78e33fe33ffcce3801b7f9721c73c001f801c6007ff80dbf0390ffe03ff03f0fc3c3fffc7e07ff7fff01ff81ff801ffffffff03f003ff8000000000000fff01f800001c73ff19ff19ffe671c00dbfcbf
  | 1, 5 => 0xffc1fff0ffffffffff03ff1ff9f871cf1c67ffff1999ffe036fffe7fffffffc00000000ffffffffffe1ff007e007e1f8787fff8f80f3e0e39e3fce3fcff3f38e006dc7dffffffffffffff1999ffe036fffe438e78e3000000000000000000001c73c719c7ffc6667ff80db8ff9
  | 1, 6 => 0xfc003f0ffffffffff03c70079f000000007e007fe00000000fc003c71871cc01cc73331c7fe48068c1ffc07fe0000007f80000fc0000000000000000fc003fffc00001f0000ffffffffffffe000000fffffc0000003fffc0000ffffe07ff801f8007e007fff87fffff8fc0ffe
  | 1, 7 => 0xf0001c0000001cc00003f80000307ffffffffff81fffffe03ffff04000000000ffc00fffff01f81f801ffc07fe07e1f8787e078e00f3ef001fc000000fc000003f80001f07ff01ffffff801ffffe03ffff00000000000ffc0000fff00001f8000000001fffe007ffff80ffffc0
  | 1, 8 => 0xfc000003c00001f071cf1c6000000001ffe0360000038e00e000fc380c0fff01b01e7000000001ffffffff8000003ffff0e39e38ce3ffe33ffffc07fc7fcf800fe007ffffffffffffc0fffffc007f00000000000000fe0000001c7fc71fc71fc667f1f80df8cf9
  | 1, 9 => 0xe39e38cff8fe33338fc06dfe7cf800fe007e0781e1e0001c0fc007fffffffc00000000ffffff81fffe38c38e7ffffffff8007f2400060ffe03ff000000003ffc07e07e007ff01ff81f87e1fff81e3f03cfbc007f003f03c0f0003f0e07e183fc73ff19ffffffe67ffffdbffff
  | 1, 10 => 0xfc003f0fff0fc3c3f03c71ff9f7800fe007e0000000000000fc003c007f03ff03fff0f000fe07e1fffffffffe0001ff800007f00003f000000000000fc000003c00001f071cffc7ffc7f1f9fc70036ff3e7fffffffc0ffc00fffff01f81f801ffc07fe0000000000000000000
  | 1, 11 => 0xfffe0000fc0000003fffffff8007fffffff80007e000001e00000fbfff80003ffffffffffffff8000000000001f801ff800007800003effffffffffffffffc00000000007fff01f87ffffe1e1ffffffffffbff07ffc3f003ff00000fe07e07fff83ffe1fffffff87ffffe3ffff
  | 1, 12 => 0xfc00fc000003c01f81f7800fe0000007e000001e00000f800000003f003ff00000fe07e07fff83f801f801ff807e07fe3f03f00000000000000003fffffe000007e001f87fffffffe00000000003c0fff03c0000000003f0e3fe183fffc07e007e1f8787e078e00f3e
  | 1, 13 => 0xfffffffffffffffffffc001ffe00000fe007e007fe00000000fc0fc00000003fffff000ffff007fffde003f801f801ff807ffff03f03f00000000000000003fffffffffff81f000000000000007e1c700003c007f003fffc0000fff0007ff81e003f801f801ff8000000000000
  | 1, 14 => 0x3f0fc3c3f03c70079f7fffffff800000001f81e3800003ffffffc3ffc3fff0ffffffffe7e00000001fffe00000000003ffc0fffe03f0ffffffffffffffe079f7fff00007fff80001ffe000fff03fffffffc00000000fff00000001ffffffffffffffff8007f03f03f
  | 1, 15 => 0xffffffffff0000007807fffffff81f87e1e1ffffff03cfbc007f0000003ff00000fe00007e1f8007e1fffe00007ff8003ffc0000003f003f0fc3c0000000079f7ffffffffff87ffe1f81ff8ffcfffffffffc00000000000fe000001e003f801ffe1ff807e07f03ff3f
  | 2, 0 => 0xfc00000ffff00003fffc71ffe07fe0fff801f87e1e1f81e3803cf80007fffc0000000000000000001fffffffffffff8787fff8e3fffefffe0000fffffffffffffffffe07fffffff80000000000000000003fffffffc00000000000fff8007e00000001fffe00007ff8003ffc0
  | 2, 1 => 0xffffffffffffffc03ffff81fffff81ffe0780000000000000000003ffffffffffffffffffffff80001fffc000007e000007fffffc0f00fffe0000000000000003ffe00007ffffffffe007fe01fffffffc0fffffffffc0fc00000fc000001e01fffff801ffffff807ffffffffff
  | 2, 2 => 0xfffffc00000000003fffffe00007fffffffffff80001fffffffff0000000003f03c000003f0007e181e003f801ffffffff80000000000fffffc00ffffffffffffffff81ffffffe007e007fe00001fc0fc0fffffffffff00000000000007e0001f8007e00001f87800078e0003e
  | 2, 3 => 0x1fffffffffffffffffe078e00f3e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffe8000492549557fffffe9008a904f4407e48738004926d2fd4ecad009b409fc3f0f06c0f1c12a7d124a2495ffffffffa4924b40000db2c8000492549555b6dffe9008a2492492ffff92001ffe480fff28890092409243f000240f0812a7dffffffff2495255549240024ae4
  | 0, 1 => 0x5e89eba0fff0e7303f24de5ff9dffffffffffffdb555fff480fffb99b49b6d6db6bf000b64f085bffc5d804f604fe1f8607e078c09f3edfbe8000492549557ffdffe9008f924fe487e487fe00493fd2fd4fe52b644a89fc09f0ffc02a393e163c73c719c719c66671c09db8cb9
  | 0, 2 => 0x6db56d555b6dffeda8de904fc407e487fe00492fd2fd4ecbf009fc09fc3f0f0fc0f1c13e7c1b6c06de06de007fedb00b40ac026c025b027f0fc003f03c204f9f5db6db6d00006dffe001b7f000d7edb20001249525556dbfffa4022bd77d75bffffce667ff9bdbfffb
  | 0, 3 => 0xe8023a027f0e4303f00c604f9d7ff640002492a4aabfb7fff480472495692bffffffff6db6d6fea15be790000924a92aaf7dbffd20117248a4906c90fd000927da4da9fa49225257e48121fe4924adfd429c927b243f243dc00249b697ea7ffffd0000492048004924000950a
  | 0, 4 => 0x2276249f249ffc03c9dbc2a4aff7924524836487ea00493fd26d4fcffe79ff38f33ccecf3893b71d7a0002ffff6db56d550000002dfeef248836f4a4a496a8927fa49568ed96fd657fffffffedb6ffffd4ecbf05603e44a92a5afc0f1c481a0e493d921f921fe00124fb4bf53f
  | 0, 5 => 0xddbfdb6fdb6f03fff6fc3dfb560e81fec07ec0781e1e07e1c7d830736dd6dbffffffffffff6d6fff94b453d511ffffce6636d9bdbf53bf249fc9091259295524a05b201222492492c92524aab248b7f92b45db6bb6d400000000b6db697fffe5f804fe0948b22d2c8dc71d2a25
  | 0, 6 => 0x2fc027f027f0b4283f028004f970fdf40002092a08abf7c27f400451249249649280000924000495808924924bfdb448005b69203ffcafffffffffedaffeaadb7fa5fffff924fe4848004940000100090092b7d85dfc0dbc63ffdb6c968158889266db4924b25557ff92012024
  | 0, 7 => 0x8925124affffffffd24925a4a857b6dfedaffffffe01ffffd2ffffd00012003f24090002492407ea143c73ffffefbdef7771c09dbdfffbffdf7fefffffffffeeb6ffc75e9924f248704079800411252e10f47eff8fbf8fbf8cfffbe13ff1df33e7be79dfffffffff5d2dff8cb9
  | 0, 8 => 0x2fc0249025b0fc143f03c704a9f2f1cf5c67fce73999cf26f6ff6ee24956dbfffffffff492496dbf95fffd4fe096cbb2faffffffd2a351ebbe3ade38ce3333cf04edc77cfffffe487edaffeabfffffffd4ffc922000120012500249fe924023ff910000924092a87e4ffe92011
  | 0, 9 => 0x2ff627ff27fffc3fffdbc7a4fff06c001b001b0001e1b0002802803fffb2497fffdb555fffffffffb689240000924a00007ff920120001e39ebadf7dee73338e04edeffdd0a20a2900000c666001909000137effefbffffffffffff7ffffff7ff93ffe1ffe1fff87e4ffebff3f
  | 0, 10 => 0xf249b490fc90ffc00927fa4da9ff92464007e4836a00493fd2fd46d7aea000124950444fff37b24022dfa4dfeb6ff5f8787f278e2dffedf3dfbcefffffffffbedffffeddfdb6ff6d7fffffffedb7ffffd4fdbf49bfd7fffff0f0ffff5c7fffc090002404fe048007e010009f0a
  | 0, 11 => 0xffffffffdb6fdbfffffffffb57affff400000000000124900000003fffb24976dbd2555ffffffed5a25f804fe04da1f8505a078409f3ed03fd800d80503c140fc38fb000cfdef9f77ffffffffff4f7fe7eef36dd6dbfffffffffdb6496c95803f7fc719c75bc66efdf09ff8cb9
  | 0, 12 => 0x902dd80f900a03c3c00028f2060f0a30e298c018c66600f989181100005603ed2689a0a0000005ab94bf7fd7dfffffce7ffff9bfffffb2fc027f06ff5fd7d7f6fffedf9f80000000000024aaa000b7f00047db6ff6d7fb6bff00b6dfe97ffffa07fb01fb0140785016870b60c1
  | 0, 13 => 0xfffe8125492549557fffffe9568bb6d76da8000000016db6d2dabd47ae78eb39ff39cccff833b73f761b6c06c006ca007aedb00b40a00d009d800d80003c00024385b000801b000780078001e06c005003028510514830c473330c3ec48620d124a2495b6dfb7ffa4924b40000
  | 0, 14 => 0xf249fc90fc90f7800926da5fa9fd5b29b6d7fffffffeda5f3d254f94827a203c2038c0020812978873ff914fe0dfe1faf87e4ffe9bf3f2fc027ff27fafc3ebf03c704fff7fff53f837fafebebffffff6fcfcbf00000004812050fc0f1c000205f804fe00481205048040000a24
  | 0, 15 => 0x1fbfe3efe3cee33bbcf04edc77c8f1cf1f7f1e7719ddc70276e3be636dc4dbfffffffffdb6496815802413c101c921ce00124194b953bffffffffb7fafebebf93c716fff0000ac07c8050141400000090301ffefbff7fffffcfcffff7f7fffffffd4920db6bfaaaffffffdb53f
  | 1, 0 => 0x2fc027f027f0fd7d7f03efe4f9ff924fe487e487fe00493fd2fd4ffffffaeb7ffffbdddffffffffff6fff7dffbffffee767ffdbdbffff0000000048050141406c38e9000849201250092801fe92402d00000bfd89fc09fd7f0f5ff6f1e93e7dfffd06de96de92ffffffffd2ad1
  | 1, 1 => 0xdfbffbeffffffffffef96ffe77c8000bf6d5b6d5b554000000b54bbbfddffffffffffffffffdeffffc000006de0494005500000000ac01e39f7dee38cf3bbb8e04edc65ee0030c018e198662618ed891c50878e78e339e739ccce3813b73b76bd77d75be79dc66679e09dbcef9
  | 1, 2 => 0x624024906c90fc000927d20da9f792476487e487ea00493fd2fd4fd36d92dbe4dbc00ffdb6016c95803e7bc79dc719c67ff1c09ff8cb92fd227f527fffc3c3fdbc704fff4816c805240281e1e0361c748005bf489fc1bfd7f0f0ffff5c37e7da07fb01fb01e050501f820360c0
  | 1, 3 => 0x2040041000000000000200000020fdcf1f671f6719f9f7027ee3ae44827f243d243de002081297aa7e5f804fe04fe1e8707e058c09f3e902d900a000003c3c00028e0000cfdff9f7ffffffffff7cb7fe3be478e7ffffcf3bceeee3813b79dfabd77c719d75bc6667ff9bdbacb9
  | 1, 4 => 0x136da000092aa800000000122f5df5d6ff6d739116da6d2fffef78e7ee33fe73ffcce797fb7fb76bd77d101fb6bce227ff9bdbf53b2fd227f527f0fc3c3f93c704fff7fff41b7a5b7a4bffffffff4ab4436d8000004940055db6016800003c73ff39ef39ef6671c09dbddbf
  | 1, 5 => 0xffedfffaffffffffff6ffffff9f8f1cf1c677def3999df66f6ef6ecc922924000000000249b6936a7efff54fe0dfebfa7a7fffbf9bf3f1e39e7fce7dcf73b38e04edcfdffffffffffffffbdddfff6f6ffffd7aefaeb6492a0888924000495c03d77c75bc7dfc6667df09db8ef9
  | 1, 6 => 0xafe537faffffffffff4be7a4f9f6000ac007e487fe00492d80fd42a871851cc018c6333186c8480488124804940000007f80000b4000066d224906db5fc003fffd20da9f00009b6d12485b554000000254bbdb6b2497fffdb500ffffe97ffb65f804fe04febf87afe978f49f3e
  | 1, 7 => 0xa0401410000018c00003200000206dbadb7c9b7815ffb6c02d92b000000000004940055492016800005fec4ffe4ff5f87d7f278e09ffef249fc90fc90ffc00927fa5fa9fa6db25b7ffff921ffffe4adfff28124804940dbc0000db6000015808924924bfffe482afff92b7ffca
  | 1, 8 => 0x26c025b026d0fc002d03c204f9f2f5df5d6edb7e1999ffe6f6dabc57aea8e81bfd794c4fff37b37e7600000000492048000000000950a1e39e38ce3ade3377ae84ffc65cffffffffffffffffffffffffffffc927f24360036f00249fe96c06a3c7fc71fc71fc667f1f09df8cf9
  | 1, 9 => 0x5e3beb8dfb8fe33338fc5edf67ce816ec056c0781e1e0361c7d8004db6a96d400000000924929015eb52ca2cb5ffffffffa4964b4000404920125000000002490000056017f213fd13f87e1fff81e3d27cfb406f6017603c0f0003f0e16c183fdf7ff7bffffffe67ffffdbffff
  | 1, 10 => 0x6fc06ff0fff0fc3c3f27d71ff9f7924fe487e485b400493480fd4bbc927f27ff26bff0a249fe97ebff76db6db40001b7d50006d48003562406c90b490fc000903c216a9f0f1cfdc7f9c771d9dc70276f33e7fffffffe4dbe4affdb6816c95c81b6c06de0494005549200000ac0
  | 1, 11 => 0xfffec800fdb56d557fffffffa8dffffffffdb6d7f5556c9e10b7ffbfffe492bffffffffffffffa402344826921f921ff801207c40953efffffffffffffffff6db25b25727fff77fafffffebebfffffffffffff27ffc3fb43ffa0b49fe97fe7fffb7ffebfffffff87ffffebffff
  | 1, 12 => 0x62406c90fc90fc000927d21fa9f7924fe485a487f400481e10b54f800000001b241b5002497e936a37ff93f921fb61ffa87e4ffebf53f00000000492549555b6dffe9008d7f29bfd7ffffffffb2592d02891406b20140000000002d0616c183fffd4fe04fe1f8787f278e09f3e
  | 1, 13 => 0xffffffffffffffffffffb5bfff70000be485a485b400000000b54b99b49b6d7fffff000ffff487fffdedb7f921fb6bff807ffff4bf53f00000000000000000924da4da8de81f4000240280a0a07e1c748007db6ff6d7fffeda00fffa407ffdde493f921f921ff8000064024024
  | 1, 14 => 0x25b06c141b01c704a8d7fffffffc9b56d5f5fc9e3892bd3ffffffc3ffd7fff5ffffffffe7e0000924b6db448000000002dfcaffffb7faffffffffffffffedf9fffff6492ffff92001fff480fff2bffffffff6dbe4aaafffa406d5c9fffffffffffffffffffffffffff
  | 1, 15 => 0x8da5136affffffffff49a5a4f857ffffffffffffffffffffffffffec926d24000036f00000da90006adfa4dfebffff68507ffd203ffee000027f026d0b42800000004f977ffffffffffd7fff5fdbffafffffffffffff692b6faab6dfe96d5ebed93fb61ffe1ff807e4ff4bff3f
  | 2, 0 => 0x6fd24925ffff6c143fffd71ffed7fe4fff85bf87f5e1f81e38b7cf80005fffe492a4aaa000000495c9fffffffffffffd7d7fffae3fffeffffdb6ffffffffffffffffffedddb6db6d00004955400100000090c9229240000000000009290006a00000000db6a480036d9201b50a
  | 2, 1 => 0xffffffffffffffeabffffa5ffffe81fec07c8050141404800090303ffffffffffffffffffffffed5ebfffd0240dfeadaaaffffffdbf1bbb6c80000000495540036fe0008fffffffffffffffffffffffffffffffffffedfeadaaafe4a005bfddfffffb6bffffffaafffffffffff
  | 2, 2 => 0xfffffc90d925dbd57ffffffb01afffffffffffffffffffffffffffd00492017603c000003f0406c181f6dbfdb5ffffffffa4964b64024fffffedaffffffffffffffffa9ffffffe487e487fe016dbfd2fd4fffffffffffb6adaaab6da407ffdc56804da00001b07800068e00034
  | 2, 3 => 0x1ffffffffffffffffffb7cf6dffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 281 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 281 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 281 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 281 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 26
  | 7 => 673
  | 8 => 633
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xef4e613ee5ca3d2bd9206c68d5dd5e82ccb4b489c8c896d5c84ba81cbbf450abb06512e1a437641299923d1b8e5406608a05a26b7906935b6d4727b865d56c1755f236df4daf9b28439b76ed1e9add121e26332d17ec3370104e9c820e4190c109e56bda07a236cc
  | 7, 0 => 0x1403919013f7d32513db80c4132f3bae1297dbf812903fdc124f981e12344f22120d0f3e1164664f112d10cb1101aadf10d0e741107ee145105fae6e101329a20dac57240d69f8b30d63f2d70d2eb4f20d05d0f30cf472090c51f0e90c33e2950bc14fd20b8ad0ed0ac3c2f00a9c659f0a4866b609c352630990f8f608ff05a50854b334080ed280080d9ecc07a8ecb807538b610703f3cf06f9416206c3818c067b72fa062261d50508f76c04bc7839046c56c704311bd203afe778035deb4a034829b803121f5602af43b60285c8da0217f6ea01f65bcb01dd0ad401c0a2e701986d0c0184448501701e9d01520e140139acb00135b61100fe0bba00ddacaa
  | 7, 1 => 0x2a97ccdf29e34875293d672c28b5ac2028a985ec2899f5ac2891e9e22839bed828124cda27805611268b5817265d76572650a4c82604df582604191425b64e9e2546340324e08d7224b2ba81245a8f7723c3d3e623a126b0237cdf752334551f231151c222ee679721f97daf2141864720bfad6f2086e9f0205b4efb200418631f83d1e61f4709081e4bb9171d9d66c01d74b63d1d29b4671caf01861c82a3bd1c6a61181c1b4f211bf5e1041b8667f21b7ea7731b0c98891aa030a619f69888199b894618fcba9018d7ba70188ddd571874ded0185335d2184b5e31181c0ca317bbf6e5175e0d3116ff47ca16658c1a166030cc165ad6cc15323cde146ac20b
  | 7, 2 => 0x425cbab841d6072440798c9f3f0ca2f23ec585cf3e9706b43e87bd2c3e5784fc3dff59f23dcb5fbb3d6d90453cbe34743bc6ce883b8dcaae3b7ba0d23b6da7023b56b80b3a13611739cae2fd39c4b5a9399a680e395d73d2393e29753926d0fb390a1faa37ffac033757743e36fcb22836e9b4de363e06d335f51fdb35d2ac59353188ad34fd8f94341521d833a2557d338d7ef43316f0ad32607e9c3229cf8a31e4291431cb1f323171993f3164e7e830be63353020404e30166e862f497c342e9539902e17c79a2ddaeee92dc2b55f2d9f33e42d81fb0b2d7813492d5eedfb2d3c4e342c76e7bc2c46766c2c0bc31d2c027c432bc41b672ba14e5f2ad8a057
  | 7, 3 => 0x5e0501665d81b6995d448e255d1647795c8581a55b0364165ae63bb05aa9b1995a3f1ea55a25d2055a170aed59775ad458e63e39585f81d55801c42a57ec4b7057b3aed657896fd057070c4f56d2ddef56650c995627727b5613d8ca55e5f96d55d15a3455a2406954ac180853d021ab535ab97553028e6b52b0354c5258715f524925a451715f6f508cb8125025c54b50163bdf4fc893494e04f6154e04851c4dcababa4d3e1ed84b4b224f4af7ca634add0e754ad4bf8d4abd17144a80849f4a5c904b4a50ca2949c3ddf9495d7fa1483e998a4767001746bbdc0645d8022045c7f056459003fa449cab7f446036eb443f9e3a43c3903843c02be142d14849
  | 7, 4 => 0x7e09bf007d6c15fc7d3698b97d13eaf27cd4ce537cd451587c58bdbc7b9f24317b6057077b3c6fc47a89778579fe75a079d5109f79a807f878e6f50e7897571878273e6277816ace770b5dba7708dc6a755bd4ce750cc31e7347d38f730835df722e46e571e38252715e87d770abd6ca70833a4e6f61bd9c6df680d76d9e99316d438a076cf2899a6cd6c8606bf1dd566bb242846af397156a5d6d8d69fc76466931d89668f996fa67f8662167506bad662ec62465f834e6657a267a6561f55a64e7d4c564bc79c563e67dd563e0daa363c74c19639ff5ea62d1bbfe62ccf2c4629bae85625000bf6201cc4d61434150610e0eaf60ad96c66026668c5ef28c9d
  | 7, 5 => 0x98935c5e9886f9ef985e99ff97bb0c7997b27a7e97acbdb1979656a29752cf4796ffd3bf958aec5893dbdd189329b4689258c136913362cd9110daea90faa9728f6d02cd8f0e14ce8ef38f198ed7b53c8d9a8b918d31ab898d289ce68c5bedf68c3546d98ac96ee18abe55c88a6c67b389a81592897e9e5c8955c37588de689b88cdd0f988793d9e880948ff8698f625867a8758860a47fc860495ee85af0b43852758b684931988848f9194847892e484677fe9846045eb83b7251783b3d10983af0ef98338b34d8327345182bdd06b82649a2080e6c36080b06233806297bd8031dae5800a23d07f570ff07f22958b7f16c98d7ebd748f7e3b5cd77e1641fe
  | 7, 6 => 0xaf30a67baec6dd05ae5f719fadc0bf04adadf519acbe40f2ac93430fac5bd2c7ac124d99abe451f8aba21d90ab5b74a9a9f54c86a9cf8fa6a8b2df49a84c7657a7d3d57ba6eefa16a6d67604a6b6a45ca5b7b460a4e4364da4dddfcfa4d3afe8a4a9a228a49e2640a46037bda3b43106a30fcab5a2d4b0bba20951b7a1d88848a1bba7cca13bc272a0d0ad3ba0a7deefa0517a1a9ff356169f473ef19ef5815a9ee8402f9e9ddfd89e7284d89d693aad9d66ebda9d46d0fb9d3b690a9d1eedb49d1992669cb2a2349c5450049c1426b59abc16a09a8f70539a76712c9a63a1d99a552cae9a4e8b9a99e8769b99a96ef6993fbe53993a630598d1428798b6c509
  | 7, 7 => 0xc616139fc5c6048cc5bb06c0c506b13dc43ee5bfc3b5201bc32c8b33c2cd0c77c28f7a3bc283dc0cc1e6d52bc18604b2c1609695c11c134cc0c41093c03691f8bff9f808bfee87bcbf9a88d3be1ecd1cbdb613c2bda6d551bd816734bd67066dbd339cbebcdc24c8bcb49530bc4b637fbbd9aa7dbbc864ccbb70eca8bae5d9d9bace1b3bba0d184db8f1c043b89f86c5b89a4bd5b8326cf4b7abe818b78e6097b777c4cfb745e89db72f2cf1b5e996d6b5d0ae22b5c72fceb5b8f130b5a4d64fb5a174f8b57b861fb398956eb357b0b5b34acaf8b30c7f63b2e488ceb2df2d80b20a6775b17be717b032b5edb01f7f16afc067caaf91e392af6a57a8af586127
  | 7, 8 => 0xe01c9ac7df75648adf5e8ecfdec90c15debbf3e3de83f0e0dd1950dedc8abbcedc71d6f2dc48edbadc3ecb7bdc185a64db8b9fa6daf1cd85dae8fa02dac79d07da9b2f8cda86b84ed969bdaed8ab8c6dd88265d2d7eff94dd74b9fccd72631afd6cf9d79d53a5323d46a395dd42cda16d39c51fed37baedcd2f06e18d2ca58bcd2ba8ec5d28a48fcd1d4c5dad1b7c9a9d1b12bfdd17678aed14c61b5d07a79c9cfd519a2ce143b7dcdd1fc9ccdb5eb8acd9d804ecd97494dcd955fcccd886acdcd7830fccd3d5fe9ccfc7b30cbaf31f0cb37e1d1cb03894ccabc25a9ca82e4d1c9e741a6c992ca3bc96865f5c952a32ec7e7bd47c7e261f9c6ac3bd8c639282c
  | 7, 9 => 0xf72cb833f6c39d6ef6be1b59f65cc7a3f62094b1f6016e92f4cd8230f494a606f48dc47df3e928d1f383f695f26ec657f25056e8f1f919cef1750b6bf0efa983f0e53804f08ed41fefc8a02feee42dfdee9f484bee5c41c7ee573222ee232b98ed828e9eecd6a87fec953893ec4ed445ec296628ebe9a055ebbf6fd7ebba8284eb9028f0eb7e8b1eeb693e5beb5b6847eb31f22aeaa74662ea2a57a9e9f30323e9dfdecfe9a35f3de7c77049e776ca17e776c717e73c13c8e618b202e5eb0704e485ba91e453c108e42b15fce3e840e8e3e75bade3d9d697e35afae6e24d3f82e2443485e2409462e1ffafa9e11b01c6e0f8803fe0b26669e05786c3e02ea024
  | 7, 10 => 0xfffc5d93ffef333fffa51c9eff32eff5fed01455fe9888c1fe2600bafde618fefdc961f4fd9c6aa0fd8d0b63fd5a7d4ffcef2995fc79fb90fc3f4841fc29c4fafbc92630fb965278fb3c0fc5fa88a085fa4d8e88f9dc8960f9b12052f9a492cff95093e6f8b10098f88b93dff87c35dcf860be5ef7f01294f7b43823f7aedcd5f75ce064
  | 8, 0 => 0x191da05118d249fc182316f1179e92531795e8971783eafc168f19c1165c071915c9f8f4144d75e413d5d67113172ba712afea60127e084312621fea11f56dd811aa665d1148f4dd1134d98b1133706110fb98ac1082a12f0fd78a7a0fccaf800f3fa5900f3ad1d20f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0dc84fe20d82bce40c773f860c0d30c80b0609310a944c7d0a7c280e0a7b81a90a6e173a0a39349c09362f25091c8009090539cd0833f081074f616d074f5184072b4421069910f8068a0226053879fc04d9263804c0635403c5ab72039fa6b5030b9f2e02aad2c5029f3d0302364b0c01dbcf080163536b00e490f200e34df100ddf2a3
  | 8, 1 => 0x31f62cad31cd2cc231a90883315793513152d1b930f8a76830290db42ee480802e5e87332de250752d5db3a82c54b4db2b7606152b6edaf12b61d0852adb030f2a7f57d22a709c152a4383fa2a23fcd82a134ad929c1469029bd37e2299e18fb298a64c9292cd5a028c93b4a2877513827dc96a027700177265163082629e4ba2603f20d25cf8ed2254a64ef24ebbc022406283b23c8f7f123771c992337f35b22e94729224ab559217a73ff216a7a5e211ed87820fe59dd20e76f1520d53b2f20413c611f714bb31f598dcd1f233dd11f1de2f31e9031351d6cc1251cb620801c4f9d401c21cf931bfa5e071b7a5e6c1afe2ed51a80a4a919cec221194af0fa
  | 8, 2 => 0x47aa8650479eb2bf4750e8494747e7a84732c7a1465f8381460f732745189047451304ac44cc331244bce07c4424224d43ef3faf43007ac441bedf3841a5e6104157e95441579f7d4127055141063c8740e84f8e40c24e17404f1c0b3ff68f7c3f565a033f3c68383ef803273edf9d383e8e344a3d79f0be3d4653de3d421e443cecc7523ceb48163c82caf53c7335f03c72e43a3c5548163c47a3c83c1a0eb13bef7fd43b7a38d33b772aa23ac240543ab903833a93fdb6394fb8b438e13390378e462f37839df3375cae67373921053674907335758c3a353ad8eb351f4ba5351f28e734f24128346eef69340a2dc333fa8a6f3271372f32624d2e321af598
  | 8, 3 => 0x6252acaa61ef8f4561ea5a3f619d587e61437d3a611f4c9560e283725faa0f485f0070025ec4e5225dfdfb1f5d2be6265cd9d4965ccd19515b642e405ab1743c595bcad8592756c658d9d4175843cc1457071c3856cab36256be7b5a56bc14ea55b0691a55802c59551bf51d54faa4b654e7127f54b439e854acda40547a381d53af9a6d536d36bc53580fea52d9dbb35259d3f651e8ca485146eedb50f2b44d4fb656414f8c4ec84f3dc68f4f23b3f54ee79c974d654bd94d4d1ae64d1f0d0a4c5c6bea4c3413564c197ce34beff0934b8bd0864b7de2204b68370a4a225d60498803884982a83a493fdda948f2133348c49ed0485d335648262bfc47e83f48
  | 8, 4 => 0x77e7dc9d7761408c775fe21d7703944876f5200b76ce8273769239d87656ba3b7646b1b375a33844758352767546e97a74a06e047433b9e77432ac4a73f2d574731551ac72973ea3722f1a60716e180b712eded371246430709f29e06ffb47d66ff842d26fe334a96efb5b9c6e9f6f316def1a866dc9ac696d7021b16ce1db266c3fb0cc6c3b3fd86c2af9786be59fe46bdfc9916bd100ab6ba28d866b6945db6a43e0666a1f299669f7689d6990f250696c7d4d694327da68cac957689a8b9367c38335670c27f966d67f9366a83bea668492776673a3f36633c4bb661c891c65ac0cb865a9e554658d4dec657e3cb164fe0ced63e0daa3632cf89862e4a824
  | 8, 5 => 0x90bdf752904481bd8ed83cbc8e2c693f8dbb17a38d8d8c8c8d7050208d6196138cf5db518cac0e998ca08ee28c564a1f8b44b64e8b313f378af104c38abc432d8a80765f8a31c075896c6154891d8b7388f3d1a288d9bf0887d44ae6878f7c00878bfb7785a5fba685618e77847d64f584515c6283f51b8583a7510f83a2a3aa838f11738338b34d8335bccb8245fc6c81609163815e91d7813494a080bf2f29805cdfa18059a2527fd0a08c7f4e6f717f3218677e1a41d17e1902957ddf8e827d7af2fe7cd1c3137cc8d37b7c5139427c493b477bf5a68f7b71e4607b0410d47a915ed17a7d51517a73dcc57a72d59579eed83c79eac4a479925e6378bbf1df
  | 8, 6 => 0xa9167427a8b166afa87d0737a854886da8249728a81cf1a1a7b45779a7a52599a7451c10a7325707a6c36e48a641cd3da6132c8fa5e1048ba595d4a4a54897d8a445f1fca3bc95ada390573ea2856c09a1f93924a1798e48a0580e3a9fe86e8d9f7083209eb37de09ea809f79e80c2f39e7fde839d88b8ae9d7dd3be9d74f3089d1eedb49c8471599c2db8489b2729919af4a6149ac5a49b9a6fb1559a64342499eba47299d191d8999d40fd99601a5b9953801d98a02c339838f14497a08bf0973ed5bb971576b396c7ac3d969dce7695f6170295a5e4029575775e946101d894354ce09430861d93ed392e92e93b1e92586433924c0e4491d4f78c916cbbed
  | 8, 7 => 0xc28895cfc25b793ec24a4dcbc23db30dc2054b3fc1c961a3c1c7c6d9c1a17268c13ca045c1162fb5c0b1d38bbf932072beaa9bedbea0b357be9151c1be46a967be3cff8dbd803bb0bca76cc7bc493651bc358b80bc1bf5eebbec2fc5bbe65413bb73ec4ebac7e909ba5dd02cba193071ba0fad65b9a9397fb917cd8fb91526ddb8d96746b89cf869b87c35b6b6d8d75bb68da774b6074455b5f3d32ab428e0a8b3a73663b36f1e86b359fd8cb29d1a79b2716118b1b9b89cb1835a13b0ba412eafe6373aaf7b352aaf18598aae97cbcaadb40031ada8e087ada2c284ac905a35ac0707d9ac03c689aba72f48ab8343f3ab24231eaa8f5ebaaa57ed2baa2928b5
  | 8, 8 => 0xe2b31bb3e1daa23be1b418c1e079795be052c65fe02ff8c6dfdc66f4df632782dd4e61d9db9620ccdb1011a3daaf06cdda3e4308d9ce1a0cd8a178c2d85ec19bd6cc961cd64c5e49d5785759d56e1b5dd56a2110d4faffb6d4a2d4acd4950c5cd4029aa7d3803890d3261dd9d2ef3c3dd2e7ae7fd2cc32a8d170931fd12c9509d0a58c92cf2bfc21cee4c0d7ceb0de56cdfdc547cd75390ecd1d64afcd087d4bccb1442ecb56f0a8cb4cccc0cb078035cad798a1caada87dca247a61c93813c2c8056c20c7b2b977c78ef939c74fc98cc749d4ecc6ff1725c6961c3bc5d12534c5bd75a7c5abd254c520b378c4724e40c401c7bcc397ce49c35c2706c31a71ff
  | 8, 9 => 0xff4ee851ff42f187fe02d276fcd07d12fb7f6cb6faea3f8cfa8ae9a3fa551912fa15893bf9f4cbb4f9cf5244f9305a69f8213c27f7e6f7f4f6b1a46cf65a6128f60d202bf589f083f4ea3e47f4d53b27f4a87c20f3481209f2d2750bf2cdd8a2f1714c2bf110d2ecf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff09436ceefced22eef56e089ee43f5cfed407379ec49cb77ec02065ceb937f53ea5ac554e9c11186e9b49d18e9b0e5b2e98d012ee955a311e90c618ae905cf20e8083267e7b46f4be7484ecae646e807e5b9d19ce591dc4ae548998ee4f1973be3e7eb29e39c45fa
  | 9, 0 => 0xf98822def7e6f7f4ebbf6fd7dac79d07d292fa8ecbc2a3a1c2f82f95be137c31b2f317faa31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e586cdc5d475dbbe83dd5d1c119d9378515d5932113753dcd0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x4810840600210402000000000000800001004080048108406000004010100000200810000000000400c81824060000040102001204210180000100404804c0aa6000000004102e2302641800000000000000c801a4060000000001e620a2018047484100c0000000000044063105300002886090273105100c0398828806000000000001
  | 7, 0 => 0x4091000000021040c000000000000000841000001c201000000000000c000c80c4000046484200000140b10000000000014000000000c0000000000000000000380000000014000000000600000000060001c0b1000000a354800000520a4000000000006000000000100000000014000c92840000000000050000c201000000004840c000000000600000000030001462100000d543480000000000000000000000
  | 7, 1 => 0x3084090000000000018008c1aa4000000000007000000000280006100800000000000a00000000000001c0110000000000014000012020600058122000000000003800000384100000000006000000000700000000028000000001c000000000c00000000000020a201000000000000c000500c4000002812200001aa2010000058008800000000c2080060055200003086090000000100404000010820600354d4200
  | 7, 2 => 0x18000000001400c012a4000046494200000000000200000000014006a9a8400001600220000000000028000e04880000000242060001812200000142010000105100800000310a4000000000005000002008080000000014006a82c40000000000020020a0b1000000000001c0007080400000000a100000000000380000000008006202c40000028122000000c0910000000000004000000000c0000000005
  | 7, 3 => 0x30000003840c000000000000000000010000009081801803148000005182400000000a104000a82a90000000000014006480c40000000000070000c2090000040048800000000c20600000c1103001b24a1000000000001800011824000000002104000000000000000000018000000000c000004010200000000008000002840c000b0244000003812200000004208180000000014004281c4000000000003
  | 7, 4 => 0x100000000014000000000c000000a103000342010000115354800000000000c0000000000000000000000180214800000000000a000180e20000014091000018c414800000000000c0000000005002324a10000180154800006a88040000000000000010a4210000000000018008288040000000000030000000003000c5310800006481c400000384120000188201000018c414800000000000c0000000002
  | 7, 5 => 0x1c03100000d5324800008c9084000021412200000000000200085210800000000000c00304162000000009082000c4100800000000000400000000020000000000800d50388000000000000000000000700300829000000000000000c620a400000000000400000000000000004840c000000000a0000000000000a82a90000000000004000000000000100122000000000000000d9250800008c1aa4000035406200
  | 7, 6 => 0x300119210800000000000c00000000010000c09100001813208000000000002000004010200000000000000000000c000501c4000032412200000b24a100000000284000020824400000000e100001882010000000000008000008020200601052000000000000800000000080082880400003640620000000000018000a01880000000000000002802200000000000280000000014000000000c0000000005
  | 7, 7 => 0x140b10000000000014000720a4000000000005000a82a9000000000000400628144000000000006001aa09100000020588000000000008000000000600000000030000000001400c012a40000354062000020a201000000641480000628044000000000000001aa6a10000000018400000318840000000000020001c091000000000000400001082060000000004000806090000000100410000000000a0000000005
  | 7, 8 => 0x34201000000005840c00000000000000000001000006088200015050800000000000200028122000000000001001802548000000000004000000000100000000028000000000800c620a4000065484200001806090000019018800000000000c0000000000000802a9000000000001800050aa4000000000000000000000280180314800000000000a00000000050000c091000018021480000000000020000855200
  | 7, 9 => 0x82201000000630480000000000000000006104002104210180058028800006a824400000008410300000000030000000000000001902000000000005000000000080000000014000008020400058552000000000003000c4100800000000000e000000000700308609000018041480000c018a4000002840200001302a90000000000004006a988400003141620000000000028000000001400000000060000084103
  | 7, 10 => 0x800b100000c41008000000000006000000000500000000000005925080000c020a4000031440200000000000380059250800000001c20600000121030000000002800000000000042080400000000000500000000008000001840000071824000000000006000000000380000000004000000c20600000c110300000000030000000000c000000000e000000000100000000030000002840c000d0804000002802200
  | 7, 11 => 0x10000000000800001a22080002816200000000000080000000000004a12a400003600a200000000000080059250800000102c4000000000002000000000380000000004000521a400000000a10300000068818000a008800000000000600600c5200000802a9000010d008800000018220600000000060000000003000c8324800000000c2000000000000000000000000181320800000000000000000c1103
  | 7, 12 => 0x180041100800006c8284000036454200000000000300000028410000000000a00038022000000000000000c0304800000c80c4000000000000000000000000000000004000000000a000000a10000014031000000021040c000001c200000000210400000000008000000000000c09904000060085200000000b081800d905080000000000000000000007000040510000006008800006018240000354c1200
  | 7, 13 => 0x208080000100404000000000a00320c920000000050820000a100800000000000c000000000200000070800009815480000000000040060085200000000000200000000014000502c400000000000600000000030000003840c008682c4000000000005000000000280000000014000000000600008162000002a0a1000000021040c000000000c000000000400000030818000a03880000000000020030412200
  | 7, 14 => 0x380000000010000000000a00000000000001c0b1000000000001400030aa4000000000005000140310000000000014000c928400000000a104000346a90000000000018000002420800000000050002a0a100000c5038800000102c400000000000600000000000000000000c000502c4000001816200000000108200080204800000000000200000000060018a0310000000100408000c80c4000000084103
  | 7, 15 => 0x100085028800006c928400002148420000000000018000000001400c21824000000812200000008488000040058800004280440000028122000000007081800000000180000000002000000000000000000028018015480000c21824000000000006000142010000002048800000000c2060003855200000006088180098154800000002c20600064062000021a201000000000000c00001202060000000006
  | 7, 16 => 0x8000000001c002c004400000008410300192051000000a104800004a12a400000009010300000420818000003840c006480440000000000060001c2010000041008800000000000a0000000007000002008100002058800000000000e000001210400000000020000021040c00000802080000000000000006088180000000014000000000a000000a103000800510000006100800000502440000314c4200
  | 7, 17 => 0x380000000008000000000c0000000005000000000300184254800006a804400000280e2000002c0910000000000018000000000000154122000010a0b10000041100800000000c20600000000000000060881800d905080000000142060003802200003180b10000000000018000b02440000000161030000c051000000000001800000000020031412200000000000380040058800000300440000314c4200
  | 7, 18 => 0x1b24a100000d9050800000000000c00000000000010040900000000000040000000002000000000100000608818000e008800000500c40000320c9200001920b10000041058800000000000e000190d200000000708180000000018000000c2000001802200002324a1000000005840c000000000e0000000000001284a9000000a100800000000000c0000000006000146a90000000100410004c0aa4000000006103
  | 7, 19 => 0x30011830480c006a82c4000000000006000000000280019018800000000c2080000000002000000b0818008521080000c218240000000841030001c0b1000000602880000200244000000000000000324a10000085100800000000000c00000000010000000002800541548000000000006000000000600014071000000a008800000302c400001001220000000420818004110080000000000000000000005
  | 7, 20 => 0x18a6210000000000000006a804400004140220000000030800000021040c00000000000000000005000000000080006058800006200440000000000000019220100000411008000040102400000000a103001b2201000000a048800000001c208000000000500000000008000000000c00c00aa40000610c12000000007080000000000180000120206000000000700000200808000e028800000700c4000000812200
  | 7, 21 => 0x6
  | 8, 0 => 0x308000000058400000000000c0000012103000000000080000000004000001c200000001610000000010800000000000c000000000800000000030000000003000000084000000000000000001610000000070800000002840000000000000000000006000000308000000434400000000000600000c81000000001080000004044000000000006000000e10000000000010000000000000000000000000006100
  | 8, 1 => 0x80000038400000002c2000000000007000000000300000000008000001c206000000000300000000038000000000c0000000006000000610000000030818000025440000001822060000000006000000508000000100400000000000e000000000300000000018000010040000002022000000000006000000000300000000000000001c200000000000600000000018000000000000000042000000041100
  | 8, 2 => 0xb0818000000001000000242000000000000000000308000000000014000000c2000000000006000000508000000008400000008020000001151000000000001000003004000000000006000000000700000428800000010040000000142000000000005000000000180000304400000000000e0000084100000000b0800000000000c00001a8200000000210000000608800000000000c00000000020000000005
  | 8, 3 => 0x60080000000000000000180200000000000500000200800000000000c000000000a000010510000000050800000000001c00000000020000016103000006488000000000014000000000e00000d5100000000108000000048400000002a200000000000200000000010000003840000000802000000000001000000000000000048400000000000200000000060000000001800000584000000000008000000a100
  | 8, 4 => 0x300000414400000000000a000004010000000000018000040440000000000080000000005000000b0800000000000400000042000000081100000000000380000018400000000000600000401000000000003000000484000000000000000000000600000000000000000000000000000000000000002000000b0800000000000c000000c2000000016100000006a88000000000010000022a200000000e100
  | 8, 5 => 0x6a8800000001840c0000182206000000000200000000030000005040000000aa20000000000000000000001000003244000000000000000001610000000010800000000001400000000020000000003000004208180000000004000000000c000000000000000420818000030440c000001c200000000000300000050800000000000400000000000000000006000000000380000000000000000000c000000a100
  | 8, 6 => 0x70800000000000400000000060000000005000000000180000000004000001c2000000040100000006408000000000018000001c200000008510000000608800000000000c0000202200000000e1030000000002000002544000000082200000005510000000030800000003840c000000000c0000040100000000000000000018400000000c20600000c110300000000018000000001c000000000e0000000005
  | 8, 7 => 0x200000000014000000000c0000000003000000b08180000038400000000000000000c4100000000908000000434400000000000a000009510000000000018000003840c000000c2000000000005000000000180000100400000001c2060000000001000000108000000000004000000000c0000000007000006a08000000434400000002c20000000061030000001080000003044000000182206000000a100
  | 8, 8 => 0x708000000310400000002a20000000000010000042080000000384000000000002000000a1030000000003000001004000000000006000000610300000050800000030440c0000000002000010510000000648800000002840000001aa20000000d4100000000308000000000000000000000600000000050000060880000000000140000004200000000000500000000000000000000000000042000000016103
  | 8, 9 => 0x420818000000000c000000000a0000105100000000000100000000014000000000c000000000700000420818000025440000000000000000000007000000000280000018400000000000e00001091000000009080000001004000000000000000008010000000000008000004840c000000c20600000000030000009080000000000080000128200000001610300000090800000000000c000001c2060000000005
  | 8, 10 => 0x2008000000018400000002c2060000000005000006a88000000000010000000000a000000e10000000000018000020440000000242000000000003000000b08000000000000000000000a0000000000000000000300000058400000001c200000001410000000000028000000000c0000000002000000610000000000038000000000c000000000a000000a100000000708000000424400000020a2000000000003
  | 8, 11 => 0x108000000058400000000000c0000000006000000000300000008400000000000600000000000000000000800000000140000000006000000000000000400800000000000c000002420000000c510000000000008000000001c000019020000000c5100000000708000000214400000000000a0000115100000000000300000154400000000000a0000000000000000000000000000018000000000a0000084103
  | 8, 12 => 0x508000000000010000000000c0000000007000000708180000000008000000000a00000c8100000000708000000214400000000000800000c41000000000001800000484000000108206000000000400000000038000001840c000018220600000551000000000002800000000180000014200000000000500000200800000001840000000000060000000000000006a8800000000000c0000080200000000a100
  | 8, 13 => 0x80000250400000000000e00000161000000001080000001004000000024206000001210000000000018000005840000000a8200000005410000000090818000005440000001082000000000005000000000300000000004000000000c00000000070000005081800003244000000014206000004110000000090800000042040c000000000c000000000300000000038000000001800000000060000000003
  | 8, 14 => 0x300000048400000000000c0000015100000004208000000050400000000c200000000a10000000000018000004840c000000000a000000000600000648800000000001c0000000006000001610300000050800000035440000000000000000000004000000508180000424400000000000000000061000000001080000000284000000000004000000000500000400800000000000c00001882000000000004
  | 8, 15 => 0x180000000004000001420600000000060000000003800000584000000000004000000e10000000000028000000001c000000000200000000060000000000000004244000000000006000000610000000050800000000001800000000060000000003000002008000000200400000000000a000000610000000000028000000001400000042000000055100000004088000000250400000021a2000000000005
  | 8, 16 => 0x80000028400000000000600000000030000000001800000584000000000006000000210000000000010000000000400000042000000081100000000000000000058400000000000200000000070000009081800000000180000014206000000000300000000008000005040000000000000000000007000004208180000058400000001420000000c510000000070800000000000c00001822000000041100
  | 8, 17 => 0x908000000008400000000000a000005410000000090800000000001400000000060000000002000000000180000000014000000000400000401000000003080000000000000000000000000000000600000200800000000000c000000000a000000000300000628800000000000000000000080000000007000000b080000000000180000128200000000000700000000038000000001800000000020000000006
  | 8, 18 => 0x310400000018a20000000000070000000003800000084000000000002000000a10300000000010000000001c000000000c000001210000000070800000000001800000000060000006100000000000280000000004000000000a00000851000000005080000001004000000000006000011510000000600800000001840000000142000000000003000000000380000058400000000000e0000000005
  | 8, 19 => 0x600000000028000035040000000822000000016100000000000080000000018000000000a0000000005000002008000000000018000000000a0000000003000000908000000028400000000000a00000000060000009081800000384000000000000000000a100000000000300000008400000021a2000000054100
  | 9, 0 => 0xc000000000600000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000018000000000000000000000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 2 => checkCutEntry dom_78 roots_78 5 s ws hint
  | 3 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 4 => checkCutEntry dom_94 roots_94 7 s ws hint
  | 5 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 6 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 7 => checkCutEntry dom_63 roots_63 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_78 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
private theorem z7_480 : ∀ i, 480 ≤ i → i < 492 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 480 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 492 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)))))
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
private theorem z8_448 : ∀ i, 448 ≤ i → i < 461 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 448 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 461 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)))))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920900985600821606918943457280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100509__k11_aux

theorem PEqualNP.Outside.V_meta_100509__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900985600821606918943457280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900985600821606918943457280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100509__k11_aux.upper, PEqualNP.Outside.V_meta_100509__k11_aux.lower⟩
