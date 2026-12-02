import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126536__k11_aux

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

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0x8888444488884444888844448888444488884444888844448888444488884444
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0x7777777744444444777777774444444477777777444444447777777744444444
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xfff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f00
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x8f448f448f448f448f448f448f448f448f448f448f448f448f448f448f448f44
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xff88ff44ff88ff44ff88ff44ff88ff44ff88ff44ff88ff44ff88ff44ff88ff44
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf000fcc0f000fcc0f000fcc0f000fcc0f000fcc0f000fcc0f000fcc0f000fcc
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xff77ff77ff44ff44ff77ff77ff44ff44ff77ff77ff44ff44ff77ff77ff44ff44
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xfff0fff0fcc0fcc0fff0fff0fcc0fcc0fff0fff0fcc0fcc0fff0fff0fcc0fcc
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x8888777788884444888877778888444488887777888844448888777788884444
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf000fff0f000f000f000fff0f000f000f000fff0f000f000f000fff0f000f00
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x8f888f448f888f448f888f448f888f448f888f448f888f448f888f448f888f44
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x8f778f778f448f448f778f778f448f448f778f778f448f448f778f778f448f44
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xff88ff77ff88ff44ff88ff77ff88ff44ff88ff77ff88ff44ff88ff77ff88ff44
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf000fff0f000fcc0f000fff0f000fcc0f000fff0f000fcc0f000fff0f000fcc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x8f888f778f888f448f888f778f888f448f888f778f888f448f888f778f888f44
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_14
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (4, 6), (14, 6), (12, 8), (14, 10)]
def r1sG : List Nat := [0, 0, 4, 14, 12, 14]
def r2sG : List Nat := [2, 8, 6, 6, 8, 10]
def mpG : Nat := 0x3f
def pool6G : List Nat := [15453527343618]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154028284444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38f28
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3232d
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_14 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_14 goalM u ys) : RunD dom_14 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_14 goal_14 := by
    have h0 : isConstB dom_14 goal_14 = false := by decide +kernel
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

end S_14

theorem low_14 : Lower dom_14 roots_14 goal_14 4 := S_14.noCircuit

namespace S_19
def pairsG : List (Nat × Nat) := [(0, 2), (3, 2), (18, 2), (3, 19), (17, 19), (18, 19)]
def r1sG : List Nat := [0, 3, 18, 3, 17, 18]
def r2sG : List Nat := [2, 2, 2, 19, 19, 19]
def mpG : Nat := 0x3f
def pool6G : List Nat := [3311470248450]
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7b147c0a29373b812468194f1d57fae2
  | 4, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3000380008f0000c000ca000a0000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x669b50da26883
  | 4, 0, 0 => 0xd13
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x44ad2e68b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38e3fe07
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_19 == dom_19) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_19 roots_19 goal_19 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_19 goal_19 := by
    have h0 : isConstB dom_19 goal_19 = false := by decide +kernel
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

end S_19

theorem low_19 : Lower dom_19 roots_19 goal_19 5 := S_19.noCircuit

def isoMv_35 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_35 : Lower dom_35 roots_35 goal_35 4 :=
  lower_iso isoMv_35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14

def isoMv_44 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_44 : Lower dom_44 roots_44 goal_44 4 :=
  lower_iso isoMv_44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14

namespace S_15
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (1, 9), (3, 2), (3, 11), (4, 6), (7, 6), (14, 6), (7, 15), (12, 8), (13, 9), (14, 10), (13, 15), (14, 15)]
def r1sG : List Nat := [0, 0, 1, 3, 3, 4, 7, 14, 7, 12, 13, 14, 13, 14]
def r2sG : List Nat := [2, 8, 9, 2, 11, 6, 6, 6, 15, 8, 9, 10, 15, 15]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [7726763737602]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 30
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd8d7772eb4176dde87a2ff5e525a3a2e47242fddda4d552db2daeb8ca7ea1d2bc66d40baef729809a070b5194c51dbf80d7527a7b9564e8767e1dac6d3989675e84b51f59359c2e563491325121868131fa6da82c12e60029bc8302264c47092001c48e18391f9816bd304912e32d29094d85be06d20bb7
  | 5, 0 => 0xfd8d7772ef2c2d88db2daeb8d5ebc1269a7ddb1072cf6ba86d39896761952de6612867f557e3d3b0366ccbf5365e6ce42c89b5bf2515589322bb940816bd3049129291b90c3cc1b207006be5
  | 6, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000aaaaccccbbbbff00f0f088883333
  | 0, 1 => 0xfff0f0c0ffccfcfcc0c0f0ff0fff00ff
  | 0, 2 => 0xeeeeffaaf0a04444cc000f0055550f0f
  | 0, 3 => 0xfafa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x19ca1419ca64194d2419630479ca641b8a6468c414394c841b16641a8a64114284194c94114c8419cc04188a44188204
  | 4, 0, 1 => 0x188c0419cb141d4a64514c84194304188b44194d0468a66411808418880429a08411628419810418a204
  | 5, 0, 0 => 0xc458a0c453414622acca019ca6468c45328062285003114c83114c0578c45328c47299478114ca315ca65008a64258622994622990a3608a65
  | 5, 0, 1 => 0x623010622ccca0194d04
  | 6, 0, 0 => 0x188a64
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfa0155ca76177ffa03fe00561627
  | 0, 1 => 0xff83fc0ff63ff8a703fff05fc17f
  | 0, 2 => 0xf773fdcff02880a200000aa8c01f
  | 0, 3 => 0x3ffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc403514e7e7716fc5b1e0c440606
  | 0, 1 => 0xffdb1e0ffff9f9c7831e93bfc0e9
  | 0, 2 => 0xf7f7f16c4008e9e440e162bace1f
  | 0, 3 => 0x35f4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 25 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 25 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 25 then wireAt i else 0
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
  | 4 => 10
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf320d3cad5ebc126b3874308a87cf25c9c77ee49612867f55d53ac4457e3d3b01f3844160d2c5d97
  | 5, 0 => 0xcb5d2961c43dd8e2402082920fdaabe9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 30 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 7 := S_15.noCircuit

theorem low_27 : Lower dom_27 roots_27 goal_27 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00, 0, 8)] (by decide +kernel) (by decide +kernel) low_19

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (18, 2), (4, 6), (14, 6), (22, 6), (12, 8), (14, 10), (16, 24), (18, 26), (28, 24), (30, 26)]
def r1sG : List Nat := [0, 0, 18, 4, 14, 22, 12, 14, 16, 18, 28, 30]
def r2sG : List Nat := [2, 8, 2, 6, 6, 6, 8, 10, 24, 26, 24, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [33114701300226]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x12fb66fe
  | 4, 0 => 0xecbe9476c84f0f71c593c6b8ad69f7798dc753283bc9e208
  | 5, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0b40014002222222255550000aa88aa8955544446a802a8050505050
  | 0, 1 => 0x15401548888888d5555500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x405a44109481054415744165443104
  | 5, 0, 0 => 0x41054
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x307cd0ab4f24ef4f6fcd0cf8
  | 0, 1 => 0x32f54bff4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc7000abdf00ffff42fc2038
  | 0, 1 => 0x3d542fc2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91de11ff2458637236075bf78b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 6 := S_30.noCircuit

theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f00, 0, 8)] (by decide +kernel) (by decide +kernel) low_35

theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x444400004444, 0, 2)] (by decide +kernel) (by decide +kernel) low_44

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 2), (0, 32), (1, 33), (3, 2), (18, 2), (3, 19), (17, 19), (18, 19), (48, 32), (35, 33), (49, 33), (35, 34), (50, 34), (35, 51), (49, 51), (50, 51)]
def r1sG : List Nat := [0, 0, 1, 3, 18, 3, 17, 18, 48, 35, 49, 35, 50, 35, 49, 50]
def r2sG : List Nat := [2, 32, 33, 2, 2, 19, 19, 19, 32, 33, 33, 34, 34, 51, 51, 51]
def mpG : Nat := 0xffff
def pool6G : List Nat := [38633818161666]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 2 => 2
  | 3 => 7
  | 4 => 28
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x905be36d0cdfc845
  | 3, 0 => 0xe1be32b1d82e69f8c823cfce75080acf4b9feaf62b55b755049b1f95
  | 4, 0 => 0xf15dcd35ec4d1c66e699bededcde0887d78967f2d6f10ce6bfdf271ebd24869cb6e75c00afd44010a1339b28a0f48bed9d023a3a983bd00a937271818c28266382ae15677316d6a06af2637f6af02df4621d603f61cab86f56db41cb4de376ad3bb626921c64d09610e45b99077cdff9
  | 5, 0 => 0xdc4a32a1d90fca06a79123efa20b34f19e9958d157b2db944213af592e5ade2926366b08236823630dda68c009277e36
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000af000f000f000cf0000000f0000f000f000c000c0000f0000000ff0000000f000380008000800080000f0000000c
  | 0, 1 => 0x3000300030003000000000000ff000f000f00005000500050005f0000000c000000000000300037000700070007c000c000c000c
  | 0, 2 => 0xa000a00080008a0008000a00084000400040004f000f00080008e000e000e000ef000c000f000cb000b000b000bf000f00000000
  | 0, 3 => 0xf000a000f000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1048202
  | 3, 0, 0 => 0x4584ca151a0e0321526241ccc50990233
  | 4, 0, 0 => 0x22d0748158f42a0ea4a15014694ef4816614848a14214e148151148150942150148142f4821834214ef42a0ee46950c4
  | 4, 0, 1 => 0x820234010a13315074a150742151748162f4220e3469501481de348151642150c4815154
  | 5, 0, 0 => 0x860a83a82054050042a0e902a0ec5040a77a40a838541041c6902cd075848a83a820543100d2a0e902a0ef5
  | 6, 0, 0 => 0x815074
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6e6cfff8d5d0ffb82a2fd5d72a282a28
  | 0, 1 => 0x4547002fffd09193d5900047d5d7bab8
  | 0, 2 => 0x6e286e689090ff28fefcfff86f6fff00
  | 0, 3 => 0xfffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe6e4ffffe0e0ffff1f1fe0e0e0e01f1f
  | 0, 1 => 0x7060019ffe6191be0e000001f1ff8f9
  | 0, 2 => 0xe6e4e0e01819ffe6fefdf8f9e7e6ff06
  | 0, 3 => 0xe6e4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 25 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 25 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 25 then wireAt i else 0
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
  | 3 => 1
  | 4 => 12
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xec4d1c66
  | 4, 0 => 0xe48ad369d9ab9915cc90d529c5df4773b38cfa0daa0605f47b86ee1641107ce129c5ac2a29568b5c2860a6b426286bef
  | 5, 0 => 0xe49a92e5cc3cd03a9e4f78d69c3a66817edf20c877ee62684b5405dd4ae3d7b6459eb59a29c5ac2a18e3986409463f30
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10800a10000000184000000c0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x84d702611
  | 5, 0 => 0x6d96cb2db
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_19 roots_19 5 s ws hint
  | 1 => checkCutEntry dom_35 roots_35 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 28 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 7 := S_51.noCircuit

def isoMv_60 : List (Nat × Nat) := [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]
theorem low_60 : Lower dom_60 roots_60 goal_60 6 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (1, 9), (3, 2), (18, 2), (3, 11), (3, 19), (4, 6), (7, 6), (14, 6), (22, 6), (7, 15), (7, 23), (12, 8), (13, 9), (14, 10), (13, 15), (14, 15), (16, 24), (17, 19), (17, 25), (18, 19), (18, 26), (21, 23), (22, 23), (28, 24), (29, 25), (30, 26), (29, 31), (30, 31)]
def r1sG : List Nat := [0, 0, 1, 3, 18, 3, 3, 4, 7, 14, 22, 7, 7, 12, 13, 14, 13, 14, 16, 17, 17, 18, 18, 21, 22, 28, 29, 30, 29, 30]
def r2sG : List Nat := [2, 8, 9, 2, 2, 11, 19, 6, 6, 6, 6, 15, 23, 8, 9, 10, 15, 15, 24, 19, 25, 19, 26, 23, 23, 24, 25, 26, 31, 31]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [33114684917762]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 8
  | 5 => 67
  | 6 => 65
  | 7 => 13
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf2910479d63d562dccdc5920c6a8ca7ea8dd6f9f8aad95303c380d1a3be814e0
  | 5, 0 => 0xf617c8c6ee0c4aa9dcab9f2ed977a263d69ddd2ed64de4f4ce8c0ac7ce2645a0cb4b7dc3ca49de83c9f9e649c709517fc6b95945c5316579c51bba08c3550988c305114ec15454a7bcc62435b9d32297b2780afdb100a3dab0d40c44aa8d2146a4cd585ea106df139831c5ba8c33a7a0853f7c02832bfb81825ed3e380a2d5e27f795dad7e7dc6a178a24a9f73eaa06272ce00ec702f84756b263aa4690dbef067422934655976f961aa2ae75aee2a8957ad9d8553f9558e4b54c82147cf1ee83de7bec13d97c6873c0089b73aa731bd3a57398336ef4108301dfb692c21d82f2bd1dff524236c581a5f2cda18bf669917371abf16ac27f00f66138d0162633b
  | 5, 1 => 0xffd187defc91a437f8dd5c40
  | 6, 0 => 0xf5e18fc2f1bb96bbf14c2e50efbbfc50ec7b6f4cec4ef7f4ea34135ae109231ee05b7550ddf615bed8d3f1efd1ea9a3ccd89c22acd39c9f0ba33a998b9e3b15eb883f7f1b833ffb7b0493d5fa7b7f99da252f922a1454acb9fd341cf9bc8334f992a284c977a76a58f7434a48d14c11b8ce78f538c33a7a0887f5fa984245e13840e858a80f7dc487d809bfb7a04c1c1788001d4752947176f92c96d6f8e2f9b5e2e0e305c3817095a8865625809953c55e50f084fb7294a4f6731104ad7f59e492843f7482fa5e947dfadaf463542592eb518e4251e67732493e57c1fe940211b578f6c1949af1513195c251070a54c0d8b2f160ae759fb031214e200dfd255
  | 6, 1 => 0xffd187de
  | 7, 0 => 0xfbf04f5dea902df2974979bd92b4184b7f5dffb97dae4e1259ebe1ec599be9b22c356191258c480e14e17f6b0d59fc0a09e2bbbd
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffff33f0f0f0f0000000ccf000f000ffff3333ff00ff00888888880f0f0f0f
  | 0, 1 => 0xaaaaaaaaffff000033333333ffff00334444444400ff00ffcccccc00bbbbbbbb
  | 0, 2 => 0xfcfcfcfcc8c8c8c85454545455555555000000ffababababffff1111cccccccc
  | 0, 3 => 0xff33ff33333333ffa8a8a8a800330033ffffffccffffff00eeeeee00eeeeeeee
  | 0, 4 => 0x55445544aa88aa88aabbaabbf0f3f0f3ffff0303aaaaaa88f0f0f0fff0f5f0f5
  | 0, 5 => 0x550055fefefefeffeeffee1111111103030303ffccffccf3f3f3f3cc88cc88
  | 0, 6 => 0x5050505ffffffaafafafafaffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x302181408624b40c604a408624841c2181408604540c210140c20404
  | 5, 0, 0 => 0xc210f354308f3405086409514e08420d538220d014708640f53825d63d4e08404d538204d014e08641550864144d421903c55382190495108640f538218b35400c21814
  | 5, 0, 1 => 0x6da08605421903de56821902d4e08674d5382181714308620d56c21893d5a086408538640b295a08650d50c218135431903ca5386408294e19434a50866503d4219824f5
  | 5, 0, 2 => 0x38250d014e0a440f538604d29421893cd58c21903d5a08642256828503d470863cd5086409054e0a040f50863cd4d4e08640850c21905142190053539f086054c08640f5
  | 5, 0, 3 => 0x3821909d43086401568218835428503d353821102d4e0902c050c63cd295a08604d538620d294308440f50c240f014e0844085382408014e08698d5382190954e08450d5
  | 5, 0, 4 => 0xe08620d50c2190214308650d5
  | 6, 0, 0 => 0xe19004a538211840f63826103c0600219024f538219020f63821903ec60021903d353821903eb63aa0864146382a4640f6382190a0f639f08640f66da08640f63825c63cd60030863cd53821903dc6
  | 6, 0, 1 => 0x39f0863cd63821983cd63b00863cd63821903ef63825c641d638219050d6382b8640f601a0863cd500e18f34a56821903cd601a08640153aa08642663ad08640f600e084414500e090500538640f34a6
  | 6, 0, 2 => 0xe084401500e09004056821903d363825f140f63821883cd638219058f6382c463cd600e08640b53aa0863cd600ea82181500308640f53825c64146382a463cd600e086408500e08650d53aa0864016
  | 6, 0, 3 => 0x3825c6401601a086414500e08604d50c21903cd638219020d63821903f3668219840f6c9a08640f600e19050a538219004d63866103ca668219024f600e0843cd500e08f34053821103cd638240f3406
  | 6, 0, 4 => 0xe08620d5
  | 7, 0, 0 => 0x1a08640f500e1903ca53825c640f600e0863cd53821903cd600e086401500e08440f500e0903c05382c4640f63aa08640f600e086414538219840f63b008640f6
  | 8, 0, 0 => 0xe08640f5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff9a5ff83ff80000065a3e03e200fff5925fe03e200000065a007c007f
  | 0, 1 => 0x526565b3ffc04105a75821fffc0497a58a18401fc1dffa58a184169d79ef
  | 0, 2 => 0xff8fffe29029f68ad8a9a42b66a693000067bd49d596ffff0924e9629f78
  | 0, 3 => 0xfa7f8a1d69d79ef520565a009c0087fffffde3fffe610f7ef1843dfbdf7c
  | 0, 4 => 0xad8a98414015968527567bff9fff87fff0105d4995968fe0fffbffe7ff93
  | 0, 5 => 0x590124fffbfffcffeffdf020420830070001ff63ff78fe7ffe1e8029b68
  | 0, 6 => 0x190004ffffff7cfe6fffb3e9bfb6c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffe19b1831f8000001e670030800fff1c11be57e826c6ac6180e7ce07f
  | 0, 1 => 0xd6ed6193ffc10401851801bffc104021021e641a817d9e7ae61837bf7866
  | 0, 2 => 0xe7ae7fe71ab1fe021021e64a44a79b00001e677bf7866fff0c10b9eb9ff9
  | 0, 3 => 0xf95fa098614679fc6ac61800000000ffffffffffff866f7ef6193dfbdffd
  | 0, 4 => 0x29129e6f5bb5864d6ed61931831f80fff1c11b5bb5864c60c7e671831f99
  | 0, 5 => 0x1e67dfbdffdfffffffc20420021851801bfffffffde5dfe1b9eb9860
  | 0, 6 => 0x2912806fffff866d6ed7f93ffff866
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 52 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 52 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 52 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 52 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 5
  | 5 => 177
  | 6 => 257
  | 7 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x8bee737e889a56871b087a9419a5d21e0162633b
  | 5, 0 => 0x5503cf795493a5435211a7df5009f51d500622c14faf070a4e18b1994d899f874d39a74d4c50c4f54bcd83dc4ac22086488542c2469e2b384310083442c00ffa41d7ccde41849b8f3ffe05403f4a59033b0825803983f2523759a6f03639448d33f0837b31d2e23a30cddae53093e28f306ff6c02cd202a52c91409a2c801e3b2c4148602a7929102a2c26ff28febe8f26025b47220686e821394f362107c4a21f16380d1dc22f691d85073f1d72372f1cb82c3b1b6a2c871b311f2f1ae126f516a6c2e414e17f6b11af383e10bb40040c3ac9150ac1b009098f9d3308beeedb08bc6530086c6cf6083a5e550767b34305b81963033350e5031214e200b739ce
  | 5, 1 => 0xaa63d97aaa13e140a91a4bfda84bc1f0a6d1576fa618f7caa3e3d47fa29f465da1ddfb08a0a3477b9fef96899f9f9e4f9bc8334f9960b1369903b80f98b3bfd5977a76a5970c960a955e0f41950e170794d72f749345f7b792b4184b91cb8d369063789c901380628f7434a48651d5e683fdedd683adf59c821ec340810aec3880baf3fe7ffc9fb27dae4e127bd83e937a1d640379cd6bc976f70c6475611ce67526711e74548df57340a90972cbd44570e143926f5060256f4ea54c6875372265b0c45f63f3ec2f63adad9762f46c8a628f69c0623f7186616bb2da6020a6e560016aec5f698f5b5f1997215c2241f15c0f2bf259ebe1ec599be9b257d43247
  | 5, 2 => 0xfbf04f5df926e1dcf763577ef753d83ef333b5c6f14c2e50f11341e9f00ddb61ec00a08eea902df2e7b2e3e4e68d1dd0e51475a5e4bcd0e0e46cd8a6e2ec858ae1c6850fde2deb8ddc6c14dfdc0d77b0dc01b693db59c1c8d9e1c4d2d8b7cce8d7313699d3b4543ad2502084d200284accc0bad6cbeb4a79caef5cd6c9061393c7d33d9fc7ba54a7c4dbfa99c40533fec29b644fbd358ca0ba1dd480b9cddc46b6e58040b2e59a62b29d5de0b1521169b03da3ceafbde588ae8e567cae667b6fab97b5c9
  | 6, 0 => 0x39fbe7e939a98732377f2b0436c5f93c3676010234ade1b2346fb8d33414ebf13376a2e0333377313326aaa63216e1eb30b117c62e71161b2d994d782d8b7e212d87391b2d2c60c42c56ab272c4f21532b00d0ed29bbdef927b9bfe12565d7d12515df9722f1cff8227960cb2200a8ef21c99be521c6893b1f16380d1e754a051e69702e1e3bac671e2551cb1b2ce852162a946a151f25271463a74f13f52d3d12b3f5a8118ae2df116b790410ad4cad105d54730ca0bf240c5ebf7409c4ccf50974d4bb0963a5f50953e59e090f78e1090f6918083a5e550728aace06271e19042f0bce03732ac503254368029803a602665f5e019d2ee6018890e0004cc024
  | 6, 1 => 0x7a260b4f770f4e3f75ff193a75c4b54d7423910d7308fdf9712a8d656f86756e6f5c38666f367d346e28a4d16d5a53076bf2120f6be43cfb6ad94e7569f37477687ad1c267a584b9670b0b7066bb13366643e4946519ecaa648bc13a62c36fa262446dd56061f1ed6011f9b35d9269495b4f406c5b0569355ab570fb5a1b28fc58ff8fbe58c2679458af9784584d6a3b579c512c573d8064564c93565606e488558dcebd53d5a2c953b9c92352b9fb64522a38b65193853b4f6aa5084c67d2ee4c17dab44975830c47bdfd5c44b8659c44686d62431deb01428d03544244d7424237b62b4188c1e541011a4f3f63e2d23f47ba243e4f75373b1e5a1b3ac89b31
  | 6, 2 => 0xc13b0927bfe4b3a3bce62531bcd21682baa62ab4ba91efa4b9ac9224b799c159b762f0afb534a195b4e4a95bb1ed5575b066581eaf19960bade2fa2fabc93a66aa9dcc29aa4f73efaa244f2ba9e72701a9d456f1a8c42078a84eabcda2ce3168a25fa3a0a18c6593a0bb6216a096d74e9ff48b659ee863539eb86ca49dccca159d7cd1db9d5a4f72989ce8d795f1bcf5957984ac95464249943d07ff93cd9f949398e02492a2669991c7c61d90412fce8f9570a78f5b40ab8c461a4b8bf7695e8acd779686981ddb863508a88508766b82dce69480abcf997f95d5887f5dffb97f482aa17f2d989a7d7561ab7cfbddfb7cc1fbe47cab4ef27c6dced07aa7b016
  | 6, 3 => 0xffae031bfed8b612fe82795bfd09d6a6fc65aecbf9818a2df93d6d4cf7af5776f72b4324f4642a65f4586a05f414f67ff414322bf2389a8ef1e8a254f1063df3ef4bcd50eef18982eea19148ee22fab7ed2257f0eba9b53be9a3dbc4e781e6fce7436f0ae6bcd30de5e78604e5a139cfe5514195e4063d6fe2ec858ae20eb7c4e165ef3bde17f42addad7359dc6c9a6dd96ae784d8a342a5d8534a6bd8344ba8d6950074d55cb1a2d4affca1d4201d1ed4007e40d33acc35d21f239cd1cf2b62d080abebcf966cf8ceef2316ce39eca0cde6bb51cba2ea2ccb3a316acaea9644caaaf466ca5afc2cca3a6bcec9ea7394c76a4542c522e6d0c4ba6a74c18f363b
  | 6, 4 => 0xffbd0d8e
  | 7, 0 => 0xe39fa026e269044ad5d7a2ceceef2316c3e14ac6b98e8086b762f0afb41bdfa3aacb8ff0a78f08149dcd98c68fd54a876f4ea54c62f72036569c8b90564c935634b0cb8f21a8620b202fbf561f16380d1e29e5df090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x42060021040000030800000e1018010a40200018408a0011008000610362880402000284098a01100800811000880c40240038805900310080806201030144020000840800000008080e201001082044103880400050803204020120014402000000000020081800021000000c202001004088003100b4402200
  | 1 => 0x42881800811010019220600314404002088080085101000142060000840400640808000a101000802020030440400000012140620142880402410188058a03100b2002201010144020603880590209009040a20100000007003148050a01100800c9100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1000
  | 5, 0 => 0x38e5950944d235140f0c538e34c2c610a1092071850840c2
  | 5, 1 => 0x60479309d8481e02c97c279d68115c69b19a14264c602397
  | 5, 2 => 0x2da4849648cc6823a034d35888e34244f2422d65a03113c0
  | 5, 3 => 0x69a35aa560170c4a2719269a5040824c29972070c108274b
  | 5, 4 => 0x4930ad62641f242082b1a3942d23a339e76ba9f14151a997
  | 5, 5 => 0xd80d3a611a719997b60a270da
  | 6, 0 => 0xdac0319c0f2be06b1c2f8edb6f1ad8c636fb831adb6db46
  | 6, 1 => 0x53662db6dbc6dcddc6d9cc750833741230edb461461b3371
  | 6, 2 => 0xc72c0d8c3c03bc6d63b468df7c312db636a0bedbe334319c
  | 6, 3 => 0xdc91b6b5cb5e8ddb721a3b461828e37321ad8edb7571e76e
  | 6, 4 => 0xc321868c48043860f11b31b01adc9c2637031adb46bdae2d
  | 6, 5 => 0xe2d723e367edc85143d1c72db6fc72c0d106d4ddf20ee771
  | 6, 6 => 0x8ede46cadb720edb467ad8e3d03723bf2623c70618b6d3af
  | 6, 7 => 0x18e8200b38edb718c6c1e76d1b1c0d2497348edb71c060cd
  | 6, 8 => 0x30
  | 7, 0 => 0x34d36d8cd18d34db4d34d8e318618d36d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 1 => checkCutEntry dom_15 roots_15 7 s ws hint
  | 2 => checkCutEntry dom_19 roots_19 5 s ws hint
  | 3 => checkCutEntry dom_27 roots_27 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 67 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 67 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 65 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 65 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 13 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (0, 32), (1, 9), (1, 33), (3, 2), (3, 11), (4, 6), (4, 36), (5, 37), (7, 6), (14, 6), (7, 15), (12, 8), (13, 9), (14, 10), (13, 15), (14, 15), (35, 33), (35, 34), (35, 43), (44, 36), (39, 37), (45, 37), (39, 38), (46, 38), (39, 47), (44, 40), (45, 41), (46, 42), (45, 47), (46, 47)]
def r1sG : List Nat := [0, 0, 0, 1, 1, 3, 3, 4, 4, 5, 7, 14, 7, 12, 13, 14, 13, 14, 35, 35, 35, 44, 39, 45, 39, 46, 39, 44, 45, 46, 45, 46]
def r2sG : List Nat := [2, 8, 32, 9, 33, 2, 11, 6, 36, 37, 6, 6, 15, 8, 9, 10, 15, 15, 33, 34, 43, 36, 37, 37, 38, 38, 47, 40, 41, 42, 47, 47]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [5690949829128]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 5
  | 4 => 57
  | 5 => 238
  | 6 => 167
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdc47c04cc62ffc97b45550fa865c1d164dec067a
  | 4, 0 => 0xf8ddbae1f791aa8bf5c3e367f32f209ef3268b1cee76132acc49f1a8c82fefd5c50c7240c21d5b6cc1c3fa0ebce9cda6b75dc2a0b6e27582b4404de7b1bf78a4af60f1afaddb448da71c27799c3bda18963cc7b1956da27a9173bd709125b7098458c7918345cd32779933d9710a8f816c4f55c46973d49a61a52e665d13d4ba56abe3185269ad5c50892c3850595ebb4c4d02a14c01bbba4458461a3ee1ce7e3e4638303bea8367386aaac1368fde312fa64d742d95fed3293e5bd2262125e3233f496b17bc7beb179cdba7158c8d061402a44c1134ea050f19843e0f00aa92071493db
  | 5, 0 => 0x4bfc22cd4b5b4b514a5e25104a2bc9ec4a2496634796772546443aa9462cb40643f6336e40385a923e6b77ad3e56338c3d11e3c83ba04c2739e72de239d068f0386450d2385af61b38570b7d38312f9e35385a8531f304792cca1d522cb7b7792a2de13a299040e928f6075d2838446926b1d8ce24fa5374241c68ee20feb93e1f5c95901d8e9c481b951b0b1b92d3a41b64ce531b205ed41a54bfdf18fcc35f1844713e177657c41732911e1726aaa616e96b4a16c3b206153a3d9b1426294913ecce3d1294d1bd1265ac17112f477a110e66220d56a1dc0b871e880985cd8207adea40078830fc05a7afd80589e1b9038961d7016b86410145f89e01203f5a
  | 5, 1 => 0x81cd02337fad61757d9d12d47d67b6d87c70bd9a7a2af5e079d81b2479456fd3773bdf0c76e27dae756fb46174f6e741748c9cb872e698a07208514671a317e7718bfa72705073216f57879a6f0739fc6ed965846ec688d96e8ef59f6d11d55a6c7c46406a9c9a1a68bf73a2688b6ab86813567f677d4d6966ddfc446434a8786369aade62f9c82d62df8fc06247a64461df72e5611226aa5fa230595f9fe8f25f9de47a5e495eb15dd469355c6f85395b8d1dd25b3fa66c5b3710ea5aaf8fe05999a61a5983f2985935f2d858333e97573bf77356ab841b568698f8565e0ced531c00f64fa4b7e54f8eddfb4f73db9c4eeeb1474e445a544df353e24d33b3b1
  | 5, 2 => 0xc9a9615ec6536da5c5245a88c51e9ac5c43807dec3ac951dc3943823c2a2362bc0734fb0c0156c2abeff3a00bebc68e6bd2c4681bc33177bbb7766eeb99cb93cb899b206b70a2e66b56709e3b45d886fb44752ddb2253edab1ef0574b11eeaa8b076c7b5b0631f81b014f039af4051f8aeffca5facb02e2bac3be5e4abbd4d38ab8713d2ab49f3bba84da43ea601c7a3a5d3f442a50bd1d3a23cbf55a1279e779ea3e0319d520c429ced3bc29c3bda189abfacd596c6469995ab4edd946677cf9257529692516fa291e3d45891e18cf190e5a93b905e54f78f1793398e31abb18dbf96b98d814a6b8a74e2968a40ad5189b2845286ea4c838432684b826348da
  | 5, 3 => 0xff20e38bfd7e2848f984433ef8f81847f47034cff44de0cdf400521eee438d4cede5ef2bed892e61eb3eb804eadb5605e8bd0804e7ea1009e69f2c6ee620cbece5ea4f96e534b3c5e4c4d114e3608ea7e3246524e23dd58fe11a409de0ed3e26e061e0a5e00f53a0deccc223de5cdf72dd6e7fbadd5826b9db3fa983d98186fad85dcd0bd82c6218d6f03517d4ded9ead460b7d4d45fdb92d38834f7d3199558d2cfb92dd18d0444d16cd874ce46c5f2cd3c6ef5ccbb5f47
  | 6, 0 => 0x5ec168625dd3d970585976c055ae571555241fa452708fe2522bbfd4520bbf6251ca4069515ca51f515a5db84f36a8fa4dccdb544cfa1b324c7768a74a4e5b5d49edb35d4775d636476ff3424617139e460f7705443616d93adc66a73950ebeb35ad773a3321440531b9e72c315a125c30db26713029c4c72f9f757d2ba0e59d2a8e38012a156ae126aa7e122538f3fb23f7e92423ad793f1e8492181d0bb3ba1be856001bd883b61a35c4a818d172881825760717fe1360176629e416b4c83a15d6ddb414bc681a13cdd30611a15e770f49110e0e5476780dbd2b1b0bde243f09dfeacd09c790d608e11f6c0641460f04c33b85035bd33d0352024a0311d782
  | 6, 1 => 0xcaf0158ec90b51ddc8a5e75ac68e8239c6197f3cc6174aa0c275257cc1b7511fb7e37ecfb784616ab6f3b1b4b603d9b0b4931f91accde736aa5426cca8d0f915a892be35a848e060a835d8cba7a8cba9a67bfd7ba617fd35a4f082bfa2d95f6ea1e0eebea063b8f79d0893a99b78b5e798fa57c1975c592f96a6f38c958f6af29292661f928d035a8a2428ec89bd03a7897f3b7488a6b89786ea4c8386e3004085925003840be4687fec20777c8fff5c7b86ccb67b34c34d78fd1a2077c0b9cb756727aa7533efca744376e4741dbda073774c1c71f6c4627167d63b6f4ee3266dfce96c6affe4996743c27a643bcb12626ee82d60e36d7160dbd0d86068775b
  | 6, 2 => 0xff4a4d8cfd31b98dfa8c0fccf7dda331f4241e2af389fb4ded0bdcb1ec42ee19eb07a135e9dd8801e8457dafe62aa995e1e8a0f2e18c73e5deaec489dd076d0fdb97fcc7daf71e6edacf5d0ed99c8040d8fe9e6cd8bda17ad73226bed6ef288bd69f7b6dd628af5ad51358c8d3843bbcd2ad1fe8d1e22b2cd08736e9d08351f3cfc0bdb8cf73437fcd6708c2ccb19334cc452e46cc33711ecb17515e
  | 7, 0 => 0xec19ac9ce2354b11ddfd62dfdb303c9fd0d157b6cec1e1d5cb56f506c859f033bcaa8a54a7be4e769836724196aaf7858151f4be7bde9db267219c70578aea25499cf9b34384b52f3f42ac8c3c08d02314de6d040bf0396e058fe465058847cc
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0ff0000f0ff00ff000000ccffff0000ffccf8000000f800888800008888ff000000ff00f0f00000f0f0777700007744
  | 0, 1 => 0x3333f0000000f00000ff000000ff88880000bbbbf0f00000f0c0ffff0000cccc8f8800008f888888000088bb
  | 0, 2 => 0xcccc0000cccc000000000033fff00000fff0ffff0000fcccbbbb0000bbbb3333000033000f0f00000f0ff8f80000f8f8
  | 0, 3 => 0xf0c00000f0c0ffcc0000ffccaaaa0000aaaa777700007777f0a00000f0a0ffff00000000aa550000aa55ffff0000ff00
  | 0, 4 => 0x777700004444c3c30000c3c3f0000000f0fff0f00000f000f8880000f888ffff0000fcfcf0f00000c0c0ff000000cc00
  | 0, 5 => 0x707000007078f8f00008f8ff0800000f080a5a50000a5a5cc330000cc33ff000000ff330f0000000f00ffff000000cc
  | 0, 6 => 0xffaa0000ffaaaa880000aa88f0fa0000f0faf0f00000f0ff0000000000ff5555000055554444000044440fff00000fff
  | 0, 7 => 0xffff0000f000a8a80000a8a8ffee0000ffeeaaaa0000aa88000000000ffff0f30000f0f3ddcc0000ddcc333300003333
  | 0, 8 => 0xffff000088880000000033ffa0a00000a0a0050500000505aaaa00008888fafa0000fafa555500004444ffff00005500
  | 0, 9 => 0xaa000000aa00005500000055f0f50000f0f5ffff0000ffaaaaaa0000aa00eeee0000eeee0f0f00000f00fccc0000fccc
  | 0, 10 => 0x545400005454003300000033fcfc0000fcfc554400005544aabb0000aabbc0c00000c0c0030300000303baba0000baba
  | 0, 11 => 0xf0a00000f0affff0000ff88ffff00003300a8880000a888aaaa0000bbbbffff0000eeeebbaa0000bbaaff880000ff88
  | 0, 12 => 0xabab0000abab00cc000000cccccc0000cc00cccc0000ccff0f0c00000f0c000000003f3ff0fc0000f0fccc000000cc00
  | 0, 13 => 0xfffa0000fffa330000003300faaa0000faaafffc0000fffc0a0a00000a0a303000003030fefe0000fefeffff00000c0c
  | 0, 14 => 0xffff0000fff0ffff0000cc0000aa000000aa505000005050ffff0000c0c00c0c00000c0c550000005500ffff0000aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x281093040441870618c284066080803
  | 4, 0, 0 => 0x3010b83404041964140808c40a0819140a0880340a087034145470342808703404049924140c88d4144018d4040460f4143818d4040418640404603414085834
  | 4, 0, 1 => 0xa8008340a08f834347820341404e0d40e5ce864020c68f41408e114140871c4040c88f414083834044018f41408d834043818f43408b8940a0418d43404b994
  | 4, 0, 2 => 0x14081a940a0858341408f834500418d414080a74340931d4020c68640494b9d40a0920340404e0f40a080834280808341408203414091834440908340a0809c4
  | 4, 0, 3 => 0x404b8c414081b0414081af4141c18d414097034140968343408bac4340559d454080834
  | 5, 0, 0 => 0x347810e06a6810e2e4d4d02745cea9a0405cb25300871d70a29b82020d4d023e5db29a6a5ce8d53408bb122a08b9d223d45020e5cea82685ceb351404bb21aa2811b2e754d021c5d8a821c5ce8f5
  | 5, 0, 1 => 0x300921764a6810370454d022ec982850404bb2534f410106a601012ef14d1e040c8a9a045c9915347811006a6011d70454d072ec86a9a04381b853404bb11aa04b9d1a3d41012e75da82025d9335
  | 5, 0, 2 => 0xa800973aa2811706454c02025db2c00404bb253438bb21aa2810e2e0d4d0106e06a85047cb9d53408b8352a68f0106354282025de29a025c98d53004eb81aa6811f2e0d5f82025c1a980404bbe5
  | 5, 0, 3 => 0x3408bc588a501012e7545022f0c8a8530080835345471764a2809706355102425cea850404bb65140871786a2811d0645450284041a82025d90f5140809782a68bb222354c02025ce28a0438e835
  | 5, 0, 4 => 0x1404bc31aa6811370454d021d281a82025c1b353408f9d70a601173b254d025a5c1abf0404eb85340871370a681481c0d4d022e757a8a027418d58e7810106a6010164e14502020c6a82025cec65
  | 5, 0, 5 => 0x300921706a141242e75451504041a9a3c08f83534080d070a680979f394d022e0d82850404b835340a50322a6814d2e754d022e0d7a9a0475c2950490b9d66a6839706354d022eb81acc0404bcb5
  | 5, 0, 6 => 0x140aa8106a6811b2ec94d102e746a9a3c0809c534065031aa681012f51400a04381a3f0438bb255004b9d1aa2811d70454d0126e06a9a0404bd35340a91da2a141013a0d40973a34328a0438eb85
  | 5, 0, 7 => 0x156010106a68b8322354d102e0c6a9a0404bd75300809762aa81012e7545013ae06a9a1c5c18d51408b9d52a1410b2e754d02020eb28014081914340839764a00502200d05023e5cea850404bc35
  | 5, 0, 8 => 0x140900106a6010106e14d023ae182850404eb850404b9d24b1c10e2e754c1e04041a9a2a38b835300809726a6839d703541013ae19a82027418f534080d970a68f02020d400a020c6a02025c18f5
  | 5, 0, 9 => 0x3438eb81ab68502020d45072e746ac7025ce8d534087177cb1c1170645410e2e75da98045d91158e0871706a14502020d429e04041a800a080834300871764b1c1173a454c024875c282025e18f5
  | 5, 0, 10 => 0x340839706a681173b7d6f02025cea9a046cb8358e04b831aa2810106454d1d70446abf0438b835ba0809d70a600976435450220041a9a0438bdc50404bdb1ea281173ac14d022ef88a8a04047035
  | 5, 0, 11 => 0x28101388287173a354d022e708a9ac25ce8d50404b9d0cb781012e0d4d022ed88a9a05200835345471d70a28101063d4002020c7a1a0438b9c534087176ca2810b2e754d012ef86a9a0380ed65
  | 5, 0, 12 => 0x14547173aa6813270454a021c5cea9a045cee350438b9d66a601102e754c0203281a9a025ce0d5442810106a6810e64e14d012ed86a8a0404bdb50404eb824a6010126e141012e77128a2e7488d5
  | 5, 0, 13 => 0x3408d9d70a6811764a542820394ea98045c19150a08b9d22afc10e3ae14c02205c1a8a3c0808350a780e03aa6811f2ec94101c85ceabf0404bb25300871706a1410e2e75450202841a822e748b35
  | 5, 0, 14 => 0xc02685cea9a0410b835340919706ba01173a454c012e0c6a8a045d91150a04b9d1aa681012f9d45021c5d9282025ce96534091973aa681073ae14d0164e06a9a020c6e65
  | 6, 0, 0 => 0xfc1012e754d02945ce916340808e2e0d80470404b835006811d70454d021d28b9d600601012ec94d02aa04eb8634088012e758d37025ce8d6006810e3ae14d1e0404bb26340a40e2e7580470404b9d5340b4812e758502025ce8d6
  | 6, 0, 1 => 0x34080973b59800a045ce915140aa812e758d028438b9d634065173a35800a0438b9d5006809d70354c02025ce83600681173aa54d020275c6a634080970645801a0404bbe534088012e0d85150404b9d6347811f2e75801a047cb9d5
  | 6, 0, 2 => 0x80973acd45024004b9d630080973ae1801a04059385340808e3ae18c1e0404b9d635080973a35800a025ce8d535b01012e758d022e748eb600681012e714d370404bb2634781012ed9801a0404bb6500681422f154d02845ce916
  | 6, 0, 3 => 0x340aa973a458d021c5ceb26340aa8e2e758c02025cecb600601242e75428a0404b9d634781013a0d829e0404b9d600601012e0d401a045ceb0500141012e754d02025cece6340b6812e75801a0e5ce8d5340809d70458d1e0404b836
  | 6, 0, 4 => 0x34dc1012e0d8502025ce8f600681012ec54002025ce8f53404b9d64358d02025d90d60068b9d22354c370404b9d635540973a35801a1c5ce8d514080973a458d022e759116340a1012ec9800a0404bb25140808e2e75ad0a0404b9d6
  | 6, 0, 5 => 0x6810e2ec945020284b9d6006810106e14d6f0404b9d630080ca2e75910a0404b9d60068f02020d4d150404bb2600681012e4d40180404eb850068a8e2e754d1e0404eb860068155a4754d020275c6e60069b812f3d4d029004b9d6
  | 6, 0, 6 => 0x340809765c58d022e741916006809764354d370404eb86340a1012e0d801a046cb9d500281012e0d403f0438b9d534087173a0d8c028404b9d63404b9d1b998c02025f29d600681176445451e0404b9d601c01012e754d02aa04bb26
  | 6, 0, 7 => 0x34541012e0d8d1e0438b9d6340809765d180730404b9d5006810126e14d022e748f2614dc1012e75a6180404b9d634080973b458d012e7418d600281012f0d4d02025c18d634080973b11800a0404e83500681072e754d02aa04bbe6
  | 6, 0, 8 => 0x601173a45401a0438b8353408097644580760404b9d5300aa812e758d022e75c11634dc11b2e7580180438b9d534f41012e758d020238bb2634781173a458d012e746f5600681102e754d021c5ceb860068101940d401a3c0701d5
  | 6, 0, 9 => 0x6809706354d02ab08b9d635601012e0d8d020275c0d600600973a354d012e75c0d60000502020d0d1e025ce8d6006811706454d580404b9d600681102e0d4d02da38b9d6340aa812e0d8c02025ceb26340a1013ae1800a0404eb85
  | 6, 0, 10 => 0x2980404b9d634541013ae18d37045ce91630080973acd8d370438b9d6140a1012e75bb980404b9d6
  | 7, 0, 0 => 0x34541012e758d02025ce8d6340a1012e75800a0404b9d534080ca2e75801a0404eb8534dc1012e758d02025f01d600681012e0d40180404b9d534080973ae18d1e0404b9d634080973a0d8d02025ce91600681012ec94d020238b9d6
  | 7, 0, 1 => 0x3408097a4758d02025cecf600680973a354d02025cec5634080973ac9801a045ce915340aa812e75801a0438b9d5
  | 8, 0, 0 => 0x1a0404b9d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffff055c1460fffffc60faa3e800055c1460faa3e800ffe3ff80faa3e800
  | 0, 1 => 0x1639ffaa3e800055c17ff055d77ffffe3fc00fffe9c60055c1460055c17ff
  | 0, 2 => 0xa75e9c600000039fffe3ff80fffffc605dfd77ff58a16000001c007fffffffe0
  | 0, 3 => 0xffe3fc00fffffc6055dd5678faa3eb9fffe3fe00fffc000050814187ffffe800
  | 0, 4 => 0xfaa28800a7429c1ffaa3ffffffe3e800fffffc60ffffffe0ffe29c00faa28800
  | 0, 5 => 0x1f055c147fffe3fc0055c15607a2028b9ffaa3eb9f00000000fffc1460
  | 0, 6 => 0xfffffe7855dd5460fffffff8ffe3ffff000017ffaa22a987a2028800055c17ff
  | 0, 7 => 0xffffe80055dd5660fffffe7855dd5460000017ffffe3ff9faf7ebc6058a1639f
  | 0, 8 => 0xfffc1460000177ff55c156000000000755dc1460fffffff8aa228800fffea800
  | 0, 9 => 0x5081400000000187ffe3ff87fffffe7855dd4000f7dfde78001c0000fffffc60
  | 0, 10 => 0xaa22a9800000039fffffffe0aa22a80055dd57ffa7429c000000001f5dfd77f8
  | 0, 11 => 0x1c0078fffffc60fffd600055dd546055dd77ffffffde785dfd7678fffffc60
  | 0, 12 => 0x55dd567f055c1460a75e8800a75e9fff001c0060000163ffffffffe0a2028800
  | 0, 13 => 0xfffffff858a16000fffffe78ffffffe0001c007858a16380fffffff8fffc0060
  | 0, 14 => 0xffffff80fffe8800055c1678aa22a980fffe9c00001c0060aa22a800fffd4000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc7ef1fb503ec0fb5ffffffffc4131040c4131040fc13f04ac7e31f803becefbf
  | 0, 1 => 0x600ac403100003ec0fb5c413704ac7e31f80ffff9ff5fc13f04ac4131040
  | 0, 2 => 0xe71b9ce100000000fff3ffcaffff9ff5dcf7735e18e4631e381ce07fc7f31fc0
  | 0, 3 => 0xc7031c80ff1bfcebd4d752583becefbfc4c31200fffc0314d73b5dedfffff35e
  | 0, 4 => 0x3bec8fb5df077c9ec4031ca1c7e31300c4131040ffff9ff5c7e31f80fc139040
  | 0, 5 => 0x380ce03ffc1ff07fc4031000eccbb227e4f79354fc13f04a3810e04afffc0fb5
  | 0, 6 => 0xfcd7f25ad4135048c7e71f90c7e31fa100000ca12b28ada723088ca13bfcefff
  | 0, 7 => 0xffff1314c4d31240ffdffefbd4d752580000ecebc7e71f94ef1bbce318e4631e
  | 0, 8 => 0xffff135400006cabc4c312002808a027d4d71250d7f75fd82b288da5fffca316
  | 0, 9 => 0xd413504803280da5c7eb1fa5fffff35ed4d75258f7dfdef9381ce05ee71b9ce1
  | 0, 10 => 0x23288da100e40314e7fb9fe12b08aca3d4f7535cc7031c801804601ed4f75358
  | 0, 11 => 0x3814e05afffff35efffc631ec4131040d4d7725affffdffddcd7725afc13f04a
  | 0, 12 => 0xdcd7725e03080ca1e71b9040e71b9ce13818e06b0000e06bc7eb1fa1e4139040
  | 0, 13 => 0xfff7ffda1800600ad4d75258fffbffeb1014405800e00300f7ffdff9fffc8375
  | 0, 14 => 0xffffffdeffff935400c4021003200d80ffff1f94201880612800a002ffff535c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 120 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 120 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 120 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 120 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 11
  | 5 => 284
  | 6 => 289
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfca9bdece18c73e5beff3a00b3e20be38432684b77702f5c74f6e7416e8ef59f5b0386192da4f82d1b834ad0
  | 5, 0 => 0x3328098331276d6530b0a52a308ecb703029c4c72d2599882bdc145a2a1166e829f51169284267f728051c4027f0917b27a6c79427764829266ada6a25088b8e24e27e4924159cb623b08f0e23a9754623a48d6c22f9c6fe223dd03e216d08481ee5d9171ee20ef01e8aa6a41e2cc11c1e0a5f821ca101391c3786351bf291b11be856001b8af34b1b7e4da71ab9905f1a720e0c19a50bc118d1728818a941be186b468a171b592b16b4c83a164522a2159a880114baa2bf14519ebd137eea951261b5ef120354e811a15e770fc2e3f10f8615460d38c26d0c678d7c091e23a408eed5630715b17206bde07605ff9bda058fe46505395f5b04048be200655deb
  | 5, 1 => 0x6f130c416e46a12a6d7b1e896acfd23f6a51b029693590696934769f690cd525687dcc24682df6cd666b8e206569ad8264d33bad64ba43ba6437be476215da8260df69785e81c4ba5d8d95d95a6b8fb259f8f5955989ebd55958a1c15900d0c558f275c358771c2f5819d31857063b51552761e8539103f3528a842152288db0515a5db850bb5752502bc1974ff66aaf4f5381c74d2f74d04cfa1b324cf185b04c74ffcf499cf9b348bdf19b487265d748410dbe465417d645bf42a2457f53d445441ba344363c4043e302764384b52f41fe833640ad272b3e46d3fc3e280bf13b576e79394ce7f238821eb738346ab637ccbc33371896cc364aa77a35eaf8f7
  | 5, 2 => 0xa6ff5e77a674ab1fa617fd35a55af8a8a4f082bfa4ec7ec6a3305fe9a2fb8332a2d95f6ea16a9caaa148ee099f4bceb49e105a449be783459bb53fb496ea092096d4960296aaf785954fc74a94ead4af9437d5e293fbddea93df369c924eb20890e0194e90c6f8259082151d8fc078538f6cddfe8d0d70388b7d4dd38b3f08dd8b0395bb8af2fe898a78483a8a612d2489cc57f0886a507d863fdb648592500383b4136c8393d09e82bcaec58165420b812a60d67f9aff607bde9db27b25ac1a79fb0cd379951cf179155d7977b94d2e77110cd477065d2274bdba78744376e47424fb94732d2b4f7283540e72411665723f1b1a70b0f4007026a4b66f6c0a7c
  | 5, 3 => 0xddfd62dfdc867b60daf71e6ed9e848a3d95cdc98d72e22c5d6da55c2d5bdf369d55da689d4d40d73d450a32cd44c9f33d3cd8da1d3449814d24569e3d08736e9d01309cbcfd82637cf96fff0cec1e1d5ce4803d2cdd988accdbdb488cd9ab2e1cd944929cd16a165ccb19334caa5aecfc859f033c6197f3cc5880267c3140be7c2c3b91cc2b2f67ec16191f5bfe9a7acbe8e4a66bca2d123ba06950bb9844959b95abca0b87cd21ab84cf1a5b832b54cb7609725b6efb193b4d30745b4caa61db4a4ecd9b4505e97b2816d82b2213450b1e50003b1c9b71eaf1d1c46ae4543ebada427eaad675019acf24c17aac41488aa5fccf8aa5426ccaa2b9743a9415110
  | 5, 4 => 0xffd7ecf4ff13b545fdbfef91fc8a108efc0ee5b3fbd99af9f9be4bf0f7ca140af77ae0edf4029985ef7ae42aef70f978ef389d0eef1af435ef0954bded737a77ec93a7c3eb8d48c3eb185a3de9f91fb7e85da155e577b1f8e535de90e43552a9e3bda8dce358e402e18c73e5e0e5d90f
  | 6, 0 => 0x3d6e2c573c699caa3bb8f7453b576e793b388eb53b28c1d23b24bc923afda5203aad94143aac697b3752c90a374878f83683c5ab3654b14c3645a9003602a4dc34c0d03033ec86d532acd74430e710b82fddb75e2f3d66202d532f8b2ca0dbd52c24e0c22ac37c4c2ac1145c29ce8d862966ff6c28b930c127ff330126cd203e24e27e49233f255622bc7a4a21de4b0821c360111f7033c91db20a241bb76bd81b8d7e7219fcdcbd17fa5bd41720d1bf16bb06c914abc546141d8024140214ae13a6f85712a2c9fe115886ef0e7023560db58e820d8a78630c3ad85c0bf0396e0b40e5b709bd6021097b2278093cbb2d06a6168f053fdb7b0514ee4f03015179
  | 6, 1 => 0x794e7baa791c2e5678824b1f7855a1387750c05c7649e0077620d9db759fbe6d7031f6106f37cccb6eef96c16e9aaffb6d13ab906cee0d7a6ce020e06ccdcd166c512b576bf371d96b4aab856a6fe817697534116832be5967cd6ed1676f700466e558d166782f3e65d0755f641f6b8160e5074d607d672f604338f95fb830db5f507eba5ac8c95f5929e4ca5916ad99573077e955d9e0475580c95555659c3d53e31fd3532edde45290905450d3c3545014fdb04ff25d8b4f45f8dd4d8837c64b8a6aaa4ab32bdd49ad0c0e4970cc8e489c088c476d35a845e89c5645dc8d8145812a0a443e8d7142be05b73f84ea353f42ac8c3eeadb903d88d41d3d84d024
  | 6, 2 => 0xa91e7c5ba8640d78a82e3c32a8076183a7be4e76a63891bfa568b28ba3e855aea3ae2370a3a686d7a1fc1bd6a145a79a9fb6d0a99dfb7ec59db35b619bc5e5059a96359898f2bb2898cbe0799812195e9774e46f96ac916194d83cf59263eed79252773d915af28d907824a99001bed48f977ff88f6d2d8d8ebfa1028eb098a68e8afcb88e7b60388db76d598d9cd6c78d7de1dc8bf6bb2a8bed52b38aafbc5e8a37eba78a2872cb897d8e1688ec1141874f1d03869b2c728500d32e84db3f77823c89e38235250582168d29819f81f980538a1c7fa40e6c7f841ff87df55b907dd631057cf4cfdc7cb1d1a97c3a39737c1ba1ea7b0c15be7ad601e67a0fba2a
  | 6, 3 => 0xe645f105e4de95fbe48d6bdfe412e5d9e3be9f8ae36264dde35d8355e35cd0e7e34654cee1ccd6d3e1c070afe007b707df321008df16e2f0df139509de5a4849dd60eb97dce2d1c8dcbcbfbbdca57dcadbed0874db51547dda270f2ed7c2ee4fd70574bbd6b34f7ad3ae3228d0d157b6cfd813ffcf99e309cf0cd2a7caa52767c970225dc5880267c4d7d10ac1d923f7c13068fdbfd1519dbfbf85dbbd1a7810bb9986d2ba05fa9ab9c6c625b98a0a69b9695ffbb8b5244fb83c4765b79f8e82b7640795b751b9acb6522288b56b9880b37fd439b2fcac0fb2de7331b120c0deb0b497b9b0165ac6afeb952cae962dd4ae223ad8ac6dc0fdac515e29aa0e7879
  | 6, 4 => 0xff34a24cfe6d716efd811e5cfcfb5a7dfb6b3818fb1f86a4fae0e8cefa629f43fa5f37d6fa4cf9fdfa30de8bf8ccb0aaf78ce987f71d06d6f69f542df5a92930f446f352f3adac55f365579cf34f8eabf1ebed43f146d474f07ad64beea369e0ee03d179ec8120f5eba23452eb7fc965eaf55d81ea6291c7e975c7d9e7bb38bee7827e65
  | 7, 0 => 0xe9475e4dd975ad84d37ae575a2db35a47f3856a26bca2ef03c6da0a33b576e792c66de4114f99a1c05616d1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x841824020000000424641008080a20164004402060388040064080b14402010001c202c93208050a421008000000048880402060288058260100a440e20128004402c80188040020080844062010501c402c8038804040710080000005000000060000001080031009000e20120014402c81008040000001000c1100
  | 1 => 0x620808008410100192202003004040040080800811010010a202000284040001080800c110100082203003148050240100b400a2018010a4030831480400030808080620109080402c5310804006288090440201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x145004003080040
  | 5, 0 => 0x541c305551349118c1d00883ce34c2c704a1871812481c6
  | 5, 1 => 0x1076c65011811051c66991d85c1301341507501001581194
  | 5, 2 => 0x8410203410462440501891c11df1de60714078151d05c1c7
  | 5, 3 => 0x4751382204105a79a1d43015015061811c7487046046387
  | 5, 4 => 0x470441c018c0541c00476830414c11c00871c15070471e3
  | 5, 5 => 0x3811863540146475071d41d48de1c05084075071245071c7
  | 5, 6 => 0x69e78705aa070412d742798795405429e781052041050506
  | 5, 7 => 0x2e54c11c71cc1c71d41410591e31cba81a5e50d506287954
  | 5, 8 => 0x19e1c60075011c17410491d45d44060471a4047347
  | 6, 0 => 0x5cd1d71eb0471a504604106536e1d705466e5071c6b6cad4
  | 6, 1 => 0x53205e18119404d1b11f0bad0651d465ebc71de525047787
  | 6, 2 => 0x7378105494718734706e5c71cd06d6479575d40479471d4
  | 6, 3 => 0xc466541995c11c1b46b65b86d01946bc678db991d4b59181
  | 6, 4 => 0x187b8635e5ded011e5354781787047cad187065b945c1d4d
  | 6, 5 => 0x36e0575d4506b59647507b5e1c6b8751e0590471c11c1047
  | 6, 6 => 0x6650471ee94664706c6465173411edb4d1cd79e04119496e
  | 6, 7 => 0x1f30541e506e187346b545c1954c077868541947adbad5d7
  | 6, 8 => 0x19e5145141c778164d86dd411a51d71d45d4041781054341
  | 6, 9 => 0x2e
  | 7, 0 => 0x1e79e79e79e79e79e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 1 => checkCutEntry dom_15 roots_15 7 s ws hint
  | 2 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 3 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 4 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 5 => checkCutEntry dom_14 roots_14 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 57 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 57 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 238 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 224 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 238 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224))))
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 167 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 167 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

theorem low_59 : Lower dom_59 roots_59 goal_59 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f00, 0, 8)] (by decide +kernel) (by decide +kernel) low_51

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 0, 2)] (by decide +kernel) (by decide +kernel) low_60

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (0, 32), (1, 9), (1, 33), (3, 2), (18, 2), (3, 11), (3, 19), (4, 6), (4, 36), (5, 37), (7, 6), (14, 6), (22, 6), (7, 15), (7, 23), (12, 8), (13, 9), (14, 10), (13, 15), (14, 15), (16, 24), (17, 19), (17, 25), (18, 19), (18, 26), (21, 23), (22, 23), (28, 24), (29, 25), (30, 26), (29, 31), (30, 31), (48, 32), (35, 33), (49, 33), (35, 34), (50, 34), (35, 43), (35, 51), (44, 36), (52, 36), (39, 37), (45, 37), (53, 37), (39, 38), (46, 38), (54, 38), (39, 47), (39, 55), (44, 40), (45, 41), (46, 42), (45, 47), (46, 47), (48, 56), (49, 51), (49, 57), (50, 51), (50, 58), (53, 55), (54, 55), (60, 56), (61, 57), (62, 58), (61, 63), (62, 63)]
def r1sG : List Nat := [0, 0, 0, 1, 1, 3, 18, 3, 3, 4, 4, 5, 7, 14, 22, 7, 7, 12, 13, 14, 13, 14, 16, 17, 17, 18, 18, 21, 22, 28, 29, 30, 29, 30, 48, 35, 49, 35, 50, 35, 35, 44, 52, 39, 45, 53, 39, 46, 54, 39, 39, 44, 45, 46, 45, 46, 48, 49, 49, 50, 50, 53, 54, 60, 61, 62, 61, 62]
def r2sG : List Nat := [2, 8, 32, 9, 33, 2, 2, 11, 19, 6, 36, 37, 6, 6, 6, 15, 23, 8, 9, 10, 15, 15, 24, 19, 25, 19, 26, 23, 23, 24, 25, 26, 31, 31, 32, 33, 33, 34, 34, 43, 51, 36, 36, 37, 37, 37, 38, 38, 38, 47, 55, 40, 41, 42, 47, 47, 56, 51, 57, 51, 58, 55, 55, 56, 57, 58, 63, 63]
def mpG : Nat := 0xfffffffffffffffff
def pool6G : List Nat := [68437032830978]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 33
  | 5 => 200
  | 6 => 398
  | 7 => 322
  | 8 => 114
  | 9 => 17
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd109a31f7114bdaeefa6c1ce9caa454de81db30d2f72eb2cebf18d4cd8afa2db94ce34cb5a08fada2c2f547a1fa46518585e7ef80c9fa478093cec37049393c6c685c8068322f435d95d9d457b16e385574a3fb53b1ff5948a495ff47c24a75408c0fd835c6fb992c935878295c98f81ffa0f4c1c81895219b5be1218ed0f1c0ce75f27
  | 5, 0 => 0x4ee392604b6902cc4b36f5a34b0623934aea8c144a5ad34048a624cb46c79b8b4530de41448483df408c0fd83feb51103f7ef0583e23de113bdcb6d1368afc5335895a5a3516447933fd4060331fb59532eaac53326e588f3100d1e7304bedd12ffd4e342dbad4d62dae75722ce5c67c2c8cad332a23416a28f6c0d727e5f45426e2e5ab26ca618921e310fe2183bccf211fa5fa2056f7041c481acf1ba3385c1b793110188705b115744b391544adc714e8455314cc264814c91f8d13a54bbd1236c6b9110ee9110f4c03010efa71d70de0e5c50ddd71c00dc4c6ba0d03a4c30b0a033a0997421e08e57bc108c59df607fcef00030aa24902813ef200074dbc
  | 5, 1 => 0xa0d3d7849f52abe49a916bfa9a15556f989be9219759dcc6955d15e695458e4c948c86239315d8df92ee5d709207abd69192935c906f815c8f3a65678d2d8e288c6714048bc22ade8b469ca48ac8ea478989d0a587fdb6ab8723fc4d85ed3aa285c980187fd8448c7e4211817e01af947b6244b87b3355a57b1f073f7ab408e479b503ce7905e42575bc12e5749f12ce7495acc27349be917273cffb6fdae1fc6fa3aea76c5a39546b51cae66b12bec66ac4525d696d5b5b68416cd966fbc99b66c8008b66256b0964c7cd4463bab4b962f29e4462a1cb945fe8e76d5f5107315cde8be35c28ebbf5c25ec525b6ea84e5b18e78e551b504a52fbf6ab5048fbcd
  | 5, 2 => 0xf3764a24f356fcecf33d346dee48c891ecaedbb0ec06f9d0ebeadac5ebe20d4aea914cc6ea81b14ee9a9f4c5e85e3e66e7f68fc6e6212bbee5a86f3be42cd839e403a5b6e1e0a84de175a9f2dd35b079d9563302d91d4c2ed90d405fd8449169d53fdd61d4d782f0d45b5d90d3f7c349d2a4d215ce39001fcbb9da98c7fc734ac775b5eec7311546c65ae249c62cd570c614152fc5cb0c25c545d9d9c4f95472c0c8a942bca8125dbc2ceccabb4b8cb6bad9c186b8adc8b8b668ce27b3e45580b04ce472aea299ecadeb0edcad9dee20ad225fe6ab007c1daaee2737a86df250a7a5435aa5ca9db8a51da727a43851eda431eb4ea272b54ba1fe7829a1aeca92
  | 5, 3 => 0xff2ce951fe7b33c2fce596d7f6a9fdd3f5674ab1f4d44dcff41ff5fbf3f5e7c9
  | 6, 0 => 0x252fedc6247597512459784624096c4023b202b72239213a222f9579220ca5602117f308209c64ce205005151ea8897e1deeb9f31d37d8381c094ffe1bbd80371b55cbf41b1f48421a228b6c1916a37e188dcbe1186a2c3e17f0eadd17379a8d16ccb4de16314129151f521114eff77f14e8455314a56ee014a5429b1489239014360ded140d955613bc56d1137f978612fe30ea12b25d99127a10291242ea83120d5b540fbbb5120fa8b30d0fa07e1a0f447dc40e9078ca0e400ee40d07524d0ceb33420b57fab30a420e61085975db07fd0b1a0711341006ef63f50693d186061cd8b905123b6e05048c2c03c309d5026a13b301cafb0e01269ab100a79310
  | 6, 1 => 0x4bbe96514acd95dc4a4de9fd490b83234719dff347186cf546f33aa746ba8bc445e6900d45ca710245903f67458dc5f94544bcef45253f7f446df82444564ce24416d31943e6cf56439ac93c42d4c6be41ea087640a76e61404cdd2e4011729b4007701b3f58dbb13f2fc6d93e12c7723d0d7d543bb183723aab1a2e3a899d7d3a2db64f39ffee8239fa6bf8398e1a1738f4069438a87820370bf9c436e624043643d43f35b7278335b31176359b08783527e1053482d1f63378a0a332c661e430b8ac62309c8d573040d22f2ece11132e1c4ab62d832ea92d6ca5692d33bdf52ceeaaf32b533c942b3a22742b1e03692a6a41132699f13725b8c3af253e1cb1
  | 6, 2 => 0x7d598c437cd77a427b949df17b787ee67b76f3e87b670fee7b41bfa179ea2889783fe65f77cc152f77aff6247734c49074fd1a867349be9172f09fe671d5cc4170c0c3d170743e6a6ee824706e33b1c26d98a3ac6ce577016c7e2eca6c3ef3e26c22d4d766baef1965df102565222005650196c26441b32d6428b2b06033966a5f5f3f785ee343745ec8329b5e16fdad5bb980515b9eb89d5b620b165ac3e9b95abece935a5a7e225a229eaa59930b49593efdaf582405945817b3ad57b2e3b55797e71f577bc81455b6915b55341d29521c957151d6415f51c37c2851b75de2516fed445098911f4e60e7154dbd4db74d85a5be4d29b48a4c90e35a4c4ec17c
  | 6, 3 => 0xa210cc34a05fcb64a04f37c79ef1341c9ed1e6e49e92dfdd9e3fc3be9bad39b39b911aa89b73c1c19a6688a699e5f20299d5e1c399cb0dc999c3b28999763adb9955e34597aa9ef0975cf74297384415960c36be95fc9b46955d15e6950c3d8894da7d9c944be90c93d0fbec92b04902922ec4bb91e132bc91968707918f671a9098082d8ee33c848e11c3618d654e3e8d5b92458d57228a8b5c39fe8a33d1e689a0043a8983e52f892fdab088f183ae88ce466e88b09a71871f50a5871981f88713c4de865858bb851fb662849836268343d5da819b8602817bd9bf816d56c6815fbab480e42c7a808ff0c7804243d57fd647887f0b76267e1fbc0d7df9132d
  | 6, 4 => 0xc83c5e60c755065fc5db0a0dc5805ac9c4bebaa7c4897ad9c3af0380c38393e9c2c7ab7fc1d7e9d3c18af783bf47170abe3e28c6be2209bbbdb1b0b1bd50f63ebcbb3aa7bc90abbbbc2fb000bc2029b3bb8a017dbad38c80bab76d75ba93e4dbba8d9207ba644c6dba343e56b9c35518b99e6d8db94234a9b867858db8568b5cb684ed32b679dc9eb5958741b5122c16b2bf49eeb2731556b19de2f9b07d6b99b04fe3afafc9f075af7183abaee78cc1aec09f9aadfec28fadfc28eaad91c2f8ad3485a0ac8dd143ac065dfdabb734bdab928459ab0b9df2ab004f0daaa73dc4aa8b1eb9a9f61dbaa664b13ba50f1381a3ca0568a378e076a224e7cba223dab3
  | 6, 5 => 0xf418c398f38657fbf35be375f2d4fa83f2bfeba8f29356edf27737e2f17bb47cefed16edeee35596ee093b6fede9dd02ec06f9d0eb91b13eeb63a465eb161d3feaf9da50ea302367e7dd6c2ae757a0c9e72b8891e4f88861e4ece504e4c80edde4abefd2e47e4c97e3bb376ee31ddd61df782a58df1fdcdedf01300bdeb9200edc400fafdc0ffb2ddbbebb94db9f9d1cdb9dffc3db78382cda4348cfd9a2c052d9295f6ad8bd65d6d8a0d852d860b074d85a471dd60375e1d5a0da6bd59e2b62d57a701ad51b7b5fd50a2babd2592edbd17fc683d17ed746d14d46edd013ac54cf26dd07cec39741ce864967ccfea6c7ccdc124fcc9a8ff2cbd1e0fcc961f541
  | 6, 6 => 0xff480f90fe76e0a3fd7b605efb35ddd7faef08d7fa5e7c58f9caf304f6e3ecc4f6b1df9bf6045428f5f476e5f5a4dd92f4d3f14af4b7d23f
  | 7, 0 => 0x2ebebfd22eb0e8e12d494c552d166ffa2d0f5ade2cd99b922cbd7c872c3496232b409edc2ad407cc2ac163562a86601e29cad00728d4763b2852643a2803e67826e599cc26e56db226bca999264894162643cb172611ef1a256512812265844721d7edd521687d401f8c66fe1ec4a8891ec106fc1e85a2da1cc7dbca1c7c854d1c1aec8a1929eff618fd438c18917f9417abb7e7178f98dc16d10542151f52111235d9111231b3c51159fa1d0fbc9d250ed385cb0e82fdc10e5c2def0e53c24a0c1b94cd0a5e2d6c0a431c930991e7a5090a79020826836206dcf50e050df54103df28e0032dcdad02f971ff00bd628100af072100a14376009978f5007d1f41
  | 7, 1 => 0x646695ce6287a976626b8a6b61107139605adc2560057b2b5f1d34eb5bcacda75b44da6d590cacf058d5755358af6f9857321eb55511610f5450ce925434af875207cb4f51bee0f350e1be2f50c59f24505da39b4fba14974faa3ad24ec2e2d14dbd4db74cecbdf44cad02654bdab55c4aae98814a5305234a4de9fd49a8331d4945c64548deab0b47edb25c472be05f46212e2d45f82c9945dc0d8e45d333c34560dbfa44f124d344c74bd544753e7a43b3b11743a6d475432588e84234135941655cc9405617373f4be5e43eca4d983e29b7e93e12c7723dbce0d53d0a51123cb6f6cd3944644b3935d58238e0383638d20c8236a2495233c747bf328eaed6
  | 7, 2 => 0x97ef9c3997d37d2e97c7f167970c9b3695ab0d5f95a7389d95645720955beb7b941ef365936a0d26934dee1b9120ac1890a4c93a8fb70eed8eebbbb78ead3fb68b7d0da88ae7521187baf9a7878ae52581c028e6817e5fd9811bc46380383f3b7f0835e17ebb1a1a7dbbec7d79e514547976ef16773f037d7738a74275d1e25675b5c34b757744de74bb12fe747a4dbf73cb755b73b74858718e49e471722ad97155f40570fb44c170f56546707b7fa4700464d16f976ffd6f29ed786ec905f86dd0d66f6d5644dc6ca5bfe46c66891b6b2ac9b66b0eaaab6a7e90a168cbe036680b95b366321c6b65fe7a9565df3665658297b7653e3f106519578564a6aa8e
  | 7, 3 => 0xc408b5d9c3e51636c36a3b0bc2894e34c1f779efc1ac2b21c1a1f633c0f9195bc0c020cbc08688a3c07e1cfec06ae177c05d26d1c025b034befa817ebe791ae2be45ef81bd6d1549bc9eab44bb2bea28ba93e4dbb9baf8dcb907cae1b62f407eb6098394b44dd611b2f42647b2d8073cb28c1e08b197c2b1af947203af470c66af3df3cdae051563ad4bf448ad181f45ac227d08ab5a70beaabd1be4aa2a6764a99d71eba8de1e00a7ced7bca6a90062a52e65f8a524a2aba3600fc6a17f3e20a17ec228a0adc2dd9fdd709b9faaeeb09f9c7f429f93ad909f4788ea9ec7c8b79eaba9ac9e81638f9d0ea2739ba3ea5f9b9db1279b52b258997202509939dcf6
  | 7, 4 => 0xfd4df844fcead73cfbc33c2ffb51fce2fb10cccdfb0905bffaf4adc2fad1a586f9008fb6f84b88e1f8000cb0f6b5bc52f4535373f4146c10f29356edf26e249ff23575bcf108aff1f0367a95efd136daef61b94eee52495cee05fc0ded72248eecc427b6e92a92b1e90e73a6e85d8605e7f98b35e7c483fbe6048775e545fe4de31c0ee9e2017376de7a6e86dd70952edc8d1981dbbbbc27db3369b7db174aacda48fb0bd9e3f4a0d86e25cbd72ad921d592d6ded055369fd0391794cfe6d43ccf845638cf2cecafce864967cdd4830acdb04a42cd9de1f5cd29575ecb76f68ecb71db68c97e144cc7c4c44cc7bab9a0c7ac3ad2c70a293ac5969a59c45c0e79
  | 7, 5 => 0xfd977f69fd512b57
  | 8, 0 => 0x8c0b847c8b992cb38b3305c9895dd9a1855ede9884135e957a01335f711184516fb38f086ee525036e04382c6d7263e76482b4d9644d15205da0ea7d5b2497bf58c0033556d55ab6557b785e545907f85223ea5a51f4736e509f8ca3477294e6475675db46e757da46cd9c5043cfd0223f39563c3dc387673ce83b323b8834553a842e223a1aa6c238b81301386dc67536f7f7a0363bc04333d72bb9327eb8fa3002663c2ceb381e2ccf19132a3604122781934227018cbd24f1d90e22b3913a21f40ce01a507ec018daafeb16ed244d141f8fdd12a155e4106602d20eccb7400d95e17e0c56f7340b198ec00ae213d909213d8506e4120e06c7f303041ece22
  | 8, 1 => 0xfb34fe8ffb2524caf911b28ef867a7ecf5fa2ad6ef2e9b0fedb87e68ece046c1ea982129dea4ce9ede88af93dd44ebefda76303ad8fc9c9fd88a44d6d7455584d64ef1c4d41e6794d37f8013d1c37e0ed111535acdef810bcd52d7cdcad7f953c4782d84c0a2a7aec09a3c09bf75efa6be620e8cbb67b744b72db5ffb65b2236b625a29faf359018ae745bf7abf80939ab768fc9aa46866fa8fc3611a8fa3d0ba5ef21d7a3bd12ad9fb89e4d9a7f96a997e4107293d86ffd90c0e845907613238f6f46a38e96f8e1
  | 9, 0 => 0xf92dd199f61649e1eab44034d43a869fba47a138b749d50a8f8b65ae69742fbe62a89ff75dbd09885b40b6ca448b58423e51fe3b3ddfa6723ba45360196926bf043aed2d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ccffff0000ffff3333777777777777777700ff00ff00ff00ffffff0000ffff0000ff00ff00ff33ff33f0f0f0f0f0f0f0f08888888888bb88bb
  | 0, 1 => 0xff88ff88ff88ff88ffffff00ffffff33f0f0f0f0f0f3f0f3f888f888f888f888ffffff00ffffff00ff00ff00ff00ff338888888888888888ff00ff00ff00ff00
  | 0, 2 => 0x7777777777447744ffffff00cccccc0088888888bbbbbbbbffff0000ffcc00007777777777777744ffff0000cccc0000ffff0000ffff0033ff00ffffff00ffcc
  | 0, 3 => 0x777777774444444488888888888888bb0707070707070707f0f0f0fff0f0f0fcf0f0f0fff0f0f0fff8f8f8f8f8f8f8f8000000ff000000fff000f000f000f000
  | 0, 4 => 0xaaaaaaaaaaaaaaaa0077007700440044ffffff00eeeeee00ccccccccccccccccaaaaaaaabbbbbbbbffffffffccccccccf0f7f0f7f0f7f0f70f0f0f0f0f0f0f0f
  | 0, 5 => 0xffccffccffccffcc88888888999999995555555555555555aaaaaaaa888888880000000033333333ffffffff00000000cccccc33cccccc33ffffffffffccffcc
  | 0, 6 => 0xaa88aa88aa88aa88fff8fff8fff8fff80000000000330033ff88ff88ffbbffbbfcfcfcfcfcfcfcfcbbbbbbbbbbbbbbbb33333333333333003333333333333333
  | 0, 7 => 0xaaaaaaaaa8a8a8a8ffffffffffffffccffff0000ffff1111aaaaaaaaaabbaabbf0f3f0f3f0f3f0f3000000ff333333ff0777077707770777f0f5f0f5f0f5f0f5
  | 0, 8 => 0xaaaaaaaaaa88aa88fffffffffcccfcccfffff0f0fffff3f3ffaaffaaffaaffaaffffffff000000cc0077007700770077ff00ffccff00ffcc5555555544444444
  | 0, 9 => 0x8899889988998899ffffffffff00ff007777777774747474ffffffffeeeeeeeef8f8f800f8f8f800888888888b8b8b8baa88aa88aabbaabb0000000000000033
  | 0, 10 => 0xffffffccffffffccffff0000ffff0303f0f0f0f0f3f3f3f3fffffffffcfcfcfcaaaaaa55aaaaaa55ffffaaaaffffbbbbffff8888ffffbbbbfafafafafafafafa
  | 0, 11 => 0xffffffff88888888ffffffffffeeffeef0f0f0faf0f0f0fa0505050505050505ff00ffaaff00ffaaffffffffffffff00aaaaaaaaaaaaaa887744774477447744
  | 0, 12 => 0xffffffeeffffffeeaaaaaa88aaaaaa88ffffffaaffffffaaeeeeeeeeeeeeeeeeffffffffffaaffaaffffffffff88ff88f0f0f0f5f0f0f0f50000000000ff00ff
  | 0, 13 => 0xf0f0f0f0f0f5f0f50033003300330033ccccccccccccccfff0f1f0f1f0f1f0f1ffffffff5544554455445544554455445555555554545454bbbbbbaabbbbbbaa
  | 0, 14 => 0xcc000000cc0011001100110011aabbaabbaabbaabbf8f8f8f8c8c8c8c84444444444444444ffffff88ffffff88abababababababab5555554455555544
  | 0, 15 => 0xaaaaaabbaaaaaabbccddccddccddccddffaaffaacc88cc8800000000000000ff000000001111111155555555554455440000000003030303cccccc00cccccc00
  | 1, 0 => 0xfffffffff888f888cdcdcdcdcdcdcdcd000000000077007788bb88bb88bb88bbf0f0f0f3f0f0f0f303030303030303038b8b8b8b8b8b8b8b0000003300000033
  | 1, 1 => 0xffffffffffffff88f0f0f0fcf0f0f0fcf0f0f0f0f0f0f0ffffeeffeeffeeffeeffffffffffffffaaaaaaaaaaaaaaaa000055005500550055cccccccccccccc00
  | 1, 2 => 0xaaaaaaaaabababab00000000333333ffffffffff33333300fffffffffefefefefafafafac8c8c8c8aaaaaa00aaaaaa000000005500000055ffffffff55555500
  | 1, 3 => 0x55005533333300333333005454545454545454a8a8a8a8a8a8a8a8000000aa000000aaffffffffaaaaaa000101010101010101ddddddccddddddcc
  | 1, 4 => 0xfefefefefefefefe5555550055555500ffffffffcccccc003333333333003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1408010040b08011341208010041108010540b10010940e0f010941001090740e08010940f01090740e080105403020d09406080c0940b0a01094080105074060105044030201004
  | 4, 0, 1 => 0x608052041608011f411080d09411081a0940b08011e40608091d4081c09074081b090740e081a094081a09074061a09044100109194140801174060818054120801174160801154
  | 4, 0, 2 => 0x220b21094
  | 5, 0, 0 => 0x28030201095030815202b5060818242c50b081a092b52a0b2124275220b08011552a0b21240952a08012927500060809204280608010952206081a0950801270907506012709045030801092652225080109506082423205
  | 5, 0, 1 => 0x80127300752203081f20506012423045062f08010952208010907522060109045030805202b50e08012709503081a152b5220308012e50006081a094030818150951108012427511080124095060818242d52203091d045
  | 5, 0, 2 => 0xe080124235220b361a095220e080109503080105355030115042b52803080100510012427195033408010950608330109522030818155000801090740006010904406080124155032f02010950308011f2b50b080132315
  | 5, 0, 3 => 0x2803080d095220801093a5110801093552803080117522080105195032f08010052203011f0452203080939503080c092b511080127095000e0801094060818240950e020801095030105042b52203083809511080124375
  | 5, 0, 4 => 0x2a0b410109506080124405081b2427075060f0801095032f080117511080127305060801243f53e0b0801055221108010950608011509503082415205220b08091d5223d0801095110801243c52803083b09503020801055
  | 5, 0, 5 => 0x45060801095081c242707506081a092b522060801155030801240053e0b080109506440801095430b080109506081827095030f0201095060809202b522160801055220b0109425001108010940b080109075220f0109195
  | 5, 0, 6 => 0x60801054030815092050608242d20503020109355060818242352206081809522160f010950b0801052b50608242c2052206080105506081a01095030124150453e0b0f010954603080c0950e0b08010950b0801152b5
  | 5, 0, 7 => 0xe0801092b506020801095030818152b5080109190752a4101091954c0608010950608012423511080d2427500060818094220b084b095220308014a5030801244950b080109485220b08011f511080124475060109042b5
  | 5, 0, 8 => 0x220308181f52203081a1550801242d075030115090450601242d04503080100355280b0f010950801242c0750601242c045030818052b53e0801091952203081520503080100095220308014d50b0f01092b543080109195
  | 5, 0, 9 => 0x3080d09355031a09042b50608500109506080124475220301150450b0801241553e160801095060801230950e0801242d52203080100503081a093550e0801242c52a0308014f5220b081b095060824092054e110801095
  | 5, 0, 10 => 0x220308210950e060801095060801152b52203083b0950302081a0952203080d09508012409075060124090452203080117503020d242755206080109522081a091952811080109551060801095080109192b50b0a0124275
  | 5, 0, 11 => 0x4e030201095060855010951001242707554060801095060801052b50e0801242750e080124095160801092b5112f080109522081b09195110801242d53e0b081a0952a0801245350608270920503081824155110801242c5
  | 5, 0, 12 => 0xb10012427522060809205280308091d5225608010950b080115095060818092b52216081a0950308091d2b5
  | 6, 0, 0 => 0x5f0801240919603082709202b6220801240919622110801242765a0b0801243265e220308010962a085d2427196223d08012427622030801095c62a0b5b0124276284e0308010565a0b0801093063e0b0801245962a032f08015862a570b080105600060801092b5
  | 6, 0, 1 => 0x30801243735622060801242d60b0801242707654030801092b62863030801096220308182440603080124326062a0b41012427628620308010962a0b0861242762a03083b2437603020801240962a0801323019622060801242c603080109306065f08012427196
  | 6, 0, 2 => 0x430b08012427600060801242c50b0801242d2b600220b080105503085501092b62a670b08010965a0b0801246662a0b081b2730606082427202b622650b08010962a570b08010962a0801640919600110801242750b0801242c2b622030801271562203080115096
  | 6, 0, 3 => 0x45060801242762a0324271d0462a0324091d0464c220b080109622030809202b622030801246960308012709356220b080124236000308011509500060801242d52a0b0801683063e0b08012409606440801242762a570b0f01096220336081a096542203081a096
  | 6, 0, 4 => 0x620b0f0124276620b0f012409600030809202b528030801092b62203081a092b64e03086f242762a030801056e603012709042b60b08016d242762a03086c242765a0b081a242765a0b081a2409622160801240960e0b0801242766b030801246a603082423202b6
  | 6, 0, 5 => 0x2a0b080124706030818242d2b622080127091960022030801155002203081805506012427042b6282203081a0962a5b012427196030201242735603081a24276065a0801273019603081a240960600220b0f01095030818242c2b62206081824276030801243c356
  | 6, 0, 6 => 0x2a410124271964c22030818096002803081a0954c0608012427622030818242362a08012473196030801273035622720b08010960006081824275030208012709622060801240962a030801247160b0801242748628032f08010560003081a092b52203080109356
  | 6, 0, 7 => 0x608012409506020801242762a030801247562a081b273019603012423042b600030801093552a57080109196032f0801092b62a0b361a242762a0b361a24096080124271907622030109042b60b080124092b62203081a7409622030801243c63e5a0b0801096
  | 6, 0, 8 => 0x2a030824273962a030824093965a0b08013230603083301092b600030109042b528030801096e603080124152b622030801094262a0b0801097763e080124271963e0b08012709622030801242362a0308010976643080124271962a030838240960e080124272b6
  | 6, 0, 9 => 0x4e11080124276002208010919522030801097b65e4e03080109622030801247a62a080124051965a0b08016409628030801246a628030801247560022031a090452216080127096220308010979603020801242363e5708017827622080127301962203020801096
  | 6, 0, 10 => 0x3e16080124276060801242327622060801270960b0801242d7c62a032f08091d603080124473563e0b0801273062a0b0824271d62a0b0824091d63e220b0801096030801640960603081824092b62203081a091d60003020801095220b081b242760308013230606
  | 6, 0, 11 => 0x22030801230965e280308010962a0b0124274262a0b0124094260006080127095060801242c2b622037d08010962a0308017509622160801273062a0f0124271962a0f01240919608012427192b60b080127092b6003e0b080109503080d24273560608500124276
  | 6, 0, 12 => 0x22030801098262a03080124816030801243f2b62203080d242762a080109197762a0b08010980603080127152b60b0801242731603080115092b6060801242d2b63e0b0801246662a0b0801247f6520608012427600221608010952811080124276220308017e276
  | 6, 0, 13 => 0x2a0b0883242760b080124232b6284e03081a0965a570b08010960e06080124276220b0801092b603080124402b62a570b081a0964e030824271d64e030824091d62203082440206030f0801092b622060801242362203083b2427600220308091d55a0b080124736
  | 6, 0, 14 => 0xb080124097c603440801092b616080124272b62a030801846e6112f08012427622081b242719600060801242352a032f080184603081827092b62803080124406002206080109554220308010562a08012d3019628030f080109603080124736064e03080109356
  | 6, 0, 15 => 0x5a0b080124056000006080109406081824272b64e03020124276060855012427622030801862762a0b081b242d6030801242785603080124098564e030801243c62a03083827306000b0801092b522030801152b65a0b0801245965406080124276220b080109196
  | 6, 1, 0 => 0x22030818092b6030801240560606080124092b622030855010963e0b08018827622030124400460308242c202b68703080c242768703080c24096220608242720600030801152b522030801052b62a0b084b2409603081a01092b6225608012427600220b081a095
  | 6, 1, 1 => 0x60824272052a03081a096e628038c080109628060801242764e030801247a65f570b080109600030801052b50308242d202b6280308010935622570b080109600220308052058b0b0801248a603081824232b6282203080105622250801242762203080109896
  | 6, 1, 2 => 0x5a0801242d1964c030801092b6220b08012459600220308011f5900b0801242d68f0b0801242768f0b08012409603080124232b600280308010554c2203080920628030801243c600030818092b5220b1608010962a0b088e2427622030824232060b088d24277c6
  | 6, 1, 3 => 0x32f080109356030801242d3562a03083b096e6284c03080109628032f081a09603020801092b62a032f083b09628030801242362a03083b242d6030801242c3562a080124321962a030801248465a0b0f01242765a0b0f012409628030201242762a08010930196
  | 6, 1, 4 => 0x2a080124929162a0b085d242765a0b088d242760301242d042b628030801247a62a0801246619600220301050452a081b242d1960b080127303162a03083b247560028030801095062f0801242760301242c042b6220801242707622060124270462a0b081b24096
  | 6, 1, 5 => 0x4c2203010904622030801096e606080127092b603082409202b64e03080d2427606083301242762203012423046220801242c196000801242707522030801247165a0b08012d3060006012427045002203080c09594220308010962203089301096032f020124276
  | 6, 1, 6 => 0xe0208012427603080123092b65a0801240919622030838242760b080127307c6220308012475622030801241562a081a24271962a081a240919603020801242d62a080178278060308012d30606220e080124276220801242d19603020801242c65f030801096e6
  | 6, 1, 7 => 0x22060801092b63e0b0801242d60b08012427966220b080124406950b08012730603080124273560308012409356000308012415522030801091d62a030801840963e0b0801242c62a03083b24096000e08012427503085001092b603080124472b62a088e2427196
  | 6, 1, 8 => 0x22160801242d62803083b2427603012409042b62a081b24091962a0b0801982d62803080d2427622160801242c622080124273a611080124273563e570b0801096220308012497606080124232b62a030821242762a03082124096
  | 7, 0, 0 => 0x2a03080127308970022080124271962203080124277b75e4e03080124277009a0b08012427600220b0801270965a0b08016424277220308012427797005a0b080127306220302080124277002a030818640962a03080124271d70308330124272b72a03080124091d72a0308012427997004e03080164096
  | 7, 0, 1 => 0x22030f08010962a030801247127700284e030801096002a03012d3004662030f08012427762030f0801240972a03080124095c7002a570b08010963e220b080124277284e03080127307030801642427607000302080124276002a0b0801247362a03080124376e70003080127306062a570b080127307
  | 7, 0, 2 => 0x5422030801242d72a650b08012409722037d0801242772a038c2f080109700220b080127306002a030824322062a03080124752772a570b080124667002a030809302065422030801242c72a080124272d197003e0b0801242762a034408382427700220308012440628032f0801243772a03080127096e7
  | 7, 0, 3 => 0x2a0801242719777002a030818247362a0b080124279b72a0b080124278070000220b08010952a0336081a242772a0336081a24097004e03080124736002a032f080105600220344080109628032f080127097002216080124276002a0b0801240562203080124232775e2803080124277002203081827096
  | 7, 0, 4 => 0x2a030801096e600030801242c2b6002206080124276284e0308012447700220308242c206002a030801247162a03083324275c74e03080124273572822030801242c722030801242d2b72a030801249c8275a570b080124277220b080124272b7002203081a0109622030801242c2b7220308012427827
  | 7, 0, 5 => 0x28030801242c628032f080127307002a03012432046004e03080124056002203081827306002a0b0f0124276002a0b0f012409600030801242d2b6000b080124272b6220b08012427197000022030801055002a0801242d196002a0301093004600220308242d2060344080124272b72822030801242d7
  | 7, 0, 6 => 0x5422030801240972a0b080124279172a720b0801242772a720b0801240972a03083301249d7004c220308010960028032f08010960028030801242d6002203080124236000022030818095002a030838242760000060801242752a0801242709197002a030801246a6002a03080124756002a03081824056
  | 7, 0, 7 => 0x2203080124092b72a03080124274272a030801240942728038c080124277002a0b08012d30600220301242c0462a08012427199b728030801242735722570b0801242772203080124278972a65080124271972203081824272b72203085501242772a0308502427827006203080124276006203080124096
  | 7, 0, 8 => 0x8b5a0b0801242772822030801240972a030801242d8272a0308012471827002a031a2427046002a031a24090465a0b080124277c72a08012427301974c03080124272b75422030801243f75a0b080124272d74c220308242720700220301242d0460003081824272b6220b160801242772a03080127305c7
  | 7, 0, 9 => 0x2a03081a24091d728032f0801244772a650b080127307634e030801242d7002a03083230206032f08012427357005f03082427206005f030824092062a03083b24276e7284c030801242770003080124092b603080124272d6070302080124272b7002a080124091962a032f083b24277002203082409206
  | 7, 0, 10 => 0x2a0b080109306005a0b0801242d64c22030124270472203080124276e7542203080127097942203080124277220308930124277002a0308182d3062a0b0801242d197002203085001096004e0308012d306002803080124096002a03086409206002a570801782762a038c4408010972a03081a24271d7
  | 7, 0, 11 => 0x2a030824271d6002a030824091d62a03080124098270308500124272b70308012423272b7002a0301323004600030801242d6062a570b0801242d72203080127092b7005f03012427046005f030124090465a0b08012427097002203012409046002a0b0801243262a0b080127309e72a0308017e24277
  | 7, 0, 12 => 0x2a03083824278970003080127092b6542203080127307002a0b080124666634e030801240972206080124272b75a650b080124277624e03080124277624e03080124097002203082709206282203080127097002803080124376030801242709607002a03016409046000b080124277c6284e030801242d7
  | 7, 0, 13 => 0x5a0b080124273072203080124232b700220b0801242d6004e030801243260006080124272b6002a03081809306002a650801249262a0b08012409197002803080127096004e0308010930600220b0801242c6005422030801096002a03082473206002a038c08010965a0b080124278a73e570b080124277
  | 7, 0, 14 => 0x2a0308012409897002a080127301960022030827302062822030801273070003080124232b60308012427306070022030801092b64e03080124279f7005a0b080124096002a032f081a096002a0b081a24276002a0b081a240965e22030801242772203080124275c7002a030818243262a0308018624277
  | 7, 0, 15 => 0x308550124272b72a670b0801242770000220308092052a032f0801096e700282203080109622650b0801242772a030801242d6e7000308012730a06002a030801249d60003080124096062a570b0801240972a0801642427197002203012709046002a030824052065403080124272b7286303080124277
  | 7, 1, 0 => 0x4c220b0801242772203082427202b700002803080109500002203081a0952a03083301247172a03080124756e70022030818242d62a032f0801246a72a032f080124757002a0b081b2427600a10b0801242760028030801273060022030818242c6002a030124730460000030801092b5284e03080124097
  | 7, 1, 1 => 0x2a0b080164096002a03012405046002203012730046002a0b080132306005f032f08010960003082427202b6005f0b080124276005f0b0801240962803080124272b70022032f080109600220b0801240962a0b0801242da27004e03080124476004e03081a24276004e03081a2409628032f0801242d7
  | 7, 1, 2 => 0x32f080124272b72203012427042b72a570b0801270973e5a0b0801242774c22030818242775a0b08012488277002a03083b24276634e030801273072a03080124096e7002a03080c24276002a03080c24096002203083301096005a08012427196282203080124477220308012427357000022030109045
  | 7, 1, 3 => 0x2a030818323062a0b080124277772a650b0801242d7002a081b2427196005f0308182427628032f080124097005f03081824096004e030801323062a03080124277670022030818240962a0b08012730197002a03082d30206002803080124476284e030801270970003080124273562a5708012427197
  | 7, 1, 4 => 0x3012427042b62803080124276e7
  | 8, 0, 0 => 0x2a03082730206002a032f080127097002a0b08012427097002a03080124275c7002a0308a3012427700002a0b0801242d6002a03440801242d700002a03080164096002a03081824272d7002a032f080124377004e03080124272d700002a030801249c600002a0308013230600005f0308012427600005f0308012409600002203080124096
  | 8, 0, 1 => 0x2a030801247362a0308a3500124278002a0308182427097002a032f080127307002a0b08012427307004e03080124270970000220308012709600002a030818242d600004e030801242d6002a030f080124277002a030f080124097002203085001242772a030833012427828002a650b080124277002a03086424272072a038c44080124278
  | 8, 0, 2 => 0x22030801095002a030818242730700002a03080124056004e03080124273070054220308012427700002203080127306002a038c080124277002a03081a0124277002a03081a0124097002a0308330127307002a030164242704700002a0301273004600002a032f080109600002a0b0801240962a0308500124275c8002a0344080124097
  | 8, 0, 3 => 0x2a0308012d30600002a0b08012730600002a03080124376002a03440801273070022032f080124277002a030824272d20700002803080124276000003080124272b600002a08012427196000022030824272062a032f080124276e800282203080124277002203080124272b7002a03085001242d700002a0308182409600004e03080124096
  | 8, 0, 4 => 0x2a0308186424277004e030801642427700002a03081827306002a0b0801242719700002a0308242d20600004e03080127306002a030124272d0472a0308a333012427800634e03080124277002a03083301249c7002a030801242782700220308330124277000022030124270462a034408012427898002a0308500124097002a0b08016424277
  | 8, 0, 5 => 0x22030801242c62a038c2f080124278002a0301242709047002a03083301242d7002a030824273020700002a0301242d04600284e0308012427700000308012427606002a570b080124277002a032f0801242d7002a030801242789700002a0308012432600002a03080109306002a030833502427700005a0b080124276002a0308242709207
  | 8, 0, 6 => 0x2a03083301240970000220308182427600002a03012409046002a0301242730047002a0b080124272d7002a03080124276e7002a032f08012409700002a03081a2427600002a03081a24096002a0308500127307002a0b08012478277000022030801242d60000220b080124276002a0b080124279270022034408012427700002a03082409206
  | 8, 0, 7 => 0x4c22030801242770028032f080124277
  | 9, 0, 0 => 0x2a030124270462a032f080124277002a030824272062a0308016424277002a030801273062a0308500124277002a030801240962a0308012427307002a03081824276004e030801242762a0308012427097002a030801242d6002a0b0801242762a03440801242772a03080124272d7002203080124276
  | 9, 0, 1 => 0x2a0308330124277
  | 10, 0, 0 => 0x2a03080124276
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x649a8000191a0fff012457ffd64e5fffff9b657fffe6e5f07f076dfc1fc1dffffff012457ffc04040f80f89203e9fe2e1ffe0fffe03f83ffe000000649a809c19fbf
  | 0, 1 => 0xf80fedbabe03fb1a0ffff9b657fffe6e5ffe0fffe03f9fffe1ff80fedbabe03fb1a0ffff9b657fffe6040f80f89203e03e2e1f0000649a8000191a0f80f89203e03e2000
  | 0, 2 => 0xffff9b657f63e6040ffff9b656962860400000649a969d79fbffff012457f6004040ffff9b657fffe6040fff01245696004040fff012457ffc04e5ff80fedbabe03fb1a0
  | 0, 3 => 0xffff9b656962860400000649a800019fbf01f00005407c0005ffe0ffffabf83fffa0fe0ffffabf83fffbffe0ffffabf83fffa00000649a800019fbff80f89203e03e2000
  | 0, 4 => 0x5265679b9499599b807f01245416004040ffff9b657dfbc6040a58a7c9ea9629f1e05265679b969d79fbfffffffffe9629f1e0ffffffe57fffffe5f01f0001fc07c001ff
  | 0, 5 => 0xfd8ffdbebf63ff1e00000649a8204397a7ad9a98646b66a66475265679b8000191a000000000169d60e1fffffffffc00000000a58a1804296286e5fffffffffff63ff1e0
  | 0, 6 => 0x5005659a9401591a0fe0ffffabf83fffa000000000009c00e1ff80fedbabe9ffbfbfff8ffffebfe3fffe05a75e7fbd69d79fbf5a758361569d600005a758361569d60e1f
  | 0, 7 => 0x5265679b9481599a0ffffffffffffff1e0fff012457ffc246475265679b949d59fbffe7fffe17f9fffe1f0000649a969d79fbf07f0124541fc04e5fff9fffe47fe7ffe47
  | 0, 8 => 0x5265679b9401591a0ffffffffff63ff1e0ffffffe57fffffe5ffa6fefbbbe9bfb9b8ffffffffc000191a007f0124541fc04e5ff80fedbabe03fb1a0ad9a9864696286040
  | 0, 9 => 0x1064dac004197a7fffffffffe03e2000ffff9b657fe3e6e40fffffffffdfbdf9f8fe0f9b603f83e60000000649a801c191bf5005659a949d59fbf00000000000000e1f
  | 0, 10 => 0xffffffffffffff1e0fff012457ffc0405ffe0fffe03f9fffe1fffffffffffe3fffe052650301149940607fff577dffffd7dffffff076dffffd7dffffe6ffffbbf9bfffb8
  | 0, 11 => 0xffffffffc000191a0fffffffffffbff9f8fe0ffffabf83fffb801900004406400047f80fedbabe03fb9b8ffffffffffffe60405265679b9499591a0fd8f99243f63e6040
  | 0, 12 => 0xffffffffffffff9f85265679b9499591a0ffffffffffffff9f8f7ef7f9fbdfbdf9f8fffffffffe9bfb9b8fffffffffe03fb1a0fe0fffe03f83ffe070000000001fc1dfff
  | 0, 13 => 0xfe0fffe03fe7ffe4702700241409c00e1fa58a7c9ea9629fffffe1fffe07f87ffe07ffffffffeb62a6040ad8a98242b62a6040ad9a98646b62a66405a75e7fbd69d799b8
  | 0, 14 => 0x649a8000191a000100040400400607527567dbd49d59fbffe0ffffaa9029f1a0a58a1804296286040ffffffffffffff1e05275679bd49d599bfad9a98646b66a6040
  | 0, 15 => 0x5265679b949959fbfa59a7cdee9669f7e7fa6fefbba8029b1a000000000000019fbf00000000020420607ad9a98646b62a604000000000001c0001fa58a1804296286040
  | 1, 0 => 0xfffffffffe03fb1a0a59a7c9ee9669f1e70000000001fc04e5f027066dbc09c19fbffe0fffe03f83ffe1f00700001401c0001f0070649bc01c191bf00000000000000e1f
  | 1, 1 => 0xffffffffffffff1e0fe0ffffabf83fffa0fe0fffe03f83fffbfffefffbfbffbff9f8ffffffffffffff9f85265679b94994000005901044416404647a58a7c9ea96286040
  | 1, 2 => 0x5265679b949d599bf00000000169d79fbfffffffffd69d60000fffffffffffbffff8fe6ffffba9029f1a05265030114994000000000000000000607ffffffffeb66a6040
  | 1, 3 => 0x164046475a758361569d60000ad8a98642b62a66405205679a9481599a00000649a8000199b8ffffffffd4994000000100000400400007ad9afcfeeb66bf1e0
  | 1, 4 => 0xffefffffbffbffff8ad9a98646b66a6040ffffffffe962860405a758361560160000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fe7c00007e75fff040103ffc7010a39539fe7ce54e7e7f06a05ff7c1a817f75fff040103ffc10100f95fa0083e57e808ac60c7fe031831fe00c6ac601831ab18180
  | 0, 1 => 0xffffe0183ffff818affffe0183ffff818ac60c7fe031831fe00c6ac601831ab18180ffffe0183ffff818af95fa0083e57e808ac6ac601831ab18180f95fa0083e57e808a
  | 0, 2 => 0x39539fe7ce54e7e7fffffe01839eb98180c6ac601837bf7818afff040103ffc1010039539fe7ce54e7e7ffff0401039e810100fff040103ffc10100f95fbfeffe57efeff
  | 0, 3 => 0x39539fe7c84087e75c6ac601831ab1818039538007ce54e007fc60c7fe7f1831fe75c60c7fe7f1831fe75c6ac7ff831ab1ff8000001fe7c00007e75c00c2000300308000
  | 0, 4 => 0xd6ed6399b5bb5899800001fe7c00007e75ffffe0183dfbd8188e7ae7c1e39eb9f3e1d6ed6399b7bf7899afffffffff9eb9fff5c60c7fe7f1831fe7539f3801fce7ce01ff
  | 0, 5 => 0xfffffc1e3fffff3ebc6ac601833af3818229129c664a44a7667d6ed6399b1ab189900000000006146000affffffffc00000c14e7ae63f9f9eb98d94fffffffffffffffff
  | 0, 6 => 0xd6ed601835bb58188fffffff83ffffff8a00000000000000000ffffe0183ffff818ae7ae7ffe39eb9ffe1defde3f9f7bf78d9e185183e1c61460c1e185183e1c61460c1e
  | 0, 7 => 0xd6ed6399b1ab18990ffffffffffffffffffff040103ffc30102d6ed6399b5bb58998c60c7fe1f1831fe1400001fe7c61467e7f39539fe7ce54e7e7fc60c7fe671831fe65
  | 0, 8 => 0xd6ed6399b5bb58998fffffffff9eb9fff5fffc7ff03fff7ff0affffe399bffff899affffffffc00007e7500001fe7c00007e75f95fbc0e3e57ef2eb29129c66484087665
  | 0, 9 => 0xc6ac607871ab18584fffffffffe57e8c9e39539fe7c84087e75fffffffffdfbdfffdc6ac601831ab18180c6ac601837bf7818ad6ed601835bb5818800000000000000000
  | 0, 10 => 0xfffffc1e3fffff3ebfff040103ffc7010ac60c7fe037977fe0afffffffff9eb9fff5d6ed7c7e75bb5f7edfffd6399bfff7899afffc60183fff7818ad6ed7ff9b5bb5ff98
  | 0, 11 => 0xfffffffff1ab18d94fffffffffffffffffc60c7fe1b1831fe10291280064a44a0067f95fa389be57e889afffffffffffff8d9ed6ed6399b5bb5899839539c060e54e726b
  | 0, 12 => 0xffffff9fbfffffbfbd6ed601835bb58188ffffe399bffff899af7ef7f9fbdfbdfbf9fffffffffffff8d9efffffffffffff8d9ec60c7fe671831fe650000000001a817361
  | 0, 13 => 0xc60c7fe031831fe61000003e1c00000c14e7ae7c1e39eb9f3e1c60c7fe071831fe04ffffffffca44a7e7729129c060a44a726329129c66484087665defde399b7bf7899a
  | 0, 14 => 0x1c0600000726100000060400000404d6ed63f9f5bb58d9cc6ac7ff831ab1ff8021021c06084087261ffffe0183ffff818adefde399f7bf7899e29129c060a44a7263
  | 0, 15 => 0xd6ed63f9f5bb58d9ce7ae7c7e79eb9f7e5ffffe399b9eb98990000000000000072610000000002042000229129c664a44a76670000000006146000ae7ae601839eb98180
  | 1, 0 => 0xfffffffff1ab18d94efbefc1e7befbf3e700000000000007261c6ac63f9f1ab18d94c60c7fe1f1831fe1418518001c6146001edefde019f7bf7819e000003e1c00000c14
  | 1, 1 => 0xfffffffffffff8d9ec60c7fe631831fe61c60c7fe031831fe61ffffff9fbfffffbfbfffffffffffff8d9ed6ed6399b5bb5899800001c66400007665e7ae7c1e39eb98180
  | 1, 2 => 0xd6ed6399b7bf7899a0000000006146726bffffffffc61460c1efffffffffdfbdfffdd6ed7ff9b1ab1ff90d6ed601835bb5818800001c66400007665ffffffffca44a0c16
  | 1, 3 => 0x72611851800006146000a21021c66084087661c6ac639831ab1898000000381800000810fffffffff5bb58d9c08108000420420006efbefc1e3befbf3e3
  | 1, 4 => 0xf7ef7fffbdfbdfff9291280000a44a0002fffffffff9eb98d94185183e1c61460c1e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 68 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 68 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 164 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 164 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 164 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 164 then wireAt i else 0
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
  | 4 => 53
  | 5 => 391
  | 6 => 2124
  | 7 => 3091
  | 8 => 775
  | 9 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfba7b541f5f35673f44e1fd8f3987854ec28adb9e5c3feb0d4616b20d4179331cd120af0cb7cfabfc4320479c1a0c251bd4193d2bad0cb4cba34708ab1546a13aed18ea7ab3647aeaad0913ca5ff887ba07942d6a05fcb649858ad48978ffe52948c862393cbfe8b93852f638ca760318bc6325a80a794fd7fc6a4df7535e4ee701d4f946acb9cef696d5b5b672bad845d9a161a53a29d2747c53869412a1a6a3cd0b2af34b8ca97331982ea2dae75722ce5c67c2b50b64b21db30312112813b1f545417104994080b0a033a0a37aa61017b93d9
  | 5, 0 => 0x338ad540337056af315e75f23040d22f3024c40c2fc21c0c2fa211dc2eec993e2ea9d5cb2d68c1ca2d28d2502d0f5ade2c472a0e2c227ef52be75f80296b761c291c4eaa276d955c26b262ce26852079266bed1a261a36b52537c9dd24659ea72409415d23281d76212f29a52117f3081f8be5551f0514b31d8be6a31cce94b51c37465c1b98398c1b67c49e1b2d5dec1b1f4842196d426b17f8148317ea20e516bdd3fb164686e71599dd08153116fd140ee6bd12d5ddf510f321e310f126f010c494840d435e3d0d1f3ba80b91713e0afacda50915001207d94baf049029d8043e737302caf74902b16ac701385f9d00a79310006e22ae0058746a00216519
  | 5, 1 => 0x58c003355897a448586e6dec56b4cee056b131a6564b7b345569b075551f834f541126bc540966a4533a3934532014a1530ffe33521c9571517a727350878540505e1ec95038a35a4fa7b4544f3811ad4f0e451d4e208d4f4cecbdf44ccd3c854bdab55c4bbe96514abb86ce4a9ab6164a6708ec49081e6a483de17b47e3d47347186cf547138d1f470da6cf4661c6c246495030462f922644c74bd5448b230c44266a2b43d39740439ac93c430ae84a42773286419f465040186f5c3f46e8833f353abd3f00195b3dec100e3c7a844e3bf77ec33b4527b439c08011398e1a173930813d38910ad63826821238224a2937c5def134df3d9e3486e41b3433a56b
  | 5, 2 => 0x80d21ada805dfe838038e7ad7ff640df7fdc55187f9ed42a7f927d297f0b76267e81360f7dd0f5ea7bbf2b917bb7eaf77b76f3e87ae0e1f779aaba6278d96c1c788cf4e87821a70176f7e4b776eb9fc575ebb66c753f00a5740dc41873d7c982733830e57326994571c1416a714da2f86facee716f50986d6e55eb0f6d8d0c8b6d8196d56d7d6c5c6d1bac496cfc075e6ccfd0786c0fc30969f9838d68d8ce8367c2c09e677e3c886776795067621d7d66d4d38066b9b0646660e95f664bb54465af5a8264e042356491e7c76441b32d643e06ce6400a2ed60692cc55fc7d3505ee343745ccf540b5c6a7e5c5b57e10d5b0c447f5a4c789f5a0076415988df75
  | 5, 3 => 0xaca99ec6ab803006aaec80c3aabe2841aa95c86daa4aa22baa3c60daa9f9eb9da8d0fef2a7229f39a6cfaf96a664b13ba59c9e96a4b43be9a3aa02a4a339f2d9a2d5a110a2ab0724a175fd8ea16e406ba107934ea1054bb8a05fcb649fd218db9fc909d09f13624c9efa66e89ee294dc9cbc981f9a00591899e5f20299781c9298c763079865de2b962c72dd95522b87951df785951bb51093d0fbec9329663a93280768913ee8a890a4fc089096f073907ad1688edce9b08e2b23538e12acc18dc33a8b8dc0f65c8c7ca0418c627c798b01af888a4596d288b1963987fe570c87be3c7e8683fb4c8439b99683de060383c0db54838492b981c91b2a8155e7c4
  | 5, 4 => 0xd4a989a6d39e680dd2e7fb73d2b82f31d21d8e41d215559fd20495b1d020c454d0076031cfb0fb19cf259123ceebeb03ce9fc0d9ce864967cdd4830acdca49aecdca1e3bcd561a29cc8d6b33cb365770cb069237cacf3e0fc98d7b4ac9404dc1c925a691c808a67ac76e92f7c642de1cc5b011cbc5969a59c57a01acc4618fbdc3bbd488c36a3b0bc2b30426c1bac607c0d31626c0ae1d71c001c4a4bebb5e92bd766b55bcc6cd47bc2029b3bbc47e00bae0f8dbba8d9207b9d23071b9c35518b902cd80b8cdd5a6b73ad2b8b618f5a3b5b29459b41c5d27b3c314b5b27e4f1bb2190048b1dc62ffb1c2a4cbb13ee4bab0fd014faf927f6baeba4cc6ae9b4e1d
  | 5, 5 => 0xfb26cea0fad025e1face789ffa5b831af9df9bd0f9d156a7f848b08ff778be0df6efb332f61c5141f51eaf9bf4d1bc58f4c3beb5f3db3cfef39295a1f2bc3f90f2aab3c2f232308cf0c7ae45f08b73bdf078a4f9ef329e14ee5c5b0fed2c7a6ced0f7ed1ecdf118deca50462eb693e8ce9c3dc9ae9b5adfce8d50a85e84b9ca7e848ec2be82829aae7e2bbfbe73a8f98e613ba63e5919adbe55f75bfe545fe4de3c29943e3b0ee1ce3169c27e30dad76e2f15a5ce29616aae2893815e27862c7e26733e4e09721d4e033b48fe0091b5ade946ce2ddf3f667dcf5299edc8d4e0adbcd151cdb388d9ddacfc4c5d9295f6ad8e5e483d6cba043d6056319d592f958
  | 5, 6 => 0xfff1c553ffcfb9a9fe4c1c58fd5a4c6bfcf64865fca9189dfbd0bee5
  | 6, 0 => 0x83815cf0831dda2082afc4c0822352a0807ec2507a3e6f10786e40b0777814a076aee610731563907198c070707f46706fd6cfc06f1fcc906e4120e06d07dca06cfba1206c7f30306a36b22066b0f6c064e22350605385c05fcea2e05f6923405d5681a05b9490f051ba76604fcde1204bab5bf04ab889204a7d899048f6987045180a90446b327041ece22041c3a26040824fa03e957e403c4fe950394c16c0378a261034978da0300408a0288e8ae022fb8d801f0e64e01c25d55013eb271012421570100373e00e49a6d00adac8800918d7d008758fc0083edcc007975a80068a47a00517073004513d3002991c00025703a000e8ef600047022000301c7
  | 6, 1 => 0xfb8f0c60f5602400f2302490f1defac0ed385cb0eccb7400ec0fa9c0e98ea110e8f93fa0e8d46b20e79a70c0e7613bf0e6587360e5708680ddf36750dc9e8460db4f6d00d7e8cc90d7964310d5ef89f0d5d45260d3fa0580d35a67d0d29fe4b0d2579640d1eecec0d1acb270cbe3a530ca19cee0c83cf250c7c8ec60c6ad7a30c67b01a0c4167ef0c3c15910c0522f00c02d4f80be416bd0bd3fdcd0baf1a7a0b4115320b3299510b000d2f0af1a0fb0ae213d90a5526860a41e7950a1508a10a08a1f709be8b39094c0cd009213d85091940ce0902a31f08ee59f708be569a08bc761508af83ee08a24785086ebb0b08677a7108626df0085fa0b7084d6b1c
  | 6, 2 => 0x183f49f3180308c017f62c1e17c2571b179e684917907293176d4d291700043516e3e52a16db506c16cab25b167d587316613968164ea7ad164df88b15c242b215b4b472159ce150157e4a8d156753ba1565c113155c635b153116fd14c3af7b147f50a0146c7457145bcd4f1447a9c114398571140b2f1813ef100d13ea7cb313d424f41392035d138855d6135f448f135d038e1354242b134c7bc71312232012f1634812d081d612a155e412790f921263496112621f1b1257b2d711e9a1e111dbd3571154d7e6115338381138b8db110ca0f310d807ee10d637cd1067322d106634d41047a749103f0989100cd1bf0fff842c0fecc5200fceda810fbc9d25
  | 6, 3 => 0x1eb31add1eb1f1c01ea25ccc1e9d41a61e85a2da1e5a67f11e403af31e20497c1e15aca71e0ebce01e06914d1dfcf6211df78ac61df29dd51de0d7161d951dee1d885aaf1d8731951d7649f71d434a601d2af03e1d17f6f11d062a821cf106dd1ce6f03d1cc88cf01caf8d021c7212bd1c6f46941c55f3b21c3da4741c3d0a051c2ebd6e1c1d3c7a1c0351581c011d6f1bf6c46c1bc7350f1bc200a91ba1340c1b9e21181b804de21b7b38081ae2dd9f1abde3d71ab9dc0b1aaf635a1a832db41a7085d61a3922801a29af2119c0df9419b9e3c61992221b198315c71957f88e193d7d18190251b518fd438c18f0eef918e061c2188d7838186f0a60185d09cb
  | 6, 4 => 0x25f7fd68259f3c10258f5dbe2525a45a25253c1c251e6c7c2506d21f24f85d3c24ebd94324a87cba24979b832476218a246ca61f242d65342405e1ac23f9927b23ef91ff239c90f92356c91e2350e351234c5d1f2337e7172329b04723123a7a2303181122a991f222911b60226689bd224f385b220c98ea220ba31e21f40ce021f14ccd21f079df21ef841321ea5238216eb1d7213c159d20fc5a0e20b3bb6a208ec236206150e220420bf5201e58532009ce721fd8225d1fd528dc1fc2554e1fbb6cd91fb9ae091f8be5551f7a5f171f6d599b1f575c471f52b37a1f4827ec1f3d92af1f39b49b1f3700521f1f559d1f1d95901f166ac51f00c28b1ec4a889
  | 6, 5 => 0x3002663c2fdce7422fd560472fc32f732fbaf9b72fb9413c2fa9d2c42f8db3b92f73b22c2f3f92682f284f402f08539b2ef562462eb0e8e12e2c89422e106a372e0562622d0f5ade2cfbeff22cf7ddda2ce48ed82cd743082ca1b1c52c4d04d22c3801532c3496232c30e9c82bf0cbe32ba351312b9d023f2b80ca6e2b74cc5d2b6a58a12b6745562b30c0792b075ea72acf04112a770cf72a61ad512a216ef42a13d91129f9d60529b0dc7c29a7192f297542682931bb0329127e0428f54f4928eceff828d9303e28d0d0ed28ac410c28a0263b2884073028771c242829e57728174d1f2785cf3a276e0771273a158926d5bed5268be6f82627ac0c2611ef1a
  | 6, 6 => 0x37d8fab5379277f637769ccb376f43a3375a7dc0374316fc3715168336e418f236c7f9e736b459003627f5e53625a67b36236d0336223eb236152e7435e04d9c359217883571a6a6356419183554c8243527407335238cc53501a20d34b0c9a3348f34ee3454d2d4342c80313416e88733fb969733d88edc33d72bb933adb371339958133379410433392676332efb7a3315c4ca32e3492232b1fb0f329f820d329a3a9d327eb8fa327e1b92326efc223264f176323f82313239921d320c613131f2271731e6fe3b31e3562e31d7be6a31b4611031aa9dc3314201063120d9413118c3b731183ee730f8d5e330f1e8e93069b4b9305c30e93051d701304011de
  | 6, 7 => 0x3f17a4f33f0b3c833ef656773ee1edc43ea450323e98e4ba3e7fbfe23e7aa4bc3e5d6a663e5528a63e47f1913e1cee533ddcfed93dc387673d79e45a3d7281043d6089e83c7cdc153c6e39653c46c9e63c1fe6003c1a6d1b3c036d243bfe51fe3bde21623bc15d373bbf824e3b589b1e3b4add973b2b900c3afe21093af4c7c23af2aac03ade61983a9f37cd3a842e223a5c3ff73a558d143a17498a39d1ef6039ba1cff39b786bf39af7835399e1a5d399dfdf4398e1ff7398d96b9398577f63976e8d0396d0d9439416149393e24833930813d391db6a138d04c9538a6759d38a1f93938591bb5383cfcaa3829bbcd3817fe4e380cacea37f78a3937e06bd6
  | 6, 8 => 0x44f3068a44a826b8448e2c7644424cff4428a7a344266a2b44248338441ad4954419386644141d4043f8c5da43e0c82343d6f59143cfd02243a0581c43913be3436e6660436dcf8043185da14307135d42ef9d9042c8851d429ce37a428f7eac427865f0420cd9b4420563aa41fc1aa241ef8bcd41e1e98041c4107941bb9a6341b3e59f41b298c341aaea15419f7b584195714b417c731c41655cc9411309ea40fc5bf840d3d12940d2dcca4098e17d408252304068079840642ce140561737404be88d404a959b403d0eb4403bf8274023eb393ff718f83ff16fe93fec79283fd9045c3fa0c5c73f9164523f7a215f3f5e02543f52cdae3f4be5e43f39563c
  | 6, 9 => 0x4c75e5c34c2c365c4c00b2ef4bbbef6e4b8c9fbe4b7a5e404b6ab8ed4b6882954b5105aa4b1937a74af512b84aaa983a4a67c0f14a5d7ed44a5931d54a54700d4a5305234a47148c4a3f106749f3106149c48c1149a43f954990c21d498f90204953dbef4945c6454924a65c49105625490e713e4904b99848ca530e48bf213648b3ecce48b0efe448ae340348a215924898bf59487d895148616a46485eec6b481acd0447f58a7947edb25c47e55dca47d81d4f47a95bbc478257444768140c475faf8c475e121b473751574727ecd74681bfeb467335a8464ff95646050f2245dda18d45dc0d8e45c18282457435844567ba48455c967b4542974f44f4f3fa
  | 6, 10 => 0x54da96b454ab9e7c548796e45450ce92544abf645445eb575440b4b85434af87543235ea541126bc53f9d81f5394ced95378afce532f33b3530a71c35307bddb5302ce8e52a3c30b527408c6525372d9524a998e5216f533520b442651f4736e51e4c76e51bc27da51a19956514e9b79514e47ad5140defe511e2e7550e082f950bc282f509cd51c507a3749507206525065f037502f25e1502bca814ff4d6524ff036234fd95eca4fbd588e4faa3ad24fa235a94f7123154f1cb41e4ef874754ed7b3344ea245114e7d75074e4a7f944e430d0b4e346bfd4e008ad04dc646bf4d9ec4ab4d82a5a04d7f14734d461be34d0c83bb4cf0e7864cecbdf44cabab4c
  | 6, 11 => 0x5cfcade65cfc81f05cdb31b75cbf12ac5c9cec6f5c8d0c0c5c6539465c4f0f6d5c286b0a5c141a6c5c03988d5bce76f25bc68f3e5baef4255ba3e3c15b95e0415b79c1365b6abf2f5b3e0f315b2497bf5b1fa2ed5b1b35755b0c447f5aef62005ad04e985a84b7115a6898065a4382875a18c11a5a1793c95a16381559af527658d97aa758c0033558601b6d583ac1a558308ebe57f1255257c1d35857b621b1579430855791f41f5715f34b56eacacb56e02dc256d8486b56ceabc056c3ff4356676abb56391239563546035626c735560c460456040f6455ea5fcb55d759d955c58c2355ae2da6557b785e5574d595555b93015538787f5506fb8554e427b8
  | 6, 12 => 0x657e37b6657bdd5c65571a7b654d1a696530707064f420e364f0fcf964d4ddee647db778643cda9b642f0ce663f0603563e049c763d4664463d4412a63c42abc638e5c0563506ac86349eed8633446a96330c90d62c5ba2062c1c8f562bf695762b5bcb062aea00c62a5e83362917526625818836218d1f661f30bb261cdb89361cca55661b4c79e61a02fb16147d7fe611689cf60f2c75d60d1214e601390d55fec3e365fa811225fa1b2065f3dfead5f3c4d2a5efd8b495efac05f5ed95e585ebd3f4d5e7647d05e5fc04c5e51950e5e4b420f5e23cc375dfef0615dbd09885da0ea7d5d7973795d7623665d7205da5d574cf75d3d8ec35d2160455d00d5ca
  | 6, 13 => 0x6d70ae8b6d23c1d66cf4fae96cbcbcb06cb14bab6c6695ac6c3f291b6c2907696c1807e06beb32206bc21af26bb68b8e6b6bbe3c6b3068026b2757176b18efac6b0eaaab6ae4767f6ac262ba6ab4a2ca6a8fb0106a85495a6a36488a6a2d6e0669f6904669b3aec96997a5f569904ec969742fbe6913149968f3368268ef6b7e68b4ea5a688508a66882bb6b685e81036854c0ee6841b73f683dc39d683a6fc0682bbc986818719c680e505f67b964cf679e856d679d45c4679ae3996768fb69672d9dda671d4c3d66eb32ce66c2038a66b6070e66ad06a56683e9fa6669efb866631d84665f2301665be2d36644626c6602a57f6600764f65ef096c65ec5cf4
  | 6, 14 => 0x740275e173cb755b73c08ab073b4b0d873abe29773aad1307397f90f7349997a73431301733f931a733d225973308c5f72e7d4d972df63b972d0bb38728a458f72887291728507ad7281e10f727acd8172185ba471eb6c7271e8a73c71dd35a271bdc81471b5220c71a6fbaf71a50fc4717ed562717e71e271722ad97133c57f712f8fd9711184517101e24c70f5654670cbe71e70beabda70a4d22870a28ccf70966707708ff03a706335bc7062a4da7058a85f700265e66ff342086ff255c36fb38f086fa20a016f50986d6ee525036ec905f86eaeb40e6e8960b66e51a9056e11cf136df92da16dc5f6756dad09356d91a89e6d90ea2a6d8e8e106d8196d5
  | 6, 15 => 0x7b4c635c7b3832d67b2be5117b10d2d17af8580b7ac2f05e7aba34247aa3a7997aa07f6a7a8bf7257a7b57a07a66d4fb7a4a4d317a392a017a118f6c7a01335f79fe727e79ee1c6479e5145479c6eba5797dbda17973fa54793ceaa2792b2952790665c578e204d1781e46a4781b33927802a9b377f7ea0d77f6c0f377ba67837789fbf87789f0e877845648776ddced772b774f7722e47276d8126876c446d476bbc64276b1416876817c2f765d25e476586bb076148ad975f3859275e7ee7475b08dc975a1cba37594edbe75946ebe75919f16756f724f755bb677750af6f57508654274e3811d74de834974d7b92474c18ace748e244c747f864d7449cf19
  | 6, 16 => 0x83b9120a83a77b6283a3063f837bf2f3833bb76a83227bcc831356d582ebbf9682e854ba82e81c6882cddfd6829f8f338215ee1b81d06ec881a085928185c3eb81804d11816776ee816739b28162e800810de35080d94e8b806fd22e803ef7878030c0708024739e8022784680087a698006593b7ff3185e7fd473667fc989e77fa9c8677f5a433c7f5536bb7f1952057f140cd07eee69037eed42a27ed6479c7e5f34707e5f215d7e4139147e385f017e3319297e0461227decc9947dce733d7d9fff4e7d7f7fa97d4d16e87d3b03377d2d75a97cc3ef927cb842fb7cac11da7c9a803e7c6a6f227be8b9e17b824a297b7870997b74b6bb7b6882677b5ed7ce
  | 6, 17 => 0x8c120bcc8c0b847c8bf6582c8be33e2a8bceaa128bcc78038bcc4db38b992cb38b72196b8b3305c98a88ac2f8a6c8d248a616df98a5e7ead8a51a20b8a3084308a09dbe589dcc1a689d3f35c89c9f8de899111df896ee05f895ecddc89206f7e88f90f7f889d2dba8888c9e78859ab9d8815c63888102a5f87d7f7fa87b5d5b98796c7e587851d81877fb55b877be883877aa8da8759faf88757a09e871da21e8712b36d8700e4cd86e0048c86c9901586c6154486c5246086ab4a55868c1010866236eb864aaebd85f32d2e85d89ac185bc7bb685b9f8ca859b6cc384d4857f84d183f984c0b82384bd95088460ce7b84284d8783e3c9ac83dac5ce83d53115
  | 6, 18 => 0x92797a6c926b97709249d2bd923f7dc092346ba191fa288491ba98b891b5cf7c91ab41939199b071918ea45b9166e12f91605ab6915b56b191461c54912f6c5f912beb4b9117a40390fdd2b990f8b79390ef937090ee02ed90c0e84590a4c93a909c0ef0907fefe5906523f8905300b38ff093db8fd0a51e8fb7386f8fb70eed8fb21d498fb14b448fa1b9b78f7f6d178f6d6be08f5181a38f3562988f346e288f332f468f2bd8148eff85188e987ff28e66fb288e5f80668e0f9d788e0463168e04220d8dee73298dd6adf58dcf88ee8dc13ff38d9ebd0f8d5b61c68d3c4a758d056c258d031a598ccbfbc38cb50b7d8cb06da38c98ec728c8faa1b8c7e0159
  | 6, 19 => 0x982ed721980c8b649807703e97f896a897d37d2e97b992b497b84697976e5e059761b95e96ff4c8696e4288496decdf996d50aac967c4a549664e22d96550868964baf219646d19895ead6b295bac8cd95a7389d95a4ba8b9590741a95889b809587cae8957e3fa2956db067954871049537d41b953097f4951ed643951da2799518e59b95125a25950f7874950e6e1e94e6073a94e566a094e3193a94d6d52394d5e04c94b51c3a94ac7e7a947507dd94681b4d9438bf42943440dd9427161d93d7a96f93d01c3393b1b2da93a313a293978b8a939593cf938cba049380d306935da5f39357cffb9355fc4f934ea0e1934dee1b931a623b92b5799092b43b51
  | 6, 20 => 0x9fffdb5c9fe887a19fe3bc519fe024649fd07b749fab56219faaeeb09f92d7b89f856d6f9f3efe6d9f0d7f999efa66e89ef4993b9eead5ee9ee9d6a39edf4fdc9ed1edc29e39d8ba9e3729889e2436819e183da39e1381d49dca2caa9da0b66a9d13f6189d0ad8bf9c9207cb9c8673be9c7c69129c6d83e59c615b609c47671c9c42983d9c3ca0b49c0a11499bfb927b9bb8e5569ba3ea5f9b84d65d9b76d3f89b75da539b6b80c39b5f6eea9b5980e39b2497699afb9c289af914c09ae229079adf7d1d9ad5bb219ac491429aad880c9a58bab699d7450799a1c89599943b9d99515d6a990e987798ccb57298c546b29890d5d29859fb8598599ab8983270f6
  | 6, 21 => 0xa8d53663a8bcff48a8a0e7a2a7dced66a7b0e629a7982f90a7773005a6f4d029a6b048c1a6a90062a688ad6ba6828848a6697326a65a6459a64b0fd9a60bea81a5fe3e12a5833ea4a55a85c8a54c409fa52e65f8a52872ada520a401a516e611a510b0e2a4e91d28a4c417fca4b8ec9ca4a48e48a4886f3da471e8b0a448051da405b09da3ed2068a3e8c3cea3e62473a31a1b90a318f276a2f3a805a2d5a110a2941cf5a26a9d2aa24392dea23191e2a20a54d3a1fe4785a1ee35c8a1d9e057a1c1ccdca1a54d29a17a9d33a178af07a14c8128a144da04a144aee8a0f5fa86a0cdde18a0adc2dda09a4dfea088617ba0551eb1a04ec49ea04d3544a04ca650
  | 6, 22 => 0xb1d5974cb1b97841b1b6950ab199d008b128f7afb0dc712ab0b54f7fb0a2646fb0864564b0671a72b0521d8cb04b2b3bb00b13d0aff51929afd7acf0afc31560af947203af1f7650af1d7d4aaef48215ae5de8edae4d468bae334c49ae2c54bfae294bcdae140954addddfc1adc1c0b6adbf016cad8499d7ad70c4a8ad181f45ad002f3dac9786efac688f84ac646f71ac485066ac2d654dac227d08ac0f949fac0b1b4fabe90ca6abb884e8aba5bc20ab9c4f11ab8702d6ab81f1c7ab768fc9ab57b896ab4aa3a1aab7ccc9aa9578edaa94659eaa77fc9daa363e53a9e9bfb8a9e5a994a9e22e87a9c70650a97e242fa95aa546a93c30f2a8fc3611a8fa3d0b
  | 6, 23 => 0xb94e942fb907cae1b8e44ff7b8cc61abb8c830ecb8bdfc6bb8ba913bb8a8cca2b84a2a37b839177ab828672cb81cf86fb800ff14b7f890fab7c699f4b7a9d598b7a032dcb75a02e4b73eb158b73d5e66b732aa39b72db5ffb70c5b36b67e72dbb675b79db650cb1fb625a29fb62434aeb5e47a3db573d38eb53ea0b5b525d41ab4fd3cf9b4f9fca4b4f821d3b4ecdb8ab4d14532b4b34362b489e190b425e0f0b41b4102b3effe1bb3cbed9bb3716fa1b35435a7b353fbb0b33c1df8b334aff3b3335f65b3211046b2f7c551b2d8073cb2cbb46cb2ca2a4fb2c9c62fb297ea32b27088ccb2590ca1b23fd3a1b23cb867b219bac1b202360fb1f660dcb1d61835
  | 6, 24 => 0xc08fe1eac05e98cac057865bc0443dd7c02b4a14c021bcacbfd77b95bfbfddfebfb78a53bf94de5dbf62d085bf534d79bf4947a0bf47d025bf2bb11abf25be23befb0668bedee75dbed39a24beaeeb87be94358dbe6c0c53be50c7edbe15a683be0aa49fbdff7b02bdec4223bdae4f7ebd8b0238bd7e1980bd79ea5abd5dcb4fbd519d95bccd7316bcacddaebc869e70bc828c39bc406034bc3f7e7cbc081bc3bbf17f0bbbeebb1cbbe99ff6bbe7745fbb975e1fbb67b744bb51f8b5bb36e3f9bb2e7c4dbaf44d72baf08d63baa878b4ba86540eba7642f1ba54c67aba5472a8b9ebe377b9dbcbaab9c79292b99555f6b9849074b97e7e9db978b6d5b96d1aa7
  | 6, 25 => 0xc86abb00c836279bc81b331bc7e1d619c7a8a541c79e9a95c7453826c71e934cc70a293ac6e30cd1c6e2ae96c6b43e1cc6a847e4c67509f0c64e37d6c63e6243c5eb3d40c5e7d34dc5d87d1cc5969a59c565e7b0c5379c1ac51cd5b5c4ce946cc4c770f4c4a09ed0c47fab1ec47dcd15c4756e6bc466ba13c3e83523c380598fc36a3b0bc34e9aafc3447588c33c9fe8c3327ba4c328446ac32080ddc2b30426c2953df6c292af2bc2908f88c25553b6c238bdf3c21f4490c1f7db57c1f779efc1d8bf60c1d72ca8c1a740efc19e7bd7c1859b13c107745bc0f9195bc0dcfa50c0d1ed24c0d05c7dc0c020cbc0be2928c0bc8d7ec0a55e7ac0a2a7aec0a20a1d
  | 6, 26 => 0xd04aa430d0391794d02ccf8dd010bfaad009a1cbcfe0889fcfd27c3fcf93c43ccf842b55cf602476cf44056bcf2acb5ccf235789cf2249cacf20fd2fcefdb3aaced57ba7ced0a39aced06081cea2eea6ce590d19ce2aa9a1ce10af5fcdeb57e1cdc1748bcd1f1f5dcca4444ccca2e0bacc9ae08acc76bdf5cc7028e0cc66e06bcc469382cc1050b5cbd89bdacba47f9fcb8d7a47cb45eae6cb4028ebcb351baccb0513fbcadcf500cad7f953caafb301ca98c28aca7aa31dca5e8412ca555fb3ca382308ca2946d0ca1f782ac9bf919dc9a5e4a6c99e213ac982022fc97e144cc95b8745c9515ec1c9492f5cc906d09bc8f7b4fec8a2ab1cc894724ac8946221
  | 6, 27 => 0xd923654ad91f3d2ad90a4bbbd8fc9c9fd88a44d6d86e25cbd85670ded848c67ed81e5eb5d7c052a8d7b9b872d7b48be8d76b1648d7624978d7504440d74f96d0d748c9a8d6d9003bd6d3e515d685d61dd62e2e35d5f868acd5cbc15dd592d6ded52ecc86d515bc46d4f3c4e7d4cc76ead4a17abfd49d4d56d49bba90d49738a2d4700111d464cea5d44dc026d43ccd5fd41e6794d3d21d12d3c53693d3b1db77d37f8013d34e9bedd341d838d3121309d2d70d73d2d27927d2a72945d2366fb7d235a858d22160d8d1f9e0c1d1e6d712d1a4b9cbd19d4fedd19ba1c3d12f78e9d0fb3992d0e8fc21d0d21038d0ccb542d0b9d440d0b5f12dd0a0e1b0d0522678
  | 6, 28 => 0xdfb6640edfae8f63df30b08fdf08ff66df05bf38deeb40a7dea4ce9ede9c59b6de9a69cfde88af93de7e4ac4de762d33de6f91ebde5e4f7bde34a0fade23bdadddf9dd5eddf045ebdde0719cddcc2874dd70952edd6e0becdd54b222dd3d6f34dd3bec44dce832d4dcdca018dcd95feadcc1cc20dcb45dd1dcb1b69cdc8a40c4dc7e42a9dc520633dc454d18dc37da1adc3035eadc2645f4dc25864bdc1005c3dc0f24b6dbc7a6b9db9fae04db7a98ccdb674a57db6053b6db4fc498db4a2f97db48dde9db3d0604db1e358cdb174aacdadafab2dabedba7da51e35bda41a7d3da14dabcda042a6ed9f8bbb1d9dbef77d972b90cd95be1b3d9455138d932fd7d
  | 6, 29 => 0xe75484abe6fdde71e6fbf662e6e0b2d3e6c011ace6b98fa2e68434d7e66815cce6582d16e6167ef1e609e51be5afd07fe5a9227ae5a082d1e58d036fe56df1b7e545fe4de52c3125e4fda387e4dd52a9e4bc2b5ae48f4c2ae452d181e448af1ce4479751e43f73a6e42d77fae40bf4cee400d0c6e3d39e99e3991e46e36d6277e36c5bbae336fd04e32fd0d3e3233097e2fce045e2f0c5f4e2d4a6e9e2b02e78e2adb066e2ad3a4ae2ab8598e2a96b1be29850c0e24eb7f5e1fd7feee1e93b53e1ba93a6e1382891e1239367e1081dabe107745ce0d6c9aae0c3d407e0baaa9fe0a7b4fce0a2cafde086abf2e015230ce001ce13dff376b5dfe5e2c9dfcb16a1
  | 6, 30 => 0xef853518ef84ffaaef50427fef15b334ef01a537ef00ba9feefe6045eef99429eea58840ee80078eee771cb6ee35c70bedf21c7eede78443edcebd76edc8efe5edbe303fedb336d0eda95627ed6ceb63ed6b46b5ed6474f1ed5d999eed53cdf8ed4c9b35ed417a93ed0264e3ece0d73dec8d748dec8467e1ec6b21dbec4fc5bdebffb686ebd9338eebcf7041eb80ca4deb3f07e5eb349510eb22b29aea8a381dea899a7eea88d5f7ea80ab11ea70358cea295faeea10154be9db0dabe9726b97e971610de96551f0e95d70a0e95a7ba9e90e73a6e8fa3cb5e8b8aa7fe8800e32e8662453e84113b3e7f8ae74e7f56e46e7cc2f50e7c963a9e77f3a88e7589073
  | 6, 31 => 0xf80be39ff7e6ee25f7cacf1af7bb50a3f748795ef7142b87f6cf8829f6a644bff63f3f99f63670c6f627457ef613a248f5fa2ad6f5f0455cf5e0bdb2f59189e7f5885dfdf4ef6594f4a9da00f481604cf4535373f43d9f37f42dcc02f429f201f419e681f411acf7f3fd241af3f43942f3ddf90af3cf99eff3c2ecdbf3c1d9fff3b8cb73f381e179f33d649ef33b7c76f323884ef2e7ec39f2db82acf2bec274f2a40e3bf22e59f9f22118ddf2053e54f1d743d7f1c43a28f1b5b929f14afad2f1211700f0efc0dcf0d41a31f09fcf26f07bef95f07489d8f06a4433f0483f81f03d612cf02f898ef0060d04efc5cc7cefad403aef91212fef8d31d7ef88eb96
  | 6, 32 => 0xfe1444fcfdfd3272fdf9659afdf825f1fdd5b7c2fdb63b6ffd6e2b72fd5a6c68fd4df844fd43925bfd3733c1fce662cffcc595eafcbfa542fc533e21fc4540c9fc2f1b8cfc2da69dfc1d6b15fc026f38fbeee6c5fbde5336fbc17a01fbb63b97fbb38d52fba0b5a4fb9a1c8cfb976602fb51fce2fb4f0110fb2792adfb057a89fb00f4cbfaff288cfaf8a3a7faf4adc2faea6cd7fad1a586fac7f747fa892f15fa780923fa6146c3fa609a58fa5d5245fa4a666efa447b4dfa3cc70efa331e36fa1fe52dfa149baaf9dc0349f9db2b48f9c17dcef998ace2f997bd61f98d3709f98a523bf96228a0f92d103af876a225f867a7ecf8655628f84debdff84b88e1
  | 6, 33 => 0xffbc730effb29877ff8ff685ff8f87b0ff8c10b4ff6ff1a9ff235f75fefac24ffeb5232cfea16b39fe8ae82bfe1cb378
  | 7, 0 => 0x51a8f31050deacb050cdc2204f1cbc004e70ca904e1f88b04de96e804da22f204c5d98004ba5af104a8471c049fe58304950f4b0492bd91048eb85a0483c678047d93b6046ebbb0046a52d90451bde5043aed2d041ece220414a87703fa650703d235f903b5ab9d03a7a7ad03a5aea7039a82b70394c16c038faf35037a645a0331cac603310ba90330158a031bbe9f02e770c802943f91028f8272028e484802798a000269e5b2026929af0264040f0248d91c0229321f02166ad3021284da01cd4b6401ace79001a4b0240186803b013a8fc70129179e011e70bc010ef48d00f4ccb100d67cf900b362770083b1f3001528ba00132fb40013291c0008aa45
  | 7, 1 => 0x979da5909646595094b95710938ce9609213d85091ec22a09193e1a08ef16a608be569a089d8c4e089c4a3d0898db2b0895d5190892ea83088c5f0d087bbfc2086df8bb086b05f4084c4a9c08130513081030a60807ec2507fba0f207e1336107af212907a1618d07957a08076287e4075c14c1074f29d7074d7544074bbea70749dc200741793606fad7ee06e0c14b06d43a0c06ce10a306c7f3030695ef060694c23506872e770674bcee066a09e20657c760063ba855062201650620bd3c061d2a770612866c05f4be1205eb305005deb16905dba0bf05cff7de05c6c8a205ae70890599140f05927dc10564e0a30544cdf6054231a60532d2370529ce7f
  | 7, 2 => 0xe3cb2ed0e2257fb0e12777a0dfc2c400df47cab0df1acdb0ded9b600de5c3200de050250dd3027b0dc5d9140d9a8f580d95e17e0d8247cf0d79c2730d67a3c50d3e95480d2f75e70d11308e0d076aaa0cbd1e1e0cb2e1170c9e3f430c9832b90c8e99850c76b2fc0c6db1550c5e0d880c56f7340c4ef20b0c4a18d00c1de1fe0c00e6c10bb9a7120bb521540bb355150b951c780b8e7acd0b7013800b6fa0600b61c6690b388be20b22fb1a0b19df0c0b19a1d30b198ec00afd82c80afd6fb50ae213d90a8f57d10a8b17ec0a75aa570a62d6230a3a77c00a2df8fe0a2c36150a0eeb5709daaa4409c8116509c62c0709c2bd0d09ba7b66099eb62f098ff9d7
  | 7, 3 => 0x1416b203140370d213fda56313f1bd2713d96afb13a474e113935b94138f9406138eec7e1388ade51383ce79135a294c132023a613196f6512ebea9a12e220cf12dc3d3312b1545a12a3ba5812976fee1288b0461280a9ed12661cc6125a50db1255565b123ced821227f09d11ffda5911e4d9b011da0cf911c9fc5911b971d61182c6e9117b604711566e12114d5ad3113b858510f7dc1910f5bbce10d99cc310beab7410b3579010ac283a10a28c69109959ad108dfb00101ba3370fe6a8890fd78bfe0fcf05c80fc7c1a20fb57c4d0fa62cf90f94167e0f7d0cdf0f4f503c0f3f21540ed4fd100ed015b80eb15efb0eabb3050e8ac5720e7d397f0e3e7706
  | 7, 4 => 0x1a939d131a2a4da91a28899f19d7f86119a909b81974179919728323196926bf195664181940e06d1937c60519324a891923b8f51922e794191d9692191ba6fa190d0e0418fc80cd18e03e2118d8479f18d661b318bc18ae18b1f4be18a99743189ff9a3189eabce188635af1862384b18491f3e183e1ce4183b1094181f27cb17ec8ed517e17fa417cd36ca17bc20f017bb9a5717b900e117a629521769b970175cc03e1747ce40173acac3171f6e4f16a2410f167d5873161b607615f6076a15e3d4b915e38e4f15d9e85f15bebdd615653d6815588ff1151f94c71515e261150375bc14f0be4514aa2e4d14a63cdc149bd0a3149a4ea1145be6f114283706
  | 7, 5 => 0x1ebdfcf91eb80c511eb51be91eab76571e9ba01f1e9561b91e7f81141e62bed11e415c281e052f871dfff1a51dd645d51daf8ff81d9d28b51d7f6e6c1d64beba1d5f696b1d1ff9bc1d1f042c1d1b9c591d0839f91cf9bf5a1cf95bda1cf0421a1ce0dc011cb701811ca711891c9476741c92106b1c825ee41c6ef0421c6686f61c6347031c3444581c30cd2f1c166f5f1c0ada321bf541bb1be722ec1be6c5da1bde1fb41bd392571bc1ec8f1bba40231bb8628c1ba9074c1ba5cd841b8f4bc21b6d3fbb1b67bfdb1b4e194a1b47de591b36af831b2e477c1b1cf3f91b0c900f1b0676721af7fe711af134ed1ad088991acb82651ac9352a1aa2b16e1a98b669
  | 7, 6 => 0x23da0b9123d9ec9723d4e82323bd856b23aa133923a166602399309c236bcd4e231562082304dae022a66147229dce6a228c829c22643cbc2252fc60224308e32226e9d82223c7e621a0749d218a64562184559221701c682139065421356e132118d8ca2117f2dd2112506520fbd3d220f3361220ea5c4720e11eae20dcd89d20dc7ec920cfda7520c4fae520a0f1a9209ff89c208b56702085e0ed20814bc420629135205e6b152056771b2052a31c2039d1b22029d5db1ffdda501fde74591fc2554e1fa9b9161fa76a351f7d5fd91f3b74a81f3289d01f2f304f1f2a40481f25bb281f1fc1081f08e3d61f020d2d1ed60b071eccad6e1ecad99b1ec8714f
  | 7, 7 => 0x291247ce290c4662290a690b28ffa9b828f3767c28a85fa1289557da28708577286eb3dd285294d228332cf32831e577282fb67b28156a3627da975527c003a9279545ea278f7cf52773e486274cdb8b2730f4cd2726dd47270591c126f35a9126efa0b326d096f526b622e026b16b6126ab2cfb269b152e26954c56268bbcc926734203266d2ce426510dd9264e3279261b696226144d3625efe98225de901325dda42d25c5372925836aef256c718c25613c15254f9c3425337d29250ff9d824fedbc524eee44c24d5ba0324d0bf4e24cb8b5524bf5ba124a6134a24a33c96246a0b8a245ceec9242f20fb241cc75b240878052400a85023fdfadc23efb985
  | 7, 8 => 0x2e9c95dd2e8c574e2e66a98e2e346ced2e2cb24b2e227d9c2e03030a2df55eaa2dec7b102d7eac952d6f4fc52d4d2e3b2d4b63a22d389c562d310f302d00ade32cf712082ced149b2cdf28f32cd48a3e2ccf19132cc309e82c9a81342c5e54df2c44ec3d2c4235d42c3e99652c3801532c3126102c13baf12bb9e17f2babaa682b970a282b8364612b8143332b58942a2b4cdf842b4473df2b375a3d2b32a9b92b25ba0a2b24b25f2addf2c52ad13d1b2a9872bc2a87ea4f2a876afa2a71985b2a687b022a3e750f2a3742502a36f87f2a20277c2a1e2e762a19e5072a17a32829da1e6829da0b5529a020232984acd3297f4b1a29419745291bc8c3291ab76a
  | 7, 9 => 0x335dbe7b33266cac3324423f330364e432fa9f5332f6d27b32dfb21b32c69f3432c4810632c2068732aa86c4328d9d65327e46443268f20532681bf4324bda9432447a0d3233f9b83206fa0831f0422631be31623196ee71318ad8e1315acc6d314b30063142eebf3134e2c23134b7ef3131940531190654311656bb311574fa30e9be3d30dad88b30cba27d30898b5030871226307a011a307681d7305c30e9304011de301e127330158f483000c86b2ffc54752ff9064d2ff1bf382fd90f922fb740ce2fb4ef142fa3377f2f94bfb42f8fd1372f8a59b22f73ef682f5c210d2f4bd80b2f22655a2f1c546a2ef4677c2ee11b4d2ec9d9302ec8fcf32ea2512b
  | 7, 10 => 0x386bcd913865c14c38591bb53851a76a3821731d37fc8ae137f131a537ca2b83376a4f693749940a374100aa37401381373c8f3c36f7f7a036f1a5a336dbd89536d0471c36cc81873683f7ec36727dff3651a62f363e5dbd363957f735f71da635e4f44935dc57f135d968a535bdc14735b14c4e35a2bf6a35a1a23c359077123588daac3584c5dd3582312935803823355ca9433553aba5354e6798353cf1b33535d36d352a350d3520d2a834ea9d8534d9b7d434aeaf2434a4da4f349b5976347ef3a3347b363134647388344a6165341f63623403b3df33f9fbdb33f8bf9833f8b6f933dddcd033b8069c33b2c29e339c7f5033902a3e338b1457336610fb
  | 7, 11 => 0x3daf55993d9603653d530b143d52ecef3d481cb73cec2ddc3cd4c8553cc6e37d3cc1064c3ca4f86c3c928dfb3c8ba8af3c83af333c7eb0e93c5fea2a3c578c743c1d557b3c0136703bf335c03bed92613bea78c83bd23dc43bbb8b303bb2c4ae3bb02c833ba453603b9f4fa53b83309a3b7204a93b70a36d3b6671ed3b3b88713b1ca3af3b1412993afa570f3af9bf113ae9f3253add98ba3aca73853a99cd023a842e223a7a6f103a1fbb533a046aa13a026e2939f6081139cb97403964ff5d3950403a394a72e639473ca0393c29eb3922fce73906dddc38ff897f38f9f1d038c12eb938bf35b3389c6cc93899b8e13897bfdb3892c4753887ec9c387e0451
  | 7, 12 => 0x436fcda1436ed623436627984353ae964334b31c43347cac4333308f432b8d2642e4851042e11d4e42ab9db7429bb670428beaf3428916d4424ff4a442419fd242334ca5422ee7754222f01b4212ae7241ef8d5a41dfcc2541cff26041c7939f41c6991941c1bb90417ae7e741770975415aea6a41588a444138c8294135f87b4132357641241829411ca91e4106038a40f9299a40cffa6840ccdda640c01d5940b19df340ad8b1d4099c03b4093cf934089581640811af0403960b7403006323fea2dc83fbc80243f8bd5363f4b062b3f39563c3f1275823efbbcfe3eb1c5893e51fe3b3e3de8f53e27b8d33e0c90713df5b9183de681683ddfa6723dccbcab
  | 7, 13 => 0x4a7550e04a6b23fb4a65bfe64a4f04f04a4cd7ba4a2b15594a145b9549f28eb049e02e7c49da573b49b4c2b2499f20794974cb49495faea7491efa5b48ee84d048eca8e648c2c41348bfb0db4886f03d4885c2b747ef23c547c9430c47960fd44779f0c9475675db473a6d9246f3f1d646cb38cf46b29f8f46b17d454673feb8466b79634653357e4650a519464a487a4646e00c462698db4625d32f462513b8461bc7044613b5244608f4ad45f592a445c3256f45b5ce9645750b4045206810451cb28d44e1feeb44cc476244b0b53e448b58424489826f4488eff644479f6a4440a243444030aa440bbfca43f8662a43f1bb5243b434ec43ad5aee43a70ae5
  | 7, 14 => 0x4f63adc64f5a6fd74f51527e4f41aba14f1c75a54f1338b14efc1e1a4ee29ddf4eda589e4ecd1a174ebdc5744eac70544eaa1ddc4e93dc6e4e93c98c4e9051494e8def1e4e51acee4e508b084e4d129b4dc0c73b4dbe7cd64dac7bda4d8edfa44d8562b44d7e2f564d79317d4d74d8f54d72c0994d4990c64d28a2c64d21c7fb4d2037214cfc97b04cba213e4c924deb4c89535d4c70e47e4c56410d4c48c8104c4172b64c3481e84c1537f64c0c8dca4c034b734bff0a204bfbeabe4bf11e074be72c684bd55a304b9779ef4b7cf24e4b72af304b5ea6494b5b0e5c4b2cafec4b12ef354b0dc1b04b053a144b0057674afb27574ae809a44ac99bb84abed409
  | 7, 15 => 0x54f2807b54da96b454b71aea54a3717e549d984f548e179a54817944545907f85454445d5440af14543ce8ed542a9fec53d75ef153ca2f2753bb3fe6539837aa538b28a7537cb1a6537036055357d75e533d603a533c8eaa53272c7c53131988530dd6955301c4ca52fcc8d852f219fd52bc2c6752aa721f529616095271f78f525ccee85253265052490eca5246551b5223ea5a5206b0a251e45d1e51d8546351d54e5151c45c5651bb2a80518ce16f516fa74751367eb951121b055105c09a50fe289c50e99bcb50a59c72509b8df9508b9ada50836d98506e832d5067a0565047ce8950402a7e5008758d4fcc0b1b4fa34f6f4f8b51b14f809a954f680a60
  | 7, 16 => 0x59d2429e59ce8f2059c482ae59ae364159a435c559a03a3d599470e7598f6cca598ac6a059734dbf5967cb1f594ea2b9594545ac5943b165590e083a58d3281458d3150158cb110658c2ef5958c0033558abbb4958a0de18589b9a1a5879cfdf5864fd1d5862b63e58039e4a57ace746579b647d57986259578a7e9757671dc057520b7f574da38157430edf5735ec745710d06857106ce8570e73e256fcdbbf56d55ab656d3c25556d2c88d56b93bab5695158656711b3c566b826956590b955627b54e561255a855fd7d2155eaa36555e8aa5f5593c9de5584c675557784d65560938c55590dfe55569f1a554258ff5522f61055073dee54fc3cd854f6b5bf
  | 7, 17 => 0x5f16df6a5f112ad15ef8a6be5eab03e75e7df28c5e7bfcba5e64bd3a5e1f89135e1c24db5e1348635dfd04b75dea3a745de0e5ac5dbd09885dbabd995db7a25f5db6caca5dad314a5d97f1e35d7c35235d6ed9405d6016185d4631575d317f025d2a124c5d1850095d0084595ce062e55ca5bb045c8704475c5b53905c3039775c2749f15bc7dbde5bc7cc085bc683435bc615335bae02ec5b7034a45b4f67bf5b4c7f215b40b6ca5b3d49115b3bce105b37c0cb5b0dbc325b0b3ef55b0742dd5afb41155aeb4a255aeb23d25aca5d735ab6f1375aa92d0f5a9cf1fb5a757c235a69b42a5a5fdbb45a43bca95a4047e65a33b2d45a208e0a5a107d7559d8d2e5
  | 7, 18 => 0x63c2740a63be9e4c63bbea6463b6fb1763a3512463965c2863946322639294ee63737af26358a853634c3939634478bb632745226324bf90631d02e363121632630b261762d4ecdc62bbc27b62ad943162a89ff7628c80ec627c5413623bc46b61fb068261fa0c7661f0d00c61d9161e61d750ee61d10b2661c7627361b265a1619f1ea66194af82618f83aa61808cf7617a36ee6163f70961597ca7615101a561194f29610a6b9f60fb4c5660ed4a4f60ed158660e10ff860a462ac609ba7106095c37460958030607fa3f6607f45076074e69c603f6fbd602ff6275fdec53c5fd0e0a75fc8c0095fb986bf5fb9609a5fb4b20c5faca0fe5f83829a5f825d72
  | 7, 19 => 0x687c0e71686a4e3a685c37af685a9ab66856249868485d0e6827c7a667fd763167dc94e0679e3ab867945a4b67851a7467821bad677729026772bf216722ad006717bef1670425a966fc2b5266fb85ee66f88ce066f46f476699c4626694362c669265f66691cde0667cc29c6658320f664a2e4d662e0f42662362ac661bbe8c6610b5e065eca50865d0f28d65cfb07265cf5ca065cf15c665a27269659a756f658be3cf657bce9e6564da5565427c8a6541ecd665346d216527640a65249fac65103fee650c780064d8cc1864c97e2764ae04a86482b4d9645b4e146438e6636423b69a641fc32a641c235363e3603c63e049c763de931563d1150363cb509c
  | 7, 20 => 0x6e2dee1e6e2632636d9115026d7263e76d53a9586d5118f86d1965cf6d11b0616c8633af6c7abbc76c7449096c6b07056c57e4486c453e1d6c33681b6c2048726c0b2e346bd3cf766bc738476bbbf1be6ba8875c6ba6340c6ba34c736b9ca6a46b66d87b6b58ac7e6b4674a76b32744b6b3017626b2e708c6aefe1a56addba7d6ad97ffd6ad88a6d6ace37716ac5e7666aa0a81b6a955da36a498d116a38ec4f6a2f57eb6a29d57f69e01d0f69cff1c669cae70769c1909169bc6b2669ba488d69904ec9698da73069858e97697bee1b69742fbe6964c5dc69601a7869548d246929397668eeee2e68e2355b68dc1bbe68c1954768bee2ec689eda76689a1f6f
  | 7, 21 => 0x73e5a4f873e4f59673d7e3bc73b1119373ad1a2b73ab9a87739d6ef2739605b4738f7b7c7379e6a9737395e0736183f4735a14bc73596b97733f931a7319848d72ab5f4f72a6649a729e001a725c9f15724243a3723af4ec72326842722f281471eff3e871e7d16271d566ee71d3a02871c921ce718d56ef7162bd45715e7309715a25557157a2467152b6dd7147cec770e0d1a870ddc1fe70be612170b286127098f8c17039e2087019dcc16ffa95166fef05cc6fd553446fb934396fa7ab856f9bd6eb6f43ea976f1a97ad6f13ecd56ee55b736eceee526ec93c686ebf5f806eb6de856e792d746e7696f56e6a23206e69c7466e65169f6e4da83b6e42516e
  | 7, 22 => 0x7a889f547a81f94f7a7ca15a7a4717407a3e79807a06cb5c7a01335f79fc160279faac4879cc4da379c5a26179c3821679abf23679a7630b798b9957796641d9794f6d0279334df779298690790cff8978de9bf378c27ce87862d689785d8f9b781e3110780ce79c77ef8a5377e1ca6377cac48277c666a7778b3aad777fc3447775c56f772f9f78771e1c4177134f8a77012f0a76e3013076bb12e376ad33d276a6eed27694e0b3768a8f0876795c037669dadc760b470475ec322d75d6a32675c3c69675a430c8759a6222758c4baf756aeb367520ce9e751725897514c03374fb6bb774e17eae74b11bcc7496fccc7480d2477407f5f67404923d73e87332
  | 7, 23 => 0x7f62e0977f5fc0887f4d070a7f40208b7f291f627f21f4997f18940b7f0a5d3b7f05d58e7eed42a27eec60aa7ee3046d7ec9c7b37ebb02347ead5a2a7ea436517e8d0d417e5eb0787e5cb7727e51f76b7e31999e7e3008187def11c17de725347dd991d87dd66db77dd1f9c17db092507d9429127d8d73d27d8ce61a7d8a94607d4b8dba7d4a419d7d4994b47cf5b31f7ce68dd97ce36dca7cca0cc87ca027e27c9f7e7c7c9b3a417c9266867c7ad66d7c76477b7c723b297c367afd7be4948b7bdc72d87bcd10707b9f89ff7b848bc37b768f437b3ccdc57b2c5fb97b2108ee7b103aa87b0e41a27ac3e1087ac217347abbaecc7aa5b5547aa4be5f7a9eb29b
  | 7, 24 => 0x84fab69684f9390c84eda30484b6a26a849d898884599d38844b56f784135e9583f73f8a83f5468483f2de3883e520dc83e1371583cbd3c083b63187839c0162839a99f0839948ad8384e7c18366ca0883360b6983324e8f832f75e083240ce482e6004082c9e5be82c3b3a0824c8c68823301eb82329e6b820152038200c01581a29664819c32b281975c238193b6ea818db3ec818013a781594699812efbb8811faea48119fa02810cd4e880d90a3080ca789c80b9b8ab80b8c97c80a3dac18094d00f806ded67806943d1804760e280458e7c803bcb2f8032d812802278467ff693ae7fd540c57fc5e7727fc080497fb7b7577f89bf0c7f7f27d87f6c93bd
  | 7, 25 => 0x88cf601b88bf987188b6d63c886e940c88631ccc88578a10883db463883cb618883a818c8839a7368833f551882f47c9882ca0948808037988052abc87f92ca187ebe46e87ab1fe287a499f787448818873c288b87200980871b58e58710d3768701b48286f9555e86f582c486e8b4c686e7203486e2344f86dd365386c5198f86bfcae3869a895186719942866eb0a4865fd91e8655f82c86453eb9862d2fb3861a5c81860c2be685eb09f385e423d285d5ed0285d4446885d1b7bf85cccd5385cb5e9285bf237e8597ada6858be5ad8583b1c4857f3777857f146685721f6a8556d96f8542bf8d852847398515b8cd850cdfae850b7e618507a47c84fb2847
  | 7, 26 => 0x8e2455138e1d627c8e0143718def2fc08dd098838db479788da3b4098d9e85968d9ceb668d9225708d7869e68d2a78da8d2a2a968d10f3898cfce7438ced48188cccb12a8cb905758cb5433f8ca2be7a8c9ce66a8c876ad58c3afb688c2ffeaa8c2c9d228c10cb318c0605448bd60d088b933bf28b771ce78b6e60ad8b3305c98b2f84298b2f2b7f8b1eee678b1cd1a88b1b39fd8b00f6bf8ac1d3288aadd7d88aab9a878aaa79df8aa5b41d8aa2abe88a83e95e8a7aa7d08a7a9db88a6f4ece8a452ef08a4423378a1656d28a02d8f689f1172b89d9397389b0506189af8af2899da0bd8997aba389947873899045158974c7568941ba96893579e68925f415
  | 7, 27 => 0x939c8143938b73e29373986c9352fa9c9350940a934f2dc493444da1933a92229323bdfe93183aab92b6ac4592b1663592995a859289a99a926d8a8f925b9ccb9239f0749227fb589226572c922079d79218580291d3170e91c61ba391af22ec91abc49391aa43b5919d20cb91950952918a517f918502cc91248d7d911fadd9911c513790f46bf390f3241090e8dbaf90d96db890d1acc090ca31ab90bca6f29061903f901bee029017451e900e6fc58ff73fd78fd39dbb8fc281498f8b65ae8f68db768f64fe958f648a5d8f533e868f2f8aec8f14083e8f03ca238edfb5628eb88dab8eb1e6fc8eac51688e829d558e7da6948e7ad9d68e6b87e68e4f68db
  | 7, 28 => 0x98bec05598b0bfec98a20661989f4104989a6e7d985daf729833e1e497fcb4ff97d861f8979f89d897956ff4977eaf29977aa07e977950e99773f44297680ef1974a5a399723cc689702333596fbb44596d72ef996c7177196a90ab6968cebab968194de966575d39662c0bd965c95899658989d965248e596474a85960522159603bfef95fb950995dd264195d1795195b78f2695aea5ed959ee8589553881e952c1b2795225003950ffc1c94f8991b94f2234994f20c5594f1ff5794ec4b0594e8795694e3c21494e03be894dc7a10948722919476bea79445c9ec942d0a49941aa5cc9400e2b093e5590c93e3c6ca93c5474f93bc50f293b965b793b65796
  | 7, 29 => 0x9e98654a9e83b5779e7b41be9e73412e9e5912e49e4ff7719e28096e9d8dddf99d80284c9d5d266f9d43d6a49d3f16bb9d26f7ca9d2190a19cebfdea9cd5fbe69cb1dd199c80a48c9c6f54319c6d66999c5335269c33d7439c2645f49c1c128c9c0b332f9c0207db9bf6ee709bef73d09bb84b249baa73869ba0f5689b6f9ad19b40b6749b3cd8b89b3c0e449b20b9ad9b03d58e9abe086e9aac9e129aa70c819a9a44729a8bf7aa9a7f96a99a7e25679a67f3379a66c7f69a5a55db9a4aa8eb9a4707359a2072389a1bdc9699e4c7d899d4af6c99bcd1b4998ee071996e88829940d3cb993ef4b5992e20c89929f731990dd82698dcf24c98ceb7f098c7852d
  | 7, 30 => 0xa5498559a53cc30ca50b91c0a5053c33a4ea42c4a4e86d66a4b7b929a4a7fa32a4a56ad6a44bb813a3d38329a3cbdbe9a39c9fa5a3731f65a3363a9ba3351181a334fe9fa3268cfaa317fe4ba2ecf605a2e8982aa2c36356a2c26954a2995d88a2702814a26df006a23ed8b4a22151bea2212eb7a21811dba214873fa1e398e8a1cf6555a1a22f76a196bc3ea18a3923a168d47aa0e5f819a0d26e24a0a58af5a088617ba06bbb55a06a4f8ca03a73baa028cb9ca024c3f8a01eb416a01d9d3aa01537359fffdb5c9ffc4a449ff272839fe8dfc29fb5551a9fa4dbf99f9de35f9f6ad0cb9f4451259f2750fc9f1dec7a9f0c24059ee7c0519ed42a8b9ed2f544
  | 7, 31 => 0xa980e1fba9781c6aa9744f92a917ebcda8fbccc2a8fbc35ba8ebab8ea8e1fa7aa8d55660a8d0e661a8acc331a88c9683a870ccf6a86dbf3da86c7320a8614cc7a84a90f6a84315e6a8407fe2a83a8f3aa82d86afa82101fba817e4a2a80b8a37a8083dc5a7c25965a7ba6418a7a89095a7a821cda78974f5a76aba66a759c07ea7070867a704c7d4a7019598a6f77e31a6df4c86a6d679d8a6a27ca5a67bdec3a6768364a66aaf8fa64e913ca64d3e4aa6375980a6326c2ba6307073a62bfff7a5ef21d7a5d83c3da5d302cca5cf2e4da5cc6a95a5c55066a5c0e41ea5bd451aa5b35018a59384aaa58f85a2a58cb23da58b01aca56948c3a560ab03a5561540
  | 7, 32 => 0xaeeef475aeee0543aedee040aed8e7ccaed8630aaeca2e41aea9f176aea90596aea4be41ae8dd26bae8ce68bae7a898cae7a07f8ae5f1706ae583cecae55d511adec1741addddfc1ada685f3ad480b68ad1aed5fad1760b6ad0e688bacfb41abac9fe50aac946b07ac7b2136ac749abdac3c2b85ac3bcc57ac207a85ac203c81ac1fad4cac139b73ac0704f6ac0242f4abf7798fabdbea2eabd3209dabb70192aba8a25faba47bb8aba3c0b5ab8b7554ab840341ab7f5a1aab550995ab504018ab375d06ab2d826fab10a136ab0ce73faaf7e2b6aab60831aaa7815eaaa40444aa9e496daa525d5eaa46866fa9ffdafca9ee9641a9e3bbf1a9e38e12a9979d70
  | 7, 33 => 0xb3b66057b3acc79ab3a2aa65b38787d5b3854e4fb3842a74b36b74d1b366b712b3667e10b301ce03b2fa44f8b2f3ff3bb2e0ea4bb28ec94bb275f965b274a0a9b26ce6c1b25bf2acb24aa40ab23d8a68b23cb867b23c3b1ab23304f9b21f8971b21e551ab21cccbcb2069b61b200adb1b1d1fae4b1ce41b3b1bcbad4b1b90588b19c21f6b1944398b1918fb0b1820aa1b177d426b1739911b16daea2b167703cb1518f97b13fcd78b13c8e04b12e5d69b12657a7b10d3b76b0f3e942b0b8d335b0a9ff62b09cb42ab096915eb09450edb03b56b8b02dafe4b0215579b012768db0041179afedb434afd8f5deafcbb8aeaf78aea8af6a54ceaf58264aaf37dfac
  | 7, 34 => 0xb7d0812db7c51bbdb7bc51e7b7b6ff89b7af3534b7a8fcb2b7a44205b79ae05fb77bed4eb75d2cebb74ee7c5b749d50ab735bfc4b735745cb72f4b60b72a0472b7012f7eb6e6a261b6c4937ab6bcea04b6bbff2ab6b0cc98b6ad8349b69f7dcbb697fa68b657f013b63ff386b63f032bb62e7330b60faad9b5d0095bb5c4dd6bb5ba843cb595f587b58ff299b58b1f69b57ac8adb5784485b57154edb55f73d8b532e276b52dea87b52c4562b50f7633b4fb1d24b4f848e5b4dc29dab4cf626db4c6f6c8b4b9dd26b4942ac6b4800872b45bfcccb437600db42a6de6b41d317db41d2187b413c523b4074905b403b48eb3eb29fab3e9a503b3d27f62b3c24a54
  | 7, 35 => 0xbd4686eebd3a8985bd189bfabcfc7cefbcf03cf9bce99221bce2d671bce0ee17bcd1546fbcce2230bc886154bc7607b4bc59e8a9bc530489bbf2c6b6bbedd746bbd1b83bbbbb2494bba81f8dbb9bca7bbb7a6e24bb67b744bb67af18bb5f66ffbb49c479bb19715abaa8cd21ba9dec41ba98d9a4ba506113ba47a138ba2a892dba28212eba25fba6ba042ecbb9fc80ceb9e80fc0b9cec865b9c48415b9a901a3b99fd817b975a333b972f61db9713336b95bf854b955142bb944d23eb93c22e9b91232bfb8f976c1b8f64ab0b8e7f6cdb8d9e297b8bf1ce9b8b09075b8a4e843b8a0635cb887bdb2b84c5c19b82841cfb81f18c6b81c86e6b8111ef0b7fafb32
  | 7, 36 => 0xc34583f3c2ea657fc2c1bb5bc2acae93c2843e95c26e9b1ec26ca218c251b81cc245fdebc243b1a2c23b429cc21dc759c21c3bcac201a84ec1f9607cc1f3ebd3c1dc2360c1ce592cc1c991a5c1c8d6c0c1ba9ae2c17e3825c1697c08c12f9e6ac10c93d2c0ff57c4c0bcc3eec0ac00f5c0ab81a7c0a7f884c091d8acc08bd979c073f7a0c055427ec050f8ddc0448186c0324461c00aaad9bfe75e4fbfc75ee4bf9fe90cbf9c7772bf6dea7dbf6566abbf52f044bf06a4a6bf04b412bf033fcebee778d2bee4b902becb0a92bec8c63dbeaca732beac5dc1be937088be78e2b0be54e56bbe4929dbbe38c660be33376dbe1ca4c3bdb68d3fbdb41b57bd926250
  | 7, 37 => 0xc92b194cc8f5bd85c8f133efc8e2cba9c8c3d232c8c1c799c8a5a88ec861da35c85246a6c84500f4c83dac34c82a76fac80f6476c80e2f6dc7ea308cc7e4a5b2c7b9162ac7b5b44ec7a9a766c795d682c78f981cc779b777c771ae64c71fc81ac7190b10c6fb37dac6d9a3e1c6cc81b1c69e7be3c5fe17acc5cecf95c5c5fd30c5ae292dc57aca5cc56938b8c55eab51c53eb494c53e0e19c53b428bc52a3a92c524134fc50e1b87c4fdffbfc4f3c18dc4e8f4d6c4cf2a05c4b86710c49e2c96c46bd8f1c46a85ffc4612558c4259c2ac406c3f6c404fb87c3f04a81c3e8dc7cc3d9053dc3d7f3c3c3bbccc0c38bd864c37fe0f5c37df2b8c374ae89c35a0575
  | 7, 38 => 0xcdfb0190cde49ad7cdca451ccdca2253cdbac8c0cd610a37cd5b5eafcd52d7cdcd43454dcd36b8c2cd2cc906cd2c15e5cd27b0d6ccc205f6ccb6ff95ccae100fccaa6110cc9e75e0cc97d141cc82ff76cc4f8ac5cc26983bcc09ac2ecbf50b6acbea281ccbd8ec5fcbbf5154cbbcf5edcbb6e569cb99424bcb721043cb69ce5ecb5ca53dcb5012d4cb3768b8cb3615c6cb349801cb21203bcad7869dcac311e4cabe2c2bcab885ceca9154bdca8ff833ca802be9ca7e8bf5ca7bac83ca799175ca54dc08ca49827fca4926caca38bcfdca2b492bca22dc58ca21b0f2c9f8ee7ac9e8e892c9bb24ebc9bb232bc9a339fdc990969fc9808e34c97228f4c9515ec1
  | 7, 39 => 0xd2a6e32cd28cebe9d28c47b6d2818fffd26570f4d25b6d78d24558f5d227a095d215ff26d214edcdd206d0f0d1f9e01bd1ddec9dd1ddd35fd1ce3782d1cce4d6d1c0d8d6d1bac628d1a29604d171a6aed1598b03d11a2608d10eeb0ed0df769dd0995674d0973915d08ba81ed07fa50ed06fa9abd06bb6dcd066c33bd03879eed02366b2d008a737d00843b7cff6ae01cff10b82cfd9eaaccfa91bc4cf9807accf9403e9cf8afa0bcf80cba4cf747c73cf6a7bf7cf635938cf0fe529cefe4ee4cef74cf6cef553f0cef3c61ecee27a34cede2a67ced6d90cced1b316cebed128cea2eaf9ce5e7ad0ce5b4dccce423197ce3f2ec1ce333827ce0c0558cdfbffc3
  | 7, 40 => 0xd86b01e1d86520c8d84ee2d6d81c9bbdd7f964afd7d5d77dd7bd1fccd7b2eb4bd7a100c1d796cc40d781ac3ed76bb5dbd75e8d0fd7293679d70b1f32d70860edd6fbb466d6ca8d5ed69f69c9d6827ea1d632d2b9d628a4f4d61a1439d61026d8d60bd646d5e8ce0ad5d9e0d6d5cf0959d5a9ffeed52ecc86d52c7513d5220327d4f0f799d4c5b64fd4be5a12d4aca4fbd4a304fcd49c61acd47e9fd0d450a523d4402225d43a869fd4348618d42bc4c1d3f88ffed3ebfa71d3dc70f3d3d3e2c2d3a103ded394c8cad38d95bdd36d52f2d362b165d3618af9d35e21b9d343337ed33cbd10d338bdb8d31864d9d2fb640fd2e347b4d2ca5350d2b65212d2aba678
  | 7, 41 => 0xde169d13de109a83de09b4f8de0908dcddece9d1ddbfcb30dd96d22cdd580b4fdd52a862dd28cce4dd2587bbdcf0d390dc993ba3dc8e32f7dc8cefa6dc507f22dc48892adc468c75dc2a6d6adc20b984dc20a30fdc0d6e19dc0b8b92dbcb2692dba5c180dba270bddb9447c5db885547db742ae2db73afb5db6bc662db57d13adb35421cdb0fe5b7daee9c24dad25b31da9ae02bda833d93da7863c6da641648da5dc6deda5c102cda5a112fda3ff121da150cbbda02426ed9fdeee2d9c9b650d994259fd98f9349d982c8fbd9814889d9804c5ad95b6233d9393f92d8f816a5d8ed77f0d8ec8c0ad8e90a6ad8dbf79ad8d69c0bd8c624d8d87f7bb1d872c7d2
  | 7, 42 => 0xe2a3a791e290007be2785dd5e26d9beee24bf872e2457242e244b55ee243723be2275330e2236101e21d334ae201143fe1eb6290e1e53927e1df1b87e1d0d371e1cbadede1cb28dee1bb02cce1ba2bebe19d28aae191f63ee190186ce1783ab4e16fddd7e1660bdfe15b3794e1560784e149ecd4e1410c7ae13bdc05e12a643fe10d0180e0df0310e0cc6972e0c5990de0a64edde09e76bde092efd1e07c8c05e06effd1e04d6edde0448e40e00f95c0dfdb5145df7e2e4fdf6d264edf68e669df316b82df0bc77bdee5584adec8c95cdec4dbe8dea9e572dea4ce9edea08b8ade9849e3de924c3ede90aec2de8ede08de89c0d7de88af93de5a11f7de32e723
  | 7, 43 => 0xe868b871e8391ceae82d86d0e82b1c81e7f7c60de7aa92d7e78ddb80e775360ce7729b76e7590b5ae74840b9e73a8f98e7381f58e71705cde714f839e70bc3dbe7047995e6d5aeade6d3c175e6c8b440e6c5c78fe6b27ff1e6ac9535e6aaed47e6a67a04e69dbe93e66a462de6636be3e6417406e6195402e6098730e5f93c5de5dd1d52e59d96b3e5945923e550134be5407106e52f26f4e518fb2ee4f0f9e8e4b55a7be4ab6b35e4aa3920e45e546ce44c6182e4304277e41c46fee419deb2e3e25e9de3c63f92e3b7e6a2e3b003afe3ade435e38f2d78e38d3472e3887ac5e38796e2e35b55cee3557ceee33f4fa2e30d61eee2c7c895e2b96760e2b21f5c
  | 7, 44 => 0xed3e6d4ded25d40ded18df11ed1598aced105b43ecf979a1ece05157ecc4324cecaefd5dec99ef6dec83f7cfec7745f0ec6e369fec595ac3ec309f4aec2ec555ec27c390ec160347ec15bfe8ec14803fec0f049debfd3c28ebdf16d9ebaed3bfeb9ce958eb6c59e1eb4a2b07eb496e81eb3c7bf6eb319ee3eb03f5d0eae99067eac21a8feab44034ea9f9574ea9c8c53ea982129ea901c00ea824447ea672863ea4ae76aea302edeea26e595ea159ccce9f97dc1e9eaae4fe9d791d3e9c71409e9840b59e96b5b5ee9191212e911b390e9060583e8fcf307e8f4ce52e8e13f4fe8cf8ba4e8c459f6e8ab8ca6e89864f9e893adbae884fbdde8822df7e86ee786
  | 7, 45 => 0xf35983a9f33eee0ff2fd413cf2d7e5d1f2cf3ba3f2b8f010f2a2d6cff23af828f2215d5ff1fca9e3f1ce1097f1c0ad66f17ff91af15f3f41f1411580f0e1485ef0d81ed1f0d78073f0d31038f0c52953f0c49457f0c29b51f0be3d76f0799319f0296f4df02616c2f009166eefea5e8cefe444efefdab4f8efc05e19efa9daf5efa703a7efa50aa1ef95be8def7684e6ef51df89ef2e9b0fef23be74ef1b4214ef127c04ef122e32ef000f84eeb4623aeeae09e7eea09446ee9fd669ee985603ee7151d0ee343295ee340c20ee00b611edf34286edf00c4cedb87e68edac0ba6ed9c5f5ded90cca1ed7dc820ed6b4fd0ed65e325ed5e623aed5cd378ed4d8d13
  | 7, 46 => 0xf9f85efff9f779d9f9e89c40f9d37c53f9c5698cf9c1583ef9b5e0ebf9b38880f9b18f7af9ae8dcbf997bd61f97a96f8f97188b5f9611aa0f94130b7f93a5051f92dd199f911b28ef8dcfa43f8dbc959f8c66d80f87d9032f81733abf7b20afaf7a72054f7568747f747f5b3f7420b39f732150ef70c599ff6f5f7dbf6f535f7f6f0fbb0f6a9cb55f6519ce5f6436489f642186cf61f9c84f61649e1f5faaeabf5ed89eef5e05daef5dd3d9ff5dbf51af5c1fe84f58ada42f57ec026f57b2cdbf53ba919f51f298df4fbd527f4cec5e7f46a7c83f45c02e6f44d4acff436058cf42bd9dcf42435d0f4211c37f4081177f3a8a818f396896af3733036f36047c2
  | 7, 47 => 0xfeb76febfeaa1dabfe855bbbfe82a7d3fe7deea0fe69f639fe534461fe236c5afe22170efe075f35fe035530fdf0164bfdee00e5fdd88395fdaefc54fdaa8918fd5fb166fd533e5bfd48911bfd41a116fd3fa5fafd371f50fd3711d2fd201151fd05efccfd03f246fcef1659fccebbc2fcc3aa8ffcbd4b15fcbbc8f6fcae0856fc99186dfc927bdafc731467fc5b6cf1fc502ed8fc398a20fc2de238fc0b05d0fc02cecffbecf04afbc1bc8dfba57992fb91db2efb88fb78fb6b201bfb563036fb359f15fb2524cafb1d1fa1fb18df84fb1502d4fad97dd2fad3ffe0fa979e16fa609a58fa554296fa3c0438fa39238bfa36e98cfa2bdd19fa197e79fa11d0d1
  | 7, 48 => 0xfffc633cffe7e7d2ffe04431ff926020ff8c10b4ff6a154fff65b8ccff57afedff5111d8ff46497fff3d1588ff1510cdff123350ff0ece98ff0402b5fef8a7f1fef7b384fef61445fee2e0c2
  | 8, 0 => 0x155b070714f312d414c25be7144456111439cce4140ddc3213b478a2132f5a0212fd05a512a036a6128177ed12766fe6126f593f11f546a611c9fc59116093e11157a490111d5c611106cdc710dfc44d10bcd6ce10af5719108a8de80ff3ab090f970d4b0f1c517e0eec34c30ecd7e060e62c7b30de1f81f0db6ae630d83c2d00d2c2e290cda57470cd4669f0c7a2c930bedd9ed0bd1405f0b8daa5b0b8bbf6b0b19a1d30aeb16150aab76dc0a5133e10a4a180909dedc1809d69a71097037230954eda1082f241e0801277907e6419707cb403407a389060769545205c078cc0544cdf604be9b5d0499b2c10426a541020fff7e01c0cf2f00f26ece002f4827
  | 8, 1 => 0x27b164f527a4a97826c74c062547379b24ecde5924c639ab249d63ef24923197248349f2241a19e7240e55d523d4986c22f2b39022805bc7226d9e5f220a9a9b2205790021d460ea212bd53220bd10b4204508b51feab86f1f96edc61f505e561f28e87e1eb180c41dad523a1d42c60e1d0c61251c91f0b51c8d2d2f1c7f660e1c75d1aa1c1160c61c02e4e51b9b06e31b28af1a1b22957d1ae554351ab4d5741a44266019edd2a919e4b47719b15e6819728323196926bf194d07b4193f069f193ae90618ed5c0818bc18ae18572f9f1803566017c2485d17c02815178866951773f9151742223f172371541703b38d169f5cd916629d1215dadce1159b56a6
  | 8, 2 => 0x3bcc4b8e3b6b92a33b0612303aa5adab382614fb3818317e380b1a5e37fc88ca376a4f69375c328c36aa157736a016f736209e1535a833393578c84e35736564356a86a3352b3a5934bca48e33c0c90033ac4949331f83ef32db8bcc327c9e7a320c613131c32ec331b30d7c315f0dca3150d6fa30a331313092a0e2307f0a65307681d730452eee301ce776301873802ff00c9c2fd3ed912fd35fd92fd10e1f2f900e732f1583e82f1086872ee5f83b2ee1b4002eb8b4e82ea7d59d2d7c3bfb2d6782ad2d54bb612d2b64b72c4d451b2c33b3742b5379482aa950482aa4095a2a9cb8fe2a53615b2a339e2929bc3f2e29ac8396292e66d9292c0d9728f2496d
  | 8, 3 => 0x5164663951529dc4512e3a1050c1bb7d50ba5f8b5046c4424fc5f4ae4f85907a4f6d71894f4e6d214f1c75a54e14e5134cae6cf64c8d80f44c50a0f34c1b292b4c034b734bba97004ae5bac34a258bc54a0c99e049e5240849dfd61948a30f48482cc71147e5621747aec13b4749554c4716cec6470ecdb246bd386645d1eda1455fb1d044d38feb4488eff6440fed9243a4cbbe4307780a42a809fe425dbedd41cd32dd417604ab414c634940f62fdf3ff1a89f3fd89f2f3fd242ec3f643da43f521ef63ed6aa253ecde4943eca17bc3eb72f933e518b853e0800243da3a9703da141243d9f9c853d41059b3d084ce73cec2ddc3cc117773c79d3023c5cd091
  | 8, 4 => 0x655e0be16540beb764ede01564d6e24c64bb1a686438425e63ff7f4763e020e463dabd5763d8096f633a6301630363cc62a89ff7628c80ec620d6f8d61b0ce8d619f6a4561356e346131850560c081b760965ffb608a602b6013f4555fecffb25faaa4325f938c875f8e85275ee65ec95e199a5c5dfdbd4f5db7a25f5cfc81f05ce560465c6ed33a5b8a9b545b53dfd65b1760205ad310425a910ab55a4482815a24f22f58bcfd2357c4634857833ccb57520b7f5731eb8a56cff38d56a65876562852a05619d07f55e7a0d6555e780a5516b86d54f23f9c54bb116253fc1e2653ebb6ee53d94335533d435d5318e7e352c6dafb52b23514526f455b52652dd5
  | 8, 5 => 0x7ac3e1087a98c0657a7938dc7a5ac6337a51c30479ff8fe978e4f5a277afb277773a3b4c772f6e9576e1ad9c76b0ffbe76abcfae7663a7c6764d3db576374ac775a337077596bf2d759045d87530df3e74e1c74f74b31bd7742c1b037414985b740114a172f58c2c7278be2071e3fb2170e422b070821968700149d46f36b6b86f321f156f300be06f1f7e7a6ee55b736e8f07bc6d6ed5cb6cd46e566cb455396c96dad26bf5ec266bd02c766bbf6b7e6af4746f6aeac5db6a866f276a20792e6a0e5a8069904ec9697c3983690b0d3968f8c50e68866d45685bd80f679e3ab8679b211f67360e8c6722ad006716b47367108e52664b1a33664a2e4d6608c413
  | 8, 6 => 0x90d8c5fd8fdd4beb8faa1b9f8f9730f68f0950aa8f0252678ed4acb68e349d828e3118c78dbf9f568dbaa4a18d4f66ca8cbedd858cac4f718c9dbddd8c5ba5cf8c53b6888c48bc2d8b3625d88b33f1af8b1d15ca8ac1d328895198f18911bc2488f2ca4188c8f86088a3b6dc8856a09787abe5728704d3d1868acfaf8646d6de861b4d85861a5c8185e77d9d85db428985cf5b4385b3ccb185a804b8857f377784fccbd184d2c17584013fe783b8206d836cb1a683490ab082fc963682e694cb824f20f6824ebd7681a9d2f7813bcdaf8128f3f381127705801c3ae37fbb0c1d7f2d59fd7f1e4fa97f087fb57ec979357e67abc27db0481d7c1b05047bdc910e
  | 8, 7 => 0xa57263d1a54e664ba467d71ea4072725a3091510a304b735a203df1fa1eb8460a185d949a156df12a0c5688aa039bc459f36c9de9ee8568d9e9fd4829deb9d439dc6e8679d3b975e9bea8a5f9bca85189ba44aeb9b582d4f9b4c7f429b237b579ada27799a8d182a9a7af97c99f9d8c399d4553f991cda3d98fd6fd798e639c898c8770b989ed467985000ef97de4ccf97a2ad889790a9e097181da9967edfc8966e67f0964fc4fc95d3ae3195cb9afe95a70165956af0e49542aab1950e425494ffe11f94f8991b94ea21509492ddb2941af69193ffe5d59377df3892bd460992b5799092a9353792560f7f9244de8392427637923c7675910f431b90dec3a2
  | 8, 8 => 0xb6b375dab5f481dbb5ec2866b5e0fc76b535655eb51da5ecb4d5fc31b4800872b413c523b40dd47bb3eb29e3b3c7f7b0b35ff266b275c1e6b259a973b24f2404b1d8d9dfb19e29acb1869559b1838f47b158ad0fb14a7c74b141b29ab13c8e04b1295a81b110084db0bd8805b0b06ff8b049ceefb01efd54aff87daeaf0a244eaef48215ae96a897ae6ff2a8ae08364cadf473f8adb8d1c0ad1f9a1cac584a90abd3209daba7945fab8e1314ab7128a0aabb0592aa70fe3daa6baa8ba99d0106a9536d8da92e1f67a906a98fa8fdcabba8f48ae1a889de48a888922ba83403ada7de7870a77db8c7a7420870a70cc526a64e8b36a61c3eeda5dd0329a58567ce
  | 8, 9 => 0xcb5387c3cb41d630cab0ad57ca65a18aca1e5d15c98e47ffc92fe007c90dcec6c88323f1c82a4e78c7fd48dcc7abb727c77d5d96c753aa54c6ecb69bc6dc9e7ac66eb0c5c66c1ee5c6579413c613a061c5eaeea0c5ca4838c5af49adc58557c3c5742e9cc52d073fc5164b1ec41fa15ac3827a75c2d474bfc2621cf6c2157f87c1859b13c11b76cfc0edcc81c08d2267c060a091c026c9e4c02126d4c016ba9bc00c52d3bfd6d0e9bfa320febf0397ddbed51344bebd2cbbbe2c3e52bd541193bcc844cbbc00f525bb359065bab4727aba421ab1ba322c81ba2b822db9c192a0b99fd817b940c30cb8db3bf4b8687b24b83b37d1b806c79fb7794bf6b6e02c80
  | 8, 10 => 0xe6a45857e62388c3e5f93c5de5d6a3fde5685c65e50d18f3e4ee680be47a7377e4386609e3cc9162e23f800ce2182b15e1f09bdde1df1b87e1d64af6e0b0bd65e042b81ddf9a4d5adf35f6a6df1b03fddf0b1436dee0faf3de2570bcddce86eeddb2f137dc64a835db7c6105db2c04c2dab6ff36da067d68da025fd3d99d6794d992242bd7b2eb4bd753c3f4d676da41d6363344d5053b33d48d31c6d45050ead428db12d4034cd6d3ba0645d35f5289d358ca24d2e6725bd2c7c583d2a90af4d175aa0ed0fb95a8d0bc3a17d0ab1f49d087d5e7cff609b7cf54f589cedaf033ce904c00ce16f6e3ce00b9e2cd9702facd7d2942cca5cfb7cb78c448cb694c08
  | 8, 11 => 0xfa359d84f9392866f8f9194ef8efc2edf8ec2452f899af3df8350b36f7af6be0f78cfa2ef72878aaf6b22f67f63e7977f4da989ff4c886ecf46969daf4643038f452118af2f404dcf29f8f19f29bf981f27fda76f26d989ff24622c7f1dccc71f198da04f179c596efdc7d24efb5a3deef9984d3eecba126eeca28f2ee9b0dd6ee18b783edf6a642edacebaced820230ed5a8c58ed03ec8bece124ddec9f0221ec85e6b5ec663512ec58a0dbec4ae460ec3c81d0eb8687baeb7d2b56eb6b0ca8eb406b8feb05af72eade399aeaac3b0bea5d0618ea4304a0ea36d74ae9e3dfc4e9b88a37e9877a69e892c0b4e884d77ce7c6b1e2e76e1fb8e7311744e72b167b
  | 8, 12 => 0xff257e59ff123350fe7afba7fe09dc14fdf4a2a0fd533e5bfbadfa39
  | 9, 0 => 0xfe971ab2f9554771ee12c54de5f2c308c708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430b40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68302b3d677cbd18269904ec96356820c5d017f514e31041e46d9577144efaef63ef2c9303d084ce7358f846f242a74e01957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x140b20a60105068951010038a8c9aa202006149543440400000004881c40a0000016404808004a82462981801051000e300000800918a606004540a018c07b08282c202000014831440303e2a1a0b0808000045440018c04008282c201820004005905300640800b20a8001e10016415000800d22a62a00101944140e4008a9902000c8024003816415001b22002c82a02000c5048403034e8800b20a8004002816415000802c02c86a00c544003806401202a062814807151000a0190052a2002462a01800d905901302
  | 1 => 0x18a20014606001000e018c04000000003082f350505840400000000000c20c00524c5100c0c00ca88003180c141a1000a400c0b1a82880800006550d018c0400a29a2201818000e0590530000282628806074110016415000006290a20181f05051000a400000800500c60200514c9100c0c0000282849017250525440400002a062814607c1635051010000000000000050011503806301a48800b20a801d91001641500000002024210141595320404000000080814404000010132480a0a0d080072000000031440203
  | 2 => 0x6c8800b20a8000000000000023928282c20200000c805905300e0b0a868808000043440018c04000008007103800c1314403030000000000006000001210080c008a990031808018c41440300000040b20a600001610d100c060a4c880072000014005905300001aa42880606000000000001400002020310100115008063014ab1a82880800000000203881c000d22a62980001944140e300a68800b20a8000010016414c10002002c86980c14c805840400001b20b20a608000000010041b8282880072000010535440300
  | 3 => 0x20a03014600000000603880c000020a07100001050180e30000000828044080061509100c1000000004288280105324403040000028004406000010031480c00000800310200000044062030000062804406000000203880c006292220181f058941440400000320b20a60000000000000240000000000008001545406301000000301c40f0532495101010002c02c869809001a53505400001026288060600314d1100c0c000020a201027050532040400001902000c602000009103881c002098a201818000052501202
  | 4 => 0x192828806080041495100c000000000050810018d41440300000000a80c4020006840028c0400c2a1a2018000000404c92030000000202204000005420480400ca21a03180001053204030000000002122040065085008c00002002c8698000000000061090020a428806080006840028c00000010a20101801191000e30000000208804060062505100c00000000064884800c800806301000000001c20a000000010040c00868040318000000000c91020000009192406000001231480c000010a42101800000590d201
  | 5 => 0xb0804080000006028804000000c051018014d059053000020a2001460800000164148100000080031018004132040300000822001c60000000c900880c00c2a1a03180000c850105300000000000420a0016002038c000000122201018000031406203000040301c602001050d100c00000000020082800003444020300102828806000006840038c00000002c8290000105214403000000000000004000010021480c000000403101801051000a300000000018a20a0006406038c0000001922010180000150c1201
  | 6 => 0x344a8806020060145434c0000a002c629808000031440201000800301460000000d121080c000000040881000190180e30100000a221a4020053540414c000000082201020000021402203000800301c60200464c5100c0000000800710000000150022040012a868806000000000018408002000c05180800190180a3010000040900406000008102880c000aa1a031808010532002300000000a80c40800000c8018804006282c201808019532040300000006890a4060000002038800000100c071800000045440204
  | 7 => 0xb00101460200604c5100c04000000005084800c81500230000000001082040030505100c00000000c07100800c5058403000022a640806000060145434c04002002c62980800c54544030000000868804020000806028c0000000040710080000000021030020a62880600000000000002c000c80c05180000411000e3010020a0b0806000026416434c04002088005180800060590d30100232628046000000040018804000028a8690080000420c5203000000b10a408006014d414c000000182201018000002806201
  | 8 => 0x800b18a6000060115314c0000001920510180115500c530000232200146000006416314c04006292a2018080019058853000031282804600002550d100c0400000040510180099058c5300000000301c40000054c8018c04000aa1a031800000053105200001900100c600000001632481000a4a808298000000204062030032a640806020000000000018000102c869800010d1000630000282a021a602000000201881000c0a0a2018000000404c5203000006800c406006550d104c000000080071018001a1000e301
  | 9 => 0x21a0100c602006550d100c00006c82c82980000001000e201000b00101c602000000600881000c0a2a62980000000000e10700312828806080000145404808004c82c60980000003544020000000200144060065085008c04000022a03100801813144030000328628046000006416314c00000a99003180000c805840300000006408040200000c940480800ca20a01180000001000a201001322001c60200001404148100000004031008000003806201000008680c4020010006038c00000018a609018000000006103
  | 10 => 0x8681c4000010440028c0000868a80118000000000811090021a0b0806020043416100c000000000200820000000002106000000001420600000c101880c008299003180001052544030400082868806020041402028c0000c0a0a641800000000000007001322001c600000000000000000c020a051800000031441203001902000c60000000d5018804000018a051018000000000004000008280c40800000d120080c00001924090180099058c5301000006480c4060063505018c00000012a07100000060590d300
  | 11 => 0x3128280c6000031495100c00000102c869808019541481300000b00101460000000d4018804000002c4090200000500c52010030a86880602000000510080c004a992201820010d15002301000004280c4060032016100c04000d12a201800000000084109000000a80c400000000600880c00869aa20180801050080e30000082640806020060105038c00000d29a82980001193544030000000629024060046485100c10000d1aa20180800020180a30100000268804020063505008c0000c029282980000002140a203
  | 12 => 0x3028281c6000006945434c0400a2a88869808000030402203000008498a4060032495100c1000a6a82829800000020440203002820b20a60000000c521480c00c0a0a051800000045440200000002a0044020065505304c00004c82c60980801490590530000302828806080000816314c0400c2a1a01180001943140230100000000000180045540214c10000020a649018000045481202001aa868806020006416214c040000192429018000020402203000000b21a4000020505100c1000640a8011808000025440200
  | 13 => 0x420800000c8008800000000405102000000080a201000000020a20800000c8018800000018a0110000000500c5200000008480c408000000010440c000020a201000000031440200000004280c4020000016304800000008220100800004340220100000a010a400000000032440c000000007081800004140a2040000001014400000010d01880000002120110200000325052040000000080202000000001841000000800310000000058402000000086804400000000031440c000020a031000000021440201
  | 14 => 0x8298a400000000021440c000020a011000000020406204000008a992408000010d1048040000282869000000021440204000000000c20200000060288000000192201020000005881200000002a00440000000c8008804000020a64100000001000a20000000a020a4000000095104800000018203100800005250520400000a2a1a40000000c81008000000000608818000021402200000004088040200000c1008800000022a62900000001044020000000a6a0a40000000000384040000000208820000043440200
  | 15 => 0x6280c40000001091008100000000420818000000080103000006488240800001152148100000000010810000030402201000008290240800000810188000000192011020000021440200000008290a4000000000014410000008005102000003140620100000a010a40200000410288000000282829000000021406200000000b21240800001053048000000102201000000005881201000000b10a4020000041038804000020a051000000000081103000000001c20000000d5104804000000c051020000025440201
  | 16 => 0x6a880402000001631480400001020110200000000c5101000004280c4080000145424810000029282900000005010d2010000000180200000008500880400001822010080000000851010000082902400000014132481000001aa209000000042441204000000000a20600000c5008804000002c60900800001040e200000006480c40800000852048040000280429020000000806200000000000c20000000810088000000182201000000020406201000000b18a40000000c8104804000002c201008000043441200
  | 17 => 0x14200000000002840400000002008000000000c810000000001022020000000434404000000060880000000010d10000000001822020000000008404000000020880800000004110000000000042000000085008810000008205102000002044020400000408044020000140324810000020a42902000002148120000000a29924080000144324810000008205100800003204120000000a0a1a4020000095104804000000062080000000588520000000a0a1240800000c10188000000282829020000025440204
  | 18 => 0x8488200000000c8101000000001420800000002144000000000408800000000105100000000010a20800000003244100000000628800000000081104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x28030040b004010280900c0801c0101801004010000100401004010140400403004010040200400
  | 4, 1 => 0x10040f0240e004030040100401024090340c00c010040900400
  | 5, 0 => 0x8c1905c0906c22084200041f0781d070010201b05c080681405c190601705815050130480f04410
  | 5, 1 => 0xc8310c02f0402e0b41108022088100b02b004100a8290680005c280200909c09088260942405c1b
  | 5, 2 => 0x5c080442305c3b038170442b0b4190e823038190e4190e037020170d8260d4170983406c2605c33
  | 5, 3 => 0x984305c18064430003904042104400fc3e0641706c0006c110002003c3d0d012048150203c03c20
  | 5, 4 => 0x741b10c1712c0812812098000b8000900805c491202011c1711822040211142b110080d41908413
  | 5, 5 => 0xcc53098260ac440645208051024070005013c1a06446064060d411138090504d020060643513011
  | 5, 6 => 0x281706820040590400a098191605715808088170345505c1704c1c0b8461501902025020250b407
  | 5, 7 => 0x801017c0507860088330b41917c260205e0685d0d443040190645104820170430745b0202016812
  | 5, 8 => 0x20060d46506c120800606417138191902d0006305c2005c00064621842006c3f05c111182602001
  | 5, 9 => 0xfc170e0670804b050201180d06c170b40d01c660782b06417024190fc1201c261102e0680a02025
  | 5, 10 => 0x1b40105c100340808c0a0f0171b0511ac1c0fc4606c0a064200642e1a82004410028690241906068
  | 5, 11 => 0x680f0804d04870038010b8381bc14084200405f0386e05c000e4171181b09817064180881414419
  | 5, 12 => 0x80b8170246e1c424
  | 6, 0 => 0x214840408320082204801147f1dc7e1f47c1ec6f1e47a06c791e4781dc761d4741cc10080720b420
  | 6, 1 => 0x2689926097258952509324891240182408f2308e2348c040200808622c730f43d228892205721c86
  | 6, 2 => 0x2b0102acaa25ca92a018080202942029ca6294a428c20234a2264a1210a0060422709f2789d2709b
  | 6, 3 => 0x2e8872e4b81e4b71d084194b6138b32d4b42cc1a2c82015c172c4202ac20080b02bca52b8ac274ad
  | 6, 4 => 0x320c72e4c61d0c5250c430ca33087621c7430479208c0194c02fc562f89d2f420088bc168bb22c82
  | 6, 5 => 0x44b91cc74194d02d8cf33c97338be334203301a2e4201e4cb2b4ca2643d2788b25c203242509420
  | 6, 6 => 0x408c3748c3703b2508636c8d158ad36884080202c0d9360d7358a31e018354d4108d3348d11cc20
  | 6, 7 => 0x3902d1dc74138a2080b0290a338cac158a32b076388a3228e136083380562e41f05cdf080df37874
  | 6, 8 => 0x2b0860b4f13c0203c0a13bc77040d23b8ed3b0eb3a8e9080e81587610c20194c039c18300e6080e5
  | 6, 9 => 0x20c203e4c31f0993e0f7080a83c08b278f62dc200b4ba3d4a628cf43cc733b8971181f250570b4f2
  | 6, 10 => 0x3402040420194841e484400ac3fcfe3809924cfd1e4fd1e4aa2b0ac3f0202f4fb1b84306cfa1e4ed
  | 6, 11 => 0x42463310740f4c4300c042107040a8418ad2b0ac194f329105194f808104290a32981840d021e876
  | 6, 12 => 0x31cba440202e4b33e49e2cd0f2ccda2c0c73250e434c7210651dc8b4310b0810a3e4731d0fb0f4fb
  | 6, 13 => 0x460d545917458cb080ad2b45721d15080b922c202e4232e4653388a2911444c7630d122cd0604111
  | 6, 14 => 0x474ee470b21d07915c7346c762847446ce6208eb080a3338490811a4649d454f934cd827017208b9
  | 6, 15 => 0x28d25251240d1231dc743c06e19484210d1488763c875080c2484741dc7406097480560811f47842
  | 6, 16 => 0x288b3250f73b1112e4bd080864a0a9081271188749c201d8931dd260609d2ccbf10086218d92a51f
  | 6, 17 => 0x4c49a080341dc65235304bd2e4b482080c128c204b06d0812b1cd2a15ca1364a321d293a0fa3b8f7
  | 6, 18 => 0x2cc8b2b465264ac2b0461d0b52893624cd9040a52d8202b0ae08935338ad2b1342b07b1e5334c8d0
  | 6, 19 => 0x290201e41a4ec943693a4907f28c7908139348fb138202b5132c0b84e04d4dc762c0181bd0a2b440
  | 6, 20 => 0x2186520c9c32c5e210930809a2c8d2348b31944e06010080fa158203a88b1e47940c774f0a94ac56
  | 6, 21 => 0x2fc2d294a3368842c13e1d81025cac2b0a4080650211d1d89d4f5122947c290653647a3a0d205cab
  | 6, 22 => 0x25c101b4bb210732fc782c099274cf2794333c794f469508b40a54120c3d410b32a904040205013f
  | 6, 23 => 0x21d48218861947951c9e3782051945060eb3208c2304e24c9108056081442cc572b1312787506473
  | 6, 24 => 0x1dc3d535331d09c080bb2fc994814c304761d4ac2b0c6080c7348202714852cce5284e524820809c
  | 6, 25 => 0x3387425c194a42053d4f208e82094e438944d1330f4da3409e19440080eb2093c0948a4dc7632520
  | 6, 26 => 0x26cb036cef330823ac802748d2ecac54cac210d11f1520408b2d4b34002044c2554550138101d8a3
  | 6, 27 => 0x2fcdb1f0ed338fe13931471571010a204eb22d5653cd825caa0f52607ce61d0725554e29cac55081
  | 6, 28 => 0x56834564e61948915889194ec251582907b080e644c8b0801f4a09450c18080184a10b3b50b20099
  | 6, 29 => 0x194b3061464b0103b82013495579051955d080b951010284d6570f82955b30d0024ccd3e8a446c6f
  | 6, 30 => 0x15c3d1e456354792a0745848210c764256024c842186521c8624c1a3f0185242021c20220de57c76
  | 6, 31 => 0x59564124990809e51cee0692048c820f4a72644943ca328c731dc8b2c0201f963138792c16228c79
  | 6, 32 => 0x2e4eb274822d8b029d441082d2fd6859ca4080ba204e4278222e4565983d264ad278ba080991b50e
  | 6, 33 => 0x2b4204296a29497080202ccc03895813912398651f474444505a476210650414948c20168c93a88d
  | 6, 34 => 0x2b1432516b2b09d1d1252b85014cb92502048cb93ec342fcac2b0205794d081264604308074338ad
  | 6, 35 => 0xd0c1040b32842031d133aca71344d22d22548d81e0e01d0a41c8c354c995b0860f4201d11f50484
  | 6, 36 => 0x1d0974f08b288572196e3a882488a23eca3398a35256d5686522c831e4844c48b5541a5181a02053
  | 6, 37 => 0x1dc9c228a4061735c97129571124b02cca611897364204bd2e57cb00d13c5c17050d2c358201dd6f
  | 6, 38 => 0x2dd4f1dc20264a331c9740420080561bcfb27873298201e41925079494d3209355d11e231232a487
  | 6, 39 => 0x2d44e1d0ad5c420081152b4a31f47722d06414d240420158a30f42d5182d5d42039d03540e408c76
  | 6, 40 => 0x209792c07628d781089b46c403ac771953e040f95a06524c82318ba5dd3122c462908d5d8821ec20
  | 6, 41 => 0x3189718c184487621099080762a4995ed3032c84138204f4205657a080792bcb906c7928ccb4653b
  | 6, 42 => 0x80b9348ee270a3064201d4c3194ab28c7a28cf00448d2447319474304461941a08018364653ece4
  | 6, 43 => 0x10cc70807815c942dc205a8653197d2e4cd170a6218204c57c2cc7352c93194200f4f42188647541
  | 6, 44 => 0x4a4f10802308d6c2a4b931c5c490182a4761950f1e4c324c40330f3284b059876208794b56b3c940
  | 6, 45 => 0x53d4f354bd504ac080862197f25465208841e0c54b5152f5482e55b080e41817e428420f42315911
  | 6, 46 => 0x1dd821d0d041901080bf0607626c251f4a50f42260527319800815d2c0741dc79398b9294103a056
  | 6, 47 => 0x3e8100f4eb0f4bb1dc656111b2911b3c49915845040204000822922390942085660c205f8a444d03
  | 6, 48 => 0x230b9081852cc9320903368771d0b0308a24287755cc521018248ed0402023897080204a15b1dc73
  | 6, 49 => 0x3487350c291955e25c201941108079080b32cca82b0ac218e628d4706474290763ed05278ad21886
  | 6, 50 => 0x4a086270f7218203dc206189e4cd20065582902025171044754387428ca3338b21390a2ccbb50042
  | 6, 51 => 0x47cd3454ba1e4a325c840f50f2090510c220cc82138f531ce62ac6527897478dc1e4741e48555020
  | 6, 52 => 0x1397728d8a62480620ad29465304761d1875b52b2048b228761e486219412b44e24c825f476330d9
  | 6, 53 => 0x80cf1cc653d4433eca3640ac2b18f2118e1d18d63050468a328d72080b95698b534930808736122
  | 6, 54 => 0x1584e14c1836c1726456140203ac250409c2c0ad3d55232482114742fd91308b0218732b08628879
  | 6, 55 => 0x134761e4532a4f35f49e1e8d64f0203cc192181822c771d08a158941d89364cfb3808b0808455592
  | 6, 56 => 0x40a21946f0811d1cc20424aa2a4ef2513c0685a1cd8946994218862913323018230ef08172080f0
  | 6, 57 => 0x481042b41a65d9653c735c54f5c4b91943d414f4081262d8841e4d028d622e42213595080a325065
  | 6, 58 => 0x660652113c504c431074274821f8200f51c2dc81041460f4200f4ac428ac108791e47f2087537d5f
  | 6, 59 => 0x200973eca4208d14f9681948721c3b2cc9d2cc9c4f0a41393f278202b43b05d8831c822941808c7b
  | 6, 60 => 0x417b4c020590842d0911e48b414d82387628ca32646528c3b311475a876294d60b599450942fc10
  | 6, 61 => 0x194ee500a3080fb1d0a33496a3996c66cea2bcb039ca366931308792188a0808655ca51e49320c22
  | 6, 62 => 0x171234cc79504b33acb0298c06714b448823ac9e1e54215cc83c82008099118ad2086549d271cd08
  | 6, 63 => 0x50cac2b09c4ad2d4914b4b41b2e49d4890a1dcb61e49922c203789e08908114225b12553c974454f
  | 6, 64 => 0x250235f8f7458a31d81b210741b465080f533cd5264104c49451cee29c93080a31e879170bf3312b
  | 6, 65 => 0x2b0a43a4ac64ccb080ef2b4a451820094b80812606818344820809b674ac06c6f2b03b5042018c79
  | 6, 66 => 0x68010158ac2a410080b967d9e52446
  | 7, 0 => 0xf5a81d1a75bc86481a6695a43b8dc51cf13c16f138a7398a7218b3219a3138a9688863c120399a1
  | 7, 1 => 0x429806c9806c4846c0f0210806bca728cf06b8a7399ad26cf02a5a71384e3c1ac6adaa69880691a9
  | 7, 2 => 0x2747d399bd6d4f0651a72f9a26f1bb364d96e9b96e1b06dc9726d206d9b16d5b4699a329da46cd59
  | 7, 3 => 0x70c4e565c0139ae3b8c6138f0688976f1c4601c3495c2705c035c4e48dbe701bf5e04e6f86560ca3
  | 7, 4 => 0x218797289d6ddac0ed286a4dc72dbf60da310893565ca219a6725c871dc62cda22b5c53cda5688b0
  | 7, 5 => 0x6888673cd05bd796e1ce735cc694866f84e3edca6b84e56486480a71d04e6852070d596e1b83b9c6
  | 7, 6 => 0x308a913886755bb520864add46c12b3c12548dd3218f9749786884e15dd1481a63cdd06ec4e21886
  | 7, 7 => 0x6d04e759c777d20779dd3c086771b576dda7654815dd875c4e758742a420309b62cd6f689a26ac97
  | 7, 8 => 0x139e264cd16b486761bf1d1e160dd26d8be481e0480d0781c02f8572b0ce2b157688e66d1c86c475
  | 7, 9 => 0x6adcf520974387d218c2218b3601134f1d5565803e5c526d2029d59791e3565d629cc71384e72920
  | 7, 10 => 0x344a74a0a7798866d086745e5219d65384e2183d21c5760c76481e46d8f36d5b871086689d028dd8
  | 7, 11 => 0x2cdee699ed21928219bb699202a5b27b1eb64cc215cbe2b48622dea795e938ca73c1d6274dc7a1e7
  | 7, 12 => 0x7c9ae1cdf148cd71f5f06e9a229da25e0733449725cf0775bb1f5d7784b32a5b53c1ef749480f520
  | 7, 13 => 0x371bf211e06fde0139f57d03d704793b8f37cc9324c77700be700c2139a23e486494862108715cf0
  | 7, 14 => 0x68886219d921cf0749f71383d3094713980600a71e5b62cc86698fb688fb480a33c1ca139ca4f1f6
  | 7, 15 => 0x564f07ede02fd206d4f9521597e8931e5c5749f96d4a7718dc7e1bc219a2715d313934741e04d1cb
  | 7, 16 => 0x2b5a248dd36b5de219487e920690971d9b5200f1219fc755b03c120139cf428a34ac9b79479780a3
  | 7, 17 => 0x7f8e5689597b9b51399355dbc7f5944f086651bb7c04e29da64d0a74804e6f84e72465700846eca9
  | 7, 18 => 0x218bf651d27012669057219781ccf3218c6564f028c86689dd6a96f218a724da213886539d0200c2
  | 7, 19 => 0x29da328dca74602521138054e372007292313957481ff480863c128301c96bdb4688f3601a27b980
  | 7, 20 => 0x565a83c1207d0dc815807104e60204769bf565c525c8444dd31943d3cd4e750f34a04e138e680c86
  | 7, 21 => 0x2b1ff3e44e6e12029c9b821ae3e605522072747964de37fa067bd204807b3b9b644c86699be2186d
  | 7, 22 => 0xf5a66d9b84ae0a3c12013913821ff748756ba09601bb6e1b6218866d2086adaa3c1bf481bf2b1b6
  | 7, 23 => 0x1f5137e4867d5d028ca72e8d16884e4806d41a09781e03660b6c20821880399b2565591e5b3481ba
  | 7, 24 => 0x3b9a06003d689b46a4803c1ec0f60c689bf695a226df4139a2219d13e5b5308f02013c805c3539bd
  | 7, 25 => 0x601da3e580481a26890e834576b948565a16d92b7bdbf480207f1ed715576b5a23c194650c260093
  | 7, 26 => 0x841ba6ecee3c0572755913879564766b9d06bdfd395a66d8ce344ba699e515dde83e0e3c16f688a5
  | 7, 27 => 0x7146e8446e13886749b02cc86689a224dc42b44e805bf1dcd1481a6219e0781803c548139a10f4a9
  | 7, 28 => 0x77880138d1338ba849bb68ce6688871f4863c0fb081aa1390e1ccc61f56f439cb139a21e4f06d5b5
  | 7, 29 => 0x714f1219a46fc84564b369d486f8ac7d4a3138ac29dba689261e5bb84d945bdb57e886650977090a
  | 7, 30 => 0x1b6154a0c68509b4804e2f9a3219af60c864ac4e68874345ba6ec4e26d83699ad8316f498ee68920
  | 7, 31 => 0x365598084e138ce139aa201be28dce4ac7b4ac9b3088424da83c1e31b5d17e5b84ae0c3b88681616
  | 7, 32 => 0x85db534084719ab6a9bb6e9204d0ad22c9b68dbf29c4e3c1ab6a93c6a9c47e9ef25c86138b328d48
  | 7, 33 => 0x25cf0345a21396f6fd4e6e934689b72f9b17bc3b28def6ada736528139bf6e8f08104e29d23481ca
  | 7, 34 => 0x439d2860f06ed6f480ad3c1836e84e080a76ede0219fc781ce6d5a9308f03c0ce339b56984e13920
  | 7, 35 => 0x69a0b35e091952068c4e7f6062b09b2b1ba1b52042920751946bd94741c1741b08048648dd6201a2
  | 7, 36 => 0x689e9650936bd5771159194f06d1d33cdbe219a6481b872c4e7ddc02c0f15644e2116f2184e41886
  | 7, 37 => 0x3008656456795ab6a84e72c79809cf7808013920781a272a1944da56a486219cf2004e7261881159
  | 7, 38 => 0x6e8866fca9689b86d0f08161b711a2694865bd2b68948869ea29ca91e5ac6ed57695d055cc0521fc
  | 7, 39 => 0x5e1d528def5bd20688b3565a66014e1d5dd13a086fc4e7f42082da526c79825206fdd629ca71f4c7
  | 7, 40 => 0x2f8ad1e5f67cda31b513399d7761d248216480f0538a77956f345c9219257b5f148da1775c47584e
  | 7, 41 => 0x6884e60e1c74559699be698d124cbe28db1481ac6a4863543d711bb565ee2c04e29dbb3c16f705a2
  | 7, 42 => 0x6021d139af84c930f5bb139236c0793386e1b9b57d4be37086480862e5c360c97785b56009d6004e
  | 7, 43 => 0x80d5929cf925de05213478134691bf3edaf428a32cd206b93c139b025ded1e5cf64cf941097878f0
  | 7, 44 => 0x318f0218fb2183d28da329c20370a3274a76fda23c1b6865596847974cf36f21f25c93759c960180
  | 7, 45 => 0x139b54f0f03c1aa871be791b46ed483c220689201384e6f9207c5f1495a13ba0b139133c0c2395a3
  | 7, 46 => 0x3c0f0481d27008648208759474d2204d1b76d5a429c790821e29d833c4f93c1206fc7913a21138c2
  | 7, 47 => 0x72886209c56d4d17fd23344a71944e7048434578139ab6a8a9219f955dcd6ad234821e681a528d20
  | 7, 48 => 0x139596fdcf70159779d321a0e741ba4aca322c4e495cf6f1b62ccd91392329dae481201f457690be
  | 7, 49 => 0x219b868959219b7139ab338a3481d029cf03c159855fa218652b5ec68a221e5f86d877815d037219
  | 7, 50 => 0x24da32b4866fd596f223308f1775b43cc84821e57f8d12188626ca71f4c277c4e7022215dbe13993
  | 7, 51 => 0x1e4c6480791e5a2139a23cdae44ca37444e6eca9139a2729ef4a1283c1dd218c077c86195d130123
  | 7, 52 => 0x48db18604e29d3c759a32b4571d5bf209af44db513897494a74803d371ed76cf0480c06884e7a557
  | 7, 53 => 0x68980600841384e26dfe6f1ec831b56f9d36a4a7805803e493601a185886219a62185760180698a7
  | 7, 54 => 0x74def565c35e0655bc8669886319a474994209d4780d97bca7821a26c0c7741bb565b529c7960180
  | 7, 55 => 0x2cdd6689b5481b1745bf3c1c26b4f06d46e1b9e556548138d7749bb6d1a3792241dcd5781db15cf9
  | 7, 56 => 0x6d9ed6fdb470157481bc139bf13a254aca76b5cb7e1a06ec860f4e66bc4e7ae0d725b53c04e824c7
  | 7, 57 => 0x1389b899a1480f072993710f0218d02a48615c86845b0565a23c4c7651941384e13913684863c183
  | 7, 58 => 0x6ecce3ccce6a9d53c1af7421d6bdd044da7439a7295c53c1b4480b06a8867918028c5721886865a2
  | 7, 59 => 0x3ed5944d57139bd26e016e8f3159f9481203c106370861b9bc1b9d8690936e9eb55da22e8ad429e8
  | 7, 60 => 0x7012060cee20086319b608222714c2735b62f9283c4c668a017bcc26a9206d5d73c1a6480c6274dc
  | 7, 61 => 0x6fdba481a215d80721fa29dca6c44e6acf070d0a138a748086344ad6addb210573c03d6e94e2cca7
  | 7, 62 => 0x6f0801392668886319d12f9e14f0206f48628c6d309bb2762783da2345bf4ac4e2a44e29c86219d1
  | 7, 63 => 0x741e58a53c4f1d025dcf77d202b5a137086219a28214e2b628218f14ac57691a515c7d6c20e6f96f
  | 7, 64 => 0x4d1a4211a815ca375ce6428a926d2889ca3138931b4a9138c681920791e0689ae78d948a994218ba
  | 7, 65 => 0x51c864989b2184e24c6d19493781a7481dd2b4848550a698e629e1f8ae1f684568687b3713429dab
  | 7, 66 => 0x6e120699596d87987d2887da73453c3c1b5694a728ca7864d17f5ca8b0f029cf0080573c5f66d479
  | 7, 67 => 0x651c53c1e41e4576d44e29dd131a015bcf02fe088b46d77886139d76d4972a559139593b8f0701d6
  | 7, 68 => 0x1962e7944e3c03d13a2d8016f139b113994651ad778867156f1ec7d429c3139dd6004e601a865120
  | 7, 69 => 0x6bc862a6138a0863654878da07cd134816f3c47d74993784a76889b6886568de782c4e2116f70159
  | 7, 70 => 0x138f356497564c22104e600c77a48613886139b9139a26bd6f2092884da268879729b27fa002186d
  | 7, 71 => 0x3c12b2749d7c1206d5c4701bb3c0d1345bf8bde0781c4138dc48d6f6b0576d92b6bd208a11383080
  | 7, 72 => 0x6e1b47f1593e6156d9a33c0b36e5a2339933c1202187475c6d87c79711bf274f12748455d0a1e54e
  | 7, 73 => 0x78123219575e0ce481b53cdbe6d9d86fdd84f1b42f9b16888769994219206e5591d1c5565d56f1d5
  | 7, 74 => 0x8c0d92e4d9520866ad94521946a120481d6704c23e4b06b8fb698840f4846eda2370f0219201389d
  | 7, 75 => 0x275fc864f12f886219203e5b473c8229c86689a6481c82a44e4a04e1b520759de6d957821a2219b8
  | 7, 76 => 0x345e64f0208a497345a26aca375ca7565b56884e4a08674d28218a71384e699a276474795a47c44e
  | 7, 77 => 0x5e1d029dd1774866f9d6480b315c80651476890e7917813913139fd77de06fde0218a924dc57f1b3
  | 7, 78 => 0x7ce227584e15df415dae7ad93831a228daa651b46fd20651d66b486879d07f44e539fc600fb2e8c2
  | 7, 79 => 0x705ca699e0780bf6f0a77804e7a9e0805b8810b3201d61e5a67c5a2481597148629c578215968879
  | 7, 80 => 0x494f0481c57822048c86371d621958219e3218a56dd13195202b5203b93c200a51388669cf3820dc
  | 7, 81 => 0x600ad601a229dc2139e51386571c7d6ac847d84e7e9af13925139a77a5233eca315ca75e04e711e2
  | 7, 82 => 0x138866a84e4f1f328dfd55cc01e4c06b520806292112015db56ed25740a77704e48ca73e5bf429ed
  | 7, 83 => 0x68cfb139fe7f9b8695206ec4e6d9a331dd668c7921994651ae774a32749b29dbd24c656de2476cc6
  | 7, 84 => 0x4812076db521a196f9e5685bc6bda6560656f8f021a2f25da6219a229db082120482242b580565a7
  | 7, 85 => 0x821a23c0f1219be354c03012b1384e6d4f06516f6d5b81d9c04804e6d83d31c93688b324e316fdaf
  | 7, 86 => 0x565a6564ee69201138d13c1a229db4701c01384e3ecfb3e4976c1ab6a857209208c06d704c66cd20
  | 7, 87 => 0x2184e825ef698867e55974c7d15db51ccc271d8373d4e899ca688a77291380dad26dd9565f56e959
  | 7, 88 => 0x21a033e5a3219b4805cf74c9721857218793387b4953c601234198044c4e8bd595e1d382db5139b6
  | 7, 89 => 0x565d16f948799592188629cc28c9a26fda64f1b46d0806c53c6eda22e9bf6887d139eb3c183139c0
  | 7, 90 => 0x6adaa8463268913564a30f4d96d1a6218a72189d6d44e82df52f86d8cd0a210ce139d8729aa7a9b4
  | 7, 91 => 0x55d202a5f429c9b800dc6e9a2819a52b4a7308f329d573c0f33c12044dab3c04e689b0775ba3461b
  | 7, 92 => 0x15d4e29d204810a44d6f319d02184e68a276f45777628139cc5e0c6274806d9e13c5200f5136f04e
  | 7, 93 => 0x688d573db47a94e5bcb328cf029c4e3ecbe6d8c2891596d4f1319ca29ca7689d64a1b025d5973c93
  | 7, 94 => 0x2088677613139e32b457139c3735e6695ab688a760e1c7144e3449729dbb1b5a772da76d44e565f0
  | 7, 95 => 0x139e5689bb749137bd48740866e9bf6b9a56fc9b795a11387955c4e6ec848b0842cc86480f071520
  | 7, 96 => 0x4e2184e6a8a9429dd699573c0be7d513564f96c04e2e5a1
  | 8, 0 => 0x8ee368d1488ee3c29e3e42a3d8f2368ee3a81e398e238138a78e2375223629e3575c576d9d78d1d7
  | 8, 1 => 0x90e3475da68d23b8ce3369857139a281e076fdb690a418e63481c5769c5781e408ea3f4820715e3c
  | 8, 2 => 0x69c5715e368ea448fe434823d521bf13a3329e428f63713a3c565488d63d8d9c18d24029e3d8e04e
  | 8, 3 => 0x910f08fe4115e398523b8ddc28f5488da3a29c4e871a715e478dd5991a455223e68a079146d8cde3
  | 8, 4 => 0x29e3b8e8578f63d4285715e3715e3f6ee4975e1c7085715e386d8578da4429e426fe4815d4869ca7
  | 8, 5 => 0x75c4e921a715e3381da71394e8d64969a33539a78e61c13a4675e3c29c5715e368fa418ea3829e14
  | 8, 6 => 0x90559139bf852455224815e339045775e468cca79163d9123513a3d6984e13a459063f565e391636
  | 8, 7 => 0x52057921e38d857918a715e356fda778cf075c5768a46912458d04e15de38705790dd78520769e3f
  | 8, 8 => 0x69e078eda215e448cca753a3e29e3c15dd713a14521d71b45729c4e522338724681e4821a391b63e
  | 8, 9 => 0x81e489144e8ce078fe3615d488f54881c4e8e54e15dbb3c05729e358cd4869e4669e441b4a713948
  | 8, 10 => 0x564571b5208f6418ee3378e33905488f54829ca78d14e15e476fe428d1a68da3413a1c81e4029c57
  | 8, 11 => 0x29dc29054815c578cc8615c578d9a2139bf522398d84e8523a8d0578ee335223770a07480f08ce1c
  | 8, 12 => 0x8dcf0925e35385715cf08cd488fd4815dd78eca78e63f8e0578fc578de1c29e3d6ede315e14481a7
  | 8, 13 => 0x15e3d8d04e139a78fe148e5c1925a642a0769c4e218578f640709a69160791a3613a3a9145715e35
  | 8, 14 => 0x906408f240906358f44e15e398e236704f029e481b4578cdd7566448f457911a65204e13a3952233
  | 8, 15 => 0x706418f23d15de369e385644e69e3e8f635522365220775e3621a3a6fe3d9084e905d729e378ce43
  | 8, 16 => 0x5204e8da3781e3575c6d75e3e75c4e75d2029e3f81e33138a79185715e4881c4e91a0715e4678c57
  | 8, 17 => 0x872458e14881ca715c4e13a3469e46139d715e448e14869e3e78dc28d4869120715de38f23d75c57
  | 8, 18 => 0x15d4869c865223775e418f635698579105790e0715e3d922368e9481392029e078fa3c926378506d
  | 8, 19 => 0x7085729c57916478cda76d8578723e8cd5969e3b566348ce4315d481392029e1491a3d53a368e9c2
  | 8, 20 => 0x69dbb15e14914575223d13a3329dc28da3a8723c91d4848237522468723f91a338fe3d15d4878e39
  | 8, 21 => 0x15e4529da78d9e3706411384e92245698a78e234139bb1394875c578721481c5715c57708a78ee44
  | 8, 22 => 0x8cda715e3c5223b6fe1452233522415644e29e398ce3815d4e13857914a78e5c28e45715c4e1b5d7
  | 8, 23 => 0x5223d910578ce3c139d769d488da398d1bf15ca78f6468f54e8f60713a078d63d78ca729e3315dd7
  | 8, 24 => 0x23d481a78da0713a07
  | 9, 0 => 0x1b54e1b46d1b548538575394e1b4575394e1b5485385715d4e5386d1b46d5214e5206d5394e5394e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 3 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 5 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 6 => checkCutEntry dom_19 roots_19 5 s ws hint
  | 7 => checkCutEntry dom_15 roots_15 7 s ws hint
  | 8 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 9 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 10 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 11 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 12 => checkCutEntry dom_46 roots_46 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 33 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 33 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 200 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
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
private theorem z6_384 : ∀ i, 384 ≤ i → i < 398 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 398 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)))))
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
private theorem z7_320 : ∀ i, 320 ≤ i → i < 322 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 322 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320)))))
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
private theorem z8_112 : ∀ i, 112 ≤ i → i < 114 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 112 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 114 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 17 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 17 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (10342674287928315716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [11, 9]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [12, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_126536__k11_aux

theorem PEqualNP.Outside.V_meta_126536__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10342674287928315716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10342674287928315716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126536__k11_aux.upper, PEqualNP.Outside.V_meta_126536__k11_aux.lower⟩
