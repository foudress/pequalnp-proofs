import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111475__k11_aux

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

def dom_90 : Nat := 0x50505050000000005050505
def goal_90 : Nat := 0xffcc0000ffcc0000cc000000cc000000ffcc0000ffcc0000cc000000cc000000
def roots_90 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xfff00000fff00000a0000000a0000000fff00000fff00000a0000000a0000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfffc0000fffc0000cc000000cc000000fffc0000fffc0000cc000000cc000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffffcc0000cc000000cc000000ffffffffffcc0000cc000000cc000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff00000f000f00000000000fffffffffff00000f000f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfffc0000fffc0000ec000000ec000000fffc0000fffc0000ec000000ec000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffff00000f000f000a0000000fffffffffff00000f000f000a0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffffc0000fc00f000cc000000fffffffffffc0000fc00f000cc000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffc0000fc00f000ec000000fffffffffffc0000fc00f000ec000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_90
def pairsG : List (Nat × Nat) := [(10, 26), (18, 26), (18, 82), (24, 26), (24, 88), (66, 82), (72, 88), (74, 90), (80, 82), (80, 88)]
def r1sG : List Nat := [10, 18, 18, 24, 24, 66, 72, 74, 80, 80]
def r2sG : List Nat := [26, 26, 82, 26, 88, 82, 88, 90, 82, 88]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [26466936443418]
def xsM : List Nat := roots_90.map (· &&& dom_90)
def goalM : Nat := goal_90 &&& dom_90
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7723a8c5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000000000000a0a000140014000000000014001402020202000000000202020250505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 91 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc78d929fe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffedb6bff4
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_90 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_90 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_90 == dom_90) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_90 goalM u ys) : RunD dom_90 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_90 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_90 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_90 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_90 roots_90 goal_90 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_90 goal_90 := by
    have h0 : isConstB dom_90 goal_90 = false := by decide +kernel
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

end S_90

theorem low_90 : Lower dom_90 roots_90 goal_90 5 := S_90.noCircuit

namespace S_93
def pairsG : List (Nat × Nat) := [(13, 29), (20, 84), (21, 29), (21, 85), (24, 88), (25, 29), (25, 89), (28, 29), (28, 92), (68, 84), (69, 85), (72, 88), (73, 89), (76, 92), (77, 93), (80, 84), (80, 88), (81, 85), (81, 89)]
def r1sG : List Nat := [13, 20, 21, 21, 24, 25, 25, 28, 28, 68, 69, 72, 73, 76, 77, 80, 80, 81, 81]
def r2sG : List Nat := [29, 84, 29, 85, 88, 29, 89, 29, 92, 84, 85, 88, 89, 92, 93, 84, 88, 85, 89]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [89151057516628, 89168170275928]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333300000000000033330000cc00cc0000000000cc00cc030303030000000003030303088888888000000008888888b33333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x781fe0f3e219e3f2a36ffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffaf3eab9ebf2a76fff5a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_93 == dom_93) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 6 := S_93.noCircuit

theorem low_94 : Lower dom_94 roots_94 goal_94 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x505050500000000050505050, 80, 84)] (by decide +kernel) (by decide +kernel) low_90

namespace S_122
def pairsG : List (Nat × Nat) := [(10, 26), (18, 26), (18, 82), (24, 26), (24, 88), (32, 96), (34, 98), (40, 104), (42, 58), (42, 106), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (64, 96), (66, 82), (66, 98), (72, 88), (72, 104), (74, 90), (74, 106), (80, 82), (80, 88), (80, 112)]
def r1sG : List Nat := [10, 18, 18, 24, 24, 32, 34, 40, 42, 42, 48, 50, 50, 56, 56, 64, 66, 66, 72, 72, 74, 74, 80, 80, 80]
def r2sG : List Nat := [26, 26, 82, 26, 88, 96, 98, 104, 58, 106, 112, 58, 114, 58, 120, 96, 82, 98, 88, 104, 90, 106, 82, 88, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [26466936443418, 81605084995672, 88176619839570, 88202288980056, 81579315191890]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf40aacc1
  | 5, 0 => 0x94313c4089219d1824ac2c9420cea5fc
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808080808080808080808080808080801400140014001400140014001400168280000282800002828000028280005000500050005000500050005000500a0a0a0a000000000a0a0a0a0000000140000001400000014000000140000020200000202000002020000020200005050505050505050000000000000000
  | 0, 1 => 0x2828282828282828000505000005050000050500000505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x935475347805357605354105
  | 6, 0, 0 => 0x354705
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x198da3f0e719b80f83c3c6399003ff0001806000300dff8000
  | 0, 1 => 0xfffe3f83e1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x399da7d0e5193aafa3ebc6b9b957ff0251a46ca2721fffd6f4
  | 0, 1 => 0x52162a82e0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa8ec9b9395745bd453eefe43
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_90 roots_90 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 7 := S_122.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 44), (20, 84), (24, 88), (28, 60), (28, 92), (32, 96), (36, 44), (36, 100), (40, 44), (40, 104), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (64, 96), (68, 84), (68, 100), (72, 88), (72, 104), (76, 92), (76, 108), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [12, 20, 24, 28, 28, 32, 36, 36, 40, 40, 48, 52, 52, 56, 56, 64, 68, 68, 72, 72, 76, 76, 80, 80, 80]
def r2sG : List Nat := [44, 84, 88, 60, 92, 96, 44, 100, 44, 104, 112, 60, 116, 60, 120, 96, 84, 100, 88, 104, 92, 108, 84, 88, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [61694257946668]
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
  | 0, 0 => 0x7fe0e03e0f0f18c746631b7ff8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x12affe9eabe0f2f1ad74e673b7ffd6b6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
def pairsG : List (Nat × Nat) := [(10, 26), (11, 27), (13, 29), (14, 30), (15, 31), (18, 26), (18, 82), (19, 27), (19, 83), (20, 84), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 26), (24, 88), (25, 27), (25, 29), (25, 89), (28, 29), (28, 30), (28, 92), (66, 82), (67, 83), (68, 84), (69, 85), (70, 86), (71, 87), (72, 88), (73, 89), (74, 90), (75, 91), (76, 92), (77, 93), (78, 94), (79, 95), (80, 82), (80, 84), (80, 88), (81, 83), (81, 85), (81, 89)]
def r1sG : List Nat := [10, 11, 13, 14, 15, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 25, 28, 28, 28, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 80, 80, 81, 81, 81]
def r2sG : List Nat := [26, 27, 29, 30, 31, 26, 82, 27, 83, 84, 29, 85, 30, 86, 31, 87, 26, 88, 27, 29, 89, 29, 30, 92, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 82, 84, 88, 83, 85, 89]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [89168207288920, 89181122287700, 30882179666714, 89159701371474, 27587939685405]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x49db359a
  | 6, 0 => 0xb6d73b30b695d1539f22d60d83d52acc77d83d70755dd770
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff000000ff00ff0000000000ff00ffffffffff0000000000000000ff00000000000000ff000000f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffff00000000000000000000
  | 0, 1 => 0xffff000000000000ffffffffffff00000000aaaaaaaa0000000000000000ffffffffff00ff0000000000ff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x8321b5678321067832a56978321674321567321656
  | 7, 0, 0 => 0x7832156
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
  | 0, 0 => 0xfc000ffffe0fc03f00ffe0fffff00000000000ff000003c3ce0fe1c0333300f1fbe2aaa1ccd96fc000000000
  | 0, 1 => 0x3fff00001ffffff1ccd9600000ffffff03fc0ff001f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffff6c03f00ab40fffff92ab4093fc0ff54bf4bc3ce8fe1c2733345f1fbe2aaa3ccd96fffff92ab40
  | 0, 1 => 0xfffffbeefd6000006d54bf93fc0ff54bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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
  | 6 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x45571a0d
  | 6, 0 => 0xfe90c564f9cd726af8181cd6ecc79d57dee9d2efdc0183aa981c673a37a98d652e5a38222c88a3222045feb6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x261568
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_90 roots_90 5 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 2 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 44), (13, 29), (13, 45), (20, 84), (21, 29), (21, 85), (24, 88), (25, 29), (25, 89), (28, 29), (28, 60), (28, 92), (32, 96), (33, 97), (36, 44), (36, 100), (37, 45), (37, 101), (40, 44), (40, 104), (41, 45), (41, 105), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (64, 96), (65, 97), (68, 84), (68, 100), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 84), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113)]
def r1sG : List Nat := [12, 13, 13, 20, 21, 21, 24, 25, 25, 28, 28, 28, 32, 33, 36, 36, 37, 37, 40, 40, 41, 41, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 64, 65, 68, 68, 69, 69, 72, 72, 73, 73, 76, 76, 77, 77, 80, 80, 80, 81, 81, 81]
def r2sG : List Nat := [44, 29, 45, 84, 29, 85, 88, 29, 89, 29, 60, 92, 96, 97, 44, 100, 45, 101, 44, 104, 45, 105, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 96, 97, 84, 100, 85, 101, 88, 104, 89, 105, 92, 108, 93, 109, 84, 88, 112, 85, 89, 113]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [89289033343060, 76094411123808, 84908572958764, 83786697288800, 41013116425312, 62901160793132]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe6b5a68a
  | 6, 0 => 0xd61221bdab927ca7a22344f873bf584e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000cccc0000cccc000222222222222222222222222222222220c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333000000003333333300000000cc00cc00cc00cc00cc00cc00cc00cc030303030303030303030303030303030cccc0000cccc000088880000888800033333333333333330000000000000000
  | 0, 1 => 0x33330000333300003333000033330000000000000000cccccccccccccccf3333333333333332222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4326a06947326647328064736506
  | 7, 0, 0 => 0x4732606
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
  | 0, 0 => 0xfc000ffc00ff8e3332ccb321b6fc3c3f0fc31c000000fffff00003fc0f03c0fc703c3c0f03ce3ffc000cc8001b0fffff00000000
  | 0, 1 => 0x3fff003ff00700000fffffffffffffccb321b6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd554ffc00ffae3332ccb323b6d83c3a0e8314092aabfffff4054bfc0f53d4fd727c3c5f17cebffd554eec00bfafffffaaeab968
  | 0, 1 => 0x2aab003ff0050000055154697fffffeefbbbfe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf64b362cf476c5d5ce189fc0c3e03a50aa938d877330ab09328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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

namespace S_126
def pairsG : List (Nat × Nat) := [(10, 26), (12, 44), (14, 30), (14, 46), (18, 26), (18, 82), (20, 84), (22, 30), (22, 86), (24, 26), (24, 88), (28, 30), (28, 60), (28, 92), (32, 96), (34, 98), (36, 44), (36, 100), (38, 46), (38, 102), (40, 44), (40, 104), (42, 46), (42, 58), (42, 106), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 58), (56, 60), (56, 120), (64, 96), (66, 82), (66, 98), (68, 84), (68, 100), (70, 86), (70, 102), (72, 88), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 82), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [10, 12, 14, 14, 18, 18, 20, 22, 22, 24, 24, 28, 28, 28, 32, 34, 36, 36, 38, 38, 40, 40, 42, 42, 42, 48, 50, 50, 52, 52, 54, 54, 56, 56, 56, 64, 66, 66, 68, 68, 70, 70, 72, 72, 74, 74, 76, 76, 78, 78, 80, 80, 80, 80]
def r2sG : List Nat := [26, 44, 30, 46, 26, 82, 84, 30, 86, 26, 88, 30, 60, 92, 96, 98, 44, 100, 46, 102, 44, 104, 46, 58, 106, 112, 58, 114, 60, 116, 62, 118, 58, 60, 120, 96, 82, 98, 84, 100, 86, 102, 88, 104, 90, 106, 92, 108, 94, 110, 82, 84, 88, 112]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [46515843522604, 88193333729874, 85994541572178, 46412764566572, 46514971094112, 31019601777178]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 28
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x4b8567d3
  | 6, 0 => 0xf8bc6304d53f521ed2f2f7e6becd9765b9965a73b07a5041adb1ba19abe7c392a84e27e7941b813090e8d0e18091dd527220ee19721a0e6b69a9113f6554d6105de930955204903b47d0e34d447971ea365b98902f228575233de51b20b6c2f51e7f40b4175643130b71a2b90794ed70
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66d37497c9ce5d6c26c4b9451aa6db65159f0900429eb586be9ea5623e8ed5037677c76deb6b3ea21163fab46e635d6ed14900c2cb407e18383b20f4e134e3af23313480692cdfff61183a16db
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab555400015554000155540001555400008888888888888888888888888888888d5555555000000005555555500000000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222000022220000222200002222000055555555555500000000000000000000
  | 0, 1 => 0xaaaaaaaa00000000aaaaaaab555555555555555555540001555400022222222222222222222222222222222555500005555000000000000000000008888aaaa8888aaaa8888aaaa8888aaaa015401540154015401540154015401540002aaa80002aaa80002aaa80002aaad5555555555555550000000000000000
  | 0, 2 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa000044440000444400004444000044440002aa22aa22aa22aa2222222222222222255555500555555005555550055555500aa000000aa000000aa000000aa00000155555555555555555401540154015402a802a802a802a80000000000000000055550000555500004444000044440000
  | 0, 3 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa0155551111555511115555111155551112aaaaaaaa22222222aaaaaaaa222222255555555555555555555555500000000aa88aa88aa88aa88aa88aa88aa88aa8955540001555400015400000154000002aa82aa82aa82aa8282828282828282855005500550000005500550055000000
  | 0, 4 => 0x55555555555555554444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40c20405
  | 6, 0, 0 => 0x1060c254861144c2348610308120c61c4183081618234a3c860c23493c86106482351610308d40861830853c861c418234a61c40c2349610e0c234c61060c22c86106081288610308124861c41830856
  | 6, 0, 1 => 0x10308b248610234a248610368234861060d934861060852886106602348610308524861c60c234f65c40c204861830813c861060c258861060c23406
  | 7, 0, 0 => 0x1060d308d21c41920c234871060c234831df1060c2348711e18308d21c018308d3c861060c234845c43860c2348711418308d21c01c418308d61060c234921dd1060c2348770418308d21c01060c204861060c234a21c419b0c23487
  | 7, 0, 1 => 0x418234a218010308d24865c418308d21c01060c214861060c280d21c71060c23487
  | 8, 0, 0 => 0x1060c23486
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
  | 0, 0 => 0x1fffffffffc0007fe003ff0f3333cc8cdf90800007ffffc0000ff01c07c0f83c3c3c0f00f39ce000003300006c3c000000000000
  | 0, 1 => 0xffffe00000ffffffffffe003ff00cccc3373206f7c0000000000000fffe337ff06ffc03f8fe0fc1f00fffe007ff003fffff800000000
  | 0, 2 => 0xf0001fffffffc3c000732003e400ffcc3373206f7ffc07fff03fff00001c0000f803fffff01f03e0f0ff00000000003c0000cc0001b0
  | 0, 3 => 0xff01ffffff83ff3337ffccbffd0cccdfffff06f7fffffffffc0000ffcdf37f2feffc000700003e000fff03c03ce7380000701f03e00
  | 0, 4 => 0x3ffff8cdcc81bd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd53546a7fd5557fe803ff5e33338c8cdd10a2aaafffffd00a4ff01d57d4fa7cbc3c2f05f39ce14444732002ed7ffffcab2ae560
  | 0, 1 => 0x7555400000bfd7fffffffaafff51cccc737322ef7d5554aa0025601eeee737ff2efec03f8aa0ac1600aaaa005ff002bffffcab2ae560
  | 0, 2 => 0xffffffffffffff84446320034405ffcd737b2bef7ffd57fff53fff45501d5200fa57fffffffffffff4ff01004809003d5555ee802ff5
  | 0, 3 => 0xcffabffffffa7ff7777ffccbffd9eeeffffff6effffffffffff56a5ffcdf77f6feffd5557fe803ff56fff1bc5fcf7393fc0755f53e9f
  | 0, 4 => 0x3ffffdefeeeffd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 33 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 33 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 33 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 33 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 26
  | 7 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfdfd1678e6641d04e630d416e399ed5fe0379701d3864eabc0e5ddb8ba5e2f21b6213bcdaffe837bae5a0ed7a44baa91a419e3218eac80a88870eb767bdbd96d74da41bc6806fd8b66e4770a59c88df7556cd20e2cc3c19828dd5a3c1c041e2e14e06d240114de3f
  | 7, 0 => 0xffa47019ce630649caad8994c9dcc0d1be7047f6afb03a38a95904f99629d1cc91edaff88a8e20287d9312507435522360b05f565f44859745cf79b544996c482faee1db2ebb9d352788069917d70c3014e06d24112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1210200000801020000200000000000000100000000010610200001000020a10200000021020000000000000020000200000000000e10200000000000000200001
  | 7, 0 => 0x2000020000100002000000000100001000020000100002000020000200000000020000200002000000000000002000020000200000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 28 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 28 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(10, 26), (11, 27), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (18, 26), (18, 82), (19, 27), (19, 83), (20, 84), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 26), (24, 88), (25, 27), (25, 29), (25, 89), (28, 29), (28, 30), (28, 60), (28, 92), (32, 96), (33, 97), (34, 98), (35, 99), (36, 44), (36, 100), (37, 45), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 44), (40, 104), (41, 45), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 96), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (68, 84), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (80, 84), (80, 88), (80, 112), (81, 83), (81, 85), (81, 89), (81, 113)]
def r1sG : List Nat := [10, 11, 12, 13, 13, 14, 14, 15, 15, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 25, 28, 28, 28, 28, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 57, 57, 57, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 80, 80, 81, 81, 81, 81]
def r2sG : List Nat := [26, 27, 44, 29, 45, 30, 46, 31, 47, 26, 82, 27, 83, 84, 29, 85, 30, 86, 31, 87, 26, 88, 27, 29, 89, 29, 30, 60, 92, 96, 97, 98, 99, 44, 100, 45, 101, 46, 102, 47, 103, 44, 104, 45, 105, 46, 58, 106, 47, 59, 107, 112, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 58, 60, 120, 59, 61, 121, 96, 97, 82, 98, 83, 99, 84, 100, 85, 101, 86, 102, 87, 103, 88, 104, 89, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 82, 84, 88, 112, 83, 85, 89, 113]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [89297623081043, 63012189510173, 87099006541868, 82648529392736, 89306183113304, 89297140324947, 47619666894892, 46412781409580, 89181659158612, 62909750792730, 87098364944466, 42116923020384, 63012188348504, 89181625409624, 78233303013472, 62901160793132, 46514971094112, 46240982392876]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 50
  | 7 => 607
  | 8 => 426
  | 9 => 31
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa01b5261668b5525
  | 6, 0 => 0xf5d78a13f24c4ffaf04e53bfee314af7ed9e27aced683a04ecb34ab2e704dad0e4728466e451d096e01900cedbd98c38db0bf9decea03bfdce0f6823c9439cb4c18e893ebdc63880bb67fc22b96108cfb139c2bfad7ca0a5a8b714caa4644766a014a8469b7427a598eafeac97b7058b9689fb1893ddbeff93d7d62a844aa27e789f784070e6f05862504a0359113e084e2e822b4c64ed274a722e714536117e3701c3712f7076642df6a4731dd1bf1518bfc37617d72e3716b3e31914bac60b119755f60a450729
  | 7, 0 => 0x14742edb1385109f13675ed81361064e13608136134c178f134094ce124f981e11bc74d311427efe113ef7131129b4bb107ee14510048b0e0e6fa2b50e150fb00df55ab60dc3bf030dac57240d683f020d634f9d0c451f2e0bee46010bb16cc90b4e86960ae101ee0a8a9ccb0a35e04f0a15f3e70a102759098f4acd0929abb7091053d10891d3ec087b508f0853a23f07dca6b806eb86ba06d8467d06d0221406cb4f9006a874ac05f64e7405b5f86d05b0d54a059368410585680905566afd04cf7e76046c56c7045ad592044f8bc204311bd203d1490502d6b59702c3a51a02c0323a0217f6ea01c0a2e701adefc00169a9a50151c79900ee7a9a00ed5657
  | 7, 1 => 0x2d054bb12cd3970b2cc663a72b57f9062b1724b42ae907422abb391d2aba6c822a6e6cd02a6230c02a5c92ff2a23f4e02a02ed9129c92c4f293bf0c228e734462839bed8282aaa3b27e6dd35274327e3272ca48627081a182525f79c24a7126b249ed592245a8f7723daaaca23cb1bc323c9f221233f98fe233bb589231d34e3226f8be621146e2c205f05c31febec621f5c86281e40eba91cfaceec1cd5ccc51c9de1971c2ddfdb1baa94c31b594fd71ae869901a8af6b41a82b8fc19f6988819f11f49197966591967a65a191b9f8b19011df91885cd54185335d217f36915175e0d31173fb09716f4d72515d145f615c96317158ea45c14dc0db01479277d
  | 7, 2 => 0x47dd3d794776b23b472c79c246dbfe3245f52fd444d3e57c44d248dc44c5664a449aec0f43fd673643f0fb04436df6ca434e2aa442d14849428bfec141a383524080d4373fc5c2233f8ec7693f66c3a93f1870c53f0028873e80882b3e64f3fa3e43a00d3dff59f23dbcd7213d6d90453cf23fa03cabcc2d3c766e513c763adf3bac22e33af7f12a3a732c1d3a6769953990b6dd393dcc74390150a33878e26b386169bc37ccf382360c2dc634b1ebf233abf1fe338cd1a73382ae1f3352c3963315346132c06a0632bdc416328181fc31e86e6d3194ace831554b2230c1874830764302304603d930298b252f3605002f2d41742ea2529b2dd1e7c02d2404f5
  | 7, 3 => 0x67cebcbc67626fc167501ccf669967ef65a0927a6403b657632f8c2e62e814226236c44d61b207b2616d90ec614341506115383f60eb09515e7a70745e77ec1a5e21f32a5ded0e415d6411ef5d557ca95cf5910d5c6f7e7f5bb272975b128f205a7aa1765a53194659b0721d594ce2995902bad758bd71e35830b5a357ef206b574a2e1a572a366256b19186556ef3b354ff352254c5c3a1549072755462dc1653b93c00533f520a5275974e523ac7af51cb9941518a81b55171bdfd500047f24edadf1c4deb8f024dab52544d9b1f0e4d11f1314ca055284c37c6724bec6c984bd606374b1f58a54a8bac234a77870c4a39303b48a0f85a4891a86948471d16
  | 7, 4 => 0x83134f6282e3420f82cf0947828287ca82649a208255a15a81c1eef58168d1ec815e457881141d2980e6c3607f9565377f570ff07ea358697e6066327dd0fff87d2791b07cff4c067cfc958b7c8ff06e7c6267847c06d0a07b8131bf79fe75a079f31e1879decae479a807f878adaf3c78a547dd77be71ec776d562d774759987708dc6a76f61fc276f2570576edce1f76e2099a743ee0ce73dc9290739f1818736e5d0671d4fb06713c407e70ec57cc708c04e070833a4e705a60a2703d20ac6f61bd9c6f0d31046e93a4626e6c0d696e41d2746d9f73646cec92016bd7c96d6b828e3b6b7f01cc6b12ba756ab70fe66a5d6d8d69d17f0b6931d89668c8a28a
  | 7, 5 => 0x9b7673659b0d9c679a3e72399a383f6a999572f6998c1a009871d748984822e49787e53097462e2196d51fb7965f42d896416d52957ed42b957ad50395738f3a94640375946084ed93aa900793921dff9329b46892f47ab5926ace639248a43491318d9890996e7790864efd907799548fd751e68f58542e8f4736618f1981a38e7b24738e112fb38d32f1478cafb00e8c4661908c3df0498c0fcc978ba885288b41456d8ac2f8b6898c180c8972a06889253d2988dc4f8288b09445884a06e7883da61f880cee8687ef607b87bd0df2875cc5a7875bae16872c744a86e9adc28698f625868b433b85ddf8378550838c852758b6845e76be83fff40483af0ef9
  | 7, 6 => 0xb5e996d6b5c9bb84b5a4d64fb55bb435b3dd09e5b29d7936b230aa92b2115aa0b20a6775b1c24a7fb15b0a64b11c225ab0b93c27b083ae49b05ddf64b0040d53aff5525cafa095e0aecd5a69aec42b83ae322b3face65a85ac9d4b7eac5bd2c7ac1fcc24ac1622fbac132a3daba17a17ab392a54aafffa6caaf7b587aa1d5a1ca8472532a830697da82e5aaba7339f5ca6f2f3bca681b707a664adcfa60106a0a5b7b460a4d55030a44f2b4aa401d783a39afd0aa37e9414a2c9a4c2a2c013dda2754b28a23c358fa1d567b1a1c4a359a0c698b29f73db939f2dd7079e5494c79e176ecb9e0b91d79e0341399d833d0d9d56dcac9ca0039b9c9822559b956f4a
  | 7, 7 => 0xd1d9f268d1b51155d16bcd99d0f9b3c2d0563805cfcce651cf407144cf007eb0ced644e2ce860bb7ce30afc8cded8847cd955fcccc478247cbd7cb9acbaf31f0cb214f4fcad1201bc9f7080bc9bb2ccdc9b8d592c945605bc91b24fdc8c49cb4c86f33eac813aa97c7d6f5bac7adb006c7a59af4c71ad989c6e1bd74c67f23bdc67ed741c5964ff1c56630fac5464492c537b917c5330afec5032ca6c43be9b6c3aba13ac3376a2fc2c02331c244f79fc1d8c557c1d7e97bc1af5cdcc05b6139c047c27ec03aa46bbf6b2baebeb6bb41be86551cbdd9a0d7bd7d5e91bbd88bbfbb3418a8bace1b3bb84bc6d0b78e6097b77241e9b754e947b68f5d64b687520a
  | 7, 8 => 0xf008d9a9efeb3a30efcfb7edef189e53ee0badebedbdd211edb1d2a7ed4a3ecaecb0f16cec0c0acfeb59dbd0ea72fa38ea7269cbe9d2a346e8a85c02e7f9ecdfe75a83ace74ea068e744fa7de685ffaae618b202e5e03d15e5d3c32de5abbc3ae592816be4fa7372e4d7559fe3fe676ce3e02e5be35afae6e2a5312be21090ece1e14b26e0e9f8b1e0277a65dfdd4bbcdea88205dde397fcdd17d239dc44bed7dc2eb288dbd98c38dbb49797db57c61adb503990db2d4183db2135bedaa84752da89dfb6da222d67d9ec8cf9d82b1f97d79fc674d682427ad65b3f0fd59440b6d46a1c4fd44bf036d43ee6d4d40d082cd39c51fed2ba8ec5d240b5b8d202a09c
  | 7, 9 => 0xfedb5971fec11671fe8e9fb3fd9c6aa0fd9b6b34fd3cf676fd0886c5fcfb0690fcd3c5d1fcd36892fc6db308fc6ba056f9bdfba6f9573119f94e73fef9337a90f8aa079bf780c77cf76ec7a4f62ab9b9f4d3bca8f4cad83af46e1d1ff3b2c976f3a93316f3667e36f2f19ae5f2d47587f11a2739f06f9b64f06eead0
  | 8, 0 => 0x3158e5f7315793512eeb9d9e2ecb0af82ecb07db2e8161812de250752d5db3a82d137bb42cfa0dc62c07c3d52b6edaf12b61d0852a23fcd82a134ad9299e18fb28e43b1e28d33cda28c93b4a25050bbd24582c8423d4433c23c8f7f122643afd21b11340211ed87820d53b2f20d44a151f233dd11ebe6d631e7a9e281d6cc1251d29cf891cf51ab41c92f1f71bcad3701b5611741a69146e19cec221194af0fa191da05119056fde179e92531783eafc16d70eee164c2c8e15c9f8f413e03d4012034bf41134d98b10cf47f7100673930f5129f60dac57240c5d09e50b907baf0a7c280e0a1fa6d6072f7f9a04e2615e02c61e3b021425eb0163536b00672439
  | 8, 1 => 0x54645100536d36bc52f4ce4052d9dbb352c743405287781551e8ca485193eedc4fd860234ef8d9b44d5b0f1f4d2c78994a80849f48812873485d335648262bfc47fe851e47e83f4847aeab82479b573f4747e7a84729fcca46a7880d462e36a14553225e454ab35b44a1f9124210a9cf41bedf38416b83fa41579f7d4129e34b40bb73743fa2db913f4c73e93f3c68383ee651823ed3e4373eb9d19d3ea9d6383e8e344a3e70b6583e01a1153d4090303b860e3b3ab903833918c5e238b598033878e26b379bce5137933a553758d8c13740a3f8351f4ba534a6bbf3348ca9593415ef493380ffa7333debc0331bd8e23271372f326090e231b11721316461b0
  | 8, 2 => 0x73d65445739aba4d72e83991712eded3709007b3702538917014b70e6ece9a516ddf9bf86ddf391b6ce1db266ccba2d86ca5b7746c9dac1a6bc50eb06ba28d866aef6af06aad1ab56a08f33d69a020e968cac95766a00faf66337e2b661c891c65c297b665a9e55465a3f96a6589e6d0657e3cb16388f31c6256236e6252acaa623d59bb61da8d7c61c4ca0961aab76f60de9ed75fe8db155fdbcaf95ed814615e9179445e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d85382e5d220a4f5cf92bd15c5e68305c09abb45be9bf4c5b104e755ab1743c5a659f515a4f1bf45a3189ca58afec95587c40115759a0dd56bc14ea555817c95497707f
  | 8, 3 => 0x9b2729919a1ae87b99f353819856c76d97c1956c973ed5bb971b78fa96bfd52d96207c3895f6170295244d06948b2054943c37c093ef512a936e5d7d92251e76913ca0a89089b0019016997d8cf9d90f8cf5db518ca426748bf9ac1f8b1197d98a80765f8a59084f8a4cadd08a31c075887fc317873abcfc869920c38679d8ee863e8dca85618e778494356b84554d618379858d82b4986e82912c5381fd568a81a0fddb81825f16815e91d780761e00802baf917e439ce07e29b6107dbe67387cc55b347be224367b71e4607b6994847b4f81ea7a915ed17a5260d57a4a86af79fe75a07824a817781bbe88775fe21d771805597656ba3b75ae762f73effae7
  | 8, 4 => 0xc4c3a943c3a8c66bc25b793ec2054b3fc1d0a481c1c7c6d9c1905420c0b1d38bc01f313fbe91cc00bdab94d2bd0b56b6bceb6dddbc61b383bbec2fc5bb73ec4ebaf6b536bac7e909ba7e2584b91526ddb8a6039ab7f3667ab77b7096b6e81122b55cf615b4e46663b4ca53c9b359fd8cb3491b5db3415c51b2eae545b2de2e72b2aee19fb1b9b89cb1969067af29480eadeac070ad512624ac857047ac4113c9aba938e9aba72f48aaab0016aa913bfaaa2928b5aa048108a9167427a90a9eb1a8adeb37a8836763a69ea38aa3bc95ada2dc573ea2856c09a22ad984a1227608a01ea3699fdffdca9e7fde839d5b548d9d4346a79c8471599c702a6a9c545004
  | 8, 5 => 0xe5b3348ae548998ee5439b84e4ee52bee43e99c8e3db6be9e39c45fae231d891e1e9a166e1b418c1e19a597ce02ff8c6e0197569dffc3c88dff6d8e6df7e4a35df632782df333469deea97d0ded08536de1a2cf5dd999779dd2676c2db9cc1d4db9620ccda3bba91da117184d9997548d980a4dad92f797bd909a4cbd8bf007fd76b586dd7575791d74a8cf3d744e4e4d7244ef1d6324223d513ef94d4e71ac7d4a2d4acd4a1fb70d4950c5cd395ba5ad303e22ad2e7ae7fd0343197cfe6e6c3cf7e006acf56029bce077de0cd6a2309cd1adb1fcb9ed109cb10881bcaa8a944ca6f605dca247a61c9dc7472c963e4c0c949d226c749d4ecc6160ec4c5d0bc2e
  | 8, 6 => 0xff42f187fea82cddfe27bbcafe1aa226fdf39789fd95197efd6648a9fcfd74c7fc53be82fbd7cab9fbb7c077faea3f8cfa7fc083fa3b72c5fa0434e2f9305a69f855826cf7e6fda7f7705476f65a6128f5d284e5f4d26aa8f498f3c6f2d80fa1f1551f9cf0af7675f062e301efd70c9eef463ff4eef0d408ee43f5cfee18f3a5eb9a0147eb6e52dfe9b49d18e9b0e5b2e98d012ee92179cde81538b7e7ab06f8e7a23e5ee65117a9
  | 9, 0 => 0xf4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2b777c4cfb398956eaa83b7fa90a7af9c904481bd867a875885e9baae7be7163e4d8b8bdc4328eb013d421e4436c21e2331caa44b30be63352efa42272a92cbe41b37b02512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f000ff00f000ff00f000ff00f000fcfc0000fcfc0000fcfc0000fcfc0000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00fcfcf0f0fcfcf0f0fcfcf0f0ececa0a0ffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000aaaa0000aaaa000000000000ffffffff00000000ffffffffff00ff00ff000000ff00ff00ff000000f0f0f0f0f0f00000f0f0f0f0f0f00000cccc0000cccc0000cccc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff00000000000000000000
  | 0, 2 => 0xffffffffff000000ffffffffff000000ff00ff00aa00aa00ff00ff00aa00aa00f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0f000ff00ff00ff00ff00ff00ff00ff00fffffff0f0fffff0f0fffff0f0fffff0f0ff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000cccccccccccccccccccccccccccccccc
  | 0, 3 => 0xff00ff00ff00ff00ff00ff00ee00ee00ffffffffffffffffff00ff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffccffccffccffcccccccccccccccccc00ff00ff00ff00ffff00ff00ff00ff000000000000000000ffffffffffffffffffff0000ffff00000000ffff0000ffffffff0000ffff0000eeee0000eeee0000
  | 0, 4 => 0xffffffffff000000ffffffffaa000000333333333333333333333333333333330f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffeeee0000eeee0000ffff0000ffff00000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffff0000ffff0000ee000000ee000000ffccff00ffccff00cccc0000cccc0000
  | 0, 5 => 0xffff0000ffff0000ff000000ff000000ff00ff00ff00ff000000000000000000ffff0000ffff0000ffff0000aaaa00000000ffff0000ffff1111ffff1111ffffff00ff00ff00ff0000ff00ff00ff00ffffffffffffff0000aaaaaaaaaaaa0000ffff0000ffff0000ffff0000eeee0000eeee0000eeee0000eeee0000eeee0000
  | 0, 6 => 0xff0000ffff0000ffff0000ffff0000ffcccccc00cccccc00cccccc00cccccc00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfccccccccccccccccccccc0000cccc0000ccccffffccccffffccccffffccccffffcccccccccccccccccccc8888cccc888800ffff0000ffff0000ffff0000ffff00ffffffff00000000ff00ff0000000000
  | 0, 7 => 0x11111111111111111111111111111111ffffffffeeeeeeeeffffffffeeeeeeee0000ffff0000ffffffff0000ffff00000000ffff0000ffff0000ffff0000ffffffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaa0000ffff0000ffff5555ffff5555ffffffffffffffff0000ffffffffaaaa0000
  | 0, 8 => 0xffccffccffccffcc000000000000000000000000550055000000000055005500ffffffff00000000f0f0f0f000000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffffffff0000ffff0000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffff0000aaaa0000ffff0000aaaa0000
  | 0, 9 => 0xccccffccccccffccccccffccccccffcccccccccccccccccccc88cc88cc88cc88000000000000ffffffffffffffffffffffffffffaaffaaffffffffffaaffaaffaaaaffffaaaaffffaaaaffffaaaafffffffffafafffffafaaaaaaaaaaaaaaaaa00000000000000005555555555555555ffffffffffffffffcccccccccccccccc
  | 0, 10 => 0xffcc0000ffcc0000cccc0000cccc0000ffffcccceeeeccccffffcccceeeeccccaaffaaffaaffaaffaaffaaffaaffaaffffffffffffff0000ffffffffffff000033333333333300003333333333330000fffafffafffafffaaaaaaaaaaaaaaaaa11001100110011001100110011001100ffffeeeeffffeeeeeeeeeeeeeeeeeeee
  | 0, 11 => 0xee00ee00ee00ee00ee00ee00ee00ee00fff0fff0fff0fff0aaa0aaa0aaa0aaa0f0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000ffff00000000555555550000000055555555ffffffaaffffffaaaaaaaaaaaaaaaaaaffffffffffffffffffaaffaaffaaffaaff00ff00ff00ff00aa00aa00aa00aa00
  | 0, 12 => 0xaa00ff00aa00ff00aa00ff00aa00ff00ff00ff0fff00ff0fff00ff0fff00ff0fff00ffffff00ffffff00ff00ff00ff00f0f0f0f0f0f0f0f0f000f000f000f000aaaaffaaaaaaffaaaaaaffaaaaaaffaaccccccccccccccccddddddddddddddddffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffff00ffffff00ffffff00ffffff00
  | 0, 13 => 0xfcfcfcfcfcfcfcfc0000000000000000aaffaaffaaffaaffaaaaaaaaaaaaaaaaffffffffffffffffeeeeeeeeeeeeeeee00ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00cc00ffffff00ffffff00ffffff00fffffffffffffffffffffff0f0f0f0f0f0f0f0
  | 0, 14 => 0x33330000333300003333000033330000ffffffffffffffffff000000ff00000033333030333330303333303033333030ffffffff00000000ffffffff55555555fffffffffff0fff0f0f0f0f0f0f0f0f0cccccccccccc0000cccccccccccc0000eeeeffffeeeeffffeeeeffffeeeeffffffffffffffffffffffffffffaaaaaaaa
  | 0, 15 => 0x550055005500555555555555555555cccccccccccccccccc00cc00cc00cc00ffffffffffffaaaaffffffffaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaa000000000000000000ff00ff00ff00ff00ff00ff00ffffff00ff00ff00ffffffff00ff00ff00ff00ee00ee00ee00ee00ffff0000ffff0000fff00000fff00000
  | 1, 0 => 0xff00ff00ff00ffffff00ff00ff00ffffffaaffaaffaaffaaffaaffaaaaaaaaaaccccc0c0ccccc0c0ccccc0c0ccccc0c0ff000000ff000000aa000000aa0000000f0f0f0f0f0f00000f0f0f0f0f0f000000ff00f000ff00f000ff00f000ff00f000005555000055555555555555555555ccccccccccccccccccccffffccccffff
  | 1, 1 => 0xffffffff0000ffffffffffff0000ffff00000000000000000000000055555555ffff0000ffff0000ffaa0000ffaa0000ffffffffffffffffffff0000aaaa0000ffffffffffffffffaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaafffff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00f000f000f000f000
  | 1, 2 => 0xff00ff00ff00f000ff00ff00ff00f000ffeeffeeffeeffeeeeeeeeeeeeeeeeeeccccffffccccffffccccccccccccccccffff0000ffff0000fcfc0000fcfc0000ffeeffeeffeeffeeaaaaaaaaaaaaaaaafffcfffcfffcfffcff00ff00ff00ff00cccccfcfcccccfcfcccccfcfcccccfcfeeffeeffeeffeeffeeffeeffeeffeeff
  | 1, 3 => 0xffccffccffccffcceecceecceecceeccff00ff00ee00ee00ff00ff00ee00ee00aaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc000033333300333333003333330033333300aaffffffaaffffffaaffffffaaffffff00000000111111110000000011111111ffffffffee00ee00ffffffffee00ee00
  | 1, 4 => 0xff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff000000000000000000eeeeeeeeeeeeeeeeffffffffffaaffaaaaaaaaaaaaaaaaaaffffffffff00ff00ffffffffaa00aa00fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8ffffaaaaffffaaaaeeeeaaaaeeeeaaaa000f000f000f000f0f0f0f0f0f0f0f0f
  | 1, 5 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff
  | 1, 6 => 0xffffccccffffcccceeeecccceeeecccc33333333333333333300330033003300ffffffffffaaffaaffffffffaaaaaaaaff00ff00ff00ff00fc00fc00fc00fc00ffffffff00000000fafafafa0000000033333333333333333333000033330000ffffffff00000000ffaaffaa00000000ffffffffffffffffffffffffeeeeeeee
  | 1, 7 => 0x330033003300333333333333333333ffaa0000ffaa0000aaaa0000aaaa0000fffcfffcfffcfffcccccccccccccccccffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffaaaaffffffffffffaaaaffffffffffffff00ff000000000000000000ffffaaaaffffaaaaffffaaaaaaaaaaaa
  | 1, 8 => 0xffffccccffffccccaaaa8888aaaa8888ffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffffffffffffffffffffff00ff00aa00aa00
  | 1, 9 => 0xffaaffaaffaaffaaeeaaeeaaeeaaeeaaf0f0f0f0f0f0fffff0f0f0f0f0f0ffff000000000000ffff000000000000fffffffcfffcfffcfffcf0f0f0f0f0f0f0f0ffffffffff00ff00aaaaaaaaaa00aa00ff00fc00ff00fc00ff00fc00ff00fc00ffff0000ffff0000f0f00000f0f00000ffffffffffffffffffffffff00000000
  | 1, 10 => 0xaaff0000aaff0000aaff0000aaff000000000000ffffffff00000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaaffccffcceecceeccffccffcceecceeccff000000ff000000ff00ff00ff00ff00ffffffffffffffffaaaaffffaaaafffff0f00000f0f00000f0f0f0f0f0f0f0f0ffff0000eeee0000ffff0000eeee0000
  | 1, 11 => 0xff000000ff000000ff000000ffffffffffffffaaaa0000000000000000ff00ff00ff00ff00ff00ff00aa00aa00ffffffffeeee0000ffffffffeeee0000ffccffccffccffccffccffccffccffccff00ff00ff00ff00cc00cc00cc00cc00ffffff00ffffff00ff00ff00ff00ff0000000000ffffffff00000000f0f0f0f0
  | 1, 12 => 0xffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000ffffffffffccffcccccccccccccccccc11110000111100001111000011110000ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000fff0f0f0fff0f0f0f0f0f0f0f0f0f0f000000000555500000000000055550000
  | 1, 13 => 0xffccccccffcccccccccccccccccccccc00000000000000005555000055550000cccc0000cccc0000cc000000cc000000fff0fff0fff0fff00000000000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffff000000ffffffff00000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 1, 14 => 0xffffffffffffff0000000000000000000000ffff0000ffffffffffffffffffffccccccccccccffffccccccccccccffffaabbaabbaabbaabbaabbaabbaabbaabbffffffff00000000ffffffff0f0f0f0fffffff00ffffff00aaaaaa00aaaaaa00ffff0000ffff0000ffcc0000ffcc0000ffffffffffffaaaaaaaaaaaaaaaaaaaa
  | 1, 15 => 0xffffffffffffffffffffaaaaffffaaaa0000000000000000ffffffffaaaaaaaaff00ff00ff00cc00ff00ff00ff00cc00ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000cccc0000cccc0000ccccccccccccccccffccffccffccffccaa88aa88aa88aa88fff00000fff00000fff00000fff00000
  | 2, 0 => 0x3030303030303030303030303030303ffffffffffffffffee00ee00ee00ee0000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff00aa00ff00aa00aa00aa00aa00aa00ababababababababababababababababfffff0f0fffff0f0aaaaa0a0aaaaa0a00000ffff0000ffff00ffffff00ffffff
  | 2, 1 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaaff000000000000000055005500550055000000000000000000ffffffffffff000000ff00ff00ff00ff55ff55ff55ff55ffff00ff00ff00aa00ff00ff00ff00aa00fefefefefefefefeaaaaaaaaaaaaaaaaffffffffffffcccc000000000000000000000000000000001111111111111111
  | 2, 2 => 0xfffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc000000003333000033330000333300003333ffffccccffffccccffffccccffffccccffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffeeeeffffeeeeaaaaaaaaaaaaaaaaaaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 2, 3 => 0xf0f0f0f0f0f0f0f0fffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0000f000f000f000f000f000f000f000ff0f0fffff0f0fffff0f0fffff0f0fffff0fff0fff0fff0fff0fff0fff0fff0ffffffffffccccccccffffffffccccccccffffffccffffffccffffffccffffffccccccccccccccccccffffffffffffffff
  | 2, 4 => 0xf0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff0000000000ffffffff00000000ffffffffffffffffffccccccffccccccffccccccffccccccff000000ff0000000000000000000000ffffffffffff0000ffffffff00000000ffffccccffffccccccccccccccccccccffffffffff00ff00ffffffffff00ff00
  | 2, 5 => 0xffffffffffffffffffffffffff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffccffccffffffffffccffcc000000000000000000000000fffffffffffffffffff0fff0fffffffffff0fff0ffff0000ff000000ffff0000ff000000ffffccccffffcccc000000000000000000000f0f00000f0f00000f0f00000f0f
  | 2, 6 => 0xffffffffff00ff00ffffffff0000000000330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfcffffeeeeffffeeeeffffeeeeffffeeeeffffffffffffccccffffffffffffcccc00000000000000003333333333333333ccffccffccffccffccffccffccffccfffffffffffffffffffffffffff0f0f0f0
  | 2, 7 => 0xffffffff00ff00ffffffffff00ff00ffffffff00ffffff00ffff0000ffff00000000000000ff00ff0000000000ff00ffffffffffffffffffffffccccffffccccffffffffffffaaaaffffffffffffaaaafffffffffffffffffcfcfcfcfcfcfcfcffffff00ffffff000000000000000000ffff0000ffff0000ffff000000000000
  | 2, 8 => 0xfffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ff00ff00ff00ff00ff000000ff000000fffffff0fffffff0fffffff0fffffff0ffffffffffaaffaaffffffffffaaffaaffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 2, 9 => 0xfffffffffffff0f0fffffffffffff0f0fefefefefefefefefefefefefefefefeffcc0000ffcc0000ffcc0000ffcc0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fc00fc00fc00fc00fc00fc00fc00fc00ffeeffeeffeeffeeffeeffeeffeeffeefffffffffcfcfcfcfffffffffcfcfcfc
  | 2, 10 => 0xfffffffffffffffffafafafafafafafaffffffffffffffffffffffffccccccccff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x8070301400a040180802005
  | 6, 0, 0 => 0x20081e2108001808030f03c400960200c3e0f08001808030f074380960200c360f08025834040103c30106020081e10048658080f0c040280060b80c2c0f08001808030a840280060204c0406028018081208828120060201c0c10048018040f050381a00602030160a04801808020582812086
  | 6, 0, 1 => 0x20081e10160018080307840122b60d010040f050398340401808441060103c301006801808020782854006020a4040f080018080f0503828006020081e2808021808031104028006020301e0a0482184e030103c200060200c042213001808020c0404a006020081e240808d808030108814006
  | 6, 0, 2 => 0x2008140e12801808030f074203b60200c3c1d080e98080207828720061c010040f05001808370784012006020086a0f0c00180812088d8120060200c0e3502801808020786020006020081e340700180802078a066006020081e32070018080f0802462006180bc1e10048b98082d0103c14006
  | 6, 0, 3 => 0x20f4040f08025808021104078006
  | 7, 0, 0 => 0x200c04102489400e04018081e480491dc08030604012250038100602078408c0070200c3c1d080245ce1a018081e4508025c08030f0401225173810040f08024780870200c0a101285000e440210c040f0808dc0842078401241003810060707828120070200c80020782800e04010bc1e0508001c0803010d41e3f0038f80803010404a007
  | 7, 0, 1 => 0x200c040f0814400e040f03c20091e0b9c080f02840283c00381006020794020007020081e4f048f000e04010bc200912801c88040183c1414003810060207938740072681006020784012e3e020081e101e001c0602050244a0d00393008030103c200070d01006020784096e04018086c0912801c08030103c204a0038081e33048f01a007
  | 7, 0, 2 => 0x200cb20f0816000e04018081e5704801c0803010742009003810ac030103c200070200c04160789800e04218081e0a0488dc08030103c203a0438081e0a048f01a007020081e36048f000e04018081e0a2a801c080207840923c00381004091309478007020301e10048f000e540201c1e1004801c08030103c1253003810060207840a4007
  | 7, 0, 3 => 0x200c040f3104000e030103c206106801c08600903c0a1000386808030103cbe1070200c043a1309400e04018081e102f001c08030603c203a003810061e07840762e70200c3c0f080e85ce04018581e100a001c0803011742009003810060207840125c7020081e101e16c00e04018081e102d001c340401808221004b81020091285078007
  | 7, 0, 4 => 0x200c04353401400e04018081e1033801ca804078281214003810040f1d098780070218024100489400e1a0200c040508095c08430103c2009043810066607840120070103c204b1e03400e040184074250a001c086507840123c003810042f078407400702008c810048f000e040103c20631e001c060207828740d0038100602078d874007
  | 7, 0, 5 => 0x200c041c0489400e040103cda101e001c08020903c20090439c008030103c4c0070200c040b0489800e1a020081e05080f1c080f080e8283c003810060207814380070d11008030103c14e0401808d010049bdc080307840dc140038100602368404a0070200c1e10049b000e04018081e10049adc0803079a81214003810c00f08024d2007
  | 7, 0, 6 => 0x200c800f0805000e040103c38091e001c08600903c203a00380c3c0f080241a2e70183c0a100a03400e1a0200c041607841c0803011cc20090038100602390244a0070200c0e0f0489800e0401900040f13001c34040104012251e39c0080307840280070200c041d0e02400e04018081e7119801c0803058401214003810040f1404000237
  | 7, 0, 7 => 0xd0100602080e84ae040183c20093d001c061004894280d0038085e0f080241a0070200c040f3c84000e043c0081e1004801c080307824ee140038100602078281c0070200c04102c09400e040103ce4091e001c08023b03c200911b810060207824ea0073a01006020784000e440200c1e260a001c060207840920d00380c0409130941a007
  | 7, 0, 8 => 0x210c1e100485046e1a020081e101d0f1c0803010cc122500383c20090a0f01a0070200c040f0e0ec00e5402008160a04801c08030103c383a003810060f08024f62e70200c040f1002400e440200c041d08001c080207840b03c0038108602078244c2370d15008020782812e02078244c3c06801c08030103caa2600381006020781466007
  | 7, 0, 9 => 0x183c203a0a03400e04018081e8004801c0803010741409003810060207840fe0070d1c008030103c20e040103c50101e001c340401808161004b810040f198247800701878600f080245ce030103c742606801c0802078143010003810060f3f024280073e81006020784000e04018081e721d001c0803010a02025003810060207840f8007
  | 7, 0, 10 => 0xd010060207824eee030103cda1006801c34440200c040f133810068707840120070200d0c020784000e040183d0a090a001c08030103c2084003810061e07840124770d01006070784012e1a0200c800207841c0803010401283003980240f080241a0070d00c040f028401ae040183c200941001c08030103c2081003808602f0784012007
  | 7, 0, 11 => 0x10040f0503800c1a0200c040f08155c08030103d220900380c040f0e0241a0070200c040f4804000e8f020081e0a04801c08030103c208e00381006020812c4a00702234040f080e800e0401a30040f08001c08030103c208b00386888040183c201470200c040f0822800e0401a25101004801c340301040122506b8100602078cc74007
  | 7, 0, 12 => 0x18081e102c03400e0401a5c1e1004801c08030103c1c26003868080307828121470200c040f4b04000e04018301e1004821c080207a54123c003810060f080fc2800702009280f0802400e04018081e1049801c080207860203a00386808030103cfc0970200d240f0802400e020791420091e001c08030103c143b003868040f08024780d7
  | 7, 0, 13 => 0x200c049e0784000e030103c660906801c0803038d420090038100602078413a007020785e0f080245ce1a0200c040f42825c089c0103c2009003810060207825360070200c040f0826800e040104420091e001c08030117c202500381006020784132007018081e45080e800e040183c200e0a001c34030103c203a06ba6008030103c20007
  | 7, 0, 14 => 0x200c3c64080245ce04018081e1051001c0803010741226003810040508094780070200c040f5084000e040181c1e8504801c88040180814250039100802078cc780070200c040f080a800e0401808200950001c08030103c9e09003930080307840280070200c040f4f84000e040980c043502801c08020797c203c00380c040f140401a007
  | 7, 0, 15 => 0x3801006021104000e04018081e1031801c3404018081e1007386808030103d4a1070200c3c0f0e02400e04018081e1052001c08030103d2c1c00381006350781428007020085e640802400e1a0200c040f080fdc88040103c143c003810061d08024280071f01006021a83c00ea30200c040f08001c08021783c2009003810060f0515428007
  | 7, 1, 0 => 0x200c1e101d85000e040103c200956001c08030103c20ab003810060207aa8120072a010040a0489400e04018781e102c001c08030103ce409043810041607840780070200c040f1d89800e04548081e1004801c08030103d500900380c601207840120070229c1e1004a9800e04300481e3604801c060207840960d00381006650784012007
  | 7, 1, 1 => 0xd01006020e84012e03012cc1e101d001c08030103c12b200380d62020784074007018081e5f0803400e04018301e7204801c0803168081e10003ac008030103c200070200c040f0518400e040104074251e001c08030103c20af003810040f1992c780070d010060f0489828e04018781e1c048b9c08030104012ae0038100602080255a007
  | 7, 1, 2 => 0x2a010040f050e800e440200c3c0f080b9c08b8018081e1000385c88030103c200070200c040f5b84000e0301014202506801c0803010d41e6d003810060207870120070200c040f04ad800eb50200c040f08001c08035a03c20090038680803010d41e0573801006020809400e040181c1e0508001c0803078d01214003810040f0512c78007
  | 7, 1, 3 => 0x201c1e10048f000e04018081ebd04801c08400103c203c003910080308094280075e01176020784012e04218081e050808dc040f02840780d003810060f2a898280070200c040f0502410e44020085e0f08001d74040103c203c0038100602049dc4a0070200c3c0f0802572e440200c042612801ce0040103c203c003810040b0802478007
  | 7, 1, 4 => 0x220101e100a0f000e0401809881004801c084301040122511b810060207841860070200c04c20802400e02080244a3c06801c08030f03c1409173810060f081f02800760810061e0784012e0401808205512801c0803013001e10003810040f049dc780070d01006020784076e44020081e261e001c08030103c12bf0038100602078417c007
  | 7, 1, 5 => 0x200c040f1d1dc00e0401b281e1004801c3404018081e3404b810060a0489428007020081e102a8f000e040181c1e101d001c080f19824283c003810040f6482812007020085e0f0502400ec80200c042208001c0803011f812250038100602078418e0070200c040f0512400e04630081e1004801c08030603c14090038100602078418a007
  | 7, 1, 6 => 0x200c04640502400e1a0200c04d108025c0803010d41e2800381006d00103c2000722010c0120784000e04018081ecf08001c080f05024283c00381006026704012007020081e0a04b3400e0401809981004801c0602080e84a0d003810061232040120070200c040f0832c00e04098080c1004801c0802079f8123c003810060207828b6007
  | 7, 1, 7 => 0x20081e106a8f000e1a0200c1e102a851c080307840c214003810040f2589878007020081e85048f000e040183d20100a001c08030103cfc3a003868880401808202570200c1e104585000e0401b50040f08001c08430103c203a11b8100602079844c0070103c203a1e03400e0401b4c1e1004801c080207841a43c00380c600f0802428007
  | 7, 1, 8 => 0xd0100602050244ae040103cda1808001c34040103c66091e380c0e0f080241a0070200c04101f89400e04218081e340488dc06020784012d80038100602088d8120070203c204b0a0f000e04018081e9504801c3444020081e101e3810060207841ae00702180240f0502400e030103c20096b001c8804018081e1c003810060f050e828007
  | 7, 1, 9 => 0x22010060207841bce1a020081e0a048f1c080307840121404381006026e83c20007020081e182404000e040103c203f1e001c0803010401c25003b7008030103c200070200db60f6d02400e046c8481e1004801c08030103c122604380c040f049dc1a0070200c040f1204000e04018081e101c801c7004018081e10003810060207a1474007
  | 7, 1, 10 => 0x200c1e102485000e04018244c250a001c08030103c20e0003810060207828b0007020085e0f0489800e440200c040f19801c08120784012df00390c040f080241a237020081e10070f000e04018081e4913001c7c040183c2014003810060c078244c0070d00c04300784012e040103ce2101e001c060207840aa0d003810061e078244c2e7
  | 7, 1, 11 => 0x200c1e100a16c00e04018081e1072001c08030784012e37138101e0913050780070d010040f0812c78e04018086a0f2f801c0803010181e050038105e0f08024280070200c040f1316c00e0430048221004801c3404018081e0a1d380c1e0a048501a0070200c1e360485000e04018083a0508001c080301384200900386808030103c20617
  | 7, 1, 12 => 0x2180240f0489800e54020081e2808001c08022e840123c003810060207860200070200c1e3a1305000e54020301e0a04801c08021a83c0a3c003810041d08024780070200cc8100485000ee90200dd00f08025dce030103c200900381006e607840120070200c040f7282400e0401808c80913001c080207828740e00395008020782812087
  | 7, 1, 13 => 0xd0100602078d812e04018083a101d801c340401808122612b86808030603c200970200c040f083ac00e030103c203f06801c080301074203a0038100602080ec4a0070d010060f0284028e04018081e48049bdc08030103c664b003810860207840c22370d0f808030103c20eea018081e1004801c08430103c200e00381006020584012087
  | 7, 1, 14 => 0xd010040f0489878e030103c200e06801c080207840763c0038100412078401c0070200c040f7782400e1a0200c200912851c08030103c144b003810060207841dc007020085e0f7682400e04018081e1037001c3404010bc1e1004b810060c0584012007020081e10338f000e04018781e1004bb1c34030103c140906b810060f3684028007
  | 7, 1, 15 => 0x200c04110502400e04018081e5813001c0802079c4663c003868080301190200970200c040f083d000e040183ce4090a001de6030103c2009003868080f08024283c70200c040f083c800e04788081e1004801c08030103c643a003810061208840120070200c1e1c0485000e0401808680912801c08030103c20f004386808030103c205b7
  | 7, 2, 0 => 0x18083a100483400e0401840aa250a001c3404300481e1004b868080307840741470200c3c0f3f0245ce1a0200c040f7d025c08030103c20f9003810060f0816028007023e0040f0502400e1a0200c040f1d099c08030103c20097bb80c1e09130501a0077b01086020784012eba0200c040f08001c08030103dea09003810040f1a02478007
  | 7, 2, 1 => 0xd3f808030103c20e04010cc12251e001c08037e83c20090038101e102a850780070200c1e280805000e040183c66090a001c8804010404a3c00386808030103cda107018086a0f0283400e00020081e1808001808021783cfc0900381006fc0784012007020081e05198f000e04018081e341d001c08030103c20f0003810060f08025f6007
  | 7, 2, 2 => 0x200c040f02c1c00e04018081e1069001c0802050244a3c00381006160903c200070200c046808025d8e04018081f0608001c080207840130511b810060207842080070d0100602079c812e04018081e1081801c080301190fc09003810060207842040070200c040f0840400e1a0200c040f0e025c0802078401300003811fe02078401c007
  | 7, 2, 3 => 0x10c01e10048f000e040183c204b0a001c0802078cc743c0038100602081844a0070183c8a100485000e04018081e1085001c340307840121406b810060207841aa0070200c040f0802612e04018081e4b13001c3404018081e102c3810060207842100070200c04160782800e1a018081e0913035c060207840760d0038100602059c812007
  | 7, 2, 4 => 0x1808600f080e800e040184420090a001c88040181c1e1000381006020781420087020081e0a1d0f000e040103c20611e001c080301044122600386808030103c501070200c040f0843800e1a0200c040f19825e1a04018081e1004b810041025894780070200c040f0843000e040183c20d70a001c080301028742500391008038583c20007
  | 7, 2, 5 => 0x1a0200da60f08025c08030603c0a1000380c1e102a8501a007020081e1004c4e24e040183cbe100a001c08030f03c0a101738100602080244a0873801006020782800e04018081e7108001c08030103c2111003810060207842200070200c040b0502400e440200c040f3b801c08030103c210f003810061e0e84012007
  | 8, 0, 0 => 0x1232030103c20090040023004018081e100480200004018081e1004c140100001b6c040f080241a008000000803010d41e050038000004018083a1004801c000401c5c040f08024010000200c040f0502400238000100602078422c09004000060207840121406802000000200c1e091305000e000204c0602078407400800010060207840131500400008030f0081e0a04802000440200c040f08000470002201228030103c20008
  | 8, 0, 1 => 0x10060207840131d004000001a0200c040f04899c000401a24046808024010000001006020784076007000100602078cc123c00400026030103c20090680200004014701e10048f0010000200c051b078401200800010060207840131300400234040183c20090a00200004018081e1004800110002201006020784078008001c19004018081e10004000a91a018081e100480200004018081e10048008f0000d32008030103c20098
  | 8, 0, 2 => 0x10061e07840121400400008030103e42100480200004018080c0f08024010000200c3c02078244c0080015008030104012250040000860018081e360480200004018081e1004b8c0100090010061e078401200800010060207828123c0040002e04018081e10048020011f0200c040f080240100000068080307840121470001006027403c2009004000a804018081e05080020011e0200c040f05024010000200c3c0f08024002e8
  | 8, 0, 3 => 0x1100803011a01e100040000803014981e1004802000002201006020809400e000d46808030103c200980001006db0f03c200900400008030103c12260008e001250200c040f08024010000200c040f0812c78008001100843018081e1000400008032c8081e101d0020000401c90040f08024010000200c040f0802401238002f03404018081e1004c0024404018081e100480200054020081e10048f0010000229c040f0802478008
  | 8, 0, 4 => 0x802078cc123c00380008030103c20099400200004018086a0f24024010000200c040f080264e0080001086030103c1409004000880401808240f080020000022010040f080f000e002201006890103c2000800010043507840123c004000340401aec040f08026000540200c040f080e8010000d01006020781420008000f88804018081e1000400008030784012140008e000000200c1e102a85000e0002450060f0802428008
  | 8, 0, 5 => 0x4ac08030103c2009004000a804218081e10048020000401808240f05024010000200e54020784012008001c008030103c203a00400000040103c14091e001c000401a24040f05024010000d010061e0103c2009800010060207840120071400034040103c20091e00200004018081e6d24040010000200c043507840740080001006023403c140900400008030103c2009004a6000000200c040a0489400e000d0100602080244a008
  | 8, 0, 6 => 0x8030103c143a00380008030103c3809000ba0005402008240f08024010000d010060207840740080001006020784012cd00400034048a00c040f08026000000200c040f0818400e000200e5c0207840120080000c04680791420090040023c040183c20090a00200004018081e09130f001000968100602078401200800010060207b2420090040023c04018081e091300200004018085e0f08024010000200c040f0802658008
  | 8, 0, 7 => 0x11008030103c20001740000860018481e1004802000c80200c041004894010000200c1f3108024280080000c043507840120d00400008030f0081e7e04802000040103c6610048f0010002201006020792020008004c008030103c20090040025e04018081e1004802000c80200c040f028400100022010c0030103c2000800000080207840963c00380008030784012141e002000e90200c040f08024010000d01006020784012238
  | 8, 0, 8 => 0x68060207840120d00400008030103c200999002000000200c040f0812400e00000100602048984a0070000008030603c2009003800351e0200c040f0802600004018080e0f080240100000010061e07840122e70000008030781420140038000843018081e0913002000c8020081e10048f001000000f808030103c2000700010c0030103c140900400008030103c2009002e60000401808ec0f08024010000001006020784012087
  | 8, 0, 9 => 0x1006020903c12260040019004018081e101d00200000020081e09130f000e000200d1202078244c008004cc08030103c200900400000040184012250a001c00440200c040f08050010000200db20207840120080001006020782812001740000004010bc1e1004801c000401808d00f04898010000d010060207840123c80001086030784012140040018204018081e100480200004018081e1004c1c010000000c040f050241a007
  | 8, 0, 10 => 0x8030103c74260038000935018081e100480200004018081e0a0485001000020081e10048f14c00800010060207840124100400008030103c20096f802000049a00c040f02840010000200c240f08024280080011008036d8081e1000400008030103c20da04802000000203c20090a0f000e000200d120f08024280080001084030103c20090040024004018081e0a0480200004019a01e10048500100000010060207840b6007
  | 8, 0, 11 => 0x680843018081e1004c00234040103c20091e002000000200c040f3684000e000200e700207840120080000008600903c200900380088040980c040f08002000000d01006020781420e0000010060f080e8280070046808030104012250040026e04018081e10048020000401c6c1e1004850010000200c040f080266c00800010060207840740e004000a804018081e1004822000043000c041108024010000200c051c0784012008
  | 8, 0, 12 => 0x46808030103c203a004000340401808240f080260000401a9c040f080240100000068080207840123c7000680803448081e1004c002301a0200c040f08026000040980c040f0502401000021800602078244c0080000008030103c380900380008030f0081e05080020001a0200c046807840130000200c1e1004b8c280080046808030103c900900400008030103c2009004e6000000d0100602080244ae002a010060c0784012008
  | 8, 0, 13 => 0x1228030104012250040000803078401214000ba000000d01006020784074e000000c1e10048501a007000103c0207840123c004000a804098081e1004802000040183c9010048500100000010060207840b000700010060207814200011c00008030103c1226000ba0013b22010060207840010000000c040f048981a0070200c3c023403c20090048000803014e81e1004802000043000c1e1004850010000200c3c02080244a008
  | 8, 0, 14 => 0x127c030103c20090040000803010d4d0100480200004018081e1004cf4010000200c040f048982800800010040f08024780011c00008030f0081e101d002000048a0081e10048f001000000100602078a0200070001006f80103c200900400240040183c20090a002000000200c040f1982400e008f86808030103c20098000680803013a01e1004c00008030104012250008e000049e00c040f0802401000900100602078244c008
  | 8, 0, 15 => 0x6808030103c2009174000001a018081e1004835c000401d04040f08024010000d0100602079202009800010060207814203c0040024a1a0200c040f08026001400200c040f08024010000200db60f080242800800010060207840740011c0027e04018081e1004802000048a00c040f080e8010008f010060207814200080015008030103ce40900400034043000c040f0802600004018081e1c08024010000200c1e100485000e28
  | 8, 1, 0 => 0x15008030103c14090040008804018086a0f080020001a0200c040f08024290000200c040f19840120080001286030103c200900400008430103c20090008e000030f0081e1004834010000204c060f08024280080006a4004018081e1004c0023c040103c20091e00200004018081e1004801d90000200c041004894780080001026030103c122600400284440200c040f08002000040103c20091e002250000001006020784096007
  | 8, 1, 1 => 0xf808030103c0a10004001d21a0200c040f080260000401808d00f0284001000000100602028404a0070001006020e83c20090040000843018081e05080020001a0200db60207840130000200c040f080e87800800010060207840127b004000060207840120d0008e00114018081e10048340100002008240f0802400238001c08804018081e100040000004018081e5f08001c008f020081e10048f0010008f01006020784074008
  | 8, 1, 2 => 0x10060209040122500400008030103d10100480200000020082009128f000e0002108060f080242800800010860207840123c0040000945018081e100480200004018081e102a850010000d01026030103c200980001006020903c0a1000400000040103c0a101e001c000401a24040f02840010000200c054407840120080000c3c021803c200900400000440200c040f05001c00042180c041004894010000d11008030103c20008
  | 8, 1, 3 => 0x51808030103c2009004000000401808203a12801c00042180c040f08024470005e010060207840120080001086030103c203a004000060207840123c0680200004018081e10308004700002008240f080247800800011120207840123c00400008130181c1e1004802000000200c04160784000e000d0100602078281200800010046807840123c00400008030784012142080200004018081e10049a4010000200c040f080254c008
  | 8, 1, 4 => 0x15008030784012140040000813018086a10048020011a0200c043507824010000218006020781420008000100602079b40a10004000a804018081e091300200004018081e101d124010000200e8e0207840120080001086030103c680900400008035d8081e10048020000401808240f080e80100000010040f080e8780070001006890103c203a00400008020784013131e0020000401808d00f080e8010000015008020782812007
  | 8, 1, 5 => 0x10060224040122500400086030103c200906802000c80200c040f0502401000a4010060207840120080000008030103c127700380000440200c040f13001c00040980c040f42824010000001006070784012007000000803200081e1000380008030103c0a10000ba00004018081e1004800df0000000c040f028401a00700010c003010401225004001ec04018081e1004802000003801006020784000e0002078042f0784012008
  | 8, 1, 6 => 0xc041207840120d004002400401808200912802000000103c20091e03400e0001a24040f080241a0080000008030103c20550038000803a48081e0508002000040103c9010048f00100001808d00f080241a0080001006020e84012001740000803010401225000ba0000022010060f0805000e009001006020781420008000100635078401214004000000301040122506801c0004018780464080240100002180040f0802478008
  | 8, 1, 7 => 0x100602080244a1400400008030103c20090052e0001a2a0100602078401300090010040f080247800800000080307828121400380034040183c20090a002000040180a940f0802401000023fc0602078407400800010c0030103c203a0040000803010301e100480200004018081e6d080e8010000200c3c0207840122e80001006020781420140040003404018081e0913002000040103c20091e0005d0000001086020784012237
  | 8, 1, 8 => 0x1026030103c0a10004000001a22010060207841c001a0200c043507840130000200c054e07814200080001006020784012008940024004018081e101d0020000401b6c04100489401000020081e1004850780080001006020784076001740000803a68081e10048020013f0200c1e1004850010000200c040f080e8002e800000060207840740d003800a80401808161004802000040180a980f08024010000200c040f2404074008
  | 8, 1, 9 => 0x10260207840123c0040011e04018081e10048020000401b6c040f080e801000640100602078244c008000003404018081e0a04b8000803015441e1004802000000200c040f080fc00e0022010061e0103c2000800180060207840120d0040000860010481e100480200004a800c040f08024010000200db60207920120080001006020784074140040029e04018081e1004802000046d8081e10048f0010000200c040f080e8b0008
  | 8, 1, 10 => 0x4018081f310802401000018081e1004834002e800010061e0903c200900400190040183c20090a002000000200c040f0803800e000200d121e0784012008000100602a983c203a004002a404018081e10048020011e0200c04680802401000018081e48080241a008
  | 9, 0, 0 => 0x204c060207840120080200db60207840120080200c040f080242800890010060207840120080200c040f08024002e80000c040f080241a0070200c040f2404012008021800602078401200800010060207840740070200c0412078401200800010040f08024780070200d120207840120080200c04680784012008000100602080244a0070210c060207840120080001006020781420007
  | 9, 0, 1 => 0x200c040f08024780088f010060207840120080200c040f080240023802450060207840120080200c3c0207840120080006808030103c200978d0100602078401200800010060f0802428007000100602078244c007640100602078401200800010060207828120070d010060207840120080011008030103c200070200c043507840120082a01006020784012008
  | 10, 0, 0 => 0x1006020784012007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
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
  | 0, 0 => 0xff000003f000000000ff800fe000000000007ff800000783ff803c3f3f3f3ee3f3eff3f3839fbff60000000007fffffffffe0000000ff00000003ffffc00000fffff00007fff8001f8001ff8007fc007fc03fc03fc003ffc003fc001fbf31fffffffff800000000000000000
  | 0, 1 => 0xff00ff000ff0000ff0f07f0fe7f80000001c66640000007336003fffffffff00000000003ffffffe0000000007e0007fe001ff0000000000000000ff0000ff0f07f00000000000000787800000003c7803c33333332e3332e33328399b335fe0000000000000000000000000
  | 0, 2 => 0x3ffffffffffff800000066660001f8001ff80007000668033003fc003fc0003fc001fc331fe0001fff81fff801ffe00ffe00ffff00ff03ffffc00ff0ffffffe0000000001f8000000007fc0000003fc0000003fc0000003c1fc3f801e1e1e1e01e1e7e1e1800f1fe3
  | 0, 3 => 0xffff0003f0003ff0000e000fdfffffffffff8001ff8007fc007fc03fffffc003fc0003fc3c1fc3f801ffffe1e01e1e7e1e1800f1fe3ff0000fffff0003ff000ff800ff8000000001fffffffffffffffffffc000000000000fffffc00003fffe000000071f9f0000001cfde00
  | 0, 4 => 0x3ffffffffff0e000007f87878787f878607879ffc38073fc03fc03ffc03fffc03c3e03c07ffffffffff1f9f0000001cfde00ff0000000000000000000000000007f807f8007f80007f800330663fc0000000e0000000000380000001fffe00001e1e00000000f1e00
  | 0, 5 => 0xff00000003f000000000ff80000007fff8000000000000000000003fc0000000fffff000000399b00001fffffff8e060ffffffe3021ff00ffff00000fffc00fff007ff007f80000001c6665c666507336003fc0000000fffff00000039fbc01e0000000071f9f0000001cfde00
  | 0, 6 => 0xfffff000000fffff80000007878000007879f8000003c7f8c03ffc3ffc03ffcfc3ff3c1ffffe01e1e1e1e01e1e00000000f1e0000fffffffc0f0f3fffff0078fff807878787807879c0604003c7e0bfffffc00003fffffc00001ffffe0000000007e0007fe0000000000
  | 0, 7 => 0xf030303047030403031f181002787e7e7e7dffffffffff873f7fec03ffffffffffff000003ffffc0001fffffff800007ffffe00001fff0ffffcccb8cccb8ccca0e66ccd7fffffffffc6665c66650733666803fffffff1cccdffffffc664ffffe00000007fffffffffe1ccd800
  | 0, 8 => 0xfffff0f0000000000000000000019998000000000000078c0019400000000003fc0003fc00000001e199999997fffffffffe1ccd99affffffffffffffc00000fffff007f80007fffffffe007fffffff803fc000000003fff00000001ffc01e000000007ffff8000001ccd800
  | 0, 9 => 0xfffff0f00f0f3fff0c0078fff807878787806061f86040030678c03fffffffffffffffffffffffffff9999fffffffffffffe1cfff9af0ffffffff8cccbfffff0e66cffffffe67fe5c6665c6665073366680000000001cccd1cccd7c664ccbfffffffff81e1e7e1e1800f1fe3
  | 0, 10 => 0xf0f0000000078f007878787879ffffff8786073f7f8fff3333fffe3fffe33ffc39fff35fe00000007ffffffffffffffe00ff00000003f0f0c0f0f3ff87000787fffffe5c6665c666507336668000c0c0001c00000c003c600009fff9f9f9f71f9f7f9f9c1cfdffb
  | 0, 11 => 0xfcfc000380003fc0000e000fd807fffff81c6601c66600733066803fffffff03fc0003fc3c1fc3f9fffffffff8000000000000001ff0f333333340000000000f199332ffffffe665c6665c66650733666bfffffffffff332fff32bff9b3fe01fffe000700007180001c0019a
  | 0, 12 => 0xffff000380003ff0000e000ff807fff807ff8001ff807ffc007fc03ffffffffc000ffc003fe003fe01fe01fe000000000001e0001fcf0ffffcccb8cccbffcca0e66cff80787878783f9fbf9f9ef8fcff9fff3333332e3332e33328399b335fffffe0007ffffffe001fffffff
  | 0, 13 => 0xfff0fff0000000000000000007fe6667fffc6665c66650733666bfffffffffe3f3eff3f3839fbff7fe01fffff81ffffffffe00ffe03ffff00ff000000000000000000000000078780787800786003c7803fffffffff03ffffffffc01ffffffffffffff81fe0001fe1e0fe1fc
  | 0, 14 => 0xff00000003f0f0c00000ff870007ffffffffff8000000007fc00003fc3c003c0fc3c30003c3fe1c0380000000007ffffffffffe33266500ffffff000ff0000ff0f07f0fe000000000007879f8786003c7803c3fffffffe3f3efffffc39fbffffffffffffffffffffffe1ccd99a
  | 0, 15 => 0xf000033347333473335f199332807878787800001f80000000078fff3333332ffffffffffc399b335ff999999971ffff199941cfff9a00000000000fffc00fff007ff007ffffffffe07ffe007ff803ffffc03fffc000e0000ff000038003f7fe00000007ffe0000001fffe000
  | 1, 0 => 0xfffffffff0003ff000ff800fff87fffe665fe665ffe650733666803c003c0003c3c003c0001e3fc0000000000700000000001c00000ff00000003f00ffff00f0f80f007f80007f8007ffe007f8003ff80000ccccccd1cccd1cccd7c664cca01e1e1e1e01e1e7ffffe00f1fff
  | 1, 1 => 0xffffffffffffffffff00000ff8000000000000000000078cc9997fc0000000ff332000003ff9b001ffffffffffffff8000001ccd800ffffffffff8ffff8cfff0e7ffcd7866666665c7fffc67ff873ffe6803fffffc0fffc0ffffc3fffc3fe01fffe00000000000001e0001fc
  | 1, 2 => 0xff000003f0003ff000ff800fe787ffffe7dc7e7dfe7e7073f7fec03fffffff03c3cfc3c3001e3fc7fe000000001ffe000001e0ffe00f0fffffcfb8cccb8ccca0e66ccd007ffffff9f8001ff8007fc007fc03c3ffc3f03c3cfffc3c01e3fc7fff9f9ffff1fffff9ffe1cffffb
  | 1, 3 => 0xfffff0f38f0f3fcf0c0e78ffd807e7e0001f8001ff800070007efc333ff33fe3332fff33c399b3360000000007fffe000001ffffe00ff0f0f0003f0f0c0f000ff8700e7fffffffffc7ffffffff873ffffc3c0c0c0c100000000003c60400801f9f80007fffffffffe1c001fb
  | 1, 4 => 0xfffffffff0003fffffff800ff807fff800000001ff800000007fc000000000e3f3eff3f3839fbff7e1ffff999719997199941ccd99a00ffff0003ffffffffff0e000cd007ff87ff806661c06640033666bff3333332e3f3ee3332839fbf35fe000001ffe01fffe01e1f01e03
  | 1, 5 => 0xf0ccccffff8cccb8cfff0e66ccd7f807f8001f807fff80007c0780ffc03fc03ffc000ffc0003e0000601fffffff800007fe00000001fff0cccccccb8cccbfffff0e66cff8078787ffe07879f87ff803c7f8ffc0000000fffff000003fe0000001e1e1e1e01ffffe1ffe00fffe3
  | 1, 6 => 0xfff0f0f0f38fcfbf0f0c0e7eff1ff87878787f8000078007fc00073c3ffff332ffffffffffc399b33401fffe000000007e0001e0001ff00000000038ffcb8cffa00000007f87878787f8786000007fc38000000000000ff332fff3280000001fffffffffffffffffffe1cfdffb
  | 1, 7 => 0xff00000f0ff0f0c0f0f3ff8700e7800000001c6664000000733600003ffffffc03c3cfc3c3001e3fc7fe00000007fffffffffffffffff0000000003ffffc00000fffff00787fffffffffffffffff873367fc03fffc000000000000000000001ff99999997fffff199941ccd99a
  | 1, 8 => 0xfff0f0f0f38cccb80c080e66cc17f80000001ffffe007fffffff803ff333333fe333fe3333c399bf3401fe01fe001fff801fffe0ffffcf0cccccccb8cccb8ccca0e66ccd007f807ffe07f80007fff83f87f3fc0003fffffffffffffffffffffffffffffffe0007fe0001c0019a
  | 1, 9 => 0xf0ffffcccb8cccbfccca0e66cfd807ffffffe07f80007f8783f87fc03fffffff0000000000000003fe01ffffffe01fe0001fe1e0fe1fc00ffff00038cccb8ccca0e000cd007ff80001f8001f80007fc007fffc000000003fc0000003c1fc001fffffffffffffffffffe0000000
  | 1, 10 => 0xff000000038fffc000000e7ff007ffffffffe00000000007fc007ffc3fffffffe3332e33328399b33401f9f9e1e7fe1e7ffe181cf1ffb0000000003f0003ff000ff800ffffffffffffc6665fffff873367fc00000000003fc0003fc3c1fc3f9e000000007ffff8000001cfde00
  | 1, 11 => 0xfffc0000000fff00000007fe666666400000000000000000003fffc000fc000ffc0003800335e000000007fffffffffe1cfde0000fffff0f3ff0f3fff0cfff8fff807fff800000001f80000000078ffffffc000fc000ffc003fe003fffffffffff80000000001e0fe1fc
  | 1, 12 => 0x3ffffffffff007ff00007fff8001f8000000007fc007f003ffffc3c03c3cfc3c3001e3fc61e00000000e060800001e302000fffffffffc0fffc00fff007ff007f80007ffe00000000000000000003fc03fc003fc0003fc3c1fc3f81e000000000000000001e332600
  | 1, 13 => 0xf0f0f0f00f0f3f0f0c0078ff180000000003999a0000078cc980000000000000000000000000000001fffffe0000000000000000000f0ffffffff8cccb8ccca0e66cff8000000001ffffffffff8000000003fffc000fffffffffffffffffe0000000007e0007fe001ff001ff
  | 1, 14 => 0xffffff000000000000000000000007ffffffffffffffffffffffffc03fffffff03c3cfc3c3001e3fffff99999f9f19f9f199f61ccf99a0000000003ffffffffff0f80f01ffffff8001c6665c60000733666bfc0000000ffc3c000003ffe3c01ff9999999719997199941ccd99a
  | 1, 15 => 0xfffffffffffffff8cccafffffcd0000000001ffffffffff8733666803c3c0000fc000ffc003fe003c601fffe0007e0007fe001ff00000ff000000000fffc00fff007ff00000000000007879f8786003c7f8c03ffffc3ce3030e3302039833340000000007ffe0000001fffe000
  | 2, 0 => 0xff000f000ff000c0f0030f800007fffffffffc0001fe000070007ec00000000000000fffffc00003ffe199999997f99ffff99e1fcdf9b00cccc0003800038c0000e000cd7fe667e667fe667c7e6587f3666bfffc03fc0e3332003300399b33001fffffff81ffffffffe00fffff
  | 2, 1 => 0xffccccffff8cccb8ccca0e7ffcd0000000000380003980078c00194000000000fffffffffffffffc01fe0001fff8ffff8e7fffe3ffe6500cccc0003f0003ff000ff800cd787ffe7ffdc6665c66650733666bffc3c3c3c0000000000000000000000000000e060806063e302004
  | 2, 2 => 0xfffffff3ffff3ffffcfffffffff800000000787800000003c7800003c3c3c30000003c3cc0000039ffe1e1e1e7fffffe1e19fffffe3fffffffffc00003fffff00000ff807ffffffe000000000000000003fff3f3f3ee3332e33328399b335e19f9f9f9f199971f9f61ccd99e
  | 2, 3 => 0xff00ff03fffffffffffffffff807f807f81fffffffffff83f87f3fc000003f0003f00003c0003c0001fffffff81fe07fffffe0fe1ffffff00fffc0fffc00ffff07fffe0078787879ffffffffff803c7f8fffffffc3cffffffffc33ffffffe01e1e1e1e7fffffffffffffffff
  | 2, 4 => 0x3f00ffff00f0f80f01807fff8001f8001ff80000000000000000000fffffffffffffffffe01e1e1e1e7fe1e7e1e19fff1fe30000000000000000000000000007f80000001ffffffffff80000003ffc3c3c3c03c3cfc3c3001e3fc601fffe0007ffffffffffff001ff
  | 2, 5 => 0xffffffffffffffffffffff800ff807f807f81fff80007f87fff87f003ffffc3cfffffffffffffe3ffe00000000000000000001fffffff00ffffff03ffffffffffffff0ff8000000001ffffe000007fc00003ffc3c3c3c0000000000000000000001fe01f800007fe01e0000003
  | 2, 6 => 0xffff0003ffffffffff00000007f80000786007860007980038003ffffc3ffcffffffc3ff3ffffffffff9f9f9f7ffffff9f9dffffffbfff0f0f0f3ffffffffffffffff18000000001f878607879ffc38073ffc3c3fff03ffffc3ffc01fffc7ffffffffffffffffffffe0fe1fc
  | 2, 7 => 0xff0000ffffffffffffff007ff007fffff8001ffffe000007ffff803fc0003fff0000000000001ffc01fffffffffffffffe1e19fffffe3ffcccccccbfffffffffffffffcd7ffffffffe07ff9f87fe783ffffffffffc000000000000000000001fe00000007ffff8000000000000
  | 2, 8 => 0xfffffffffffff03ffff0ffff0fffffffffffffffffffffffffff803ffffffffffffff003fc3ffffff801fffe0007e000000001ff00000ffffffff03fffffffff0ffffffff87fffe665fffffffffffff367fffffffffffffc3cfffc33ffe3ffffffffe0007fffffffffffffffff
  | 2, 9 => 0xffff00ff03ffffffffffffffffe787ffe7ffdc7ffdfe7ff7f3ffffc000000000ffc3c000003ffe3c01fffe01fe001fe0001fe1e0fe1fcffff00ff0000000000000000000007ff8000000001f8000780007ffc3fffff3efff3effff3bfffbffe01ffe1ffe7ffffffffffe0fffff
  | 2, 10 => 0xffffffffff8ffcb8cffafe7fcff7fffffffffffffffffff803c7f8c03c3c0000fc000fc0003fe003c7ffffffffffffffffe001fffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x44ff550003f5551b5550ffaa5ff99aaa82aa8dfff8900007b7ffaafc7f3f3f3ee7f3eff3f38fbfbff7115555555ffffffffffe8000154ff55555553ffffd20000fffff55a27fff8001faaa9ffaa87fd52ffccffd43fd46fffc6d7fc3dbffffffffffffffc9555c9555f12ab400
  | 0, 1 => 0x22ff00ff012ff0095ff0f47f0fe7faaaaaaa9e7776800004fbbf229dd555555400000000002ffffd5689fffe0007eaaa7feaa1ff54bff22ff00ff012ff0095ff0f47f0fe08a82828284f87890000117c7a8fc33333332e3332e33328799b335fffffffffc9555c9555f12ab400
  | 0, 2 => 0xccffffaaafffffffffffffaa5ffa077770001faaa9ffaa82f1127788bb803fc04bfc0257fc151dc3b9760001fff8155580155e00ab400ffff55ff53ffffdb5ff0fffffffa22aaa8001faaa8900007fd52aac8bfc015404bfc0255543d1fc3f823e1e1e1e13e1e7e1e1845f1fe3
  | 0, 3 => 0x44ffff0003f5553ff550ffaa5fffffffffffffffffffffffffffffd9bfffffc0dbfc0b7ffc3f5fc3f8abffffe1e5be1e7f5e1957f1fe3bb0000fffdbfffdb5fff76fffff8000000000daaa8daaa83b552ffffd555555492aab2555422556aa9feaaaaaaa7bfdfa400017fffeab
  | 0, 4 => 0xccffffaaafffffffffffdf224ef7707878787b078607879ee8380737403fc03fb403fda803c2e03c07ffffffffffbfdfed555f7fffeabff555555524aaac000008955a00117f807f8097f804aff86a3b8773fd5555554f7fbf480002ffffd56abfffea0a5be1e6d400157f1ea3
  | 0, 5 => 0xff55555553ffffd20000fffff55a27fff8001200012500044800003fd5555554fffff4800037ddf914015555555840205bfffe800015444ffff0002400024a00089000007fffffffffe7777e7777cfbbf66bfd5555554fffff480003ffffd57e2a8a8a8a73f9f2400007dfdeab
  | 0, 6 => 0x445555aaaff555120aafffaa55588f87828284f879f8280117c7f8ccfffc3ffc6fffcfd7ff3dbffffe23e1e1e1e13e1e6c141845f1ea311fafafafc9f0f3fffff22f8ffb88f87878784f879f0706117c7e8eeeaaa955402aabb7d5400156aa9115555555ffffffffffe8000154
  | 0, 7 => 0xe030303046030403031c1010027cff7f7f7fffffffffffbf7f7ffc02aaaaaab6d554daaabddaa9556015555555800005bfffe0000154f4ffffcccbccccbcecca9f66ccd7fffffffffe7777e7777cfbbf66802aaaaaab0c444bffffd82206ebffffffffffffffffffffbeefdde
  | 0, 8 => 0x55fffff0f24a0a24aa0c8950a000208888000000000000050c4088622aaaaaabdbfebb7fffd00002a9f1dddddddffffffffffebccd9defffffffffffffff6aaaffffff55ffaaaaffffffffe90557fffffaaeec000155402aab0000000156801f088888887ffffa40000bccd88a
  | 0, 9 => 0x11fafaf0f09f0f3fff5c22f8ffb88f87878784f879f8786117c7f8c0000000006d5546d5541daa97fff7ddddfffffffffffffebcefddef0eeeeeeef8cccbdffff1e66cef7fffeeffede7777c67754fbbf6680000000000c4440c444182204cbfffffffffdbf5fff5f5f57fbfe3
  | 0, 10 => 0x5555555052df0f120000abf8f51fcfa7a7a79ffffff87863f7f7fafef3333fffe3bbbe33bbc79dfb35fffffffffffffffffffffffffffee0f0f0f0f60f0c0f0f3dd0700e7b7fffffe5e7765e77754fbbe668100c0c0001804000c0430400009fffbfbfbf7bfdfff9f9d7fffffb
  | 0, 11 => 0x40fcfc000395453fc5403eaa5fdb37fffff81e7721e77704fbba6688bfeabfeb4bfc0b7ffffd1fc3f9fffffffffc9555c9555f12ab40007111111100000000000a199310ffffffeeede7777e76654fbbf66bffffffffffffffffffffffffffe89fffe0007888879c8813e4499a
  | 0, 12 => 0x40eeee000384443df5501e224ef227fff8057faaa9ffaafffd52ffd13fffeaabfd554fffffffea97fe45fe01fe025fe012bfe1e8fe1fcf0eeeecccb8cccbdfdda1e66cef08f87878785f8f9f8f8e317c7f9fff7777776f3bbbe3332a7ddfb35fffffeaaa7ffffffeaa1fffffff
  | 0, 13 => 0x33fff0fff00aaa240aac8055a007de6667fffc7777c67778f3bf66bffffffffff7fbfffbfbeffffff7760155fff81555c9555e00ab400fffffffffe4aaae4aaaf8955a0008a82878784f87890506117c7a8eeeaaabfff02aabb7fffc0156aa9fffffffffedff5dbfffffaff5fc
  | 0, 14 => 0xee0505050360f0c00000dd070047ffffffffffffffb5557fffffaafb83c143c0d83c30143c3741c039115555555ffffffffffec110375eeffffffaf6ffaedfffffd7f0fe08f87878784f879f8786117c7f8fc7fbfbfbfe7f3efffffcfbfbfffffffffffffffffffffffbeefdde
  | 0, 15 => 0xb000033343333431335609933288f87878784f879f8786117c7f8fffffffffffffffffffff7ddfbbdf79999bbb71dddf199943cefd9a0000000000000000000000000005d80007ffe0555600557802ad00113fffc000f5514ff9502fea97f7feaaaaaaa7ffffa40001ffffeab
  | 1, 0 => 0x44ffff0003f5553ff550ffaa5fffa7fffe665feeedffeed6fb3677847c143c1427c3c6c3c008be3fc688aaaa000788882000013e4488add00ff00fed00ff6a00f0b80f01dd80007fa80555600550002ad0000088888890c4441cccd582204ca23e1e1e1e13e1e7ebeb845f1ff7
  | 1, 1 => 0x88aaaaaaafffffffffff40000aa0000000000000000000010440887fd5555554fffff480003ffffd57ffffffffffffffed555fbeefc8affffffffffceeefceeef9f77ecd7866666665c6665c66650f3366699bfffffc0fffd4ffffc3fffd7fe89fffe0006caa05beaa1fa541fc
  | 1, 2 => 0x44ffff0003f5553ff550ffaa5fffafffffe7defe7dff7e75fff7fec47ebebebf27c3cfebebc8be3fc7feaaaaaaa7ffffa40001ffffeabf5fffffcfbcecebceece9f76ecd3bfffffff9ffff9ffffe7ffffffc47c3ebc3f27c3cfebc3c8be3fc7f7f9f9ffff3fdfff9fde7dffffb
  | 1, 3 => 0x55fffff0f3df4f3fef4cbffaffda07f7f0001faaa9ffaa83f552fffc333bb33be3332f3b33c799b334eeaaaaaaa7fffe240001ffffeabee0f0f050360f0c0f050dd0700e7df7777fffc7777effff8f3bf77818040404000000000002040400191fdfd555ffffffffffefd54bff
  | 1, 4 => 0x44ffffaaaff5553fffffffaa5ff8055550000000016faa800000550000000000655146d1500daa97f7f9ffffdddf9dddf9dddf3ecd99accffffaaafffffffffffdf224ef19fff87ff8c7771e27764b3bf66bff7777776f7fbfeb332afffff7732000001f9201fa4001e0501e03
  | 1, 5 => 0xf0cccceeef8cccb8ceef1e66ccd6e807f80296807fb500005c0780f7403fc03fb403fda803c2e03c06015555555800005bfffe0000154f0cccccccb8cccb9ddda1e66cef08f8787d7e4f879f87d7917c7f8ffd5555554fffff480003ffffd5623e1e1e1e13e1e7e1e1845f1fe3
  | 1, 6 => 0xfff5f5f5f3dfefff0f0cbfffff5f707878787b078607879ee838073f3ffffbbbfffffffffff7d9b3bc89fffe0007eaaa7feaa1ff54bff88aaaaaaafeffefdffff40000aa7707878787b078605051ee83802222aaaaaabffffffffffd00002a9fffffffffffffffffffffffffff
  | 1, 7 => 0xaa00000f0d20f0c050f3540700e7a2aaaa221e6664800004fb36229dfffffffcb7ebcfebeb2aff7fc7feaaaaaaa7ffffb6aaa1fffffff0000000001b55512000076aa555fc77777777ffffffffffaf33677b33fffeaab92aab92aabe2400001ffbbbbbbb7fffff59995beefd9a
  | 1, 8 => 0xfff5f5f5f3ceeefc0e0c9f77ec57faaaaaaa9ffffe900007ffffaafe7333333fe333be3333c799bb3445fe01fe025fe012bfe1e8fe1fcf4ddddcccbccccb8ccca9f66ccd117f807fd697f804affffa3f87f2ec0003fff6ffff6d7ffddbfffffffffffffffffffffffffbeefdde
  | 1, 9 => 0xf4ffffcccbddcdbfedcabfeedfd917f807f8097f804aff87a3f87f0000000000000000000000000000efffffffe6dff45bfff9faff5fcccffffaaafceeefceeef9f224cd227ffa8001faaa9faaa87fd52ffffd5555554dbfeb000003f5fe951ffffffffffffffffffff92ab554
  | 1, 10 => 0xfb444455538eeed000001e77e453baaaaaaa800000000005ffffaafc3bbbbbbbe3332f3bbbc799b334a3fdfde1e7febe7ffeb8fdf5fff4455550003f5551b5550ffaa5ffffffffffffe7777effffcfbbf7788954015404bfc0255543d1fc3f9f2a8a8a8a7ffffa40000fdfdeab
  | 1, 11 => 0xaaac0000000aaf00000007fffffffff2555725557c4aad00113fffc000fd554ffd5437c893bdf3fdfdfdfffffffffffefdfdfff55fffff0f3ff5f3fff5cfffafffa27fff80016a829fd28055d42f8ffffffd554fffffffd543ffffffeeeaaaaaaa000000000017aff4a8
  | 1, 12 => 0x88aaaaaaafffffffffff40000aa227fff8001faaa9ffaa87fd52fff77ffffebfb7ebffebebeafe3fc61c02020200c0608000018202000fffffffffe4aaae4aaaf8955a005d80007ffe0555600557802ad0019bfd57fc0dbfc0257fc3f5fc3f80e2222222000000000014332621
  | 1, 13 => 0x55f5f5f0f2df0f3f0f0cabf8ff1800000000018888100003044088445414141427c3c4800008be3d46cdfffffe04954049554112aa000f0cccccccb8cccb8ccca1e66ccd667fffd557ffffffffffe480055113fffc000fd554ffd543fea97fe00000000036aaa36aaa0ed54bff
  | 1, 14 => 0xfffffffffe4aaae4aaaf8955a000055555556daaa9fffffbb552ffc47c3c3c3c27c3cfc3c308be3fc7f599999f9f19d9f199d63ccf99a88aaaaaaafffffffffff42805abffffffaaa9e7777e72204fbbf66bfd5555554fffff480003ffffd57ffffffffff9dddf9dddf3eefd9a
  | 1, 15 => 0xfffffffffffffffeeeeffffffdd8000000000daaa8daaa82b11277913fffc000fd554ffd543fea97fe89fffe0007eaaa7feaa1ff54bffbb0000fffc0aaac00aaf0055a0008a82828284f878d8280117c7f8d57ffffc3cf3938f3b9327dcbb34ccaaaaaa07ffea240001fffeaab
  | 2, 0 => 0xcc000f000e4000c0a00309000007fffffffffeff7fff7f7dfffffec0000000000000025554000002a9e199999997399b7599943dcdb9b44dddd0003c44438c4409f224cd7e6667e667e6667c76658fb3666bfffd57fd4f3bbb613b827ddfb34015555555800005bfffe0000154
  | 2, 1 => 0xf3ccccdddb8cccb8ccca1e77ecd00000000001888818888304409940000000006d5546d5541daa97ff760001fff8777786377ec1bb66544ffff0003f5553ff550ffaa5fff9fffe7ffdc7775e67774f3bf66bfffffffff92aab92aabe2556800000000000040200020208000004
  | 2, 2 => 0x77fffffff3ffff3ffffcfffffffffaaaaaaa96fd7e9000055fefa8c0028282830000003c3cc0000029ffebebebe7fffffe1e19fffffebfffffffffe4aaaedffff8955aaa0055555556000012555780000003fff7f7f7ef3bbbf33b3a7ddfb35e19d9d9d9f199971f9f63ccd99e
  | 2, 3 => 0x22ff00ff01bff51b5ff0f6ff5ffd57fd57fd7fffffffffffa3f87f264000003f0002b00003c000280045ff55ff5a5fe05bffffe8fe1fcbbff00fffd2ffac95ffff47fafe4cfd7d7d7fffffffffffb17c7fdfffffffd7cffffffffd73ffffffe23e1e1e1e37ebe7ebeb8edf5fff
  | 2, 4 => 0x90051200000280501a27fff8001faaa9ffaa86480055222aaaaaabffffffffffddaa97feabebebe1e7febe7e1e19fff5feb4455550002400000000089000007fffffffffffffffffffe4aad553ffd7d7d7cb7ebffc3c32aff7fc799ffff555fffffffffffff54bff
  | 2, 5 => 0xfffffffffffffffffffffffffffb37faaff81fffa8daff87fffafff77ffffebffffffffffffffebffe000000000000000000006d54aabeeffffffafffffffffffffff5ffe62aaa8001ffffe900007fd52aafffd7d7d7c92aab90283225568000001540158000049401e0000000
  | 2, 6 => 0xccffffaaafffffffffffc9000aa5500000786005060005180028003ffffd7ffcffffffd7ff3ffffffffffbfbfbf7ffffff9f9dffffffbfffffffffffffffffffffffffff800000000090280028282a010072efc3c3fff27ebffc3ebc8bf7fc7fffffffffffffffffffffaff5fc
  | 2, 7 => 0xbbaaaaffffffffffffff4055aaa7fffffaaa9fffffb50007ffffaaccc0001554000000000000156801ffffffffffffffff5f5ffffffebffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd55492aab9280022556801feaaaaaaa7ffffa4000192ab400
  | 2, 8 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe89fffe0007eaaa6d4001ff54aabffffffff53fffffffff0ffffffffe7ffff777fffffffffffff76fffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 2, 9 => 0xffffffffffffffffffffffffffff9fffe7ffddfffdfefff7f7ffffd555555414ffd7c480003ffebd57fffeabfea6dff592bfe1faff5fcffff55ff524aaac00aa08955a00007ff80000daaa9faaa87b552fffd7fffff3efff7effff7bfffbfff77fff5ffffffffffffffedfffff
  | 2, 10 => 0xffffffffffeffefdffffff7feff7ffffffffffffffffffff5feffdd13d7d4000fd554fc1403fea97d7fffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 340 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 340 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 340 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 340 then wireAt i else 0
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
  | 6 => 44
  | 7 => 776
  | 8 => 632
  | 9 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf7e3dfbaf01c8a0ad35c4658cb69e714ca3ad4e9c78c077cc64c0d74ba460593b68b9f05ac820dfbac7269dea671240da5bb9159a5a6a9c69b94b19c97ec637e92df2afe87b359da7aa648cc79947c3c792f912b781a2c8a690205e364bdb8e056c5024755f226254f0994e3491f834c47dd3d7940ff672d3d2ad4bf36e7975c2b9147032a816c99265faba32432568e23f4fccb1eff88ae12aa8ebb0e6cbb740c99eac708a0613101b1e65200f3665b
  | 7, 0 => 0x166030cc165ad6cc15f5d88b150872d6146ac20b1455064213e77ce4124bb9ea12373fbc12344f22122b43041217d218120d0f3e1101aadf10d0e74110a1038e1090d493107118590f715d0c0e657e930e02eb100cbe7aec0c51f0e90c33e2950ac65b250ac3c2f00ac27edd0a7485a10a606dbb0a448bfe0a27a3d709cbe13e0975d7d20915a7cb08ff05a50854b3340845c53907afb533073101d6072b8fbc0703f3cf06b831c806702c4b04c274a204bc7839049c212e0488472a03b4ae7b038237f1034829b8031333420301737f02af43b60285c8da0230888001dd0ad401c8edaf0184448501701e9d0133703400e3454100ddacaa00a77701005c8f53
  | 7, 1 => 0x2b5f5dba2b03ffa72a97ccdf2a758cb029ffda8d29ea602029e3487529018c1128fb3b4428c747de28a985ec2891e9e228727a4427658a05268b5817265d76572604191425c134f625771f2b2559c8a3252081eb251c576523f41423234d7525231151c222ee679722776461222105b121f97daf21af3d442174f911216f51192141864720e5525020b904b820924aed205b4efb2014f6c6200418631f83d1e61f58caf81f0d534a1ef403fe1e42d59d1e15127d1e01f7391dc012fd1d74b63d1cbc460c1caf01861c98c68b1c3f3a7e1c1b4f211bf5e1041b8667f21b6db82a1b61e0a31b4ae3291b37b0251931313f1874ded017e62cd3178e88c9169b1275
  | 7, 2 => 0x40b0f8cf405f465d405a00c33f341a963f0ca2f23ed3e4373ec585cf3e60d2653e5784fc3e5214dd3d53b7463d4c1ae43cca3eb23cb77e923c1464d73c01a6cb3bcbb1963b8dcaae3a98b8af3a13611739e0f847396d524c395d73d237ed4d173734ec3337246ae436e9b4de367e9fd23636a40f35d2ac5935c8ed593582d56735179ab5347ab70e3416267d33b233f733a2557d3347b6d53312508031fa49f931d426d331b1172130e893b330be633530166e86300dcf042f547a8d2f45eb3b2f30353c2eecde952e30869a2e2d98992e08965c2df55b692dc2b55f2d84f1f12d3c4e342cf997152c46766c2c0bc31d2bdfc8002bbb73a52ba205482b986fc9
  | 7, 3 => 0x56832d6156650c99562a450e55eca32755e5f96d55d71e3d55d15a3455cf12405540c7ae54ff0d665497707f547a41505402e19b53d021ab528fa1ef522f72ed512a4ed8505c8c795030d8994fd0fd9e4f85a9594f30de944f07017e4e50438c4e0d03524e0b11554deb255e4daf51624d5727714cdeec904cafc42b4c350c634bcddd2b4af7ca634af6c6034add0e754abd17144a80849f4a50ca294a1cc89e49dd75b7494dc8ea48e36a4a480d3d3747ea749447cdac8a479b1e8f467018b645d30e8d45cebaee4598f8e7453a4809449cab7f44902830446036eb44201b5f4417dafc43c02be142bf322f429fb53d428814b9425cbab8412b806d4128b858
  | 7, 4 => 0x6ea37a076e0f47026d33b51a6d25bd346cf2899a6c1d2efc6be78ade6b2975c86a40c5b768a8135368825ff867f50e0767bc2ba9679e92206770f194675cdf69672b654a66c92d04667c5d7c661cab1864e4a61b647651c363e0daa363d7187c6347fe92630f5832630d969562d1bbfe62ccf2c4614d2556610e0eaf603d677f6035d27e5f57bf115f02e4255ef28c9d5ea905645e7a48b85e0501665dfd2e695dbf7c615d448e255cc5affb5c69f2f15c5e381e5bfa40e15be9bf4c5bc1c96e5b255c2c5b143a945ae63bb05a82492a5a7d058d5a3f1ea55a30249f5a25d205598fc8a55913de8958ff789358ff5b21581ea643571f670657070c4f56a319c9
  | 7, 5 => 0x834dc40283395ea48327345181fd568a81e2ca1681d3c32f81ae02be8159c9f080b06233801ee4e37fbbfeb07f16c98d7eeebb767ebd748f7e836c017e36f1407e1641fe7e0913087d6c15fc7d58310d7d13eaf27c09507f7c049b887b4e4f277b4e07a07b3c6fc47b0f8c157a9af9cf79b5c3e17923b56e792340e3789757187884c5e0785591a8775bb92977311d34768628ac76497d33763e52c0761b00327603029975d75e6f75d3785875a999bc759330d2758df98c74dd18857497e3b573f9fb9573f21ba5731dec597318b35072e83991727c228271f0a601717cb6c07168e67070fde92470eaf74670abd6ca708d871c708b22fa7047e4446ec893af
  | 7, 6 => 0x979656a296e4dc7b96c5f82595981966958aec5894b4569094b0cd9494453c0993dbdd1892ae44c0923e8a8f91c827d091945fd99113a2ba9110daea90c20f4b90a7af9c8fe4f7088faa386b8f9cdb348f3c76f18f1371988f0e14ce8ef38f198eec82708ed7b53c8eb62a0d8e4095808deb1aab8da333cb8d4c72af8d31ab898cadea3e8ac96ee18ab5742a8aa2b39f8a891d648a6c67b38a4cadd08a36db3189a81592896d434e896c9c9e88b31da2880948ff879cb8be878ee1848715f0ed86fba0df86a4b7d6867a8758860a47fc8543150a84e61be584931988848f9194847892e4846c584a846045eb83f258eb83bdb7d783b3d1098395fa12837e504a
  | 7, 7 => 0xaa66fef0aa4fffd9aa0ad723aa06d6bfa9f54c86a9de97f6a93de178a8b2df49a833fadca70ff54ba6eefa16a6d67604a640357ba62644baa6122c92a4dddfcfa4d3afe8a3b43106a3a292e9a378b4b9a3120dc9a30fcab5a2d4b0bba2b7fc6fa294f7bea1d88848a1bba7cca1805d3ea010f3e09ff826e09ff356169fdc26a59faf0e8a9f69d2499f25729f9ef5ef599ef5815a9ee8402f9dede79d9dbd96649db3b2ca9d693aad9d577f529d1992669d11ba299cdb8c079cbc98229c5450049c1426b59bab27c59b6496b69ab5ef7f9a9081629a757b5a9a552cae9a3a2cdd99ffa31e99eba472996a544a993a6305991a769d983f724e97bb0c7997acbdb1
  | 7, 8 => 0xc1609695c11c134cc0f75b16c06a2a43c057779fc03691f8bfcc71d9bf9eb5febf4c849dbf16cc31bdd6c696bda6d551bd816734bd67066dbd5007a4bd0e7074bcb49530bc9c0c5fbbd7c7acbad5d148ba6651f4ba286b0cba0d184db9b17a84b9a197a3b89a4bd5b846c6edb7f81430b7d86cd2b7c2403cb7a5b791b7a1f54db777c4cfb7599c14b72f2cf1b5cf45d4b5baa69bb5b8f130b57b861fb5179399b4638db7b398956eb397465bb30ac071b2df2d80b2d23b4ab2ab3aa7b21132e4b14e9730b091e1daaf7d8e39af5fa4cfadf88a58adc0bf04ad6f768bad3c9579acc838f7acc4bd5caca355a0ac82173dac124d99aba21d90aae116caaac844c7
  | 7, 9 => 0xd72631afd7244ef1d6cb5601d6724d8dd633f60ad56132d8d4f9c91cd4e71ac7d4c3fe82d46bfa92d42cda16d3cffe8dd3c8e790d3c5372bd3984e2ad2d081b0d28a48fcd1bdbd06d1b12bfdd17678aed14c61b5d0cf9e62d0808f85d0343197d02833bacfb91ec9cf8fac33cf8088dccf7262f4ce26e2a9ce143b7dcdf784aecdd59e19cdd1fc9ccd679067cd3d5fe9cb7e32e3cb761153cb37e1d1c9b7449fc7acca24c77d6521c73b98b8c6ebced0c6b2796bc6adc326c6ac3bd8c5f7f547c5d0bc2ec5c6048cc5baed76c55a2346c5321e52c4cb2b35c49e94e4c39c7124c2cd0c77c29ff45cc22a08b0c1ef4465c1e6d52bc1ae50e5c19019f2c18604b2
  | 7, 10 => 0xe7c77049e7bf7392e776ca17e776c717e73c13c8e7132e1ee6af0601e65905a8e5eb0704e563cd62e519b546e4f89b14e4b3fc33e485ba91e45e84abe41beb4ae3e840e8e3d9d697e3c85480e37f4679e2443485e2269ec9e1ab3b5ce13c4d92e1366727e0f8803fe01c9ac7dfcc4edcdf0df2f6df0dc7feded807ddde635fcdde1a2cf5ddf25f6fdda7b50cdd5737c6dd1950dedd191330dc9f5b07dc8abbcedc7605b3dc71d6f2dc3ecb7bdc3d9fa5dc185a64dbf01d07dbef145fdbdf2e83db8b9fa6db33a2eadb126aabdae8fa02dac952a4da17b84ad9c529f5d9a027ced98405e5d969bdaed9521e35d8c02ba6d8ab8c6dd75763ccd7547389d74b9fcc
  | 7, 11 => 0xfd3ce2a9fd3b8b21fcef2995fc792c06fc5978d2fbc92630fb3c0fc5fb3647f0fb1b8d44fb15e084faab7d3ffaa106b5faa06856fa88a085fa0eb0fff9bc3bd3f9b12052f906bdb1f8b10098f86e9ce7f84907b6f805275ff7aedcd5f787faf1f75ce064f6fc0241f6be1b59f6819ca5f5e3b212f54c801ef49da2f7f494a606f48dc47df473714bf3412ecff264f621f25056e8f1e4bf45f0f93e04f0efa983f0e53804f0b3f493eeda8678ee587d50ee573222ee23b6ebeda63b9ded828e9eed687d01eca9b022ebbf6fd7eba62559eb5b6847eaf3ab7deab87239ea4dbb54ea2c7e8ae9a35f3de95de944e91f6823e86a68e3e84f7ceae835be74e7e1bd1e
  | 7, 12 => 0xfff9a920fee102d9feda9194fed01455fdf39789fde618fefd9364acfd8d0b63
  | 8, 0 => 0x188644d0182316f117beeb921795e897168f19c115ecdf7b1526407d14e4c638144d75e413d5d67113741cbf13172ba712afea60127e084311f56dd811aa665d10fb98ac1088948f0fd78a7a0f3fa5900f3ad1d20f0eb80d0e0815b50dc84fe20d1f0d050ca67d530c96cc030c8c6ab90c773f860c6a0e1c0c0d30c80bfe0a830b0609310a944c7d0a7b81a90a6e173a0958a75709362f25091c8009090539cd0833f08107db97c807d6e69c078e7200074f5184072b442106eb5efe069910f8068a022605dedabf053879fc05133d1404d926380449746d0437229603c5ab72039fa6b5030b9f2e029f3d0301dbcf08011ae94c00e34df100ddf2a300274461
  | 8, 1 => 0x33fa8a6f337f06c132624d2e321af5983209bee4315b8c3830f8a7682efd20052ee480802e5e87332e5ad0f42e1d54c32dc2dfc42d85324f2d194d4a2c6412602c54b4db2c15bd4a2b7606152b57d14a2b1fd4852adb030f2a7f57d22a709c152a4383fa29c146902993b03c298a64c92946da27292cd5a028c111d327dc96a027b71d7427700177265163082629e4ba2603f20d25cf8ed2254a64ef252c39f924ebbc0224adcced2406283b23d66c012337f35b22a83ace224ab559216a7a5e21462e5920e98c79209f677720413c611f598dcd1e4a28f41dedaf2f1c4f9d401c4397801c21cf931bfa5e071b7a5e6c1b23c1681afe2ed51a80a4a918d249fc
  | 8, 2 => 0x4c5c6bea4c3413564c197ce34beff0934b8bd0864b7de2204982a83a48c49ed04824f9f147aa8650479eb2bf4732c7a14719203d46a00c7e460f7327455186bb451304ac44cc331244bce07c4424224d43007ac4429c681a41dca50e41a5e6104127055140fbaa5140ae51dd404f1c0b404bf199403c12c63f565a033ef803273e95daab3dc259163d79f0be3d5b38783d4653de3d421e443cecc7523ceb48163cd658e83c82caf53c72e43a3c5548163c47a3c83bef7fd43b833cf43b772aa23ac240543a5d6d8d39b58883394fb8b437db8c59378e462f37839df3375cae6736703f8936650291360b263135758c3a353ad8eb351f28e734f24128340a2dc3
  | 8, 3 => 0x65cf86ba65ac0cb8658d4dec650d018564551b28640b0b2163e72fb763e0daa3632cf89862e4a824629d57ab61ba2ea6619d587e616e6cfb61437d3a611f4c9560e283725f0070025ec4e5225e6fdd7c5d2be6265d2251fb5cd9d4965ccd19515bc117205b75e7395b642e405abc8ed0595bcad858d9d4175843cc1457897d1857071c3856f6dacc56d70d6f56cab362566fec9355b0691a55802c59551bf51d54faa4b654b439e8547a381d53af9a6d53580fea5288adbf528823fa527b42665259d3f65169f3c25148bef55146eedb4fb656414f67b15a4f47666b4f402cf04f3dc68f4f23b3f54ee79c974d654bd94d4d1ae64d1f0d0a4ceeee9e4c976bcf
  | 8, 4 => 0x7bf5a68f7b34b1e67b0410d47a7d51517a73dcc57a72d5957a4f051779eed83c79eac4a479925e63796de2c778bbf1df789c2ad67761408c7703944876f5200b769239d8768084537610422375a338447583527675799391744b2fc67433b9e77432ac4a742490e173f2d57473c806ee731551ac723112c2722f1a6071df654071246430709f29e06ffb47d66ff842d26fefbffa6fe334a96fdfd4706efb5b9c6e9f6f316def1a866dc9ac696d7021b16c3fb0cc6c2af9786be59fe46bd100ab6b6945db6a9ca6ba69f7689d6990f250698745fb696c7d4d689a8b93686b79bd6845dcd767c38335679d2e7c670c27f966a83bea668492776673a3f36633c4bb
  | 8, 5 => 0x9579d74f9575775e9430861d93ed392e92e0a5cc92b76c1d92586433924c0e44916cbbed90bdf752904481bd8dbb17a38d9f7cfb8d8d8c8c8d7050208d6196138ca08ee28c564a1f8c2c63ac8bd5dd3d8b411db18b313f378af104c38addefd28abc432d896c6154891d8b7389162207890870db88f3d1a288d9bf0887d44ae6879cb8be878f7c00878bfb7785a5fba68533b15685096e75847d64f5845f52cd84515c62834f78638335bccb8245fc6c8160916380f8674380bf2f2980a4cea9808328c3805cdfa18059a252800163fe7fd0a08c7f4e6f717f3218677eb1fcf27e66cd0b7e1a41d17ddf8e827d7af2fe7cd1c3137cc8d37b7c5b23ec7c35fc25
  | 8, 6 => 0xaf18598aae97cbcaae320383adb40031ada8e087acade3f4ac905a35ac88f15aac6a2aeaac0707d9ac03c689ab8343f3aa8f5ebaa9dcb0daa8b166afa87d0737a85be6eea854886da8249728a81a4110a7b45779a7a52599a787170ba7451c10a7325707a7149313a6132c8fa5e1048ba51d260fa5131d6fa1f93924a1798e48a0580e3a9fe86e8d9fb759849f7083209f665d639e87d3649e80c2f39e6b37349d99e6009d7dd3be9d74f3089c5f7a039c2db8489af4a6149abe4f199a74c3bf9a6fb1559a6434249a24df7599eba47299e605dd99d191d8999d40fd9953801d98a02c33980b978697a08bf0976cea5a971576b3969dce7696598bf095a5e402
  | 8, 7 => 0xc92832a7c88e04d1c8056c20c7d6cdfec7b2b977c78ef939c74fc98cc6ac745fc6961c3bc5abd254c550af1cc520b378c4fea445c4724e40c401c7bcc3c94e1ec397ce49c35c2706c31a71ffc25eee5fc24a4dcbc1c961a3c1a17268c007f3c7bf932072bee9bc69beaa9bedbea0b357be9151c1be46a967be3cff8dbd29a123bcb08eaabca76cc7bc99bf6dbbe65413ba6412eaba5dd02cba193071ba0fad65ba09eb20b9a9397fb94a71c2b917cd8fb89cf869b7304f88b6d8d75bb6b87180b5f3d32ab428e0a8b4005fd8b3a73663b36f1e86b30751c1b2b08fa7b2716118b21132e4b1835a13b12b8a76b0def860b0ba412eb07988ffafe6373aaf3dcd76
  | 8, 8 => 0xe605e7c2e6004226e5b9d19ce591dc4ae5443967e4f1973be48b24f7e3e7eb29e2b31bb3e2699555e1f7d916e1daa23be11b01c6e052c65fdfdc66f4df40a40bdcdb46dbdcae7700db22e5a3da3e4308d9d02d79d9ce1a0cd96314cbd962ace9d9572f2ed8a178c2d8a058a1d866e599d714b7dfd64c5e49d5a17579d56e1b5dd56a2110d4faffb6d4029aa7d3261dd9d2ef3c3dd2cc32a8d1d1994cd1bae1c4d1866965d170931fd1300d07d0a58c92cfeaf2a6cfe6bf07cfe18f39cfa4cb5dcf2bfc21cf2a06eacee4c0d7cdfdc547cdd866edcd94c6eecd75390ecd221a8ccd1d64afcd087d4bccb1442eccaea0ebcb4cccc0cb078035caada87dc93813c2
  | 8, 9 => 0xff59cf87ff4ee851feb4916afe9888c1fe02d276fdf36a02fdcbb131fdae81a5fcd07d12fc519ce6fc481500fb8c9ad2fb7f6cb6fa8ae9a3fa15893bf889789af8213c27f7e6f7f4f6b1a46cf6775773f5fca222f589f083f54c801ef50052a3f4ea3e47f4d53b27f4a87c20f3481209f2d2750bf2cdd8a2f2355aabf16dda4df110d2ecf0fa02bdf0f93e04f0cb414af0ca0198f0c94cbfefbf048eefa22a00ef83ac5cef56e089ed4cb68ced407379ec4d3744ec49cb77ec02065ceb94363ceb693e5bea35130de955a311e90c618ae8083267e7b46f4be7919837e646e807
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4ebbf6fd7dac79d07d292fa8ecd087d4bcbc2a3a1c2f82f95be137c31b2f317faac905a35aa179779a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e586cdc5d475dbbe83f2081f13dd5d1c1343d60ba2eaf1240227957f719d9378515d5932113753dcd0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1b0a09010000000001400070824000021080201000000108080000038404000000000200360152020010840100f510d300c0000000142020000000001000820b10000000000004000000000800000d0101001806a1000004102880000401084020000000001001b00a901000d805480980ca21a6000000012101000006808080000000008000000000200000061010018020900000d8054808008a2184060000000001
  | 6, 1 => 0x1b00a90100000000004006c02a4040000000001000000000080000000004006c02a404000484120000310a0901800d805480800000000080000000000
  | 7, 0 => 0x80000000004006a9a84000000812200000b24a100000000000100000000000001640e2000000000001800000000000000004202000000610100000000000000003840800000000040000000005000004008100016038800000020820600434c020000014829000000000000800c421a400000649420000004051000000004840c0000000006000640e20000000010808000000000000000142020000012102
  | 7, 1 => 0x240310000000038408000001420400000000010000003080800d800880000000000040000000001000000708100000000000000c81c40000620c52000001c0310000016048800000000000e000004110300000400808000005840800000822000000000003000000000280000000000000700c400000281220000000000010000000001c0000018206000000000100000000030000002840000000000000000010103
  | 7, 2 => 0x1c0910000000000000004081440000000000050010a071000000004840400000000060000000003000000708080000000008000000000200620c5200000000000080000000018006002c40000000000060000003081000d5350800000000000200000000050001c091000000004840c000900c400000580a200000000a88100000000010000000000000000000010002c8290000000404408000102c4000000000002
  | 7, 3 => 0x40080800000000040000000004000010d102000000000280000000000000001c206000010c103003120b1000000043040c000001c204003040a2000012a0310000000000000006480c4000000012101000000308180000000010000000000a0000041103000000a8818000000840800000000020000012102000000508080000018408000001c20400000c01020002c091000000045040c0000228206003000a200
  | 7, 4 => 0x1c006018a4000030006200000000508180000000000000c81c400000000a100000000a881000000284000000024204000381220000000000010001601880000c402c400000008410100000090800000000000000ca21a40000038952000000020881800c932080000000000000036002200000000000100002028800006481c400001040e200000000000080000058408000002a2040000000001
  | 7, 5 => 0x40b10000000000004000000000800000000000010a0910000000038408000000000c0000000004001820b100000000000100000000000000000000500000a08810010d300800000000c20400300552000000005080800d5038800000000000400000000000000000000800c003880000000242060036095200001800b1000000010440c00000000000020416200000000a881800d5018800000b01c400006210d200
  | 7, 6 => 0x31062900000c9048800000000000200164942000008209100000000384000000202204000000000000000090818000041040c0000014204000000210000000000008000000000400000000000000000005000000000180118154800000000000e000000000000000000000001602880000010144000000000001000000000200000000008000102c4000000141103000000a8818000603880000000000000000012102
  | 7, 7 => 0x31086900000d5350800000000000000001141030000007080800000000000007024400006010d2000000007081000942548000000228206000581220000000000008000000001800428824060000006101001b2051000000040440800000000000000000004000000308100194434800000000000000000021010018064100000d8008800000000000c00434c0200003006a90000095048800000001c2040000000001
  | 7, 8 => 0x8688100000028404006c0044000000855200000000b08100000000000000b014400004609520000000820818000e41480000c418a4000000000001000040710000000000010000021820600000161020018005100000000000040062814400000180a2000000007080800d5048800000000000200008162000000000000800d8254800000000000a0000000000001800910000000000010000118a4000000806200
  | 7, 9 => 0x28000000000400000000040000000002000000b081800c0028800000000000000324c82000021a601000000043440800000000020000012101000000000000000000004000000000400354d42000000000000800120388000084980400000000000700000050808000000000c000000000000000000030000080881000000000040000000000001540a2000000000000000d8054808000900c400000380a200
  | 7, 10 => 0x30018831480000c01924000000114103001284a900000c0018800000002c20000604162000001c0b100000004344080000000002000640e20000102031000000043040c006401440000064942000000000000800000484080000000002000000a101000000a88000000000004000000000e0000000000000000000100002320800006002c4000031416200003180b10000000038408000b00c4000000015102
  | 7, 11 => 0xa8818000041040c006081c4000000094100001800b100000020188000000000006000000a10200000030818000041040c000000000a000000000200024051000000002840c00002182060000000001000040510000000038404006080c4000000084101000000000380000000018006001c400002040e20000000050810000000000000010244000036095200000000a8810000010440c00001002020005855200
  | 7, 12 => 0x3000c932080000000000020032016200000000608180000000000000c81c400000000000100000000000000242480000000000000000101102000000000180000000000000101c400000000a10200000000008000040440800000000000016494200000008088100019038800002c928400000000e10300000090818000000000400000000000000000002003084a90000000028408000001c2020000000001
  | 7, 13 => 0x1284a90000000404408000000000e0000000002000b24a100000160488000000000002000000a102000040b1000000041040c0000000000006510d200000000000280000058408008681440000614162000000000001000000000040000000000000000000200000090810000000000000010144000000000003000000000000180314800000000000c000000000200000000008000005440c0084814400000090d200
  | 7, 14 => 0xa8810010d300800000702c40000214c020000004071000000000000000000142040000006102000b205100000000000000000000002000280620000000a0881800000584080000210206000000e1000000001080800d8254800000000c2020030012200000008208180000000004000002c2060000000000001020910000000038400000b00c4000000806200003108690000000000004000b0144000000000000
  | 7, 15 => 0x4000002c204000000a10200000000030000000000400c221a400000580a200000008088100000000004000001c2060043416200000040910000000000010000000c2020000000003000040b10000000000018000000000c000000e102002120b1000000001840c000701440000000000010000000001000c104880000000000060000010103000000508080000000010000000c2020030012200
  | 7, 16 => 0x40510000000000000000c9284000000080101001800710000000048404006281c40000038062000002c6010000002028800000000000800000000010002c03100000000000040000000004000000a1000000000000000c0350800006c02a400000640e2000000000002800c9320800000000000200000000000012a6010000000028404000002a20400000000060000007080000000000040064980400000010d102
  | 7, 17 => 0x708180000000008006000c40000434c0200000320710000000000000000002c2040000000000003086490000000000014000b024400000081220000000030818000e15480000000000020000000003000000b08180000048400000002420200000000010000040080800d5300800000000000c000000000400000000008000e058800000000000a0000104103000006008000000000004000002a204000000a102
  | 7, 18 => 0x100002324800000002c2040005806200003288690000000038404000000000c0032006200000000000080019038800000000000a000000000200180071000000000000800050244000000000000000008688100085028800000002c20000000000030000000001800000000140000004200000004110300004091000000005440800000242040000006101000044290000000404408000002a2040002812200
  | 7, 19 => 0xb08180000000008000010020400000000010000003081000d8254800000000000000000841010000000000000c004880000628244000000041103000240310000000000004004a814400006210d2000000000002800d80088000064814400001040a200001284a90000000000010000000c2040000115100000000308100002254800000000000200620c520000190071000000000000400000142040000000000
  | 7, 20 => 0x508000000200404000002c2040000002101000046a90000099038800000000c202000380a2000032886900000160488000000000000000010d102000aa0910000000018408000001c20400301052000010a0b10000016028800000000000000000061030000060081000d5350800000002420200000121020001c091000000002840c00000000020000002101000040710000000404408000102c4000005812200
  | 7, 21 => 0x14031000000034040400649904000032416200000820b10000000000018000000000800360952000021a03100000c0048800000002a204000010110200000000028000003840c0000000002000000610200004031000000005840800c421a4000000080101001284a90000109018800000001c20400000000000000003080800d5028800000002c2040000000000000000a8810000045040c00600144000000000000
  | 7, 22 => 0xb08180000000000000010820200000121010001c0b10000000000004000002c2000000000000000324a10000000000014000001c204000000e1030000000001800c8048800000001c204000280e2000000000000000000000180000000000004340e20000000000000000021040400000000040000000007000000000280002038800000b12a400000000610200000820818000005440c0000000000004240e200
  | 7, 23 => 0x2001802548000000000000000001610300000090818000002840c000502440000000000000000000002000000000040000014204000000000300000090810000002840400001082020000080102000000000180191058800000001c20000324c82000031a0b10000000054408000700c400000010d102000040910000000048404000b1aa4000000000001000000000000000000008006002c4000000012102
  | 7, 24 => 0x10000001840800000000040000905200000006a0800000000000000000000000005806200
  | 8, 0 => 0x908180000000008000001c2000000016100000002a8800000000000c00002022040000000003000000000100000000004000000000400000c0100000000000000000058400000000c200000000e100000000508000000000004000000000000000d51000000000001000000000080000000008000010d1000000000001800003204000000202200000000e100000000908100000000000000000c2000000006101
  | 8, 1 => 0x6008000000058400000001420200000000020000007081800000484040000000004000000000700000000018000000000c000002c20400000061000000003081800002544000000000004000000a100000000000180000000010000020220000000000020000000000000000384000000000006000004110000000640800000003840000002122000000085100000000b0800000000000400000000040000012102
  | 8, 2 => 0x1000000584000000000002000000a100000000b08180000000018000002420000000c910000000000000000041040c000000c200000000000200000000010000000000400000042000000115100000000000000000000004000001420400000851000000005080000004044080000000002000001610000000000008000040440800001a820000000021000000000000800003044000000000006000000e100
  | 8, 3 => 0x6a88000000000008000022a200000000e100000008208180000424400000000000600000000020000082880000000284000000000002000010c10300000000010000000000800000000020000094100000000b081800000000080000192200000001210000000000028000035440000000042000000012100000000a88000000038400000002a200000000000000000000008000004840000000000040000000003
  | 8, 4 => 0x800002044000000000000000000000100000000010000002840000000000040000105100000000000100000000004000000000600001011000000000003000000584000000000004000000210000000408800000000000400000000000000000003000000508000000000008000002420000000000000000007080800000584080000024202000000000000000000000000005840000000000060000016100
  | 8, 5 => 0x800002544000000082200000005510000000030800000003840c000000c2000000000003000006288000000354400000000c206000000000200000030810000041040c00000aa200000000000100000000008000032440000000000000000016100000000000080000300400000000000600000000020000000001000000000040000000004000000e10000000000010000030040000000142000000000000
  | 8, 6 => 0x10800000000000400002022040000000005000000000100000350400000021a20000000161000000003081800003044000000014200000000e100000000000180000018408000000000800000000010000000001800000000040000000002000000e10000000640800000000000400000142040000080101000000708000000214400000018220000000000030000080880000000284080000000004000000a101
  | 8, 7 => 0x2088180000304400000000420000000161020000000001000000000080000000002000000000000000010800000005840800000000040000101102000000000180000054408000002c206000000e100000000000000000048400000021a20000000c0100000004a880000000000080000000006000000e103000000000100000200404000000c200000000a10100000000018000003840c000001c2040000084101
  | 8, 8 => 0x9081800000000080000000006000001210000000000010000000000400000000040000094100000000b081800000484000000000006000000e1030000007080000000544000000000002000000e10000000050818000030040000000000060000006103000000000080000028400000020a20000000000010000000001000003244000000000002000000a100000006a0800000001840000000000000000000003
  | 8, 9 => 0x180000038408000000c2000000000002000000000080000028400000002a206000000e100000008488000000414400000001c2020000000003000000b0810000000000c000020a2000000012102000000000100000434400000000c20200000951000000000000000000184080000000004000000610000000000008000041040c00002122000000000001000000908000000008404000000000000000c0100
  | 8, 10 => 0x4544000000000004000005510000000600800000000000400000000000000015102000000000000000054408000002c2060000006101000006a88000000038408000001c200000000000200000208800000000000c0000102200000000000000000090800000000000c000002c200000000000200000010808000000000000000000000000000002000000b0800000003840000000000040000000002
  | 8, 11 => 0xa88180000028400000000c200000000000200000000010000002840800001aa2000000000003000000508000000008400000002c2000000000002000000000080000008400000000000600000000000000000001800000000000000000002000001210100000600800000000000c00000242000000016100000006288000000320400000018a20000000c0100000000000080000038400000010a200000000a102
  | 8, 12 => 0x5081800001044000000000004000001210000000000008000000000800000000060000000001000000b0810000000000c0000000006000000000200000000010000003840c000008220600000000030000000002800003204000000000002000000e100000000908100000214400000000000e0000000003000000908000000048404000000000c00000c010000000030818000015440000001002020000000002
  | 8, 13 => 0x180000004200000000a103000008488000000000004000000c200000004110300000408800000000840000000142000000000007000000000180000038408000012820000000161020000060080000000584000000004200000004110300000070810000004840000000000020000000003000000b0800000000000800000242060000015100000008a88000000000004000000c20400000c9100
  | 8, 14 => 0x208818000000000c000002a206000000610000000000008000000840000000aa20000000811000000000002800002504000000004202000010d100000000908000000000004000002a2000000000001000000308000000028400000002c2000000000003000000908180000054408000000000400000c910000000050800000000000c00000000020000015102000000b0818000000000400000142000000015103
  | 8, 15 => 0x42881800000484080000024206000001610000000000010000002840c000000000600000411000000000000000000584000000000002000000a100000000000100000314400000001c200000000000100000000018000030440000000822000000000002000000508180000058400000001c20000001011000000000001000003004000000000000000010910000000000018000001840000000142000000006101
  | 8, 16 => 0x6288000000000000000002c20000000941000000009080800000000080000000004000011410300000000008000000001c000002a206000000a1010000064080000002544000000180200000000000100000050800000000000400000000060000000003000006008000000000008000002c200000000000000000000018000000840000002022040000000001000000108000000204400000002c2000000000007
  | 8, 17 => 0x800000000080000014200000000000300000000020000005840000000000020000000005000000908000000038408000000000400000021000000000001000000484000000000006000010d1020000005080800000184080000014204000000610000000000008000000000000001a82000000002100000004008080000000000000000c20200000c110000000000010000000000c00000000040000012102
  | 8, 18 => 0x7080000000000000000014200000000000200000010800000043440000000000040000095100000000000000000314400000002c200000000000100000000010000000840000002082060000101102000000708000000038404000001c2040000000002000008288000000048400000001c200000001510200000000010000010440c000010a200000000a100000000000180000454400000000c2040000006100
  | 8, 19 => 0x6008000000000008000002a2060000000001000006a080000000000080000000004000000a1020000020880000000000040000004202000000e101000000b08000000000008000000000400000c01000000000001800000484000000014200000001510200000000008000004840c00000000040000000002
  | 9, 0 => 0x10000000000c0000000000000000000000000000000000000000800000000000000000003000000000000000000000000000000200000000020000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000600000000020000000000000000000080000000002000000000100000000018000000000000000000000000000003
  | 9, 1 => 0x2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 3 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 5 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 6 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 7 => checkCutEntry dom_90 roots_90 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
private theorem z7_592 : ∀ i, 592 ≤ i → i < 607 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 592 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 607 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 426 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 426 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 31 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 31 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920933627778254926499377315840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_111475__k11_aux

theorem PEqualNP.Outside.V_meta_111475__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920933627778254926499377315840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920933627778254926499377315840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111475__k11_aux.upper, PEqualNP.Outside.V_meta_111475__k11_aux.lower⟩
