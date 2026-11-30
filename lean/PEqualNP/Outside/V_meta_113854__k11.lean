import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113854__k11_aux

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

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xff00ff00cc00cc00c000c00000000000ff00ff00cc00cc00c000c00000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xff00ff00ec00ec00c000c00000000000ff00ff00ec00ec00c000c00000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffff00a000a000f0f0000000000000ffffff00a000a000f0f0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffff00cccccc00f0f0c00000000000ffffff00cccccc00f0f0c00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffff00ecccec00f0f0c00000000000ffffff00ecccec00f0f0c00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_110
def pairsG : List (Nat × Nat) := [(10, 74), (14, 46), (14, 78), (38, 46), (40, 104), (42, 46), (42, 106), (44, 46), (44, 108), (66, 74), (70, 78), (72, 74), (72, 104), (76, 78), (76, 108), (96, 104), (98, 106), (100, 108), (102, 110)]
def r1sG : List Nat := [10, 14, 14, 38, 40, 42, 42, 44, 44, 66, 70, 72, 72, 76, 76, 96, 98, 100, 102]
def r2sG : List Nat := [74, 46, 78, 46, 104, 46, 106, 46, 108, 74, 78, 74, 104, 78, 108, 104, 106, 108, 110]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [83623754491978, 83743510252136]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555000000000000555500000000aa000000aa000000aa000000aa0141400001414000014140000141422220000222200002222000022225555000055550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x781f80f3ef9963a8337ffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d1fafffff996ba9777fff55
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 6 := by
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

theorem low_110 : Lower dom_110 roots_110 goal_110 6 := S_110.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (38, 46), (39, 47), (40, 104), (41, 105), (42, 46), (42, 106), (43, 47), (43, 107), (44, 46), (44, 108), (45, 47), (45, 109), (66, 74), (67, 75), (69, 77), (70, 78), (71, 79), (72, 74), (72, 104), (73, 75), (73, 77), (73, 105), (76, 77), (76, 78), (76, 108), (96, 104), (97, 105), (98, 106), (99, 107), (100, 108), (101, 109), (102, 110), (103, 111)]
def r1sG : List Nat := [10, 11, 13, 14, 14, 15, 15, 38, 39, 40, 41, 42, 42, 43, 43, 44, 44, 45, 45, 66, 67, 69, 70, 71, 72, 72, 73, 73, 73, 76, 76, 76, 96, 97, 98, 99, 100, 101, 102, 103]
def r2sG : List Nat := [74, 75, 77, 46, 78, 47, 79, 46, 47, 104, 105, 46, 106, 47, 107, 46, 108, 47, 109, 74, 75, 77, 78, 79, 74, 104, 75, 77, 105, 77, 78, 108, 104, 105, 106, 107, 108, 109, 110, 111]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [49543679330862, 80329497791053, 83623771327818, 80449289137768, 80449792454218]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 3
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcee119d3c33d4aff4bf5598f
  | 6, 0 => 0xd56ba019a3f1d657855ac9dc6bd497415857605d4f834f502c92a7901a971b4c
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff00e0e00000e0e00000e0e00000e0e0ffff0000ffff0000000000000000ffff000000000000ffff00000000f0000000f0000000f0000000f000cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaff000000ff000000000000000000
  | 0, 1 => 0xffff0000ffffffff0000aaaa0000ffff0000aaaa00000000ffff000000000000ffff00ff000000ff000000ff000000ff0f0f00000f0f00000f0f00000f0ff0f00000f0f00000f0f00000f0f0cc000000cc000000cc000000cc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x498105476255432105
  | 6, 0, 0 => 0x4732156e479216d4792567921c56479815647921064921b564721a56
  | 7, 0, 0 => 0x4792156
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
  | 0, 0 => 0xff07fe7fe000e601fcfffff80000ff0007ff8000e007807ccc00d879fbaa1cb6656600ff000000
  | 0, 1 => 0x7ffffff1cb7ffe600fff8007fff00f801800f1f187e03f0e0e781fc000000787b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffe068e6a9fcfffffd5657ff9207ffa8f0e8e7a9fccc45daf9fbaa3cb66566fffffd5657
  | 0, 1 => 0x2a9a8ffbeb7ffee006df8005700000000000f17185603f0e8e7a9fccc45daf9fb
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
  | 6, 0 => 0xc522ccacb00286749bd582708166842f39d473da
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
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

namespace S_125
def pairsG : List (Nat × Nat) := [(13, 77), (20, 52), (21, 53), (28, 60), (29, 61), (29, 93), (36, 52), (37, 53), (40, 104), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 52), (48, 112), (49, 53), (49, 113), (56, 60), (56, 120), (57, 61), (57, 121), (69, 77), (72, 104), (73, 77), (73, 105), (76, 77), (76, 108), (80, 112), (81, 113), (84, 116), (85, 93), (85, 117), (88, 120), (89, 93), (89, 121), (92, 93), (92, 124), (96, 104), (96, 112), (97, 105), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117)]
def r1sG : List Nat := [13, 20, 21, 28, 29, 29, 36, 37, 40, 41, 44, 44, 45, 45, 48, 48, 49, 49, 56, 56, 57, 57, 69, 72, 73, 73, 76, 76, 80, 81, 84, 85, 85, 88, 89, 89, 92, 92, 96, 96, 97, 97, 100, 100, 101, 101]
def r2sG : List Nat := [77, 52, 53, 60, 61, 93, 52, 53, 104, 105, 60, 108, 61, 109, 52, 112, 53, 113, 60, 120, 61, 121, 77, 104, 77, 105, 77, 108, 112, 113, 116, 93, 117, 120, 93, 121, 93, 124, 104, 112, 105, 113, 108, 116, 109, 117]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [111296249345136, 54242640226356, 111434357617768, 111297037874288, 61969288219956, 101348834882664, 97982052054093]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 6
  | 6 => 14
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa47b43d797bd63a16f92113d61ae21e04c08dfd32cb8253b
  | 6, 0 => 0xd61221bdce189fc0c3e03a50b31c75feab927ca7aa938d878b63455073bf584e7330ab0968cbee9b6423bffa5c549113328aca9e0437be2d
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c22222222222222222222222222222222cccccccc0000000000000000000000033333333000000003333333300000000cccc0000cccc0000cccc0000cccc00033003300330033003300330033003300c0c0c0c080808080c0c0c0c0808080833333333333333330000000000000000
  | 0, 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333222222223333333322222222888888888888888800000000000000011111111111111111111111111111111cc00cc00cc00cc0000000000000000033003300220022003300330022002200cccccccc8888888800000000000000033330000000000003333000000000000
  | 0, 2 => 0xcccc0000cccc0000cccc0000cccc0000000333333330000000033333333880088008800880088008800880088000000000000000003333333333333333808080808080808080808080808080800330033003300330033003300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x220e602d883398ab60106a381404188e95408e6015804188205
  | 6, 0, 0 => 0x411cd503006239a806010623980c020c4798181220c4733008311e206010673400c020c4678180e20c47031062398057011023980c020c47035804188ec0300833980b6
  | 7, 0, 0 => 0x8311cc06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 39
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0c73100f3ff30da37332b5ff0000000003fc0003fffc000ffc0ff00f803e0fbc3f39f0060100f3d7fffffc00000
  | 0, 1 => 0xf38ceff0c03fcda37ffff5cc368d000000cf25c8ccd4a00f83e00000000c033c3f31ff368d000000000003fc000
  | 0, 2 => 0xff003f00ff0403fffc0003f00300cc0c8c4000003fffffc0060100c2d7fc1f043c0c6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0d73555f3ff31da77332b5ffadeaaaac03feb7abfffdeaaffc0ff53f957e8ffc3f39f0d73555f3fffffffeaab21
  | 0, 1 => 0xf28caaa0c03fffffffffffcc769d888884ce2588ccd4a55fa3fa0ac8557e8ffc3f39ffffffaaac86aab703fd4de
  | 0, 2 => 0x55003f00ac040148540002144721dc0c8c4000001554dec0561544c2d6a817003c0c6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 14 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 0 = true)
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
def pairsG : List (Nat × Nat) := [(10, 74), (14, 46), (14, 78), (18, 82), (20, 52), (22, 54), (22, 86), (26, 90), (28, 60), (30, 62), (30, 94), (36, 52), (38, 46), (38, 54), (40, 104), (42, 46), (42, 106), (44, 46), (44, 60), (44, 108), (48, 52), (48, 112), (50, 54), (50, 114), (56, 60), (56, 120), (58, 62), (58, 122), (66, 74), (66, 82), (70, 78), (70, 86), (72, 74), (72, 104), (76, 78), (76, 108), (80, 82), (80, 112), (84, 86), (84, 116), (88, 90), (88, 120), (92, 94), (92, 124), (96, 104), (96, 112), (98, 106), (98, 114), (100, 108), (100, 116), (102, 110), (102, 118)]
def r1sG : List Nat := [10, 14, 14, 18, 20, 22, 22, 26, 28, 30, 30, 36, 38, 38, 40, 42, 42, 44, 44, 44, 48, 48, 50, 50, 56, 56, 58, 58, 66, 66, 70, 70, 72, 72, 76, 76, 80, 80, 84, 84, 88, 88, 92, 92, 96, 96, 98, 98, 100, 100, 102, 102]
def r2sG : List Nat := [74, 46, 78, 82, 52, 54, 86, 90, 60, 62, 94, 52, 46, 54, 104, 46, 106, 46, 60, 108, 52, 112, 54, 114, 60, 120, 62, 122, 74, 82, 78, 86, 74, 104, 78, 108, 82, 112, 86, 116, 90, 120, 94, 124, 104, 112, 106, 114, 108, 116, 110, 118]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [83623754491978, 112400039162992, 112546064249938, 101404686038120, 97006876634698]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x6a1b29a2
  | 6, 0 => 0xfb022fcee20f5ce8d37497c9c9dcc0d177c76deb54c670e04900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab55555554000000015555555400000002828282828282828282828282828282855550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0155555554000000014141414000000002222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0x2a802a802a802a802a802a802a802ad5555555555555555050505050505050222222222222222222222222222222221414141414141414141414141414141400000002aaaaaaa800000002aaaaaaad0505050000000005050505000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x6451d06643c1066435b066431a06435190664381067643516
  | 7, 0, 0 => 0x6435106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffff0000ffff800f0cccc00e3f7600ff00ff007f800f0f0f0fc787ff000000e3800cc000fcc1b6efffffff0000000
  | 0, 1 => 0xff0f0f0f03878ffffff00e3f7633fff033e49100f3333ff1c08900ffff00007fff0000000e3800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x556bb32ffaaa0ffffb32f0cccc55ebf76aaff0aff42ff855f0f5f0fd787ffaaa0ffffb32cc555fcc3b6efffffffaa944cd
  | 0, 1 => 0xaa0f0a0f02878fffffffffffff33aaa033c49100f3333aa1408900555f00004cdf0888055ebb32
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xef1d8f74317f9f3e14e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (18, 82), (19, 83), (20, 52), (21, 53), (22, 54), (22, 86), (23, 55), (23, 87), (26, 90), (27, 91), (28, 60), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 52), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 104), (41, 105), (42, 46), (42, 106), (43, 47), (43, 107), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (48, 52), (48, 112), (49, 53), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (66, 74), (66, 82), (67, 75), (67, 83), (69, 77), (70, 78), (70, 86), (71, 79), (71, 87), (72, 74), (72, 104), (73, 75), (73, 77), (73, 105), (76, 77), (76, 78), (76, 108), (80, 82), (80, 112), (81, 83), (81, 113), (84, 86), (84, 116), (85, 87), (85, 93), (85, 117), (88, 90), (88, 120), (89, 91), (89, 93), (89, 121), (92, 93), (92, 94), (92, 124), (96, 104), (96, 112), (97, 105), (97, 113), (98, 106), (98, 114), (99, 107), (99, 115), (100, 108), (100, 116), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119)]
def r1sG : List Nat := [10, 11, 13, 14, 14, 15, 15, 18, 19, 20, 21, 22, 22, 23, 23, 26, 27, 28, 29, 29, 30, 30, 31, 31, 36, 37, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 44, 44, 45, 45, 45, 48, 48, 49, 49, 50, 50, 51, 51, 56, 56, 57, 57, 58, 58, 59, 59, 66, 66, 67, 67, 69, 70, 70, 71, 71, 72, 72, 73, 73, 73, 76, 76, 76, 80, 80, 81, 81, 84, 84, 85, 85, 85, 88, 88, 89, 89, 89, 92, 92, 92, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103]
def r2sG : List Nat := [74, 75, 77, 46, 78, 47, 79, 82, 83, 52, 53, 54, 86, 55, 87, 90, 91, 60, 61, 93, 62, 94, 63, 95, 52, 53, 46, 54, 47, 55, 104, 105, 46, 106, 47, 107, 46, 60, 108, 47, 61, 109, 52, 112, 53, 113, 54, 114, 55, 115, 60, 120, 61, 121, 62, 122, 63, 123, 74, 82, 75, 83, 77, 78, 86, 79, 87, 74, 104, 75, 77, 105, 77, 78, 108, 82, 112, 83, 113, 86, 116, 87, 93, 117, 90, 120, 91, 93, 121, 93, 94, 124, 104, 112, 105, 113, 106, 114, 107, 115, 108, 116, 109, 117, 110, 118, 111, 119]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [93901627995218, 98110461069928, 113503862535280, 109235334958410, 101405677931828, 97990671747661, 113384272770094, 101284676848970, 49612667243054, 112279795086674, 93712416912496, 98300347641960, 24439863987508, 101284676856138, 80329531353162, 65005829320756, 34218527962164]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 4
  | 6 => 214
  | 7 => 1264
  | 8 => 765
  | 9 => 44
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf656c2f3b8f69ebfa63620c510339879
  | 6, 0 => 0x591270ca56e712f65466ff0f512bf4a150b05ecc4f6ca7954f411bca4ec126b24d45f8c74c1e56634bddf7874a722e714a219f0048645cc8483f2702456dd95a4239d1c83eead9303dedfaa33adc59eb386e5ce637ece53137c62966342bad8732d034233122b2b530c9ea012ec17a0f2a203d8b295829c128887f99281cb3da2727bfcb252e78042160245f2101b84b203985391f4951721ec59b391e8986441de669d11dd1bf151c6843bb1be2f3fd1bac900b1a5c3e8617f6bf5a162ccdfc157a87e414820ea514350e52133958aa11c0a601114ab13710177d80101026180fa9c88e0c28f2e30be0af77092c06a906a6be3804741fbf01c6b552006732e2
  | 6, 1 => 0xa71ed82aa6b3a0d2a55f79f6a5111ff1a46f6906a2cc6d9da2a2c74ca2842a31a19b404d9e5d5d379d2de4ae9cd4e14b9a266f4799efa406970795099671ea59948665b0942ecb529097d5eb8ffa129f8e8b76bf874ff9218460d42d83b8c3cc836f92b4825fd2598219fa548081a4cc7fac09407d3ab78f7aa7367d7a51f5cc79f0eaeb78fb8b3076a51748763caf5a759866ed757f193173a8e557720d509e71d3a6b1711d1cd76f61b2c36eb8be8f6e429ebf6e37c0c56df328b26c2899c06c1df2636a8b06d96a13f9516950efd369117210653242af64ac306161e3f17d60cd4dcf60b422355f3795095c711a155bbe0abb5afc7d515a4a3739594311d4
  | 6, 2 => 0xe2b1ebbae2581076e24e45a7e18c7e5be14c6a28df4548b4def61e9cdb94e68edb69d5e4da79a21dd6c9f81cd68ed7c5d5af3361d58d4c87d3e78c1fd36e6732d3356cd7d26ab654d188c232d17fd4a5d12d4ba0d1184709cea01bf3ce69a420cdb522c6cc92755ccbcbe275cb9f2ffbcafaf866ca3ad4e9c8b345fbc8887321c70fe54cc5a43acac564f4c9c4b40703c4a74e75c4650731c3a6bc7fc0d4d7a2c08081bdbda9d80ebc2aac54b96108cfb8c78811b5dfc58db57adba9b4c154d6b36d0671b36cc8c7b33a96acb19bac48b04d615aae633b36ade12165ad3daea6ad1c3afbacea3d17acd048b6ac1e029eaa01f204a8bade5ba85350bfa7e36a58
  | 6, 3 => 0xffb4eccafda77293fc880381fc51c887fbd5bd69fb8cc062fa00996df8876c37f7f5a189f69c999af67ff995f61b145df3ca61d7f23be4fce8d0c236e7ac0757e739c718e64e1874e564a16ce55198a3e3b02417e36bc1fd
  | 7, 0 => 0xa48896a0a35e04f09ecdd2d0975d7d20915a7cb091053d108be65ca08a69f09089a90f10891d3ec087b508f085d631f08439c0e07f0224907c812d807b3f6a5076ca8b50752c6750703f3cf06e6829306a874ac0693111506702c4b0650a42c05cb050505b5f86d059368410587632c052e909a04e2684b04cea11f04c8ed3704c274a2047e33be0453a716044f8bc20444882203d1490503b4ae7b03133037030833790307533203037fac02ed7fe902e3c52702d6b59702c0323a02af43b60279389402225ac90218019b01f65bcb01db182601d9bbc601c8edaf01b90754019d61e4018444850173efe301520e1400ed565700e3454100bd337000a77701
  | 7, 1 => 0x1874ded017e67a6017bbf6e5179f56e0178e88c9178158301779615f175808f01749637516aed34e16922ba8166030cc15e1007b157a87e4153e33c315383566152e337514ec006314e9bf2214bc4ede14a27132146ac20b13ffcb9c13f3707213b0aa69137d159a1361064e13525e14124bb9ea11a581a211785a311164664f115b862311427efe1101aadf10d0e74110c2f50510a1038e107ee1451050cf870f944e600f3ec5f50e6fa2b50e3a65150e262e370e150fb00e0131d90dabadad0d69f8b30d634f9d0cd5dd230cd142340cb37f490c51f0e90c3a54940c22cb6f0bda75390b54e87e0b37ca880ae790840ac3c2f00ac27edd0abee11f0a606dbb
  | 7, 2 => 0x246cacb8241e76af23daaaca235840552304fb0d22c0e1822273fc4021e8668921c1a0cc2141864720d44a1520b904b820ae554020a3fdbf208cfc252086e9f02014f6c6200418631fb278471f58caf81ec773911e4bb9171e40eba91e22fe391e15127d1e0400751df8bd821d8a78ed1d74b63d1d1043301d0e612b1cadccc41ca890f01c98c68b1c71e4881c5e9a9f1c3f3a7e1c2ddfdb1c1b4f211bfb7b761bf9dfd31bf5e1041bc4a2331baa94c31b8667f21b6db82a1b4ae3291afeb1ca1ad022891abab8251aa030a61a609bfb1a5c3e861a3cd7d119c33557193f3be61939f47c1931313f1919e216190d62d618fa936918b8204618a01e0d1885cd54
  | 7, 3 => 0x312906ef30ea050630cb4cad30c9ea0130c187483056d5993052d7e02ffe65202fa77c282f96fda92f30353c2eeb9d9e2ebf4c122ea3725f2ea2529b2e5b0b2a2e2bc1752e1b1a982e17c79a2e08965c2dd1e7c02dcef4e22d9f33e42d36a8552cc663a72c8ff57a2c6000622c4f33532bbf38c12bb276332b2ee6b12aff62512adb17f52a365acb29ffda8d29e3487529c92c4f299da0842993a3d429689b07293a71f9292c163828fb3b4428e7344628727a4428124cda27fd4f11274327e3272ca48627081a18268b5817267858ab26628f8f265d76572650a4c8260a9f7f2604191425c134f6256155802559c8a325463403252993fe251ff9a024eb1351
  | 7, 4 => 0x4417dafc43c39038436df6ca434e2aa442e5da0542c2937d428bfec1427afdc54234e40241597799412ec88440cb0ceb40241fef400f8be33f8ec7693f61959f3f0ca2f23ec585cf3ea6761b3ea2494b3e60d2653e57cd213d57ec1e3d4c1ae43d3fa6333cf23fa03c58ab683ba83aae3b5a5acf39f0f12a39c9e253399419c3395d73d238fe7c8638bc87af3845b19637af075b378487de37246ae436c2c61036ae2358367e9fd236714e5c365c1b033652973f364a855436269e4a35e429ae35d2ac59351f4d253504a78034fd8f9434b1ebf2348dc0ab343f2e5733a2557d335a973e330d7fb4328181fc3204fa4d31fa49f931db9e1631b117213164e7e8
  | 7, 5 => 0x4feff19d4fdeef984fdc9dd44f9b58fd4f95f2914edfaee24ec417a04ea8df604e6491014e50438c4deb255e4d8011e64d7ce0cc4d6c88044d5c95d24d3e1ed84d3320ad4d0eb2024cdeec904cc975b84c83a5fa4c5c6bea4c30b8a94c0247bc4bec6c984be803844bda97b44ba9c4c84b730a184b582f4a4b4d97c54af7ca634abd17144a77870c4a16dcd749d14abc498c6bec4969bd20493fe198493c112548a0f85a485b9b8f48471d164846a5004800f8fb47ea749447dec64c47d2f6ca47cdac8a47bfe51347b536f4478b049c47839bf64776b23b46eb99b4468b8dc145f52fd445cebaee454df6fc452fd3f8446036eb44390ab24434ab20441e1f68
  | 7, 6 => 0x5a659f515a4a37395a3f1ea55a30249f5a25d20559fde2ca59b96e77598fc8a5594ce2995830b5a35821f3d65814b2755801c42a57bd690357bbc01057973c4957896fd0574a2e1a573ac32c571f670657070c4f56fc613d56d087e556c64e4356b3e7e056a319c9563011c75627727b5626ef8c55d15a345596417f556ef3b3555b6abc54ff0d6654b18e3254adaf955476faa35462dc165442c4755402e19b53fe502253f79ead53e2c52953da855c53d021ab53be1ef953ba1c82535ac81e53580fea530a146a52f0f79352f0824e52bede4352b6f6fa52b0354c529eb8125275974e523ac7af522f72ed5136c8c450ffbcde50577f3950163bdf500047f2
  | 7, 7 => 0x66e9484066c3d7ae66b815de664a37e8661cab186602c52a66028f3c6566451d6522b22b64e4a61b6482279c63686534631da5d7630f5832630a18df62f2ad8e62d1bbfe629bae856252acaa6227006462165f806200f11861eb1f0e61e3f17d61b207b26105ed1760fcf78960a49185603d677f60171ebd601628c45fe8db155fe2f2035fd8ab745fa1511e5f81a1c95f57bf115f543a115ef28c9d5ec709475e0501665ddd122b5d81b6995d557ca95d378f395d1b37b95cb9ad925cab9ecd5ca815a85c8581a55c6f06355c5e381e5bfa40e15bf0fa2a5bc0aead5b72c7095b2f385c5ae670115ae63bb05ab414e25a9addfb5a9269665a82492a5a6f4f0a
  | 7, 8 => 0x76658cb3760eb67b7603029975ae762f759330d27567283f754e146e746f70fc744c28c073fad5ba73f9fb9573f8dd7573a2ad45732c3d9a72cff3df722e46e5720d509e71f0a60171c4e78171bb6861719cff2c719afeef713c407e711d1cd770abd6ca708c04e070607915705a60a2705687a3705096567047e4447034ea246ff9f4c36fe36aab6f4ed3d16e93a4626e6c0d696e026f156df22b9e6de78ef06dc9ac696dbdcfcb6cf2899a6c3f69166c0ef7276bdbbe3f6bd7c96d6bc734426bc2002f6b9178b06b34f9f16b12ba756af45aa56a38353a6a09992e6983ba13694cec216888e9c76884795d68631a7e67f50e07679e922067479495672b654a
  | 7, 9 => 0x840071208395fa12836a57f883337b9382afd579828287ca82483f6781c1eef581a40185817b5ce48168d1ec80722047802d20f98022a2eb7fbbfeb07f480f877eff461e7eeebb767ebd748f7ea358697e738c597e36f1407e1cc0b37e1641fe7e0913087ded75287deab6337dbea5f77d76847c7d573e807d0d2faf7cff4c067cc503b47caee35a7c8e66227c674eb07c09507f7c06d0a07bf5e21c7bd4fcb57b3cfa317b205a2c7b0f8c157af6e92c7a33cbf27a07cc4679f31e1879a807f879945916796f77757923b56e78fb8b3078af36c17897571878756459786ac26e77f5cd54775bb92977376a22770df731770b5dba76ec3a3b76e2099a768628ac
  | 7, 10 => 0x91d10b01919a97cf9118706590faa97290c20f4b9079741d9063591e8f9ae3e38f4736618f1c361b8ebddac68eb62a0d8e756af48e0bc07a8df3f5888deb1aab8dc931fe8d4c72af8d2739828d25b3eb8d1a424e8ce6217b8cadea3e8c8f94688c4661908b9bc9e58b6612fc8b313f378abe55c88aa9e6148a891d6489f3052f89c0fb4e898c180c8973e9a489717e80896d434e88db1f0e887f83d58850a225884a06e7883da61f880948ff87629a46875cc5a7875bae1686d476138698f625868b433b867e3c67861c2e0f8612f9bc85caad4c85c8c0fd857f463f856969d585120b8f84b54a5f84931988847892e4845e76be84554d6184514fa8840328a0
  | 7, 11 => 0xa0033c269ff826e09ff356169fd19a899fac8b849f774de49f7181e09f62cb0c9f2dd7079ef5815a9e6b8d929e5a14da9e57715f9e5494c79e0341399dbfc3e49db3b2ca9d6834e89d577f529d4c36309d1992669d16f8909c60dd669c4501d19c1426b59bc9c8119bad09229b92527f9b6496b69b0d9c679a757b5a9a74c3bf9a53094c9a1ae87b9a16eac299ffa31e99d39a8b99baf1f6998c1a0099890587993a630598f0df7498c5d58398a357dc984822e497fff7a597bb0c79979656a297462e2196908a209687310e95c8b3d795b9ba5f9575994b950e31d494b4569093e0da4193dbdd189393c6f593577abc92addc80928f37499254013c91e919b9
  | 7, 12 => 0xac910fbfac82173dac65e7a8ac564c50ac2c6002ac1e029eac132a3dabe451f8abc4f88bab8d39dcab88b128ab74cbc3ab54532fab40e85faafa63baaaf7b587aaab4b85aa1d5a1ca9f54c86a9de97f6a9db4af4a9be5ca7a964a337a9472e0fa92d2baba8f8dfb4a8dc3fafa8bade5ba8984b13a75ba966a71f4004a7020d1da6eefa16a6988a60a681b707a67bea5ba626a7f1a62644baa6122c92a5fb676fa5df2d46a56f79faa5577d20a541c22ea4e4364da4dddfcfa497090fa48c7509a458f83ba3c7c2c5a3c6529da356fa03a3120dc9a30fcab5a2fe8bf2a2d4b0bba2c9a55ca2842a31a1ff4b3ca1bba7cca17419bfa16164ffa0c698b2a05b11ed
  | 7, 13 => 0xb89a4bd5b86b2b50b7abe818b78e6097b777c4cfb739b4d9b7103733b710088cb6d3c395b6b87180b6a0808bb684474bb5e996d6b5b8f130b5a4d64fb55bb435b54488cab5371cfab530286ab5179399b5049979b4ec0e2bb4c678f3b4acccbbb3c8953ab33107d2b32dd002b2e33d5cb2df2d80b2b73e45b2789a5bb2451aecb20a6775b1cfdef2b151df95b12b8a76b11cd10cb10fec96b0eb5c7fb0b93c27afe2b6a0afdf39f1afc067caafa095e0af7c2f46af78afc3af750a15af497b24af2ac814aef18a41ae996afaae5f719fae25113bae0157b3adf88a58ade9067cadcaebecadbefb81ad6842c3ad5428b2ad3a037dacd048b6acc4bd5cacbd1471
  | 7, 14 => 0xc6ac3bd8c67ed741c5eadf37c5c6048cc5bb06c0c59c36dbc56630fac55a2346c5330afec5321e52c522a6e1c506b13dc5049210c4243e39c3aba13ac39c7124c3246cf4c2cd0c77c2931cfdc24e5a2fc227ec9fc1ef4465c1e6d52bc1dcdf04c1d8c557c18604b2c17e92afc1609695c1322c55c11e067bc0f11e14c0c99b53c0ad224fbfee87bcbf9f4a40bf83f7c1bf57f4fcbf4c849dbf40bc43bf2d29afbf0d2c90bdab94d2bda6d551bd816734bd440736bd0e7074bcf52ed7bcb49530bc6486b8bc21c0afbbd7c7acbbc864ccbbc3745abb8b5491bace1b3bba9aa7d2ba92a23bba0d184db9b84eddb9b17a84b98d5ddfb951b987b9279b05b9012b50
  | 7, 15 => 0xd1b12bfdd17fd4a5d17678aed168923cd14c61b5d130158dd108534dd0f91e54d0e5cc5ed0dc7e4fd0cf9e62d0af28cfd0a0c5b1d0563805d045cd86d02cc86ad008803ecffb0964cfcca3fbcfb91ec9cf765337cf407144cf1008b0cf007eb0ce85770ace26e691ce26e2a9cdf4766dcdd1fc9ccdbe1c86cd88ff95cd88a925cd886acdcd4fab3ecd3d5fe9cd2dcdf1ccd5d24dcc9c318dcc88d239cc669e25cc63f5ddcc3ff22ccc32499bcc057ca9cbc5e90bcbaf31f0cb761153cb37e1d1cb308965cb214f4fca3cff01c9dbe0cfc952a32ec945605bc8c84686c8b0bf57c861f688c83e3575c813aa97c7acca24c7846e85c7778c84c6f2a4f0c6db6c58
  | 7, 16 => 0xdc3e8f5edc198727dc185a64dc16dd87dbb46fdbdb8b9fa6db8828b0db71c8ebdb6f244fdb6cb036db57c61adae8fa02da78f9f4da4d5151da222d67da117184d9c529f5d9a9e3e8d98405e5d9541a87d9521e35d92f797bd92b7bc2d8c49050d8b85eced8b84927d8b3a6c1d8ab8c6dd881a9b8d818a4a0d7d4e6b9d7a57b10d79fc674d7835ce7d74b9fccd72631afd723b091d71006a7d6e674d7d6cf9d79d6cee20ad69cd7bbd66a4724d654ba97d64c5e49d5fe0f03d5e9451cd5cab487d5be59ddd545c405d4fca1f7d43ee6d4d42cda16d40d082cd409145fd3e17c61d3c8e790d3c5372bd3b5ed70d39f0defd39afbadd3984e2ad2f06e18d28a48fc
  | 7, 17 => 0xeb7388ebeb6b3dcfeb477ce2eaec18d4eae39d92eab89a10ea993233ea2c7e8ae9d2a346e95de944e8bdf12de8b96856e825346ae7d97a98e7bf7392e776c717e73c13c8e6af0601e6311454e603d098e5bec2a4e5abbc3ae53031e4e4b06ecde4a4eb30e49e3efbe485ba91e4205b86e3fec1e6e3fe676ce331f3dee329c42fe2e37376e2e25028e2aa5bc4e243d4c0e2269ec9e20e9720e1e899f6e0f8803fe0942350e08e32fbe075f5ffe06867e6e05786c3e02fe6a6dfdd4bbcdfc005fcdfb58e84df4ebc90dee69a17dedfcd84decb2c63de81593ede50faa1de1a2cf5de096a95dd749ccbdd6ea5dadd4a099fdd1950dedd17d239dc8abbcedc71d6f2
  | 7, 18 => 0xf8a1eedff8876c37f874c9fbf86ff6def8604d8ef85763bff853768ff7fd7f57f7ba4c32f7aedcd5f7ae3510f78595cbf7610cd8f75ce064f6bee892f6be1b59f6ba9977f64e45d9f5ef83e5f5ef30d3f5c63c0bf55cc17ef523895df51b9b1bf4e6690cf4cd8230f4cad83af4c4b163f4959a9af48dc47df481db33f44badfaf3f494dff3e928d1f3d3eb8bf3634fc7f2c0dff5f256d183f25253aef25056e8f2426102f223f13bf1ee5b8bf1cc1a80f0c425b5f0804fb8efd70c9eef6f7f02ef199b4feefdf988eed09e48eeca92fdee9f484bee5ea42fee5c41c7ee587d50ee0f2c2aee0badebedb1d2a7ed328da2ed0991efec953893ec1a55b1eb9028f0
  | 7, 19 => 0xffe836c7ffb4eccaff7f6ccdff68985bff3d0c90ff27f417ff0e5f39feff169ffed01455fe9888c1fe932c9efe8e9fb3fe5d0d34fe172c6afdce2f63fd9b6b34fd97ee0efd3d5f87fd3cf676fd3b8b21fc792c06fbd5bd69fbc92630fb9fd784fb7b65c8fb5e3d05fb44f4a7fb3c0fc5fb1b8d44fb0291e7faec58acfac0a2e2fa88a085fa157eacfa06cc4ff9ff19d6f9ceb346f9c1622cf9b12052f9a492cff992519bf96935f7f968ac25f9573119f95093e6f905cab7f8e60afef8aa079b
  | 8, 0 => 0x13b0aa691398ef5013525e1413172ba7127e0843121250461203cd3d12034bf411f2fca411aa665d1134d98b10fb98ac10cf47f71088948f100673930fd78a7a0ebf39420e0815b50d82bce40d7d6c860ca67d530c96cc030c8c6ab90c6a0e1c0c5d09e50c51f0e90ab35a530a7b81a90a6e173a0a4627ff0a2c15650a1fa6d609de22d109d68ccf09c00ece09b19a350958a75709362f25090539cd07db97c8072f7f9a072b44210703f3cf06f8520306eb5efe06d864de05dedabf0542e9eb05133d1404c06354048b09aa0437229603b7b653039fa6b50335e21d02c61e3b02b2e7c0029f3d0302073845012c952501203cb50067243900274461002734cd
  | 8, 1 => 0x29488055292cd5a028f77bf628e43b1e283e128927dc96a02770017727335ae826e82b0126516308263c19f42629e4ba2603f20d25eb3ab625cf8ed2252c39f925050bbd24582c8423d4433c23c8f7f123771c9922cbe4a522a83ace224ab559216a7a5e20d53b2f20d44a152073dbac20413c611f6c42e51f598dcd1f233dd11f1de2f31ebe6d631e0615001dedaf2f1d6cc1251d29cf891cf51ab41cb620801b7a5e6c1b5837d81b23c1681afe2ed51a8a871e1a80a4a91a69146e19d9378519adf713194af0fa19056fde18f6971718d249fc17beeb92179e925315ecdf7b15c9f8f414e4c6381472a59a14577e26144d75e4143b447a13e03d4013b9b299
  | 8, 2 => 0x3c5548163c47a3c83c1a0eb13bef7fd43b6409d33b6203c23ac240543ab903833a5d6d8d3a3de66b3958a0f3394f0793392c4c5d38b598033804dfb937db8c59379bce5137839df33758d8c136c21e2336703f89362d840b360b2631357b3705351f28e73517af4534fd8f9434f2412834a6bbf3348ca9593415ef49340a2dc333fa8a6f331bd8e23271372f31caa44b31b11721316461b0315b8c383158e5f73157935130be633530ba657c2efb36e42eeb9d9e2ee480802ecb0af82eaf12402e5e87332e5ad0f42de250752d9c2f0a2d4e2c012d137bb42c6412602b7606152b61d0852b57d14a2b1fd4852adb030f2a7f57d22a4383fa2a03bd0c2993b03c
  | 8, 3 => 0x51b693ab5193eedc5169f3c25148bef55030d8994fd860234f67b15a4f3dc68f4f23b3f54ef8d9b44ea4dd984d625a1e4d5b0f1f4d2c78994c5c6bea4c3413564c197ce34beff0934bda97b44b7de22049d14abc4982a83a48c49ed0485d33564824f9f147aa8650479eb2bf475dbbe84747e7a84729fcca460f732745c4a49d457596384553225e455186bb454ab35b451c491b44fac76444e8ce4a44cc33124424224d43007ac44273a13c4210a9cf41f729fd416b83fa4129e34b40fbaa5140bb73743ff68f7c3fb6052e3f96d4a93f6bf1183ea9d6383e95daab3e8e344a3e70b6583dc259163d6e44253d5b38783d421e443ceb48163c82caf53c72e43a
  | 8, 4 => 0x689a8b93686b79bd67c3833566a00faf668492776633c4bb66337e2b65c297b665a9e55465a3f96a6589e6d0657e3cb1648b31c7642c250c63794d076256236e6252acaa61cbcfb861c4ca0961aab76f619d587e615fcb7161437d3a60de9ed75ffebdc45fe8db155fdbcaf95f42f66a5ec4e5225e76f40d5e10b92b5dfdfb1f5df314645d220a4f5cf92bd15ccd19515c09abb45b104e755ad63cb15abc8ed05ab1743c5a659f515a4f1bf45a3189ca595bcad858d9d41758afec95587c40115709eed656f6dacc56bc14ea5628883b5627727b54faa4b654b439e85464510053580fea52f4ce4052d9dbb352c74340528823fa52877815527b42665259d3f6
  | 8, 5 => 0x7bf5a68f7be06ce07b6994847b4f81ea7b0410d47a915ed17a72d5957a4a86af7a0189a879eac4a4796de2c778bbf1df7824a817781bbe8877a9b5ef7761408c775fe21d771805597703944876ce8273768084537656ba3b75ae762f75a33844757c98e9756a51b37506df3b7433b9e77432ac4a74202eff73f2d57473d65445739aba4d731551ac72b23c1771ed8a39702538917014b70e6ffb47d66fe334a96f96aa0c6efb5b9c6ecdba586ecbe70b6e9f6f316e99fac66def1a866ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ce1db266ccba2d86c3fb0cc6c2af9786c21c35c6bdfc9916bc50eb06aad1ab569f7689d6992b6f76990f250698745fb
  | 8, 6 => 0x92251e76916cbbed913ca0a890bff9e990bb5efa9089b001904481bd9016997d8f1371988d8d8c8c8d7050208d3fc2168cf9d90f8ca08ee28c2c63ac8c11d1b58b313f378af104c38addefd28abc432d8a59084f8a31c075891d8b7388f3d1a288d9bf08887fc317887d9a7e878f7c00873a7812869920c3867a87588679d8ee863e8dca8612f9bc85a5fba685618e7785096e7584cb225e848e733984554d61841082cd8379858d8338b34d8335bccb82912c538245fc6c81825f1681609163815e91d780bf2f29808328c380761e00805cdfa18059a2527f4e6f717ee8f9c37e66cd0b7e439ce07e29b6107e22d36f7dbe67387caee35a7c493b477c29ac4f
  | 8, 7 => 0xa787170ba7451c10a7325707a729c84aa6c36e48a69ea38aa641cd3da6132c8fa5e1048ba595d4a4a51d260fa5131d6fa4dddfcfa4c972f6a2dc573ea2bcd0bba22ad984a1798e48a1227608a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9f7083209f665d639f61e0849ed6f20d9e80c2f39e7fde839e57715f9ddc40279d7dd3be9d74f3089d4346a79c8471599b2729919af4a6149abe4f199a74c3bf9a6fb1559a24df759a1ae87b99f35381999d40fd99563c299953801d98a02c33988a940b9856c76d980b978697a08bf0973ed5bb971b78fa971576b396bfd52d95f617029575775e948b205493ef512a936e5d7d93584f5a924c0e4492271bc3
  | 8, 8 => 0xba09eb20b94a71c2b917cd8fb91526ddb88be143b873dd03b7f3667ab77b7096b777c4cfb7304f88b6e81122b6b87180b6ad522db655f301b5f3d32ab4e46663b4ca53c9b4c678f3b428e0a8b3a73663b36f1e86b359fd8cb34f9867b2eae545b2de2e72b2aee19fb270e6dfb21132e4b1b9b89cb1969067b1835a13b12b8a76b0ba412eafe6373aafb0dd90afb0ccd5af29480eae5f719fae320383adeac070adb40031ada8e087ad512624acd12ef0acade3f4ac905a35ac88f15aac857047ac6a2aeaac1e029eac0707d9abd1ae2faba938e9ab8d39dcab8343f3aaf8f363aaab0016aa83b7faaa2928b5aa048108a8b166afa8836763a81a4110a7a52599
  | 8, 9 => 0xd2093797d1866965d134612bd0a04b2ccfe6bf07cf7e006acf2a06eacee4c0d7ce88a557cdfdc547cd8669b3cd75390ecd6a2309cd3d5fe9cd1d64afcd1adb1fccaea0ebcb9ed109cb0bf4d2caada87dcaa8a944c9a9074bc95ae30ec93813c2c92832a7c8056c20c7d6cdfec78ef939c74fc98cc6d9260ec5d12534c5abd254c57678aac4c3a943c4724e40c3c94e1ec397ce49c35c2706c31a71ffc24a4dcbc2054b3fc1a239bcc1162fb5c01f313fc007f3c7bffa6377bf043721be9151c1be447e4cbe3cff8dbdab94d2bda79e73bd29a123bcfc50b1bceb6dddbcb08eaabca76cc7bc493651bac7e909ba7e2584ba6412eaba5dd02cba193071ba0fad65
  | 8, 10 => 0xe6c9add1e6b6c017e646e807e5b3348ae567925ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae24d3f82e1c2d238e1b418c1e0ad28e6e079795be02ff8c6e0197569dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfdbee33df333469df3041e7deea97d0ded08536de635fcdde2301cdde1a2cf5dd999779dd836026dd2676c2dcdb46dbdb9cc1d4da67937eda3bba91da117184d9997548d980a4dad92f797bd8a058a1d866e599d76b586dd7575791d744e4e4d7202886d64c5e49d6324223d6069045d57b2f68d5785759d54d50f2d4f48d21d4a1fb70d4950c5cd4029aa7d395ba5ad3261dd9d303e22ad2ef3c3dd220727d
  | 8, 11 => 0xffdc5800ff42f187ff27f417ff26a433ff1600c5fea82cddfe9888c1fe1aa226fd7c02acfcfd74c7fcd07d12fc53be82fc481500fbd7cab9fba678c4fb8c9ad2fa3b72c5f9305a69f855826cf7e6fda7f7e6f7f4f7705476f6ba45b7f5fca222f5d284e5f589f083f52ca743f4e5aef1f4a87c20f43ab31cf2d80fa1f2cdd8a2f2806609f2301733f1b3c92ff16dda4df1585dc2f1551f9cf0fa02bdf0c94cbff062e301f02010b5efd70c9eefced22eef463ff4eef0d408ee5c5056ee4e9137ec4d3744ec49cb77ec02065ceb9a0147eb6e52dfea35130de9ece1f0e9c11186e98d012ee955a311e90c618ae8083267e7b46f4b
  | 9, 0 => 0xf7e6f7f4f1b3c92fddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2be137c31b777c4cfb398956eac905a35aa83b7faa11191f4904481bd867a875885e9baae7be7163e6aa615616992b6f763e0daa35e7a48b85c4f4d0e5c19f3644d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe419d93785120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f000000000f0f0f0f000000000ffffffffecececec0000000000000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0a0a0a0a0f0f0f0f000000000ccccccccccccccccccccccccccccccccffffffffcccccccc0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000ffffffffa0a0a0a0ffffffffa0a0a0a000ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffff0000000000000000fffffffffffffffff0f0f0f000000000ffffffffcccccccccccccccccccccccc
  | 0, 2 => 0xf0f0f0f0a000a000f0f0f0f0a000a000ffffffff00000000ffffffff00000000ffff0000ffff0000f0f00000f0f00000ff00ff00ff00ff00f000f000f000f000ffffffffffffffffffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000
  | 0, 3 => 0xff00ff00ec00ec00ff00ff00ec00ec00e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0ff00ff00ee00ee00ee00ee00ee00ee00a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00000ffff0000ffff0000ffff0000ffffff00ff00ee00ee00ff00ff00cc00cc005f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f0000000000000000ffffffffffffffff
  | 0, 4 => 0xf0f0f0f1f1f1f1f0f0f0f0f1f1f1f1fff00ff0000ff00ffff00ff0000ff00fff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f000000000cccccccccccccccccccccccc00000000ffffffff00000000f0f0f0f000000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80ff00ff00ff00ff00ff00ff00ff00ff0
  | 0, 5 => 0xff00ff00ff00ff00ff00ff00aa00aa00f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0fff0fff0ffa0ffa0fff0fff0ffa0ffa0f000f000a000a000f000f000a000a0000f0f0f0fffffffff0f0f0f0ffffffffff0f0f0f0a0f0a0f0f0f0f0f0a0f0a0f0ff00ff00ee00ee00ff00ff0000000000a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f0
  | 0, 6 => 0xcccccccccccccccccc00cc00cc00cc00ff00ff00ff00ff00f000f000a000a000ff00ff00ff00ff00cc00cc00cc00cc0000000000ffffffff00000000ffffffffffff0000ffff0000f0f00000a0a00000cccccc00cccccc00cccccc00cccccc00aa00aa00aa00aa00aa00aa00aa00aa00ffffff00ffffff000000000000000000
  | 0, 7 => 0xf0f0f0f0e000e000f0f0f0f0e000e000a000a000a000a000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a00000000000000000ff00ff00aa00aa00ff00ff00aa00aa000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f
  | 0, 8 => 0xff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffff0000000000ffffff000000000033333333333333333333333333333333aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a00000000011111111ffffffffffffffffff00ff00ee00ee00ff00ff00ee00ee000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
  | 0, 9 => 0xf0f0f0f0f0f0f0f0000000000000000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fccccccccccccccccc0c0c0c0c0c0c0c00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fa0a0a0a0a0a0a0a0f0f0f0f0a0a0a0a0fffffffffcfcfcfc0000000000000000ffffffffeeeeeeee0000000000000000
  | 0, 10 => 0xf0f0f0f5f5f5f5f0f0f0f0ffffffffff0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f000f0f0f000f0f0f000f0f0f000ff00ff00ee00ee00cc00cc00cc00cc00ffffffffeeeeeeeeffffffff00000000ffffffffe0e0e0e0ffffffffe0e0e0e0ffffffff00000000aaaaaaaa0000000000000000ffffffff0f0f0f0fffffffff
  | 0, 11 => 0xffff0000cccc0000ffff0000cccc0000cccccccccccccccccccccccc88888888ffffffffaaaaaaaa0000000000000000ffff0000eeee0000ffff0000eeee0000ffffffffa0a0a0a00000000000000000f0f0f0a0a0a0a0a0f0f0f0a0a0a0a0a0ffffff00ffffff00ffff0000ffff0000ee00ee00ee00ee00ee00ee00ee00ee00
  | 0, 12 => 0xff00ff00ff00ff000000000000000000f0f0f0f0e0e0e0e0f0f0f0f000000000ececececececececececececececececf0f0e0e0a0a0a0a0f0f0e0e0a0a0a0a0eeeeeeeeeeeeeeee0000000000000000ffffffffaaaaaaaaffffffff00000000ffff0000ffff0000ffff0000aaaa0000ffffffffeecceecc0000000000000000
  | 0, 13 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ffffffffa0a0a0a0f0f0f0f0a0a0a0a0fcfcfcfcfcfcfcfc0000000000000000ffffff00ffffff00ffffcc00ffffcc00aa00aa00aa00aa008800880088008800ffffffffee00ee00ffffffffee00ee00ff00ff0000000000ff00ff0000000000ffffffffffffffffff00ff00ff00ff00
  | 0, 14 => 0xf0f0f0f0e0c0e0c0f0f0f0f0e0c0e0c0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0ffffffffa8a8a8a8ffffffffa8a8a8a8ff00ff00ff00ff0000ff00ff00ff00ff000000005f5f5f5f000000005f5f5f5fffffffffccccccccffffffffcccccccc0f0f0f0f5fff5fff0f0f0f0f5fff5fff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0
  | 0, 15 => 0xffffff00ffffff00ffffff00ffffff00ccccccccccccccccc0c0c0c080808080ffffffff0000000000000000ffffffffeeeeeeeeeeeeeeeeccccccccccccccccffffffffececececffffffffececececffffffffff00ff00ffffffffff00ff00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0
  | 1, 0 => 0xffffffffeeeeeeeeeeeeeeeeeeeeeeeeffffcccc00000000ffffcccc00000000ffffffffeeeeeeeeffffffffeeeeeeeefffffffffffffffff0f0f0f0f0f0f0f000ff00ff11ff11ff00ff00ff11ff11ff00ff00ffff00ff0000ff00ffff00ff00ffffffffa0a0a0a0a0a0a0a0a0a0a0a0f0f0f000a0a0a000f0f0f000a0a0a000
  | 1, 1 => 0xafafafafafafafafafafafafafafafaf00000000550055000000000055005500ff00ff00aa00aa00aa00aa00aa00aa00faf0faf0aa00aa00faf0faf0aa00aa00cfcfcfcfcccccccccfcfcfcfcccccccc55005500550055000000000000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffaaaaaaaaffffffffaaaaaaaa
  | 1, 2 => 0xfff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000ffffffffaaffaaffffffffffaaffaaffffffffaaffffffaa0000000000000000fafafafaaaaaaaaa0000000000000000fffff0f0ffffa0a0fffff0f0ffffa0a0afaaafaaafaaafaaafaaafaaafaaafaaffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 1, 3 => 0xefefefefefefefefefefefefefefefef11001100110011001100110011001100aa00aa00aa00aa000000000000000000aaaaaaaaafafafafaaaaaaaaafafafaffffffafaaaaaaaaafffffafaaaaaaaaaaa00aa00aa00aa00ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | 1, 4 => 0xfffffffff000f000fffffffff000f000ffffffffaa00aa00aa00aa00aa00aa00555055505550555055505550555055500000ffff0000cccc0000ffff0000ccccccccccccccccccccccccccccffffffff0000000055555555000000005555555500ff00ff55ff55ff00ff00ff55ff55fff0f0f0f0f0f0f000f0f0f0f0f0f0f000
  | 1, 5 => 0xfffffffff0f0f0f00000000000000000fffffffff0f0f0f0fffffffff0f0f0f0aa00aa00aa00aa00a000a000a000a00000000000aaaaaaaa00000000aaaaaaaaff00ff00cc00cc00ff00ff00cc00cc000000000055555555ffffffffffffffff00000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffff
  | 1, 6 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffaaaaffffaaaaffffaaaaffffaaaaafafafafafafafaf0000000000000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaa55555555555555555555555555555555aaaaaaaaaaaaaaaaffffffffffffffffff00ff00ff00ff00ff000000ff000000
  | 1, 7 => 0xffffffffeeeeeeeeccccccccccccccccfafafafaaaaaaaaafafafafaaaaaaaaae0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c00f0f0f0f0f0f0f0f0f0f0f0f0000000050505050505050500000000000000000aaaaaaaaaaaaaaaa0000000000000000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ffff0000ffffff00ffff0000ffffff00
  | 1, 8 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffffffaaaaaaaaffaaffaaaaaaaaaafefefefeeeeeeeeefefefefeeeeeeeeef0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffcc00000000ffffffcc00000000ffffffffeeeeeeeeffffffffcccccccc
  | 1, 9 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a000000000fffffffffffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaaffaaffaaffaaffaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeee00ee00ee00ee001f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1fffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8888888888888888
  | 1, 10 => 0xffaaffaaaaaaaaaaff00ff0000000000ff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000aaffaaffaaffaaff00ff00ff00ff00fff0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0fcfcfcfca8a8a8a8fcfcfcfca8a8a8a8eecceecceecceecceecceecceecceeccfafafafaeaeaeaeafafafafaeaeaeaea
  | 1, 11 => 0xf0f0f0f0f0f0f0f0ffffffffffffffffffffccccffffccccffffccccffffcccceeeeee00eeeeee00eeeeee00eeeeee00aaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0af0f0f0f0f000f000f0f0f0f0f000f000aa88aa88aa88aa88aa88aa88aa88aa88
  | 1, 12 => 0xaaffaaffaaffaaffaaffaaffaaffaaff55555555505050505555555550505050000000ff000000ffffffffffffffffff05050505555555550505050555555555f0fff0fff0fff0fff0f0f0f0f0f0f0f0ffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 1, 13 => 0xf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0000000000000000000ff00ff00ff00ff33333333333333333030303030303030ffeeffeeeeeeeeeeffeeffeeeeeeeeeeffaaffaaeeaaeeaaffaaffaaeeaaeeaaaf00af00af00af00af00af00af00af0055005500550055005500550055005500aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 1, 14 => 0xaaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500ffffffffeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000fffff000fffff000ffff0000ffff0000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a050505050505050505050505050505050ffffff00ffff0000ffff0000ffff0000
  | 1, 15 => 0xffffffffaaaaaaaaf0f0f0f0a0a0a0a0eeeeeeeeeeeeeeeeffffffffffffffffffffffff11111111ffffffff11111111e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0ddccddccddccddccddccddccddccddccffffffffaa00aa00ffffffffaa00aa00eeeeeeee00000000eeeeeeee0000000055555555555555555500550055005500
  | 2, 0 => 0xf0f0f0f0f000f000f0f0f0f000000000ffffffff50505050ffffffff50505050ffff0f00ffff0f00ffff0f00ffff0f00eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e000ff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaaffffccffcccccccccccccccccccccccccc000000000f0f0f0f0f0f0f0f0f0f0f0f
  | 2, 1 => 0xa0a0a000a0a0a000a0a0a000a0a0a000aaffaaffaaffaaff0000000000000000a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aaffaaffaaffaaffffffffffffffffffffffffff55005500ffffffff55005500ffffffaaaaaaaaaaffffffaaaaaaaaaaf0f0f0f0f0f00000f0f0f0f0f0f00000eeffeeffeeffeeffeeffeeffeeffeeff
  | 2, 2 => 0xffffffffaaaaaaaafafafafaaaaaaaaafa00fa00aa00aa00fa00fa00aa00aa00ffaaffaa00000000ffaaffaa00000000fffffff000000000fffffff00000000011111111111111111111111111111111aaaaaaaaaaaaaaaaffaaffaaffaaffaaffffffffaa00aa00000000000000000000000000555555555555555555555555
  | 2, 3 => 0xffffffffffffffffffff0000ffff0000fff0fff0fff0fff0f0f0f0f0f0f0f0f000000000111111110000000011111111a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaafcfcfcfcececececfcfcfcfcececececff00ff00ff00ff00f000f00000000000ffffffffffaaffaaffffffffffaaffaaffffffffaaaaaaaaffffffffffffffff
  | 2, 4 => 0xaaaaafafaaaaafafaaaaafafaaaaafaf00ff00ffffffffff00ff00ffffffffff33333300333333003333330033333300f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f055555555555555550000000000000000ff00ff00fc00fc00ff00ff00fc00fc00ffffff00aaaaaa00ffffff00aaaaaa00fffffffffcfcfcfcfffffffffcfcfcfc
  | 2, 5 => 0xfff0fff0ff00ff00fff0fff0ff00ff00a0a0a0a0a000a000a0a0a0a0a000a000a0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffff00cc00ff00cc00ff00cc00ff00cc00eeeeeeeeeeeeeeeeeeee0000eeee0000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0afafafafafafafafaaaaaaaaaaaaaaaaccffccffccccccccccffccffcccccccc
  | 2, 6 => 0xaa00aa00aa00aa00ff00ff00ff00ff00f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0ff00ff00aa00aa000000000000000000ffeeffeeaaaaaaaaffeeffeeaaaaaaaadcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc0fff0fff0fff0fff0fff0fff0fff0fffff00ff00ff00ff00ee00ee00ee00ee00eeeeeeeeee00ee00eeeeeeeeee00ee00
  | 2, 7 => 0xcc00cc00cccccccccc00cc00ccccccccf0f0f0f0f0f0f0f0f0f0f000f0f0f0001313131313131313131313131313131355555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaae000e000e000e000e000e000e000e000fffffffffffffffff000f000f000f000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 2, 8 => 0xaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffcfcfcfccccccccccccccccccccccccc00000000f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffffaaaaaaaaaaaaaaaa00aa00aa00aa00aaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ccccccccccccccccccffccffccffccff
  | 2, 9 => 0xff00ff00aa00aa00ff00ff0000000000f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00cccccccceeeeeeeecccccccceeeeeeeefffffffff0f0f0f0ffffffff0000000011111111111111110000000000000000aa00aa00aa00aa00aa00aa0000000000
  | 2, 10 => 0xfffafffaaaaaaaaafffafffaaaaaaaaaffffffffffffffffccccccccccccccccaf0faf0faf0faf0faf0faf0faf0faf0fffffffffaaaaaaaacccccccc8888888800ff00ff00ff00ff00ff00ffffffffff0f0f0fff0f0f0fff0f0f0fff0f0f0fff10101010101010101010101010101010aaaaaa00aaaaaa000000000000000000
  | 2, 11 => 0xf0f0f0f0fffffffff0f0f0f0ffffffffafafafafafafafafffffffffffffffffffff0000ffff3333ffff0000ffff3333ffffffffaaaaaaaaff00ff00aa00aa00ffaaffaaaaaaaaaa000000000000000033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 2, 12 => 0xaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffffffffffccffffffcc0000000000000000ffffffffffffffff000000ff000000ffffffffff000000ffffffffff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000ff00ff00ff00ff00ff33ff33ff33ff33
  | 2, 13 => 0xffccffccaa88aa88ffccffccaa88aa88f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ec00ec00ec00ec00ec00ec00ec00ec000f0f0f0f0f000f000f0f0f0f0f000f00eeeeeeeeeeeeeeeeeeeeeeee00000000ccccccccddddddddccccccccddddddddffccffccffccffccffccffccffccffccffff0000ffff0000ffff0f0fffff0f0f
  | 2, 14 => 0xfffff0f0fffff0f0fffff0f0fffff0f0f000f000f000f000f0f0f0f0f0f0f0f0ff00ff00a000a000ff00ff00a000a0000f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa
  | 2, 15 => 0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaffffffffafafafafffffffffafafafafa000a000a000a000a000a000a000a000afafafafafafafaf0f0f0f0f0f0f0f0f11111111111111113333333333333333fefefefefefefefefefefefefefefefeee00ee00ee00ee00cc00cc00cc00cc00ffccffcceecceeccffccffcceecceecc
  | 3, 0 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0afefefefeaaaaaaaafefefefeaaaaaaaaffffffff00000000fffff0f000000000eee0eee0eee0eee0eee0eee0eee0eee000000000aaaaaaaa0000000000000000ecececececececec000000000000000000000000ffffffff00000000f0f0f0f0ff00ff00ff00ff00ff00ff00cc00cc00
  | 3, 1 => 0xfffff0f0aaaaa0a0fffff0f0aaaaa0a000000000505050500000000050505050ffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffffffffffaaaaffffffffffffaaaaeeeeeeeee0e0e0e0eeeeeeeee0e0e0e0aafaaafaaafaaafaaafaaafaaafaaafa00000000555555550000000000000000fafafafafafafafafafafafafafafafa
  | 3, 2 => 0x5544554455445544554455445544554455555555555555555050505050505050fffffffffcfcfcfcf0f0f0f0f0f0f0f0ffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0ffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0
  | 3, 3 => 0xff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00000000000000000000000055ff55ff0000000055ff55ffe0e0e0e0e0e0e0e0000000000000000000000000ffffff0000000000ffffff00
  | 3, 4 => 0xffffffff00000000ffffcccc00000000a0a0a0a0a0a0a0a0a0a0a0a000000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00eecceecceecceecc0000000000000000fff0fff0aaa0aaa0fff0fff0aaa0aaa0ffffffffffffffffeeeeeeeeeeeeeeee000000ff000000ff0000ffff0000ffff
  | 3, 5 => 0xf000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffff88888888aaaaaaaa88888888aaaaaaaaffffffff00000000fafafafa00000000ffffffffccccccccffffccccccccccccfffffffffafafafafffffffffafafafa500050005000500050005000500050001111111111111111ffffffffffffffff
  | 3, 6 => 0xffffffff00000000fff0fff000000000ffffffff00000000fcfcfcfc00000000000000ffffffffff000000ffffffffffffffffffffff0000ffffffffffff000000000000eeeeeeee00000000eeeeeeeeaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffaa00000000ffffffaa00000000ffffffffff00ff00ffffffff00000000
  | 3, 7 => 0x550055555555550055005555555555ffffffffaaaaaaaaffff0000aaaa0000fafafafa00000000fafafafa00000000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000aaaa0000aaaaaaaaaaaa0000aaaaaaaa000000005555555500000000ffffffffaaaaaa00aaaaaa00aaaa0000aaaa0000
  | 3, 8 => 0xffffffffeecceeccffffffffeecceeccff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000a0a0a0a0a0a0a0a00000000000000000
  | 3, 9 => 0xffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffff000000000000000000ffffffffaaaaaaaaffffaaaaaaaaaaaa11ff11ff11ff11ff11ff11ff11ff11ffaabbaabbaabbaabbaabbaabbaabbaabbfff0fff0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0
  | 3, 10 => 0xff000000ff000000ff000000ff0000000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ffff00ffffff00ffffff00ffffff00ffffffffff55555555ffffffff0000000000ff00ff00ff00ff00cc00cc00cc00cc11331133113311331133113311331133ffffffffffffffffff00ff0000000000
  | 3, 11 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c000000000f0f0f0f000000000f0f0f0f0ee00ee00ee00ee000000000000000000ffff000000ff0000ffff000000ff0000aaaaaaaaaaaaaaaaaaaaaaaaffffffff555550505555505055555050555550505454545454545454545454545454545433333333333333333333333300000000
  | 3, 12 => 0xf0ff0000f0ff0000f0ff0000f0ff0000aaaaaaaaaaaaaaaaafafafafafafafafff00ff00ff00ff00fa00fa00fa00fa00faaafaaaaaaaaaaafaaafaaaaaaaaaaa0000000000ff00ff0000000000ff00ffafffafffafffafffafffafffafffafffabababababababababababababababab0f0f0f0f0fff0fff0f0f0f0f0fff0fff
  | 3, 13 => 0xff00ff0000000000ff00ff00000000aa00aa00aaaaaaaaaa00aa00aaaaaaaaddddddddddddddddcccccccccccccccc0000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a00000000333333333333333333333333eeeee0e0eeeee0e0eeeee0e0eeeee0e0
  | 3, 14 => 0xff00ff0000000000ff00ff00fafafafaaaaaaaaaf0f0f0f000000000c0c0c0c0ccccccccc0c0c0c0ccccccccf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaaffffffff00ff00ffffffffff00ff00ff
  | 3, 15 => 0xffeeffeeffeeffeeffeeffeeffeeffee55555500555555005555550055555500fafafafaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000cccccccc00000000aaaaaaaaaaffaaffaaaaaaaaaaffaafff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00f0f0f0f0f0f0f0f0000000000000000ff00ff00ffffffffff00ff00ffffffff
  | 4, 0 => 0xf0f0f0f0f0f0f0f0f0f00000f0f0000000003333000033330000333300003333ccccccccffffffffccccccccffffffff00ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff33ff33ff33ff33ffffffffff00000000ffffffffffffffff0000000000000000ffffffff0000000055555555555555555555000055550000
  | 4, 1 => 0x5555555555555555ffffffccffffffccffffffccffffffccccccccccccccccccffffffffffffffff00000000000000000000ffff0000fffffffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfcccffffffff00000000ff00ff0000000000f0f0f0f0f0f0f0f0f000f000f000f000
  | 4, 2 => 0x333333330000000033333333ffffffffffffffffffffaaaaffffaaaafffff000fffff000fffff000fffff000aaaaaaaaffffffffaaaaaaaafffffffffaaafaaafaaafaaafaaafaaafaaafaaaffaaffaaffaaffaa0000000000000000ffffffffffff00000000000000000000ffccffccffccffcc0000000000000000
  | 4, 3 => 0xffffff00ffff0000ffffff00ffff0000ffffccccffffcccc0000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ff00ff00ff00ff00aa00aa00aa00aa00fff0fff0f0f0f0f0fff0fff0f0f0f0f000000f0f00000f0f00000f0f00000f0fffffffaaffffffaaffffffaaffffffaaffff0000ffff0000ffffffffffffffff
  | 4, 4 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f000f000f000f0000000000000000000ffffffffffccffccffffffffffccffcccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffff0fff0fffffffffff0fff0f000f00000000000f000f00000000000fff0fff0fff0fff0ff00ff00ff00ff00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 4, 5 => 0xff00f000ff00f000ff00f000ff00f000ffffffffff00ff000000000000000000ccffccffccffccffccffccffccffccfffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505000000000000ffff000000000000fffffffffffffffffffffafafafafafafafa
  | 4, 6 => 0xfffffcfcfffffcfcfffffcfcfffffcfcffff0f0fffff0f0fffff0f0fffff0f0fffffeeeeffffeeeeffffeeeeffffeeeefffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfccccccccc0303030303030303030303030303030300000000000000003333333333333333
  | 4, 7 => 0xffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc0000000000550055005500550055005500550055ffffffffffffffffffaaffaaffaaffaafff0fff000000000fff0fff00000000000330033003300330033003300330033
  | 4, 8 => 0xfcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccfafafafafafafafa0000000000000000fcfcfcfc00000000fcfcfcfc00000000fffff0f000000000fffff0f000000000fffffafafffffafafffffafafffffafa
  | 4, 9 => 0xfffffffffffffffffffff0f0fffff0f0ffff0000ffffffffffff0000ffffffffffffffff00000000ffff000000000000ff00ff00f000f000ff00ff00f000f000fafafafafafafafaaaaaaaaaaaaaaaaafffffff0fffffff0fffffff0fffffff0fa00fa00fa00fa00fa00fa00fa00fa00fff0fff0fff0fff00000000000000000
  | 4, 10 => 0xff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffff0000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0f0f0f0000000000000000000000000
  | 4, 11 => 0xffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffafffafffafffafffafffafffafffafffff0f0fffff0f00000000000000000fc00fc00fc00fc00fc00fc00fc00fc00ff00ff00ff000000ff00ff00ff000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10030080802940400c09020075010030180101540400c02004005
  | 6, 0, 0 => 0x60160100309401601003090230380d601003088010840a6058040040e0800a60580407c0f0040a60580400c1e0040a60580403c1d0040a60601600c1c0041b6058040680f0040a60601601003004196060160100305c01601003008010280d6058150500101c0a604c0400c120200e60441003c010380d6030040180102c0a6
  | 6, 0, 1 => 0xc250041b0d00a605803094330040a60580403c320c4306058040bc250040a6058030b80106c0a600c220040706c0a6058040b42c0040a604c0400c250040d60300400c010ac0a6058040a80102c0a6058040a40f0040a60580400c280040a60580400c0109c0a60580400c020040a60102603c010380a60600c01003018016
  | 6, 0, 2 => 0x10220500101c0a6010030b8010d00a6108160100303c016060160104103c016010030040e1000a60580400c3f0040a606016010030f80160f416010030f00160580400c3b0043a6058040e40f0c80a60580400c010e00a60600400c1c0043460580400c0f0040560580400c250dc0a605804094360040a605804094010d40a6
  | 6, 0, 3 => 0x5804134010380a60580303c0106c486058030544c01c0a60580400c0112c4860580305c0106c0a6058040944402c0a60580400c250200a606016010031280160100301801038496058040700102c0a60580400c0f0204860580411c0f0040e601003118010380a61140400c250040a60580400c1c1100a6010030880110c0a6
  | 6, 0, 4 => 0xc220540101c0a60580400c560040a60580400c021100a605804154010c430606016010250040b606016010030944460580403c011500a6060160100307001614c0400c0f0040d61480400c060040a601003094011440a601003004071400a6010030884c0384f6030030180106c0a6058030940106c0a61380400c0f0040e6
  | 6, 0, 5 => 0x58041040112c0a601003094010d00a60580400c0f1785d60585c00c2e0040a60100303c010d048601003018010285b60580403c580043060580400c2e0040a61140400c5a0040a6010030880101c0a60100305c010d00a60585903c580040a60580400c2e0044861140403c320c40a6058040080102c0a60580400c0115c0a6
  | 6, 0, 6 => 0x1880400c0f0200a601003090010380060586100c250040a6010030884c01c0a60580400c0f004606058040e40f004306058040043802c0a606016010030080160580403c35038006058590e40f0040a60585f00c2e0040a60580400c440e00a60584103c0106c0a605804094140040a6060160100307801601003090080380a6
  | 6, 0, 7 => 0x5803094150040a6058030700106c0a60580400c250c80a60586c03c011ac0a61a8041a40f0040a60580400c010640a6058041a0250046760580400c170040a60580400c660040a60104103c010d00a601003088650040a60580400c640040a606016010030043860580400c251780a6058041042e0040a60580400c0f020636
  | 6, 0, 8 => 0x580400c011c40a60580400c700040e60580403c1d0200a606016010030704460585c00c250040a61880400c0f004006058250040b06c0a6058030546f0040a60580400c6e0040a60585c00c0f0044860300400c060040a60580400c250040a6058030944406c0a60580400c0f0044860580400c2500448601003088010386d6
  | 6, 0, 9 => 0x300400c220040a6058040b80102c0a601003070010d00a6010220040702c0a601003088011d80a61140403c010c43060601600c250041b601003088071100a61140403c580040a61d40400c060040a60585f00c250040a60580403c010387460585f00c0f00448601003018011cc0a6060160101c0040b61c80400c020040a6
  | 6, 0, 10 => 0x580400c0f08c5d605815050010384f60586c03c010c40a6058041040f0040a60580400c0103879605804104250040a60580400c780040a60580400c3e0040a6058041040f004486010250040b0d00a6010030240101c0d60580400c770040a60580400c251300a60580400c2a0040a601003094440d00a6058030080106c0a6
  | 6, 0, 11 => 0x1003094220040a60600400c250043460100303c090200e60585f1040f0040a60580400c251f80a60100303c010387d6058030043806c0a60580400c0f1f000606016010030b80160600400c220040761ec0400c060040a60581100c250040a60585c1040f0040a60580400c5a0040a606016010031580161e8041a4250040a6
  | 6, 0, 12 => 0x10030180801c0a60580400c1c0040a60580403c0120c0a60585900c250040a60580400c2508c0a60580405c0102c0a605804040250040a60580400c171100a6010030886f0040a60100f0040e2080a601003008010d00a601003018012040a60580400c4a0040a60580400c800040a6010031b8220040a60587f010170040a6
  | 6, 0, 13 => 0x58040940102c0a601003004380d00a60300400c061100a60580403c0102c4860580400c251100a60580400c25004306
  | 7, 0, 0 => 0x880580403c010d40a7000180580400c0f0700170007a0106903c0101c0a7000161640f0040e02c0a70000403c140040e0d00a7000160100f08c0e02c0a7000160100f0c44402c0a70001600c0f054890040a7000160100303c080c40a70008800c0f0041b0d00a7000160100303c870040a7000722180400c0f0380a7000850580400c0112c0a700016010032100e1104f7000130440303c010380d70001600c0f1bc0106c0a7
  | 7, 0, 1 => 0x16010840040e02c4f7000160109000c0f1100a70001600c0f0048f06c0a7000160100303c012380a700016010032104c01c0a7000180100303c220040e7000880580400c0f0dc0a7000160100303c012340a700016010032300f0040a7000160100303c0e110307000160100322c0e12c0a7000160100303c89004487000160100303c010288a700016010680040e12c67700016010890044b02c0a7000160100f0044302c0a7
  | 7, 0, 2 => 0x1601003090012640a70001600c150040e12c0a7000160100303c080380a7000160100f0040e02c307000850580303c0106c0a70000400c0f004980d00a700016010972580e1100a70001601003094890040a7000160103903c01028677000950580400c0f0040a700016010030c80e12c0a7000160100303c01038947000160100303c010289370000400c0f1f0010d00a7000162480400c250040a7000160100303c012440a7
  | 7, 0, 3 => 0x720580400c0f0044870001600c0e1104b06c0a7000160100f0040b0286370001601003280010380a7000160100327c0112c0a7000160100303c012780a7000180587f0100f004317000161640303c010289d7000160100303c012700a7000161a00f0040e06c6770001603c890040b06c0a7000160109003c0102c0a7000620580400c0f1100a70001626c0400c0f0040a70009a060160100303c017000180580400c240040e7
  | 7, 0, 4 => 0xa80580400c840040e700016010030e40f1100a70000400c06004070280d7000a701003018010380a7000180580400c3c00407700016010030040e12c0a7000160100303c012980a7000620580403c0102c0a7000160100303c012940a70001600c0f0040e2900a7000160100303ca30380a7000161700303c890040a700016010030044b2880a70007a058040e40f0040a7000880580400c010e00a7000160100303c012840a7
  | 7, 0, 5 => 0x400c0f0880101c0a7000160103903c0102c0a7000180100303c0101c347000160100321001038af70001301003090010380d7000ae01003018890040a70001600c0f0041b2880a7000160100f050012b40a7000180580400c0f004ac700016010ab03c010c40a7000180580400c550040e7000180580400c120040e7000aa0580400c0f0040a7000160040e12c0b06c0a70001601003004072a40a7000720580400c250040a7
  | 7, 0, 6 => 0x180580400c0f110ba7000880580400cb90040a700018058040400f0040e7000b800c0f0040e0d00a7000160101003c012640a700016010b70040e2d80a7000162d40400c250040a7000160100303c01028b47000160100303c012cc0a7000130100303c012c80d7000180580400c0f160017000b10580400c0f0040a7000160100303c2e0040a70001600c250040e06c0a70001601003210650040a7000161fcb003c010380a7
  | 7, 0, 7 => 0x180580400c0f004437000c10100303c010380a7000180585900c0f0040e7000180580400c0f08c0e7000180580400c0f0c4447000c00580400c0f0040a7000160100303cbf0040a7000160100303c232640a70001301003048010380d70000400cbe03c010d00a7000160100303cbd0040a70000400c012c84b0d00a700016010030040e2f00a700000060160100309401600016010030900101c0a7000160100303c01028bb7
  | 7, 0, 8 => 0x1601003094013240a70000400c0f004c80d00a70001601003004c712c0a7000450100303c013180a7000000580400c020040a600016010c500c0f0040a700016010033100f0040a7000180580400c1c0040e70000400c0f094010d00a7000160100330c010380a7000160100303c01000ba7000180580403c0102cba700016010030040e3080a70000400c0f004340285d700016010030ec250040a7000180580400c890044b7
  | 7, 0, 9 => 0x16010033400f0040a7000880580400ccf0040a7000ce04c0400c0f0040e70001617c030040e12c0a70000400ccd088010380a70001601003210010386d70000303c012c81b0d00a70000400c840880101c0a700016010031540101c0a7000ae00c060040e06c0a700016010030480101c0a7000160100f004cc02c0a70000400c0112c342b00a7000180580403c010c40b7000160100303ccb0040a7000160100303c013280a7
  | 7, 0, 10 => 0x180580425c960040e7000d50100303c010380a7000180580400c0f0046370000400c0f1bc010d00a7000160100f004d402c0a7000160100303c372c80a7000180580303c890041b700018058042400303c017000880580400cd30040a7000850580400c2e0040a7000130101003c010380d7000160106800c250040a700016010033480f0040a7000160100f004352c80a70000400c0f344010d00a7000160100303c991100a7
  | 7, 0, 11 => 0xdb0580400c0f0040a70001601003004da12c0a700018058030040e12c1b70000400c0f018080380a70000400c0f0048f0d00a7000881140400c0f0040a7000160101003c0101c0a700018188160100303c017000880580400cd90040a70000303c0106c342b00a7000180580403c010380b7000160100f004d802c0a7000130100303c230380d7000160100335c0f0040a7000160100f0049902c0a700016010d603c010380a7
  | 7, 0, 12 => 0x403c890040b0d00a7000180580400c3903c0170001601003004c612c0a70007a01069364010380a7000620580400c020040a7000df0580400c3c0040e700016010030042112c0a7000163780400c250040a7000130100303c0e1100d7000160100303cdd0040a700016010033700f0040a7000850100303c010d00a7000161640303c0101c0a7000160100303c2301c0a7000b106016010030044b7000180580400c1c0040a7
  | 7, 0, 13 => 0xb10601600c0f0041b7000160100303c0101c3070000400c0f0c80e0d00a7000130100f0040e02c0d7000880580403c4402c0a7000880580400c0f0200a7000160100303c010283a700016010030b8010380a7000160100f0dc0e0286770001601003094010283a7000180580400c0f004e170000400c0e1104b0d00a70001601003004e012c0a700016010032100101c4f7000720580403c350380a7000041a00f0040e0d0677
  | 7, 0, 14 => 0x160100303c013a80a7000160100303ce91100a7000160100303c4c3a00a70007a0106903c890040a7000160100303ce71100a7000160100303c013980a700016010972580101c0a7000160100f05001028ba7000040040e12c0b0d00a7000e50580400c0f0040e7000160100303c013900a700016010e30040e02c0a70000303c150040e0d00a7000160104103c890040a700016010031300e12c0a700016010e203c580040a7
  | 7, 0, 15 => 0x160440303c890040a70001600c0f1300e06c0a700016010033bc890040a7000000580400c010e00a6000160100f0040e3b86770000400c250040e0d00a70000c0580400c250040a70001603c15050010380a7000160100303c0e3b40a7000160100f050010c40a70000400c0f004342880a7000880580400c0112c0a700016010ec00c0f0040a70003d0580400c0f0040a70000303c0e1101b0d00a700016010eb00c0f0040a7
  | 7, 1, 0 => 0x1601003004f412c0a70001601003210071100a7000530580400c0f0040a7000160100f050010380a7000160100f0dc0e02c0a7000163cc0303c010380a700088058030940106c0a70007a010690040e12c0a700016010033c8010380a700072058041040f0040a70000f0040e02c1b0d00a7000160100303cf11100a7000160100f004e902c0a7000163c00303c010380a7000160100f004e702c0a70001600c0101c4b06c0a7
  | 7, 1, 1 => 0x7a1a40f0040e06c0a700016010840040702c0a70007201003090010380a700016010030880101c0a7000160100303cfb0040a7000fa0580400c0112c0a7000850100303cf90040a700016044030040e12c0a7000160100303c013e00a7000180580400c0f004d87000161fcde03c010c40a7000160100303c013dc0a7000180580400c0f004997000160100303c013d80a7000160100303c013d40a7000160100f004f102c0a7
  | 7, 1, 2 => 0x400c0f004c70d00a7000160100303cff0040a700016010e20e40f0040a7000fe060160100303c017000fd0580400c0f0040a7000160100303c013f00a7000450100303c012c80a70000400c0f088890040a7000fa0580303c0106c0a7000180100303c890043470001601003364012c80a70007f1140403c010c40a70000c0580400c840040a7000ae0580400c250040a7000160100303c011cc0a7000880100303c011440a7
  | 7, 1, 3 => 0x160100303d040040a7000160100f0040e40c0a700018220160100f0040b7000160100303c014080a70000400c220040e12c0a7000160100303c170040a700018010030040e12c347000160100303d010380a700016010030040e4000a70004501003154010380a70001601003090890040a70005f00c0f0040e0d00a70001601003094010d00a7000161fc04364010380a700018220160100303c447000130100303c012640d7
  | 7, 1, 4 => 0x160100303c014340a7000180580400c0f004e970001601003048890040a70010c0580400c0f0040a70010b0580400c0f0040a7000180580400c0f004e77000164280400c0f0040a700016010034240101c0a7000160100303d080040a70000400c0f088013a00a70000400c060040e028af7000160100341c010380a7000160100f2c84402c0a7001060580400c0f0040a7000160100303c082c80a700016414030040e12c0a7
  | 7, 1, 5 => 0x400c0f004210d00a7000180580400c0f0dc0e70001601003018650040a700016010032f80f0040a7000b10600400c0f00434700016010032f8250040a700016010031540143c0a7000180580403c010d40e70000303c220040e06c0a7000160100f0040b0290e70001800c0f0040e06c347000450100f0040e0286770001601003048080380a70001601003154890040a7000162e00303c010380a7000161fc040043112c0a7
  | 7, 1, 6 => 0x130100303c0101c0d70000c0100303c060040a70000400c0f004e00d00a7000880111500c0f0040a70001600c240040e06c0a7000160100303c250040a7001140100303c010380a7000880580400c2e0040a7000160100f0051302c0a7000160111200c0f0040a7000160100303c010285d7000180580400c0f004f170001601003094010285d7000160100303c01029117000160100303c014400a70000400c0f004c60d00a7
  | 7, 1, 7 => 0x160100346c250040a7000450100303c0e1100a7000160100f468010380a70000400c0f1300e0d00a7000450100303c0103830700016010033640e1100a7000180580400c8400407700016010030044b2b00a7000160101003c890040a7000160100323c4412c0a700119058040e40f0040a700016010031a4250040a700118060160100303c017000160100345c0f0040a700016010034580f0040a70007a1140403c010380a7
  | 7, 1, 8 => 0x880100303c010d00a70001600c120040e06c0a7000721880400c0f0040a70008801003094010d00a700016010d90040e02c0a70001647c0400c250040a7000160111e258010380a7000160106803c0119cba700016010031600112c0a7000160100303c014740a7000160100123c4b02c0a7000161640303c890040a70000400c0f0051c0d00a7000160100346c0f0040a70000400c0101c4b0d00a70006a0580400c0f0040a7
  | 7, 1, 9 => 0x160100303c32028ba7000160106803c010c4677000850580400c0f0044870001601003048012cc0a70007a0100f0040e4980a7000160100303c0e4940a700016010031104b028ba70001601003210890044f700016010100040e12c0a7000160100349001029237000160112203c010380a7000160100f0504c0380a7000164840400c0f0040a7000450100f0040e02c0a7000ae010032f8060040a70012001003018010380a7
  | 7, 1, 10 => 0x16010030044312c0a700016010031040f0040a7000161fd2c03c010380a7000160100303d2b0040a7000160100303d2a1100a70001601003210250040a700016164030040e12c0a7000160100f0043501c0a7000160100308c0e12c0a700016010030c44412c0a700016010030052912c0a7000160100303c0123c0a7000160100303c890043070000303c0101c1b0d00a7000160100303d280380a7000160100303c0149c0a7
  | 7, 1, 11 => 0x160106803c0103867700000058030940106c0a60000400c0f004f40d00a7000160109700c250040a7000180580400c0f2c84470001600c0f1101b028ba7000160400f0040e06c0a70001601097258890040a7000950580403c0102c0a70001600c0f1600106c0a7000160100112c0b028ba7000850580400c250040a7000160100303c3701c0a7000160100303c014b40a7000160100303c320c40a7000880580403c140040a7
  | 7, 1, 12 => 0x160100f4c4010380a70001601003210013a04f70001600c0f08c0e06c0a70001600c0f0c44406c0a7000160100303d300040a7000fa0100303c010d00a700016010030040e12c307000160112f258010380a70001100c0f0040e0d00a70001601003364014b80a7000160100f0052a02c0a70007b0580400c0f0040a7000160100f0200e02c0a7000160100303c8b0380a700016010010c44b02c0a7000160100f1940102c0a7
  | 7, 1, 13 => 0x160100303d360040a7000160100303c01029357000160113400c0f0040a7000160100303d330040a70001600c840040e06c4f7000b10580400c1c0040a7000160100303ce81100a700016010030044b028637000180580403c012c80b70001603c0102c1b028ba700016010970040e4c80a70001600c890044b06c0a7000160109000c0112c0a700016010032106f0040a7000161b00303c010380a7000850585c00c0f0040a7
  | 7, 1, 14 => 0x160100f004e802c0a7000160100f4e401038677000160100303c012880a7000160100303c014e00a70001601003094010280d7000160100303c013246370001601003094012880a7000000601601003070016000180580400c0f0051370007a0106903c012600a7000620580400c0112c0a7000160100303c9f0040a70001603c010c40b06c0a7000180580400d3703c017000160100303c0103848700016010010384b02c0a7
  | 7, 1, 15 => 0xb10580403c0102c0a700016010030942c0040a7000620580303c0106c0a7000160100303c014f40a700016010030e40112c0a7000ae0100301801028ba7000160100303c014f00a700016010030053b12c0a7000880100303cf90040a70001625c960040e06c0a70001600c0f0041b028637000160100303cb31100a7000161fd1f03c010c40a7000160100303d3a0040a7000b10580400c0f1100a7000162400303c0106c0a7
  | 7, 2, 0 => 0x160100303c010284870000403c22050010380a70000400c240040e0d00a7000160100303d400380a7000880586100c0f0040a7000160100303c012040a70000400c0f4fc0e0d00a7000181140400c0f0040e7000fa010031a40f0040a7000850585f00c0f0040a7000180580400cd90040e7000ae01003018010c40a7000180580400c0123c4b700016010034f8010380a7000160100f004b302c0a7000160100303c2c0040a7
  | 7, 2, 1 => 0x160100303c01029497000160101003c015200a70001601003048011d80a7000160100303c0151c0a7000160100303d460380a7000160100303d450380a70001601003510010380a7000180580400c0112cba7000ae01003018010380a70001601003018071100a70000400c0f0040e50c0d70007f0100f004310d00a7000160100f0040b5080a70001601003504010380a70001600c3903c0106c0a70001601003024010384f7
  | 7, 2, 2 => 0x580400c2e0040a60000400c550040e0d00a7000160100353c0f0040a70000400c120040e0d00a700016010060040702c0a7000160100303c015380a7000160100303c015340a700000010030880101c0a6000180580400c0f0052a7000180580403c0e1100b7000180580400c0f0200e700016010030040e5300a70000400c0f52c010d00a70014a01003018010380a7000180580400c010c44b7000180580400c0f194017
  | 7, 2, 3 => 0x16010030055512c0a700016010033640101c0a7000180580303c010c41b7000180580400c010384b70001601003004d812c0a700016010030049912c0a7000160100303c015500a7000160100f0040e54c0a7000880580400c0f1780a700016010030040e5480a7000160100303c015440a70000c0580400c060040a7000180580303c0106cba7000160100303c010c1507000161fc0400c250040a7000160100f050012c80a7
  | 7, 2, 4 => 0x1601003560010380a7000130100303c080380d7000130100303c890040d70000001003094010d00a60000400c0f11034028ba7000180580400c0f004e87000160115700c0f0040a7000040400f0040e0d00a7000160100303c44029237000160100303c323180a70001601003095560040a7000450100303c0101c0a70001647c0303c010383070001601003094960040a70000400c0f160010d00a7000160106803c01380677
  | 7, 2, 5 => 0x15e0580400c0f0040a7000b1060160100303c0170000403c0102c34028ba7000165740303c010380a700016010035700f0040a70000400c890044b0d00a70000400c0f004430d00a7000160100f0040b0292370005900c0f0040e0d00a70000400c0f08c0e0d00a70000400c0f0c4440d00a7000160100303c4c028ba7000160100303c010295b7000160100309401028677000160100303c0e5680a7000160115903c010380a7
  | 7, 2, 6 => 0x7a0580400c250040a70000403c010c40b0d00a700013010030040e12c0d7000880580400c4412c0a7001620100303c010380a70001601003584010380a7000160116003c010380a7000160100f01c4402c0a70000400c840040e0d04f70000400d5f004070d00a7000160100303c0801c0a70001600c0f0544c0380a700085058041040f0040a7000160100303c4c0c40a7000180580400c0f004b3700088058041a00f004677
  | 7, 2, 7 => 0x400d1703c220040a70000425c960040e0d00a70007a0106903c01028ba70000400c0f00434028637000880580400c0f00448700088058040044b02c0a70001601084050010384f70000303c890041b0d00a7000042400303c010d00a7000880580303c150040a7000160100f39c4402c0a70000c0580400c0f1100a70000400c0f0040e0d0307000720580400c0f1f00a7000880580400c0f0c80a7000160100303c01039637
  | 7, 2, 8 => 0x1601003004e712c0a7000130100303c080380a7000130100303c012cc0d7000880580400c250040a70007a0106903c010c40a70000400c0f0040e1400a700016010030940102c0a7000620100303c010d00a7000fa0580400c170040a7000160100f0500e1100a700016010034780101c0a70001300c0f0040e06c0d7000880580303c4406c0a70000403c010380b0d00a70000c0580403c0102c0a7000160100303c01039647
  | 7, 2, 9 => 0x160102d00c250040a700016010030dc0e12c0a7000165a00303c010380a70001600c15258010380a7000160100303c981100a7000160104103c010380a70001601003210010840a700016010010d40e12c0a7000160100303c0159c0a7000880580f0040b06c0a7000ae01003088010380a7000180580400c060040770001601003598010380a7000030040e12c1b0d00a70001601003004e912c0a700165058041a00f0040e7
  | 7, 2, 10 => 0x1836c160100303c017000160100f0049802c0a70000400c240040e0280d7000160100303d6d0040a700016010030040e5b00a7000160100303d6b0040a7000160100303d6a0040a70001600c0f004e906c0a70001600c0f004e706c0a7000160100f1f00102c0a7000160116900c250040a70007a0106903c010380a70001601003004f112c0a7000880585c00c0f0040a70000400c3903c010d00a7000160100f004f702c0a7
  | 7, 2, 11 => 0x165c80303c010380a7000180580400c0f005237000161fc0403cd10040a70000400c060040e5c40a7000180580400c0f0057070001600c0f004f106c0a7000ae2200400c060040a70001601003094060040a70001600c0f0dc0e06c0a70001601003004070ac0a7000180580400cdc03c017000160116f00c0f0040a7000880580400d410040a70001603c010d40e06c0a700016010033bc010380a700016010035b8010380a7
  | 7, 2, 12 => 0x160117800c0f0040a7000160100309001028ba7000880585f00c0f0040a7000165dc0400c250040a700016010030186f0040a70000303c22054010380a70000400c0f088010c40a7000180100303c010c434700016010035d8010380a7000180580400c0f01c4470001600c840040706c0a700016010035d40f0040a70000400c0f08801028ba700016010030040e5d00a7000180100303c010d0ba7000160100303d730040a7
  | 7, 2, 13 => 0x160100303c322c80a7000180100303c0103834700018030160100303c0170000400c0f004d80d00a70000400c0f004990d00a7000160100303c015e40a7000160100f4200102c0a700016010032f80f1100a700016010032c84412c0a70001601003090010c40a7000160100303c1c0040a7000161fc0403c320c40a70001822016010030044b70003d060160100303c017000180580403c0101c0b7000160106803c012c8677
  | 7, 2, 14 => 0x160100f0057f02c0a700016010be03c0102c0a70017e0580400c0112c0a7000160100315401028ba700016010012c84b02c0a7000160100304801028ba70001601097258015f40a700016010030057c12c0a7000160100303c251100a7000160100303c015ec0a7000164140303c010380a7000160100303c440285d7000160100f0050d02c0a7000180580403c0139c0b700016010035e86f0040a70000400c0f088010380a7
  | 7, 2, 15 => 0x16010030240101c0a7000160100303d840040a7000160100f0940102c0a70000400c0f004340298370001601003154010c40a70001601003048010c40a7000160100f0040b0285d7000160100303c010298270000400c0f0040e6040a70001600c0f2c84406c0a70009a0580400c0f0040a7000180580403c140040e70001601003090010380a70001601003154320380a7000182201600c0f0041b7000160118003c010380a7
  | 7, 3, 0 => 0x16010030040e61c0a7000160100f3440102c0a7000160101003c01028ba700016010030f00101c0a7000180580400c0f004987000880100303c440d00a7000450100303c890040a70001603c012c80b06c0a700016010036180f0040a7000000580400c170040a60001601003364890040a7001850100303c010380a7000160100f004c802c0a7000180580400c0f1f001700016010030051312c0a7000130100303c01038007
  | 7, 3, 1 => 0x880100f0040b0d00a7000161640303c01028ba70001600c0f0051306c0a7000160100303c23028ba7000160101003c010c40a7000160100303d8b0040a7000160100f1bc0102c0a7000160100303c016280a7000160100303c8f1100a7000160100303c01029897000880580400c0f1300a7000160100f0c80e028677000161646803c010386770001601003048010380a7000160100303c870200a70001601003620250040a7
  | 7, 3, 2 => 0x16010036206f0040a7000160106803c0e1106770001663c0400c0f0040a7000160100303c016380a7000160100303c890200a7000160100f0048f02c0a700016010032100113cba7000160100303c01034637000160100f4a00e02c0a7000161640303c010c40a7000160100303c230c40a7000000580400c0f00448600045010030040e12c0a7000620100303c010280d7000166340400c0f0040a70018c0580400c250040a7
  | 7, 3, 3 => 0x160100303c32038307001930580400c0f0045d70000400c0f0040e6499170001600c0f0040e6400a70001600c84054010384f7000000580400c250040a6000850580403c0102c0a7000160100f0500101c0a70001601003210010c44f7000160101003c010380a7000160100303c010c0ba700088058041040f0040a7000160100f0052d02c0a70000400c0f004e90d00a7000ae01003018012c80a70000400c0f004e70d00a7
  | 7, 3, 4 => 0x400c0f004f10d00a7000160109725801028ba70001600c0f0540e1100a7000161640303c010380a7000160119400c0f0040a7000160100f004351ac0a70000400c0f0dc0e0d00a7000160100303c010c43070007a220041a40f0040a7000160100303c014a40a71c8160100303c010285d80001600cd90040e06c0a700016010030049112c0a7000000300400c060040a60001600c0123c4b06c0a70000403c010d40e0d00a7
  | 7, 3, 5 => 0x160100303c442880a70001601003094010284f70001601097258010c40a70001601003210010384f70000400c0f0040e6600a7000160100357c0101c0a7000880581100c0f0040a7000160100f0c80e02c0a70001601003070010380a7000160100303c0165c0a700016010030052a12c0a7000160100e1104b02c0a7000160100303c016580a70001601003654010380a700016010030200e12c0a700016010031940112c0a7
  | 7, 3, 6 => 0x18058044480303c017000180580400c0f0045d70001600c0f0200e06c0a70001600c010c44b06c0a70001600c0f1940106c0a7000160100303c016680a7000160109000c0f0040a7000160106803c0119c9d7000160100303c0102999700016010030940e1100a7000180580400cbe03c01700016010e200c250040a7000180580400c012c84b70001600c0112c1b028ba70001603c150040e02c0a70000400c84004070d00a7
  | 7, 3, 7 => 0x180580303c012c81b700072010030180101c0a70001601003004e812c0a7000160119f03c010380a7000160100f0040e02c0a7000180580400c0f004c8700016010250040e02c0a7000160100303c010399e7000160100303c082cc0a70001601097258010380a7000160100303d9d0380a700016010840500101c0a7000160100f0040b2880a7000180580400c0f094017000160100f0040e6719b70001603c0e1100b06c0a7
  | 7, 3, 8 => 0x16010030044b028b470001601003004b312c0a7000180580400c0f1bc017001a70100303c010380a7000b10580400c0112c0a70001601003090016980a7001a5058046900f0040e7000160100303c020040a7000160100303c01029a3700016011a200c0f0040a700016010032100110c0a7000160100303da1004637000180580400c0f3440170000400c0f0884c0380a70001600c0f0040e6800a7000ae010030180110c0a7
  | 7, 3, 9 => 0x400c0f005ad0d00a7000160100303c4c2c80a70000400dac03c010380a7000180580400c0f0048f7000166ac0400c0f0380a70001601003154013180a7001aa0580400c250040a7000160100303c016a40a7001a80580400c0f0040a700016010030e40f0040a70000400c0f2c8440d00a7000ae010030180e1100a700016010030e4250040a7000880100303c220040a7000160100303c014ec0a7000182200400c0f004347
  | 7, 3, 10 => 0x160100303c016c80a70000400c0f110342b00a7001b10100303c010380a7001b00106903c010380a7001190580400c250040a700016010960040e6bc0a7000160100303cc71100a70001600c0f004b306c0a700018214160100303c0170000403c012c80b0d00a7000b10580303c0106c0a7000ae010060040e02c0a70000400c12018010380a70001601003018010840a7000880580400c240040a700016011ae03c010380a7
  | 7, 3, 11 => 0x403c0102c342b00a7000180580400c0f0c80e7000160100303c016e40a7000160100f004c702c0a7000161640303c016e00a7000160106903c580040a7000180580400c0e1104b7000046dc0303c010380a70000400c0f005130d00a70000400db603c010380a70000400c0f0040e6d40a700016010972580131c0a70000400c22258010380a7001b40580400c250040a7000180580403c890040b70000400c0f004346cc0a7
  | 7, 3, 12 => 0x160100303c013500a7000180580303c0e1101b700088010036f40f0040a7000160100f004353200a7001bc010030040e6ec0a700018058040040e12c0b70001604403090010380a7000b106016010030700170007a0106903c012c80a7000180580303c150040e7000160100303c013300a7000880580400c550040a70001617c0f0040e02c0a7000880580400c120040a7000880580400c0161c0a70000400c0f005ba0d00a7
  | 7, 3, 13 => 0x160100303c01039c471c8160100303c01028488000180580400c0f0040e7000160100370c010380a7000180580400c250040e700016011c203c010380a7000160100303c017040a7000b1060160100303c44700016010032100113dc0700016010030b8890040a70001600c060040706c0a70000400cd90040e0d00a7000160100303c016fc0a7000180580400c0f004a270000400c0123c4b0d00a700016011be00c0f0040a7
  | 7, 3, 14 => 0x16010032104c0384f7000fa0587f0100f0040a7001930580400c250040a7000160100303ce01100a7000130580400c0f0045d7001c90100303c010380a70001601003720010380a7000180580f0040e02c1b7000130100303c01034ba700088058040400f0040a70001601003334250040a7000160100303c015540a7000160100303cc61100a7001c70580400c0f0040a7000160100303c0131830700016011c60040e7140a7
  | 7, 3, 15 => 0x160100f004c602c0a700000058041040f0040a6000160100f0042102c0a70000400c0112c34028ba7000160106803c0101c677000160100303c01038497000160100303c010e00a7000880585900c0f0040a7000130100303c010c40d7000880580400c0f08c0a7000160100303c017300a700016010030044b0292370001601003094010e00a7000160100303c0172c0a7000b1060160100f0040b70001601003728010380a7
  | 7, 4, 0 => 0x16010030040773c0a7000fe0580400c0f0040a70001601003364012600a7000160100303c01039ce70000400c0f0052a0d00a70000403c0e1100b0d00a7000160100303c3201c0a70000400c0f0200e0d00a70000400c010c44b0d00a7000880580400c840044f70000400c0f194010d00a7000167340400c0f0040a7000720580400c2e0040a7000160100f004e002c0a7000160100301c4412c0a7000160100303d56038007
  | 7, 4, 1 => 0x160106803c37038677001d30580400c0f0040a7000180100303c012c8347000182b80400c060040e70000303c0106c34028ba7000160100f0040e7480a7000160100303c017440a7000160100101c4b02c0a700016011d003c010386770001601003004ea12c0a70001600c0f0041b029237000160100f1300e02c0a7000130100303c010380d7000160441003c010380a7000880580400c0f004307000880580400c251100a7
  | 7, 4, 2 => 0x16010030040e2a44f700088058040940102c0a70000303c010c41b0d00a7000160100303c37028ba7000880580425c960040a70000400c010384b0d00a70000c0580400c0112c0a7000160102f03c010380a7000161b00f004350380a7000160100338c010380a7000160440303c230380a70001600c0f01c4406c0a7000180580400c250040a7000160100f00435028ba7000160100f050890040a70000400c0f088012c80a7
  | 7, 4, 3 => 0x160100303c017640a7000160100303c0e7600a70000400c0f004e80d00a70007a010901a40f0040a7000160100303c370c40a7000180580400c0f004c770001601003090012c80a70000400c12088010380a7000160100f0043175c0a7000167580400c0f0040e700016011d503c010380a70007a0106903c0e1100a7000160100f004350c40a7000167500403c010c40a7000160100139c4b02c0a7000880580403c0102c0a7
  | 7, 4, 4 => 0x160100303c01029dd7000167700f0040e02c0a70000c0580303c0106c0a7000ae010030040e0ac0a7000fa0580400c0f1100a70580400c0f00431028008000160100303c0176c0a7000160100303c0139c0a7000160440303c0e1100a7000160100303c017680a700016010140040e12c0a7000180585f00c0f0040e7000160100303cf41100a700088058030044b06c0a70001603c0101c0b06c0a7000180100303c010d0ac7
  | 7, 4, 5 => 0x16010030040e7800a7000160100377c010380a7000fa0580403c0102c0a70001601003154012c80a700016010030049812c0a70001601003048012c80a7000160440f0040e02c0a7000160100f004f402c0a7000161fc04154010c40a70000400c0f004b30d00a700016010031f00112c0a70001600c840540101c0a7000160100f050013a00a7000b10100303c010d00a70001603c0139c0b06c0a70000400d5f0040e7780a7
  | 7, 4, 6 => 0x180580400c0f004217000160100303de80040a70001600c0f1f00106c0a70001601010090010380a70001679c0f0040e02c0a7000160100303c017980a700016011e503c010380a7000ae010030180101c0a700016010037900f0040a7000520580400c0f0040a7000041a40f0040e78c0a7001180580400c0f0040a7000160100303c017880a7000160100303c017840a70010a1140400c0f0040a70001603c140040e06c0a7
  | 7, 4, 7 => 0x160100303c232c80a7000160100303ded0040a70001600c0f0040e7b00a7000161fc0403c580040a70000400c06004070d00a7000160100f0040e7ac0a700016010030044b7a80a70000400c0f0880e1100a7000180100303c0e110347000180580400c0f004e07000160101003c012c80a70001601003090230380a700016010030040e0e00a7000160100303c0e7a40a70000400c84088010384f7000180580400c0f004c67
  | 7, 4, 8 => 0x161fc0403c311100a700016010037cc010380a7000161fc0403c010c43070580400c0f0040e00067800016011f203c010380a70000400c0f004347c40a70001601003210012c84f7001f00100f0040e7bc0a700016010030900e1100a70000403c220040e02c0a7000180100f0040e02c34700016010550040e0286770000400c0f005ee0d00a7000180580400c0101c4b7000180580400c0f1300e7000161640303c012c80a7
  | 7, 4, 9 => 0x585f00c0f0040e0280080001601097258012c80a7000160100303c015f00a7000161640f258010380a7000130580400c250040a700016010030180110c0a700016010032e4010380a7000180580303c0101c1b700016010032f80112c0a7000160100f1600102867700016010240040e02c0a700016010037d00101c0a700016010032e4012880a7000160100303c012c830700018220160100303c017000182201601003094017
  | 7, 4, 10 => 0x16010034dc0f0040a70001601003004c812c0a7000160100303c442b00a7000160101003c230380a70001601003004076ec0a70000400c0f7d40e0d00a70000400c0f024010380d70000400c0f004340292370017e0580400c0f0040a700016010030940112c0a700016010031540e1100a7000160100303c010290e700016010030480e1100a7000181e8041a40f0040e700016010031540103830700016010030044b0285d7
  | 7, 4, 11 => 0x16010033440112c0a7000000580400c1c0040a600016010120040e02c0a7000183e8160100303c017000450100303c01028ba7000047e00f0040e7dc0a7000160100f258010383070001600cbe03c0106c0a7000160100303df60040a70001600c012c84b06c0a7000180581100c0f0040e7000160100303c013245d7000160100336401028ba70000400c0f01c440d00a7000160100303c016cc0a7000180580400c0f004f47
  | 7, 4, 12 => 0x1600c0f0940106c0a7000160100303c017f40a70001600c0f0041b0285d7000160100333c010380a7000160100f0040b2b00a70001601003364010c40a7000720100303dfc0380a7000160100303c4c01c0a7000160100f0058a02c0a7000160100303c010285b7000450100303c320380a7000160100303c017ec0a700016010037e80101c0a700016010030040e73df970008804c0400c0f0040d700016010550040e02c0a7
  | 7, 4, 13 => 0xc0100303c010d00a7000180580400d760040e7000160106803c89004677000160100303c373800a7002028040400c0f0040e7000000580400c251100a600088010030044b0d00a7000160100303c018000a7000160100334c010380a700088058040bc0f0040a7000160101003c0e1100a70000403c0101c0b0d00a700016011ff03c580040a7000160100303c017f80a700016010031bc0112c0a7000450100303c010c40a7
  | 7, 4, 14 => 0x400c220040e0284f700000058040940102c0a6000160100f225310040a7000160100f1100b028ba7000160100303c08028ba70001601003364010380a7000160100f0040e8100a7000160100f0040e80c0a7000160100303c431100a700016010030048f12c0a7000161fc040e40f0040a70000403c0139c0b0d00a70001600c0f3440106c0a7000161640303c0e1100a7000161640303c01038307000160100f1600102c0a7
  | 8, 0, 0 => 0x1647c0400c0f0043102a0000580400d880040e12c0a8000000580400c0112c0a2e9c000580400c0f224580040a8000160100303c250040e02a0001e80400c0f0040e0d00a8000160100303c010380a1760000580400c0f0040e8180a80001647c0400c0f0040a2ea0001c8160100303c012c80a8000160100303e050040e02a0000580400cbe03c010380a8000160100303c010399202a000220163780400c0f0040a8000160100f0040e12c0b02a000000450100303c010380a7
  | 8, 0, 1 => 0x16010038280f0040e02a0000580400c0f1bc010380a80001600c8403c150040e02a0000580400c0f3e4010380a800016010032100f0043102a0000580400c0f0040e7bc0a800016010038240f0040e02a0000580400c0f820010380a8000000580403c0e1100b029c00060160100303c0101c0a8000000580400c0f0200e029c000580400c8403c01028ba8000000580400c010c44b029c00000160100303c650040a7000160100303e070040e02a0000580400c6903c010380a8
  | 8, 0, 2 => 0x16010032100f0040e02a0002b80400c0f018010380a8000160100303c0123c0e02a000058043880303c890040a8000000580303c010c41b029c001e8160100303c012600a8000160109700c0f0043102a0000580400c0f224010284f8000160120b00c0f0040e02a00000016010030040e12c0a7000880100303c010383402a000058036200f0040e06c0a800000060160100303c012c9c000001600c0f0041b028ba7000160109700c0f0040a2ea0000100303c010380b0d00a8
  | 8, 0, 3 => 0x580400c0f004b3029c0004c160100303c012640a8000002c4160100303c01029c0005804388030040e12c0a8000160106800c0f004b202a0000580400c0f0040a034ba800016010030040e12c0a13e00005a0e0100303c010380a8000160109700c0f0040e02a0000580403c890040e02c0a80020d0580400c0f0040e02a0001e80400c6903c010380a8000160100303c0103a0c02a0000580400c0f22401028638000045a40303c010383402a000214160100303c010380a8
  | 8, 0, 4 => 0x160100303c01038a202a0000580400cb703c010380a8000720580403c010380b02a0000580400c0f558013200a8000163880303c010381b02a0000580303c010381b0284f8000160100303c010380a846000060160100303c010384b8000160100303c010380a8420000580400c0f0040e5c40a8000160100303c010c40a0360000580400c0f258015f40a8000ae220160100303c0102a0000100303c060040e0d00a80001804c160100303c0103a0000580400c0f0040e83c0a8
  | 8, 0, 5 => 0x160100303c01039bb02a0006d0160100303c890040a8000000580400c0600407029c006f016010030040e12c0a8000160106803c010380a19e0000580400c0f0040e6bc0a800000060160100303c0e111c000580400e1303c010380a8000162d40400c0f0384402a000058047180303c010380a8000160100303df40040e02a000058de0100303c012c80a8000160100303c010380a84a000220160100303c010d00a8001770100303c010383402a0000580400c0f0040e0280d8
  | 8, 0, 6 => 0x160106800c0f0384402a0006d016010030040e12c0a8000161fc0400c0f0c80e02a0000580400c0f0040e6700a8000160100303c0101c4b02a0000587f0100303c01028ba8000160100303dfa0040e02a0000580400c0f3240e1100a8000130580400c0f0040702a00037c160100303c010380a800000060160100f0040e02dc000580400c0f020010380a8000160109700c0f004c702a0000580400c0f006140380a8000162d40403c010380b02a0000580400da403c010380a8
  | 8, 0, 7 => 0x160100303c960043102a000010036200f0040e0d00a8000000100303c010d00a2e9c00058041a00f0040e02c0a8000000580400c0f0040a48dc0022016010031a40f0040a8000180580400c0f2240103a0000580400c0f55801028ba8000160100303c960040a2ea000220160100303c250040a8000168540400c0f0040e02a0000580403c013240e02c0a80001805a010100303c0103a0001c8163780400c0f0380a8000880580400c0f0040a1760000587f0100303c010c40a8
  | 8, 0, 8 => 0x580403c0101c0b029c000580400ccd0040e12c0a8002020580400c0f0040e02a0000580400c8403c4c0380a800016010032f80f0180102a0002201647c0400c0f0040a8000160100303c010c40a19e00005a190100303c010380a800218060160100303c0103a0000000400c0f004310d00a7000160100303c0103a1702a00005a160100303c010380a8000000580400c0f01c44029c000580400c0f684010380a8000160100303c01028672ea0000580400c0f558010c40a8
  | 8, 0, 9 => 0x1647c0400c0f004f402a000060160100303c890040a800085220160100303c0102a0000580400c0f0040e028678000000580403c0139c0b029c00058de0100f0040e02c0a80007a0580400c0f0043102a00022016010032100f0040a800016010030400f0040e02a0000000400c0f0040e0d00a700000030160100303c01029c001e8160100303c01028ba80000022016010030044b029c002b8160100303c012c80a8000181c8160100303c0103a0000580400c0f258010380a8
  | 8, 0, 10 => 0x160100303c0103a1a02a000010e200c0f0040e0d00a8000160100303c01038a902a0001e8160100303c010380a80000400c0f0040e0d00a13e0000100303c060040e0280d8000180580400c0f0f00103a0000580400c0f0040b028ba800018058b50100303c0103a0000580400c0f004b20d00a8000000580403c140040e029c002b81601003018010380a8000002201600c0f0041b029c00220160109700c0f0040a80001600ccd03c010381b02a0002c4180580400c0f0040e8
  | 8, 0, 11 => 0x720580400c0f0040702a000220160100303c012880a8000160100303c01039c502a000060160100303c013240e80001687c0400c0f0040e02a000058045a40303c01028ba800016011ff00c0f0040e02a0000580400c0f0040e02a1e8000160100303c018740e02a0000580400c0f004342b00a8000160100303c0103a1c02a0000580400c84258010380a8000160121b00c0f0040e02a00006016010030040e12c0a8000000580400c0f1f001029c000580400c0f0043102c0a8
  | 8, 0, 12 => 0x2230580400c0f0040e02a0000580400c0f888010380a8000b1060160100303c0102a0000580400c0f01801028ba8000160122100c0f0040e02a000060160106800c0f0040e8000160100303c240040e02a0000580400c0f0040e0299b8000180580303c010381b02a000058045a40303c010c40a8000880580400c250040e02a0000580400c0f880010380a8000160100303c010380b02a0002b8160100303c0110c0a8000160109700c960040e02a000220160100303c010280d8
  | 8, 0, 13 => 0x1c8160100303c010380a002400010032100f088010380a8000160100303c550040e02a0002b8160100f0040e02c0a800016010030480f0040e02a0000580400c0f0040e89c0a80007204c0400c0f0040e02a0000587f0100303c013180a800000060160100303c0101dc000580400c0f0040e02a26800016010031a40f004b202a000894160100303c010380a8000160100303c060043102a0002b8160100303c0e1100a8000160100303c010394302a0000580400e240040e12c0a8
  | 8, 0, 14 => 0x16010035e80f0040e02a0000580400c8403c012c80a8000000580400c0f0040a175c000580403c010380b0d00a8000000580400cbe03c01029c000001601003004b212c0a7001b40100303c010383402a000694160100303c010380a8000165dc0400c0f0043102a0000591f0100303c012c80a8000160100303c0e1103402a0000580400c0f018010380a8000160100303c0103a2902a000060163780400c0f0040e800016010038a00f0040e02a000059770100303c01028ba8
  | 8, 0, 15 => 0x16010037400f0040e02a000220160100303d560040a800016010032100f0040e13e000220160100303c960040a8000000580400c0f34401029c008b0160100303c010380a8000160100303c890044b02a0000001600c0f004b206c0a7000160109700c0f004b202a0008ac160100303c010380a8000160100303c0103a2a02a000058041a40f0040e028678000130580400c0f2240102a000220161fc0400c0f0040a8000000580400c0f09401029c00058041a00303c0101c0a8
  | 8, 1, 0 => 0x160100303c012c80a0360000580425c0f258010380a8000160100303c010380a8ba00005804240031a40f0040a8000000580400c0f0048f029c000580400c6903c0e1100a8000163780400c0f0040702a000220160100303c01028678000002200400c0f00434029c0004c16010030040e12c0a8000160100f8b4010380b02a000010033340f0040e0d00a8000160100303c890051302a000058041a00303c370380a8000000580400c0f1bc01029c001e8160106903c010380a8
  | 8, 1, 1 => 0x160100303c0103a3102a0000600400c0f0040e0d00a8000160100303c0103a3002a0000580403c010380b7bc0a8000000580400c0e1104b029c00060ae0580400c0f0040e80001601003048010380a0360000580303c010384b06c0a800016010038bc0f0040e02a000000160106803c01038677000000580403c890040b029c000591f0100303c0e1100a80007a220160100303c0102a000058041a40f0040e02c0a8000130580303c010381b02a000000850580400c0f0040a7
  | 8, 1, 2 => 0x580400c0f004a2029c000580400c0f0040a13cba8000000580303c0e1101b029c000580425c0303c0e1100a8000160100303c220040e02a0000580400c0f160010380a8000180580400c0f0040e0d20008cc160100303c010380a8000ce0580400c0f0040e02a00000016010010384b02c0a7000880580400c0f0040b02a0000580400e3203c010380a80018c0580400c0f0040e02a0000580400c8403c0e1100a80001647c0403c010380b02a000594160100303c010380a8
  | 8, 1, 3 => 0xae0580400c0f0040702a00005a36010030040e12c0a8000161fc0400c0f004b202a0000580400c0f0040e75c0a80001601003224010384b02a0000100303c0103834029918000168d40400c0f2240102a000220160116900c0f0040a8000160100303c010d40e02a0000001603c010380b06c0a7000160109703c010380b02a000059d40100303c010380a8000168d00400c0f0040e02a0000580400c0f004310284f8000000580400c250040e029c00058042100f0040e02c0a8
  | 8, 1, 4 => 0x1b00580400c0f0040e02a000000ae01003018010380a7000160100303c010380a18e0000580403c010380b0280d800016010b703c010380b02a0000580400c0f0040e8e00a80001600c0f224010381b02a0000580400c0f558012c80a8000160109000c0f0040e02a0000580400c0f258012c80a8000161fc0400c550040e02a00005a370100303c010380a8000880580400c0f0180102a0000580400c0f0040e0284f8000160100303c0e1100a0360000580400c010384b029f98
  | 8, 1, 5 => 0x720580303c010381b02a0000000400c0f004342b00a7000161fc0403c010380a19e0000580400c06258010380a800088059770100303c0102a000000180580400c0f224017000160123900c0f0040e02a0000580400c0f424010380a8000161fc0403c960040e02a0000580400c0f004b2028678000160100303c0101c3402a0000580400dbd03c010380a8000180580400c6903c0103a000058b50100303c890040a8000000100303c012c834029c001c816010030040e12c0a8
  | 8, 1, 6 => 0x160100f0040e6700b02a0001c8160100303d560380a8001aa0580400c0f0040e02a0000580403c960040e028678001b40580400c0f0043102a0000580400c0f0040e0283080000006016010030040e12dc00058048e80303c010380a8001bc0580400c0f0040e02a0000580400c0f224013240a800016010030e40f0040e02a000058b5010030040e12c0a80001601003210010380a13e0006d0160100303c01028ba80007a0580400c0f004b202a0000601647c0400c0f0040e8
  | 8, 1, 7 => 0x160123c00c0f0040e02a0000580400c0f0040e8ec0a8000000601600c0f0040e06dc00060160109700c0f0040e80001601003004c90384b02a000834180580400c0f0040e8000160100303c012c80b02a0000587f0100303c0e1100a8000161fc0400c0f0040e0c2000464160100303c010380a80000400c0f0040e12c3402a0000580400c0f005fc0380a8000160106800c0f2240102a00006016010032100f0040e80007a0587f0100f0040e02a00004c0400c0f0040e0d00a8
  | 8, 1, 8 => 0x18c220160100303c0102a0000580303c013240e06c0a800016010033340f0043102a0000000400c0f038440d00a7000162180400c0f0040e02a000058045a40303c012c80a8000047e00303c010383402a00022016010036200f0040a8000160100303c960384402a0000580400e3d03c010380a8000161fc0403c010380b02a0000580400ccd03c01028ba8000160106800c010384b02a000000b1060160100303c017000161640303c010380a19e0000580400c6903c0101c0a8
  | 8, 1, 9 => 0x163780400c010384b02a000000880580400c250040a700016010032100f0040702a0000580403c010380b028678000160100303c01038b602a0000580400c0f0040a13dc08000160100303c06004b202a0000000403c010380b0d00a7000161fc045a40f0040e02a0000586800c0f0040e06c0a8000000580400c0101c4b029c00060160100303c010380d8000160100f558010380b02a0000580403c960040e02c0a8000160100303c0e1100a19e0000591f0100303c0101c0a8
  | 8, 1, 10 => 0x1e8041a40f0040e029c000100303c890040e0d00a8000180580400c0f0043102a000059770100303c012c80a80007a0580403c010380b02a00037c180580400c0f0040e8000169000400c0f0040e02a0000001600c0f0040706c0a7000160109700c0f0040702a00006016010036900f0040e8000180580400c0f0040a2ea00064c160100303c010380a8000160123f00c0f0040e02a00005a3e0100303c010380a800000220160100303c01029c001e8160100303c0e1100a8
  | 8, 1, 11 => 0x160100f0040e02c0a66e000220160100f0040e02c0a8000161640400c0f0040e02a0000580400c0f004070280d8000a70580400c0f0040e02a0000580400ccd210010380a8000180580400c0f0040e02a0000580400c0f0040e78c0a8000003e8160100303c01029c00220160100303c0e1100a800016010039080f0040e02a00022016010e200c0f0040a8000160100303c0e1100b02a00005a410100303c010380a8000880580400c0f0040a13e0000580400c0f0040a19c9d8
  | 8, 1, 12 => 0x160100303e240040e02a000060160100303d560040e8000180580400c0f2580103a00022016010030e40f0040a800202060160100303c0103a000914160100303c010380a8000160100303c060384402a000058045a40f0040e02c0a8001f00580400c0f0040e02a0000580400c0f004e70380a8000ae0580400c0f2240102a000060161fc0400c0f0040e8000160100303e440040e02a0720580400c0f0040e028679000720100303c010383402a0000580400c0f0040e02a438
  | 8, 1, 13 => 0x400c0f0040e0d1de02a00004c160100303c010380d8000165dc0400c0f0384402a000464880580400c0f0040a8000180580400c0f0040e19e0000580403c060040e02c0a8000160100303c890043402a0000000400c0f088010380a700016010032ac0f0040e02a0002b816010030040e12c0a8000000600400c0f0040e0d1c00058049180303c010380a8001aa220160100303c0102a0000580400c0f0040e029918000130100303c010380a0360002d40400c0f0040e0d00a8
  | 8, 1, 14 => 0x41a00303c010383402a0000587f0100303c0101c0a8000165dc0403c010380b02a0000580400c010384b0d00a800016010039240f0040e02a0000607a0580400c0f0040e800016010033340f0042102a0002b81600c0f0040e06c0a80000400c0f004c90383402a0000580400c0f364010380a8000000587f0100f00431029c000580400c0f0048f12c0a8001b4220160100303c0102a0000580400c0f0040e02a488000000580400c240040e029c000580400c0f91c010380a8
  | 8, 1, 15 => 0x16010030040e73c4b02a0000100357c0f0040e0d00a800018220160100303c0103a0000580400c0f0043112c0a8000160100303c012c80a13e000060160100303c010380b8000160100303c0192c0e02a0000580303c010381b0d00a8000160100303d560040702a0000580400c0f2580101c0a8000130580400c0f0043102a0000001601003154010380a7000000580400c120040e029c000580400c0f0044b028ba8000169280400c0f0040e02a00004c160100303c01028ba8
  | 8, 2, 0 => 0x160116900c0f004d802a000000000580400c250040a600016010036200f0384402a000000160100303c44028ba7000160100303c01038ee02a000000160101003c010380a700016010039300f0040e02a0000580403d56004350380a8000de0100303c010383402a00004c160100303c010380a800193220160100303c0102a000000160100303c580040a7000160100303c0101c0a19e00022016010033340f0040a800016010031a40f2240102a0000000400c0f004070d00a7
  | 8, 2, 1 => 0x180580400c0f0180103a000058046200f0040e02c0a8000000580403c0102c0a2e9c000580400c0f0040e44c0a8000000580400c890044b029c00000161640303c010380a7000000580400c0f0c444029c000580400d1e03c010380a800016010031a4010384b02a0001e8160100303c0101c0a80001647c0400c0f2240102a0000580400c060040e0284f8000160100303c891bc0102a0000580400c0f0040e12c0a8000160100303c893e40102a000060160116900c0f0040e8
  | 8, 2, 2 => 0x160109700c0f2240102a000000160109000c0f0040a7000160100303c0101c0b02a0009380400c0f0040e0d00a80001600c6903c010381b02a0000580400cb003c010380a8000000580400c0f0040e0c1c000591f010030040e12c0a800018220160100303c0102a000214160100303c890040a800016011f800c0f0040e02a000000160100f0043102c0a7001a5060160100303c0103a0000580400c8403c890040a8000160124d00c0f0040e02a0000001601003210010384f7
  | 8, 2, 3 => 0x851c8160100303c0102a0000580400c0f038440284f8001b40580400c0f004b202a000059d40100f0040e02c0a800000188160100303c01029c000580400c0f0040e0ac0a80001693c0400c0f0040e02a0000580400c0f004e702c0a8000000580403c010380b029c000580400c840040e12c0a800018059770100303c0103a0000001601097258010380a7000160112f00c0f0040e02a000000160100303c0102863700016010030048f0384b02a0000001600c0f2240106c0a7
  | 8, 2, 4 => 0x160100303c060040702a000058043880f0040e02c0a8000000580400c3903c01029c001c8160100303c01028ba8000160100f0040e02c0a13e0000580400c0f0200e0280d80001600c8403c010381b02a0000580400c0f224010280d8000168040400c0f0040e02a0000580400c0f0040e02a508000160100303c140040e02a0000001600c010384b06c0a7000160109700c010384b02a000058043880303c0e1100a800016010032100f004e802a000058045a40303c0101c0a8
  | 8, 2, 5 => 0x60160100303c012e9c00948160100303c010380a8000165dc0400c0f0040702a00005804718030040e12c0a80000400c0f0040e0d1f702a00005a350100303c010380a800016010033340f004b202a0000580400c010384b0280d8002180580400c0f0040e02a0000587f3780303c010380a8000160100303c010380a7e60000589700c0f0040e06c0a8000720580400c0f0043102a00005a360100303c010380a8000160100303e510040e02a0002b80400c0f0040e0d00a8
  | 8, 2, 6 => 0x160100303c3c0040e02a0006d0160100303c0e1100a8000160100303c012cc0e02a0002c4160100303c010380a8000160125300c0f0040e02a0000580400c0f004b30280d8000160100303c090040e02a0000580400c0f0040e028af80001601003334060040e02a0000580303c010381b0280d800000060160100303c010c5c000580400c010384b6ec0a8000161140400c0f0040e02a0001fc450100303c010380a8000a80580400c0f0040e02a00006016010036200f0040e8
  | 8, 2, 7 => 0x7a0580400cd90040e02a0000580400c0f258890040a8000169500400c0f0040e02a0000580400c0f0040e7780a8000160106800c0f0043102a0006d0160100f0040e02c0a8000880580400c0f0044b02a0000100303e050040e0d00a8000160100303c010392602a0000100303c01039920d00a8000160106800c0f0040a2ea000060160100303c012c80a8000161fc0400c0f2240102a000000180580400c0f0040e70008804c160100303c0102a0000580400c0f684890040a8
  | 8, 2, 8 => 0x1601003258010384b02a000000130100303c010380d700000220160100303c44029c00058de0100303c01028ba8000720585f00c0f0040e02a0000580400c0f0040e4c80a8000160106800c0f0040e02a00004c160440303c010380a8000160100303c890040a19e0000580400c0f0040e0286d800018058043880303c0103a0000000400c0f224010d00a7000160100303c019540e02a0000587f010030040e12c0a8000180580400c0f0040e13e000010031a40f0040e0d00a8
  | 8, 2, 9 => 0x16011ff00c0f2240102a0000580400c0f4e4010380a80001600c0f558010381b02a0000580303c960040e06c0a80000400c8403c010383402a0000580400d5f03c010380a800016010030040e12c0a19e000000880580403c0102c0a70007a0580400c0f2240102a000058043340f0040e02c0a800000010030040e12c34029c000580403c010380b2d80a8000163780400c0f0043102a0000580400d560040e12c0a80011f0100303c010383402a000480160100303c010380a8
  | 8, 2, 10 => 0x880580400c0f2240102a0000580400c0f004070284f8000160106800c0f0040e19e0000580400c0f2240102c0a8000180580400c0f0384402a0000580303c010381b028678000000580403c010d40e029c000580400c0f0040e02a578000160108403c140040e02a0001e816010030040e12c0a8000160125600c0f0040e02a0000000303c010381b0d00a70000425c0303c010383402a000000160100303c013a40a7000160100303c010385102a000000160100303c0139c0a7
  | 8, 2, 11 => 0x169380400c0f0040e02a0000100303c01038340280d8000880580400c010384b02a0000580400c010384b02c0a8000000580400c8400407029c000580400c0f0040e02a5a8000186d0160100303c0103a00004c1601003090010380a80007a0580303c010381b02a0000580400c010384b7140a8000160100303c010380a002000060160100f0040e02c0a800016010039640f0040e02a000000160100303c013c40a7000720100303c060040e02a0000580400e5803c010380a8
  | 8, 2, 12 => 0x16010035e80f2240102a000220162d40400c0f0040a8000161fd1f00c0f0040e02a0002b8160100303c010c40a80000400c0f006140383402a0002201600c0f0040e06c0a8000160116900c010384b02a0000580303c010380b06c0a8000160100303c062240102a0002b8160100303c01028ba8000160100303c012c84b02a0007c0160100f0040e02c0a8000160125b00c0f0040e02a0000580403c0139c0e02c0a800072220160100303c0102a00004c160100303c012c80a8
  | 8, 2, 13 => 0x14a0580400c0f0040e02a000970160100303c010380a8001b40580400c0f0040702a0000580400c0f004310d00a800013058040400f0040e02a0002b8160100303c010380a8000160106800c0f004e002a000058044540303c010380a8000165a40303c010381b02a000059770100303c014a80a8000000580400c0f2c844029c00059770100303c890040a8000160100303c010d00a2ea00000018220160100303c0170001601003018010384b02a00006016010033340f0040e8
  | 8, 2, 14 => 0x400c0f558010383402a00005a5e0100303c010380a80000400c0f258010383402a00004c160100303c0e1100a800016010034b00f0040e02a000000160100303c0144c0a700088058041a00303c0102a0000580400c0f0040e0d00a80007f0100303c010383402a0000580400c0f0040e7dc0a8000165dc0400c010384b02a00005a5d0100303c010380a80001600c0f018010381b02a000220160100303c013240a8000130580400c0f08c0e02a000000160100f004b202c0a7
  | 8, 2, 15 => 0x580400c6903c010c40a8000160100303e2d0040e02a0000001601003364010380a700016010036200f2240102a0000580400c0f0040e73c0a80000400c0f0040e0d00a19e00000016010030048f12c0a7000130580403c010380b02a0000580400c6903c01028ba80025f0580400c0f0040e02a0000580400ccd03c0101c0a8000ae0580400c840040e02a0000580400c0f0384412c0a8
  | 9, 0, 0 => 0x220160100303c010380a80580400c0f0040e02c0a81e8160100303c010380a80580400c0f0040e0286780000400c0f0040e0d00a70580400c0f558010380a80580400c0f258010380a80587f0100303c010380a80580400c0f0040e0280d80001600c0f0040e06c0a70580425c0303c010380a80580400c8403c010380a800016010030040e12c0a70591f0100303c010380a8000160100303c890040a70580400c6903c010380a8
  | 9, 0, 1 => 0x580400c0f0040e12c0a804c160100303c010380a8000160100303c012c80a7060160100303c010380a8000880580400c0f0040a70580400ccd03c010380a86d0160100303c010380a8058043880303c010380a80580400c0f0040e0284f8000160100303c010380a7000160100303c010c40a70580400d8803c010380a8000160100303c01028ba7059770100303c010380a80580400c0f018010380a8058045a40303c010380a8
  | 9, 0, 2 => 0x580400c0f0040e0d00a82b8160100303c010380a8058de0100303c010380a8000160100303c0101c0a7058041a00303c010380a80580400c0f004c90380a8000180580400c0f0040e7058b50100303c010380a81c8160100303c010380a80580400c0f224010380a8000160100f0040e02c0a7000160100303c0e1100a7
  | 10, 0, 0 => 0x160100303c010380a7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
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
  | 0, 0 => 0xcc0000e00064000038032cc6464ff000000000000003f03f000000ffff00e0007fc000000000000000000ffff80003fffc0000ffff800000ff007f803fc03ffc0ff807fff0000e0006400003f03f000000f0f00000007bfc3c00f3cf1f9fbffff0000007bc00000000000000
  | 0, 1 => 0xff00e0f8707c00003f03ffe7e7ccccc1ce60e67333338cb2cd6566ffff00000000000000000000000ffff00e000643ffffffffcc6464ffff00ff807fc03fc003f007f80ffffffffffffc00000000000000ffffffffffffc0003f03f000000ffff0000007bfc3c00f3cf1f9fb
  | 0, 2 => 0xff000000000000003f03fcc0064ffff000000003ffffffff0000000000ffff8000000000000fe7e000000ff007f8000003f000fe007cfffffffffffffffffffff000000ffffe0f8707c00003f03ffe7e7c0000ffff80003fffc00000000000000ff007f803fc03ffc0000000
  | 0, 3 => 0x3fc03ffc0fd807ffc0000e0007c00003f03ffe7e7c00001c000e003f0038f80fd807fcc0000e0006400003f03ffe7e7cffff00007fffc0003ffff00007f00001c000e003fc03ffc0f1807b33ffff1fff9bffffc0fc00181830000000000003ffffffffffffff
  | 0, 4 => 0xffff1fff83ffffc0fc0038383000000ff807fffc03ffc0007f80ff0000e0006400003f03fcc6464ff00e0f8707c00003f03f000000f0f00000007bfc3c00f3c000000ffff0000000000003f03f000000ccc000e00067303038c32cd6566ff001ff80ffc3fc000fff01fe03
  | 0, 5 => 0xff007f803fc03ffc0cd0066ff0000e0007c00003f03ffc7c7cff00ffe07fe43fc03ffffffe47f00000000000000003f000cc006400ffffffffffffffc0fc0ffffffff0000f8007c00003f03fcc7e6400001c000e003fc03ffc0000000ff0000f8007c00003f03ffe7e7c
  | 0, 6 => 0xf0f00000007bfc0000f00f1807b0000ff007f8000003f000cc00640000ff007f803c0000f00f1807b0000ffffffffc00000000ffffff0000ffff8000000000000cc64000000000000003c3c00f00f1f9fb00001c000e00330038c80cd00660000ffffff80000000000000000
  | 0, 7 => 0xff000000000000003f03ffc007c00000000000000003f03ffe7e7ccc0000e000643ffffffffffffff00000000000000003f03ffe7e7cffffffffffffc0003f03fcc6464ff0000e0006400000000000000000001c000e003fc03ffc0cd006600ffff1fff9bffffc0fc0339b9b
  | 0, 8 => 0xffff00ff807fffc03ffc0ff807fff001f078f83c0003f03f0181830000000000003ffffffc00000000f0fffffff8403c3ff0c30e0604cccc00e00064333338cb2cc64640000e319f1803ffffffffffffff00001c000e003fc03ffc0fd807f00ffe0f8707c3fffc0fc0fe7e7c
  | 0, 9 => 0xff00e0f8707c0000000000000000000fffffffffffffffff00000000ffe007f003c03fff000fe01fcf0f00000007bc0000003cf0787800ff1f078f83ffffc0fc0018183cc0000e0006400003f03fcc6464ffffe0f8707fc00000000000000ffff1ce60e7fc00000000000000
  | 0, 10 => 0xffff1fff9bffffc0fc0ffffffff0000e0006400003f03ffe7e7c0000e0f8700000003f000fe7e7c00001c000e003c0000f00f1807bffff1ce60e7ffffffffff000000ffff00e0007c3fffffffffc7c7cffff00000000333338cb20000000000ffffffffffffc0fc0ffffff
  | 0, 11 => 0x3fffc0000f1f980f0f00000007bfc3c00f3cc16162ffff1ce60e6700000000000000000001ce600003fffc0000fdfd80ffff00e00064000000000000000cc0000e0006400003f032cc64640000ffffff803fffc0000ffff8000001c000e003f0038f80fd807f
  | 0, 12 => 0xff007f80000000000000000ff0000e0007c00003f03f000000fcf000e0007ffc3c38f3efdfdfffc0000e0006400003803ecc6464fcfc1ce60e7fc00000000000000ffff1ce60e673ffffffff0000000000ffff80003fffc0000cd6500ffff1c000e7bc00000000000000
  | 0, 13 => 0xfc0000e0007c00003803efc7c7cffff00e0006400003f03fcc6464fff0e0f8707fc000000000000000000ffffff803fffc0f00fffffb00001c000e00300000c00c10062ffff1c000e003fffffffffd807f0000000000003fc03ffc0000000ffffffffffffffc03ffc0ff807f
  | 0, 14 => 0xff000000007800003f03ffc787ccccc00e00064000038032cc6464ffff00e000673ffffffffcd65660000ff007f80003fc003f007f800000ff1fff9bc00000000339b9bffff0000007bffffffffff1f9fb00ffffffffffffffc0fc033ff9b00ff1f078f83c0003f03ffe7e7c
  | 0, 15 => 0xffffff803ffffffc0fffffff0f00000007bc0000003cc06060ffff00000000000000000fffffffcfc1ce60e7ffc3c00f3cf1f9fbffff00e0007fffffffffffdfdffffffff007f803ffffffffff807fff00e0f8707c3fffc0fc0018183ff0000e0007c00003f03ff07878
  | 1, 0 => 0xffff1ce60e7fff3f38fbefdfdfff0f0000000003fffc0f3c000000ffff1ce60e7fffffffffffdfdffffffffffffffc0003f03ffe7e7cffffe3fff1ffc03fc003f027f80ffffff007f80003fc003fff807fffff00e00064000038032cc6464000000e0000000003f000cc6464
  | 1, 1 => 0xccff1fe78fe7fffff8ff2cde5e70000e300718000000000032801900001c000e00330038c80cd0066ff001c000e0033003fcbfcd0066f0ff0000007bffffc0ffcf1f9fb0000e3007180000000000000000fcfc1ce60e7fff3f38fbefdfdffffff1ce60e673ffffffffcd6566
  | 1, 2 => 0xff00fff87ffc3fc03fffffffe7f0000e000700000003f000fe007cffff1cff8e7ffffffffffcd7fe6ccccffffffe7000000000000000ffcc1ce60e67000000000000000ff00ffff80643fffff03fffffe4cccc1fe60fe73ff338ff2cde567cccc1ce60e673ff33fff2cd6566
  | 1, 3 => 0xfcff1fe78ffffffff8ffefdfdff0000e300718000c00704002000000001c000e00000000000000000cccc1fe78fe7f33338cb2cde5e7ffcc1ce60e673fffffcbfcd656600001c000e003ffffffffffffffcccc1ce60e67333338cb2000000cccc1c000e00333338cb2cd0066
  | 1, 4 => 0xffffe00070003fffffffffe007cffff1c000e00330038c80cd00663300e31871980cc00734d329a19ffff0000007bc0003ffff00007bf0f00000007bfc3c00f3cffffff0000e319f198c00000000329a99ffffe3fff1ffc03fc003f32ff99ff00e0f8700000003f03ffe7e7c
  | 1, 5 => 0xffffe0f8707c000000000000000ffffe0f8707c3fffffffffe7e7c00001c000e00000038000cc006400001ce60e67000000000cd65660000000000003fc03ffc0f1807b0000e319f198fffffffffffffff0000000000003fffc0fc001818300ff1f078f83fffffffffffffff
  | 1, 6 => 0xffffe0fff07fc03fff03ffe7ffcff0000f8007c00000003f007e00ccccffff8e673ffff8cb2ffffe6ccff1fe78fe7c00000000000000ffff1ce60e67333338cb2cd65663333e319f198ccccc734d329a99cccc1ce60e673ffffffffffffff0000ff007f803fc000000ff8000
  | 1, 7 => 0xffff1ce60e7ffc3c00f3cf1f9fbffcc1ce60e6733333fcbfcd6566f0000000007800003803cfc787c00ff1f078f83ffffc0fc00000003300e0187018000000000000000cccc1ce60e67000000000000000ff00e3f9f1fcc0003f03ffefefd0000ffffff803fffc0000ffffff
  | 1, 8 => 0xcc001ce00e64330038cb2cd646600001ce60e00333338c80cd6566ffff1ce60e673ff33fff2cd6566fffc1ce60e7fff3f3ffbffdfdffff00e0f8707c00003f03ffe7e00ffff1f078f83ffffc0fc0018183f0f0000000003fffffffc000000ffff1ce60e7fffffffffff1f9fb
  | 1, 9 => 0xff00e0f8006400003f03ffe7e640000ffffffffffffffffffffffffff0e0f8707ffc3c3ff3fffffffffff1cff8e7ff33338cb2cd6566fcfc1ce60e7fff0038f80fd807f03ffff1fff83ffffc7fc1038383fffffffffffff33338cb2cd6566cccc1ce60e67303000c30c16162
  | 1, 10 => 0xcccc1ce60e673fc03ffc00000000000ff007f803fc000f00ff807bffff000000003ffffffc0000000ffff1cff8e7fc03fc003f007f80ff00e0f8707c00003f03fcc6464fff000e000673c3c3ff3fcd6566f0f01c000e7bff3c38fbcfdf9ffffcc1ce60e7f33333fcbffd7d7e
  | 1, 11 => 0xff00e0f8707c3fffffffffffffff0f0ffff807bffffc0f3cfffffb00001ce60e003f3f38f80fdfdffcccc1ce60e6733333fcbfff7f7ecccc1ce60e673ffffffffcd656600cc1c060e03333338c80cd0166ff00e000700000003f03ffe007cc0c01c000e63333038cb0cd6166
  | 1, 12 => 0xffff1cff8e7ff33ff8cbfcd7fe63333e01870180cccc734d321a18ffff0000007ffffffffffffffff0033e319f198ccccc0340329a99ffffe0fff07fc0003f03ffe7e7cccccffe67fe73ff33fff2ffe57f00001c000e00333338cb2cd6566cccc1ce60e67330038c80cd0066
  | 1, 13 => 0xfc00e0f8007c00003803efe7e7c000000000000003fc003f007f800f0fffffff8400003f0030e0604fcfc1ce60e7fffff3fffefdfdffcccc1ce60e673ff33fff2fde57f00001f000f803fc038fc0cd80670000e30071800cc007340328019cccc1ce60e67000038032cc6464
  | 1, 14 => 0xffff1ce60e67333ff8cbfcd65663333e30071800cccc734d328019ffff1ce60e7ff33338cb2cd6566cccc1ce60e67333300000cd65000000fffff0003fffc0000ffff80cc00e0f8706400003f032fe7e7c3300e018701800000700d321a180000ffff80003fffc0000ffff80
  | 1, 15 => 0xffff1ce60e6700003f03fcc6464fcfc1ce60e7ffffffffffffffffffffe319f1803ffffffff020200fc0000e0007c00000003cf07878f0f0e30071fbfcfc07f7cf3f9fbffff1c000e003ffffffffcd0066fcfc000000003f3f38fbe0000003333e319f198ccc007340328019
  | 2, 0 => 0xff00e000700000003f03f000000ffffe01870183ffffffff321a180000ffff8f803fffc0fc0ffff83fcfc1ce60e7fc0003803efc7c7cffff00ff807fffffc0fff01ff83cccc1ce60e67333ff8cbfcd7fe6f0f00000007bfc3c00f3cf1f9fb00001f078f83ffffc0fc0018183
  | 2, 1 => 0xe00000000038000cc6464ffff1cff8e7fc00000000000000ff0000f8007c00003803fcc7e64ffff1cff8e7ffffffffffffffffffffe30071803ffffffff328019cccc1ce60e673fffffff2cd6566ff00e0f8000000003f03ffe7e00ffff1cff8e7fff3ff8fbffdffff
  | 2, 2 => 0xffff1ce60e6733333fcbfcd656600001c000e0033003fc80cd0066cccc000000003ff33fff2000000ff00000000003ffffffff0000000303e319f18000c0c7041020200cccc1ce60e673ff33fff2ffe57fffff1c000e000000000000000000000e319f198ccccc734d329a99
  | 2, 3 => 0xffffffffffffffffc0000ffff80ff00fff87ffc00003f03ffe7e7c0000e319f180000000000020200cc001ce60e67000038032cd6566fff000e0007ffc3c3ff3ffdfdff0000ff007f8000003f000000000ffffffe67fe73ffffffffffe57fffff1ce60e673ffffffffffffff
  | 2, 4 => 0xccff1ce60fe7f33338ff2cd6567ffffffffffffc03fc003fffffff0000ffffff8003c3ff0c00e0604ff33e3f9f1fcc0003f03ffe7e7c3333e319f198c000000000000000000e00070003fc03ffc0ff807f00001ce60e003ffffffc0cd6566ffffe0f8707ffffffffffffffff
  | 2, 5 => 0xff00ff007f803fc03ffffff807fcc0000000000000038032cc0064ffff00ff807fc03ff803fcc7fe40000ff0000003fc000f00ff807bfcfc1ce60e7fff3f00000fdfd80cc001ce60064333338032cd6564ccff1fe78fe7f33338cb2cd6566ffff0000007bfc3fc0f3ff1f9fb
  | 2, 6 => 0x1c000e003fc03ffc0ff807fcc0000e0006400003f032cc646400001c000e00000000000000000fcfc1ce60e673fff3fffecd6566f3f0e018707bfc3c07f3df3fbfbffff1fff8fffffffc0fff01ff830000ff007f803f0038f80fd807ffcfc1c000e003f3f38fbefd807f
  | 2, 7 => 0x7bfc0000f00f1f9fbff00e0f8707c00003f000fe7e7c030fff1fff8003c3c70c10202003333e319f198cc0c0030c309899ccff1ce60e673ffff8ff2cd6566000000000000000038000fc007cffffffffffffc0003f000fe007ccccc1ce60e67333338cb2cd6566
  | 2, 8 => 0xcccc1ce60e6733333ffffcd657fffff0000007ffc3c00f3ff1f9fbfff00000007bfc3c00f3cf1f9fb0000e0f8707c00003f03ffe7e7c000000000000000000000ffffffcccc1ce60e67003300032006500ff00e0e0706400003f03ffe647cf0f00000007bfc3fc0f3ff1fffb
  | 2, 9 => 0x1c000e003fc03ffc0000000ff0000e00064000038032cc6464ffff1ce60e7ff33338cbfcd656600001f078f803fffc0fc0018183f0f01ce60e7ffc3c00f3cfdfdffffffe0f8707c3ffffffff0000000303e319f18000000000000000000001c000e00330038c80000000
  | 2, 10 => 0xffcc1ce60e673ff33ffffcd6566fffffffffffffc3c00f3cf1f9fb00ff1f078f83fffff8fc0cd81e7ffff1ce60e673c3c00f3cc16162ffff00ff807fc03fc003fffffffffff1f078fffffffc0fff0181830300e018700000000700102020000001ce60e00000000000000000
  | 2, 11 => 0xff00ffffffffc0003f03fffffffccff1fe78fe7fffffffffffffff0000ffffff843fffc0000ffff84ffff1ce60e673fc03ffc0cd0066cccc1ce60e670000000000000000f0fffffff8403c03f0c00e00040000ff007f803c003ff00ff807fff00e0fff07fc0003f03ffe7ffc
  | 2, 12 => 0xccff1ce78e67f33ff8cb2cd65e6ffffe0f8707fc0003f03ffe7e7cffff00ff807fffffffffffffffff0f0fffffffbc00000000000000ffffffffffffc0000003f000000ffff0000007ffffffffff000000ff00e0f8707c00003f03ffe007c0000ff007f803fc3fffc3ff867f
  | 2, 13 => 0xf0f01c000e633ffc3fffccd6166f000e0f8707800003f03cfe7e7c0000000000003c0038f00fd807f00ff1f000f803fffc0fc0018003fcfc1ce60e7fff3f38fbe000000f0f0e319f1fbfc3c00f3cf3fbfbf0f0ff007ffbfffc3fffcfff9ff0000ffff80003fffc0fc0ffff83
  | 2, 14 => 0xff00fffff07c3fffff03ffffffc0000e000700000003f03ffe7e7c0000000000003fc03ffc0cc006400ff1f078f83ffffc0fc0ffffffffff1ce60e673f3f38fbecd65660000ffff80003fffc0000ffffff00001f078f83c00000000018183cc0000e00064333338cb2cd6566
  | 2, 15 => 0xcccc00e60067003338032cc6564ffff1fe78fe7fffffffffcde5e7000000000000000038000cc0064ccff1fe78fe7ffffc0fc00181830303e319f18003c3ff0c30e0604fffcfcfe7e7fff3f3ffbfffffff00001c000e003c0000f00f1807bf0f01c000e7bfffc3fffcfdf9ff
  | 3, 0 => 0xff1c060e033fffc0fc0010102fffc1ce60e673f3f3ffbfcd6566ffff000000003fffff03f000000fc001ce00e7c3f0038fbefdfc7f00001ce60e67000000000000000fcf000e0007fc000000000000000000ffffffffc00000000fe7e7c0000ff007f803fc03ffc0f1807b
  | 3, 1 => 0xff001ce600643fffff03fcd65640000e0187018000000000321a18fcfc1ce60e673ffff8fbecd6566ffffffff8e673ffffffffffffe6fcfc00e0007c3f3f38fbefc7c7cffcc1cfe0e7f333338cbfcd7f660000e319f198c00000000000000ffccfcfe7e7f33333fcbfff7f7e
  | 3, 2 => 0x3030e3007198cccc0734c3298993333e319f198c0000700d321a18ffffe0f8707fc0003f03ffe7e7ccc0000e000643fc03fff2cc6464fffffffffffffffffffffcd6566ffffffffffffc00000000ffffff0000ffffffffc00000000000000ffff00007fffc0003f03f00007c
  | 3, 3 => 0xff007f803fc03f000ff807cff00fffffffc000000000000000f0f00000007bffffc0ffcf1f9fbffffffffffffc03fc003f007f80ffff00ff807fc000000000000000000e3fff1ffc0000000032ff99fc0000e0007c0000000000000000000ffffff80000000000ffffff
  | 3, 4 => 0xffff000000003fffc0f3c000000cc0000e000640000380320000000000ff007f803ffffffffffffff0000000000003fc03ffc0ff807ff0f01c000e7bc00000000000000ff001ce00e643fc03ffffcd6466ffffffffffffff3f38fbefdfdffffff0000007fc0003ffff00007f
  | 3, 5 => 0xff00078003c03fc00000001800000ff007f803fc03ffc0ffffffc0c01ce60e67303000c30cd6566ffff0000000033333fcbf000000ffff0000007bffffc0f3cf1f9fbfffffcfe7e7f3ffffffffff7f7e0000e00070000000070003200180303e319f1803ffffffffffffff
  | 3, 6 => 0xffff000000003fc03ffff000000ffff000000003c3c3ff3f000000ffffffffffffc0000003fffffffffffffff80003ffffffffffff8000001ce60e7fc00000000fdfdffcccc1ce60e6733f3ffcf3cf6766cccc000000003fffffff2000000ffffff007f803ffffffff000000
  | 3, 7 => 0x3333e319f198c00cc000d329a99ffff1ce60e673fffc0000cd6500ffcc0000000033333fcbf000000ffff1f078f83fffffffff01818300ff000000003fffc0fc000000000001ce60e67333300000cd65660000e319f198c00000000ffffff00001ce60e00333300000cd6500
  | 3, 8 => 0xffff1c000e7bffffffffffdf9ff00ffff07ff83fffffffc0ff81ff00001f000f803fc000fc0018003ffffff007ffbc00000000000000ff00e0f8707c00003f03fffffff0000ff007f803ffffffc0ff81ff3333e319f198ccccc734d000000cc0000e00064000000000000000
  | 3, 9 => 0xffffffffffffffffc0fc0018183ffffffffff80000000000000000ffff1ce60e673ffff8cb2cd6566ffffe3fff1ffc0ffc707f027f80cfcf1cff8e673333f8cb3cd6766ff00e0f8707c00003f03ffe7e7cffff000000003ffffffff018183ff00e0f8707c00000003cfe7e78
  | 3, 10 => 0xffff0000007fc0000003f0000000000000000003ffffffc0ffffff0000ff007f803fc03ffc0ff8000ffffffff807fffffc003fffff80ffffe319f198fffffffff000000ffff00ff807fc03c0003c0079800f0fe3fff18400c3c7043020600ffffffffffffffc03ffc0000000
  | 3, 11 => 0xff00e000707800003f03ffe787c0000e0f8707c000000000fe7e7c00001c000e00000000000000000000000ff80003fffc0000007f80cccc1ce60e67333338cb2ffffff3300e319f0180cccc700d329a983330e0187018cc0c0730d329a990f0fffffff8403c3ff0c3000000
  | 3, 12 => 0xe0ff8000003fc0000fe7f80cccc1ce60e673ffff8ff2cde5e70000ff007f8033003fc80ff007ecccc1ce60e6733333fcb2cd6566000000ff807fc00000000007f80ffff1fff8ffffffff8fffcdffe7cccf1fe78fe733f3f8cf2cd656600ff1fff8fffffffc0fc001ff83
  | 3, 13 => 0xffff00000000003fc003f00000000001ce60e67330038c80cd6566f3f3e319f1fbfc3c00f3cf1f9fbffff00007fffc0003ffff000000ffff00ff807fc03fc003f000000cccc1ce60e67333300c800101020000ffffff8403c3ff0c30e0604fc001ce6007c3f3f3803efdfdfc
  | 3, 14 => 0xff007f80000000000ff807fffcc1ce60e6700003f03f000000f0000000007bc0000003cf1f9fbff000000007800003f03ff07878ff00e0f8707c00003f03ff078780000ff007f803fc03ffc0fe007ccccc1ce60e67000000000cd6566ffff00ff807ffffffffff007f80
  | 3, 15 => 0xfcfcffe67fffffff3fffefffdff0000e319f1800cccc7340329a99ffcc1ce60e67333338cb2cd6566ffff000000003c3c00f3c000000cccc1cff8e7ff33338cb2cd7fe6f000e0f8007800000003cfe7e7800ff1f078f83c000000000000000000ffffffffffc03ffc0ffffff
  | 4, 0 => 0xff00e0f8707c000000000fe7e000f0f00007f8400003f0c3000004f0f0fffffffffc3c00f3cffffffffff00ff807fc0000003f007e00ffff00ff807fc3ffff0ff0e7f84ffff000000003ffffffffffffff0000000000003ffffffff0000003333e319f198ccccc0000329a80
  | 4, 1 => 0xcccc734d329a99f0f0fffffffbffffffffcfffffff0f00000007bfffffffffffffff00000000000000003ffff00007ffff0fff87ffffffc3fffffffffff0f0e000707bfc3c3ff3cfff9ffffff000000003fc03ffc0000000ff00e0f8707c00003f000fe007c
  | 4, 2 => 0xffffff840000000000e0604fffffffffffffffff8cb2ffffe60000fffff0003fffff000fffffcccccfffffffff33338cb2ffffffccccfce67e6733333fcb2ff657eccccffe67fe7000000000000000ffffffff8000000000000000000f0f0ff007ffbc00000000000000
  | 4, 3 => 0xffff80003ffffffc0ffff80f0f0ffff807bc00000000000000ff00e0f8707c00000003cf078780000ff007f80330038c80cd0066ff00e0f8707c3fc03fffffe7e7c00ff00000f83c00000fc0000003ccccffffffe73fffffff2ffffff0000ffff80003ffffffffffffff
  | 4, 4 => 0xff00e0f8707c000038032cc64640000e0007000000000000000000ffffff007ffbffffffffffff9fff0ff1f078ffbffffc0ffcf1f9fbfffffff87ffc3fffffffffffe7f00000000000000003f000000000ff00fff87ffc3fc03ffc0ff807ff000e000707800003f03cfe787c
  | 4, 5 => 0xff0070003fc03f000ff807cffffff007f80000000000000000ffff00ff807ffc3fc0f3ff1fffbffffffffffffffffffffffe7e7cfffffffffffffffffffffff807f003303018180ccccc0340008081000000007fffc0000000000007ffffffffffffff3333fcbfff7f7e
  | 4, 6 => 0xfff0fffff07ffffffff3fffffff00ffffff8f83ffffc0fc0ffff83fcfcffff8e7ffffff8fbeffffffff00ffff80003fffff03fffff80ffffffff807bffffffffffffffbfff00000007bfc3c3ff3ff1f9fb000f1f078f8003c3c00c000000000000000000003c3ff0c30e0604
  | 4, 7 => 0xffffff007f803fc03ffc0ff807fffffffffffffffffc0f3cfffffbfffffffffffffc3c3ff3ffffffff0f0000000003ffc3fffc000000333300198018c00cc000d001a80fffffffffffffff33fff2ffe57fff00000000003fc03ffff0000000f0f00ff80040003c0003000600
  | 4, 8 => 0xfff0e0f8707ffc3c00f3cf1f9fbfffffffffffffffc3fffcfff9ffffffffffff803fffffffffffffff0f0ff007ffbfc3c00f3cf1f9fbffccfcfe7e7f000000000000000fff0000000003c3c3ff3f000000ff00000000003fffff03f000000ffccfffffe7f3fffffcbffffffe
  | 4, 9 => 0xffffffffffffffffff03ffffffc0000ffffffffffffc0000ffffffffff000000003fffc00000000000000e00070003fc03ffc0fe007cffccfcfe7e7f333338cb2cd6566ff00fffffffc3ffffffffffffff0000fc007e0033003fc80ff007eff00fff87ffc000000000000000
  | 4, 10 => 0xf0f00000007bfffc3fffcf1f9fbccccffe67fe7333338cb2cd6566ffffffff80003fffc0000ffff80ffffffffffffffc03fffffffe7ffffffffffffffffffffffffff80cc00e0e0706400003f032fe647cff0000000000000000000000000
  | 4, 11 => 0xffffffffffffffffffffff1f9fbff00fffff07c3fffc0000ffff80fffffffffffffffffffc0fffffffffffffff07c3fffffffffffffcffccfffe7fff3ff33ffffffff7fff00fffff07c0000000000000000000e00070003c003ff00ff807f0000ff0000003fc03ffc0ff8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc0028e01464111138432cc6464ff008090400015557f53f562e28ffffffffffffeaaaa4ac0a9d1d7aaaaffff8052bfffd202bffff805555ff407fad7fc03ffd4ff807fff00a8f0546415557f53fde6e6cf0f0452aa2fbfc3c09f3cf1f9fbffffd7bfebfbeaaaa4ac0a1d1d3
  | 0, 1 => 0xff00e8f8747c15557f53ffe7e7ccccc3ce61e67333338cb2cd6566ffff929549002aaaa4ac0000000ffffbaf55d643ffffffffde6e6caaaa00bf8052803fc002b007f80ffffffffffffeaaaa4ac0a9d1d7fffffffffffffffffffffffffffffffd7bfebfbfebeadffcf1f9fb
  | 0, 2 => 0xff00a8d0542415557f53fde2e6cffff929549003ffffffff562e28aaaaffff8052bfffd202bffff805555ff407fad7fc03ffd4ff807fffffffffffffffffffffffffffffffffafd7d7c3fffffffffe7e7caaaaffff8052bfffd202bffff805555ff407fad7fc03ffd4ff807f
  | 0, 3 => 0x5555ff407fad7fc03ffd4ff807ffc0068e8347c15557b53ffe7e7c5555ff407fad7f803dfd4fd807fcc0028e0146415557b53fde6e6c555500007fad40002dfd400007f5555ff407fad7fc03ffd4ff807f33ffd71feb9beaaa84ac021919300000000000015555b53f562e28
  | 0, 4 => 0xff17078b83eaaa80ac00181835555922ac952bfc03ffd45651a8ff00a8f0546415557f53fde6e6cff00e8f8747c15557f53ffe7e7cf0f0452aa2fbfc3c09f3cf1f9fbffff929549003ffffffff562e28ccc02ce21667313138c32cd6566aa5517b80bd16a9540aeb01fe03
  | 0, 5 => 0x5555ff407fad7fc03ffd4ff807fff00e8f8747c15557f53ffe7e7cff55fff07fed7fd57ffffffee7f5500a840542415403f514de006c00ff7f6fbfffeaaa80ac0a9d1d7ff00a8f8547415557f53fde7e6c5555ff407fad7fc03ffd4ff807fee0028f8147415557b53fde7e6c
  | 0, 6 => 0xf0f0452aa2fbfc2809f14f1d1fb5555ff407fad7fc03ffd4ff807f5555ff407fad7e802dfd4f9807f00006d6ab6ffc00000000a9d1d7aaaaffff8052bfffd202bffff80f0f0452aa2fbfc3c09f3cf1f9fb44443c401e25330038c90cd0066ffffffffffffeaaaa4ac0a9d1d7
  | 0, 7 => 0xff00e8d0742c15557f53ffe2e7c44002840142415557b53fde2e6ccc0028e0146415557b53fde6e6c00000000000015555b53f562e28fffffffffffffffffffffffffffff00a8f054640000240008840445555be405f253fc03ffd4df006e00ff570fab9beaaa80ac0219193
  | 0, 8 => 0xaaaa00bf8052956a9b5145651a8ff008592c283d5557f53f57afabffff929549003ffffffff562e280f0fbad55d0403c3f60c30e0604cccc38e41c64333338cb2cc646400000000000015555b53f562e285555ff407fad7fc03ffd4ff807f00ff7a6d3d7c2aaa80ac0a85054
  | 0, 9 => 0xff00e8f8747c000024000a8505400006d6ab6ffd5555b53fffffff55aae847f42e956abf514fe01fcf0f0452aa2fbfc3c09f3cf1f9fb00ff17078b83eaaa80ac0018183cc0028e0146415557b53fde6e6cffffffffffffeaaaa4ac0a9d1d7ffffffffffffeaaaa4ac0a9d1d7
  | 0, 10 => 0xff570fab9beaaa80ac0219193ff00a8f0546415557f53fde6e6cff00e8f8747c15557f53ffe7e7c5555ff407fad7e802dfd4f9807fffffffffffffffffffffffffffffffffafd7d7c3fffffffffe7e7cffff929549003bbbbcef244242000006d6ab6ffc00000000a9d1d7
  | 0, 11 => 0xaaaad7bf8052bfffd202bf7ff80f0f0452aa2fbfc3c09f3cf1f9fbffffbef75f672aaaa4ac0894146aaaaffff8052bfffd202bffff80ffffbaf55d642aaaa4ac0884044ff00a8f0546415557f53fde6e6cfffffffffffffffff6aebffffd754547d403ead7f0039f94fd807f
  | 0, 12 => 0x5555ff407fad6a8024ac0a98057ff00e8f8747c15557f53ffe7e7cfcf06deab6fffd3d39f3efdfdfffe00a8f0146415557b53fde6e6cfcfc7deebeffea2a20a80a9d1d7ffffbef75f673ffffffffdf6f6eaaaaffff8052bfffd202bffff80ffffffffffffeaaaa4ac0a9d1d7
  | 0, 13 => 0xfc0068e8347c15153953efc7c7cffffbaf55d643ffffffffde6e6cfff0edfaf6ffe82824a00a9d1d7fffffffffffffffffffffffffff44443c401e25320028c90c90066ffffffd57fad7ffffffffffae7f5555920049003fc03ffd4560028ffffffffffffffeabffd4ffd1ff
  | 0, 14 => 0xff00e8f8747c15557f53ffe7e7ccccc38e41c64333338cb2cc6464ffffbef75f673ffffffffdf6f6e5555ff407fad6a9564aeba9ae570000450aa29bc00000000219193ffffd7bfebfbffffffffff7fffb00ff572fabdbeaaa80ac021d19300ff17078b83ffffdbfff57afab
  | 0, 15 => 0xffffffffffffffffffffffffffff0f0452aa2fbfc3c09f3cf1f9fbffff929549002aaaa4ac0000000fcfc7deebefffe3e29fbcf9f9fffffffffffffffffffffffffffffffffffd57fad7ffffffffffae7fff00e8f8747c000024000a85054ff00e8f8747c15557f53ffe7e7c
  | 1, 0 => 0xffffffffffffffbfbdffefdfdfffafa929500003fffdbf3f562e28ffffffffffffffffffffffffffffffffffffffffffffffffffffffaaaa00bf8052803fc002b007f80aaaa6dd536ad403fc002ba9ae57ffffbaf55d643bbbbcef2cc6464ff00a8f0546415557f53fde6e6c
  | 1, 1 => 0xccff3fe79fe7fbbbb8ef2cde5e70000410020884000000002080115555be405f253b803ced0cd0066ff44bcd05e2537557fdbfdf2e6ef0ff572fabfbfebe89ffcf1f9fb1111c3006188488004240208011fcfc7deebeffff3f39fbefdfdffffffbef75f673ffffffffdf6f6e
  | 1, 2 => 0xff55fff87ffd7fd57fffffffe7f5500e840742c15403f514fe007cffffbeffdf77bffffffffdf7feeffffffffffffeaaaa4ac0a9d1d7ffccbcf65e67222224880894146ffaaffffd476bfffff53fffffecccdd3fe61fe77bb338ef2cde567ddddbee65f673ff33fff6df656e
  | 1, 3 => 0xfcff7fefbfffffbfb9ffefdfdff01018200410000c00604002000044443c401e25220020880890046cccc3de69ee7f33338cb2cde5e7ffeebef75e673fffffdbfdf6f6e44443c401e2537557bdbfdf2e6ecccc3ce61e67333338cb2cd6566cccc3cc41e25333338cb2cd2466
  | 1, 4 => 0xfffffad57d2c3fffffffffe2e7cffffbed55f253baabced0cd00663311c31861984cc44734d329a19555500006ba940002dfd400007bf0f0452aa2fbfc3c09f3cf1f9fb00004108a098c00000000209091aaaa41bfa0dac03fc002b20ff91ff00e8f8747c15557f53ffe7e7c
  | 1, 5 => 0xfffffafd7d7c2aaaa4ac0a85054fffffafd7d7c3fffffffffe7e7c44443c401e25330038c90cd006600002c6216670000000008941465555d7006ba97fc03ffd4f7807b00004108a098d5555b53f76beb900000000000000000000000000000ff17078b83ffffdbfff57afab
  | 1, 6 => 0xffaae8fff47e957fff53ffe7ffcaa0000b8005000154002b007e00eeeeffff9e77bffffacbbffffe6ccff3fe79fe7eaaaa0ac089c1c7ffffbef75f673bbbbcef2cd65663333c319e198ccccc734d329a99cccc3ce61e6737777bdbfdf6f6e5555ff407fad7fc036ac0ff8057
  | 1, 7 => 0xfffffffffffffebeadffcf9f9ffffccbcf65e6737777fdbfdf6f6ef4006868347c15143953cfc787c00ff17078b83eaaa80ac00181833300c0186018000004000201010cccc3ce61e67222220880894146ff00e9f8f4fcd5557f53ffefefdaaaaffffb6ffffffd202bffffd7
  | 1, 8 => 0xcc443ce01e65331138cb2cd6466cccc3ce61e67333338cb2cd6566ffffbef75f673ffbbfff6df656efffcfdfefeffff7f7ffbfffffffff00e8f8747c15557f53ffe7e7cffff9797cb83eaaaa4ac0018183ffff929549003ffffffff562e28fffffffffffffffffffffffffff
  | 1, 9 => 0xff00e8f8547415557f53ffe7e6c00006d6ab6ffd5555b53ffffffffff0edfaf6fffd7d7ff3fffffffeeee3cff9e77b33bb8cb2cd75e6fcfc7deebeffff2a39f94fdd1ff03ff9717cb83eaeac6ac1038383fffffffffffffbbbbcef2edf5f7cccc3ce61e67323228cb0c96166
  | 1, 10 => 0xddddbee65f673fe23ffd4df416e5555ff407fad7fc03ffd4ff807fffff929549003ffffffff562e28eeee3cff9e77a23fe08ab897fc6ff00e8f8747c15557f53ffe7e7cfff0acf256673d7d7ff3fdf6f6ef4f47d6abeffff3c39fbcfdf9ffffccfcfe7e7f37777fdbfff7f7e
  | 1, 11 => 0xff00e8f8747c15557f53ffe7e7cfafaffffa2fbffffdbf3ffffffbfcfc7deebeffff3f39fbefdfdffcccc3ce61e6737777bdbfdf6f6ecccc3ce61e6737777bdbfdf6f6e44cc3c461e27332238c90cd0166ff00e8d0742c15557f53ffe2e7cc4c43c621e67333038cb0cd6166
  | 1, 12 => 0xeeee3cff9e77b33ff8cbbcd7fe63333c21961180cccc734d321a1800000000000015555b53f562e2800334309a198c88880240209091ffaae8fff47e957fff53ffe7ffcddddffe67fef7ff33fff6ffe57f44443c401e25331138cb2cd2466cccc3ce61e67332238c90cd4166
  | 1, 13 => 0xfe00e8f8347c15557b53ffe7e7c00000000000000154002b002e000f0fbad55d0403c3f60c30e0604fdfdffeeffffffff3fffefffdffddddffe67fef7ff33fff6ffe57f44553f401fa57b8038ed0cd80671111c30061884cc007344328019cccc3ce61e67333338cb2cd6566
  | 1, 14 => 0xeeee3cf71e67333ff8cbbcd6f663333c31161884cccc734d328a19fffffffffffffbbbbcef2edf5f7cccc3ce61e673333308a2cd6546ffaafffff47ebffff602bffffd4ff00e8f8747c15557f53ffe7e7c3300c018601804444710d321a18ffffffffc952bffff6aebffff80
  | 1, 15 => 0xffffbef75f673ffffffffdf6f6efcfc7deebeffff7f7bfbfffffffffff929549003ffffffff562e28fc0068e8347c14142953cf8787cf1f1c72ae3fbfcfc0ff7cf3f9fbffffbed55f253ffffffffdf2e6efcfc108408003f3f39fbe542c283333c319e198ccc887344329099
  | 2, 0 => 0xff00e8d0742c15557f53ffe2e7cffffd29d69183ffffffff763e38aaffffff8bd3ffffd2aebffff83fcfc7deebeffff3f39fbefdfdffaaaa00bf8052803fc002b007f80cccc3ce61e67333778cbbcd6f66f5f5d72aebfbfebc2dffcf1f9fb000005028283c00000000018183
  | 2, 1 => 0xcc0028e01464111138432cc6464eeee3cff9e77a22aa08808951c6ee0028f8147411157843bcc7e64eeee3cff9e77b77ffbdbfdf7feeffffd39569887ffffffff76ae39ffffbef75f673ffffffffdf6f6eff00e8f8405015557f53ffe7e28fefe7dffbeffff3ff9fbffdffff
  | 2, 2 => 0xffffbef75f673ffffffffdf6f6e5544bc405e2537403fd94df006edddd928449003ff33fff6562428ffff929549003ffffffff562e2803038211410000c0c6041020200cccc3ce61e6737733bdb6df656effffbed55f252aaaa4ac089004600004108a098c4444310d329a99
  | 2, 3 => 0xfffffffffffffffff6aebffffd7ff55fff87ffd7fd57fffffffe7f000000000000000000000000000cc002ce21667111138432cd6566fff0edfaf6fffd7d7ff3fffffff5555ff407fad7fc03ffd4ff807ffffffff77fef7ffffffffffef7fffffbef75f673ffffffffdf6f6e
  | 2, 4 => 0xccdd3ce61fe7733338ef2cd6567aaaa6dffb6ffc03fc002ba9ffd70f0fbad55d0403c3f60c30e0604ff33ebf9f5fcddddff77ffefefd3333c319e198c888842402090915555ff407fad7fc03ffd4ff807fffffbef75f673ffffffffdf6f6efffffffffffffffffffffffffff
  | 2, 5 => 0xff55ffd07fad7fd57ffffffae7fcc0028c01424111138432cc2464eeaa28ff9476913ff843bcc7fe45050ff4022a97fc01bf14ff807bfcfc7deebeffff3f30aaafdfdd7cc883ce61466333338432cd6564ccff3fe79fe7fbbbb8ef2cde5e7fafa45bfa2fbfc3fc9f3ff1fffb
  | 2, 6 => 0x44443c401e2537403bd94df006edd00a8e0546415513f536de646c5555be405f252a8024ac0890046fdfdbee65f673fff3fffedf6d6ef3f0c53ae2fbfc7c4ff3df3fbfbaaff17bf8bd3eabfc0aeb01ff835555ff407fad7f803dfd4fd807ffcfc7dc43ead7f3f39fbefdac7f
  | 2, 7 => 0x5050452aa2fbfc0009f14f1d1fbff00e8f8747c15557f53ffe7e7c030f9215490002c2c60c10202003333c319e198cc8c8534c309899ccff3ee71f673bbbb8ef2cd656654006840342c150039514fc007cffffffffffffffeabffd4ffd1ffddddbee65f673bb33cef2cd6566
  | 2, 8 => 0xcccc3ce61e67333339db6cd656ef0f0452aa2fbfc3c09f3cf1f9fbfff0c5bae2fbfc3c2df3cf1f9fb00006868347c15555b53ffe7e7c000000000000000000000000000cccc3ce61e672233208a2896546ff00e8f0746c15557f53ffe6e7cf0f0452aa2fbfc3d49f3ff1fffb
  | 2, 9 => 0x5555be405f253fc03ffd4df006eff00a8f0546411113c432cc6464cccc3ce61e67333338cb2cd656600ff17078b83eaaa80ac0018183f0f06d6ab6fffc3c09f3cf9f9fffffffafd7d7c3fffffffffe7e7c03038211410000808404000000044443c401e25330038c90cd0066
  | 2, 10 => 0xffddbef65f673ff77ffffdf6f6efffffffffffffebeadffcf9f9ff44ff3f479fa7fbaab8ed0cd81e7ffffbef75f673ebeadffcd9696eaaaa00bf8052803fc002b007f8000ff17078b83eaaa80ac0018183030080104000004046001020200cccc3ce61e67222220880894146
  | 2, 11 => 0xff00edfaf6ffd5557f53fffffffccff3fe79fe7fffffbfffdfefefaaaaffff9456bfffd202bffff84ffffbef75f673feabffd4df416eddddbee65f672aa224ac08941460f0fbad55d0403c2b60c00e00045555ff407fad7fc03ffd4ff807fff00e8faf47e95557f53ffe7ffc
  | 2, 12 => 0xccee3ce79e67b33bb8cb2cd65e6ff00e8f8747c15557f53ffe7e7caaaa00bf8052957fdb53f567fa8ffffffffffffeaaaa4ac0a9d1d7ffffffffffffeaaaa4ac0a9d1d7ffff929549003ffffffff562e28ff00e8f8747c15557f53ffe7e7c5555ff407fad7fc17ffd7ff867f
  | 2, 13 => 0xf5f5be625f673ffc3fffcdf696eff00e8f8747c15557f53ffe7e7c54506d4036ad7d0039f14fd807f00ff17050b816aaa80ac0018003fcfc7deebeffff3f39fbefdfdfff0f0452aa2fbfc3c09f3cf1f9fbf5f5ff6afffffffc3fffcfff9ffaaaaffff8052bfffd202bffff80
  | 2, 14 => 0xffaafffff47ebfffff53ffffffc5500e840742c15557f53ffe2e7c5555ba405d243fc03ffd4de006c00ff17078b83eaaa80ac0018183ffffbef75f673fbfbdffedd6d6eaaaaffff8052bfffd202bffff80000005028283c00000000018183cc0028e01464111138432cc6464
  | 2, 15 => 0xcc8828e61466113338432cc6564ffffbff7dfe7fffffffffdfefef440028401424110038410cc0064ccff3fe79fe7eaaaa0ac089c1c703038211410001c1d6043060600fffcfdfefeffff7f7ffbfffffff54547d403ead7e0029f94f9807ff5f5ff6afffffffc3fffcfff9ff
  | 3, 0 => 0xff16070b032aaa80ac0010102fffcbcf65e673f7f7ffbfdf6f6effff929549003ffffffff562e28fc547de83efd7f1539fbefdfc7f00002c621667000000000894146fcf06deab6ffe82820a00a9d1d700006d6ab6ffc00000000a9d1d75555ff407fad7fc03ffd4ff807f
  | 3, 1 => 0xffaabef754663fffff53fdf6f6c000040082018000000000201010fefebef71e673ffffbfbfdf6f6effffffffdf77bffffffffffffeefcfc78ec3c7c3f3f39fbefc7c7ceecc3cfe1e77333778cbbcd7f6600004108a098c00000000209091ffccfcfe7e7f37777fdbfff7f7e
  | 3, 2 => 0x3131c308e198cccc0734c3298993333c319e198ccccc734d329a99fffffffffffffffffffffffffffdd55bae05d643fd13fff6de646cfffffffffffffffffffffffffffffffffffffffeaaaa4ac0a9d1d700006d6ab6ffc00000000a9d1d7555500007fad40002dfd400007f
  | 3, 3 => 0x5555ff407fad7fc03ffd4ff807fffffffffffffeaaaa4ac0a9d1d7f0f0452aa2fbfc3c09f3cf1f9fbffffffffffffeabfe4aeba9ffd7aaaa00bf8052802a800000051800000412aa0dac0000000020d191fc0068e8347c000020000a8505400006d6ab6ffc00000000a9d1d7
  | 3, 4 => 0xffff929549003ffffffff562e28cc0028e01464111138432cc64645555ff407fad7fd57ffffffae7f00000000000015401b514560028f4f47d6abeffea2820a80a9d1d7ff55bef05f653fd57ffffdf6e6effffffffffffffbfbdffefdfdff000000000000000009514000028
  | 3, 5 => 0xaa00078002802a800000001805555ff407fad7fc03ffd4ff807fc0c02c621667303008c30c96166ffff929549003ffffffff562e28ffffd7bfebfbffffffffff7fffbfffffeff7f7f3ffffffffff7f7e1100c000600804400710432001803038211410015d5df57f562e28
  | 3, 6 => 0xffff929549003ffffffff562e28ffff929549003ffffffff562e2800006d6ab6ffc00000000a9d1d7ffffffffc952bffffffffffffa800006d6ab6ffc00000000a9d1d7cccc3ce61e6733737acb3cf6766ffff929549003ffffffff562e28ffffffd57fad7ffffffffffae7f
  | 3, 7 => 0x22224119a098c00cc0009209a91ffffbef75f673ffff6aebdf6f46ffcc9094480037777fdbf562e28ffff9797cb83fffffffff57afab00ff120509002aaa80ac000000088883ce61667333310022cd654600004108a098c00000000209091cccc3ce61e673333308a2cd6546
  | 3, 8 => 0xfffffffffffffffffffffffffff55ffff47ffafffeabffd4ff81ff005517000b816a8000ac0018003ffffffffffffeaaaa4ac0a9d1d7ff00e8f8747c15557f53ffe7e7c5555ff407fad7fc03ffd4ff807f3333c319e198ccccc734d329a99cc0028e01464000020000884044
  | 3, 9 => 0xffffffffffffeaaaa4ac0a9d1d7ffffffffffffeaaaa4ac0a9d1d7ffffbef75f673ffffeefbdf6f66abab82bfc15280ffc606b027f80cece3cf71e673333f8cb3cd6766ff55faf87d7c3fd57fffffe7e7cffff929549003ffffffff562e28ff00e8f8747c15557f53ffe7e7c
  | 3, 10 => 0x15555b53f562e285555ff407fad7fc03ffd4ff807faaaaffff8052bfffd202bffff80ffffd39de998fffffffff76beb9aaaa00bf8052803e800280079800b0b8295410000c3c6043020600ffffffffffffffeabffd4ffd1ff
  | 3, 11 => 0xff00e8f8747c15557f53ffe7e7c00006868347c000000000a8505454547d403ead6a0020a80a98057aaaa92bf8052bfffd202b567f80cccc3ce61e67333338cb2cd65663322c319e0188cccc710d329a983330c118e098cc4c4730d329a990f0fbad55d0403c3f60c30e0604
  | 3, 12 => 0xaaaae8ff8052957fd202bfe7f80cccc3ce61e67333338cb2cd65665555ff407fad7fc03ffd4ff807fddccbce65e6737733fdb6df656e0000002a8052800000000005180eeff3fff9ff7fbbff8efbcdffe7cccf3ee71f6733b3b8cf2cd656600ff172f8bd3eaaa80ac001d183
  | 3, 13 => 0xaaaa00950000003fc002b002e0044443c621e67330038c90cd4166f3f3c73be3fbfcbc8df7cf1f9fb555500007fad40002dfd400007faaaa00bf8052803fc002b007f80cccc3ce61e672222208808941460000284014040141520030e0604fca87deeb47ebf3f3953efdfdfc
  | 3, 14 => 0x6d4036ad400000000a98057ffccbcf65e6737777fdbfdf6f6ef000452aa2fbd4140953cf1f9fbff00c0b8607815557f53ff67e78ff00e8f8747c15557f53ffe7e7c5555ff407fad7fc03ffd4ff807fcccc3ce61e67222220880894146ffff92bfc952bffffffff567fa8
  | 3, 15 => 0xfdfdffeeffffffff3fffefffdff3333c319e198ccccc734d329a99ffccbcf65e6733333ccb2cd6566ffff929549003ebeadffc502828cccc3cee9e77b33338cb2cd75e6fa00e8f8207815555b53ffe7e7800ff17078b83eaaa80ac00181835555ff6affffffc03ffd4ffd1ff
  | 4, 0 => 0xff00e8f8747c15557602bfe7e54050500005d040000240c0000004f0f06d6ab6fffc3c09f3cf9f9ffaaaa00bf8052803fc002b007f80aaaa00bf8052817fd202b067f80ffff929549003ffffffff562e2800000000000015555b53f562e283333c319e198ccccc6249329a91
  | 4, 1 => 0x4444310d120a08ffffffffffffffffffffffffffff0f0452aa2fbfd7d5bf3ff7fffb000000000000000009514000028fff5fffafffffffd7fffffffffff5f0ed6af6fffd7c3ff3cfff9ffffff929549003feabffd4560028ff00e8f8747c15403f514fe507c
  | 4, 2 => 0x28401404000000000080004fffffffffffffffffeefbfffff7ffaafffff47ebfffff53ffffffccccc7deebefff33338cb2edf5f7ddccfce67e6f37733fdb6ff657eddddffe67fef6aa224ac0a9c157ffffffffc952aaaaa4ac0a9d180f5f5ff6affffeaa824ac0a9d1d7
  | 4, 3 => 0xffffffffc952bffffffffffffa8fafaffffa2fbeaaa80a00a9d1d3ff00e8f8747c14142d53cf8787c5555ff407fad7b803ced0ed8077ff55faf87d7c3fd57fffffe7e7c005500000b81400000ac0000003fffffffffffffffffffffffffffaaaaffff8052bfffdb53fffffa8
  | 4, 4 => 0xff00e8f8747c11113c432ec74745500e840742c000024000a80054ffffffffffffffffffffffffffff0ff572fabfbfebe89ffcf1f9fbfffffffd7ffd7fffffffffffe7f55008000400015403f514560028ff55fff87ffd7fc03ffd4ffd07ff500e868747c15543f53cfe787c
  | 4, 5 => 0x5500ff40742c3fc03f514ff807cffffffd57fad6aaaa4ac0a98057fafa45bfa2fbfc3fc9f3ff1fffbffffffffffffffffffffffffffffffffffffffffffffffffffffff003303018180c888802400080810000000036ad400000000000057fffffffffffffffffffffffffff
  | 4, 6 => 0xfffafffff6fffffffff3fffffffaaffffff8bd3ffffd2aebffff83fefeffffbefffffffbfbfffffffffaaffffc052bfffff53fffffa8ffffffffebfbffffffffffffffbfff0c5bae2fbfd7d7ff3ff7fffb000f120509000282800c0000000000000000000014152003060600
  | 4, 7 => 0xffffffd57fad7feabffd4ff807ffffffffffffffffffffffffffffffffffffffffffffffffffffffff5f5920049003ffc3fffc562828222200198010800cc0009001a80fffffffffffffffbbfff6fff5ffff55929049003fd57ffff562e280a0a009500000003c0003000600
  | 4, 8 => 0xfff0edfaf6fffc3c2df3cf9f9fffffffffffffffffebfffcfff9ffffffffffffffffffffffffffffff5f5ff6afffffebc2dffcf9f9ffffccfcfe7e7f222224880a95156fff0809040003d7d7ff3f562e28ffaa929540003fffff53f562e28ffeefffffe7fbfffffdbffffffe
  | 4, 9 => 0xfffffffffffffffffffffffffffaaaaffffb6ffffffd202bffffd7ffff929549003ffff6aeb562e005555fa407d2c3fc03ffd4fe007cffccfcfe7e7f33333ccb2ed7576fffffffffffffffffffffffffff5544fc407e2d37403fd94ff007eff55fff87ffd6a8024ac0a9d057
  | 4, 10 => 0x5555920049002a8024ac0000000f5f5d72aebfbfffc3fffcf7f9fbddddffe67fef7bb33cef2ede577ffffffffc952bffff6aebffff80ffffffffffffffffffffffffffffffffffffffffffffffffffffffdd00e8e0746c15513f536fe647cff0080904000000024000000000
  | 4, 11 => 0xfffffffffffffffffffffffffffffaafffff47ebffff602bffffd4ffffffffffffffffffffffffffffffffffffd7ebfffffffffffffcffddfffe7fff7ff77ffffffff7fffaafffff47eaaaaa4000a9d1d45550ed4076ad7d403ff14ff807f5555ff4049003fc03ffd4ff8028
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 608 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 608 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 608 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 608 then wireAt i else 0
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
  | 6 => 28
  | 7 => 560
  | 8 => 494
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf8729926f5606d22e81c4b53dfdec659d63abd46d0aae6b0c86872e6c2ba794cc1c50b69bf575509bc8857c1b8cd2fae9647a35895932e6088a9c74c7935cf63760007bf7416b20b6ff4456f3a7f170233d05b8e2e78cfac27bb723021378f701fecd7c21641fefc156ec5da11ecef2f
  | 7, 0 => 0x218e6eda21811b9d20e55250205b4efb202c095d1ff036351e0615001daf3f791cf51ab41cbc460c1cb7cc3f1caf01861b9c066d1b03988019a372361935201219011df918780cfb17bf34b41666cf1b1545a54613675ed812f79db512373fbc12344f22120d0f3e11bef239105fae6e101631ce0f3ad1d20e09b2580ddfc2d80db22c3a0d3721ed0cd661dd0b3557900a6e173a0a448bfe0a3ba75e09380fd408ff05a5083dc174080d9ecc07afb533077c0398072f7f9a071d76d306eb5efe06d864de06b831c8060dadcc0538722e04bc7839049c212e048b09aa0488472a0469870f038237f102df34f90285c8da0217f6ea01c0a2e700fe0bba002734cd
  | 7, 1 => 0x39b58883391876fc3804dfb93757743e375409f436e9b4de34fe19b334a6bbf333153461330fd5ca32607e9c3202a67730e893b330cc821c30be633530ba657c30166e862f9746aa2f89be502f3605002f2ce4cc2ebffb4f2e5e87332e51cea52e2d98992df7d7e62d5eedfb2d457aa52d3c4e342cf997152c76e7bc2c0bc31d2be875e42bdfc8002b92157d2b6264c42b57d14a2ae907422a9d141729a144a82931c02928f77bf628a985ec287f38ec28786740285c4dd9283e128928370b722795f4ba278a8ea8278a5c5027848d5327658a052706ceb126cf67d326bde4b625fbf88525952790254d36b023bd7fd6234d752522ee67972277646122508b89
  | 7, 2 => 0x5c09abb45bc1c96e5bb265c85b5bdba75ac2c6eb5a9e3d925a4f1bf459a76ea1597b1e44587c4011577cac46571ac8f056b5173b56901fa956650c9955e5f96d556012295463fdb554293bdc5392541d533f520a52d7e4e8527b426651b27c0b511a28bf505c8c795030d8994f794c924e04f6154d8e151f4cafc42b4bf6ce9c4bd606374a50ca294a1cc89e498946894982a83a495b22a548eba98648d1af4748a7e7ea485aadf0480d3d3747bb4e7546ec3db94574402345553f88449cab7f4424224d43eda43a437dc44242bf322f42281bed41c54ad94128b858406abf2a4062af313f341a963e06d4c33da1925e3d6d90453d2766423c1464d73aafa0d5
  | 7, 3 => 0x7b3c6fc47b2cdee67b2246947b1d2ecf7a9d204f7a4dbe1a774daf8576689af475fda0f17516bf667318b350731551ac72b66a127261ed79722f1a6071d703ac7168e67070d5566e7014b70e6fea429c6f18b6bf6ee49ddb6e86f26e6e295eb96def1a866cd6c8606c8448876c543ca86c269d1a6b7f01cc6b2975c86af397156ab67ff26a9dabb86a73980169d17f0b69c6793a69aae2a568c92074687d8c866810395f6770f19466991e5366411bde65a3f96a64e7d4c564131d2e63e0daa363794d0762ccf2c46212cd8d61b8fef3617bcd025fc444005f1c13215f0aed525ee1b02f5ea479365e7a48b85e12bb1c5d448e255d2738d75c4423e25c19f364
  | 7, 4 => 0x8ff1716e8f1371988f0ae6b28f0439188e51afca8e2cdb3d8da15e9c8cc7be828bb7d2648b4205528b05909f8ac96ee18a89fb078a70de558a6c67b389b93b5d89a8159288eb1ddf88b31da287ef607b87e6404787bc9a84878ee184875da9ec86a6bff686a4b7d6868e9052868ac88b867a875885381e9d85325e86848f9194846045eb84408b868422344c83f258eb83d55b4e83b3d10983a1def08338b34d82c7909582bdd06b82b6e30482af60f182649a208255a15a81d3c32f8159c9f08141899c8114bdd580b0623380761e00800163fe7f7740317f19460a7f16c98d7ed72b9e7e09bf007c7a88b57c23b9497bad60697b6994847b4e4f277b4e07a0
  | 7, 5 => 0xae42d19aadc0bf04ad3c9579ac9d4b7eac5bd2c7ac52b293ac3a708aaba21d90ab138f0baa7b3ef3aa66fef0aa06d6bfaa048108a9c19100a920185fa833fadca7df69cca7d3d57ba7a52599a640357ba637c91aa5b70c88a53e5d47a5131d6fa4a9a228a454e127a249654ba232fd31a1af4b50a13bc272a11191f4a0d8e4b1a0b572eaa0aa0458a0451ab59fe893649f61e0849ee8402f9e9ddfd89dede79d9d693aad9d46d0fb9d3f32d69d2c109c9d2030b59d16fe069c6c5b109c542b6c9c1267809ad50d409ad489639a9a9c9d9a552cae9941015497b27a7e97acbdb196e4dc7b9329b468923e8a8f9227d878913362cd9113a2ba90f27a0090e1406c
  | 7, 6 => 0xce143b7dcdf784aecd679067ccf611f9cb82671bcb405243c9a54825c89ee897c8677298c7d6cdfec639282cc61e73d1c57678aac49e94e4c490a242c47a941fc47709d4c45af3f8c403b7dac3d239f0c257be03c1ae50e5c11c134cc07bc497c047c27ec03691f8c0160020bffec577bfcc71d9bf9f569dbf9eb5febe6838b1be28080dbd67066dbd0f724abc9c0c5fba7e2584ba28122bb9042b79b88be143b7ae08a2b7a1f54db7a087e6b7599c14b6a008e4b655f301b5f12616b3a760c3b398956eb34f9867b2e5cbcfb2de4f3db2a1d77eb21132e4b1c24a7fb17be717b14e9730b11e3baab03607c1afb0dd90af29480eaf18598aaec2a81dae536968
  | 7, 7 => 0xe875cb50e7e1bd1ee776ca17e5d574bbe5d3c32de567925ae4cb9d88e42b15fce3d9d697e3d1af63e24d3f82e13c0a65e123dac1e11b01c6e0c3e70de02ea024e01c9ac7dfdf8bdfdeea97d0de6f3589de635fcddda7b50cdd8c6fafdc9f5b07dc3ecb7bdc1e7956dbef145fdb80ec10db640746db126aabdb125583daf1cd85dad0c3dddac79d07da600f6bda208f12da17b84ad9ec8cf9d969bdaed8c02ba6d87e4588d7d4ee3dd7b762f6d69e9c4fd633f60ad6324223d5c87293d5c22955d4a27a0dd46a395dd445b925d43b4710d3e96be5d3cffe8dd395ba5ad3014440d2f411f7d2b03036d1d9204fd02833bad0070b00cffe75a4cfd87c68ced100d5
  | 7, 8 => 0xfff9a920ffef333fffed5e5cffdf9f6affd52eb8ff0f9fd9fee102d9fd5d2f32fd0dbf9cfcef2995fcd4e632fc5978d2fc09642efb9b0fd5fb762a92fb48ea22fb303ff5faae52e8faa06856f9fde3c6f9d49f2af9bc3bd3f7efff24f7b57b24f766e720f55246cef4a87c20f494a606f4737d4cf431bfd3f3cf99bdf264f621f254bf74f1fa5ccff16413b5f0efa983f0af8180f0759afdeca9b022ec3446d8ebcdba36ebaf91d4eb5b6847eb57e23beb31f22aead446bdeab87239ea86bbdd
  | 8, 0 => 0x1f3737ef1e6c691a1e4a28f41d12c60c1cca14431c4f9d401c21cf931bfa5e071aea0a4d1ab270b819cec2211795e8971783eafc168f19c1165c071915d59321158378621526407d13d5d67113753dcd13741cbf12afea6012859ef0120d0f3e11f56dd8113370610fc3b1df0f3fa5900f3ad1d20f0eb80d0dcb36fc0d1f0d050c773f860c0d30c80bfe0a830b0609310abeb7b10a944c7d0a7c280e0a79ceff0a39349c09cffd82091c800908f35af2089092cb0833f08107c4f17b074f518406b831c8069910f8068a0226064e1a2f060e4837053879fc04d926380449746d0225911701dbcf080163536b011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x3f3c68383f2081f13ef803273dd5d1c13d4653de3cecc7523c5a87423a93fdb639def1f939b9f00639b58883394fb8b438e13390386f3fd6375cae6737599ab236b8da2f3674907336650291360eea8235758c3a353ad8eb351f4ba5351a71ab34fa3e95343d60ba3380ffa7330fd5ca32f7a626326090e2321af59831e4c1ee31cd2cc230f8a7682efa42272ed6cecf2eada9342e8161812e4d59812dc2dfc42dbc729b2d85324f2c76797b2c54b4db2b6edaf12a92cbe42a709c152a134ad929c14690299e18fb298a64c92946da2728c93b4a28c111d3281f543527b71d742795f4ba254a64ef24ebbc022406283b2337f35b227957f720fe59dd209f6777
  | 8, 2 => 0x606bdc575faa0f485f0aed525f0070025efc72495ee1b02f5e7a48b85e46c38d5d9313835d2251fb5c4f4d0e5c19f3645b642e40586cdc5d582c6ced57071c3856e8bb2356d70d6f56cab36256bd2aed566fec9355ca6f1f55b0691a548865cf547a381d53a138d5536d36bc5288adbf51e8ca484fb656414f47666b4ddd2f934d8b8bdc4d654bd94d1f0d0a4d0926484ceeee9e4c976bcf4b8bd086498946894979bcf24881287348729a8748262bfc4732c7a14719203d46710d2045f21165451304ac44bce07c44a1f9124464ac9d43ef3faf43ce3f714328eb0142a96605426ce24241bedf3841a5e61041579f7d4127055141082a16404f1c0b404bf199
  | 8, 3 => 0x7c5139427be7163e7be224367ba151157b9511f57b34b1e67b0689127a7d51517a73dcc579eed83c789c2ad677cb535676f5200b769239d8761042237583527675799391744b2fc673f5bfea73ed845973c806ee72973ea3723112c2722f1a60716e180b712eded370c409cc709f29e0709007b3706ee542701cc08b6ff842d26fdfd4706fdeeb236dbc6b376c7230226be59fe46bd100ab6b6945db6aa6156169a020e9696c7d4d6905f1de68cac957687be4eb6845dcd76820446d67fd978d670c27f96673a3f3661c891c65cf86ba658d4dec653f8376650d0185640b0b2163e0daa3632cf89862e4a82462df2e22623d59bb61ba2ea6611f4c9560b4fdac
  | 8, 4 => 0xa11191f49f9d36f59ea809f79e87d3649e2ebeaa9d99e6009d5b548d9d31aa1e9cc2dcc39c702a6a9c5f7a039c2db84899e605dd9980045f99601a5b97c1956c96d0746a9676bde995a5e4029501a08593ed392e92e0a5cc92b76c1d923e8a8f9222e77090bdf7528fd5b8278f7e85b78e6174548e51afca8dbb17a38d6196138d4cfa1f8c564a1f8bfe1f158bf9ac1f8bd5dd3d8a80765f896c6154890870db87d44ae6878bfb77873abcfc86ca8c4985e9baae847d64f584515c6282bdd06b81a96b4a81a0fddb80f8674380a4cea9800163fe7fd0a08c7f3218677f19460a7eb1fcf27e1a41d17df89e587ddf8e827d7af2fe7cd1c3137c5cd0ed7c5b23ec
  | 8, 5 => 0xc5b466f5c57106b6c56e85b2c550af1cc541960cc4fea445c401c7bcc3fbbc62c2f82f95c28895cfc2838668c25b793ec1c961a3c1c7c6d9c1a17268bf932072bf203be4beaa9bedbe46a967be28080dbe137c31bd919daabc61b383bbe65413bb314856baf6b536b8d96746b8acea46b8a6039ab893fc46b64c94f2b6074455b55cf615b54ee1f2b4bc9425b398956eb2f317fab1c03c6daf18598aae97cbcaae42d19aad5b52d7ad2b887fac03c689aba72f48ab24231eaa8f5ebaaa179779a9dcb0daa9167427a87d0737a854886da8249728a7d86a90a7d6ccb2a7b45779a6ccf1cda637c91aa4b1058ea4219285a31aba40a2856c09a250b03aa1f93924
  | 8, 6 => 0xe591dc4ae5443967e4f1973be2b31bb3e2a438f4e2699555e1f7d916e1daa23be18cd7c5e11b01c6e052c65fdf7e4a35df752a01df632782dec9a6b6ddcd7784dd4e61d9dcae7700dbe4cf51db22e5a3dac79d07da3e4308d98aad38d96314cbd962ace9d8bf007fd85ec19bd714b7dfd70629ebd702bf77d6d9413cd5a17579d58cc4afd56e1b5dd5615f69d33ae6d7d3360f72d2ef6187d292fa8ed20732cdd1d1994cd170931fcf2bfc21cdf784aecd2c68a3cd221a8ccd087d4bccf611f9ccb1442ecbf8a2e1cbc2a3a1cb644391cb56f0a8cb4cccc0caea6e3dcacc134fca247a61c88e04d1c7b2b977c7a1eb60c749d4ecc6961c3bc665ab70c65c11b6
  | 8, 7 => 0xfdcbb131fdae81a5fbb7c077fbb07c3ffb7f6cb6fb7dff07fb692170fb443382fad91c3efa8ae9a3fa15893bf98822def8213c27f6b1a46cf65a6128f649ea54f50052a3f4ea3e47f4d53b27f42190f3f3f7ad9df3e99500f3b5d1abf3481209f2d2750bf2721ab8f1c13b9ff110d2ecf0cb414af0ca0198efa22a00ef83ac5cef56e089ed4cb68ced407379ed235708ea52f08fe9b0e5b2e9ac4e8ae79942e3e7919837e7484ecae6c5ad87e682d354e6004226e5b9d19c
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47dec9a6b6cd087d4bc2f82f95b2f317faaa179779a31aba409222e7707b9511f5586cdc5d3f2081f1343d60ba227957f715d5932113753dcd12859ef0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x42020030040400030800000a101002802000000000400010810000e1020002c204000284080009081001401010008220200028400000a080000000030001c20000018408004008000000000002022020003840400000010010c101861a8402c8350807088090062101201c420240114250802302a90165101200
  | 1 => 0x22820000430400000b080a604120100188202003244080064080800401000020220000008400000908080094100001a8202000184040040080800141010002420000410408000b08000055102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x10c11440c5140144047144140146185103080040
  | 7, 0 => 0x2582045d641550325339234e24945024f38c24d24c2ca248
  | 7, 1 => 0x58925025189985d81f78c74e7096d515324f25a59a689419
  | 7, 2 => 0x55379755a5899153cc04d24924939724425944c3898dd3cd
  | 7, 3 => 0x2492495c930b2893098cca493289e6645589419698312950
  | 7, 4 => 0x6ab2493895d731aa9aa22a495c53212458d85c9315a4474e
  | 7, 5 => 0x76189611a49a42b6506ac96931080bb4cb0c32b24c69e3d5
  | 7, 6 => 0x10932f32092e68c3a72aa0098896ad9c954968d262409449
  | 7, 7 => 0x25641e40c64e54d71544c25933084cacd41f54945841a7aa
  | 7, 8 => 0x24c24c39278e64ca19c537529099a324e24c26c158271412
  | 7, 9 => 0x5899cc68962268955ecae260250adc3913c55ab59026c60a
  | 7, 10 => 0x262b8db89b1225a24c5ab5d7415cd5c59689acb25a6a15d5
  | 7, 11 => 0x31f24aa5524bb4c25236826b94c5632576adb1c8aca2a24c
  | 7, 12 => 0x250255709249a922493116093275d5596b6a250396749648
  | 7, 13 => 0x4898494092195d77e35d9a284162628ab319989667849251
  | 7, 14 => 0x3098977b17266a292276b41855ab043138c925669d389319
  | 7, 15 => 0x5d0956c6038e84925860c263868a5e26134a2493ce2498ac
  | 7, 16 => 0x8848c944d2584165a354c27114eb095882c9685262b10318
  | 7, 17 => 0x32555756e74c249269417249
  | 8, 0 => 0x5cc8da90c69aa89ac930c24931859a24930c25a2e324939f
  | 8, 1 => 0x249ade257adf26468c2ca68924c68986669a30c24c25831e
  | 8, 2 => 0x25a30d26624c24c47169a55a61a25a68c24c25524e31ab12
  | 8, 3 => 0x68c24930c24e94d269a89251a898492492c924cc4924a7da
  | 8, 4 => 0x69a4ad31a38924a57131d3092c9990b0c30969a31a30960c
  | 8, 5 => 0x25f25525a27124c24938924c26b6ae30994958969d69f489
  | 8, 6 => 0x30925a6a570969641a24c25058929364984c2598499ab609
  | 8, 7 => 0xa9ac5a24f24c69a8498cc28974c31a72c989a9a24c6ac255
  | 8, 8 => 0x24969ac5a95a48c70930924c4133cc2555c9309249317a0c
  | 8, 9 => 0x24c30c26170881a30c8c995324930930c489259a5025a309
  | 8, 10 => 0x4da24c24924b309256a6c68c3da85764924f68935d25a45d
  | 8, 11 => 0x24931344c60968c25a5e960c24938925e28e91c30968926c
  | 8, 12 => 0x26388924924931a589249309acc2496997096a330d6898c9
  | 8, 13 => 0x2d35d524f31924c55a26968c31d25224e25e31a30c26424c
  | 8, 14 => 0x68d31a24d25124c64944968cadea4f32425a9c976a24c316
  | 8, 15 => 0x31268c5c924930c30c696
  | 9, 0 => 0x30c69a31a24c24924930c68925a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_110 roots_110 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 214 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 214 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 1264 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608)))))) (range_split (range_split (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 z7_720) (range_split z7_736 (range_split z7_752 z7_768)))) (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))) (range_split (range_split z7_864 z7_880) (range_split z7_896 (range_split z7_912 z7_928))))) (range_split (range_split (range_split (range_split z7_944 z7_960) (range_split z7_976 (range_split z7_992 z7_1008))) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088)))) (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 (range_split z7_1232 z7_1248)))))))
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
private theorem z8_752 : ∀ i, 752 ≤ i → i < 765 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 752 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 765 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368))))) (range_split (range_split (range_split (range_split z8_384 (range_split z8_400 z8_416)) (range_split z8_432 (range_split z8_448 z8_464))) (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split z8_528 (range_split z8_544 z8_560)))) (range_split (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))) (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split z8_720 (range_split z8_736 z8_752))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 44 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 44 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282346711815057492594548961221541888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [1, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113854__k11_aux

theorem PEqualNP.Outside.V_meta_113854__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346711815057492594548961221541888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346711815057492594548961221541888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113854__k11_aux.upper, PEqualNP.Outside.V_meta_113854__k11_aux.lower⟩
