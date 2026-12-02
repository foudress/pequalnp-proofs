import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129237__k11_aux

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

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0x55005500ffffffff55005500ffffffff55005500ffffffff55005500ffffffff
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x5f005fff5f005fff5f005fff5f005fff5f005fff5f005fff5f005fff5f005fff
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x550055005fff5fff550055005fff5fff550055005fff5fff550055005fff5fff
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0x55005500ff00ffff55005500ff00ffff55005500ff00ffff55005500ff00ffff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xdfc05fffdfc05fffdfc05fffdfc05fffdfc05fffdfc05fffdfc05fffdfc05fff
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xd5c0d5c05fff5fffd5c0d5c05fff5fffd5c0d5c05fff5fffd5c0d5c05fff5fff
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x550055005f005fff550055005f005fff550055005f005fff550055005f005fff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xd5c0d5c0dfc05fffd5c0d5c0dfc05fffd5c0d5c0dfc05fffd5c0d5c0dfc05fff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_41
def pairsG : List (Nat × Nat) := [(32, 0), (33, 1), (41, 9), (32, 40), (41, 40)]
def r1sG : List Nat := [32, 33, 41, 32, 41]
def r2sG : List Nat := [0, 1, 9, 40, 40]
def mpG : Nat := 0x1f
def pool6G : List Nat := [45256758263808]
def xsM : List Nat := roots_41.map (· &&& dom_41)
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x80d00bcb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30300000000c0000000c020200000202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 42 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7e96
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6386
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_41 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_41 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_41 roots_41 goal_41 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_41 goal_41 := by
    have h0 : isConstB dom_41 goal_41 = false := by decide +kernel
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

end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 4 := S_41.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (20, 4), (13, 5), (21, 5), (13, 9), (13, 12), (16, 24), (17, 25), (20, 28), (29, 25), (29, 28)]
def r1sG : List Nat := [16, 17, 20, 13, 21, 13, 13, 16, 17, 20, 29, 29]
def r2sG : List Nat := [0, 1, 4, 5, 5, 9, 12, 24, 25, 28, 25, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 6
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xff070e78b58b133ba8c5084c7a0d8d7720aaff32125b248c
  | 4, 0 => 0xdc9a0b92a8c5084c931e10558658056664a36d5b5dceed5d57a08a914ea4f45b
  | 5, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cf33333008080808000033334c4c4c4f3330000cc00cc020002000
  | 0, 1 => 0xc000c0030303030888888883030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x257361532153154321332103
  | 4, 0, 0 => 0x2a9740215361a9421a9421b94219541a94421984
  | 5, 0, 0 => 0x21a94
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x397fffc78068387f97c68c68
  | 0, 1 => 0xc68e7cd7a183
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe001807ffe7f80fe0000
  | 0, 1 => 0xa40a5c53a5a3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 6 := S_29.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(32, 0), (33, 1), (36, 4), (13, 5), (37, 5), (13, 9), (41, 9), (13, 12), (32, 40), (36, 44), (41, 40), (45, 44)]
def r1sG : List Nat := [32, 33, 36, 13, 37, 13, 41, 13, 32, 36, 41, 45]
def r2sG : List Nat := [0, 1, 4, 5, 5, 9, 9, 12, 40, 44, 40, 44]
def mpG : Nat := 0xfff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xef58a8f47bce47c2
  | 4, 0 => 0xb012f50ba69388dd80b37b3d7fefc1c21780e5a3
  | 5, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c000000003333cccc0000c0c33000000330088880000808333300000000cc000000c00222200002222
  | 0, 1 => 0x22000000220044440000444403300000033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x24332103
  | 4, 0, 0 => 0x247a424794270844706452404
  | 5, 0, 0 => 0x24704
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xabc0a8fffce8cfaf57ce8cfa
  | 0, 1 => 0xce8305317
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa9c0fff9cfe0018f00f8007a
  | 0, 1 => 0x60f8501f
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
  | 4, 0 => 0x90d2d75071248e4e6d6501a23a35fac6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 6 := S_45.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(16, 0), (32, 0), (17, 1), (33, 1), (41, 9), (16, 24), (17, 25), (57, 25), (32, 40), (41, 40), (48, 56), (57, 56)]
def r1sG : List Nat := [16, 32, 17, 33, 41, 16, 17, 57, 32, 41, 48, 57]
def r2sG : List Nat := [0, 0, 1, 1, 9, 24, 25, 25, 40, 40, 56, 56]
def mpG : Nat := 0xfff
def pool6G : List Nat := [62917932220416]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe356d5f
  | 4, 0 => 0xfda35008e0a8eabee013debfc7c72f66bc812ecc39f810b425e859ef
  | 5, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c000200020002000200c0c0c0c000000030303000303030080808080808080b03030303030000c000c000c000c0202020200000000
  | 0, 1 => 0x303030300c000c000c000d01010101010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x713a4573942513457104571845716454134
  | 5, 0, 0 => 0x57134
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xce5a90f9aef5adcfffa90a98
  | 0, 1 => 0x6556f523
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xce00d0f00ff00dcfe0ff0000
  | 0, 1 => 0xff00ff23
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
  | 4 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x4b3af45d3aad8827
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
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

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 6 := S_57.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (13, 5), (21, 5), (15, 7), (13, 9), (15, 11), (13, 12), (15, 14), (15, 31), (16, 24), (17, 25), (18, 22), (18, 26), (19, 23), (19, 27), (20, 22), (20, 28), (21, 23), (29, 25), (29, 28), (29, 31)]
def r1sG : List Nat := [16, 17, 18, 19, 20, 13, 21, 15, 13, 15, 13, 15, 15, 16, 17, 18, 18, 19, 19, 20, 20, 21, 29, 29, 29]
def r2sG : List Nat := [0, 1, 2, 3, 4, 5, 5, 7, 9, 11, 12, 14, 31, 24, 25, 22, 26, 23, 27, 22, 28, 23, 25, 28, 31]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [16557350584320]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 83
  | 5 => 660
  | 6 => 430
  | 7 => 30
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc3b20181c2b00334c1fc036fbee89ae2be688887be3efaa8bd75e7deb219e4c4ad011a09ab0c217aa5caace2a11601869f0985c29bec18c69b170fe999949966950713258f2bf76688efddc387f04e22847c5a61807b11ed7dc288f27d93daa978efea7e7686175f7341d74c65c6e9d264d33006632d4cc563204b1761b433ae5b11bb2358b7a9175735329456d627735344a23e4d87568d471f8c5a459d15d74469e0634469b2264011c9103f8c7a193c764f373bede22d3a28f86c3764b4bf2ea742aa2c9849f61eaa01b81e489d4d1d2275031c77b5a01921699c19014c72107453a30ca884bf0c9c28240b8bbef50964c278080a0a0806e6713002deaaa4
  | 4, 1 => 0xfedf6901fb4bc04af8123fdbf544fb48f2051145f1b66a85ebdbcf09ea23f79de9d3ff5be6b12cf7e49b5f81e4251acae3756858dad7f64dd8227aa4d8161e09d1645febce1aa381cc725b5f
  | 5, 0 => 0x17a54eba17428cee17371abf171a6e4016c05c3415f3de4415ca7b7b156a6feb14e17f6b14ac1c1714392a99142c985d13b46c99137692ce13737d6012e3835e12a62c3e11e73742114309451130987d11031c001101d9b80fd2868e0ef46d2c0ebb1d5b0eb8ff550df10bbf0cd9eb350caec5ce0c3ac9150c242f8e0be1457d0b26b99e09b30680093ec4be0913298108d8769f08beeedb088bed70087b1dd708417fda07d8549507885c5b0776a8b906c4ba3d0686c0610611685305aa645404354a1e04255d1f03bef1230378193b033350e502c211f7028f14b8028c45e6027c6fe1025dc5c702440df00174bb5701732560010b57ac00b739ce00ac0315
  | 5, 1 => 0x32f3ca5832dd3ee93280ec30326f0c583248e3cb312f9e05312f14c2304692ad302b49ed2f9a20792e637db42e4aa55a2e09d6412dd2e7f32da2906d2d4a82aa2cd467172b4eb6922a7584202a2ae25f29ed984f2954d6b828976aff2832561127b4859b273501e126b5479226965ec12649d01c25c4897d2563f61e254918ad251a9bf72515df97249b183d24903f0c248ea91524236c582346a7b022a32ab02149d65920f514d620d08b5f1fb5ca211fa33ca61f66a2d41f2e8eac1eb483321d85073f1d0d7b201cb2fb331b8521741b3333781ae126f51aadba881aab463e1a166b8119db30fb19d47043196ece05194e4f4f190788a318afffba17fb7273
  | 5, 2 => 0x4aa0e6ac49e7cbaf49def5db49a10af34957d1ad48fdad4348dfc76648795b6a47b69bf2476d8a024632f94d45c913604589261b4539d1d244ae6f08446e60fc443d9fe3433f097042ec4d2342c7317f428d989c420c5b4c41f7bea041f0a53841eb7568416be73841530ede4052ec2e403015f93fdce8d63e6418923df3d68c3d11f78b3ca1be343c3888bb3c04827f3c015ab73b2730aa3ad271c93a8e0deb399ec845395667f338aa5446388c09b037e773af37d7a2aa37b700d3378c1b0b377fa5fb373e915937174e7f36fdabe036872eec366c5fa336348a5035ff071335d93f8535a0f1f135780b1734e4218033bf1dea33752c43335edb3a3311365a
  | 5, 3 => 0x65f5b0476491cfe8633f9436629cfea0623f7186623a5b1f6208524c61f6da2961d0f77461bab3866144b02e60bdb11c6085dbc9602fe77d5f84236f5ed005655da950305d90cacb5d0aad105ce199435c85c7915c3d6f005bc5d7fb5b7ac67b5b0f668c5ae50c835acfda37599be9b2598837d35920433558f770b158bc75a65832d9c457eef64457ccb1cb577e12ac55cfe07455a8cfd4554f6acd550d7fce549b560853f9558e51f992bc51e7c38651c83e93516bb42350be142250b6b57e5051f02850329cd9503205f04fd7d7484faf070a4f8e5b594f76f2f74f6731104eb24a024df92f054d8d92be4c8ec1674c72cea84c06f15e4b64d6fd4b488704
  | 5, 4 => 0x7bdf60187b7fbdbc7b0a79f97a32755e797721737934792378f2baf978ee2b6078cdc0c078adaaf87777156576fb964c76f70c6476e8c1377686175f762d858e75e58c2f75a5682475611ce67534290974fc4aaf74f341cd74391d287384361a7336c103733005eb731d653172fdbff87225db9b721e8b48721dc5f1720465ed71ede9d371cdcdb7719a64317127c84f709c14c5708764d270326535701316946fa435f86f1ea2956e6ace7b6e4a0d926e04627f6d3267f56d155f576d069dd56cb7678f6c90a1576c6f13c16c6d7dca6c1540406a47435b6a286d796a13a2326a0382f4695c277f687754386839a6d867c9f2bd671f8e17663372c56606478c
  | 5, 5 => 0x95b6fd7c955267ba954bc44b94b5e7e69492f514940e3714936d9e239293e7f7922f5a4b9216d4e691ff9bec9167a35e91120c74905592199047a22c8fdf280f8f9570a78f8e8a098ee365ce8e7d26af8e6344938d7b9c1a8c4efcb68c1936e08bf165c88baf0ab38b1ecb468afe87528acfdfff89ebadcc88c0f0ca887bbff387ca789b871aba89868c9f9e8673f0458526985185262f7584d6373b846033e3842d2a0f83bf5c2283acf4d28398c58583027962826b767681ba2689817337ff810ccc038105cd908070fc6a801559427f95d5887f26f0c77ed8da257ed7442e7e8f2c467e785a977e6dd5ca7ddddbc87dc4bb157d8c90767cd6ad037cd46ea8
  | 5, 6 => 0xac39b21fac2ead31ab6ecb52ab5684e8ab287fcdab0c217aab06af3baa66aabba9e72701a9ab77b8a9a4543aa9862d0aa962ae5fa912afb1a892d997a80eb280a7bccb1ea7680dc9a712b4cda6f4c566a6c2bc93a6ba2748a643b207a5903e4aa5781b63a5404610a4e8d0fba46ad70ea3a4acb0a386621aa3676081a336df34a2f9515ba2aa4d0da296f38da1ff370ba1a53fbca09b4a5b9fe1f74b9fdbc5ae9fbd7c739fa1397c9f76bf169f17818d9efbf0759d6c43149d4727709d22b0459c78908d9c4ffcd89ad2e21f99b3e28598b3bfd5989ce8d7987ca09b983e6676982f01d597b8fe7d9791ed7c9785e30f97821777966691b9964b89a095c0f2b2
  | 5, 7 => 0xc4f174fec48378e5c47feabfc455e448c41e0c58c40533fec3b20181c36bcc95c3104275c305114ec2e94eaec26a5805c2235902c2128dd6c1e36d3bc1da0eadc1a06c2ec15454a7c11b2d1fc062ab25bf94dc29bf55ea1abe3ec6eabe191f31bd4b85b6bc50ed65ba7ce3b7ba1b872db9aca26cb986639bb966f39eb8fa0bc0b8f3876fb873f6f6b8638d6db811da28b7d155a5b7a3286bb6dce9aeb63bb47ab60e7314b5fabc6cb5213178b4ac0ec2b4abcc26b41bdfa3b3522835b30510bfb2c5e5f7b22d2c62b219e4c4b216e013b2129a91b198aa64b0b33733b0b0bd70b02b19c9afa8c772af81fc54af1c1317aeca8e68ad6212fead33b513ace5cdd2
  | 5, 8 => 0xdb72e8f3db403163dacfbdf2dacebaf6da5c3dc9da351340d9d40ba6d96d9faad9652b0ad9344328d9164021d8f0e129d85f5c5cd844b106d82fb026d6f63c5dd6aae6d8d5531512d50fbae7d4b26b4fd4268c8ad3f9f4f4d3e09163d3bb75bfd34f66c9d34909bbd3229a7cd32203add2e42b10d29d45add2179f21d201ca2dd1bfb07ed147306ecfbd835ccf9d1a04cee3a273ce5ac64cce52c4face1aa381ce063bcbcdf71ee9cd411603ccf0f714ccb50bf0cc7fcc7bcc4dc3a8cc3f0898cc1e6727cc1668d0cbc6b609cb032278cb031d2ccacb4d25c9d0813cc96dc0b2c90bd8bac7ee3df1c7ce52e1c7b5204fc7b47846c64cca51c6442b7fc51bba08
  | 5, 9 => 0xf6a9631df69897f1f6430541f617c8c6f5f8dfbcf5880cddf489cb05f376185df34d364ef333b5c6f2c53bb4f2aef7c6f186f808f17bbc06f158dd2ff09424b9f0370f67efea57e6efe49328ef42c677ef352bd7ef32b60cef317dcbef211502eefe82ffeea19148ee25eacbecfc55ddeccf0cfdec1085feeb5aa78deb1ca717ead5880aea902df2ea705d77ea2e7917e9a03847e854f0d1e71f719be6ff3a52e6992cd1e46f82d4e46cd8a6e42ed18de3eff020e1191c42e0bc8b5ee05b7550e00cf3ffe00b5e08dfa68e42df8835ffdf562d2cdf1ed254deed7345dea8cefcde7e8e84de2a5e55de202223de0b8bfcddd3b6a9dd87031cdd370ae2dc94bc9b
  | 5, 10 => 0xfff81154ffc03c01ff42e138ff279f43fe568b57fe43cedbfe31e2dcfdea3eabfd7aa6f6fd6f0053fd2069c2fb6034bbfb565be2faf7c734fa5e6fdbf997777ef9777f19f8578d44f83a821df6f65b19
  | 6, 0 => 0x221681752200a8ef21c6893b21a8620b20f514d6205f4d0c1fe940211e69702e1e50a10f1e2ba0b81e2551cb1de4b22e1d3eae291ceeb5ef1c4c82211b7735181b578f6c1b2ce8521b184b811aa82a52199f39401773a969162a946a151f252714e17f6b1495c976142c985d13737d60120d0d3711bd14fd105d54730eeeef0e0ebdb6db0e6dbea10e5a15c10c7dbc4a0c43f69f0adc48aa0ad3a9d80a629bfb0a03e2b509e2bbbd0974d4bb090f6918090d6eb408417fda079fc0ce0752e6ef0728aace0713412c05cda1ae05cd3a89055409fa0550d33f042f0bce03732ac50325436802ee6cc5028c45e6019d2ee600dfd255004cc024002ac174001d64ce
  | 6, 1 => 0x49a52f424975830c48f0c50c47f675d247dfadaf471a91f3466d415d46261df445c9136044686d6243e3189343b058e043932059433f0970431deb01428d03544279bd04420845544188c1e53fd137863facc3b93f4a3df73f1826db3e9f27f53d11f78b3c94afaa3c81e8353b1e5a1b3a97726e39c2a12f37481c123623390135e85b8834b1055a34b0cb8f3412286f3216e1eb315e8b5630b117c62fe39c9c2effdbd02ea0c3182e71161b2e2fb6a02e0794482d3640172d2c60c42cde55712ca7a2c42c50a23e2c4f21532c3561912b00d0ed2a7c12ed29bbdef928ff012d27bebc3027b9bfe1274b45cf273501e125bdec56251e67732515df9724daf21d
  | 6, 2 => 0x6caf61d76c6f13c16c6d7dca6c3d0aee6c05b0166be43cfb6b6a73f66b17bd386af269be6add4a646ad94e7569f37477691e276e690651f468b659ba66bb1336656abff2650d8ca26491cfe8648bc13a6432baff63f4caac62f7203662ecbb3b62c36fa262446dd561b03f6d6029e0ea6011f9b35fb0335f5f84236f5e2e0e305da950305c34cd135c2e13b05b4f406c5aa3dacd599be9b258c26794586544815809953c56b8c264569c8b9056832b8c564c93565606e48855e50f0855cfe07455822688556b85ef54b1cb1253b9c923522a38b65193853b5171b7b950ce08e54f6731104e9ea6914e94281c4c6898454c67d2ee4c17dab44aa0e6ac4a508596
  | 6, 3 => 0x93efc79292b47f7092967d77922f5a4b9190b72b91223d359069c14a8ff455568fd54a878f9570a78df8ce198d14c11b8c461a4b8bf7695e894af979887f5fa987cc21bc8765ed6c87104e6186b042d186981ddb863508a885a091e5859d00c88508766b839f2b3c82dce69480abcf9980731e488033d1dc7f95d5887f2d989a7f26f0c77f162ddf7e6dd5ca7ddddbc87d809bfb7d2e058d7cfbddfb7cab4ef27c2690f27b72526d7a04c1c178a547bc788001d4778f0ba9776eabe0770f4e3f764585d575ff193a75d434127560e69a736c0bfb7308fdf971afabd1712a8d656f92c96d6f89a1c16f841bfa6f367d346ec079dc6e312aad6d6ab4c46d5a5307
  | 6, 4 => 0xbaa62ab4ba91efa4b9f8ce78b9aca26cb98e8086b982c026b7f6a156b762f0afb74dab72b6ae09a1b6ad444ab693e446b65d4c10b58372c9b41bdfa3b331484eb2b1ba1eb066581eafa8c772af59c7e4af19960bade2fa2fac6dc52bac6d0390ab95585aaacb8ff0aac2f11ea9e72701a99b710ca8c42078a86bf23ea84eabcda78f0814a49920afa3a4acb0a2ce3168a2b1593da25fa3a0a23f10eba18c6593a15198b3a0d53b08a09b4a5ba096d74e9fd341cf9f5f58909f4e83cf9ee863539eb86ca49e13164a9d7cd1db9d5a4f729d4bf3ff9a8a2f9599c05aac992ad46198a56a4c989ce8d797d8addb9546424994c1844994580ad7941bf3619407bc96
  | 6, 5 => 0xe4568cdce42ed18de4063d6fe269044ae214b9b9e20eb7c4e158e97ae0ea08dee05b7550de666465de2a5e55dd18e3b2dc94bc9bdc6c9a6ddadb07f9d9c98d56d96ae784d8f0e129d8d3f1efd8344ba8d6950074d6104274d5d7a2ced55cb1a2d4affca1d4876499d36f260fd3430328d1cf2b62ceef2316ce900a5ece52c4face39eca0cd39c9f0cd02aab6ccb50bf0cc3f0898cbf846eacba2ea2ccaea9644ca5afc2cca3a6bcec9ea7394c9ccb713c9b67325c9b5adcec965b594c685a607c5375be9c522e6d0c4ba6a74c307d8f0c2e94eaec24ebdf3c203e708c1ba8ce1c13b0927c12e99ffbf55ea1abf431b9abd355654bce62531bc0693bebb6d5d4f
  | 6, 6 => 0xffbd0d8effae031bfed8b612fe96cb13fd9f3052fcf9f456fb6ff64ffa7f0faaf9818a2df9777f19f93b8d1bf85151b8f7af5776f75a3277f6a9631df62828bdf4e7e3c8f4d2caaef414f67ff414322bf2c4d105f2c3a399f1e8a254f16c2f4cf1063df3efe60341ef362d54eea19148ee9983a6ee3af611ee22fab7ed2257f0ecd1f6daec4ef7f4ec16e3e1eba23326eb523aecea902df2ea5995a1e8ed5650e84a84a4e8416932e6a1530fe67ee6c5e5c07ab4e5514195
  | 7, 0 => 0xea902df2e39fa026e269044ad7376358d5d7a2ceceef2316b98e8086b762f0afb41bdfa3aacb8ff0a78f0814974979bd92b4184b922f5a4b8fd54a877f26f0c762f72036599be9b2569c8b90564c935634b0cb8f317ffe712c356191258c480e21a8620b1f16380d14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ff00ff00c0c0ffffa0a0a0a0ccccccccaaff0000a0f0a0f000ff00ff
  | 0, 1 => 0xcccc0000aa00aa0080c080c05f0f5f0f0000ffff5555aaaaf0f0f0f0aaaa5555
  | 0, 2 => 0xff00ff05a5a5a5aaaaaaaaa00ffff00a0f0a0a0c0c0c0c0a0aaa0aaff00ffff
  | 0, 3 => 0xa000a00088cc88ccddcc5500c8c8c0c0ff00aa0000ff0000a0ffa0ff33333333
  | 0, 4 => 0xff0000ff5fff5fffffa0ff00ffa0ffa05f5f5f5fc0c0f0f0c0c0ccccccc0ccc0
  | 0, 5 => 0xc8c8c8c800f000f0f0f00f0fff00f000ff000000c0c0c000c8c0c8c0a0a0a000
  | 0, 6 => 0xa0a000005f005f00aa55aa5555aa55aaff00a000ffff5500ddccddcce0e0e0e0
  | 0, 7 => 0xa5a5a5a5ccc8ccc8ccc0cc00ffffff00ccc0c0c0f00ff00fc8c88888ffffa0a0
  | 0, 8 => 0xf0f0f1f1f1f1fff0fff00f0f0f0ff0c0f0c0aa88aa88f0f0f0000f0ff0f0
  | 0, 9 => 0xcccc888855555555fafafafaf0f0a0a0c0c08080cfcfcfcfa0a0aaaaf0f0ffff
  | 0, 10 => 0x550055ff00ee00f000f000cfcfcccc55005500e0c0e0c0cecececef0f0c0c0
  | 0, 11 => 0x50505050fffff0f0f0f00000ffaaffaafafa000033330000f0f0f0c0ccccffff
  | 0, 12 => 0xaaaa0000aaffaaffaf0faf0faaffaaaaff00fc00ccff0000aaa0aaa055ff55ff
  | 0, 13 => 0xc0ccc0cc55775577c0c00000cccc4444afafafafababababaaaaa0a0ffffaaaa
  | 0, 14 => 0x33333030ccccccff0a0a0a0aaaaaa000ccccddddaaaaafaffafaf0f0ccccfcfc
  | 0, 15 => 0x50005000ffffaa000f0f000000005555f0fff0ffaa00a000ccccc0c054545454
  | 1, 0 => 0xffaa0000f5f0f5f00f0f5f5fcccc8080cfcf0000ccccffcc33332222a888a888
  | 1, 1 => 0xaaaaaa00303030300f3f0f3faf00af005555ffffcfcf0f0fcccfcccfcfcfffff
  | 1, 2 => 0xfff0ff003330333032323232a8a8a8a8ff00fa00cccccfcfeeee0000000000ff
  | 1, 3 => 0xffff0f0f0e0e0e0e0f0fffffff55ff55aaa0a0a0eeeeeeeeffaaaaaacccccc00
  | 1, 4 => 0xf000f00ff00f0ffff0f00faf0faf0f5f5f5f505050505aaaaa8a833333300
  | 1, 5 => 0xf0f0a0af0f0a000fafaaaaaa080a080cccceeeeff0fff0f0f000f0055505550
  | 1, 6 => 0xcfcccfcc0fff0fff50f050f000fffffffffff00000ff55ffcccc0c0cafafaaaa
  | 1, 7 => 0xaa0000000000ff005555505000000f0faaafaaaff0e0f0e0aa0aaa0a1f1f1f1f
  | 1, 8 => 0xfff00000aaaaaaff555f555f00aa00aaaa00aaaaffff00ff0f0f0fffcccc00cc
  | 1, 9 => 0xf0ff0000fffafffa0f0f0f00f0f0f5f5555555ff55555f5fffff555555550000
  | 1, 10 => 0xf0f3f0f3a800a800afaaafaaaaaaffff0000aaaac4c4c4c4aaa0aa0000ff0fff
  | 1, 11 => 0xf0f0e0e0ff00ff0fff00ff55aafaaafaaabbaabbf0a0f0a0aaaaaaa0aaa8aaa8
  | 1, 12 => 0xffaaff00575757570f0c0f0cafffafffaaaaaa88f0f0f0ff00ff00aa55555500
  | 1, 13 => 0x330033cccc8800f0f0f0a0ff00cc00cdcdcdcd55445544fff0f0f030300000
  | 1, 14 => 0x3030303ffffccccffccffccfcfcfcfcaaaa8888fcfc0000ffffffaaccffccff
  | 1, 15 => 0xfcccfcccffeeffeeffffeeeeffccccccffffffccececececfffffff011111111
  | 2, 0 => 0xfaaafaaafcfccccceeeecccceecceeccfa00fa00fc00fc00fffcfffcfefefefe
  | 2, 1 => 0x3333f0000000ffcc0000ddddddddee00ee00fffffafafffffcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x384802004038182419403818021840380c2a17403818061640480c2a14403818061340384822004080241e0e403818020d403818060c401804000b403024060a40302406084038180a0440180802004
  | 4, 0, 1 => 0x3890241f403048460b40381840234038184404403084080b40381824114030483e0b403818401f4038043c00403818121d40300c020b403818380440386c240440483c1c1a40480c040e40300c04014
  | 4, 0, 2 => 0x30b40615403848460040383c02004038b024044038ac241f403818542840381852044038483e00403818021e40380c02004038182428413824061540381824264038182401403080080b40389424044
  | 4, 0, 3 => 0x38182423403824063540382406344038cc2404419018123140381842044038181e01403818241f4030bc080b403818060140386c60034038185e2340380c322e403014080b409010000b40388008004
  | 4, 0, 4 => 0x3818521f4038187c044038187a04403088080b403804300041e0ac2404403818760440380c26004038e806154038bc080040381872044038041a0040380c180041c0182437403818400440381824364
  | 4, 0, 5 => 0x300c2a40403818063f40384832004
  | 5, 0, 0 => 0x3818a0030228f00c090793940e060493c9ca071982406045038189a040c281c12120200140e062612c2aa07030249415503818120324a81890030a91d40e062300c2aa2c0480c2a0b522818060405a8181e152202d40e062180c84a070310406045
  | 5, 0, 1 => 0x38242a5a00281c0c590185540c092c13816a07030241e1f51e0ac061522281c12030715d40e4a0a91000a072b0240615503818120311a81c0c550913940e060913888a07031502a44503818065322281c0c520183940007090100080703024a2155
  | 5, 0, 2 => 0x3818066600a81c60030a80140e5d0181000a070300cca44503824066400281c0c09018d940e1b0493c2aa07318240615503024c4030aa81c12033080140e0604848c0a070300c465f52f0b0ba030aa81cb8090706140e062d80c08a07031301e155
  | 5, 0, 3 => 0x3914aa120aa81c0c093586140e060480cd4a070300cd24450386c12032728e00c09018dd40e090903800a070480ccc0e503818120327281c0c091781140e062085430a060480c080b50381882030729a00c033391140c092c05416a060480cbe0b5
  | 5, 0, 4 => 0x30249c1805a81c12032100140e2b048481ca0703024e615503818120339281c064e2200140e063880c08a07030241e2350381812700aa81c126f0a80140e060480cdca5e03174da15503818126c27281c06150080140e062680c46a00038185e044
  | 5, 0, 5 => 0x38189a2f02281c06152200140c4d0181016a071602424155039140c1202281c0c09019e140e093306000a3c031740604503824066000281c36090185540e0604854eea0703024ec1550381824153aa9780c5d0181140e060480ce8a070300ccc445
  | 5, 0, 6 => 0x381812820aa81c0c090aa0540e060480d00a0703024067f5038b0120334a9f856090183940e0601810faa07158240660503818122f07281812030702d40c090199cf8a060483c080b5039ec241500281c0c09019e940e5c0304808a0703024f24e5
  | 5, 0, 7 => 0x2f018ba150c281c0c4a2711140e0604a282aa5e03174060e50381812890aa81c0c094405540e060187c88a0743824060e5038190c0329a81c0c030aa154782b0480c08a070310c0604503818128402281c0c830a9114b8090183816a070301030445
  | 5, 0, 8 => 0x383c2a440029a00c094880d40e452a80c3ea060483c2a90503818128f0c281c12154700140e091005400a0703024245f503818061546a81882030a82d40e0604938b4a070300d184451901812032729a00c0901a2d40e1b0483c2aa071617406155
  | 5, 0, 9 => 0x3818941522281c12030c80140e061800c9ca07030242a9550480ccc0200281c48090183940e0601a5088a074982406155030241e0e05a81c0c41018a140c09019ac16a06048142a0b503914060400281c0c0918939412120a80016a070302524155
  | 5, 0, 10 => 0x3a64120307281c0c090198540e064c05488a070300c4644503a5caa030aa81c0c091885540e06048552ca3c158242a18508024060e05a8f056090183940e062180c1ca07030383044503818a21522281c0c09298614d007030c006a320302406155
  | 5, 0, 11 => 0x3824060400281c12580a80140e06018113aa06048bc2a0b503824065f00281d38090194d478060785488a070313c2a445038189a1202281c0c0901a6d40e250480c2aa07031740604503818120332281c0c4c4d00d412033300016a0703104068f5
  | 5, 0, 12 => 0x381946032fa81c0c093486140e060903808a3c159040615503818060451281c0c0901a8540e970300c08a070300c9c4450300c084405a818b0152202d40e060185402a6803024ce185038181215502a7c0c030a9f540e06090106ea070300c2a9e5
  | 5, 0, 13 => 0x3818ba0f02281812034782d40e060499830a070302406a8503818120330281c0c090798540e452a80c9ca072a80c2aa750381824150fa81c124e0c00140e062400c08a070480c2aa6503818d618222a940c090185540e5c048481ca0703290061f5
  | 5, 0, 14 => 0x3824060e00281c12030880140e090781000a0701810002e503818860356281cb8090198140e0604848d6a070d80c2a44503934060400281c0c030080140e063d8482aa070300c2a44503818980302281c0c095585540eaa0185552a070310424155
  | 5, 0, 15 => 0x3818822a0aa81c56090183940c430185416a07030249404503054304405a81c58090193940c090913816a070300c08a75038181e4e222818060e2202d40c090194c16a07030249c8e503818122027281c0cae0185540e452a80c2aa07032b406045
  | 5, 1, 0 => 0x386c129a01a81c0c4c0183940e2c0480c2aa07228180604503904061500281c0c090f86140e090185564a07032c42a44503818f2152229f80c090783940e0604a6008a07030241e60503824246600281c0c0901ac140e060905446a070300c2aaf5
  | 5, 1, 1 => 0x3914aa0f0aa81c0c120211140c09019a416a07030240619503818401502281812033300940e060480d6aa070483c1c00503824060e5a281c120335801478060483c08a38031740615503818124f022acc0c5d0185540e062605430a07032282a445
  | 5, 1, 2 => 0x1c018120333a81c0c0925039412032700016a070300c2ab850381812b70aa81c0c120aad940e06049609ca0604960080b5038240601002818066b2202d40e2c0480cf4a0715904061551e0ac120347a81824150202d40e062a84808a380381824045
  | 5, 1, 3 => 0x381812230c281c0c094c03940e06048491ea0703054b44450317406155e281812033302d5662b0480c2aa070302406bb5038190c032728241e15000694bc062e8482aa07158241e0e50381974030aa82406020a8014000701804008070302406b95
  | 5, 1, 4 => 0x3818124f07281c36090181142009018557ca07048bc2a0050480c2a0005a81c0c090181140e2c0483c2aa07228181e0450381812035ea81c0c120202d40e06049602aa0703024065f503818066122281c12660f00140e2c049e42aa5e0317406695
  | 5, 1, 5 => 0x3024081805a81c0c09251ad40c092c03816a3c15824241550380c084400281c0c550903940e060903888a07030242453503818061560a81c0c030217d40e452a80cc2a0704b002a005038190c030aa9f80c0901afd420060483c2aa3c030241e0e5
  | 5, 1, 6 => 0x38189a0302281c0c093c81140e0604880c2a062600c2a0b503824068f00281c0c091483940e090199988a070300c8444552818061522281812030f82d40eaa0300c08a060480d860b52f174061500281c0c414c055584090185434a06048882a0b5
  | 5, 1, 7 => 0x3818120363281812034a02d40e2b0480d1ea0703024246950386c12150c281c36090183940e062900c2aa070302406c5503818120307281c0c09018454120f0a80016a070300c082e534018121233a81c0c033011140e060483cbea3c031041e155
  | 5, 1, 8 => 0x3818120365a81c0c090919940c090706016a072180c2a00503854304400281cb8090183940e090913800a070302406ca50380c1c4400281c12032980140c092505416ac90302406c8503024064905a81c0c410193940e06091ac88a076395406155
  | 5, 1, 9 => 0x30249e1505a81d8e060181140e06049e41ca07031341e0450381806b022281c0c410185540e062e9b408a070300c2acd50381812042d281c48090187d40e06518489ca071580c1c4450381998030aa81812980a82d40c090188c16a070312808445
  | 5, 1, 10 => 0x3818120300a81c12030ab4140c550905416a071600c2a445030482a4405ab3c12030a80140e250480c08a070315440155038182a8e22281c0c200a91140ece0300c08a680480cce00503818120335a81c0c090285540e330480c2aa070317406695
  | 5, 1, 11 => 0x3818129847a81c0c096913940c09018082aa0703048ce04503914aa200aa8000e060180500e5c0483c1ca07030245e4e503024064e05a81c0ca30905540e033591000a070300cd604503818120313281c0c0901b4540e120a81000a070480cd2005
  | 5, 1, 12 => 0x3818120e2d28f00c0907a3d40007030483e87e03024066750381812660f281c0c4c0905540e0601ae488a060480da8d3503818940e22281c12033300140e065b85488a06049c02a0b50381812120fa81c0c0901ab140c090785434a0708024060e5
  | 5, 1, 13 => 0x3818b01522281c12150f00140e060197c88a0722818400450381812031428f056094c05540e060498430a7e158240615503818120f35a86c12030a82d4bc062e80c9ca0703048081f50381812036aa81812030a82d4d0062600ccea07031041e155
  | 5, 1, 14 => 0x3818946b22281c0cd70185540e0901980a6a07030242423503914aa030229780c5d0185540e090206000a070302406d6503818ba030fa818120f2702d40e061785408a030a910000b503818060422281c0c300183940e062e81030ab3030241e155
  | 5, 1, 15 => 0x3930061500281812790a82d40e066d0482aa070302406d951e0ac120327281c0c430193940007030484685e0300c2a9d52f01c0c1202281c0c4e0c11140e060480d1ea072280c2ab6503824061f00281c120f3300140e060480db0a0604a082a0b5
  | 5, 2, 0 => 0x3b7812030aa81c0c0f0211140e0901a5000a0703024088e503b7412030aa81c0c091001140e0901b7000a0703024c0185038ac12030fa81c4806090114d0060493ccea07031300667503818240e0fa8f00e060901140e060901046a070302406db5
  | 5, 2, 1 => 0x2f018ba0f0aa81c120e0c0014bc062e9e42aa0003048080b403818ba0311a8e00c5d018114782b0480c2aa00038184004403824941500281c0cdf0185540e7b018545ca0703024a815503818060e22281c58090181140c090901016a070302406535
  | 5, 2, 2 => 0x3818120332a81c0c0907a3d4d0070304808a0604854b40b503818120371a81c0ce20185540e094c05400a070480c4600503824061570a81c0cae0183940e5c0183888a07229542a18503818240427281c8a550183940c4a0a91016a070302406e05
  | 5, 2, 3 => 0x30c0061505a8199e09018554d01b0480ccea062e80c080b503818061572a824c4030a801478090785400a070493c2a0051e02406155a281c0ca40181140e1b048482aa68030240667503824060e0d281812033082d40e2b0483830a070302406e45
  | 5, 2, 4 => 0x38b012150c281c8a0602061412030200016a0716024060e503024240e05a81c0c0f07111412580a80016a07030241e53503818125802281c0c033591140e033300400a07030241c8e503818122007281caa120a80140e120a91000a070302406695
  | 5, 2, 5 => 0x3024066005a81c12030a80140e060901000a07019988800503818aa120fa81c0c4c2785540ee70480c1ca062400c080b503024064205a81c56550905540c032711016a070302406665039140c030fa81c0c0901b994782b0483c2aa070480c9c005
  | 5, 2, 6 => 0x3ba4aa030aa81c0c090aba140c091085416a0703130064e503818123129a81c36090199d40e0601b5488a07030bc2a44503818120f34a81806152202d40c095585416a0703024f269503818241554a81c0c03359d54d0060483ccea320302406535
  | 5, 2, 7 => 0x381812030fa81c0c09079994fc060483c2aa070302406ea503818120361a81c8a060188d48a550185416a0703024441550381812830aa8242a180002d40e090793800a0901838000b503818125807281c0c092f86140e061584808a070303cd6445
  | 5, 2, 8 => 0x381812036e281dd8090183940e0604a609ca07031742404503824060e29a81c0c034791140ee90300c08a0703024246150386c98030aa81c12790a80140e060480d18a2b0480c1c0b50381898030aa81c0c092513940e0604bac2aa2b0480c2a905
  | 5, 2, 9 => 0x30242a8e05a81812200a82d40e0604bb81ca07033b406155
  | 6, 0, 0 => 0x3819e4090185580e2b0480c2a0e63f01c0c090183980007030241c185038183609018558d00703025340367881c0c090185580e0604854ce18603818129a0193980e060480cce0e60001c0c092505540e097800c2a0060381812030abbd8000703024069450382406150700180c092c00c2a0b6
  | 6, 0, 1 => 0x381812550905580e06048482a446000f00c090785540e2403024060460381812030707d8780703024060460381812030208d80e067a024060e60381812030abcd80e5c03024061560381806152200180e0604b6806156039140c09018558000703024062352f01c0c090181180e060480c2a7c6
  | 6, 0, 2 => 0x3bd40c09019398bc07030242a1860381812120a82d8bc0703024060e63401c0c090181180e060480c084e60381812032717d80e0901854001a60001c0c090193940e060480c2abe60001812030202d40006049602a0b50001c0c550905540007030482a4450381856030a91180e450300c2a046
  | 6, 0, 3 => 0x3824aa030a80180e0626824064e60382406152200180e060480c2a0460001c36090185540e060480c2a5f60381812030abdd87807030242a18603024061505b4d80e1003024061567b01c0c030a9118780703024060e603818ba550185580e062e80c2a446039700c090785580e45030241e156
  | 6, 0, 4 => 0x3401c0c0901839878070310406156033d012030a82d80e0626824061560381812152706180e060480c1c4e60381894030a91180e2b049540615603aa80c09018558000604854300b50001c0c0907939400060480c1c0b57c81c0c090185580e060480c2af860001c06152200140c0901854ce0b6
  | 6, 0, 5 => 0x381856090181180e064d0c0061560381812030a83980e060483c2a046038189a030a81180e060480c2aa967d81c0c090185580e060480c2a3760381812030200180e0604be8060460382406150002d80e0604954061f60381812030a8b980e4503024066163401c0c090a86180c0901b502a0b6
  | 6, 0, 6 => 0x3818125d0181180e060480c1c00603b380c0901855878060480c2a0b60001c0c090a96940ec7030240615603bf00c090185580e06268241e1560001c0c4a0a9114bc060480c2a0b603818125d3685580e5c0480c2a0e6000000e060901100e06049282a4460001c0c090901140e0604bc006156
  | 6, 0, 7 => 0x381812030a86980e06158242a1860381856090183980e06048482a6760381934030a91180e060483c2a0e60001c0c300185540e060480cd61560001c0c5d0181140e5c0300c2a446039140c55018559ec070302406046039140c030a9118000703024066150381812300185580e060485430006
  | 6, 0, 8 => 0x3818125d01839966070302406156039140c09100559fa0703024061560382406660a8018000703024064254f81c0c090185580e0616024061560001c0c03271114780703024068f63401812030a82d80c09018549c0b60381812550193980e060480c9c4460001c1203020014000703024240e5
  | 6, 0, 9 => 0x1c12030700140e4504954061560381806150211180e0901854ce00603819fe0901855800070300c2a4450381812032702d80ee7030240615603bd40c09019099ec0703024060e6038181255018558700703024061560381812030a91180e06049742a18603bf80c0901855800070302406605
  | 6, 0, 10 => 0x381812030aa3d8bc0703024066960001c56090183940e060480c9c5360381812030a9d580c0901854000b60381812030a82d87807030242415603bd012030a80180eaa0300c2a4460381812030aaf180e060480c2abf603bd40c030a9118bc0703024241560001c8a5501855400070485430005
  | 6, 0, 11 => 0x1e01812030a99d8000716024061550001c8a060181140006048482a0b50001c0c0f0a91140e060185488a960381812030718180e0604960061560001c0c090aa3940c2b0480c2a0b6039ec12030a80180e5c0302406046039140c090181180e06049541e15603818120f0a91180e062680c2a446
  | 6, 0, 12 => 0x1e01c12030a80180e9c03024064e60381948090185580e060483c2a0b60302406150591d8bc070480c2a0063401c0c090905580f0103024061560381a00090185580e0676024061560381812120a93980e06018541c4460381812030a94d8bc07031740615603818129a018119920703024064e6
  | 6, 0, 13 => 0x1c0c090181140e060480c2a6960001c0c092c0554000703024065f5039700c090a861878071582406156039700c090183980e45030242a186039140c09018398d0060480c2a6760381812030a95d9ec060480c2a0b603819e80901a5199207030240615603024ba030a82d80e090185400c46
  | 6, 0, 14 => 0x3401c0c090199d80e0604c10061560381812120a80180e060480ccc1560381a06090185580e060480c9cc860381812033393980ef503024060463401c12030a80180c480480c2a0b60382406152700180e06019ac2a44603818129a0183980e9c03024061560002406150002d40e068102406156
  | 6, 0, 15 => 0x3401c0c4c018558fc070302406156038181305018558000703024060e50001c0c090781140e062a80c2a4460381812030ab2180e060480c083760381812030a99d8000703134060450381856090905580e067a024064e6038189a090181193e070300c2a4460381812030ab4d80007030249c185
  | 6, 1, 0 => 0x38180615221d588a060480c2a0b60381806152202d8bc0703024064e60381812410185580e06049742415603ba40c090185580e060480c2a1f603bd40c0901839800072e024060e50381812036a05580e0604854081860381812030701180e0683024061561e01c0c094c05580e060480ccc006
  | 6, 1, 1 => 0x2f01c0c090185580007030241e0e50001c0c09019ad40e060480c2a9460001c12120a80140c094d00c2a0b603818120f0a99d80e870302406156038ac12030a80180e0604940061560001c0c41018554780703024064e6038189a090a86180e063d82406156038189a09018398b8060480c2a0b6
  | 6, 1, 2 => 0x1e018560901855a100703024061560001c1203330014d00703024064e67b01c12030a80180e092e80c2a0060381a0e090185580e2403024061560381812030ab118780703024061560381812030a88d800060480c9c0b503024061505af980e062d824061563401c0c092785580e06048541c186
  | 6, 1, 3 => 0x8481c0c09018559ea060480c2a0b62f01c0c0907855800070300c084453401c0c090185580e060480c2ab662f01c0c093c85580e060480c2a4e603818e2090185580c0901854080b6038181255018118700703024060460381812030211180e9903024061560001812030a82d420060480c2a0b6
  | 6, 1, 4 => 0x381812030a9f580e0604c28061560381812032700180e060480c080b60001c0c0901a3d40e06049602a0b6039700c090905580e06268245e1560313412030a82d80e450302424156001780c5d018554780604974061561e01c0c0907855984070480c2a0062f018125d018558d0070d82406156
  | 6, 1, 5 => 0x1c0c43018554000703054304450001c0c0909139400070300c1c4450001c0c090194d4d007030241e1560381856090193980e060490c061560381806153391180e06049542a1860381812150c11180e060483c2a4e60302406150702d80e0604954060e603818120307111800060483c2a0b5
  | 6, 1, 6 => 0x7b01c0c09019398006803024066750382534030a80180e0604974064e60381812150c02d80e060480c1c0b60381856090185580e5c0480c2a00603bd40c430185580e450480c2a0060381812030aa4180e060480c1cbf603819e8030a91180e060480c2a0060381812fa018558003c1582406155
  | 6, 1, 7 => 0x38189a09090558000703024066650381946090193980e0604974061562f01c0c030a91180f0c030240615603818120f0a80180e060480c2ab460001c12032700140e060480c2a4760001c0c033591140007030482a0450001c0c09019a540e0604c2c064e60381812033591180e06048482a046
  | 6, 1, 8 => 0x381812910185580e0901854080060381812120a83980e060480c2aa2603a5c0c090185580c092a80c2a0b60302406152202d800070480c2a0050381812030aa2d80e0652024060e603818ba030a81180e06158241e15603818130b0185580e060480c2a9d60381812030a985878070300c2a446
  | 6, 1, 9 => 0x1c0c090187d40e0604930061562f01c58090185580e06049741e1560381812030a9098d0070300c2a4460001c0c090206140e0604c34061560381806152711198407030240615603bd412030a80180e060480cce04603818124a018558000601854880b50381890090185580e065182406156
  | 6, 1, 10 => 0x38180615221f580e5c03024064e6039140c090193980e060480c2aa760381812030ac39800070483c2a005038195a090185580e0604c10060e6038240615000b98000703130061550381812030207d80e060480c2a6060393412030a80180e067a02406046
  | 7, 0, 0 => 0x381812030a99d8000703024060450381812030a82d800070300c2a4450381812550185580e060480c2a4460381812030a83980007030241e155038189a090185580ef503024061560381812030a8118000703024061550001c0c090193940e0604a6806156039700c090185580e450302406156
  | 7, 0, 1 => 0x1c12030a8015ec07030240615603818125d018558000703024241550381856090185580e060480c2a0063401c0c090185580e060480c2a4e60001812030a82d4780703024061562f01c0c090185580e067a024061560001c0c090a8614000703024060e5
  | 8, 0, 0 => 0x70302406155
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 58
  | 8 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff02ff007e80003f41e01fe003cd467ff817ff03fe03fe05f
  | 0, 1 => 0x3c0067007e8000350007e00f000fd0066fed7f03fe1e6404a
  | 0, 2 => 0x1c0028079006bccbfd43ffffffc0ff80006a03ccbfd5c01fa0
  | 0, 3 => 0xe00fd001e6a300f0018061a88e00fd00ff817ffffffff86573
  | 0, 4 => 0xe000000ff817fc03fc1e01fe00ff00f8007e80003500001a80
  | 0, 5 => 0x30d440e00143f000a1c01fa0e000000006a00003501e01fe0
  | 0, 6 => 0xf000200000003b37f6a26404ae00fd07ff817c0f3519e01fe0
  | 0, 7 => 0xf0dff28186a20003501ffffff000d4071ffebc0c3511ffffff
  | 0, 8 => 0xfd07e0ffc7f03fe007e00fe00fd07187ea3f03fe007ffaf
  | 0, 9 => 0x3cd460668057fcbff5f81ff0000d4001fea3fc03fc1f81ff0
  | 0, 10 => 0xcd00af007e83803f4007fa8f0000007007e800fb51df81ad0
  | 0, 11 => 0xc00087fffffff000a1e65feaff202d7e1814ff03fe0079fac
  | 0, 12 => 0xf320257ffffff8fff5fffffffe00fd00ff817fc03fc03fe05f
  | 0, 13 => 0x3cd460e7815c00000007800cf3fff7f99ffafccbfd5ffffff
  | 0, 14 => 0xfc32b981e6a300c8015e65fea03cd467997fabfcbff4079fac
  | 0, 15 => 0x7fffffc0fc01e000000fffffff007e800f3518198014
  | 1, 0 => 0xf320257e07fc00fc01e079a8c03f00781e7eb3f0cae7c61fa8
  | 1, 1 => 0xf32ff57e015c07fc0bfc01fa00cdfda81f803c0ff51e07ffaf
  | 1, 2 => 0xfc0ff87e015c3f08ae5e61fe8e00fd001e6a33cf809c000000
  | 1, 3 => 0xfff02f81f00380fff5fd9bfb5f00ff079f7fbbccbfd4079a8c
  | 1, 4 => 0x3f0078ff817fffc0bff81ff0fcdffa8068017ccbfd5f86573
  | 1, 5 => 0x3f007fe07fc3fcbff5c01fa003cfd671ffebc000000180010
  | 1, 6 => 0x3cd460ff817c7000a03fffffffffff8ff817c0f0019e7ffef
  | 1, 7 => 0xe000000007e8033402a000000f3fff7f807f838cbf541fe01f
  | 1, 8 => 0xfc00287997fa83fc03e26404ae00fd07ff817c0fc01e07800c
  | 1, 9 => 0xfff02fff97fe80fc01ff81ff00cd00a8668057ffc0be19a015
  | 1, 10 => 0xfc3ff9f007e83ccbfd5e65fea000fd00066a13c03fc03fe05f
  | 1, 11 => 0xfc0ff87007e83803f41fe5ffaff3ffdf807f83ccbfd5e61fe8
  | 1, 12 => 0xf32ff5067805c0f0019fffffff32ff57e07fc07fc0be19a015
  | 1, 13 => 0x1c302981e6a33f03fe1c01a8003dd468060013f03fe1f80050
  | 1, 14 => 0x3001fffeb7f8f3f59ff9ffcf32d657fe0173fffffe3ffadf
  | 1, 15 => 0xe3cfd679f7fbbffffffc79a8cfffffff9e7fb3fffffe182011
  | 2, 0 => 0xf32ff57fe6b73cfb59dc79face00fd07007e83ff3ff9ffdffe
  | 2, 1 => 0x1483800001c7800c0fdd4ef007e83ffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff800755fc02553fff2210e097cd465bb40025521e02a80ff
  | 0, 1 => 0x97c8005114c02552100d56f0f0007ffa668fab7539e1665c15
  | 0, 2 => 0x37f1f83733c6acca7d42a8f009548704aa62024421d5d57fff
  | 0, 3 => 0x8008004ba4a337f78012e9880eab9800aa00025521fed06573
  | 0, 4 => 0xeab87fbffbfffeefe01f77fe06ef78fcaa73c25535192f9a80
  | 0, 5 => 0x974d440aa03c375261fd57c00eab8004aa60025d3501221000
  | 0, 6 => 0x910800355bc0299a62ab32ceaeab8007fff0037f7d192a98e0
  | 0, 7 => 0x919872cbe6a225f3401ffff0097cc40640703e5d2511fff0e0
  | 0, 8 => 0x6786eaf3c7ffffe045630fdd4e405994e23753800456cf0
  | 0, 9 => 0x97c944266b057fdbff5ba90e09548405bfee3e4427d5ba9fff
  | 0, 10 => 0x4400af55ec032038016ffa8c4896004aa6202dfb71dba9880
  | 0, 11 => 0x4c46087fff3c3752001f77feaff680034180037539012f9fff
  | 0, 12 => 0xb328005bb4ffe8ae61f6ed3eaeabf004be4002cca7c0bbacff
  | 0, 13 => 0x954c46266b1de5520012f9804b3b9f7d99cfaecca1c1fff3ea
  | 0, 14 => 0x6832384be6bfc88861566500097cf4ed994fbffdb9e12f9efc
  | 0, 15 => 0x4806007ffcc008ac000000c15dd4e7fd1140025f3100998c14
  | 1, 0 => 0xfbb8006eef3c08ade3f2f9080b7f8004be7e31a0c2c5261288
  | 1, 1 => 0xb3298024011c08ac6ff4573004cd7ffdbfcc3e5f351f6fffff
  | 1, 2 => 0xffff8034195c1a08ae52612e8eabf804be6e3edfa0000000ff
  | 1, 3 => 0xfff9879150c388adfffddff15b328705bf6fbbeee7d52f9a00
  | 1, 4 => 0x78aa03c3ffe601fedff0ddde7a8048016cca5d0d06500
  | 1, 5 => 0x22b1856ea4003fda7d522108097cdf7755fc3c8ac60099ac10
  | 1, 6 => 0xb7fdc61bf8ffd7519e02a8ffffffe000aa33fe5f24196773ea
  | 1, 7 => 0xa228000003c0133582000030fb329f7eea738288a614d5671f
  | 1, 8 => 0xfff8005994ffd33583e2200eaa229f57ffc3fc8ac7ff2f908c
  | 1, 9 => 0xdd48007ffffe88ac601ba9cf54cd67fa66bc7ffff82a99a000
  | 1, 10 => 0xdd4e79c104802cee7d5665fff0001f54ae6212cca6002a83ff
  | 1, 11 => 0xdd4c70755fc3faafe2b6ed3fab329fdec87382cca7c16653e8
  | 1, 12 => 0xfbbf80367b45c8ac6196ff3ffb329c46ea73fc5501d499ac00
  | 1, 13 => 0x39cbe48037539c1d57a0097dd46a66b013fff9e0900000
  | 1, 14 => 0x203081fffea33ffff19bf9efcb329446fe4003ffffd52f9aff
  | 1, 15 => 0xdfcf467ffffbbfff7ddfffa8cffffc64be6bb3ffffe0902411
  | 2, 0 => 0xfb2ff56fe6a32dfb5196fdb8cea2f806547803fffff9ffdffe
  | 2, 1 => 0x15cf202001fff000dfdf4ed156c03fffff5fffefc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 271 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 271 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 271 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 271 then wireAt i else 0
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
  | 4 => 35
  | 5 => 186
  | 6 => 123
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfdf344cbe72257a0e5e605c7dc8f2b0ecf9d1a04be97fde5b969425ea985c757a80920f39c899de992c941d18b8ddcc28a11f3ca873737b083d565d98194aebd7a1aced27989a0d87194d2a468d294a565a9ba2154119d64539da57b50c2e9614d61178a47d0ad0f47b28cf83a97726e361a703b330b08d417fb7273161e35150e38db4206116853055bccba
  | 5, 0 => 0x5193853b5103362d5007c8e84e613b164ac220864a5085964a279081488542c2466d415d4653ee7344b9308244a911dd41d7ccde410d826f407e38f53facc3b93cf96d553a9e1a413a97726e3a911da537481c12364724a533fd0e3633f0837b334b84ef317ffe712f8df08d2f7dd14f2d0109fc28db366b28568412282dcdac27b9bfe1274b45cf274159dc26b1e4b4238307f1229ceccb2217cabd1f16380d1e349fa71e33f1491b21c8691a6279dc16145c74144dd23712b6868812a81bdc120d0d3711df43be11bd14fd0fa1dedc0e5a15c10e34c38e0df3a9c50dc07dda09b4b0860871e9ba08669b7e05cd3a8905b81963056d263a04a559e1004cc024
  | 5, 1 => 0xae8e567cac34f1acaaa6aefba8672939a73edeb1a69f33f1a67dfa17a66f7c14a63a8704a57d1fdca5055762a4a78672a49920afa2b1593d9ec3cc329d7e16a09a9335b5970c960a960d98ae95bda074943f9d9792b4184b91a8a88b9190b72b8ea5022f8e565b6f8c29befa8a008c05887f5fa9865b17eb83511de182bb011a825e80c881b3d79c815a3dc77f109c527b155e10792f1bf87777e73776a966e373eaa0626fb297966efa63566e2c03b56c3d0aee6c05b0166af269be6aba946b684073cb63fd4b9f6363109e612db62361196f29604765eb5e9f25625e3eb30f5e2e0e305b37eecf5adeeb925adce13859b5fc7e58d707c158a222a756093348
  | 5, 2 => 0xff20da87fe8e6ca8fcf9f456f9b4d14ff9541c03f2c4d105f2bb4fc1f0479e69f03d9665efcc2296ecfa0111ec7bf62cec483e36ec289e7cea1144bfe7bfa2fae4709df9e2a98c7be0a3b304dd18e3b2dc8f2b0edc2c6b03dba2d8e0db59c1c8db1bd4c1d9f2fc41d93fd4b2d7376358cea64309ce51110dce39eca0cdf91d87cd39c9f0cd02aab6c939127cc9061393c685a607c5d31da2c5316579be97fde5bc470172bbbd41cbbb48a789bac48aefba474835ba0b219bb9cddc46b86deb6fb85b6ff4b81ecfa0b66365d3b50c1998b49b635db404c5d7b3b4cd9db2cab41eb10230eab05be8ef
  | 6, 0 => 0x7f5dffb97f482aa17e3a9e99792f1bf87842c9ca752947176bf2120f6aba946b69478eab65d903665e21244e5b37eecf5ab570fb58e6f25c58af978457f58c9057647bd9573d80645722f6e652b9fb644f6aa5084bb75dea4ad7f59e48d4e29647bdfd5c472e25f73f63e2d23e49a49339fbe7e937f60e723772dc3136fa6d0434868e873414ebf133d80d6532d3405c317ffe712f7dd14f274159dc258c480e24f2b48e23f2038021c99be5202fbf561fc3c26e1f16380d1e3bac671e29e5df1dfa2eb11c27b8bd17b54efa15fb06b41463a74f13f52d3d13195c25129dfe4510e6bb040fa1dedc0eb58cae0df3a9c50d59fc0a0ae759fb08669b7e00030188
  | 6, 1 => 0xfeb6f4a5fe66fc6bfdde5180fb03fd2ffa9d9133f9a4682af93d6d4cf609668af51082ecf27721f7f0c47005ecfb3426eca7b9d2eba9b53be9a3dbc4e39fa026df6eb873de17f42addad7359d8534a6bd7376358d33acc35cb3a316ac9c2cb20c9a0fae6c57b2755c459b9f3c3e14ac6bfe4b3a3beb7bba7b9e3b15eb9ac9224b799c159b53566ecb49b635db32f8d75b20881adb1ed5575ae7f34a8a9b34021a252f922a1454acb9ff48b659f9ebb499dcd98c69bc0cb71992a284c974979bd93e250f59398e0249348e19492b4184b9143081d90b3b74b8f5b40ab8ce78f53840e858a80f7dc4880407810
  | 7, 0 => 0xc3e14ac69dcd98c67f5dffb9202fbf561e29e5df
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x508000084100001922000001840000070800000000000100200000084000020080310402002000c400d110080200421003244020009080400400388010a20100104402006088040090100800800510014080200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x61968004e3504212904649c4631907308a418820
  | 4, 1 => 0x10e9
  | 5, 0 => 0x8b9b585570855d0a45b5a36509c6127c60f7b88d
  | 5, 1 => 0x7b9b0abe4e6be15a35b0751ad6c26d6c2106b610
  | 5, 2 => 0xa49ad6c20e6b5d48ca108bdb16d1adac20d836b3
  | 5, 3 => 0xab64d6b5af849b17d44f83a929c24d8420d7520f
  | 5, 4 => 0x6c22fa424e63a2f7b4cd695ed935b083614935a7
  | 5, 5 => 0x1adac1ed0b63084df16c614a35b06caaf
  | 6, 0 => 0x83a11841b083610842108420e8ba107c21084210
  | 6, 1 => 0x841b083a10ac2109465084210842b084210841ef
  | 6, 2 => 0x84212742308c2108421084210841cf83e158420d
  | 6, 3 => 0x524d9c212841ed8c2b5836b0942106c210
  | 7, 0 => 0x1084210
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 83 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 80 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 83 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80)))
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
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 660 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 656 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 660 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split z5_288 (range_split z5_304 z5_320))))) (range_split (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 (range_split z5_384 z5_400))) (range_split (range_split z5_416 z5_432) (range_split z5_448 (range_split z5_464 z5_480)))) (range_split (range_split (range_split z5_496 z5_512) (range_split z5_528 (range_split z5_544 z5_560))) (range_split (range_split z5_576 (range_split z5_592 z5_608)) (range_split z5_624 (range_split z5_640 z5_656))))))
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
private theorem z6_416 : ∀ i, 416 ≤ i → i < 430 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 416 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 430 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 30 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 30 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(32, 0), (33, 1), (34, 2), (35, 3), (36, 4), (13, 5), (37, 5), (15, 7), (13, 9), (41, 9), (15, 11), (43, 11), (13, 12), (15, 14), (15, 47), (32, 40), (34, 38), (34, 42), (35, 39), (36, 38), (36, 44), (37, 39), (41, 40), (43, 42), (43, 47), (45, 44), (45, 47)]
def r1sG : List Nat := [32, 33, 34, 35, 36, 13, 37, 15, 13, 41, 15, 43, 13, 15, 15, 32, 34, 34, 35, 36, 36, 37, 41, 43, 43, 45, 45]
def r2sG : List Nat := [0, 1, 2, 3, 4, 5, 5, 7, 9, 9, 11, 11, 12, 14, 47, 40, 38, 42, 39, 38, 44, 39, 40, 42, 47, 44, 47]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [16557350584320]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 47
  | 5 => 440
  | 6 => 335
  | 7 => 29
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfa0a1761f8dd79e4f8681607f455c489ee0b6d90df1dbd00dbdeaaf5cff22dd0cc49f1a8ca2be6dec3b89a64be8e3a75b55329d0b1fac264acebd891a4d9cd71a336aa0097543de997370b5896fbb8ef928dd1989148d0d38e3e9c158a42e5ce891920eb81c3b1667182d48f6bcbc9846965663063c990f85cc647845af753d65323cb9e50165fdc477fc1d7476832cb43fedb0942f80c7c3e46383036043f70337fda4231d3eec5251e50cc206ffb6a177b8eb309ea088f08c4963e
  | 5, 0 => 0x235718ba21d9213221cebffc205ddc1920229123200278a21ef97c851ee5d9171eb8380d1e612a591e29ba171e0a5f821d7ad48b1d4209d41c06dd681b8af34b1afc200d1aa6f51a1a720e0c19ec0d251936d61018dd5d5317c161dc172f4eda171b592b16f3d7c016ed0f7016cf8eec165cb78115aa106a1510fed214ef6d5d1445b0d613f7efef13cc57db1388c2b41318d4f812f3181e1265ac17121a8d4711ac41ef112f477a10752dd7100638670f8615460cfd36fe0c7f464a0c678d7c0c16e1300be606c20b87e9180b871e880b71dc290a350da90a0561d80946854908067a6a058fe465057dac7d029bd3ac01e52b8801caeab400770441000774ea
  | 5, 1 => 0x4a24966349da3fb149b63bc4496a51f548f5b18c489b5622487c8a2748383e57482126b047b6044a46f6d18e4666209f465417d6463cb7eb46273e5d45ba203142fbd6b941de6b44419f89023f851e853cdf32003ba04c273afd692a3a584a7b39dab0b138312f9e37bfde283764ef8c372a9f95371896cc36c8813e364b765b35d5c828358cb51b353124fa3469cf20339ae73432cbc3f531fb31253197e35e31841c2230b399702f5055152e214d892e0608b52d9956322c9775942c0ae8752be855512be1a9422a05c55e29c65501297e535a296e75f428bc154928934235282fbf5827a68432268742f62616aa1b25b0f9f0251e0d7124e5917424153462
  | 5, 2 => 0x7167d63b701b40c26f9dcc576f7d0a036f130c416ee3cc156ec688d96e396cc36e059f626df8b9b26df8a2256db9bfe36d7b1e896d45504e6ce020e06ca921ab6bcbc9846bc95e826b3fdad06a592d216979d133688b6ab867d2b180674bb7036717a00b66fc7d9666ddab6c665b4969611226aa5f40a30b5ec605845c77a6c15b8889be5b72c9a45b71833f5ab8edb05a3e502959ba30df585e13e25837393357b80b3156ff05305637857e559aa59c55988a3b549d703d53d65e8753af83d853a8910d53a00431537afb1052d4f25f50db0a0c5074e49f4fe6a8594f0665304e7e3d654dbc82424daa0a844d043f824c94b2014bfc22cd4bf90b624b13b366
  | 5, 3 => 0x983717ec97bc7a6597b25615974fea2797385b1b9594081494ea219893df078393c45f899397f0c292c834cc915488c3912dae14910c52b990a7215b905b59f68e5934488c322c8f8c0fe4ea8bbd31948a2e856689f1812e89d17eed89761b768960789f8814691d86d3249186c3e724867ce0f08658870a85d467c08538d9af83829c1483500292830b378e823f9d0e821294d182045218815f110e80db3d7a7ff095687fc9bab97f9836f87f7ab9b77f5c95807f1db33e7cf540ed7ce331f27c5490267c1ba1ea7abc052778fd1a20787b9366786d8b9278470d61770e328a75ed35ed75d782a174ee791c74bf80bf74b2041f7357f0e97344437f728d54bd
  | 5, 4 => 0xbce3fa0abca2d123bc5c9e7bbb9bf1d4ba933a09b999cc26b9844959b95abca0b7b9d363b625d094b60b84aeb606f8e5b5bec95eb51216cbb4d30745b4b6b354b399b948b371c3aab2213450b1ef0574b1371403afca80faaf001b4eaef84b53ae17d08fad675019ac966fd4ab83c99eab8006afab4f5e54aa5e4b1caa3fc014a9901b34a96df5cfa934b7bda927a646a8fa211da88b0df0a8446f49a835d8cba78c522fa6f7fb6fa6834854a507abdea4d9cd71a3c02c39a3ae2370a2704614a214e29da20a5f8aa1dd3c84a0fd03bda0724e899fe6882c9fbc9ef99edc4f859e9b53f69cc5f8c49bea992e9a1fd6439a186da799c0cca198fa57c1987de1f5
  | 5, 5 => 0xe225bb8fe208250ae15612c2e14790c3e12349bce116e868e0ed3e26e0e3001de031444bdfff255ddf4d8796de0ec465ddfd62dfddb8521adcd4c551dbd590bdda65d28eda130e1ed9a72b47d98186fad975ad84d96e75a4d968c36ad82c6218d81610c1d6eeb9c5d5de1d33d548dea0d4683e24d2ef91e1d2cfb92dd2917437d24569e3d0197030cea5c00cce67dc86ce4803d2ce09bedccdbdb488ccd26376cc6c4967cc6a28b0cb2a5184cae4ffdfca032d45c9695de3c804d00fc7c36c0fc7110009c5c4c33dc4d157c7c3943823c2fa7688c2c6cc47c2c07ae9c2894aaec1c66d6dc1626cb3c0cfae7dbf4b77e2be5965ebbd7bdb4ebd5c0f4cbd2303ea
  | 5, 6 => 0xfdfdcadafc2b37dafc23210dfbd7d172fac9e0cefa821367fa4dbed1fa34c9d2fa23f5bdfa20fb5ff95958b3f8d00b72f747d935f6f39cd5f6de9ce3f5994604f53de28df4a9f5c1f455c489f389aeeaf3239960f31ad905f3147394f2e6fb38f2513181f17ac392f035c5f9ef9ccd54ef1c4575eea3818fee8cbe39ec10465beb8d48c3eb1517f9eae57a55eab9b482e9932b91e8bd0804e7d83d1ae7b08ef1e7889100e77850a8e7130469e70733a8e6ba8439e589afd8e56ab578e507f589e4b3ca62e48a8095e4845faae45af6f6e448df6ee43552a9e3f455c6e25df9e8
  | 6, 0 => 0x30e710b830db267130d6ffe230499d7b302f8ce23029c4c72f9f757d2f3d66202d532f8b2ba0e59d2ac1145c2a8e380129ce8d8627ff330126e19bf9246b0ba323f7e92423941d5b22bc7a4a21de4b08204879841facb8561f7033c91f5500e11e8492181db20a241d26e0d219fcdcbd19e066be180a09ea180605f117ed45a317a5396a176629e416f3d7c016b4c83a14f99a1c14bc681a14abc546137fdc2e1318d4f812a2c9fe117b9b0a115886ef0ffda3820f49110e0e7023560d8a78630b71dc290ad9cf6709e86dfb09c790d60803478806a6168f0641460f058fe46505616d1d05427a1e053fdb7b0514ee4f045207090352024a030151790257c965
  | 6, 1 => 0x6975341167918a2c675f6d7267243b1367219c70662cdfd1643bcb12626ee82d60e5074d5f8491825f507eba5e850c2e5d3beb405cee5e055ad4bfe95ac8c95f5a7d691d59285e395916ad9957d6a2ba577b06f9573077e95580c95554ddcc1a547fcbb953f7bec4532edde4506e7f2e5014fdb04f45f8dd4f36a8fa4dccdb544d81105f4cf6d8ee4b8a6aaa4b50a0ad4a9c291149ad0c0e4970cc8e496a51f547669837463cb7eb4617139e45e89c5645dc8d8145812a0a443e8d7143aa6ef042be05b741de6b4440f974af408997123c699caa3be104923b28c1d23adc66a737bfde28374878f83654b14c3645a9003602a4dc35ad773a33214405315a125c
  | 6, 2 => 0x9846f39b9836724196ac916196690573958f6af2951c7dbf9169f276903964ed9001bed48f6d2d8d8f21860d8eb098a68db76d598cca83998bed52b38b60144f8a2872cb89bd03a787659d58870a39e186e3004086a4ad4985a5f0788594a18a855cdd6b84db3f77835ab7bd823f9d0e819f81f980db3d7a80538a1c7ff826a57fec20777fa40e6c7f3856a27f1f75fe7e779eeb7df175d97dd7502b7dd631057cb1d1a97c7db6987c1ba1ea7b0c15be7a2ae742794e7baa78fd1a20779a9dc676af7862759fbe6d752a9aed73d2db8873774c1c735d5bff7337818971f6c4627167d63b6eef96c16dfce96c6d13ab906cf5da636ce020e06c9685eb6bca2ef0
  | 6, 3 => 0xbeb3f465be2f86ffbe06c66fbdcaf761bdc60a32bcaa8a54bc20111ebb9bf1d4bb9986d2b9c6c625b999cc26b98a0a69b942854cb912fa03b83c4765b79f8e82b751b9acb6f4b333b6cca5e6b5d131f2b5b81f7cb59144cdb56b9880b51216cbb4b6b354b4931f91b37fd439b317d927b2bccb01b24fb8c1b0b497b9b0165ac6ae962dd4ae3515a6ac6dc0fdac515e29ab087c5aaa5e4b1caa0e7879aa08b99da892be35a8640d78a835d8cba82e3c32a8076183a7be4e76a7a8cba9a6f35e4da590bfd8a58c2fe5a568b28ba3c02c39a3ae2370a3a686d7a38149f7a37fac28a34b2360a2db35a49fb6d0a99fa9b1759cdf2a1f98fa57c198cbe07998c5d9dc
  | 6, 4 => 0xf1ebed43f0960363efb05c7bee03d179ec8120f5ec224d2aec10465bebb33fe2eba23452ea4fba2ae9b9023ee990f4f1e9475e4de8457dafe7a11462e78ca2b5e7827e65e4de95fbe36264dde2354b11e14790c3e124b113e0fdd664df321008df139509deaec489de5a4849ddfd62dfdcbcbfbbdbed0874da8bdfaeda4f4c87da270f2eda20d53fd975ad84d8bda17ad7c2ee4fd6b34f7ad6a58d96d628af5ad4683e24d3ae3228d0d157b6d08351f3cfd813ffcfc0bdb8cf99e309cf937a5acf73437fcf0cd2a7cef53eedcec1e1d5cd6708c2cb5b9228caa52767ca851d4cc8a5e75ac73e9d99c70e3ce8c6d3dccdc4e3c794c066cd23bfeb6912bfbf85db
  | 6, 5 => 0xff34a24cfd811e5cfd31b98dfb6b3818fb1f86a4fae6c8c2fae0e8cefa8c0fccfa4cf9fdf93e1e1ff71d06d6f69f542df4a9f5c1f2ee13aef2bf9c66
  | 7, 0 => 0xe9475e4de2354b11ddfd62dfdb303c9fd975ad84d0d157b6cec1e1d5cb56f506bcaa8a54a7be4e76a2db35a4983672418151f4be7f3856a27bde9db26bca2ef067219c703c6da0a33c08d0233b576e792c66de4128b59dc216f3d7c014f99a1c1016d69b0bf0396e058fe465058847cc05616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000f000c0c00000c0c0aaaa0000aaaa00000000ffffffff00000000f0f00000f0f0cccc0000cccc55aa000055aa
  | 0, 1 => 0xaa550000aa55ff000000a000aa000000aa00aaaa0000a0a0ff000000ff00c0c00000f0f0555500005555aa000000a000
  | 0, 2 => 0xf5000000f500f0f00000f00055000000550055550000aaaaffff0000a0a0aaaa0000000000ff000000ff3f3f00000f0f
  | 0, 3 => 0xaaaa0000a00000ff0000ff00aaff00000000a0f00000a0f0f0f000000f0ff00f0000f00fffff0000f000ff0000000000
  | 0, 4 => 0xf0000000f000c0c00000e0e0aaa00000a0a0aaaa00005555ff00000000ffaaff0000aa00aaff0000aaff555500005f5f
  | 0, 5 => 0x55000000ff00c8c00000c8c0f0f00000a0a000ff00000fffc0c00000ffff00000000f0f0a5a50000a5a5c0c00000f0c0
  | 0, 6 => 0xc8c80000c8c8f0c00000f0c0aa880000aa8855ff000055ff5555000055000f0000000f00a0000000a000333300000000
  | 0, 7 => 0xffff0000aa00cccc00008888cccc00000000aaa00000aaa0ffaa0000ffaacccc0000ffffcfcf0000cfcf0f0f00000f0f
  | 0, 8 => 0xcccc0000cfcf555f0000555faaaa0000aa88f0f30000f0f3ffff0000ff00ffaa00000000ddcc0000ddccff000000aa00
  | 0, 9 => 0xff0a0000ff0acccc0000cc00fff00000f0f0aaaa0000aa000e0e00000e0effff0000aaaa333300003333ffaa0000ff00
  | 0, 10 => 0x555000005550c0cc0000c0ccff550000ff55e0e00000e0e0000f0000000f5555000055ffaaaa0000ffff00000000aaaa
  | 0, 11 => 0xff0000ffffcccc0000ffcc00ff000000aaaaaa0000afaffaf00000faf0ff000000ffff557700005577fff00000fff0
  | 0, 12 => 0xffff0000f0f0aa000000aaaaaafa0000aafa000000000f0fcfcf0000cccccccc0000fcfcf1f10000f1f1a0a00000a0a0
  | 0, 13 => 0xf0f00000a000ff000000ff55cccc0000c0c0f0ff0000f0ff00ff00000000ffff00005500333000003330aaff000000ff
  | 0, 14 => 0xf3f30000f0f0cece0000cece88cc000088cc0a0a00000a0a0f0f00000f00cfcc0000cfcc050500000505ff000000fa00
  | 0, 15 => 0x554400005544cccf0000cccf00ff000000f0cfcf00000000aabb0000aabbaaa00000aa0000550000005500f0000000f0
  | 1, 0 => 0xe0c00000e0c0333300002222ff000000ee00aaaa0000a8a8fff000000000333300003300f0f00000000000aa000000aa
  | 1, 1 => 0xfafa00000000ffff000000fffafa0000f0f0000000005555aaaf0000aaafaaff0000aaaa55550000ffffcccc0000eeee
  | 1, 2 => 0xc0c00000ccccffa00000ffa0ffaa0000aaaaffff00005555555500000000333300003030f0f00000ffffccc00000ccc0
  | 1, 3 => 0x303000003030f0f00000f5f5aaa80000aaa8c4c40000c4c4f5f50000f5f5ff000000fc00ff000000ff0fcdcd0000cdcd
  | 1, 4 => 0xf0c00000f0cfafa0000fafa323200003232aaaa0000aaffcccc0000ccffaa0000000000f5f00000f5f0555500005050
  | 1, 5 => 0x55000000ffaaaa0000aaa0505000005050cccc0000dddd0000000000ff0f0f00000a0acccc00008800cccc000000cc
  | 1, 6 => 0xffcc0000ffccffff0000eeeefefe0000fefeff000000cc00cccc0000444400ff000055ff00000000ff00f0f00000f0ff
  | 1, 7 => 0xffff0000fcfc003300000033aaaa00008888fafa0000aaaaccff0000ccff000000003333eeee0000eeeeffff0000cccc
  | 1, 8 => 0xfffa0000fffaeeee0000ccccfcfc0000fcfcffcc0000cccceecc0000eecc111100001111faaa0000faaafffc0000fffc
  | 1, 9 => 0xffee0000ffeefff00000ff00ffff0000ffaadddd0000ddddeeee00000000fa000000fa00ee000000ee000f0f00000000
  | 1, 10 => 0xffff0000ffccffff0000fff0ffff0000fafaffcc00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x316011540b0201144130b0612403060c1140307060d40b05100440b060c0440302010f4030706094030e06054030b0a0d40307060c4030b0a094030706084070605044030201004
  | 4, 0, 1 => 0x30b060c4230201054030201224030b060840a0511044031706054031601214030b06204030b061f40201051e4011d1c1140b1b01054030706054031a01054191806054031706094
  | 4, 0, 2 => 0x32706214030a051140306052c40b0a050440b2b052a40b011d1c402011d0d40b0a0d044030b012940b28050440327061540b0a090440b2605044030b062540b0201244
  | 5, 0, 0 => 0xb023a09045030b390d385030b02370d5030b3601355030b0201345030b020133503020530115030b0605325030b060d315030b02010950b020530045030201052f5030b022e0d5030b0201255030b0206155030b2d010d5
  | 5, 0, 1 => 0x3480105385030b0247055030b020146503022701155030b0201155030b0201455030b440105543420201055030b022b055030b0241095034002010953f1802010d501053811045030b023e095030b023d3c5033b010d385
  | 5, 0, 2 => 0x340023d055030b5401095032701055354a480201125030b02015250b020151505033b2706055030b16010953b02010d045030b02010d5034f0105385030b024e4c5034d0b06055030b014c385030b01054b54a0b0212495
  | 5, 0, 3 => 0x5a02010d045034002010d5431802054950b02014c0450b3a0a05045031802014c548020105045030b0201595030b0241155030b023e0d5030b023d215582701050450b023a0d045030b02015750302560511503550201155
  | 5, 0, 4 => 0x30b63053850b026205045030b6101055030b01211c50b060560045034d2701055430201055f5030b16010d5431802014c5030b025e055030201210d5030201055d5030b02015c5030b02063c50302014c115030b5b01315
  | 5, 0, 5 => 0x67030706055030b0706055030b020c4953f18020105503400206055030b2d01125030b0201665030b02093050b020a050450302016511503402d01055030b0605645030605601154303020121503022149115030b54010d5
  | 5, 0, 6 => 0x30b020d3050b023a050450b3d0538045030239051150307026d055030109381150b023905045036c06051150302010d6b56a0b0201095030b02013c5030b0205695030b3a053850b010938045030b020621503020168055
  | 5, 0, 7 => 0x35827010950302270121503700201055030b02012150b0605042a5030b6f010d50b010d38045030201052c50318010d385036e0201055030b024105503023a051150201091104503400201055033d05381156a0b0201155
  | 5, 0, 8 => 0x30b0276055030b0215495031827060551802010d045023d0511045030b0221755030b060574503070105385030b0105735033b023d0d50340023e05503010d38115030b0272055030b0160715030b023449503480201095
  | 5, 0, 9 => 0x35827010d503020121785030b77053050b026d050450b06053804507020105045032706051156703060511502010d11045030b023d4c500030b0a0540348023d055030b0660095034002011250b270605045670b0605045
  | 5, 0, 10 => 0x3070605419030b06055030201057d5030b7c0538502060511045030b02017b54a0b011238503070201085030b0239095030b060d605030b02017a5033b02060d50302010d79503026d0511503060538115034802010d5
  | 5, 0, 11 => 0x3010538115030b06050c5030b02064c5030781010550302012180567030b060c5030b02017f5034802060550b024e050456a0b0201055030b023a095030b3d09385033b0201345030b027e0550b01053804502011d05115
  | 5, 0, 12 => 0x35827013c5020105110450201211d115033b02010d5030b02390d50b023d09045030b023c4954a020112115030b026d0c54318024e055030702010c5030b02018454318010538503832701055030b020582503024e05115
  | 5, 0, 13 => 0x34f0201055030e0201055030b5b01605030b02014c50b028805045030b3a0a055030b87010d503480201055030b270609567030b06095030b020586503012138115030b023a0d5030b3d0d38503023d0911503850201055
  | 5, 0, 14 => 0x3023d0d1150b0201128c50b810105645030b02018b502012111045030b02214950b023d0d0450318023d0d50302018a115030b010c385030b026d095034002054954a0b0201895030b060938503070201095035a02010d5
  | 5, 0, 15 => 0x30b026d0d5030b060d385030b6c060550302010c115030702010d503020609115030b8f01605030b16014c5670781010558e0302012150b02010c045030b27060d567030b060d50b020609045030b8d016050307023d055
  | 5, 1, 0 => 0x31802060d50b029705045039602010d5039502010d503029005115130b0201125940b0201935030b0134385030b02059250b9101052a50b029005045030b024e095030b0a05045030b0612605030b0109385030b0263055
  | 5, 1, 1 => 0xb020134045030b8d06055031802013454a0b023d12503070206055030b81010c50399020105503020109115030b02980550302060d115030b01153853f0b020112500030b060c4030b023a0550b0201090450b02060d045
  | 5, 1, 2 => 0x19180201055030b9e01055030b02019d5030549381150b0201150450b022b05045033b1601055030b029c095030201341150b05493804503170201095030b024e0d543180201095030b9b06095030b010d385039a0201055
  | 5, 1, 3 => 0x431802010d502054911045036c0105785030702010550302059f1150302010d115033b020d495033601051150b010a05045678101051150b02059f0454318023d055030201151150b02010d0450b360105045031802010d5
  | 5, 1, 4 => 0x32d01051150b025e05045030b0205a55030b0135385030b0201a45030b024c495030b02a30550b2d01050454a0b02061250348020549503023d211153f0b0201a250301051c1154a0b2d01125030ba101095030b0201a05
  | 5, 1, 5 => 0x3a601601150b020166045431802060550b3905380450b0201350450b0237050450ba60160045670b81010c50301211c1158e0201056b5030b013c385030ba1011550b02011d055030b023d0c5030b0290095034802014c5
  | 5, 1, 6 => 0x302013c115030b02011f503400105385030b09493850b02010504503020621115030b02900d5030b0105a750b0201211d5030b027c0550b02013c0450b3a05380454a0b0201125033905381150302013511503023705115
  | 5, 1, 7 => 0x30b02099f5030b02060c5030b02a90d5431802010550302a805115030b9b06055030b36010950b023e05045030b023d345030b72053854a400201125030b020120503020105115670b8101095030b01213854a0b023e125
  | 5, 1, 8 => 0xb02012104513030b06055030b7605385030b0201085030b02018a5034202010d503023e051150302057511503020134155030b0105aa5023a051104540020105045033b02014c50b020949045030b028805503170201055
  | 5, 1, 9 => 0x30b36010d5030b0201ae50302010d15503160105115670b81010d5030b2d010950b54010504503020121115030b9b01ad50b160105045030b0d4938503181601055030b02ac05503020949115030b023d15518020105ab5
  | 5, 1, 10 => 0x30b023709503020d491155a020105b15030b020634543030201155030bb00105503020105af50b020d490450318020d495030b02010c5000b0a05044030b020d9f5030ba101055030221751150354010511543181601055
  | 5, 1, 11 => 0x3b402010d50302010d5f503070205495030b02b3095030b0530385030b390938503020105b25030b02903c5
  | 6, 0, 0 => 0x30b0201345030b02010da264a0b020105046033b020105116030b0281010d6b8030b020109603b70b020109600030b020109567030b02010560b023a01050463b0b020105046b6030b020105600030b02060d5030bb50201056030b0201053c6030b020605126
  | 6, 0, 1 => 0x3b70b02010d603b70b360105600030b02010d500030b3601055030b020105126030bb90105386030b02012105600670b810105500030b0201155030b0105380465a0b020105046030b020509496030b40020105600030b05493854a0302010511603550b0201056
  | 6, 0, 2 => 0x302b90105116030b0201058c6030b02050d4960302010511046030bbc0201056030b0201510560b02b9010504603580b010560600030205491150302bb0105116430b020105126000b020549045030b020105ba6b8030b02010d63f030b02010d600030b02059f5
  | 6, 0, 3 => 0x30b9b020105603b70b0201356030b020105b1600030b390538543030b02014c600030b020135500030ba601605030b020105a26bf030b0201056030ba60105386030b020105806030b020105be643030b0205496030b0201056b6030b020105bd600030b2d01055
  | 6, 0, 4 => 0x33b0b02010d6000b023a050450b180201050464a030b023d0563f030b0201056033b0b023d056030b01053811603a602010511600030b02013c513030b02010560ba6020105046030b1801053864a030b020109603c00b0201056030b010538746033b0b0201096
  | 6, 0, 5 => 0x30b0201054c600030b1601055030b02b90109643033b020105603480b020105603580b2701056030b02010904600030b02012154a030b02010d6000340020105500030b020949567030b02054960b020105110460318020105116033b0201050d60b02010504506
  | 6, 0, 6 => 0x3480201051264a030b0206056030b020105326030b02010d31600030b020d495030b020105536030b0205124964a030b2d01056033b0b0206056030b023d05046030b020105c2600030b540105503580b01053868e030b0201056030b020105796030bc10201056
  | 6, 0, 7 => 0xbc5020105046033b02270105600030b0205305030b023a01056033b0b0201056034d0b0201056030b010509386030ba60201096030b02010993603c40b020105603580201051160b91020105046030b02c3010d6030b02b9010d6030b02010d046580b020105046
  | 6, 0, 8 => 0x4a03400201056030b01050d386030b02c601056030ba602010d60302010509116035a0b02010564a030b023e056030b02010911600030105381150b0201050904603c5020105116030b180201096030ba6023d056000b010538045030b0206050464a030b0201056
  | 6, 0, 9 => 0x358270105594030b0201096030b02010504603580b0290056030b1802010d6030b02010564643030b024e056030201056011643030b0105386030b023d051160002010511045030b02bb010564a030b02011260b0201056004600033b02010d5030b18023d056
  | 6, 0, 10 => 0x36c02010511603c70b0201056430b020105046430318020105603580b020109667030b026d0566703070201056030ba60206056030b070201056030201050d116030b02010d11600030b02014c5030b02c30105600034802010550b0201050d04603180201050d6
  | 6, 0, 11 => 0x3580b02010d6030ba60201056030b020105936030bb95401056030bc50201096030b02060511603580b023d056030b18020605603960b0201056030bca020105603950b0201056030b02c901056030b010538c86030ba60237056430302010511600030b0605605
  | 6, 0, 12 => 0x30b023d05096030b020105506030b02016009600030b023a055000b0201090450b0227010504600030b3d05385670b0201050460318022701056030b180201056030b0201057464a0b02010512600030b023905500030b010938567030b01053860b020105042a6
  | 6, 0, 13 => 0x302010538116000b023d05045030b02010d0964a030b0205496430b18020105600030b010d3850b0201053804603580b0206056030b020109156030b010512386000302010911503022701051166703020105116030b020105116033b0b0205496030bc502010d6
  | 6, 0, 14 => 0x302012105116030b023d050d6030b02010d606030b02012111600030b27060550067030b0605594030b0201056000b02010d04500031802010d5030b02010571643030b02010960b020105120460003023d05115030b02010d346030b02cb0105603830b0201056
  | 6, 0, 15 => 0x67030b02010c6030b02060509643030b023d0560b0201510504603ce0b020105603580b020105600030b0605385000307020105519030b02010560302010511786000302010d115cd030b020105667030b810105603580b02013c6030b02cc010960302010512116
  | 6, 1, 0 => 0x3b70b010538603028101051160b02010504b1600030b01053850302010511806000302060511503020105116b60b02810105046030b020109ad6030b5b02010d6030b020105896000b02060504543030b02010d6030b910201056030b0201050c6030b020549046
  | 6, 1, 1 => 0xb70b02010504667030b023d056000b020105045030ba6020549603550b0201096030b02010534643030b0206056030b020109386004a0b020112503420b0201056030b02010509603cf0b0201056b8030b0105386030b02270109667030b0201096030b0206050d6
  | 6, 1, 2 => 0x30b6c0201056d2030b0201056030b180205496030b0201050d60043180201055030b0227010d667030b02010d6030b020112096b80302010511603b7020105116030b0201051560003020105115d1030b020105603d00b0201056b80b02010504600030b023d095
  | 6, 1, 3 => 0x8e03020105116030b0201120d6030b020105ab6030b02cc01056030b010538326030bb40201056000302012111500030b023d0d5030b5b0201056030b0201055f6030b023d05126030b02011260643030b0201056030b020549116030b023a05046030b02010d386
  | 6, 1, 4 => 0x4a030b0105386030b8f020105603580b0205496030b020105356030b9b020109643030b1601056030ba60105606033b0b0105386030b020105c86030b8d0201056d3030b0201056030b02810109600030b02010c500030b020609567030b0206056
  | 7, 0, 0 => 0x30b02010504600030b02054954a030b0201056033b0b0201056b8030b020105603b70b020105600030b0201055030b02810105600030b020605500030b02010d5030b02010512600030b023d055030b02010538600030b0201095030b02270105667030b0201056
  | 7, 0, 1 => 0x43030b0201056030b0201050d60003020105115030b020105606000b020105045030b02010509600030b0105385030bc5020105603580b0201056030b020105116030b180201056030ba60201056030b02b901056
  | 8, 0, 0 => 0x30b0201055
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80ff400019203f23ff500075a0fff14bf8e1d7c0c3b646024004a
  | 0, 1 => 0xfb7ff6bf01fe83e03fd07e47feaf80ff40001d6800dc00afc07fa0
  | 0, 2 => 0xc00eb418e1d7c000000001bf5b5ffffffff9029281fc02ffff8a5f
  | 0, 3 => 0xfc8ffd40ffd7ffffc52fe3875f0c7000a181fd6bffffffffc00a00
  | 0, 4 => 0xc00eb40001d683f03ff07e40a4af801401fffffffffffff81b8015
  | 0, 5 => 0xeb40601b2031c3af803f805f000eb40001d68311faf280075a0
  | 0, 6 => 0x308d911801d683e23fd403f805f037002a7002803003ad06788253
  | 0, 7 => 0xffffffe61db230c384067e07fe0fc8ffd461df6b0e3f7479c78a0f
  | 0, 8 => 0x30ed91807e007ff23ff5638f5f3ffffffff902928c3b6467c07fa0
  | 0, 9 => 0xf88ff5461db233fc3ff87e47fea38e141dfffffff3c49b9fe47fea
  | 0, 10 => 0x30002001d9233edffdae2075e000f001e06e0057f23ff500075a0
  | 0, 11 => 0x7febfe61df6b01fc02ffe47feaff0ffe1f01fe801dc02bff87ff0
  | 0, 12 => 0xffffffff01fe83fe3ffd000000038fdd1e61df6b31c7af8e2075e0
  | 0, 13 => 0xc70ebe1f01fe80c3b64663ff5ff07f00bfffe297f3c09b87ff8a5f
  | 0, 14 => 0xcf1efe671dba38c3b6461c40a0a38f141e71dba3001c002fc07fa0
  | 0, 15 => 0x6000861fb23c1fc02f9c78a0fff9fff7f81ff800dc00a8380050
  | 1, 0 => 0xc00eb419e24dcfe03fd07e47feaff014a19e24dcf1c0028024004a
  | 1, 1 => 0xff814b5ffe297ffe3ffd0000000fcfffdfffffffc0dfada9877dac
  | 1, 2 => 0xc901f81ff83f23ff57ff8a5f037002b9e24dcf1c3af81806c80
  | 1, 3 => 0xc7022e18e1d7c3f23ff40036484c77ebebf01fe83e03fd0187ec8d
  | 1, 4 => 0x38e1419ff1ffeb3c09b97e47fea30ed919f0028031c3af801b8015
  | 1, 5 => 0x37002bf91ffa80c00081876c8c000000071e283cc3b646187080c
  | 1, 6 => 0xf8eff59fffffffffbfff7c06e8030e10180fe017c003ad063875f0
  | 1, 7 => 0xffffffe0e2014ff237657fc7ffa37fd9be0004483f3bff77ffeedf
  | 1, 8 => 0xff8fff5f9dbb3bdfbefe7c76e8cf8eff580620047f23ff57ff7ffc
  | 1, 9 => 0xfceffddfe1ffc3ffffff99fec9dfce149df01fe83e03fd01c78a0f
  | 1, 10 => 0xfffffffffffffffffffffc70a0c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa5e0014b582029227f50003ffffff8001cf5c3c2d7b6462f6b0ea
  | 0, 1 => 0xa129e2bf4b000280278052440e0fa5fe014b5c3c16dd80ad004000
  | 0, 2 => 0xfa5e001cf5c0016958002db8feafff81c1491000016807fad28f0f
  | 0, 3 => 0xa4880000b4fc0296a00052d40f0e7a9e1fc41c03ffff8007d2c000
  | 0, 4 => 0xe20e0014b583829220705247015fa581ff4b53c0296a7ffadbbf1f
  | 0, 5 => 0x5a57e014b5b2039ea07002d0fffa5afffe000c3c2f36072d2d7080
  | 0, 6 => 0xa5ad911cf5c2029227c42ffb0ff5b7600030a3c028020002508000
  | 0, 7 => 0xfff9e016bd3222d7a0005244fe0fedffd56bdfffef7f7c78c28f0f
  | 0, 8 => 0xb5edf1eb6ec07e9227c473d70f3ffffe01fdb0003fffe467d2cf00
  | 0, 9 => 0xfa5fe156bdb003fff8785244f001041e1dfff3fa92849b9ff6ff00
  | 0, 10 => 0x5b760214b58233edff8ad2d60e0000001eb6ec3fe923fff8000fea
  | 0, 11 => 0x5a7fff6bdfe301680755244fefe7affe1f4bfffd6dd83bffffff0
  | 0, 12 => 0xfffe1e14013faa96a7fd0000f0fbdfd9196bdf3f3bef878d2440e0
  | 0, 13 => 0xe7a8001f4bfc56d7b04073d70ff05a0001fffc0012849b852d40ff
  | 0, 14 => 0xefbe1e16bdbe3a96a6460000f0a1851e017bfbe30614002fd2ff00
  | 0, 15 => 0x5b760096bdb23c1680785efc000a489ff74913c0004800a82d00f0
  | 1, 0 => 0xa5ac1009420d8be977805244ce8fff80009424c039ea00002400ea
  | 1, 1 => 0xe7a8001fff03ff9eb8780003015a489fdf4b53fa96ddfffdaf6fee
  | 1, 2 => 0xa5ad919fdbff83fb67f57fff0155b7000094241c39ebfffdaf6c80
  | 1, 3 => 0x42020e1cf5c3d69227f45af6084fffe1ebf4bf003e97f87defec8d
  | 1, 4 => 0x1851e19cf5ffe90809b95244fffb5ed9ff4010003fff8782dbb010
  | 1, 5 => 0x1201ff4913f810c98085af7c9d00001fe30a3c2ad7a6005af408c
  | 1, 6 => 0xfffff19fffbfbbdfbfff7d2ec00b5ec0080b4c3fc001f8073d70ff
  | 1, 7 => 0xffff9f800001ce92264473d4feab5ed9fe0004dced7b7f77ffec8c
  | 1, 8 => 0xffffff56bdb233dfbe7e7ffec8cb5edf1894240479a3ff57fffffc
  | 1, 9 => 0xfffffddffffc03fffff57fffc9db5e8001c41fc02c137800c28000
  | 1, 10 => 0xfffff19fffffc3fffffd7ffc000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 212 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 212 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 212 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 212 then wireAt i else 0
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
  | 4 => 11
  | 5 => 189
  | 6 => 172
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf3f8af8abaeaab9da5e09bfe65e3c3f25a6f97c45637857e44b6dbff2c0da7d324ef586f1734eac50ba8d812
  | 5, 0 => 0x4566e80942c4c1124262012342610c21420cf5c73ebad4683e7d55563dccae773b576e793a55083736dcd79e35a2d59332b65295319f5b86308ecb7030499d7b3029c4c72ff8328d2feb7fd12f9f757d2f2fd85e2cd7b7eb2c6a11232bf6e8582bd85e3c2b3d22dd28b59dc22648c241252de750246b0ba3243386d5230353b721b641101e8492181e2cc11c1d87f4101cfda4c61bb371851a7a744119fcdcbd19a50bc1199b945817ed45a315f2bee6137fdc2e11fb318c11c93aec107310a91016d69b0f49110e0e10540d0b3ef33708eed56305b9a97b04e92ce904d7019504b026e6045edd9f045207090412f78303ec207f01d7a7a500de0b770022353b
  | 5, 1 => 0x9365dd1792cb223c9295f65e928514f29198aa719136cd7f90f5ae678ffa53ce8f6cddfe8d7e08278acedbdd872368d08368e066824b018481503a228107a0557fec20777f7644f67ee12b0b7e9f9c477bde9db27960e902742d5f5c71e0cec370b0f4007026a4b66f84350c6ed965846d4a4fc06cfeecdb6b38a0b66a51b0296a3bd29b6a11d464693590696885d20f683ddc4b675f6d7266b0eb5b66916edf665f90e964f23adc638bcb0a6351d3b360df8e6f6076d0b05f9de47a5e81c4ba5bfd1fac577b06f9573bf773572335fd55952e0a556e535b54ab889954070b675370e922500522014cf6d8ee4a56936648dd25c24706c8ee4617139e45bf42a2
  | 5, 2 => 0xffd7ecf4fed4d303fdcc5a23fc8a108ef92a73c5f2ee13aeedd570abebb33fe2eb74305ceb2d7cd0ea9645d6e83f4450e4bfd567e186cacce14a81d3e0c2ec00dd83073bda7ef668da4f4c87d8dc27e2d6413f02d62f346ed500dd83cfe76057cec1e1d5cc80fe59cb5b9228c9b7f5e3c8209cb2c76e06b0c6d3dccdc355f32dc0734fb0bfe9a7acbc9aaea5bc5f5547b99cb93cb7b17cc0b59144cdb2bccb01b2334d2bae3515a6acf24c17ab57b8ffaafb61ecaad77281a6b3baa5a674ab1fa5c2a7c7a42f1597a38149f7a0bb1a05a093e2b69e105a449e0fcba69cdf2a1f9620fa17954fc74a94c31c5a9464901493762c7e
  | 6, 0 => 0x6b4aab856a6fe81767cd6ed166e558d16199633c60b6234c604338f95ec1686259af5aa05929e4ca578aea2556115ce055d9e04753f20a7f53e31fd3522bbfd450ae33c74ff25d8b4ec423294c7768a7460f770543380f9042c4c1123f84ea353f42ac8c3eeadb903c6da0a33c08d0233b576e793afda5203752c90a37397a4e33ec86d53327536c32acd7442feb7fd12ece6e812de94cec2c66de4129cbcfec2966ff6c28b59dc22896bdfe26cd203e21c360111bd883b61bb76bd81adf15d319c50d8a1720d1bf14de6d0412550207112d08c510c838451016d69b0bf0396e0bde243f0b6ff5ef09bd6021097b2278094bde380628cfec058847cc01264663
  | 6, 1 => 0xb9a21c18b9695ffbb8b5244fb7e37ecfb784616ab6522288b2fcac0fafefa4c1af174ebcae223ad8ab6c1705a848e060a3e855aea0165d289dfb7ec59db35b619d0893a99bc5e5059b806a2198f2bb289774e46f94d83cf5934b6f31915af28d8f977ff88f1154ce8ebfa1028e8afcb88e7b60388d9cd6c78bf6bb2a8b160d918aafbc5e8a37eba78a2530878151f4be7ffebd7f7f841ff87df55b907cf4cfdc7c8fff5c7c3a39737bde9db27b86ccb67b34c34d7954ea73791c2e5678f553a778e662fc7855a13877d47fdb77c0b9cb7620d9db7436c2fc7199248070854d276f74bc726eb024076e9aaffb6d77f5146cee0d7a6ccdcd166bf371d96b6a5fa7
  | 6, 2 => 0xfe6d716efdcc5a23faa79ad1fa629f43fa30de8bf94e68b7f7665bf7f5a92930f3adac55f34f8eabf2e67715f07ad64bec19ac9ceb7fc965eaf55d81e412e5d9e35cd0e7e34654cee1e8a0f2e1ccd6d3e0c2ec00e0afa190df16e2f0dd60eb97db303c9fda47afeed70574bbd37ae575d2ad1fe8d11cced3cfe76057cc33711ecb56f506cb17515ec892ac50c88e6be8c7b615e3c6174aa0c1d923f7c13068fdbfd1519dbd1a7810bc9aaea5ba05fa9a
  | 7, 0 => 0xec19ac9cd37ae575578aea253f42ac8c14de6d04
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210100080202000384040005080800061010018a2020020040400420808000000168908403003148040000000420c5201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x20130121210
  | 5, 0 => 0x1996119aa14a14184898146571654111
  | 5, 1 => 0x1441c14b41ac5411664105111b44b114
  | 5, 2 => 0x41ab24ab41c11188865657116114a6cc
  | 5, 3 => 0x1c1111b11111916114a144846159119a
  | 5, 4 => 0x4a1164691791a91c16516814c41ac111
  | 5, 5 => 0x18411c16511141b47bc4414416914
  | 6, 0 => 0x464444144444c416114a444144cc4411
  | 6, 1 => 0x411814114444461411b1144444444111
  | 6, 2 => 0x1a14484441444457444194a444111114
  | 6, 3 => 0x11419ca16418144c9441444441914144
  | 6, 4 => 0x4181119441ca11148444444168441141
  | 6, 5 => 0x1414911a1416
  | 7, 0 => 0x44444
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 1 => checkCutEntry dom_45 roots_45 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 47 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 47 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 440 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 432 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 440 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split z5_336 (range_split z5_352 z5_368)) (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)))))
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
private theorem z6_320 : ∀ i, 320 ≤ i → i < 335 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 320 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 335 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 29 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 29 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_61
def pairsG : List (Nat × Nat) := [(16, 0), (32, 0), (17, 1), (33, 1), (20, 4), (36, 4), (13, 5), (21, 5), (37, 5), (13, 9), (41, 9), (13, 12), (16, 24), (17, 25), (20, 28), (29, 25), (57, 25), (29, 28), (32, 40), (36, 44), (41, 40), (45, 44), (48, 56), (52, 60), (57, 56), (61, 60)]
def r1sG : List Nat := [16, 32, 17, 33, 20, 36, 13, 21, 37, 13, 41, 13, 16, 17, 20, 29, 57, 29, 32, 36, 41, 45, 48, 52, 57, 61]
def r2sG : List Nat := [0, 0, 1, 1, 4, 4, 5, 5, 5, 9, 9, 12, 24, 25, 28, 25, 25, 28, 40, 44, 40, 44, 56, 60, 56, 60]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [67333225709568]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 18
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfaa50d48f67fc2d0e185b838e0048941c6597ed7c3198f3abc141ba5af7648c1a963bccc909f68128ece00c98e12c73963d88dfa43a8c5053e681cf73a9f8aff270e0350270d52a3
  | 6, 0 => 0xe8865fd0e3c1d732d3b21256a323d1d677f4537630ead9672f8f2932145017b2
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444444444444447333330033333300cc00cc00cc00cc03333333300000000cccc0000cccc0003322332233223322c0c0c0c0c0c0c0c2200220022002200
  | 0, 1 => 0xcccc8800cccc8802233223322332233440044004400440000000330000003388888888888888880330033003300338888880088888803131313131313131
  | 0, 2 => 0xc0ccc0ccc0ccc0cd133113311331133
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x23ca15a90610294838ad4a41942e520ca85a90613a94832860a479420520c2e5290650b54850ad8a43056a5218a14a906541d4862840a4188205
  | 5, 0, 1 => 0x832c56a4314275
  | 6, 0, 0 => 0x20ca15a980419427520ca1581883285676010c50ad4041856a520c450ad804194205
  | 7, 0, 0 => 0x41942b5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x33140cff3fed5cce3903fd052af0fc25733afccaab2fc3338e40
  | 0, 1 => 0xfcffb57ffffff00000000c012accebf30cc71bfccebb12eedbf3
  | 0, 2 => 0xbbbeffccc71bf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff960cffffe00ffff803fc0000f0fc003ffffccaa927c001a600
  | 0, 1 => 0xf0fd80001a7ffff960000001ff0069f300001ff0069803fe59f3
  | 0, 2 => 0xaa927fffe59ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
  | 5 => 34
  | 6 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf71871dff6b9c127f5f3af71f47d156af2f4b397e7fe8f50d0d00c1ccb63cd9baeea35629ad58d1b98b204f194dc7046924f73ad8aec3d6b88af91ae7841ae9170ac85fd653667d861c1332d51a88ae247b36e114441741443e2c35c41a6179f3f0a3541350dc92d2f08095f27a6b25f274801a7250b55ea1fc635d710f606ea0abea6d0047f88ad
  | 6, 0 => 0xe335c3d3e054aec2dda09adccc9e836fc927feb7c7ac3e4dc57e2f84c50133acc2be4c71c2a4578bb9bca21db479dde1938a29818cff9f0a85f41953788d0285782e51cd75f1a6106921a5eb6888f6dc66c80b75653667d8433ec291390efd9136487f0126460bbe1c4a1dc11acbddc71944d73e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21018510200002021000a1000610200001801018010040102c91000a10102102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xb0a8b479b832b4aa0791876325433210
  | 5, 1 => 0xc9
  | 6, 0 => 0xaa6adddaad6da6a6da66aa66aadad
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 1 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(16, 0), (32, 0), (17, 1), (33, 1), (18, 2), (34, 2), (19, 3), (35, 3), (20, 4), (36, 4), (13, 5), (21, 5), (37, 5), (15, 7), (13, 9), (41, 9), (15, 11), (43, 11), (13, 12), (15, 14), (15, 31), (15, 47), (16, 24), (17, 25), (18, 22), (18, 26), (19, 23), (19, 27), (20, 22), (20, 28), (21, 23), (29, 25), (57, 25), (59, 27), (29, 28), (29, 31), (32, 40), (34, 38), (34, 42), (35, 39), (36, 38), (36, 44), (37, 39), (41, 40), (43, 42), (43, 47), (45, 44), (45, 47), (48, 56), (50, 54), (50, 58), (51, 55), (52, 54), (52, 60), (53, 55), (57, 56), (59, 58), (59, 63), (61, 60), (61, 63)]
def r1sG : List Nat := [16, 32, 17, 33, 18, 34, 19, 35, 20, 36, 13, 21, 37, 15, 13, 41, 15, 43, 13, 15, 15, 15, 16, 17, 18, 18, 19, 19, 20, 20, 21, 29, 57, 59, 29, 29, 32, 34, 34, 35, 36, 36, 37, 41, 43, 43, 45, 45, 48, 50, 50, 51, 52, 52, 53, 57, 59, 59, 61, 61]
def r2sG : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 5, 7, 9, 9, 11, 11, 12, 14, 31, 47, 24, 25, 22, 26, 23, 27, 22, 28, 23, 25, 25, 27, 28, 31, 40, 38, 42, 39, 38, 44, 39, 40, 42, 47, 44, 47, 56, 54, 58, 55, 54, 60, 55, 56, 58, 63, 60, 63]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [65125578964992]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 28
  | 6 => 631
  | 7 => 850
  | 8 => 213
  | 9 => 18
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf550105deba9b944e6cb285cdab64b1dd433ac68cb0fef37c906f2c5c3207d65b97f82a3b70c93a999ede194944c7d207fb0764678dd21c0739b99076ae95f3365cb7772616879e35c6ac2734d923ee24a6a53ec33de69fe2a3b2f7b1f783d071e8dbc811aae3ba51aa6f0080717afa5
  | 6, 0 => 0x1f06cef81eebbccc1ec319fe1ea9546b1dc0870f1d55c1411b31a4eb1abd9b001ab7760918cbf69d1808491b17b37e4f1692ccb816419c7d1530692514d339c214b18ab514a8a87e1475c05b140c91481336ea1a13231c2512d2df8212a7134d11d2a9bc11c4fc7811a4aa2f0ff941910fef337c0f8fb1490e65c6260e2378950df23b3f0ddacc940d56e7290d257cde0d15958b0ccb2aef0c7a4a890c594f270bf684810b3fcc8f0b19805c0b0d3fb50a67ba790813f00c07b87c13070e9424070a986b06d61110067c010e05e3b18a05811e350541a1c50496168104862c430452b3e704466a5b02f7e9d602ea57a502804a0b01cf99db0173896d013e264d
  | 6, 1 => 0x38751e09385d310b3725fae8370fd0f136ea664536c0a8b436a042a6367ecf5336233bbe352e08f934e1a59f34cc5688347530b63426fcd534033d3a33645a61333f8fb83305e73532feacda32bad3a232b9581a32a25130323d321b3237825330b0115e2fbccef52f53d64d2ecc0a5a2e8e2c452dd6739b2cc457f32ca62ecf2c25b99b2c0f8a452bd1158a2b189e3d2b111da92b009a0b2aac41af2a9df58829270cae2843cda4276569d126b23c1d25ee8e9b25d86f63257e337024f2de3f24d04b38248ba267244a8fb9242c207d2414509a23c85b8e23970de92379b06622f31cef22b5d96b21936eeb216bc1b52147d16321252c61204b89ba1f35e06b
  | 6, 2 => 0x527b1cb25249aef351ba5bcc50ed27545096fc66508dbb0c504689564f8554394f175e584e8f63474e7ffdb84e7d46d44e560d574dd7c1984ca39cb74c4a52e24c3c9ec44b0087134af415924ab59c944a7b34264a6dddf449ec082d48e06f3e4895b92c485e99774813855647085c2746d83b76468224894666dc8244cced324403d3e443dfec2943d872d843d077d343acd94a42c043f54228d489409d198a3fe4be683fade6ef3f546cf73da314753d889c1f3d6c64cb3cf6bda03c84d1123c6b8ec33bb6eed53afb8a5c3aa309843a6a88be3a154e3e39be8c1739b75b0a398c29683987e2bd39429e0e3901ab1f38eac79238b80ff3389917a7387fd558
  | 6, 3 => 0x6aaf6850692a4a2d69192971688c651e68669cab6852ceb667c4c1d0678e2f3a678457b9677ff143673862ad671a879d66b8013266829e1265fce6c46592e5e56544bea1651bf4d364d8c0a6649a0a43647ae3406467154b6464f101641a741563a275cf62e9b299626a226e62112d5961d971aa61c5384d612f56b35f7ccf035f0507f35ed3ceec5e3a4bac5d641ff35c60946f5bc7d5775ad0c4815aaad3025a87c16f5a1563a6593d65e2592fe16259284cb7585f3021584471c258224c38580e6d855802d84a57ef9af05719f0f356e50b1656ca79d356316733560c5244554427f755181f0654e9f9465479747754171edf53dd1cca539024c8528a924a
  | 6, 4 => 0x8664b17a85d5f32685cefc348519d0d98467c5d582e19f2b82c4741681fb6195812cc49b80f8a33e80b0e67a805fb63f803a2100800754907ff911617f89aef77f1d6c317e553f427e1310a37cc52d0f7cbc13447c8b0a017c1b9b257c017f8d7bb04f527b96cce47aaffefa7a9602077831506377d70a8677d451fa77172181762ae7677467abf573e9b7c5739b9907732b681672acaae0726eff40725db91671f58caf71818d0070d61328703d987a703048626fa19beb6f9f37f76ef216a06e9b21bb6e71ffab6e70a12a6e64841d6e4650636db70c256d04e2dc6cd574696cba8fa66c51df0f6c1611e16bf07b996bd836016bb37e8c6b8cf5246b065d35
  | 6, 5 => 0xa09f39c5a03ca6709fce62009fb74a5f9fb239bd9f74fe659e8befbc9e3c11df9db372119d83820e9d8169159d3670bf9d2400f79cd8ed649c66ff4f9c153fe29bd9f6ca9bcf37409bcb90f49bc4a27e9a3a80f29a1234f799c7b8a699b3eab1997bc39a9967f5a598d30d3698a37ba198749a0a985f261d97e97b9697ae53e59756d4ec962a37b194959d8494468e9793fdc22b93c336f3925819f2922896b1916ea4cf9154020a901a3d7c900f74bb8ef67c6a8eaf8e868e8d4c048e4d4a7f8cdc323b8c1c31cf8b1ce7288a9d32688a6187a98a3151d289c6fe5989b2d8618965090689257d46883cf451883078648773db0387578cb886f41d5186b178fd
  | 6, 6 => 0xb935781ab8f2bddab858277eb7f4fb31b7d7b314b78e26b8b7755529b65bda29b60d2e82b5f097b9b5db742bb535eeefb4f4070eb486112db3da0035b3b0e413b34e50beb33c042bb2999646b221461eb204de4eb14e54f3b14a3584b042a39bafee46caaef2adbbadf68c9aadda30f1adbd9523acc594ffacc0201eac60326aac10dfbbab9fd06faa8a8ebca9daf60ba9b6b65aa9adaf60a94725ada8b4c5c0a7b41704a7a6e2b6a775d9f1a76cacf5a601d059a5d119baa5c8c7f0a5719787a53e9d11a4f6a067a48464e4a3c9bc1aa3ba1b6ba3b56e7fa34a1959a347e641a307631ca2cf7847a21616eea1ebcb02a1d86abfa17381a1a1222a2aa0a03422
  | 6, 7 => 0xcf8c38eecf62d863cee28510ce570447cdfeca38cd5cc1b8ccea6189ccdaebf1ccb4fe69cc893a72cc6a13eacbf558fccba07f83cb6b81b0cb415e89cacc3391cab37176ca2cdc83c9e52378c95eebdac93f0353c92321b5c9024103c8e02527c81b53d8c7b12ccac755a51ec6e141d6c6bcb038c673ce78c65b574dc6412318c5168798c4e6e73cc3b859d9c34dfb24c297d222c21499c5c168d9c5c1380ab5c07fdbc6c0745d33c02a6c06bfdc254abfae667abf6241b9bef4b2efbe9e9437be5e68cbbe200619bdbcce45bdaea52abd47500fbcb001b2bc88a3c8bb7b0519bb75def8bb0b4116bab2daccba6c8749ba56af08ba02777fb9a36dfbb95b96a4
  | 6, 8 => 0xe938cf0fe905eabde8faf0fae8f595f7e8dd54a4e8d3b3eae89ed712e86c7888e76a146ae6a87d07e6713c60e6286f94e536bc61e4e7fa7fe4ce26bce3677d7de2ce275be2b29df5e246bba5e16864a0e1353b43e0f3892dde0c9a9ede07d187ddc857addd4981d8dcdb829bdcba21b4dc85d456dbcb9833db87fd4adb805ecddab64b1dda4c57fcd9e5ba22d9586a9ad91d5f9fd915d536d89a1aebd828e30dd7678115d73a0474d6609e91d6531a11d5dc0b8ad5809cddd55221e7d531a634d49590f0d43d29a2d3fe2649d3f53e0cd26760a6d2668389d21e9e25d1621548d146e8d6d138a15fd11f2e10d0d61af4d0c6a55cd0c04f78cfa09fdacf9d2dda
  | 6, 9 => 0xfffef875ff0c306bfe52dd3afde3e070fd88367cfc53eef2fb6e964bfabaa6e4fa6723cff9e2558ef9c0902ef91cea7af907aeb8f8fb87a4f8cb98d7f8c1c29ff84866aff7e344a7f7866261f6ebf9a3f61fdaa4f5c13299f59f45bff516a515f50fce39f43a5a30f3f8ee1df3eb699df3d0f223f344eb44f2c9f5c0f2b3349ff29944dbf23ac100f153af4df14f477ff136e220f04ea0c5efe538b8efe1aa2def218b36eec77b34eda4f2efed67f5e2ece6aa65ec197b57ebf5f0c2eb8277ebeb5c033beaf41d81eadec183eacbdf84ea943672ea1a0790e9b40448
  | 7, 0 => 0x1692ccb81643c6721616bd77157a8c3014b2799f146ba58e1455a1ff13cf3d2a13b048af139d88bb1319824c12deab2012609164114f7cb510ea2a06107fec23105ac2b10fade5b40f54c4cd0f1f0a080ef8f9200e793df60e3768370e28d8600de2d2410d12e8400cfb2fe10c92584b0c3e489a0be19f920b8014780b33509d0b0f5a520af651d60a9238d00a8d848b0a77b80e0a67ba790a562c3b097050d80932434808447251068ce9a4067c010e066c037606072db805fe513205ae41d0054a43ca052beb4f04714285047078c904430eef03e8762003c2e9420399087502eb1d7e02a1b08a0269a96601fbaafd0177624f009869ce0084bf5e003fa85d
  | 7, 1 => 0x275ac0ec273d1ddc271f568d2712da912711fe6b260f9b8a2607e6dc25d9d3472593f8ba257b59c6255f9abc255e7bcb254d7e492538b57225338ace251798ee25145834245638a92414509a23c6e47123850b102379b066235d3d202357eeae232e0ab922f2886322ba3492226fe4b021cc0ddf21ac407a21aa74902168dba021289ec9208082cd1ff98ded1fbf93d71f6c35431f05ef361eebbccc1ec78c841e91bec61e89ae6f1da6ef341d7d22351c94c9621c8a27df1bd246171bd066f21ba8411e1ba6ddba1b1246761a9df5041a8e1b351a2f7fdd19da478219ac6a8c195f74fd1910b31b186f9b4e17ff735b17f84ab317f4750417b37e4f17b32b07
  | 7, 2 => 0x3846eae238367c6d381f05183812b640380f078037eef6a537c282eb377419b13772ceeb36f0edd136a902a736a68d0d3628eb86362614d336233bbe35a5f93c352e818b3519c11334b17426346dfa8d34675087346057bb342df54733886046337d059c333f8fb83305828b32f4fb6c32a5a4d7328d6882324a736831e2ac6731d45e1c3173bee031293573309b66803091e83a2ff5e1442fd7b8fe2efcd7142e8e2c452e5eb9fd2e3e02242d7db8df2d349eca2c9f13472c88cae12c797ad32c711f4b2c0a27d92b467a572b111da92ad368cb2a9e8bae2987ab922948e55f29218d5228de97aa28cba029288dc1682858b33527c2deae2770c47b276569d1
  | 7, 3 => 0x4c4a52e24b5414084b4046134b3c028c4b3b637d4b1e5cb94ab59c944a9f2e464a42b05d49ec082d49c4228a49ba1ef249a277654956825948dec9e3486497384835d0c24834ebd5480fd7814809d0fc47b3160e473f9f9546c5ba2846101b4f450914074500ebf94478ddcd4450046543bb403e43b6f0c5426b710c4244b305418457c5417f9fc541581e36413f093d411d5a9c40ea49dd409bfd2a407ad7993fc903e23f16ac6f3ea4581f3d4cc5133ca362f93c9955e03c762ccd3c6b8ec33c5b698a3c0abe833bfafa423b8382913b746a9c3b374cc03b11b4533afb8a5c3a4bdef339d1b94939a9d87438cd5f0a38cc36d338b80ff33891169e384ef51b
  | 7, 4 => 0x5cb421b35cac4d355ca796525bfa26f05bf8525d5bd95e945b3bfa275b05aa5e5a819bb45a40727c5a1d209e59b6410c59581acc592fe16258c093ca58bccb2f587d734d586eb75b580c98f257da8c5557c0411457b0490a577d1141571e3fe456d68ed85654b9115639d0dd56140a8455b754a455a36724558781a6552bef7354d111c454cafd8d54958c6d54946af754862d005482b5d1545781c554387ded53d9f36153cddfe653b8936c531decd352ebd29a5269003f52064a19519bc83b5120afd250a8b18c508f5622508ec0d64fee39f64fe2267b4f6d19024f6d13d84f00192f4eec407e4edfad674e5f01624e445dad4e3592704dd7c1984c7d9ce8
  | 7, 5 => 0x6cbfa4516cbf49fb6cbec5766cb4b85d6c9e8e666c9868bb6c03cafa6bb07b3b6b6d04076af29c036af1b7166ad93c176a767dda6a7063146a5b13fd69fc936f69f2be2569cb68cc69b5ba4a69b4f08e69a78be5692a4a2d6907bb4a68d8959f6852ceb66849911768062d8067de180f67cbef9067c63fc8678457b966aa2d50668ac46f66554fbb66113af065c9372365c52b156572ff8b65248e6464e293c263f089ec6325c87a62c72a08613b7c6960a9e837609fdb1e60934fbd6046f3086031304f6004d0815fbd4aa55f8f47365f753afd5efcb9b35ecc9d2e5e35a2ef5dfe22545ddc4ee55d641ff35d43d4375d4004935d291f4d5ceb699a5cbe2ecc
  | 7, 6 => 0x802be8d0801b2285800754907faa13097f7ac5a27f31f1c57ea3ecc27e81bb727e48455f7ded56ec7de221a57d5109f17c98ff657c92f8e07c58a09e7c3c3df27c2f691a7c1b9b257bc2c3f17b8f0c377ae4d9f67a9f779c7a449cc17a079b4279e2a90679cbff7679ba1ef57892f1bb782322e577310202771721817658e35676551abb761be1d775ece115752b59777507513374bace9d74993c92747445fd745709f273f4140c7269615072628c13723209ce720127aa70edbffe70c48c3d70842226701c6af46faf419a6f9f37f76f2235ec6e9b21bb6e6879856e3300586e246a4f6e0e92cd6dfedefb6dfe6d946db722376d69c1856d1a3e826d13802e
  | 7, 7 => 0x92802a92927bf9929279056f9234637991fbd159916ea4cf91513235914756b0913d499790ce9ec890cb5e0e902db54c8faaa9b38f575dd58f4561108f10f8018f0723fd8ecc23578e79bd5e8e1017ee8d9d2afa8d853d788d5105538d1136b18cb8757a8ca8ae688c2c2f648bc024a88b7fdea08ad2e56c8a830b0989e33fb08958c85f88c1a5d188a1b4e587fe6e3687f9477b87dcd4e787c00b848773fd5187449329873d1db08726138786f2278a86c4c3758625b9db86237e7f85c4f77c85aba711854d7fcb8532fae684efb75384b5fb7a840c044983bdf8d6831dab3082e19f2b8136a628811a24fb811017e28103fde880ecb8e380cdf81a80b0e67a
  | 7, 8 => 0xa735d2c4a6c8cf8aa661d261a644c601a6363968a62076eaa55e633ba50844fba4ef256da4ddeed1a45b2434a45900fea40abe9ea3c8de3aa3b53955a360b7d0a31d52f6a2a88d24a277a927a24a7ffda23790e3a19fe14fa14871dfa1078680a0e34842a03e25c59effbf619eac01469e5490b09e4bd7789e4516979e10ae989def8b439d8b63f69d537f459bed7a6c9b6a8c989b60e1e29b4a8fef9a9a62d499f5d2c099b3eab199a9318a99726d0c99275bc398c6191498c44c979806be7397682f1f975b95ca96f2be3496cdf98896b3eb1d96b3be439643d35d9621d33296201ce495d9fcbf95bb017d94d01aec94b692249472e8b293adcbf993311a7b
  | 7, 9 => 0xbd3c0695bd2660d9bc9274abbc87961abc65fccbbbe42704bbe0b49cbb5e4fcabb5d4004bafbcc69ba7d12efba381ee7b9c72d96b90ff0f7b8a6bb40b89b6096b81f9be8b74ac1deb6652797b649158ab4994de8b484a335b46b94adb3b7a59ab38055ccb37a0a35b35f0873b2fcfcd0b22ba406b20e3051b1d748e3b1c214adb1bed1c0b1be268fb1aa589ab150bd10b0e3d3eab0b14e6ab07fdb42b02ecc95b024bf7cafbbbc5eaf6e01daae6bd0eaae0a2cc4add95a00add31855add26d24adbe9f2fad1c199fad179304ad15ac7eacf60f17ac427ba6abc5dd4cab5d22ffab2641d6aabbcdf0aa4d8bccaa37883daa307f6ca9c556daa9b4815ba8ba258b
  | 7, 10 => 0xd1ee363cd1e2db92d1dce080d0db943ed0d61af4d0c6a55cd0a0b7d4cfea09c6cf994068cf81b432ce3aed93ce1d0d64ce1862abcdd0dce3cdaa01bdcd5346cfcd4aa545cccbef78ccc8cf7ecc8562d5cbe4bdaecb5ba59ecb56eebbcac0ab5bca4936c5c98bcebdc97d24d2c92321b5c8eab6f0c8a42cecc88e3907c80ba1cdc76fec33c6776b38c6005330c5d7c782c523c420c4fefd85c4bb8146c46dbcd2c4382d57c41c0979c3dd158dc3cb0629c39a1fe5c37a6326c35b7fa4c34dfb24c311a8d9c22c8747c1fa69dbc1ec0e17c0745d33c0090684bfdf4cbebfcfe06fbf8ea9bbbf619863be9e9437be837770be68cc5abe2569cdbdd6ad2ebdaf7198
  | 7, 11 => 0xe55df536e55822e0e4d64d19e370170ee35e09c2e2ec6fd2e2b29df5e26281e4e25e5f8de2545274e1dd772ae1c9de79e1aa2c11e180b5b7e1353b43dfe7e78fdf891486df845da3df4725fcdeba970ede8196d9de55833cdd26f947dc85d456dbfc2e24dbf4e9d2db9d5b1bdb999280db578565dacb9ce9da62c553d9cd5b5cd96c5648d8d8d6ced8269943d81365ddd7add915d731b508d6f6ec94d6e46d80d6ba4005d6779cccd63f0accd60c267ad5fbd1b4d5d9efa7d5a0abfcd56bf668d554cdaad510b5c5d4ff942fd4fae6a4d41aad31d4041240d388e745d377781dd342e559d32eab51d3242667d31ab0d2d2eed890d2e18abdd2ce3e7bd25eb647
  | 7, 12 => 0xfb29b452fac47a00fab598aafa6723cffa35fa52fa35c897fa1492b1f9c8a867f9882569f8fb87a4f8a98b75f82e31b0f7e4a788f7a3573af7701f2df76a842ef6e3f85bf6b5af2bf68bce75f681c15cf61fdaa4f5a88b62f53d23eff53c64cef4d6e3c3f4b8a3a8f4245d00f4019a9df3a47d86f338fb88f2bfcea7f2b3349ff29e5b54f238997cf217613df1049c6df08f7828f0419841f02258baf01cf0dbefe777aeef8685c8ef84f44def6b998def1e38dbeed4153cee1067baee061d96ed83b8a6ed62eb2ced24887aece6aa65eb6a31a0ea943672ea472523e943c05be8faf0fae8c20684e711facfe6d8293de69e5760e69ac1cbe670a714e5e723c9
  | 7, 13 => 0xffdeda99ffdc0120ffd91b3fffd4a463ffad4f0affa4cd63ff8360a2ff73e0edfef86276feeda94ffed4abe6fe8667a8fe6bd388fe52dd3afe0ff192fdb2d733fda82606fb54e5c9
  | 8, 0 => 0x45bb74dd438f817041cbf2d741a631123f6f3bfc3d9591df3d5afbe43c7cd0093c2235d83bfafa42383b27263768bf0736e6e940353c0c7f353b279234871feb3235086e3229bb8f2ff5e1442efcd7142d0d46bd2cb759942c0a27d9297fb225295a325f28000a052515433d2514583423e547582168dba02083415920635ecf1f93fa891e89ae6f1d9823f71be02e6f18c7225318415b6a17ff735b15131b1814e01fcb146ba58e12b5b6bc111d105310f09dc510e6e94c107fec230e793df60bcdc8410bbdfb110b1fa5300931741d082ec85a076b9df507395491060b942e0588a65a050e3999048e9be003a7202003990875039086ce02e41be102578cf3
  | 8, 1 => 0x8bea27a18bc88e528b46b88b8adde0f58a59bb0288a1b4e586af6d4784d8724e846e6adc8395cc748233feca80ca20f27ed093617e8b31077e0b9a187dce62717d43eb207c7eab267bae35bc7a63fc677949fdb3791712e277fa2e8174fed94174c64741717615057112400670ab0366708422266db722376ccf6a996b70112469fcf45b69167c3867db7a366432ac736264520260a9e837609fdb1e5eb04ac75e5a5d9e5d92aea65a6b63795a40727c5a258a4859a30e0f58b6b6f858297c2e5824375856b75c3e550c693d5459f7e252cb66d25136fe9350b2e07b4f271ce84c68960e4bfb90ec4bf58a674b9ecf7949a72e4849a2776547a6f9a946572a77
  | 8, 2 => 0xe112b2b2dfc645b2dfa49711deb75654dae2a5ffda2ac437d5ce94fdd5c899ebd3d30a50d3a0fd88d2041c16d0b488e9cfe750e5cf42a826cc8fe657c98bcebdc8eab6f0c7c8cef8c752dc9ec39ed563c29b8d0fc19b2b03c1417107bfcfe06fbf4a0935bee9174fbee785d4bc871a01bc80e4ffba59828cba50e102ba44b8efba2f7d93b67b7658b542dd97b53c767bb538d07eb3d702d4b25df19fb02e3511aee6ef2aae2341a8ac898acea7f78d4da694468fa5a19c53a2eb78cca230d002a22726309ffe9ec49f4c9b4d9f0bfbd39d9fa41c9d13152e9bf277de9b474f35933fa71492fcb16c92db3fb991fbd1598f6b980b8f35b2b08e0dc23d8d4481ca
  | 8, 3 => 0xffc2b8defe52dd3afe32ea61fb2ed2c7fa6723cff96bd302f82e31b0f376e221f3723f33f30d6975f2bfcea7f172e479efa7ec47ece6aa65ebf3e50ceb0ad2a5e8c20684e7241e49e69e5760e3cb6756e370170e
  | 9, 0 => 0xfc19eb1bf7629b8ceef68c10e76204e2c2d4d0bab686afd0b2d2a895b0754439a98d55be972b607f8f3271f6812fa48b6d0235a34d8e30d03fe6b3ad3ad2a2ab246efac41beb2cc6
  | 10, 0 => 0xeb4dbe4d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00ff00ff00ff00fccccccccccccccccaaafaaafaaafaaafffffffff55005500ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0d5c0d5c0d5c0d5c0
  | 0, 1 => 0xc0c0c0c0c0c0c0c055aa55aa55aa55aaa50fa50fa50fa50f55ff55ff55ff55fff5f0f5f0f5f0f5f0ddccddccddccddccaa00aa00aa00aa00ffffffff00000000
  | 0, 2 => 0xaaa0aaa0aaa0aaa0aa55aa55aa55aa55f500f500f500f500ffff5500ffff55000f0f0f0f0f0f0f0f00ff00ff00ff00ffcdcdcdcdcdcdcdcda5a5a5a5a5a5a5a5
  | 0, 3 => 0x88cc88cc88cc88cccfcccfcccfcccfcc5555555555555555a0ffa0ffa0ffa0ffcccfcccfcccfcccfaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a03333333333333333
  | 0, 4 => 0xffaaffaaffaaffaae0e0e0e0e0e0e0e00055005500550055cccdcccdcccdcccdfff0fff0fff0fff02233223322332233f000f000f000f000aaffaaffaaffaaff
  | 0, 5 => 0xf5f5f5f5f5f5f5f5c8c8c8c8c8c8c8c8cecccecccecccecc3232323232323232c8ccc8ccc8ccc8cc5500550055005500ccc0ccc0ccc0ccc0ccc8ccc8ccc8ccc8
  | 0, 6 => 0xe0e0e0e0e0e0e0effccffccffccffccdd00dd00dd00dd00ffff0a00ffff0a00cfc0cfc0cfc0cfc00f000f000f000f00fa00fa00fa00fa00e0c0e0c0e0c0e0c0
  | 0, 7 => 0x5f0f5f0f5f0f5f0f00aa00aa00aa00aa0000aaff0000aafff0c0f0c0f0c0f0c0ff55ff55ff55ff55555f555f555f555fcfcfcfcfcfcfcfcfffff0f00ffff0f00
  | 0, 8 => 0x31313131313131313033303330333033c8c0c8c0c8c0c8c0faf0faf0faf0faf0a000a000a000a000cecececececececef1f1f1f1f1f1f1f10e0c0e0c0e0c0e0c
  | 0, 9 => 0xa0f0a0f0a0f0a0ff0a0f0a0f0a0f0a0303030303030303055505550555055505544554455445544cdcccdcccdcccdccf0fff0fff0fff0ff3330333033303330
  | 0, 10 => 0xc0cfc0cfc0cfc0cfd0c0d0c0d0c0d0c0c4c4c4c4c4c4c4c4000f000f000f000faa88aa88aa88aa88a0f0a0f0a0f0a0f0f0e0f0e0f0e0f0e0ccceccceccceccce
  | 0, 11 => 0xc4c0c4c0c4c0c4c0f0d0f0d0f0d0f0d0aaf0aaf0aaf0aaf0fafafafafafafafa0f0c0f0c0f0c0f0cfffafffafffafffaaa0faa0faa0faa0f5577557755775577
  | 0, 12 => 0xaaffaaffddddddddddddddddf555f555f555f555cdcfcdcfcdcfcdcfcacacacacacacaca0a0a0a0a0a0a0a0a0000f0ff0000f0ffe0f0e0f0e0f0e0f0
  | 0, 13 => 0xaaabaaabaaabaaabaafaaafaaafaaafaf0f3f0f3f0f3f0f3f1f0f1f0f1f0f1f0f5fff5fff5fff5ff50f050f050f050f0ff50ff50ff50ff505050505050505050
  | 0, 14 => 0xccffccffccffccffc4ccc4ccc4ccc4ccf0faf0faf0faf0faff0aff0aff0aff0aa0aaa0aaa0aaa0aac0ccc0ccc0ccc0cc55f055f055f055f0cfcecfcecfcecfce
  | 0, 15 => 0xdcccdcccdcccdccc333233323332333232303230323032305554555455545554aabbaabbaabbaabb00f000f000f000f0ffffffffffff55000505050505050505
  | 1, 0 => 0x550555055505550500fa00fa00fa00fa5557555755575557aaa8aaa8aaa8aaa855cc55cc55cc55cc80c080c080c080c0c5c5c5c5c5c5c5c5ffffffff11001100
  | 1, 1 => 0xf1f3f1f3f1f3f1f3aa33aa33aa33aa330a000a000a000a00ccc4ccc4ccc4ccc4fafffafffafffafff0f2f0f2f0f2f0f255f555f555f555f5f050f050f050f050
  | 1, 2 => 0xffff1100ffff110050005000500050000f0e0f0e0f0e0f0effff5000ffff5000aaccaaccaaccaaccffffffff05000500ffa0ffa0ffa0ffa0ffff0500ffff0500
  | 1, 3 => 0xee00ee00ee00eeffffffff500050000f0a0f0a0f0a0f0af0f5f0f5f0f5f0f5005f005f005f005fee00ee00ee00ee00050f050f050f050fc0c8c0c8c0c8c0c8
  | 1, 4 => 0xeecceecceecceecc1111111111111111fff5fff5fff5fff5ffeeffeeffeeffeefcfcfcfcfcfcfcfceeeeeeeeeeeeeeeefefcfefcfefcfefcf0f1f0f1f0f1f0f1
  | 1, 5 => 0x10101010101010100a000a000a000a0eeeceeeceeeceeeceeffeeffeeffeefffaaafaaafaaafaaafefefefefefefefeeee0eee0eee0eee00033003300330033
  | 1, 6 => 0xfdfdfdfdfdfdfdfdfeccfeccfeccfecccceecceecceeccee000a000a000a000a00030003000300030555055505550555fffcfffcfffcfffcfffefffefffefffe
  | 1, 7 => 0x11ff11ff11ff11fffaf8faf8faf8faf8fcfffcfffcfffcffffddffddffddffddafaaafaaafaaafaa0011001100110011ccddccddccddccddfef0fef0fef0fef0
  | 1, 8 => 0x500050005000500110011001100110088aa88aa88aa88aa05ff05ff05ff05ff000500050005000500220022002200221133113311331133ddffddffddffddff
  | 1, 9 => 0xfac8fac8fac8fac8ff05ff05ff05ff05ff11ff11ff11ff11fe00fe00fe00fe00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x803011618508030706175080301061650803150f0c5080307060950814020b0a50803060e1350803010009508030610125080302111050803010f0e5080302060d5080301000c508030b0a0950803070605504030201005
  | 5, 0, 1 => 0x803061613508030b0a0c50803010e185080301060e50403020b0a5080307061d508030f091c50803010f1650803071b1a5080302001950803150f09508140201005
  | 6, 0, 0 => 0x8030129171260803020120226080301201812608030201281d6080302011b1d60803272606096080306091325608030201241a608030207061a608032315061d6080302011f1d608030120221260803210f09126080302201f13608030201110960803021e09136
  | 6, 0, 1 => 0x80301060c0e6080302331a32608032321060c60803022f291a604140201062a6080331010620608030230061d6080301061a0e60803022f2e1a60403020b062a60803022d1a13608031d18131260803020120186080302011d2c60803012b1a12608032321062a6
  | 6, 0, 2 => 0x8030201293a6081402010f1a608032701390960838061a1312608030120091f608030620091360803020b0f1a608032f0f1d126080302010a09604140201061a6080302061d376081402010f2a60403020b061a608033601351a608340201060960803020b0f2a6
  | 6, 0, 3 => 0x80344064312608033b01062a60803232106206080302012b206080301421a126040302010f1d608030241060960803012b2012608030206094060803061a3f126080302063f2a608030106203e60803022f0f1d6080201061d3d60803273c0609608033b010a2a6
  | 6, 0, 4 => 0x80302012a4d6081401060c2a60803020b064c6080302064b136080301091812608030120183e6080302014a1a60803490f1a126080302011d48608030b060c2a6080302011a4760803021a46136080344061912608030201451d6080302010f056080302392a136
  | 6, 0, 5 => 0x8380201061d60803025106096080306203f126080302010c4d6080301061712608033b012a18608030201501a6080302061a4f6040302010a2a608030201294c6080302490f1a60803061a4f126080302062a4f60803024e0f096080302390c136080326061d126
  | 6, 0, 6 => 0x4030201062a60814020b061d60803392013126080301551d1260803020f192a6080307061a54608033c06531260803010f2a12608030206522a608030206203f6040301062a1260803270f0913608032701060c6040302010a1a6080306522a12608030f1a32126
  | 6, 0, 7 => 0x80302150f1a6080327012e0960803011718126080301065812608030239201360803020f430c608033b01062060803490f20126080302010f2a600080307061a508033c061d126080301063a12608030201571a6080301391d126040301061a12608030201561d6
  | 6, 0, 8 => 0x80302010f0c60803022d091360803020106586080327010c186080302490f20608035a31061960803020106596080306204f126080327012909604030201060c6080302421d1360803020f190c60803211b1a54608030201063a6080301204d1260803010f0c126
  | 6, 0, 9 => 0x40302011a186080360061a1260803020b5f1d608030201065d60803025e061d60803020106166081402062a1360803010a0c2a6080301065d1260803025c11196040302012a18608030206204f608031a52181260803061a5b12608030106090e608030201204d6
  | 6, 0, 10 => 0x80302631a6260803011e1a1260403020106206080301060c2a6080321061d5460803020f201960803010f2012608030206194c60838020609136080301064c126080327210f0960403010620126081402061a13608030f2019126080201061a616080302013a186
  | 6, 0, 11 => 0x803020605136080302014209608030b06092a6081402010a1d608033909131260803205218126080302650f1a6040302061d1360803020b0a1d6080306051312608030201641a608030f1d131260008030206105080302010f20608030f1a6212608030201064c6
  | 6, 0, 12 => 0x803012e1d126080302490f09608031501060c6081401061d12608036006201260803010c2a186080301094d126030201061d67608030b061d126080302011b05608030226661a608030220521860803490f09126080301060c25608140106092a6080302111a136
  | 6, 0, 13 => 0x803026d061d608030201066f60803020a2a136080301066e1260803026d065360803234e0609608030260062060803026c061a60803026b066a60803023c064b6080301291d1260803020b061d608032321063a6080302014c18608036901062a60803020b06686
  | 6, 0, 14 => 0x803020b1d186080302701a1360803023c661a608032744064360803011f2a1260803062a1312608030201664b608030f091912608030f1a1c1260803020a1a13608030106200c6080306095212608030f094312608030620523e60803020f09326083402061a136
  | 6, 0, 15 => 0x803060c131260803011a1f12608030172201260403020106096080302011f2a6080302062a1360803210f1d1260803020f1a1c60803010f091260803274e0f0960803010f203e6081402011d18608030201111d60803021e1d13608030206095260803020106716
  | 6, 1, 0 => 0x80302060c13608033c771a12608033b010f2a608032315061a60803011a2c1260803275106096080302017220608030201760c608032321064c60803750f1a126080301281a1260803740106096080302015f1d60803011b1a12604033b01062a608030f1a73126
  | 6, 1, 1 => 0x8034906207a60803022a1813679040201061d600080301061650803010a1d126080330061a1260803026b0f0c60803023c771a608030206095b608030206107860803026b0f1a6080302750f1a608035a21061760803010a092a6080302011b1a60803020f1a736
  | 6, 1, 2 => 0x803020164096080302011a7d6080327010f0c608032f0f1a12608030201067c608035a4e0609608030620131260803022f0f2a6080201062a3d60838021e1a1360803020c181360803010f1712608030230060c60803061a37126080302067b136080302010a1d6
  | 6, 1, 3 => 0x8030201811a680030201061a6080301092a186080302017f2a608032701061660803010609256040302010f2a608030201001d60803020f0962608030f1a521260803022f0f1a6080201061a3d6080302011a7e60803020620136080302061a106080302011e096
  | 6, 1, 4 => 0x8030201450c608030220181360803024e0f1d60803020172096080302010683608031a528212608032307061a6080302011d226080302012d1a60803011a48126080302010f3a60803201813126040302010f1a6080301451a12608031501060960803017209126
  | 6, 1, 5 => 0x40301060c2a6080327390913608030226060c6080302010685608030f205212608034906097a6083801061a1260803022f064c6080301062009608030251061d60834020609136080323211b1a608030109182560803025106536080301068412608030226062a6
  | 6, 1, 6 => 0x803020176096080302010f4c60803011a4612608032701094d60803010f0c2a60803210605546080301091f1260803060913126080301201f3e608030620133e608030201562a608030106871260814020b062a6080302010a4b60803020f205260803010620866
  | 6, 1, 7 => 0x803020128096080302011b0960803010689126080302011a466080302880f1d60803421a13126080301064b1260803023c062a608030201091f6080301200918608030201392a608032052821260814020b061a6080301551a12608030135060c608030201552a6
  | 6, 1, 8 => 0x80301061a1660803021e1a5b60803023c060c608030201390c6080302010689608035c065212608033006091260803021a471360803022f291d608030201092c608032606201260803028a061a60803022f2e1d60803026b0f096080302205282608033b062a136
  | 6, 1, 9 => 0x80302018c1d60803028b06526081402010f1d608030201060e608030106162560803270f091960803020b5f2a60803020b0f1d608038b065212604140201061d60803066e521260803270f0943608030226062060403020b061d6080309181312608033601351d6
  | 6, 1, 10 => 0x80302011b17608031a521f126080302063f1d6080302421a37608033c06201260803022f0f0960803013920126080327060c136080349291a12608030201097d60803020b5f1a6083802061d1360803023c067b6080306171312608030201290560803020609376
  | 6, 1, 11 => 0x803020b0a1a608030201068e60803020f1a8d608030145091260803020f2a13608030201421d6080302011d476081402010a2a608030106091c60803023c062060803391d131260803020139206040302062a1360803020b0a2a608030249291a60803020128176
  | 6, 1, 12 => 0x8039101060c60803020f0c13608900201061a60803020109486080302490f1d60803020658136081401062a126030201062a6760803011d4d126081402010a1a608030b062a126080302063a1360803028f061a6080302012d096040302061a1360803490f1d126
  | 6, 1, 13 => 0x8030106931260803020b060c6040302010a1d60803020b061a608030201292a608032f0668126080302012e2a6081401061a126080302061d4f608140201062a6030201061a67692030201061a6080326060912608030b061a12608030211197860803020b062a6
  | 6, 1, 14 => 0x803020b2a18608030220521f6040301061d12608030f191d1260803010f092a60803026d061a6080302010693608030201290c60802061a13616080302012e0c6080306521d126083802010609608140201060c60803020f1d32604030106092a6080320521f126
  | 6, 1, 15 => 0x803020f201360803020b1a1860803013909126080302150f1d6080302064c1360803020605196080301111a126080301060512608031e1a13126081402012a1860803060c2a13608940201062a608030f2013126080301350609608030206521d60803020b06196
  | 6, 2, 0 => 0x8030206535b6081401062012608030242091360803026d067b608030b06201260803010f092560803020b069660803020155096080302015f2a6081402011a186080302210f2a608030201111a608030201060560803020117486080302061a95608033c0609126
  | 6, 2, 1 => 0x80301060e50803020129206040302011d18679040201062a6080302012e206080301981a1260803010a2a1260814020106206080302210f0c6080302061d5b608030129201260803020b062060803010616096080306197812608970201061a60803012e20126
  | 6, 2, 2 => 0x80302010a0c6080301062a12608032701280960803019a062a6080302010a1a60803010f20096080302061999679040201061a608340201061a60803010a1a1260803020105186081402061d136080302010a2a608030206439960838020f1a3260803062009526
  | 6, 2, 3 => 0x8030f09131260803029c0f1a6080301060c1260803020f098d60803273006096080302210f20608030106099b6080302111d13608030201002a6080341061a1260803020f1d626080302650f1d608032106095460803210f20126080302011e1d608030201701a6
  | 6, 2, 4 => 0x8030201721d6080302012a2260803012a18126080374060913608031b1a1312608030201060c608030201001a6080301721d12608032701060e608032709181360803028f0609608031a1f1312608030226661d608030241061a6080302061a4060803020f1a9d6
  | 6, 2, 5 => 0x8033101062a60803010c18126080302010a20608030129091260803020b06096080302011a2269e030201062a60803012e09126080302012a1860803023c065860803025c061060803021b1a13608034e0f1a12608032321060560803010a201260803011a22126
  | 6, 2, 6 => 0x803023c661d60803010620126083802011e1a60803026d060960803019a06206080349061d7a6080302010c1860803020a1d13608143b01062a60803210617546080302a0061a6080351061a12608033b0b062a608030201067b6081402010609608030106209f6
  | 6, 2, 7 => 0x80301062a3e60803011f1d12608030201062060803201f1312608032701450960803065313126080306092a136
  | 7, 0, 0 => 0x803230206171370803023c061a09708030201391a0970803020106093e7080327011a18127080336020653137080302a101061a70803022f01061d70803021e1a133270803020f1a191270803020106051a70803360201062070803275c0106097080302061a521270803010609123e7000803020653136
  | 7, 0, 1 => 0x80302061a197870008030201291760803273101061a7080301061a781270803740201061a700080302012018608033b02061d137080327a3010609708032321061a54708030201a2661d708033602061d13700080301201812600080302210f096080327024e0f1a7080302010a061d70803026d01061a7
  | 7, 0, 2 => 0x8030201067ba870803022f011d1870803025c010f097080327020106207000803021d1813608030201061a78708032701a706097080302010a1a2a708030201661aa670803a50201061d708035c061a131270803024406091370803270251061a70803a40226061a7080323022106097080327010620127
  | 7, 0, 3 => 0x803022f0f1d6080301ac061a1270803025c011a2c708032701061a3e7080302ab01061d70803024901061a7080301061a2a12708030201061d4c708032702061d13708030206205212708030201061a997080302014e06097080302aa01061d708030201a9061a7080327061a0913708034901061a127
  | 7, 0, 4 => 0x80336010609127080323022f061d708035a024e061a7080301061a0c127080302011a1878708030201ac061a708030201060c2a7080301061a32127080302010609547080302010f2012708030231010f1a700080301060912600083802061a13608032301291a1270008030106203e608030201ad06177
  | 7, 0, 5 => 0x8035c01061d12708030249011a187000803391a131260803020106192a70803010f1a123e708039101061a0970008033b01062a60803020f1a0913708032302210617708030201061a0c7080302a7061a137080301061a12257080349011a181270803232721061a70803270106091370803a4023c061a7
  | 7, 0, 6 => 0x803025c01061d7080302011a2a1870008030109181260803020106430c7080349010620127000803490f1a12608033b020106097080302010f1a3e70803022f01551a700080302440643608032701a2060970803025c01065370803910201061d70008030201421a60803025c06191d708030201061a257
  | 7, 0, 7 => 0x8030106202a127080302a730061a70803024101061a7080302061a138d708030201062a967080302061d137870803020106190c7080302442106097000803011a4d1260803021501061a70803230201060570803025c061912708032302010f1d708030201721a1270008030244061960803270106091d7
  | 7, 0, 8 => 0x8030201061754708030106201a1270803020106202a7000803010617126080302440145097080302011a0c18708030201291a097080301ac06201270803a301061d1270008030226061d608032701060912708032349061a127080302012e1a09708030201067b1a708030249010620700080302490f1a6
  | 7, 0, 9 => 0x8030201a7061d7000803061a521260803025c011d1870803061a1d13127000803020f1a3260803020106201a7080302061d2a1370008030201061760008032701060c6080349061a127a70803a2061a13127080302011a1825708030201ac06207080301061a12ae708030201066e1270803230249061a7
  | 7, 0, 10 => 0x80302061d1332708032701210609708032702391a1370803020106202570803273b01061a7080302a101060970803b10201060970803010620191270008030f1a191260004030201062a60803b00201061a7080302010f091d708033602010617708030201061aaf708030249061a7a7080302061a53137
  | 7, 0, 11 => 0x80302010f1a54708030166061a127080301201a181270008030201391d6080302210f1a0970004030201061a60803025c31061970803020106201970803020166062a70803029a061a137080302010f091270008030201551d6000803023c06536080302010609a8700080302010f2a608032302061a327
  | 7, 0, 12 => 0x80323210609608030201201a18708032301061a127080301061d1312708035a02012e1a70803230201062a700080302011718600080302010658608032702011a4d7080336023c06537080301061a62127000803023c061d60803270201091870008030201063a6080323061a19127080302011a1f127
  | 7, 0, 13 => 0x803025c06091370803230201060c700080302061a5b608030106091d2a7080349010609127080302a2061a3770803021a1d1813708030201061ab270803270201061770803020106097870803360201065870803026501061a708035a0201291a708030201291a177080336023c061d700080302010f0c6
  | 7, 0, 14 => 0x803022f0f1a1d7080327020f1a197080323011a18127080301061aa6127080327010f1a1270803b10201061770803360201661d70803020106531d708030249010609708033602061a5b70008030620521260803021a1813127080301061d68127080302010609997080301a2061d12708033b02010f1a7
  | 7, 0, 15 => 0x8030201064c608030201201f12708030206201312708030241061aa6708030106090c127080302019a061d700080301060c2a608030231061a137083802061a13327000803010f2012608030201065312708030201061ab37080301061a0912708030106201a3e70803020106092a7000803020620526
  | 7, 1, 0 => 0x80301060919127080301061a1c127000803020f1a62608033b01061a2a7080301b5061a127080301061a1286708030201061ab4700080323210617608032301062012700080302011e1a60803010609431270803233101061a7080302a7060913708030201060932700080302010f206080323020129097
  | 7, 1, 1 => 0x803010620127a708030121061d12708030244061a43708030201061a1c7080327014e060970008030239091360803022f061a7870803a226061a12708030201b5061a708030201061a86708030266061d1370803022f010f1d7080323020106207000803020f1d1360803020106092570803061a13123e7
  | 7, 1, 2 => 0x80302011d18127080302061a139d7080301061a73127080302a7300609708030201060c6a70803020609138d708032302061d137080302b601061a708030244061a19708034401061a1270008035c061912600080301721a1260803011a091812708032302061a627080302061a133e7080302061d13627
  | 7, 1, 3 => 0x80301061a1712708030201770620708030106200912700080302012e1d608030201061a7370803024401060c708030201090c1870008140201061d608030226061a1d70803024401061a70008030201094d608033b01061a25708037501061a127000803020b061d60803017706201270803020106207a7
  | 7, 1, 4 => 0x8032701061a0c7080349010f1a1270803020111061a70803230201291770803026b01060c70803a4019a061a70803023101061d708030226061a127080302010f1a7870803026b01061a700080301066e1260803027501061a708035a02061a1970008030201291d60803029a26061a708035a01061a127
  | 7, 1, 5 => 0x803061a131254708030244011a18708035c012e1a127080301061d123e7000803020f09436080302b701061a708030206091d13704030201061a2a708030249010f1a700080349061a7a6080302a2060913708033627010609708035a0201061a708030201061a1770803020106200970803a401061a127
  | 7, 1, 6 => 0x803020135061a708032f01061a12708030201391a1d708030201061d3e7000803270109186000803011a1f1260803022f01062a708030206091312700080302062a13608030201551a1d7000803020f0919608030201b9061a70803023c061a537080302010f1a2a7000803010f09126080302b801061a7
  | 7, 1, 7 => 0x80302016606097080336061a1312708035a02011a187080302011a1718708030201061a58708032301060912708030201061aba700080302210f1d6080302010a062a70803025c2f061d7080327025c06197080323020609437080302061a135470803023c061a1d708030201061a3a708030201061d4b7
  | 7, 1, 8 => 0x80323020106097080302010a061a70803bc0201061d700080302011b1a608035a3101061a700080302060c1360803020106bb1a70803020106096270803023c061a127080302010f1a0c7080301061a5212708032321061a0970803022f01061a708030201391a127080323020609197080302011b1a547
  | 7, 1, 9 => 0x803020106097a7080306201a52127080302bd01061a70008031a1813126080302be01065370803025c01111a70803025c010f1d708033b02061a1370803a40251061a708030201421a6270803010609127a708030201a2661a700080302011a2c60803bd01061a127080302010f1a2570803230221061d7
  | 7, 1, 10 => 0x80301201f12600080306201312600080302061a3760803010f201a1270803ab01061a12700080301065312608030201770609708030206201a527080327061a131270803022f011a1870008030106092a60803aa01061a127080302014e061d70803a50201061a700080302010a1d6080301770609127
  | 7, 1, 11 => 0x803230206171970008030201201f6000803020620136080323010617127080302010f201a708034901721a12708030201061d54700080302010f17608033601065312708030201061a4c708030201061abf70803025c0619787080323020109187080302010609a67080301061a0c2a708032702010f097
  | 7, 1, 12 => 0x8030201c0061a70803022f061d13708030244060943708030201062052708033b01061d1270803020f1a1d13708030221061a5470803024901721a7000803010609256080302011e1a32708035a2321061a708032321061a17708030106205212708033601061d1270803270201281a7000803022f0f1a6
  | 7, 1, 13 => 0x803011d18126080302a2260609708033b0201061d708039101061a12708140201061d2a708035c061a191270803020f1a1312708030244060919708030201c0060c7080302061a13a8708030201061a9b70803440106091270803020106096a7080302391a091370803020b061d2a7080323022f061a7
  | 7, 1, 14 => 0x80301066e1a12708030201291a1d70803026b010609708032701061d127080302012e1a1d70803022f061d6870803230201063a700080302011a4860803020188061d708140201061a1d708037402061a137080302011a094d7080323010f1a1270803020b061a1d70803025c01062a7080327021a18137
  | 7, 1, 15 => 0x8030201291a127080302a301062a7000803020106846080349061a131270803270201061d7000803010620096080302012e1a12708035a0201060970803020106170970803270106090c70803025c01060c7080302061a1378708032302011718708032702010653708038b01061a12700080326061a126
  | 7, 2, 0 => 0x803020f1a0943708035c011a181270803024401091870803b102010653708032701060919708030201061ac270008380201061a608033602010684708030249061a13708030201061ac170803020b01061d70803a402010609708033b02011d1870803270106094370803270106092570803028b01061a7
  | 7, 2, 1 => 0x8030244010617708030201a7060c7080302210f1a1d7080302010f1d12708030201061da870803061a1332127080327011a091870803025c012e097080302061a2a1370008030609131260803020f1a091970803b10201061d70803010f1a09127080302010653a87080302a301060c7080301a7061a127
  | 7, 2, 2 => 0x80302061a132570803363c061a1270008030201064b608038b0106201270803025c01062070008032321061d6080336020609137080302210f1a1270803230201064c7080302061a0c1370008033c061a126080302010f090c70803022f010609708035c01062012700080301391a12608032702011d187
  | 7, 2, 3 => 0x8030230060960803025c061d13708034901061d1270803a30106201270803028b01062070803360201064b708030201061a8d70803233601060970803025c061a62708030201062a13708030201061d78708035a020106177080302010a1d2a70803270226061a708030231012e1a700080302421a136
  | 7, 2, 4 => 0x80306201a13127080302aa010609700080327010f09608030201062a68708030106090c2a7080301061a5312708030201a2062a7080301061a092a708030201060c1370803b10201068470803024901061d7080301061d2a127080302a3010620708030244010f1a7000803020918136080302010a1a1d7
  | 7, 2, 5 => 0x8030201061a9f708030201201a1f708030206201a1370803019a061a1270803360201661a7000803020617136080301060c1d12708035a02010f1a7080302010f1a17708030241a2061a7080302ab01060970803270206091370803020106173a7080301061a68127080301061a129f7080301201a1f127
  | 7, 2, 6 => 0x8030201060c12708030201061d25708030106191d12708030201c00609700080321061a546080301061a0925708030201060c1d7080327023c061a708030201061ac3708030201061d327080301061d122570803270201391a708032327010609708030201a2060c708030201062a1270803230201291d7
  | 7, 2, 7 => 0x803022f010f1a70803023c061aa870803020106201370803910201060970803025c060919708035c0106091270008030201450960803061a13621270803021501061d70803011a1d1812708033601771a127080302011d2a18700080302391d1360803022f01551d70803010620131270008030f1a13126
  | 7, 2, 8 => 0x8030106201a097000803012e1a1260803690201061d708030106201d1270008140201062a608032302010f097080301061ac51270803025c0106097080301a2062012700080302011d4d6000803020b062a608030201061ac470803360201771a70803020121062a708030266061a137080323061a13127
  | 7, 2, 9 => 0x80377061a13127080302010609c17000803022f066860803020106201d70008140201061a608033101061a12708030201291a5470803020121060c708032302011b1a708030201061a8470803a301060912708030201061ac5700080302260609608030201a20620700080301291a126000803020b061a6
  | 7, 2, 10 => 0x803020f191d6080336026d061a7000803010f1d1260803274401060970803025c010918708030277061a1370803061a091312708030201061ac770803273b01061d708030201062012708030201061ac67000803026d061a60803023101061a7080301a7060912708380201061a327080302a2061d137
  | 7, 2, 11 => 0x80301210620127000803210f1a12608032301061d12708030206090c1370008030201111a6000803020106056000803021e1a13608030206091332708039102010617708035a025c06197080302010605547080302061d1312708030166061d1270004030201061d6080302061aa6137080327020f1a137
  | 7, 2, 12 => 0x8030249061a5470803025c2f061a708030231011a18708030201771aa8708030201061a4b708030201ad061a7000803023c0609608030201061d62708032321061a1d70803026501061d708032302010653708032302010f17708035a2701060970803025c01061770008030201390960803230206191d7
  | 7, 2, 13 => 0x80302061978608030230061a09708033b02010f1d70803270201291a7080301061d127a7080336023c0609708032321061a12708032702012e1a708030201061a9d70803a42701060970803010609131270803029c01061a70803020106098d708030201210620708030201201812708030201060c3e7
  | 7, 2, 14 => 0x803020177061d708030106091d127000803270609136080327010f1a097080302c801061a70803014e061a127080301a2060912700080302010a2a60803011a18123e708030244061a13708030177061d12708030201061d7a70803021a091813708035c010f1a12708030244010f0970803bc0201061a7
  | 7, 2, 15 => 0x8035a0201281a7080302061a19547080301061a125470803020106091d70803026d061aa870803010620123e700080301062a12608030201060968708035a02061a137080302061a1713708032302011d187080302be01061a708032302011a48708032702010f1d700080302010a1a6080302011a183e7
  | 7, 3, 0 => 0x8030201451a097000803910106096000803020f091360008030201060c6080302391a1d1370008030241061a60803360201062a7080302012e1a78700080301060c12608030201061a5470803230201068470803020106203e70008030201062a608032702210f1a708033b01061d2a70803a402061a137
  | 7, 3, 1 => 0x80302490f1a12708032302060913708140201061a2a7080302011a1d4d70803360201060c70803020b061a2a70803024401061d708030206bb1a13708030206091362708030121060912708030201091d1870803022f061a137080302391a1312708033b01061a12708033b0201062a7080302a226061d7
  | 7, 3, 2 => 0x80327019a061a700080302012e09608035a0201061d70803020106171d70008030201067b6080302421a1362708030226061a0970803024421061a7080302011a18547080302011a4d12708030201a20617708030201111a78708030226061aa6708030201091812708033b0201061a700080302012a186
  | 7, 3, 3 => 0x803020b01062a704030201061d2a70803ca0201061a70008030106201260803024401451a70803020106171270803a40201061d70803360201067b708030231010609700080302010c1860803c90201061a708032701061a1270008030201290960803022f061a6870803a40201065370803270201062a7
  | 7, 3, 4 => 0x803020b01061a70803020135061d708032f01061d1270803b101061a127080302cb01061a704030201061a1d7000803061d131260803020f1a191d708033b02011a187080302011b061a70803010f1a1d1270008030201062060803360106201270803270201060c7080302010f1d2a7080302b701061d7
  | 7, 3, 5 => 0x803025c012e1d7080302010653587
  | 8, 0, 0 => 0x8030201061a09138000008032321061a60803230201061a1280803360201061aa880008032702011a1870803230201061a1d80803b1360201061a800080302010f1a1270008030201061aa870803230201a2061a808035a025c01061a80803020166061a1d8000803022f01061d7000803b10201061a70000080302061d13600080302010f1a1d7
  | 8, 0, 1 => 0x803360201060970008030201061a0c70008030201061a327000803230201291a708030201061a091280008030201061a2a70000080301060912608030201061a091d80803020177061a128000803024901061a708030201a2061a09808030201a2061aa6808030201061a127a8000803025c061a1370008034901061a1270008030201061a787
  | 8, 0, 2 => 0x803270201061a25800080302a2061a137000803020106201a70000080302010617600080302a301061d7000803270201060970008030106201a1270000080302011a4d60803a40201a2061a8000008030201091860803020121061a098000803025c01061d70000080302391a1360008030201061a25700080301061a19127080302aa5c01061a8
  | 8, 0, 3 => 0x8030177061a127080323360201061a800080301061a127a7080302aa01a2061a80008030201061d1370008030201061a6270803230201061a5480008032302061a197000803020166061a70008032301061a12700080302061a1312700000803020f1a19600000803010f1a1260803022f01061a1d80803270201061a19800080302061a1d137
  | 8, 0, 4 => 0x80302a226061a70803025c01061a1d8000803020106091970803025c01a2061a8000803020106094370803360201061a098080323270201061a8000803020106090c70008030201061d1270008032302011a1870008030201061aa670008032702010f1a7000803020177061a700080301061a091270008030201061d6870008030201a2061d7
  | 8, 0, 5 => 0x803025c012e1a700000803061a131260803a4360201061a8000803a40201061a7080302a301061a1280008035a0201061a70008030201061a177080302a301061a1d80803270201061a098000008032701060960803025c01061a128000803024401061a700000803025c0619600080302011a09187000803020121061d70803b1230201061a8
  | 8, 0, 6 => 0x80301061d12600080302aa01061a708030201a2061a12808030201a29a061a808030201061a1d68800000803021a1813608030201a2061a1d80803a4270201061a808030201061a1312808035a270201061a808030201061a1d1380008033602061a13700080323020106097000803022f01061a70803025c3101061a80000080302010f096
  | 8, 0, 7 => 0x803910201061a7000803025c061a1970008035c01061a127000803024401060970803020121061a1d80008033b0201061d708030201061a09198000803360201061d708030201061a09438000803230201061770008033602010653708030201061a090c800080302ab01061a70000080302010653608030201061a1d1280008032702061a137
  | 8, 0, 8 => 0x803230201061a098080327025c01061a800080302061a1332708030201061a123e80000080302060913600080302010f1a0970008030201a7061a7000803025c011a187000803a301061a127000008030226061a6080336025c01061a8000803270201061d70008032302010f1a70008032701061a0970803020121061a1280000080302011d186
  | 8, 0, 9 => 0x803360201061a1280803360201061a1d808035a230201061a800080302019a061a70803230201061a1780803360201061a5380803025c01061a7880008030201061a53700080301061a1d1270008030201061d2a700080301a2061a12708032702a301061a800080336023c061a700080301061a1312700000803023c061a6000008030201391a6
  | 8, 0, 10 => 0x803023101061a700080302a301060970803270201061a1280803270201061a1d800080302011a181270008032302061a1370803270201a2061a8000803025c010609700080302061a136270008030121061a12700080302011a1d18700000803020f1a1360803024401061a0980803270201061a138000803020106191d708033b0201061a1d8
  | 8, 0, 11 => 0x8030201a20609708030201061a1d2a80803024901061a128000803025c010f1a7000803230221061a7000803020106091370000080302210f1a6000803230201061d70008030201061a3e7080327020121061a8000803020166061d70000080302010f1d600080301061a123e700080302061a091370008030201a70609700080302010620127
  | 8, 0, 12 => 0x80302a301061a0980008032701061a12700000803011a181260008030201210609708032702014e061a80008033b0201061a70803025c01061a09808030201061a19128000008030201060c608030201061a191d80008033601061a1270008030201061a54700080302010609127000008030201062a6080323025c01061a8000803020106091d7
  | 8, 0, 13 => 0x80336270201061a80000080302010620608030201a7061a0980803020106201a12800000803010620126
  | 9, 0, 0 => 0x803360201061a700080301061a1260803020121061a708030201061a12708030201061a1d708030201a2061a708030201061a137080302a301061a70803025c01061a70008030201061d600080302061a13608030201061a0970803230201061a700080302010f1a608030201061a197000803020106096
  | 9, 0, 1 => 0x803270201061a700080302011a186
  | 10, 0, 0 => 0x8030201061a6
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xc0fc0fc8ffd64ff30e30e20f3b20f0fcffcffcffffcffffffff3000292aafff000fffc00955f80f80f803fe400c70c70cf03d7f00000000000392000
  | 0, 1 => 0x39200004804804c8018ccc0fc0fc8ffd64ff07f07f07fc01bffc70c70cf03d7f0030e30e20f3b20f0f80f80f803fe400ffffff3000292aa
  | 0, 2 => 0xfc0fc0fc03ffc00fb7fb7fb37fe733c00c00c803d6400fff000fffc0095538f38f30fc280ff07f07f07fc01bff30f30f20f7b20f3c47c47cc37d7c33
  | 0, 3 => 0x30e30e20f3b20f038e38e30f3ba0f0037037033400333c7fc7fcfffd7fff30f30f20ffb20fffc8fc8fccbffcccc40c40cc03d7c00cf1cf1df0c4df0f
  | 0, 4 => 0xfc8fc8fccbffcccc40c40cc03d7c0003703703340033330f30f20f7b20f3ff0ff0ff03fff00cf1cf1df0c4df0fc00c00c803d6400fffffffffffffff
  | 0, 5 => 0xc77c77cf37d7f3330830820c3b20c038e38e30f3ba0f0cf0cf0df084df0c30e30e20f3b20f00000000000000003003002003b200030830820c3b20c0
  | 0, 6 => 0x38e38e30f8280fcf8ef8ef8f3fe4f03003002003b2000fff380fffc289553803803003ba000380380300028000f80f80f803fe400c00c00c803d6400
  | 0, 7 => 0x38f38f30fc280ff04804804c8018cc000fff0003ff6aac00c00c803d6400fb7fb7fb37fe73303f03f03fc003ff38f38f30ffba0fffff380fffc28955
  | 0, 8 => 0xc71c71cf0445f03c71c71cf0c45f0f3003002003b2000ff0ff0ff03fff00c00c00c803d640038e38e30fbba0fcc71c71cf07d7f0338e38e30f0280f0
  | 0, 9 => 0x38f38f30fc280ffc40c40cc03d7c00c70c70cf0045f0003003003000030000600600300003030e30e20f3b20f0c7fc7fcfffd7fffcf0cf0df004df00
  | 0, 10 => 0xf00f00ff920ff00000000039200000600600339203000f00f00fc000fff88f88f8c3fe4c0c70c70cf03d7f00c40c40cc03d7c0030e30e20fbb20fc
  | 0, 11 => 0x392000c30c30cb03d6700ff0ff0ff03fff00ff8ff8ffcbfffcc38e38e30f0280f0ff8ff8ffcbfffccf8ff8ff8fffe4ff077077073c01b3f
  | 0, 12 => 0xcfffd6d5533f33f23f7b23f3c37c37cb37d673330f30f20ffb20ff38838830cbba0cc38838830c8280cc000c7f0003d76aac70c70cf03d7f00
  | 0, 13 => 0xfc9fc9fccfffccfff8ff8ffcbfffccc71c71cf0fd7f0fc70c70cf03d7f00c7fc7fcfffd7fff070070070001b00fb0fb0fb03fe700030030030000300
  | 0, 14 => 0x37f37f27ffb3bff00e00e00f3920f0c78c78cfcbd7fccf88f88f8cbfe4ccc48c48cccbd7ccc00e00e00f3920f0070070070001b0038e38e30fbba0fc
  | 0, 15 => 0x30e30e20f3b20f0cf0cf0df084df0ccf0cf0df004df00036036033000330ff9ff9ffcffffcf070070070001b00fffffffffc29bff007007003400033
  | 1, 0 => 0x700700340003307807807c801bcc037037033c0033ffc8fc8fcc3ffcc000e00e00f0000f0000000000392000007007003792033ffffff3000292aa
  | 1, 1 => 0xc71c71cf0fd7f0fff1ff1ff0ffff0f3803803000280003063062033b2030fffffffffffffffc70c70cf0bd7f0c077077073401b33c30c30cb03d6700
  | 1, 2 => 0xfff000fffc0095500000000000000038e38e30f8280fcfff000fffc00955f8ef8ef8f3fe4f0ffffff3000292aafc0fc0fc03ffc00fff000fffc00955
  | 1, 3 => 0x4e04e04f8018fcffffff3000292aa38838830c8280ccc77c77cf37d7f3303f03f03fc003fff80f80f803fe40000f00f00fc000ff00800800c3920c0
  | 1, 4 => 0xf8ef8ef8f3fe4f0031031030400303ff7ff7ff37fff33fcefcefcfbffcfcf7ef7eeff3f7ff0fcefcefcfbffcfcffeffefff3ffff0c71c71cf07d7f03
  | 1, 5 => 0x1001000400003040040040001800fcefcefcf3ffcf0ffffffffffffffffc8fc8fccbffcccffeffefffbffffcfc0fc0fc03ffc00071071070c01b0f
  | 1, 6 => 0xf7ff7feff7f7ff3f8ef8ef8f3fe4f034e34e24fbb38fc00800800c8000cc001001000c0000f037037033400333ffeffefff3ffff0ffeffefffbffffc
  | 1, 7 => 0x7f07f07fc01bffff8ff8ffc3fffc0f7ff7feffff7ffffbffbffbf7fe7f3fc8fc8fccbffccc03103103040030333f33f23f7b23f3ff0ff0ff03fff00
  | 1, 8 => 0x34834824cbb38cc07f07f07fc01bff00700700340003304004004080180c071071070c01b0f37f37f27ffb3bff
  | 1, 9 => 0xf88f88f8c3fe4c0f87f87f837fe433fb1fb1fb07fe703f80f80f803fe400
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe20e20c203c00ffb5eb5ea5f3b20f0a48a48bccb3fcffffffff4226c0000fff000fffd00000fa5fa5faaffc000e7ae7ac753c3f00ffffffc777c2000
  | 0, 1 => 0xa5aa5a8553820005ed5ed4664c3cccb85b858027000ff5ff5ff4774c3fffffffffc777c3f00ffffffe7f7f20f0a00a00b88b3c000ffffff000200000
  | 0, 2 => 0xa48a48bccb3fc00a12a12b99b3c333fa5fa5c227c0000fff5a5fffdc000018518538ac3c0ff05a05a055003fffbdfbdfa5f7b20f3bcdbcd846703c33
  | 0, 3 => 0xa5aa5aa5d3320f0bdfbdfbdffbe0f05b75b74334c0333a5aa5a855303fffb5eb5ea5f3b20ffa48a48bccb3fccca48a48844303c004a14a15a0c4df0f
  | 0, 4 => 0xfedfedfeefffccca5aa5a855383c00012012011000333b5eb5ea5f3b20f3fffffffffffff0000000018080df0fe20e20c203c0000a5aa5abddb3ffff
  | 0, 5 => 0xffffffc777c3f33a5aa5aa5d3b20c0b5eb5ebdfbbe0f04204205a084df0ca5aa5aa5d3b20f05a55a54224c0000b5eb5ea5f3b2000b5eb5ea5f3b20c0
  | 0, 6 => 0x10410438a83c0fcfffffffffffe0f0fa5fa5e2a7f0000fff000fffd3c000bdfbdfbdffbe00018518538ac3c000e20e20fa8bfc000a5aa5a855382000
  | 0, 7 => 0x5a55a57aacfc0ff048048044003ccc000a5a00023ffffe7ae7ac753c2000fb7fb7fbbffc3335b75b74334c03ffbdfbdfbdffbe0fffff185fffd3c000
  | 0, 8 => 0x4a14a1420441f03420420420041f0fa5aa5aa5d3b2000e7ae7affdbfff00a00a00800300000b5eb5ebdfbbe0fcefbefbc757c3f0310410438a83c0f0
  | 0, 9 => 0x38883c0ffe68e68c643c3c00420420420041f005b75b74334c03005b75b74334c0030bdfbdfa5f7b20f0e7ae7ac753c3fff4a14a15a0c4df00
  | 0, 10 => 0xa5aa5a8553820ffe7ae7ac753c2000b5eb5e8573820300000000000000ffa48a48bccb3e0c0a5aa5a855303f00e7ae7ac753c3c00b5eb5ea5f3b20fc
  | 0, 11 => 0xb5eb5e857382000e7ae7ac753c2300a5aa5abddb3ff00e7ae7affdbfffcc18518538ac3c0f0fffffffffffffcca00a00b88b3c0ff5b75b74334c1f3f
  | 0, 12 => 0xbdd93ffffffffffe7f7f23f3fb7fb7c337c0333bdfbdfa5f7b20ffa5aa5abddbbe0cc00000038883c0cc000e7a0002c3fffa5aa5a855383f00
  | 0, 13 => 0xa48a48bccb3fccfa5aa5abddb3ffcce7ae7ac753c3f0fefbefbc757c3f00ffffffc777c3fff47a47a4750c3f00fb7fb7fbbffc3004324324310c0300
  | 0, 14 => 0xb5eb5ea5f3b3fffb5eb5e8573820f0e7ae7ac753c3fccfa5fa5faaffc0cca48a48844303ccca5aa5a8553820f05ff5ff4774c3f00bdfbdfbdffbe0fc
  | 0, 15 => 0xf7ef7ee7f3f20f04a14a15a0c4df0c4204205a084df005b75b74334c0330a48a48bccb3ffcf05a05a055003f00ffffffffffc0000185185002400033
  | 1, 0 => 0x5a55a54224c003305a05a055003fcc5b75b74334c033fa48a48bccb3fcc05ff5ff4774c20f0a5aa5a855302000bdfbdf857782033ffffff420640000
  | 1, 1 => 0xefbefbc757c3f0fa00a00b88b3df0f00000038883c000b5eb5ea5f3b2030e7ae7affdbfffffe7ae7ac753c3f0c5ff5ff4774c3f33e32e32c313c0300
  | 1, 2 => 0xfff4a1fffd400004204204200c000018518538ac3c0fcfff420fffdc0000a5aa5abddb3e0f0ffffff002600000fedfedfeefffc00fff185fffd00000
  | 1, 3 => 0x5a05a055003cfcffffff4202c000018518538ac3c0cce7ae7ac753c3f330120120110003ffb04b04b8abbc0001851850024000ffa5aa5a8553820c0
  | 1, 4 => 0xb5eb5ebdfbbe0f04a14a1420440303fffffffffffff33ffffffffffffcfcf7ef7ee7f3f3ff0b5eb5ebdfbbfcfcf7ef7efffbffff0e7ae7ac753c3f03
  | 1, 5 => 0x81081000400003048048044003c00b5eb5ebdfbbfcf0b5eb5ebdfbbffffe68e68fecbffcccf7ef7efffbffffcb5eb5ebdfbbfc00000000000001f0f
  | 1, 6 => 0xffffffe7f7f3ff3f7ef7efffbfe0f0b5eb5ea5f3b3cfc0000000000000cc00000000000000f197197013400333ffffffffffffff0ffffffffffffffc
  | 1, 7 => 0x4fb4fb475443fffe7ae7affdbfffc0f7ef7ee7f3f3ffffffffffffffe3f3bcdbcdbcef3fccc000000000000303b5eb5ea5f3b23f3f7ef7efffbfff00
  | 1, 8 => 0x1851850024000004a14a1420440000a48a48a4c333ccc1df1df057403fff000000000000033000000000001c0c4a14a1420441f0fffffffe7f7f3fff
  | 1, 9 => 0xe7ae7affdbfe0c0fa5fa5faaffc033fa5fa5faaffc303f24f24faabfc000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 204 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 204 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 204 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 204 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1000003 zs)
def CN : Nat → Nat
  | 5 => 32
  | 6 => 1100
  | 7 => 2492
  | 8 => 725
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xedeb454beb5d4fedd4c340edc8975469c4ab9afebe8bbde6baa0047bb0e405cda3daaee79feef57c93df33b290e592118ff37a477df342237a4b83115a6aea9649c953b74142e6383e4abc753a5f030a308c9c6629cadffb29208fbc2483c80715400a1c1330d0fb115450b1112783bb0c075b880b5bc3a9081ba21d0485544b
  | 6, 0 => 0xcf7bd790cf7ae640cd447bd0cb51b660c6917d10c56a6360c54859c0c50f66e0c4351780bc936950bbdfb110ba4357e0b45b32f0ada72780ab1fcc50a1fdb5709d5d70509d0537f09c7597909aac04c097b5a7d093cc3d908bf822108984733083c405707e806aa07a17990079b6574078c6e3207198fad06eeb90d06bfa2ea06be9d1606ae909d06a3543f069dc481062b0b8b059c5acc05681aae055a6309052a91c4051b877204c7e22f04bbe6f5041e32460407088c02e41be102d22c0d02bb006e02b2618e02b20b1602a3320a027999d60234b7e301f3ed5201a993b0013ed859012a9a2101171e4600e4e388009a857a003fa85d003632c8001b4f21
  | 6, 1 => 0x1a9aa3961a4202401a34af9019f3d7fa19a8732c197dadc4197a3cf819550f6e195219b4194f56e919381b0418a80613189e35531854e44c17ff735b17f84ab31785d8e617265bbc16ac5975162ef97d15ca9c5d15a5a3be1585378e157931d1154c619914c0916b14aeb29d1488b417142d7cc5139366e7137cfbfe13586641131f0443129949731292b7111289243a12296de411c741c211b9ea53117570961172cc63113f6f031129450c10e0fb8410c2f932109cfaac105f25bd105771fd104c67920f617c4a0f5f28560f346feb0f1ce75c0f12d2930f0663670efb19ba0ee5caa30ed412910ec5ae070e8b39ad0e4eaa0c0e4070f00e3059af0d400a29
  | 6, 2 => 0x25dc068125ce7eeb25c8388c25a3f13d259ace882598acac2593f8ba254cf84325338ace2519fb2e24ca68af24697269240d27f224057c4823e54758230dcba322f2886322c7be8222927da422791e2522780d922276d71f220b825421f04d1621dfc22f21dc7f2121b837d221ac407a21613ed8212ed26a2115db5b20e3574420461e6e2019c2dd1ff98ded1feeaf821fd6d2d91fb05a791f9ed2271f9c8c841f5991211e9251e81e8215aa1e39b1d31e3574741e19de321e16f3661ddf91651db39ead1d65f6631d356e891cfa5ea31ce675c41cb7b0081ca3ea521c8d04cb1c6a151b1bf472091beb2cc61bc4a10e1bb0d3191b953e4f1b57fbe51aa6987d
  | 6, 3 => 0x35a0462a355f784b3527bc9c34f56c0334f374e934e19e0e34b1026634665dc53391daa33356d9fd325eb00e324ae2193227e1a0320e3d6331f20ae53173bee03148680d313c03313133650e31240520310453423103dcc330cebe9030c1fcf130badeb93091e83a304adb4e3045a97b2fe965e92fc7d1502f5d9c122f0765a22efcd7142ea62ff52e3c76272e235d7f2d4668752ca66ea52c68ca5d2c678b8d2c41c5342c3d39f12c37f5792be6bde72b668e9a2b5aa06b2ab070812a6a298b29d312a6297fb225295fd9f928f13aa628ee00532896baef286150c228518086284c3c0e28078ae028000a05278dd67827487f6d26bd10d2263f387525e7593b
  | 6, 4 => 0x44e23c4944c8dc6b4478ddcd440b513f43e0fe9d43c1872643b1d0e443407da5430e5caf42f5efc4423dc8c5420ce11b41de35eb4174558a41581e364135194341160fb9405bdded40260a8b401f97d43fd546953fc617793fa3d1e03f880f533f5804dd3f46b9243e94f7553e8089663e33e8303dda4e8b3db212693d952bf23d773af73d40e7c53ce7cf8a3c5b698a3c1b51953bf2e5c53b821bff3b11b4533ad2a2ab3a191ad039f5a77439d1602539932f03397debe63953832a394922a53910e61f3903595038e1256e38d06c2e38cd5779385217303812b64037eef6a53768bf0736e6e94036e02d6e36a68d0d364a697936369b843609ee0935e5a6ba
  | 6, 5 => 0x56140a845557e0db552f065554af76225482b5d154745d8b542e85dc5422f4fc5324b6c15316de70525d23ca524955d551f07ea151e9405651cc40e3517e817850cd324c50b7df2a50b4dbd8508f56225046865e4fe7d9a54fe331a54f94d7f34f1befc04eec407e4dd2dd024d6cfb754d44dc314d3cc6b74caccaf84ba1966d4b5914274a7cd1234a5e0d554a526d064a34a7b84a16bfee4a0977ed4a0259b549d5897d4949b94f48fd22e948a84c63487046c948649738485fc47e48500f6f480dfd4a47fa2f5547cba59447ad409147a668aa479debc34710679b470d62dd46cb0ab845e9d01245ccf2a745a4bf02459ddb064565663f45403ef5450ff6fa
  | 6, 6 => 0x677a4f3c671006a566e0955e668d0785666907b365c52b1565958b24653eb2b164d145f76349d5026346d9f8633ef161632f57d96325c87a62f0b79862eb56e962e3331862a14e1a624eae1c6231cf0e61c1bf3b614fd95e5fe3c84f5f88a13d5f86830f5f5e1b975f1488d75ef6d0575e5771f65e33cc2b5d92aea65d6519b85cccbc695cadb4285c60edb15bfa26f05b81f1175b75ec905b28cf6c5b05aa5e5a9b47175a84abc95a2922f75a258a485a21d4905a1d209e59ffc3ef59fa3c4f59bf3ba9598ffec4595c658a5955b36c590f59db58fd31b758a6f01b5890434c5830988a57cf28435710702c56dea12a56dca6ee5651204e5648dd3556350f40
  | 6, 7 => 0x786a268178637c08785bce3b784aaf0a77d664e477cd9bff77ca2cb47784c45377135bdb764ef3ef75a66d077590df57752d7a1174ebe35174cddb2b74b86f2c74af326f7472d14774283e79732a0ebb731e1f3972776cc17263766f72633a84723209ce7219a7c4720ffb9071781386706b52e8705bdd507035efc87001cb4c6ff6748a6fe1a5616f3aa5b96f1762826ecaa78a6ebfd2426ea851a76e7280316e2dee596d44735b6d2ecaec6d1603986cdfdd396cd07b506c97e7a86c718e0d6c5e07726c5246e36b7011246b6608a76b3c88516afbc0106ac894dc6a54c11e6978fd3269167c3868e4c1e568bcff6268b859a968a6c01f679c5f7f6794601f
  | 6, 8 => 0x86df091a86cffec886b454db86916efc8690bfe1867a24f086338f5485d1327e85adcfe48598601484faebed84e45ca9840023d783b3a3588379ec3983454db48318d61b82f816728247d5e981b93edb81af974e812fa48b80e718c980ca733780809ef180761cb08020146d801b22858009033a8001e5027fe23c0b7fb95e397f5268a97edc5df07e8b31077e81bb727e7e2a6a7d995c117d638d747d43eb207c2f9a247c2f691a7c1b0c4a7c070fc27bc2c3f17bc21e4f7b773bb27b707dbe7b17d7ce7abda2bb7a9f779c79c966d979ba1ef579b991fd79991ede79922672798e7280798ac698797d4218792cf4ab791712e279018e3c78a563d7786cc3ce
  | 6, 9 => 0x95ff567e95dec2d895b51298958f531395766cf094cc4ee79455bdd69425ac6193f12c6892fcb16c92e099da92b51b4a9279056f92486c93920e6f4c916e17d79166992f9157edf990de3fbb90badabd9092c8aa90720810900572fd8ff4e8468f9b9d3c8f8d46918ec91b468ea451be8e759cab8e0745e18d825e6c8d4481ca8d1136b18cf823208cf286508cb9c06e8cb732428caac92c8c7be2598be04de88ba18d268b6ff9dc8b5c59588b4ee97e8b4346238ac708988a89e3408a806eba8a296e6689b82e3988fd856f88e6a558889028ee886737f888524368882f1ee78812228687d9627f87d7a13087bb68ad877749ce870561e887048f8686f5ec50
  | 6, 10 => 0xa354b93da353cf6ea34e8de3a315f159a30a91eaa2f68a2ea2ee85f0a2eb78cca2b4fb13a277a927a258b09ca230d002a1eda5b7a0c4a6cfa0c37d66a0bc58b6a07027bba03cc388a02807cba00609a79fd4e0519fc0e4039f645a499f50dc659f2a37ee9f02cc859efb6dcb9ef1f8369ee9e5df9e8de2ae9e8d9a6a9e4516979de8152e9ddf356c9d9fa41c9d8274239d6de9c99d144da89ccd9e549c2e0de09c1a503c9b78a0de9b517ed09b25d5409b00604f9aec925a9ae4bdef9ac9992899fc5bc399c7da9599893a54997bb5d498e1e4e99890bf98985a41f7984177419796e2679779df7c976482379714a6e49700d8ef96a217e3964ae71f9643d35d
  | 6, 11 => 0xaf9a10f8af4defb2af4b6841af46d17aaf2ace98af1a0142aefec7e3ae913225ae8e3114ae8c8666ae13ee7cae057f3cadf1b147adce9b61adcaf30cadb4be8ead817375ace90451ace4f61facbcf6cbac4f2198ac3ce50aabbe10daaba3a1f7ab9c83bfab91f9a3ab5faed6ab2e47d7ab1aadf8ab149ca0aa8b89caaa19c5d1aa05f7dca9fcf26da9b6a1f5a9629f8ca95b8154a8fbf92ba8e27b93a8109642a7b3369fa7a64038a7a127eaa7696c3ba75f0187a7487010a703d5a4a6f64b55a6f4600ca6ce7284a61a9036a6113902a6013b6aa5f24428a5beb53ba575bdd5a4e849a5a478af1ba413c136a3b88090a3923220a3785ff5a373481ca360b7d0
  | 6, 12 => 0xbf8ec5e1bf664c55bf619863bf590186bf4203f7bf28abaabec2a3a3be80f4c0bdcd3f19bd2a43afbd067e9ebccc1210bcc62ba9bcab4802bc9b4a6abc871a01bc82772abc63661abaa60f64ba5a5a62b9fc7af9b9c72d96b93e8a44b91077c0b8f53a0eb8e058a5b896bdbfb876d0f8b85b0463b7a1fdffb794ab4fb7794522b762f5f3b748b643b727bd96b722ba12b718e023b6f498d4b68631bab66eef51b635ce8db62804acb5bfb02fb574e0acb527a96ab4fb3414b4994de8b482242eb436d8adb34ab003b32d26b8b31754c7b308df69b2e94233b2b38f06b2aaacd8b2224f99b1d3f6c4b10f7aa9b0b14e6ab0966ac3b0906dacb072e143b0289e75
  | 6, 13 => 0xd01d01e4d008d7eccfaefd24cf294254cef25eeacedb5c68ce920f08ce2eba4fce236439ce126238cde2c543cdd0dce3cd4aa545cce369dbccc213accc4d9554cc1d1e81cb09a2dacaa6559dca7678f4ca245bfac95cf0d5c8f7fe62c8e0ef4fc8dee5bac873cf9ec7680c82c747390fc6faa1c5c645b7ffc61840b2c6005330c537684ac52930aec52912a4c5284014c523c420c4d874d7c4c8c2c2c48e9ae1c4473cb9c3dd556bc3c58f65c3a9888ec39a1fe5c390a5dcc38d346ec35b7fa4c352432ac32dbd62c3146515c30ee85ac2e81039c287c057c21811b1c1f53f7dc19c5300c141786ec12598cac0c1f122c0ae2b27c0a2e176c097016dbff19c00
  | 6, 14 => 0xdca9bbbedc99be26dc00c6b7dbf0a17edbd4f429dbd197f4dbc33faedbb43b45db62d1c2daa6ec47da90c250da43978eda38f15ed9f3aa34d9b3308cd9a8f75ad96c5648d932c066d927e38bd921cf57d8ddec04d86296fed860df41d84d47e7d7fc7000d7db876ed7c881dad7a7ee34d6d6d9d0d6abca33d66d630dd63bc501d628d4e1d5f64fc3d5ce94fdd5be237ad5b873b2d537fef4d5261d26d51b03c0d4f6174ed4e8354bd4d32908d4b12fafd48ce860d48097ead38bf469d388e745d3123d90d2ce3e7bd2802475d26c5680d25a953ed215306fd1e2db92d1d7ce1cd108f6d4d0c57644d0b488e9d0a12ef5d0a0b7d4d094de7fd0798138d027202e
  | 6, 15 => 0xee257b34ee1e3d99ede138ffed6cf98ced62eb2cecd5d401ecc08768ec58327aec5282b2ebdf8ad6eb4dbe4dead3473bea4ad488ea39c1c9ea2803b4e9ac4c90e9814021e96ed6ace9429487e7f9cf2ce7a305d4e780e102e76204e2e6c12f2ee69e5760e69a9193e65d1ea8e5c8b7bbe5813387e52c1e08e526b3d0e5199590e4bd7339e478b7a7e40e15c1e37610c6e362b3a0e2bfbe12e28b1b5be2867417e1fde9cde1e84676e140649de1240c86e109d5c9e0ed562ae0e76126e0b414d4e0957529dff5621bdf9dc484df8a575bdf189749df0dde9ededd96a3ded99747de95dc5fde75641addae9e46dd94b0c5dd8f26cfdd03ec86dd018ea1dcfba7bb
  | 6, 16 => 0xfcbe5741fcaecc0ffc31b6d5fbc1b36afb8f5ee4fb61457efb326a7dfb0ad1f1faa824c1fa7fe3acfa420b4afa3fa135f9b25892f9a76b16f977c86bf9204313f90d9745f8c51956f825119ff7e4a788f7d9fb2af787652af6bab722f6b5af2bf6a913b1f62837aff627489df5cf08d1f5a94278f521dddaf519777cf47ac3e4f417edc5f3f1e3c8f3e68124f398a594f376e221f3605c8df34bcb87f29ad5b7f28ab07ef239c179f2342139f1fe3833f1fc8d85f1b642a2f140fb47f12ad150f124c5adf0cd3472f0ade943f0248e16efacec29ef95ed17ef024bcceefca5feeee756e7eede7d37eeca7aeeee84a3bfee817872ee41fd34ee2d2e0bee260563
  | 6, 17 => 0xffa0ae8aff7e2913ff0c525afeb7789ffe93de2cfe6b9d17fe161683fdbdda45fdb2153cfd932481fd3ee0b6fcf957e7
  | 7, 0 => 0x566a38c055663dc052a91c40502d7b104eb217604cb10de04c15ad904b6c63c0488d7a504887fe704851d63047bf35d0426c4460412892803ffc62103f5d27503c7e46703ade24503ad1143039086ce036b7956035a89b9033b016d0314819a02e5144402c53f580297dd02028b734b028796d7026d9fc202669c5e02578cf3025574f002515b67024c44bf0248e9e2023b06860237e28902331f12022ad7e00224d15b01e0a9df01ce166d019cecef017aea21016840200149f7c9010dfdb9010b78840106c49200daf8f000d43fb00093fbeb0088ae1700850ab700776e28003f202b003b0adb00351312002e01eb002a80890025400000206c0f001d7040
  | 7, 1 => 0xcecf4670caecf090c6597450c55c0050c4da9780c2693fa0c0490e90bcbafd00b53ab7e0b3bb0310b2e76460b1698cb0b0549180b03a6c90acd14a00ac06ab50abf59ea0ab4da9b0a9a4a080a68466509f7e23309eb453409e0e89309d5c56009aa260f099f710209922c4f09917bed098fad67096ed7e8094bb09a093275ae092e6bea09013afc08faadc608dc7c7b08b6ca4908b5543a08abb42c0857763f084718600819d1a507ffc03807fe429307b09325078347a70743ac61072aba940718acba071542fc06d7978a06d00a920683e98106656da606509fbd064c614706239bf4060b942e05fcf7d705f7bab905ea5b8f05e4119405b41ea50598ea4f
  | 7, 2 => 0x129218071280c9e3126ed9b212525891124ff0881228b4f211d334f311bcc35311a93903119d839911200f6110f6720d109fea87109b27f8106fb970105a2ecf1054d13c10403b5a102e9895101e3666101d4a8810195a1a101407600ffb37260fd255030fccbe290fa5640d0f98162b0f87f9b40f79a0070f78da370f66c8d40f2be6ba0f0663670f0252360ee5fdec0eceed930ec17ddb0eb8ce0b0eac24200e96ed3a0e7a409a0e77fb720e70cb270e6dfbad0e68e1d60e537e4c0e40cae10e3d78d40dbf97d00dbd7f980db1ca2e0dac3e9a0d9e9ef70d9679b70d8e064f0d6dd9e10d68eb230d4f9e7c0d4c5a2b0d3eb0860d2e16be0d14a3f00d0c3088
  | 7, 3 => 0x191cc5fa190add4a18ec486a18cf3e8818ac4ad618a41b9a18764acb18586aa41849b63b18415b6a183ff810182a597f181f62aa17f9ad8717d2d8501787f8a1176f810d175fab9a174db356173efb4616d92f2b16cf221216a7839916a5bc5f169a56c7168a3f6f166e481d165a931d1642d24915f7766315ebbf3715a2b6ba159cf6ac154c619915310c8f152a8e2c15008eff14f41e6a14e1638f14a90ba914891691145c39d2145b70d3144ddaf7144adf2813e6f09113e67ef513e3913013c34c8f13c1f59a13b8779413ab250a13a3e0811391aa3e1373f22f13731fc6135b2063135846ea13190fd412d42e5812ccdc6612aa8ab912a72040129ee869
  | 7, 4 => 0x1fd4e8f81fd032151fc56f6c1f93fa891f7a36b11f4d10341f45c32c1f447c191f1339ad1f0c16781efee3d11ee61cc01e9783e41e77ec041e740efc1e65cb551e60d1841e423eee1e2068fb1e0c44391dd4b4591dd2338d1dbd1c4f1dae04a11d9823f71d924ea81d639a651d4af8811d356e891d30243e1d14f39c1cfbc68b1cd923141cce0d0d1c931dd51c89f7cb1c84e5271c4e2da51c2bb17b1c283ddd1c14cab51c13e31a1bf358491bf0d0ad1beb2cc61be92f8d1ba2d2411b42b1e41b38af7f1b18a8cb1ab136121a7cc1371a7518191a61f3671a5e7d251a2a75d41a27102b19f498b919873df7196c09741967e70b1964eb3c19386a3f19381b04
  | 7, 5 => 0x26ec0f7e26da4a5a26b3691a26ae38cb2687e3d1268427a326539a372640f1a426270c9c25fa8b7625d6a7eb25a3b4bf259450f3255cd0ea2554d798252c794324ee54d624994e9e246efac4246daa42245c077d244ab970244295ee242d9e45241256d12406c30a2400c39223e6692b23e5475823a70eef239e3c2123533326232b04682319a67e2300561322dada7422c2555a22a84cd522a681e7229650be2292aeb12267ba4a224dac9322377bce222e0da8222df85922294b9c2223451721df5a4621cc8a2921c936be21bdecf821b5a60721a645ec219f5818218900742164eef320f8d73620de3c4c208fa3bd2065f90a202c3b4f20172c041fdc8a18
  | 7, 6 => 0x2e42d5982e24486c2e2207a12e0038e62df8be5c2d7e631f2d650db52d40beed2d2c46482cda0f172cd9b9be2c981e982c824cf62c3d39f12c28d4872bc165582ba8d7c82b7f5f952b6c6a2e2b5dc6462b43488e2b3a23ed2b351f5d2b2aacc32b1e192d2b1cdf972adbf07f2aa09c792a900ce12a815de32a80775e2a7318e92a7041312a68d3392a678a5d2a16738d2a14371f2a0bb78c2a06110729f52f6329c0470029afa89529ad013629a238dd298f7bc0298466172980a13d297fb22528fecb7628f9218228e4761628c7f6aa28a41d8f2886b73b285180862836ecd9281a8c0b2815e1cf280e2a0a280d43a1280739872803c9a5278e151b27888f4b
  | 7, 7 => 0x3527bc9c35209b0834ffda5534f00cad34c08ed334ba77fb34b729cf349d349a349367f234871feb3462b20a33fda96533c0695633a7a59933798ac133733214336545d23352e38e333c4f60333985603332c8ac32fa3f0032d4df0832c95c1b32adf21a3291e96032825b803247e78132282f92321a5523320552f4320085b931fb63b331ce21a631c6210531b87050319c536f3191094d31798dec315d932631316a6430ae72983097971030937877308accb2306e2d2c305344f8304ad190301e9cf6300ea1212fd0c8bf2fabd6802f694d882f56cd932f4659d62f3cdbf72f2fea982f2811732f13d0572f04ba652f00cfff2ee471a82ecaeaa42e51f208
  | 7, 8 => 0x3c262aea3c2235d83c0558583bfec2b53ba1d49e3b9e6ae03b87afd23b6a83193b6208a63b2b436d3b07b9423af64bbc3ae65d413adc87293ad2a2ab3a9adde53a8fb7033a6067233a3bcd9e3a06a7b13a02fe7f3a025b6239c5136839892039395fd53b3956af5a394855b5392223fc3911a7cb38fe1df738b7b45a389bb10c38874de5386345be38539174383b2726381b22b53813a48c37fd3be737e3b19d37cb8602379da97e3799218a377350a2376449123740c2b836faefdb36fade9836faa3d636f42ac036e1651536d7a2e736cd95ce369213f73687ca083681800d3668c219363bfdcc36149b0336109d663590f999358ef97e355f784b35441492
  | 7, 9 => 0x42c9f2c542a43d2a429e351d428bad50428ab5b94280b0c0425e1c98424dc89e42196e9541f7d54641cbf2d741c607f6419dcbd44195586c4175ff7f415d5ccb41541f5c414f302f410d27e940b17909409fdf8e409d8ea54091f858402f96c6402afcfd402aaf0b401d1a2d40070b003fe6b3ad3fe04d1b3fd1bedd3f78f0903f6f3bfc3f563c843f4436e83ee54c7f3ee1d3413ed0fbd93ec8be073ebd7bc93eaf30183e9ff3e53e620f333e3e98ce3e229e4b3dfaaf923de785bc3da7a1da3d9591df3d74d9a43d65a45f3d5e093e3d5b84e13d34dc103d2f864d3ccac8783ca84d223c7cd0093c78d0433c74dd833c47e6d73c4350b73c3d4e123c34a86f
  | 7, 10 => 0x48ae5d4748a894444893f3d14891ad48489020f2484bc32d48371317482b184d4800546647e2bd7147ce41d147ccb80847a6f9a9478290474728104d47066f4846f4c16a46dc8edc46db807546d8be1646d02c7546b7a8a046b1dcd64694e5894689ca45466958c3465e481c46297e83461583ab46068db145ede33245c13d3645bb74dd45b7ac42459adeff456518164564f9a44536d4474513ca4c44ed4df244e497a544bcdad94481eb894462716e44611d7344499ae5444446cf443d16054411c3f64402c7eb44005b9f43e4dce743dacded43b2b6f343b0ca61437e85d84373c8be434be035433ee33b433cf0e0432aa0074329086e431ab5dd42f72391
  | 7, 11 => 0x50864b9d4ff08eca4fc36d054f44cd924f271ce84f23baa44f13cc294ed94bcb4ed6747a4ec2b0cd4e7eed0b4e7dc09d4e7c271e4e688a8e4e6207364de0d0164dda53ab4db8799c4da47d144d8e30d04d7a0bf34d283e6f4ca4ab114c76823a4c68960e4c4c839a4c4113744c40ffbb4c2352194c1ec2c24bd456be4bc78bcd4ba3be234ba0bf8a4b84193b4b63b1654b285ec34b2812be4b237eab4b1ac0df4ac7e44d4ab8c9614a7583b04a6d2f4d4a2ade6c49e7015949d7e21649cac54d49c6bfd449bc686649aa6f1e49a908a549a72e4849a1ea6d499ad035497d464e4971837a496eee08494e9c9b49435b2e492bf86048fbb06548f5d91d48e561b6
  | 7, 12 => 0x5643db95563ecdeb562fad02562754fc561fd4ca5612437455ee16d755eafda255cdcf1955bc0b8755b47feb5590cc3d557be241553f26c15533e305552a8527550d8ab854fe4e1154fa738154d5156554d1ae6f54c41a2054b8ebb754b82ef454828233545df86b542a2885541207fa53fc1d2153dd026653ceeb1053c9954d53bbd6e8539e9fb45371a5d053520f6353425c2253156b2c530eec8352cb66d252c4851c52ac65d6526c07b65242af555232a7c7522d1f2e522506965221bed251efcdd751d0521c51cc898151b0d20051a512d251958cbf518b7826517696295165c55e5148299a511c45b95113b6f850bd042750b7df2a50b165c15090647c
  | 7, 13 => 0x5c8fb3bc5c84ae085c70f4f95c65437c5c5c4f895c56fa2e5c53e0a15c46bbe55c401e005c31d4f65c1c51f55bd0e3475bafff2f5ba454cd5b42df6f5b3c499f5b1de5d75b062cfe5ac254715a62b9775a5da5535a57b2e65a0b8e355a02861a59ffc3ef59f6a05859f4849059eeac1e59e618f659d6b70d59c38724599e9dcb598253ca59721a24596b2955596321b2595e213d591abfc058e9538e58af5a7158ac4b1f58a3fa51587572335870961e58632a035861b97a586016f6582553525824375858216c71580a67a65800eb1057f91db057cdfde557bb0b3057a479b4579c1b51577c76835754ebd35752f94857492d8b572c2721571f66df56cb2782
  | 7, 14 => 0x63af31c063ae01fa63a920e463723c7a62f01fb562ea3dd062b8d1c262a0ee9c629f4d3362495cd362432b616230c5036229ed3c6217e25162078b0361f6490261beaae961b56e2c6174733b613062f76121467c610b9ba56106611b60d219f960ca0b4360706773606bcdaa60560de7601b90dc5ff125745fe6f0d05fdc60855fb3d4a75fadf6175fa636dd5f87e7855f7da87e5f6518635f2a1deb5f05a9ef5eff9d7e5ee044115edf41295ecf6f955ec347775e8f38eb5e7e4f435e7cbdc85e4e04b85e3fcaa65de03dfb5dce580b5d87f35a5d7fe0e25d64b2555d5d06d95d53a8fb5d47866a5d1aa7b05d0fdf1f5cf745165cf56ba45cc38d835ca3b3ef
  | 7, 15 => 0x6b125b7f6af8966a6acd70e56abb37fc6ab77dba69fb3e0169e1a50869cd3c7669a9c2ec696d61c469516a11692a6c1c692106b1690571e768f1890868e3c6c268c6c43268b1130568aff11b68997c31687feee46868f47b68298c09681e138b6812feb86810bf1b6809b71d6802048267e42d4a67cc0e9c67a7d664679aeb2b67919939677f7e4b677f3ad7675e06ec670d594766ec2055669310b76689ad9d665d7c056652757e664d1584663a67876602b5d065f5eb9d65ee89e2659952bb6569b7c56567228b65636d606516361e64d0687164cb943764bdd36464a674f86464d4616452889c643914976437659c6432ac73643018b163f5b3fd63cb339c
  | 7, 16 => 0x71b2dcb771aa0f0a71a0e3397199540a717b2cc8717509e5716d14a17168c57b715323a570a1c39470848c13708027f67049c0dd704789b2702a428a701fc69d7012a27e700825b77001cb4c6fd1d1596fb55e3d6fae8cc16f98dba66f8b17d96f83b8556f7c88d96f4cb2b96f49f38b6f4562eb6f286b6a6f18dee76efe14ea6ed7e01a6ed2d60c6eb34fad6e90285f6e72e3af6e6820bd6e5e685c6e48f9136e42f7886ded54866da667d26d8b90256d676a3a6d6536826d1d08556d1603986d0235a36ce61ab06cd07b506cbb461e6c91feca6c8687736c7ec19e6c6f32596c2a1b106c251e4b6bc1089e6ba9e56b6b96d4f26b6bbd6f6b467a036b2becb8
  | 7, 17 => 0x785c976678158b4d7807adbc77d68fcc77d5081977d155bf77ca71f777922fe377916b69775abcb7774cc2df7717acb87715c826770deff176ecd3e276eb682776cd884f769ea5847698644b7673d9c776679ec0762d1aea76161c6d760cb68175ff276375e4624c75dd4740759eab717581003a757a55fd757950297563ccf1755e1645755dd1df75587f2575355aa47526b6897522aae675185e437516ccc874ef7308746a3c037430af5b740b800873db64ff73cd5ecc73b783b773a9b78e7386fdf0736f71c0736f034c736842447340cfde72f8490072f0b65f72b660f572b40ba172a1824a7283d7767220328e72095ba371ea986671e48c5271b2f206
  | 7, 18 => 0x7ed093617ebe417c7ea525b07e9b4a8c7e8b31077e83e2407e7c16927e70293d7e56e81d7e4c8e487e3230897e18a7857df815ec7db5dd137da6fe7c7d9c3f537d7f78397d76aed07d3844977cde6e347cc2013f7cbfe0a57cbc9fc67cb350587c922b1b7c897c4a7c7eab267c6be5557c31b8cc7c0bb82b7bf755047bebfb5e7bcf57037bc9533f7bb82f587b8b29d47b7d24d47b0211157aff15467abe34c47a803b4e7a7d3f7f7a77ddf37a75985d7a728b397a6833c679dc322079bffc2b79b7e26f79b348a679ae776579a4cd80796dbf89791dd5b37919337c790b136d78ff3cbd78e689a578cad40378a8e601789cbeaf787e3cb8785e8ab2785d8799
  | 7, 19 => 0x8678f5bb866a5e8c865befc1864ecbce863d4efb8639f9e486338f54861697d9859ef759859cdedc8571ef1a8544fe248526004e8514a9da851493a284f523b184d1727484c5da8e849d1e248479b6ae8457b1728450fc5883fe301883ef7ca683e064f883dbfba983b886c18395cc74838e3b2983758e78834bd8b18344567183054f0282fc85aa82d6c66d82c3eafb82bf2d4b82b7457e825e11d2825ae33482542d6c8251d1a6824873418233feca819a64508192a56a81769ddf81578cdb8156baa18146221d812fa48b811d449680e264e180d5ab7e80a7eaa6809ce411800b8e987fd268037fbb15b17fb3b13a7f89d50d7f8842657f19fde47f03704e
  | 7, 20 => 0x8c01b4678bfddbf18bf833f38bf7e0df8bea27a18ba71a368b9914c18b6a312b8b4346238b3fc69e8affb9c68ae571298ae570a08adde0f58ab4488a8aad5d498aa029168aa00e468aa00a998a8e67d48a7d19c78a7425868a64c8898a28b0a88a1fc2438a02514489f9d16489d95fe289bcebe989942b4b89839b658976929a896da11d8949cca988ffd36788af40298897ad618897aaeb88938865885e1e438857cb9588573e788833630a882a5dfb880e49bf8806cd1f87eaf9ac87e2b75587dd049787db374787d7267687ac320f872ab7e6871fbf38871a19df87048f8686e3cfdd86e14a0e86d2a7ab86ce1ef986cbd73986b9563d86b58f4486acb17e
  | 7, 21 => 0x92a9857a928a28be927996949258e7a19255069b91f6adb491e62ebd91dcd0df91d0ae4e91c6c4bb917ea982917b2ab19175a8e59150d7359111ecf3910dd5ec910752d89105c45490f2a8ea90ed4f8d90e6d74990e0ac4f90de3fbb90a2a188907e9bb2906d4561905a0b2b904d8b17903e17e3900572fd8ff4c1ad8f9b29e68f8d46918f740f268f6b980b8f3525b88f3271f68f1c647e8ef4205a8ee6b0a28ea7b5768ea001f58e8be2818e48dc098e1d4f5b8e164de58de749218de58acf8dbaefa28db816298d8f56188d727b728d65b9ac8d56a4cc8d52ccc88d3586148d270bf78d1a763d8d017b2f8ce099228c818bf68c7be2598c6ebefb8c090842
  | 7, 22 => 0x98c947bf98c849e198b9409598ad5de29896eabb9865ea93985a8fe9983eb6c5983248c89830ec04980dd3e097ff04e097f2895297df6cdd97dd6b9197cdff8a97c8e5b397c369a497aac7c0978ff37d977c73e19741f9a6972bde07972b607f96b625ee96a57f2f96a3f34e969b6ec69675e2299674144d96650ca8960c66c795fd9b1f95dc0ed59577c3e5956a62ed956330bf955333279540593b953c90a0953c6e0f9516d1ff95154084950e79f3950242da94e69d4894ab315094736d3a946fa7f89458481c944c8f2094371dfb94187dcd93f12c6893f0cb6193e0fba2938ed1d39349ce3493331dd1930c1a159307772792c4f0f892b4d4b192ac6149
  | 7, 23 => 0x9f1871a09f145bec9f118eab9ef14d789eea14b19edce2699ecd97fe9e9e4f749e561f909e15b6669e0515459df689a89dee32299ded93189de8152e9de028d19dc4c6e69d96a9699d94a5c59d7e1d789d53653d9d4a6c7b9d2829629d2224999ced26d59ce221439ce12fcc9ccd9e549cc6b84c9cc4744e9cc374ae9c853a7d9c51a3fe9c4635f19bf277de9bc9c8fc9b7a6ec59b70f22f9b5e11429b197d309ac5c8499ab296099aa0a3eb9a8b9ee29a8728319a64b7cc99fc5bc399fba19499f04a6f99edbb7e99e0c6f999dd818799da05f0999f5e02998543e59982f2ab998179b9996be5b7995519c7994eea2a99462b359936eaaa992c12a69922d427
  | 7, 24 => 0xa56e0c31a51dde4ea4efdc20a4b60109a4b579e2a4b453cca4b36a6ea49ab449a4914d9ba45af93da454fea2a413c136a3ef79e7a3e26fafa368bb6ba3612c93a33184baa32e4069a325bec2a32096c4a315f159a2f786d5a2ee85f0a2d580c4a2c587a2a2bda107a2b95169a2aa1c24a28791a2a27a472ea27953d5a275b10ea26708c6a2504b30a237b8afa2334e96a230d002a213d2faa2016fd1a1fd1d7fa1ecc4e7a1c86e9ea1b73b4ca17aeb8ea1672a9aa13a1999a107e982a0e64c63a0e2e2a5a0ca479ea0c4a6cfa0b342f4a0aefadea086dbdba02807cba003c07c9fc32e599fb9896d9fb0e8959f5484539f4c9b4d9f445fe09f40d0259f40a59e
  | 7, 25 => 0xadbabcccad50bed1ad2cf727ad24d484ad127622ac6c8812ac1ff83aac1c9e3aabfc4fadabf6549babf3dc45ab61788cab56b033ab533305ab454050ab34297baa8807e8aa00c500a9e88ac9a9c5776ea9aa6ea6a9a62915a9a18627a99cab36a98d55bea97e20e0a969a1d7a9473fb0a9449654a8ef159ba8b2f9c6a8ad5d86a8a717cca83b9b56a831d6c6a80e6a8aa807551da804b691a80296f2a7c4004ea7ab5e6aa7a91bb6a79ea991a78bd41ba75f0187a755d6c8a73e7a72a6f9f536a6e24399a6e21c35a6d9d031a6d23fe5a6ba0801a694468fa6396b57a6150b95a6020892a5f1b7c7a5d95f22a5a19c53a5a0cc22a58de344a579fc69a57062d6
  | 7, 26 => 0xb3b790d1b3615974b32d26b8b3238466b31e93e0b3132fe9b3053e76b2fb804bb2d2a895b2cbefbab2a923ceb29df739b27373cbb2679f70b260e017b24380dcb229b465b2211ee0b1d31fe1b1c5136bb1b67992b15abf1ab145c7aab13a044eb12f0aafb11060afb0cadd84b0a8fd11b0966ac3b093702bb0877285b07c2140b0754439b0709e84b067f670b064fe71b0587ee7b02e3511b0152417b00b583fb008f669afeec8bdafa641c8afa2aebaaf30f9bbaf16f90eaf0d859baf096332af066763af00560baee6ef2aaee0bd9eaec28149aec1be13aebe7fa8ae9efc37ae913225ae5d78a4ae5b2fc7ae29d97bae2341a8ae0e75eaadcde8e2adc69a2c
  | 7, 27 => 0xbb756663bb328e9cbb2e414dbb2332c0bb023702bafccd0bbaf15190ba7df710ba6cd86aba50e102b9f9bd52b9c84f69b9bfcdc2b99dd1beb99d41e0b9687df2b9235a3eb91442bfb91362d5b89e680db886d3e7b878a48ab8698cdcb80fde97b7f8194eb7e5d99eb7dc22ffb7d6935eb7ce0de8b7c296d6b7bdd87db7ac6d7eb7a0b67ab7966a5cb794ab4fb7844c49b757c564b7406d62b719beadb718e023b70202f1b6e739b6b6dc20c1b686afd0b660bd7eb64c9982b5fe3a1fb5f5dd86b5c1d7e5b5bfb02fb5ad9831b5a232fdb56ee0edb5561afbb53c767bb4fe2a63b4e51104b49a0e12b487dd25b482242eb47c2717b41f8852b400dd82b3c23862
  | 7, 28 => 0xc1a34b96c1768a8fc1749118c169c106c15b09bfc15153bac1388d55c1304a9bc117059bc0fe1394c0f4b4c8c0d63e63c09d51c4c099a1b8c09737d8c0923026c09005aac07d355dc06aba87c034e671c018794dc0151dc7bff6e65cbfd76168bfd299adbfa47a7bbf835297bf7917ebbf4a0935bf29327dbf178fb8bf0641abbeefc134bee9174fbee785d4bedd8102bec317f3be72d990be62972abe5e0f4ebe410ebebe30fe2abe2954d9be1ee663be17aa60bddf7feebdd9f0aabdb5618cbd874c2abd51d8f9bd44bb7ebd2d5bebbd0f13a9bcfab8c2bccc1210bc9c1792bc945b81bc431250bc3adb22bc29645cbc08f2dabbb7ed4ebb8345b0bb7ac992
  | 7, 29 => 0xc84b4b6dc8236ac0c7e7166ec7e67733c7c9fb01c7be6f27c79541f9c77e78e9c76c2398c74c02c8c74161c7c7163040c6f9e5f1c6f4501dc6d63d5dc6af3317c694bc29c6835d3ec665be41c664d5a7c645b7ffc627f269c6145cc7c5fed0c9c5c26e8fc5b45216c58dbcbec546c32ac52bc96cc50a6b6fc4f84c6cc4c73fc7c4a99028c4a884eac49ac0acc49030a6c48cf1c7c475cca8c3dd556bc3d73c5ec3d3b0b0c3c3bfa6c3932303c3806a2dc37a7f4cc3608e1ac3460ae0c3426f22c31a2909c3146515c2d4d0bac2cc6b1fc2ae5d0ec29b8d0fc28143c5c2740a75c264354dc25456e4c2441786c23f8633c209c6b1c1fc530bc1ed4205c1e82bb4
  | 7, 30 => 0xce632dd4ce5bec60ce5577bfce3c1774ce2eba4fce283e87ce101565ce0e6bc9cdfe6ef3cdf50d9bcdb00842cda08527cd9bb68bcd88ce14cd6465cecd25d0b3ccfb9dd8cce3b7cdcca27eb1cc8fe657cc84d5d5cc6fda86cc660edccc4c9188cc4a8bf5cc4806fecc3704d8cc1dede3cc191b61cc038f84cbd25794cbce2562cbb340b7cb9f5fcdcb9c181ccb83cb03cb5ee674cb52be74cb472d95cb2bf6b4cafdf48ecaf006d2ca9aec82ca84c866ca81c072ca807594ca486b27ca3e2618c9f8e404c9f76f97c9c10e75c9a49cd1c99ff9e3c95b70ffc940e495c9217674c91eb699c914ea19c914aeeac8ed8957c8dd8fdcc8ae8308c878ab32c85219b6
  | 7, 31 => 0xd4c363d9d4c288b6d4b8f563d4a54406d48097ead47fde28d45d56acd4428cafd41c57dfd406ff51d3ddac37d3d30a50d3c76aebd3733c95d34b5174d32d69c5d3209e0fd31e7778d30fa2cad301ee4ad2a192b0d292defad227d0dfd21fd14dd20f7563d2049913d2041c16d1fc2969d1dc45c2d1bef383d1b8e328d1accc88d14d9c32d14adb21d143eee4d12af6c1d0e83176d0e580fdd0d9ea8bd0c1ca69d094de7fd092f511d068ef5dd06139a9d056d344d02d9e58d021a31fcfe750e5cfe2d5f4cfde2d16cf9efa22cf8b1938cf6a0422cf4ef02dcf493966cf389598cf23e95fcf11b43bceee8233ceee3ab1cee25172ce920f08ce8044bace70a25e
  | 7, 32 => 0xdb520c79db4d72b0db439f28db21bf05daf0ca65dada7946dac2933bdabc7da3da9aa442da6b2e4eda5dcea6da3f54eada2ac437da262d0dda164b2fda148e4cd9c6c325d9be4c8bd9be417ed9a5a933d9790404d95092a7d9471428d92316b6d911d691d8de2686d8ddec04d8d337ded8a4c396d88547a3d83f2a00d805285bd7fe4687d7e2e016d7d07c6ad7d05f1ad7c84f3bd7c48194d7982294d79210b4d77c632cd75102c1d7223d90d70510fad7036f12d700d412d6fed8f2d6fdf6fbd6f030aad6e5fc65d6c0e093d6b3e7b9d6b2884dd6a63de8d69a8e23d67c2134d5d29320d5c67f50d5c3417dd5989859d55ffae3d51003bfd4f1d7efd4e5b004
  | 7, 33 => 0xe1d770a5e1cdf40fe1b7f3d9e1b05d1ae1612acbe1502ff0e130fc0ce112b2b2e0cba38ae0b39e94e0b089a5e0a96b6de0a8c6b8e05136ebe034362fe02e3502e0135864dfdaf395dfaef919df8a0190df7685d3df483b86df1c9502df0473f0decf1f06deb75654deb2374ede89844fde650b96de5c830ade4f8b32de2f50f9de2b0e55de2b016ade18f955ddf552a8ddd3702fddcbe2d6dd65a083dd4fba3fdd4c2581dd4a0d0fdd3e030bdd35d13fdd2e4f6add2ac9d3dd1e79d1dd197fdedcc7e529dcbef149dc8071b1dc394ededc31bf37dc16c2a3dc1207fddbd0450fdbb76dccdbb6610adb903236db8b2e63db8adf7cdb7dca1fdb6f0bffdb5b67c9
  | 7, 34 => 0xe88e7065e8590283e846db88e80046dee7e48456e7dcf56be7c5183ee7c505c1e7bf4996e7b775d3e795a6cce7794f11e76204e2e73c319de7296a62e7241e49e714a3fce6f7833ee6ada6d3e63fa176e6358ec1e62e039be6252838e61a2343e5ec626be5e3e6fee5e39af9e5d9e4f4e550acd1e52c1e08e4fb3a35e4d02ac2e4a6f8a6e4a5dab0e4a2b6fae49fce3fe477f0a1e4710c87e46db414e42d0bb5e3ff11cfe3c0f2dfe3b4a102e37e2444e376a84ee369e582e355825be34ba92de33c8db1e32e736ce310e244e2fd379ae2f3d9bce2e6a088e2c48b72e2b55fe4e28195cae2708e5ae2663195e2413ca7e2396ecde21e5bb5e1ebb5c1e1e10c13
  | 7, 35 => 0xedb21db2ed9d638eed9805fbed90eb95ed3c6e85ed31c9faed278ff1ed1faf0ced163034ecfaf159eceecbe6eccb2e73ecad8a08eca0946cec81e83bec755780ec72472eec6faf52ec5a1977ec470061ec104efeec0aed54ebfdce02ebbd6d80ebb16bb1eb90c8e0eb8ac25beb7e71a9eb775c3ceb567721eb4dbe4deb34076deb1b6589eb0c6b65eb07534ceae156a1eab666dfeaaec8d4eaa90dfdea99603eea8d4603ea533049ea4affc9ea19f8d5ea0e5c00e9f961ade9eae718e9e1f430e9df42dfe9cf5464e9c09950e9be2e73e9a1bd14e95bb665e93c663ce937af59e90ccd44e90926c4e9083322e8e6f3a0e8d2b2eee8bbe42de890b462e8905076
  | 7, 36 => 0xf4a1a131f46997c9f443d3d5f42feaf6f42da25ff421b0e4f41c43c2f3fa70b7f3f779a4f3c5dea7f3c4d8d3f36ae2acf3469893f32bc0e6f31178eef308299af2fc8deef2b6f337f2ac16fdf2705d2af267c4f5f2609ec6f2517cccf235c6dff22a4136f21ef25ff210740ef20de91ff1ce1decf18b7772f16a2fa6f13d0ffbf12a5b12f1246e03f0fe9daef0fe6ae1f0df3eb4f0d3a906f0987dbdf057ae7bf044318bf03b2628f00ffb84efb89d4bef2fe681eef68c10eed17fabeeca0b42eec8132aeebc54dcee9a823fee907e9aee7c0b8aee6fbd74ee6f161aee6a6e1aee5619e6ee392d76ee2d2e0bee1d5a03ee0986cdedec4de4ede6cd2fedde9266
  | 7, 37 => 0xf9b57a17f97b95c0f96c79b3f9384603f9123a1cf904ca64f8e581e6f8d34998f8c26b80f88ebb96f84beeecf81222f0f81179def806af16f7fb39cbf7f92512f7e8bc09f7dd9d33f7d6bc27f7d0ff4bf7b96f4cf7969650f7931084f7846e2cf7762b74f7629b8cf74f92c7f72aa682f72148a4f71fafe4f7152613f6f3e305f6ed5d31f6d68f3cf6c9c562f6b0fc09f699b8dcf66b876af65d537bf6524db1f64bca9df6302e63f6192aedf5f98e3cf5d7a68ff5c1b539f5ad4a7ff59e82f0f580c048f57ddcacf53b00eaf5385c8cf52680b1f5219738f5192d8ef51910f9f4f9c87bf4ebf8fff4ea5719f4cca799f4be0e55f4b7691ff4ac5ac6f4aa3459
  | 7, 38 => 0xffd6753cffd1be59ffb3196fffad6cd5ffa41e88ff97b5a7ff91aac7ff871c72ff812e7dff795b9fff50b6a9ff34c234ff1ae98fff05981efee8fafdfe9f6d7efe9172d3fe8f7e6dfe8b793afe86bbd7fe71171cfe6b9d17fe5d3077fe33227cfe2dc4b5fe0fddb2fdfdb85afddf2910fdd6409dfdaba7f0fd76c08dfd27e69afd0d48fffcf0ae5afca84280fc86716bfc7045fcfc19eb1bfc0e6f2cfc05a016fc03f1bafbfd3349fbeabbd1fbe494fefb91756afb8da234fb7b199cfb721bccfb4212e4fb2a6f6efb21a004fac1f39cfa97aaecfa8aa873fa4f11ecfa130208f9eb7dc2f9eaf6f1f9d5aa70f9bac23c
  | 8, 0 => 0x189f9fb91847f33d18472a3e17ff4bcf176dc61a1704c93f16e3d3db168aa1d4167dd172163e11fc16146e5d151c1d8c14b69fc914552334136559721282a6a51259b518122c844c117f857511005d5b10f7e9f310333ffc10124d650fae88920eb8ce0b0eaa8def0d95df7a0ce4034d0cd76b2b0cc835e60c976d970c32d1cb0c144c070b0466250b00fc670acd14a00a675eb30a2ba6ea0a1b2f5909c074d0099997f408ebb1c008743952083a517307fe4293074730140746432407003b0506a3543f065255c90626bff104eb14c4045c266a0419bb5603bd77c4032db16d02db0ed302ba284d025cd0870232b861022beda201b929740197615b0093fbeb
  | 8, 1 => 0x2f8e8f4d2f16662e2ec7a9ea2eb006fc2e6398882e556bec2e42e6322df1ca722d3138ba2cea84e12ce688d82c7270a62c3f529e2c0645762bfa44df2bda88122b82c1162a2e7ee62a2246d82986f63b297d23b629767f7728f9a021288b4b63285c4d582817c8872792c85a2649f7a9262de707260e095925d2ef0025a15f722592e8422559cd312550a85e23bbeb8023758aa423317c9722fef3182295353b222df8592215779e20c4dc7f207ed7402013f7481f88973d1f45f88c1f2e6b4f1f019f701ebeac0d1e6170631e52c7bc1e151ad01de052241c8d9c291c4e11bd1c2bb17b1c040c071b73b20c1b5222fe1b0674a31a86103219bbc92a18dfd7d5
  | 8, 2 => 0x48097d0047f781f8478cc9ec478c1c82476a3f43473799a046fa79ff45b7ac42456958aa4561b8ea453fd8c7448962ae448948104425aaaf4425a29c43d1633f432ff05341e668fd41b5516f40a4db7140108e773f57ed133f38e3843ee7f0a23e7b706e3e60a6713dd5d5d53d8e844e3bdcb0373ba9610e3b1014283b0050263adfe42b3a7958593a74ed063a547b8439d4951e392fcdfd390c5473388d7388386ffe9837f559d337c9c3fb375eeb7f36c0987336b51586367e2d8c35ec3f2435d517253597f577359595c535654757352a274334b10636333a656532276d6f320dc10c316f6e00316a1c8a3150c7203117ffb330e024163083d803302e58b2
  | 8, 3 => 0x5ce9d39f5cd50cf95cb83a9f5c9b13dc5c52e66b5b600a505b4f34d05ab09c6d5a8553de5a6b723f5a624b4d59ec566d59d6b70d5935cc6458e62cec575d5f3b573dc8ce56d868085657a5ce562e68c0561be7c455db8742559c8b6b556af7f0554c4e0754ff706354a1f7225485769453dc483552f0ccb052ae6a385267e08951b779945182bcc051692fb450d16f5950cabd5150383d05500a7c2d4ff0798d4f8f778e4e740afd4dd2bac44dceb5854d9e35834d94c2104d7209674d5d3ce54d5aa7734d16b6164bec0dd14bce76dc4b7151294b6e49b24ab951ba4a3775da49ea2e48494e9f8249228db248d0511048a7cd49486da4f448491b2c4820d57c
  | 8, 4 => 0x7296cfd0724c04e871d28de97192213d71774990706a7b097015d47b6ffe420e6f1a31866eb4dbaa6eb272ec6ea6f1676ea337256d9e86056d591b2f6cb5f6c46c84b6206bf77f8e6bb0e3bb6b7d52a46b6b37b66af912b26a9de1476952dbf66937f4896901ef8968fd90c168581990681bd21c67fe6b8d67a8b2e96794da4f677bd41a6764cc5166dbd92066b9846366a48b2d65602ca664b5c4ae64af2ede63b0c5166399af826358f8d962f3cb2a62f1635a62eb56e9626a08ae61f6d27b615360ba6148c044613f626661333fd560d3977e60a332d4607067736069e45f5fbc9cb25f9bb89a5f8e45915dd0ddaa5d49daa85d1aa7b05d18de3b5d0d2eb2
  | 8, 5 => 0x8b8403d48afc93f58aa148af8a4c0e6f89f2990089c516a2893a99918900634588436add87fc56a687f969cd87db361187cc1e638779f4948773058486f73cd686a2fee98649cb3d860e11c385c9ebd58560cba684f8c50f846ad76e82b4482a828abfd28267cffd825e11d281a612638166f3aa813c9c5981327b988114682b80a85931809f3ad67fbb106e7f7a16fb7f0040ef7e798a957e6bf4b97e68f8ea7ded13067dd934ea7ceaf6287cd795147ca2dc937c4941047bc249377ab941ba7a6dfe717a5ce089796e05217907f024790417ae77c71e6a7644adbc75baee187597748e7521ca9874dea68b74193d4e7415fbf573f3df2273bd8ac473b2ed3b
  | 8, 6 => 0x9d70fd509d579f229d2056ae9d0e3bc09c4649549c32e4659bf98d4b9baf230f9b96812b9b7bace89ad42e429ab0d7649a279d929a18b1df9a14dea999d4fac399028b6a98d28261987edd2a98402163976f412f9715f80b96f7d38096b0aa6396953ee59675e229965df89c96463848962178ce958a83f0956162509559afdf94f30c4394f2c3df94af5773948e5af39429d14e93c8e8e9933170ce92f7f3849244fcf89211a0f591f21f2191be052b91a6a90d91a3cf94913ebca490cc528d906768508ffdc2928ff4c1ad8f398a538f0269148eeb73318ee158488e8bc4048e7a213f8e68d3328e3e17e68dc528b18dc2da5e8cf552d48cb46a808be0b38a
  | 8, 7 => 0xb2cc7709b2ae3ab4b249320fb1f5493fb1c5136bb1a04c49b119547cb0a11c10b048aadfaf7dae82af6e2900adec450ead91e280ad8864a1ad654d41ad362381ad1e29afad1063e5acf8079cac90fad9ab8ee0b2ab757b7bab07e8e5aacdd5a0aac75e20aabdf950aa2524c2a9fc5ab6a991ac02a98d55bea96a2274a8db958ba881054fa840b80da70cbe18a6ce54d5a6660099a6616a79a652c231a623721aa525d304a4a6f237a4980c50a4729546a41ffa6aa3403dbea3352547a31a4d9aa2d5ce1ca27d0eeaa18262d4a140e4c9a10dde04a0c242fba0bce93ea0b02db9a024cf9d9fd4a8919eb181b49e40400b9e3f26d19dc5bf5b9d914bd69d76da41
  | 8, 8 => 0xc696104dc67d9e7dc663b264c64feeb8c61840b2c5dade93c5ce18f1c52446c0c50b6418c50964ebc4e06e33c47bbf15c4573e7ec4209fdcc40cc5e0c40432b8c39033e6c346d39ec2cd7433c26dc188c24e5095c1730595c08e773bbf6b07b4bef2f018beb30845bdee6d33bd9a7622bd8fbf92bd677566bc8a2178bc444cb9bba991e8bb868077bb8064babb24246ab9e9f38ab9e66ee7b9ad9150b96c4a99b941d466b931e5ebb91cf89eb8ee932ab7dd4a99b7890a8bb74461d5b6e739b6b686afd0b65f2d36b62f3a47b5bed94cb5a232fdb59f567bb5467885b5462c80b41e11fcb3da8228b38f9d3cb351a39eb31c75bfb302b279b2e6fa18b2d2a895
  | 8, 9 => 0xdde57a71dd9eb97add0ed021dc70d9aadbd7bb68dbb03affdae2c09ddaa39f4bda9e41b8da85ff2ada67da9fda2ac12ed9f1bf8ed9d16a30d9321f3bd8d1696fd8ae4221d890fd71d83a6b14d8105caed7a9a9e7d7855a6cd6fe3960d68d4c1bd5c7ff2dd54d1745d516b02cd4a2c0a5d4195d03d41957c3d30fa2cad2fb19d7d2ce0addd2b0e20ed247a5cbd227d0dfd21a73bad1ea285ed19d980dd1509890d12e4a90d0708f40d04c9cf6cf87d187cee9adf9cedbed26cec95c87cd9c9155cd90563ccd62a01fcd398535cd0e3977ccc94947cbec4a2acb3f2cf9caf033bbcad21e93ca61fb61c9e8970cc853ae6dc8478375c83842efc818e633c747390f
  | 8, 10 => 0xf7569c17f7338794f6e84759f6ac8fc7f615faa1f60a5262f4bf6271f42feaf6f3f1549ff2b5c4adf2b164faf27c3805f224e6e1f218e776f209136ef1f54038f1d2869af1ca4bd1f101e99ff0c4d02ef09c931ef05b68bdef579724ee75cb34ee11b441edfa156bedd6a083ed2368c4ecf4e02fecbe6c59ec619020ebc455dfebb0bf2ceb8cf794eb4dbe4dea102889e99680b0e98930bce88a3dc0e818c520e7d23e51e6fc9bafe6b044dde65c47c5e6557e46e649d77ce60a1520e58e05efe4e58491e4a5b683e31f66aae2bad871e2ae9235e27ba15be2413ca7e1f4a98ee1c61fb0e135c67ae0027c0edf7beba1df7698e7df3e3115df2b68abddf97ec1
  | 8, 11 => 0xfffa2897ffda6a15fea2cd51fe7661defe6c4d51fe264b1efcc79f3cfbf60d31fbe4de7dfbd52950fb0b694ffac139c4fa9cb574fa94420cfa5740d5fa378408f9b50ac6f9123a1cf904ca64f8e4240cf7ac190e
  | 9, 0 => 0xf261849feb4dbe4de6675ac6e5e062f9e1e5382cdb956352d5895178d0f9f2e2c9b9d25cc6b92d9ec17b78fdb77b56a7a17d05419c2bdace91b0e21c8ae2f641894c85118649cb3d8591cbce826544007a30672770706f8b64559dca6106611b5e4e04b856dc861b0617a70d00b358a7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2a4201c6020061095038c0800ca19201181000000540a203000004a004406000000000000800c019207180800980540e301001080501c6020036016300c08000000000001800002000620300000000802000005484038c0bb26402c64a01270150180e4010a9084001c8021e26015039007b06082c60201264980540e401ec1820b1808029816015039004000000000000764c0058c14020000000004201d920016205007b26002c60a00970980540e401000000000c201d932016325005084c02a07200f648005881402
  | 1 => 0xaa0101460200068c0028c040000080011018018425402301001024001c6040052140314c0400421a801180800952500e302001900b1926040032084008c04002a980051810000015080203001084001c60200304c0018c04002c02a07180800840080a302000000b1004060036002028c04004218040180800843000e301001086a0146020021014028c08000008005101800c8500c9302002326a0146020021094300c0400ca98040180800593500a302001820b180602000080a038c08006c02c60180800952500e301
  | 2 => 0x1800501c60400000d402880800ca18a051808005935002301000004201440600654c0038c080003014071808001a35002302000324a01c60400610c9008c08004202c60180800000080620300192641806020061081008c0800ca10203180800950280e302003006480c6020006940314c04004c82a071810001a0540e30200000010144060030094018c080000100201018009935002302000b20b192602000008120080c000010840101800000000a10300310628046020006940324c040060908601808000015402203
  | 3 => 0x190a01926020032084038c04002c9a8051808001a3000a302000000010a200001640a038c08002c82c601810019432402301001800b1826020032084008c08002a81407181000590500a3020002a0301c60400000d4008804004a908011808000051081203001826000c6040016015038c08006c00405181000843008030200108a019260200210c0038c0800001080110180084250c0302001b00a81c604000540a038c0400ca08205180801803140e301001322a81c60400300d4008c0400000aa05101800d535002301
  | 4 => 0x30864804602000540a038c0800c2102011808018035485301003282081460400054c0038c0400c018a071810000025006203001804a00c60200300d4008c08004c9a801180801803240e302001302081c6020021002038c040000082011018005935002302003286480c602000008520080c004090007180801842540e301000320b182604000180a038c08002a98005180800980180e302000040301c6020021002028c0400ca10203181000c00180e302002326a0046020021014028c04004a8040718100059058c9302
  | 5 => 0x1800301460200600d5214c08004c0aa60180800153000e3020002a0a01c6040026041038c08000010a051018019432406302000b20a01460200650c5008c04006499001180800000180a2030032a4001c604000008002880c000100c07181001883140e301000b20501c602000000000840c006001407180800c0058c1302001b00101c6020015402028c08008c9a801181000842000e302001080501c6040025484008c08000a80407180800550080e30200108600146020026015038c08004228064981000192500e301
  | 6 => 0x320b1926020026416314c04000002805101801803240a3020012a4a0046020021015038c0800609086018100098104c0301003086481c6020016415038c0800c210207180800c00180a30200000000000020000894018c04004c0aa60181000150180e301003084a9806020016415038c0400001a801101000c8210c0301000002a90040600650c5008c08006499001181001883140e302001900b19260200654c0038c04004c82c6018100000050062030030064814602000004120080c0042100011808000050085203
  | 7 => 0x1b00101c60400068c0018c0400c21926018080184204c0301000320b18a60200304c0028c08000008205101800d8008063010032a6401c6040020016204c08006a98040180800990584130100310629806040065402038c040064108071810005905881302000320b19260400650c1008c04004210001181000840080e302001320b18a60400304c0028c04004a9280118100098104c0302003086481c6040020016204c0400c210207181000990540e301000044a00c60400620c5300c0400c212a601810005905881301
  | 8 => 0x288a019260400254c0038c08006410860181000d80540e301000004088040600600c5028c08000a8aa07181000952100e301000346000c6040000806028c0400c21926018100184204c0302000320b18a6040005402038c0800a228064980800d80080630200000201004060005480038c04006a98040181000843000a3020002a4a81c6040061095008c08004c82c20981000150500e301003006281460200068d4008c0400ca80407181000020280e301000320b18260200650c1008c08004a80c071810001a0540e301
  | 9 => 0xa0192402000000a038804000010805100800000000610300328628146040021016300c08006499060181001803240630200034a018a6040021015038c0400c418a011810001a500c930200290a018a60400210d4008c08006002807181000843500a3020032a601006040030416300c08004c08201181000002140220300132601006040025494300c08006a9a801181000553000e3020012a4201c6040026041008c04000010242101800980180e301000040301460400264c0200c04006000c0718080095250c0301
  | 10 => 0x6098040400000d51048040000000400818000000085103000006000c404000000a038808000010a01100800002100e201000006098040200000020388080000108601008000035041201000000101c402000008400880800001926410100000058c0202000002a81c40400000c0038808000002a071008000032484202000006480c40400000161048080000280629008000030484202000000a81c40400000c53008040000190421008000030002202000000100c404000008120080800001aa40900800001540e201
  | 11 => 0x4a082404000000020440c00001024210080000500c92020000001014402000014420480400000aa05101000003140a202000006000c40200000c0028804000012a0710100000250c0202000000301c404000004102880400001800710080000510c920100000030144040000016300804000018040101000002000e201000000008220600000c932080400000002008180000210c0202000000b1824020000094018808000010807101000000080a202000006481c40400000c500880400001a84090100000154c0202
  | 12 => 0x4a882402000014831480800001aa20901000002500e201000006a90240400000c0028808000010a071008000000084103000004a08240200000840088040000028051008000030484201000004210040400000c9200804000019007100800002040a202000002a80440200000c9038804000012a60101000002048020100000628144020000006028804000019260100800003200220200000a418a4020000141320808000000c07100800001540a20100000421004020000140314808000012a011008000030002201
  | 13 => 0x40004406000004110080c0000192421008000032002201000006080c40200000d5200804000018040100800003500a201000004081c40200000953008040000128601008000035402201000006498040400000810088080000100071010000000806201000004a00c4020000095008808000008260101000001500a203000006480c4020000016104804000010a07101000002040620300000a21024040000141320804000012801100800003140220200000608144020000041028808000008201100800003040e201
  | 14 => 0xb18a4040000014038804000010a6010100000214402030000040804402000008101880800001904210100000214c0201000006480440400000c100880800001906010080000058c5201000006a900404000008103880800000820710080000058c9202000006a804404000001402880800001020510080000154c0201000004080c40200000800088040000100011010000035485201000004a01c4040000084028808000010201101800003240a202000006081440400000951048080000182011008000010402202
  | 15 => 0x2080c40600000c1018808000010a01101000003548520200000629804040000094008808000012a01101800003040e202000000b10240200000c8300808000010205101800002048420200000a21924040000016324804000002c40901000003140e202000002a004406000001403880800001026010100000104c0201000006480440200000c8038808000010a421018000035041202000006281c40200000d4204804000012a07100800001040e202000000b18240400000c90288040000102601008000015402202
  | 16 => 0x640810000000041102000000018220200000003204040000000420810000000081101000000000c20200000000084080000000400808000000006102000000018020200000003244040000000208808000000080102000000018a202000000003840800000004088100000000c91020000000014204000000021040400000000108080000000c510200000000142020000000304408000000042880800000000e101000000010a20400000003004080000192401010000021406203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1811008100400f03c0b0380e0300d0300902c07014030280a0240801c0601005010030040200400
  | 6, 0 => 0xa8290541f06c2809c260942404c2300c12088210800707c1e0741c06c1a0641805c160541404c12
  | 6, 1 => 0x243d0f0030ec3a05039078380dc150d8150d4130d00904c3304c320c4300bc2e0602d04c2c0702b
  | 6, 2 => 0x1245515053148511401c1184f1383d1344c12c181284912047118451104310807024411003f0f807
  | 6, 3 => 0x60451901c0701318c3804c62068611801317c5e174451701507c5001c5b168591345804c5702456
  | 6, 4 => 0x1c41f00c701bc311a4661b8181b4541b0611ac1c1a81a110451a4090cc131186819c311981419418
  | 6, 5 => 0xc480198751fc7e00c7304c7d1f0091ec1f1e84504c7906c091e077070311d8661d4741cc1a1c821
  | 6, 6 => 0x25093248912408f2388d2308b0540904c8a224092048804c0721c862145a00c1c2101420c8202481
  | 6, 7 => 0x28ca2024310f466284732809f1b89e2749c26c0304c0320c3400c9a264140509825c2e2580325413
  | 6, 8 => 0x2b80704c1312c262381305440294a410013080ad2b0ab0c407198732a8a92a0a7298071b89e294a4
  | 6, 9 => 0x1a43e2881500cb9068b800cb7114b60d809024b501c8e2d01c0c8b32c8b10c45b2c02e0b4af0b013
  | 6, 10 => 0x164b2304c026813114452f0bf04cbe04ca21442f0c46602415124bc0bc722f4bc11c1c2ec342e803
  | 6, 11 => 0xc2d3206b04c7a31c69070260c4661942f1e445190c6314c430c6217c15068242c898170c210407
  | 6, 12 => 0x340980240704ccf338cd04c8e1003b330130780301c740fccb1dc133280705cc90707104c2f0c466
  | 6, 13 => 0x374613701a0701336c93368a23648f3600335c15254d600c40354093508e21ca234cd200c952b0d1
  | 6, 14 => 0x2a8ad00c1329c0704cc03384604c6e3040902427248091a815054610dc1c00c8a00c123789c26813
  | 6, 15 => 0x4c3d3948e048b51c4e40a4a2358e32c04612013050af2602938813224a2024ce3847e380df1f415
  | 6, 16 => 0x3acea264c004c072f4223a46e1701b0241201cd304c092c8e80581b04cd62dce7120cd228e62d840
  | 6, 17 => 0x30c242c89506cc03b85b11409184092a4273b44116cec2ac03024960985c024401506e0bc2f2fcc5
  | 6, 18 => 0x24f512ca320c133c81300c1530034054c73902f3d0f30d4613c8831a4073c4093101801cf0114ef
  | 6, 19 => 0x150093ecd23e8953e4c4068ba04c90300f833c1c20c3d2b8b400c093dc3f3d80905c0739034070b1
  | 6, 20 => 0x40c5517c0904c44408db4050020c291b89e21818318d835c953fcfe354150e4fd2406e278833f05e
  | 6, 21 => 0x3350c00d0542c92024c80241b1ec7a2c90a4241b4201f3190141c2f418de4140304c132d0c04107a
  | 6, 22 => 0x278d0388340d0894407e43d0e02409024033810b37c7d0f4d03301300c1b12c5c34c7b434c100c74
  | 6, 23 => 0x3986907c6945d12300ee4581b4546e278c002407024034501344cd00bc491250e07d122c85b4446e
  | 6, 24 => 0x171080241340d1904d1a04c71024ea0891800c8b01c343184b46413170030d00346013168332c8d0
  | 6, 25 => 0x2bc3601cbc340f200c6006c1c024ee04c73474a70602b3e0452600707003050ab0601301c454711b
  | 6, 26 => 0x1852404d233341b4891e1000930121124f53100328cd03c91804d2030013024b747cf400d1e1cc03
  | 6, 27 => 0x512743cfe04c7b0946708cfd2eca901cfc298fb49c07064132c8460b0f830926494e74610339407
  | 6, 28 => 0x1e8153c43a0e46141129208b216c9a4a10304c450cc350c4663400700c030609a3b128090c64202b
  | 6, 29 => 0x340cc1545302413220094ac4f13884070540d12701c0300d2a024433104204c7400c3f2c81341c3c
  | 6, 30 => 0x4b8610612704c341881330071251110245d060b43406b1152700d2d01c090a44501d274b00905418
  | 6, 31 => 0x60a94201f04d0a1c5334c8780683408418118a807ca907018288464c5303fc1304c7b01d2f4582d
  | 6, 32 => 0x224290241f228c404d3a4e4130708606c094e13701c98118824d8031fd354d0450245b1f4aa47027
  | 6, 33 => 0x27c1c2d124275221c8612884b4849a25d1804d200609501c132dd3b0d013100c12bc8d2301818013
  | 6, 34 => 0x32ccb4981e288ae0e44d10118060a0
  | 7, 0 => 0x5453c5414f5394d5314b529495204451c720254651409511430554202403505404fd3e068134f53c
  | 7, 1 => 0x51d504fd3d599655755f5916358961500b45815f579495755c56d5a5655855c13558075555454d52
  | 7, 2 => 0x5d9755d173595694f9725c55d5c16f5b9505b96d5b13e5a96b04d5d5a943535655a564541555a167
  | 7, 3 => 0x5d40957564601565fd7e34d6d5f41c55542110030257b5a57c591705e8075b17b5e9795e1555dd52
  | 7, 4 => 0x59844071880240905409539876195f00d3e5fd855258400c4456c0960d69608c0069810696b56044
  | 7, 5 => 0x5c59000d6563d8e5a0150244402446050076358c5098b628155e18904d4756d47570405095a34c09
  | 7, 6 => 0x5ed47535426140365d7c52c0354d962b81a0241a6555f51c0934d94500155bc145c5935119217991
  | 7, 7 => 0x5355e615826299802409590cd12c5465d9c025565f8d35753c66d7c6680966454068094f00766149
  | 7, 8 => 0x54c03595496856850da05759f6794d539405a5535e582025795619d34c150555a57598515985f01a
  | 7, 9 => 0x501712b95d5bc095693f5393c6115c56d8457da656003525816941c6917b1781368d9a111a264c09
  | 7, 10 => 0x4fd7751cd35d9935d9535dd9a5ad936b0096adaa5fd945241c595825a0ae6a59a111836a1a75994d
  | 7, 11 => 0x51d786cdb25a813069875ec0901d925f1445b8d3609af6c5626c1a4024096bc09025ae02556521ad
  | 7, 12 => 0x2b95d0253f65c076396f55c13024134fd455a415111b55455d55d3e51db46393d61d5c6404602543
  | 7, 13 => 0x2444559935a5655397f00d5d6c003669476ec09575ba2b98c6c1b9659b76e1496dd844f18c055b6
  | 7, 14 => 0x60d9e02545025c1561c06fc1a57566025b6631be574ae5dc15608095bd9a5758f56c726f5bc55d97
  | 7, 15 => 0x244461809575825d96071564711c355d430255605407068ae02414665717099760c096598205558
  | 7, 16 => 0x629826615a6ad760259a5755563c147295d5c96a56971025414fdc95415554dc871d7c509c60253e
  | 7, 17 => 0x5acae01c466e576730b2591cb6913c569cb594341115e025ab61c095f1715fc15610ae6cd5f62014
  | 7, 18 => 0x590b24f9666e1cf068ae6114700d3c50d656617c7397156dcd5217667813554095b979621965a5b2
  | 7, 19 => 0x5dc0902547655876e40974d4200d845555d74945745c6634155ec03611845f57a6d4ae741c65099e
  | 7, 20 => 0x53dc75314257d3e025665cc445697c509af548074f19a60d815fd5d6555850d9157c155fc5e53413
  | 7, 21 => 0x1c155e40975d7e2b9d66800357c0901cb47554d5ddd45a18b025c7625c65cdb057d870259e2b9a3
  | 7, 22 => 0x559bf01d50685567618d32d495cd8c5a45b5e41a4fd5202444110440241354da9678155fc0904c13
  | 7, 23 => 0x34c035258a540ae558037655a6819a54d5d5a80355c7206d4e51d984f96a55965600d35f1d102598
  | 7, 24 => 0x1d3d54d5a5a15c5e4137719f2b8b960c7262d606a4440255851dbe76dda51c445a0f95094d55d3e
  | 7, 25 => 0x34d6802409534137740370c44335471798c05415111a65cd845513c5258c5bc0957c1568dba6699e
  | 7, 26 => 0x55b05a5824f99e1115655dde5b9582b9495e5575fdb42b9bb5319b024720253c0f53f5ac0960dc6
  | 7, 27 => 0x77803025e05601b1c8ae77c3d4f55a12d430255c575625498a2b9cf535590558251dc1728094fc1b
  | 7, 28 => 0x7855a3340904de15d58511013655b45bd89645b0055ae51c09575b65ec4411044111765759767989
  | 7, 29 => 0x795494f9b0559c6790090bde30258501dba5a18c04c136dde204db60555316d790241a57c090bdd9
  | 7, 30 => 0x5c556561d8538090255560962574095554d541bd01d8555d566040754d5f730cd5a5825f93e02596
  | 7, 31 => 0x539520255a79dd65357657599025975355d2b95d6097650c097995d704136601401c15055965a8d3
  | 7, 32 => 0x5d949659b05ed7f610097a5b554d53071c60241556945025ce540095cdc9569cc1c8ae69de802409
  | 7, 33 => 0x24ae4fd8f025cb01d690701a695c96597e5681c764030553e4fd6f651c3111de534090254f5754e
  | 7, 34 => 0x111eb01c0704d827a943631a26281c559765f98a4f04451dde5555f50dc604da65a1cc5b80902444
  | 7, 35 => 0x55c155555375409711777b9475a9525a55b6e17c00de902564260091c9977b4547b015335b873945
  | 7, 36 => 0x4f950635bd7b9835a53c560445a8096615063176024090bd4956d4961d9a538135cd7f1500961153
  | 7, 37 => 0x25e95e57d57550568456797d57409774726c1792b9bd5fdb661d3c2d15d2b9575ac13764144f564
  | 7, 38 => 0x6016601d5d581d15cd4d6d14d1518206d527a5985f0c4559a7335687b13c5758a51def5357e5841a
  | 7, 39 => 0x7756e52409591551c9ee608c266809025535a40934d511c813558725b9f04f9437597c5c54d66997
  | 7, 40 => 0x4d4756d7e679c05adb04f1f2780d361d7b5ec2f5e59a6c164540097c598549cc0540923971559d9
  | 7, 41 => 0x25d904dd7024ae02554054152c96e0258d5d5984f95d79d857c013555c4575ee595966617f56d9c
  | 7, 42 => 0x25845717e7497401c077cc1a4f95d6d9975d9655ccb265d5d661d92b94767809335d22d16e05403
  | 7, 43 => 0x5584b6a9576d0095755d575645357f614035441353809178ae7656a2b844728b4669e600d7502407
  | 7, 44 => 0x784ae6554d070451100961d916c1af731f451c72025430259a0541a6098a5dd5061d85754034f53c
  | 7, 45 => 0x615795d80951d4d560545d9d354c09718d302409789a0539e4335ad01da950d69025de2b97a310cd
  | 7, 46 => 0x5355c5759f2b9940253c7d54f5453f34d7f5357b5dd69574c05cd4400d9e5a4445241c63c13110d3
  | 7, 47 => 0x799525a5d07a81a54c1a75de561dd863044534545416c0258753984591715e596768cd055b1610ae
  | 7, 48 => 0x7481300dc65e41a794c0659a334d49069f056dca5ed470559a12d535354f1c94d00c441799a02546
  | 7, 49 => 0x25d411147300156684b04d765ccd3068090680978181721ae541830256a025cc54d43599ea5ed58
  | 7, 50 => 0x240763db05757c025bb56d692b94a025c65e53f6594e2b93e7a59e111de544095755a5600910176
  | 7, 51 => 0x7895d05557651bc54844515eb6600904d6a51c095adde025cf025737d94e568156e1645e5cf0bd79
  | 7, 52 => 0x79193564095d95d7941a7e5657880951d7157555575985580358c070253c1c9f802407335f702597
  | 7, 53 => 0x5f95d534097181b668b2558726601a5c5da1854e7e9512c9fa00dd1051d96796a7355d51c096c1cd
  | 7, 54 => 0x4f5795c55c0bdec4f54d0255b0255a548615c5c1558096616f5b844574cd5f4090694760d3f79564
  | 7, 55 => 0x5c1fd024cd555845f9680540761dae7f18056c095d56e59044549fb5d8075b9a50687200c156dc13
  | 7, 56 => 0x7c80350d8452cd3539fe661575e56e04d7c025870a571069b85d5841c9515d95d5955a5eddf549d9
  | 7, 57 => 0x1d93069ed5cd5d79c0965967594d3764096bc13111ce34d995b15a5a59e335856e898739465ddfb
  | 7, 58 => 0x76df1025fc535cf025be7ad662b803611c25453d74d6e7a8ae025732b9770a57b56cd333595545eb
  | 7, 59 => 0x51d7902598025cb5ddaf0255204d9001d7254575535e001cae5355d4fd7750d8c101735741b76c13
  | 7, 60 => 0x53d4d00d5d0242f6580900c155d56f3014d5e4093019805585754075f1574f5af01db45380934d50
  | 7, 61 => 0x56da002403538ae574135615d025a35d009025be4fd555656079d68765573340951d696b56b50596
  | 7, 62 => 0x5b4155916551409335805344604d45559f86edee599be53d4d054464f0ae1117b604ae5cd3f60ccd
  | 7, 63 => 0x5e5855413e534132b9565ecd3575ee179f611942611510555c6c550025b97cd8d780151117257593
  | 7, 64 => 0x6be006713e5495378d4d5753d541857d872555837b47204dff6c56e57d5851c987ed7e5f18005558
  | 7, 65 => 0x24096c9a161413574095bc0759844669520257960547721fa574095fd735ed5b0241c575965b809
  | 7, 66 => 0x110072b94d025930555d6596557ccd5b995025bc00c1c055582b8b46497e63dd46380900d4d02576
  | 7, 67 => 0x2b9c11c807670541c95d574095755d581f41c9fe51d7c5995c3118c7417b2d16b50d3c7ddbb5915b
  | 7, 68 => 0x7dd8a51d3c5a1477cd7151c131a5502b813611b37f5ca5c53c4f15f111575a4b25140951d5a5a94d
  | 7, 69 => 0x51da264d6e024446c165024090256e569a55454e7340979413025af51d52685ec5395d5017c1854d
  | 7, 70 => 0x5a0ae628915914d4fde501c09511495ccd37e0095754e574071116750171024035081554d4d66164
  | 7, 71 => 0x3358364c0904d76575645940965d93669820255f6d15a111e14b1e854dfd025ab6a9965740906994
  | 7, 72 => 0x7a40351c096f5565158b12c443340757ddf025e450d6e535857b9ce1c95a0253e5c53e614ae1115a
  | 7, 73 => 0x6e542574ae5ddae5ad50659b87394e5ed7b5dcdd12cae80598069b57807258d6f1257004d5d5458c
  | 7, 74 => 0x124090256c574b25f00755809661517d1466bd6453568024d300dbe57403534d351df27616e0d157
  | 7, 75 => 0x55645357771809535b0024466f1a50715771d5a5356957d9865d676080951d736d4ae2b8442b815
  | 7, 76 => 0x7e94e5ed575a17912dc05bde31116a3341553c1b55d713340976d3f574091a573025847f99d6d98c
  | 7, 77 => 0x53d4e575af5080905413055715e5b0024d30559a34c1a65d552d0ae53c095dc155ed6f
  | 8, 0 => 0x848d381c44844158420f83a048320d4f20c82e0a056098096b8220780a065a6054f16b8120380815
  | 8, 1 => 0x84c098255d0261386e1a84e1984a078561882e020261781a0a0560385a1005610854158121481e13
  | 8, 2 => 0x8319806a130560b80a0b026048261986e154f2098561a8255c8360b4f2052ba1185a0c8420584c09
  | 8, 3 => 0x83a188620786a0b814d38601582e0711212576168416b830448720d808ae0240985a18056032ba19
  | 8, 4 => 0x34e1283a09842070559882e0980a16816138320a662118360a8160d8081585a03866020261b02612
  | 8, 5 => 0x80e1a84607828d38300983a0d8453c026028560b81e1985a078361c8553c0541a84e038760402612
  | 8, 6 => 0x874440260983a198460b85a11054ae810150260980e1634c090553c8720d8240981e1484e0b02613
  | 8, 7 => 0x8381586e16056180261283e0b1121a026168520982e1c0241581203828098301580a040260482e09
  | 8, 8 => 0x260e85809872186601585a0b8160285c1586815870150541586a1c0260e82cae8619881c448760c
  | 8, 9 => 0x80e0f5fa098261406a055f8090260b83d6b8160e812090261385a02836178761681e1381e0886e07
  | 8, 10 => 0x561281e1882604828158760806a0384609824098461d834098761683a07056068360f82c0981e1d
  | 8, 11 => 0x8220685a180561882209858094f20881e13816048461483e0d8120b83a0484a0b1120e80e1b85809
  | 8, 12 => 0x80844024150260b86c098160883a058515d2ba0d026150260b8695d0560f85c1a85a0e80e0f8121c
  | 8, 13 => 0x241584e1682a0e8261b8081a0561c5a61b812078680985a0e5a57e85c09858ae81a0d8701585e08
  | 8, 14 => 0x876148720406a0a06809822078360981c1582609876068559884e0e8461082e080561d80e1483a10
  | 8, 15 => 0x241a81a05026048120b81d7e02609852028240983a1d81a038461284602570d3056188560b85815
  | 8, 16 => 0x34e1584e0f84e1606a1d0560e84e0c8721c0255d83a13808150255c34e0e056198121086a1357216
  | 8, 17 => 0x80809815690561c1120f026128641581cd386e1585d5d83a15808155756982e1086a0e8121a05616
  | 8, 18 => 0x8521386c0980a0a83a0480cd302409024d38320985c1580a0e80a0e84604842088740986e162b815
  | 8, 19 => 0x84a1a85202024d3572158417e82a0c112108220a85e0787604812068481a056108660883c1a05618
  | 8, 20 => 0x8661306a0f0260f5761380a130555d81a0c82e0881a130253c026040260481a194f2120260f80a0e
  | 8, 21 => 0x80a1b2ba1b83208858ae80a1c81a1781e1381e170560b8660c8560b0260e86a1481a130260986c09
  | 8, 22 => 0x1584206852020260e0260b02415862155a55d85809024095ac09
  | 9, 0 => 0x681a34cd3068d30681a0541a34cd30681a068d334c15068d3068d306815054d334c1a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 1000003 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1000003 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1000003 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1000003 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 28 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_624 : ∀ i, 624 ≤ i → i < 631 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 624 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 631 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 z6_576) (range_split z6_592 (range_split z6_608 z6_624))))))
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
private theorem z7_848 : ∀ i, 848 ≤ i → i < 850 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 848 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 850 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)))) (range_split (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736))) (range_split (range_split z7_752 (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848))))))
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
private theorem z8_208 : ∀ i, 208 ≤ i → i < 213 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 208 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 213 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 18 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 18 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (15402545749971460095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 13]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129237__k11_aux

theorem PEqualNP.Outside.V_meta_129237__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15402545749971460095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15402545749971460095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129237__k11_aux.upper, PEqualNP.Outside.V_meta_129237__k11_aux.lower⟩
