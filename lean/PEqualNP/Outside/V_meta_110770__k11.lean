import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110770__k11_aux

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

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfcfcfcfc00000000c0c0000000000000fcfcfcfc00000000c0c0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0f0f0ff000000f000000000000000fff0f0f0ff000000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfefefcfc00000000c0c0000000000000fefefcfc00000000c0c0000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffaf0f0ff000000f000000000000000fffaf0f0ff000000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcfcfcff000000f0c0000000000000fffcfcfcff000000f0c0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffefcfcff000000f0c0000000000000fffefcfcff000000f0c0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_118
def pairsG : List (Nat × Nat) := [(22, 54), (34, 98), (36, 100), (38, 54), (38, 102), (50, 54), (50, 114), (52, 54), (52, 116), (66, 98), (68, 100), (70, 102), (82, 114), (84, 116), (86, 118), (96, 98), (96, 100), (112, 114), (112, 116)]
def r1sG : List Nat := [22, 34, 36, 38, 38, 50, 50, 52, 52, 66, 68, 70, 82, 84, 86, 96, 96, 112, 112]
def r2sG : List Nat := [54, 98, 100, 54, 102, 54, 114, 54, 116, 98, 100, 102, 114, 116, 118, 98, 100, 114, 116]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [123360926655586, 123309353493092]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055005500000000aa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x781fece3c21b6742d3dffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffce3d35b6f56d7dfff56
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(24, 88), (28, 60), (28, 92), (36, 100), (44, 60), (44, 108), (52, 60), (52, 116), (56, 60), (56, 120), (68, 100), (72, 88), (76, 92), (76, 108), (80, 88), (84, 92), (84, 116), (96, 100), (104, 108), (104, 120), (112, 116), (112, 120)]
def r1sG : List Nat := [24, 28, 28, 36, 44, 44, 52, 52, 56, 56, 68, 72, 76, 76, 80, 84, 84, 96, 104, 104, 112, 112]
def r2sG : List Nat := [88, 60, 92, 100, 60, 108, 60, 116, 60, 120, 100, 88, 92, 108, 88, 92, 116, 100, 108, 120, 116, 120]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [83683884950616, 92480112190552]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xae75dcac
  | 4, 0 => 0x248d1b9b
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x444400004444000044440000444400022002200220022002200220022002201111111100000000111111110000000080808080808080808080808080808084400000044000000440000004400000202020200000000020202020000000011111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | 5, 0, 0 => 0x4d585
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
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
  | 0, 0 => 0x31c3c730ecdfe03f806d3f8003070003e3ffc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39dbd7b3eddff27fa5ed7fa8db575c97ebffead
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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

namespace S_119
def pairsG : List (Nat × Nat) := [(22, 54), (23, 55), (34, 98), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (52, 54), (52, 116), (53, 55), (53, 117), (66, 98), (67, 99), (68, 100), (69, 101), (70, 102), (71, 103), (81, 113), (82, 114), (83, 115), (84, 116), (85, 117), (86, 118), (87, 119), (96, 98), (96, 100), (97, 99), (97, 101), (97, 113), (112, 113), (112, 114), (112, 116)]
def r1sG : List Nat := [22, 23, 34, 35, 36, 37, 38, 38, 39, 39, 49, 50, 50, 51, 51, 52, 52, 53, 53, 66, 67, 68, 69, 70, 71, 81, 82, 83, 84, 85, 86, 87, 96, 96, 97, 97, 97, 112, 112, 112]
def r2sG : List Nat := [54, 55, 98, 99, 100, 101, 54, 102, 55, 103, 113, 54, 114, 55, 115, 54, 116, 55, 117, 98, 99, 100, 101, 102, 103, 113, 114, 115, 116, 117, 118, 119, 98, 100, 99, 101, 113, 113, 114, 116]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [58494793572918, 106872329101937, 123309403891042, 106820994676324]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 3
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2801124878bc1730660de5f
  | 6, 0 => 0xeda32f29d3ddc9707acb145464980b295fd6c4a35baae8d34c026c3233cd1623
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000cc00cc00000000aa00aa00aa00aa00aa00aa00aa00aaff00ff000000000000000000000000ff00ff0000000000ff00ff00000000fa000000fa000000fa000000fa0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff00ff0000000000ff00ff0000000000000000ff00ff00ff00ff0000ff000000ff000000ff000000fffa00fa00fa00fa00fa00fa00fa00fa330033003300330033003300330033ff00000000000000ff000000000000ff000000ff000000ff000000ff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x921655827655432105
  | 6, 0, 0 => 0x8216e06d48216649216064216c06482760648b21064826a064821656
  | 7, 0, 0 => 0x4821606
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7bcc1cab56672aff00000000ff0007fffc00fa07e40300f1e783f300cd987bcffffff80000
  | 0, 1 => 0xfff80003000007ffff1f01f803fc1cfbf7e7fbff32678430e00007fc00e0fe07fc03
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x45cd9afbcf3cab56672afffffd56bcffffffffffb0fa07ed438af1e7abf345cd9afbcffffffd56bc
  | 0, 1 => 0x2a9430f01f802bcbefbf7effbba32650430f0fe07fd43f0fe07fd43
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
  | 6, 0 => 0xe1bfe3c066c2c4d160f6a6641c990bba1b195de4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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

namespace S_125
def pairsG : List (Nat × Nat) := [(24, 88), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 100), (37, 101), (44, 60), (44, 108), (45, 61), (45, 109), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (68, 100), (69, 101), (72, 88), (73, 89), (76, 92), (76, 108), (77, 93), (77, 109), (80, 88), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (96, 100), (97, 101), (97, 113), (104, 108), (104, 120), (105, 109), (105, 121), (112, 113), (112, 116), (112, 120)]
def r1sG : List Nat := [24, 25, 28, 28, 29, 29, 36, 37, 44, 44, 45, 45, 49, 52, 52, 53, 53, 56, 56, 57, 57, 68, 69, 72, 73, 76, 76, 77, 77, 80, 81, 81, 84, 84, 85, 85, 96, 97, 97, 104, 104, 105, 105, 112, 112, 112]
def r2sG : List Nat := [88, 89, 60, 92, 61, 93, 100, 101, 60, 108, 61, 109, 113, 60, 116, 61, 117, 60, 120, 61, 121, 100, 101, 88, 89, 92, 108, 93, 109, 88, 89, 113, 92, 116, 93, 117, 100, 101, 113, 108, 120, 109, 121, 113, 116, 120]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [93583935562840, 62867204495420, 84856159361124, 58400102963260, 62901681674300, 83683901793624, 115677113115761, 115642958167140, 93583939026008, 49603875723324, 93703794612337]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 30
  | 6 => 89
  | 7 => 27
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5c663e19
  | 5, 0 => 0xde36fb95c2831b7fbe07c43eb0af349fa663d73c94daab838204512281e3472a77bc938b6831d390620238055dad70ef5da8bbe057394eda5373d80345fb007442bd9aa942aa8f4428f432ed289da8d51f947f891e0a48a61789b94a1430c2400e3729b90bc63bec09f2072808c4fb9603c18ffc00bd1eae
  | 6, 0 => 0x820111d481ab09367fe7a4397df7bdbe7d33b5df765548d27451403e742122b773bf584e715ed5e27151dd3870570ffa6f40ec786bbe56de6b6a8dd4668cf683663b838f5eb15bd05e11e71a5b719aa5530e5373481fe8d645881f9e456ebd224406d36a4141f0963cc3300e3b42634e3a431c3637035b0b34ca3c1f349c0543345f24ad34311f753312b0313178ef1d30aaa9962c07dfb32b192e3429605de028894ab4258868f32253daa820e0c8c41d8ee6f61a3d0cf5176dbcaf13568186101876130e3729b90c33af110a89ffb009dd871f08930b1b06a8ad42062260c705e6eda104fbbe0f04bc618504b6b3e704958a0f03ba8b1f026af8bf00cc62f9
  | 6, 1 => 0xf2f64bf6f23c4207e863d3c4e269e89ce04a872ddad98c86d3aa1b22ce189fc0c917278ec104253fb5cae217b2eef805abcad849ab927ca7aa2f3cf5a250bea39ff5a5989ec75fea968480299596530e8ceefa458be36ea685f13fbb8346cee983381569
  | 7, 0 => 0xf0d71c25ce189fc0c3e03a50bdf27411bcf88b7eaed23dd2ab927ca7a916c3b282fe92577f48a6dc73bf584e7225d74b66f7d17c62c57de85d899d495c5491135588ceb150560ced4962669d459f7b62328aca9e2b929a8120e0c8c41a9e14f319fc30e913fcf83813568186
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888888888888b3220000332200003322000033220000cc00cc00cc00cc00cc00cc00cc00cc000000000333333330000000033333333cc000000cc000000cc000000cc0000032323030000000003232303000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333333330000000000000000
  | 0, 1 => 0xcccccccccccc000000000000000000033333333000000003333333300000000888880808888808088888080888880833330000333300003333000033330000888888880000000088888888000000000330033003300330033003300330033cccc0000cc000000cccc0000cc0000030303030000000003030303000000000
  | 0, 2 => 0xccc8ccc800000000ccc8ccc8000000001010101333333330101010133333333cccc0000cccc0000c0c00000c0c000030303030303030300000000000000000888800008888000088880000888800000333333003333330033333300333333c8c8c8c800000000c8c8c8c8000000033330000000000003333000000000000
  | 0, 3 => 0xc8c8c8c800000000c0c0c0c0000000033333333000000003333000000000000cccc0000cccc000000000000000000000003333000033330000333300003333c0c00000c0c00000c0c00000c0c0000333330303333303000000000000000000000000000000000cccccccccccccccf3323332333233320000000000000000
  | 0, 4 => 0xcccc0000cccc0000cccc00000000000222222002222220022222200222222000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3223322000000003322332200000000cc00cc00cc00cc00cc00cc00000000033333333000000000000000000000000c8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c32323232303030303232323230303030
  | 0, 5 => 0xcc88cc88cc88cc88cc88cc88cc88cc8a22222223333333322222222333333338888cccc8888cccc8888cccc8888cccf2323232323232323232323232323232cc88cc88cc00cc00cc88cc88cc00cc030303030303000003030303030300000ccccccccc0c0c0c0ccccccccc0c0c0c11111111000000001111111100000000
  | 0, 6 => 0xcccccccccccccccccc00cc00cc00cc033003300330033000000000000000000444444444444444444444444444444443030303333333330303030333333333c8c8c8c8c8c8c8c8888888888888888a22222222222222200000000000000008888888888888888cccccccccccccccf0303030202020203030303020202020
  | 0, 7 => 0xc8c88888c8c88888c8c88888c8c8888b3003300330033003300000033000000ccccc0c0ccccc0c0ccccc0c0ccccc0c33333333330033000000000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc30003000300030003000300030003000cccccccccccccccccccccccc000000033333333000000003300330000000000
  | 0, 8 => 0xcccccccc00000000c0c0c0c00000000322232223222322232223222322232220808080808080808080808080808080b3223300332233003322330033223300cc00c000cc00c000cc00c000cc00c0033333333333300003333333333330000cc88cc88cc88cc8800000000000000001010101010101010101010101010101
  | 0, 9 => 0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc80330000003300000033000000330000444444444444444400000000000000030303030303030303030000030300000c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c30303030333333333030303033333333c0c0c0c0c0c0c0c0c000c000c000c0033222222332222223322222233222222
  | 0, 10 => 0x33333333333333333030303030303030cccccccccccccccc888888888888888b3333333222222223333333322222222cccccccccc00cc00cccccccccc00cc032323232222222223232323222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6080804
  | 5, 0, 0 => 0xa2059c00a3830510014705361cd28e06209805323028816a38605026146170a04028c0a04b0051c14a8728a3809324014605220402900a0438f51c0c08d00a3040b14014485101c02860a042005
  | 5, 0, 1 => 0xc8e0c140a8e060530051c1808a00a381810e6947060a94028c48144005200c40700a311810e8947034204028c0a804005181409f00a30291100146050404029e0a0439d5
  | 6, 0, 0 => 0x3860502cc030000302910201400e181528064c0188e181408060038605601c0300323862f0a05800e0a0499c00c0060502b82006003860502b403001c316011401800e18ac28100c0070c0aa8380600a4605101c03001c302815001800e189028100c007270a043806
  | 6, 0, 1 => 0x39e85361c03001c302810ef1800e5e1409c00c0070c76e8380600397860a04030072302810e89800c5e1408400c00605700438060038605021c7b001c144073801800e18dc0876cc0070c5e14080600302880e100300323860502d5800e18143b400c0070c0a203806
  | 6, 0, 2 => 0x108805021c03001c3028b4a01800e181408082c00c8e18143a560038605030003001c0c0870075800e1815f8100c30281101c0227006470c0a05930000302881601400c0a05a8400c0070c0e9450060038603022c03003238603021d800e18f808700c0070506049806
  | 6, 0, 3 => 0x3860510d403001c302ca0e01800e180c09300c006050e9420060038605921c03001c3008b1401800e192028100c00605031c380600386050e9403001c302c60201800e121408700c0070c5e14400600386054b1403001c322050201800e190c08700c0060502100326
  | 6, 0, 4 => 0x382811670030032302810e11800e18043ce00c0070c0a200326006470c0a043b001c302810135800e7a0c08700c0070c0b3038060038603101c03003238605022d800e181658100c0070c0ab0400600302ca0e1003001c143a53801800c201440700c0070c0c140806
  | 6, 0, 5 => 0x70c0b40400600c4c8e18140b001c317811401800e1815aa500c002810e70200600386080e2803001c182810e01800c0a0438400c0070c9e140806
  | 7, 0, 0 => 0x5238605021c038e18ec2810e01c70c0a0439c00e38605022038070038605020193391c302810e01e90e181408700e38605021c01d71c302810e01b3801c302816a01870c0a04d8700e0070c5e1408061c302ac021c038e18140ba0e01e88e181408700e0070c0a203806
  | 7, 0, 1 => 0xe18402810e01c00c0a0438400c0070c0a0438061c302810e9403991c302810e01c00e181408b00c00c8e181408761c302d4021c03c21c302810e01c70c0a0698700e0070c0a1d2806
  | 8, 0, 0 => 0x70c0a043806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x19b3656672c800cc01f903f1e007e783cfc00fffe0003f0000007800fc0000019ffc0003c7987bff3fffffe00000
  | 0, 1 => 0xffff80000003ff0001fffc00033616672cb80fe01ff03f19800066720387fe061f0c0e000007fc0fc0000001efc0
  | 0, 2 => 0x1f80007fff0399fffe6003fe03f800780f000f1e6000000033006640cbfffffe1ffc019800067ff03800001ff000
  | 0, 3 => 0x19800007bf03ff0001ff000e03f800000007f01fe00fc0003c000780f380ffe6000000000007ffffc7efdfe00000
  | 0, 4 => 0xe03f807fc00060cd9199c32ffc38678400c7e0001f9f801e007e783c03ff000000000003f79e7fff866f1e79fffc
  | 0, 5 => 0x1fb37f7e7efc66ffff99cbf1ff37fe67fc866fdf79fffe1f807e7e7efc00f0001effcfffc79fffff399000066340
  | 0, 6 => 0xfffffff83cfc7801f800000e64c9a998d37ffffffe103f19bf7de672c866cd940000019b3657ffffc00c1841eff0
  | 0, 7 => 0x19bf6567f2f87801f9e003fe03ff9ffffffff01f8000001e3c7fffbffc0001e000f3cffffffffff03ff0001e0f00
  | 0, 8 => 0xffc00007bf0066cdf599fbe19830460400878cdf9f9f3f000078783cfffffe01fffff1fb37f00000399020860001
  | 0, 9 => 0x1fbf7fffffff80fe001f000e64c9a80000000f1e61e03c19bf7d87bff000fffe1efff003c79803cf066cd95f9cbf
  | 0, 10 => 0x3fffffe1effcffffffe672cbffcd95ffff2ffc07e7ffffc66cd959fff2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39b3656672cad4deb9fb53f9e15fe7abcfc0056b80002b9415ae7a94fdefa947bffd44afc79afbff3ffffff55aeb
  | 0, 1 => 0xffffffd56bafffa947fffd439b3656672cbd4feb9ff53f39a24166724187a806150c0f53fae7fd4fd2ba146befd4
  | 0, 2 => 0xffea51ffff521056b84002bf53fae7fd4fd2bf1e614ae83133246650c9afa94615ac07bea51efff53d4a801ff514
  | 0, 3 => 0x7bea51efff53ffa947fffd4f53fae5540ac2b014600ac0403c282f94f3ffffff55aeb0000002a9453ffffff55aeb
  | 0, 4 => 0xf53fae7fd4fce4cd9199c32b5038650400efe8945fbf949e15fe7abcffffa94755ac07bff7deffff9eff9e7bfffc
  | 0, 5 => 0xbfb7ff7efefce6dfbd99cbb3bf375e67bc9effdf7bfffebfb7ff7efefd2bf1e6beffcfffe79fffff319204266344
  | 0, 6 => 0xfffffffffffe7857f940a2bc64c9a998d36d45eb94102b7bff7de77be8e6cd95118a239b3656ef6d92be1c6beff4
  | 0, 7 => 0x79bf6d6ff6fa7857f9eaf3fffffffffffffffffff55aebdefdffffbffc2851e0aaf3cffffffffffffffa947fffd4
  | 0, 8 => 0xffea51ffff50eeddf5bbfbe31030440400afcdff9fbf3f9e15fe7abcfffffffffffffbfb7ff546aae10020840001
  | 0, 9 => 0xfffffffffffd84a80015000c64c9a9109252bf1e6beffc7bff7deffff92bf7febefff4afc79afbff2f6dfbdfbdbf
  | 0, 10 => 0x3ffffffffffffffffff77befffedd7ffff6fffffffffffdefedd7bfff6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 85 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 85 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 85 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 85 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 19
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa3af4538
  | 5, 0 => 0x9aa518b8817e999b76ef3e464141f09637c8f62f113f9274
  | 6, 0 => 0xdbd7da04d5ff1043c3e03a50aed23dd2abdaa921a843ace69e5154bd7e417bfd746d3b225c54911346e10234328aca9e2034d4b71e67527a1c6130921282103b0b3484ef083565f40656eec8
  | 7, 0 => 0x8bf79fb687b8ef6b3979f2f70fb02c82
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc0100002104030084200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x969
  | 6, 0 => 0x3ffffffbff
  | 7, 0 => 0xff
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 30 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 30 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 89 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 89 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(22, 54), (24, 88), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (36, 100), (38, 54), (38, 102), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (50, 54), (50, 114), (52, 54), (52, 60), (52, 116), (56, 60), (56, 120), (58, 62), (58, 122), (66, 98), (68, 100), (70, 102), (72, 88), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 88), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (96, 98), (96, 100), (104, 106), (104, 108), (104, 120), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [22, 24, 26, 28, 28, 30, 30, 34, 36, 38, 38, 42, 44, 44, 46, 46, 50, 50, 52, 52, 52, 56, 56, 58, 58, 66, 68, 70, 72, 74, 74, 76, 76, 78, 78, 80, 82, 82, 84, 84, 86, 86, 96, 96, 104, 104, 104, 112, 112, 112]
def r2sG : List Nat := [54, 88, 90, 60, 92, 62, 94, 98, 100, 54, 102, 106, 60, 108, 62, 110, 54, 114, 54, 60, 116, 60, 120, 62, 122, 98, 100, 102, 88, 90, 106, 92, 108, 94, 110, 88, 90, 114, 92, 116, 94, 118, 98, 100, 106, 108, 120, 114, 116, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [114599193371746, 85891534698072, 94687725380696, 57425464156726, 85959982340194, 50707698964534, 57373924415542, 86011790385752, 85959982340196]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 13
  | 6 => 76
  | 7 => 35
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x30ffafe6
  | 5, 0 => 0xee9ce619e199d510d804597fc2a013629c193cbc98ac7adf74a1806568bce00b59587bb943ffc7d3339a66232ac0bdc816bc315a
  | 6, 0 => 0xc9dcc0d1c7524398c4476d03c3a3c821b9965a73b7ad71a7b6213bcdb4e3993eaffe837badb1ba19abe7c392a91deb29a5fb77a3a4a4584aa419e321a0aa4f929fe2d8ea9cb0224b8e7fbdbb8d5c9d228bcd310f88e6c6878870eb7687a198528329b9df8091dd527bbcf7f87829dace77c76deb72b754086b69b9de6806fd8b66e4770a5ef32e045de930955a484c8b567c295554c670e052bfc12f5204903b4f3ab7d24900c2cb3ae8338a365b98903391c0272f2285752f0393302cc3c1982c8154962a39445f29f9e92f2863fb7d24ddc689233de51b20b6c2f514988096135a9b8510878fbf0bd32a630882b9170794ed700466d66f019cfe060114de3f
  | 6, 1 => 0xfdfd1678faa842a3ef1d8f74eed5a2e6e165d964df64ab5bdd1fa5e3d7e49649d5a02b4fd53f521ed13923f7cf097fc5
  | 7, 0 => 0xffa47019fb022fceef1d8f74dd5a9d66d37497c9ce630649ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a17fd5a89f0900429eb586be9ea5623e9629d1cc91edaff88ed503768a8e20287d93125077c76deb74fd95827435522363fab46e635d6ed154c670e04900c2cb45cf79b544996c48407e18383b20f4e134e3af23183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a111111111111111111110000111100002a802a802a802a802a802a802a802a8044444444404040404444444440404040aaaa0000aaaa0000aaaa0000aaaa000155111111540000015511111154000002828282800000000282828280000000055555555555555550000000000000000
  | 0, 1 => 0x8888888800000000888888880000000000015554000155540001555400015556aaa8000000000002aaa80000000000055555555555500000000000000000000aaaaaaaa00000000aaaa00000000000111111111111111111111111111111112aaaaaaa800000002aaaaaaa8000000055000000550000005500000055000000
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaa0000000155540001555400000000000000000002aaa80002aaa80002aaa800000000000555555550000000000000000000000000000000000000000aaaaaaaaaaaaaaab414141414141414141400001414000002828282aaaaaaaa82828282aaaaaaaa80550055005500550055005500550055
  | 0, 3 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b55400001554000015540000155400002aaaaaaaaaaaaaaaaaaa80002aaa800055005555550055555500555555005555aaaa0000aaaa0000a0a00000a0a0000141414141555555554141414155555554888888888888888888888888888888880000000555555550000000055555555
  | 0, 4 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a141400001414000014140000141400002828282828282828282828280000000050505050505000005050505050500000a8a8a8a8a8a8a8a8888888888888888951515150000000015151515000000002aa200002aa200002aa200002aa2000044444444555555554444444455555555
  | 0, 5 => 0xa0a0a0a0a0a0a0a0000000000000000014141414000000001414141400000002aaaaaaaaaaa80002aaaaaaaaaaa8000555500005500000055550000550000002222222200000000222222220000000155555554000000014141414000000002828282820202020282828282020202055555555505050505555555550505050
  | 0, 6 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0151515151515151515151515151515152aaaaaaaa22222222aaaaaaaa222222255445544554455445544554455445544aaaaaaaaaa00aa0000000000000000014141414140014001414141414001400002a8000002a8000002a8000002a800055555555555555555050505050505050
  | 0, 7 => 0x55555555555555554444444444444444aaaaaaaaaaaaaaaaaa00aa00aa00aa0155555555540154015555555554015402aaaa2222aaaa2222aaaa2222aaaa22255505550555055505550555055505550
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x32013c052c51ca595514729454c31413d4921228050c53d1014304f40051413ce014d14728c5243087014b20728052481c601431411005
  | 6, 0, 0 => 0x26114728060c51e0600624320a7c0625e14728060cb14728064c914728e625d1472966243707280624314164062451db2806255147280624315a28064c90c51d960c51cf60062432073c065c31472946
  | 6, 0, 1 => 0x243164280624314a44060c729060062431478c0624314f7c0624314128060c5887280614728e60062481ca38064c90c51ca624304a40060c51d9600624320764064c90c7290624504a38060c529f6006
  | 6, 0, 2 => 0xc51ea28060c504a01460031413c05243152280624316928064c90c504a62431597c062431cf4006a03141280624314728c62451cf380626716628060c51ca600625d20728060c568a60062431652806
  | 6, 0, 3 => 0x24314a7c0624314780060c51c13c0624314ab8062431d940060c504a6006b4d1472806243201280624329f40062451d938064c314729864c90c81ca626c1472806243147ac0624529f380624d2072806
  | 6, 0, 4 => 0x4c90c529f62431472b362451ca380625c1ca38062431413c0624317228062481e628060c81ca60064c90c51cf624729038062431cac4062431702af6
  | 7, 0, 0 => 0x243147280bdc00c51ca60060090c81ca01890f8147280725d0c51ca01c9dc314728070090c504a01804c90c51ca62670c51ca01c90c5d87280724314728e01f524314728075c90c51ca01c90f414728072431701ca01c02431472806
  | 7, 0, 1 => 0xb490c51ca01c0243147640624314798a01c90c51fc280724314729801c024314a7c064c90c51ca01c90c51ca01470090c51cf01890fb147280724314728059fa2431472807a090c51ca01c90cd14728072790c51ca01c90c51c12807
  | 7, 0, 2 => 0x90c51ca7c070090c729001802451ca3806
  | 8, 0, 0 => 0x2431472806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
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
  | 0, 0 => 0xf1e3073dde403366b8300651c01fc783e1f803060983cee1e0fe007fc01fc000001e3cefe000000073dc03fffffe000000
  | 0, 1 => 0x60f3a007c07fe00ff80e000007fc0003fff800000000ff00007fc000003366b83cee5ff00007fffe00000001e0007e
  | 0, 2 => 0xffffffffffe0383f800000000e0fe007fc0003fc00000000000000007fffffc03c78c1c0079fffffff8c23ff8ff80e1f0781
  | 0, 3 => 0xff0e1cf8c221803c001fc007fffffffffc01fc7c07ffe0fffee0fe0007001e403fffe1cf77fff32651f0c46803fffe00007f
  | 0, 4 => 0xe0ffe37ffddfc03c0001c007900f1e3073dc0003c0001cf77900fdfbe0f3b940000019fff8000cc0078c01fc03ffff83ceff
  | 0, 5 => 0xf1e30000003fc0001e30880fffe007ffffff800001ff007eff00001f0c403fc00001cf70000c182073dd87ffc78dfffff9
  | 0, 6 => 0xfcfffc7ffe1fc03f7ef9ffffdffcd9afffff947337fbe3feffff01fc00000000007801cf778e0fe0007c0007fffffe1cf779
  | 0, 7 => 0x3ffffff83cee5fffffff83e1fbfc07f1fffffee0ff9afff3bfc73c7fdfcff7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4af1e32f7dde497366b87cee59c57fc7a3e1f897264b87cee1f0feac7fd49fed77efbefdeff4aa1432f7dca7ffffff52add6
  | 0, 1 => 0x258912e1f3a843c054e00ad80f0a8007fd48a7ffffff52add6ffa953ffffea497366b87cee5ffa953ffffea6415ab1e8507e
  | 0, 2 => 0xfffffffffffffc3fab1520056f0feac7fd49fffea54f52ad800000002b548a52bc78cbdf779b55ebcd0823598ea00e170781
  | 0, 3 => 0xb50e1cd08221b43dab1fd527fffffffffffffe7d5fffe8fdfef0feac7fd49fd2bdfbcbdf77fda32651e0c468015ab0000056
  | 0, 4 => 0xfaffef7ffddfd03c280bd52794af1e32f7dde52bc78cbdf7796ffdfbe5fbfd5bea54fbfffa9b0deac7bd49fc977efb87cef7
  | 0, 5 => 0x4af1e30429542d42043420880fffffffffffffc3fab1ff527fda20411e0c423fea54fffffa94ae1c32f7dda7ffe7cffffff9
  | 0, 6 => 0xfcfffc7ffe9fdbff7efbffffdffeddbfffffb6f77ffbeffeffffffffd4ab7592bc78cbdf77960a80005c0807ffffffffffff
  | 0, 7 => 0x3ffffffd7eff7fffffffebf7fbfffffffffffff5ffbefff7bff7bdffdfdff7f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 61 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 61 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 61 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 61 then wireAt i else 0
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
  | 5 => 5
  | 6 => 32
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xda2062cdc5867dea8e7fbdbb4ba117b3405ccc5c
  | 6, 0 => 0xfb022fcef14685fae0379701d37497c9cd2ce790cbfa0de6b07a5041ae5a0ed7ac59e2bfa17fd5a897485f9586a2d2a278a8109f74fd958274da41bc721a0e6b672c3e1660b214fe5ea12fa059c88df7556cd20e535ce44949292ca147d0e34d321fc6b129bc494728dd5a3c1f376cbd1c041e2e1bbb854817bcb80914e06d24
  | 7, 0 => 0xbe7047f6a95904f9a6db65156b3ea21160b05f565f4485972faee1db2ebb9d352cdfff6127880699112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x841000000100000c0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xa5da9666655a9649
  | 7, 0 => 0x1a9569
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 76 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 76 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 35 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 35 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(22, 54), (23, 55), (24, 88), (25, 89), (26, 90), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (42, 106), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (66, 98), (67, 99), (68, 100), (69, 101), (70, 102), (71, 103), (72, 88), (73, 89), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 88), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (96, 98), (96, 100), (97, 99), (97, 101), (97, 113), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (112, 113), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [22, 23, 24, 25, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 36, 37, 38, 38, 39, 39, 42, 43, 44, 44, 45, 45, 46, 46, 47, 47, 49, 50, 50, 51, 51, 52, 52, 52, 53, 53, 53, 56, 56, 57, 57, 58, 58, 59, 59, 66, 67, 68, 69, 70, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 96, 96, 97, 97, 97, 104, 104, 104, 105, 105, 105, 112, 112, 112, 112]
def r2sG : List Nat := [54, 55, 88, 89, 90, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 100, 101, 54, 102, 55, 103, 106, 107, 60, 108, 61, 109, 62, 110, 63, 111, 113, 54, 114, 55, 115, 54, 60, 116, 55, 61, 117, 60, 120, 61, 121, 62, 122, 63, 123, 98, 99, 100, 101, 102, 103, 88, 89, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 88, 89, 113, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 98, 100, 99, 101, 113, 106, 108, 120, 107, 109, 121, 113, 114, 116, 120]
def mpG : Nat := 0x1fffffffffffffffffffffffff
def pool6G : List Nat := [58529287529014, 95791552216152, 115823714916465, 58408723437628, 114547670607202, 51811521946678, 115651577799268, 57373941258550, 90409954731096, 87063805712482, 86995358071896, 58529404969526, 65074817685558, 94687742223704, 91513764985944]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 93
  | 7 => 793
  | 8 => 431
  | 9 => 29
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xb36cc8c7b2b458c1b21a17efaebf6d90acb5683d996bdf4c8cf978fa8cdb9e19890e09fe8848f5f18666e3e18116b5a27bad6388756cf263739fc7c17009635a67d056d0628b6c5f5d3febd5594311d45912f1fe52827d94526f17c74d81ba744ce779a24bebab5b4b32ab0e4abc29ab4a219f00493464f1490f44fa3e485c0e3dd83da93db75edb3a9b0dd4386e5ce637e1ea7f3701c37132836c812c8d4c6e2972f8c4260a1105231657a41e26332d1ac1d81a1a94582412f62ab61250de4211cc76e71063bff30fe430d20ec930df0dfdc9e40db140450b46a6e70a2f024c09a901a90984466e05aed416029db88301c6b55201b1e6520072688c003fdc58
  | 6, 1 => 0xfd58ce12fb2d7e1bfb06e923f5d78a13f490ecd5e839ab62e508611de2f4c0f1e1d625c8dfd7dfabdf4548b4df2ec48ad720cb0dd2365afdd12d4ba0cdcf772dc9a55bdac6905772c4ebd212c11ed75abf5f408abf446e33bf191d62bee3bc1cbbdce0baba1a5619b9653da6b7c8712ab37d4853
  | 7, 0 => 0x13007f451171bb40115b71501129b4bb110ce57610c2f50510b7f35f10820ec20f72007b0e150fb00d69f8b30d3044cc0d1c85c60c49e7480ba052fb0b9faaee0b37ca880b36d09d0b0786ce0a43427b0a15f3e709e815d909a901a90975d7d20929abb7090bc32608b86191089a90f10858b50d07c502a807c39a7007b3f6a507847ea50752c6750706b2c407053bda06e6a5af06da9beb06cb4f9006a58873067fba6505eac9b805b0d54a0562d82e05356f3f052e909a04dec94f04d04f7504c274a2045ad59203d1490503a63c32036ac18802c3a51a02b1b4e60209e45301db182601cb171100bd337000b2724200a6187500957acb0078e0bf00086ca6
  | 7, 1 => 0x263ee7db25fe02b425ca672f25b64e9e25615580251ff9a0246cacb8241397e423daaaca233bb589231f235d231151c222fa8dcb22bcc22e22290fc9221de1df21af3d4421aef5ac2174f911211b53ae20cd21e820c57e8d2095c48220917237200418631ffdbfd21f0ebbb21ed15e401ec9a6f71e1458bc1e0a49531df8bd821c8e841f1c71e4881bf5e1041bd8fca61a8af6b41a42a17d19a027c1198ad6421931313f183573b7182592c01815c0da17f82e6017f3691517dcf0d817c0edac176dceee175f864b175e0d3116f4d72516db87d516aed34e163d2d1715fa42c915e1007b15bcb092157da31b156c1f6314e9bf2213cca60e1354b8f51335302c
  | 7, 2 => 0x3bc6ce883b3bf7503b1979d33af7f12a3a292a3239c4b5a9395642ba3901eade390150a338e602e438620156380140bd372af2c337235dc336c2c61036bab2ed3642a91836156009352a871633f4f10c3315346132988ce5328181fc327dfa053224facd31812031300cc5472ffe65202fe11d9c2f4f3ae72f3496002efc0c8a2ee83a8a2e62bb862e5488252e1b004c2de1a7bd2da28bf22d993d4d2d0bae422ce0e2382cdd6e902cc6e9a02cc663a72c6000622bd5c8612bbf38c12bb31bf82b895bc02b6ded562ae907422adb17f529e3487529aa786a293cc1c129018c1128c747de28b5ac20289969d028115a822757fe6826653d7e265d7657264359e6
  | 7, 3 => 0x532dee8451f3d5ae518effe45149e0dc510595cf50da0ef24fd24aa64f8217a04e04f6154dd0c4fe4db334394ca055284c83a5fa4c5cf5284c44d5cc4c33e35d4bd466e34bbd02394a08936649dd75b7498c6bec496638ed48a0f85a486d089348471d16483e998a4819dac64767001745805f4b4575c7ca45553f88454df6fc45117b4044c5664a442856a0441b4f5a43b758b8434e2aa4433ac4fe42e5da05428bfec1427d6d00421a610e41e127b141a3b493412de94d410fde8f40d2088b406732c9403b1c193f66c3a93ec2225c3e59480b3e453cd83e43a00d3df1af803dbcd7213d53f6a53cabcc2d3c3132a73c2e3a943c2cc8ec3c26095c3bc964ca
  | 7, 4 => 0x6cf638bd6cf2899a6cb71cf26bcc5de36bc734426b9178b06b7f01cc6b34f9f16931d89668c8a28a6884795d679f640c679e922066e9484065f834e665a07173659cd13d654ca81964271bc16412c20e63a10d956303950a627c9cab61e7721760927ba85fe5c8375fe1b2e85f57bf115f0410315ee1b02f5ec9c80b5de5ef405dc8ebe65cbea7345c51a3b65ba40c035b2f385c5a9e3d925a9d9cf05a0cd13059ed4b4759e4753359d3124059b96e7759489bb9593190ac58ecde9d5843081a580bbd955690d60d567d76b85670a31956522feb5644c5d0562077c355eca32755e5f96d556ef3b354d16d1a5497707f53fe502253ba1c8253b74a9a539ee276
  | 7, 5 => 0x833ce7a083134f6282a48f0e8266625e82649a2082483f678191f8fd8142ead8806297bd7edf79a77ebd748f7eb5b3787e36f1407e25f20f7e1af66f7e0913087ddf644f7dd0fff87d71db577d58310d7d3b8b527d2177ed7cf068a87ce0a9cc7bfaa2187bdf8ad87bb9b36b7b3c52347a219d0b7994591678756459786ac26e783c078d782cf90777919002765d3c6c763f83c37610b7967538d0a17533679174371f617431651f73fcdb2e73803e2a7378819a735aef777318b35072cc7d5d72b1571272abb59472723b477251f0aa720bcf6a71483d0f713c407e70ce1c1070b148187063380a705096566f9e785b6ed9ebf36ea2cc196e93a4626e026f15
  | 7, 6 => 0x994f05359886f9ef9810e8aa97d5e8789757991a96ec295d96c3850396a41741965eaf3995aa98819596f3559575994b94b5fc8c93eac5e8937bc7e4931b15cd92cbdb9a928f37499248a43491d10b0191bbdcff9162ab09912ca47d91238f3e91109a7f910866ae90faa97290eb63548fd9e90b8f5a87fa8f0c4d9d8ebddac68e8f31768e7adc4b8e51afca8dea01ac8dc931fe8dc0145e8dbefc988d391bff8d2739828d1a424e8c3351a28c1c911a8bbd28898b7186288a55d22689931a878973e9a488f805f588a91eb688856b3a8876fd1487ef607b87bc1b07875bae1686cc72ee8687d5498645f25585c8c0fd851b1d07848f9194847892e4844e2534
  | 7, 7 => 0xa825fb50a7b9e47fa7a959eca6b7216ca6b39975a6a2b598a66db4aea64064c5a638dc61a5ecd2b1a59c86faa5894e32a4b5778ca454e127a443ff5ca40160d4a3f43a8ba3d3bf86a385af78a359989fa2feb719a2d71065a2c66c52a299a634a23c6f93a2202828a209c314a20951b7a1c4a359a1bba7cca0fc0317a00816c69ff4d8319f9db1289f2dd7079f2837459e88e1079e7e74ea9e5a14da9e57715f9e4b06549e1e2fe69e18a1319e176ecb9ddcb58b9d7261319d6834e89d12b76f9cfce74e9cf785229cd746069cbc98229c8253ef9bd8e9f99ba2ed9c9b7673659b69b2ca9b56ddee9b33c62d9abc16a09aabf60f9a74c3bf9a552cae99a96ef6
  | 7, 8 => 0xc05b6139c023fe07bff2a1a9bfed5b53bf5f408abf3f0888bf127549bedf9ff7bec98597bebb03bdbea80c7dbe7db39cbe65871dbdc7ef7ebd339cbebc8cd5b6bc7cbc86bbc40b66bbc3745abba7e2a8bb45ae94bae4bf4cbaa00935ba1a5619b9a4f6d3b94cd0e8b9375b9fb72c1aa2b6c19e31b6a0808bb690892eb5ea2d8db532e75fb5100330b50a61c8b486b508b4098ec8b3dd09e5b35a91ceb32dd002b2789a5bb1e2dbb3b1d82ae6b16681aab140e70eafddf874aedcd46baeb1f0d4ae4ba084ae34a141ad5428b2ad46c322acc2a15dac65e7a8ac5bd2c7ac564c50ac2c6002ab4f7075aa9420a4aa3945d7a9f833afa92d13a9a8e27163a82e5aab
  | 7, 9 => 0xd1b7081dd19027c3d16d7dc2d140a754d0d19668d0aad1dcd045cd86cfa4cb5dcf64d7cccf407144cf007eb0cefcf6b9ce4969fcce3ec4abce135fd6cd8d7ed0cd2dcdf1ccccd2a2ccb0237dcc9c318dcc8bc1fbcc057ca9cb1388dccaf61bb6cad384d9ca8bab1eca31ef17ca1b98ddc9fd3651c952a32ec945605bc90df1b9c8c84686c83e3575c7adb006c7aad043c793c55ac731dc37c661a852c5d810bac5bbbe75c57f804cc5687563c55a2346c5464492c537b917c52ebadcc5186684c4a048c2c4552337c42598aac3cfae4fc366cb83c34f2e97c2f55353c2b50eb4c2ac51bfc2a30e25c285137dc25696b2c17e92afc1609695c1322c55c0c99b53
  | 7, 10 => 0xe3e5fccbe358905ce329c42fe31ab5a9e2e37376e26e299fe2134819e1e899f6e1d46842e13de105e0a6ace1e062fcdbe04b077ae02fe6a6e0268d43dfd7dfabdfc005fcdf92c7fddf6a9961df358e02dedfcd84de6f68a2de50faa1de4f43d2ddbba01fddb33bb8dd8dea65dd6ea5dadd5f9754dd596074dd455094dc9f5b07dc4734e7dc14a0fedbbbd8b2db87ebc1db2e107ddaa84752da880b28da6b6eeeda05f54ed9c529f5d9baf25ad969bdaed8d56b4ed8726130d8465216d823e535d8034276d72631afd70242c1d6f36b0fd600ba5dd5fe0f03d5d2f3f6d52c3a82d4c81b18d43ee6d4d3d6489fd39c51fed27663d3d275bea4d2514c02d240b5b8
  | 7, 11 => 0xf853e3f6f7fd7f57f7db01daf7c53387f7ae3510f7a652a3f7481018f6c39d6ef68800fcf66c47fbf5c805f0f5a78aebf523895df49dd205f3667e36f33dafdbf2f19ae5f264f621f2426102f23eb278f234ecb7f1ee5b8befeb3a30efd50b66eefe3d26eecbb1d5ee0badebedc8dd90edc280a3edc161b4edb1d2a7ed4a3ecaed207184ecc76e41eca061deec8630b2ec1a5c24eb50b2f4eb477ce2eae07d5beab89a10ea5ac554e9f30323e9deb414e98604ebe984d8d0e8555ecde83bfeede82947f4e7ce666ee7bf7392e712377fe69d1a69e690109fe668c321e619fd63e603d098e5d3c32de5abbc3ae5a4353ce5590b14e512fc49e4e6e788e49b19a4
  | 7, 12 => 0xffe836c7ff4ba005ff26c921ff0e5f39fedb5971fed7e13afe25e3d0fdac0e7dfd9c6aa0fd0886c5fc792c06fc67ec09fc5978d2fb914d86fa6d2ca9fa157eacfa0eb0fffa03ea7bfa009b7ef9f3480af9a47232f9573119f905cab7f8b350f3f87f3635
  | 8, 0 => 0x30f8a7682f407caf2e33970b2de250752d5db3a82d4e2c012c54b4db2b61d0852a68cb132a23fcd82a134ad9299e18fb2946da272603f20d24582c8422081eaf20d53b2f20d44a1520c162cc1fdcceb81f1de2f31dedaf2f1dc4a91f1d29cf891ca7503e1b5837d81a8e34071a69146e19cec221191da051188bc8eb183573b717beeb92179e9253168f19c1166078f4165c071915ecdf7b14e4c638143b447a13e03d4013d5d67113525e1412621fea1203cd3d10cf47f7107bd7e20e5087eb0e0815b50c995b070c3965cf0b06093109c00ece090539cd08f56b6407db97c807a4118e0706b2c40636a78e05dedabf040b5797039fa6b501203cb500274461
  | 8, 1 => 0x52f4ce4051fdb13b5169f3c24fd860234fd261444ef8d9b44db846f84d6518eb4c976bcf4b8cf7014b7de2204b53c2cf4a80849f49d14abc48c49ed048812873485d335648262bfc4750e8494747e7a84553225e455186bb454ab35b451c491b44542e9c431145a442b3a25d41bedf3841579f7d4129e34b411db98440bb73743fb6052e3f6bf1183f3c68383ea9d6383e95daab3e70b6583b7a38d33b256fed3ae77a163a292a3239fd135939a231d3394fb8b438fa1ff638bf936638b598033828b640379bce513799a41a3758d8c136703f89362d840b360b263135fd6649352c5bc134f2412834ee810e3380ffa7335439d732c6f131326090e231fa58a8
  | 8, 2 => 0x7432ac4a73fcdb2e73effae773d6544573c806ee71e3484c71d18b37712eded371246430703826c06ffb47d66fe334a96dd143dd6dc9ac696d7021b16c9dac1a6c7230226be59fe46ba5f3e66ba28d866b6945db698745fb694327da686b79bd6810f87c66a00faf669636966633c4bb65b7cff065a3f96a65a07173648b31c7638c7ff9632f3cb56256236e619d587e6176ff9361437d3a5ffebdc45fe8db155ee1b02f5ed814615e46c38d5e2929975e10b92b5d220a4f5d17af7e5cd9d4965c5f392f5bbbe13e5b104e755b03cc9f5aec5f875abc8ed059e3bf54599a7f125998ce0d58afec9556bc14ea554b87375531749d5497707f53203740530624a6
  | 8, 3 => 0x9c5450049af4a6149ac5a49b9a74c3bf9a24df759a1ae87b99563c299953801d9749932f973ed5bb971b78fa96c7ac3d95ef1abf93ef512a93b4f316926d21cf90f3b9b090ca03d59016997d8fd5b8278fb8059a8e9eb3de8e51afca8d0fc2b58cf5db518ca08ee28bd5dd3d8a80765f8a31c0758a1e349e890870db8870e3ea87eccaff873abcfc873a781287229b2986b0ee8f846c584a84554d618379858d8335bccb8028538a7f4e6f717edf79a77e29734e7dbe67387caee35a7c9d6db97b71e4607b6994847b4f81ea7adff66a7a8977857a00961c796de2c778684b4e781bbe8877d546257761408c7665f6b47656ba3b7610422375ae762f757c98e9
  | 8, 4 => 0xc1162fb5c01f313fbffa6377bf258e37be91cc00be9151c1bd29a123bcfa3e40bceb6dddbcb47917bca76cc7bc493651ba84f501ba7e2584ba6412eab91eec95b8fca74cb8a6039ab873dd03b816bc4ab7f3667ab7709ca2b7304f88b6e81122b6ad522db574d8fab3a73663b3294770b2eae545b270e6dfb1c7f7b8b1b9b89cb1835a13b12b8a76b0ba412eafdf0f0dacd12ef0aba938e9aba72f48aaa5def9aa8f5ebaa9167427a7c9a9c0a787170ba7451c10a6132c8fa4c18116a3d3bf86a2dc573ea2856c09a22ad984a1227608a0580e3aa01ea3699fdffdca9f665d639e7fde839e6b37349e57715f9d7dd3be9d74f3089d5b548d9cf57c319c702a6a
  | 8, 5 => 0xe4fa4eb6e4ee52bee3db6be9e3006fe2e00c7aa9dfdbee33dfae7212df7e4a35df333469deea97d0ded08536db9cc1d4dacbd15ada67937ed92f797bd8bf007fd7575791d64c5e49d56ac50dd4f48d21d4289873d382f9b6d35e22d2d33a43c5d303e22ad2ef3c3dd2e7ae7fd2093797d1bae1c4d170931fd157a9bfd134612bd0a58c92d0a04b2ccff9bd74cfa4cb5dcf7e006ace2f4783cdfdc547cdce6d7dccaea0ebcb56f0a8cb510693caea6e3dcaa8a944ca30b375ca247a61c95ae30ec954b4f9c93813c2c8056c20c78ef939c74fc98cc749d4ecc5d12534c50d2899c4c3a943c4852277c44606acc3c94e1ec25b793ec24a4dcbc2054b3fc1c7c6d9
  | 8, 6 => 0xff87ae4aff27f417ff1600c5fe1aa226fc1715cdfbfa4a8afbb7c077fbb254fcfba678c4faea3f8cfab63cc8f9eda84ff9ebca26f88aecd1f83aaf27f8213c27f7705476f68942f1f617cac1f5fca222f5d284e5f5a78aebf589f083f4985f28f43ab31cf2d80fa1f2301733f0cb414aefced22eef56e089eee682d4ee9ef714ee43f5cfedc22ff3eda38237ebd29a6deb96dffcea5ac554e8975068e8327a9ee7ab06f8e7a23e5ee6c9add1e6b6c017e60659a2e548998ee5439b84
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2cd3d5fe9c2f82f95b777c4cfb34acaf8ac905a35aa83b7faa71f529ca4f402a5904481bd8cbb457b7be7163e6992b6f74d8b8bdc475dbbe836c21e2330be63352a92cbe4227957f719d93785120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafafafafafafafafafafafafafafafaffff0000ffff0000000000000000000000000000ffffffffffffffffffffffffffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffffffffffffffff0000000000000000f0f0f0f000000000f0f0f0f000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000ffffffff00000000ffff000000000000
  | 0, 2 => 0xffff0000ffff0000ffff0000ffff0000fafafafa00000000fafafafa000000000f0f0f0f000000000f0f0f0f0000000000000000ffffffff0000ffffffffffffffaaffaaffaaffaaffaaffaaffaaffaaffffffff00000000ffffffff00000000fffaf0f0fffaf0f0fffaf0f0fffaf0f0f0f00000f0f00000f0f00000f0f00000
  | 0, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000ff000000ff000000ff00000000000000eeeeeeee00000000eeeeeeee00000000ccccccccffffffffccccccccffffffffffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f0000000000000000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 4 => 0xff000000ff000000ff000000ff000000fafa000000000000fafa000000000000ff00ffffff00ffffff00ffffff00fffff0f0f0f000000000f0f0000000000000fffa0000fffa0000fffa0000fffa0000ffaa0000ffaa0000ffaa0000ffaa0000fcfcfcfcfcfcfcfcccccccccccccccccffaa0000ffaa0000ffff0000ffff0000
  | 0, 5 => 0xfefeccccfefeccccccccccccccccccccfafa0000aaaa0000fafa0000aaaa0000ffffffffff00ff00ff00ff00ff00ff00ffaaffaaffaaffaa00000000000000000505ffff0505ffff0505ffff0505ffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffff0000ffff0000f0f00000f0f00000ffff0000ffff00000000ffff0000ffff
  | 0, 6 => 0xfffa0000fffa0000f0f00000f0f00000ff00f000ff00f000ff00f000ff00f000fafa0000fafa0000fafa0000fafa0000fffa0000ff000000fffa0000ff000000aaaa0000aaaa0000ffff0000ffff0000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0000000000000000ffffffffffffffff0005ffff0005ffff0005ffff0005ffff
  | 0, 7 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffff00ff00ff00ff00ff000000ff000000ffff0000ffff0000f0f0000000000000f0f0f0f0f0f00000f0f0f0f0f0f000000000ffffffff00000000ffffffff00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffffffffffff00000000
  | 0, 8 => 0xffffffffffffffffffffff00fa00ff00fa00ff00fa00ff00fa00fffa0000ffaa0000fffa0000ffaa00000000ffff0000ffffffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0ffffffff00000000f0f000000000000000000000ffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f00000f0f00000
  | 0, 9 => 0xffffffff0000000000000000fffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffffafffaff00ff00ff00ff00ff00ff00f0f0f0f0fffffffff0f0f0f0fffffffffffff0f0fffff0f0f0f0f0f0f0f0f0f00000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffffff00ff00ff00ff00f000f00000000000
  | 0, 10 => 0xffffffffffffffffffffffff00000000ffffffff00000000fafafafa0000000005050505050505050505050505050505fffffffffffffffff0f0f0f0f0f0f0f0fffff0f0ffff0000ffff0000ffff0000aaaaffff00000000aaaaffff000000000000ffff0000ffffffff0000ffff00000f0ff0f00f0ff0f00f0ff0f00f0ff0f0
  | 0, 11 => 0xaaaaffffaaaaffffaaaaffffaaaaffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffafafafaaaaaaaaa0000000000000000ffff0000ff000000ffff0000ff000000fafafafafafafafa0000000000000000fffffffffafafafafffffffffafafafafafafffffafafffffafafffffafaffff0000ffff0000ffff0000ffff0000ffff
  | 0, 12 => 0xffffffffffffffffffff0000ffff0000005500550055005500550055005500550f0f0f0fffffffff0f0f0f0fffffffffffffffff00000000ffffffff0000ffffffaaffaa00000000ffaaffaa00000000fffffafafffffafafffffafafffffafafafaaaaafafaaaaafafaaaaafafaaaaafafaaaaaaaaaaaaafafaaaaaaaaaaaaa
  | 0, 13 => 0xfafafafafafafafafafafafa00000000ccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffffaaaaaaaaffffffffaaaaaaaafffffffff0f0f0f0f0f0f000f0f0f0f0f0f0f000fffafffafffafffaaaaaaaaaaaaaaaaafcfcccccfcfcccccccccccccccccccccaaaaaaaaafafafafaaaaaaaaafafafaf
  | 0, 14 => 0xfafaaaaafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaa000000000000000000000000ffffffff0000000000000000ffffffff00000000fffffffffffffffffafafaaafafafaaafafafaaafafafaaaffffffffffffffff000000000000fffffafafafafafafafaaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0fffffffffffffffff
  | 0, 15 => 0xffffffffffffffffffff000000000000fafafafafafa0000fafafafafafa0000ff00ff0fff00ff0fff00ff0fff00ff0fffff0000f0f00000ffff0000f0f00000ff00ffffff00ffffff00ff00ff00ff00fffffffff0f00000fffffffff0f00000fafafafaaaaaaaaafafafafaaaaaaaaa0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 1, 0 => 0xffff00ffffff0000ffff00ffffff05050505ffffffff05050505ffffffffffff0000ffff00ffffff0000ffff00fffffffffff0f0f0f0fffffffff0f0f0f00505050505050505fffffffffffffffffffffffffffff0f0000000000000000005050505050505050000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000
  | 1, 1 => 0xf0f00000f0f00000f0f00000f0f003030303030303033333333333333333ffffffffffff0000ffffffffffff0000ffaaffaaffffffffffaaffaafffffffffefefefefefefefeeeeeeeeeeeeeeeeefffff0f0fffff0f00000000000000000fffffffffffffffff0f00000f0f00000ffffffff00000000ffffff0000000000
  | 1, 2 => 0xff00ff00ff00ff00fa00fa00fa00fa00ffaaffaaffaaffaafffffffffffffffffafafafafffffffffafafafaffffffffaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaa00ff000000ff000000ff000000ff0000f0f0fffff0f0fffff0f0fffff0f0ffff
  | 1, 3 => 0xaaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000000500050005000500050005000500050000ffff0000ff000000ffff0000ff00aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 1, 4 => 0xfafa0000fafa0000aaaa0000aaaa0000ff00f000ff000000ff00f000ff000000fafafafafafafafafffffffffffffffff0f0f0f0f000f000f0f0f0f0f000f000ffffffffff00ff000000000000000000ffff0000ffff0000fafa0000fafa0000ffff0000ffffffffffff0000ffffffff05050505555555550505050555555555
  | 1, 5 => 0xff00f000ff00f000ff00f000ff00f0ffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccfffffafafafafafafafafafafafaaaaaaaaafffffffffffffffff0f0f0f000000000fffff0f0fffff0f0ffff0000ffff0000fafa0000fafa00000000000000000000aaaaffffffffffffaaaaffffffffffff
  | 1, 6 => 0xeeeeeeeeffffffffeeeeeeeeffffffffff000000ff00ff00ff000000ff00ff00fafafafafafafafafafa0000fafa0000aaaaffffaaaaffff000000000000000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000fafafafaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1, 7 => 0xffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccffffff0000fff00000ffff0000fff00000fafafafafaaafaaafafafafafaaafaaa00000000ffff000000000000ffff0000fffffffff0f0f0f00000000000000000aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 8 => 0xccccfcfcccccfcfcccccfcfcccccfcfcffffffffffff0000ffffffff00000000fffff0f0fffff0f0fffff0f0fffff0f0aaaaafafaaaaafafaaaaafafaaaaafaf0000000000ff00ffffffffffffffffffffff0000ffff0000ffff0000f0f00000fcfcfcfc00000000cccccccc00000000f0f0f0f00000f0f0f0f0f0f00000f0f0
  | 1, 9 => 0xffff0000ffff0000ffff0000ff000000f0f0f0f0f0f0f0f0f0f0f000f0f0f000fffafffafffafffafffafffafffafffaf0f0f0f0f0f00000f0f00000f0f00000fafafafafafafafafa00fa00fa00fa00fafafafafafafafafafaaaaafafaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaafafafafafafaaaaafafafafafafaaaaa
  | 1, 10 => 0xf0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0fffafffaffaaffaafffafffaffaaffaaaaaaaaffaaaaaaffaaaaaaffaaaaaafffffffffff0f0f0f0ffffffff00000000aaaaaaaaaaaaaaaaaaaaffffaaaafffffcfcfcfccccccccccccccccccccccccc000000000000000000000000ffffffff
  | 1, 11 => 0xfffafffa00000000fffafffa00000000fffafffaff00ff00fffafffaff00ff00f0f0f0f0f0fff0fff0f0f0f0f0fff0fffffafffaaaaaaaaafffafffaaaaaaaaaffffffffffffffff0000000000ff00ff05050000050500000505000005050000f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0
  | 1, 12 => 0xfffafffafffafffa0000000000000000ffffffffffff0000ffff0000ffff000000000000ffffffff0f0f0f0fffffffffffffffff00000000ff00ff0000000000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ccccccccfcfcfcfcccccccccfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f000f000
  | 1, 13 => 0xf0f0f0f000000000f0f0f0fffff0000ffaa0000ffff0000ffaa0000ff00ffffff00ff00ff00ffffff00ff00fff0fff0fff0fff0fff0fff0fff0fff00f0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffaaaaafffaaaaafffaaaaafffaaaaaffff0000ffff0000ffff0f0fffff0f0f
  | 1, 14 => 0xff000f00ff000f00ff000f00ff000f00fffff0f0ffff0000fffff0f0ffff0000f0f0000000000000f0f00000000000000f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff0505050505050505555555555555555505050505000000000505050500000000
  | 1, 15 => 0xff000000ff000000f0000000f0000000aaaaffffaaaaffffaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0f0fffff0f0fffff00550000005500000055000000550000fffffffffff0fff0000000000000000000550055005500550000000000000000ffffffffffaaffaa0000000000000000fff0fff0ff00ff00ff00ff00ff00ff00
  | 2, 0 => 0xf0f00000f0f00000f0f00000f0f0000aaaafafaaaaafafaaaaafafaaaaafafafffafffaf0f0f0f0fffafffaf0f0f0f0aaaa0000ffff0000aaaa0000ffff00000f0fffff0f0fffff0f0fffff0f0fffffffffffff00000000fffff0f00000000000000000ffffffff00000000f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa
  | 2, 1 => 0xaaaaaaaafafafafaaaaaaaaafafafafafffaff00fffaff00fffaff00fffaff00ffffffffffffffff00000000ffffffff0000ffff0000ffff0000f0f00000f0f0aaaaffffaaaaaaaaaaaaffffaaaaaaaacccccccccfcfcfcfcccccccccfcfcfcffffaffaafffaffaafffaffaafffaffaaffff0f0fffff0f0fffff0f0fffff0f0f
  | 2, 2 => 0xfafafafafa00fa00fafafafafa00fa00f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a000550055000000000055005500000000ccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccccfcfcfcfcfcfcfcffafafafa00000000aaaaaaaa00000000fffafffafffafffaf0f0f0f0f0f0f0f0
  | 2, 3 => 0xffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaffffffff0000000000000000f0f0f0f0f0f00000f0f0f0f000000000f0f0f0f0000000000000000000000000
  | 2, 4 => 0xfffafffafffafffaffaaffaaffaaffaaf0f0f0f0f0f0f0f0f0f0f0f0fffffffffffafffafffafffaff00ff00ff00ff00ff00ff00ff00ff00ff0fff0fff0fff0ffafafa00fafafa00fafafa00fafafa00fcfcfcfcfcfcfcfcfcccfcccfcccfcccffffffff0f0f0f0fffffffff0f0f0f0f05055555050555550505555505055555
  | 2, 5 => 0xf0f0f0f0f0f0f0fffffffffffffff00000000000000000000ff00ff00ff00ff00ff000000ff0000aaaaffffaaaaffffffffffffffffffffccccccccccccffffccccccccccccfffffafaaaaa00000000fafaaaaa00000000ffffffff00000000ffffffff0f0f0f0fff05ff05ff05ff05ff05ff05ff05ff05
  | 2, 6 => 0xaaaaaaaaaaaaaaaaafafafafafafafaffafafafafafafafafaaafaaafaaafaaa0f0f0f0f0fff0fff0f0f0f0f0fff0fff00000000f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff00ff00ff00ff000000ff00ff00ff0000
  | 2, 7 => 0xf0f0f0f0f0f0f0f0000000000000000fafafafa0000000000000000000000000000000000000000ffffffffffff00000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff000000000000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffff
  | 2, 8 => 0xffffffffffffffff0000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000ffffffff00000000000000000000ffff000000000000ffff0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0afffffffffffffffffafafafafafafafaaaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffffffffff0f0f0f0f0f0f0f0f
  | 2, 9 => 0xfff0fff0fff0fff0ff00ff00ff00ff00000f000f000f000f000f000f000f000fff0fff0fff0fff0fff0fff0fff0fff0fffffffffffffffffff00ff00ff00ff00f0f0f0f0f0f0f0f0f000f000f000f000ffffffffff00ff00ffffffffff00ff0000ff00ff00ff00ff00f000f000f000f0ff000000ff000000ff00ff00ff00ff00
  | 2, 10 => 0xff000000ff000000ff000000ffffffff00ffffff00ff00ff00ff00ff00fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00ff00ff00ff00fffffffffffffffff0f0f000f0f0f000f0f0f000f0f0f000ffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff0
  | 2, 11 => 0xff00ff0000000000ff00fffffff0f000000000fffff0f000000000fff00000fff00000fff00000fff00000ff00ff00ffffffffff00ff00ffffffffffffffaaffffffaaffffffaaffffffaaffffff00ffffff000000000000000000fff0fff000000000fff0fff000000000ffffff00ffffff00ffffff00ffffff00
  | 2, 12 => 0xfffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ffffff00ff00ff00ffffff00ff00ff00000000000000000000ff00ff00ff00ffffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ffffffffffffff00ffffffffffffff00
  | 2, 13 => 0xf0f00000f0f000000000000000000000fff0ff00fff0ff00fff0ff00fff0ff00fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffffffffffffffffff0fff0fff0fff0ffffffffffaaffaaffffffffffaaffaaffffff0000000000ffffff0000000000ffffffffffffffffffaaffaaffaaffaaffffffffffffffffffffffffffff0000
  | 2, 14 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xb8343e01000318081e01004000c60b80c041d0e03d8101301808020660b86c3401000658080200800300c60b80c2c010a83d8060200800280660580c0401000258081301808020c60904406100083d810030700400066020340401000318160a01004000960400c0e020081980a040180802006
  | 6, 0, 1 => 0x909c5c020083d8241716808022c60909c04011583d82e0300800540f60186c5201000658240301004002860589c0401000258242713008020f6090884a020083d8100312004000660908c060e0083d8102201808020f60b80c36210003d82e0d07004000c60400802000c0198242001808020f6
  | 6, 0, 2 => 0x400c02001c8198080300800720c60580802000c0258701701808020060584c06020082582403010dc020f6090d86a020083d824271a838020f60580c1c01000258243401808020f6188486627010058160303808020960b80c64010003d862121180c040160900c04011803d82417018085e0f6
  | 6, 0, 3 => 0x905c064300801824271a804720f60580c02001c8258060221004000661180c04012083d8242201900020f60900c7e010003d87c0301004000f6040f40401000198242301804720f6018087801000318242717038020f618848400301005816031d80400096188484e35010058060200800740f6
  | 6, 0, 4 => 0xb80c1c01060b18241701804004e60905c9a020083d8060e1e004000c60b80c2c4c0083d824031a92c020f60400c800100019810030100400066018080200250318060200800920960b83890010003188e0b01808020060200c040100031824461a808020f60911406020083d888080180802006
  | 6, 0, 5 => 0x80307004000c60200c0e02008318244501838020f609144060200801808030f804000c60409c0401000198240300800a00f60209c0401000318243313808020f60908c06020083d82e0301004004f60900c52210003d84e3501004820f6
  | 7, 0, 0 => 0x905ca8010006032e120b82802001c83dc62170180836010038482e27010041e5b72d05c0616010041ee120180802002c025c2427038d4040107b85c4e01000e4820f70b8083401001041ee120196404012c03dcae0401808020006385c06072b008020f7188482e0301004aae120b84c065400865c245301808020007b8482e0301004a40f7
  | 7, 0, 1 => 0x905c0635070041ee12018a402001c83dc2e0326004004107b85c0601001941e0c73205c0602008001ee173180c04012083dc8e120b80c0401003848c4031a808020f70b80cc202009041ee120b80cc00e0083dc62120b80c04012fb8482e0300800bc0f7188482e330180802e120b80c040107975c2e1301808384107b848b80300800720f7
  | 7, 0, 2 => 0x905c0602368001ee1701930026c2083dc24170b008021807b80024271a808020f6090280401001601ee120980c02392c03dc000b01808020004b0482e0335804000f70905c0602009a81ee170107000182083dc241701808d20007b8482e0301004d00f70919c4e02008000ce270100400582083dc241701838026607b8c424170187c02007
  | 7, 0, 3 => 0x905c0673010041ee120b89c041c0003dc240301004b00f1638482e0301004007270905c4e07070041ee570b80c3e0100031c24170181c760107b8482e03009b0720f70905c0602109c41ee120080072182c03dce0120b80ca8010038c4242501004005870905c066f010041ee170180400650a83dc241701804720f16385c060237000820f7
  | 7, 0, 4 => 0x91f04e02008001ee570b80c0e0200831c06020097cb04107b848f60200800b00f73d05c060e008001ee17019e404012083dc240301004d85807b8482e3603808020f70905c0601001e01ee120b80c04013b83dc241701808020f3b385c060e008001e757188482e0d0100400e120190002002c03dce8310b80c1c0100385c102701004000f7
  | 7, 0, 5 => 0x92140602008001ee052b85c060200801d080307004005807ba0c241701808020f70905c06020080104e170181c02392083dc241701808020f40b95c2e0307004000c70905c0680008001ee120b80c02003283dc24171b038020007b848fe0301004000670905c067e010041ee120b9f404010003dc24171a808021807b8482e2701004e20f7
  | 7, 0, 6 => 0x4682c06020080012e174600c04012083dc2e0301004004104b8482e030122c420f7188482e030b00802e1201840020007a29c241701a2402000cb848ce0303808020674405c0602008001ee030380802582083dc24170980c760107b8c42e0301070004170900c04010021c1ee120b80c04014303dc241701838020f2db95c2e0d01004000c7
  | 7, 0, 7 => 0x905c1c01002441ee960905c06020083dc2e034a930024107b95c2e1301808020c70905c0694010041ee93188482e03008e5d24120b80c040107b8482e0701005220f7188480601000e4b0e120b8ec02000c03dc240325840020007b8480690008011e0f70905c4403008e41ee123380c1c0100019c060e00800b04107b8482e03010011c0f7
  | 7, 0, 8 => 0x905c0601002781ee170400c0e020083dc249d01808020007ba4c621201808025872b85c04010006018e120b80c0e020e03dcb80301004004107ba34160a01004000f70b8280401001041ee121100c04012c03dc2e1301804724107b8482e0301005380f70900c04010026c1ee9a0905c06020083dd32120b80d30010038482e074b808020f7
  | 7, 0, 9 => 0x919c2603010040ce120b80802180796dc260301004b04107b8482e2501004be0f7188482e0301004cce310905c063501005c2e0801838020007b848060100054b00f70900c0ea2010041ee120b80c42001c83dc24a113808020007b85c02001c860820f70905c060200a801ee120b80c1c1c0003dc060214804004107b8c4249f0b80c04017
  | 7, 0, 10 => 0x905c06020083d52e120b80c04015403dc2e0301004001407b8482e03010054e0f70919c0401000600ce120180842002c03dc040100060b04107b85c064000800820f70905c060e009c41ee120ba981c010003dc2e0301004820f16384804290d004000f70b89c9801001041ee120b8f480010003dd4a310905c060200b8482e035200400a37
  | 7, 0, 11 => 0x905d5c03010041ee12019e41c012c03dc2417018b81c0107b8482e03012b4000f70905c064c008001ee170404c06020083dc62120b89c1c010038482e0356008020f7188482e031d80400e120b8941c010003dc2e035583802000638482e1301808380f7188482e270380802e125500c20010003dc240401804003907b8482e2503808020f7
  | 7, 0, 12 => 0xb80c0401002cc1ee120b80c0ea40083dc241759008020007b8482e03011b8000f70905c064c009b01ee123388806020083dc62120b8d8040100385c100200800300f70905c0601002c41ee120b80c1c015803dc24170100400af07b8482e032a004e21970905c041c000601ee930905c4e020083dc241701804003951b8482e0707004300f7
  | 7, 0, 13 => 0x905c2625010041ee120b80c025f1c83dc62120b80c04012db80c1c01001601e0c70914c060e008001ee120b80c04015c03dc2e03012dc384107b85c061b00800720f71885c0601000e482e120b80802710c03dc2eb601004004107b848060200800b0a37092a84e02008001ee120b80d6a020083dc241713804006507b8482e03010041eb47
  | 7, 0, 14 => 0x905c06c0008001ee170180400152083dc240b1381c040107bafc0602008017c0f7498c42e030100482e120b80c04bd0003dc06020d804005807b8482e03070041e5d71880c04010016082e125e00c04010003dc2e0303930024107b85c440301004820f70905c06bb520041ee120180802552c03dd42030100400ba07b85c060e008001eb97
  | 7, 0, 15 => 0x900c0489008000ce310905c06020e001c62120b80c0e0e00b85c060210800820f70b8200624008001ee120b84c5a020083dd86120b80c040100385c069501004820f7093080602008001ee1701838020006019c241701809820007b8482e0a01004000970900c3e01001601ee310905c040100245c242500800725807b848162707004000f7
  | 7, 1, 0 => 0x905c06c8010041ee930905c060e0083dc2e0326038020007b85c260326004820f70900c04c7001601ee121100c04100083dc241701808020c163b182e0301004000c76280c2001001041ee120b80c04016203dc24174600c040107b8482e0301004000970905c1a01000e41ee840b80cf20e0083dc62170400c04010038482e032c808020f7
  | 7, 1, 1 => 0xb89c0401361041ee120b80d98010003dc24031a808020f0338482e0365100020f70200c0401001041ee120180878010003dc2e4c00800304107b8482e0365808020f70b80cf20e009041ee120b80d94020083dd1a0b13808020007b8481a0200800b00f70905c0607009941ee31093242e0301005c241701a54980107b8c424170180802717
  | 7, 1, 2 => 0x900c2c02009601ee126688c06020083dc2e0301004aa4107b8c4241707004001870180838002c1041ee120b89c98010003dc241713984040107b8c4241703808021870b80c04010010546e310905c260307005c241701858023907b848065400800b0197188482e250100400e120180852010003dc24c501984200107b85c061c000e4820f7
  | 7, 1, 3 => 0x905c06011c9981ee1701808020068031c2417018d4023907b8482e0100194300f70905c06ab0080032e170106c34010003dc24cf01808020007b85c061f00800820f70b80c04012f9041ee120b9ec04010003dc62120b80d48010038482e1301804ca0f70905c06ce008001ee930905c04010c03dcce080180802000338482e0320004000f7
  | 7, 1, 4 => 0x900c0401331601ee120b89cf2020083dc24031a808025807b8c4240b13808020074682c0607010041ee120bb5406020083dc24170180802d407b8482e3d07004000f71280802002c1041ee310b80c980100105da61701838020007b8482e0307005400f70b9fc06020080018e120b8f40e020083dc24170180802d207b8482e0301344000f7
  | 7, 1, 5 => 0x905c1c1a008001ee1701838026c2083dc24170180802006db8482e03012dc380f70905c4e07008e41ee120b81c041a0083dc24176680c1c0107b8482e0301005b40f74682c060e008001ee120b80db2010003dc2e0307004004107b85c06d800800820f70905c06ac0f8041ee1213808025f2c03dc24030800400d707b849ac0200800b00f7
  | 7, 1, 6 => 0x905dbe03010041ee12018ec02002c03dc241713808020004b8482e3600800720f70905cc603070041ee0401808020007831c24172301c040107b8482e0330838020f70909c0e02009601ee17019e41c0107831c24ae12808025807b8482e0303930020f70905dbc03010041ee120b80dba010003dc24176e00c040107b85c1a0200800820f7
  | 7, 1, 7 => 0x905c06011c83cb6e121b00802002c03dc241701a54040107b8200602008001e06771849c4030100400e120b950340100065c62120b80c020032b848080301004000c74682c2603010041ee120b80c02000a83dcae1701804003906385c060270800820f70905c06e0008001ee121383802002c03dd081701858040107b85c06540080082197
  | 7, 1, 8 => 0x93a00602008001ee120180802580796dc241701808020f73b85c040136060820f70905c0607258041ee123380c02001c819c2427010a4020007b80c02001c960820f70580c0401000300ce120400c040100019dcc0b01808020007b85c060200801ca0f70b80dc80e008001ee8d0580802000c03dcae0301004005806385c061601004820f7
  | 7, 1, 9 => 0x93b40401001601ee120b89c80010003dc240401808020007b84846ec01808020f718a4824170180802e120b93002000c03dc240307004be5807b8482e6101004300f70b80c3e010003c18e120b80c02007583dc245c01808020051b85c06ea00800820f70b80c981c001041ee120b80400394883dc24177480c040107b8482e1301930020f7
  | 7, 1, 10 => 0xb8200601000e41ee120b80c02007a03dc241701bcc020007b849e40301004000f70905c060200bc41ee170180802662083dc240200801225807b85c063501004820f70905c060200bc01ee120b80c38001c83dc2e030700400ef07b8482e2701004d80f7093b82603010041ee96188482e0301005c241701950420007b8c4241701a5004017
  | 7, 1, 11 => 0x905c06020083df4e080180802002c03dc24170980c04017cb8482e0307004000970905c0601388e41ee310905c7a0200801c240301070005807ba102e2707004000f70900c0e0e009601ee120b80c0e0200825c24177c008020007b80c041b14804000f70905dee01000e41ee127b00dea010003dc240301004004a07b8482e0e24004000f7
  | 7, 1, 12 => 0x905c1407010041ee170200c040100031c2e2707004004107ba3416031d804000f70b80c7601001041ee120b8cc06020083dc240214bfc020007b848060200bf8b00f70905c0601003f41ee310905d9a0301005c2e0307004001507b8482e0301005f80f70b89c0e02009041ee170180836010003dc628d0580c04010038482e030100400fb7
  | 7, 1, 13 => 0x900c0e02148041ee122e00c1c010003dc2e0301004010107b8482e0a07004000f7188482e270080072e120b834040100031c62120b80834010038482e030f804000f71885c0602009b082e170180803002083dc241712804003907b84804012f860b00f70900c1c3c008001ee122e00c0e020083dc24173c808021807b8480602009c4b00f7
  | 7, 1, 14 => 0x900c0401831601ee121280802002c03dc62120b80c98010038c424173180c04017188482e033080802e121380802005f03dc241701840420007b8482f0501808020f70b8200602008000ce120183852010003dc2e0301006084107b8498a0300802060f70b8d80401001041ef020b80c04010003dc241703804721807b849ec0308004000f7
  | 7, 1, 15 => 0x905c0602638001ee120b89c02000a83dc2e0301004820f2db8480e0200860b00f70905c0607200041ee120b80db0010003dc241701838020f16385c0616010041e0c7093980602008000ce120b80c050a0003dc24178480c040107ba4c62120b89c040170904c060e009601ee128400c02008383dc62121380802002c38482e130180802097
  | 7, 2, 0 => 0x904c0602148041ee120180802522c03dc240352004005807b8482e2701084000f70905e1c03010041ee17018080200869d5cce03010040041033848060200802180f70900ca8290080032e120b80c1c013603dc240301006165807b8482e035d808020f73a05c060e008001ee12338f4040100019c240e00800305807b8482e020080030097
  | 7, 2, 1 => 0x193002002c1041ee170181c1c012083dc24170980c800107b8482ed501838020f70b8207a02008001ee310900c04012f961c241701c40040107b8c42417019e404017090085201000601ee126289c20010003dc241701809c20007b848162700800720f70905c060e688001ee170100400912083dd08170181c1c0107b85c060200c3c820f7
  | 7, 2, 2 => 0x18848060701004b0e170180802712083dd26120b80c023907b8482e02009b0300f70905c26038b0041ee120b80c04018a83dc2e0301450004107b800080301004000c60b80c041c361041ee120bc4c04010003dc241720004001807b848082701004000f7188482e030380472e120b80c05120003dc241701808031107b8482e273c838020f7
  | 7, 2, 3 => 0x905c063b0080012e120b89c04012a83dc24170181c021507ba4c62120b80c1c017000200602008000cc120b80dd4010003dc2e0301004820f8d38482e0326070000f70b89c1c010003c18e120b80e32010003dc62120183802002c38482e0355804011870909c0401001241ee120b888060e0083dd08170980c1c0107b8482e038b808020f7
  | 7, 2, 4 => 0x905dac02008001ee12018a4020007865c2e03010063a4107b8482e03640ec020f70b84c060e009041ee171380836010003dc621713808020020b8482e2301808020f70905c0660010041ee120b80ca8020096dc2e2501004004107b8493e1701808020f7498480602009601ee840b83802000c03dc2e038e038020007b8482f1b01004000f7
  | 7, 2, 5 => 0x9010061f008001ee310900c042900801c2417050ec020007b8482e0307084000f70b83802000c1041ee120b89c3e010003dc240300800ca5807ba94241701808020f718848b8030100400e120b80c0e021083dc2e0701004304107b85e3e0301004000f7188482e0a0100400e120b80c04018f03dc241713808025f07b8c424170980c02397
  | 7, 2, 6 => 0x905c0726008001ee120bc9406020083dc160301004000f04b8482f2401004000f7188482e030100458e1701a9002002083dc24c5018d4040107b8482e0391808020f718848260301004b0e120b80c48010003dc24170880c040107b8498a0303840020f70905c0722010001ef210b80c02000a83dc62120b80400390c38482e0301006400f7
  | 7, 2, 7 => 0x905c06541080032e120200c1c010003dc62120b80c04013638482e0301006000f70902c06020080012e120b80e54020083dd26310905c04010c38482e031d804000f7090100607010041ef290b80c04010003dc62120100400182c38c4241701900020070905c2603008541ee120bca006020083dc24179380c040107b8482eae12808020f7
  | 7, 2, 8 => 0x905c0421000601ee314205c060e00801c2e0303838020f0638482e030700400a370905c7a01000e41ee120203404010003dc162701004004107b8482e0301006080f70905c06070100546e120b80c0401004b9c24170980c042107b910246701808020070905c02000a8601ee120b80802009683de58120b80c040107b8482e03014ac000f7
  | 7, 2, 9 => 0x909404012f9601ee050b80c1c010003dc243d01004005807b85c06070106c020f71885c06070100482e120b80802009803dc241701838025507b8482ecd01804720f70905c4e540080032e120b80c020097865c2e0301108020007ba34160300800720f70905df00e008001ee126284c06100083dc24230181c040107b848160a01004000f7
  | 7, 2, 10 => 0xb80c9801004d01ee120b80c1c012f83dc24170181c3e0107bb18160301004000f74205c0601001941ee120b80e66010003dc241701808033207b85c4e020e000820f7090102603010041ee170186c1c010003dc62120b80db2010038482e1a00800720f70b80c026c1c9041ee310b80c1c0100105c241701cc4020007b8498a1000800300f7
  | 7, 2, 11 => 0x188482e220180802e121380400392c03dc24020d004005807b80c040136160820f70905c0601004d41ee120b98c06011c83dc241701984023907b848080200800300f70905c060200c3c1ee123380c800100019c24173c838021807b8482eed01004000f70905c4e16010041ee930b80c04012083dc24cd01808025807b800242301808020f6
  | 7, 2, 12 => 0x918c0602009601ee120198404012c03dc2e032a06c02000cb8484a0e00800b00f70908c2603010041ee120b80c4c020083dd1a0301004004907b848060200802720f70905c1a1f008001ee120180802009c019c241701808033707b8482e039b008020f70b84c060e0083c18e170180400652083dc242503808025807b848081e01004000f7
  | 7, 2, 13 => 0x905c4e35010041ee120b80c041c3603dc24170681c040107b85c160301004000970b8200640008001ef3c0905c060200801c240301004013b07b8482e0200954300f70905c0401004e81ee170400c04010003dc24ae01808025807b85c26030106c020f70b83802000c03c18e310b84c060200905c240326004005807b8c424170180400157
  | 7, 2, 14 => 0x900c025f1c9601ee3109314061000801c2417019e4023907b8482e0303950021970905c06020083e34e120b87c02000c03dc241701004be1807b849921701808020f70900c04012c03d68e120b8341c010003dc2e020d804001807b8c4241701808420070905c06028a0001ee120b84c061f0083dc621701004001820b8482e0301005fc0f7
  | 7, 2, 15 => 0x905c06020083e7ce12019e404012c03dc2417018b8040107b82c4e02008001e0c71884808030100400e122e00d48010003dc241701808031d07b848162201808020f70b80c0e020e1041ee310905c067907005c241701808030607b8482e2501004000f70b80c04ab0080018e120b80c04011583de7a120b80c0401003848262501004b00f7
  | 7, 3, 0 => 0x905c0601000e412e74a285c060200801c241701808030b07b82c060200802880f70900c0e011c9601ee171e80802002083dc24170180802b007b8498a3608004000f70905c06011cd0c1ee1201b0002002c03dc241701d0804012dba844e0200800820f70905c060200d041ee120b80c0200a04fdc2e0307070004107b8482e271d804000f7
  | 7, 3, 1 => 0x5c061b008001e1971885c060e0080018e570b89c040100031c241701004014907b8c42417a4008020070bb340602009041ee120b80cf2013283dc240320004000f0338480602008028f467
  | 8, 0, 0 => 0x4205c060207004000f80905c06ab07004000f80919c2e0320004000f80900c0401001617c0f80900ca80214804000f80905c06e401004000f800048162701004000f70905c0602a5804000f80905c4e02008001e0680005c064c00800820f70905c160307004000f80905c060220004000f80905c160303808020f8a505c060200800820f80905c0602008021a0f80905c0401000e4300f8
  | 8, 0, 1 => 0x900c0401001601e1980905c0602008001e0980905c160200800300f80905e980303808020f80905c06027a804000f8188482e0301004003980905c060200801de0f80b80c040e00800820f81895c241701808020084685c160301004000f80024c241701808020f70905c161301808020f80905c0601000e41e1980905c060200802700f8000c424170183802007000c424170181c04017
  | 8, 0, 2 => 0x4c8482e0301004000f8000c4241701004001870905c4e0200800820f80905c0607010041e0680905c0602008002a0f8908482e0300800720f80905c4e0200800b00f80905c0602008029c0f8000c424170980c040170905e9a0301004000f8420482e2701004000f86285c060200800820f80900d200200800b00f80905c0602008028e0f80905e980307004000f8000482e0300800ca0f7
  | 8, 0, 3 => 0x234160301004000f7a5048b80301004000f80905c2603010041e0683a0482e0301004000f80905c06020097cb00f80905c067901038020f8188482e0b0180802008718c4241701808020080905d9a0303808020f8630482e0301004000f846848060200800b00f809094060200800b00f809314060208004000f81884a8a170180802008468482e0300800720f80905c060e008001e068
  | 8, 0, 4 => 0x905c060e00800b00f80905c060200801ae0f80905c4e5401004000f80905c0602008025e0f80b80c0401001041e1980b80c040e008001e0c8188482e0301260020080905c060701004b00f8000482e2700800720f7420482e0307004000f80005c0602009b0820f7188482ee201808020080919c2e2701004000f8420482e0303808020f80905c0401000601e068000482ecd01808020f7
  | 8, 0, 5 => 0x498c4241701808020f80905e9e0301004000f80905cb80301004000f8188482f4c01808020080905c06020f804000f818848060200800b00f80905c060200802060f80905c060e00800820f8000484e0200800b00f7000482e0326004000f7000482e6301808020f7000482e0330808020f70b80c040100105740f80905c060701004820f80905d9a1301808020f8188482e0300800720f8
  | 8, 0, 6 => 0xa98482e0301004000f8188482e0301004000680905c260301004820f80905c060200802880f80b80ca8020d804000f80905c0602a9004000f8420482e0200800300f80905c071c01004000f80905c260301004b00f80905cfe0301004000f80905c4e02008001e0c80905c060214804000f80905c075101004000f80905c060200801a00f8420482e1301808020f8a80482e0301004000f8
  | 8, 0, 7 => 0x2b8482e0300800720f80905c065407004000f80905c06540100400198aa8482e0301004000f80905c06072a008020f8aa0482e0301004000f80919c2e0307004000f8000482e0303804720f70900c0401001611e0f80919c2e0303808020f80905c040100060820f80905c4e0208004000f80004806020097cb00f7000482e033c808020f74685c060200800820f80905c040100060b00f8
  | 8, 0, 8 => 0x48b80301004000f7000482e1301804720f718a10241701808020080902c0602008001e0680905c0607010041e0c80900c0401000e4b00f80919c2e1301808020f80905c060e7a804000f80005c4e0200800820f72b848060200800b00f80905c0602008001ea3800048060e00800b00f70905dd80307004000f8000482e03010040009700048060701004b00f70905dd80303808020f8
  | 8, 0, 9 => 0x905c060701040020f8000482e03010041e2c70905ca80200800300f80905c06020d804000f800048260301004b00f7188482e030100400418028482e0301004000f8000482e01000e4300f700048060214804000f70905eac0301004000f8188482e0301004005880905c26032a008020f80919c2e0200800300f81885c060200800820f80905c060e008001e0c80905c0602008017c0f8
  | 8, 0, 10 => 0x905c060200801740f8093142e0308004000f8095602e0303808020f80905c069001004000f80905c160300800720f80905c0601000e41f3f80905c2603010041e0c8094202e0300800720f8000482e0301004d80f70905c060200802ae0f8a50482e030100400a380b80c0401001041e7580905c060e08004000f800048040100060b00f7000482e0320004000f7093d82e0301004000f8
  | 8, 0, 11 => 0x905c0654008001e1980005c060e00800820f7468482e0a01004000f818848ce1701808020080905c0601000e60e0f80905c260301040020f80005c060701004820f70905c080301004000f80902c060200800b00f80905c4e0207004000f80905eb20301004000f80905c06021d804000f8095602e0307004000f8002102e0307004000f70905c0401000601e0c8468482e030100400098
  | 8, 0, 12 => 0x905c4a0301004000f8000c424030100400587188482eec01808020080956c2e1301808020f8000482e2201808020f7a50482e0307004000f80b80c0401000e4820f80905c060200800920f8188482e032a00802008a50482e0303808020f82b85c060200800820f8093142e2701004000f80905c0602008001f5a80905c041000800300f8000c424170180400397908482e0301004000f8
  | 8, 0, 13 => 0x905c0610008001e1980905c0601000e41e0680905c5a0301004000f80905c074203808020f80905c4a0200800b00f8000482e0301084000f70005c040100060820f709530060200800b00f8188482e0301004000c80005c260301004820f70bd70060200800820f8000482e03008002a0f70905c060244804000f80905e980300800720f80024c62120b80c040170905c06020e000820f8
  | 8, 0, 14 => 0x3385c100301004000f8093142e0307004000f80905c060200802be0f80b82c060200800820f80905c060701004aa0f8093142e0303808020f800048080301004000f7000482e033c838020f70900c0401001601e068095782e0301004000f8188482e0301040020080905eba0301004000f84c8c4241701808020080905c0602108001e198000498a0308004000f70905c060701038020f8
  | 8, 0, 15 => 0x482e0301004be0f70905c040e00800300f83d0482e0301004000f80005c06020d804000f7420482e0300800720f8000c42e0301004004170905c0602008001e7582b85c0602008001e0c8000482e0301004aa0f73a0c424170180802008b00482e0301004000f80905c260301038020f80005c060e008001e0c71884ab0170180802008000482e030100400a370905c4e02008001e198
  | 8, 1, 0 => 0x95882e0301004000f80919c0602008001e0680bd30060200800820f8093142e0200800300f80905c0601000e4820f818d282417018080200842048060200800b00f80905c060252004000f80905c0602008001f6180905c0602008011e0f8000482e030f804000f70b80c040100106680f82b8482e0301004000c80905c0601000e4b00f8093142e1301808020f80900c0401001601f468
  | 8, 1, 1 => 0x905c100301004000f8000482e032a00400197188482e0301038020080905c06070b008020f80905c060e008001e1980905c060200802c80f80b80c0401001041e0680905c0607010041e1980905c0602008001f6385f848060200800b00f8093d82e0307004000f80905c060100500720f80b80c980200800820f80900c040100160820f8468482e2701004000f8000484a0200800b00f7
  | 8, 1, 2 => 0x905c2603010041e1980919c060200800b00f80905c060200800ca0f82d0482e0303808020f80959c2e0301004000f8000482e030b008020f70905c065400800720f8188498a1701808020080905ecc0301004000f80005c06020e000820f75085c060200800820f8095942e0301004000f80919c2e0300800720f80905eb80301004000f80b82c0602008001e0c8a98c424170180802008
  | 8, 1, 3 => 0x905c0602008001f3f8093b0060200800b00f8094202e0301004000f8468482e0307004000f8093142e3601004000f84205c060200800820f80905c0401000601e198468482e0303808020f80900ca80200800b00f80905c06071a808020f8095142e0301004000f80905c0602008001f1880900c0410008001e068000480601000e4b00f70905dd80300800720f8188482e2701004000f8
  | 8, 1, 4 => 0xb58482e1301808020f80905c0602008001eb980900c0401001601e0c80905c0601000e42a0f8095a82e0301004000f80900c04010051cb00f8380482e0301004000f80905ed21301808020f8b40482e0301004000f8000482e0301004cc0f7000482e031a808020f70905e9a0300800720f80919c2e0301004000680905c0601000e41e0c8718482e0301004000f80b80c040100160820f8
  | 8, 1, 5 => 0x900c041000800b00f80905c060200802680f8000482e2707004000f7000482e031d804000f7468482e0200800300f80905c064c00800820f80b80c040100434820f8000482e2703808020f70905c06024c004000f80905c0602008020e0f8468482e1301808020f80905c061000800720f80905ed80301004000f8091882e0303808020f80905dc40301004000f80905c060255804000f8
  | 8, 1, 6 => 0x3385c060200800820f80015c2e0301004000c70905c4e0200800720f82b848080301004000f80919c2e3d01004000f8188482e0307004000f82b8482e2701004000f80905c0607010041e5b8095602e0300800720f8188482e030100400198220482e0301004000f8a50482e0352004000f80905c060200800180680905cf80301004000f8188482e0303808020f8093982e0301004000f8
  | 8, 1, 7 => 0x2b8482e030f804000f8a5048060200800b00f8188482e0200800300f8000482e0200801220f70905d9aec01808020f80905ca8020d004000f8188482e1301808020f800048ce030100400067a50482e0300800720f80000c040100160820f70bbb0060200800820f80b80ca80200800820f8000482e03010041e5b70905c064c01004000f80005c0601000e4820f709560060200800b00f8
  | 8, 1, 8 => 0x905edc0301004000f80905c0602008001f4682b8482e0307004000f80905c060701004720f80905c162701004000f82b8482e0303808020f80005c100301004000f7000482e0301070000f7000482e0303838020f7468482e031d804000f80905c064b01004000f8092842e0301004000f80b80c0401001041e0c8095b42e0301004000f80905c0602008001e8a818a3424170180802008
  | 8, 1, 9 => 0x46848160301004000f8ac05c060200800820f8000482e1301838020f7000c424171380802007093142e0300800720f8095c42e0301004000f8000482e2501004000f70900c040e00800b00f80905c0602009c41e198698482e0301004000f8b80482e0301004000f82b8482e0d01004000f80905c0602008001f6f80905c060e00800720f80b80c041000800820f8000482e0301004e20f7
  | 8, 1, 10 => 0x905c060e008001f188000482e0352004000f70905c060200802800f82b8482e0200800300f80905c0602009b0820f80905c260301004720f809314060200800b00f80905c060e00800ca0f8092a82e0301004000f85f8482e0301004000f8000482e0e00800300f72b8482e1301808020f80905ecc0307004000f8000482e0701004300f70905c066101040020f8
  | 9, 0, 0 => 0x188482e0301004000f8000482e2701004000f7468482e0301004000f80905c0602008001e198093142e0301004000f80905c060207004000f8a50482e0301004000f80005c060200800820f7095602e0301004000f80905c060208004000f80905c0602008001e0c800048060200800b00f70905dd80301004000f80905c065401004000f8000482e0300800720f70919c2e0301004000f8
  | 9, 0, 1 => 0x905c060200800820f80905c060200800b00f8420482e0301004000f80905c0602008001e0680905e980301004000f8000c4241701808020070905c160301004000f8000482e0200800300f7000482e1301808020f70905c060200800720f82b8482e0301004000f8000482e0307004000f7000482e0303808020f7
  | 10, 0, 0 => 0x482e0301004000f7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 58
  | 7 => 67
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
  | 0, 0 => 0xe39ff9bff2fb33fcffdfdff5f800fffe0000000000000000000007fffffffffffffffffffffe003fff800007ffff000000000fc00003fff03fc007fe01ffe0000ff01fe07801f83fcfcff0c0007878f0f33f003de1f9f8661c733336665566719ccb2b32a
  | 0, 1 => 0xffffffffffffc000000000000000000000000001f83fcfc00003f00000fffc0ff001ff800001fffc000000000000000000000f000000000003ffff8000000007e0000000001fe003ff00fff3fffffff000000000000000001fffc000000007ffff00000000
  | 0, 2 => 0xf001fffc00003ffff80001fff871c00000000199fe7fefe0003fff800000000ff03e018180000003ffffffff80000ffffffff0ff9999bfffabff8cfff95fff7fff000000001fffffffff00000007fe6ff03cffff3fe7e7ffe0003fc000000007e000003fc3
  | 0, 3 => 0x1fe03fc0f003f07f9f80000000000000001fe0000000000038e000000000fce3ff9fd80000003fffffffff801ef0fcfffffffe00000000003f07f9f800007e00001fff8000003fc00ff000007f80ff03c0000000000001e07ffff8001f807ff003fc003
  | 0, 4 => 0x3fc0000001ffe000000000000199fe4000000003ff8000fffffff001fffffff8000000000000007e0000000000001ff9800003fffc80001fff8000cccc00001ffc640000fff80007ff8fff3ff003de1f9f8660003333000007ffff00003fff
  | 0, 5 => 0x1fffbc3ccfc00f787e7e198000cccc0000199fe40000ccabfff8000fffc0ff001ff807ff81ff33337fff50000000000000fffe0067ffffccc037fffe00a7fffff01fe079fe07c0303ff0fc007fff0000000fc000007f87e003fff8000000000ffffc000
  | 0, 6 => 0x1ff980000003f000001fe180000001fe001fe003fc00fff00007fe600000ccff200007fd60000000000007fff900003ffc0001999800003ffff80001fff800000fe01f8601f83fcfc00f0000000000000ffffffffffffffffc00cfffff80006ffffc000
  | 0, 7 => 0xffffe0003f0c03f000607fe1f8000001fffffffffc000000003f00000fffc0ff00000007ff9e003fff80000007e0000000000001fe000000003f07f9f9fe187fffffe0000000003fffffffffff807f00fc3ff03e018180780003fffffffffffffffffc000
  | 0, 8 => 0x3fffffffffffffffff87000001ff901fe003fe00fff0000666600000ffff200007ffc1ffc0007ffffffffffffffffffffe01fc03f0c03f07f9f9fe1ffff00000000001f80000000000007ffffffff0000000007ffe0003fc07f81e007e000003fc3
  | 0, 9 => 0xfffe000000000000000001fff8000ff01fe079fe07c030300f03fe0000fffc0ff001ff807ff80003ffffffff807e0ff3f3ffff001fffffc0f003f07f9f9fe187ff0001ffffe00003fffffffc3fffffffffff00001fffffffe1f800007ffe000000ff000000
  | 0, 10 => 0xfffffffffffffffffffffe0007fff00000000199fe7fefe0003c718019003413300c00808029ffffffffffff807e0ff3f3fc3f001fffc00003ffff80001fff87ff00000000199c67ffff00003ff8000fffffffffe00007fffe00003fff81e7f81fff3f003c
  | 0, 11 => 0xfff999bfffff338cfffff9957fff00ffffffffe07c030300f038e6666cccaa0000000000001e000000000007ffff00003ffc0e39ff9bff2f80000000000007fffffcdff97dfffffffffffac3ffffe6fffffccff3ffffffd61ffc0007ffff80000ffffc000
  | 0, 12 => 0xfffffffffffffffff80001ffff80333320002a0039800350007ffffffffffffff03e0181fffffffc000000007ffffffffc0000ff8000000003ff8cfff940007f1cffffff97dffffffefefffc38e7fe6cccaaccff399657fd61c7333366655667f9ccb2b32a
  | 0, 13 => 0xe39ff9bff2fb33fcffdfc0000000ffffe1e67e007bc3f3fffc0007878f0f33f003de1f9fffe1c73ffffffffe6719ccb2bfff0001fe03fc00003f07f9f9fe187fcffcdffffd99c6732cacca80007ff8f0f33f003de1f9f8661c7333fe67f5e6719ccb2b33e
  | 0, 14 => 0xe39ff9b332ab338ce6595995071cffcd9995400000000000000007ffffffff0000000000001fffc000000007ffffffffffff0e39ff9bff2ab33fcffd95ff5ffffffffffffe000000000000038e7fe6ffcbecce3399656655fffc03f807e1fffffffffffff
  | 0, 15 => 0xfffffffffffffffff80000000071cffcc0000199fe7fefeffac3ff8000fffc3ff001ff81fff9e003fc0000007ffff00003fc30ffe0003ffffffc007fe01ffe7fffff0000001fffffffffff0c38e6666cccaaccff3ff7f6655fffc03f807e1ff81f00c0c000
  | 1, 0 => 0xfffffffffffc00007fffe001f8e3ffffffffe660180101ffffc007fff0003fffffe00007ffffffffc07f81e7ffffffffffc3f1c6006400d07fffffffffffffffffffffe0780000000000003c7180190034100000000000000003fc07f81e007e0ff3f3fc3
  | 1, 1 => 0x3fc0f000007f9f80007fff000e001801ff843c0c0f33fffffff00000ffffffffffffe1ff3fffffffffff19fff2bfff0e39fffbffefff38ffe7f7f9df800fffffe0780000000000003ffffffffffff00fc000007f87fffc000000007ffffffc00000
  | 1, 2 => 0xfc00003fff0330007fc01ff407fccccdfffd5ffffffffffffc38e7ffffffffccff3ff7f7ffe1c7333366655667f9ffbfbfeb0e39999b332abffffffffffff871ccccd99955fffffffffccabc007fff0000000ffe000000061ffffc07ffff807e0ffffffc3
  | 1, 3 => 0xe38000000003ffffffffe0007fff00fe01f87fe07c000000f3c007fff00000fffc000007fffe00c00c8000080006000040000ffe0003fff0000007fffe000071cfffffffffffffffffffffc0007f80ff03cffffffffffffe000000000000007e0ff3f3fc3
  | 1, 4 => 0x1ff9800003338c800019950000000000001fe003fc00fff038e7fe6ffcbeffffffffffffe00000007f800007e0ff3f3fc0fffe0003fff000000000000007800fffe0000199fe40000ffafc007ffffffffffffe00007fffe38cccc999aa9980600404cd5
  | 1, 5 => 0xf001fffc000f003ff801f800187ffcccdfffffffc67fffffff80007878f0f33f003dfffff8661c73ff37fe5f667f9ffbfb32affffffffffffc03f07f9f80007800fffffe079ffffc0000fffc0007fe60000000000000000001fffffffffffe6719ffffffff
  | 1, 6 => 0xe39ffffffffff38ffe7f7fff80000001fff81fe0000000fff038e7fe6ffcbeccff200007fd61fff3337ffff80000000000000001ffffffffc000000001fff87e00001ffffffe003ff00fff3fff807f00000ff03e018180781c733336665566719ccb2b32a
  | 1, 7 => 0xfffe0003fffffffffffffe00007ff00000000000003ffff00000007ffff0f3ff003de1f9f867e003fc0000007ffff00003fff0e39999bff2ab33fcffdfdff50000fffe00000000000000fffffffff80ff03c00000000000001c7333366655667ffccbff32b
  | 1, 8 => 0x1e1e3ffcffc00f7ffffe19fffffffe00001fffffffff0003c007fffff03cffffffe7e7ffe1fff333667f5e6719ccf2f32a0001fffc000fffffffffffffff800fffe00001ffffc0000ff0c000000000000f003de1f9800000000007f81e007e0ff3f0000
  | 1, 9 => 0xf001fffc00003ffff80001ffe0000ff01fe07801f83fc00ff0c3fe7fe6ffffeffff3ffff7ffe0003fc000000007e000003fc30e39ff9bff2fb30007fc01ff4071cffcdff97d99fe732caffac38e6666cccaafffff99657ffe1c73ff366655667f9ffbfbfeb
  | 1, 10 => 0xffe000003f0c00000060600007e00001ffff9fe003fffcfff03fe6666fffeaffff3ffff7ffc1c7f3336665fe6719ccbff32afffffe03fc0f3ffffffffe000071ccccd9995599c67ffffcca80007878f0f33f003de1f9f8660000000000000000000003fff
  | 1, 11 => 0xff8000000003fffcffffc00007fc0001fff81fffe7fffefff00007fffff03f00fc1fe7e7f861ff3333666557fff9ffffb32affffffffffffc000000000001f800003200000660180000005000000000000000fc1fe7e7f860003ffffffff807e0ff3f3fc3
  | 1, 12 => 0xff9ff9bffff80000000000007ffffffe00001ffffc0000fffc0007ffffffffff03e0181fffffffc000000007f800ffc00000f001fffc00003ffffffffffff8000000000001ffffc0000fffc0007ff8fff3ff003de1f9ffe60003fc07f81e007e0ff3f3fc0
  | 1, 13 => 0x1fc03f0c00000000001e7800cccc00001ffffc0000fff83ff8000fffc0ff001fffffff81f83fc07fffe7ffe0ffff3ffffffe000003f03fc0f8060601e0000fffffe07801f83fcfcfffc38e7fe6cccaaffff399657fffe003fff800007ffff00c0ffff
  | 1, 14 => 0xfc0000003f03fc0000601ffe7800fffe00001ffffffcfcfffc00000000000000fc000000001fffc03f807e1ff81f00c0ffff0001fe03ffffc03f07f9f9fe1f800fffe00001ffffc0000ffffc71801900341331cc669a99abe38c000000001980600404000
  | 1, 15 => 0x1fe007ffcccdfffff99c6732caccabfff807f00fc3ff03fffff8079e000ccc80000000e600000001fffffe03ffff0000000000000780333320002a0000000000003fffe666fffea00000000000001f800007ffe07f800ffc03ffc
  | 2, 0 => 0xf00001fc00003fc0f8000001e071ccccdff97d99c67fefecca83fe7f80ff03cffff3ffff7f860003fff800006671900003ffffffe01ffffffffc0fffffe01e7fff000000001ffffffcfc00000007ffffffff0000000007f861c73fffe665566719ccb2bfff
  | 2, 1 => 0xe39ff9bff2fb338ce6595ff587e0ffcdfff81fffe7ff00ffffffffffffffff0000000007ffe1ffc0007ffff80000ff3f00000fff999b332ab338cfffff9950000f0ffe1fe7e007bc3f3f0fc3fe7fe6fffeaffff3ffe57ffffffffff807e1fffff00c0ffff
  | 2, 2 => 0xe380003ff20333fcffdfdff40000cc01fe05001f83fcfcff0bc01800000000001cc001a80000003fffffffff801ef0fcfc330fc00003fff03fc007ffffffe0000f0f1e1e67fe07fc3f3f0fc38e000000000cce33996500001ff3ff37ffff007e0ff3f3fc3
  | 2, 3 => 0xfffe000000003fff07fff8000071ccccdfffff99c6732cacca838e7ffffffffcce3399656655fffffc07f81e007e0ff3f3fc30fc00003fff03fc007fe01fff871cffffffffe00000000000000007f800000000fc1fe7e00000000000000000000000000000
  | 2, 4 => 0xff9ff9bffffbff8cfff95fff0000ff01fe07801f83fcfcfffc3fe7fe6ffffeff001ff807ff81f800007ffe07f81fffc0fffc0e01ff9bff20333fcffc01ff58000fff1ffe7fe007bfff3ffcffff807f00fc3fffffffff8079e38c00c999aa99806334d4014
  | 2, 5 => 0x3fc0f8060601e7ffffffffff800000000000003c0fffff0003f00ffe000000061fff3337fffffffffffffffff0001e1e3fffffc00f787e7e19871c00000000199fe732ca0003fff800000000fffffffff8079ff8c00cfffe0ff806ffc07ffc
  | 2, 6 => 0xe39999b332abff8fe679799f071cffcdff97d99c67fecaffabfffffff00fffff03e0181807e0003fc07f81e0000000003fc30001fe03fc0f003f000000000071ccccd9995599c6732cafffc0007f80ff03c00fc1ffffff87e07ffff80000007ff003fc003
  | 2, 7 => 0xfffe01fc03f0c000000000000071c0000000000000000000000000000000000ffffffffffffe0000000000007fffffffffffc0ffe0003ffffc00007fffe000781ffffe0007e01ffc00ff00003ff8000fffffff03fffff807800000000000000000ffffc000
  | 2, 8 => 0xffffffffffffc00007fffe00007ff0001ffffe0000000000000000000000000fffffffff800000000007ffff80000000000000ff8019803f0bfc0c8060401e7ffffffffffff99fe7fefeffac38e7fffcccbfcce3399656657ffffffffffffff81f00c0c03c
  | 2, 9 => 0xfc1fe03ffff3fc007fe01ffe781f00fe000060007c00030003fff807ffffc3ff03fff81fff9ffffffffffffff800ffc03ffc0001fe03fc0f000007f801fe07fff0001fff81ffffffffffff3c0fffff0003f00fc0007e00060000000000007f800ffc03ffc
  | 2, 10 => 0x3e0000000fc0000001fe0007fe0fffffff81fe003ff00fff3fffffffffffffffffffffff87ffffffffffffffffffffffffc0fc00003fff03ffffffffffff8000ff01fe00001f83fc00ff0fc007fff00000ff00000007ff9fffffc07fffe7ffffffffffff
  | 2, 11 => 0x1fffc000fc000000000001f800000000001ffffffcfc00000007f8000000fffc000007ffe1f83ffffffffff800ffc03ffffff9fffffffabfffffff95fffffe0fffffff8000000000000003f0000000000fffc1fffe0001ff83ffffffe07ffffffc03fff
  | 2, 12 => 0xfffffffffffffffffff9f9fff87e00001fff81fff83fffcfff3ff00000fffc0fffffff807ff8000000000000007ff003fc003f0000000000000000000000007fe0ffffffff9ffffffffcfffc3f07f80ffffc0000000000001ffffffffffe07ffffffffffff
  | 2, 13 => 0x1fe000000000000000000007e0ff01fff81fff83ff00ffffc007f80ff03cffffffe7e7f87fffffffffffffffe0ffff3fffffff999bfffabffffffffffff7fe0000000001fffffff000003ffffffffffffffe33ffe57ffdfffffffffffffffffffffffff
  | 2, 14 => 0x3fffffffffffffffffff807ffffffffffff81e7ffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5ebdff9bff2fb77fdffdfdff5fc90fffeaab81552540000aaf00002aab555c0556d4aa287ffff243fffaaae07ffff55143fff8fc0aaaffff03fd207fe01ffe224aff01fe078abfabfcfcff0c892f878f0f33f027de1f9f8663c733336665566719ccb2b32a
  | 0, 1 => 0xffffffffffffeaa4ad575f55e224aaa0154078abfabfcfc550e3f02aabfffc0ff481ff807ff9fffeaaa5551fd5495aaebc000f921555000003ffffaa8a0aa1c7e05557fff81fe903ff00fff3ffffffffffffaa92b55d7d579fffeaaa5551ffffffffffd543
  | 0, 2 => 0xf921fffd55703ffffaa8a1fffaf5eaa895507dbbfeffefe550eeda805400a03aa02a018180000001555aaae00000000002abc9ff9bbbffffabffacfff95fff7fffaaa95547ffffffffff550f76d7fefff5fcffff7fe7e7ffe8003fc02a8002afea55143fc3
  | 0, 3 => 0x4495fe03fc0f157f57f9f9fe1c4805556aab81fe9015400fff0f9ed454a8a3bfce7ff9fdaa064497d7dfaff9f813ef0fcfebfffff5552aa8ffffffffffeaa1c7e05557fff81fe903ff00fff11257f80ff03c0090154565500e07eaaa0001f805bf003fc003
  | 0, 4 => 0x8900aaad55703fd202a801ffe2c10aa8800001bbfed5450550e3f7aaabfffffff481ffd7fff8892aa805501e2afeaff3f1543d921ffbd55703fffdaa8a1fffcc90dddeaab81ffd655440fff99b7fff8fff3ff0b7df5fffd673243777aaae07ff7b55143fff
  | 0, 5 => 0x7a6bfffbd7ecfe2dff87e7f5dac10eecc88901bbfed5450ddafffffffffffffffdabffd7fff93ff3777ffff555411aae2aabca7de0066aadfc88025575e00a5db555a8ab407540540303aa03e487fff555c0ffffeaa287ffff243fffaaae05549500002abc
  | 0, 6 => 0xd921ffbd55703fffdaa8a1fffc6c05557feb81fe903fc00fff16087fe655480ddff6aa287fd7b243ff7aaae07fffb55143fff182199991120377bdaa8a1bb5a24aaa5754bf8abfabfcfc55fc000000000000556d4aa282a864dbc0085551f80004aaebc000
  | 0, 7 => 0x424bfe015680d57f52aea7fe1fc90aaa800001ffffd5450550e3f02aabfffc0ff481ff807ff9f243fffaaae07ffff55143fff4495fe03fc0f157f57f9f9fe1836f5557ffffe00002abafaaf2eda807f00fc3aa02a018180780001555aaae02ab6a55143fff
  | 0, 8 => 0x155b52a8a0aa1c7c05557ffb81fe903fe00fff36487fef555c0ffff6aa287ffe0dbc0005551faab6affffd543bb6a01fc03f0ffdbfaaea6abfffffaaa95547ffffffffff550c0002aab555c00000000005578892bfc07f81e2afeaff3f3fc3
  | 0, 9 => 0xffff5552aa8feaa4ad575e000224aff01fe07801202a8acaa037ff7fefffffeffda3ffd77ff8892bfd5ffafe2afeaff3f3ffffdb5fffffd7f3ffffff9f9fff836f00015547e00002abaf00001b7aaabfffff0000155d7d5791f81555fffe07fa40ffc03ffc
  | 0, 10 => 0xfffffffffffffffffffffffffffffaaa95547ffffffffff550e8508019003412200800808029ffffffffffffffffffffffffffdb5fffffd7f3ffffff9f9fff8f7f88895547f99c67bbef44081b78000aaa3f556d5ffffaa877b6803fd52fe55015aa2b003c
  | 0, 11 => 0x1eff999bbbaff338cf77df9955db500fe01f8754054030300f17af7766eecbe8892355574451f243fffaaae07ffff55143fff5ebdff9bff2fa2248d555d5547fffffedffd7ffffffffffffad7bfffe6ffebfddff7ffffffd60dbc0005551f80000aaebc000
  | 0, 12 => 0xfffffffffffffffffffffffffb00322200002a0029800350006edaaaff55fc3aa02a0181d579fffeaaa5551ffffffffffd5439ff91112aa8abffacfff94aa17fdeffffffbfdffffffefefffd78e7fe6ddcaaddff7bb6d7fd6bc73bb3666556effbddb6b76b
  | 0, 13 => 0x5ebdff9bff2fb77fdffdfdff59125f5f7ebfe7e04fbc3f3fafc892f878f0f33f027de1f9f8663c73777eeef566719ccb2bbbe4495fe03fc0f157f57f9f9fe1effeffdfffffddde67bbeeeef9892fff8f5f33f0b7de1f9fd663c73337e66f566719ccb2b33e
  | 0, 14 => 0x5e39ff9b772ab33cce6595dd52f1cffcdbb95511246228aaaa00002aab555c00000000005579fffeaaa5551ffffffffffd5435eb9ff9bff2ab77fdffdb5ff5fffffffffffff55256abafaaf17af7fe6ffcbeccf33dd77775576d403f807e1ffb7f55d4d57f
  | 0, 15 => 0xfffffffffffffffffffffffffaf5effcdff97dbbfeffefeffae3f2aaabfffc3ff481ff81fff9f243fea2a8007ffff55143fc38fdeaaafffffffd207ff5fffe7fffffa9ff47ffffffffffff0d7af7766eecbeddff7ff7f6ed776d403f807e1d501500c0c03c
  | 1, 0 => 0x6de0002aa8fc00005575e00050a15576aaf82440100101aaf3e487fff555c0ffffeaa287ffffffffea7fd1ffffffffffffc3a142006400d05ddb72aaa2aabfffffffffffff55256abafaaf28508019003412200800808028892bfc07f81e2afeaff3f3fc3
  | 1, 1 => 0x4940002a80f00000551580004c90000e001801e90414000533fffffffffffffffffffffffff3ff3777ffff57ff59fff2bffe7efffffbffefff3dfff7fffddfedafffffebf955256a8acaaf3ffffffffffffffffffffffffffffeaaa5551ffffffffffd543
  | 1, 2 => 0x8fc0aaaffff03fd207fe01ffe4ffcdddffffd5ffdefffdafffd7af7fefffdfeddff7ff7f7ffe3c73333666556ef7bddb6b76b1e39999b332ab77bdeedb5bb58f1ccccd99955bbdef76daddadc0855540000000b7e002800068dbffc07fd1faafeaffffffc3
  | 1, 3 => 0x1e391112220ab77bdeedb4aa1ddb500fe01f8754054030300f3e487fff555c0ffffeaa287ffe400400800000800040000400006de0002aa8fc00005575e0000f1cdddfbbbd5bbdef76dafffd1257f80ff03c55fd5fe7e7f860000000000002ab6a55141543
  | 1, 4 => 0x5821ff995520333cca2081dd546c05557feb81fe903fc00fff17af7fe6ffcbeddff7ff7f7fd6892bfc07f81e2afeaff3f3fc3ffffffffffffeaa4ad575f55e7c90fffeaab81ffffd5450ffffe487fff555c0ffffeaa287fff428444c889a09100400404894
  | 1, 5 => 0x70355550000f002df801f8001cfffdddffffffffd67ffeffff8892f878f0f33f027de1f9f866bd7bff37fe5f6effbffbfbfebffffffffffffffffffffffffffedafffffebf9ffffffcfcfffd6087fe65548088922000055503dff777fffffe6719eefbfbbe
  | 1, 6 => 0x3e7bfbfff7feff39ffe7f7fdfc4805556aab81fe9015400fff17af7fe6ffcbeddff7ff7f7fd63dff3337775fc4411aaebe2280000aaad5570000000000155e47e05557fff81fe903ff00fff2eda807f00fc3aa02a01818078bd7bbb37765f66799eebbb32a
  | 1, 7 => 0xffff5552aa8ffffffffffeaa1836f00015547e00002abaf0000892f878f0f33f027de1f9f867f243fffaaae07ffff55143fff5ebdff9bff2fb77fdffdfdff580005556aab80000000000aaf3fffffd4ffa3faa92b55d7d5003c73333666556673bccb6b32b
  | 1, 8 => 0x26dfe1e3ebcffc09f7d7ffe19fffffffffffffffffffffffffff6d7fffff5fcffffffe7e7ffe3cf733366755e6719ccf2f32a000000000000155b52a8a0aa1fc90fffeaab81ffffd5450fffd9b7d550aaa3ff0b7df5ffa806892aa805501e2afeaff3f1543
  | 1, 9 => 0xf921fffd55703ffffaa8a1fffa24aff01fe078abfabfcfcff0f7ff7fefffffeffff7ffff7ffe892bfc07f81e2afeaff3f3fc35ebdff9bff2fb7768ffd5dff42f5effcdff97dbbfeffefeffac78e6666cccaaddef7bb6d6ed6bd7bff37fe5f6effbffbfbfeb
  | 1, 10 => 0x24a00000280c00000060600047ea5557ffff9fe903ffacfff37ff7fefffffeffff7ffff7ffe3c7f3336665fe6719ccbbf32affffff53fe8ffffffffffffe18f1ccccd9995599c6732cacca99b7fd78faf3ff0b7df5fff8660000000000000000000000000
  | 1, 11 => 0xdffd5512aa8fbfffdffffcaa1effeffdfffffdfffeffffefffd1257f80ff03c55fd5fe7e7f87bffbbb37775f7fffbffffb76bffffffffffffeaa4ad575f55e508000320028044010000000511255500aa03c55fd5fe7e2a86892bfd5ffafe2afeaff3f3fff
  | 1, 12 => 0xdffdffbfffffaaa48d575d55e7ffffffffffffffffffffffffc0002aab555c00000000005579fffeaaa5551fffed5ffebd540f921fffd55703ffffaa8a1fff8000000000000aada95450550c892faf8f5f33f027de1f9fd66892bfc07f81e2afeaff3f3fc3
  | 1, 13 => 0xac0170000000000001e7c90fffeaab81ffffd5450fffe3f7aaabfffffff481ffd7fff99fabfd5ffffe7ffeaffff3fffbb6a01fc03f0ea80a8060601e224aff57febf8abfabfcfcffff7ce7fefdddeaffff7bb6d7ffff243fffaaae07ffff55143fff
  | 1, 14 => 0x8b40aaad57f03fd202ae01ffe7edafffffebf9ffffffcfcfffd00055000000055fd4aa282a8776d403f807e1d501500c0c03c4495fe03fc0f157f57f9f9fe1fc90fffeaab81ffffd5450fffe850801900341330cc228888ab4284008001009100400404000
  | 1, 15 => 0x8900aaad55703fd202a801ffe0f7fcccdddd7f99c67bbefccaaeda807f00fc3aa02a01818078c00088800000000a600040001ffffffffffffeaa4ad575f55e300322200002a0021000250003ffffffffffffaa92b55d7d5799fabfd5ffffe7fec0ffeb3ffc
  | 2, 0 => 0xb92001fc01702a80a8000001e0f5ecccddd97d99c67baeeccab7ff7fc4ffa3effff7ffff7f863043777aaae06671944103bbebffe01feabffea80ad575e01e7fffaaa95547ffffffffff550c0002aab555c000000000055783c73777eeef566719ccb2bbbe
  | 2, 1 => 0x1e39bb9b772ab338ce6595dd56ff0ffdffff81fffefff50ffffffffffffffffaa92b55d7d5780dbc0005551f80000aaebc0001eff999bbbaff338cf77df9951125f0f7e1fe7e04fbc3f3f0ff7fe7feffffeaffff7ffed7ffff6d7fffaafe1fffff55d4ffff
  | 2, 2 => 0x5ebdff9bff2fb77fdffdfdff5a24aff01fe078abfabfcfcff0d8019110000150014c001a80024497d7dfaff9f813ef0fcfebf8fc0aaaffff03fd207fe01ffe1125f0f1e1e67e04fbc3f3f0cd7af5544aa83eccf33dd772205bffbff7fffff7fffbffffbfff
  | 2, 3 => 0xffff5552aa8ffffffffffeaa18f1ccccd9995599c6732cacca878e6eefdddeacce339965777dfffffea7fd1ffffffffffffc38fc0aaaffff03fd207fe01ffe0f1cdddfbbbd511046228aaaf11257f80ff03c55fd5fe7e7f86892aa805501e00480aa2b0000
  | 2, 4 => 0xdffdffbfffffbffecfffddfff224aff01fe078abfabfcfcff0f7ff7fefffffeffda3ffd77ff91f81555fffe07fa40ffc03ffc5ea1ff9bff20377fdffca1ff5b36ffff1ffe7febffbffffffcffffd57faaffffffffffffaaff438c00c911aa9100422494014
  | 2, 5 => 0x7ffffffffffff55256abafaaf1c0fd5540003f00b7e007f80063dff3337775feef7bfffff76b224be1e3c3ccfc09f787e7e19af1caa8911055bbfef76da550ffffd554aaa3ffffffffffaa875f8555dfffe0ffa44ffc07ffc
  | 2, 6 => 0x1e39999b332ab338ce65959952f5effcdff97dbbf67feeeffaaeda807f00fc3aa02a0181807800015402a8000000000002a804495fe03fc0f157f57f9f9fe18f1ccccd9995599c6732cacca91257f80ff03c55fd5fe7e7f86e07eaaa0001f805bf003fc003
  | 2, 7 => 0xbb6a01fc03f0ea80a8060601e2f5eaa895507d11246aaae0000000000000000556d4aa282a860000000000002ab6a5514154306de0002aa8fc00005575e000381faaa80007e016fc00ff000c1b78000aaa3f0000155d780000000000000000000000000000
  | 2, 8 => 0xffffffffffffeaa4ad575f55e036f00015547e00002abaf0000000000000000556d4aa282a8600000000000000000000000009b6801bc03f0aa8088060401e7ffffffffffffffffffffffffc78e6666cccaacce3399656655ffffffffffffd5495aaebeabc
  | 2, 9 => 0xcfd5feafffff3ff607ff59ffe181500a8000060005400030002ffaaafffffc3ff4abff81fff9ffffffffffffffed5ffebfffc4495fe03fc0f157607f959fe07ffffffffffffffffffffffffdc0fd5540003f00b7e007f80071201555aaae07fa4055003ffc
  | 2, 10 => 0x1e0000000fc00000015e0007ff0fffffff81ffb57ff00fff3ffffffffffffffffffffffffffffffffffffffffffffffffff8fc0aaaffff03fdb57fea1fffa240ff01fe000abfabfc50ff0fe487fff555c0ffdaaaa007ff9fffffffffffffffffffffffff
  | 2, 11 => 0x7edaaaa954079ffffffcfc550f2407fab555c0fffd4aa287fff1f81555fffe07fa40ffc03ffcfff9fffffffabfffffffb5ffffff0fffffff8155256ab00aaf33f55500aaa3cfffd5fffe2a87ffc3ffffffe07ffffffd43fff
  | 2, 12 => 0xfffffffffffffffffffffffffe7eaff57ffff9fffabfffcffffff87ffffffc0fffffffa87ffe0000000000000012a00140003f921555000002aa4a800000007ffaffffffff9ffffffffcffff3f57fabffffcaa90155d65579fffffffffffffffffffffffff
  | 2, 13 => 0x4001fe015400002400000154067e0ff57fff81fffabff50fffff6d7fd4ff03cffffffe7e7f87fffffffffffffffffffffffffffffffffffffffffffffffffffff0aaa955401fffffff50550ffffffffffffffffbbfff7fffdfffffffffffffffffffffffff
  | 2, 14 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 101 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 101 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 370 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 370 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 370 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 370 then wireAt i else 0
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
  | 6 => 73
  | 7 => 953
  | 8 => 650
  | 9 => 37
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc14d4ac5c016526db8fa43d0b8369657b798594bb3a9d350b2536edaac8058cea86d11299d32eb25965bd3519559d31994eefe01918796dd8c9852738c0236ae8a8d2dfa867aa2d985e06207836b2d9e7f54d1e87df1358a799b9cfb6a01ee92623697af5cf1ad3e5c0f400959fafd465960bc7457a1d9da54ac7cc7538d4089473dd5be46d9b8fa41f8eb4d3b96a0e8386861583651b677337c4276336ec9d732ee2fee32af7688324a56f12f8f9a762b628c23232f8d6f21fe232b21b7d722202af72b1fb82d731aab9cdc1a73430214f07e8710f357850f16fb550ec867210a43427b0a336b6609d210e408b24a83075a15f8047c4d1001e21a6a0142aefc
  | 6, 1 => 0xfc8ff7dbfa9a7e07f74b0d6af2bfdd2ce8dffbfae34217c4e0a272b6d5dbed87d323245b
  | 7, 0 => 0x13b004451380f38d137d159a13525e1412344f2212267b1d120d0f3e11bc4585119491301184775f10e7060f10a1038e106e8c78103489f20fec53740fd0eae90efe9d130e9bf3170d4d055b0d2a74c50cd582ae0c52c6710c51f0e90c4aed7e0c33e2950b802fe30a91bd830a8910280a5779500a3ba75e0a35e04f0947231308ff991c08ff05a508b4f0a30891d3ec087b508f0877c898084fcf62080ed28007778738076ca8b50728576d06be0edb06931115067b72fa053fd1390531292b04f27c6e04b784ae042cac6f039d8bc8034829b802ff5ee202d6b59702c0323a02af43b60285c8da01d9bbc601b90754012e842500e34541008fd607008cadbf
  | 7, 1 => 0x272ca48627006b92268b5817267858ab263606932604191425c807b9259602d124a7126b24510b1c241e76af23c3d3e623bd7fd6238c1e282362218522e2f89f22b6f4382271615e225358f321f97daf21b6d0cc21811b9d20ae5540208cfc2520452ef7203127332014f6c6200b1fe41fe61bc21fb1783f1f63adc91f5c86281f53d4e01e40eba91dcdaff31d8628481cfbd5e31caf01861c3f3a7e1c1b4f211b93884a1ad7126d1a8ed1bd1a7d1fc81a1cd7b019c33557190d62d619011df9188bb0621885cd541874ded018277459181c0ca3179f56e016d4325316ac241d166030cc165248d9163044fe15cdc5e314a27132143cdd4213fdc17713db80c4
  | 7, 2 => 0x37ea356937e6f41936e9b4de36b585e236a54b32368c4a3b36823e553652973f3621d65035dbc0e435d2ac593582d5673547af68351b76b434ee810e33b070ed33a7fd0033a2557d33488212332092d732ead7df32d8423c32b82aad326242f332607e9c3233e70f31fa58a831932a86312906ef30fdb59830ea050630c1874830be63353052aa5d3029bc5c2ffdb8462f81dc8a2f3605002f0f61bb2ea2529b2e51cea52e30869a2e2d98992dc2b55f2d6574822d62ead42d3c4e342cb24ee02c76e7bc2c46766c2bdfc8002bd80c312bb254ba2b2ee6b12a838c252a6230c02931c02928e73446289e16f428727a44283e128928025eef278b7ca5274327e3
  | 7, 3 => 0x4a8dc97d4a80849f4a6df7934a202d1d4a05cddb4969bd20494dc8ea491384b748f03d514842a79c47b8accd474f6aeb46ab16ab4640fdbc462622b5461875a545d8022045cf858c45cebaee45b5c21a459003fa4581bb16455f45b644376a1543c02be143595ccb42eea78f42ea6715425cbab842281bed41f4c3ec41af5a814168482f416478b3412ec88440bc82d5407d670a3fd7371e3fbaa9753f61959f3f4384b93f3928bc3ea2494b3e9e3d9f3e87621b3d6d90453d53b7463d536e2e3d4c1ae43d2f48c03cf23fa03c58ab683b8dcaae3ae77a163aa93c183a12801f39c3ebeb39886664395d73d2393070e13927368d390a1faa38c671e438153caa
  | 7, 4 => 0x5c8581a55c6f06355c5f392f5c240b335c19f3645bf9ce315bb5aa935b72c7095b21f82e5b0f29b15ae63bb05ad4c3805a3f1ea55991b0c858ad262f585f5bb95821f3d657d852a857896fd057836091571ac8f057105f87570331b856be6d8f56b3e7e05670b7aa560077d45566d9d955662b085506e367549851f0545d04a75402e19b53f4d42853da855c52bede435283bea7527949cb51d1e6ce51bceae65192d43550447e7d4fdc9dd44f9b58fd4f29e0d14edfaee24e91e46c4deb8f024dd2f6ac4dac8f334d8ff10f4d849ff84cdeec904cd089404cb0d6d94c311dd24bdc2bbb4bbd63774b4d3a7b4b4b224f4b01ae4b4af7ca634ad4bf8d4ab3b23d
  | 7, 5 => 0x703e3a6a6e295eb96de78ef06d0f56f16cec92016cd6c8606cba44456c7f68416c5f0b096c35f3ef6b1de3326adf05166a7398016a5d6d8d69fc764669fb154c6989a0f6694e584d6889e0736810f87c67f8662167ed2e8267ba188f678286006770f194675f9fad675cdf696714e3fa66dbb40166c92d04669225b2668d86cd66545b966602c52a65cee4de65b1479c64eddaac64e9940364e4a61b6469dafc63e0daa3630a18df62d77e3162d1bbfe62ccf2c4619bbb0c610e0eaf60c74965608f099e603392ad5fc444005f80e1005f4ccf1d5f4173ee5f37d0405e5e39bd5e2af37d5e0842b65e0501665ddd122b5dd98a345d557ca95d448e255d01ad50
  | 7, 6 => 0x81b213738141899c812d36fe80b868b780b062337f34ac6f7f19fcc57f16c98d7eb0bec97dfe23147df65ff57dbea5f77d96e0037d86201f7cf9946c7cf4007c7caee35a7ca5710b7c8e66227c856ed27c06d0a07bf5e21c7bc7bc8f7bad60697b87862a7b5f54757b2246947b205a2c7a71e25979604e497923b56e78975718788e60a0785591a87818316777f6ef02776d562d7759e1837734fe527718926876ed9d2676e2be9a7679e2cb7609b9cf7567283f753cd87c74c24d2f746a552e743ee0ce73a2ad4573405c5672d1149972c0a34f727c2282725d1312724f2b1f72395a88721a85c371deeb49717cb6c070d4c4cb70abd6ca708c04e07075e59c
  | 7, 7 => 0x9254013c920711b691c827d0919a97cf91607a00915194519117501e9113b1af9110daea90d400989085ce4d900d9bf08faa386b8f89be728f212ce38eec82708ee547f88e2833808e1d882c8de4625f8d93fd858d32f1478d321c798d0fc2b58cd699228cbb457b8cb338408c3f7de58c09a78d8bee0bd78bcf54e98b4205528afb01f28af0edc38a9f34e18a87e8498a6c67b38a516a6b89e0e4fd89b4ce2489a815928959ec9e88de689b882df2678706894b868ac88b85ef501e85d7c707859142d4857a9b808539a407852ccbc284e4168c84d1ef8584a63bd984964c1684677fe983b60a8a83af9dc38395fa12833e13228294d1fc8255a15a81c1eef5
  | 7, 8 => 0xa6daaecca6d67604a6971700a616e4bfa596f8baa56db6dba51066fda5034202a4f402a5a4cecc16a44f2b4aa363e25da34c4d31a3120dc9a2d7f20ba2d4b0bba2d128c4a1ff4b3ca113d58ea0d1c293a0c97d86a0a21810a01408eb9fdbda659fa7d0499f7e5b969f73db939ee8402f9e103f359da4174a9d8d93ed9d693aad9d66ebda9d1cd3b69d1992669d0baa739c7f54e09c5450049c1267809c0cd8479b78c7539b4066ff9b0e5f319a82171b9a383f6a99eba47299d39a8b998ff0809989058798ef21e698deb09c987ee210985a6d1696ffd3bf96c9855e96908a20960ed426958548aa957ed42b9570815d946cd41593b4f31692addc80927c3e88
  | 7, 9 => 0xb63c00ebb63473b7b5dcf018b5d99231b5a47420b57b861fb574d8fab55bb435b5582c3eb50de9bfb4f05d68b44b4698b3ce7facb3a760c3b3532f07b34acaf8b34a013ab2e6f780b2df2d80b2b73e45b25bfc39b1ea7882b1a32fb5b163bc1fb12eba5eb12d927fb125e16caff6235bafc067caafa095e0af52cb6aaf4ca8e9af39fd97ae996afaae31b906adb20ffaadadf1bbad3007c6acf5c393ac9d4b7eac523555ac3a708aac2d1129ac16f3faac124d99abccc289abc92984ab983b43ab739c09ab53afa1aafffa6caafa63baaa5056b2a9de09e9a964a337a95088d8a9430d46a93de178a902be62a8c8c70fa8b2df49a84c7657a7beda6da71f529c
  | 7, 10 => 0xc465a25dc4484cb1c44606acc439c78cc3d0f86dc3b495f9c3aba13ac33fdbf7c2db7a5ac2c60f4ac28dedf6c207bf66c1ef4465c19d0f9bc1894602c18604b2c1816788c16f202fc158b9cac11c134cc041c7fec03691f8bfb8d8f8bf7ad17dbf74741ebf3a9d18be844f39be14056cbdb05a52bd989d52bd816734bd67066dbd492427bd0f724abd0af0f5bcb82618bc8f5deebc1030f8bb45732dbb0ccadcbb0557aabace1b3bba2a447dba28122bb9f1baf6b99d2edcb98de3f4b951b987b9012b50b8d73c9cb89f86c5b89c9b0fb89a4bd5b7c93796b7c8b347b7ac6cb9b7abe818b78e6097b777c4cfb7709ca2b71eda74b71603e4b6c626e1b6608a90
  | 7, 11 => 0xd654ba97d6076318d5d02e6bd545c405d4fca1f7d455c817d4550fcad42cda16d40d082cd3cffe8dd3bf3db6d31fd210d2a1eb78d227c0c0d202a09cd182e795d168923cd10f2d3ad0e5aa67d0ced0ddd0a00e0cd09f043ed008803ecfe00e55cfcce651cf57979ece973472ce85770ace6fb730ce229952ce2061b1ce08cc85cd88a925cd3d5fe9cd27f3c5cc669e25cc493475cc478247cc446739cbf93ee8cb9fec7acb82671bcb6c6a60cb214f4fcb03894ccae3e5e9ca413250c99c7949c832d635c7dde41ec719b769c6db6c58c6b7e4fdc6a56de4c639282cc60f268ac608ab1ac5fce653c5fc4864c5f95e5cc57678aac56630fac5411131c48290e4
  | 7, 12 => 0xe4ae3a4ae485ba91e459506ae44e0aebe44858dae43dce63e3e35d16e3ce679fe37b7936e36cade1e32eda9ee31ee36be3006fe2e293de15e2269ec9e1db59c8e1d7d1d1e1776341e10476d7e0f8803fe0d06929e0ac26eee05d65ade05786c3e0183b01dfcc4edcdf669d13df386690de92ec96de096a95dde744e3dde30552ddbed13bddae5ff1dd2a1c6bdd008157dcc77d80dc7605b3dc203b73dc185a64dbc2816ddb8828b0db57c61adb3988a3db19108ddb126aabdacbd15ad9fb055ad9ec8cf9d8c02ba6d8b3a6c1d896998dd855a002d803b2e6d7fcaa73d7f3419cd7f2c462d7c9d0fdd7b762f6d7a57b10d786c149d74b9fccd723b091d71d3c72
  | 7, 13 => 0xf1814993f180af1bf0c4e586f0b3f493f0a61e59f05528faf0343b8cefc08131ef78e883ef55f99cef505835eeaa9cb3ee9f484bee5ea42fee5c41c7ee50e382ee42a838ee0f2c2aee08eb95ede0a3aced853575ed828e9eed7f06a7ed5f8d4fed32a9ffed145c1aecdf4bdaecc37b31ec48cf8fec44e646ec1a55b1ec0c0acfebbf6fd7eba62559eb5b6847eb1ba777eab87239ea993233ea55b66aea2c7e8aea010cc7e9d2a346e99e7b6be9615dc4e95de944e8b96856e8975068e87e4c4ee8551ca6e8327a9ee7f9ecdfe7e1bd1ee7c77049e7911db5e776c717e74bdd42e7014dfae6e25abfe6d02b6de6c04563e5eb0704e5a6d58ae592816be4c54533
  | 7, 14 => 0xffdf9f6affa51c9eff6babe3ff3fcb85ff369054ff27f417ff0ad47afeb05e48fe1ab7c0fde618fefdacc1effd8d0b63fcd3c5d1fc702532fc5fb3e8fbdb7062fb48ea22fb3647f0fb28c0b0fb16da05faf72a31facdb0a8faaf149bfa73d564f9fde3c6f926833ff906bdb1f8e643b8f8b10098f8a2bf48f89ec72ff85763bff84907b6f822de5cf7cb9982f7aedcd5f7a0f4e2f76ec7a4f766e720f7610cd8f6c0d7e3f6be1b59f64807a8f6371d7cf5ef30d3f5d07cd1f5a8419df48dc47df45f127bf40ddffff3e65ab9f38b7a51f2ef5589f2a5904bf256d183f1e5d68df1a6c6a7
  | 8, 0 => 0x14d876071499daaf1398ef5013741cbf13172ba712afea60127e08431212504612034bf411aa665d1134d98b10fb98ac1046f544100673930f3fa5900f3ad1d20f0eb80d0f011b9a0e6e27760e1ba54d0d82bce40ce9471e0c96cc030c7be21b0c773f860c6a0e1c0c5d09e50c0d30c80bfe0a830adca4e30ab35a530a7b81a90a6e173a0a4627ff0a2c15650a1fa6d608f2a5d908acfdab089092cb07783f85074f5184072f7f9a06f8520306e1b52406a7e25c069910f8068a02260681adb405c70dc804d9263804c06354048b09aa03c5ab72030285c302b2e7c002364b0c0207384501dbcf08017be39a0151f42a012c9525011ae94c00ddf2a30028e6e6
  | 8, 1 => 0x316461b0315793512f929ca02f822b562efde7d02efb36e42ee480802ecb0af82e8161812e5ad0f42d9c2f0a2d964cd22d8fa4172d3767d92be60a062b7606152b6edaf12adb030f2a709c1529cf964b29c14690298a64c9292cd5a028f77bf628e43b1e28d33cda28c7ba932770017726bb18582629e4ba254a64ef25050bbd24bbdf5924b74147248ae7172406283b23d66c012356b2fa23511c7e22e2f89f22cbe4a52272cfa322628db6212b6303210bef7d209f67772073dbac1f6c42e51f598dcd1f233dd11ee09f861ebe6d631d6cc1251cf51ab41c726da01c4f9d401bfa5e071ab270b819056fde18d249fc182316f117d0b1b81795e89715d17287
  | 8, 2 => 0x4974c04748f21333488161e448729a8747aa8650479eb2bf4729fcca4719203d465611ed460f732745c4a49d44cc331244bce07c44a1f912446b0d1e43007ac44210a9cf416b83fa40fbaa5140c24e17404f1c0b3ff68f7c3f96d4a93f565a033f2f8ff33f22939f3ef803273eeef4383d79f0be3d4653de3d421e443cecc7523ceb48163cc69ad73cc3a4413c82caf53c4fa8a53c1a0eb13bef7fd43bec44403b7246d03acd677c3a9b4ae03a93fdb639b5888337839df3375cae6736749073366502913621d65035a63ddb35758c3a351f28e73517af4534fd8f94346eef693415ef49340a2dc333fa8a6f33af252d331bd8e232624d2e321af59831cd2cc2
  | 8, 3 => 0x615cecf9611f4c9560e2837260de9ed76068b1075faa0f485f9c88fb5f42f66a5f0070025ec4e5225e76f40d5d9313835d2be6265ccd19515c99a7b05c09abb45be9bf4c5b642e405b0107145ab1743c5a659f515a4f1bf45a3189ca59140b1a5843cc14583fe4dd57d4acff5709eed656f6dacc56b3b5c65682191155c416e955802c5955432b30551bf51d54e22ead54acda40547a381d544945c953af9a6d5398c6f2536d36bc52d9dbb352c743405288adbf5259d3f6520cb61851e8ca485184b1505146eedb4f67b15a4f47666b4f3dc68f4f23b3f54d654bd94d5b0f1f4d1f0d0a4beff0934b8bd0864b1a6c944ad6c4c949f9435049f6a9c14982a83a
  | 8, 4 => 0x7824a817777bd8b3775fe21d7703944876f5200b769239d8763fb6b175a3384475799391755088bc75091c44748abf9d7433b9e774202eff741e585273f2d574739aba4d72ddcc4d7265fc27724be98d7238ba20723112c271ed8a3971219ea5709007b37014b70e700d6a296ff842d26fdeeb236fc23a426f18262b6f08a1796e9f6f316def1a866deb298d6ddf9bf86ce1db266caaddd26c6fb5386c3fb0cc6ad2bbe86aad1ab569f4777369a020e96990f250687be4eb67faecc967c383356718f764670c27f966b03c9966a83bea668492776673a3f365cf86ba6589e6d0650d018564fe0ced63e0daa362e4a82461ef8f4561cbcfb861c4ca0961aab76f
  | 8, 5 => 0x8aebb8cd8abc432d8a59084f8a2c30a9891d8b7388895147887fc317887d9a7e878f7c0086b12f5d869920c38679d8ee866762fa863e8dca862c0e788529b7e684f45e3c848e733984515c62843c130383a7510f8366f5eb8335077582d244e082bdd06b82912c53825ef9ea81a0fddb814eb24381474735813494a0811449ba80f8674380bf2f298080963d80761e008033a9f3800163fe7fd0a08c7fc58d287f3218677e64327c7e5546467e439ce07e3282a17e29b6107e1a41d17e1902957cd1c3137cc8d37b7c35fc257be224367b34b1e67b0410d47a915ed17a73dcc57a71e2597a4a86af7a32246e79fcbc3979eed83c79eac4a479925e63789c2ad6
  | 8, 6 => 0xa46f7ccda443ceb6a4219285a3bc95ada34e479da2bcd0bba2816e63a1f93924a1b7ccb99f8dc5079f7083209f586b5d9eb0b8559ea809f79ddc40279d99e6009d5b9bb69d4346a79d1eedb49c2db8489bab54569b2729919abe4f1999f3538199eba47299e605dd99d191d898a02c33988a940b9856c76d980b978697c1956c971b0b0c971576b3969dce76961097e395dafd7595a5e40294be327a948b2054943c37c09430861d92b76c1d9292db5692586433924c0e4492251e76916cbbed9117501e9089b001904481bd903fd50c8ebfc4d98e8a72468e446f9c8e2a5d028d6196138d2ca4e58cac0e998bf9ac1f8bf8ef468b313f378af699a08af104c3
  | 8, 7 => 0xc3951c46c32161ebc28895cfc1c961a3c1a17268c0b1d38bbed389eebeaa9bedbea0b357be46a967bcb08eaabc61b383bbe65413bb73ec4ebb314856bafd5248baf6b536bac7e909ba193071b94a71c2b917cd8fb91526ddb89cf869b6b87180b5f3d32ab4e46663b4ca53c9b36f1e86b359fd8cb31d631cb2f97e81b2716118b1969067b1209a82afe6373aafb0dd90af29480eaf18598aaec60e88aec42586ae42d19aade48d5aade478c5adb40031ad512624acf5c393ac905a35ac857047ac03c689ab8d39dcab8343f3aaab0016aa57ed2ba9dcb0daa87d0737a854886da7b6a8d1a7b45779a7325707a6ca2c42a6c36e48a69ea38aa641cd3da4c972f6
  | 8, 8 => 0xe02ff8c6dffc3c88dff6d8e6dfdc66f4df632782dd4e61d9dd2676c2dcdb46dbdcae7700dc730046dc400327dc2535d0dbcd82d2db22e5a3da3e4308da3bba91d9ce1a0cd9997548d980a4dad8a058a1d85ec19bd76b586dd744e4e4d7202886d702bf77d56e1b5dd56a2110d5615f69d553ab03d4e71ac7d4029aa7d395ba5ad2f20251d2cc32a8d220727dd12c9509cf3c511ccf2bfc21cee4c0d7cd8669b3cd75390ecd6a2309ccf611f9cbf52518cb9ed109cb4a5d35cb0bf4d2caada87dca6f605dc9ebfcccc9eba3e0c9c2ec3ac92832a7c88e04d1c7b2b977c6fce2b0c6961c3bc665ab70c5abd254c57e8c6bc57678aac550af1cc401c7bcc397ce49
  | 8, 9 => 0xfb7f6cb6fb6d6566fa8ae9a3fa3b72c5f98187cef81e769cf7e6f7f4f76ac41ff6d70d67f6ba45b7f6b1a46cf65a6128f6318ff3f5e2e823f4ea3e47f4e5aef1f4d53b27f4abbd70f4a87c20f49d0e79f29d48ebf1714c2bf16dda4df1551f9cf110d2ecf0fd7c3cf0fa02bdf09d6ea6f062e301f02010b5ef463ff4ee48f08aed560f72ed4cb68ced235708ed143264ec49cb77ec02065ceb9a0147eb6e52dfeb2abf7bea35130de9ece1f0e9c11186e98d012ee955a311e90c618ae7b46f4be7919837e6ede709e6593239e646e807e5ca1755e5b9d19ce5b3348ae4f1973be4c69a9de48b24f7e45009ede2b31bb3e2699555e1b418c1e1424fc0e052c65f
  | 8, 10 => 0xff4ee851fea82cddfe27bbcafe2600bafe02d276fdae81a5fcfd74c7fc481500fbd7cab9fb8c9ad2
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7e0183b01ddcd7784d292fa8ecd087d4bcbc2a3a1c56e85b2c439c78cbe137c31b398956eb2f317faaa179779a31aba40a11191f49222e77085e9baae7b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d4328eb013f2081f13dd5d1c13d421e44343d60ba31caa44b2efa42272eaf124015d5932113753dcd12859ef006b831c80542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2188a10085918104c083c8c0826051c1040a3028e1aa6418032118104c080000000001046510930282a3020981320d8104c09aa6c102605cc425043028ca302098132184354c0238c090a6051c205043026e302429810010845080618ca21a605c8455143026e0aa2a181470d5350c02382081c6051c104063028e1aa6a181000c8310800008a2104020036081201e622a8a18073115450c0a18ca21a6010c32104302
  | 1 => 0x21a09100000d8154800000301c4040060504202001aa6a10000016410800000001c202000280e202003086a9010010541080800c222a4000046041202002300310000109048800000b01440000314c420200232409010000a450800004c81c400000580e2000000009080800000284040003014404004140a200000000000100115028808006c0aa40400430c8200000aa2a101000191508080005024405c4354d4302
  | 2 => 0x2080910100118154808000b0244040063115200000320910000188454800000d10240400460d5200000342090100115450800000002c20000411142020001c09100000d8104808000002820200154542000018a621000001a410800008aa08400006510920200232031000011820480800002182020032104200003088690000000450404000302440000064542000001409100000000000040086a184000063115202
  | 3 => 0xc0910100095018800008299040400324062000021a0310100099018800000000c20000460552000002c0910000118018808008aa28404004540a200001b00510000000058404004c81c40400604c420200190821010000042040400c221a40400464062020002c0710100104450800002099040400651092000000c0710000184454808000b228400000640e2020002c031010001641480000000142000005915202
  | 4 => 0x32a07100000c81548000020a08404004100a2000002c8a900000d501880000c421a4000036406202000000908000041424808000b190400003200e2000000040880800d8028808002c8244000063109200000004288000081038808002a81c40400314c8200001b042900000d53508080084a084040003812202003288690000095038800006400c400003240e20000102031010005501880800ca082404004340e202
  | 5 => 0x3088490100081414808008201c4000025412200001aa64101000c8350800000501c400004300a2000019209100000c5410800000001c200004100a20200000820800010d4308080086824404001040a2020010282101000d9018800000b19040400001001010000c051000000000000c002081c40400460c520200082829010018105880800caa0840000104062020030884900000d5038800008620840000460d5202
  | 6 => 0x2c82901000d541080800869904000041504200002086a10000041354808002a81440000104122020002c8610000016410808000722840000000c01010002c2090100184354800008281c400004540e2020002c84901000c5028800006a824400000191420000218641010010501880000c41aa40000164122020022a0310100119038808004c0aa404001550420000190091000010502880800408244040015412202
  | 7 => 0x22a0910000191058808008681440000058d52020002c6a100000c8038808006400c404000641220200302429010010d41080000ca8824040004914200002128210000105048800008a81c40000454122020002c2a90000188314800006a81440400028d42000022a03100000d801880000c421a40400204d52020002c6290000016028808000b00c400006510d2020002c4090100104048800000d208404004640e200
  | 8 => 0x822a901000954108000064a0840000424122020021a8210100118254808008200c400001540e20000082869010010c410808002a80c40000354c82000018a07100000c501880000ca102404006550420200000090810010503880800c62124040032055202001900910100016434800008280c404004300e2000021a641010010403880800001902000005909200003280310000109038808008600c4000042406202
  | 9 => 0x21a0710000195018800000b12a400004240e2000002c649000010d018800000b21a4040042406200001aa0510000098154800002a8244000000054100001908a10000105320800008a990404001540a2020018a0910000081154808006a81c40400355042000001c6a1000010d028808006a80c404002050d202001b2821000010504880800031a84000036412200000aa82101000d8204808008602440000000c4100
  | 10 => 0x4a8800000045040000001922040000109100000000b08100000150408000010a204000011510000000050810000015440000001902040000041102000008208100000434400000010220400000d510000000860800008145480800c882c40000634162000002c6a90000188454808008a9904000045504202001aa091010004145480800091a84000065412200003106a90100000008404008c8824040005855202
  | 11 => 0x18820400000c5102000006a881000003144000000212204000010510200000070810000041440000000aa20400000d4102000000308100000454408000012a20400000c9100000008a0810000043440800001a8200000010c102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x5004060709808240408810200f0700c1a0c058281203040100e07030140404018080200
  | 6, 1 => 0x5070081b05010060d0c804081a0c80402180b8581a0e038280601038081e1606854280c
  | 6, 2 => 0xa1000c080a0087c3c1d
  | 7, 0 => 0xc8ec74391c0dc5636138d46833190c4602f0c8b85a27160ac54291409c4c251208c4421
  | 7, 1 => 0xc95cac550c950a652289409e36271349819259289248239188a442190882401f8f87a3c
  | 7, 2 => 0x361acd469150ecbc533419ccc650c8f0622a3218cc41930980be5e22974b85b2d164a458
  | 7, 3 => 0x109f4f86e1a9d4b6373d908f4190c95832791c930f0773b064ea74121cce471381bcdc6d
  | 7, 4 => 0x29921184745a2912880ca1d0c194288c4e2727a10608316a090280209fcce7e0c9b8b02b
  | 7, 5 => 0x4ea70323d2b130b29b2122534994c0cd2e961a0a92a94498b5249113a411e8e2009d1a72
  | 7, 6 => 0x158d8cc59290ecf25629a9d4c22528ac325b2f290baa3510e542a05011472194f940a89e
  | 7, 7 => 0x5b2d5686e34acd64b12dac0324538abc48aa572b4f0ac559c8e291139cd54a93386432a8
  | 7, 8 => 0x118658a6e3ab1186c25530484c013afcdc422e0e97cbd5e21d766f36a1574b95c2dcc258
  | 7, 9 => 0x2834092190cb3d146e442719c9366b3196495592194471f32502c863a545a7f273192027
  | 7, 10 => 0x6eb7032db1a368729d0ca9958d90cb608ad72735832a36aaa924d42b34c62b9690f5a23c
  | 7, 11 => 0x39105ca1972064dc3471b884473138e4869034090329755385c0df13a4476de1394d4019
  | 7, 12 => 0x273b9284976a4526335a09d56ec7590960ea748b1d06f579b50aad2c2a8e2191d39dcc5b
  | 7, 13 => 0x7b93c62f65909dea27373d12a25210b484f32a91086933fbc88419212fde2f00c9b8eaef
  | 7, 14 => 0xc979f4d30c8e5904a0c9c154195197068924990892cb7ca4df02a211e4922b642711488
  | 7, 15 => 0x3ba4d0e550c9052e197e89032040ca99a419489a88cbf563f140b313b0dace5289a1f619
  | 7, 16 => 0xca9156e6122d47c2d49a520091322d5fe901e2b5c6711d2a986357f214843370918f0bd
  | 7, 17 => 0x13c2a1242840660f060c9c9c90542c1152b9692fe060e811089d017b9c914191d9b96819
  | 7, 18 => 0x88895ef102daca1e3987065550d5ab2c930c41908c8dc50320a10b1391c56aa1889d54e2
  | 7, 19 => 0x8a12a1a705ec4cb6381b8e50e2737065ac1913c45ca6724aa926f947389f049890a45446
  | 7, 20 => 0x8b8650a90230ce2ce1231c8841961864325e6e1043297161b9f0498a90886b37d43ca2c8
  | 7, 21 => 0x5548640198f97dcd1e39a50669115111b0430c8e63a2755864af1c8d8f9f11a8c9a46d18
  | 7, 22 => 0x151dc32a64bca52619941724e6b9349644a42411cf124322bc9e6e1e2e646d22a98e4441
  | 7, 23 => 0x9839616a651b8a1f2f10ac8566a0ccba5b062299cd0e4964ac46c1952a4ec5637371a8ab
  | 7, 24 => 0x7d2397ac81e21c5335160d48473128666933390c0810d8a3e53a83990647678439dca731
  | 7, 25 => 0x218ad54397c24054e534130d4462116270381bb0c5b372d895393613866223315100e522
  | 7, 26 => 0xccfc330d13cf9025e1b174724f9e998b693582ccdb3c55aaa76462b864323e9d1527244
  | 7, 27 => 0xa40d0934713818be452751a8a5c21510a09521199b02da1ae5a5422650554e32c10a8064
  | 7, 28 => 0x24d354cb50caa8574c8324cce6b721714722a59a87d4aa4b70e46a342a8e29c2db70c6f8
  | 7, 29 => 0x550c865230d371246ad30cd39ca6485b05c4190c864ec423c2ccee19
  | 8, 0 => 0x2aad51e2baad4c4eb30cd5eac42aaad4c354a989cf279a9546a02787ad60ab359c3cf34f
  | 8, 1 => 0xa8c16b15b3cd82bf5eae986b642a9c3c4e195aacd55543c9e6b95b2ad6ab22787d612eb5
  | 8, 2 => 0x2310aaa7913d4e9e79b2066ab54a9d5ec6973090aa9622156ea255b0c82aeb52a9844eb3
  | 8, 3 => 0xab90aab5159d72d55bb459ed255215460b64215412f605a8652e97215a2ce55b31852f65
  | 8, 4 => 0xb554ea84282908ab542110aa8790ca5c3219ad90abe192aa5c8479b5956a157add616a19
  | 8, 5 => 0xadd44dc97a843eb76749d5add640cdad6642b6db2ceaa5a9096661b058433530c89cc227
  | 8, 6 => 0xa92d4ab552118484b54990aaf0fb390ad56bb2ad6cf575aa3c8566abd58f351a790aa679
  | 8, 7 => 0x212d43362aac8085534bd4ad219af90a9f67211e6d0422155edeb3b5a5eab5e212ce9e6e
  | 8, 8 => 0x3925ed967211e6e2b5a85c15439b1866ab64af1860b613c866c042ad864335b214d2d759
  | 8, 9 => 0xb2d4c856a8789c855fb3d50dc423cd4a1f5cb5a4d6a8fa9dc4dd6b2156ea8970ca4eac42
  | 8, 10 => 0xb5ad4dd0faa0652e972ad4527692110832422aad44e72b59e6b6420cd76bc425ad72d55b
  | 8, 11 => 0xb25b88551b759ce455ac5bedf6da9d9c850582acc3354a8d44dd2013d5ea7685541484b3
  | 8, 12 => 0xae54ead63a889ea96cb11e6af51a843c84614bda4ab6d24d46d7590cd50856bb610ad297
  | 8, 13 => 0x82dc6cf6b21562a767af2cd2eb3b889eb55bb0dc0c227599ca1f655ac3d1e97b3d6ce56b
  | 8, 14 => 0xb4864c261b3864335513acedc2ab7c3cf35b30908850f905aeb65559dacab5d9a1ca6879
  | 8, 15 => 0xa99e44e555a8e56619ae1e6c6423c90a9f051510aad5aa91092e423cdaeb239212cedb64
  | 8, 16 => 0xaa89c5627599861f5f2ad743305b12aabc55b7c166970a9c3c4f540cc3cab6d2adc56a2b
  | 8, 17 => 0x2156c72421589ed639b3d56a44282d5cf22a0cdb6ae4213d9ed82ab0c3edcb3a8908ab0f
  | 8, 18 => 0xa9dad6b054bad6ce39aa54ed4792123cc358b3c156679ad1845455210a96697b59092697
  | 8, 19 => 0x2ac144f66a8d892e19a9908c24259d556b660cd50c30513cd2bf6b0cc82dc55b825eb755
  | 8, 20 => 0x4e2b2109ec357b359e1e2b
  | 9, 0 => 0xc89c32270c8644e191386432191386432190c86432271386484272109c84190c9084e42
  | 9, 1 => 0x27138644e27
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 93 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 93 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_784 : ∀ i, 784 ≤ i → i < 793 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 784 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 793 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split z7_544 (range_split z7_560 z7_576)))) (range_split (range_split (range_split z7_592 (range_split z7_608 z7_624)) (range_split z7_640 (range_split z7_656 z7_672))) (range_split (range_split z7_688 (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 431 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 431 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 29 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 29 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340277113538857145145468313008959651840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110770__k11_aux

theorem PEqualNP.Outside.V_meta_110770__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277113538857145145468313008959651840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277113538857145145468313008959651840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110770__k11_aux.upper, PEqualNP.Outside.V_meta_110770__k11_aux.lower⟩
