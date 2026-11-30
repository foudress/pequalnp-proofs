import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110685__k11_aux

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xc880c08088000000c880c08088000000c880c08088000000c880c08088000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfafaf0f0000000008080808000000000fafaf0f0000000008080808000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfff0f0f0ff000000c000c00000000000fff0f0f0ff000000c000c00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffaa0000ff0000008800000088000000ffaa0000ff0000008800000088000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffaf0f0ff000000c880c08088000000fffaf0f0ff000000c880c08088000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 39), (11, 27), (14, 46), (15, 31), (15, 47), (19, 27), (23, 31), (23, 55), (25, 27), (26, 27), (29, 31), (30, 31), (30, 62), (35, 39), (37, 39), (38, 39), (38, 46), (42, 46), (43, 47), (43, 59), (44, 46), (45, 47), (51, 55), (51, 59), (53, 55), (54, 55), (54, 62), (57, 59), (58, 59), (58, 62), (60, 62), (61, 63)]
def r1sG : List Nat := [7, 11, 14, 15, 15, 19, 23, 23, 25, 26, 29, 30, 30, 35, 37, 38, 38, 42, 43, 43, 44, 45, 51, 51, 53, 54, 54, 57, 58, 58, 60, 61]
def r2sG : List Nat := [39, 27, 46, 31, 47, 27, 31, 55, 27, 27, 31, 31, 62, 39, 39, 39, 46, 46, 47, 59, 46, 47, 55, 59, 55, 55, 62, 59, 59, 62, 62, 63]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [33085042075419, 59438440848174, 59438558747431]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3d02c246
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000f0f0f0f0f0f0f0f0ffff0000ffff0000ff00ff00ff00ff00f0f0f0f000000000ccccccccccccccccaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x347486
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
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
  | 0, 0 => 0xffffe000c731dcddffc01fe0f83e1f1ec731c00036cfbaff89ec65fb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff095e777fcddffc81feafcbf1f7ee777f095ffffffff9beceffb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_119
def pairsG : List (Nat × Nat) := [(7, 39), (23, 55), (35, 39), (36, 100), (37, 39), (37, 101), (38, 39), (38, 102), (49, 113), (51, 55), (51, 115), (52, 116), (53, 55), (53, 117), (54, 55), (54, 118), (68, 100), (69, 101), (70, 102), (71, 103), (81, 113), (83, 115), (84, 116), (85, 117), (86, 118), (87, 119), (96, 100), (97, 101), (97, 113), (98, 102), (99, 103), (99, 115), (112, 113), (112, 116), (114, 115), (114, 118)]
def r1sG : List Nat := [7, 23, 35, 36, 37, 37, 38, 38, 49, 51, 51, 52, 53, 53, 54, 54, 68, 69, 70, 71, 81, 83, 84, 85, 86, 87, 96, 97, 97, 98, 99, 99, 112, 112, 114, 114]
def r2sG : List Nat := [39, 55, 39, 100, 39, 101, 39, 102, 113, 55, 115, 116, 55, 117, 55, 118, 100, 101, 102, 103, 113, 115, 116, 117, 118, 119, 100, 101, 113, 102, 103, 115, 113, 116, 115, 118]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [109084442437476, 59594591265831, 125564277449841]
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
  | 0, 0 => 0xffc00fffcf03f0ff02003cff8fbce32cc6c70daba3737fffff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffff93f0ff02a6fcffaffce32cd6d75daba7777fffffada8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 46), (24, 88), (26, 90), (28, 92), (30, 62), (30, 94), (36, 100), (38, 46), (38, 102), (42, 46), (44, 46), (44, 108), (52, 116), (54, 62), (54, 118), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (68, 100), (70, 102), (72, 88), (74, 90), (76, 92), (76, 108), (78, 94), (78, 110), (80, 88), (82, 90), (84, 92), (84, 116), (86, 94), (86, 118), (96, 100), (98, 102), (104, 108), (104, 120), (106, 110), (106, 122), (112, 116), (112, 120), (114, 118), (114, 122)]
def r1sG : List Nat := [14, 24, 26, 28, 30, 30, 36, 38, 38, 42, 44, 44, 52, 54, 54, 56, 58, 58, 60, 60, 68, 70, 72, 74, 76, 76, 78, 78, 80, 82, 84, 84, 86, 86, 96, 98, 104, 104, 106, 106, 112, 112, 114, 114]
def r2sG : List Nat := [46, 88, 90, 92, 62, 94, 100, 46, 102, 46, 46, 108, 116, 62, 118, 120, 62, 122, 62, 124, 100, 102, 88, 90, 92, 108, 94, 110, 88, 90, 92, 116, 94, 118, 100, 102, 108, 120, 110, 122, 116, 120, 118, 122]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [94687758017624, 85994341554276, 59503926335534]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1e05537
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x155555554000000015555555400000002828282828282828282828282828282855550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414140000000014141414000000002222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x347486
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000fffc0003cf3c7df9f03f00ff03e0f00fcf8e3f000000c7dc0ccb2ca363b5ffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe8a3fffd155fcf3d7ff9fa3f5cff03eaf17fcfaebf55e8a3d7fd1ccb2ca767b5ffffffad96e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

def isoMv_123 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_iso isoMv_123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 39), (11, 27), (14, 46), (15, 31), (15, 47), (19, 27), (23, 31), (23, 55), (24, 88), (25, 27), (25, 89), (26, 27), (26, 90), (28, 92), (29, 31), (29, 93), (30, 31), (30, 62), (30, 94), (35, 39), (36, 100), (37, 39), (37, 101), (38, 39), (38, 46), (38, 102), (42, 46), (43, 47), (43, 59), (44, 46), (44, 108), (45, 47), (45, 109), (49, 113), (51, 55), (51, 59), (51, 115), (52, 116), (53, 55), (53, 117), (54, 55), (54, 62), (54, 118), (56, 120), (57, 59), (57, 121), (58, 59), (58, 62), (58, 122), (60, 62), (60, 124), (61, 63), (61, 125), (68, 100), (69, 101), (70, 102), (71, 103), (72, 88), (73, 89), (74, 90), (75, 91), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 88), (81, 89), (81, 113), (82, 90), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (96, 100), (97, 101), (97, 113), (98, 102), (99, 103), (99, 115), (104, 108), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123), (112, 113), (112, 116), (112, 120), (114, 115), (114, 118), (114, 122)]
def r1sG : List Nat := [7, 11, 14, 15, 15, 19, 23, 23, 24, 25, 25, 26, 26, 28, 29, 29, 30, 30, 30, 35, 36, 37, 37, 38, 38, 38, 42, 43, 43, 44, 44, 45, 45, 49, 51, 51, 51, 52, 53, 53, 54, 54, 54, 56, 57, 57, 58, 58, 58, 60, 60, 61, 61, 68, 69, 70, 71, 72, 73, 74, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 96, 97, 97, 98, 99, 99, 104, 104, 105, 105, 106, 106, 107, 107, 112, 112, 112, 114, 114, 114]
def r2sG : List Nat := [39, 27, 46, 31, 47, 27, 31, 55, 88, 27, 89, 27, 90, 92, 31, 93, 31, 62, 94, 39, 100, 39, 101, 39, 46, 102, 46, 47, 59, 46, 108, 47, 109, 113, 55, 59, 115, 116, 55, 117, 55, 62, 118, 120, 59, 121, 59, 62, 122, 62, 124, 63, 125, 100, 101, 102, 103, 88, 89, 90, 91, 92, 108, 93, 109, 94, 110, 95, 111, 88, 89, 113, 90, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 100, 101, 113, 102, 103, 115, 108, 120, 109, 121, 110, 122, 111, 123, 113, 116, 120, 115, 118, 122]
def mpG : Nat := 0x7fffffffffffffffffffffffff
def pool6G : List Nat := [63991626737435, 118022738303089, 49938444022116, 85994341554276, 33360931018779, 93721344547672, 59834165500711, 59834047601454, 125607227122801, 59835109434407, 117910713292900, 33359921035035, 28944644141400, 93721394032216, 58648284780644, 86024406325348, 59503939099438, 125606824925284, 91505187251288]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 200
  | 7 => 1245
  | 8 => 952
  | 9 => 59
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x4cd26ae94c1573b74a60501d4a219f0049fe8648498b3d8445dde895459a6b1c4487da05446d3ac641d1a1af40bef3d639de84f139a3bab137c2b7dc3788f9e63701c3713341b13f30d6b87e304bfece2fb290f32e69cbf72e698fb62db2f07e2d97fe6b2d3482bb2c5aabf92c0c06952c0753bf2a90e079282cd73426e18cd825a2c5cf21fe232b20ff1b371f27f1031f14a1701e863c2a1d40f99f1cfc34231bcd58601afe236919e8657319c87e3819bd6b5618d7a5ef17f6bf5a1650101715bf523015a5d3ba1422267f12cab63b114ac3580fcad6500d889a5e096255e90863b3ff084934dc0711e34b05aeac79058326880452a9eb040e888003eb20ac
  | 6, 1 => 0x93a06983921fbd4391f94e0991bdf36e9169d3778cf978fa8cf6f2258cdb9e198b72df238af7b1db8a1e9c108962e89586d5005783fd6bcf8301bbaa821fca33819df21780e0f76b7d7eabc57d4981847cbf41307becda7a795e3f3578df6c0c78ca0fe4789afcba76e082727603d9cc756c35dd753c6679742a1754741a191f72f108ec71fb1f4671c26c7e70360f0b7009635a6f60a7786d6232f56cfc98af6aab715468a447f86774eb6467318ab166169b51660a52e665ddb53165dbb60563f7a0586361c07c635c3d965f82911b5e982d8d5e0cd01e5ca5c0405be193a5591270ca5910660458dd0f3857609e7856092e345439c86f5152ddd04cfb8da1
  | 6, 2 => 0xeb7c4f79e9ea7e2ee704dad0e6aa2290e692b15be59f8430e546c071df7075ebdf4548b4daa3afc3d8751c69d7e044e1d5b6b45fd407f69ad39893d8d2025e84d12d4ba0cf8b83b2cf09e9bacbe82de0c98b5632c665e1dbc55e422cc53e18ebc4547cc4c405e489c3ac47a0c24e5b1ac17455f7c06bec02c018d1d1c001035dbe425b80bdf8c20abdf70aebbc933cc5bc1de405bc0887ddb96108cfb85df3d1b7fc29fcb5cb6bbdb315db80b1c02771b06bf8f2b03b10a8af787dd1aee0830cae49ca49adf4fb33adc9c00cac69cf24aada023ba981bb9aa7632794a1d30c399f200b9e9e8744989adf8a3199124af6980424f297b108c5967649b9941812cf
  | 6, 3 => 0xfed3f6a6fe1e7b6ffcadcda0fbd40522fadcf646f7be7622f40cd23cf3aa70eb
  | 7, 0 => 0xfa26a3a0f86a24a0f01e3c30ed0b87e0e51954f0e470e660e150fb00e08b8d60d933ef30d5877940d4d055b0cd582ae0c2c7cb70c0fd0530badf30d0ae9daa00ad5a8130a91bd830a6e173a0a5779500a43a2c80a35e04f0a15f3e709e69495098f4acd098bc15f09380fd408b6721c0891d3ec085e96e207b3f6a5079d593f07476256072f7f9a0706b2c407053bda06f506de06eb86ba0693111506702c4b066eeb89065e686705adbcb6052a474c04d04f7504c9cdcd04c274a2045ad592044cb4b0043be55e03d14905037b898703505b4c02dd727602d6b59702c3a51a02a8b174028fbc28021d3208014b17eb010daddf00e7463600e3454100b1128c
  | 7, 1 => 0x1be51b771bd7173a1bbca6341aefe2661abab8251a44a1e419edad7f199cc2f1198ad64219352012192eba3e190ee44f19011df918a60c7a188364e3183977af1827dd85182592c017f3691517bf34b417ac0ee3174d7911172dd0161720c06616f4d72516792ffd166030cc165ad6cc161db57d160187df15e1007b15b02ae2158ea45c1581e1591580982315781d4a156c1f63152fb4ee1522ccae14a43582149945791422267f13f7d32513a9910b137d159a133976fa12373fbc122a50761217d218120d0f3e11a581a2119b4df511925abc116911621129b4bb10ffd79210c2f5051090d493107bd7e21066cc86105163701023f01b101723260fcad650
  | 7, 2 => 0x279ef9052757fe682757f5d6274a69cf274327e326fafb2926bde4b626839a37267a268c267858ab26089d152604191425a65ad5254d36b0252c5761252bac0a250f809b24b2ba8124a7ac5a24a7126b249ed59224115f1d23ee227823daaaca237cdf75233bb589231e03d8231151c2230a286422ee679722bcc22e22b3a1fa227764612271615e226f8be6226d89732239875a22296db422290fc9221de1df2206bbbd21dba33e21af3d442192358f2174f911211c5a1e20d44a1520a9d5a32014f6c61f989a2d1f732c101f5c86281f39f1401ec9a6f71e99ebb21d1043301cf51ab41cbc460c1caf01861c8e841f1c86f0a51c3486a31c1b4f211bf5e104
  | 7, 3 => 0x32666d943233e70f3181203131400f6730f8a76830e893b330e7574830c1874830be63353088f94e3056d599304c1ebc30166e862fce003c2fc6405a2f9746aa2f3f2aaa2f3605002f2ce4cc2efc0c8a2ed47f692ea7b6542ea2529b2e99ee532e86ca192e48fffd2e30869a2df7d7e62d993d4d2d920e5c2d8598e42d6bd8602d3c4e342d13142b2d0bae422d0125432cdf62d82cc663a72c8ed7c32c76e7bc2c09cb8b2b8c1d432b57f9062b51879f2ae907422a9d14172a994cca2a97ccdf2a6230c02a5c92ff2a23f4e029e3487529872c71293cc1c129118cb729018c1128e7344628c747de28a985ec2899f5ac289455042891e9e2282aaa3b27b71d74
  | 7, 4 => 0x3f5a453a3f0e12cf3f0028873ebec2ae3e9e3d9f3e5784fc3e43a00d3e06d4c33e02b9c43dbcd7213dab0aa53da1925e3d6d90453d459d153cdabede3cabcc2d3c58ab683c4b87dc3c338dad3c26095c3c1464d73bce382f3afaf7193ab1f0823a6dfa2b3a6769953a292a3239fa21cc39b52a9d397b149c3976a0a9395d73d239529d45390e35ac390150a338a299ca3881e6643862015637e6f419373c43c5367e3a47366f70bd364a85543636526735fecd0835dbc0e435c4d8d83582d56735223f6635001e8d34fe19b334b92a0c347febe234169700341521d83407c4b833a2557d33578265331534613300750432dee43232ca9fd232988ce5328181fc
  | 7, 5 => 0x4bd606374bc883e84bc468224bbd02394b526d134b41df5b4b0369744ac5b9a74a8dc97d4a6df7934a426bc849dd75b74982a83a4966a7df496638ed494dc8ea49485ef2493c1125491384b748eba98648d1af4748a0f85a485aadf0484b38dc48471d16483e998a47f4ffc147c2e0ae47690df24762affa472c79c246dbfe324653db0b4634331745553f88454df6fc44de564844b8afa144904b14446d3ac6446036eb44376a154434ab20441b4f5a43c02be1438943f44365acc642e5da0542c5273342a4fdf2429a14d5428bfec1427d6d0041e127b141946fa54128b85840f22e6a406ff8b64062af314043898640383abf3fb540213fa462ac3f66c3a9
  | 7, 6 => 0x5a38e5075a25d2055a04736659df87b459775ad4594cd1f358c8d24358603fab582d2a59577cac465744d1d657070c4f56f9ffcb56cf2e8f56be6d8f56b5173b567d76b85609d50955e5f96d55db901b55cf86e755cf1240556ef3b355662b08554b8737554729e854ff352254c5c3a154b6764c537e13f9531d996652f9014652f4068052bede4352bb119b52a1ccf6529265b75205269551b27c0b5149e0dc513ee176510ba27b501468925000f1064f794c924f69438b4f4e484c4f3dc68f4f0792e54edfaee24e8b8b504deac8fa4dac8f334d8676594d3931b74d005ddb4cafc42b4ca055284c940c4e4c83a5fa4c37c6724c30b8a94c1e43664be2eb4c
  | 7, 7 => 0x68c1164a6884795d687ffb5a6861f12767ed2e8267c7435b67938b906770f19466fc8cd366bb576e6688032766028f3c65a3f96a657fefb364e7d4c564e4a61b64cfb05664c9200f64818104641ece3e6412c20e6401096263e67dd563d7187c633cdcc762fa3f2962b7417c621c3cdc61c4ca0961077a756105ed17610435f860ad96c660927ba8603392ad5fe8db155fbf91bb5f722f0b5f57bf115f094b695efa27ce5ec6fa7f5e7a70745e6694185e3f459e5e0501665ddd22a35dc52a045da43b845d8b50955cdb3aea5c6f7e7f5c5f392f5c16ec3d5c09abb45bf9ce315bf3cfaa5be193a55bc1c96e5b5bdba75ae63bb05aa9b1995a9d9cf05a9addfb
  | 7, 8 => 0x7759e1837756b3d0772179ca7713c9a1770022c676db9df976ba1dcf7695fa5e7655c9c17654765275e5f45875d861e675ae762f75ab53c2758401bd75517b8274ffc07c74cdec9b74bd7c17743ee0ce74371f6173fcdb2e73a42ebe73803e2a7318b3507316609d72bce2ca71f93285710157bd70abd6ca7098fe7f708c04e07063380a703f9d3c6f0d31046e295eb96e1219f96def1a866de910696d71e4736d6e40fc6d26b6266cf2899a6cec92016c27a52b6bcc5de36b828e3b6b7f01cc6b7def1f6b34f9f16af5956d6af397156add70fe6aab71546a5d6d8d6a31dc946989a0f66938c5786937a9b76921447669031bbb68f9e0c368e6710468e33480
  | 7, 9 => 0x851b1d078496e31e8494ef12848f9194847892e484554d61842ce847841c76e0841b5931841b329083fff40483d8973a83b5fb2483af9dc38395fa128327345183134f6282af60f182782715821fca3381b98ef28191f8fd8159c9f0814e4b0480b9fb4580b9885780b868b780b0623380980f6f80761e00802f8b5e7f98ff3b7f7740317f16c98d7edf79a77ebd748f7e61588b7e1cc0b37e0913087dd0fff87d6c15fc7d58310d7cf4007c7c3eca207c35fc257c0960437b8560767b7562417b6994847b6057077b4e07a07b3f20127b35e3317ae2c92f7ac5a4297a7d515179f6d08479c76d927994591678b385b5785591a877fcaf7477f6ef0277919002
  | 7, 10 => 0x9172b724913f8f67913bc671911ea9a8911ba78c9113a2ba9110daea90fb7e4b90faa97290f0952e90941777901edd428ff1716e8f9568fc8f9538d68ed7b53c8ec5cd9a8e0bc07a8de4625f8dc0145e8da15e9c8d4c72af8d44168d8d31ab898d1a424e8d01ff228cd964bb8c5bedf68c384a368c3351a28c1c911a8ad8f9228a90479f89e1cbbf89e0e4fd89da4aa7896d434e8951777288f93b3988dc4f8288b9864e88afa99288acaf3d88abae2b887a3a628850a225881bae0987f8a54687ef607b87e6404787df43fd87cec30d878a31d4875bae1686c7bbed86a47f5d86909a6e868e90528681511885c8c0fd85c77d6f85c57529854c125f85325e86
  | 7, 11 => 0x9f5e7f6d9f4f3b7b9f2dd7079f2837459f21c3309ef5815a9ebf4db09eb96a409e40d3f99dede79d9da4174a9d94ea5e9d34bbb29d1992669d12b76f9cec36ec9cbc98229cb4557d9c8253ef9c5cfa4a9c542b6c9bed21319be15a4e9bab27c59b8fb2109b7673659b11dea19b0e5f319a9a9c9d9a8db0ae9a74c3bf9a5ced4f9a552cae9a1ae87b99f0740999ec7ff4999572f6998ff080997b0665993a6305991a769d99193c9098d1428798b8596997d5e878979656a29751a6df97332a1497202e20965daa8995f9899495100f3093da54a19347b7de9334d6a192a4fcfb927c3e889248a43492460ade91ca034991c827d091bbdcff91890b869181ceca
  | 7, 12 => 0xaba17a17ab565fe9aafa63baaa1d5a1ca9c9db72a9c19100a95474d6a93de178a8e27163a8cdcb30a89574a1a871e4ffa86a9815a84c7657a82e5aaba82b1c4ca80d0559a8079808a80442f3a7f7c580a7a3524ca6d67604a67b54c0a651fbc7a626013ea5feb2c4a5fb1a82a5d729caa5b70c88a586cc79a5034202a4d55030a458f83ba44f2b4aa3fbf24ea3d65963a39daa41a385af78a3120dc9a30438a1a2febe36a2d4b0bba2cdcad7a2ccd645a29e7d11a26abaf2a257c8cfa1d88848a1d49452a1c4a359a1bba7cca1b8e86da17419bfa13bc272a12ecd69a0d8e4b1a0c97d86a0aa0458a0a7792fa06d9418a02b5c099f9ed0dc9f9db1289f5f6e14
  | 7, 13 => 0xb72f2cf1b7103733b6d3c6f3b6a478edb678c9cab665f7e0b6223002b5f12616b5cb6bbdb5c738d6b57b861fb55bb435b532e75fb530286ab525092eb4dfba77b40281c5b3ce7facb3bc42dab398956eb33107d2b2df2d80b2de4f3db2d8015db2c32d25b2754e97b2115aa0b1935d20b17be717b12d927fb0e010e0b0d173beb0cee992b0b75cd8b0a89646b096b845b07fffe4b06bf8f2b03607c1b02433eab01f7f16b0093f9caff6235bafc067caafa095e0af750a15af01cab1ae98a93cae46bcf3ae322b3fadc0bf04adb2e3d5ada54cd5ad5428b2ace5c93aacbd1471ac9d4b7eac65e7a8ac5fbc6fac5bd2c7ac52b293ac16f3faac013418abd70eb2
  | 7, 14 => 0xc43be9b6c42598aac4198dc8c3b68ee5c3b495f9c344cd9cc3246cf4c31dbbbfc313fc70c2ad4645c2849f3bc2255789c219e298c1ef4465c19d0f9bc18604b2c1609695c1322c55c1275bc5c11c134cc07bc497c05b6139c047c27ebfb78c9abf9f4a40bf96f89dbf87f530bf7ad17dbf74741ebf602095bf3f0888bedeba0fbea80c7dbdfb7090bdbbc94abda6d551bd8f8998bd816734bd482c64bd3ced99bcd156aebc1796e1bc1030f8bbe8538dbbc864ccbbc40b66bb524b72bb0ba955bb0557aabaa00935ba7e2584b99cdd83b966b376b8f8d12bb8b0326bb89a4bd5b864182bb846c6edb8160f6db7d46b43b7ae08a2b7a1f54db789a7bfb739b4d9
  | 7, 15 => 0xd0e5aa67d0a52978d0a2f2ecd06dac55d02833bad0100f4bcfe8085ccfcce651cfc159bbcf407144cf007eb0ceb9c2d7ce973472ce860bb7ce7c4248ce6fb730ce143b7dcdc71827cd8b460ccd679067cd2dcdf1cd20acdacd12eb77ccfe52ceccd5d24dccab5ddbcc99620dcc6544b9cc6437cccc3ce952cc057ca9cbedf5bbcb6c6a60cb214f4fcb10e67ecb0790c2cab28e00ca9d12e7ca9be243ca148ff1c9f7080bc9def35ec9dbe0cfc945605bc871f6cbc861f688c7d6f5bac7c73524c7adb006c793c55ac6e5d93ac68757acc661a852c639282cc61e73d1c5bbbe75c5afee9bc577fa23c56630fac55a2346c5464492c537b917c5321e52c45af3f8
  | 7, 16 => 0xdda7b50cdd9b6548dd749ccbdd596074dcc2863adc9f5b07dc48edbadc40dd8fdbef145fdb8828b0db4abb3edb2d59dedae8fa02daa84752da208f12d9ec8cf9d9c529f5d9c403e7d9a8f6bdd969bdaed94878acd92f797bd8e2fc8bd8c02ba6d8751c69d823e535d8034276d7eff94dd7a57b10d74fbb92d74b9fccd72631afd71006a7d6f36b0fd6ecf6dfd6e6c563d69e9c4fd633f60ad63069a2d5badec4d582a74bd5723b89d544ecead4fca1f7d4c7837fd4a27a0dd46da0e1d42cda16d40d082cd3ef581dd3e17c61d321735fd31fd210d316e6c8d2d1f824d2c617f7d27dc9bcd27663d3d271b2e9d240b5b8d2306997d1d9204fd1a91410d165bd89
  | 7, 17 => 0xeae1ca45eab87239ea9f905bea86bbddea2c7e8ae9f51c55e9d6bf0ce9d2a346e9c7d1f7e98604ebe939927be8a85c02e888135ce8555ecde83bfeede7f9ecdfe7e1bd1ee7d97a98e7d186bee7bf7392e74bdd42e735b29ae6cbbf0de6be85d3e668c321e5fe8281e5eb0704e5d3c32de5a6d58ae592816be51bd518e512fc49e4d4099de4cb9d88e4aba412e4a125cde485ba91e4802607e45009ede441dd62e3d9d697e3d20e2be36cade1e345223ee2ac19d0e2a5312be2a2270fe289872de267e2dce2279065e2269ec9e1693461e123dac1e0a2eb0ae02ea024e02825e5dfe566cfdfc005fcdf3b8e03df0681a5deea97d0dedefa8ade5a3219ddb33bb8
  | 7, 18 => 0xf9b12052f960a7fbf9573119f926833ff90d0fe3f8e4b3acf85763bff7aedcd5f7a652a3f778a92bf771dbe4f75b0d17f72cb833f6d70d67f64e45d9f5aa601df53ae9b1f523895df4d1d519f4a87c20f494a606f48dc47df47e2e88f47c8197f3e928d1f3667e36f29d48ebf264f621f25253aef1ee5b8bf1b5788ff19ff405f180fe26f0c94cbff0b79276f0af8180f05a6807f008b8aeef27f59bef237065ef1f004ceec41471ee5c41c7ee232b98ee0f2c2aee0badebee090cfeedb5ee6dedb4ffc6edb1d2a7ed8889f2ed784389ed3a476aec0c4329ebfa5a3aebd2a9d9ebcdba36eba62559eb951f24eb693e5beb5f082aeb50b2f4eb1ba777eb0a8804
  | 7, 19 => 0xffd52eb8ff86af3afde20363fdb3b671fd9c6aa0fd7f85defd0886c5fcadcda0fc821ce0fc72c2dbfc6db308fc64b55cfc5978d2fc09642efb7822e1fb626c70fb3a3c78fb2c27e1fae590ccfacff10dfab63cc8faa106b5faa06856fa6b5027fa63eaaefa0eb0fffa009b7ef9f4b883f9deadd5
  | 8, 0 => 0xf011b9a0ebf39420ebc67fb0ea2ab780df8ccb50dcb36fc0dadfa5a0d3268a60c995b070c96cc030c773f860c5d09e50c51f0e90c0d30c80bfe0a830bec28f30b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d60a165c0409de22d109b19a3509362f25090539cd08f35af208acfdab089092cb0833f08107c4f17b078c2302074f616d074f5184072f7f9a0706b2c40703f3cf069910f8068a02260636a78e04d9263804c06354039fa6b5030b9f2e02c61e3b02aad2c5029f3d03025d084f02364b0c0207384501dbcf080151f42a012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x20e76f1520d44a15209f6777209e72432073dbac1f6c42e51f598dcd1f1de2f31d29cf891cf51ab41cca14431cb620801c4f9d401c4f95081c429a3b1bfa5e071bcad3701b7a5e6c1afe2ed51ac0a6871a69146e19cec22119adf71319532120191da05119056fde18f6971718d249fc188bc8eb183573b717beeb921795e897175364fb168f19c115ecdf7b15d17287158a5a4a1526407d14e4c638143b447a13e03d4013d5d67113b9b29913a62290137f559c13741cbf13172ba712afea60127e0843120d0f3e12034bf411f56dd811f2fca411aa665d11a74fbc10cf47f7107bd7e21046f544100673930fd78a7a0fc3b1df0f6354fd0f3fa5900f0eb80d
  | 8, 2 => 0x32ebe777326090e2321af59831e4c1ee31a90883316461b03152d1b930f8a76830ef0df930be63352fed1c872f407caf2f2a78582efa42272ee480802ecb0af82e8161812e5ad0f42e4d59812dc2dfc42d9095e52d85324f2d3e919c2d0125432c54b4db2c07c3d52b7606152b1fd4852adb030f2a92cbe42a709c152a6571862a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2299e18fb292cd5a028e43b1e28d33cda28c93b4a2877513827b71d74279ef90527700177264ef7d7263c19f42629e4ba2617efd52603f20d254a64ef25050bbd24582c842406283b237cdf752337f35b224ab559224177ba22081eaf21fceae3211ed878210bef7d
  | 8, 3 => 0x451c491b44a1f912446b0d1e43cc6717438943f44328eb01431145a44273a13c426ce242422334834210a9cf41bedf3841a5e610416b83fa41579f7d4129e34b412705514123d2d440bb7374404f1c0b404bf1993f6bf1183f3c68383f0e12cf3ea9d6383e70b6583dd5d1c13d79f0be3d6e44253d4653de3cecc7523cc69ad73c5a87423bef7fd43b6409d33b26574a3b256fed3ac240543a292a3239b58883394fb8b4392c4c5d38e1339038b598033842a06a3828b640379bce5137933a5537839df33758d8c136c21e2336b8da2f36703f8936650291362d840b360b263135d682b2351f28e73517af4534f241283415ef4933c660013380ffa732f7a626
  | 8, 4 => 0x55c416e955802c59555817c9554b87375531749d54faa4b654c439e75497707f547a381d53af9a6d53a138d5536d36bc53166aa952f4ce4052c7434052bb119b5288adbf5259d3f651fdb13b51e8ca4851b693ab5146eedb4fd860234fb656414f47666b4f3dc68f4f23b3f54f0792e54ef8d9b44ee79c974ea4dd984ddd2f934db846f84d8b8bdc4d1f0d0a4c976bcf4c197ce34beff0934bc883e84b9cd3284b8bd0864b7de2204b68370a4a3e12424982a83a493fdda948c49ed0488161e44881287348729a8747aa8650479eb2bf4747e7a84732c7a14729fcca4719203d467d24f346710d20466ebc01465f8381462e36a1460f73274553225e454ab35b
  | 8, 5 => 0x6633c4bb65a3f96a658d4dec6589e6d065386bc5650d0185649c97a1648b31c7640b0b2163edca6b63e0daa363794d07633cdcc7632cf89862e4a8246256236e623d59bb61c4ca0961aab76f619d587e61437d3a611f4c9560de9ed75fe8db155faa0f485f42f66a5f2c42f95f0070025ed814615ec4e5225e7a70745e76f40d5e46c38d5e39d9dc5e10b92b5df314645d220a4f5d17af7e5cf92bd15cd9d4965ccd19515c99a7b05c5f392f5c4f4d0e5c2d37a15c09abb45be9bf4c5bc117205b642e405b104e755abc8ed05a718fc25a659f515a3189ca59140b1a58c8d24358afec955843cc145709eed657071c3856cab36256b3b5c655cccda355ca6f1f
  | 8, 6 => 0x75a338447579939175091c4474b531aa74a1af3c744b2fc67433b9e773fcdb2e73f5bfea73f2d57473effae773d6544573c806ee739aba4d736600f472f0848b7238ba20723112c2716e180b712eded37124643070c409cc709f29e0709007b36ffb47d66ff842d26fe72bac6fbcfbd86efb5b9c6ee24f846ecbe70b6e9f6f316def1a866ddf9bf86ddf391b6dd143dd6dc9ac696d9071996d7021b16ccba2d86c9dac1a6c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916ba28d866b6945db6aad1ab56aa6156169dfb63469a020e96990f250698745fb692144766905f1de68cac95767c38335670c27f966a00faf6696369666849277
  | 8, 7 => 0x83f51b858379858d82b4986e82912c53825ef9ea81ae02be81825f16811449ba80f8674380bf2f298080963d80761e00805cdfa18059a2527fd0a08c7f4e6f717f3218677f07cb617ee6df907edf79a77eb1fcf27e66cd0b7e439ce07e29b6107e29734e7dbe67387d7af2fe7d6c23487cacc4a47c5139427c35fc257bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47ae5581c7a7d51517a72d5957a4a86af7a00961c79fe75a079eed83c79eac4a4796de2c778bbf1df789c2ad678684b4e781bbe88777bd8b37761408c771805597703944876f5200b769239d87610422375ae762f
  | 8, 8 => 0x971b78fa971576b396bfd52d95ef1abf95a5e402943c37c093ef512a93ed392e93b4f31693808039936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492251e7691890b86916cbbed913ca0a890ca03d590bdf75290bb5efa9016997d8fd5b8278f7e85b78f76f72b8ed83cbc8ebfc4d98dbb17a38d8d8c8c8d7d2b808d7050208cf9d90f8cf5db518ca08ee28bfe1f158bf9ac1f8bd5dd3d8b44b64e8b313f378af104c38abc432d8a80765f8a59084f891d8b73890870db887fc3178836d176878f7c00878bfb77873abcfc873a781286f6d099869920c38679d8ee866762fa863e8dca85e9baae84a4eb09848e733984833e2e846c584a84554d61843c7a35
  | 8, 9 => 0xa9167427a8cdcb30a854886da850758ba8249728a7d6ccb2a7c9a9c0a7b45779a7a3524ca7451c10a7325707a71f529ca707e295a6c36e48a69ea38aa693bdeea641cd3da6132c8fa5b90342a5979a20a3bc95ada390573ea35d48d6a2dc573ea2816e63a22ad984a1f93924a1227608a11191f4a0cdf1f5a0580e3aa01ea369a011c4b79fdffdca9f8dc5079f7083209ea809f79e57715f9e3da5289e2ebeaa9ddc40279d99e6009d88b8ae9d7dd3be9d74f3089d5b548d9d4346a79cc887c49c702a6a9c2db8489bab54569af4a6149ac5a49b9a74c3bf9a24df759a1f04419a1ae87b99f3538199e605dd9980045f98a02c339856c76d980b978697e95e7b
  | 8, 10 => 0xbca76cc7bc61b383bc25a7b5bc234ea6bbe65413baf6b536ba7e2584ba6412eaba5dd02cb94a71c2b917cd8fb8a6039ab87c35b6b7f3667ab777c4cfb7304f88b6ec6992b6e81122b6e1f9a3b6c6f64cb6b87180b6ad522db54ee1f2b5416367b3a73663b398956eb36f1e86b3294770b2eae545b2d8015db29d1a79b2840b19b270e6dfb1935d20b1835a13b12b8a76b0ba412eb074c118afe6373aafb0ccd5af22ab5caedf1bd4aea6f46eadeac070ade48d5aadb40031ad59fbe6ad3efc7bac857047ac0707d9ac040c56ac03c689aba938e9aba72f48ab623f55ab5143c1ab31a285aaf8f363aaab0016aa913bfaaa83b7faaa179779a9dcb0daa990779b
  | 8, 11 => 0xcf2bfc21cf1e1ca8cee4c0d7ce2f4783cdfdc547cd75390ecd3d5fe9cd12eb77cd087d4bcbf8a2e1cbc2a3a1cb9ed109cb56f0a8cb4cccc0cb0bf4d2caa8a944ca247a61c95ae30ec92832a7c88e04d1c8056c20c7b2b977c78ef939c77f12c8c74fc98cc749d4ecc665ab70c5abd254c57e8c6bc577fa23c56e85b2c4fea445c4ec7ab7c4c3a943c42f1e97c401c7bcc3b68ee5c39c7c4bc397ce49c35c2706c31a71ffc2f82f95c25b793ec24a4dcbc23db30dc1c961a3c1c7c6d9c1a17268c0b1d38bc068b8e9c05ae385c01f313fbf258e37bed389eebe91cc00be9151c1be46a967be3cff8dbe33af47be137c31bdfb7090bdadf2e6bd29a123bceb6ddd
  | 8, 12 => 0xdf7e4a35df752a01df632782df4c7c1bdf333469df3041e7deea97d0ded08536de2301cdddcd7784dd836026dd2676c2dcdb46dbdcae7700dc73032bdc3c4b8bdbed03a1db9cc1d4db22e5a3db1f1e4fdb1011a3da67937eda3e4308da3bba91d9d7a6ccd980a4dad94878acd92f797bd8bf007fd8a058a1d76b586dd7575791d744e4e4d70629ebd6d9413cd64c5e49d5f04245d5a17579d56e1b5dd54d50f2d513ef94d4faffb6d4e71ac7d46d5c29d422d79ed4029aa7d382f9b6d3803890d3261dd9d303e22ad2ef6187d2cc32a8d292fa8ed271b2e9d220727dd2093797d18f0176d170931fd134612bd0cad57cd0a58c92cfe6e6c3cfa4cb5dcf7e006a
  | 8, 13 => 0xf11ca230f0fd7c3cf0fa02bdf0c94cbff09436ceef8f5aa1ef7f5168ef602a22ef56e089ef463ff4eeeb9debeee682d4ee9ef714edc22ff3ed560f72ed529dd5ed4cb68ced407379ec49cb77ec06ed34ec02065ceb9a0147eb6e52dfeb693e5be9c11186e9b0e5b2e98519f3e955a311e86b9dcae857eb01e815afe5e7b46f4be7ab06f8e7a23e5ee7919837e7484ecae6c9add1e6b6c017e682d354e6593239e646e807e60659a2e5e6e061e5b9d19ce5b3348ae58ee174e5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e45009ede3db6be9e2b31bb3e2699555e267e2dce1daa23be1693461e145aa89e05891e7e052c65fdffc3c88dff6d8e6dfdf8bdf
  | 8, 14 => 0xff86af3aff350b83ff27f417fea82cddfe27bbcafe1aa226fe02d276fdcbb131fdae81a5fcfd74c7fc959272fc481500fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb443382faea3f8cfad91c3efab63cc8fa8ae9a3fa3b72c5f9ebca26f9cf5244f98822def9073b8ff886cad6f8213c27f7e6f7f4f7aaf52ff7705476f6d70d67f6b1a46cf6318ff3f5fca222f5d284e5f5cfbdb3f589f083f50052a3f4ea3e47f4d26aa8f4a87c20f43ab31cf4063ffcf3f7ad9df3481209f2d80fa1f2d2750bf2b86089f29d48ebf284aa95f2721ab8f1b3c92ff1585dc2f1551f9c
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a71f529ca31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d59321158a5a4a13753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeeeeeee00000000eeeeeeee0000000088888888888888888888888888888888ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaa00aa00aaaaaaaaaa00aa0033333333333333333333333333333333ffffffff00000000cccccccc00000000ffff0000ffff0000cccc0000cccc00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f000000000f0f0f0f000000000
  | 0, 2 => 0xff00ff00ff00ff00ff00ff00ff00ff33333333cccccccc33333333ccccccccffff0000ff000000ffff0000ff000000ccccccccccccccccccccccccccccccccffffffffff00ff000000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c055555555555555557777777777777777f0f0f0f000000000c0c0c0c000000000
  | 0, 3 => 0xaaaaaaaaaa000000aaaaaaaaaa000000fffffffffff0fff0000000000000000055555555555555555555555555555555ff00ff00ff00ff00cc00cc00cc00cc00aaaaa0a0aaaa0000aaaaa0a0aaaa0000fffff0f0ffff0000000000000000000000000000ffffffff00000000ffffffffffff0000ff000000ff000000ff000000
  | 0, 4 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000ff00ff00ff00ff33ff33ff33ff33ffaaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0aaaaaaaaaaaaaaaaaa88aa88aa88aa880000000000000000ffffffffffffffffaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a80000ffff0000ffff0000ffff0000ffffff00ff0000ff00ffff00ff0000ff00ff
  | 0, 5 => 0xcccccccccccc0000cccccccccccc0000ffffffffffff00000000000000000000c8c8c8c888888888c8c8c8c888888888aaaaaaaa00000000aaaaaaaa00000000ffaa0000ff000000ffaa0000ff000000ffaaffaaffaaffaacc88cc88cc88cc88aa00aa00aa00aa00aa00aa00aa00aa00fafafafafafafafac8c8c8c8c8c8c8c8
  | 0, 6 => 0x3333cccc3333cccc3333cccc3333ccccfffff0f0ffff0000fffff0f0ffff0000ff00ff00ff00ff00ee00ee00ee00ee00cccccccccccccccc0000000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a50f0f0f0fffffffff0f0f0f0fffffffff00000000ffffffff33333333ffffffffffff000000000000ffff000000000000
  | 0, 7 => 0xaaaaaaaa88888888aaaaaaaa88888888aaaaaaaa88008800aaaaaaaa88008800ffff0000ffff00000000ffff0000ffffaa55aa55aa55aa55aa55aa55aa55aa55ff00f000ff000000ff00f000ff000000ff00cc00ff00cc00ff00cc00ff00cc00cccc0000cccc0000cccc0000cccc0000aaaa8888aaaa8888aaaa8888aaaa8888
  | 0, 8 => 0xf0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fff00cc00ff00cc00cc00cc00cc00cc00aaaa8888aaaa88888888888888888888cccccccccc00cc00cccccccccc00cc00ccccc0c0cccc0000ccccc0c0cccc0000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0cccccccc00000000cccccccc00000000
  | 0, 9 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0cccccccc88888888cccccccc88888888ffffffffffccffccccccccccccccccccaaaaaaaa55555555aaaaaaaa55555555f00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ff00ff00ff000000ff00ff00ff000000ff00ff0000000000ff00ff0000000000
  | 0, 10 => 0xf0f00000f0f00000f0f00000f0f00000fffff0f0fffff0f0ccccc0c0ccccc0c00000ffffffff00000000ffffffff00000000ffff0000ffff3333ffff3333fffffffff0f000000000fffff0f000000000ffff0000ffff0000fcfc0000fcfc0000ffffffffffffffffccccccccccccccccffffffff00000000ffffcccc00000000
  | 0, 11 => 0xfffff0f0ffff0000ccccc0c0cccc0000cccc3333cccc3333cccc3333cccc3333ffffffffff0000000000000000000000f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0ffffff00ff00ff00ffffff00ff00ff00ff000000ff000000ff000000ff000000ff00f000ff00f000ff00f000ff00f000aaaaaaaa888888888888888888888888
  | 0, 12 => 0xffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555ffff0000ffff0000ffff0000cccc0000ffffff0000000000ffffff0000000000ffffffff00000000eeeeeeee00000000f0f0f0f0f0f00000f0f0f0f0f0f000000f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0
  | 0, 13 => 0xffff00ffffff0000ffff00ffffffff00ff00ff00ff00fc00fc00fc00fc00ffffffffffff0000cccccccccccc0000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0aaaaaaaaaaaaaaaaaaaaaaaa88888888f0f00f0ff0f00f0ff0f00f0ff0f00f0fffaa0000ffaa0000ffaa0000ffaa0000cc88cc88cc88cc88cc88cc88cc88cc88
  | 0, 14 => 0x99999999999999999999999999999999ff00ff00ff00ff0000ff00ff00ff00ff5555555555ff55ff5555555555ff55ffcccccccccccccccc3333333333333333ffff0000ffff0000aaaa0000aaaa0000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffffaaaaaaaacccccccc88888888ffffffffff00ff00cccccccccc00cc00
  | 0, 15 => 0xffffffff0000000000000000ffffffffff00ff00ff00ff00ff00ff00cc00cc00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0000000000ff00ffffffffffffffffffffffffff00000000ffccffcc00000000ffff0000fff00000ffff0000fff00000cccccccc33333333cccccccc33333333fffff0f0ff000000fffff0f0ff000000
  | 1, 0 => 0xfafafafa00000000fafafafa00000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8aaaa0000aaaa0000aaaa0000aaaa0000f000f000f000f000f000f000f000f000fff0fff0fff0fff0ccc0ccc0ccc0ccc0ff0000ffff0000ffff0000ffff0000ffccccc0c0ccccc0c0ccccc0c0ccccc0c0fffff0f0fffff0f00000000000000000
  | 1, 1 => 0xcccccccccccc8888cccccccccccc8888ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffffffffff00ff00ffffffffff00ff00ffff0000ffff0000ffff5555ffff5555fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000aaaa5555aaaa5555aaaa5555aaaa5555
  | 1, 2 => 0xffff0000ffff0000ff000000ff000000fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffaaaaaaaaaaaaaaaaccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8cc00cc00cc00cc00cc00cc00cc00cc00ffffffffcc00cc00ffffffffcc00cc00ffffffff00000000f0f0f0f000000000ffffffffff00ff00ff00ff00ff00ff00
  | 1, 3 => 0x33333333333300003333333333330000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeef0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000cccccccccccccccc00000000000000003333333333333333f0f0f0f0fffffffff0f0f0f0ffffffffffffffff000000000000000000000000
  | 1, 4 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaa0000ffaa0000aaaa0000aaaa0000ffffffffffffffffcc88cc88cc88cc8805050505ffffffff05050505ffffffff0000000000ff00ff0000000000ff00ffffffffffffff0000ffffffffffff0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffff0000ffff00008888000088880000
  | 1, 5 => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffffffffffff3333333333333333ffffffffffffffff000000000000ffffffffffffffffffffffffffff00000000fffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 6 => 0xfefefefe00000000fefefefe00000000ff00ffffff00ffffff00ff00ff00ff00ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaa00000000ffffffff0000000000000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 1, 7 => 0xffff0000ffff00ffffff0000ffff00fffffffffff0f0f0f0fffffffff0f0f0f0ffffffffaaaaaaaaffffffffaaaaaaaaffffaaaaffffaaaaffffaaaaffffaaaaeeeeeeeeeeeeeeeeccccccccccccccccffffff00ffffff00ffffff00ffffff00ff00ff0fff00ff0fff00ff0fff00ff0f55555555555555554444444444444444
  | 1, 8 => 0xffffffffccccccccffffffffccccccccffccffccffccffcccccccccccccccccc03030303030303033333333333333333ffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ffaaff00ffaaff00ffaaff00ffccffccffccffccffccffccffccffccffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000
  | 1, 9 => 0xffff0000ff000000ffff0000ff005555444455554444555544445555444405050505050505050505050505050505ffffffff0000ffffffffffff0000ffff00000000ffffffff00000000ccccccccccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0
  | 1, 10 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffff0000ffff0000fff00000fff00000ccccccccddddddddccccccccddddddddff33ff33ff33ff333333333333333333ffffffffffffffffff000000ff00000033333030333330303333303033333030ffaa0000ffaa0000ff000000ff000000ffffccccffffccccffffccccffffcccc
  | 1, 11 => 0xccccccc0ccccccc0ccccccc0ccccccc0ff00ff00ff00ff00ff33ff33ff33ff33ffaaffaaff00ff00ffaaffaaff00ff00ff00ff00ffffffffff00ff00ffffffff11111111111111111111111111111111ffffffff00000000ffff000000000000ccccccccccccccccccc0ccc0ccc0ccc00f0f0f0f000000000f0f0f0f00000000
  | 1, 12 => 0xf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030f3f3f3f3f3f3f3f33333333333333333fcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffffffffccccccccffffffffffffffffffffccccffffcccc000000000000000000ff00ff00ff00fffafaf0f000000000fafaf0f000000000
  | 1, 13 => 0xffffffffffffffffcccccccc000000000000ffaa0000ffaa0000ffaa0000ffaaffffffffffffffffcccccccc88888888fffffffffffffffff0f0f0f00000000055555555550055005555555555005500ffffffff33333333333333333333333300005555000055550000555500005555ffffffff88888888ffffffff88888888
  | 1, 14 => 0xfffffcfc00000000fffffcfc0000000000ff00f000ff00f000ff00f000ff00f0f0f0ffff0000fffff0f0ffff0000ffffbabababababababababababababababa03030303030303030303030303030303f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f30055005500550055555555555555555511111111111111113333333333333333
  | 1, 15 => 0xccc0ccc0cc00cc00ccc0ccc0cc00cc00ffff0000ffaa0000ffff0000ffaa00003333333333ff33ff3333333333ff33ffff00ff00ff00ffffff00ff00ff00fffffafafafafafafafaaaaaaaaaaaaaaaaaccccccccccccccccc8c8c8c8c8c8c8c8fffffafa00000000fffffafa000000000f0f0f0f0f0f00000f0f0f0f0f0f0000
  | 2, 0 => 0xffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000fffffffff0f0f0f00000000000000000ffff0000ffff0000eeee0000eeee0000cccccccc88008800cccccccc88008800ffffffffccccccccccccccccccccccccccccccccccccc0c0ccccccccccccc0c0ffff0000ffff0000ffff3333ffff3333
  | 2, 1 => 0xccffccffccffccffcccccccccccccccc0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccff00000000000000005555555555555555aaaaaaaaaaaaaaaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffffffffffffffffcccc0000cccc0000cccccfcfcccccfcfcccccfcfcccccfcf
  | 2, 2 => 0xcccccccccccccccccc88cc88cc88cc88ffffffff0f000f00ffffffff0f000f00ffff0000f0f00000ffff0000f0f0000000003333000033330000333300003333ffffccccffffccccccccccccccccccccccccffffccccffffccccccccccccccccfffffff000000000fffffff000000000ffccffccff00ff00ffccffccff00ff00
  | 2, 3 => 0xf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf00000ffff0000ffff0000aaaa0000aaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbaaaaafafaaaaafafaaaaafafaaaaafaf0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffee0000ffee0000ffee0000ffee0000cccccccccccccccccccccccc88888888
  | 2, 4 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0cc88cc88cc00cc00cc88cc88cc00cc00cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd333333333333ffff333333333333ffffffff0055ffff0055ffff0055ffff0055ff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300ffffffff00000000aaaaaaaa00000000
  | 2, 5 => 0xff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3cccccccccccccc00cccccccccccccc00ff00ffaaff00ffaaff00ffaaff00ffaa00000f0f0000ffff00000f0f0000ffffffff3333ffff3333ffff3333ffff333333330000333300003333000033330000
  | 2, 6 => 0xf0f0f0f0fffffffff0f0f0f0f0f0f0f000000f0f00000f0f00000f0f00000f0f0000ffff0000ffff0000ff000000ff00fffafffa00000000fffafffa00000000ffaaffaa00000000ffaaffaa00000000000000000000000000000000ffffffffffff0000ffff0000ffff0000ff0000000055ffff0055ffff0055ffff0055ffff
  | 2, 7 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0ff0000ffff0000ffff5555ffff5555ffffffffffffffffffff0000000000ff00ffffffffff00000000fcfcfcfc00000000fafafafafafafafafafafafafafafafaffff00f0ffff00f0ffff00f0ffff00f055555555555500005555555555550000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 2, 8 => 0xccccc8c8ccccc8c8ccccc8c8ccccc8c8ffff0000ffff0000ffcc0000ffcc0000cccccccccccccccccccccccccc00cc0000003333000033333333333333333333ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffffffffffccc0ccc0ccc0ccc0ffffffff33333333ffffffff3333333333333333000000003333333300000000
  | 2, 9 => 0xffffffffffffffffcccccccccc00cc000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c00000000ffffffff0f0f0f0fffffffffc888c888c888c888c888c888c888c88800ff00ff0000000000ff00ff00000000ffffffff00000000ff00ff00000000003322332233223322332233223322332200330033003300333333333333333333
  | 2, 10 => 0x3333ffff3333ffff3333ffff3333fffff0f0f0f0fffff0f0f0f0f0f0fffff0f037373737373737373737373737373737ffff0000ffff0000ffff00ffffff00ff00ff00ff00ff00ff00cc00cc00cc00ccfafafafa00000000f0f0f0f000000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaacc80cc80cc80cc80cc80cc80cc80cc80
  | 2, 11 => 0xff88ff88ff88ff88ff88ff88ff88ff88f0f0f0f0f0f0fffff0f0f0f0f0f0ffff05050505050505055555555555555555000000000f0f0f0f000000000f0f0f0fffffffffcccc0000ffffffffcccc0000fafafafaf0f0f0f0fafafafaf0f0f0f0ffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00
  | 2, 12 => 0xfffffffffffffffffcfcfcfcfcfcfcfcaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa33333333330033003333333333003300fafafafaaaaaaaaafafafafaaaaaaaaac8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c0cccccccc88880000cccccccc88880000fffa0000fffa0000fffa0000fffa0000
  | 2, 13 => 0xffff0000ffff0000cccc0000cccc00000000ffffffff00000000f0f0f0f0ffffffff00000000ffffffff3333333300000000fafafafa00000000fafafafa00330033003300330033003300330033ffffffffff000000ffffffffff000000ffffffffffffffffaa00aa00aa00aa00aaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 2, 14 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa33333333777777773333333377777777ffffffff00000000fffff0f00000000032323232323232323232323232323232cccccc88cccccc88cccccc88cccccc88f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0fffff0f000000000f0f0f0f00000000033773377337733773377337733773377
  | 2, 15 => 0xccccccccc8c8c8c8ccccccccc8c8c8c8bbbbbbbbbbbbbbbb3333333333333333ccccccccccc0ccc0ccccccccccc0ccc0ffaaaaaaffaaaaaaffaaaaaaffaaaaaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaf0f0f0f0fff0fff0f0f0f0f0fff0fff0ffffff00ffffff00ff00ff00ff00ff000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a
  | 3, 0 => 0xaaaa0000aaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaaaaaa8888aaaa8888cccccccccc88cc88cccccccccc88cc8800000000555555550000000055555555ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0cccccccccc000000cccccccccc000000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff
  | 3, 1 => 0xffffffff00000000ffaaffaa00000000ffff0000ffff0000aa000000aa000000fffffffffff0fff0fffffffffff0fff000000f0fffffffff00000f0ffffffffff0f0f0f0fafafafaf0f0f0f0fafafafaccccccccffffffffccccccccccccccccffffffff05050505ffffffff05050505aaaaffffaaaaffffaaaaffffaaaaffff
  | 3, 2 => 0xff00ff33ff00ff33ff00ff33ff00ff33ffffffffaa00aa00ffffffffaa00aa00ffff3333ffff33333333333333333333000f000f000f000f000f000f000f000ffffffffff0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccc0c0ccccc0c0ffff0000ffff0000cc000000cc000000ffffffff00000000fafafafa00000000
  | 3, 3 => 0xffffffffffffffff00000f0f00000f0fcc88cc8888888888cc88cc8888888888ddddddddddddddddccccccccccccccccccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa
  | 3, 4 => 0xffff0000ffcc0000ffff0000ffcc0000cfcfcfcfcfcfcfcfccccccccccccccccffffffffffffffffa0a0a0a0a0a0a0a0ffffffff00000000ffffffff0f0f0f0fffffffff00000000c0c0c0c000000000ffffffffffffffffaaaa0000aaaa0000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0f
  | 3, 5 => 0xf0f0f0f0f0f0f0fc8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c033333f3f33333f3f33333f3f33333f3f33333333222222223333333322222222ccddccddccddccddccddccddccddccdd55555555444444445555555544444444ccccccccccccffffccccccccccccffffff00ff00ff00ff00ff00cc00ff00cc00
  | 3, 6 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a000ff00cc00ff00cc00ff00cc00ff00cc00000000333333330000000033333333ffffffffffffffffccccc0c0ccccc0c000000000f0f0f0f000000000f0f0f0f055555050555550505555505055555050ffffc0c0ffffc0c0ffffc0c0ffffc0c000ff00ff00ff000000ff00ff00ff0000
  | 3, 7 => 0xffffffffff00ff00cccccccccccccccccccccccccccc0000ffffffffff00ff00ffffffff00000000000000003333333333333333333333330000ffffffffffff0000ffffffffffff00000000000000000000ffff0000ffffffffaaaa00000000ffffaaaa000000000000ffff0000ffff00ffffff00ffffff
  | 3, 8 => 0xffffffffffff0000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5cccfcccfcccfcccfcccfcccfcccfcccf00550055005500550055005500550055333f333f333f333f333f333f333f333f33303330333033303330333033303330ffff0000ffff0000fafa0000fafa0000ffffffffffffffffc8c8c8c8c8c8c8c8
  | 3, 9 => 0xf0f0f0f00000f0f0f0f0f0f00000f0f0aaaaaaaaaaffaaffaaaaaaaaaaffaaffbbaabbaabbaabbaabbaabbaabbaabbaa00000000ff00ff0000000000ff00ff000000000000000000fffff0f0fffff0f03333333333333333000000000000000033333333ffffffff33333333ffffffffffffccccffff0000ffffccccffff0000
  | 3, 10 => 0xffffcccc00000000ffffcccc00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000fffff0f0f0f030303030f0f0f0f030303030ffffffffffffffffcccccccccccc0000ffffffffffffffffeeeeeeeeeeeeeeee00000000fffff0f000000000fffff0f0f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 3, 11 => 0xfffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfccceecceecceecceecceecceecceecceecccccc000000000000cccc000000000000ffffaa00ffffaa00ffffaa00ffffaa00ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffffffffffffffccffccffccffcc
  | 3, 12 => 0xffffffff0000000055555555555555550000000000000000faaafaaafaaafaaafaaafaaafaaafaaaccccccccc0c0c0c0ccccccccc0c0c0c0ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeeeeecccceeeecccceeeecccceeeecccc
  | 3, 13 => 0xffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffff0000ffffffff00000000ffffccccccccccccffffccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000fffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c0
  | 3, 14 => 0xffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeefff0fff0f0f0f0f0fff0fff0f0f0f0f00000000000000000f0f0f0f0f0f0f0f00000000000000000ffff0000ffff0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff0000000044444444444444444444444444444444
  | 3, 15 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaffffffffffffffffffff000000000000eeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000fff0fff0fff0fff0ff00ff00ff00ff00cccccccccccccccccccc0000cccc0000
  | 4, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aaffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefe0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa
  | 4, 1 => 0xfffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f000000000000000000ff000000ff000000ff000000ff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff0000cccc0000
  | 4, 2 => 0xffffffffffffffffffaaffaaffaaffaacccc8888cccc8888cccc8888cccc88880f0f00000f0f00000f0f00000f0f0000ffff0000ffff0000ffff000000000000fff0fff000000000fff0fff000000000ffffffffaaaaaaaaffffffff00000000fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 4, 3 => 0xffccffccffccffccff00ff00ff00ff00fafaf0f0fafaf0f0fafaf0f0fafaf0f0fffffffffffffffff0f00000f0f00000ffccffcc00000000ffccffcc00000000fafa0000fafa0000fafa0000fafa0000ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafacccccc00cccccc00cccccc00cccccc00
  | 4, 4 => 0xffffaaaaffff0000ffffaaaaffff0000fcfcfcfc00000000fcfcfcfc00000000ffff0000aaaa0000ffff0000aaaa0000fff00000fff00000fff00000fff00000fffffafafffffafafffffafafffffafa0000000000000000ff00ff00ff00ff00ffffffffffffffffffffffffaaaaaaaa00cc00cc00cc00cc00cc00cc00cc00cc
  | 4, 5 => 0xffaaffaaffaaffaaff00ff00ff00ff00ffffaaaaffffaaaaffff0000ffff0000ccccccccccccccccc0c0c0c0c0c0c0c0fffffffff0f00000fffffffff0f00000ffffffffffffff00ffffffffffffff0000ff00ff00ff00ff0000000000000000ffffff00ffffff00ffff0000ffff0000fffffffff000f000fffffffff000f000
  | 4, 6 => 0xffff8888ffff8888ffff8888ffff8888ffffffffffffffff88888888888888880000000000000000aaaaaaaaaaaaaaaaffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffffaaaaaaaa00000000ffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00
  | 4, 7 => 0xececececececececececececececececffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f055555555000000005555555500000000fff0fff0ff00ff00fff0fff0ff00ff0055550000555500005555000055550000eeeeeeeecccccccceeeeeeeeccccccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 4, 8 => 0xfaf0faf0faf0faf0faf0faf0faf0faf0cccccccccccccccc8888888888888888ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0cccccccccccccccccccccccc00000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0
  | 4, 9 => 0xfffffffffffffffff000f000f000f0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00f000f000f000f000f000f000f000f0fffffffffcfcfcfcfffffffffcfcfcfc50505050505050505050505050505050fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f055005500550055005500550055005500ffffffffffff0000ffff0000ffff0000
  | 4, 10 => 0xfff0ff00fff0ff00fff0ff00fff0ff00ffcc0000ffcc0000ffcc0000ffcc0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0fffff0f0fffff0f0f0f0f0f0f0f0f0f00f000f000f000f000f000f000f000f00ffccffccccccccccffccffcccccccccc
  | 4, 11 => 0xffffffffaaaa0000ffffffffaaaa0000fffff0f0fffff0f0ffff0000ffff0000cccccccccccccccccc00cc00cc00cc00ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fafaaaaafafaaaaafafaaaaafafaaaaaffffffffc0c0c0c0ffffffffc0c0c0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x1009020140041e60540902014074006010030301c0040060140900c1406c1a60240b0480106400601009020140041360241802014004006010080500e05c0060100900c0105800605409020140041360140402412044006010090301003c006010090200e0340060240c02c0102800601009020070180060140400c02004006
  | 6, 0, 1 => 0x1003070010c40060c00900c2f0042e6010090202d0b000608c04024080500e60ac09020140040060100900c0c0440060140400c2a0a4006014040242809c006014040480109800601009020140940060140400c1c09000608c05010030700f60140402412088006014090480f0840060102000c14004006010090201407c006
  | 6, 0, 2 => 0x140900c140043d601003030010980060140400c140f0006024030300f0840060143b00c1406c0060143a00c390e00060140902c1203c0060140900c010dc0060d809020140041360140400c3503c006010030301c004346054080500105c00601404024140cc006010090300f0280060540902001034006010090500e0c8006
  | 6, 0, 3 => 0x140400c1c0440060544811c140040060100c070120040060100911814004006014040701000400605409050010c8006024030300b03c0060140400c4511000601009020430380060140902c1200400608c15024080500160140900c420041a6014040701207400601009104400fc00601009020140f8006010090480f064006
  | 6, 0, 4 => 0x24080500e084006010080500105c136010090204d0041360100902001034136014030700f0840060100900c141300060140902c12004346024030300b0040060140412c14004006014041281c004006014040700f028006010080301c004006014090201406c1a60c04902014004006010030301c0740060100902014074136
  | 6, 0, 5 => 0x143b0201406c00614c5915c140040060100900c0c1600060140915c56004006024030500115400601409048011500060240302c010c400614c3b00c14004006014040241203c0060140914812004006010090205103800605409020430040061400900c0b00400608c050101c04801601009020400fc0060100913c4e0b0006
  | 6, 0, 6 => 0x140902c1207400601009050010c813608c0400c0c070016010030700f0640060c049188140040060140407001184006014091800b0040060143b00c140041a60140900c5f0040060140900c5e0040060104800c4300413601009020140045d6014040245c16000616c5a020140040060140302c1c03c006024030300b004346
  | 6, 0, 7 => 0x100900c0f0c40060240c02c12004006014040246c03c0060140902c100040060100900c0c1ac006014091a8140040060146900c680a400619c0900c1400400601404024030506661940900c0c00400605409020510040061905a02014004006024030300115000601409020420041a60100900c6303c0060100900c0c03c006
  | 6, 0, 8 => 0x540902014038006014040247200400608c050240b0480160100900c710b00060141c04801084006010090204e0b00060104800c700040060100900c0c0fc006024080300b004006010090204300413602408050011bc006024030300b0740060140b0480105c0060100c07010004006014041b8120040060c00900c6d004006
  | 6, 0, 9 => 0x14040480f05c0060104800c1403813602408050010841360100c070010280060143b020140041a6014090205f0040060140400c14004766010090301203c006014040241003c006010090201403800601009020141d400601404024030047460140400c1c03c00614c3b0201400400600c0c02c0105c006024080502c1cc006
  | 6, 0, 10 => 0x1404024140047d60140400c0f09800601009020700040061f004024080500160101c048010640060107b00c1c004006010090200c03c00608c0900c0c02c0161e809020140040060100900c790040060140902c0118400600c0c0700108400601009020510041360140b070120040061e0090201400400601404024031dc006
  | 6, 0, 11 => 0x8c04024030300f6014040240f1840060148200c14004006014040701203c0060c03b0201400400601009020140381360140915c810048060240c02c100040060100900c140047f614c4900c14004006054090201400400600c0c02c1c004006010030300f05c00608c05010090480f60d809020140380060107e00c0c004006
  | 6, 0, 12 => 0x140900c14220006010030301c03c00601404070120040060100921c8609c0060145a00c6821400601404210830040060544802014004006014040201c03c006
  | 7, 0, 0 => 0x920100902014004007000050240314401150007000230100900c91050017000230140402414048017000042400902014004007000050100900c8f004007000050108e050010288d70000502403050010842e7000530100900c140740070008c0100902001034007000050d809020140740070000402403030010340070000522c0900c1400400700005024031441d084007000050100922801034897000051a40900c51004007
  | 7, 0, 1 => 0x50240302c0126800700005010030040d05c00700004024990500106400700004024140043200098700005024081440108400700005024970500102800700004024030500e0640070000501096210010340070008c010080500105c007000051a40900c14254007000050100900c940040070000400c140300105c007000050540905001028007000050100900c9303c007000050108a0500105c897000050104905001028007
  | 7, 0, 2 => 0x300245a02014004007000a20c00900c142840070002301404024030501d70000402403050a1064007000050100900c4e07400700005024010340a084007000051240305001084007000050240305001280007000050100900c0127c007000050100900c9e0180070000402403274060640070005301009020140040070000523803050010848d7000051940900c5100400700023014040249c05001700023014040249b0040a7
  | 7, 0, 3 => 0x50240305073074007000050245102c12004007000050100900ca5004007000050100900c511ac00700005010030d451004007000040240305001290007000050500102817084007000050540900c51004007000050104900c51004007000230140900c9b004217000051905a00c1400400700005010091881407400700004024080500128c007000050d83b00c14004007000040245103001028007000050100900c1203c007
  | 7, 0, 4 => 0x50105900c14074007000050240305001084007000050244f0500108400700005024030500b03c00700005010510040a05c0070000900c5103001084007000050100900c14004aa7000230100921c03050017000a90100927014004987000052a00915c8100400700023014040240805001700004024030049a06400700005010090204e004007000050249700c510040070000502403050a7298007000000100902014004136
  | 7, 0, 5 => 0x502403050b2084007000050100307001018007000041ec0900c510040070003602408050010b0007000040240805001000b17000530100900c01034007000050100913c51004007000050d809020010340070000501009020140041a700000010030301c00400600005010092c0ac004007000050100900caf2b8007000a90100900c14074987000050100900c7100400700005024ad2b001084007000230140402403004ab7
  | 7, 0, 6 => 0x51a40900c6800400700005010590201400400700005010b900c14004007000050100900c5103c347000050100900c512e00070000500c5100417084007000050d8090204200400700004024b700c14004007000052d8030500108400700005024031440b07400700004024140740a06400700005024032d4012d000700005010140701200400700005010090503f0280070000501009050012cc0070000502408050011cc007
  | 7, 0, 7 => 0x690240305001064007000050103a0500102800700005024030503f084007000230100900c1403001700004024030500f064007000bd01009020140b00070008c0104800c43004007000360c00900c14004007000a90100902014004987000052f009050850280070000501009020bb00400700053010030500105c007000052e85a05001028007000040245104801064007000050d8080500105c0070000501009020140e0007
  | 7, 0, 8 => 0x23014042588405001700004024031441d064007000be0100902051004007000050100918801034007000050100900c510fc0070000502403050011bc007000050100900c8607400700005010030501c0740070002301404024030040d700005010c224c01028007000053040900c14074c07000052fc0900c1400400700005024081440b0040070002323004024080500170000900c1407421064007000be0240805001084007
  | 7, 0, 9 => 0x53080324c01084007000050100900c43004137000050100931801028007000052f00900c51214007000052e85a00c51004007000050240300473034007000090201400421064007000050100900c0131400700005010090480103c007000053100900c141cc007000a20c00900c140042e7000050e803050010840070000402403050010642e70000530c5a00c14004007000230140400c1400417700005010031380105c007
  | 7, 0, 10 => 0x50103a00c51004007000050100900c3803400700005010090208600400700005010090bc01028007000050105900c0103400700004024030500132c0070008c01009050010c8007000230140905001028217000050100900cca00400700005010620500105c00700005010080501c00400700005024c90500132000700005024030300b004007000c70100910001028007000053040902014004c0700005010c4020140a4007
  | 7, 0, 11 => 0x5024030500b00400700005024030500133c0070002301404024510040a7000050100902c120040070000423803050010648d70000900c510300b004007000bd0100900c2c0340070003614c0902014004007000050100900c143380070008c0104811c140040070000500c140047305c007000a90100900c01034987000040240814401064007000050100905027334007000cc0240805001084007000040248700c86004007
  | 7, 0, 12 => 0x5024030bc0108400700005024d300c14004c07000050100900c01348007000a9010030500105c98700005010032ec0105c007000150240305001064007000050244105001084007000a20c04900c1400400700004024010340a064007000041240305001064007000c70240310001084007000050100900c8107400700005024d100c1400400700005010030503805c007000050240331801084007000053400900c39004007
  | 7, 0, 13 => 0x50100900cd9004007000230140900c510042170000502414004d8084007000050100900c680040070000500c5102c0105c007000040500102817064007000050100910451004007000052a00915c1435c007000230100900c9b004197014c41680305001000c080000925c0305001064007000050106e00c51004007000053580900c14004007000bd010030502c05c007000050100900cd5004007000050100900c01350007
  | 7, 0, 14 => 0x5b0100902014004007000053040900c01034c0700005010c400c29034007000050100911c140041370002314c04024030500170000501009020810040070000900c0103421064007000043740902014004007000043700902014004007000230143602408050017000050100900c142842e7000050100900c0636c0070000436809020140040070000400c140301c004007000050100900c0f268007000050100900c4e0b0007
  | 7, 0, 15 => 0x50d809020140041a7000050540900c14038007000050103b02014004007000e30100900c0c004007000a20c00900c1400400700004024ad2b001064007000053880900c0b0040070000501003050013848d7000040240305001064007000050100914401360007000040244f0500106400700004024e000c14004007000050100900cdf004007000050100900c4307400700005010de00c51004007000050100307001034007
  | 7, 1, 0 => 0x4024140301000400700005010032180105c007000050100900c013a8007000050100900c560040070000502403050853a4007000e80100900c40004007000050100939c0139800700005010090201d0340070008c0104805001028007000050d80900c5100400700005304030500105cc07000050100900c9b074007000050100900c0139400700005024030502c1cc007000050240339001084007000030500105c21064007
  | 7, 1, 1 => 0x502403050013b800700005010090209b004007000230140402462050017000050100900ced004007000053105a00c1421400700004024ec0201400498700005010080501d05c007000053403a00c39004007000530105900c14004007000230140402403138017000050100900c143ac007000050100900c1c03c0070000400c510041706400700005010090204300400700005010091441203c007000050104900c14284007
  | 7, 1, 2 => 0x50100911c1407400700005024f502014004007000050100900cf403400700005010090500102813700005010092b0013cc007000230140900c1400473700005010093c851004007000052a00915c5100400700004024030503f064007000050100900c143c4007000050100926414004007000050105107001028007000050100900c013c000700004024030300103c0070000402403050ef0049870008c1200305001084007
  | 7, 1, 3 => 0x40248700c14018007000040c0090201400400700005010032040105c00700004024030300b004007000050100900cfb034007000230140402403050387000230140416403050017000050100900cfa004007000f90100900c140040070000501009050013e0007000f70100900c14004007000bc0240305085064007000ba1680305001064007000920100900c400040070008c0104800c510040070000501003050013d8007
  | 7, 1, 4 => 0x5010090205103c007000230140900c5102c017000054000900c510040070002301009050010281970000501003050fb05c0070000502403050010841370008c0100902043004007000043080324c010640070000501009020ff004007000053f80900c14004007000232f404024030502c7000040e80305001064007000bd0100900c4e0b00070000500c5107001084007000050100900c013f400700005010fc00c14004007
  | 7, 1, 5 => 0x50100900c28004007000050100310c0105c007001070240305001418007000040240805001001057000050240341051004007000050100900d03004007000050100900c2d004007000000140902c1200400600005010030740d05c00700004024990501d064007000050100900d02074007000090201400421000987000050100900d01004007000050100900c01268007000640100902014004007000040249105001028007
  | 7, 1, 6 => 0x50100900c0c03c007000230140400c1407001700004024030bc01064007000050100900c144310b70002301404310030502970000900c9105001084007000054280900c14004007000050241404801084007000230240305001084197000051e80900c14004007000050240305109004c07000040244105001064007000052a00915c1400480700004024080042c034007000050100900d08004007000040240331801064007
  | 7, 1, 7 => 0x50245200c14004007000050100914412004007000230100900c510041970000402414004d8064007000050100343c0105c00700004020140042c05c0070000501009020142550b700023014040240321801700005010090201435c00700005010080040d05c007000050100902102004007000cc024030500143800700005010090501d028007000050100326c0105c007000050100900d0d004007000a20c00900c2f004007
  | 7, 1, 8 => 0x51a40900c14004007000050100911c010340070003602403050010640070011601009050010280070002301404024080501d700004454090201400400700004024031440c03c007000530100900c8100400700005024030e401450007000050104900c140042e7000050100900d13074007000050249c05001084007000050240344801084007001110100900c14004007000040240324451004007000050111000c93004007
  | 7, 1, 9 => 0x50100900c7000400700005010470500105c007000050100900c51074007000050100902113004007000050240305001150007000054640900c14004007000050100900d180040070000402403390010640070000501009004ab028007000050100924c12004007000040248705001028007000050100927051004007000050100900d17004007000050107e00c51004007000050d83b0201400400700005024030501d084007
  | 7, 1, 10 => 0x40249902014004007000040240302014038007000a80245705001064007000050105a00c680040070000921c0305001084007000050100900c2f284007000050100900c1446c00700005010090501d0c80070000502408050010840070000500c5102c1c004007000052389700c140048d700023014040240320401700004024034080c00400700005010091440146800700005010031440f05c007000050100900c83004007
  | 7, 1, 11 => 0x402408050014800070002301404024030740d7000040241403001028007000040251f050010640070000501009478ac004007000040248700c5100400700005010090205100400700005010094085c004007000050240305001298007000050100900c950350b7000050240305001474007000050100900cd70340070000502403004ab084007000050100900c1447000700004024990040d064007000051940900c14004007
  | 7, 1, 12 => 0x50100900d25004007000050100900c01490007000360c00902014004007000050105900c81004007000050540900c1400400700005010031001c00400700005010090040d02800700023014040240310c0170000548c0900c1400400700000024030300b004006000050100900c0126834700005010030509505d0b70000501003050d705c007000050112200c0148400700004264140041706400700005010034080105c007
  | 7, 1, 13 => 0x50100900cca0740070000402403050010641370002301404024080040d700005010140040a05c0070000900c1403001084007000050100900c14074807000050248a0500108489700005010090201429c007000040248700c14254007000050100900d26004007000050249700c140040070000400c51070010640070000501003070ac004007000230140400c14074177000050241402c1200400700005010de00c01268007
  | 7, 1, 14 => 0x5024030500b0740070000502403050014a80070008c0100902051004007000040240318c51004007000230140402014004177000050100914412004347000054a40900c014a0007000041ec0900c1400400700004024031440c004007000050100344c0105c007000052a04900c1400400700127010090201400400700005024030040d0840070002301009020140042c70008c0104800c140380070008c0240805001084007
  | 7, 1, 15 => 0x4024140042c0c800700023014040244705001700004024030309300400700005010962105100400700005010090040d0c800700005010030700103c007000040c00918814004007000050100900d2c0040070000402414048010640070000501009020ca004007000054ac0305001084007000050100900c142e00070000500c1400417084007000050100902014004807000053400900c39074007000052588405001084007
  | 7, 2, 0 => 0x502403050014c0007000040249c05001064007000053400902039004007000050100900c5107434700005024080500b00400700000014040241203c006000054bc03050014b8007000050100900c68074007000050100900c14038137000050100900d1311000700005010094b41400400700005010031440105c007000050100900c5109000700005010093c801268007000530100900c1435c0070002301404024031440f7
  | 7, 2, 1 => 0x2301009264140041970000501009020680040070000502403050014d4007000a20c00900c14074007000044d00900c1400400700004024030501d064007000530100905001028007000500100900c51004007000044cc09020140040070000402408050010380070000402403050014c8987000050100900c2f0042e700005024510040a08400700005010140043205c007000050100900ca7034007000054c40900c14004007
  | 7, 2, 2 => 0x50100900c144e4007000050100900c514e00070000402403144010c4007000050104900c2f004007000a20c009020140040070000402408050010640070005302403050010840070000402537050010640070000502457050014d800700005010091b051004007000050240344c39004007000050100900c01034807000050100902051004347000230140402403050d77000054000900c01268007000230140400c01034177
  | 7, 2, 3 => 0x50100926414074007000050240302c01034007000530100900c5100400700005010033280105c007000cc0100902014004007000040253c00c51004007000040253b21c1409c007000050d809020510040070000502403050951cd0b70000501096210ca004007000054e8030500105c00700005010030500105c8070002301404024140040a70000402403004ab0640070000501009138010280070000900c140300b004007
  | 7, 2, 4 => 0x230140900c14004217000050114300c9300400700005340030e40105c0070000502403138010840070000500c1402c0105c007000050241400473028007000050100900d42004007000c70100900c40004007001410100900c0150000700005010090480126800700005010094fc14004007000150240302014004007000050105900c1435c0070000502403050014f8007000050544800c14004007000050100900c140053d7
  | 7, 2, 5 => 0xbd010090502c028007000050100900d45004007000050100905001360007000a9010090500102898700005010092ec0102800700005010de00c14004007000040248a05001064897000050246205001084007000050100905038028007000050105905001028007000050100902014038007000040c00902014074007000050100900c2f004007000050100900c0151000700005010031441c03c00700004024031440c004347
  | 7, 2, 6 => 0x5164030500108400700005010094ec27034007000050100907012004007000000100900c0c03c006000050245102c0102800700023014040241400432700005010031440105c347000050100918851004007000050100900c1d268007000050100918051004007000050100902014284007000a20c00900c0103400700005010031a00105c00700004024030040d064007000055180900c5100400700005010090209d018007
  | 7, 2, 7 => 0x40254a02014004007000050100900c015240070000501009104140fc007000a20c0030500105c007000a902403050010849870000400c1400417064007000c70100900c400fc00700005024032ec0108400700005010090501203c0070000502403144011cc007000050100900c01520007000530100900c14004807000050100900d470040070008c0544800c14004007000042588405001064007000050240305038084007
  | 7, 2, 8 => 0x53040905001028c0700005010c405029028007000050100900d5000400700005010090202d004007000050100900d4f004007000090500102821064007000050100902001268007000050100900c510e0007000050105900c51004007000050113b0502705c007000050100905001538007000040240305001534007000040240801c14004007000050100900d4c00400700004024080500152c007000bd024030502c084007
  | 7, 2, 9 => 0x14c40240305085000c08000050100900c01554007000050100926401034007000050100921801028007000050100900c0e03400700005010093c814004007000050100914412074007000055500900c1400400700005010031440154c007000bd0100900c510b00070008c0100902014038007000040240354814004007000050100900d51018007000050101407001028007000053400900c0b004007000050100900c07018007
  | 7, 2, 10 => 0x40c009020010340070000500c1407001084007000050100911c4300400700005010990500105c00700005310030502908400700005010030500e05c007000055640900c14004007000050100900ca1034007000050100905001560007000050100947c14004007000230140402403328017000053400900c0155c007000051a40900c14074007000050540900c1400413700004025560500106400700004024510040a064007
  | 7, 2, 11 => 0x50241800c14004007000530245a00c1400400700004024030300126800700005010c400c510a400700005010090201403c00700023014d0024030e40170000501003050a105c007000230140900c1402c017000040240805001570007000054000900c140040070000900c51004210640070015b0100900c4000400700005010032740605c007000050240321801084007000040255a02014004007000050100900c8135c007
  | 7, 2, 12 => 0x5010030049a05c0070002301404024031a0017000050100902051074007000050115f00c93004007000050100920401028007000050105900c14004807000050240341014004007000040c0080500105c00700005024080501d084007000050100957814004007000051a40902014004007000360240805001064007000050100900c140742e7000050100900c1457400700005010031441c004007000c70100910440004007
  | 7, 2, 13 => 0x232883002403050017000230100900c1400419700004024031380106400700004024030301c004007000050240320401084007000050540900c1407400700004024510301200400700005010090740d028007000050104900c14074007000050100914410004007000053400900c390e0007000050100900d620040070000501009020140042e7000050108e00c140748d7000050100900d61004007000055800900c14004007
  | 7, 2, 14 => 0xa20c00918814004007010c4024080500100098800004024620500106400700023014040240326c1d700023014040253b050277000050100900c51044007000050100900c51005697000050249700c1407400700004024030500c03c007000050240305168084007000050100959c12004007000050100910c01028007000040240305166594007000050100900c01590007000040240324414004007000040256300c140b0007
  | 7, 2, 15 => 0x502403144015bc0070000900c14004730640070000402403050015b80070000501049020140040070016d0100900c5100400700005024030740d084007000051a40900c010340070000402403050015b0007000050100926c01028007000050100324c015ac007000050108e020140048d7000050100900c0f0340070016a010090201400400700005010140740a05c0070000502403050fb084007000050100307012004007
  | 7, 3, 0 => 0x50100905001468007000041640305001064007001750100900c1400400700005024970201400400700005010030500f05c00700005010092b4ac074007000050100900c015d0007000050100900d73004007000050240310c01084007000050100913c1407400700005010095c85100400700004024031440c07400700004024035c414004007000050100900c015c000700005054090201400400700005010510480105c007
  | 7, 3, 1 => 0x501009050015e0007000050100900c010342e7000050240326c0108400700005024031000b0040070000500c1402c1c0040070002301404024990500170002301404024030500e7000050240305177214007000050ac0900c140040070000500c140741708400700004024032ec01064007000050100900d38268007000051a4030500105c00700023014040240826c017000050100900c015d8007000040240305038064007
  | 7, 3, 2 => 0x55f00900c142140070000502408050014a8007000050100900d7b01800700005010091440f028007000040248700c14004007000230140402403050a1700004024081440c00400700005010031441d05c0070000900c5102c01064007000050240302cac004007000050d80900c1406c00700009020140042c084007000230140402403274067000040257a0500106400700005024080040d084007000055e45a00c14004007
  | 7, 3, 3 => 0x50104900c010340070008c0540902014004007000be0100902014074007000050108e00c010348d7000050100900c8100480700005010031441c0043470000402408144010b0007000050100918814284007000050201400417084007000050100900c012ac00700005010c400c680a4007000050100900c2a004007000230103002408050017000050100900d7d00400700005010030500105c2e7000050100912851004007
  | 7, 3, 4 => 0x40240321801064007000050249700c01034007000052e85a00c1407400700005024031440f084007000050100900d820040070000502447050010840070002301404024030049a70000400c1407001064007000051680305001604007000040240305001600b1700005010081440105c007000c10240305001064c07000043100305029064007000050540900c01034007000050100900d7f004007000050100900c015f8007
  | 7, 3, 5 => 0x501009020140fc007000050100344c45004007000050100314401098007000050103a00c1407400700005010094ec8609c007000000140400c1c03c0060000501009050950290b7000040c009050010c8007000050100900d8300400700004024030201400413700005054030500105c0070000501009050d702800700005010010340a05c0070000501009408010280070000402408050950b0007000050100900c51088007
  | 7, 3, 6 => 0x52f00902014214007000052e85a02014004007000360240805001000987000050100900c01034007000050100913c010340070002301404024140740a700004024030502c6100070008c0100902014004007000230140400c9b004177000040240318c140040070000525c030500105c00700004024030500c00400700005010c200c9307400700004024080501d064007000050100900c51004ab7000050100911c51004007
  | 7, 3, 7 => 0x50100900cc6074007000050104f0500105c0070000400c510300105c007000050103a0201400400700005024030518861c007000050100900c51618007000050100900c420040070000502403050950850b7000000100902014038006000050100900d850040070000502403050d70840070000500c0103417084007000092641400421064007000050240340801084007000230140402451048017000050100900c68214007
  | 7, 3, 8 => 0x8c0104800c1400413700004024036280106400700005024140040a084007001890100900c14004007000050100900c2f074007000050100900c5135c007000040249914401064007000230140900c14074217000230146902403050017000040240320401064007000050100910414074007000050100944c01028007000c70100900c4007400700005010ad2b00105c00700005010c2020930040070002301404024030500f7
  | 7, 3, 9 => 0x230140902014004217000050100914401028007000c7010090204000400700004024030740d064007000050240344c01084007000be0100902001034007000050100900c3f0340070000501009020c60040070018d01009020140040070002301404024031441d700005010090501d360007000040240305001630007000500100900c140040070000402403050fb064007000040540902014004007000040258b05001064007
  | 7, 3, 10 => 0xbe010080500105c00700004025930201400400700005010030503f05c007000050100900d92004007000052f00900c850340070000501009188140042e7000052e85a00c01034007000050240305191004007000040259000c140040070000463c0900c14004007000050100307001268007000040240310c0106400700005010090202f004007000050240305001638007000050100955814004007000050d80900c14074007
  | 7, 3, 11 => 0x501009050a7028007000040240305198064007000050119700c1400400700005024031440108400700004024080040d06400700005024031440b03c007000050100900c144e0007000050103a00c010340070000402403050010c4007000040240326c01064007001960100902014004007000230140402408144017000050100900c01654007000050108405001650007000050100900ce40740070000400c1407417064007
  | 7, 3, 12 => 0x5010491881400400700004020140041706400700005010090e412004007000050100900d9d074007000050241400432084007000052a00915c1407400700004024036700166c007000230141502403050017000050100900c1435c807000530100900c140040070002301404024010340a7000046680900c14004007000230140412403050017000050100900c14664007000040253c00c14004007000052f0030508505c007
  | 7, 3, 13 => 0x5010090201406c007000230140900c01034217000050100900d9e004007000050100914401184007000050100905001028807000050100910401034007000053106900c140a4007000050100900c4003c0070000502403050a70840070000501009144010c800700005010030501c03c007000230140405001028177000050100900c430380070008c0104800c14074007000230140925c03050017000050105107012004007
  | 7, 3, 14 => 0xc7010031000105c0070000402403051a3004007000050240305001688c070002301404024ad2b00170000501009684140040070016d0100900c01268007000050100900c4e004007001a00100900c1400400700023014040244f050017000050100913c4e004007000230100900c51030017000050100900c140059f700004024031440f064007000050100900cac03c007000040244705001064007000050100932801028007
  | 7, 3, 15 => 0x50100900c140741370008c0d8090201400400700005010096980102800700005024030500108480700005340090e401028007000050241402c01028007000050100900c51005a5700005010030bc0105c007000050100904801018007001a40100900c1400400700023014030500105c21700005010031441c07400700005010090040d360007000055180900c1400400700005010410500105c0070008c0104802014004007
  | 7, 4, 0 => 0x400c0103417064007000050d80900c42004007000040240340801064007000050240344c0b00400700004024080501d000987000050245a00c1435c007000040240805001000137000050100900c146a8007000230140400c510041770000501014004d805c0070000502403050011cc007000050100900da900400700005011a800c510040070000569c0900c14004007000050240332801084007000050d80900c01034007
  | 7, 4, 1 => 0x5010030500154c0070000501009020140041370002301404024030503f7000050100900c016b0007000bd0100913c140b00070000501009144010283470016a0c00900c1400400700004024031440132c00700004024034084000400700005010091a001028007000050d8030500105c007000050100911c1403800700005010081441c0040070000402403050950650b7000050100900dab0040070000402403050d7064007
  | 7, 4, 2 => 0x501009050016bc897000050100900dae004007000040240805001594007000a20c0090500102800700005024031440b00400700004024140040a06400700004020140041752c007000052a00915c01034007000000540902014004006000050c04900c1400400700005010033900105c007000050100900c016b4007000040240324414074007000050100905012074007000230100900c14074197000232f80402408050017
  | 7, 4, 3 => 0x23014043080324c0170000402563020140b0007000050100900c146c800700023010090201400419700023014040e803050017000052a0570500105c007000056c40900c39004007000040240344c0106400700005024031440108434700005010092701407400700005010030301c00400700005024031a0010840070008c0104800c010340070000501003050016c000700023014bc0240305085700023014ba16803050017
  | 7, 4, 4 => 0x402403144010640070000501003050016d800700005010090500e028007000050100900c86004007000050253b05027084007000050100900d021600070000402403100016d4007011330240305001000988000050100900db40040070000402499050016cc0070000400c510301c004007000050100900c6d0040070000900c1400421064007000050100900c012ac9a7000040240303039004007000040249102014004007
  | 7, 4, 5 => 0x40248700c14074007000050100927406028007000050240302c1200400700005010094ec5109c00700004120030500128c007000050103a00c140e00070000501009020140740070002301404024410500170002331c0402403100017000530100915c14004007000050100900c010341370003614c0900c140040070008c01009020140041370000502403050016e0007000a20c00900c510040070000402408050016dc007
  | 7, 4, 6 => 0x5024030500e084007000050100900c016f0007000040241403012004007000040248a2441400489700005010030500105c137000040240303001018007000040245103010004007000051a40900c14018007000a202403050016ec007000050100900c1d2ac0070000501009050a10280070000502403050016e8c0700004024080040d0009870002301404024030bc017001b90100902014004007000040241400432064007
  | 7, 4, 7 => 0x40248702014004007000050100900dbe004007000a814c0915c14004007000050240327406084007000040240324401034007001bd0100902014004007000050100904801034007000230100900c01034197000050100900c400fc007000040201400417000987000050d8090201406c0070000402403050a7064007000040240805001418007000050249905001084007000230140402414004d8700005010091882f004007
  | 7, 4, 8 => 0x502403050015bc00700023010030500105c197000050100900c017080070016d0100900c140040070003002408050010840070000501009020012ac00700005010090049a02800700005010092645100400700005025c100c140040070000502403050a1084007000050100900dc0004007000050100900c81004007000050100900c51038007001bf0140402403050017000050540900c43004007000230143602403050017
  | 7, 4, 9 => 0x5024031440b004347000050100900c1d034007000040c009020510040070000501003050297100070000402403328010640070008c0100902014074007000050d80900c140041a7000050100900c5128400700004024030500106480700004024030500c074007000050100922814074897000050100900c0170c0070000501009270010340070000400c910500105c007000050245a00c1400480700005010140480105c007
  | 7, 4, 10 => 0x57200900c3900400700004024033b01400498700004024080500c00400700005010030501d05c007000d0024030e4010640070002323004120030500170000402408050016ec0070000900c1402c01064007000050109621014074007001c70140402403050017000050100900c4300400700023014a802457050017000050100971814004007000050109c0500105c00700005024030049a084007000050100900dc5004007
  | 7, 4, 11 => 0xc70100900c0c004007000050100902042004007000050100900c147380070000516c5a00c1400400700005024f500c14004007000050100900dcd03400700004370030500173000700005024140740a084007000050540911c14004007000051a409050010280070000572c0402403050017000040248700c01034007000050100900c012adca700005010090200103400700005010090500f028007000c70100900c01724007
  | 7, 4, 12 => 0x5024030500f084007000050100975001034007000050100900dd30040070000421c030500105c00700005010091441d028007000230140400c51070017000050100900dd203c00700005010080500105c007000a214c0900c140040070000402403144010643470000402403050017440070000501009740ac004007000052a05915c1400400700005025cf0500108400700005024510480108400700004024031a001064007
  | 7, 4, 13 => 0x40253b05027064007000050100900c5103c007000050100900c5126c017000050100900cff004007000050240305001769d97000050245200c510040070000501009050010282e700000014040701200400600005011d800c1c004007001d70100902014004007000050100900c147580070000501003004ab05c007000300240305001754007
  | 8, 0, 0 => 0x50117c0240305001002000014040240305001450008000050100900c010180d00200031c050100900c1407400800005010c402403050060020000140402403051dc004008000050100900d9c050010020000140900c146200108400800005010090209d05001002000014040256300c14004008000050100900c14005800020000100900c1424c010640080000501009050010740a002000015db0100900c140040080000501030024030501d0020000140400c140040a05c008
  | 8, 0, 1 => 0xc701404024080500100200001404024030500166c0080000501122024030040d002000000050100900c142550b7000050100900ddd050010020000140402403050af004008000000140402403050d7001c0000005010030040d05c00700000010092641400419001c00000050100900d02004007000050240305001074210020000140400c140040605c0080000501030024080500100200001404024030508100400800005010094ec140040a002000230040240305001064008
  | 8, 0, 2 => 0x502403050010850e0020002f40402403050010640080000534004024030e40100200001404024030500b004008000050253b00c1400421002000014c10100900c140040080000008c050100900c14075c0001404024030501d034008000050100900d51050010020000100900c1400417064008000050100900c510041d00200001404025de00c14004008000050100900c070500100200001404024030500152c00800005010095280305001002000014bc0100900c14074008
  | 8, 0, 3 => 0x52f0040240805001002000014040248a00c14004008000050100900c140055700200001404024031440126800800005010094ec0314401002000014040240327401034008000050100900c143bc0100200001404024037801400400800005010093b00805001002000230050100900c14038008000230140402403050012160000140477c0900c140040080000001404024140040a001c00014040240305043004008000040240305001064000d2000014a80100900c14004808
  | 8, 0, 4 => 0x50108e024030501d0020000000502403050010840070000578c0402403050010020000140402403004ab034008000050109602403050010020000140400c9d0500105c008000050100978803050010020000140402403050016e80080000008c050100902014005c00014040240805001034008000043080900c1400419002000784050100900c14004008000050100900c142541d002000000050100900d13004007000050100900c1426c010020000140900c140042161c008
  | 8, 0, 5 => 0x50100900c5107001002000014040c0030500105c0080002301404024030500102a00001404024080509500400800000014040240314401001c0031c050100900c01034008000050100900c140055c0020000100900c0805001064008000232a4050100900c14006000288040c00900c14004008000050100900c140050c002000014040253b00c142540080000501009568030500100200008c050100900c140e401800005010c4024140040a002000014040c00900c01034008
  | 8, 0, 6 => 0x140402403050a7001c00014bc0100900c010340080000534004024030501d002000014044400900c14004008000a80100900c1400419002000014093240305001084008000050100900c1400584002000014a80245a00c14004008000050100900c14005da00200031c05010030500105c008000050100900c510500f002000014c40240305001084008000050108e02408050010020000000501009050010c8007000050240305001084002260000140402403051e4004008
  | 8, 0, 7 => 0x50100900c1400540002000000230140400c1400417700005010030500103417002005010c40240305001000989000050100900d0205001002000014040240305166004008000052f00400c1400417002000014040240305001360008000050100900c14005940020000002301404024030040d7000050100900c140740079a00001404025e500c140040080002301404024030500101a000014043100900c510040080000501009740030500100200001404024030501d000c08
  | 8, 0, 8 => 0x57a40402403050010020000140400c142540105c008000050100900c147a00100200008c0579c040240305001800004024030500107419002000014042380900c01034008000a201404024140040a00200001404024140042c02800800000014040240332801001c00015290100900c01034008000050100900c950040d002000000050100900c1400480700005010090201400400302000014043100900c142540080016a014040240305001002000014d00100902014004008
  | 8, 0, 9 => 0x50100900dd2050010020007b0050100900c14004008000a20140900c1400421002000015eb0100900c140040080000502403050010b02100200001404024035ec14004008000054bc0900c1400421002000010094ec0305001064008000050108e00c1400417002000014040240344c1400400800005010097a8030500100200001404024030e4ac00400800000014d0024030e401001c0000005024030500b00400700023014040240327414006000014040240310039004008
  | 8, 0, 10 => 0x50100900c010340030200001404024ad05001028008000050100900c14075f0002000000050100900c51004347000a2014040240314401002000014d00100900c01034008000050100900c510042c002000000050100900c6800400700023014040c00900c14006000014047bc0900c14004008000057b80402403050010020000140402403050016d4008000057b4040240305001002000014ba0100900c140040080000402403050010656500200001404024031440c004008
  | 8, 0, 11 => 0x50100900c142542c0020000140400c1400417000c08000050100900c1407421002000014041a40900c14004008000050100900df205001002000014d0010030500105c008000050100900cac00406002000000a20c00900c14004007001f1014040240305001002000000040240305001064007000050100959c0314401002000230050540900c14004008000050100900c4000406002000014040240314414004008000be01404024030501d00200008cc70140402403050018
  | 8, 0, 12 => 0x43100900c14004190020000140402403050016bc0080008c0140402403050010020000140402403050400740080000402403050010640022600008c050100900c140040d80000402403020140040026200008c050100900df405001800005010092c0030500100200008c052f00402403050018000050100900c14074190020002f805010090201400400800005024ad00c1400421002000014043100900c6800400800023014047cc0900c1400600000005010094ec1409c007
  | 8, 0, 13 => 0x14040240327406001c0008c050100900c14254018000057dc0402403050010020000140900c1400485000c0800005010090201400419002000014047d80900c1400400800000014040249905001001c00000050100900c1403800700004024030500106506002000014047d40900c14004008000050100900c142b01d00200008c05010090500102800800005388040240314401002000014040240805001084008000050100900c140053600200001404024ad00c51004008
  | 8, 0, 14 => 0x53400900c140e4010020000140900c14254011cc0080018d0140402403050010020000140900c1400427084008000050100900c0103528002000014047e40900c1400400800005010150240305001002000000040c0090201400400700023014042380900c1400600008c050240305001084008000bd014040240305001002000000050100900c14284007000bd014040244f050010020000140402403051f8004008000050100900c1432801002000014040240805040004008
  | 8, 0, 15 => 0x50100964c030500100200001404024030040d084008000050100958c080500100200001404024031440109c0080000001404024030049a001c00014043080900c1400400800005011fd0240305001002000014040244800c14074008000050100900dfc050010020000140900c140e401000c08001fb01404024030500100200001404024037e814004008000c70140402403100010020002f8050100900c01034008000050100925c03050010020000140402403050014c8008
  | 8, 1, 0 => 0x5010030500105c210020000100900c140042c0640080000530404024030501d00200001404024030040d064008000050100900c14005d500200001404024031441400434800023014d00100900c1400600001404024140040a808008000058040402403050010020000140402403050680040080019601404024030500100200001404024030520000400800005011ff024030500100200001404025fe00c14004008000040248a00c91050010020002f805010030500105c008
  | 8, 1, 1 => 0x5304040240805001002000014a80100900c14004008000050100305040004170020000140900c1400421320008000050100980c0305001002000014040248a00c1407400800000014040245104801001c00014047600900c510040080000501009050012140a0020000140400c1400417064008000050100900cac0040d0020000140450c0900c140040080000001404024140740a001c00014040240310001034008000a20100900c1400419002000014040244802014004008
  | 8, 1, 2 => 0x501009050390040a002000230050104800c14004008000050100922808050010020000140900cb505001084008000050100981803050010020000140900c140048508400800205014040240305001002000014040245a00c140740080000501003050ac0041700200000005024030501d0840070000501096024030501d002000000051a40900c1400400700204014040240305001002000014d00100900c140e0008000050100900c14004cd002000000050100900c1403c007
  | 8, 1, 3 => 0x5010091680805001002000288050100900c14284008000050100934c030500100200000005024080500108400700005010960240805001002000014040244800c01034008000050100900c5100485002000000050100900c140042e700005010030500105e07002000014040240305188004008000052f0040240305085002000014ba0105a00c140040080008c0100900c08050010020002a405010090500102800800004024ad00c1400419002000000050100900c51074007
  | 8, 1, 4 => 0x501009050010180a00200008cbe01404024030500180000502403050010282100200001404024030509521400800000014042380305001235c00014c10100900c0103400800005010090201400429002000000050100902051004007000a90140900c14004210020000140900c140e401084008000050100900c140740026200001404024032bc01034008000050120802403050010020000140402408050010010b800005310690240305001002000014040240327414018008
  | 8, 1, 5 => 0x23014040240305001086000014040240314401028008000053040400c14004170020000140402403050013cc008000230100900c1400419002000014040240805001000988000050100900c140049a00200001404024030500143800800005010030500105d4b002000016090100900c1400400800000014150240305001001c00014040253b00c14004008000a901404024031440100200000005010090040d02800700000014041240305001001c00014040240314439004008
  | 8, 1, 6 => 0x501009168030040d00200000005024030040d0840070000501096024030040d002000014040240324414004008000230140402403050010660000140900c14004060840080020c01404024030500100200000005010140040a05c007000050100900c570501d002000014040260b00c140040080000008c050100900c9b005c000100900c140042706400800005011790240305001002000828050100900c14004008000000140925c0305001001c00014040248a00c01034008
  | 8, 1, 7 => 0x40240305001064002c60000000500c1400417084007000050100900c010a40d00200001404258030500105c0080000501009144140480100200008c050100900c142b0018000050100900c5100406002000014360100900c140040080000001404024ad2b001001c000140457c0900c1400400800000014040240305001001c00000050100913c14004007000000100900c5103001001c0001404024030040d0010b80002301404024030504000600001404228030500105c008
  | 8, 1, 8 => 0x5010093240305001002000014040c009050010280080000583c040240305001002000014043100900c14004008000050100900c93004060020000140900c14004214b8008000050100900c010340026200001404024140040a0020e8000000140400c5100417001c00015b90100900c14004008000050100900c140060d002000014ba0100900c1407400800005010030500105c0042e0000140402403050016040080008c01404024030500104e000014040249d05001028008
  | 8, 1, 9 => 0x100900c1407419001c0031c050100905001028008001bd014040240305001002000014ba0100902014004008000002f8040240805001001c00000050100900c140fc00700005010030500105c002620000140402403050015ac008000a20140402403050010ba000014040240305001418008000050100984403050010020000140900c9d05001084008000050100900c510501d002000014048400900c14004008000052a0040245705001002000014040240321014074008
  | 8, 1, 10 => 0x5010090205105001002000014040240315c01034008000050100900c1424c1d002000014048500900c14004008000050c00900c1400421002000000052f00900c14214007000050100900c0103540002000000052e85a00c14004007000050121302403050010020000100900c140048506400800212014040240305001002000014040240327451004008000050100900c1407400236000014091680305001214008000050100921c030500100200008c050100912003050018
  | 8, 1, 11 => 0x501217024030500100200001404024140040d028008000050100902014004002360000140402403050017240080000501030024031440100200000005010c200c93004007000052f004024140040a002000000040240805001064007000050100900c1485801002000230050100900c14074008000a201404124030500100200008c05304040240305001800005010090500102a1500200031c05024030500108400800000014040e80305001001c00014040240305109004008
  | 8, 1, 12 => 0x14040240331801001c00014bc02403050010840080021a0140402403050010020000100900c140040a064008000050100900c140300100200008c050100900c1426c018000050100900c14005bb00200008c05010092280305001800005010090201424c010020002a4040240305001064008000c7014040240314401002000864050100900c1400400800004024030503900419002000014040240305218004008000050100315c14004170020000002301404024140040a7
  | 8, 1, 13 => 0xa201404024030500100200008c050100916803050018000050100900c14005c4002000014040261b00c14004008000050112f0240305001002000000230140900c140042170000501009478030500100200008c050109602403050018000050240305001034210020002f4050100900c140740080000501009050950040a0020000000501009104140040070000031c040240310001001c0001404024030501d05c008000052e804024030040d002000230050100902014004008
  | 8, 1, 14 => 0x230140402403050010a60003a0050100900c140040080000008c050100900c51005c00000050100905001360007000050100900c510040d002000014040240321001034008000050100959c0305001002000014ba010030500105c008000050100900e1d0500100200001404238090500102800800005010092b4142b001002000014bc0100900c510040080000402403144140300100200001404024030501d0003480000001404024030bc01001c00014048700900c14004008
  | 8, 1, 15 => 0x50100900c930040d0020000148e0240305001084008000a2014a802403050010020000140400c510500105c008000050100902014004000d2000000050d80900c14004007000050100900c01034002360002f4050100902014004008000050240305001084b40020000140900c14254010840080000501009020140041700200000004024030040d0640070000575c040240305001002000014043080900c1407400800004024030500101819002000010dc0240305001064008
  | 8, 2, 0 => 0x22101404024030500100200001404024030500188000800005010090500102800302000014042400900c14004008000050108e0240314401002000014e20100900c140040080008c01404024030040d0020000140430809020140040080000534004024140040a00200001404024ad00c14004008000050121f024030500100200001404024030201407400800005010098780305001002000000050100900ce400400700000010030500105c19001c00014040240314495004008
  | 8, 2, 1 => 0x50100900c01034170020000140900c1400421000c080000514c040240305001002000014048940900c14004008000053400900c140042100200008c050100900c57050018000050100900c9e050010020000008c0104800c1400400700004024032741400419002000014a80100900c140740080000501224024030500100200023005010030500105c0080000588c040240305001002000000052a00915c1400400700023014040262200c14006000248050100900c14004008
  | 8, 2, 2 => 0x140400c5107001001c002f405010030500105c008000058a4040240305001002000014a80100902014004008000050100900c01034ae0020008a0050100900c14004008000050100900c14004a3002000010300240305001064008000050100900c14004e9002000014d00100900c51004008000050100900c01034000d2000014300245a00c1400400800005010c200c1424c010020002f4050100900c010340080000589c040240305001002000014040262600c14004008
  | 8, 2, 3 => 0x22b01404024030500100200001404024030200103400800005010c200c1400417002000000040240805001000987000050100900c140bc01002000288050100900c2f00400800023014ba0100900c1400600031c0402403050400040080000001404024030500104dc00014043105a00c14004008000050100900cc605001002000014043080900c0103400800005010030500105c000d2000015b10100900c14004008000c70100900c14004190020000140400c14004170022a8
  | 8, 2, 4 => 0x502403050010840076600001404024030522d0040080000501009020140041d0020000140400c080500105c0080022c014040240305001002000000040240324414004007000be01404024140040a0020000000501009050120040070000008c040240305001065c00014047600900c1400400800004024030500103419002000014040253b00c14074008000bc0100900c140041900200008c050100900c51050018000230140402403210140060000100900c08050010b0008
  | 8, 2, 5 => 0x40253b21c03050010020002f805024030500108400800005010094ec08050010020000100900c1425401064008000050100900c1400602002000000050100927014004007000050122f02403050010020002f4050100900c140b0008000050100900ce40500100200008c050100900c1424c018001410140402403050010020000100900c14004196cc008000a901404024030500126200001404024140040a084008000052a004024030040d0020000162e0100900c14004008
  | 8, 2, 6 => 0x50100900c143ec010020000140900c1400421064008000050100900c1400633002000014040240305232004008000050100900cb50500100200001404024e700c14004008000be014040240314401002000016310100900c14004008000050100982c08050010020000108e02403050010640080000501009050400040a002000014a8010030500105c0080000001404024030501d001c00014048c00900c140040080000501009050010281900200008c8c0140402403050018
  | 8, 2, 7 => 0xcc0140900c1400421002000000050100900c012ac007000230140402403050018d6000016340100900c14004008000050100900c010740d002000014043100900c14074008000050d80402408050010020000140900c1410001084008000000100921c0305001001c00010092640305001064008000232f4050100900c14006000000050100902014004007000bd01404024031380100200001404024030501d0008980002301404024030500105e000014040240314401084008
  | 8, 2, 8 => 0x23014043080900c14006000014040253b00c01034008000058dc0402403050010020000140400c140041d05c008000050100900c14004e10020000100900c1400419000c08000050100900c1400636002000015c80100900c14004008000050100900c51100010020000140400c510501c004008000d00100900c1400419002000014091680305001000c08000a90140402403050010020000140402403050390040080000502403050ac00421002000014040240314401064008
  | 8, 2, 9 => 0x5010dc024030500100200000004024030500c00400700005010da024030500100200000005010092281400489700023014040240302014006000014040240310093004008000050113b00c140041700200001404024030500136c008000a814c04024030500100200001404024038e414004008000e3014040240314401002000014040263800c1400400800005010c40240805001002000014040244805001028008000050100900c512b0010020000140402403050015a4008
  | 8, 2, 10 => 0x501009120031440100200008c052a00402403050018000050100900c510040f0020000140402403050018f000800000014042588405001001c00014048ec0900c14004008000050100900c14004730020000140402403050018e8008001070100900c1400419002000000050100900c01034007000050244800c14004210020000145b0100900c140040080000530404024140040a0020000008c0100902014004007000050100900c932b001002000014043740900c14004008
  | 8, 2, 11 => 0x579c0402403050010020000140400c1400417834008000050100900c5102c01002000014c10100900c510040080000501009050010280042e000014040245a0500102800800000014090500102821001c0001404258090500102800800005010c4024030040d00200001404024030040d000898000a201404024030501d002000014c10240305001084008000050112202403050010020000163d0100900c14004008000000140400c1400417001c00014040248a05001028008
  | 8, 2, 12 => 0x50245a00c1400421002000014040248a00c5100400800005010099000305001002000014960240305001084008000a20140402408050010020000140402408050010b0008000052a00416403050010020002f80402403050010640080000501009050010a40a00200001404310030500105c008000050100900e3f050010020000140402403274140040080000001404024510040a001c000163e0100900c1400400800005010030500105c00226000014092280305001084008
  | 8, 2, 13 => 0x14360240805001001c00908050100900c14004008000050100916803144010020000140900c1400429084008000000140900c5100421001c00014042580900c51004008000040240305001065cc002000016410100900c1400400800005010092b4030501d002000014040c00900c140040080000530404024030500130200001404024140040a000988000050100900c14004ab00200008c050100900c140041d8000040240305001084190020000140900c14004210010b8
  | 8, 2, 14 => 0x5011f3024030500100200001404024033b01400400800005010092b408050010020000100900c142b00106400800005024030500108400262000014040240305243004008000050100905001028d80020000140402403144010a4008000051900402403050010020000140900c14005da0840080000402403050400041900200008c05010094ec030500180008c014040240310c01002000000530100900c14004007000c701404024030500100200001404024030040d001ca8
  | 8, 2, 15 => 0x501003050010b01700200031c050100900c140fc008000040240367014004190020000140402499050010640080000402403050016001900200008c050100900c140740080000008c050100900c14005c00000050100900c4e004007000050100900c140040d002000014040240305001918008000052f0040240305001002000288050100900c01034008000050100900c140061500200001404024030042c034008000050100900c1491401002000014049100900c14004008
  | 8, 3, 0 => 0x50100900c1429c01002000014ba0100905001028008000050100900c14076490020000140402403050012d0008000050100900c14254010020000000502403050011cc007000040244800c1400419002000230050100911c1400400800005010960240332801002000014044540900c1400400800005920040240305001002000014040264700c14004008000050240315c14004210020000148e0249700c1400400800000014040246205001001c0028805010030500105c008
  | 8, 3, 1 => 0x24c014040240305001002000000bd0100900c140b0007000050100900c140764b002000000a90100900c140049870000001404024032ec01001c0001404024ad00c010340080000402403050010659b002000014042380900c14004008000052a0040240320401002000000050100900c140e000700000014041640305001001c00014040264a00c14004008000050100900c571440100200008c05010c40240305001800023014040240805001002000015290100900c14004008
  | 8, 3, 2 => 0x50100900dd21440100200001009228030500106400800005010030500105e200020000140430c0900c140040080015b014040240305001002000014040249900c1400400800005010090500102a4e00200001404024140040a0008d800005010094ec0321801002000014042b4030500105c008000000140900c5102c01001c0000004024140040a064007000052e80900c14004210020000140400c14004179340080000501009144140040a002000304040240305001064008
  | 8, 3, 3 => 0x14c10240305001301c0000005010c400c140a4007000040245a00c14004190020000103002403020140040080008c01404024140040a002000014049400900c1400400800000024030500108419001c00010960240305001064008000050100900c1400520002000014d00100900c14004008000050100900e4f050010020000140900c510500108400800005024032101400421002000014040241424c01028008000c7014040244105001002000014ba0100900c51004008
  | 8, 3, 4 => 0x230140402403050010b200023005024030500108400800005010090500102a51002000000050100902014074007000230140400c14004170020000100900c140042906400800005024030509300421002000000040240314401064007000050100900c0109c0d002000000050100900c86004007000050100900c14005a50020000140402403210510040080000402403050010640042e00008c050100900c010340080000502403050010840023600000005010030501c004007
  | 8, 3, 5 => 0xa2014040246205001002000014040265200c14004008000050100905001028000d20000140402403050390740080000541c0402403050010020000100900c1400419000988000050100900c1413801002000014040240805001214008000bd01404024140040a002000015270100900c14004008000050100900c5124c010020000140400c140042705c00800005010090500102817002005010c40240305001000c0900023288050100900c140060002a4050100927014004008
  | 8, 3, 6 => 0x50240305001084000d2000504050100900c0103400800004024030516600419002000014040240314412004008000bd0140900c140042100200001404308090500102800800005024030500105c21002000000050100900c81004007000050100900c140740a002000014049580900c1400400800005012550240305001002000014049500900c140040080008c0140402403144010020000100900c1410001000988002530140402403050010020002a4050100900c14074008
  | 8, 3, 7 => 0x50100900c14005f0002000014040265900c14004008000052a00402403050d7002000000050100900c1d034007000050100900c1400528002000960050100900c14004008000bd01404024031440100200001404024032ec14004008000040240315c140041900200008c05010092b403050018000050100900c5100417002000000050100900c143ec007000050125702403050010020002a40501009020140040080000501009020140e401002000014d00103a00c14004008
  | 8, 3, 8 => 0x50100900c1400421002000014043080900c51004008000000140400c1407417001c0096c050100900c1400400800005010094ec030500600200001404024030501d8f0008000050100939c030040d002000968050100900c14004008000050100900c012140d0020000140900c510500b00400800000014040240310c01001c00014043100900c14214008000050100900c140763a0020002f8050100900c1400400800005011330240305001002000014c20240305001084008
  | 8, 3, 9 => 0x50100900c390040d002000014040240305040004008000050100900c0814401002000014040240305001688008000a20143002403050010020000140402403050010640080000001009020140042c001c002e80402403050010640080000001404024080040d001c000140400c140048505c00800005010090201400406002000014a8010090500102800800005970040240305001002000000050100900c9b0040070000502403020140042100200001404024030040d484008
  | 8, 3, 10 => 0x501003050390041700200038c050100900c140040080025f01404024030500100200001404024030040d02800800004024031441400419002000014a80240305001084008000059780402403050010020000100900c84050010640080002301404024030500109e000014040240327414074008000cc01404024030500100200001404024030508600400800000014040201400417001c0001404024030525d004008000a901404024030040d002000014048ec0902014004008
  | 8, 3, 11 => 0x1404024031440f001c00014a80100900c5100400800000014040244705001001c000100900c14004190008d8000050108e16803050010020002a405010030500105c008000050100900c145dc0100200001404024030040d398008
  | 9, 0, 0 => 0x40240305001064007014040240314414004008014040240321014004008014ba0100900c14004008014040240315c140040080140402403050010009880140402403050010a4008000050100900c510040070140402403050010010b8014040245a00c14004008000050240305001084007014042580900c14004008014040248a00c14004008000050100905001028007014c10100900c14004008014040244800c14004008
  | 9, 0, 1 => 0x288050100900c140040080140402403050010b0008014043100900c14004008014040240305001000898000050100900c14004007014040253b00c14004008014040240305001074008014a80100900c14004008014040240302014004008014043080900c140040080140402403050010003482f4050100900c1400400801404024030500105c008230050100900c140040080140402403050930040080140402403050010008d8
  | 9, 0, 2 => 0x14bc0100900c1400400831c050100900c14004008014040c00900c1400400801404024032741400400800005010030500105c007000050100900c010340070140402403050010180080140402403050010280082a4050100900c14004008014040240305039004008000050100902014004007014040240305001214008000050100900c1407400701404024030500109c00808c050100900c1400400801404024ad00c14004008
  | 9, 0, 3 => 0x140402403050ac0040080140402403050400040080140402403050010640080140402403050010840082f8050100900c14004008014040240305001000c08014d00100900c14004008014042380900c14004008014040240305095004008000230140402403050017014040240305001034008
  | 10, 0, 0 => 0x50100900c14004007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe3f3e000000033efbf3fd00000060618186044000070602003efffffc0000000ffffffffc00007e0007ffe0001ffffe0007ffe000000ff03fc3fc0fc3c7efc1ba3f80e1e3f86187038871dc60780ccdb336ccaac186fcc34637dffffffffffffe0000000000000
  | 0, 1 => 0x3336ccdb32a800038301001f60666c000665060c37e61a3186870f1c3c70f33f1c71f03873807ffff800000001c71c1f880000fc000fffc000038e38000e31c1ffffe01f807807e07870207c880ff00000fff0ffc00fe03ff8f0000000000001e07e1e3f00000
  | 0, 2 => 0xfc03ffffc003c00ffc07f001c23878fe1c786678e38f81dc63fff00000000000fffff0003ff8071e1c7871e1981c71c1f8f18fffffff0003ffc0000000000000000001fe07f87801c000e1c0377f3324cc93355ffff1f3fbff8200000000000000070003800000
  | 0, 3 => 0x333600000003061bf30d18c01ffffffe07fff80000000000003f3324cc933553e79033cb9c8201fe00001ffe01c0001c07181e00000ccd80003061bf00c18dc1f8001fff80000000000000000000003fffffff000000003fffffe00000000001ff8000007ff00
  | 0, 4 => 0xcc03302b0018300c181b3f807ffff8007f8ffff8fe39f840ccdb300ccaac186fcc34636d8199b666d99558301d9808c6fb0000000000003ffffffffffffe0666d99b665560037661a303ec0fffc000ffff00000fffc000f81fe07ffe001fff801fc0000e1
  | 0, 5 => 0xe3c38f0e0000038e383f1e31c1ffffffff8000000000000000000c0c3030c0880038e0dc4007d8199b00000001830df986800000000000000003ff1bc000ffe0007fed99b7ffd070070703c63fc0cc00000cca0c1800cc00630d0199b7fedff5e0071c1b8f00ff
  | 0, 6 => 0x1fc380f1fc333c71c43f11ce3ff8001fff80007fffff8fdfff800ff00000fff0cf800ce03ef0f71e1c7871e1980000000000000fccc9cc27316b3918308c1b3b3ffffffffffff87e078703ffffc00003ffffffff1c71f03bfffffe00000000001ffffe00000000
  | 0, 7 => 0x3336c0c30223061bf30d001f60666c000604060c37e61a0006bf0003fff000000000fffc000fff9849993994b837219b90c61a0000000000003ff003c00ffe000780000078607fe000701ffc7b80003c3800000e38e00038c7001818666d8111830de1808c6fb
  | 0, 8 => 0x3fc03c0fc3c7efc0380000001f8078781f878fc07c880f000000f0c00e0000e038c0f01818666d81100001c180800fbe3c380003c30038e383f1e303dc0001e1c0000071c700e1c638000003c00f00cf03f0f1fb806ef1e1c000000001c71c1f880000
  | 0, 9 => 0xcc03302bc0fc3c7e181b3c78718186044071c707e2003effffffc38fffc0e38e0fc78c7f8199b199266ab830df986f3904fc03f00fffc03c003fc01fc07800001fe07f87f81c078e1f83740ff000000000ffc00fe03ff8001fe000000001ff801fc000000
  | 0, 10 => 0xff000003c0fc0000fc181f8001fffff87871c700e1c63f40fffffff000000000fffffff001fff8001ffffe38e3fff8e71ffc00000000003fffffc7e00001f8001fff80007f1ff0001fe383ffffffffffff0e38e0fc78c7ffffff80000001ffffe1f880000
  | 0, 11 => 0xfc000fffc000038e38070e31c1c078fe1c0799871c7781dc6383ffffc00000000000000000000000007801e01800700038700ddfffc00003ffc3ffffff80ffe3c0000000000007fe000001ffc0000000000ff00ffc00f003ff8e0199b606181100001c180800fb
  | 0, 12 => 0xfc0000003ffffffffc0000003e0666d99b66551f3c819e5ce413f0003fff0000fffff00038c707ffe000000001ffffffc000000fffff000000033efbf3fd0000000001fe00000781f878fdf8303ffffc03f00f0ffc7ffe3c7f91000007f81fe1fe07e00387e0dd
  | 0, 13 => 0x3ffffffffffc00003fff001fe07f800007ff87f0007f01fe07bffffffff00000e38e0fc78c70000007f81fe1f807c183e7c0dd03336ccdb32ab061bf30d001f607ffffe00078781f80703f8308000033360000ffc6f0003fff001e186061e1901c01c1c0f18ff
  | 0, 14 => 0x1f0f1c3c70e64c1078f03043f607f800007ff8001ff80fe00387f3327fff335f3e79033cb9cf2f1e1c7871e199e38e3e070e700fc000fffc0003061bc00018dc03878fe03f81e00fc080e1c1f77fffff336ccaa0e38e0fc4007dfffff8001ffe01c71c1f8f181e
  | 0, 15 => 0xfffff0000000000000000ffffe07f800007ff87fe007f01c607800003fc0ff0f0fc0f0e040f91000007ffe001fffffffffffffffffff00000003ffe3bff100001f8001fe000007ffff8001fff038f0e03c70f330e38e0fc473807e00000000001fffffe3f7ff00
  | 1, 0 => 0x333600000003c6ffff7f0000006061e187846001c706e3c03fc000033360000c186f00006370000000001fe01e0001e007e01c03fc0ff03fffc38e003f0e31be0007e0000007ffe0000ffffc0780003c38f00c0e38e01c38c7efe0007ffffe1e0000000000000
  | 1, 1 => 0xe3c38f0e3022038e383f1e31f7ffffffffffffffe007f01ffc780ff00000fff000000000000007ffff8001ffe1fffffffffff1efc000fffc0003ffffccf2fffc9fffffffffffff81f878fdf837400003fc0ff0f000000000000000664e66c66ab830de6790c6e4
  | 1, 2 => 0xfc000fffc0003ff000000ffe0007f81fe07fffffff87ffdfff7fffffffffffffc186fcc34637d81e187861e1981c71c1f8f18ff03c000003c30038000380e303dffffe00078607ffffffffc607bffffc0000000f03f0f1f800007ffff8001ffe1ff801fc07ff1e
  | 1, 3 => 0x1c3c70f1c0003c71c7c0e1ce0007e6d99b7e7567c37e71bf7bff8fcfbf3efceecfbefcff7ef7f800007f81fe1fe07e1e3f00000000000000000038e383f1e31fe00000000000078e38f81c39c0000003ffffffff03f0f1fbfffffffff800000000000000000000
  | 1, 4 => 0x3ff6ccdbffeb061bf30d18df60000199b000060c37800031b83ffffffffffff0e00e0e078c7ffe664fffffffe1c8000407ffff00000fffc003c00000000001c3ffffffff80007fffffffffff800ccdb3360000c186fcc3463707e0007ffe00000001c000000e0
  | 1, 5 => 0x1f3f7cfdf3eefc71fff0f1cff60060c183061160c30e018318038f0e3ff8ffcffe3fefffffc7f800007801e01800700038700ddfffffffffffffc71c7c0e1ce01ffffffffffff8000000000007fffffffffffffffffffffc00007e0007ffffe1ffffffe3f7fffd
  | 1, 6 => 0xe3f3e00000003feffffff0000007ffe0007fffffe007f01ffc7b8ffffc38ffff0e38effff8c7f81e1c0001e198000001f88001ffffff00fc03c03f03c3810000007fed99b7ffd60c37ff1a31bfc00003fffffff0000000000000700007ff1fe1ffc7fde3f7f8fd
  | 1, 7 => 0xfc000fffc003fffffc000fffc3ffffffe07f87ffffffffff8377fffff336ccaaffffffffc637dff99b7fff9955fffff986ffffbe3f3efcfbf3b838e383f1e31fffff81ffffff87ffffff01ffff80fffc000fff0ffc00fe07ff8f7e664999266aa1c70007871804
  | 1, 8 => 0xffffff0e3c333ffffffffe31ffc7ff1e1c7ffe071c707e3c63fc70f1c0070030f1c71f038738001ffb666dfff5ff8dffc6fffff03fc0ccdbffc3ff1bff80ffffdc7ff1e1c7ffe7ffc77fe3ffffffffffffffffffffff0003fff07e0007ffe00000000000000000
  | 1, 9 => 0x3fff0003ffc000003fff0003df981066498221f3c801e1ce413f332400900500e40002000c807ffff8001ffffffffffff8001f00000fffffffc00000000e31fe07801e007866071c007e1c637c0fffffc0fffff03f0fffff06f800000001fe1e00001e3f0001d
  | 1, 10 => 0xccdb302b061bf00c18df3f8001fff80007fff80001fff038f0e3cf9f3dd0e38e0fc79cff8ffe3878fffe7e38e3e070e700fffffffffffffff000000ffe00380001e38781f8e38f81c39c00000033360000ffc000003ff807fe1c7fffe199ffffe1f8fffff
  | 1, 11 => 0xe3c00f0e3c33038e383f0e31fe07f800007ff87fe38ff1dffc780ffd8000fff0ffc6ffe37ff8f01fe07fffffffff801fc07ffff1c0c103040c44c1040c0204201ffffe00000007ffff8000000038f0e3c38f0cc0e3800fc38c6ffffff800000001f81e1c080000
  | 1, 12 => 0x1c3c7ff1ffcffc7fc7c7efcfba000001e00781f8038781c3800070f1ffc7ff3ff1c71f038738071e1c7ff1ff9e1c71c1f8f18fffffffffffffffffffffffe31fffffffffffffffffff87e3ffffc000000000000003ff01fc00708000000000001e37ffe3f00000
  | 1, 13 => 0xffffffffffffc38e383f10000007fec0007ffd000007f1a0007fffffffffffff0e38e0fc4007dfffffffffffffe07e1e3f00000fccc90000cd40f9e40cf2e7209ffffe1e38799f8e38f81c39c000332400033550000033c800027ffffe0618111ffffffff800fb
  | 1, 14 => 0xffc3800000003ffffffff00001f8001fff8007801ff80fc003840fffc000fffff03f0fffc000f8199b67ed9f57e30fff878e6fb1c3c7001c00c00700400000e0000001fe07f87f8ff8f8fdf9f77f0024cc900053e79033cb9c820e06081820623e38e3e070e700
  | 1, 15 => 0x3c000003c30038e003f0e303df800199b00007ffff8001fff8070f1ffff0f3ff1c71f03873f081fe00001ffffff801fc07ff1f03336ffdbfebf061bf30d18df7c7871e1c7866001c706e3c03fffccd80000000ffffffdfc00007ffff807e00001f81e1c081f20
  | 2, 0 => 0xfc000ffffffffffffc000ffffe00001fff8000000000001fff83ffffffc0ff0f00000000000007e0007ffe00019f7de0007dee0e3c380003020038e383f100035fffffe1c7866071c707e3c63ff8f0e3c38f00c0e38e0fc78c7efe0007ffe0001fffffe077ffe0
  | 2, 1 => 0xffc3fffffc33c38e383f1e31fe07ffe0000000000007ffe000038f0e3ffff0cf0e38e0fc78c7f80000000000007cf206797390403336ccdb32a80000000000001f8001fff80007ffff800031b83ffffffffffff0e38e00038c7071ffff871e1f81c71c1f8f18ff
  | 2, 2 => 0xe3c38f0e3c33038038381e31ffffffe00000787fffffffe07c0bf0003fc00000fffff0003f060001e380001e6600001e0700000ffc38ffffc33038e383f1e31ffc7fffe1c7fff871c707e3c63fffff000000000ffffffff8000071ffc0001ffe1fff1dff8fff1e
  | 2, 3 => 0xffe3ff3fc0fc3c7eff1fe07801fe07fe7ff1f87ffdfe37c0fffc000ffff00000cc34000d8199b67ef9f77830df9868e7fb03fffccdb33eb061bf38d18df7ffffe01f80780700707020608b80003f3e0000fffef0003fff071e1c7871e1981c71c1f8800fb
  | 2, 4 => 0xfc000ff03fc3ffffffc7efc1ba078600007860070070703c607bff3e7c39f0dc0e78e0fc78cff8e1e3878fffffe38e3e070e71ffc009fffc0017ffffc072fffc03ff8e1e3fff9ffe38ff1dffc7800f000000f30f1c00f00073807ffff80000001830df98680000
  | 2, 5 => 0x3fff0003ffffff003fffffe3e07f800007ff8000007f000007800003fc7ff3ff03f0f1fbf3eef1e1c7871e1801c71c1f8f18fe03ff60003ffebff003f8dffe3e07ffe0007fff8000007020007ff0f1ffff0f33ffffff03bfff00e000078e0001e38e20000e700
  | 2, 6 => 0xffffffffc0fc3c7efc1ba07ffe0000078000000702000080fffc000ffff00000fe00000f01ffb00000001ffffffff8000003ff600000003ff1bff8d00000000000000000000000001ffffff0003fff0000fffff0003ff807ffff9993fffe00721fff8001f
  | 2, 7 => 0xfffffc3fc0fc3c7efc1fa07ffe0007fff9f3c87fffce47fffffffffffff0000000000070fffff80000001fc7fdfff8000003336ffdbfebfc6ffff7ffcdfff8001fff8007fffff80fdfff87f3324cc900003e79033cb9c800199b666d9955e38fff878e7fb
  | 2, 8 => 0xe3030f0e3c23038e38371e31fff8001fff80007ffc70001fff838f0e3c38f0cc0e38e0fc78c0f001e380001e67e38e3e070e70003fc0f003fff3ffe03ff0fffbfffffffffffff871c007e1c637fffffc3c70f33ffffffffc73800e1e380000001e38e3e0700000
  | 2, 9 => 0xffffffffffffc38e383f1e303dffffe01c006007e0787020608800003fffffff0fc0f0e07ffff818186061e1100001c180f00fffc03f0000000000ffc07f00001ffffe00000007fe007f000000000f183060f32f1c61f03073800e003878e0007e38e3e070e700
  | 2, 10 => 0x1ffff0f1fffffc71c7fff1ce3e00001fffff87f81f878fdffff7f3f3c3cf0f73ffc71f2387f807e0007ffe0001ffffe03ffffe1fc03ffffc003c00e38071001c20666c0000000781f878fc000038fcfb336ccaacfbefcff4637d81e006001e1901c0001c0718df
  | 2, 11 => 0x3ff0c0c3ffe3ff03bf81ffffe00001fe07ffff81f878fdf837ff332400900503e79033cb9c8200000007e01e00000000001f22ffffff0e00003ffffffffe31c00666dfe07f87f8dfffefff8377f0003fff0000ffc6f0003fff07ffff800001e01f81e1c081f02
  | 2, 12 => 0xffffffffffffff8ffbfffff1fe0666dfffffffe0c37e61bffffc00003336ccaa000000000637d8e1e380001e61e38e3e070e70003336ccdb32abc6ffff7f18df600001e187806001c700e1c03f78f0e303000000e38e0fc40070000007fec0001ffffe0007ffe0
  | 2, 13 => 0x3fff0003fffc000003f10003e00001fffffff800000001f8377ffffc0000000ffffffffc7380000007fedff5e000000007e6ff1c0070f1c000c001c400e00001ffffe00000007ffffffffffc03ffffffffffffc1800cc00630d01fffe66dffff830df9868c6fb
  | 2, 14 => 0xff336ffff32ab061bf30d18df63878e7e79fbbf8e38f81dffc13ffffc0000000ffffff1f8000000183078c1e47e30e3e070e600e3c30f0e3c32038e38381e31fe00001fe07f87f81f878fdc0377f00000000000f03f0f1f800007e1e79f9e1e6fe3fe3e3f0e700
  | 2, 15 => 0xe3c38f0c3c23038e383f1e01fe3e7ef9fbe7ddf8e38f81c39c038f0e3c00f0cc0e38e0fc78c6f8199b666d9955ff8df986ffffb03336fcdbf2bb06fbf37df8dfe00001fe07ffff81f878fdfff7ffff03ffffff0ffc00fe03ff8f7ffff806c01401f81e1c080622
  | 3, 0 => 0x3336000332a80000330d000360666d99b665560c37860231bef8f0e3030f0c80e38e0fc78c7f80000199266aa000000007390400000f003c03038e00070e31bbc78700000000071c707e3c6000000fc000000f0000001fc0000ffffffffffffe000000007ffff
  | 3, 1 => 0xfffff00000003ff1bff8d00001f8001fff800060c00000031803ffffffc0fffffffffffffffef81ffffffffffe000001c0fffff00000ffdbfebfc0fc3c7efcdffc7871fffffff871c707e3c63ffffffc0090050ffffffffc0c8001fffe66dffff830dffff8c6ff
  | 3, 2 => 0x3fc70003ffcfff003f8effe3dffffe00066507fffffffe3186bf0f1ffff0f33f1c71f03873807e01f807e00000001e00080020fffffff03fc3fc0fc3c7efc1bbc7871e1c7866071c700e1c63f7f0003fff00000e00000038c007ffff80000001e37fffbf80000
  | 3, 3 => 0xffffffffffffc0000038100004078618186044070070702003efff3e7cf9f3dd0e38e0fc78c7ff1e1c7ffffffe1c71c1f8fffff00000f0e3c33000000000e31ffffffe00000007fff87ffc000000ccdb336ffffc186fcc34637f8199b7fffffff830df9868c6fb
  | 3, 4 => 0xfc000f0e00003ffffc000fffc1fffffe1ff87e071c707e3c63ffffffffffffffc0060c030606cfffff80000001ffffffff81f22fffff0000000000e0007000001ffffffffffffe0c37800031b8000003fc0ff0ff03f0f1fbfffffffff800001e1ffffffff80002
  | 3, 5 => 0x3f03c38103e4406001e007846001c006e1c037c7fffc3c70ff3f1c71fe3c73810e1e3860c1845e38e3e070c600ffc39f3e7c33438e783f3e31fff999260418221f3c819e5c60138f0e3c38ffff0e38e0fc78c7f81fe00001ffe1ff8001c07ff1e
  | 3, 6 => 0x3336cc03302b061bf30d181b3f8071fff8006001ff80e200384000003c70f3300000000073807fffffffffffe1c71c038718fd00000ff03fc3c00000000fc1bbf800066499829f3c818e5ce413f0003ffff00cfffff01c3fffefe01ffffe0000007fe03f800e0
  | 3, 7 => 0x3ffffffffffe3dc7871e1c7866071c707e3c6383ffffc000fff0ffffffffc000000000078e1e67e38e3e070e70003ffffffffffc00003fffffffe000000000000000007ffe0007ffccd80000000fffffcc34000001fff8001fffe007fffff800ff
  | 3, 8 => 0x3fffffffffffc000001fe4ffaff81f878fdfe777ff0ffc3ff0cc0e38f0fc78c7ffe0049992000a0072003900000fc3ff0ffc3ccfc71ffc0f1ce40007801e00799f8e38781c39c03f0003fff0000f1bff0003f3707fffffffffffe0071c1b8f00ff
  | 3, 9 => 0x3fc3fc0fc3c7e0003a0666dfffe657e0c37e61a31bec0cfdb336cfbaf1c6ffc3473fd800000001ffe0000000007ff1e0000000000003fffffc7effffa3878e1e387998000000000000070f1fffffffff1c71f03bffffffe1c7ffe0001ffffe1f8fffe0
  | 3, 10 => 0xffc3800000003ffffc3f100000067ef99b67dde0c37fe1e31bec00000000ffff000000000000f8000007801e07e07e1e3f0e000ffffffffffffc38e383f1e31c1ffffffffffffe7df7e7fbf7bfc00003fffff0f000000003fffe818187fe1ff1fe07fdfbffe0ff
  | 3, 11 => 0xe3ff8ffe3ffffffffbffffffffc7871e1c7fe67f1c77fe3fe3ff8fce3c38fceccfb8ecfc7ef7ff0000000000001c71c00000000ff300ffff3283fffff300ffff5ffffffffffff800007ffe0007c0fffc000ffff00000000000007fffffffffffffff1dff8fffff
  | 3, 12 => 0x3ffffffff00001f999266499aa800000000000000ccdb336ffaaf186ffc37f37ff1e1c7801e0181c71c1f8f00ddffff8fffffff3fffffff1fffffc7871ffc7fe7f81f878fdf8377ffffff3efceefffffffffef7ff1e1c7e7de1999f7de1f8fdeff
  | 3, 13 => 0xe3c38f0e3c333ffe383f1ffffffffedffffffd7ffffff1bffffffffffffffffffffffcc37fffdffffffffe0001ffffffff80000ffc38f0e3c333ffffc3f1e31ffc0001ffc00007f1ff0001fe383f0003fffff00ffffff003fffe7fffffffffffe00700038700dd
  | 3, 14 => 0xfffc0fffc0003ffffff80fffc1c7ffdf9f7fff7fff7fffbffffc0ff03fc0ff0fffff0fffbf06e8000000000001e07e1e3f7e0dd0000000000003ffffc000fffc1c666df9f665567df7e61bf7beffffffc38f0ccffffffffc000070604181060881c70007871804
  | 3, 15 => 0xff03fc3ffffc3c7efffbbfffffffffffff8dfffefff9bfffffffffffffffffff00000000700007e7c00019f7de0007dee0ffffff0e3fff3ffffffffffffff8001fff8000781f80001f83000ff03fc0ffffffc00fe03ff8f71e1c7871e1981c71c000718e0
  | 4, 0 => 0x36ccd80028001bc00d001c3ffffffffffffffe007f0000003ffffffffffffffffffffff06effffffffffffffffffffffff1ee3f3efffbffbffeffffffffdffc787001c00600700707020608bff0e3ffff0ccfffff0003fff071f9f7e7df9dd830df9868c6fb
  | 4, 1 => 0xffc38ffffff3ffffffffffffffffffe01f807800000000000003f0003fff0000003ff000000707ffffffffe199fffffffffffffe3c38f0e3c333f8ffbfffe31ffffffffffe6557fffffffffffeffccdb336ccaafffffcc34637dfe00078700001ffffe000718e0
  | 4, 2 => 0xfffffffffffffff1bff8dfffffc6061e1c6044071c70603c63eff000003f00000fc0f00000f907e0007ffe0001ffffe0000000003fc000000003fffc3ffe00001fffff99b66557fffffffe000038f0e3ff8f0ccfe3fe0fc7fc7f81ffb666d9955ff8dffc68c6fb
  | 4, 3 => 0xe3ff8f0e3fff3ff003f80ffe3c00001ffb7f87f8dfff8fdf9bf7fffffffffffff03f00003f06071ffc00000001fff1dff88000000000ffd80003c6ffc000fcdc1fffff99b7ffd7ffffffffffffffffffff6ffafffffffffff37ff1e007871e1801c71c1c0718fe
  | 4, 4 => 0xff336fffc0003fffff30dfffc1c787000000007f1ff7ffe00003f00033360000fffff00006370000007f800001fffe00007ffc0ff336fffffebfffffff7fffffe0000000000007fe007f01ffc7bffffffffffffffffffffc637df001c787000180071c038800e1
  | 4, 5 => 0x3ff6ccdbffebff003f80ffe3dfe66dfffe6557ffff8001fff838f0e3c38f0cc0038001c3806efffffff800001fffffffffe0c0fffffffffffc3ffffffffffffdf807ffff800780000000000003fff03ffffff0fffff0003fff07ffff8001fe01fffffffffe01c
  | 4, 6 => 0xff030ffff0223ffffc301ffff7ffffffffffff800070602003ec000000000000c186fcc34637dfe0007fff9815fffff8067fff9fffffffffffff061bf30d00001ffffffffffff870000701c607bfff03fffffffffffffffbfffff1fe07871ffe1fff1dfc07fffe
  | 4, 7 => 0xe3c38fce3f33b38fbb3fdfb1ffff801ffff8607ffff8701ffffbffffffffffffffffff1fbfffefe664800000007cf206790000003fc00003ffc3fffc3ffeffe3df800066480001f3c80001ce4038fcfbc38f0cccfbefcff78c7f81fe07f81ffffe07e1e3f7e0dd
  | 4, 8 => 0x3300ff03febfc6fc3f7efcdbfc7871e1c7866000070602003effffff336ccaac186fcc34637dffffffffffffffffe1fff7ffdfe3c38f0e3c33038e383f100001ffffffffffffffffffffffff83ffcfbffffceefffffcff7ffff8199b7fedff5fe07e1e3f7e0dd
  | 4, 9 => 0xfffffffffffffc0003c00fc0380666c01b005000c0786020188800003fc0000f003f001f80060ffffffff1ff9fffffffffff8ff000003300cc14c0e40c72e4009c7871fe07f87ff1ff7ffff83740330000033503e40032039c827fffffffe0001ffffe0007ffe0
  | 4, 10 => 0x3fc0ff03ffc3fffc3f80fffbdc0001e1c00007ffc70001fff800ff03300fffaffc60fe33ffef81ffb7fedffffffffffffffffffffffcc03302bffffffff181b3f8001fffff87f81f878fdf83740ff0000000f00fc000e000f8171ffc7871e199fff1dff8f18ff
  | 4, 11 => 0xfffffccd80003ffffffff18dc1f8001fffff87fffff8001fff838f0e3c38f0cc0e0000e038c0f7ffffffffffffffffffc07fffefffffff03fc3fffffffff00001ffffffffff87fffffffffffff40ccdbff6ccaaf1bffcc37f37dffffff801e019fffffffff00dd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7f3ea892a03b7efbf7fd4012a46061818604421457262a52befffffeaa4aa0fffffffffd004aff5527ffeabe1ffffe1007ffea4955bff03fc3fd0fcbdfffc1bb1f80eb4e7861af4aaaf55d69f89ccdb336ccaac38efcc74e77dfffffffffffff52cb34254b500
  | 0, 1 => 0x27336ccdb32ab0e3bf31d39df64e66d99b665561c77e63a73bec70f1c3c70f33a1451a02852807ffffd549541fffffffffa0095feaa4fffd57c3ffffc200fffd56d54801f807805e06840007c8a4ff0155bfff0ffd04fe83ffbf24aadd501541fe87e5effa0095
  | 0, 2 => 0x6c03faa90003c00bec05f001023878eb4e2d61d0a28d015569abfaa93fff55f0fffff0803fff571e1c7871e198bd75cbfaf5affffffffffffffea596684a96a0092ab7fe07f87fa1f97bfff837763324cc933553c710338b188224aadd501541fe87e5effa0095
  | 0, 3 => 0x27336ccdb32ab0e3bf31d39df7ffffffffffffd4b2cd0952d40363324cc933553c710338b188249fe02ab7ffe1ffa09fd07ff7e27336ccdb32ab0e3bf31d39df7ffffffffffffd4b2cd0952d4000000155b55f0000000002ffb57f5527ffeabe1ffeba1007ff6a
  | 0, 4 => 0x1112cc03302b0038b11d381b2d807f55200078017d80be002049ccdb336ccaac38efcc74e77d9399b666d9955871df98e9cefb00000000000015a6997b5695fe4e66d99b665561c77e63a73bec0556c000aa0f00000f7fc000ac9fe000015401ffa09fd020014
  | 0, 5 => 0xe3c38f0e3c3317aeb97f5eb5ffffffffffffffd4b2cd0952d4018d0e3830e08c56bae5fd5a57f9399b44491015871df98e80091b6aa4ddfd57c3ff7bc200fffd56ffedbbffffd7fef7ff7bffffc0cc01112cca0c3804cc00e73d37bbfffedff5fef7ffffffeeff
  | 0, 6 => 0x1d69c0f1e94f2851455f514a2bfffffffffffffffffffffffffe4ff0155bfff0ffd04fe83ffbf71e1c7871e198104100204100091992cc27316b2138b11d3a3b36d548abfaaf805e0684017fda80000155b55f0000000002ffb57f55255480001ffffe10020080
  | 0, 7 => 0x27336c8d3222b0e3bf31d295f64e66d91a644561c77e63a52beffaa93fff55f0a965956d65a8aa5984b325994b874299a11ce7a93fc0556fffc3ff413fa0ffefd27d00aadfaf87fe822f41ffdfb8a083c3850c05ebae0803ad751391a666d8951871de98a9cefb
  | 0, 8 => 0x4955bff03fc3fd0fcbdfffc1ba92ab754dd57ffa1f97bfe87ede4fa0155bf5f0ffd045e83ffbf1391a666d8951871de98a9cefbe3c38f0e3c3317aeb97f5eb5ffc7871e1c78662f5d72febd6bfd2556fe80fa0ff43f2f7ffa06ef1e1c50414018bd75cbfaa0095
  | 0, 9 => 0x4955bee03b83fd0fcbdff781bbc7871c1870462f5d72fead2bfffffffffffffffffffffffffff9399b4cdb32b5871df98ec3191255645593fc03d0427da0fc0b892ab7fe07f87fa1f97bfff83764ff0155bfff0ffd04fe83ffbf49fe000015401ffa09fd020014
  | 0, 10 => 0x48000ff015403d0fc8000fc191fffffffffffffffffffffffffc0556d55bffff00000f7feffbf80aad8001541e00001eff80015fffffaa92a83fffffffff4012bfd549fffaaf87ffff8401fffabffffffffffffffffffffffffffffffd549541fffffffffa0095
  | 0, 11 => 0xffffffffffffffffffffffffffc52c7e1c2d61af5d75415d6babffffffffffffa9659a12a5a8024aadfd01f41fe87e5efff40ddfffe4ffffffc3ffffffa0ffffd25500aadaaf87fe820401ffdaa4ff0155bfff0ffd04fe83ffbf1399b64699115871df98e94afb
  | 0, 12 => 0xfeaa4aa900003ffffc200401004e66d99b66554a8a4c950a1013faa93fff55f0fffff0803fff57fff255495401ffffffd020094fffffaa92a83fffffffff4012a92ab7fe07f87fa1f97bfff8376daa9003f00f00bc0d08000f9124aadff81fe1fe87e5efffe0dd
  | 0, 13 => 0x155b0002a83c00003dff0002b27f80aadfff87fe827f41ffdfbfffffffffffffffffffffffffa4aadff81fe1fe87e5efffe0dd27336ccdb32ab0e3bf31d39df690001fe02a807a1f90001f8322daa9377f55f0ffdef0803fff551e186871e190bd35cbdaf5aff
  | 0, 14 => 0x3b0f1c3c70e658b2f9b172d7f727f80aadfff854a51502b2d60763324cc933553c710338b188271e1c7871e1981041002041000feaa4fffd57c3afbfc200bffd4aad39e03f81e2abd1abebd1777fffffbb6eeafffffffffde77fffffffffffffffffffffffffff
  | 0, 15 => 0xfffffaa92a83ea596684a294d527f80aadfff87fe827f41ffdf92556ffc0ff0fa2a54a92a55110000000000000ad34cbdab4afffffffaa92a83fffffffff4012bfd549fffaaf87ffff8401fffab8f0e2963a53c5ebae5fd552caffffffffffffffffffffffffff
  | 1, 0 => 0x6f77faa92a83fdeffffff4012ac6871e1878462b5d72febd2bfc9889333644a0c38ef0800e77500aa02a81fe01e8201ed07e05cdbfdbff6ffffffffdbffffffff25536aadaaffffe8204bfffdaf8f0e3c38f0cc5ebae5fd7ad7ffffffffffffff52cb34254b500
  | 1, 1 => 0xe3c38f0e3c3317aeb97f5eb5fffffffffffffffffaeffd5ffdfa4ff0155bfff0a9400a0025a807ffffffffffffffffffffffffffeaa4fffd57c3ffffc6a0fffddfffffffffffffebfdfbfffd7752556ffc0ff0fa0250a12a500013336e66ccd4b871de7711ceee
  | 1, 2 => 0xfeaa4fffd57c3ffd74200ffed5b7fb7fedffffffffb7ffffffffffffffffffffebeffed7efffdf1e1c7871e198bd75cbfaf5aff83c005063c3017a4117a0eb4fdffffff5e7d67fffffffffd6bffffffeaa4aa0ffd7fbf7fd004afffffffffffffffebbff57ff7e
  | 1, 3 => 0x1c3c70f1c3cce8514680a14a014fe6db9f7e756fcf7ef7bf7bff9fcfbf3efceedfbefdff7ef7fa4aadff81fe1fe87e5effea09500000000000015a6997b5695fe000000000000000000000000012556ffdbfffff43f2f7fffffffffffd549541f52cb342500000
  | 1, 4 => 0xb7ff6ddffffebaf3bfb1dbfff76d549bbfaaf875e7784017ffabfffffffffffffffffffffffffc84402ab6abe0108000005ff6a00000000000000000000000001fffffffffffffffffffffffffc9ccdb336ccaac38efcc74e77dff5527ffeabe1d7dfe1005ffea
  | 1, 5 => 0x3f3f7cfdf3eef8f3ffb1f3dff60860c183061140820c01021003af5efff8ffcffebfefffffd7fa0a0c7801e018a8744afaf40ddffffffffffffea596684a96a01ffffffffffffd4b2cd0952d403fffffffffffffffffffff5acaffffffffffffffffffffffffff
  | 1, 6 => 0xeff7faa92a83ffeffffff4012b27fb6aadffffffe827fd5ffdfb8f5efc38facf5ebaeffffad7f80a0c0001401800000afa80015b6aa400fc03c02f03420002a004eeed99b775561c77ff7a73bfc0000155b55f00000000025a8075ebdfff1ff9ffd7fdfffffaff
  | 1, 7 => 0xfeaa4fffd57c3ffffc200fffd5fffffff27f87ffffffffff8377fffffbb6eeafffffffffde77fffddb7fffbbf5fffff98effffbe7f3efcfbf3bb7efbf7fdfbdfffffc9ffffff87ffffff41ffffa4ff0155bfff0ffd04fe83ffbf6c664999266aa78e2067163104
  | 1, 8 => 0xffffffaf3eb3fffffffffeb5ffe7ff1ebdfffe7ffd77febffffc50a10007003001401000002805bffb6efffff5ffbdffdefffffb7fe4ddffffc3ff7bffa0ffffde7ff1ebdfffe7ffd77febffffffffffffffffffffffa92bfff57f5527ffeabe152cb20004b500
  | 1, 9 => 0x155b0002a83c00003dff0002bb191066498aa1e38809c18c41242200009005008400000008807ffffd549541fffffffffa009500000556d57c000000000bfed587831e0c78662f5d32febd6bfd2556ffc0ff0ff43f2f7fff06e80aad8001541e00001eff80015
  | 1, 10 => 0x27336ccdb32ab0e3bf31d39df7fd549fffaaf87ffff8401fffab8f0e3c79f1dc5ebae5fd7bdffcffe3afbfffe7528a34054b500fffffffffffffffd76a4affed43878e1e38799d0a28d01429402daa9377f55f0ffd4d0803ffb57ff5e7fffebf9ffffebfafffff
  | 1, 11 => 0xe3c38f0e3c3317aeb97f5eb5ff27f80aadfff87fe827f41ffdfadffdb77ffffaffdeffef7ffffc9fe02ab7ffe1ffa09fd07ff7e180c103040c448104080204201fffff5525507fffffd494802038f0e3c38f0cc5ebae5fd7ad7fdb552004800001781a10000000
  | 1, 12 => 0x5d7dfff1ffcffd5fcfdfffcbba102861e00781d002850142800175f7ffc7ff3fa1651a12a528075ebdfff1ff9ffd7fdfffffafffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000a200540040b7bbfd549541fef7fffffa0095
  | 1, 13 => 0xfffffffffffffffffffffd6b2a02aa40005505000007b7a00057fffffffffffffffffffffffffffffffffffffffaff7effeb595d8cc93324cd54f1c40ce2c6209fffff5f3d79fd4b2cd0942940001124000220500000338800027fffff569d51fffffffffb4aff
  | 1, 14 => 0xfffffaa92a83fffffffff4012ad807f55200078017d80be002052556ea80aa0ff43f2f7fd004a979bbe7ed9f57c71ffd8f9eefb14284001c00c00500400000a0092ab7fe07f87fa1f97bfff837520024880000514310138900020c060818206224082040102100
  | 1, 15 => 0xc3c18f063c3317ae997f5eb5fffd549fffaaf87ffff8401fffa870f1c3c70f33a1451a028528049fe02ab7ffe1ffa09fd07ff7e6f77fffdbfebf8ebffb5fbddf7c7871e1c78662f5d72febd6bffffffeaa4aa0fffffffffd004adb552007e01e01781a10001f22
  | 2, 0 => 0xfeaa4fffd57c3ffffc200fffd400000aadaaf80000000017fdabffffffe4ff0fa9659a12a50007f5527ffeabe1ffffe1007ffeae3c38e0c382317aeb97f5695ffffffff5e7d67fffffffffd6bff8f0e3c38f0cc5ebae5fd7ad7fff5527ffeabe1ffffe1007ffea
  | 2, 1 => 0xefc3ffaf3c33d7affd7ffeb5fe02ab60005507800007bfe000578f0e3c38f0cc5ebae5fd7ad7f8000000000000282002502000427336ccdb32aa0412600810801fd549fffaaf87ffff8401fffabfffffffffffffffffa92bfff571e1c7871e198bd75cbfaf5aff
  | 2, 2 => 0xe3c38f0e3c3317aeb97f5eb5fffffff55fd57fffffffffe87edffaa93fe45500fffff0803f064000a1800014060000140500000ffebcffffd7f3ffffd7f5fffffc7af7e1c7d67af5d77fffd6bffffffeaa4aa0fffffffffd004af9ffc7af7fff9fff5dffafffff
  | 2, 3 => 0x4955bff63ff3fd0fcbdffff5ff97ab7fec7fe7ff5fb7ffffebfc0556c000aa0f00000e57c00089399b66ef9b75871df98e9effb27336ccdb32ab0e3bf31d39df76d54801f807805e06840007c8bdaa93f7f55f0fffef0803fff571e1c7871e198bd75cbfaf5aff
  | 2, 4 => 0xfffffff93fc3ffffffffffc1bb47861a1c78642f4d72f6bd6bffcf2e3c39f0dc5efae5fd7adff8e1e3878e1e67428a34050a500feaadfffd57d7ffffc242fffd53ff8ebeffff9ffeaaff55ffdf840f001430f30a1400a00052807ffffd549541fd7dffdaf80091
  | 2, 5 => 0x93fdb556fffffff413fffffefe02a800005500000007b40000512556ffc3ff3ff43f2f7fff2eef1e1c7871e198bd75cbfaf5aff93fd2556fffebff413fbdffefe00000000000000000000000003faf9ffff5ff3fffffa82bfff50e142078e0a61428a20000a500
  | 2, 6 => 0x4955bff6fffffd0fcbdfffebba000000000000000000000000000556c000aa0f00000f7a8000a7ffffd549541fffffffffa0095b7ff68892a82bff7bffbd4012a000000000000000000000529abfaa93fff55f0fffff0803fff524aad9101541e00421eff80015
  | 2, 7 => 0x4955bff03fc3fd0fcbdfffc1ba02ab600055078a0807bfe80057ffffffffffffa9659a12a5a807ffffd549541fffffffffa00956f77fffdbfebfdefffffffddfffd57ffffaafffffff84bffffaf63324cc933553c710338b18821399b666d9955871df98e9cefb
  | 2, 8 => 0xe3c38f0e3c3317aeb97f5eb5fffd549fffaaf87ffff8401fffab8f0e3c38f0cc5ebae5fd7ad7f800a1800014060000140500000d3fd8f56ffff3ffe9bff5fffffffffffffffffffffffffffffffffffebe7af3fffffffffd52ca8e1e385081407428a340500000
  | 2, 9 => 0xffffffffffffffffffffffffff6d54801e006005e068400068880000155b55f0028040802ffb511a186861e110ad35cbdaf4aff6c03faa90003c00bec05f00103fffff5525507fffaeffd48005050f183470f32a1441a02052800600385080006000a200500000
  | 2, 10 => 0x1d7df0f1ebcfe85147dff14a2a92ab7fedfffffa1f97bffffffe72f1c3cf0f73a9451a0285a807f5527ffeabe1ffffe10afffeb6c03faa90003c00bec05f00102deeff5525507fa9fdfbfe802579fcfbb36ecaedfbefdff5e77fc1e086831e190bd34cbdaf5aff
  | 2, 11 => 0xb3ff0d5efffe3ff6bbfb5ffffe92ab7fe07f87fa1f97bfff83764220000900501c5001281088200000003601e00000000001f22ffffffaf3eb3fffffffffeb5fedeeffff27f87fbdfffffff8377faa93fff55f0fffff0803fff55b552007e01e01781a10001f22
  | 2, 12 => 0xfffffffffffffffffffffffffe4e66dbbfeefd61c77e63b7ffec0000111244a0000000000e7350e1e3878e1e67428a34050a5006f77feedbbabfdeffffff79dfec6871e1878462b5d72febd2bff8f0e3830e08c5ebae5fd5a57fff5527ffeabe1ffffe1007ffea
  | 2, 13 => 0x155b0002a83c00003dff0002a00000aadaaf80000000017d523ffffeaa4aa0fffffffffd004a800002aa4ab40000000005ee6a0c0070a10000c0014400a00001ffffffffffffffffffffffffffffffffffffffebe5ded2affbd13bbfe66ddd5f871dfdaf9cefb
  | 2, 14 => 0xffbb6ffff77ebafbff31dbfff63878e3e78fb9d0a28d0152d403ffffeaa4aa0fffffffffd004a861a3878c1e47420a34050a400e3c30f0e3c3217aeb97b5eb5fe92ab7fe07f87fa1f97bfff8377ffffeaa4aa0ffd7fbf7fd004aae1e7978e1e6f42ca34250a500
  | 2, 15 => 0xe3c38f0c3c2317aeb97f5e95fe7e7ef9fbe7ddd0a2cd014294038f0e3c38f0cc5ebae5fd7ad7fdbddb6effbbf5ffbdf98effffb6773efcdbf2bb5efbf7fdf9dfe92ab7fedfffffa1f97bffffffffff93ffffff0fff5dfe83ffbf5b552006c01401781a10000e22
  | 3, 0 => 0x1112000220280000311d000224e66d99b665561c77e63a73bef8f0e3c38f0cc5ebae5fd7ad7f80000089222a00000000043100c3c18f063c3317ae997f5eb5ffc7871e1c78662f5d72febd6bfc0006c000000f00000017c0000fffffffffffff52cb34255ff6a
  | 3, 1 => 0xfffffaa92a83fffffffff4012bfd549fffaaf875f2e84017fdabfffffffffffffffffffffffff800002ab6abe0000000005ff6a4955bff4bfebfd0fcbdfffddffc7871ebdfafe2f5d72febfffffffffeaadaa5fffffffffd08ca93bbfe66ddd5f871dffff9ceff
  | 3, 2 => 0x93fc3556fffcfff413faaffefdfffffddb7757ffffffffef3bfffaf9ffff5ff3a9659a02a5a8012012004800000001200000000fffffff93fc3ff5fefdfffc1bbc7871e1c78662f5d72febd6bfffaa93fff55f0fff5d0803ffb57ffffd549541fffffffffa0095
  | 3, 3 => 0xffffffffffffea596684a96a014786181870442f4d72f6ad2bffef3e7cf9f3dd7efbe7fdfbdfff1e1c7af7ebf8bd75cbfafffff000005061430000000000ab4d5fffff5525507ffffffffe802549ccdb336ccaac38efcc74e77d9399b6effbbf5871df98edfffb
  | 3, 4 => 0xfeaa4fffd57c3ffffc200fffd5efd79e1ff87e2ffd7afebd7fffffffffffffffe96fbe57efaecfffffd549541fffffffffa0ab7fffffaa92a83ff5fefdff4012bfffffffffffff5f7fd4957ffa92556ffc0ff0ff43f2f7fff57ffffffd549541fffffffffa0095
  | 3, 5 => 0xa0102000144486831e0878462b5d32febd2bfc70f1c3c70f33a1451a02852800e1e3870c1c47428a340508400ebc39f2e3c3357aef97f7eb5ffb199264419229e38819c5840138f0e3c38f0cc5ebae5fd7ad7fc9fe02ab7ffe1ffa09fd07ff7e
  | 3, 6 => 0x27336cc93302b0e3bf31d381b2d807955200060017d80aa0020400000143053000000000052807fffffffffffffffffffffffff000005501540000000000bc091b199266499aa9e38819c58c413ffaf3ffff5fcfffff5fd7ffffb601fd548001e005f602f80081
  | 3, 7 => 0x15a6997b5695ffc7871e1c78662f5d72febd6bfffffffffffffffffffffff5aca8000002860a60000000000a5000155b556ffffc00003dffbfefe000000000000000002b6a00057feedaaa4880afffffcc75004880aad8001541e00145eff80095
  | 3, 8 => 0x15a6997b5695fe92ab7fe4ffaffa1f97bfffc7779f0f3c3cf0cc5ebaf5fd7ad7fa40049100000a00420021000003c3e70f9c3cce8516680a14a00307861e18799d0a28501429403faa93fff55f0fffff0803fff57fffffffffffffffffffffffff
  | 3, 9 => 0x4955baa02a83fd0fcbdff4012a4e66d99b665561c77e63a73becdcfdb377cfbae3cefec74f7fd800002ab6abe0000000005ff6a00000000000015a6997b5695fe3878e1e38799d0a28d0142940070f1d7df5ff3a1451a02affb57ff5e7fffebf9ffffebfafffff
  | 3, 10 => 0xffebcaa928033ffffd7f54012a4e6ef99b6755e1c77f63e73bec000000000000000000000000024aadd7815e1fe87e5effaa095fffffffffffffffffffffffffffffffffffffffffffffffffffc0000155b55f0000000002ffb535abdffe1ff1fed7fdffffeaff
  | 3, 11 => 0xfbffbffefffffffffbffffffffc7af1ebc7fe67f5d77febfebff8fce3d3afcecdfbaedfd7ef7ff141050400000bd75c10020080ffba4ffff77c3fffff300ffff5ffffffffffffd4b2cfbff2d4540556c000aa0f00000a12800007fffffffffffffffffffffffff
  | 3, 12 => 0x15a6997b54012bb199266499aa9430810850c4009dddb776ffaaf79effef7f77ff1e1c7841e018bd75cbfaf40ddffffcfffffff3fffffff5fffffd7af7ffc7fe7fe1fd7bfffc377ffffffbefeeffffffffffef7ff3f1e7e7de9d9bf7debfafdeff
  | 3, 13 => 0xf3eb8f5efd7f3ffeb97f5ffffffffedffffffd7ffffff7bffffffffffffffffffffffed7ffffdfffffffffffffffffffffeb595ffebcfaf3c333ffffd7f5eb5ffd5041ffc2ae07f5ff0401febabfff93ffffff0ffffffe83ffff7fffffffffffffaff7effff5dd
  | 3, 14 => 0xfffe4ffffffc3ffffffa0ffffdefffdfbfffff7fff7fffbfffff6ff6ffc0ff0fffff6fffff06e8000000000000a8344adab40dd00000000000015a698200695d5cf66df9f6e756fdf7e63bf7beffffffebcfacffffffffff084ae0604181060883860027061004
  | 3, 15 => 0xdbfdbff6ffffffffdbfffffffffffffffffffffffffffffffffffffffffffffffffffa92b5ac0735127e7ca9c1bf7de1007deeafffffffffffffffffffffffffffd549fffaaf87ebfd8001fd7236ff6ffdbfffffff54ffabffbf71e1c7871e198bd75c12075aea
  | 4, 0 => 0x2403688900028003ac01d00103fffffffffffffffaeffd5ad453ffffffffffffffffffffffaeeffffffffffffffffffffffffffeff7ffffbffbffeffffffffdff4504001c00600540604000688bffaf3ffff5fcfffff0903fff573f9f7e7df9dd975df9aeddefb
  | 4, 1 => 0xffffffffffffffffffffffffff6d54801f807804a04800005401b0092aa40000002fb000000407fffffffffffffffffffffffffebd7bfae3eb3ffaffbfffeb5fffffffffffffffffffffffffffffeedbbb6ccaafffffcc75e77dff5527d78a181ffffe10075aea
  | 4, 2 => 0xffffffffffffffffffffffffffc7061e1c68642f5d7262bd6beedaa9003f00f00bc0d08000f917f5527ffeabe1ffffe1006b580dbfdbaa02a83ffffdbfff4012bfffffddb7757ffffffffea1257af0e3ff8f5ccfebfe5fd7fd7fdbffb666ddd55ffbdffdebceff
  | 4, 3 => 0xf3ff8f5effff3ffc33fe0ffefcdeeffffb7fd7fbdfffffffbbfffffffffffffffd7fba12bfae479ffc50415419fff5dffaa00956e224ffd95683deffc200fddd5fffffffffffffffffffffffffffffffff6ffafffffffffff77ff1e107871e180bd75cbd075afe
  | 4, 4 => 0xffbb6ffff77ebfffff31dffff7d7af75505507ff5ff7ffe80257faa93bb644a0fffff0801e7756d5407fb6abe1fffec1007ffeafffffffffffffffffffffffffe0000000000002b4822f40d29fbfffffffffffffffffffffffffb001c504000180055402a80081
  | 4, 5 => 0xb7ff6ddffffebff537fa8ffefdff76dfffeefd7ffffc411fffab8f0e3c38f0cc5c3aa57d7a86efffffffc9fe1ffffffffffe0ddfffffffffffffffffffffffffed807f55200078012c809400003fff93ffffff0fffffa803fff57ffffffc9fe1ffffffffffe0dd
  | 4, 6 => 0xffab4ffff57e3ffffd315ffff7fffffffffffff5f7ff6bf7ffec000000000000428a64c54a57dffddb7fffbbf5fffff98effffbfffffffffffffafbffb5f96b23fffffffffffffffaeffd5ffdfbffffffffffffffffffffffffff9ff07af7ffe1fff5dfd07fffe
  | 4, 7 => 0xe3d3afce3f33b7afbb7fdfb5ffffd49ffffaf87ffffaf41ffffbfffffffffffffffffffffffffec6649100440a78e2067120004dbfdbff6ffffffffdbffffffffb110066488a81e38800018c4039fcfbe3cf8cedfbefdff7ad7fedfedffb7fffffafe5effff5dd
  | 4, 8 => 0x4b75bff4bfebfdefdbffffddffc7871e1c78662555726ab56beffffffbb6eeafebeffed7ce77dffffffffffffffffffffffffffe3c38f0e3c3317aeb97f5c212bffffffffffffffffffffffffffffefbffffdfefffffdff7ffffb7bbfffedff5fea7f7efffe4dd
  | 4, 9 => 0xffffffffffffff5d67deafeab84c44801b005001c068400038892006ea80000f002f2017c0040ffffffff9ff9fffffffffffaff484493300cc14d0c40ce2c4009d7af7ff07f87ff5ff7ffff83764330044933503c500328318827fffffffffffffffff5257ffea
  | 4, 10 => 0xdbfc0ff6fffc3fffdbfa0ffffde5541ebdaaf87ffd70401fffaa4ff4b75bfffaffde6fef7fffffffffffffffffffffffffffffffffffee93b83fffffffff781bbfffffffffffffebfdfbfffd7764aa0001b00f00bc0408000f9179ffc7871f599fff5dffaf5aff
  | 4, 11 => 0xfffffeedbbabfffffffff79dfffffffffffffffffffd495fffab8f0e3c38f0cc5eb0c5f83ad3f7fffffffffffffffffff57fffefffffff93fc3fffffffffd412bfffffffffffffffffffffffffdbccdbff6ddaaf7bffcc77f77dffffffd49f41ffffffffff40dd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 103 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 103 (i % 8)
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
  | 6 => 2
  | 7 => 331
  | 8 => 294
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xa36902f38868a9ab
  | 7, 0 => 0x2d2626e52cdd6e902cd3970b2bb7946e2ba14e5f2b6264c42adbf1c22aafe87f2a1f190429689b07295b615627531fb926a541f4265d765723f4142323981680224177ba20e552502086e9f01c71e4881bcad3701ae869901a8af6b419f6988819a37236195e111b1931313f1838238b183573b716db87d5158a5a4a146ac20b1354b8f51320f996124f981e12344f220f6354fd0eda3acc0eb4685e0d69f8b30cd142340c52c6710c51f0e90c49e7480c0f1ef80b9cd77b0975d7d207c4f17b074f51840703f3cf06cb4f900640f026060a6a3f0562d82e0534e27e04bc7839046c56c7043c606d03ab2eb502f837d301c0a2e70168b25100ddacaa002bd691
  | 7, 1 => 0x642b931f640b0b2163e0daa363794d0762d50a1d62ccf2c45f2c42f95e5e75555d81b6995d2a089a5d2738d75ca815a85c539b3d5be9bf4c5b72c7095b2b97465a659f5159df749a59cbb91359b50b98588dd5fc5843081a55eca3275497707f548979ee5476faa351057281508cb8124fd24aa64deb8f024ddd2f934dd0c4fe4d51dbb64c0a60d84bd466e348a6f85547989a66455e72bd452fd3f8449cab7f421dfd19420df83c413e9ec73f4cc78b3e9969a23d7fd1de3d79f0be3d6446dd3c5a87423c3132a73bdd40a639b58883391233eb36fff84636e9b4de36029bd235a6f5cd3575812334dbac8032f7a626327e91ab3224facd30f6cd0c2dc2dfc4
  | 7, 2 => 0x9757991a95ef1abf95c5ea9c94cd206b93eac5e893b4f316928f37499127c9dc8f61e81d8e9fe9448e112fb38d2739828b96d4848b7973b78b313f378b00c48f8a6c67b38a0e8f92890870db882df26787f5ddf08698f6258676cf7185ad787d852758b6846c584a83d55b4e83b3d10982649a2081ae02be816145a27f898a637ee6df907e36f1407d6d98b07d3698b97cfd474b7bfd909a7b92d5907ae5581c79fe75a079d4591d79a807f8796f777578bfda4378273e62758df98c744b2fc6736600f470c409cc709007b370833a4e70607915705096566f61bd9c6dc9ac696da735336d9071996cba44456c3955c36bdbbe3f6bc734426ba53ddb64b2fce3
  | 7, 3 => 0xcf1008b0ceb9b6ddcdd53e1bcd955fcccd88a925cd886acdcd745317cd3d5fe9cb8040fec952a32ec8844109c7aad043c4ec7ab7c490a242c3dc9d79c3376a2fc16ce0f6bfec9735bebb03bdbe7db39cbe31eb63bdb64b1ebbacd4a2bace1b3bbaaa81e8b96e7122b78e6097b777c4cfb7599c14b73af671b710088cb6b87180b5a4d64fb590f1f0b53d267fb404ef9ab14d27d4b12b8a76af12edf9abc06816a9f833afa890d603a71f529ca638dc61a5b7b460a454e127a2b7fc6fa2410fa2a20951b7a11191f4a0d1c293a090027ba00816c69ee8402f9e57715f9e2165459dbfc3e49d693aad9b33c62d9a3a2cdd9a1f044199a96ef699a7df6a97acbdb1
  | 7, 4 => 0xf9edf692f905cab7f7aaf52ff735234cf6819ca5f5fd26dcf5cfbdb3f55246cef2446344f0efa983f01e2c64eefdf988eee682d4ee587d50ee42a838edc8dd90edaa811fed71f378ecb0f16ceb5b6847eaf3ab7dea43a18ae825346ae76fbce9e7465a5ce5cf861ae5ba54d6e53031e4e491c825e35afae6e2e37376e2e25028e0943642e0277a65e01c9ac7dfdf8bdfdf9f142bdf7e4a35df752a01dedfcd84ded6b6a7debad3e1dcd3cf97dc14a0fedb57c61adb126aabd8c49050d7d4ee3dd70629ebd6724d8dd64c5e49d5f04245d4faffb6d4e71ac7d43ee6d4d3eaf761d39c51fed28a48fcd1b788efd1b7081dd15acd80d0aaf3facff89383cfa4cb5d
  | 7, 5 => 0xffe836c7ff4ba005ff27f417feff169ffe3e28e3fcef2995fc792c06fbb3eaeffb7b65c8fa72eb9af9ff19d6
  | 8, 0 => 0x3674907335758c3a353ad8eb343d60ba340a2dc331cd2cc231caa44b315793512eaf12402e1d54c32de250752dbc729b2b6edaf12b61d085298a64c92946da27281f543524ebbc0224bbdf5923c8f7f122a83ace227957f7223364cd2174613620d53b2f1f233dd11dedaf2f1d6cc1251b5837d81b3c369e1b23c1681aea0a4d1a8a871e1a017ca419d93785194af0fa179e9253166637bb165c071915d5932115c9f8f413753dcd134c04e312859ef01203cd3d1134d98b1133706110fb98ac0fccaf800e0815b50dd52f760d82bce409d68ccf07db97c805dedabf05c70dc80542e9eb053879fc0449746d03b7b6530373a7290335e21d00e490f200e34df1
  | 8, 1 => 0x67fd978d6673a3f3661c891c65b7cff065a9e554657e3cb1653f8376652ae40364fe0ced62c0d36d61ea5a3f615fcb716123ef4760e283725ffebdc45dfdfb1f5d9313835d17cb925ab1743c599a7f1258d9d417586cdc5d57897d1856f6dacc56bc14ea55eec6f453064a7252d9dbb35169f3c250a5f51e4d654bd94999d4f8485d335648262bfc47e83f48475dbbe8455186bb4518904744fac76444bce07c4464ac9d43007ac441ee016441063c8740fbaa5140c7e7073ff68f7c3f2081f13ef803273eeef4383e95daab3e8e344a3d5b38783d421e443c82caf53c1a0eb13b7a38d33ad1ad2e3ab903833a93fdb63a5d6d8d3958a0f3378e462f375cae67
  | 8, 2 => 0xa2856c09a02f27be9f665d639e7fde839e6b37349b2729919a6fb15599a889eb99563c299953801d988a940b973ed5bb96d0746a95f6170295cf9faa95beaa369575775e92e93b1e92271bc39222e7709073265d904481bd8e6174548c564a1f8a4c21108a31c0758a1e349e87d44ae686ca8c498584a56f85618e778552cf1785096e75847d64f584515c628335bccb833507758245fc6c81a96b4a7df89e587cd1c3137c5cd0ed7b9511f57a915ed17a73dcc5775fe21d7656ba3b762e800a75835276757c98e97546e97a7506df3b748f851c7432ac4a71ed8a396ffad12e6fe334a96fdeeb236db13d6a6ce1db266992b6f7696c7d4d687be4eb686b79bd
  | 8, 3 => 0xdd4e61d9d9ce1a0cd8a178c2d85ec19bd7202886d5785759d5615f69d4950c5cd3360f72d2ef3c3dd2e7ae7fd1bae1c4d12c9509d0a04b2ccf539ec1ce88a557ccaea0ebcb82b72ccaea6e3dcad798a1cacc134fcaada87dc93813c2c6961c3bc5d12534c51ebd74c3c94e1ec28895cfc2838668c2054b3fc1162fb5bffa6377bf932072bf203be4bf043721beaa9bedbcfc50b1bc493651bbec2fc5bb73ec4ebac7e909b91526ddb8d96746b8c5c946b873dd03b5f3d32ab359fd8cb31d631cb2f317fab1c03c6db1b9b89caec60e88ae13f666ad2b887facd12ef0ac905a35ab8343f3ab2c30bbaa8f5ebaa87d0737a787170ba54897d8a4219285a31aba40
  | 8, 4 => 0xff87ae4aff4ee851ff42f187ff1600c5fbb254fcfbb07c3ffa15893bf9305a69f6ba45b7f65a6128f4d53b27f4985f28f4062968f3b5d1abf110d2ecf0cb414af0ca0198f08bbb4af023cf4befced22eee43f5cfeb937f53ea6b2033ea52f08fe9b49d18e98d012ee90c618ae548998ee3e7eb29e39c45fae37423f2e1b418c1e04b7191e02ff8c6dfdc66f4df995cf2def13f23dec9a6b6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2000018000060820348100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 21 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x8
  | 7, 0 => 0x9ab64964aa256d51ab1b652
  | 7, 1 => 0x51a74b92a162a9d6eb92292b
  | 7, 2 => 0x52516256529451a09430a525
  | 7, 3 => 0x914aaa8d3ae272256d4d5ad0
  | 7, 4 => 0xb12b1c69db1b69bb1c4a3922
  | 7, 5 => 0x81396529889d562aedb23b19
  | 7, 6 => 0x7215140a57228858a26a296a
  | 7, 7 => 0x89b96db248e58a449595b4ac
  | 7, 8 => 0x4eb5542a869c52a4edb64b64
  | 7, 9 => 0xb0d8eb2948dd72a6a4b23364
  | 7, 10 => 0x475591c
  | 8, 0 => 0xaabaa2a9395b9149246a4552
  | 8, 1 => 0x493a9b8ea7544ab92dae5962
  | 8, 2 => 0xb5c8a2b2a8a55258db8ac8da
  | 8, 3 => 0x89c6dc4ab8ab4dc69ca9389a
  | 8, 4 => 0x8958daad58ea52b5628ab8d4
  | 8, 5 => 0xae595cb654d36aab52b6349a
  | 8, 6 => 0x6a2b1b6e291c4aa8a46ad8e2
  | 8, 7 => 0xa9492596d913962b6a96456c
  | 8, 8 => 0x6db51252a52b49b76bad3755
  | 8, 9 => 0x25724
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 200 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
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
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1245 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 1232 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1245 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608)))))) (range_split (range_split (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 (range_split z7_736 z7_752)))) (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 (range_split z7_816 z7_832))) (range_split (range_split z7_848 z7_864) (range_split z7_880 (range_split z7_896 z7_912))))) (range_split (range_split (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992))) (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072)))) (range_split (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152))) (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 (range_split z7_1216 z7_1232)))))))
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
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 952 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 944 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 952 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336))) (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)) (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464))))) (range_split (range_split (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split (range_split z8_528 z8_544) (range_split z8_560 z8_576))) (range_split (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)) (range_split (range_split z8_656 z8_672) (range_split z8_688 z8_704)))) (range_split (range_split (range_split z8_720 (range_split z8_736 z8_752)) (range_split (range_split z8_768 z8_784) (range_split z8_800 z8_816))) (range_split (range_split (range_split z8_832 z8_848) (range_split z8_864 z8_880)) (range_split (range_split z8_896 z8_912) (range_split z8_928 z8_944))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 59 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 59 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340256100011769811840836946032343384064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [15, 6]⟩, ⟨.and, [16, 14]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110685__k11_aux

theorem PEqualNP.Outside.V_meta_110685__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256100011769811840836946032343384064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256100011769811840836946032343384064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110685__k11_aux.upper, PEqualNP.Outside.V_meta_110685__k11_aux.lower⟩
