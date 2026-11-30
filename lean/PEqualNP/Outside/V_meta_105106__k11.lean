import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105106__k11_aux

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

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffff0000000000ff00000000000000ffffff0000000000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffa0a0f0f000000000000000000000ffffa0a0f0f000000000000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffff00f0f00000ff00000000000000ffffff00f0f00000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffa0f0f00000ff00000000000000ffffffa0f0f00000ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffecf0f00000ff00000000000000ffffffecf0f00000ff00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 56), (40, 56), (40, 104), (48, 56), (48, 112), (72, 104), (80, 112), (88, 120), (96, 104), (96, 112)]
def r1sG : List Nat := [24, 40, 40, 48, 48, 72, 80, 88, 96, 96]
def r2sG : List Nat := [56, 56, 104, 56, 112, 104, 112, 120, 104, 112]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [52949974804536]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808000000000808080800000004040000040400000404000004040002000200020002000200020002000201010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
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

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_117
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (37, 101), (48, 112), (49, 113), (52, 116), (53, 117), (68, 84), (69, 85), (69, 101), (80, 84), (80, 112), (81, 85), (81, 113), (96, 112), (97, 101), (97, 113), (100, 101), (100, 116)]
def r1sG : List Nat := [20, 21, 37, 48, 49, 52, 53, 68, 69, 69, 80, 80, 81, 81, 96, 97, 97, 100, 100]
def r2sG : List Nat := [84, 85, 101, 112, 113, 116, 117, 84, 85, 101, 84, 112, 85, 113, 112, 101, 113, 101, 116]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [89358428631124, 107001684513904]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330033000000000033003300000000cc000000cc000000cc000000cc00030003000300030003000300030003088008800880088008800880088008b30033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c07c078f780f9cd9ab7ff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ea7cafbf7a5f9dd9ab7ffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(20, 84), (24, 56), (28, 60), (28, 92), (40, 56), (40, 104), (44, 60), (44, 108), (48, 56), (48, 112), (52, 60), (52, 116), (68, 84), (72, 104), (76, 92), (76, 108), (80, 84), (80, 112), (88, 92), (88, 120), (96, 104), (96, 112), (100, 108), (100, 116)]
def r1sG : List Nat := [20, 24, 28, 28, 40, 40, 44, 44, 48, 48, 52, 52, 68, 72, 76, 76, 80, 80, 88, 88, 96, 96, 100, 100]
def r2sG : List Nat := [84, 56, 60, 92, 56, 104, 60, 108, 56, 112, 60, 116, 84, 104, 92, 108, 84, 112, 92, 120, 104, 112, 108, 116]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [57365268293688, 48500052612152, 110141019273320, 96980836825200, 44359704400952, 83683887822932]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x730f9532
  | 4, 0 => 0x5ee624970a7f8b9c
  | 5, 0 => 0xf6561b01966cf63a883076ed6946ba643ee094c6320eceb0
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000088880000000000000000000444444440000000044444444000000022002200220022002200220022002201111111110101010111111111010101088880000888800008888000088880004444000040400000444400004040000220022000000000022002200000000011111111111111110000000000000000
  | 0, 1 => 0x888888880000000088888888000000000000000444444444444444402200220022002200220022002200230101010101010101010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x6250443104
  | 5, 0, 0 => 0x4635050358b050a63585063890506318056358076
  | 6, 0, 0 => 0x635805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0000f00ff00ce0fef0dffd0f0f0f000f0d0000f0fff000
  | 0, 1 => 0xff00f000ffff31f01c0dccd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaf5a09faaff65ce5feffffffaf5f5faf5f5f58a5f6fffaa9
  | 0, 1 => 0x55009000556a31a01c5dccd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdda2075ab29681240db77178
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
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

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (24, 56), (25, 57), (28, 60), (28, 92), (29, 61), (29, 93), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (68, 84), (69, 85), (69, 101), (72, 104), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 84), (80, 112), (81, 85), (81, 113), (88, 92), (88, 120), (89, 93), (89, 121), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (100, 101), (100, 108), (100, 116)]
def r1sG : List Nat := [20, 21, 24, 25, 28, 28, 29, 29, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 52, 52, 53, 53, 68, 69, 69, 72, 73, 76, 76, 77, 77, 80, 80, 81, 81, 88, 88, 89, 89, 96, 96, 97, 97, 97, 100, 100, 100]
def r2sG : List Nat := [84, 85, 56, 57, 60, 92, 61, 93, 101, 56, 104, 57, 105, 60, 108, 61, 109, 56, 112, 57, 113, 60, 116, 61, 117, 84, 85, 101, 104, 105, 92, 108, 93, 109, 84, 112, 85, 113, 92, 120, 93, 121, 104, 112, 101, 105, 113, 101, 108, 116]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [106846797969512, 106984840909925, 49603875203128, 110335048904788, 110141037164904, 107036178470000, 54053798176824, 98084660197488, 84787710999636, 106984840385637, 106881022965872, 84856160925800, 97085075580244, 58469074359352, 84890520664165, 89358428631124, 106846797248616, 106847401949288, 44359720719672, 58469074888760, 106984236930149, 58468890339384, 84787711195220, 110334712232048, 58469074167864, 58400305080376, 49604261663800, 48500069193016, 110141037951336, 58502645376312]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 3 => 4
  | 4 => 29
  | 5 => 408
  | 6 => 1534
  | 7 => 736
  | 8 => 44
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf0b91ce7b577870ba313cf405eb0d092
  | 4, 0 => 0xed736959e67fe6badb9b1e14d58d8f5ec2eae77cbea95bddb6d1fb4ca112c76da0a322119ad65f7f96acb2e08831bf9087962f2583a878da82a4516775ce07c57068ed815bf8bef25867aef55505d2594e94cc39339e18b92100a24c1a3a0be51a0d02f6199643bb113063ef065dd872035845f4
  | 5, 0 => 0x24948cab23bddba023a23dfb21f6a59f210fd7ba20795539207703e020057cf21ebc59da1e8184ac1dfa95541ddf632a1d40b7e91cff69451cf88ac51bf87d091ba09f9f1b6b04eb1b1a11c21aeb13a71945eea919029e89186150ac173d870a16c0a1ac168bee29167ec6931618b26d157a3c6e14ce18c514b3ea1d14a6b7f9145366631422bbcb140d009d13ea10a412be529111c0179911a54e750ff5eb650f48997f0d48bc660cfcfceb0cdeb1840c7b69790bc63bec0ac5e0f109337ab00895bf87084e78d3083875ca07186cd805ad5272047a28ed043989da0422ea9d034f900a03443a4402e2ee0b02814bbd026c04bc0216216d02014650003ef3cd
  | 5, 1 => 0x51fb7cc7506127814ecba43f4e2670aa4df7316e4c9cb5834b8864aa4b0c1ea04a8fcf6249ffaf464983ff5147eaf81746d69b2f45f6044944b76b0543c593bf439beaef438df1f442829293422b525c407f4ab23f13ccae3f008e453deca2113dad8e803d814e9b3cdcdb193bcc11c23b9d99ec3997e101396059d339429e50393c84c638fbb33e37c8617c377ca2013710181c3690e95e3648018135b2813535a973c534fd501c34a35647344c026f334eba22314f2bb9312a3a2930ebfd7f308201993002d7012fdec7702fcedf7f2f5a8aca2d03cc602c482049290a584926dc488526b4f1f5267b06a9264ef7d72649649d254deec3254aba9424ecc297
  | 5, 2 => 0x7a96da387a70cc3a78c1dee078bbcdba788797d1785d881a7815e67b7815bb377758b0b77729214975cfb6d07559d019752b899a74f89ac073f63e52708d27d8707bf936701cb9a46ff0b99b6fbfcabe6f848a7d6f7599326f384ca26d204b476d16f9da6baed06768c6ca60678d6d34675c802f66c7f9da664f5c1664fe406664c1328664b0c65062de946a625e46fc6112aef3602918db5ff314075f7cf5325f62fe325f291d865e1124ef5d9051a15d85203a5c7860b75c5e59c45ab448d95a719ee258319e285812a00d5783733557394eda56a69cf7554ff899552a98c254e0ead454c335c953d0df4a5340254652a3cc1a528f4b19528ce6be5208e544
  | 5, 3 => 0xa36c4aefa31d6c05a191b34ca12b9595a0575b0da055c982a02d6ddaa0247d8b9fd9752f9fa581d49f8cc1f59edc41679ece7efb9cc44bcd9aae92179a02fa1499e9dc7f99c3ccf1992b8e4198f3ce39985b33ce97eaf8b997dff3329793d50696e476bd9656f94b9573391e91883cf29105c6bd90a2cadd9084b8889032c4678ff67f0a8fc759be8f39f9fb8e22ce5e8dd23f1f8d65d2158c836a1e8a7372c7898c33d187bc7f53878bb786872a91f986723bdb8581b1818522678f835745f382ad53808256cda7820c61d18203fc4c8162e86e80647bac7f9235897f5232b47f4364447f3d8e407ee44b867e3658417d82ba267cea2c197b88baaa7b85783e
  | 5, 4 => 0xc9fb8ff8c9f240b1c9dc0875c82350a9c78b491cc6b28e13c6523a79c61b0f95c5e5adecc5e3df28c5d9ffb9c48e7a63c4574e7dc2c79ec7c2aaa0a4c23d777dc1f8beb4c13fe34bc139db67c0b2c43fc02da1debf78877ebecf6fd3bdfec732bdc07b4cbba559eabab2f2e2ba97c0b8b9670249b88a6b25b8723b34b7d26f50b7c05944b630deddb5883966b4a7542db478abffb439dd4eb38de941b35b20a8b2b00ce9b2ac7f35b13c19bdb0c5bfb5b04c5ef3af8fd98daf65ccf0ae5205b5ae44f6e1ae0e96bfabdf55fbaae527d0aa11da9faa083bb2a9984fbfa8f83328a8b87aefa8885c60a6c77679a5ebd83ea57e7c24a44e2f67a43a92afa41ae61c
  | 5, 5 => 0xf6b83f6ef5cf3325f4e3e6c4f32fe7e2f327b152f2798f23f2509e26f16a70d0f0ef265ef09ab4abf04d46d2efada59deef7df60ed5f94c9ed19850fec7322a7ec1b2e1aeb03a1dce9bb6b9de9973e0ae924a9d1e8a132aee82a4adbe76f5998e5b7253be5077542e49ea12fe3151bd5e30a103be300476de28b06b6e0d0b339e052ea4adf25e191df09c773def722fade899cd6ddb8d0b4dbe2ab5bdbcc2a3cdb5c83c3dae22a39dac6f80fd8f8bff5d8d1aacbd8c7e1fdd89f045fd87a8206d833da6bd801a6a7d74b73fbd529d892d45ca449d3547c4cd34946ecd0d828ced07d049ecfc84782cf76ab3dcd2630e9cc376feacaa422a1ca93b66bca24110f
  | 5, 6 => 0xff8f85b5ff7e3a77fe918f91fe372d65fdd64f6cfd8c24a0fd684d52fd4d1b28fd470af5fccefe6afc434864fbfb6193fba2d640fa87c9c0fa859d9cfa442edcf916b752f8b111e3f85e2cdcf84868b2f75cd7c7f6dae464f6d75a7ff6c07198
  | 6, 0 => 0x95f226c093582cb0923241109072ddf08f0468f08a53e3308930b1b086166db0844e452081444cf0805bff007e7170e079c1f090789c6650774e9b90759adef073481c0070065be06a28776069306bb068ece6c065abecf06578a2906322552062260c706215706061d477e060cdd8e05eba7df055a54f204f44c3a04adbb65046e297404463b0e042af77d041852430404406403bb197c03ba9b2703b2b8de0386e97002a556f702950d4c028e6b1402779f8002701c78026af8bf02664833024ac583021ff35d01f3750701b6929301b2e1f1010620f600eb365200dccf2f00cc62f900b1c9cf00abbc36007ad9fc004714f300354fdc002274270014a7e1
  | 6, 1 => 0x138bdb8b138a7538137b4e361329ba0f12d5032612cb708b12bb32ea12a062ac127cb5991227eb7311cc562411b15b5a11ad3c1511700d37112032861112a03710dfa76710cb6c2b10723f41101b5e2510168a191013b1170f95df8b0f8348620f73a39b0f7223190f66ced40f3c9deb0f26638d0f19750c0f008e8b0ef4c6f50eef19570e7f4e730e640d340e1be2c40df2f08f0df105180de529dc0ddae1580d9dd2b70d89fb870d4d13700d45de2a0d34960e0d0e249e0d0b2a9e0cc3eebe0ca35e2f0c6093670c3fbd0b0c03291b0bc63bec0b89de6a0b15349f0b0f58420b04c8690afdc5e00afa19400acd5a730a996f1a0a89ffb00a69501c0a5e118c
  | 6, 2 => 0x1caf59c71c7c7e761c1167041be9c0ca1be558e81bdab6cb1b963fe41b7d8f561b4021d01b1fd9511b0b44911ae5333f1ac4f2881a554b521a3567fb1a1ef2541a1d605f1a0ec67619e2471019ad54421938f3fb192b3174192a11a218de742f18dd18a618c897a518c4ee2818a2d0a31870fe6b1860588f185448341828786c17ee0fe617e10d0e17beea9a176acaee16fce5c516f9e33516ee48f216e89b5416c7717c1698f8d7166c1481161aa18d15ec728c1599ecbc1586e4f1156cea5f155218161546ff56153c33cc1533654f150a9df014c2652014bbe249149ce02c148490da147cacf01452616214491f3c143fe34c13e134ce13a73b8e1398e78c
  | 6, 3 => 0x27d1060b26eb07f226b4a8c9267defe1263466d025967a0f2594f21a257887402573773c2568ff7025616b6a254aba9424db7190249ae8e02484b33a247572652473a6a4246eea5424305e3c240be6642405a19123e9d27e23d54b90235bd708235b0603235285c2230225132300fd15230094c022f4a5a521f5b68521433587213d37b5213275f8212f2929212adc8120d7f62c20af24842034e50e20303a091fd7840e1fbc3fa11fafab8d1fab22331fa76b981fa5d5e41f94408f1f7a17141f5022231f3b294f1ecd71f51ea3c4da1e874fc41e65967e1e4e8a271e3b088c1e32bb6e1d666c5c1d2ce74c1d2c4ac31d1167a21d06ef791ce1ef931cbbe71d
  | 6, 4 => 0x3181e069315db42d3100ea3130ed0e3930bf24ee308fc7ef30423de72f870ef72f8161592f6037812f4e6ca02f48ac632f484c702e93448b2e8538912e1c3bea2e1001832e046a3a2dbe8e8f2daec0542da3d99b2d990c412d936b732d72093d2d6ad62b2d3d5bf52d3a61f52d35a6312ceaa5182ce434a52cabbc102c8cd15a2c8c40182c7c8a0c2c78fd3a2c6ef4622c3a37442c07dfb32bf904f82b97106b2b8029dc2b7669a82b6adb682b6341f12b1eb6b62b1c93522b192e342b14fce12b1444d02b06bc332afa7f122a6d3a2729dfd10829cbd8752989442829605de029205dbd28894ab42886a93728831312284eebe9284d5a5e281c0e6727e866ec
  | 6, 5 => 0x3cf17cb73cb2c10f3c9ec9153c4122c73c1ecceb3c0ac64c3bf046223bed2abd3bb1548d3b92454d3b42634e3b3a36273b0e8df43abb32213aad16a53a319b5f39ec6cf339ab4ac439a2d2dd3970bc31390c4ffd38f7cefc38c9887d37cbea7c37948f4a376e4b923753988f3747ee9d36fe5c8336e4ed0e368a1667362b3cc63609838035ff326135c5ad5135c4c5b835c201da35b0d829358f074e3554ad22353df95734ddb6a234caee4e34aa969a3485c21534737cd03469b57834331691341efa4133dc6fcd3390960f338f0484336feba5335db88d3312b03132c1b0243293420d3266bc24324ffaa632096b7b31d9530531a02f363193ac52318e6b4a
  | 6, 6 => 0x498d38a749558e134943dd89490ffa4e48b461a94832b2e347c4206647c36541475464de470a4f9246fc238c4674f028466ff59746639e27465227e3460acf4245c4297145b5b41d457ac8be4553b8dd453a97e94539065e451d98124507ba6744ebf3e944e99fc644e8663544b6c0df4419b70d43e3b03443d88ceb43b54c4243aad68a437800bd4330346c432eb4c8432d656e42f524524231454c4224eddc41cbc08d41a1b3f0416bbe0f414d89e2414b905441302d024080ea684069cc10402a96393f02a18f3ecbc9f63eaae4a73eaac2fa3e978a1d3e61f2c53e5f01ca3e39c7203e34d91b3df06bd73dcd40933d7437953d6303a53d4b15a13d203969
  | 6, 7 => 0x5481a3445471da1b54393445542f00c6542b0b5253ded49b537964775375c267536558a15353f82653265a2752ce21f4529bb37d528f4b19528b4747527f31fd51cecf7c51b7aaa751b5b56451748686516386cf5151ff1d5142b502512d8711511967a45092578f502c18dc4fe0b4a24fc37f0e4fc0850e4fa756d14ef5177b4ebd86ff4eb402ed4e6f0f944e6977944e4ae8cb4e3f38da4df7316e4dedc5e64ddcc4f74dc406694d744abb4d4b0dc54ceed6c64cc5e5c94be5f8d74baece3f4b4d74724b29b6694b13a9814aff82294af40d254aac25114aa231804a90c6b84a72190a4a45ad2b4a36b7214a2ac74949fb0fcc49e66a6e49d6a18249a0abf0
  | 6, 8 => 0x5ff297fd5fc8f07f5fa184b15f3dd8dd5f29d21f5f01b9675ee95a8e5e7669c75e745d0f5e7356ea5e11e71a5e078b295def3d755ddd5da35dccf16d5d631c665cd04c445cbcd7c35c1f7d795c0382955bf5718f5b9273165b7df2155b719aa55b4354265b127f735ac291115abc23045a80295b5a6cec7d5a0e5af35a08ca7e5a02f09759f4f82e59c8dade59c851795912e9a15911183958ee7513585df57c58532cf75851eb09583fe40b57e91abe57bd010b57ba070b5782cfe65778fa3d57394eda56efd89156d28d2556afb06e5683e0c656759835565a741d56546e5d563e29805638bad755e3dba655ba328d552a98c254e687a454c4234454bb7f7c
  | 6, 9 => 0x6a7899306a4d5e666a284f0a6a24555c69b7e1bd6973538f695fc44b695cdde868f4085c68e9c14068af2e16689f5db16874646f687010ed685deec86856579f684a4c8a67e529a067e02535678ddd806778b0986765bf926753f92767023d9966b277c96657efef663b838f6605f63f65f79fea65aa0015654ccf69652fb22f651e88ea6515ae7a6503fc9c64e5f83664ab10f56454410763fed02663f559f063f3c86563c55bfd63c27c6e63956e3c6393952f6390a197638bf5136377741263611ef46341cace62d86fdf62c38d4e62bd73c461f11f0f61b7425b619618836145959f60e815de60bf72d960aea4c46091484760768ef06059cd90601122ea
  | 6, 10 => 0x75576ecd7547ed9d753d97097505551674f4acf074addcd1748d4be1747ab4e2746ab38374249d397412bef6735a3398731587a77307023072de172472d4638a726d47af7261177e725b462271df5e2b71b2cead71b247f571abafa671664fe671641789711314ba70e95b5b70e3433d7080618f707032f9705d0b577055c7107052cd107043ce87703eb69d6fe862886fd08d8f6f875f7d6f76f3476f6b2d546f4706276f045e5e6f02ccd36ed180dc6ea831c66e678a306e6305a76e333f776de5a5a96dafd9826da382126d71a3a46d5a8fdc6d204b476cff061e6cb314ba6ca492f26c9c9f136c8132e56c5584f56c011cff6af7d8496ab669066a877bf3
  | 6, 11 => 0x7fe3440d7fc811e37fa1945c7f5381db7f36a36c7f09ac947ea5a0927e9ab4117e89a5ae7e865a1e7e3323437df7bdbe7ddb06d07dc6c4017dab1ed97d4ded177d3f88dc7d1f513d7d1dde0a7d1bc06b7cff839b7cfed7137cdb77a07cd13d1c7cc114447ca7fa0c7c6ec3d77c4efdf77c2f53f77c2e03957c24bb187c103a177b973b527b89d4427b1f422e7a5360697a482f027a20c7f87a0bb6b579ff1d56799dcde97994afcd78e982a178e5cbc178e0973678beddf078a78b397840b044783cbdaa77e7d7a2773e2260771751d37712349776d4eb7e769b3182768d071e7639826f7621a74e75df244a75d1909d75c9261975b24ec7755c62d47559d019
  | 6, 12 => 0x89086e2788dc948c8899b4248887303f883de6098825f89d881d21c687e3844987d3fe3887d2f28287c3b21587a97dd887a7e7ef877c702c877327f3876c1b4f87222be986f5dfbf86bfdef086b0c350869f228f8689206d86872746868327ab866f2599866d940e8667469f8660ec5486489f87863c4817861f2684861e08fb85f13fbb8589d928855edb5985476f14853e9bd1853d58f785251c0a8469aba284487ff4840edef483fc029683e0a10a83d8a91b83bab3198390bd4f837102258360bf3c8337d36b830a917d82dff0a98292575082721305821695a4820274fc81f89f5381e18520817a5de08142cbd68105571d80da1933808dae42801ff7f1
  | 6, 13 => 0x9452086d94278b5a93f7084e93f2f8a593dc82fe9387b31c9349560193289c3a9316787f92a9d213922697e59221b3da9217895f91e17f4c91d5d6fa915fb3219157a3f591565f83911fdd74911ed686910631019104a50790fe6af690578bf49029a52b8ff5ef3d8fd04b148fcc747f8f95dcf58f659d4c8f0092c58ecf06468e8a32678e51fbe68e4221848e31b54e8ddebd408da967958da78dc28d83114c8d2f5b858d137ae78d01479c8cebda9f8cbc4b5a8c8015dc8c6f82c58c51c8b08c50720f8be301018b95e0ce8b3bcb208b04360a8af4f5dc8ad972a68ab6b34a8a939df18a8e28158a34ba8189eab21e898c31eb897c0942894f4dac891894c4
  | 6, 14 => 0x9f0323119eebd0299ed4e4ef9ebe8c469e8a05c09e76576f9e40e9b49e2f2ae89e25f7369d952cbd9d58e5279d4d15619d4af7c29d23f1969cd9493b9cc266dc9c7e354e9c65e0e09c1918269c0491799bc18a489bbebfce9b9880569b8c32349b5a85a89ab270019a9b3b019a5dfda099911d7c9972df38995125f29940b9bc9918b9f89915031898b4a69f9881c91d98799817986052349842f1c2980aee2e97ef520597dff332979977129782d9fd97674c859765002d9751039a9733db02970e21b396da906e96cded50969255f796689ba9966368ee965639aa962ed0a295f85d7095e1861e95a2e992959baac095979d189581223594a7ebbc945a68dc
  | 6, 15 => 0xab3e8589aa959787aa2e0b08aa0af022a9fc6950a9ecf39ca953cdaea93a0992a90d4a5fa8ff23dba8c26b30a8be7d3ea8b66796a8a57425a86e94bca8653a84a8277720a7fe6351a7fd0dcea7cd922da7aba783a7a25f4aa77f28b1a774e54ea7463b9fa711fd26a69e4650a65274c4a625f7a4a5f7253ea5ac9719a53848c5a4fa3991a47f8e1ba477b74ba43e164ba374cc6da37238aba3644ccea35ae504a318f1f4a30470f3a296d394a21b6005a1a8a934a17584dda11e6ab9a1078de3a0fd160ca0bce599a06736129fd9752f9fa8bb949f85a6b49f6bc16d9f6624c79f5f38569f5db4859f4d6ada9f38e3eb9f3866889f37e8949f249dd29f075d7e
  | 6, 16 => 0xb5cae217b5b6dd01b59c9b98b57b4553b5365860b52d5c1ab49b7f83b467a265b441e830b4342cbdb423287cb3dfcb22b3b47893b3b03ee2b399a91db35b474cb342f910b33eb7f4b3230530b2d9644ab2b6004eb28456e1b27c1256b276e1b6b24a16bdb2278d05b1ad4abeb16677a1b13cee68b1350a7eb106cc5cb0f209ceb0c00827b0bbed2db0ab80f7b011218aaff32ad9afc5144cafb92cfdafb1c0e2af9a35f1af942bd7af3439aeaea3568dae5a9c1aae461b19ae3baf97ae0f97eeadfd8ab2adf0a73badb248a3ad3cd663ad307ef3ad26faa7ad1b11f6ad03c7ddacff09e2acc2feebacb35983ac4e3d19abc91955aba8eb44ab927ca7ab92606d
  | 6, 17 => 0xbeb426d7bea73070be8ad7d9be7db311be4249f2be40b867be2c64c0be1ea36fbdc46414bd961d95bd7bbb92bd7b0c29bd435ad2bd41c947bd29b914bd107d50bd03a16cbcf14557bced429cbc8bd3f4bc612462bbcf5279bb9edd11bb9b2631bb2025f8bb092bf0bb08b6c3bb07ec36baf1e8a6bae59f7ebada1dddbac8316bba9e6f97ba86b5bbba759453ba691daeba28f201ba15e32ab9f666ddb9bf4d07b99e6529b987ed5cb96d3208b96c9c46b8d61a7fb8bd32feb87e8089b8723b34b8722919b867a937b81bc25bb7fa67ddb7ed124eb7c05944b789d5c3b786a194b781a95bb7735ca4b7725b7bb709c7c5b6c5b035b6adae73b6017ec5b5ee9d09
  | 6, 18 => 0xc7cd7e1ac7ccba77c7ca9cd8c72b296dc6fdda64c6e23927c6c43964c69fc35ec6896d40c66cc11fc65b4eadc618256cc600064cc5ecabfdc57e3c9cc568cf9fc55a40bcc5411c33c528ab12c4e8b9cec4d46bf5c47c3676c43d6e8ac40c5524c3ae3f80c3985f0ec394a82ec38a1c5bc36d0657c33c1203c3364d6fc3016e33c2c4b4d9c2bc635cc2826112c26e75aec22f8e74c202b4d7c200402dc1d4b4a3c1c9832bc1bf0704c1b9bc74c1a18b57c19671cac18f71ddc18881d9c1820b1dc1807992c14f2d9bc1305873c0fda177c0780286c0612b34c0456774c024fd49c017eeb6bfd3387abfd11adbbf8cebdcbf6f8f35bf659057bf325a68bedfac89
  | 6, 19 => 0xd16c25bfd16441d5d156f165d1494342d12bda5ed11d2236d0d828ced0bfe6c2d08a610bd0486577d0386bbcd02423ffd016161bcfbd359bcfb6a20ccfa1350fcf597160cf57856ecf0cdb22cf09d450cef9be9acef29a2dcedad250cebdbb61cebb1799ce189fc0ce1611bbcdf2b45bcdde0412cdcf1e65cda56bc7cd3e92e2cd189659ccd11c03cc3f6c85cc39bee7cc38d619cc2527f6cc18950fcbac7874cb7e8550cb3d961fcb3c8aafcb1f3fcecae493f3cadd574bcadbf3cdcac0530aca31ca9cca288263ca1c2af3ca1ac785c9ee03bfc9b88901c99f9261c9841f40c9700c70c926681bc91811f9c8ccd05ec84f6df9c811a7c4c7fcc984c7ee6835
  | 6, 20 => 0xdbcee649dba75637daf84c32da9b1b86da733307da44b962da344453da2c9523da1cc576d9ed5eb2d9c0268bd9b07852d98feaded9561893d93f7bded910c88bd8f9f139d8deedacd86868b2d7ca5fdad7b02409d79ab70cd74b73fbd6e40058d6c80b49d690079bd68e7610d65d2a19d62919bfd61221bdd56044f9d52fe673d4fbbc61d4f9ea67d4e613ddd486cea4d4525fd3d3d77aa8d3b6ba11d3a04d5dd3892ab0d37ff586d376bd61d36beef8d36b6780d3697fdfd3074870d2e0db7ad2c0acc5d2b78fefd28aed33d27e0adfd274aeddd24b3765d23969edd232f8a6d22e0490d22b4c99d2220460d20d0ab0d1f13d95d1da36ead18e7747d1789af2
  | 6, 21 => 0xe8505ed1e82d435de7b7dfb7e7902266e7901481e77fb630e75a8f0ee7568166e72a7698e6103f74e6074bb9e5c23275e58c2a5de55cde64e50df599e4dfb31ae4cb3219e4c8cdbee4a95a1de42cfd40e41502c3e3ecab05e3d550b4e3a37bd5e39c3daee36584c6e2f1ce2fe2c32cd0e2b3d96fe268852ee2514f06e2130ef5e202c54ae1ff8172e1c017f5e1b87d81e1896cdbe0c6db80e0ba8f5ee0958f89e0842507e0719099e065807ce06362dde04a872ddf96a069def4be71def0839bdebaf1e8deb41ba4de7b1dddde68cd3ede25991dddc44baaddc0d127dd4805a0dd22299edd1c79f3dca24469dc3b9646dc312513dc2d6e33dbe6fdb1dbd83011
  | 6, 22 => 0xf32fe7e2f314b5b8f2e6c746f2dd7f67f2ad4236f29c3934f23c4207f23b5db2f21b9273f1ea89fbf1b489e6f1850a3df15b11b5f1530f7ff0ecd45cf0e368e0f0cab3bef06ba186f0552bdff04f6450f048ea0ef0337d11f00c55b4efae1fcaef54110bef272c10ef240731ef039789eebd1b69eeb447b7eeb28043ee454912ee09c171edd4a31eed7da41ced4659f2ecf02fd9eca24e0cec991230ec821e57ec6ea3dcec68f63eec47cc66ec2f96c5ebced2b1ebbe667bebb92529eb77396feb6ccd76eac4129eeabaca65ea876aa4ea501898ea1d3b16ea0c90f2e9ec69ede95c04d0e94daab6e8c1ef08e8c05d7de8b182d2e88f1186e87ea550e871e1a8
  | 6, 23 => 0xffec4732ffa29d0cff9f997cff7beadcfed204e9feb20dccfeafda52fe342d51fe337356fd74e6a7fd5160f5fd35dfe4fd2c0a3bfd231a76fcf6340cfc96911ffc74a777fc0d841bfbebcad5fbe9fb57fbe8f059fbe22fadfb8ce202fb8a9434fb77962dfb29ddcbfaa712fefaa66f9efa95bb31fa8f7870fa5bcc7afa2232e0f9f2920df9d9f869f95660eaf8e34d32f8bf4e42f8bc063ef8880436f8360871f78e61aff77c1b59f775880af73e4144f6fd1986f6d882ecf6b2d0e2f65a4f1ff6585116f6068e5df5b3e1c2f5706f09f567340cf4b71c33f49bd009f3f248d8f3ea64eef3e5f168f3aa0148f3a0d5e4f38aeab3f378f694
  | 7, 0 => 0x18ab0c991884868717f7c4d017f6334517d917ed17c4e74e17c1540016d6ef7a16c5f82e159f1e9e1568abc814d0852813fcf8381344dcd812a49be6123dccb81130180710e5719d1063e4ac103812150fb1585f0f4321730f008e8b0eb76fcc0ea60ebf0d3a29250cc2a0790cadf9310c33af110afaffdf0a9a2e0e0a89ffb009a8cf5e08930b1b08822e42083e901807a5bda206beefb7069306bb062260c70617522605944d0f0567ecaf04f667ef04f54d6904bc618504b6b3e704958a0f03ba8b1f03a2581003a250de033d17e603090392029385fc026af8bf0250574a01cda44e01ae73400140455e00dccf2f00cc62f900a5407c0093cade00352aeb
  | 7, 1 => 0x3015b9d42f27c4da2efe4ddc2e7adc7c2d51bdb92cd722012ccffc602cafd34f2ca630a72ca26dcb2c6628232c52ce992c2e18562c07dfb32ba31bcc2b192e342ad2b2142acd28b42a4888e829605de0292d2cac28d0d81a28894ab4283dd1f727d1060b26f5d5a5262edfa525160730250ca84925084a6524d67a6324349659242801fc23d79c1323938af52342180122abcf352253daa8220aa0652204f549213f522f213e043820fad4b520e0c8c41fd7840e1fa76b981f9107ee1e89e6d31e355da81e2d13141e1e283e1d8f2df41d0bd9b11ba1c9971b72e91a1b4021d01b2c4c011b04a8791af302851a3d0cf519f919f21938f3fb1910777818c897a5
  | 7, 2 => 0x453bdfa0452149f044bcb20b446ca8414406d36a437574924296007342448c64422082dd418b1a75414804d0412064d34097f3e7407ad2334069cc103ec7a5aa3dc481ee3d6dee8a3d3b11083d0cca893cff10213cc3300e3c90e9173c7cb3ee3c5a03943c3c21e83c3790273c07932d3b8fb4ae3b7592d33b7419263b42634e3b3748fe3afe52303a4b0a6739ef598b39a8e24b397ce6d238f7cefc38084f4437f8dfdc367c16073630ac2e35cafff135230ddc34e0e0f334ca3c1f345f24ad34546a1f33b9e97f3312b0313308732532ddb05532bffb4032709336324367f83178ef1d312a586c3127b7293114a8f430f88ebf30cc167830917ee4304ef99b
  | 7, 3 => 0x5a45f7895a3054da59d819a25948480c5943020458f5e1b058e2893258d92a8257fd923b57d162cf56afb06e565d47f3563e298055cced1d5588ceb1556ce2415549ffc45472ff4153dd725753bdf21d539acc0d53725a68533f9a9f52b3627752aa725952a23f3251e9d4fe5176a222515a0da651458ca550c6227e508e6499507e30f250684bc05062f4165039929b4fd7e0d24fc50ef64f7f41d24ef1d2ea4ee25a684eaa13d34dd7aa994db7816a4dab24b34d622d034cb773214cb638f64c9e4d6d4bcd93aa4bab76364a819d574a77c03f4a5dddd34978d11f4962669d49592d4e47966a0c4730324846cbb1dc45972e4c458b199e45881f9e4568c265
  | 7, 4 => 0x6e8678806df095d96da002dc6cfde3586cd7a97c6cc0bcea6c77def66c7613506c6e9d9c6c5cf9416c367c336bbb15376b16476a6accefa66ab0d4ae69da875b69b1e58e699571c568cbee9b67c202b967bab61e67ba8cf766fae93366f7d17c668cf68366467a63663b838f65bbdc86659fbbe9653f5948647dbc0563777412632e03106310fc5862fbb36862ecfa2a62c6480b62c57de8628f42a76287f45a6248cd756235f7ab620cf5f0614ba05e6148c222605d774d5fc134215f81ac735f0c2edd5eb15bd05e11e71a5de85f745d5578105d17dacd5d0986cc5be6e2555bcfeda75b944e0a5b7df2155b719aa55b3775f55aa0b1305a8e725d5a72ab85
  | 7, 5 => 0x86f96cfb85f13fbb85757f11847b967e847715ea8457beb883a055fe83710225832aeabf82fe925782a7888681d1894581c1113881aa9b9180c7b7f780537c238029d2d77e3fe0a37e3c6e7a7df7bdbe7dc6f0e47db1419e7d9a8d127d517ecf7d33b5df7caa20837c5e3cbb7c103a177bfa46d37baad96b7b20ba5f7afdd60879ad07da7967f08e7929b8e978a78b39788a667c786b1840779ea367776c292076ae1e1776655ba9765548d2763d05bb761137b4751ee1977451403e742d140f73bf584e731587a77304540b72d1768972bdd7eb7225d74b7216988771d28769715ed5e2713036ec70fd86ac7099ceb26fd08d8f6fc6b7e66fbb84b66ea831c6
  | 7, 6 => 0xa0b63a23a040bc8d9ff5a5989f80fd8e9ed4e4ef9ebd35459e8a05c09e38162b9d952cbd9d511b9f9cf084bd9c51f1ce9c27200d9bbebfce9b214aeb9af6320b9af13b599acf3ecd9a9f7b7a99b135d8986f96369837d77297a5e6b5975e5fb09684802995c2d070959baac095552ea0953079c494d710fc94ac03789408c73493969c0d9306e91e9274f75a9245cfde91c27eee9189ed91917a8e49910b9fe390c906098ff8c5c68fca16e98e8bd9858e853fec8e582f7d8e18e7e28da78dc28d902b5a8d7fbf248d36f7c78bd6bc658b6b7cfd8b6345508b457ec18b1f34328a468fa18987a60b89810c4c894b72e888d5f552889328f588544abb871f3e85
  | 7, 7 => 0xb5c523d7b59ad30ab58465f7b4cbf2f7b48576d7b4846236b47d44dcb474ddb6b44a0bb0b3e63dffb37e55bcb34f2922b2895d25b16677a1b162c0c1b0cf86c6af488197ae461b19ae2f43c7ae218885ade548a6add226e4adcba1daadc93fc9adaa8fd5ad65ed55ad569b61ad211a3facb5e131ac7ce752ac754903ac714efbab927ca7ab643628aa2f3cf5aa13544ea916c3b2a8088a08a7ea8f00a7c0dacea78bd16ba747b2ffa71b8175a6fa8b67a6f7c949a662f511a659bbc2a63c8972a5b10dd8a5a4b668a4e90765a3ef6674a3e92315a3abdeb5a3933c6aa34183a0a30470f3a2eabd56a2a39e80a28e3183a22aad33a214f13ba1624a8da0bf115e
  | 7, 8 => 0xcc8fa5d9cc7709d7cc42d07ecbde24f9cbddb754cbd6202bcb0a52b4c985becbc886fbbac82ad981c812d1f5c7dabe12c7cb7863c730f0eec64355dac600064cc5cc7d0fc58935a8c57e3c9cc568cf9fc4a94bc9c4335effc3f85ff0c3e4bb99c3dc1636c3d50beec357c13dc328f539c1e573dbc19c1e81c11280d8c104253fbff01cf3bfc60c5cbdc46414bda258a2bd77f74cbd5e05c1bcf88b7ebcc574f4bc8bd3f4bc4e2508bbec91bdbbd9c03abb5860f1bb48ab1fbae570a2ba8ad2e9ba8a2bbdba478b82b9e7005eb9797145b9521accb90aa342b8c42722b8b6b5cab8614c40b85a2725b80cf6ebb7e4a98fb7bd0607b786a194b5e9e1a4b5cae217
  | 7, 9 => 0xdf905aa3df793e45defce9f2de546924de13d225ddd5fee4ddbb5f42dd22299edd147859dce80c11dcde1880dc493550dbc91fa7dbc055cddb800338db53a211db1f9cc1db14a7f9da76c2d9da15b8d9d9ec177fd99ceb44d92d45bed90f5d3bd8fad547d8bc3bfed8895e7cd813e0e6d80a8910d7daa985d7ca5fdad78a6f5cd7767ee9d714f1c6d70367f5d6db3336d6c7b8f2d690079bd68e7610d65d2a19d63f886dd6168a69d61221bdd5a261cad55e3af9d4bd76a5d3e17124d398b8aad30b3a5dd304cdb7d1e9be63d1700e36d1078b2ad0f16c30d0bfe6c2d0245b7ecf61a3ebcf57856ecf2a72ebcf2665bfce5de9dcce189fc0cdd223a0cda41de8
  | 7, 10 => 0xf57e9960f578a7cdf56a379cf55220b8f53e36f2f5269f2ff474e2d0f45d23d1f456b53af44d15d1f42a5e13f36265a2f315a581f3050e3ef2eedfbaf2cd2f47f23c4207f233fbf9f1ef91bdf1a922a5f0d71c25f0619e8ff02ad03defc0c362eeaae7c2ee4e1ae8edfd2574ed51842eed378cb6eca01d7ceb8c67f9eae78709e9b9e368e9b1ff7ee9a5ec47e9306eb1e90e7425e8bd2183e872f7aae863d3c4e81fc2a6e7c338f0e7af6194e7a7a2bbe66ae7c6e666f252e5f1db91e5b86cffe4cb3219e3630c99e347c2abe30c4f85e2ee2106e277ba37e269e89ce2211ff3e1d6bd60e0d06799e086cfcbe04abdd3e04a872de0040b0ddfff20cbdff1c2f5
  | 7, 11 => 0xff8b29a0ff6c283fff636637feeefbbafe63661cfe053963fd9acb12fd5160f5fd28d5c0fcfce5f2fc4e6743fbe9fb57fbb3426ffbaf3a8ffb39d4abfb0f8195fad5a800fab04b6ffa9a03fffa0dd59ef9c9c480f941849bf8e34d32f8e25a5ef89cd112f89b3ed9f87936dcf70d7df0f6a864c6f67356c6f63140f0f582319e
  | 8, 0 => 0xfe062aa8f36265a2f2c48082f0d71c25f0619e8feeaae7c2d61221bdce189fc0cdd223a0cccb0285c3e03a50bdf27411bcf88b7eaed23dd2ab927ca7aa938d87a916c3b2a3933c6a9b78a86890b8d5e98b6345508b1f343282fe92577f48a6dc73bf584e7225d74b68cbee9b66f7d17c62c57de85d899d495c5491135588ceb151458ca550560ced4962669d459f7b62328aca9e3012a4f72b929a8120e0c8c41a9e14f319fc30e9159f1e9e13fcf838
  | 9, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccc0cc80c0c08080cc00cc00000000033333333333333330000000000000000cccc0000cccc0000cccc0000cccc00033203320000000003300330000000000ccccccccc0c0c0c000000000000000033330000303000003333000000000000cc80cc80cc80cc80cc00cc00cc00cc033333333000000000000000000000000
  | 0, 1 => 0xcccc808000000000cccc8080000000033003300000000003300330000000000c0c00000c0c00000c0c00000c0c000033330000333300003333000000000000cc00cc00cc00cc00cc00cc00cc00cc030302020303020203030202020202020cccccc8000000000cc00cc00000000030303030303030303030303030303030
  | 0, 2 => 0xcccc000000000000cccc0000000000030302020303000003030202030300000cccccccc00000000cccc0000000000030302020303020203030202030302020cccc0000cccc000000000000000000033333333000000003333333300000000808080808080808000000000000000033203320000000003320332000000000
  | 0, 3 => 0xcc88cc8888888888cc88cc888888888b3303330303030303300330000000000808080808080808080808080808080833333333303000000000000000000000cccccc00cccc0000cc00cc00000000022222222222222222222222222222222cccc0000c0c00000cccc0000c0c000030302020303020200000000000000000
  | 0, 4 => 0xcc80cc80cc80cc8000000000000000033203320202020203300330000000000c0c0c0c0c0c0c0c000000000000000033223322332233223322332233223322ccccccccc0c0c0c0cccccccc000000033333322000000003333000000000000c0c08080c0c0808080808080808080833333300333300003300000000000000
  | 0, 5 => 0xcccc0000cccc0000cccc0000ccce32323230000000023232323000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f333222233332222222222222222222200000000cccccccc00000000cccccccf3333322333300000000000000000000cccccccccccc000000000000000000033330000333300003300000033000000
  | 0, 6 => 0x888088808880888088808880888088833203320332033203320332033203320c0c08080c0c08080ccccccccccccccce2222222000000000000000000000000cccccccccccccccccccc0000cccc00000003333000033333333333333333333cc00cc00cc000000cc00cc00cc0000030303030030303033030303003030303
  | 0, 7 => 0xcccccccccccccccf33322220000000033332222000000000000cccccccccccc0000cccccccccccf3003300300030003300330030003000c0c0c0c000000000c0c0c0c0000000033333322333333220000000000000000c0c0c080c0c0c08000000000000000003031313030313130303131303031313
  | 0, 8 => 0xc0c0c0c0c0c00000c0c0c0c0c0c00003300330033333333330033003333333380808080c0c0c0c080808080c0c0c0c33333333000000003300330000000000c0c0c0c0c0c0c0c0c000c000c000c0033003300330033000000000000000000cccccccccccc888800000000000000033003300330033003300330000000000
  | 0, 9 => 0x88888888000000008888888800000003333332200000000333333220000000000cc00cc00cc00cc00cc00cc00cc00cc03300333333333300330033333333330c0c4c4c0c0c4c4c0000000000000003322332233223322332200003322000080808080cccccccc80808080cccccccc0000000303030300000000030303030
  | 0, 10 => 0xc0c08080c0c08080c0c00000c0c000033332222333300003333222233330000888880808888808088888080888880833332222222222223333222222222222ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c33223322222222223300330000000000cc00cc0088008800cc00cc00880088033333300000000003300330000000000
  | 0, 11 => 0xcccccc00cccccc0000000000000000033333300333333003300330033003300cccc8080cccc8080cccc8080cccc80833333333000000003333222200000000cccccc00cccccc00cccccc00cccccc033000000330000003300000033000000c0c0c080c0c0c080c0c0c080c0c0c0833333333000000003030303000000000
  | 0, 12 => 0xcccc888800000000cccc0000000000033003300330033003300000033000000c00cc00cc00cc00cc00cc00cc00cc00e2222222222200002222222222220000cc00cc00cc00cc00cc008800cc0088033332222333322220000000000000000c080c080c0c0c0c0c080c080c0c0c0c33223322332233223300330033003300
  | 0, 13 => 0xcccccccccc00cc0000000000000000033333320000000003333332000000000cccccc8800000000cccc8888000000033332222333322223333222233332222ccccccccc0c0808000000000000000033333333303000003333333330300000cccccc88cccccc0000000000000000033333320333333200000000000000000
  | 0, 14 => 0xcccccccc0000cccccccccccf3330000333300003300000000000000cccc88880000000088888888000000030303030303030303030000030300000cccccccc00000000cc0000000000000333330303030303033330000000000000000cccc0000cccc0000cccccccccccf3333333333300003333333333330000
  | 0, 15 => 0x444444444444444444444444444444470303030303030300303030303030303cc0000cccc0000cccc0000cccc0000ce0202020303020202020202030302020cccc8080c0c08080cccc8080c0c080830303030303030303030303000000000c0c0c0c0c0c0c0c0c000c000000000033303330000000003330333000000000
  | 1, 0 => 0xcccccccc0000000000000000cccccccf30033003000300033003300000000000c0c0c0c0c0c0c0ccccccccccccccccf3223322332233220000000000000000cccccccccc00cc00cccccccccc00cc0000000003333333333333333333333330000cccc0c0ccccc0000cccc0c0ccccf3333322000000003322332200000000
  | 1, 1 => 0xcccc8080cccc808000000000000000033333322000000003300330000000000cccccc8800000000cccccc0000000003333303000000000333330300000000000004444cccccccc00004444cccccccc0000000000033333333333333333333cc88cc8800000000cc88cc88000000000330033000000000033003300000000
  | 1, 2 => 0xcccccc80cccccc80cc00cc00cc00cc033333333303030303333333330303030cccc0000cccc00000000cccc0000ccce2222222222222220000000000000000cccc000088880000cccc0000888800033302220303020203330222030302020ccccc0c0c0c0c0c0ccccc0c0c0c0c0c33003300300020003300330030002000
  | 1, 3 => 0xcccccc88cccc0000cccccc88cccc00033332222333322223333222222222222ccc0cc80c0c08080ccc0cc80c0c080800000000030303033333333333333333cccccc88cc00cc00cccccc88cc00cc033330000333300003322000033220000cc880000cc880000cc880000cc8800022222222222222222222000022220000
  | 1, 4 => 0xcc00cc00cc00cc0000cc00cc00cc00cc0003333000033333333000033330000cc00cc0000000000cc000000000000033003300330022003300330033002200c0c08080c0c0c0c0c0c08080c0c0c0c22222020202020202222202020202020c0c0c080c0c08080c0c0c080c0c080833332222330022003333222233002200
  | 1, 5 => 0xcccc8888cccc8888cccc888800000002222222222222222220022002200220000000044cccccccc00000044cccccccc0003333333300000000333333330000c0c0c080c0c0c080c080c080c080c0800130013001300130033003300330033cccccc88cccc888800000000000000022222222222200000000000000000000
  | 1, 6 => 0xcccccc88cccccc88cc00cc00cc00cc033333330303030300000000000000000cccc8888cccc0000cccc0000cccc0003333222233332222330022003300220000000000cccccccccccccccc000000033303330303030300000000000000000888888888888888888888888000000030302020303020203020202030202020
  | 1, 7 => 0x80808080c0c0c0c000000000000000033332020202020203333202020202020cc008800cc008800cc008800cc0088020202020202020203333333333333333cccc00000000cccccccc00000000cccc0000011000000113333333333333333c080c080c080c080c080c080c080c0813131313030303031313131303030303
  | 1, 8 => 0xcccccccccccccccccccccccc000000020202020303030300000000030303030cccccccccccccccccc00cc00cc00cc020202020303030302020202020202020c0c0c0c0c0c0000000000000000000022222222000000002222000000000000c0c08080c0c08080cccc8888cccc888b0300020303000203030002030300020
  | 1, 9 => 0xcc88cc880000000088888888000000033003300330033003300333333003333c0c00c0cc0c00c0cc0c00c0cc0c00c0f333222200000000000000000000000000004c4c00004c4c00004c4c00004c4f3003300003300333300330000330033cccccc88cccccc88cccc0000cccc00030302020303020203030303030303030
  | 1, 10 => 0xcccccccc00000000cccccc00000000000002222000022220000222200002222cc888888cc888888cc888888cc88888b3332222333300002222222200000000c000c000c000c000c000c000c000c000003000300030003000300030003000388888888c8c8c8c888888888c8c8c8cb3333333323232320000000000000000
  | 1, 11 => 0xcccc0000c0c00000cccc0000c0c222222220000222222222222000022228888888888888888ccccccccccccccce3232222232322222323222223232222ccccccc0ccccccc000000000000000033223322302030203322332230203020c0c0c0c0c0c0c0c0c0c08080c0c080833332222333322223333000033330000
  | 1, 12 => 0xcccc000000000000cccc00023232323232323232323232323232323cc88cc88cc88cc88cccccccccccccccc00000000000000033333333333300000c0c0c0c0c0c0c0c00000000000000022222222333333332222222233333333cccccccccccccccccccc8888cccc88880001111000011110000111100001111
  | 1, 13 => 0x8888cc888888cc888888cc888888cc8b3333333333322223333333333332222000000000c0c0c0c000000000c0c0c0d1111111111111111100110011001100c0c0c0c0c0c0c0c0cccccccccccccccf3332222333322223333333333333333cccccccccccccccc888888888888888b3330000333333333333000033333333
  | 1, 14 => 0xcc88cc88cc00cc00cc88cc88cc00cc0333033303330333033303330333033308888888880808080888888888080808111111110000000011111111000000008888888888888888c8c8c8c8c8c8c8c80330033002200220033003300220022c8c88888c8c88888c8c88888c8c888880330033003300330033000000330000
  | 1, 15 => 0x888888888888888888888888cccccccf333333330302020333333333030202088888888cccc888888888888cccc88880000000333333330000000000000000cccc0000cccc0000cccc0000cc0000030303330303033303030333030303330cc44cc44cc44cc44cc00cc00cc00cc033223020332230203322302033223020
  | 2, 0 => 0x8800880088008800000000000000033330000333300002222000022220000cccccc80cccccc80cccccc80cccccc800030003030303030003000303030303444444444400440044444444440044033330000333300003333000022220000c080c08080808080c080c080808080800001111000011111111111111111111
  | 2, 1 => 0xccccccccc0c0c0c33332222222222220000000000000000cccccc88cccccc88cccccc88cccccc8800000003333333300000000330033008888888888888888000000008888888b03033333030333330303333303033330000c0c00000c0c00000c0c00000c0c30303030303030302020202020202020
  | 2, 2 => 0xccc0ccc0ccc0ccc0cc00cc00cc00cc033333322333333223322332233223322cc00cc0000000000cc00cc00cc00cc022222222220022002222222222002200ccccc0c0ccccc0c0ccccc0c0ccccc0c00000000003300330000000000330033cccccc88cc88cc88cccccc88cc88cc8b3333333222222223333333322222222
  | 2, 3 => 0x888888888888cccc888888888888cccd1111111000000000000000000000000cccc8888cccccccccccc8888cccccccf13131313030303031313131303030308888888800000000888888888888888a323232322222222232323232222222288888888cccccccc88888888888888880220022002200220022002200220022
  | 2, 4 => 0xcccc0000cccc0000cc000000cc033330000333300003330000033300000cc00cc000000cc00cc00cc000000cc0333333223333222233333322333322220000cccc0000cccc00cccccc00cccccf3333333333333333300330000000000444444444444444444444444000000000110011001100110033003300330033
  | 2, 5 => 0xccccccccccccccccc0c0c0c0c0c0c0c3310331033103310331033103310331000cc00cc00cc00cc00cc00cc00000003030303030303030333330303333303000004444000044440000cccc0000ccce2222222202020200000000000000000004400440044004400440044004400473333300000000003333330000000000
  | 2, 6 => 0xc0c0c0c0c0c0c0c0c0c0c0c000000023232323232323232222222222222222444444444444444440404040404040433033303030303033303330303030303ccccc8c8ccccc8c8ccccc8c8ccccc8c80000033000000330000003300000033000000440000004400000044000000462222222222222222323232323232323
  | 2, 7 => 0xcc888888cc88888800000000000000033323322333233223332332233323322cccc8888c8c88888cccc8888c8c888880000000000000003030303030303030c0c0c4c4c0c0c4c4c0c0c4c4c0c0c4c62222222333333330000000033333333cccccccc00000000cc88cc88000000011111111111111110000000000000000
  | 2, 8 => 0xc0c0c0c0c0c0c0c0c0ccc0ccc0ccc0cf3333333333333333333000000000000cccc888888888888cccc0000000000033332222333322223232222232322222cc88cc88cc88cc88888888888888888a3222322232223222322232223222322cc44cc44cc00cc00cc44cc44cc00cc033333333333333333300000033000000
  | 2, 9 => 0xc0c0c0c0c0c0c0c0c000c000c000c033333322222222223333332222222222cc88cc88cc00cc0088888888000000022222222222222223333222233332222004400440044004400000000000000022202220202020202220222020202020cccccccc00000000cccccccc0000cccf3333333333333000000000000000000
  | 2, 10 => 0x88888888cc88cc8888888888cc88cc880003322000033220000332200003322cccccc0000000000cccc0000000000011111010111110101111101011111010c0c0c0c0c0c0c0c0ccc0ccc0ccc0ccc33333333000000002222222200000000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc80111111001111110011111100111111
  | 2, 11 => 0xc0c0c0c0c0c0ccccc0c0c0c0c0c0cccd1111111111111111111000011110000c0c0c0c0c0c0c0c0c080c080c080c0833333030303030303030303030303030c888c888c888c888c888c888c888c88b3223322222222220000000000000000cc00cc00cccccc00cc00cc00cccccc033333330000000003333333000000000
  | 2, 12 => 0x88888c8c88888c8c88888c8c88888c8c3030303030303030303000003030000cccccccccc00cc00cc00cc00cc00cc033333333000000003333303000000000cccc0000cccc0000cccccccccccccccc00000000000000033330000333300008888888888888888cc88cc88cc88cc8b3003300333033303300330033303330
  | 2, 13 => 0xcccc0000cccc0000cccc00cccccc00cc0000000000000000303030303030303cc00cc00cc00cccccc00cc00cc00cccf3333333000000003330333000000000cccc8080cccc80808080808080808083333000033330000333300003030000000000000cccccccc00cc00cccccccccf3003300330333033300330033033303
  | 2, 14 => 0x888888880000000088008800000000022222222222222222200220000000000cc888888cc888888cc000000cc0000023232323232323230000000000000000cccc0000cccc0c0ccccc0000cccc0c0f3333333333333333030202030302020cccc4444cccc0000cccc4444cccc00033223322333333333322332233333333
  | 2, 15 => 0x888888888888888880808080808080822222222232323232222222223232323cccccccccccc0000cccccccc000000033333333000000003333333300330033000000000000000000cc00cc00cc00cd0101010101010101010101010101010c0c0c0c0c0c0c0c0c4c4c4c4c4c4c4c43030202030302020303020203030202
  | 3, 0 => 0xcc00cc44cc00cc44cc00cc44cc00cc462002222220022222200222222002222cccc8888cccc0000000000000000000333333330000333333333333000033330000cccc000000000000cccc000000033333020333330203333302033333020000044440000444400000000000000030303030303030300000000030303030
  | 3, 1 => 0xcccccccccccccccc00000000cccccccf3331010333310103333101033331010cccccccccccc0000cccc0000cccc00033332222303020203333222230302020c0c0c0c0c0c0c0c0c0c0c0c0cccccccf333222222222222222222222222222288888888cccccccc00000000000000030303030303020203030303030302020
  | 3, 2 => 0xcc88cc88cc00cc0000000000000000000110011111111110011001111111111cc80cc8080808080cc80cc808080808333320203333202033330000333300000000000000000000cccccccc000000000001111000033330000111100003333cc808080cc808080cc808080cc8080830303030303030300000303000003030
  | 3, 3 => 0xcccc8888cc888888cccc8888cc88888b322332200000000000000000000000088888888888888888888cccc8888cccc0330022003300220033002200330022cccccc00cccc0000cccccc00cccc00011111111101010101111111110101010000088880000888800000000000000033003300333333333300330033003300
  | 3, 4 => 0xcc888888cc000000cc888888cc0000033332222333322223030202030302020cccccc88cccccc88cccccc00cccccc022222222000000003333333300000000cccccc88cccccc88888888888888888a222222222222222000022220000222200440044cccccccc00440044cccccccc0000000000033330000000000003333
  | 3, 5 => 0xcccccccc00000000ccccccccccccccce22322232223222322232223222322230000444400000000000044440000000333332223333322233333222333332228888888800000000cccccccccccccccf3330000333000003333000033300000ccccccccc0c0c0c0c0c0c0c0c0c0c0c33303320333033203330332033303320
  | 3, 6 => 0xcc88888800000000cc888888000000000330033003000300033003300300030cc88cc88cc88cc88c080c080c080c0800000000000000000000333300003333cccc0000c8c80000cccc0000c8c800000110011001100113333333333333333cccccccccccccccccc88cc88cc88cc8a2222222333333333333333333333333
  | 3, 7 => 0xc0c0c0c0c0c0c0c080808080808080a2332222223322222233222222332222cccccc00cc00cc00cc00cc00cc00cc0001100110011001111111111111111110000444400004444cccccccccccccccc0220022000000000022002200000000ccccc0c0c0c0c0c000000000000000022222222222222222233223322332233
  | 3, 8 => 0x8080808080808080c0c0c0c0c0c0c0c33333333333333330000000003030303cc00cccccc00cccccc00cccccc00cccc00033000000330000003300000033000c0c00000c0c00000c0c00000c0c000000003030000030300000303000003030044004400cc00cc0044004400cc00cf3003322330033223300332233003322
  | 3, 9 => 0xcccccccc8888888800000000000000033333333332233223333333333223322cccc4444cccc4444cccc0000cccc00033003300330033003300330033333333cc88cc8800000000cc00cc00000000033223322332200003322332233220000ccccccccccc0ccc000000000000000033333322333333003333332233333300
  | 3, 10 => 0xcc00cc00cc00cc00cccccccccccccccc0000000000000003300330033003300cccc8888cccc8888cc888888cc88888b0303030303030303333333330303030cccccc88cccccc88cccc8888cccc888801300130013001300130013001300138080888880808888808088888080888b3203320332033202020202020202020
  | 3, 11 => 0xcccc0000cccc0000cccc000000033003300331133113300330033113311444444444444000044444444444400030303030333333333030303033333333cccccccccccccccc0000cccc0000cccc00033330000333300000000000000008080808080808080888888888888888b3333333333333330000000000003333
  | 3, 12 => 0xcccccccc00000000cccc00033330022333300223333002233330022cc88cc88cc88cc88cc88cc880000000202020202222222220202020222222228888888888888888cccccccc88888888000111111111111000011111111111100000c0c0c0c0c0c00000c0c0c0c0c0f3333330303030303333333030303030
  | 3, 13 => 0xccc88888ccc88888ccc88888ccc8888a22222222233223322222222223322330c0c0c0c0c0c00000c0c0c0c0c0c00033333333333330300000000000000000000000cc000000cc00cc00cc00cc00cf3330011333300113333001133330011444044404440444044404440444044433330000333300003333000033333333
  | 3, 14 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8000000000000000111111111111111100cc00cc00cc000000cc00cc00cc00033302220333022203330222033302220c0c0c0c0c0c0c0c0c0c0ccccc0c0cccc000000000000000000000003333333300000000cc00cc0000000000cc00cc000110011000000000011001100000000
  | 3, 15 => 0xcccccccccccccccccccccc00cccccc033333333333333333333333330303030cccc0000cccc0000c0c00000c0c000033333333222222222222222222222222ccccccccc000c000ccccccccc000c0033333333333333333333303033333030ccccc0c0ccccc0c0cccc0000cccc00003030303000000000303030300000000
  | 4, 0 => 0xcccccccccc00cc00cccccccc0000000333333333333333332323232323232320c000c000c000c000c000c000c000c000330033003300330000000000000000ccccccccccccccccc0c00000c0c000033303330333033303030303030303030cccccccccccccccccccccccc8888888b3300000333000003330000033300000
  | 4, 1 => 0xccc0ccc0cc00cc00ccc0ccc0cc00cc000000000111111110000000011111111ccccccccccc0ccc0ccccccccccc0ccc33330000000000000000000000000000ccccccccccccccccccc0ccc0ccc0ccc3330330033303300333033003330330000c000c000c000c000c000c000c000c33333330333333303333333033333330
  | 4, 2 => 0xcccccccccccccccccccccccccc00cc033333030333330303030303030303030cccccc00cccccc00cccc0000cccc00033333300330033003333330033003300ccccc0c0cccc0000ccccc0c0cccc00033333333333333003333333333333300ccccc000ccccc000ccccc000ccccc0033303330333033300000000000000000
  | 4, 3 => 0xccccccccccccc0c0ccccccccccccc0c33333333333333333333333333330000ccccc0c0ccccc0c000000000000000033333333330000003333333333000000ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c00330000003300000033000000330000ccccccccccccccccc000c000c000c0033333333323232323333333332323232
  | 4, 4 => 0x33330000330000003333000033000000ccccccccccccccccc0c0c0c0000000022223333222233332222333322223333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1407000c020100630140400cc02004003
  | 4, 0, 0 => 0x540b084134054200201a4048050040340141f07800405c0b0741c40541b0201a40641002c0640140e00018405c0e0580640540b0501340480501c0640080b0001140141002c03403c0e0340640300b02800401409020064
  | 4, 0, 1 => 0x8c050100640140e0741c405c0b0202a405c0b0502940482802027401426000254014040002540300b0500040080b0740040142407800408c05004004048020040640880b020134
  | 5, 0, 0 => 0x120640b0dc065000120d828020065000120042f0182550001502c1a0b4135000350480502c06505c0b0200004c346000120cc0b0841350000202c08068005000320540b0201a500012014310500650000502c300680650001202c210bc065000050382e0b40650000c038080680050001502c080b0135000050042b018255
  | 5, 0, 1 => 0x121280b0201350000502c49120065000120140b0503a5000190383b0680650001703847068065000120144611406500005110430684250003e0140b020415000051001a0002550003f0480502c1650003f0f8050380850000b0201a0f4295000050f03b0680350001702c08068295000120140b0e8395000120140e0e0065
  | 5, 0, 2 => 0xc02c080003450003e0140b000255000120140e08406500005038580682550003f0480502c5750005605c0e020065000120140b1540350005405c0b0202950001201453148065000120143c0740350001201451050065000051400813c0650004e01408134065000120144d018185000050684c000255000120140b0184b5
  | 5, 0, 3 => 0x12014650680650001702c0819029500012014630206250000502c610ac0650000506c0806800500012014600205f5000120640b050065000120145e050065000150201a1341350000502c590ac065000120640e074065000121740e0340650005c0140b050065000120140b0b43a50001216c5a16406500005118450ac065
  | 5, 0, 4 => 0xb0201a1c40050007005c0b050065000120300b0280650000502c160ac065000050381a1bc2550006e0140b0200650006d0140b0200650006c0300b020005000120140b0506b50006a05c0b0740650001202c590bc065000120140b020695000120140b0206850000519c0e0200650003e0140e0200650001201466020625
  | 5, 0, 5 => 0x503879068005000191e00b0680650001202c160bc0650003e038080bc0650000b0201a1dc13500017038080682950000b1d80806800500005038081d40650003f1380502c0850003f0480502c18500012014081343a50000c0900b0200050001502c740681350000b1cc08068135000120140b00c115000051c80b068005
  | 5, 0, 6 => 0x5c0140b020625000120080b018115000121f4080680650001502c0813c1350001902c3b068035000120140e1640650000502c7c0ac0650001502c08074135000121ec0502c065000050384f0002550003f048050504d50000502c570ac065000051007a068005000050540b050065014170400b020066000050381d000255
  | 5, 0, 7 => 0x120643c074065000120140e0580650001202c2802084500005110080685f50004e0140b0200650001702c47068295000830140e050065000820140e068255000120640b07403500005038080681c50001202c1d204065000190f03b068065000052005e0200650000c02c081fc005000120140b0687e50001202c570bc065
  | 5, 0, 8 => 0x440a0080684250008a05c0b0201a500005224082200650000502c2b0181850001502c080681350004e16c5a0200650000502c080688750001201414134065048050405a020066000120143602c035000120640b154065000052181a000255000850140e068005000050381a00025500005038080b8065000230140b000115
  | 5, 0, 9 => 0xe0682f0002550000c02c1a00025500012014461840650000502c8e0200650000e1d8080680050004e02c080bc065000050540b0206250001202c2f018185000050504d0ac0650003e0140b0202950008d0140b020065000170c4470680650006c05c0b0202950008c0380d068065000120140e15c065000050380822c065
  | 5, 0, 10 => 0x960141002c0650003e014310200650001202c080689550000c02c080009450001224c0b050065000121740502c035000120149202c065000120140b0203a500005118610ac065000050d844020065000170900b0202950009105c0b068295000120504d0bc0650001201490050065000052240b0002550480502c080008f6
  | 5, 0, 11 => 0x12014141300650001702c081fc2950004e0140e020065000120140b0741c50001219808260135000910140e13c0650001201453180065000120140e0181850000502c080ac3a5048051781a0002560001216c5a0203a50003f0480502c14500012014400500651740503808018006000050380813c0350001201497020065
  | 5, 0, 12 => 0x120145e084065000120a01a1082550009c0480502c1d50001503808068135000170c4080682950000f0140e0200650003f0140b0502b50001202c080bc3a5000120141d1340350000502c1e068005000050387a0680050009b0140e020065000122680b020845000122640b0203a5048050040604c2560004e0140b164065
  | 5, 0, 13 => 0x12014a40500650001202c280500650000502ca30ac0650001201445134065000120640b288065000120a008108945000120140e284065000a00140e02006500012014010002550009f05c0b0200650003f0480b0502f50000c02c1a0b40050009e0300b020005000120149d02c0650000507c0e0002550003e01451020065
  | 5, 0, 14 => 0x120141f078065000120140b020a950001702c1a0a42550001702c080a4a85000051144d0ac065000120140e0203a50000502c140ac0650001201408068a7500005038000943450001216c5a050065000122980b0201a50000202c1a0002550000c02c7a06800500015294080681350000522446020065000120643602c065
  | 5, 0, 15 => 0x1203c0b034065000120140b050415000120cc0b050135000910148902c06500005038140180050001201414220065000050880b0200650003f048050381450001202c140bc0650000b0201a2b0065000120145e2ac06500012014aa0182550000c0201a134005000052240b020035000120140b1643a50001201492038065
  | 5, 1, 0 => 0x120a0430684250008c0140b068035000050381a000b25000121741902c0650000b0502f0ac065000050780e068005000121981a04c2550006c0540b0201350000c02c082c40050001202c282c0065000af0140b0200050001201438134065000120a0082b84250006c0140e0002550001702c080a49450000502c082b4065
  | 5, 1, 1 => 0x120140b074035000121681a17c2552d40503808018006000121980804c945000052000b020065000150900b0201350001502c0826013500012014b40204250003e0140e01825500005038000941150006a0140e074065000b30140b0201a5000120149d038065000050900e000255000190380813c0650003f0480502c455
  | 5, 1, 2 => 0x502c1d0ac035000121680817c945000050387f0002550000502cb80ac06500023048050040650001702c080681c50000c100080680050000c02c0807400500012014b70204250001702c1a0b4295000120641d134065000121740d134065000120140b068b650003f0140b1142b5000120140e0500650001201421134065
  | 5, 1, 3 => 0x4e014bd0200650001202c1d0bc035000bc0480502c2550001519808068135000bb02c080680650000503808000625000ba0480502c0850003f0480502c3850000502c730682550001502c081fc1350001205c0b058065000120140e020a950001201424078065000120140b2e403500005038140ac0650000c02c0813c005
  | 5, 1, 4 => 0x192240b0200650003f0480502c2150000c02c080680050003e0140e0b40650004e0140b0203a50000502c2b018bf5000170201a1342950000502c450ac065000121ec1902c065000820300b0201a5000122f80b034065000120140b0dc0350003e0140e05006500012038140bc065000120300b050065000120080b074065
  | 5, 1, 5 => 0x12014040182550001702c1a0a4c35000120145e0208450001502c083081350003f048c10140b50003f0480500425500012014c013406500012014591340650004e0140b0182550003f0481902c1d50003f0485d02c0d5000120cc1b0201a50001202c450bc0650001201446050065000230140b074005000050383b068035
  | 5, 1, 6 => 0x12014c505042500005038000949450000502cc40ac065000151780806813500012014bd0203a50000502c380ac06500012014260182550003e01408130065000051101a108255000120140b0500350001502c1a04c2550003e014530380650000b1142f0ac06500005118140ac065000120140e074035000120140b000185
  | 5, 1, 7 => 0x1702c0813c295000c70140b0500050004e0140b050065000120640b0740650000502c440500650001702c08074295000120140b050295000120140e1140650000502c2b3180650001202c380bc06500012014c50202750001502c0804c9450480502c0d0188f6000350fc120140b50001201416134065000120143c050065
  | 5, 1, 8 => 0x12014630500650003e014a402006504805038080188f60003f0480502c59500005038450ac0650000502c210ac065000120140b0e82550000503808018cc500012014571340650001202c0d32c065000120140b0202a500012198740681350000532808068065000123240b020135000123040502c0650003f0480502cc85
  | 5, 1, 9 => 0x1202ccd068065000120145e0203a50001201466050065000120640b2e40650004e0140b0b4065000051e00b0680350001902c1d0ac0650005d02c0d0ac065
  | 6, 0, 0 => 0x120140e020d601980008c120140b074066000120140b0201d00d800048053540b018256000120140b020d401980004805178080b00660003f014460201a0ad8000480e0201a0bc066000120300b0201a0198000480534c1a3480660000507c0b0202b0198000fc120141a1342560000502c083442b0198000480502c08068d06000120140b020cf0198000480533808068066
  | 6, 0, 1 => 0xdd0fc1202c080bd800014081fc4d0ac066000051180813c2b0198000480502cdc0b4066000120140b0201a36d800048053680b020066000120144f134060958000486c0140b364066014170380806806001c000480503808050066000120cc0e0201a04d8000486c01408130066000123600b0200604d8000f80503808068066000120148902c0801980035c0502c08068066
  | 6, 0, 2 => 0x485d0140b02006001c00390120140b0201a6000120140e020640198000480502c1a018e36000120640b0682d019800048910140b074066000120a008068061098000480502c0813c0360000502c083882b019800048e10140b050066000120145e0682d0198000480502ce0018256000051800b0202b0198000480b0201a37c066000962300502c1a0198000480b020de0bc066
  | 6, 0, 3 => 0x120143c0201d0198000485d0140b0500660000507c0e0200600180004805314080744260003f0480507c0e0218000481f02c080bc0660003f048050900b0218003a83f0480502c086000050540b020062518000480502c083a4846000e802c08068e70198000fc120140b0209860001202ce60b42f0198000fc6c0140b0202b6000e50480502c080198000fc122440502c1a6
  | 6, 0, 4 => 0x52240b0202b0198000480502c08124066000120207f1342f0198000480b020ef0bc0660000005c0b0201a0a54000fc12014081349460000e0201a0bc2b0198003b8120140b0500660000c02c080682b0198000484e0140b0200660000502c3b068ed0198000480502c083b0066000122440502c4f019800374120140b020066000eb0480502c7f0198000fc120143c0201a6
  | 6, 0, 5 => 0x502c470682b019800048053d80b2e406600012014083d44d0198000480b020e20bc0660000502c083d02b0198000480502c2d018846000121800b0202f0198000fc120140b3cc086000120143c0204f019800048050201a3c8066000121b00502c38019800048053140813c426000120140e1fc2d01980004805020e613406600012014f10204d019800048050201a3c0066
  | 6, 0, 6 => 0x12014661d01a0198000140b0682b018e360001226c0502c080198000480b3e81a0bc06600012014f902c080198000140b11008074066000120140e068000958000fc121b00b0202f600012014f802c08019800048c90140b020066000120140b050061098000480502c08074296000830140e06806095800048050d80813406600012014460201a019800014f702c080ac066
  | 6, 0, 7 => 0xc7014400201a0018120141502c08074067000120140b0204f0a58000480502c14018136000120140b021000198000fc050900b0202b6000c70140b0201d0018000480f0140b020066000120140b020ff0198000485d0140b0b4066000fe0480502c140198000480502c083f40660000503808068063f1800048fb02c08068066000120140b1e81a0018000fc0502c440201a6
  | 6, 0, 8 => 0x120140e069040198000480502c0840c066000124080b0201a0198001580502c080ac066000120140b074ed0198003740502c080ac0660006a0140e0201a0198000488902c080bc066000120140e018252518000480e0202f3580660000502c440204f019800000120140b164065000120540b0201a04d8003600502c080ac066000120140e021010198000480502c08018276
  | 6, 0, 9 => 0x121b005290080198000480b4281a424066000121b00b0a008019800048050381a42006600012014081340641d80031c0502c0813c006000123dc0b0202f0198000480b11c1a0bc0660009602c3b0682f0198000140b020490ac0660000502c2d0ac062518001c01702c1a0b40660001202c083d02f0198000486c02c08418066000124140502c080198000140b020550ac066
  | 6, 0, 10 => 0x1100480502c1401980004805100081fc0660010f0480502c08069800258120140b2e406600005118080682b0198000fc12014f634c1a6000120140b020064398002580502c1d0ac06600085048050684d019800048050684d0182560001202c1a0bc0638d8004344e0140b0200660000502c080690c0198000140b0202b42c0660000b020e20bc2b01980004805314080685f6
  | 6, 0, 11 => 0x122800502c080198000fc12014660201a60003f0491302c0d0698000140b020fd0ac066000eb0fc120140b251800048d802c080bc0660000503808069120198000480519808074066000120140b0201a00d8000480514c0e1fc0660000502c081142b0198000140e020060003460003f0482402c080bd800049110140b020066000830140e020062518000480514c0b018946
  | 6, 0, 12 => 0xc70480502c1401980004805091170182560001201516178080198000fc12015150201a6000120140b0b02d0198000480b0b42f0189460001216c6c168080198000485b0140b16406600012064080684d0198000480b020550bc066000121580b0202f01980005c0b0201a0182960141702c08018000d1c003743f048050380860000502c084502b0198003741202c080bc066
  | 6, 0, 13 => 0x480502c08000130d1c00048460201a0bc0660003f048050c4080698000480502c08464066000960480b0742f0198003a8120140b020066000120140e3982d019800048050c4080740660006c0140b0202b019800048051980813c066000050540b0682d0198000fc120140b074256000122440502c1a019800048050b44d460066000120140b050e0019800048050207f130066
  | 6, 0, 14 => 0x12314280201a109800048050c40813c06600012014d502c2d019800258120140b0dc066000120140b021200198000fc120140b13c256000120140b0211f0198000480502c080191e6000124740502c080198000480502d1c3d00660003f0480502c0846d8000141a1342b018256000120900b0a0080198000fc120141a0b44d6000120141d0b44d0198000480502d1a0b4066
  | 6, 0, 15 => 0x121b00b0202f019800049240140b020066000120140e020e2019800048051800e020066000120144f0b44d019800000120140b0580650001201408134062118000140b0201a0ac0360001202c08069230198000486c2640b0200660000502d220201a0018000003e0140e0200650001202c084502f0198000480502c084840660008231c0502c080698000fc0502c081fc2b6
  | 6, 1, 0 => 0x1280140b0204f0198000480b0201a49c066000120684d0bc060958000140b020980ac066000910140b0682b0198000485d01408134066000121b03302c0804d8000140b11008068066000120140b000250d18000480502c08068296000120140b0b4e00198000492602c080680660006c0140e020060018000486c014082200660003f0486c0140e021800049250201a0bc066
  | 6, 1, 1 => 0x5314080682b109800048e10140b020626000120140b4281d0198000fc1202c081fc2f6000120140b4a40609580031c0502c08068006000120140b018620618000480c038080680660000b110280201a0198000141f038080ac066000460201a0bc2b0198000140b021190ac06600012244540140b0198001380502c08068066000050900b0202b0198000486c0140b020416
  | 6, 1, 2 => 0x50204d0ac062518000fc124b00502c1a60007005c080684d0198000480502c084ac066000120080b0201a019800048660201a0181360011d0140b0202b0198000480b0201a0bc03600012434052f4080198000fc120140b020e660003f0480502cf1021800048052240e020066000120144a02c080198000143c0201a0ac066000120140b020034a98000480502c140bc066
  | 6, 1, 3 => 0x124cc0502c14019800048050381a018e360001216808069320198000140e020e20ac06600012014f602c140198000480502c084c4066000120140b02130019800048053dc0e020066000120140e11c1a019800258050383b0680660000502d2f0682b0958000fc120143602c086000120152e02c080198000fc120140b020f56000120140e020f4019800048050201a4b4066
  | 6, 1, 4 => 0x120cc0b0209804d8000480502c084d4066000050900e0200600180004805090082200660001207c0e0202f0198000fc1201424038086000120900b0202f0198000140b0201a0ac296000120140b050060018000480b020980bc06600012014140684d0198001b00b0202f0ac066000122440b0682f01980020c050381a0b4066000000480502c57019400048054d00e068066
  | 6, 1, 5 => 0x120204d0bc0625180004805038081540660001215805038080198000480502c1a4dc066000120140b02062109800048050d8c5020066000bc0fc120140b021800374120140e020066000120140b4d82d0198000483c0201a0bc066000120cc2402c0804d8000480b0a0081fc06600012314080682f109800048d80140e0200660003f04805144080698003ac120140b018946
  | 6, 1, 6 => 0x120140b4ece00198000480502c084e8066000050913902c08019800258120140e074066000850fc120140b0698000fc120140b0682560001201440068060958000490d0140b0203a6000120140b018254e1800048050040b01825600005054080684d0198000480b4bc1a0bc256000120140e0b4062518120140b01813094117000121b00502c00095800048050202c134066
  | 6, 1, 7 => 0x120145e0201d0198000480b50008068136000120140b020064fd800048054f80b020066000230140b0201a001800048051800801842600012014082b84d019800258120140b050066000053d8d30682b01980002c440201a0bc066000120141a0b44d0198000485b168081fc066000124f40502c080198000480b0201a0bc296000eb0480502d3c0698000485a0201a0185f6
  | 6, 1, 8 => 0x1201408134e0019800014660201a0ac066000124340502c060958000480b4281d0bc066000122f80502c0801980044c0b0341a0ac0660003f0481902c080698000486c0140b420066000c702c080682f001800048050684c0182560003f04805178080698000480502d420b4066000120140e021140198000481902c080740660002402c080bc2b019800048055040b020066
  | 6, 1, 9 => 0x123d8d30682f0198001a8120140b0740660003f0140b0682b0958000480502d47068066000121b00502c590198000154602c080680060000502c1d0ac060958000fc120140b0742d6000120142402c000958000481902c0813c066000120154502c080198000480502d44020066000120140b50c06095800048051780813c066000120140b020640a58000486c0140e020066
  | 6, 1, 10 => 0x3f0480502c082118000480514c0b528066000050682d1342b0198005240502c0806806600005038081fc06001800048050207f220066000120147a0684d0198000fc120140e0207f6000120f80502c060958000480514c0e018946000120140b000250458000480510c1a134066000120140b0201a5218000140b0213a0ac066000120144002006251800014310201a0ac066
  | 6, 1, 11 => 0x505c0e0204f0198000494e0140b0200660001201408130062518000480502c143a4066000120cc660201a04d8000480502c08534066048b50140b02006001c000fc125300502c086000120140b0200652d800048051180838806600012198080682f0198000483302c081fc1360000502c4f0ac060958000fc120140b13c2d6000124b00502c1a0198000480503808068036
  | 6, 1, 12 => 0x120140b021500198000fc1202c1a0bc256000120140b2f4140198000480503808260066000eb0fc120141a1358000140e0201a0001360006c0140e0202b0198000480506c0806806600012244050381a0198000480502c080683a6000120140b0694f0198000480b0742f0182560003f0485d0140b0218000140b1cc08068066000121580502c16019800048050900b420066
  | 6, 1, 13 => 0x3f0480554c0b0698000480502c2d4a4066000120142402c590198000480b13c2f0182560000503808069520198000fc0502c080ac946000001380502c080194000fc7005c0b0201a6000bc0480502c08019800048055440b2e4066000120682d1342f019800000120140b0181850007005c0b0201d0198001c0120140b050066000050540b1d01a019800048310201a0bc066
  | 6, 1, 14 => 0x50d80b0202b019800048242680b020066000124900503808019800048050c408190066000120140b021560198120155502c0806806700005118083882b0198001c01702c0813c0660000502c083d42b0198000480502c08550066000054880e0201a001800048050392f0682560000502c083982b0198000140b3c4080ac0660000502c080687701980002c081fc2f0ac066
  | 6, 1, 15 => 0x123600502c57019800258051e00b068066000120140b020dc0198001b03e0140e020066000051100e0201a0198000494602c080681360005c0140b0201a0198000480502c7f0002560001202c280680609580004805038080682960000502c0855c2b0198000480502c06188256000121b00e0202f019800000050381a000255000121b00c02c080198000fc120140b0501a6
  | 6, 2, 0 => 0x540b0201a04d400014510201a0ac066000c70140e0201a0018000481902c08068066000050540b0201d0198000486c0140b11c0660003f0480502c080b18002586c0140b0ec066000120145e0201a0198000fc1202c080bc946000050900e0202b019800048055640806806600000048050504d0194000480502c140ac066001580140b0201a0198000141702c1a000256
  | 6, 2, 1 => 0x1202c08068710198000485b1681a0182560003f048050201d1358000483602c080bc0660001202c083d42f0198000fc120140b56c086000120140b020001898000485e0a008068066000124340502c140198000486c0140b018e36000120140b020065698001385b0140b0200660001202c083982f0198000480b3c4080bc0660003f0141502c080698000fc1201408135186
  | 6, 2, 2 => 0x12014082c44d019800048540140b0182560003f0480502c082b98000fc12014d502c086000960140b0ec1a00d8002140502c1a0ac0660000502c1a0ac060958000fc120140b0682d600012014400682d0198000480502c08578066000050540b0204f019800048050900b574066000120140b16814019800048051c80b068066000120140b0b4064e18000480502d5c068066
  | 6, 2, 3 => 0x5564080682b0198000480b1d808068066001640140b0201a01980058c125880b0201a60001244c0e0341a0198000fc120156102c08600012144080682f019800015600201a0ac0660001202c28020062518000483e0140b050066000120140b020062118000fc120140813c4d6000120140b57c1a01980004824038080bc066000120302402c08019800048053d860020066
  | 6, 2, 4 => 0x960143c0ec1a0198003ac120141a134066000120140b06966019800048050381d018256000120140e1e41a0198003ac120140b068256000120142402c47019800258050900b0ec066000124340502c2d0198000640b0201a0ac066000121b00511808019800048050682d130066000055940e0201a0198000145e0201a0ac0660003f0480502c083818000494c0140b020066
  | 6, 2, 5 => 0x12014401e81a019800048050d80b0340660001216c5a020062518000fc120140b10c1a60000502c1d0b42b019800048055a008068066000050300b0201a0018000140e06806000256000120141a220060958000480502d430b40660003f048050381a0958000480b0202f558066000120142402c0638d8000480502c0859c066000850480b0682f0198000480b0682f018256
  | 6, 2, 6 => 0x502c080ac062118000480502c0832c066000125a80b0201a0198000140e0207f0ac06600012014740684d0198000483e0140b0b40660007002c080683d019800048050384f0182560003e0140b03808019800048050204d4a40660007005c0b0201a019800258120140b0740360000502c08069690198000fc0502c1a0b42b60003f0480502c7a0698000483302c1a04c256
  | 6, 2, 7 => 0x55b00b0201a0198120140b0680004c257000120cc5e0201a04d8003ac3f0480502c1d60000511008068061098000fc830140e0201a6000120140b11c1a0a58000fc120145302c1a6000c70300b0201a0018000140b13c2d0ac066000120140b0216b0198000540b0201a018136000830140e0201d0198000485e0201a0bc066000120145302c1d0198000481702c0d074066
  | 6, 2, 8 => 0x120156d0201a01980002c1a0bc2b0182560003f0480b0682d0bd800258120143c0740660001244c0502c14019800000120140b0203a5000121b00502c0800d80020c050380813c0660001202c1d0b42f0198000480514c0b13c0660005d0140b0202b0198000480502c140186260001201424118080198001b005118080ac066000120140b0ec1a00d8000486c0144d018256
  | 6, 2, 9 => 0x120140e3c4080198000480b0202f018846000120cc0b02013251800048055c00b020066000050540b0201a0198000480e0207f0bc066000120300b0207f0198000480502c083a4626000960480502c550198000140e020060009460001201408220062518000fc120140e020946000120140b0202c0198000496f02c08068066000eb0fc120140b13d8000480502c1a5b8256
  | 6, 2, 10 => 0x120140b5d408019800048050d80e0200660000505c8902c080198000480502c2d019746000701501702c08019800048050204d019386000120140e020f5019800048911b00502c066000120140b0211a0198000497302c08068066000120140b5c8140198000480b13c2d0bc06600012014530394a019800049710140b020066000c70140b020000d18000480503808398066
  | 6, 2, 11 => 0x120140b5e41a0198000480502c2d018626000120140b1fc0638d8000140b0501a0ac0660008a0480502c080698000480502c1a5e00660480505c3602c08019c000485d02c080bc066000121b0050f008019800048053d80b068036000121b005314081098000140b110085dc0660003f048050201a1358000489e0140b020066000120140b4bc1401980004805038085d8066
  | 6, 2, 12 => 0x120140b0b0210198003b83e0140b0200660017d0140b0201a0018000480b0bcd60182560001216c0502c080e98000486c0140b4bc2560017c0140b0201a0198000480b0a0082b806600005090460202b019800048050201a5ec4260001202c280682d0198000480502c21018136000120142413406095800048050217a1340660480502c0800013251c000003f0480502c145
  | 6, 2, 13 => 0x502d5b0202b01980008c120140b0181160006c0140b11008019800048050c447068066000121b00502c080a58000157002c080ac066000120143c0201a00d80001408135180ac066000120140b0217e0198000140b0742b12006600012434050204d01980004805134060941160000502c080b02b01980002c080bc2b018946000120140b020e0019800048050900b020036
  | 6, 2, 14 => 0x120140b000252518000140b0682b60006600012014082e44d019800048050217f1340660003f0480502c082c58000480b0501a0bc0660004e1b00502c0801980004805100082c4066000120148606806095800048910142402c0660001216c5a0682d019800014080744d0ac066000121b00502c06061800048053140b02084600085048050381a019800048050381a018256
  | 6, 2, 15 => 0x120141902c1d0198000485d0140b034066000dd0fc120140b0958000480b0a043068066000121500502c2d0198000483e014081340660000502c082b82b019800049820140b020066000053540b0202b0198000480502c080183a60007005c0b020640198000140b0682d0ac066000120140b0200660580031c6c0140b02000600012014460207f0198000fc050201a1342b6
  | 6, 3, 0 => 0x121b00502d880198000486c014f634c066000120140e020065698000140b020e00ac066000120cc0b0202c04d8003ac120140b074066000120142402d2f0958000540b0201a0bc066000120204d4602f0198000480561c0b020066000120640e0201a0198000480b021860bc066000120140b020066158000480b0202c0bc066000050204f1342b0198006100b0201a60c066
  | 6, 3, 1 => 0x1202c1a0b42f019800048050900b020296000120140b021360198000fc120201a1342f6000121b00518c08019800048050381d0b4066000120140b4ec1a0198000480502cb4020066000120201d1342f0198000486c014141340660017d05c0b0201a0198000c8120cc0b0201a6000120141f02c060958000cc1502c080681360001202d5b0202f0198003ac3f0480502c1a6
  | 6, 3, 2 => 0x120140b62c1a0198004403e0140b0200660003f0480502c140198003ac120140b13c0660001202c082b82f0198000486c014660200660003f0480502c084a5800048d502c080bc066000050381a0b406001800048050682d220066000120140b0218a0198000142402c44020066000050381a0ac060958000fc120140e0682d6000120140b02006625800049131b00b034066
  | 6, 3, 3 => 0xc70142402c080018000480503808018846049280145a0201a019c000480813c4d0bc066000120140b3980638d8006341702c080680660004e0142402c08019800014460207f0ac06600005314440201a1098000140b1e81a0ac066000126300502c080198000483302c1a0b41360003f0480502c740698000480502037134066000120147f134060958000140b10c1a0ac066
  | 6, 3, 4 => 0x120159102c080198000145302c1a0ac0660001202c1a0bd900198000486c014310200660000502c080698f3f180505c0b0380813c0670001202c080bce00198000fc121b00502c25600012038760201a0198124a00502c1a0182570006a05c0b0201a0198000480502c081fc036000126380502c08019800048050384f0b4066000120140b38806095800048051800b018256
  | 6, 3, 5 => 0x1216c280201a019800048910140b1fc066000120381a0bc060958000480c02c1a018256000120140b1142b0198003ac3f0140b0682b6000000480502c14019400048280201a1340660001264c0502c1a0958000485d0140e020066000121b0050b44d019800048050204d018626000120140b021920198000480502c08018cc6000120151602c080198000498d02c08068136
  | 6, 3, 6 => 0x5038080ac06251800048050f0081fc066000120140b3d00609580004805198082600660007005c0e0201a019800048056540b02006600012014c50207f1098000140b0202b0198960000b0682d0bc2b0198000fc120140b021186000120148902c060958000480b1e81a0bc066000120140d0744d0198000480b10c1a0bc066000126500502c06095800048052dc0b020066
  | 6, 3, 7 => 0x120300b0201a0018000fc12014530381a60000502c0e0680009580020c0e0201a0bc0660001214c0b0682f0198000140b3882b0182560000510008068060018000480514c0e0740660003f04805100080698000480502c08019976000120140b02196019800048053dc0b01825600012014400201d0198000fc120140b021386000120142445c08019800049130900b034066
  | 6, 3, 8 => 0x123600502c060958000485401408134066000120140b0219a0198000480502c141340660001202c080bc066658000485e1680806806600012014400204f01980004805660080680660003f048050900b0958000fc120140b0217a6000eb0fc1202c1a0bd800014080684d0ac066000120140e0501a01980020c052240b020066000120140b0b82d019800014530381a018006
  | 6, 3, 9 => 0x3f0490d0140b0218000fc120140b094116000050201a130060018000fc12014080684c60000505c0b0201a0a5800048560140b01825600012014240b44d0198000140b110081fc066000dd0480502c060958000000502c140ac0650001216c0502c14019800048050201d13006600012014530384f0198002581902c3b0680660499b05c0e0201a019c000480502c081fc296
  | 6, 3, 10 => 0x3f0140b0201d0ad800048051181a018256000120140b020066798000486c0140b0203a6000120140813c4c0198003ac120140b0680660003f0480502c0850d8000480502c0867406600012014081359c01980031c0502c081fc006000050540e0201a0198000480502c520200660001202c2d0bcd601980004805038080b006600012038080bc062518000480c02c08018946
  | 6, 3, 11 => 0x1201408134d60198000140e02058068066000120140b021290198000480502c0868c066000120140e0682d0198000486c01451020066000120140b020f500d8000480b0202f68806600012014310201a0a5800048080684d0bc066000120140b021a10198000fc120140b020b960003f0480502c085fd80005c0b0201a6800660001267c0502c080198000140e0201a000256
  | 6, 3, 12 => 0x122440502ca20198000fc0502c0813c2b600005660080682b0198000001202c140bc06500012015a802c140198000140b020b10ac0660003e0140b020060018000480569c0b020066000120140b021a60198000480502014134066000120cc080684d04d8000fc120f80502c086000126940502c0801980004805038082b80660003f049a40140b0218000480502c06250e36
  | 6, 3, 13 => 0x1205c0b11c1a0198000489f0140b0200660003f0480b0201d0bd8000fc121b00502c14600012014660207f0198000480503808380066000120140b021ad0198000480502064134066000850486c0140b0198000486c0140b018256000126b00502c080198003743f0480502c2d6001ab0fc120140b021800258120640b074066000126a80b0201a0198000480502da9068256
  | 6, 3, 14 => 0x12014310207f0198000480503843068066000121b005178080198000201a1342f0ac0660003f0480502c080dd8000fc120140b1fc2560001202c082c42f0198000480511808018946000120142402c080e98001c01702c47068066000051181a0ac060958000480507c0b0b4066000120640b0ec1a0198003ac0502c1a0ac066000120143c020f50198001b05c0140b020066
  | 6, 3, 15 => 0x121581702c080198000480502c1a018b260000502c740682b019800048056c40b020846001b00480502c08019800048051fc2d134066001af0fc050380806980001415294080680660000502c084a42b0198000480502c086b8066000050381a0b42b0198000480502c1e0680660003f0480b0204f0bd8000480502c1a00c256000121b01902c08019800048050387a068066
  | 6, 4, 0 => 0x502c1a1142b0198003ac1202c1a0bc0660003f0480b0a0080698001b00502c2b0182560003f0486c0140b0b58000480502c580682560003f0480502c081898000480b0201a204066000126cc0b0201a0198006c8120140b0200660001202c280201d019800048050684d000256000120140b3882d019800258120143602c0660003f0480502c08069800048051800b0b4066
  | 6, 4, 1 => 0x1244c0502c1a00d8000480e0682d0bc066000120300b0682d019800048050f01a018256000122780c02c080198000fc120140b0341d600012014c506842095800048050201a6d8066000120140b021b5019800048193d80b0680660001202c08069b404d8000480507c0e01825600085048050900b019800048050900b018256000eb0fc120140e0698000481902c08068036
  | 6, 4, 2 => 0x1216c5a0201d019800048050905e020066000120140b068066e58000480502c086e0066000120140e0214a019800048056dc0b0200660000502c084602b019800048910640b068066000120148902c2d0198000480b1d01a0bc06600005118080ac062518000490d0140b020066000120144d01825251800048081342f3580660001202c084a42f0198000480b0a00813c066
  | 6, 4, 3 => 0x3f0140b0201a0ad8000480502c080a4a8600005100080682b019800048190f008068066000121b00b0bc060958006ec120140b02006600012014f702c2d0198000140b0202b0193860003f0485b1680806980004805020886e8066000120141a4204d0198000483302c74068136000120140b02003251800048190900b020066000120140b3d02d0198000140e0201a0186f6
  | 6, 4, 4 => 0x3f048050900b0b58000140b0217a0ac066000122440502c062518001c06c05c0b020066000120140b021bc019800000120140b074035000120146702c080198000483e0140b0200660001216c5a0204f0198000480502c1a17c256000126900502c080198000fc121500502c0860000502c4406806095800014530381a0ac0660000502ce20b42b0198000480502c1a0a4256
  | 6, 4, 5 => 0x120141702c140198000480c02c7a0680660001202c084602f019800374120140b0b4066000120cc0502c140198000490d16c5a020066001ab0480502c080198003743f048050204d6000700f80502c08019800048d80140b0b4066000c70140b068000958000480502c1a6fc06600012014086f84d019800048056f408068066000050900b0ac06095800000120140e050065
  | 6, 4, 6 => 0x120140b021c1019800048050380865806600012014e60b44d0198000486c0140b0500660001202c080bc064e1800048056540e0200660010d0140b0202b0198000140b0ac06094116000120143c020062518000480202c1a018256000120157011808019800014080684c0ac066000120140822118019800049c002c080bc066000121580502c2d0198000480531408108946
  | 6, 4, 7 => 0x1271408069c4019800048530381a0bc066000120140b075c30198000483302c080741360003f0140e0201a0018000fc1201408068886000051180e0201a0198000140b021430ac0660003f0480b0201a0bd800048400201a0bc0660001202c0d069c20198120140b0740604c257000050380807406001800048050201d22006600012014c502c140198000fc120140e0201d6
  | 6, 4, 8 => 0x120140813c880198000fc120140e0204f6000124349902c080198000480502c080a4946000120900b0bc060958000480b0217a0bc0660003f0480502c0871d80005c0b0201a000136000120140e020b10198000140b020b90ac0660000502c085fc2b0198000fc120140b0201460141702c0807406001c000480502c08069c660003f0480502c08359800048051181a0b4066
  | 6, 4, 9 => 0x12015ca02c080198000483302c0813c136000120140b0205f2518000480502c08069c960001201466068060958001c09105c0b068066000120140b020065d18000140b11008018946000127200502c080198000f80502c080ac0660480502c4f01813095c006bc0503808068066000120140b0686f0958001b0050540b020066000120140b6a41d0198000140e0204f018006
  | 6, 4, 10 => 0x120640b0207f01980001570118080ac06600012014520380801980004805178081fc0660003f0486c0140813580031c0502c080009460001216c05180080198000480502dcb0200660141702c0813c06001c000490d02c080bc0660001202c2f018250458000fc120140b02064600012014083884d0198001c0170900b02006600012014600204d019800048080684c0bc066
  | 6, 4, 11 => 0x120142402c140198000480b020b90bc0660001202c085fc2f019800049cd0140b0200660000b0201d0bc2b019800048050c41a0182560006c0140b0502b019800000120140b114065000eb048050381a0198000486c0140b5e0066000960485d0140b0198000480b021430bc0660001202c280201a0198000480573008068066000121b00502c2d0198000480502c08018626
  | 6, 4, 12 => 0x502c080dc2b0198000140b1fc2b0182560003f0480502c7f0b58003acdd0fc120140b600012014890204d0198000483e02c080bc066000120140e0212901980008c0502c1a000256000120141002c080198000480502c1d018036000051181a0b42b0198000481702c0806829600012030080684d0198000480502d36018e360003f02c080682f0ad8000480502c081d4066
  | 6, 4, 13 => 0x48050d80b0200604dc00014150900b02006600012014f70204d0198000480511c1a134066000120140b069cf0958000141502c08260066000960143b0684d0198002300503808068066000120140b0740009580004805020f41340660000b0204f0bc2b0198000480502c1a0b40360007005c0b0201a0a5800738052240b020066000960140e0204f0198000480503874068066
  | 6, 4, 14 => 0x121b00502c7a019800048540140b020066000820140e0201a019800049d30140b0200660480502c080680017dc000486c0140b10c066000120140b021d20198000486c02c140bc0660001202c087442f0198000140b0201a0ac066000120141a1340638d8000480502c08740066000124f41902c080198000486c0140e01825600005020e21342b0198000480519808018946
  | 6, 4, 15 => 0x3f0480502c252518000fc1202c080bcd6600012015d502c080198000480502d4006825600012360050204d0198000480507c0e0b4066000000140b1142b019400048050900b0b4066000830140e02114019800048af0140b0200660000b0a0080682b0198000fdd40480502c1a60003f04805090081358000480502c4f0002560006c0140b0b42b0198000140b0202b018626
  | 6, 5, 0 => 0x1af64c0502c080698000480502055134066000120143c0682d0198000485601408134066000120140b0201a7618000140b0341d0ac066000120300b020b1019800048053141a0b4426000120140b020132118000480b020370bc0660001202c7f0bc060958003741201408134066000120143102006251800440052240b020066001d704805758080698000480502c080188f6
  | 6, 5, 1 => 0x120143602c0609580004805038080193860007005c0b0207f0198000480502c087740660003f0480502c1a4218000480502c08670066000120142d134062518000140b7701a120066000120141e0381a01980020c6c0140e020066000127540b0a0080198000480b0201a76dda6000eb0fc120140b7658000486c0145302c06600012014361680801980004805314082b8426
  | 6, 5, 2 => 0x120140e0217a0198000480577808068066000120140b0682d0a58000483302c08068136000121b00b0b42f0198000480b0202f018626000000300b0201a0014000486c0140b4ec0660005b168080682b0198000140e0201a0180060001201408068880198000fc120140e0201a600096048050744d0198000480b0201a0bc066000120140e068062c98003ac3f0486c0140b6
  | 6, 5, 3 => 0x120140b388450198000480531443068426000050900b0b42b019800048050900b1e8066000127800502c1a0198000480b0341d0bc066000120142402c4301980004805021141340660001201451068060958000140b110082b80660001202c08069df0198000481902c083d4066000540140b0202b0198000480502c080684160000502c440682d019800048050900e018256
  | 6, 5, 4 => 0x120140b021e20198000480502c1a784066000050540b0207f019800000120140b0e00650003f0480507c0b02180020c120140b0500660499b0140e0201d019c00208120140b068256000121b0050204d0198000fc120140b3982d6000054e40b0201a0198000480502c080681c60001243405038080198000480503806094116000c70140b0682d0018001c0170c408068066
  | 6, 5, 5 => 0x3302c080682b04d81266c050380813c0670003f048050207f1358000140b020d60ac066000121500b0202f01980001408068880ac06600005054660201a0198000fc05038080682b6000120cc0502c081898003ac3f048050900b6000120140e020b901980004805038085fc0660000b0201a0bc2b0198000140e0201d0ac066000124340502c590198000fde30480502c086
  | 6, 5, 6 => 0x120140b068000958000480502c080b806600012014660682d0198000140b021e40ac066000120640b068060958000141502c08068136000050380813c2b019800048051781a0182560003f0480502c083898000fc120146002c086000120900b0b42f019800048050201a1340360000502c4410c1a0198003acdd0480502c066000120f805038080198000140b020140ac066
  | 6, 5, 7 => 0x12030400201a019800048051400806806600012014082604d0198000480e0201d0bc06600012798050204d0198000480c02c080740660006c014081342b0198000486c0140e05006600012244050684d0198000140b020640ac0660000502ce21142b01980031c0502c7a0680060009c0480502c08069800048057940b0200664a00502c0806806001c00214120140b068006
  | 6, 5, 8 => 0x3f0480502c083d180004805038080dc066000120140e1fc060958000480502c1a410066000052240b020060018000fc120148902c0860001202c080502f019800049e802c0806806600012014310682d0198000140b0201a79c0660000e0201a0bc0600180004808068880bc0660000c02c08068060018000fc12038080682f60003f0480c02c08069800750120140b068066
  | 6, 5, 9 => 0x1202c081902f0198000fc0502c083882b6000eb0486c0140b0198000480502c1d018e36000120140b0208b0198000140b1fc2d0ac066000120152f0684d0958120143602c080180070003f048053dc0b0218000fc120140b11c1a60003f2580502c3b069800049130640b068066000120380813c2f0198000480c02c0813c066000eb0480502dd90198000480502c06210256
  | 6, 5, 10 => 0x12038280201a01980020c05038081fc066000120145302c7f019800000120140b084065000121b0050382d019800048050380801862600012014080684d0a58000485d0140b018256000121b0081342f0198003943f0480502c086000120640b020062518000140b0682b0002560485b0140b06800095c000488c02c0d068066000120145e020062518000fc120140b068e36
  | 6, 5, 11 => 0x481902c1d019400000121740b0340650003f0480502c08155800048050380d0740660003f048560140b021800014240204d0ac066000dd0fc120140b021800049ea0140b020066000eb0fc120140b1fd80016c0511008068066000121b00502c740198000480502c4f018e360003f048d80140b0218000480502c086f8066000120140b021e9019800014440201a134066
  | 6, 5, 12 => 0x3f04805118080698000480502c1a7b40660003f258120140b075800000120140101825500012014460201d0198000480502c08069ec6000120140b0698f0958000489a02c080680660001202c7f0b42f0198000140b0ac060949460000b0202f3582b0198000fc120140b0b4946000960148902c080198001c01702c1a018256000c7014080684d001800048050201a7ac066
  | 6, 5, 13 => 0x3f0480502c08451800048540140e02006600012014460204f0198000480502c0e050066000120140b021f00198000140e0201a0ac066000eb048050900b019800048056a00b02006600012015ef02c080198000480502c087b8066000050540b020c20198000486c24c0b020066000120143602c2d01980078c120140b0200660001202c1a0bc000958000140b069080ac066
  | 6, 5, 14 => 0x120142402c74019800048051441a0b4066000dd0fc0502c080ad8000480502c2c0182560001202c2f018252518000480502c08388066000120140b0682930d800049130341a1340660003f0480502c08765800048050900e0b4066000120140b7cc1a0198120145e0201a0180070000502c08069f20018000489102c0d06806600012090081342f019800014460201a7c4066
  | 6, 5, 15 => 0x5118080742b0198000140b3982d0ac0660000502c1a63c2b095800048050744d0182560001202c1a4202f019800048050201a7d40660007005c0b020062518000486c0145303806600012015f402c0801980031c0502c082c40060003f0486c0140b0218000141502c1a018256000120144d460060958000486c01440020066
  | 7, 0, 0 => 0x480502c083d0066000120151702c1a018257000dd0fc120140b02006700012015510900b0200670001205c0b0201a0bc067000120cc0b0201a0bc06700000048052240b0200660003f0480502df70201a7000120140b0201a7d80670003f0480502c0834c1a7000120140b02006000947000000480e0201a0bc066000000480c02c08068066000120140b0682d018e370001244c050900b020067001100480502c1a0b4067
  | 7, 0, 1 => 0x48d80140b020066000000fc120142402c086000120140b0201a7e0067000050900b0201a0ac06700096049130140b068067000121b00502c08050067000000480502c1a018e36000000140b020e20ac066000120142402d2f020067000123140b0201a0bc067000c70480502c1a0b4067000121b00b0201a0bc067000960481902c0806806700000048053dc0b020066000000480502c47068066000002580502c3b068066
  | 7, 0, 2 => 0x1264c0502c0806806700012014080684d018137000700480502c1a018257000120900b0201a0bc067000121b00502c080b4067000c70480502c7a0680670000004805118080680660003f0486c0140b02006700000258120140b074066000127e40502c08068067001630480502c08068067000120140b3a41a018257000000480502c2d01894600000048560140b020066000960480502c0801894700000374120140b020066
  | 7, 0, 3 => 0x120140b0682d018007000120140b0682b0182570000502c0e0201a018007000120140b0201a22006700110048050201a1340670003f0480502c0e0201a7000120140b4bc081fc06700012014f602c1a0b4067000120140b03808074067000000486c0140b020066001fb0480502c08068067000127e80502c08068067000830480502c080680670003f0480502c080341a7000120140b0682d0bc0670001244c0502c081fc067
  | 7, 0, 4 => 0x830140b0201a0ac06700012014c503808068067000120140b1681a018257000121b00503808068067000c7048050201a134067000120141703808068067000700480502c08018947000000480502c08068036000120cc0503808068067000120140b0380813c067000120142402c080b4067000000fc120140b0207f60003f048050900b02006700000014460201a0ac066000120140b021fc06806700000048050684d018256
  | 7, 0, 5 => 0x120140b0201a7c806700000048050204d018946000120140b0202b018947000700481702c0806806700000048050f008068066000000480531408068426000120140b0201a70c067000960480502c1a0b406700012015b102c08068067000000480507c0e0200660480502c080680604c25800000048050900b020066000001b00502c080ac06600000048910140b0680660001216c6c0140b020067000121b00502c08134067
  | 7, 0, 6 => 0x1216c050900b020067001840480502c0806806700012014080684d0bc067000000140b11008068066000120140b16808018947000120142403808068067000000480502c08068296000120140b021fd068067000000486c02c080bc066000c70480502c082c4067000830480b0201a0bc067000000480502d2f06825600012014080ec1a134067000120140b6a4080680670000502df70201a0ac0670000502c0834c1a0ac067
  | 7, 0, 7 => 0x120140b0201d018137000120140b3a41a0b4067000120140b0201a00025700012014f60201a1340670003f0480502c08068427000120141502c080680670001202df70201a0bc067000120140b0201a708067000120140b0201a018037000127fc0502c08068067001fe0480502c08068067000120140b0201d0184270001202c0834c1a0bc0670000031c0502c080680060003f0480502c081fc067000000142402c080ac066
  | 7, 0, 8 => 0x120140b0204f01813700012014c50201a018427000000482402c080bc066000120140b02203068067000700480502c1a0b4067000120140b80808068067000120149302c08068067000120140b0201a4c806700000048053d8d3068066002010480502c08068067000120140b020580680670003f0480502c080681370001244c0502c1a018257000120160002c08068067000120140b0204f01842700012014080684d018007
  | 7, 0, 9 => 0x120140b0201a018847000120140b0682d0ac0670000502c0e0201a0ac067000120140b0201a01829700096048050201a13406700000048050c408068066000000fc120140b0682560003f440120140b0201a7000000480502c1d018256000120140b4bc1a018257000120140b0201a3480670000502c080341a0ac06700012014080684d01a0470001202c080682f424067000000480519808068066000000491302c0d068066
  | 7, 0, 10 => 0x1202c080341a0bc067000c70140b0201a0180070003f31c120140b0201a7000c70480510008068067001840480b0201a0bc067000000140b0207f0ac06600012014242240b0200670001216c0502c081fc067000123840502c08068067000c70480502c08074067000000480502c4f0182560001244c0502c08018947001af0fc120140b0201a7000120140b0207f134067000120140b0201a0185f700000048050682d134066
  | 7, 0, 11 => 0x3f0480502c080ec1a7000121b0053140b020067000000480b0207f0bc066002070480502c08068067000000fc120140b020946000120140b81808068067000121b00505c0b0200670001202c0e0201a0bc067000121b0330140b020067000120140b4bc08018947000ee0480502c08068067000120140b0682d814067000120140b1681a0b4067000c70480502c0813c067000000486c0140e020066000830480503808068067
  | 7, 0, 12 => 0x122440505c0b068067000120140b0202c06806700000048050900e02006600070048050201a1340670003f0480502c080682f70003f0480502c1a018257000120140b0201d0bc067000120140b0201a018137001ce0480502c0806806700000048050d80b020066000120140b0201a5ec06700012014083a41a134067000120140b0201a0186f7000000480502c08398066000000480502cf1020066000120140e7dc08068067
  | 7, 0, 13 => 0x3f0480502c08068007000120144602c0806806700012014243140b020067000120140b0201a019cf70000502c080682b018427000121b0050900b020067000120140b0201d018007000128200502c08068067000120140b488080680670003f048053d80b0201a700012014170900b020067000120140b0204f0bc06700012014f602c08074067000120cc050900b020067000000480514408068066000120cc0502c08260067
  | 7, 0, 14 => 0x120140b50008068067001d70fc120140b0201a7001af0480502c08068067000120140b0204f0180070000502c080682b0181370001244c0502c1a0b4067000120160a02c08068067000120140b0a00806806700012014080684d82406700012014080684d0ac06700012014f602c0813c06700012014d502c0806806700000214120140b068066000000480502c1a018256000120140b0201a018e37000120140b0201a418067
  | 7, 0, 15 => 0x120140b0201a76c067000120140b0684d0182570003f258120140b0201a7000120160b02c080680670001216c0516808068067000120140b4bc1a0b4067000053140b11008068067000960480502c08074067000123a00502c080680670001202c080682f018427000000481902c08068066000120140e0200d068067000000480517808068066000120140b0201a380067000c70480502c080680670003f0480502c08018947
  | 7, 1, 0 => 0x120cc0502c081fc067000000480502c4f0b4066000000480502c08018846000122300502c080680670000004805038081fc066000960480502c0813c0670480505c0b038080680680003f0480502c084f01a7000120140b0201a01a0c70001202c080682f018137000000140b0682b018256000000fc120140b0682d60001216c0502c1a018257000051180b0201a0ac067001100140b0201a0ac067000000480502c1d0b4066
  | 7, 1, 1 => 0x3f0480502dd60201a700012014f602c080dc06700012014080684d018257000120140b0201a60c067000830480502c08450067000120140b0201a0bc0670020d0480502c08068067001100480b0201a0bc067000000485d0140b020066000e80140b0201a0ac06700012014c502c081fc067000120cc0519808068067000820480502c08068067000120149902c08068067000c70140b0201a0ac067000120141702c081fc067
  | 7, 1, 2 => 0x700480502c08074067000120140b0201a838067000120140b0201a0180070000502c080ec1a0ac067000c70480b0201a0bc067000124cc0502c080680670003f0480502c083a41a700012014f602c08068067000000140b0202b0189460001216c0502c08018947000001c01702c08068066000830486c0140b020067000230480502c08068067000120140b0204d018947000120cc0502c08068137000000480b0682f018256
  | 7, 1, 3 => 0x480b0202f018946000700480502c0813c067000120140b0201a01a0470000502c080682f0ac0670003f0480502c1a0b4067001d70480502c080680670001202c08069db0bc067000120154602c08068067000120140b0201a01a107000121b00502df7020067000120160f02c08068067000121b00502c0834c0670001244c050201a134067000000480502c140680660003f1c0120140b0201a7000122440502c08068067
  | 7, 1, 4 => 0x480502c1a0b4066000000fc12014080684d60000502c080682b0180070003f0480502c080682b70485b0140b0201a018008000960480502c0806806700000048050201d134066000120140b0201d0ac067000000480502d5b020066000053d80b0201a0ac06700083048050900b020067000120152f0201a134067000000141502c0806806600000048050204d4600660001202c080ec1a0bc067000000480502c080b0066
  | 7, 1, 5 => 0x120152203808068067000120140b0201a63c067000123d80b0201a0bc067000000480502c08380066000120140b0201a3b40670003f0480502c5a0201a7000120142402df7020067000120140b168080740670000502c080682b7c4067000120140b0202f35806700000048050204f134066000120151702c08068067000120140b0204f0ac0670001202c080682f60c06700000048053540b020066000120140e0201a018137
  | 7, 1, 6 => 0x121b00502c1a01825700012015b10900b020067000120141702c1a018257000000140b0682d0ac066000120cc0502c1a0182570001216c0502c1a0b4067000000480502c7a068066000121b00502c08034067000000480502c43068066000120140b0682d134067000960140b0201a0ac06700000048050381a018256000120140b0201a4a4067000120140b1680813c0670011004805038080680670001202c080682f018007
  | 7, 1, 7 => 0x128440502c08068067000000480b0682d0bc06600012014080682d1340670003f048050201a13406700012014f602c0d068067000960480b0201a0bc0670000502c080698f0ac067000003ac3f0480502c1a60003f0480502c08068257000700480502c08068067000830480502c081fc067000121b00502c0e0200670000020c0503808068066000000480514c0b06806600012014c502c1a018257000c70480503808068067
  | 7, 1, 8 => 0x120140e0201a0bc067000120140c02c08068067000700140b0201a0ac06700012014c502c08018947000120142402c1a01825700000048050201a1340660003f049130140b0201a7000120140b0201a0ac0670001244c0502c080740670001202c5a0201a0181370000502c083a41a0ac067000120141702c08018947000120cc0502c08018947000120142402c08034067000120140e0203b068067000000480503808018946
  | 7, 1, 9 => 0x120140e0201a018007000ee0486c0140b020067000c70480c02c08068067000000fc120140b0201d600012014f6038080680670001284c0502c080680670001202c083a41a0bc067000120140b021430680670003f0480502d2f0201a7000120140b42808068067000120140b4bc08074067000124340502c080680670001244c0502c0813c067002120480502c08068067000123846c0140b02006700000000120140b050065
  | 7, 1, 10 => 0x502c5a0201a0ac067000120140b4bc085fc067000127e40502c1a018257000121b00502c14068067000128500502c08068067000120142402c08018847000120145e02c08068067000121b00502c08018427000000fc120140b0204f60480505c0b0201a01800800000014080684d0ac0660001216c050201a134067000700480b0201a0bc067000eb0fc120140b068067000120f80502c08068067000120140b4bc0813c067
  | 7, 1, 11 => 0x120141702c1a0b4067000120cc0502c1a0b4067000000480502c74068066000128540502c08068067000000480502c084a4066000120140b038081fc06700000048050381a0b40660001202c080682f71006700000048080684d0bc0660001202c080682f0ac067000960480503808068067000330141502c080680670003f048055880b0201a7000003ac120140b068066000121b00502c08018137000700480502c08190067
  | 7, 1, 12 => 0x502c080682b0182570003f0480502c080682d7000126340502c0806806700012014c502c082b8067000120140b0201a018fc70003f0480502c080740670001244c0502c0806806700012014c502c1a0b4067000000486c0140b0182560001202c5a0201a0bc067000121b00502c1a0b4067000120140b0201a0186270001202d0a0201a0bc067001100486c0140b020067000830480502c1a0182570017d0480502c08068067
  | 7, 1, 13 => 0xfc120140b0201a6000000480510008068066000000480502c08019386000120140e020e9068067000120140b4bc08068067000120140b3a41a4200670003f0480502c0813c067002180480502c08068067000121b00502c08380067000c70486c0140b020067002170480502c08068067000120140b858080680670006a0480502c08068067000120142402c08018137001ce048050900b020067000120155102c08068067
  | 7, 1, 14 => 0x121b00502c080ec06700000048050900b018256000000480502c085e80660000502c080682b018fc7000120142402c1a0b4067000120140b0201a448067001130140b0201a0ac0670007004805038080680670001202c080682f018257000120147802c0806806700110048050900b020067000120140b0200600034700012014c502c43068067000121500502c08068067000000480514c0e068066000830480502c08018947
  | 7, 1, 15 => 0x1244c0b0201a0bc067000000480502c082e40660003f0485b0140b0201a7000000140b0201d0ac0660001216c0502c08074067000121b00502c080bc0670003f0480502c080684d7000120156202c08068067000120140b0207f018427000000480502c0850c066000120140b0201d1340670000502d2f0201a0ac067000c7048050900b020067000000490d0140b020066000000480502c0609411600000048050201a130066
  | 7, 2, 0 => 0x120142402c080ec067000121b0050201a134067000120140b0201a680067000124cc6c0140b020067000120140b02219068067000000140b0204f0ac0660001216c0502c0813c067000121b0053d80b020067000120140b0682d7e006700012014170201a134067000120140b0207f018137000120cc050201a134067000120140b0204f134067000000483e0140b020066000120140e0201a0ac067000000fc0502c080682b6
  | 7, 2, 1 => 0x480502c7f018256000120142402c080bc067000000fc1202c080682f6000120140b0201a39c067000120140b0381a01825700012014242640b0200670003f0480502c08068067000000480b0201d0bc066000000486c0140b050066000120161b02c080680670001216c053140806806700012014080684d868067000124345b0140b0200670001202d2f0201a0bc06700012014c50201a134067000121b00502c08018007
  | 7, 2, 2 => 0x120142402c0801800700012014240201a134067000000486c0140b0b4066000000480502c0801862600012015c502c08068067000c70480502c081fc06700012014f60900b020067000960486c0140b020067000830480502c1a0b4067000700480502c47068067000120140b0201a01a1d7000120140b020e20ac0670021c0480502c08068067000960480502c3b0680670001244c0502c0d068067000000480b0204f0bc066
  | 7, 2, 3 => 0x485b16808068066000120cc0502c740680670001266c0502c08068067000120140b77008068067000120145302c080680670001205c0b0200d06806700096048053d80b068067000960480502c08068037000120140b038080189470000502c080682d0ac067000000480502c0d0740660000502c080682b39c067000120140b0201a6d00670003f0140b0201a0ac067000120140e0201a018257000000480b0a008068066
  | 7, 2, 4 => 0x121b00502cbd020067000120140b06806108257000120140b0682d70c067000120140b0207f0bc067000121b00502c083a406700096048050f00806806700000048050900b0b40660001202c080682d0bc067000dd0fc120140b0201a700000048540140b0200660003f0480b0201a0bc06700096048050900b0200670001244c0503808068067000000140b0201a0ac0660001216c0502c08068067000eb0fc120140b0201a7
  | 7, 2, 5 => 0x120140b0207f018007000120cc0502c080740670000502c080684d0ac067000127140b0201a0bc067000120140b0680604c257000000140e0201a01800600000048050201a220066000000fc120140e0201a600012014460201a0ac0670000502ddc0201a0ac067000000480b0201a0bc06600012014f602c081fc067000000480503808074066000700486c0140b020067000120140e4bc08068067000120141f02c08068067
  | 7, 2, 6 => 0x120140b0201a019da70003f048053140b0201a70003f0486c0140b0201a700012014c502c080740670021e0480502c0806806700000048050380813c066001100480514408068067000120140b020e2068067000120142402c084a40670000505c0b0201a0180070003f0480505c0b0201a70003f048330140b0201a70005b0140b0201a0ac067000000480502c08050066000000483302c08068136000120141702c08074067
  | 7, 2, 7 => 0x120148902c0806806700012014080684d2200670001202c080684d0bc06700012014c502c0813c067000120140b020061089470021f0480502c08068067001100480502c1a018257000000486c014081340660000502c080682b120067000120140b0201a000137000121b00502c080ac067000120142402c083a4067000120141702c0813c067000120145e0201a01813700083048050201a134067000120cc0502c0813c067
  | 7, 2, 8 => 0x480502c1a000256000120141902c080680670000502c083881a0ac067000120140b02220068067000c70480502c1a018257000121b00502c5a020067000000480502c7f0b406600012015f70201a134067000120140b0200604c947000960480502c081fc067000120140b0201a548067000124346c0140b0200670000002c080682f0ac0660001216c0b0201a0bc06700070048050900b020067000120140b0381a0b4067
  | 7, 2, 9 => 0x480502c06094946000000480b0202f3580660001205c0b0201a018137000120cc0b0201a018137000c70480502c08068007000120140e0201a0b4067000120140b02221068067000000480509008134066000120142402c080ac0670003f0480503808068067000dd0480502c08068067000700480502c08068297000121b03e0140b020067000120140b11008068067000eb0480502c080680670003f048050900b0201a7
  | 7, 2, 10 => 0x3743f0480502c086000120140b0201a5b8067000120140b0201a0f4067000700480502c081fc067000120141702c08068067000120cc0502c08068067000120140b0682f018257000120142402c082e40670000004805038080680660480502c0806806000138000c70480502c080189470001202c080682f019da7000121b00502c08018257000000480502c1a42006600012434050900b0200670001244c0502c08154067
  | 7, 2, 11 => 0x120140b0682d018427000320480502c08068067000000480502ce60b40660001244c6c0140b0200670001202c088801a0bc067000960480502c083d4067001630fc120140b0201a700012014f602c1a018257000120140b0201a868067000121b00502c08018627000120140b0202c01813700012014c502c0806806700012014080341a134067000230480502c1a018257000700141702c08068067000120156502c08068067
  | 7, 2, 12 => 0x121b00502d2f020067000830480502c08074067000330140b0201a0ac06700000048050207f134066000120140b0207f0ac067000120140b0682d018137000000140e0201a0ac0660003f049930140b0201a70001216c050380806806700070048050c408068067000120142402c080182570001266c0503808068067000120145303808068067000000480507c0b020066000120140b06806000257000123140b0a008068067
  | 7, 2, 13 => 0x960480502c1a01825700012014f602c08018947000120140b168081fc067000830480502c0813c067000120141f03808068067000120162202c08068067000053140b0201a0ac067000000fc121b00502c086000124a00502c080680670006c0140b0201a0ac067000121500505c0b020067000000480502c0838806600000048051800b0200660003f20c120140b0201a7000120140b0202f0189470000505c0b0201a0ac067
  | 8, 0, 0 => 0x480502c080682f019c120140b0203b068067000120140b020062518c70480502c08068067000120140b068060959100480502c080680670480502c080680604dc120140b0201a018427000120140b0207f0198120140b038080680670480502c080341a019c00048050900b0200660480502df70201a019c120140b020d3068067000121b00502c080198830480502c08068067
  | 8, 0, 1 => 0xfc120140b0201a019c000480502c0813c0660003f0480502c080698000480502c080740660480502d2f0201a019c1244c0502c080680670480502c0806806095c120140b1680806806700012014080684d0198120140b0201a0ac0671c0120140b0201a019c120140b020e9068067000120140b0682d0198960480502c080680670480502c0806806001c12014f602c08068067
  | 8, 0, 2 => 0x48050900b0201a019c12014c502c080680670486c0140b0201a019c120141702c08068067048330140b0201a019c0004805038080680660001202c080682f0198000140b0201a0ac0660485b0140b0201a019c120140b0201a134067000120140b0201a0198120140b0201a0b4067
  | 9, 0, 0 => 0x480502c08068066
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc3007f803fffffe00000000ff007f803fc00000001fe00ff00f38000000000001fe000000f0ff007fbf3fc0000000000
  | 0, 1 => 0x7fe040000000001fe0000000078003cc03fc01fe000000f0fc007fbf000030de181c2000000007f8038003cfe1e1f3
  | 0, 2 => 0x7f80000000001e181f3ff00007f8000000030de181f300ff000000003fc0001ffff000000c3000000000000181ff00
  | 0, 3 => 0x1ccccb667ff2b8003ce01fe000000c3606070bfc000000000000ff00007f80073332d9999ca0000007f803cc00030c000000
  | 0, 4 => 0xf0ff000000000030c01fe00e000f3800000073f3fd99fffeff00f3ffffc00700001fe00000000c3606070803fc00000000
  | 0, 5 => 0xff00ff807fc007c00019f9f001fff0c078783073ff2d9999ca00ffff80003fc73fc00000000ffff00000000003fc000000fc
  | 0, 6 => 0xc0cb606672803c3fd81fffe0000c37fffffc700000000000ffffffff803fffc03ffffffff00f000007fbf383fc31e1e10c
  | 0, 7 => 0x7fffffc700001ff9900ffffff807fffc0003c001fef0e00000787840073fffc0000000000f30000003fffcf21e7e0c
  | 0, 8 => 0xe0000078787cc03fffe01feff0000f3e0607cffc000001fe00e000f380783c003c3f0000000ffffcb000000003c3f001fe00
  | 0, 9 => 0x1c00006666400700001ffff00ff0f03ff8040ffffffffe01ffffff3c800000073f3fd9800fe00ffffe0607fc0003ce0000f3
  | 0, 10 => 0xc378003cc73fc01ff99ff00ccc3666072873332dff99cae000f3f87ffcc73332c01fe0000c0c8007fb2000000001fe00
  | 0, 11 => 0xfffc000000003fff001fefc00ffc37fe07fffc0001ff990000fffc7fffbfc03c0000000fc0000f378787cffc0001e1e100
  | 0, 12 => 0x1c00007f8000003c3f00000fc1f0ff007f83c07330019999ca00f0fc00663f073ff2c0000000000f3e0787cc73f3fc01fefc
  | 0, 13 => 0xfff0fc0000000000001ffff001c00007fe640073ff2dff99ffff00c30000003fc0001fffff31cfffc000000003fffc000000
  | 0, 14 => 0xffff807fffc03fc000000001c000066664038003cfe000f3ff000000000038003cffe0000ff00ff807fffffffc01ffffff
  | 0, 15 => 0xe3333499998d78003ce1e1e0cfff00380007f000030d8181f30000c37fe07cf8003cfe1e100e000f38078003800001e1ff00
  | 1, 0 => 0xff000000003fc0003c001fe001fff0c7fffffc73f3fc000000fff0fc7fffff003ffffffffffffffff807fc3070000199ff00
  | 1, 1 => 0xffc3000000070000001fe001c00007fff803800001ffe100e3ffff8019bfc0003ffffffff1c0000667fc03fc0001fe0100
  | 1, 2 => 0xffff007fbf3fc03cffffff300ff00007fc0073332c00000000cc007f8032800030de199f3e000f3fff87cc00030001fef0
  | 1, 3 => 0x1cff007fffffc73ff2dff99ca0000c3787ffcc03fc31ffffff1cf0fc7fffff003fc019800fe00fc0066003f873332d9800ca
  | 1, 4 => 0xf0fc7f8040ffc03fffe00ff000000000000003c32001fefc0000f3f8607cc00030d9981c20000c378787cc73c321ff99fc
  | 1, 5 => 0x1cffcb7fe640073332c0198c8e3ffff80003fffffc0001ffff0000f360787cbfc3c03fe01031cffcb0000000733000000000
  | 1, 6 => 0x1cffff007fbf38003ce0000001cff007f803fc73ff2c0198fc00ffffffffc038003ce0000001ccccb666640000030d8181f2
  | 1, 7 => 0xf3800000000030dff81c200f0c800663f000030dffffff0000ffff800038c0003ffffff0000f360787cbfffc307e7e0c
  | 1, 8 => 0xffffffffffc000003ce0000f3ffffff807fbf00003cf8181c2e0000000000007000019800000000c37fe67fc00000de001f3
  | 1, 9 => 0x1c0000666640003c3f001fffc1f000c7807bcc700000000000ff003c801f800003c0e01fe031cffff7f803fc00030de1e1f3
  | 1, 10 => 0xff00007fff80070032c0199001cfccb66667f873fc019999000000f000783c07c3c001e00001cccfbe6667efff33ee000000
  | 1, 11 => 0xff00f3807fc0070032d9999001ccccb7fffffc73ff2d9f99cee0ffff80000007003cd99fff2e000f3f8607cc73ff2dfe00ff
  | 1, 12 => 0xff0000003fc7fff3d9f9fce1cfcff7fffffc000001ffffff1fff0c000000073ffff9999ffffffffffe67ff8c00d2006600
  | 1, 13 => 0x1cccff667ff2bffff2dffffff00ff0c00000338cccd2006634e000f3ffffffc73ff2dffffffffffffe66672803fffffe00ff
  | 1, 14 => 0x1cf0fc667fff383c3ffe1ffff1c00c3666670b8c00006666001ccccb7e7e7effc300dfe01021ccccb7e667effc3c0ffe0003
  | 1, 15 => 0x1ccccb66667fffc030dfffff31cffcb66667fc03fffe00000000ff007f803f38003ffe1fff3e3f3fc807fbf003f3cd99e1fe
  | 2, 0 => 0x1c0c03000000003fc019800ca00ffff7fffffc7ffc301e000ce3303419998d003fc01fe00ca0000c3607870b8c00d2666635
  | 2, 1 => 0x7ffffcc73332c0000001cffff7fffffc03fffe0000fc1ccccb000032bfc03ffe1fff3e000f380784038003cf8181c2
  | 2, 2 => 0xe0f0ff807fbf073fffd99fffe000000007fbf07303219999c8e0fff3fff87fc003c0e0000031cfcff7fffffbff332dffffca
  | 2, 3 => 0x1cccffe66672b8c00000000001cffffffe67ff8c03cfe7e7f31c000066667287f332d9f9fca1cffffe66672870300d980102
  | 2, 4 => 0xff00ff807f80003fc01e000ff0000fc007f80073ff2dffffffff00ffffffc0ffffffe01fe00e3333499998038c0c03fe0103
  | 2, 5 => 0xfffffff8787cf83c3f261fefdff0f03ff804038003cfffe1ffe30034807fc0070030c000000e303009980004000001fffe00
  | 2, 6 => 0x1fff0c07878007fff3d9999cae3333498180c47ffc301ffe0cfcfffbfffe7fffc000e000100e30000800000073332d9f9fce
  | 2, 7 => 0x1cfccb000000073f3fdf9ffff1ccccb7fe67ec000001e1e1f3e300f7f879fcc73fffe0000ffff0000667fc038cccd2000000
  | 2, 8 => 0xe000f3fff87cffffffffe00001ccccb7f8000073ff2df999fb1cfcff666672873f33d999fcee3f0fc19ffbf3fffffe0000fc
  | 2, 9 => 0x1fff0c000783073332dffffca1cf0fc666640073332dff99ffe30300800000000030d8199c2ff00007fffc03fffff0000000
  | 2, 10 => 0x1cfcff66667f87003fc01ff000000007f8000380ccc2666035e000f3f87fffffc0001999900fcfcfffe7ffff8c0cd2666601
  | 2, 11 => 0xe000fff8787cf8cccd2660035e000f3e0787cb8003cfe1e1f31cccfb667e7e873332c00000000fffc007fbff800001ffff00
  | 2, 12 => 0x1fcccf6667f287ffc301e000cfff0fc007fbf3fc0001ffe10000ff007fffffc000001fe00ff1ccccb667fff803c3fe01feff
  | 2, 13 => 0xff007f807fc0000001e1e0c00f0ff807fbf3fc0001e1ff0000ffc3606070803fc01fe00f300ffffff807fc03fff001fefc
  | 2, 14 => 0x1c0000006600073332c0198001cfccb00003f07fff3c00000000ff0c7f803ffffffffe181f3e3ff007f99bfc73ffff99ffff
  | 2, 15 => 0x1ccccb606070873ff3d9999ceffff007fffc03fc0001ffff030000007f8040f8000c2606031e000f3f9f9fdc73fc201e180c
  | 3, 0 => 0xe3f0fc807fbf073032c0199c81cff000000003fc03ffffff00ff0000007fc0003ffcdffe1ffe3003480000038003ce0000f3
  | 3, 1 => 0xffffff80003ff83fcc3fe60ffffff007f803fc70030dff99f3e000f3f8787fc73332d9999ca1cffff800000380030de1e1f3
  | 3, 2 => 0x1cf0fc00000038cccd26600350000c3607ff0803ff0dfe00ff0000007fffc038c03fe00660000f0c360607fb8003ce01e100
  | 3, 3 => 0x1cfccb7fe67f87000000000001ccccb667ff28703c0dfe010300ff007fffbff8c00c26666311c00cb000000003fffe01fefc
  | 3, 4 => 0x1cf00066667f073ff2de181f31cffff7fffbfc700001ffff001cffff666672873332c019900e3ffff99803fc0003fe000000
  | 3, 5 => 0xff00007fffffc7f3f2d9f99cae30000001980073ffedfff9ff1c00007fffffc03c001fe00ffff00f3f8787cc03c3fde1ffff
  | 3, 6 => 0x1c00006666403fc000ffe01031cfcff60787c800000001ff0000cc007f803ef8c0c03ffffffffffffe67fff873ffffffffff
  | 3, 7 => 0x1fff0c0606020733f2dff99cb00f0fc007fbf38c0c02666635e30034ffffffc700001980100e000f3800000073332dff99cb
  | 3, 8 => 0xc378787cffffffe00000cfff0ff807fff00003f001fe0000ff0007800307c0030001e00e30f03998000c73c3fc01fffc
  | 3, 9 => 0xffcccb0000003fff3fdfffffee3ff34ff803fc03c3f001feff1c0000007f80073f00199fffefff0ff800000073fff1ffffff
  | 3, 10 => 0xf0fc7fffffc00000001fefc1cffcb66667fb8003cffffff31cffff7fe67fffc3c027e00011c00cb606670803c3fd8181c2
  | 3, 11 => 0xff00ff807fc0003cff201fefde3330019998d783ffffe1e1ffffffff807fc03fc03fe0000000000c3666672bfffffe000000
  | 3, 12 => 0xffff80003fc73fc0dfe01ff1cfcff667fc0003332d8181ca1ccccb7ffff2b8cccd20066351fff0c00078338003cffffff3
  | 3, 13 => 0x1cfccb7e667fc733f2f9999cb1fff000787833ffffce000000ff0003ff8040f8ffc03fe00ffe0303498198d403fc01fe00ff
  | 3, 14 => 0xfcccfbfe7e7ec000000666635ff0f007f8040c03c32de199ffe000f3f87ffcc0000000000ff00f0fc00003f38c0000660000
  | 3, 15 => 0xffffffffffbfffffffffffff300ff0078003cfff332d9999caff00f07ffffc3ffffffffe1ffe0fff3ff803fc7c00001e1e00
  | 4, 0 => 0xfff0fc7fffc03fffffff9f9fb00f00c0007833fc3c0e000000fffffff8003cf83c3ffe1e1f3fffffffffff2803c001e000ff
  | 4, 1 => 0xe0f0fc787fff000ccd2000035fff0ffffffffc000000000000fffffff87fffc03c3f1e1feffe00003f80040f83ffffffffff
  | 4, 2 => 0xffffffffffff383ffcfe1e1f300fffc7f803fc03c3f1fffefce0ff007ff87fffffff1ffffff00fff07ff83ff83c3fe000000
  | 4, 3 => 0xfffff3fffffffffffffffffffe0fff38000003ffc001fffffce0f0f3f8787fc003c01fe0003ffffff80783c3ff33effffffb
  | 4, 4 => 0x3c001fe00fcfffffff878403ff33ff99ffca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xedf5fffafffffffffff5555a392ff51ffaabfdb682b9abff5cffffffd55568e4bfd47feaaff6df4ff6affffbfeaab9555500
  | 0, 1 => 0xb6aa827fead712682b0abfe5c805551f8283ce4bfd47feaaff49f0fc2affbf291574fe1a1f3ffaaae7fffd739157cfe1e1f3
  | 0, 2 => 0x92aa007faa97291574fe1a1f3ffaaae7fffd7291574fe1a1f392ff51d50028ffeaab9ffff5c2444c34040609b682b9abff5c
  | 0, 3 => 0x7decef6efff7bb7d7ffebffff2444c3606070bffffff5555a3dbfffdffffbfcf3332d9999ca92ff51ffaabfe91574f4101a3
  | 0, 4 => 0x6df4ff4055689b793bdabffdee455f3d05068df7f3fdbbfffeffffffffffffffeaab9ffff5ca455d3f06078f6ffff7fffeff
  | 0, 5 => 0x6d00ae0055400feaa399f9f4c1baa0c0787832fbff6fdd99eb005551800028fffffff5555a3ffffffd55568e4bfd47feaaff
  | 0, 6 => 0x2cc4cb6266729b7d3fdabfffea455d3faeaffcf22229111100ffffffffffffdb402b8abff5c49f0fc2affbf3900289e1e150
  | 0, 7 => 0x2aaa972faaa29ffbb5c6d55ff805568d27c3f0abfefce400a27878543ffffff5555a3e455f3d05068d6ea8b01e5e0c
  | 0, 8 => 0xe455f3f8787cd27d7f6abfeff2455d3e06078ffeaab9ffff5ce455f3f8787cd27c3f00154a0ffffffd55568d27c3f0abfefc
  | 0, 9 => 0x3c888a6666523feaab9ffff5cb60f03d50040ed97d4f5401a35baa2c0515001f7f3fdbbfffe2455d3e06078c0155460000a3
  | 0, 10 => 0xa455d3f8687cefbff6fffbbff34ccc3666272afbbb2dffbbdeedf5fffaffffdf7b3bdbbffde49e0ec2affb736eaab1fffe5c
  | 0, 11 => 0xdbfffdd55528f6ffff7fffeffb6ffd3ffeaffffeaab9ffff5cdbfffdffffbfc03c140aaaafce455f3f8787cffeaab9f5f550
  | 0, 12 => 0xbeaa8a7feed7127c3f0abfefc525af02d783c0f3332d9999ca49f0fc2affbf2fbff6f5511a36455f3e8787cdf7f3fdbbfffe
  | 0, 13 => 0xfffafe5555683feaab9ffff5cffaaae7fffd72fbff6fffbbffffffffd55568fffffffffffffffffffd55568fffffff5555a3
  | 0, 14 => 0x5551800028e4bfd47feaaffbeaa8a77665239157cfe1e1f3ffaaae7fffd73dbffcfffebff6d00ae0055403ffffffffffff
  | 0, 15 => 0xc3333499998d79157cf4b4baf24f0522aaaff091574f8181e3b6ffd3ffeafff9157cfe1e1f3e455f3f8787cfb682b9ebff5c
  | 1, 0 => 0xffaaae555540127c3f0abfefc1baa0c2faf971f7f3fd1155a2fffafe7fffff0015546aaaaff6d00ae0055403feaab9ffff5c
  | 1, 1 => 0xb6ffd3d54068ffeaab9ffff5cffaaae7fffd73daaa89ffeb5c415575801128c000000aaaa5c7da8ae6effd72d82809540100
  | 1, 2 => 0xfffffffffffffffffffffffff92ff51d50028cf3332d11118292ee417faab7ab3d76febbbfff6fff3fffaffd27c3f0abfefc
  | 1, 3 => 0xffffffffffffefbff6fffbbffedf5fffaffffc000000aaaa5cfffafe7fffff24bfd47feaaff10fc516eaabf8f3332d9999ca
  | 1, 4 => 0x49f0fc0055281b402b8abff5c49a0ac2aff97127c3f0abfefca455d3f8687ccd3330d9989cae455f3f8787cefbeb69ffbbfc
  | 1, 5 => 0xbeffdbffeeffcf3332d9999ca005551800028db557fe0155a3e455f3f8787ce482c02540001ffffffd55568cf3332d111182
  | 1, 6 => 0xfffffffffffffffffff5555a3beffdbffeeffefbff6fffbbff005551aaaabffb7d7ff4155a33ccccb666672a91574fe1a1f3
  | 1, 7 => 0x2455d3c04068edbbb0dffabde08f0d82aeebf091130dababde92aa007faa970000000aaaa5c6454f368787cb6ea8b07e7e1c
  | 1, 8 => 0xffffffffffffc91574f0101a3ffffffffffffc91574f8181e3e455f3d05068cf22229999948a455d3faeaffe91554fe0a1f3
  | 1, 9 => 0x7da8ae667752127c3f0abfefc89555df82d3cefaaa2955110049002c00150012696b6abfe5fffffffffffffe91574fe1a1f3
  | 1, 10 => 0xffaaae7fffd70b002280111003cfcdb6eeeffafbff6fdd99eb4050f028783c04828001400003cdddbe6667afffffff5555a3
  | 1, 11 => 0x6d00ae0055400f222299999483ccccb6eeef78fbbb2d9f9bceffffffd55568df7f3fdbbfffee455f3f8787cefbff6fffbbff
  | 1, 12 => 0x5551800028cffbb3d9f9fce7dfcff6effff8000000aaaa5c1baa0c0505000f3776f9999ebffffffffffffd040090004400
  | 1, 13 => 0x7dccef667772bffffffffffff00000000000030cccd2666635e455f3fafaffefbff6fffbbfffffffff7777ae4bfd47feaaff
  | 1, 14 => 0x7df8fe6effff3b7d7ffebffff3ccccb666672b0c88906666143ccccb6e6e76ad8380d540102bcdddbfe6e7eed83c0f540103
  | 1, 15 => 0x3ccccb666672bffffffffffff3cdddbe6667ac0155460000a392ff51ffaabffb557ffe1f5f3cbf3fcbbffbf5d3f3cdbbebfe
  | 2, 0 => 0x340c03440040a4bfd47dc88ebffffffffffffc482800140000c3323419998d24bfd47feaaff6444e36878749040090226614
  | 2, 1 => 0x2aaa972fbbb2d551182ffffffffffffc0155460000a33ccccb444460bb557ffe1f5f36400a200504039157cfc1c1e3
  | 2, 2 => 0xedf5fffafffffffffffffffff49a0ac2aff970f323299999c8f6fff3fffaffc001406000003fffeff7fffffbffbbbdffffde
  | 2, 3 => 0x3ccccb666672b0c8890444400beffdbffeefff9ddfdfe7e7f73c888a6666520ffbb3d9f9fce3cdddbe6667acd0300d100102
  | 2, 4 => 0x6d00ae00554024bfd47feaaff49a0ac2aff973ffffffffffff6d00ae0055403ffffffffffffc3333499998d6080c02440001
  | 2, 5 => 0xfffffffd7d7cf27c7f2ebfefdb60f03d50040f9157cfebebff4100240011000f3332d11118282030091000076eaab1fffe5c
  | 2, 6 => 0x1baa0c0787830ffbb3d9d9dcac3333499190c56eaab0bffe5cfefffbfffeffc9000080001000000000000000f3332d9b9bce
  | 2, 7 => 0x3cfcdb444468bf7f7fffbffffbeffdbffeeffc000000a0a050e555f7f8797ccf3776f1111a3ffaaae7fffd730cccd2444421
  | 2, 8 => 0xe455f3f8787cfffffffffffffbeeecb7feef7afbff6ffdb9fb7dfcff66777a8f7b33d9b9fcecbf2fc3bffbf3ffffffffffff
  | 2, 9 => 0x1baa0c0787833ffbbbdffffde7df8fe66777a0f3332dbbbbde8203009100004b3132d8999caffaaae7fffd73ffffff5555a3
  | 2, 10 => 0x3cdcdb66667a9b402b8015500dbaaac7fff97308ccc2666235e455f3fafaffffeaab9dddd48fdfdfffefffff0c0c92444401
  | 2, 11 => 0xe455f3f8787cf0cccd2666635e455f3f8787cfdbffcff5e1f37cdcfb6e7e7e9f7b3bd11558249f5fdaaffbfffeaab9ffff5c
  | 2, 12 => 0x3dcccf66677286ea8301e1e0cfffafe7fffff3feaab9ffff5c92ff51ffaabfc000000aaaa5c3ccccb6eeef7927d7f6abfeff
  | 2, 13 => 0x92ff51ffaabfc0000000a0a0c49f0fc2affbf3feaab9ffff5cb6ffd3f56078e4bfd47feaaff005551800028d27c3f0abfefc
  | 2, 14 => 0x3c888a6666520f3332d9999ca3cfcdb6eeeff8ffbb3d15158292ff51ffaabfffffffff5f5f3d3ff75ffbbbfdf7f7ffbbffff
  | 2, 15 => 0x3ccccb6464708f3332d9999caffffffffffffffeaab9ffff5c00000000000030044c2606031e455f3f8f8fdc6aa8201e1a0c
  | 3, 0 => 0x49f0fc2affbf0b303288999c8beffdbd54468ffeaab9ffff5c6d00ae0055403dbffcfffebff41002400110039157cf4141a3
  | 3, 1 => 0xffffffd55568f4bfdc7feeaffffffffffffffefbff6fffbbffe455f3f8787cefbbb2ddd99ca3cdddbc44468f9157cfe1e1f3
  | 3, 2 => 0x7df8fe4455682084c424400216de4ef6afff7adbff4fffabff0000002aaa97104009000440024f4d36aeaffb9157cf4141a3
  | 3, 3 => 0xbefedb7feeff9f6a2b91155003ccccb666672ad83c0f540103dbfffdffffbff0cccd26666352c008a004440127d7f6abfeff
  | 3, 4 => 0x3cf8da6eeeff2fbff6ff5b1f3ffffffffffffcf22229bbbb5cfffffff7777acf3332d111182825751910028c000000000000
  | 3, 5 => 0xffaaae7fffd70fb3b2d9d99ca4100240011003fbffeffffbff3c888a6eeed724bfd47feaafffffffffd7d7cfb7d7ffebffff
  | 3, 6 => 0x3ca88a6eeed72d83c0f5401037dfcff6c7d7c800000000000092ff51ffaabfe080c02eeaa5dffffffffffffcf3776fbbbbff
  | 3, 7 => 0x1baa0c0707022fb3f2fdd99cbdbfafc7fffbf2080c026622154100242abb970d02009100100f6fff3d55068cf3332d9999ca
  | 3, 8 => 0x2444c3686874bffffff5555a36df0fe2affff12402b001540012aa000782830240030001400820701910000db7c3f8abfffc
  | 3, 9 => 0xffeeef555560bfffbfdfffffed3ff75ffbbbfd27c3f0abfefc7da8ae6effd71f7f3fdbbfffeffffffd55568fffffffffffff
  | 3, 10 => 0x49f0fc2affbf0000000aaaa5cbeffdbffeefff9157cfebebffffffffffffffe482c025400012c44cb6064709b7d3fd81d5e2
  | 3, 11 => 0x6d00ae005540127c7f2abfefdc3333499998d79157cfe1e1f3ffffffd55568db402b80155002444c3626272bffffff5555a3
  | 3, 12 => 0x5551800028edbfd4ffeabff7dfcff6effff891130d8181c23ccccb6eeef790444d200442109000c0005003ffffffffffff
  | 3, 13 => 0xbcfddbfeeeffcf3372f9999cb1baa0c0787833ffffff5555a324000200004024bfd47feaaffc1313498998d64bfd47feaaff
  | 3, 14 => 0xfcddfbfe7e7ec000000222214b60f03d50040eb3d76febbbffe455f3f8787cc0000000000000050500000282080800440000
  | 3, 15 => 0xfffffffffffffffffffffffff92ff51fd283cfffbbbdddddcafffafe7fffff3fffffffffffff6fff3fffaffc6ea8301e1e0c
  | 4, 0 => 0xfffafe7fffff3fffffffdfdfb09a00c0287832d83c0f540103fffffffd7d7cfb7d7ffe1f5f3ffffffffffffe03d547eaaaff
  | 4, 1 => 0xedf0fe7affff0004442000021ffffffffffffe4aa801540000fffffffffffff27d7f7ebfeffa40503d00040fffffffffffff
  | 4, 2 => 0xfffffffffffffdbffcff5e1f3dbfffdffffbff6febf1fffefcf6fff3fffafffffffffffffffd2fff1fffabffb7d7ff4155a3
  | 4, 3 => 0xffffffffffffffffffffffffff6fff3d55068fffebf9fffffce4f5f3fafaffe483c07540003fffffffd7d7cfffffffffffff
  | 4, 4 => 0x24be941feaafcfffffffd7d7cdf733bd99ddca
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 547 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 547 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 547 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 547 then wireAt i else 0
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
  | 4 => 2
  | 5 => 65
  | 6 => 593
  | 7 => 333
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xeccf2d39b15f9e9b
  | 5, 0 => 0xf61b0f5ef6068e5df418c9a7f314b5b8f2f29ec7f04f6450e91bda75e6b6c0eee62a4965e3ee4382df83062dde68cd3edc5cc57dd91ffd8fcb8d7a4bc91c16dcc69fc35ec33d23dfbf822866bab64caeb9f0923cb67a5ecfb098a1a8adac4bd7a66890649cb587509b2d0d148f9179b58da78dc28501948b84606e167f0b143979a389677897769c73f7965a71d7292b6c99c8c768a13c0861b8bcac51ef2eae4d4b0dc5497f4156445392ae439b859b3dff83ab39b8073e378d936a35f225d934c828d53193ac522c68f6d42b7e088829ab7d9c28680b3e25967a0f1f26cc8717be402f14491f3c0f669c540f0e2f410d2ed2c50845541605f2b8490316082f
  | 5, 1 => 0xf7ec3b04
  | 6, 0 => 0x1c6130921c0a7a8d1be7ff341b1277e41a8eb7781a674d611a3d0cf51888d635182c425416ce824b160ee3d515b67f7f15a80ca2159f1e9e14e4776e13da9fab13aa5fe812c175c112a98a23126dcb641259de571232e57011d8452111b9e98910d2df2110c24293108f5438108f270f10080ab20ea60ebf0ea035e60e27f31f0dda10080dd0153a0c33af110bc95a670bafb0c30ba6ce520b3484ef0afaffdf09a8cf5e0975d77708acc5380864c49c085788d0083565f40718b4ce0718082c06facc4b06c3bdd804bc618504b6b3e704958a0f04920152041372e903ba8b1f0371b488034f392f034146690290684f01d28d7701a618cb016a031c00c9bdb5
  | 6, 1 => 0x35a8ff3b35515e4a34ca3c1f34aeb63d345f24ad3459db9133a05d3d337fb783336ac6583349245d3300136632f62571328aca9e3234647832291a2a31a1daee3178ef1d31219c3a30f5696d2ff455722fa98cdb2f16d1f42e9317ff2e35d3dc2e2099fb2de4d26f2dc0b6b12d9219f92d5e30f62cf3c1892cd7dbf82b5143a22a706fa92a359b2129cec54c2990344d28b3c95d289be9012750f0bb26999602255497d4252a88312516073024e37bdd2482e91b244c5920240d023123d79c132337863122d5b71422c10e7c22b2939922abcf352255d5d42253daa8213e0438213df3e020e0c8c42034d4b71f51282f1e20fc351dd15f111cae539b1c6af29f
  | 6, 2 => 0x4bab76364b9e0e704b03a2f049cc69fc49aed9c9492da69148a0a14b4809b61847deeb4947b12e26479968ae47966a0c472bde0446e102344686cdda46680b5f45fb889a45c486fd458b199e45881f9e4535e4c4452c5f4244bcb20b44411242440860c84406d36a43e5b03c43658218435de62e432d0d584300255f42fe07c041910e8e417cb2da4172320d40be235c40a71f4e3f8b72793f4ec6513e6adede3d9465323d47d17b3cc3300e3c9853053c4c11283c3790273bd44b3e3bbe54363b94961c3b4fe2bc3a828013397ce6d239677c0d393ffb763936a9f938e1e0e23869fc5b380d60dd37f2c65237b2f0cd37a976a336f18283366f11c2362f55d9
  | 6, 3 => 0x6e99e8076e8678806b9dcf1b6a4f947e69f8d11b693d2c596908fbfd68e5596f688c9094686013be6825b96168028b1a67f21c6966e702de668cf68365f3be546579f1086577d369653ffbda64e56a6664d9f32a64723b286462c2fa644de04963e7091663703aad636462986248cd7561396750600dc1305eb15bd05e7c3aff5e7165355e2abadc5e183dd65e0e61c55d5578105cac0bfa5c5491135c4aa3705bb9c71f5b5ea1665b4aadca5a092b5459ae2c8a58df69e158af96195822cae4560cf53955bef3285517b78b53edfe4c518042dd515a0da651458ca5512fb2d5510dcc9d505e9e184f79dac54f0794064ec81bde4d5eb7814cb773214c40e026
  | 6, 4 => 0x87b9c783879651f3875f360f871f3e8586a8f8cf85de2e4185ba4c45855c236c85333b4c8514743f84f2cdcb84cf983f84411b83843b74ca8436b43c83d7bafd832cc4c882fe8b5081c1113881aa9b91816d372380dcea3d7fd8212f7fac5da97f54691c7f4e21bd7f4a8f977ea51f707ea157677e82a4177e59f2337e53d7de7dd3cf6e7d9a8d127d33b5df7d00abc77c36c4927bc6c8157bb36f4c7b904a9e7b6948ff79b102187963f9617886731277923a3e7724099d765548d27487e32c746d3b227451403e73bf584e7361443573401a5d7305d38072e6ebcd723fa89d72169887715ed5e26fd8832a6fc995d26fc6b7e66f5c4a5d6f10e4696ebda980
  | 6, 5 => 0xa0237f6ba00edc789ff5a5989f1f3bde9f1bedb09eed42e29ed08ebe9e3e7fc79e0611689d821b439d2b0aaa9d09e0d29ce5274e9c2983549c026b279b637b2b9a813b1699e2cf759899d7449780e0d5977e2988973fdff596848029967d7546965ed4f5959ab849954d414494e5bb2893c0977e93bc411d938ceb7893689644934e3bc992e588ff92cebc5792b60b309245cfde91caca939073636a9068eff98f0b6b208f0b16608e797d918e7291938db792418d64d91c8c90ae6d8bfd437b8bb6f8028b6345508b53c7c28b4133b68ae7b8a78ae7a91a8ade538b8a4dd5cf89b13f438907a01c88e72d4f88dbec3a8831c271880fefa487f2658487eb52dc
  | 6, 6 => 0xbc89302cbb8e2f22bb62036fbb13a2edba4800e1b90aa342b8c2d81bb8a05cc2b885eb7db81483f2b7d9a0d0b6ed6ad3b6360cc6b6130e91b60709fbb59ad30ab598b56bb4d3b0fdb4cbf2f7b46e6775b4542daeb410bc17b3e63dffb2b16787b230c141b220a618b1f3d490b17741c2b162c0c1b0cf86c6af549bceaf07b6a3aed23dd2ae924737ae6f5c40ae2f43c7ad9a270cac9860faac754903abb99f9dab643628aab7e58aaa938d87aa2f3cf5a9f80026a9c682e7a9bad4f2a9b80195a99a88b2a97f9ab9a90c296fa843ace6a6011cd7a5137c51a4c3c7d5a3c52542a39b7a2aa309b4fba292f0eaa185f0fda11eeb19a101e009a0fc6fc0a0e0154c
  | 6, 7 => 0xd8cf9419d893251dd7daa985d79220fed7801811d649e681d5ff1043d576cd18d55e3af9d54bd490d4febb03d4465489d3dc8c6ad35370b3d31a1778d2f825b7d2f06bf3d2ed71f3d26a1da3d0730c99d05549c6d013f2b5cfb870f4cf889e57ce8e3d64cdd9f9c8cd74c634ccea5741ccd9e6fdccd37b70ccc565fccc8fa5d9cc404e90cbefcf7dcbc44800cb4a2d8ccb0052b7c9ed45e0c9a6df49c95033d4c62f2b98c40d5dbfc3e03a50c3d40c33c288a821c22591eac1725d4ec156b1d7c104253fc0ae9ac6c04d30f8c0049df4bff9652cbff01cf3bf30b2f6be9c7b0bbe0c908ebdfec488bdf661c6bdb1529abd8a5df3bd80b8a2bd5abfd7bcc574f4
  | 6, 8 => 0xf67356c6f656a864f56a379cf5673d9cf559edf3f511ca0bf3c55aa0f30dd6a6f27bd3f8f16e8120f13fcd1bf11d51c2efe7a84befa8b769ef878d91ef5bc1efeeaae7c2edfe5a04ed8c200becb07833ec74d4f4ec451d60ec075da5ebde462deb80796ceb6a071eeb48dd46e9fe003ee9ce6469e9b9e368e9b1ff7ee8dc8e1ce863d3c4e830f7b0e6b81c16e64dd7dce52bc9e4e507b000e4656865e3e43b92e3c3845be38654a2e362a33ce36028bce269e89ce1e8f9d9e0763076e03775b3df086579def78aafdec19facdeb0eb71deab2a05dd78a99adcf8bdc8dbd7da04dbb4c77fda239ad4da148bf9d9f497d0d99ceb44d9777ff4d8f20f72d8dcce3e
  | 6, 9 => 0xfec42837fe192d29fdf1c4defdbb9490fd49b653fc4a3ffffbdce691fbb3426ffb81dafafb78328bfb55b732fa0dd59efa0b8c15f9b01c77f80f6eadf7eb15a0f6c02032
  | 7, 0 => 0x35a57f1133ecff2b328aca9e308eb735306a1fcd3033b5573012a4f72f2d898b2e9cb62d2d1008de2c9d045f2b929a812b73aa482b5f4e662a1c3e3e29cb90f928f27bbe285450cb26f090da262182902406641823fd6e6c235b0c0722b07b8222aef98622ad818221e213ef212c354e2034d4b71da72a371d5b0c9c1d01f16d1c6130921a9e14f319fc30e919e891f219830eaa195cf20b17bcfd9f16849e03151e41c013941bc212a98a231245edb80fb02c820f4aa93a0ee265060df7630e0d68bb470d2286620b6f1f270b3484ef0b300bb50a2338b60921466b089344dd083565f40656eec80590187504ee346b0151682a0122d05000fcfdf700af8420
  | 7, 1 => 0x6f4922f36cb0baf66c75b8a76af4774b6a3aaa5e67b5f9c067aa7e8b65fbfa1365a0be52645835356444a06964138c6a63bb97dd62a5c16d61a0d872616f10d0614d84075f017a0e5d899d495c82e9fc5c5491135b66dde1583be0e957c4e2e25666cad45410a2e2537aaab651929d0650560ced4f8a7d514f3bfa6b4ee9cfaa4ec8a5d24e8437c64cec19ca4c664e5c4babda644b98c8ea4b57c666487ba0cb46e10234459f7b6244c6de5b443cf08043b258674368eb0741a9e68f419e3b6b412ef61b4129dbd74020f5e03f9d535f3e51f3523d0fbf4d3ced43f43bd6bdb43bcef5e83b48106f3a7ad9f43979f2f737980d693709602436d3393f366eb9de
  | 7, 2 => 0x99ead6d899ca790799972713998b3e85991f32b998e533f096a7afdc967a816b96300526954d41449443ae4b93a40df692c034ee92be174f91f154db914146d590b8d5e99078ed189041d7e28f158e358e8822a58e1f30568e01b7738d13336b8c062ebe8bf79fb68b38d7458b2767598948a54189000b0588a6c13787b8ef6b866aabea85690eca834234f4822bfb9f817b45b7814c560f80a566a47f48a6dc7f4288057e9240707e417bfd7dcf1e9b7bac0ae07b948c4a7b7bc0b97b08e1b77ae4a4077aa32a4c77f41a3976fcbf5d7631f954746d3b2274349ffe73cd11c073a9e20d72e0ac527272a328726799d3714cfb16706a28d4702cd9806f6b31c2
  | 7, 3 => 0xc766d1a2c6df454cc6d76162c5845fa1c4e216eec406f144c3e03a50c328ce6dc2887bd5bff9652cbf8f4a80bf009d3bbdf27411bd43fcffbb83835bbb0c8554b98cbdc5b94e6a10b8fd3be8b8f7ecd6b87262dbb71e4c67b6c24d28b598b56bb5000b69b4a579f5b3126bb6b2f56c25b2839cddb27087acb1b5501bb12e751bb0fb8ceaaed23dd2ad3a7fcfacd24b09abdaa921ab956a25aa938d87a8e47793a863200fa843ace6a8360081a8036748a761833ea53833d9a4a5c748a2a009d6a273bf4fa0eafb2aa07f801a9f7461539e2987239e1db3529e1592759dd986329d56f2c99d1ec7109d157ed79c87305e9b8d29699b78a8689a7a3d529a3d2acf
  | 7, 4 => 0xf2c48082f2905f2af23743fbf13fcd1bf11d51c2efceec07efa7721fedf3372aeddd0638edb9645ded426656ed3dd7f7eccbf35debcb70a3eaeeef9eea28c15bea2146efe95910f5e8f82e2ae8ca63b0e859e6d3e80eaa71e7d62387e6fab65ae55ac7d8e52045c7e4b97ddfe47895f8e3ce0f26e37c50ace200bc30e17f3be9ddb68404dc5f0624dbd7da04dbd48d29dbc63a5cdb71b87fdb3e6c64da9975a1da733c72d977d3b9d7801811d7333782d5ff1043d3126545d2dc12e9d28f9980d19c27b9d11059c6d04ccb5ad0181cd7cf41a2fdcf1d97a7ce944870ccd3c6ebcccb0285cc342d97ca7d32f1c9db4ee7c8f5e218c8e03fe7c7cda8d5c77acc7b
  | 7, 5 => 0xfe861f44fe062aa8fd6f3b8efd5a369bfc66d52bfb95dc84fa476ef9f9ff35f9f795aff7f7626ed9f5ff2f27f5fdf40cf4ba22dd
  | 8, 0 => 0xd19c27b99041d7e28bf79fb687b8ef6b3979f2f70fb02c82
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x12020000000061000000001080000000404000000000004000000e1000000060880000000484000000014200000008010000000620800000000000000a418240000540c12000018262100000000000071060988600c4540c1300
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x20
  | 5, 0 => 0x1084229842114441084210842108421084210c42
  | 5, 1 => 0x10842108a2108421084210842108441104210845
  | 5, 2 => 0x2
  | 6, 0 => 0x335e2538c63344d118e2608c212d464a50210847
  | 6, 1 => 0x31ce26a5491084d119c6108cc689a61198612c46
  | 6, 2 => 0x11a0d1084c30842109d031922689ad118c253442
  | 6, 3 => 0x109a2118cd3b8e6309c269da26b92c7b842699ad
  | 6, 4 => 0x120c2635a240982139a21184d1384d108463b449
  | 6, 5 => 0x6984233526698c6399e2140423092b129a233442
  | 6, 6 => 0x140c2388c2799c869842120484084d33cc2388e2
  | 6, 7 => 0x6a44248a0d108508198a10842109a2135c6399e2
  | 6, 8 => 0x6884d1084d6984630a06334421084983442808ca
  | 6, 9 => 0x1084713da2139c26b4c2699ad3b4cd699ae83946
  | 6, 10 => 0x334c653526109a689c46135ad689ac6884a52c46
  | 6, 11 => 0x108426994d140426b5a85884c1094d6b8c413946
  | 6, 12 => 0x308e6109a66b0c6339ad6c4e6108c2308c6799ec
  | 6, 13 => 0x308e21321053c487b0423358d689a969842734c2
  | 6, 14 => 0x798c768849698ce108ec48842339ed4a1aa11c49
  | 6, 15 => 0x5084e334cd398427b842108c228a026c0421084d
  | 6, 16 => 0x6a4cf38850135a679dac6b5ad688c6134463a146
  | 6, 17 => 0x6a442109a6308c65084d699a2108428084613922
  | 6, 18 => 0x23404d140c663206488c2
  | 7, 0 => 0x319ac638c2718c2318cd134c6309a2318c231a02
  | 7, 1 => 0x688c2109ad31842108cd13446318c21092a339ad
  | 7, 2 => 0x10a0f49842335a2618cd135e2698cf318e679846
  | 7, 3 => 0x119aa319a6698ed6b4466b842319b010a0631a02
  | 7, 4 => 0x118c27b446308c6109a26894d69846534c2334ca
  | 7, 5 => 0x4b4cd818c6618c21198d6b4c6735ad698c231846
  | 7, 6 => 0x6984d318c2118c21204d498c64b5a6699c610982
  | 7, 7 => 0x13926308cd119e6119a7128c2118e6118cd389ad
  | 7, 8 => 0x308cc68846698d031842334c230846688426b44d
  | 7, 9 => 0x335a6318c66b4c26ac4233cc631cc2318c6498cd
  | 7, 10 => 0x6334c7118cd51846
  | 8, 0 => 0xc6318c6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 29 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_400 : ∀ i, 400 ≤ i → i < 408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 400 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 408 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split z5_256 (range_split z5_272 z5_288))) (range_split (range_split z5_304 (range_split z5_320 z5_336)) (range_split (range_split z5_352 z5_368) (range_split z5_384 z5_400)))))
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
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1534 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 1520 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1534 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368))))) (range_split (range_split (range_split (range_split z6_384 (range_split z6_400 z6_416)) (range_split z6_432 (range_split z6_448 z6_464))) (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split z6_528 (range_split z6_544 z6_560)))) (range_split (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))) (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split z6_720 (range_split z6_736 z6_752)))))) (range_split (range_split (range_split (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split z6_816 (range_split z6_832 z6_848))) (range_split (range_split z6_864 (range_split z6_880 z6_896)) (range_split z6_912 (range_split z6_928 z6_944)))) (range_split (range_split (range_split z6_960 (range_split z6_976 z6_992)) (range_split z6_1008 (range_split z6_1024 z6_1040))) (range_split (range_split z6_1056 (range_split z6_1072 z6_1088)) (range_split z6_1104 (range_split z6_1120 z6_1136))))) (range_split (range_split (range_split (range_split z6_1152 (range_split z6_1168 z6_1184)) (range_split z6_1200 (range_split z6_1216 z6_1232))) (range_split (range_split z6_1248 (range_split z6_1264 z6_1280)) (range_split z6_1296 (range_split z6_1312 z6_1328)))) (range_split (range_split (range_split z6_1344 (range_split z6_1360 z6_1376)) (range_split z6_1392 (range_split z6_1408 z6_1424))) (range_split (range_split z6_1440 (range_split z6_1456 z6_1472)) (range_split z6_1488 (range_split z6_1504 z6_1520)))))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 736 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 44 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 44 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 10 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 10 := S_125.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccccccccccccccccccc, 96, 98)] (by decide +kernel) (by decide +kernel) low_125

def target (x : Fin 7 → Bool) : Bool := (340282365410941757750292869536437764096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105106__k11_aux

theorem PEqualNP.Outside.V_meta_105106__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365410941757750292869536437764096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365410941757750292869536437764096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105106__k11_aux.upper, PEqualNP.Outside.V_meta_105106__k11_aux.lower⟩
