import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109878__k11_aux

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

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfff00000c0000000fff00000c0000000fff00000c0000000fff00000c0000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffc0c0c0c0f0f0000000000000ffffffffc0c0c0c0f0f0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffff000f000fff0000000000000fffffffff000f000fff0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xf0c0f0c0f0c0f0c0c0000000c0000000f0c0f0c0f0c0f0c0c0000000c0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffaa00aa00ff00000000000000ffffffffaa00aa00ff00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfac0fac0fac0fac0c0000000c0000000fac0fac0fac0fac0c0000000c0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffa00fa00fff0000000000000fffffffffa00fa00fff0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffff0c0f0c0fff00000c0000000fffffffff0c0f0c0fff00000c0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffac0fac0fff00000c0000000fffffffffac0fac0fff00000c0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_62
def pairsG : List (Nat × Nat) := [(14, 30), (20, 52), (22, 30), (22, 54), (24, 56), (26, 30), (26, 58), (28, 30), (28, 60), (36, 52), (38, 54), (40, 56), (42, 58), (44, 60), (46, 62), (48, 52), (48, 56), (50, 54), (50, 58)]
def r1sG : List Nat := [14, 20, 22, 22, 24, 26, 26, 28, 28, 36, 38, 40, 42, 44, 46, 48, 48, 50, 50]
def r2sG : List Nat := [30, 52, 30, 54, 56, 30, 58, 30, 60, 52, 54, 56, 58, 60, 62, 52, 56, 54, 58]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [55070508857396, 55087621616696]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555500000000aaaa0000aaaa000154015401540154028282828282828284444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe00f03fc1e7c433c7e546d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff5afffff5e7d573d7e54ed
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

namespace S_118
def pairsG : List (Nat × Nat) := [(6, 70), (20, 52), (22, 54), (22, 86), (32, 96), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (48, 52), (48, 112), (50, 54), (50, 114), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116)]
def r1sG : List Nat := [6, 20, 22, 22, 32, 34, 36, 36, 38, 38, 48, 48, 50, 50, 64, 66, 66, 68, 68, 80, 82, 82, 84, 84]
def r2sG : List Nat := [70, 52, 54, 86, 96, 98, 52, 100, 54, 102, 52, 112, 54, 114, 96, 70, 98, 70, 100, 112, 86, 114, 86, 116]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [90323535934560, 55071451013172, 90255285051462]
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
  | 0, 0 => 0x3ff0f83c0ec603cf31b32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad7ff6f83d4ed697cf73b32dffeab9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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
def pairsG : List (Nat × Nat) := [(12, 76), (20, 52), (24, 56), (28, 60), (28, 92), (32, 96), (36, 52), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 52), (48, 56), (48, 112), (64, 96), (68, 76), (68, 100), (72, 76), (72, 104), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 20, 24, 28, 28, 32, 36, 36, 40, 40, 44, 44, 48, 48, 48, 64, 68, 68, 72, 72, 80, 84, 84, 88, 88]
def r2sG : List Nat := [76, 52, 56, 60, 92, 96, 52, 100, 56, 104, 60, 108, 52, 56, 112, 96, 76, 100, 76, 104, 112, 92, 116, 92, 120]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [96878091067468, 74956245054560, 52898298607668, 52898231509048, 53138816786484]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x83134739
  | 5, 0 => 0xb8fd8af7966cf63a965ff8fb883076ed78caed356946ba640db77178
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888800008888000004400440044004400440044004400462222222000000002222222200000001111000011110000111100001111000088888888000000008888000000000004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | 0, 1 => 0x88880000000000008888000000000000000000044444444000000004444444400022220000222200002222000022220000000000000001111111111111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x5b2105421a05521905854215572105541605542105
  | 6, 0, 0 => 0x542105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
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
  | 0, 0 => 0xfff80f1cfc38800ffc1f0701e0038006303c74c619b7ff8000
  | 0, 1 => 0x38007fe007c1f1fc2007fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff94b438ab5ffddf0755ead7ff76b4bc75ce39b7ffcab1
  | 0, 1 => 0xa83aa729400441f154200354e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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

def isoMv_94 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_94 : Lower dom_94 roots_94 goal_94 6 :=
  lower_iso isoMv_94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62

def isoMv_121 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_iso isoMv_121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118

namespace S_95
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (9, 73), (11, 75), (12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (22, 30), (22, 86), (23, 31), (23, 87), (25, 89), (26, 30), (27, 31), (27, 91), (28, 30), (28, 92), (29, 31), (29, 93), (65, 73), (66, 70), (67, 71), (67, 75), (68, 70), (68, 76), (69, 71), (69, 77), (72, 73), (72, 76), (74, 75), (74, 78), (81, 89), (82, 86), (83, 87), (83, 91), (84, 86), (84, 92), (85, 87), (85, 93), (88, 89), (88, 92), (90, 91), (90, 94)]
def r1sG : List Nat := [6, 7, 9, 11, 12, 13, 14, 14, 15, 15, 22, 22, 23, 23, 25, 26, 27, 27, 28, 28, 29, 29, 65, 66, 67, 67, 68, 68, 69, 69, 72, 72, 74, 74, 81, 82, 83, 83, 84, 84, 85, 85, 88, 88, 90, 90]
def r2sG : List Nat := [70, 71, 73, 75, 76, 77, 30, 78, 31, 79, 30, 86, 31, 87, 89, 30, 31, 91, 30, 92, 31, 93, 73, 70, 71, 75, 70, 76, 71, 77, 73, 76, 75, 78, 89, 86, 87, 91, 86, 92, 87, 93, 89, 92, 91, 94]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [91358704322886, 31986052318750, 99322516031052, 93523401395270, 91324277474889, 15780164880710, 73732162395718]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 2
  | 5 => 6
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9fbbd28b0a424ecc
  | 5, 0 => 0xcc40042cc75766dca02d5e51783f183a5cd0ea9b273b5716
  | 6, 0 => 0xfe90c564e63e0d27e4506f26ca789acbb6d73b308babdc2383d52acc771f1b10755dd77050f5b8612045feb602205305
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000ccccccccfafafafa00000000fafafafaff00ff0000000000ff00ff00fafafafa0000000000000000ffff000000000000ffff0000fa00fa0000000000fa00fa00c0c0c0c000000000c0c0c0c0ffffffff0000000000000000
  | 0, 1 => 0xf0f0000000000000f0f000000f0f0f0f000000000f0f0f0fff00000000000000ff000000f0f0f0f000000000f0f00000ff00ff0000000000ff000000cccccccc00000000cccc0000aaaaaaaa00000000aaaaaaaaf0f0f0f000000000f0f0f0f0
  | 0, 2 => 0x333333330000000033333333ff00ff000000000000000000cccc000000000000cccc00000000ffff000000000000ffff0000000000000000ffffffffffffffff00000000ffff000000ff00ff0000000000ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x194244188204
  | 5, 0, 0 => 0xac3a40a3120e055a0e902950a48146541c8a3298205
  | 6, 0, 0 => 0xca84d80c32a0e9055c03299070300a83d1206015074cc0c019501481812195074b022541d20600d074c00c02a1e748180329d2e0300ad41d206
  | 7, 0, 0 => 0x6541d206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 39
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc0ec0e0eff2c3f43f7f7ffff00f00ff0ff03f43f400000fff000fff000000003f43fc00000000ff0ffffffc00000
  | 0, 1 => 0xf0000f0f003c3fc3c3c00cf00000ff00003c03c3c3c00f00f00ff000303b0383bc000cd0cdcdccb83c03c3c3ff3
  | 0, 2 => 0xfc4fc7c4034f00f000000030380003bc00000fff000ffc000003ffffffffffffff0003fc3fc03c03
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc5ec5e5eff2fffffffffffffa9fa9ff5ff3fffffea6abffff000fff503ea7ea7fd7fc85685656ff0ffffffea6abf
  | 0, 1 => 0xaf6000f6f5014254242400cfa9000ff5502bdabdbdbff3fa9fa9ff5ff317b1797bfcb5cd5cdcdccbabdabdbdbff3
  | 0, 2 => 0xe84e8684034fa9fa9a90af31780017bd40000fff000afc00000159540fffffffffffc15815802803
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdee9d2efdc0183aa981c673a08bdcc87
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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 72, 73)] (by decide +kernel) (by decide +kernel) low_124

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (12, 76), (14, 30), (14, 78), (20, 52), (22, 30), (22, 54), (22, 86), (24, 56), (26, 30), (26, 58), (28, 30), (28, 60), (28, 92), (32, 96), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (64, 96), (66, 70), (66, 98), (68, 70), (68, 76), (68, 100), (72, 76), (72, 104), (74, 78), (74, 106), (80, 112), (82, 86), (82, 114), (84, 86), (84, 92), (84, 116), (88, 92), (88, 120), (90, 94), (90, 122)]
def r1sG : List Nat := [6, 12, 14, 14, 20, 22, 22, 22, 24, 26, 26, 28, 28, 28, 32, 34, 36, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 48, 50, 50, 50, 64, 66, 66, 68, 68, 68, 72, 72, 74, 74, 80, 82, 82, 84, 84, 84, 88, 88, 90, 90]
def r2sG : List Nat := [70, 76, 30, 78, 52, 30, 54, 86, 56, 30, 58, 30, 60, 92, 96, 98, 52, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 52, 56, 112, 54, 58, 114, 96, 70, 98, 70, 76, 100, 76, 104, 78, 106, 112, 86, 114, 86, 92, 116, 92, 120, 94, 122]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [92453937761350, 55071582599220, 55363542736952, 74964834983494, 99154457288774, 99153988695136]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 4
  | 6 => 33
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xafe3569b50320ca54bf96dc318622d34
  | 6, 0 => 0xfdfd1678f8bbee54ef004480e20582fbd53f521ec7967f57c2ee07b0affe837babe7c392ab9eebdaa5fb77a3a419e3219406effe90a725958d5c9d228b165ba888224fa47829dace75812c7162e181015e9aa0925de9309558f9cd9d5204903b45a37942345918ca2f2285752d59dd0c2cc3c1982863fb7d233de51b2297850f0a90a29f
  | 7, 0 => 0xffa47019fb022fceef1d8f74dd5a9d66ce630649c9dcc0d1ade52d549f0900429ea5623e9629d1cc77c76deb7435522363fab46e635d6ed14900c2cb45cf79b5407e183834e3af2317d70c30129a2baa
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a155555554000000015554000000000002a802a802a802a802a802a802a802a8055555555000000005555555500000000aa00aa00aa00aa00aa000000aa00000141414141414141414140000141400002222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaa00000000aaaaaaab554000015540000155400001554000000000000000000002aaaaaaaaaaaaaaa80005555000055550000555500005555aaaaaaaaaaaaaaaaaaaa0000aaaa000155555555111111115555555511111112aaa8000222200002aaa80002222000055555555444444445555000044440000
  | 0, 2 => 0xaaaa0000a0a00000aaaa0000a0a00000000000000000000000015554000155562a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2d050505040404040505050504040404000aa00aa00aa00aa00aa00aa00aa00aa00000000444444440000000044444446aaa80002aaa80002aaa80002aaa800005050505050505050505050505050505
  | 0, 3 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa155555401555554015555540155555402aaaaaaaaaaaaaaaaaaaaaaa8000000055555555555555555050505050505050aaaaaaaaaaaaaaaa0000aaaa0000aaab55540001540000015554000154000002aaaa8282aaaa8282aaaa8282aaaa82850500000505000005050000050500000
  | 0, 4 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa000155555555555555555401540154015402aaaaaaaaa802a802aaaaaaaaa802a8055555555505050505555555550505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1831c101442051c0518508101440c20405
  | 6, 0, 0 => 0x11915804062c51c13c06284445400611714704064470533c061051c1580614704c3c0611115540061111475006344447053611114748064450503c0610e147040634414704c62c614704062842451c06
  | 6, 0, 1 => 0x10b1c14c0610b0c7040634a1111476107053300610b14140061051c16c061110504c0635114704f62842c51c0611a147040610505030062844474c061111475406111142040610b14204062841473006
  | 6, 0, 2 => 0x3444450506
  | 7, 0, 0 => 0x11114760101c0111141400600a111147018446214704078444451c101e0111147040701114704f018445f147040710b4451c101c4791147040700d1111470584651147040711114704c01dd111147040711115c1c101c010b1470406
  | 7, 0, 1 => 0x11114705001c01111c14c0600414704c01a31111470407
  | 8, 0, 0 => 0x1111470406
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
  | 0, 0 => 0xe03803c3ce3fc00003f0000000f03c003fc0fc3800003ffffc000f03c000000fc00380e0000038f0c1b06e33321bb7ffffc00000000
  | 0, 1 => 0xfffff00000fffff800000003ff000000ffffffffc00ffc0fffc00fffffffc000ffc306c1bffffc6edc1800fc0001b8306c1bf00006e0
  | 0, 2 => 0xe000fc000e3c0000000fffc00ff1fc7ff3f31fb4000000f0f00ed0fc3ffc03f03c4f93e400003912ffc00fc000ffc3c7f1ff0f0c700
  | 0, 3 => 0xfe3f803ffcfffffff03fff03ffeffffffffff0003ffffc0f0f38fffffff03fff003fc0003f0003f00ffc38ffc3cfffc38000000038f0
  | 0, 4 => 0xffc00fffffffc3ffffc0ff03f0ef03c0ffffffc38380e3fffff8ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5e97a27c3cebfea5a97ffffd550f43d04bfc0fcbaa5a97ffffd550f43d04bfc0fcb97a5e89f0f3affc3b0ee33323bb7ffffe4aaae08b
  | 0, 1 => 0x5695a00000aabffa001b5553ff4000006d5547dd000ffc0aaac00bffffffffffffffafebfffffdffdebc00fd5547fd3afebfffffdffd
  | 0, 2 => 0xffc00fd554ffd00000000000000e3f8ffb3f33fb52a4a89f0f1afd0bc2fb403f03445014000002002ffc00fd554ffd285a1760f0c500
  | 0, 3 => 0xfebfa6fffcfffffff43fff53ffeffffffffffd76fffffedfaffafffffff92aab822ff5003f5553f74ffd7affd7cfffd7a00095053af4
  | 0, 4 => 0xffea5fffffffd3fffff6ffaffaffd7f5ffffffdfbfffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 36 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 36 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 36 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 36 then wireAt i else 0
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
  | 5 => 1
  | 6 => 38
  | 7 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdaa0eecf
  | 6, 0 => 0xf14685fad12e564fcfc27c90cf097fc5b9965a73b82a80b4b6213bcdae5a0ed7adb1ba19ac45e05a97485f958eac80a88870eb76870511b78329b9df721a0e6b63a15aab60b214fe47d0e34d46ba8151449e8a5c427ffe9d365b989034efbed12c0bc92f29bc494724ddc68920b6c2f51f376cbd1c041e2e19bddcb4154a00fa14e06d2413df468110cc2e1b0794ed70062913b10114de3f
  | 7, 0 => 0xd37497c9d208be0ace5d6c26caad8994c4b9451abe7047f6afb03a38a95904f9a6db65159eb586be91edaff88ed503768a8e20287d9312506b3ea21160b05f565f44859744996c483b20f4e12faee1db2ebb9d352cdfff6127880699183a16db14e06d24112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61000002840000021000000000400911000003840000000000000000c00121000000000b5091200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x17994488173773745544137465431221
  | 6, 1 => 0x7663aa
  | 7, 0 => 0x44413417731413744444477444
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (9, 73), (11, 75), (12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (20, 52), (21, 53), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 56), (25, 57), (25, 89), (26, 30), (26, 58), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 96), (65, 73), (65, 97), (66, 70), (66, 98), (67, 71), (67, 75), (67, 99), (68, 70), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101), (72, 73), (72, 76), (72, 104), (74, 75), (74, 78), (74, 106), (80, 112), (81, 89), (81, 113), (82, 86), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (88, 89), (88, 92), (88, 120), (90, 91), (90, 94), (90, 122)]
def r1sG : List Nat := [6, 7, 9, 11, 12, 13, 14, 14, 15, 15, 20, 21, 22, 22, 22, 23, 23, 23, 24, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 65, 65, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 72, 72, 72, 74, 74, 74, 80, 81, 81, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85, 88, 88, 88, 90, 90, 90]
def r2sG : List Nat := [70, 71, 73, 75, 76, 77, 30, 78, 31, 79, 52, 53, 30, 54, 86, 31, 55, 87, 56, 57, 89, 30, 58, 31, 59, 91, 30, 60, 92, 31, 61, 93, 96, 97, 98, 99, 52, 100, 53, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 96, 73, 97, 70, 98, 71, 75, 99, 70, 76, 100, 71, 77, 101, 73, 76, 104, 75, 78, 106, 112, 89, 113, 86, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117, 89, 92, 120, 91, 94, 122]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [93557761132870, 56174332229684, 99176487149624, 76059967370848, 31986053371422, 99154071734624, 99158769033292, 93660840348742, 92575122284852, 54001080606260, 91375817082441, 56175392219188, 29786457519134, 56192455503928, 55362518988128, 99322516031052, 92557033818438, 99321978041436, 91461786476102, 56200034923576, 81561820542304]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 109
  | 7 => 708
  | 8 => 453
  | 9 => 36
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x84ed4106
  | 6, 0 => 0x9aae89d399b9ecad989d5044965bd35194de28cb948fcf109121f11d8d8533e08cf978fa879d06d7879ce6da8435523b8246bfa2823b4d357ef885c97e5740ad799d7605777d13947761247376c5a2757299b2616fe43def6f0bb89366445d9464dd002d5e6dd8b25cd41747591270ca58f4e7e650b4ccdc4f8c197e4e702c8b4a50551d4520c13b4275a66e414fcab93f066e723a88e5053701c37134ca2681344834d133dcda2530cfacef2fdc67122f5b262127ff83b8272e7a41269015c321735bec20e41a8a1cd763f71b0a11d5194f947013476bbd123f87c110f357850c679d3c0be51d870b1f5cdd0a1a6e2308864fab07753c9106d5b2ce03b4cf19
  | 6, 1 => 0xff40c7abfbbd806af761ff65f68a9f64f61f826df2fc9051ef3cf654ea1b5f7dea1a4998e704dad0e66872f1e4caa4f5dd83d2c5dd6cff99dd508f0fdbc43bf5d97f1201d86066f6d7b1e144d670c85ed2ebf68fd12d4ba0cc992fd2cad1c59dc985f115c932be79c8ba0071c6d7bfcbc4252ca6c1229f1bc09e0f93b9f35471b9847a62b9653da6b96108cfb5ce9124b29541f7b2097c3cada084bdacc924bca8504426a6cbf093a5730569a0c45e989c29c6a9
  | 7, 0 => 0x1c5e9a9f1baa94c31a42a17d19f6e38119d243d019011df918c4be3a187aa23a182b796e17730fed17329ac615a94cee15a62dff14d1eced13e5161f13cca60e13870ab2133f340b11c0834111b08d6d116fd0db1120de3e111ba5e110ffcc9c107ee1450fa231b70f6004aa0f58defb0e150fb00d634f9d0d1c85c60cf585ee0ccacdd60b54e87e0ac3c2f00a35e04f0a2bde090a1f6bcb09e0f80d094af262093d2d1b0935c21c0891d3ec07dca6b807c8a35406e6a5af06d5343206a58873067fba6505cd0c7905092f7504e9aea004d04f7504c274a20422f81c04164350031df9da02fb950f02d6b59702b50720029be8b60217f6ea01ad74d300a61875
  | 7, 1 => 0x30c187482fb1afbe2fa77c282fa68c182f650e8a2f4f3ae72f40cafe2f3605002ea2529b2e62bb862df3b1b72df218ee2dd1e7c02d46e0c92cfe0c6a2cc663a72cbf2b5e2c7644662b895bc02b6ded562b5a57732b00135a2ae907422adb17f52a838c252a3660b52a23f4e029c92c4f29b65cf029169b6a2904cf2528e7344628a55956285a735a282aaa3b27de9f9a27af3d69279c0d672757fe68274327e327081a182637f027260e71fd260301152567ccd1251ff9a0246a0a18245d917e23daaaca23a4a068231151c222e9948c226f8be621bc965e209172372027bcc82014f6c61ffdbfd21fc571071f5fd1561ec9a6f71da03a861d8159301c8e841f
  | 7, 2 => 0x481112b44776b23b472c79c246dbfe32467995be4575c7ca4431e353436df6ca434e2aa442d6718142d04324428bfec1427d6d00426384a3424d1e51422a4e4241551bd7412de94d4103243540a8b003406732c93f8ec7693f7bf80a3f0028873e4b1ee13e08039e3df1af803d6d90453d51e7043d30a39d3c0b4e913b62f6703b291b803af7f12a3ade35843aae1c583a12801f39c5acda396a3b8239692c9c38dddf4338ad6ba838a4e2ad388b9820371bbcba3704460636ff06233640714835ad2d64358d508a34b1ebf2349c32e33352c39633153461328181fc327dfa05325e916c324f69b532385ea93231e3a1316806b73127751930f1a08730ea0506
  | 7, 3 => 0x60171ebd5fce97245f57bf115f25781d5e0842b65dde03f45dd6adce5d4a518f5c79e6b45b7021465b0558825aa7eeb05a0cd13059ed6ff659c0a235593190ac592b8b1958fc3f3e58da1dfd58712b43585fd3dc58542b1857efe95c578f333a577b60b056f6b93456d087e556b5173b56ab2ee35687a0ed566e4b1d55e5f96d5599bb5c554ac3b754c5c3a15490727554673e7c53b74a9a5372abb052f73cc452c314aa5230629b51bceae651bb169f50eeb69a508bc5a3502950cc50145d9c4f9b58fd4ebf7f264e6d6ffb4e04f6154c720bde4bf834c04bf5e37b4aa28d594a77870c4a5ad3524a256f29498c6bec485b9b8f48471d164842a79c483e998a
  | 7, 4 => 0x7911f3f07907e916790245a677c5541b776d562d7753994a7713c9a176f2570576eaa6907613468f760fdc2075ad6749752fe18f7480cfe8739859d4733d7d53733b7c1b7318b35072d9e247728b6a447179f9f87170b811713c407e70ff8aad708c04e06fab23296f0540f06ea2cc196e93a4626e36c65d6e0c1c056dd47e7a6cf31dd56c6033e76bd7c96d6b7f01cc6b12ba756b105ed16a6f5ec86a5d6d8d68f20d4768d9138c68ba7f136819602567828600673f4c286733971466e94840665c3713661cab1865f834e665a7051765776d1f6554f9476546d6d464e4a61b64c65422647c5dd164271bc1630a18df6309a56b61e772176181971b60e70ced
  | 7, 5 => 0x8fb8619e8f4736618ef3a7248ebddac68d391bff8d32f1478cd964bb8cb041aa8c4661908c24ff4b8bd8e1a98bce22d18aa9e61489d75b7488f805f588d88a2d88816c49884a06e7883da61f883a1e2887ef607b87c77d85875bae1686e9adc2868b433b85f82c1384d7d89f845e76be844ba75f83fff4048395fa1283640f32835e0f33833ce7a0828287ca825d30518218446381bff50581ab1ba08189031a8168d1ec81675a257f842a1f7ea358697e90890a7e5e347a7e0913087dcc12ce7da9d3b97d475ee27d08963b7cff4c067cf320f27cf068a87c674eb07b4a25ea7b3cfa317b22aca07b0c71ee7a82de5e7a7436d379f31e1879ceda537913f191
  | 7, 6 => 0xa7a959eca7a34756a7568edfa6b7216ca5ecd2b1a4d6c719a43abacaa4093c6ca3f43a8ba2feb719a2d7f20ba2889841a2836283a1d5f248a1b458e3a10115e7a0fc0317a08d7b9ca05b8b699f9cf68e9f90fe069f73db939f7181e09f3403d49f138b6d9ed2da6d9eb763869e0341399dcd36d79d7261319d12b76f9ceb3ece9cbd756f9c9822559b92527f9b78c7539b3dfa729b0d9c6799ee077699db381799bc7fb0999572f698c193d09886f9ef984822e497b27a7e974e9e3497047a5c970011f096ec295d963183f79582dc1d9537cc969329b46892cbdb9a92cbce0392b8bc0c91b6f8a091b217d39144f39b913362cd910cf41090e847ba9003479a
  | 7, 7 => 0xbc46b224bc315068bbc40b66bbc3745abb119da2baddd1ddba2102eeb94cd0e8b9375b9fb9279b05b91d4ddfb8adcae5b86782c3b846c6edb73dbb3eb6c19e31b6a0808bb6225a98b5e996d6b5b165e7b55bb435b54488cab500ac5bb4a02b07b46fb9e6b46c039fb424d3eab4098ec8b392d1f1b30675b2b20a6775b1a32fb5b140fac8b0cd8b2ab08b28f8b010d0e0aff6235bafe00e26afd62177afa095e0af2503aeae74378cadf88a58adc1bc9cadbe34a5ad789949ad4b575dac9d4b7eac8fa2a8ac5bd2c7ac523555ac51d2adac16f3faabef5dd6aba21d90aaf7b587aa5056b2aa1d5a1ca999d69aa97b9667a92d13a9a868787fa8069e47a7bbf085
  | 7, 8 => 0xd2b1965ad295f810d275bea4d23c6553d20c4d3ed202a09cd1d9204fd1a91410d17ff0ffd12c5fbfd126340dd10f5981d0f91e54d0f7e3fad0a890fed0a2f2ecd0563805d045cd86cf038a5dcf007eb0cefcf6b9ceb75b5dcc669e25cbaf31f0cb214f4fcaf61bb6caeb44edcad91de0caa26b02ca3cf40bca3a5173c96a27d9c9505111c945605bc90df1b9c896066ac7846e85c77327a9c6418e2dc616139fc5bbbe75c56f9edec5687563c56630fac4cca68cc4c30ea2c48511e2c3eaac78c38757b6c3514d54c3246cf4c2a30e25c1ef4465c1e1c60dc1894602c17e92afc047c27ebfdc2143bea16afebe28f1fcbdcc3961bd13b98abc8cd5b6bc7cbc86
  | 7, 9 => 0xe83af8b5e7ce666ee738a4c8e70f81b7e7014dfae63821b6e5dd8716e5d3c32de5affff1e5abbc3ae5a6d24de575d4bfe51ad043e4bd3646e4900f68e442af43e403b329e3bfddb6e241f56be1d82185e13de105e0b26669e0b0e007e02fe6a6dfdd4bbcdf675661df58acbddeb1878ede50faa1de4894d4dd4a099fdd455094dd17d239dcecf692dca41f50dc9f5b07dc980161dbc43bf5dbbbd8b2db2e107ddabef2eeda84ad02da222d67d9ec8cf9d9c529f5d9a3840dd9653f2fd9521e35d95125ffd916e86ed8c55910d8465216d79fc674d6d5ce41d6632f34d654ba97d600ba5dd5b7f70fd56bb1fbd4d97a80d475fa2fd46a395dd40d082cd3c5372b
  | 7, 10 => 0xfe0093cffdce4572fd9c6aa0fd5df726fd1e6f8dfb914d86fb3a3182fb0e9d19facfa180fa7ade33fa6d2ca9fa06cc4ff9f3480af9c94e43f99343e1f992519bf9573119f9494da8f93ef24ef914e6e4f8b68fc1f7a0e262f75b0221f67d34d1f639bf58f56cdc74f53423d2f4ba3161f4694b06f44badfaf40e2feef30b003af2aadc43f2a762f1f264f621f19ff405f0b3f493f05a6807f03144f6efd50b66efc10a88ef7299a1ef59e4f5ef452113ef29b2a9eeefc172ede7aa4cedd8a7d4edc258afedb1d2a7ed8889f2ed853575ecb0752aec1a5c24ec1a55b1eb4787c7eae07d5bead28c38ea2a57a9e9d2a346e951c824e8b66f58e87e4c4ee8773174
  | 7, 11 => 0xfed634b2feb3b67dfe8e9fb3fe172c6a
  | 8, 0 => 0x2d137bb42c07c3d52c05ae5b2b1fd4852a68cb132a23fcd82a134ad9299e18fb295c36c628e43b1e28e371b928d33cda278bc27426e769e8263c19f425eb3ab625050bbd24582c842353bc64227c5c6322643afd211ed87820d44a151fdcceb81f62a8161ee09f861d6b14241d29cf891cf51ab41a69146e19cec221191da05119056fde18c949bb17beeb921783eafc166078f415ecdf7b155b231b14e4c63813e03d4013525e1412034bf411afeca81147512f10cf47f7100ddd37100673930ea43b7c0e5087eb0c5d09e50c3965cf0a7c280e0a1fa6d6072f7f9a06e4b0540681adb404da411702c61e3b01b3d98b0163536b00fde3970067243900274461
  | 8, 1 => 0x51e8ca485193eedc5148bef550a3d09e4fd860234fd261444ef8d9b44d7b386b4d6518eb4d2c78994c976bcf4bda97b44b9d19a84b8cf7014a54e6164a364cab49a58001488128734747e7a84729fcca462e36a1454ab35b451b37f9451304ac44a1f9124210a9cf41bedf38416b83fa41579f7d4129e34b40bb73743fa2db913f6bf1183f3c68383ea9d6383e70b6583d08017939a231d338b59803379bce513758d8c136703f8936407148360b263135fd664935d77e8e351f4ba534a6bbf3348ca9593415ef493380ffa732c6f1313271372f326090e231b11721316461b03158e5f72f407caf2eeb9d9e2ecb0af82e8161812df218ee2d9c2f0a2d8fa417
  | 8, 2 => 0x700d6a296fba63286e3f7d4d6ddf9bf86ddf391b6ccba2d86be59fe46ba5f3e66ba28d866aad1ab56a971b2969a020e9698745fb68cac95768afc7f866a00faf65c297b665a3f96a65a071736589e6d0655ad6176341849a6256236e6252acaa623d59bb61c4ca0961aab76f60de9ed75fe8db155fdbcaf95f9c88fb5f09e6af5ed814615e76f40d5e46c38d5e10b92b5d2960755d220a4f5cf92bd15c5f392f5c09abb45b104e755abc8ed05aa362225a659f515a3189ca5a2ad2705a10bfd658afec9556dcfc7456cab36255b56957555817c9546fb41b5464510053ad0ab15398c6f2536d36bc53203740530624a652f4ce4052c743405297923152877815
  | 8, 3 => 0x8bd5dd3d8b46ae338ab1aaa88a80765f8a59084f8a2e6d01892a4b05890870db88d988be887fc317887f6e96873abcfc87229b29869920c38679d8ee863e8dca855fe17684554d61843c13038379858d82912c5381825f16815e91d780761e007f1aac2e7e5546467e439ce07e29b6107e29734e7dbe67387caee35a7c6652a27be224367baf2bcd7b71e4607b6994847b4f81ea7b338a227a4a86af79fe75a079e8677d796de2c7781bbe8877d5462577545ac1771805597715c2df76ccd5727610422375ae762f73ed845973d6544573c806ee739aba4d7349f806733d97b772ddcc4d72b08f1671d18b37712eded3709007b3704c1f8870253891701382ee
  | 8, 4 => 0xb1b07a29b12b8a76b02a5e0aaf1e1cf4ae5f719fae168aa7adeac070ac857047aba938e9aba72f48aaab0016aa2928b5a9167427a8fc6209a8f285a3a8836763a7a34756a69ea38aa5fc59b5a3bc95ada2dc573ea22ad984a1893cd7a1227608a01ea3699fdffdca9ee876949d5b548d9d4346a79c8471599c702a6a9ac5a49b9a24df759a1ae87b99f35381999d40fd990916459856c76d980b97869749932f971b78fa96bfd52d95a94f0e94a40e8993ef512a936e5d7d92251e76913ca0a890f9253c90f3b9b090e558af90bb5efa906cc8fd9052b6639016997d8fb8059a8e9eb3de8d2ca4e58d1ef3018cf9d90f8cf5db518c2c63ac8bf9ac1f8bf8ef46
  | 8, 5 => 0xd980a4dad92f797bd8bf007fd8a058a1d86244efd76b586dd7575791d744e4e4d6416443d6324223d61f72c4d5aec1f7d57b2f68d513ef94d48b0d4ad4289873d33a43c5d303e22ad27afe95d18f0176d170931fd157a9bfd0a58c92d00db63ccf7e006acf2a06eace077de0cbeb459bcb9ed109cb56f0a8caa8a944ca6f605dca30b375ca247a61c99aa012c749d4ecc4c3a943c25b793ec1c7c6d9c0b1d38bc01f313fbfa849dfbdab94d2bd29a123bcfa3e40bceb6dddbcb47917bc61b383bc0b478bbba1d803baf6b536ba7e2584ba6412eab98e4a38b8a6039ab816bc4ab7f3667ab7304f88b6e81122b6b87180b56f8e82b521d7e2b2eae545b2de2e72
  | 8, 6 => 0xfc53be82fbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfa7de376fa46cffdfa3b72c5f88aecd1f7e6fda7f7705476f5fca222f5d284e5f4d26aa8f4ae1d67f4abbd70f47a2888f43ab31cf2d80fa1f2b6077af26ad793f1551f9cf14b696aefd70c9eef56e089ef463ff4eee682d4ee9ef714ee936416ee4e9137ee40ed3bed11c5d7eb9a0147eb96dffceb6e52dfe9b0e5b2e8d3dd55e7a23e5ee7923154e7474b58e6351d4ae5b3348ae5439b84e4ee52bee48b24f7e3db6be9e28d7487e1424fc0dffc3c88dff6d8e6df7e4a35df632782df333469deea97d0ded08536de1a2cf5dd836026dd2676c2dcdb46dbdb9cc1d4dacbd15ada3bba91da117184
  | 8, 7 => 0xff958801ff8781e4fea82cddfe1aa226fcfd74c7
  | 9, 0 => 0xf4ea3e47f1b3c92fe2409462dec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2b777c4cfb398956eac905a35abfe9dd5aa83b7faa4f402a5904481bd867a875885e9baae7be7163e6992b6f74d8b8bdc4328eb013d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4279c9ff6227957f712859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccfffffffffafafafa0000000000000000ffffffff00000000ffffffff00000000fff00000fff00000fff00000fff00000fa00fa00fa00fa00fa00fa00fa00fa00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffffffffffff0000000000000000
  | 0, 1 => 0xcccccccccccccccccccc0000cccc0000ffffffffc0c0c0c0ffffffffc0c0c0c0ffff0000ff000000ffff0000ff000000ffffffff00000000ffffff0000000000ff00ff00ff00ff00ff000000ff000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000f0f00000ffff0000f0f00000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xfffffffffffffffff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffff0000ffff0000ffff0000ffff0000fff0fff0faf0faf0fff0fff0faf0faf0fff0fff0fff0fff0fff00000fff00000f000f000f000f000f000f000f000f000ffffffff00000000ffff000000000000fafafafafafafafafafafafafafafafa
  | 0, 3 => 0x33333333333333333333333333333333ffffffffccccccccffff0000cccc000000ff00ff00ff00ff00ff00ff00ff00ff00000000ffffffff00000000ffffffffccccccccc0c0c0c0ccccccccc0c0c0c0ff000000ff000000ff000000ff000000fafafa00fafafa00fafafa00fafafa00f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 0, 4 => 0xff00ff00ff00ff00ffffff00ffffffc0c0c0c0c0c0c0c0c0c00000c0c00000ffff0000fafa0000ffff0000fafa0000fffffffffafafafaf0f0f0f0f0f0f0f0fafafafafafafafafafa0000fafa00000000ffff0000ffff0000ffff0000fffffffff0f0ccccc0c0ffff0000cccc00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 5 => 0xffffffffffffffffffff0000cccc0000f00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f0f0f000f0f0f000fafafafafafafafafafaaaaafafaaaaaff00ff00ff00ff00ff00ff00cc00cc00ffffffffcccccccc00000000000000000f0f0f0f0f0f0f0f0f0fffff0f0fffffffff0000ffff00000000ffff0000ffff
  | 0, 6 => 0xff00ff00ff00ff000000000000000000ff00ff00fa00fa00ff00ff00fa00fa00ccccccccc8c8c8c8ccccccccc8c8c8c8fffffffffafafafaffff0000fafa0000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffffffff0000ffff0000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffccffcc0000000000000000
  | 0, 7 => 0xfff0fff0fff0fff0fff0fff0fff0fff0fffa0000fffa0000fffa0000fffa000005050505050505050505050505050505ffffffffccccccccffffffffccccccccf0f00f0ff0f00f0ff0f00f0ff0f00f0fffffffffc0c0c0c0ffff0000c0c0000000000000333333330000ffff3333ffffffffffffccccccccff00ff00cc00cc00
  | 0, 8 => 0xff00ff00ff00ff0000ff00ff00ff00ffffff0000cccc0000ffff0000cccc0000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffffffaaaaaaaaffff0000aaaa0000fffffffffffffffff0f0f0f0f0f0f0f0fafafafafafafafa0000000000000000c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5fffffffff000f000fffffffff000f000
  | 0, 9 => 0xff0000ffff0000ffff0000ffff0000fffac8fac8fac8fac8c8c8c8c8c8c8c8c8f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ff00ff00ff00ff00ff00f000ff00f000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffff00000000fffff0f000000000ff00fa00ff00fa00ff00fa00ff00fa00fafa0000fafa0000fafa0000fafa0000
  | 0, 10 => 0xfffff0f0ccccc0c0fffff0f0ccccc0c0ccccccccccccccccccccffffccccffff00000000000000000000ffff0000fffff0f0f0f0f0f0f0f0000000000000000000000000ffffffff00000000ffff0000ffffffffffffffff0000ffff0000ffffffffffffffffffffff00ff00ff00ff00ffff0000ffff00000000000000000000
  | 0, 11 => 0xffff0000ffff0000f0f00000f0f00000f0f00000f0f00000ccccffccccccffccccccffccccccffccfffffffffafafafafffffffffafafafaffffffff00000000ffffffff0000fffffffffffff0f0f0f0fffffffff0f0f0f0fffffafafffffafafffffafafffffafafafaaaaafafaaaaafafaaaaafafaaaaa
  | 0, 12 => 0xffff0000f0000000ffff0000f0000000ff00ff00aa00aa00ff00ff00aa00aa00fafafafafafafafafafafafa00000000ffffffffffffffffffff0000f0f00000ffffaaaafafaaaaaffffaaaafafaaaaa0000ffff0000cccc0000ffff0000cccc00000000555555550000000055555555ffffffffff00ff00ffff0000ff000000
  | 0, 13 => 0xffccffccffccffcccccccccccccccccc000000003333333300000000333333330000ffff00ffffff0000ffff00ffffffffff0000ffff00ffffff0000ffff00ffaaffaaffaaffaaffaaaaaaaaaaaaaaaaffff0000ffcc0000ffff0000ffcc0000ffffff00ffffff00ffffff00ffffff00faaafaaafaaafaaafaaafaaafaaafaaa
  | 0, 14 => 0xf0f00000f0f0000ffff0000ffff0000ffff0000ff000000ffff0000ff00aaffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffcccc0000ffff00ffffff00ffffff0000ffff0000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0
  | 0, 15 => 0xff00ff00ff00ff33333333333333333030303030303030cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffffff00ffffff00ffff0000ffff00000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ffff0000ffff3333ffff0000ffff333333333030333330303333303033333030
  | 1, 0 => 0xfafafafafafafafaaaaaaaaaaaaaaaaa0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0acccccccccccccccccc00cc00cc00cc00fff0ff00fff0ff00fff0ff00fff0ff00aaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffffffffffeaeaeaeaffffffffeaeaeaeaccccccccccccccccc0c0c0c0c0c0c0c0
  | 1, 1 => 0x30303030303030303030303030303030ffff0000ffff0f0fffff0000ffff0f0fccccc0c0ccccc0c0ccccc0c0ccccc0c0fffff0f0fffff0f0ffff0000ffff000033333333333333333333000033330000ffccffccffccffccffccffccffccffccffffffffffccffccffffffffffccffccf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0
  | 1, 2 => 0xfffc0000fffc0000fffc0000fffc0000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff0000f0f00000fff0fff0ccc0ccc0fff0fff0ccc0ccc0aaffaaffaaffaaff0000000000000000ffff0000fff00000ffff0000fff00000cccccfcfcccccfcfcccccfcfcccccfcfaaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 3 => 0xf0f0fffff0f0ffff0000ffff0000ffffaaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfccccffffffffffffccccffffffffffffccccffff0000ffff0000ffff0000cccc0000ffff0f0fffff0f0fffff0000ffff0000fffff0f0fffff0f0fffff0f0fffff0f0ffffffffffffffffffffffff00000000
  | 1, 4 => 0xff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00000000003f3f3f3f000000003f3f3f3fccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fafafafaeaeaeaeafafafafaeaeaeaeaffff0000ffaa0000ffff0000ffaa0000aa00aa00aa00aa00ff00ff00ff00ff00fafafafafafafafafa00fa00fa00fa00
  | 1, 5 => 0xfffffffff0f0f0f0ffffffff00000000fffffffffafaaaaafffffffffafaaaaa00000f0f00000f0f00000f0f00000f0ffffffffffafafafaffffffff00000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0000ffff3333ffff0000ffff3333ffffffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff
  | 1, 6 => 0x330033003300333333333333333333fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffff00000000ffffcccc00000000ffffffffffffffffffff0000ff000000ff00ff00ff00ff00ff00ffffff00ffff333333333333333333003300330033000000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f0
  | 1, 7 => 0xcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdaaaaaaaaaaaaaaaafafafafafafafafaffffffffc8c8c8c8ffffffffc8c8c8c8ffff0000eeee0000ffff0000eeee0000fac8fac8fac8fac8fac8fac8fac8fac8aaafaaafaaafaaafaaafaaafaaafaaafcfcccfcccfcccfcccfcccfcccfcccfccccccccccccccccccccccc0c0ccccc0c0
  | 1, 8 => 0xfffffffffffffffffff00000fff00000ff00ff00ff00ff00ff00ff00ff000000fffffffffa00fa00fffffffffa00fa00ffffffffaaaaaaaa0000000000000000ff00ffffff00ffff0000ffff0000ffff00ff00ff00ff00ff00ff000000ff0000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffff0000fcfc0000ffff0000fcfc0000
  | 1, 9 => 0xcccccccccccccccccccccccccccc0000000000ff000000ff000000ff000000ffffff000fffff000fffff000fffff000ffafafafafafafafac8c8c8c8c8c8c8c8cccccccccfcfcfcfcccccccccfcfcfcfaaaafafaaaaafafaaaaafafaaaaafafaf0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffffffffffffffffcccccccc
  | 1, 10 => 0xffffffffccccccccf0f0f0f0c0c0c0c0aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb000f000f000f000f000f000f000f000ffafafafafa00fa00fafafafafa00fa00fffffffffaaafaaafffffffffaaafaaa000000ff000000ff0000ffff0000ffffcccccccccccccccccfcfcfcfcfcfcfcfaaaaaaaaaaaaaaaaffaaffaaffaaffaa
  | 1, 11 => 0xc0c0ccccc0c0ccccc0c0ccccc0c0cccccfcfcfcfcfcfcfcfccccccccccccccccaabbaabbaabbaabbaabbaabbaabbaabbffffffff05050505ffffffff05050505ffffffffff00ff00ffffffff0000000005055555050555550505555505055555cccccccccccccccccccccc00cccccc00ffffffffffffccccffff0000ffff0000
  | 1, 12 => 0xaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffffffffffffffff00ffffff0000000000000000000f0f0f0f0f0f0f0ffffffffffffffffffffff0f0fffff0f0fffffffffcfcfcfcfffffffffcfcfcfcffffccccffffccccffffccccffffcccc00000000050505050000000005050505
  | 1, 13 => 0xaaaaaaaaaaaaaaaaafafafafafafafaf000fffff000fffff000fffff000ffffffafafafac8c8c8c8fafafafac8c8c8c8fffffffff0f0f0f0ffff0000f0f00000ff00ff00ff00ff00ff00cc00ff00cc0032323232323232323232323232323232ffffffffff00ff00ffffffffff00ff00fffffffffafafafaffffffffaaaaaaaa
  | 1, 14 => 0xcccfcccfcccfcccfcccfcccfcccfcccfffffffffffccffccffffffffccccccccffffffff30303030ffffffff3030303033303330333033303330333033303330ffc0ffc0ffc0ffc0c0c0c0c0c0c0c0c00000ffff0f0fffff0000ffff0f0ffffffffafffafffafffafffafffafffafffafffffafafffffafaffff0000ffff0000
  | 1, 15 => 0xffff0000ffff0000cccc0000cccc0000000033330000333300003333000033330000ffff0000ffff0000000000000000fffffffffffffffffafafafafafafafaaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030ffff0000c0c00000ffff0000c0c00000
  | 2, 0 => 0xffffffffffff0000ffffffff00000000ffffccccffffccccccccccccccccccccfffff000fffff000fffff000fffff000ffffffffffff0000ffffffffffff0000ffffffffff000000ffffffffff000000000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffc
  | 2, 1 => 0xffff0000ffff0000ff000000ff000000000000000000000000000000fffffffffffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffeeeeeeeeffffffffeeeeeeeeffccccccffccccccffccccccffcccccc
  | 2, 2 => 0xffffffffffffffffff000000ff000000ccccffffccccffffccccffffccccffffffffffffffffffffccccccccccccccccfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffffffffffffffffffffccccffffcccc000000000000ffff000000000000ffffffff0000ffff0000f0f00000f0f00000
  | 2, 3 => 0xf0f00000f0f00000f0f00000f0f0000ffff0000ffff0000ffff00000000000000330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f000000000000000000ff000000ff000000ff000000ff0000ffffff00ffffff00ff00ff00ff00ff0000000000000000003333333333333333
  | 2, 4 => 0xff00ff00ff00ff00000000000000000000000000ff00ff0000000000ff00fffefefefefefefefefefefefefefefefe0000000000000000ff00ff00ff00ff00ffffffffffffffffffffffffffff0000ffffffffffffaaaaffffffffffffaaaafffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000
  | 2, 5 => 0xfffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffaaaaaaaaffffffff0000ffffffffffff0000fffffffffff0fffffff0fffffff0fffffff0ffffffffffaaffaaffffffffffaaffaafffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 2, 6 => 0xfffffffffffff0f0fffffffffffff0f0ffcc0000ffcc0000ffcc0000ffcc0000fffff0f0fffff0f0f0f0f0f0f0f0f0f00f000f000f000f000f000f000f000f00fffffffffffffffff000f000f000f00000f000f000f000f000f000f000f000f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40180802005
  | 6, 0, 0 => 0x20541006100158220b038283e0060207810100380182207078283a006058600c0a0e001808150401c360560882c2007030018081a0c81c0c0060202c300f0500182e040a82020166020542808008018081309018140060882020070780181c0d0401c140060602c0e0605001808090401c0c056
  | 6, 0, 1 => 0x882020180300182e040f0200e0a60202c581803001808151581c142a6088200c0a1480182e110581c0c0a6020200e06050a180818030284e00608820302605001808250401c0c0560b844100707829808150409002006020780e0a0e8018080b1181c0c006020200e0611015808210401c14006
  | 6, 0, 2 => 0x882c0c0a100018080b0c09814006020546c071a801808340401c0c0060b8441018030298220807828400061981016180300180832040402c006020546207050c18082f0401c142a6088600c0a0e80180815170181400608820300a0f8018080808058440060882c0e01050018080b1681814006
  | 6, 0, 3 => 0x20541007208018803c0a8fc140060b8102a36038198083e0101c0c0060205410161e8018780405860140060882c0e0f050018080b080600c006020207606050018083a0401c14006088203001050018081e0402840006020200e0a1c8018080b0302852006020546c070f801808151c01c14376
  | 6, 0, 4 => 0x205410071a815894080c01814006020246c070300182207030284e006021249007030018081503818144760b81016180302980846040402c00602110160703001808151b01c02006020546c0722801808440401c1e0060200c0407030018081e0581c14006020541043009098080b0c0283e006
  | 6, 0, 5 => 0x20d80e0611001808150401c9c0060207810070500180846041341400602054101600109808151b01840006021303006050018220b0c018140060205410060512d80815038183a0560202c300105001808151b01c3600608820300f05001808150401c3e0560200c101000801808460401c14306
  | 6, 0, 6 => 0x2208160600c006020546c0703015808150401c020560205410072281580815080583a006020c86c0703001808151f80802006020946c070300180844040600c0060213c0e060500180815040082c006088204607030018081e0406014006
  | 7, 0, 0 => 0x541058038183800700010ae150401c140070001010072b028aa0070001064081181c0c007000101a080302840007000102a43030283a547000c8100703028a6007000f00815040402c007000200e060514838007000f0082f0401c14007000102a510302840377000540e010507438007000f008080508044007000cc08320401c0c507000c82207030283a0070005c08150401c0c3d7
  | 7, 0, 1 => 0x10c6090401c0c00700010100703028c4007000102a0803080c200700010100a0f88044007000cc08320401c1e00700010c0080381814007000cc085f0401c0c0070001016072f018140070000022080c01814006000cc08151b01c0c00700010a20703028443770001010072e828440070017008150401c6a0070016c2a0803818140070016808150401c0c05700010b2082401c0c007
  | 7, 0, 2 => 0x1010680381844007001700815038183a007000108c0803858140070010078150401c1400700010ce0803818140070001064080801840007000102a3f0101c0c0070005c08030401c0c0a700010100703088c2007000f00846038283a0070017008150401c3e0070005c08320401c020a7000100c0a1007444007000102a083301c3e007000102a083281c0c00700010c8080381814007
  | 7, 0, 3 => 0x108c080302840007000102a07031ac3a0070005410100308038007000f0086a0401c14007000106408038181452700010d21a03028400070010008151f818140070005c2a0803804141c7000f0083204028400070005c64110401c0c0a7000380815040400e007000102a08038047a007000f008150401c14307000102a08039147a007000cc08320581c0c0070001010180302844007
  | 7, 0, 4 => 0x5c08080302840227000106406050803a00700010107103028e0007000f008150401c00427000102a083782840007000108c0803828dc0070001064080801c0c50700010100703028a45570005c08151f8480c0a700020200703088380070001064080507c40007000106408160600c00700010100703028da0070001064081601c0c0070005cbe0803818141c700010d8080381814007
  | 7, 0, 5 => 0x1064080801c1e00700010be080801c0c007000101007378284400700010100703028ee007000102a360801c0c007000f008320401c1450700010100703028ec00700054a20703028383770005c0815041980e067000f008150401cea00700010640803818c200700010060803804140070005c7804230200e0a7001d02e040a8200c207001cc08320401c1400700010e407030283a007
  | 7, 0, 6 => 0x10f8080380414007000c822080380414007000102a0803028f60070005422080801c0c0070001064081681814007000f00815041341400700010f4080381814007001d02e040401c0c227000102a080387c0042700010f20803828dc007000102a0803828f0007000cc08150387c3a007000380815038283a0070001064083401c0c0070005cb8040a8200e06700054100a0f88038007
  | 7, 0, 7 => 0x102a0703028fe37700010101803028aa007000102a0803828fc0070001012080801c0c007000f0085f0401c14007000102a0b0c018140070000008151b01c0c006000106408038283e507000200e0a0f88838007000102a070307400427000102a080810c0200700010100703028aa007000102a08039d43e0070001010073e82844007000102a140401c0c007000540c0a1007438007
  | 7, 0, 8 => 0x102a08030810c007000c810100381838007000102a07428283a00700011081a0381814007000102a080381906007000106407030283a5070001c0c0a0e88838007000541018030283800700010640b0801c0c00700010640803819040070005410680381838007002041c040a8200e00700010101a0c01814007000102a3f0404002007000f00815040080e0070001010074002844007
  | 7, 0, 9 => 0x106407078283a007000102a08039581400700010be07030283a0070001064080382916007000542208038283e007000108c8a0401c140070005c08320401814207000f008320581c1400700010100105080440070022408460401c1400700010100703208aa007000102a080101c3e007000f008150422014007000f008150401d0e00700010be08038283e00700010100703028a4007
  | 7, 0, 10 => 0xcc08250401c0c007000102a081181c0c00700010640b038283e007000f008150801c3a00700054100703028a60070005c66040a8200e1f70005c1c040a8200e0a7000102a07468283a007000101208038283e0070017008150401c02007000542207030283a007001a434070302838007000f0081e0401c140070017008150401c8a007000102a083301c02007000cc088c0401c0c007
  | 7, 0, 11 => 0xc80e0605074380070005c08150401c0c757000102a0803a4414007000541007378283800700010640803a0014007000101007030f444007000c810070507c380070005c66040a81c0c1d7000102a080381920007000106408039f4140070001010070523c440070005c2a0803028401c7000102a070321c3a0070017008151b01c0c007000111c080381814007000101207030283a007
  | 7, 0, 12 => 0x5410074002838007000102a08082580c0070001064080082840007000112a08038181400700000080b0c018140060005410073e82838007000cc0832040600c007000102a940401c140070005c08150401d0a0a70017008090401c0c007000cc0815041f440007001d02e150401c0c1c7000102a0703074009370005c100703028441c7000102a100387c3a0070001124080381814007
  | 7, 0, 13 => 0x3930150401c14007000102a070b0283a0070005c08150401d1a0a7000112e0803818140070001064080c098140070005c2a110401c0c0a7000f0080803828c4007000cc08150401c0c057000102a080801cdc0070005c0815040080e067000102a070d8283a007000102a081201c0c0070005c08320401c1e0a7000cc080803818aa007000cc08150581c0c0070001006080302840007
  | 7, 0, 14 => 0x102a080380400427000102a084e82840007000cc080803818a4007000cc0815038043a007000106408038291e007000102a0803914004270005c08090401c0c0a700054100105080380070027008460401c1400700044100b038181400700010f808030284000700011360803818140070001134080302840007000c8220803028400070005c78040a8202007700264105e0302838007
  | 7, 0, 15 => 0x5c0815042840e067000104a080801c0c007000101043030284454700010640803028520070005c0815040400e1f700010640803804145070005c640803818141c7000200e010508838007000102a0803804ea007001d078040a8200e007000106408038187a0070005c08320581c0c0a7000102a085001c0c0070017008150401c36007000101007030293e0070005c089e0a8200e067
  | 7, 1, 0 => 0x102a080101c8a007000102a083301840007000c82208038181450700010be08038041400700128640803818140070001026080381814007000102a0705074dc007000107e120302844007000f008150428c0e007000f008460402840007000541007030f438007001d008150401c3e007000cc08a20401c0c0070005c08150801c0c1d70005410070523c38007000f0088c0401c14007
  | 7, 1, 1 => 0x1012080380414007000111807030283a00700010106603818440070001152080381814007000102a0803aa0140070005c08150401c2c0a7000106408080600c007000114e07030294c0070005c78040a81c141d7000102a08038294a007000542208038041400700170081504018400070005c08150401c360a700010060803a9014007000102a080101c02007001d00815038183a007
  | 7, 1, 2 => 0x113c5f0401c0c00700010105e030295a007000c810070082838007002b008150401c0c007000f008320406014007000102a080801c0c057000102a08038195600700010100703029540070005c0815038283e1d700010640b038041400700010101003818aa007000102a0b0801c0c007000102a0803819040070005c66040a8200e017000c822080383c140070017008080381844007
  | 7, 1, 3 => 0x101007030296200700010100703029600070000008150401c0c056000c8220b0381814007000102a07078283a00700010101003818a4007000102a07520283a007000102a080382916007000102a10038043a007000102a10039143a007000f0080803828aa007000f008150581c14007000f15e150401c140070000c10070302838007002b808150401c0c0070005c66042f8200e067
  | 7, 1, 4 => 0x1010070507caa007000102a0b038283e0070001064b30381814007000cc08152881c0c377000106418030283a007000102a490801c0c00700010f208038181400700010644c0381814007001f010070302838007000102a7d050803a0070005c08150401c146e70017008250401c0c00700010643f0901814007000102a080382964007000f00815039d43a0070001064080c0283e007
  | 7, 1, 5 => 0x11660703028aa007000102a080308000427000cc0815030803a00700010641e0401c1400700010c6150401c0c007000f00815041600e007000116c082f01814007000100e0605074aa007000102a073a87c3a0070001064083301c0c007002d464080381814007000cc08150407c400070003808150402840007000f0080803828a400700054104303028385470001168080381814007
  | 7, 1, 6 => 0x102a085d81c0c007000102a080381974007000cc08070307444007000cc0815040600c0070001064080302840507000102a085c82840007000200c0a1008838007000102a070320c3a007000102a08031d4400070001010070507ca400700010640803ae014007000cc08080387c440070003808080382844007000102a08038296e007000547e1203028380070017008320401c0c007
  | 7, 1, 7 => 0x10be08030284000700010100742828440070001064440401c0c0070005c0815042f80e067000102a58038183a0070005c08150401c1e0a70005c08150401d480a70005c0815040400e017000101007031d4440070017008150401c0c0570005c0815040400e457002f40815040400e007000cc08bc0401c0c007000100e0605074a400700010100703088004270001012080386c14007
  | 7, 1, 8 => 0x10100203818440070005c08150581c0c0a70001064070302984007000f0081504040400070016808030401814007000cc08690d01c0c007000542208030284000700010640860818140070005c0832040600c0a70005c085f040400e067001d008150401c02007000102a0801018400070001180080381814007000102a0803afc7a0070005c0815041f4142070001064080782840007
  | 7, 1, 9 => 0x31408150401c0c007000cc08150401cde007000102a080387c00c47000102a510801c0c377000f008080801c440070005c081503818ea1d7000cc08320401c3e0070003808320401c1400700010640b030284000700010100746828440070005c78042f8200e0a700044100703028440070005c66040a8200c20700010100703029860070005c080803818145570001012080302840007
  | 7, 1, 10 => 0x102a10030803a0070032008150401c142a70005c085f0401c141f70005c08080381814527000118e0803818140070001064080383c14507000102a070307400c470005c081503804141d70001064c60381814007000f0089b0401c14007000102a080801d7e0070005c66040401c0c227000cc0832038183a007000101a080801c0c0070001010070321c44007000c810060508038007
  | 7, 1, 11 => 0x541007030700042700010060803818140070001010c903028aa0070001020070307444007000102a0803b2c1400700010640803a14140070005c085f03818141d7070102a08038280037800010100703328440070005c0815041600e0670001010100387c44007000000815040402c006000f008152881c1437700010640803818ea007000cc08150401cfa0070001064086481814007
  | 7, 1, 12 => 0x1064080101c0c007000c8100703028385070001010070d8284400700010100700828aa007000101a08038283e007000102a0b0380414007000cc0899041780c007000541007031d4380070005422080383c14007000102a51038283e377000119a0803818140070004410070c0181400700010640b0381814507000102a080381998007000f00815050803a0070001064080c00414007
  | 7, 1, 13 => 0x10640b0383c14007000f00832040400e007000102a0803a7414007000102a07009d43a007000101a07030283a0070001010070b02844007000c822080c01814007000102a0a0f8803a00700010640803a341400700010640803b3c140070005410074282838007000f008070507444007000f008150406014007000f00815041a00e007000cc08150400440007000103407030299c007
  | 7, 1, 14 => 0x102a0803b441400700044101a0381814007000102a0703074c20070005410020381838007000100e0a0f874440070005c0815680200e067000108c080801c0c00700010100700828a4007000c81007078283800700044100703028aa0070017c1007030283800700054220b03818140070005c6604190200e067000cc08080380444007000102a080387cc200700010d21a0801c0c007
  | 7, 1, 15 => 0x106410038183a0070034c08150401c0c0070005410070321c38007001d008150401840007000102a080801cde007000105e080381814007000102a0805080dc007000102ab30381814007000102a18030283a00700010100703029a4007000f008080382954007000f008690d01c140070001064080801c3e0070005410074682838007000cc08150401d1e0070005c0815040400c207
  | 7, 2, 0 => 0x5c78040401c14227000f00832038283a007000102a0803819ac007000102a082181c0c427000102a1203029aa0070001064080386c140070005410100387c38007001d00808038184400700010d21a038283e00700010100705088dc007000102a1e0401c14007000c8160703028380070005c78040a820142070016808151b01c0c007000102a086a01c0c0070005c08080801c0c227
  | 7, 2, 1 => 0xcdb6150401c0c0070005c081503028401d7000102a0803819b4007000cc08320401c02007000108c07030283a0070000022080383c1400600010640803b64140070004410072f018140070005c080d0401c0c0a7000106408038581400700054200703074380070005c0815040283e207001d02e3c0205410077000f008d80401c14007000f008790401c14007000102a0803b5c14007
  | 7, 2, 2 => 0x102a0803819ba007001d02e040a81c0c1d70005c085f0401c020a70005c0807030283a2270005c0815040600c0a70005c0815041a00e067001d02e040a8200e1f70005c08150401c0c6170005c0808038283e227000102a080c81c0c0070001064070507c3a00700010645f0401c0c0a70016c64080381814007000cc08030401c0c007000102a080380400c470037008150401c0c007
  | 7, 2, 3 => 0x102a073e8283a007000102a0803819c0007000102a07030298400700010100b0c018140070005c0832040400e067000101007078284400700010d40803818140070001010075202844007000101010038044400700000220b0381814006000f0089904178140070001010076f82844007000cc087c0401c0c0070016c100703028aa0070001010100391444007000102a086f02840007
  | 7, 2, 4 => 0xf008c00401c140070005c7804190200e0a7000102a510380414377000107c080801c0c007000102a5103a141437700011c6080c0181400700010100605080aa007000102a07400283a007000102a0b030284000700010107d050804400700010640803828dc0070038808150405814007000102a510101c0c00700011c2460401c14007000540e0a0f87438007000cc08150410c0c547
  | 7, 2, 5 => 0xcc08080308044007000106408730181400700011ca0b038181400700011325e030283a0070005c089e2f8200e06700000081e0401c1400600010160703028440070005c2a080801c0c1c7000101a080380414007000108c0803828002a7000102a063a8803a0070005c08690d01c0c0a7000102a0803029c8547000106407030284e0070022408151881c14007000cc08151f8480c007
  | 7, 2, 6 => 0x100e0105074440070003064080381814007000102a080801dd4007003a41c150401c140070001064080c01814507000102a0803804c20070005c08320401c141f7001d02a080381838007000100e063a87444007000f008150401c7a007003a008150401c0c00700010100605080a4007000102a0803819ce007000102a01050803a0070005c08460401c0c0a7000102a086481814007
  | 7, 2, 7 => 0x102a070523c3a007000101058038184400700010640803a90140070001064080801c02007000102a080387c7a0070001064080801c8a007000f008151581c1400700010100703028aa50700011e0080801c0c007000102a0803819de007002301007030283800700010100703029dc007000102a08083b40e00700011d80803818140070005c083203818141d70001064eb0381814007
  | 7, 2, 8 => 0x3d408150401c140070005c2a07030283a1c7000102a0803829e8007000102a0b0383c140070001016070c018140070005422080c018140070005c08150401d000a70001064083e82840007000102a07030f43a007000102a0803bcc1400700010100703029e40070005c2a08038283e1c70001064080c03c140070001006080801c0c007000102af10101c0c0070005c08150401cfa0a7
  | 7, 2, 9 => 0x3808f80401c14007000cc083204018400070005c0899041780c0a7000102a0803bdc14007000541007078283800700054100752028380070005410100380438007000113c150401c0c007000f008030401c1400700010f8080801c0c007000541010039143800700010640803028f6007000c822080801c0c00700010d21a038041400700010100707828aa007003d808150401c14007
  | 7, 2, 10 => 0x102a0803819f4007000f008150410c14547000102a081c01c140070005c085f0401814207000102a0803829f200700010160703028aa007000100608038283e007000f0087c0401c14007000c810180302838007000106407031d43a007000103c080381814007003a40803038181400700054107d0508038007000102a080308000c470005c0815040041420700010640b0c01814007
  | 7, 2, 11 => 0x5c08150401c148f7000c82208038283e00700010100703028a4fd70001064082c01c0c007000f00846040400e0070001010100308044007000100607030283a007001d02e040a8200e017000200e060515438007000107e03090181400700054160703028380070001010070308800c47000102a087e01c0c4270005c08080380414227000106407008283a007000102a07033ec3a007
  | 7, 2, 12 => 0xf008151f848140070001064080395814007000540e063a8743800700010f808038283e007
  | 8, 0, 0 => 0xb8102a0803804140080005c0815040400e0670205600080381814008020c82a080c01814008020541007033fc140080a8200e060507438008000102a070507c3a007020c9140803818140081e0102a080801c0c008000cc08150401c0200702054100703029fc008000102a080385814007198102a080381800508020c81007030283a00819811c2150401c0c008020540e06050803a008
  | 8, 0, 1 => 0x1e0102a07030283a0080001118080381814007020200e060508800548198102a08038184400802054a2080801c0c0080b8102a0803818142080005c78040a8200e0a70205410070302a040080ba6008150401c0c0a8001d008150401c0c007024042a080381814008000102a0803828dc007022646408038181400802054100703028aa0082d0102a082f018140080aa2810070302838008
  | 8, 0, 2 => 0x2054a208038283e008820102a080302840008000102a080801c02007000102a080801c8a007748102a510381814008818102a0803818140080005c081503818141d70205410100381800508710f008150401c14008023842a080801c0c0081e0102a510401c1400802054100703029aa0080005c08150401c141f74c8541007030283800802020e207030284400802054100703028a4008
  | 8, 0, 3 => 0x1981064150401c0c00802056100803818140081e0102a0803828002a802054100703028dc00802055e2080801c0c008838102a08038181400882010100703028440080229c100703028440080001064080c0181400702054a207030283a0084c0102a0803804140080205410078301814008000102a083e828400071e0102a080382800508024142a0803818140081e011c2150401c14008
  | 8, 0, 4 => 0x198102a3f0401c0c00802022140703028440080b8102a5f0401c0c0a82d0102a080801c0c008848cc08150401c0c008020540e060507400508000102a07031d43a007023842a07030283a008198102a082181c0c008748101a080381814008000cc081504018400070b8f008150401c0c0a80205410070507c0050800010100703028aa00702054104303a0014008000102a0b0381814007
  | 8, 0, 5 => 0x205618080381814008020541a0803818140080b8102a510401c0c0a80b810100703028440081e0102a080382844008000102a082c01c0c0070b8102a080302840008020541007030295a00802054100703029c80080a8200e06050700054800010100703028a40070b8102a0803c2c0c0a80205410100381844008000102a07008283a007198102a080d01c0c008000cc08080381844007
  | 8, 0, 6 => 0x20c8110a0381814008020540e0605074440080205410070302a220080b811c2150401c0c0a8020556c0803818140082d0102a07030283a008640f008150401c14008198102a08039780c0080205410070507c44008448102a08038181400802054100788018140082d0102a08038283e00802054110f03818140080205410070302a1c008868102a0803818140088201064080381814008
  | 8, 0, 7 => 0x20200f160302844008198102a0803c540c008198102a08038480c0080005c085f0401c0c0a78a0102a0803818140080205410102181c0c008898102a0803818140082e16808150401c0c008000102a08080184000719810d2150401c0c008020200e0605088e0008000102a080381800c470005c08150401c020a7020c82a080801c0c0080244864080381814008000cc08320401c0c007
  | 8, 0, 8 => 0x4c010100703028440081e0102a082181c14008020548c080381814008020fc060803818140080205411170381814008000f008150402840007198102a08038180037802054a208038041400802054101a0801c0c008021a42a1a03818140080001010100381844007020547e080801c0c0084c0102a0803028400080a822140703028380081e01064150401c1400802054a20803a1414008
  | 8, 0, 9 => 0x205632080381814008020541043038283e0080b8102a080381814228020c82a07030283a00802054100700828005080b854100703028380080205410070302a30008000101a080381814007000102a080507c400070b96808150401c0c0a8020200e0605080440081e0102a080d01c14008000102a510381814377020c82a08038283e008000f0080803828440071e0102a3f0401c14008
  | 8, 0, 10 => 0x198102a8a0401c0c008000100e060507444007000102a080c01814007020547e07030283a008000102a083401c0c0071e0102a080385814008020548607030283a008000102a0803818c200702054101a038283e0080001010070507c44007020547e08038283e0084e0102a080381814008000102a06050803a007198102a08038183a008748102a1a0381814008748102a3f0381814008
  | 8, 0, 11 => 0x2054101003c540c008000f008320401c140074c010640803818140081e0102a0803028400086d8102a0803818140080205410070302a3a008022642a082f01814008021a42a080801c0c0080205410710381814008024702a0803818140081e0102a080397814008020200e06050894c00802054100605080011b80205410070302a340080001064080801c0c007020541007030299c008
  | 8, 0, 12 => 0x20540e5e030283a0080005c08150401814207000108c0803818140070b81064150401c0c0a8020541006050823e0081e0101007030284400802054100700828440081e0102a0803828dc00802054101003818003781e010d2150401c140080005410100381838007020563c08038181400800010d21a0381814007020c8100703028400081981132150401c0c0082d0102a080380414008
  | 8, 0, 13 => 0xb8102a080d01c0c0a80238c64080381814008020554e0803818140080005c080803818142270b8102a3f0401c0c0a8000106407030283a007021a42a08038283e008000102a08039bc140071e0102a0803828003780a8200e0605080380080b8102a082181c0c0a8748102a080801c0c008000106408038283e0071e0102a0803c5414008020c8100b03818140081e0102a080384814008
  | 8, 0, 14 => 0x1e0102a08038283a008000540e0605074380070205514080801c0c0080214410070302844008020540f15030283a0080205410070507c00378910cc08150401c0c0080005410070507c38007000102a08039f414007020541010038183a0080205411210381814008021a42a07030283a008020541007900181400802054a2080302840008001d02e040a8200e0672d01012080381814008
  | 8, 0, 15 => 0xb8102a08039780c0a81e0102a8a0401c14008000102a0800828400070205406080381814008748102a07030283a008448f008150401c140081e010640803818140080001132082f01814007020c82a0803804140080b8102a089201c0c0a8918106408038181400802054100605080005080205410fc0801c0c008024482a080381814008748102a08038283e008023842a080302840008
  | 8, 1, 0 => 0x5c08320401c0c0a7190542208038181400802054101a0380414008200102a0803818140080001010070082844007020547e0803804140080205410070302a4c008020541010038187a008022642a080801c0c0080205411250801c0c00802054104303804140080205410070507c3a008020200e060508800508198102a08038180054802384100703028440082d0102a080386c14008
  | 8, 1, 1 => 0x2d0102a0803028400080005c2a0803818141c702056520803818140082e0cc08150401c0c008020c8a20803818140080b8102a0803c540c0a80b8102a08038480c0a8000102a08038187a007940102a080381814008020551407030283a0081e01132150401c14008000102a08038291e0070b810d2150401c0c0a80205410073781814008020540e060507401278021f02a080381814008
  | 8, 1, 2 => 0x10060803818140070b8102a0803818141d800010640803804140070205410078b01814008024b02a0803818140080a944100703028380080238464080381814008022642a07030283a0080bba408150401c0c0a82d010100703028440081e0102a460401c140080205410060508044008022642a08038283e008958cc08150401c0c008020200e060508800fd8950102a080381814008
  | 8, 1, 3 => 0x1e0102a080382800548000102a0821818145470205410070082800378000541007008283800700010f8080381814007000c82208038181400702054109603818140080b8102a8a0401c0c0a802054100703028fe0080a8200e0605070005087085410070302838008970cc08150401c0c00896810100703028440084e0f008150401c14008021a42a080380414008198102a088501c0c008
  | 8, 1, 4 => 0xf008460401c14007020541007008283a00802054101a03028400080001010060508044007020547e0803028400080239464080381814008020c8100703028440082e0102a080801c0c0080238c2a08038181400802054104303028400080b81132150401c0c0a8000102a3f09018140072d01064080381814008748102a080380414008020c82a0803028400080b8cc08150401c0c008
  | 8, 1, 5 => 0x21642a080801c0c00802054be080381814008020c810070c01814008020200e060514844008918102a080381814008020c82a0803818145080a8200e0605088380080202034070302844008020fc100703028440080017008150401c0c007000102a083301c0c007020540e060507400548820102a080801c0c00802020860703028440080205410102401c0c008020540e060507634008
  | 8, 1, 6 => 0x205410100381800428021a42a080302840008020c810430381814008020547e0803a901400802054120803818140080b8102a080801c0c008020200e5e03028440080001064080302840007820102a07030283a008198102a0803818400081e0102a088501c14008022642a080380414008820102a08038283e0080205410070302a3e008020565e080381814008020c82a080383c14008
  | 8, 1, 7 => 0x20561407030283a0080005410060508038007021a410070302844008020540e0605076600080b8f008150401c1400802054111503028400081905410070302838008710102a080381814008020c8101a0381814008000cc08150401c3e0070003808150401c14007020c87e0803818140081e0108c080381814008022642a0803a3414008020c8100703028aa008020c82a0b0381814008
  | 8, 1, 8 => 0x205410100101c0c0080b8102a08038283e008020200e06050880037800010640803818145070a82034070302838008748102a080302840008000200e0605088380070a8fc10070302838008000102a0803818ea0070205410079881814008020200f150302844008020200e1203028440080a82086070302838008000102a0803818004270205410060508000378000cc0815038183a007
  | 8, 1, 9 => 0xf00815040400e00702055140803028400084c0102a080801c0c008020200e0605074440080205668080381814008000102a080101c0c00702054113303818140080001064080383c1400700010be080381814007020c810072f01814008020541006050803a0080bc1008150401c0c0a8748101007030284400802054100605082640080b8102a07030283a0081e0102a081881c14008
  | 8, 1, 10 => 0x102a080801c3e007000c810070302838007578102a0803818140089a8102a080381814008020c810078a81814008020c810070901814008022281007030284400800010640b03818140070005c66040a8200e0670a8200e5e03028380080b8102a088501c0c0a8000102a08038190e00702055080803818140080001012080381814007021a4640803818140080202034072f01814008
  | 8, 1, 11 => 0x2d0102a0821818140080a8200f1503028380080226410070302844008022302a0803818140080a8200e120302838008968102a0803818140087481064080381814008820102a0803804140084c0102a08038283e008000102a10038183a007198102a510401c0c0083485410070302838008022642a080302840008023942a08038181400802055140803c54140081e0102a080382840008
  | 8, 1, 12 => 0xf00815038283a0072d0102a3f04018140080a8200e0605070003784c0102a07030283a008640102a080381814008
  | 9, 0, 0 => 0x205514080381814008020541007030283a008748102a080381814008020541007030280037800054100703028380070205410078a818140080205410070901814008021a42a08038181400800010640803818140070205410072f0181400802054101a03818140080001010070302844007020547e0803818140080205410430381814008000102a080302840007020c82a080381814008
  | 9, 0, 1 => 0x23842a08038181400802054a20803818140080005c08150401c0c0a71e0102a080381814008000102a07030283a007000102a08038283e0070205410070302840008000f008150401c140074c0102a080381814008000102a080801c0c0070b8102a080381814008000cc08150401c0c00702054110a0381814008820102a0803818140080205410070302800548022642a080381814008
  | 9, 0, 2 => 0x2054100703028440082d0102a080381814008000102a0803804140070205410070302800508
  | 10, 0, 0 => 0x102a080381814007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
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
  | 0, 0 => 0x3f0003f00000ff00ff0fc03fff3e00f8e00f8fc0f0f0f0c03e3f3cb03fe603fe60000000000000000000000000000ffffffffff00000000fff00000000000000000fffffc000000000000000ffcc000ff9803fc0000000000000f000f000003f3c3ffffffffff000000000000000000
  | 0, 1 => 0xe00f8e00f8fc0000000003e3f0000000000000ffffffffff0003f3c3fc00000000fff0000000fffc00000000000000fffffff00000000000fc000fc0000000000000fffc0000038e6038e6e38ccccccae39b8b2e03f0000000fff0000000fc03fc00fc000fc000000ffff000fffc03fc
  | 0, 2 => 0xffffffffffffffffff0000000000000ff00ff00003f3c3fffff00000fff0000000fffffc0003f0003f00000ffffff0ff9bfffffff00fff000000000000fffffc000000000000000ff00000fc0003f00000000000fff00000000000000003fe603fe6e38ffccffaff9bffff
  | 0, 3 => 0x1ff071ff0703f0f0f0f3fc1c0c34e00f8e00f8fff000000003e3f00003fff03ffffff0000fff0003fc03ffffffffff0000000000ffffffff0000000000fc0f0f0f0c0003f3c3fc000000000000000000fffc000003fe600000e38ffcc000ff9bfffc03f0003f000000000000fc03fc00
  | 0, 4 => 0x3fff03fffffffffffff0003ffff000000000000000000000003f00003fe600000fff0000000ff9bfc0003fe603fe6000ff00ff0fc03fff303fe603fe6e380000000ff9bfc0000000fffff000fffffff000003ffe00f800000fff000000003e3f000fc0fffc0fffff00ff00f03fc000c
  | 0, 5 => 0xfffffffffffff000000003e3f000000ff000fffffff0000ffc0003f003f0003f00000ff00000fc03fff003fe603fe6e38ccccccaff9bff2efc000fc000000ffff00003e003c8e00f8e00f8000000000000000000fc0fffc0ffffffffffff03fc03fffffff00000000fffffff000003ff
  | 0, 6 => 0xfc000fc0000000000000000000000000000000000ffff000ff9803fc000e0000e0fc0f0f0f0c0383f3cb03fe603fe6fff0000000ff9bfc00038e6038e6ffffffffffe39b8b2efffffffffffff0000000fffffc00e0000e0000000ffff00003e003c8fc0f8fc0f8000000000000000000
  | 0, 7 => 0xfff00fff00000ffffff0fffffffffffe600000e380000000fffffc00fc019fc0191c7003300500640000e00f8e00f8ffffffffff03e3f3cb03f00fc0ff00000ff00ffc03fc0c0000000000fff00000000003f0001ff071ff07000ffffffffc1c0fffe00f8e00f8000ffff00003e003c8
  | 0, 8 => 0xfc000fc000fff0000fff0003fc03e00f800000fff000000003e3f000000e0000e0e00f0c0f080383f3cb038e6038e6fff0000000e39b8800ffffffffff000ff00ff0fc03fff303fe603fe6000000000000000000fc019fc0191c7f033f050067f3c30000000000fffffffffffc0003f0
  | 0, 9 => 0xfc00003fff0000000ffffffc0003000e0000e0e00f0c0f080383f3cb0000000000000ff00ff0fc03f3f3fc000fc000000ff00000fffc03f003f0003f00fff00ff00f03fc000c0000000000fffff00ff000000000fc00000000000ffcc000fffc03fc03fe600000e380000000ff9bfc00
  | 0, 10 => 0xe00f800000fffff00ff003e3f3c3e00f8e00f8fc0fffffff03e3f3ff0000000000000fffffff000003ff03f0003f00000000000000000000ffffffffff0000000000fffffc00ffffffffff000fffffff000003ffffffffffff000ffff000fffc03fcfffff00000000000000000000000
  | 0, 11 => 0xfff0000000fffffc0003f00000000000000000fc03fc00e00f8fc0f8fc0fffff0c03e3f3ff03fe603fe6ffffffffffff9bffff0000000000ffffffffff000003ff03f0003f00fffffffffffc03fff3fffff03fe6fffffccffaffffffff03fe6038e6e38ccccccaff9bff2e
  | 0, 12 => 0xfff0000000fc0000000000000000000ffff000e398032c03fe603fe6e38ffccffa00000000fffffffffffff0000000fc03fc0003fe6038e6fffccccccaff9bff2e00000e00f8000fffffff000003cbfc719fc71900000000001c6474d1fc000fc000fff0000000fffc0000
  | 0, 13 => 0xfc0f8fc0f8fc0f0f0f0c03e3f3cb1ff071ff070000000000fc1c0c3403ffffffff000fffffff0003fffffffff03ffffff0000000fffffc0303fff03fffe38ccccccae39b8b2efc0f800000fff0000000fffff000ffffffc000fffffff000fffffffc038e6038e6e38ffccccaff9b8bfe
  | 0, 14 => 0xfc0ff000fffffff000003ff00000fc000000fffffff000003fc03fff03ffffffccccfffe39bff2f038e6038e6ffffffffffffffffffe00f8e00f8ffffffffff03e3f000fffff03ffffff0000000fffffc0003f00fffff000ffffffffc03ffff0000003f00000ff00ff0000003f3
  | 0, 15 => 0xfff0000fff0003fc031ff071ff070000f000f0fc000c30fc0fffc0ffffff0fff0f03fff3cfffffffc000fff0000000fffffc00fc0fffc0fffff000000003fc0000fffff000000000000000fffffc00fffff1ff07fff0000000fffffc341ff0703f0003f0f000f0fc1c0c30
  | 1, 0 => 0x3fe603fe6e38ccccccae39b8b2e000e6000e6fff00ff00f0398000ce00f8e00f8000f0f000003e003c8fff00fc000000ffff000fffffffc03fff038e6fffccccccae39bff2e038e6038e6e38fffffffe39b8bff038e6038e6ffffffffffe39bfbefe00f8e00f8000f000f000003f3c3
  | 1, 1 => 0x3f0003f000000f000f0fc000c30ffffffc0fffff0000000fffffc0ce00f800000fc0f000f0003e3f3c3fffff03f00fff0000000fffffc001ff071ff0703f0000000fc1c0c00fc0f8fc0f8fc0fffff0cfffff3fffc0f8fc0f8fffffffffffffff3ff03f0003f00000ff00ff00003f3c3
  | 1, 2 => 0xffff800000fc00000000fffffc00fff00fff00000ff00ff0fc03fff3fffff00000fff0000000fc03fc00e0000e0000000ffffff003e3f3cb03fff03fff000000000000000000fff0000000fff0000000fffffc00e00f8fc0fffc0f0fff0f03e3f3cf038e6038e6fffccccfffe39bff2f
  | 1, 3 => 0x3f00fffff000fffffff000003ff038e6038e6fffccccccaffffff2efc0ffe00f8ffff0f0f0c03fff3cbfffffe00f8ffffffffffffffffcbfffff00000fff000000003e3f000ffffffc0fffff0000000fffffc00fffff03f00fffff00ff0fffffff3ffffffffffffffffffff00000000
  | 1, 4 => 0xfc000fffff000ffffffffffc03ff00000fc000000ffff000000003fcffffffffff0000000000fffc0c3ce0000e0000000f0f0f0003e3f3cb038e6038e6e38ffccffae39bfbefff8e600000fff0000000ffff88000000000000000ffff000fffc03fc03fe603fe6000ffcc000ff9803fc
  | 1, 5 => 0x3f0003f00ffffffffff0000000003fe6038e6ffffffffffff9bff2e00000fc0ff00000ff00f0000000c03fe603fe6ffffffffff00000000038e603fffe38ccccfffe39b8b2f1ff07fffff000ffffffffc1c0ffffffff00000fff0000000fffc0000e00f8e00f8ffff0f0fff03e3ffcb
  | 1, 6 => 0x3f0703f0703f0f0f0f3fc1c0c34fff0003f00000ff00ff0fffffff30000000000ffff0f0f0c00000000fffffffffffff0000000fffc0000fc000fc000000ffffffffffc03ff1ff071ff070000f0f000fc1c003400000fff00000ffffff0000003ff0000003f00000fffffff000003f3
  | 1, 7 => 0xfc0f9fc0f9fc7f0f3f0d03e7f3cb038e6038e6e38ffccffaff9bffff000e0000e0ffffffffff0383f3cbe38fe00000fff0000000e3fbf800000e0000e0e00ffccf08ff9bf3ff038ff038fffffccccccfe39b8b2efc0f8fc0f8fc0f0fff0c03fff3cfe00f8e00f8fc0f000f0003e3f3c3
  | 1, 8 => 0xffffffffff0000000000fffffc00fc000fc000000ffff000fffc00000000000000ffffffffffff9803fc038e6038e6000000000000000000fc000fffff000fffffff000003ff03fff03ffffff00000000003fc0003f0003f00000f000f00fc03ffc3e3ff800000fff0000000ffe3fc00
  | 1, 9 => 0xe00f8e00f8fc0f0f0f0c03e3f0000000003fff0000000fff00000003fffff000fffff000000ffffffc0003fe603fe6e00f0c0f080383f3cbfc0fffc0fffc0f0f0f0c03fff3cf038e603fe6e38ffccffae39b8bff03f0003f00000ffffffffc03ffffffffffffffffffffffff03e3f3cb
  | 1, 10 => 0xe00f8e00f8000ff00ff00003f3c3038e6038e6e3fcfcfcfbff9f8f3e000ff000fffff000000f000000000000000000e38ffccffaff9803fc038e6038e6ffffffffffff9b8bfe0000003fff000fffffff000003ffe00f8e00f8ffff0fff0f03fff3cf038e6038e6e38ffffccaffff8bfe
  | 1, 11 => 0xe00f8000f0f0f0c0003f3cbfc0fffc0fffc0f0f0f0c03e3f3cb03fe703fe7e3fcccccfbe39b8f2efc019fc019ffffffffff00640000fc000fc000ffffffffff00000000fc019fc7191c73333335006400d1e00f8e00f8fc0f0f000003e3f3c8fffffe00f8fff0000000fffffc00
  | 1, 12 => 0x38e6038e6e38ccccccaffffffff03f0003f00000ff00ff0fc03fc00fffffffffffffffff000fffffffc0000000000fff00ff00f03fc000cfffffffffffffff00ff0fffffff3e3ff8e3ff8ffffffffffffe3fffbfffffe00f8ffff0f0f0cffffffcbfc019fc019000000000000640000
  | 1, 13 => 0x38e6038e6fffccffccfe3ff8b2e000fffffffffffffffff000003ff000e0000e0e38ffccffa0383f3cb03f0003f00fff0000000fc03fc00fc000fc000000f0f0000fffc03c803f0603f060380f0c0f2fc180c34fc000fc000fffffffffffffc03fc03fe603fe6ffffffffffe39b8b2e
  | 1, 14 => 0xe00ffe00ffffff0f0f0f03e3f3cbfc0f8fc0f8ffffffffff03e3f3cb03f0003f00fffffffffffc000c301ff001ff000000f0f0f0fc1c0c34fc000fc000000f000f000003f3c3fc0fffffff000fffffff03fc03fffffe6fffe6e38ffffffafffffffffffff03fe6fff0000000fffffc00
  | 1, 15 => 0xfffff00000fc0000000003e3f000000001ff070000f0f0f30000003400000fffff000000000000000000ffffffffffe38ffccffaff9bffff03fe603fe6e38ccccffae39bff2f03fff03fffe38ccccccae39bff2f03f0003f0003f0f0f0f3fc000c300000000000fff00000000003f000
  | 2, 0 => 0xfffff00000ffffffffff00000000fffffe00f8fc0f0f0f0c03e3f3cbfffff00000fffff00000fffffff0fffff00000fffffffffffffffc00fc00000000fffffffffffffc0000fc0fffc0ff000000000003fc000cffffffc0f8ffffffff0cffffffffffff8ffff8fc0ffffffcffffffff
  | 2, 1 => 0xfffff000000000000000fffc000000000000000000000000fffffffffff00fff00fffffffffffffffffffff00fff00000ffff000fffc03fc0000000000000ff00ff0fc03fff3e3ff8e3ff8fc0fff0ffcffe3fffbe38fee38feffffffffffe3fbfbeffc0f8e00f8fc0f0f0f0cfffff3cb
  | 2, 2 => 0xffffffffff0000000000fffc0000e00f8ffffffc0fffffff03e3f3fffffffffffffc0f0f0f0c03e3f3cbfffffffffffffffffffffc03fff3fffffffffffffffffffffffc03fcffffffffffffff0f0f0cffffffcb00000fffff0000000000000003fffffff000000000000000fc03fc00
  | 2, 3 => 0xfc0ff00000fff000000003fc0000fffff00000fff00000000000000003f0703f0703f00000f300000c00fffffe3ff8ffffff0ffcfffffffbfc0fffc0ff00000000000000000003fff00000fff00000000003fc00ffffffc000000ffff000fffc03fc000000000003f0f0f0f3fc1c0c34
  | 2, 4 => 0x3fff03fff00000000000000000003fff03fff00000000000003fc03e3ffee3ffeff8fffcffefffbffff0000000000000ffff000fffc03fcfffffffffffffffffffffffffc00fffff038e6ffffffffffffffff2efffffffffffc0fff0ffcffe3fffbffffffffff0000000000fc03fc00
  | 2, 5 => 0xffffffffff000ffffff0ffffffffffffffffffffffffffffe39b8b2e00000fffffffffffffff000003ffffffffff00fffffffff0ffffffffff8e6ff8e6ffffffffffffff8bfe03f0000000fffffffffffc03fc00fffffffffffc0fffff0cfffff3ffffffffc000fffffffffffffffffc
  | 2, 6 => 0xfffff03f00fffffffffffffffff3fc0f800000fc00000000fffff000fffff03f00000ff00ff0fc03fff3fc000fc00000000ff00003fc000cffffffffff000ff00000fc0003f003f0003f000000000ff00003fc03
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4bf284bf28249ff00ff0fca3fff3e09f8e09f8fc0f0f0f0c27e3f3cbffffffffff924aaaaaaf921242bf9249592495ffffffffff494d2c00fff6a000006db5555550fffffd406d2426d242410ffcc000ffb893fc4092840928240f000f0024a3f3c3ffffffffff924aaaaaaf921242bf
  | 0, 1 => 0xe09f8e09f8fc0f0f0f0c27e3f3cbd2dbdd2dbdffffffffff6defffc3ff6d700000fff5555550fffdbd409249592495ffffffffff494d2c00fd242fd242492ffff000fffc93fc278e6278e6e38ccccccae39b8b2edbfbd00000fff5555550fdeffd40fd242fd242492ffff000fffc93fc
  | 0, 2 => 0x6db55555506dedbd4042d2842d28249ff00ff06ca3ffc3fffff00000fff5555550fffffd40fff6afff6a6dbffffff0fffffffffff6afff6a6dbffffff0ffffffff4920049200000ff00000fca093f09249592495ffffffffff494d2c006ffee6ffeee79ffccffaffbbffff
  | 0, 3 => 0x1f6071f60703f0f0f0f3d81c0c34f2dfdf2dfdffffffffff6fefffcb02dbd02dbdb6d0000fff00036c036db6a6db6a0000000000b6b2d3ffc09b8c09b8fc0f0f0f0c25e3f3c3fd242000004925555000fffc91406ffee6d242e79ffcc550ffbbfffc4bf284bf28249ff00ff0fca3fff3
  | 0, 4 => 0x2dbd02dbdb6d0000fff00036c034092840928240f000f0024a3f3c3fffff00000fff5555550fffffd40ffffffffffb6dffaaffffeb3ffff6ffee6ffeee79ffccffaffbbffff00000fffff000aaaaaaf000002bff2dfd42d28fffff55ff06fefffc3b40d7b40d7db600ff00f035c000c
  | 0, 5 => 0xffffffffffffffffffffffffffff4929549295924ff0000ffca093f04bf284bf28249ff00ff0fca3fff36ffee6ffeee79ffccffaffbbfffffd242fd242492ffff000fffc93fcf2dfdf2dfd924aaaaaaf0202428bb40d7b40d7db600ff00f035c000cfffff00000924000000092124000
  | 0, 6 => 0xfd242fd242000aaaa000921002bcfd242fd242492ffff000fffc93fce09f8e09f8fc0f0f0f0c27e3f3cbffffffffffffffffffffffffffffb7cf7b7cf7ffffffffffebdfaf2efffffffffffffffffffffffffffff0040f0040492ffff0006fec93c8ffffffffff924aaaaaaf921242bf
  | 0, 7 => 0xfff6afff6a6dbffffff0fffffffffffee00000efb5555550fffffd409001190011186003300500440000f2dfdf2dfdffffffffff6fefffcb4bf28b40d724955aa55ffca3fd4cd2dbdd2dbdffffffffff6defffc30d2020d202000000000090100034f2dfdf2dfddb6ffffaaf6feed3cb
  | 0, 8 => 0xfd242fd242249aaaa55092112ebcf2dfd00000fff55555506feffd40609e8609e8e40f0c0f0827a3f3cbb7cf7b7cf7ffffffffffebdfaf2effffffffffb6dffaaffffeb3ffff6ffee6ffee820aa88aaa921242bfd0939d09393c6f033f0524e7f3c3db695db695fffffffffffdedbff0
  | 0, 9 => 0xfd24202dbd4925555aaffffc91436dbea6dbeae40fac8f08b7b3f3ff4bf284bf28249ff00ff0fca3fff3fd242fd242492ffff000fffc93fc4bf284bf28492aa55aa0914e42b39249592495ffffffffff494d2c00fd2426d242492ffdd000fffc93fc6ffee00000e795544550ffbbfd40
  | 0, 10 => 0xf2dfd42d28fffff55ff06fefffc3e09f8e09f8fc0f0f0f0c27e3f3cb00000000000000000000000000004bf284bf28000aa00aa0900242b36db6a6db6a0000000000b6b2d3ffffffffffff924aaaaaaf921242bfffffffffffdb6ffffaaffffed3fffffff00000924000000092124000
  | 0, 11 => 0x6db55555506dedbd404bf28000002495500550fca3fd40e09f8fdbfafc0fafaf0c27e3f3ffffffffffffffffffffffffffffff9249592495ffffffffff494d2c00dbfbddbfbdfffffffffffdeffff3fffff6ffeefffffddffaffffffff6ffee278e6e79ddccddaffbbff6e
  | 0, 12 => 0xdb69500000fff5555550fdedbd40b5042b5042492ffff000ebdc832c6ffee6ffeee79ffccffadb1b6ebffffffffffffffffffffffffffffffffff278e6fffddddddaffffff6e00000f2dfd000aaaaaaf0000028b48308483080000000000142050d1ff6d7ff6d7fffffffffffffdbffc
  | 0, 13 => 0xfdbfafdbfafc0fafaf0cb7f3f3ff0d2020d20200000000009010003400928fffff000aaaaaaf000242bffffff00928fff5555550fffffd4327dff27dfff3ccccceefe39bcb2ffffff00000fff5555550fffffd40ffffffd242fffffff550fffffffc6fae66fae6e38ffccccaffbb9bfe
  | 0, 14 => 0xb40d700000aa00f0000000c00000ff6d7000aaaaaaf000002bc27dff27dfff7dccccfffe39bef2f278e6278e6efbddddddaefffbf6ef2dfdf2dfdffffffffff6fefffcbfffff02dbdfff5555ffffffffd434bf28fffff249ffaaffffca3ffff000004bf28000aa00aa0000002b3
  | 0, 15 => 0x249000055000012c001f6071f60702d0f0a0f3d8100c34f49fff49ffff6f0fff0f27fff3cfffffffd242fffffff550fffffffcb40d7b40d7db600ff00f035c000cfffff00000fff5555550fffffd40fffff0d202fff5555550fffffd741f6070b60003f0f050f0d81c0c30
  | 1, 0 => 0x6ffee6ffeee38eecceeaf39bcbbfb40d7b40d7db600ff00f035c000ce09f8e09f8d80f0f0a0c27e2d3cbfff6afd2426dbffff550fffffffc27dff278e6f7dccccddae39bef2e278e6278e6e38ccccccae39b8b2ef7dfff7dffffffffffffefffffefe09f8e09f8b40f0a0f0c26a3f3cb
  | 1, 1 => 0xb6000b6000090f000f0d8000c30fffff24042fff5555550fffffd4ce09f840928fc0f050f0027e3f3c3fffff4bf28fffff55ff0fffffff31f6071f60703f0f0f0f3d81c0c34fdbfafdbfafd2fffff0cfffff3ffffffffffffffffffffffffffffff4bf284bf28249ff00ff0fca3fff3
  | 1, 2 => 0xffffa00000fdb5555550fffffd40fff6afff6a249ffaaff0feb3fffffffff00000fff5555550fffffd40f2d68f2d686dbffffff06fefffcb27dff27dff9248888aaf8212422ffffff00000fff5555550fffffd40e09f8f49fffc0f0faf0f27e3f3cf278e6278e6e79ccccddae39baf2e
  | 1, 3 => 0x4bf28fffff000aaaaaaf900242bf278e6278e6efbddddddaefffbf6ef49ffe09f8ff6f0f5f0c27fff3cbffffff2dfdffffffffffffffffcbfffff00000fff5555550fffffd40fffffb40d7fff55ff55ffffffd4cfffff4bf28fffff55ff0fffffff3ffffffffffffffffffffdb5f6ebf
  | 1, 4 => 0xfd242fffff492ffffaaffffc93ff00000fd242000aaaa000000002bc2d2422d24200000000009210003ce0968e09686c0f0f0f0027e3f3cb67dee67deee79ffccffaefbbffefffef700000fff5555550ffffbd402504225042492dddd000effc936c6ffee6ffeec30ffccaaaffbad3ff
  | 1, 5 => 0xdbfbddbfbdffffffffffd94f6eb3fffffb7cf7ffffffffffffffff6e00000b40d700000aa00f0000000cffffffffffffffffffffdb5f6ebf278e627dffe38cccceefe39b8b2f0d202fffff000aaaaaaf901002bffffff00000fff5555550fffffd40e09f8e09f8fc9f0f0f5c27e3ffcb
  | 1, 6 => 0x24050240503f05050f3480c0c00fff6a4bf286dbff55ff0fffffff39249592495ffffffffff494d2c00fffffffffffffffffffffffffffffd242fd242492ffff000fffc93fc1f6071f6070360f0f0a3d81c003400000fff6a000aaaaaa0000002bf00000dbfbd000aaaaaaf000002b3
  | 1, 7 => 0xf09f9f09f9fc6f0f3f0d27e7f3cb278e6278e6e79ddccddaefbbbf6ef2dfdf2dfdffffffffff6fefffcbf7dff00000fff5555550effffd406dbea6dbeae50ffccf08ffbbf3ff278f7278f7f3cccccccfe39b8b2ef49faf49fafd2f0fff0c27fff3cfe09f8e09f8fc0f0f0f0c27e3f3cb
  | 1, 8 => 0xfffffffffffffffffffffffffffffd242fd242492ffff000fffc93fcff6d7ff6d7fffffffffffffdbffcb7cf7b7cf7924aaaaaaf8212022efd242fffff000aaaaaaf921002bf02dbd02dbdb6d0000fff00036c034bf284bf28249ff00ff0fca3fff3fbffd00000fff5555550ffeffd40
  | 1, 9 => 0xe09f8e09f8fc0f0f0f0c27e3f3cb0000002dbd0000000aaf00000003fffff00095fff555555ffffffd406ffee6ffeee60fac8faab7b3f3ffe49fae49fafc0f0f0f0c27f3f3cf278e66ffeee38eecceeae39b8bbf4bf284bf28249ff00ff0fca3fff3ffffffffffffffffffffffffffff
  | 1, 10 => 0xf2dfdf2dfdb6dffaafff6ea3ffcb278e6278e6e3bcdcdcdaeb9f8f2e0009500095924000000f000000006f6c66f6c6e79ffccffaffb9bffcffef7ffef7ffffffffffffffbffe0000002dbd0000000aaf00000003e09f8e09f8fd2f0f5f0c27eff3cb278e6278e6ebaddddccaefff9b6e
  | 1, 11 => 0x40928e09f8240f0a0f0c24a3f3cbf49fff49fffe4f0faf0f27f3f3cf27ce727ce7e3dcccccfbe39b8f2e9249592495ffffffffff494d2c00ff6d7ff6d7ffffffffffdb5d2ebc90011d8719186223322500440091e09f8e09f8fc0f0f0f0c27e3f3cbffffff2dfdffffffffffffffffcb
  | 1, 12 => 0x278e6278e6e38ccccccae7bb9b6e4bf284bf28249ff00ff0fca3fff3ffffffffffffffffffffffffffff00000000004920055000014c0000fffffffffffffffffffffffffffffbffdfbffdffffffffffffeffffbfffffe09f8ffff5f5f5cffffffcb0000000000000000000000000000
  | 1, 13 => 0x278e6278e6ebaccddccae3df8b2e00095fffff924aaaaaaf000002bf62dec62dece79ffccffa6fabffcbdbfbddbfbdfffffffffffdeffff3fd242fd242492ffff000fffc93fc0f6060f6060390f0c0f2d8180c34ff6d7ff6d7fffffffffffffdbffcfffffffffffffffffffffbdfefbf
  | 1, 14 => 0xe09fde09fdfe4f0f0f0f27e3f3cbffffffffffffffffffffffffffff9b6959b695ffffffffffd94d2c301f6021f60201b0f0f0f0d81c0c34fdb6afdb6a240faaaf00b6b3f3ff24042fffff000aaaaaaf021002bffffeefffeeefbffffffafffffffffffff6ffeefffffddffaffffffff
  | 1, 15 => 0xfffff00000fe45050500b7f3f140000001f6070000a0a0a30000003400000fffff000aaaaaaf000002bffffffffffff7dffeefffffbbffff27dee27deee79ccccffae39bef2f279ee279eee38ccccccae39bcb2f1b6051b60503f0f0f0f3d80c0c30d2dbd00000fff55555506deffd40
  | 2, 0 => 0xfffff92495ffffffffffdb5f6c00fffffe09f8fe4f0f0f0cb7f3f3cbfffff49200fffff55550fffffff0fffff92495fffffffffffffffd40ff6d792495fffffffffffffdbd40240422404200000000000210000cffffffdbfaffffffff5cffffffffffffaffffafdbffffffcffffffff
  | 2, 1 => 0xfffff00000db65555000fffed1400000000000000000000024a09140fffffffffffffffffffffffffffffff6afff6a492ffffaa0fffed3ff000000000024955005506ca1bd40ebff8ebff8fc9fff0ffcffe3fffbf7dfff7dffffffffffffefffffeffdbfae09f8fd2f5f5f0cfffff3cb
  | 2, 2 => 0xffffffffffdb6ffffaaffffed3ffe09f8ffffffc0fafafaf27e3f3fffffffffffffe4fafafafb7f3f3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000006db6a0000000000000002bffffff00000b6d5500550feb3fd40
  | 2, 3 => 0xb40d700000db60055000035c0000fffff00000fff5555550db5f6c00024050240502d00000f300000c00fffffebff8ffffff5ffcfffffffbb40d7b40d792400aa00f0210000c02dbd00000b6d000055000036c00ffffffd242db6ffff000fffed3fc000000000001b0505050480c0c00
  | 2, 4 => 0x2dbd02dbd9240000aaf000240030092800928000000000000024003efffeefffeff9fffcffefffbffff000000000049255550006dec9140fffffffffffffffffffffffffffffffffb7cf7ffffffffffffffff6efffffffffffedfffaffffff3ffffffffffffffb6dffaaffffeb3ffff
  | 2, 5 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffbdfefbf92495fffffffffffffff494d2ebfffffffff6afffffffff0ffffffffffef7ffef7ffffffffffffffbffedbfbd92495fffffffffffdeffd40ffffffffffff6fffffaffffff3fffffffff6d7fffffffffffffffffc
  | 2, 6 => 0xfffffdbfbdfffffffffffffffff3fdbfa00000fd25555500fffff140fffff4bf28b6dff00ff0feb3fff3b4042b404249200ff000035c000cffffffffff924ffaaaaffeb2d3ff02d2802d282490000ff000036c03
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 310 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 310 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 310 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 310 then wireAt i else 0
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
  | 6 => 80
  | 7 => 840
  | 8 => 699
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd1c38146cbc5cdd4c9657880c7275fd7c20c95bec12008d8c0383de8bfac406abd3cdf7bbccdece7aa42ef71aa3df779a8a1c487a28898419e54109398e0c72193487e0092f8302b8e552de189a2c32f896a180982eb176c7ef481c2790245a678fb6067775e8e3075f2c74e6f6620d364b4477462ef6bb3623e26a660d319805e8e8cdf540ceedd515af04d496d74c1470b79f3466de46c45dfce3844ab249f40ea930b3d093e9e3cbe0af939299cc437315af53657a88332bde88b32889e012f40cafe2ca37a182bd6d9d02aa6b3f91bfc2181194a22f118f4f34617b2840c142a1e831242e96b0e5d17100544f76504a3defa044b006d03d69b30017645dc
  | 6, 1 => 0xfea6980ffe5de8aafc1e5390fbb9981dfaad1b2ff790db86f42767d3f3c60c74f12c9683f12b7a0df0f3e319ec7b1870ea0cd45ee720e98fd65daa0ad3fd54b6
  | 7, 0 => 0x12344f22120d0f3e11cfb3ee11ae482d1198f4e61164664f11427efe112d10cb1112ecc41102627c10d0e7411090d493105fae6e0ff491300f965d070f951dac0e657e930e262e370e02eb100ddfc2d80dcbec5d0d943bdc0d69f8b30d3e6d8d0cf472090c51f0e90c495abd0bc14fd20bb538790ac65b250ac27edd0a606dbb0a448bfe09e905690990f8f6098da50008ff991c08ff05a5080ed28007c60d1107682a9a0703f3cf06702c4b0645cb3f05c9580405b5f86d04bc7839046c56c7046b9328044f8bc203b4ae7b036ac18802af72fa0285c8da01f65bcb01c8edaf01c0a2e701b3d98b0184448501701e9d01520e1400e3454100a4a32e0015540f
  | 7, 1 => 0x2225308921954f87214d3cad2141864720e5525020b904b82095c482208cfc252086e9f0206c5824205b4efb200418631fc888ca1fc4db351f83d1e61e7de7211e2164a41dfae3f81dd4bdf31d3f06c81cbc460c1cb72b1e1caf01861cadccc41c1b4f211bf5e1041bd8fca61b87cea61b8667f21b6db82a1b69c1021acc24da1abab8251aa030a61a88e08b1a1c587a19f6988819a027c1196f8b131931313f190d62d618f6745818c949bb18b82046185335d217bbf6e5178e88c9175f864b1713d53d166030cc165ad6cc15e7beba157da31b153fddbe15323cde152e3375146ac20b13fbf5b413db80c41362b7d013525e1413502a1512468c3812373fbc
  | 7, 2 => 0x31fa49f931cb1f3231b1172131aadfd9318571bc30e893b330e2f8b830d9df5d30be63353070eca330166e862f8b44352f3496002f30353c2eecde952e7c20bb2e798a092e2d98992e17c79a2e10974f2d8fa4172d4018832d3c4e342c89e7172c7c665d2c46766c2c43a7dc2bc41b672b2ee6b12a97ccdf29e3487529d8b8d1295c36c6293cc1c128a985ec289e16f4288b870328727a44283e128927c6d074279c9ff6278bc274276fbca327085b02268b58172688b817265d7657262b31af2604191425c8bcd8259602d1255ab8c624c2e8a5247802a9244d864023f5a4db2372d72e2353bc6422ee679722e324e622e2f89f22776461222f34b6222e29c8
  | 7, 3 => 0x463687bd46168c2a45d30e8d449cab7f446036eb44589164442856a043d6326943c02be143bd295142c7018d41d6072441add06c4128b85840cb0ceb406aa8ad4033e5453fbaa9753f3928bc3f0ca2f23ee490dc3ec585cf3e9e3d9f3e87bd2c3e53053f3e3916a43e2da7ac3e1cca2a3dba3af33d1524cf3cc63f523c97ebba3c87c1cc3c6ac7813c3132a73c09677a3b8dcaae3b6da702395d73d2393070e13927368d3926d0fb3806f51937f4cfd037d18db7376fefa537235dc336e9b4de36d57e9336d116ff36b12748367e9fd23652973f35eadfb335d2ac5935bd43ca35182b3f3449995d33a2557d338ca3333278888632607e9c3245056c3233e70f
  | 7, 4 => 0x5ddd122b5dd98a345d81b6995d5a98975d2738d75c8581a55c5f392f5c5e381e5c19f3645bc1c96e5ba40c035a82492a5a3f1ea55a25d2055a1e2c7e59fde2ca59e3e2aa59dc71bd596ccb5f594ce2995843081a5821f3d65772d45e5758950457542c3157105f8756f8a74456a319c955fa010c54c4408554ac1808549851f05442c475543b8d5a53d021ab52dcf23652a7a7ac528bda6c5263eb3150a3d09e505c8c794fd735c54f29e0d14f0922304eed048a4ee0a3f94e282d064deb255e4d7ce0cc4d63dae54d5727714cdeec904cafc42b4ca8ccdc4b55cbb84b3d3eb34af7ca634a50ca2949f3b1cf49dd75b747d49624474f6aeb46c0e4b8467018b6
  | 7, 5 => 0x759330d27567283f754e146e74e74fc97497e3b57415c86473a2ad4573712899736ca2e3730835df729ab36a72378e61720bcf6a71edc8d670833a4e7047e4446f8d73826ed607c66e86f26e6e22c4436e0e32f76de78ef06d463c936cf2899a6c6df3a36c543ca86c269d1a6ba88bf96b22d03f6b00bbd16ac05b686a53d13d6a2a681b6903158268ca457668c92074689eea7668810486686064eb67f37be9679e922067274c9366991e536692345d668cee176613f98e65a0717364e9940364bc79c564900777646f49c663e0daa363b18318639ff5ea62d1bbfe62ccf2c4603d677f6039df885fd8ab745fb94ce95ef28c9d5ec9c80b5e7a48b85e050166
  | 7, 6 => 0x89a81592898c180c896d434e8959ec9e89250e1088e8d01d88cdd0f988a5e1be880948ff86a4b7d68698f625867a8758854b18bd848f9194847892e4846045eb842f35f48418d0d183b60a8a83af9dc383a1def0837e504a82eac36982649a208225cf018159c9f08141899c80b062338031dae57fb9f8d37f570ff07f1aac2e7f19fcc57f16c98d7ef8e5e47eeebb767ebd748f7e36f1407d87add67cc47f257caee35a7c8e66227c09507f7b873a9a7b643d287b4e4f277b4e07a07b3c6fc47b2246947b0f8c1579fe75a079b41a4378af36c178975718780e3b137753c4ef770b5dba770960d076abe47e768628ac7679e2cb765476527603029975ccf837
  | 7, 7 => 0x9dede79d9dbfc3e49d693aad9d1cd3b69d1992669b69b2ca9a552cae9a08239c99ffa31e99a96ef6998ff080993b1e98993a63059932bd7e98ede3119854f47e979656a2975b89c19757991a9729037a96e4dc7b9687310e9667385795faf2c59582e9cd94b4569094a40e8993f85ae693da54a192540fdd9254013c91bbdcff91a06b6c919a97cf91607a009113a2ba90faa97290dddfdf90b1d74c90ab79298f3d7c9e8f212ce38f1371988ef38f198eebe2598eb62a0d8e9bbc688e8552348deb1aab8dd487ef8d9a8b918d4c72af8d3c171e8cdd274a8c85d2718c3f7de58b9293518b0637128b05909f8afb01f28ac96ee18a89fb078a891d648a6c67b3
  | 7, 8 => 0xb47d6c8bb444604cb398956eb2df2d80b2b73e45b2a24827b11e3baab01f7f16af586127aef18a41aedcd46bae5f719fadc0bf04aceb1a79ac82173dabfe9dd5abc4f88baa706fdcaa24efd1a9c9ca00a9b78b09a8f8dfb4a8aff8bca84c7657a7d3d57ba7c9973aa75735b5a6eefa16a6b39975a6b27d86a6988a60a6971700a64fa368a5b7b460a56f79faa5577d20a544fc09a4f402a5a4e4364da4dddfcfa4b44592a488fc3ea47cfc61a454e127a3120dc9a30fcab5a2fcfb56a2d4b0bba2d128c4a23cb56ba20951b7a1bba7cca17419bfa142b25ea113d58ea0d51631a095c7ca9fdc60179ef5815a9eeddbd39ee8402f9ecddde99e8796ad9e357276
  | 7, 9 => 0xc4c92326c403ad38c3d0f86dc3a53f24c37cf984c33a5035c2cd0c77c28fa58bc1e6d52bc1ae50e5c18604b2c1609695c13a6001c11c134cc03691f8c02dd430bfa849dfbf40bc43bda6d551bd9f2fcabd816734bd67066dbcb49530bc9c0c5fbc4b637fbc0b478bbbf8801ebbc864ccbb907953bb70eca8bae5d9d9bace1b3bba7b8fd8ba79e0acba4cdd92ba188cf6ba0d184db9ef4e69b8f1c043b89a4bd5b88be143b8644173b8326cf4b8154242b801eb92b7abe818b7a1f54db7a087e6b78e6097b777c4cfb7599c14b739b4d9b72f2cf1b6a4b5a0b5f18713b5a4d64fb55e57c8b5582c3eb5371cfab5179399b51290e2b50b2473b4acccbbb4851212
  | 7, 10 => 0xd57f5945d4f9c91cd3c8e790d39c51fed3984e2ad3162454d2f69725d2a1eb78d28a48fcd1d4c5dad1b7c9a9d1b12bfdd168923cd10f2d3ad0b8e0d9d0b0375cd065c1dad02833bad008803ecfb91ec9cf7d1525cf765337cf1008b0ce9ae0cdce91621dce588b85ce29dc8dce143b7dce08cc85cdf784aecdd1fc9ccdbe22e3cdbd0c68cd9d804ecd955fcccd88a925cd886acdcd679067cd3d5fe9cc731093cc478247cc446739cbedf5bbcbc4d2aacb37e1d1caf4f3c1caed72a9caa72451ca1b98ddc9911ba5c8783d8cc846cefdc81f2730c7e261f9c6ac3bd8c639282cc6380503c5d810bac5c6048cc5c05a0ac5bb06c0c55a2346c52bf8d3c506b13d
  | 7, 11 => 0xe5fd3d0de4d3fea7e485ba91e4205b86e4002b32e3d9d697e3ce679fe3ba8fd6e35afae6e32d1106e2e25028e2409462e238abade22b9f69e2269ec9e2134819e1e0b96de1da975ce0f8803fe0e30f86e0574793e02ea024dfcc4edcdfcb4a15df806419df5e8ecfdf4694d9dec127e9dea4f440de8d753ade635fcdde1a2cf5dda7b50cdd1950dedd191330dc71d6f2dc3ecb7bdc1e7956dc185a64dbef145fdb8b9fa6db640746db57c61adb357291db126aabdae8fa02dacbd15ada7d8061da706628da17b84ad98405e5d969bdaed8c02ba6d7afbafdd7974617d74b9fccd739dc77d72631afd723b091d70e2367d633f60ad63069a2d61f72c4d5b7368b
  | 7, 12 => 0xfcead502fca4eae2fc79fb90fc5978d2fc4d47a0fc09642efbc92630faa06856fa2ef616f9ecf24cf9b12052f98e71acf93bfedcf905cab7f8e64c69f8b91f79f87c35dcf7cea0c2f7cb9982f7aedcd5f6be1b59f6ba9977f64e45d9f6344dd9f5e99d22f4c4b163f494a606f48dc47df3e928d1f273bf4af24d3e18f23eb278f17ea517f1750b6bf14b696af08ed41fefc08131ef485ecbef13969deefdf988ee9f484bee936416ee5c41c7ee573222ed755617ed145c1aecb34149eca9b022ec4ed445ec3446d8ec296628ebe4d77feb9028f0eb4741f8eab87239e984822be95de944e92cd22be8d3dd55e7e1bd1ee776c717e7474b58e6cc7cd7e69ebdf2
  | 7, 13 => 0xffdf9f6affa51c9eff68985bfe611dbdfd714dd6fd3b8b21fd115b82fcef2995
  | 8, 0 => 0x1203cd3d11f56dd811aa665d1148f4dd1134d98b10fb98ac10bf01891082a12f0fd78a7a0f3fa5900f3ad1d20f0eb80d0e1ba54d0e0815b50d82bce40d1f0d050ca67d530c96cc030c8c6ab90c773f860c0d30c80bfe0a830b19813b0b15f2c70b0609310abeb7b10a944c7d0a7b81a90a6e173a0a4627ff0a2c156509de22d10958a75709362f25091c8009090539cd0878a5cf0833f08107db97c806f8520306eb5efe069910f8068a022606313f6305dedabf053879fc05133d1404d9263804c06354048b09aa0449746d040b5797039fa6b5030b9f2e02dc474402b2e7c0029f3d0301dbcf0801919714011ae94c0102193100e490f200e34df100ddf2a3
  | 8, 1 => 0x26e82b01265163082629e4ba2603f20d25cf8ed2254a64ef252c39f924ebbc022406283b23d66c0123c8f7f1237cdf752337f35b22e2f89f22cbe4a522a83ace224ab55922360e0b217a73ff20d53b2f209f677720413c61200b12611fd5b8b71f714bb31f598dcd1f233dd11f1de2f31e7b260f1e4a28f41dedaf2f1d6cc1251d12c60c1cb620801c4f9d401c28a1b01c21cf931bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51ab270b81ab0bdc01a80a4a9194af0fa18f6971718d249fc179e92531795e897168f19c1165c071915c9f8f4154785901526407d144d75e413e066d313d5d67113aaf2721398ef5013741cbf13172ba712afea60127e0843
  | 8, 2 => 0x3bef7fd43bec44403b7a38d33b6203c23ac240543ab903833a9b4ae03a93fdb63a5d6d8d39d18c6139b58883394fb8b438fa1ff637db8c59378e462f37839df3375cae67373921053674907336650291357b370535758c3a353ad8eb351f28e734f24128340a2dc333fa8a6f321af59831cd2cc2315b8c383157935130f8a76830290db42efb36e42ee480802e61dab42e5ad0f42de250752dc2dfc42d85324f2d4e7c4a2c6412602c54b4db2b7606152b6edaf12b61d0852b57d14a2af013f42adb030f2a709c152a4383fa2a03bd0c29c146902993b03c298a64c9294880552946da27292cd5a028f77bf628c93b4a27dc96a027b71d742770017727335ae8
  | 8, 3 => 0x53580fea52d9dbb35288adbf5259d3f65169f3c25146eedb511d5b6650f2b44d4fb656414f8c4ec84f47666b4f3dc68f4f23b3f54ddd2f934d654bd94d60ad1d4d1f0d0a4c197ce34beff0934b8bd0864b7de2204a225d604982a83a48c49ed0485d335648262bfc4824f9f147e83f4847aa8650479eb2bf4732c7a14719203d465611ed460f732745c4a49d455186bb44cc331244bce07c43ce3f7143007ac441a5e6104157e9544127055140fbaa5140e84f8e404f1c0b404bf1994004bb263ff68f7c3fb6052e3f50d7483ef803273e95daab3e8e344a3dc259163d5b38783d4653de3d421e443cecc7523cc3a4413c82caf53c72e43a3c47a3c83c1a0eb1
  | 8, 4 => 0x6ce1db266c6fb5386c3fb0cc6c2af9786bdfc9916b6945db69f7689d6990f250696c7d4d686b79bd67c38335670c27f966d67f93668492776673a3f36633c4bb661c891c65a9e554658d4dec657e3cb1650d018564fe0ced64cd5747642c250c640b0b2163e0daa3638c7ff9632cf89862e4a82461f6fab761cbcfb861ba2ea6619d587e61437d3a611f4c9560e283725faa0f485f0070025ec4e5225dfdfb1f5df356535df314645cd9d4965ccd19515c2d31435b9300ff5b642e405aec5f875ab1743c5aa50f23595bcad858d9d4175843cc1457f54dac57071c3856f6dacc56d70d6f56be7b5a56bc14ea55deacc354faa4b6547a381d5400471053af9a6d
  | 8, 5 => 0x800163fe7fd0a08c7f4e6f717f3218677edfe1557eb1fcf27e66cd0b7e22d36f7e1a41d17d7af2fe7cd1c3137c5b23ec7c493b477bf5a68f7b34b1e67b0410d47a915ed17a7d51517a73dcc57a72d5957a71e25979eed83c79eac4a478dc266778bbf1df789c2ad67761408c775fe21d7703944876f5200b76aedd4d769239d8768084537656ba3b7646b1b375a3384475835276757c98e975799391755088bc753f1f66744b2fc67433b9e77432ac4a74202eff73f2d574731551ac723112c2722f1a6071246430709f29e06ffb47d66ff842d26fefbffa6fe334a96fc23a426efb5b9c6e9f6f316def1a866def14606dd35ccc6dc9ac696d7021b16d097f34
  | 8, 6 => 0x99e605dd9953801d98a02c33988a940b9838f14497a08bf0973ed5bb971576b3964ebfe195f6170295a5e4029575775e94354ce093ed392e92e0a5cc92b76c1d924c0e4491d4f78c916cbbed90c4429e90bdf752904481bd8f7e68f48f7b7f1a8ebfc4d98e2c693f8dbb17a38d8d8c8c8d7050208d6196138ca08ee28c564a1f8c11d1b58b313f378af104c38addefd28abc432d8a31c075891d8b73887d9a7e8870e3ea87eccaff87d44ae6878f7c00878bfb77873e452386b3f4e885f394f385618e7785096e75847d64f584515c628418d0d183a2a3aa8335bccb82bdd06b8245fc6c81cf418480f8674380bf2f29808328c3805cdfa18059a2528033a9f3
  | 8, 7 => 0xb36f1e86b359fd8cb2c3d893b21132e4b1b9b89cb1835a13b0ba412eafe6373aafdf0f0dafb0dd90ae97cbcaae320383adb40031ad59fbe6ad0ecbffac905a35ac6a2aeaac0707d9ac03c689abd1ae2fab8343f3aaa5def9aa8f5ebaa9dcb0daa87d0737a854886da8249728a81cf1a1a7b45779a787170ba7451c10a7325707a729c84aa6c36e48a6980beaa641cd3da6132c8fa51d260fa4c972f6a477a994a46d1040a437b696a4219285a2bcd0bba2856c09a1f93924a0d911b6a08a9f8fa0580e3a9f7083209f665d639eb37de09ea809f79e80c2f39e7fde839e6b37349ddc40279d99e6009d7dd3be9d74f3089c2db8489b2729919af4a6149a6fb155
  | 8, 8 => 0xccaea0ebcb4cccc0caea6e3dcaada87dc93813c2c8feaf3ec89dcc01c88e04d1c8056c20c7d6cdfec7ca2bc0c7b2b977c78ef939c74fc98cc6fce2b0c6961c3bc5d12534c5bd75a7c5abd254c57678aac4fea445c404d970c401c7bcc3c94e1ec3b2d527c397ce49c35c2706c32161ebc31a71ffc24a4dcbc2054b3fc1c961a3c1a17268c188a4c0c1162fb5c007f3c7bffa6377bf932072bf6c4192beaa9bedbe9151c1be46a967be3cff8dbe28080dbda79e73bd43e831bca76cc7bc493651bc358b80bbfe3380bbec2fc5bbe65413bba2bd47bb73ec4ebac7e909ba5dd02cba193071b94a71c2b917cd8fb91526ddb8d96746b77b7096b5f3d32ab3a73663
  | 8, 9 => 0xe92f5526e90c618ae905cf20e8083267e7f270b6e7b46f4be7919837e646e807e5b9d19ce591dc4ae548998ee4f1973be3e7eb29e39c45fae2b31bb3e2699555e1daa23be1b418c1e11b01c6e052c65fe02ff8c6dfdc66f4dd94fcd8dcda0277dcae7700db22e5a3daaf06cdda79ad23da40aaa2da3e4308d9ce1a0cd9915874d96314cbd8a178c2d866e599d85ec19bd7310320d7202886d702bf77d6cc961cd64c5e49d6069045d5a17579d5785759d56e1b5dd4950c5cd4029aa7d3261dd9d2ef3c3dd2e7ae7fd2cc32a8d12c9509cfe6bf07cf2bfc21cee4c0d7ce984a8acdfdc547cd8669b3cd75390ecd221a8ccd1d64afcd087d4bccf611f9ccb1442e
  | 8, 10 => 0xff4ee851ff42f187ff1600c5fe2600bafe02d276fdcbb131fdae81a5fc481500fb7f6cb6fb10db2cfa8ae9a3fa15893bf9f4cbb4f9305a69f83aaf27f8213c27f7f9260df7e6f7f4f6b1a46cf65cc7a3f65a6128f589f083f586699ef50052a3f4ea3e47f4d53b27f4a87c20f4985f28f3481209f2d2750bf2a17b2cf2355aabf16dda4df110d2ecf0fd7c3cf0cb414af0ca0198f0c94cbff0c1a738efced22eefa22a00ef83ac5cee96c862ee43f5cfeda38237ed4cb68ced407379ed235708ec4d3744ec49cb77ec02065ceb693e5beb387d72eb2abf7bea5ac554e9ece1f0e9c11186e98d012ee955a311
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4d292fa8ecd087d4bcbc2a3a1c2f82f95be137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35e7a48b85c4f4d0e5c19f364586cdc5d475dbbe83f2081f13dd5d1c1343d60ba19d9378515d5932113753dcd0542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x60800000000001800001022000000000004000040510080000210400000002420000000000000010820100800d820480000200a8402001611520000308809008008121080000408904000026115200001b08a9000019420480310c21aa60200000000010031840900001183548100000000004006211520000000000018018c454800000000000b18620d5301ec2026a980c6180354c0400c222a40118610d5301
  | 1 => 0x1300310080188354804000a82440200214062010002c0510080000404410000002820000404812010002c0110080118354804000002c202004644020100000208820000003841000070244020035415201000004808000180354804006c8a8402000590120100000070800000000001c00011284020040416201001aa0310080006048804006a880402000000a101000348090080000454400006a9a84020040494201
  | 2 => 0x30042900800000484100000024202006540e2010012a07100801801548040020014402003240e201003188290080000340400000301c4020025406201000006a882000c901880400c29aa40200068d520100000030800000005840000c602c402000004810000000200808000001840400c21aa402000000a10000102051008011502880400000a0200002140e2010003203100800d5048804000000c2080045402201
  | 3 => 0xc4a10080055028804002a804402000280e201000aa2a10080000430400000002c208000080e2010000c0510080101154804000100c402004040e20100000840800011935480400c49aa40200254122010020203100801151008040064824402000000a1040002c20100800d525480400649aa4020021412201002020510080040250804006a81c40200058812010002c8a900800d521480400002182080063109201
  | 4 => 0x1020910080101054804000b0244020035481201001aa8a9008005510080400848144020016002201001aa0b100800122508040084804402001000e2010008003100800c53108040005024402002040e2010022a0710080002048804000b0aa4020025494201001020310080115018804000b01c402003540a201000324a100800d5008804000b00c4020003894201003188090080189404804006499040200404d5201
  | 5 => 0x2120710080016324804008480c402002640e201000aa091008001621480400000a8202002540a201001aa2a900800c9028804004a8044020032402201003026a900801012548040080992402002140a2010010a0110080000414404002a81c4020040485201002122010080055018804000b02a4020021484201000000108000040048804006c92840200655012010002c849008001502880400ca00c4020036085201
  | 6 => 0x434404000008220200000c5101000004088080000250404000019220200000d410100000010808000030440400001882020000015101000006a08000000454404000012a202000010910100000428808000015440400001902020000101101000000708080000354404004a8804020035509201003004a900800c9100804000a81c40200058d52010002a0310080085100804000b12a4020000084101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0xf0808070d000e0d060c050b0107000a09060807060603040501040302010000
  | 6, 1 => 0x9040407020e0a0211080a0714130e0a120d010d050e0605080b0d1108070110
  | 6, 2 => 0x7140b0c041705061609020701150303
  | 7, 0 => 0x24231a220c211a1d071807201f090c0516091e1d091c091b091a191818070905
  | 7, 1 => 0xc310c093009092f2e2d0507182c052b182a1e290728072718262325091c1f09
  | 7, 2 => 0x3d3c070909050c073b3a07390505371d2226320905381c370909362d35343332
  | 7, 3 => 0x434948310c470746094544180543181c054222074107214031190505263b3f3e
  | 7, 4 => 0x4956325550540c5342070719525105504f3e074e2e4d4c49074b411c4a322b1e
  | 7, 5 => 0x245f2442225e185c31591c07055d0c3e5c5b5a5909091c411e580757071c2b1c
  | 7, 6 => 0x660907056505190c5c0c534e3e33070c07422f6463622761074f4809181c3260
  | 7, 7 => 0x6b1e180c1b6c056b1c6a0769075e45052a4a1e68132a071c3a53274305076722
  | 7, 8 => 0x75092a49532c744d3a731c6f2223722a05712e70326f6e4d6d3a6c1953261e1e
  | 7, 9 => 0x7c49075c0c7b7a780c790777423779781307070905775076093e60752d741a60
  | 7, 10 => 0x198233810707228007077f124907071e431e480c531c7e0c7c4909797d070c3b
  | 7, 11 => 0x8b8a2a05873e895c885975871d8609858633833e1a85074e0784835e506f3e80
  | 7, 12 => 0x1e1c56914807071935912a431d906c0c8f8e09438e8d09430548418c77078988
  | 7, 13 => 0xc07950705456b94183a090c932b190c5e1c4a5692079305056c924f1c220543
  | 7, 14 => 0x6f350c79489c9b0798490c181c2a0105074d9a992a981d859794960c81611f0c
  | 7, 15 => 0x6c090c0777074e229f056080754118068c7407073a45189e079d1c3907229d05
  | 7, 16 => 0x3609051ea40c091888325607a34f1a7c49a00718a293a18625a078320c410525
  | 7, 17 => 0x53838e855505831c1aa81d0981802a237ba70706a6a5361c1c09a62b073aa507
  | 7, 18 => 0x797ac532a1d09890c8807ab07aa6c0c09910ca98783a0093307055507098c86
  | 7, 19 => 0x1e091e61075e8e6faf3a912b071c0c07ae2a8e5e4fad4e5d43830718332f1c05
  | 7, 20 => 0xe94090705799d2b071d07072a330727071db327b2939192b105b018a51833a8
  | 7, 21 => 0x800c2605b843b70c05981ab626553422084107b52539071e4c34976c770cb487
  | 7, 22 => 0x7986bc9d0c0cbb32ba0c092a0c4fb90909213148076c369d094e3105417a1c07
  | 7, 23 => 0x5a02b0507798507052507a64e2ebd074d08880a535e0c2e4d1c0707454f0c24
  | 7, 24 => 0x53a63ec2264c420709737b18791e422aa60c1a3ea5361c3ec157c0bfbe055727
  | 7, 25 => 0x1807c61913c5485e671318278307221a2f670755c409c32218055e4ea81a6107
  | 7, 26 => 0x350c1bc9c8c71d0c
  | 8, 0 => 0xce183a18ca1c07ce4acb24cc070cca1c4a4a1c1d18cd53cacccbca5e530c0c4a
  | 8, 1 => 0x71c244b05181c4bcc1c0ccb33184acdcbd0cf351c5e221819cd1ccb35cbcf07
  | 8, 2 => 0xd5c035ca3ad8d70707d6d5cc1809d4cb051c2b1805d31c18cc1805d2794a4fd1
  | 8, 3 => 0xc02a244e2a5dd90c4a1c091c1c4ad907d7ca4b056ccfcaca4b240918073a0705
  | 8, 4 => 0x7d0aeca07051c1c05da4ed909055d07ca5dd4dacbd40cc0075d5d07181c35d4
  | 8, 5 => 0x353307dbdb05334a07180c181d241c5d0c1c0c79240c0c351835cacb0cd00918
  | 8, 6 => 0x1dcedc07d90c1c071c1a1c071ccb1c181805ca0c0705db071c241c3309182a09
  | 8, 7 => 0x1809411807cbca4bcd1c6ccbcf0c18186cddce4a2b4b4a180505dc09ca4f1c41
  | 8, 8 => 0x184ecb0cd55dde09cc07182b1ccc4a1d0909182b32ccd7073a1c05ca4f2405cb
  | 8, 9 => 0x907cbd4c048184f2407d924ca4a0c180909d709790ccab91c0c07d77918b93a
  | 8, 10 => 0xde051ad10c074133221c4a05ded05d070c191c185d1c0707da4e5d1c53182bcc
  | 8, 11 => 0xc5d1835181c07dd0c1c351c0918324a051c07240ccbd01818791809ae5eca1c
  | 8, 12 => 0xda185d35dc05dc351d076cd21c1c22cc09070c0c1c1a4e1c09ca32cbdd18db33
  | 8, 13 => 0x5e185d071a2a054fca091c244b1c1c6c184b2453d735ca187a1c1cd7180c180c
  | 8, 14 => 0x4ab9ccb919d24a1ccccc41d2054107cc485d07731c180507077918181c052b09
  | 8, 15 => 0x1909cc2405184e241d242ad7481c074adbd724d7090718327935d74b32071835
  | 8, 16 => 0xcb1c05cc071c530c184a240ccc5318184b18094a220909d7ce07de091c094a18
  | 8, 17 => 0x7d7073505221c5e1935071c4818070c071a35351c18cb07cc18d64add480535
  | 8, 18 => 0xd80cd61cca07d84b18d61c075e0735da05051c1cd124181818d1350c18d70c3a
  | 8, 19 => 0xcc244b1807d2414a2418053505075d32d7091c5d0918224b416c4b4bcc4a0cca
  | 8, 20 => 0x71cd7181cd10cd5071cd71c483acbca0507321ccbae5dcb1ccc3318ae4a09cf
  | 8, 21 => 0x1c09071cd81c6c0735cc1c1c4b090718535d241c0919051ccb0c24
  | 9, 0 => 0x1c1c180c1c0c180c0c1c0c0c0c0c0c0c0c0c0c0c181c0c1c180c0c18
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 3 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 6 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 7 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 109 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 109 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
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
private theorem z7_704 : ∀ i, 704 ≤ i → i < 708 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 704 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 708 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split z7_576 (range_split z7_592 z7_608))) (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704))))))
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
private theorem z8_448 : ∀ i, 448 ≤ i → i < 453 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 448 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 453 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 36 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 36 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366919314851313650365861803851776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109878__k11_aux

theorem PEqualNP.Outside.V_meta_109878__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919314851313650365861803851776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919314851313650365861803851776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109878__k11_aux.upper, PEqualNP.Outside.V_meta_109878__k11_aux.lower⟩
