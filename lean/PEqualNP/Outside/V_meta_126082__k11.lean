import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126082__k11_aux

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

def dom_17 : Nat := 0x30003
def goal_17 : Nat := 0xaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff
def roots_17 : List Nat := [xs256.getD 0 0, xs256.getD 4 0]

def dom_18 : Nat := 0x50005
def goal_18 : Nat := 0x333300003333000033330000333300003333000033330000333300003333
def roots_18 : List Nat := [xs256.getD 1 0, xs256.getD 4 0]

def dom_24 : Nat := 0x1010101
def goal_24 : Nat := 0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff
def roots_24 : List Nat := [xs256.getD 3 0, xs256.getD 4 0]

def dom_34 : Nat := 0x500000005
def goal_34 : Nat := 0x33333333000000003333333300000000333333330000000033333333
def roots_34 : List Nat := [xs256.getD 1 0, xs256.getD 5 0]

def dom_36 : Nat := 0x1100000011
def goal_36 : Nat := 0xf0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff
def roots_36 : List Nat := [xs256.getD 2 0, xs256.getD 5 0]

def dom_40 : Nat := 0x10100000101
def goal_40 : Nat := 0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff
def roots_40 : List Nat := [xs256.getD 3 0, xs256.getD 5 0]

def dom_48 : Nat := 0x1000100010001
def goal_48 : Nat := 0xffff000000000000ffff000000000000ffff000000000000ffff
def roots_48 : List Nat := [xs256.getD 4 0, xs256.getD 5 0]

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0x2222333322223333222233332222333322223333222233332222333322223333
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xcc330000cc330000cc330000cc330000cc330000cc330000cc330000cc33
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0xaaaa0000aaaaffffaaaa0000aaaaffffaaaa0000aaaaffffaaaa0000aaaaffff
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0x3333000000000000333300000000000033330000000000003333
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xaa00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0x3030303033333333303030303333333330303030333333333030303033333333
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0xcc33cc3300000000cc33cc3300000000cc33cc3300000000cc33cc33
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xf000f000ff00ff00f000f000ff00ff00f000f000ff00ff00f000f000ff00ff
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xf0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000ffff
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xff00000000000000ff00000000000000ff00000000000000ff
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x8822cc338822cc338822cc338822cc338822cc338822cc338822cc338822cc33
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x2222000022223333222200002222333322220000222233332222000022223333
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xfafaf0f0aaaafffffafaf0f0aaaafffffafaf0f0aaaafffffafaf0f0aaaaffff
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xcc33000000000000cc33000000000000cc33000000000000cc33
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xc030c030cc33cc33c030c030cc33cc33c030c030cc33cc33c030c030cc33cc33
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x3030303000003333303030300000333330303030000033333030303000003333
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaa000000aa00ff00aa000000aa00ff00aa000000aa00ff00aa000000aa00ff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x3232303022223333323230302222333332323030222233333232303022223333
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x882200008822cc33882200008822cc33882200008822cc33882200008822cc33
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfa00f000aa00ff00fa00f000aa00ff00fa00f000aa00ff00fa00f000aa00ff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xc030c0300000cc33c030c0300000cc33c030c0300000cc33c030c0300000cc33
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xc832c0308822cc33c832c0308822cc33c832c0308822cc33c832c0308822cc33
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_17 : Lower dom_17 roots_17 goal_17 1 := lower_base (by decide +kernel)

theorem low_18 : Lower dom_18 roots_18 goal_18 1 := lower_base (by decide +kernel)

theorem low_24 : Lower dom_24 roots_24 goal_24 1 := lower_base (by decide +kernel)

theorem low_34 : Lower dom_34 roots_34 goal_34 1 := lower_base (by decide +kernel)

theorem low_36 : Lower dom_36 roots_36 goal_36 1 := lower_base (by decide +kernel)

theorem low_40 : Lower dom_40 roots_40 goal_40 1 := lower_base (by decide +kernel)

theorem low_48 : Lower dom_48 roots_48 goal_48 1 := lower_base (by decide +kernel)

namespace S_19
def pairsG : List (Nat × Nat) := [(16, 17)]
def r1sG : List Nat := [16]
def r2sG : List Nat := [17]
def mpG : Nat := 0x1
def pool6G : List Nat := []
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 1 => 26
  | 2 => 14
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xf96ff149f88bc511ebbe2bcfe03987f7dc7a4371cd53883fc17a32e1c05d5a67bdd3bb60b877b46696da18237e8f17267679932a6deec58a6dd05db65fdf737c58cf550f58a9797d47ac87c8429820e434dc2ea8304359891d5d59d1131095510b71c4c901fabee9
  | 2, 0 => 0xf1f112edd7993b24b1061d88afe9450e85cde0b684e6003a7b147c0a60146b7a5fdf737c34dc2ea82468194f1d57fae21d294fbf09057e67
  | 3, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000ca000ac000cf000af0000e000ce000ee0000
  | 0, 1 => 0x30000c0000a0000f000e0000f00003a000fe000a
  | 0, 2 => 0x30003a0008c000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x33c9cd201898621a086120ac8ca22a48081398845201488121888202
  | 1, 0, 1 => 0x604860241880216c880013b48e123c4a062
  | 2, 0, 0 => 0xe3110a63195a63094c05691ca6319a467198c030900e62194c6532cc6e318c263
  | 3, 0, 0 => 0xca63
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 14
  | 2 => 19
  | 3 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x98
  | 0, 1 => 0x90
  | 0, 2 => 0x4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdf
  | 0, 1 => 0xb3
  | 0, 2 => 0x6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 1 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 1 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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
  | 1 => 17
  | 2 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xf1f112eddb43a28eb8048255b765333e8b6328e685cde0b6822769357d723eac7cc589d16a6b45ce5d55d4754d549e7f321d97a315fd971b156b3a4109638e0a050e8730
  | 2, 0 => 0x825374da41fae47f2ef3eba1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 1, 0 => 0x8ddb
  | 2, 0 => 0x5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_17 roots_17 1 s ws hint
  | 1 => checkCutEntry dom_18 roots_18 1 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1_0 : ∀ i, 0 ≤ i → i < 16 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1_16 : ∀ i, 16 ≤ i → i < 26 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 10 16 = true)
private theorem z1 : ∀ i, 0 ≤ i → i < 26 → Z 1 i = true := (range_split z1_0 z1_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 14 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 14 0 = true)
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
  scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_19 roots_19 goal_19 4 := by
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

theorem low_19 : Lower dom_19 roots_19 goal_19 4 := S_19.noCircuit

namespace S_26
def pairsG : List (Nat × Nat) := [(2, 10), (8, 10)]
def r1sG : List Nat := [2, 8]
def r2sG : List Nat := [10, 10]
def mpG : Nat := 0x3
def pool6G : List Nat := []
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 1 => 6
  | 2 => 6
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xc21aaebd63a82ecf622fd5fb4b9241132bc8b07e2179cac5
  | 2, 0 => 0xe6e9226078668e3263a82ecf53981a8f2d410952022a28e7
  | 3, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x800080000014168002805000400a0a080141400028282805050404
  | 0, 1 => 0x4040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x762052031042322102
  | 2, 0, 0 => 0x586325830052027202530583
  | 3, 0, 0 => 0x2583
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 12
  | 2 => 16
  | 3 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3809
  | 0, 1 => 0x1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffcf
  | 0, 1 => 0x3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 2 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 2 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 1 => 9
  | 2 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xec2f1607ddce90ecad3dba0896b7c5f381e689c476d6948b581c959953981a8f08818572
  | 2, 0 => 0xa96d08a663e3d426
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 1, 0 => 0x15a
  | 2, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_18 roots_18 1 s ws hint
  | 1 => checkCutEntry dom_24 roots_24 1 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_24 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_26 == dom_26) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 6 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 6 0 = true)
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
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_26 goal_26 := by
    have h0 : isConstB dom_26 goal_26 = false := by decide +kernel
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

end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 4 := S_26.noCircuit

namespace S_49
def pairsG : List (Nat × Nat) := [(16, 17), (33, 49), (48, 49)]
def r1sG : List Nat := [16, 33, 48]
def r2sG : List Nat := [17, 49, 49]
def mpG : Nat := 0x7
def pool6G : List Nat := [36426172403985]
def xsM : List Nat := roots_49.map (· &&& dom_49)
def goalM : Nat := goal_49 &&& dom_49
def NN : Nat → Nat
  | 1 => 4
  | 2 => 8
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xf339237ee5294444666d75271846c033
  | 2, 0 => 0xff0d97bbec0aa458d9fffb06cbf01bccc9ae19a1a26830753cdb97610543ccd0
  | 3, 0 => 0xec0aa458
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0000000c0003000300000000c000000000000000000030003c000000080002000200020002c000c000c0002000000020000
  | 0, 1 => 0x3000300020002
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x502042322102
  | 2, 0, 0 => 0x17236723752372438723052267030602
  | 3, 0, 0 => 0x6723
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 12
  | 2 => 16
  | 3 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 50 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xba18b8
  | 0, 1 => 0x6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfb1fff
  | 0, 1 => 0x7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 3 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 3 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 1 => 6
  | 2 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xe2e74219e037f9d9972e0748293418fd0fdac8290543ccd0
  | 2, 0 => 0xf2e5e9be193cfbdb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 1, 0 => 0x8
  | 2, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_48 roots_48 1 s ws hint
  | 1 => checkCutEntry dom_17 roots_17 1 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_49 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_49 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_49 goalM u ys) : RunD dom_49 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_49 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 4 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 8 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 8 0 = true)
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
  scr dom_49 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_49 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_49 roots_49 goal_49 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_49 goal_49 := by
    have h0 : isConstB dom_49 goal_49 = false := by decide +kernel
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

end S_49

theorem low_49 : Lower dom_49 roots_49 goal_49 4 := S_49.noCircuit

namespace S_50
def pairsG : List (Nat × Nat) := []
def r1sG : List Nat := []
def r2sG : List Nat := []
def mpG : Nat := 0x0
def pool6G : List Nat := []
def xsM : List Nat := roots_50.map (· &&& dom_50)
def goalM : Nat := goal_50 &&& dom_50
def NN : Nat → Nat
  | 1 => 1
  | 2 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0x4202a7cd
  | 2, 0 => 0x639ee085
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0000000a000100010001000128002800000005000400050004
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x42
  | 2, 0, 0 => 0x1e3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 8
  | 2 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 51 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 1 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 1 (i % 8)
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
  | 1 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xb56a44ba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 1, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_34 roots_34 1 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_50 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_34 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_50 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_50 == dom_50) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_50 goalM u ys) : RunD dom_50 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_50 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 1 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 2) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_50 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 2) (h : RunD dom_50 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_50 roots_50 goal_50 3 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_50 goal_50 := by
    have h0 : isConstB dom_50 goal_50 = false := by decide +kernel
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

end S_50

theorem low_50 : Lower dom_50 roots_50 goal_50 3 := S_50.noCircuit

def isoMv_25 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_25 : Lower dom_25 roots_25 goal_25 4 :=
  lower_iso isoMv_25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19

def isoMv_38 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_38 : Lower dom_38 roots_38 goal_38 4 :=
  lower_iso isoMv_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19

def isoMv_42 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_42 : Lower dom_42 roots_42 goal_42 4 :=
  lower_iso isoMv_42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26

def isoMv_44 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_44 : Lower dom_44 roots_44 goal_44 4 :=
  lower_iso isoMv_44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19

def isoMv_52 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_52 : Lower dom_52 roots_52 goal_52 4 :=
  lower_iso isoMv_52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49

def isoMv_56 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_56 : Lower dom_56 roots_56 goal_56 3 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50

namespace S_27
def pairsG : List (Nat × Nat) := [(2, 10), (3, 11), (8, 10), (9, 11), (16, 17), (19, 27), (25, 27), (26, 27)]
def r1sG : List Nat := [2, 3, 8, 9, 16, 19, 25, 26]
def r2sG : List Nat := [10, 11, 10, 11, 17, 27, 27, 27]
def mpG : Nat := 0xff
def pool6G : List Nat := [20972645191953, 28699392020746, 3410524573962]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 2 => 4
  | 3 => 23
  | 4 => 35
  | 5 => 14
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x94e5d6247a5da4324bd3bed0184d26a4
  | 3, 0 => 0xda025916d77fdd84d31b843dc09790f6c0104e48bbedbbc1960ae35894e5d6247a5da432634323154d0c229a48baf1233b06fa003aeba37e32ccee972dfcbb52207ec80e196bc346164482c111fb6cde0c3939dc06e7cfff05464c1b
  | 4, 0 => 0xdfa329a0de9c77dddb27664ad8d7dd0cd8a4eab8d4409171cb9141e8c49969dbc1bc9e2a960ae35890817cdd86753f207f7d67137b82b16677f97a7761b5a7015edec9ce499d397148e1c2213c2c073439a06135398205c4387b540136a2a0b92f21c886287deca7241ead7221a3d542205d852e0f1cc1560afba79307df52b506d8a0f204ffedaa03973ea4
  | 5, 0 => 0xe0c836d4dfc185119d277db19c02707d91a68a11747c911a6a5fbd6e551e2d113aa712f839a0613537c7aded256ff9442543baa61a9db4f6
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00c0c0c0c5050404a0a0f0fc000c00d000c00d050c005050000
  | 0, 1 => 0xa0a0000a0a0a0a3030300a0a0b0ba0a0a003030303c0c0c005050505
  | 0, 2 => 0x3030000f0f8080c0cc0c0c0f00f000fd0d0c0c0000505f0f0000
  | 0, 3 => 0xf0f0f0af0c0f0cf0f0c0cf000c00f0a0000f0f0f00f000f0ff0f0a0a
  | 0, 4 => 0xf0a0f0af0c0000f0f0f0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xc420c0208020402
  | 3, 0, 0 => 0x310800c021844cc750e31804cd00c431d200c724b30ce44d00c031c93cc738d31c630c72ca31c920c71853
  | 3, 0, 1 => 0x310e30c458c33d630c858cf29331c454c71843
  | 4, 0, 0 => 0x40718441c639640180ce300339630100cf31c6391468718b40100c8340718046c718e468718f464718e4606393418e4d644063d341c63974
  | 4, 0, 1 => 0x84718e41c611641c63d6440e293474639341c6216400718430000cf240720a47471884007180380718e47c718e40063d3378718f475c18e4
  | 4, 0, 2 => 0x6100ce440339641c610e4
  | 5, 0, 0 => 0x6101c639501c639650101c639000100ce30001c63cc068718e401018e4d1078718e50181c639001c639640101c63d1088718e50101c6211a40718e5
  | 6, 0, 0 => 0x40718e4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcca3916f80809090
  | 0, 1 => 0x606a5c6e685ca095
  | 0, 2 => 0xc0f23a333b305f0
  | 0, 3 => 0xfeeff3c0e0fccffa
  | 0, 4 => 0xeee0ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xefef05ffefefef00
  | 0, 1 => 0xf0fa10fafa10ef05
  | 0, 2 => 0xfefef10ef05f0
  | 0, 3 => 0xffefffeff0ffeffa
  | 0, 4 => 0xffe0ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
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
  | 2 => 12
  | 3 => 50
  | 4 => 67
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xf5e14ca1e6f82077e293c730cc6fee85a730bd9990817cdd7dfd8996745949944b9b1e8110d65faa082c341604213ee7
  | 3, 0 => 0xfcd43694f1bc425dee14bad0e8a9a5e3e7838cc4e293c730d7b2cfd8d4223600c19e42b9beeb019db90251f3b77baae1b2b100cfab206bc6a02d0d889c02707d989c787f96d417fb935890df91a68a118b9450178a8d9e5488b4eb0c7e5859df7b82b16676d46d437630f7c5735783e6609099cd5869b83f52802bb24cc02bb54b9b1e8148782c3d479664193d221f5a387b5401348759be2b57d1af2758df732451558a236f4a052218b0061f3877fa1ce9323e19ff27cc19f86b720df7b42209d69a5f02723170
  | 4, 0 => 0xd59dffcfd5474334c2fc9e81c2c34fedc068578cc0100ed1be31f46fba9ad9bab6a15f66a43e599c9ed9847f9d277db19c02707d91a68a1186e533ff859fd72f7bbf23ab7763e965757e56c8747c911a735783e671271d176a5fbd6e693b306465f1de7153f91fdd5125fc1e4fdfa9c54cc02bb54bca590d4ac3a74a48eaf40248bb714d4886f1d844d7bd3b426b53c041b4d0d73ea208d73ba3f4173aa712f837f4917d37e5d8f937c7aded3734731c366700bb302300772d99a3a62c7cdee3257662be2543baa624ecb6e624e78362244aec1024171a1021b3afde1e6d16a41b9f7aa41ae1bc3619ef05a41978a7c21810d09310803b8a08847033051e18b6
  | 4, 1 => 0xf2e14f91ee14bad0d6c30d03
  | 5, 0 => 0xd6c30d037ce430df7ca810b76a603d985ca6efbe4dec47603ba3f41737e5d8f905d02eb9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x204404000210100008408000610000210400188020200008400008510000204408000000100204400004010100000008008010000018404008010200028408000a1008001880200852000221480210802000a100804340a200000000023002200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x88e0118a418820
  | 3, 0 => 0x641e864e129ca21741cc73d027286d628205a928
  | 3, 1 => 0x2e0c10cab9ce0d18c9866e
  | 4, 0 => 0x835ac6dc30c0610bb030840216b5a18060d08436
  | 4, 1 => 0x741b0cc030084300c20d73a0d6a9ae085508452a
  | 4, 2 => 0x4030
  | 5, 0 => 0x108360d08430
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 2 => checkCutEntry dom_19 roots_19 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 4 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 23 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 23 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 35 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 35 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(16, 17), (33, 49), (48, 49)]
def r1sG : List Nat := [16, 33, 48]
def r2sG : List Nat := [17, 49, 49]
def mpG : Nat := 0x7
def pool6G : List Nat := [36426172403985, 52983271330065]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 1 => 23
  | 2 => 77
  | 3 => 64
  | 4 => 13
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xed29e697d4e36e5ab48a60dbb4351406b232bdb1aab61352a96cac54a82cb1a1a6404c3ba34a891ea1126a3e9cfbfff68bfcf3258a96c04d6044b0245e4261545aecfb7a5438f92c516753323a7c814c28d9c3d921f828e9028d3e9c
  | 2, 0 => 0xd3ffd55fc982193ab77496fcafe0bdd2a33ec7c0a0a69a2f9fd3be559f3beed1974e347d96566b7094ff0a2591de65bf9003a4c18d70678d8ce8a6ef8c0ad0af8bb0825c852a4f6582209c347e4fa9b47b59e697750b5d6f7398af7b6fdd42426c523c016aa658f268c2fadf64944fad641a2e28638c118f6120b0aa60c5c38c5d95aa695d3abd4b568e810e55c4385252516e3a512f06534c818a864922aa823eb5e93131e8c1dc31b1866131395bc62c4856a52ace7a792a973efe275f4ee8272722bc2698baa0266785db2645bd9e25cfd10022408fde204507851cb5f4e51c5e801a1b7eb2771aedff2d192aeea417f3ac3612469c14021a2d5f012afe21
  | 2, 1 => 0xfe8f271efaffe5fcfaabbbd2f85d8943f14341e0ef193cfeeea374a2ee4d7ec3ecafbfa9eb186e61e856b3f9e49ccbd2e111c591
  | 3, 0 => 0xfe210b48f7ae2dadf00309afef878501eefc953cebbd5b4be3fba2c7e3b932d7dce15b64d3f648d2d3b84b4bd02d450abf2a5ddcb1bfb69baf79ee6cabeee82ba7e1755a9fbd02399d29c5059c31fbf898653cd18c966bf57cb106f67c0b9979792600b5787c5857779f2e1a753a81fd74f1521674eeb5ad71af7bbc70a54ffe705983ae704c87506ea61b3d6d1a49bd6aa1c5d96a10e93e69edc3386102b0a65ff5eb8b5d77aa655d39acde58dc07fa555101b941b6d9893e2bd3483b2a860236e0803436a575c335ff1b1635e55822327414d530d4a7532d49a112293e63cc291d03c428e44c1c24e5cff910e45b990a65194a06da1309034ad1e701ac1189
  | 4, 0 => 0xdc4a32a1c3ccb8c4bba845a3b81d3f62459eb59a4529a7364213af5941d5b1d23d02fe8a236823631d9754f31a0c4eb20dda68c0
  | 5, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000cf0000000f0001e000e000e000ea0008000a0008000000000000f0000000000003c000c000c000fa0000000a0000
  | 0, 1 => 0x10001000000001000f0000000010003e000c000e000cc000c000c000ca0000000a000ff000f00000003e0000000e0000
  | 0, 2 => 0xa000f000a000ea000a000a000fe000e000e000ff0000000f0000f000f000f000e0000000050005f000c000f000ca000a000a000b
  | 0, 3 => 0xa000a000a0008f000f00000000a000f000a000f0000000030003f000f000e000ef000f000f000cf0000000f0003a000a000a000a
  | 0, 4 => 0x10003000100030000f0000000fa000a000b000ba000b000a000bf0000000e0000f000f000c000cf0000000c0000f000f000f0000
  | 0, 5 => 0x300000003f0000000a0000f000f000a000ae000e000e00001000f0001000ff000f000e0000f000f000f000ae000e000e000c
  | 0, 6 => 0x1000100010001f000a000f000a5000500050005f000c000a0008f000f000e000cf000c000e000ca000a000a0000f000e000f000e
  | 0, 7 => 0xc000f000c000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x51024c822122450220f220e230d230322ca22402203200721852103200220402
  | 1, 0, 1 => 0x2442640219821022517245625152
  | 2, 0, 0 => 0x6a200db8c530117ca2840302010a044436917cd401c350b58db508379174c001c201b2094058369410cb0033
  | 2, 0, 1 => 0x181c8080c2a5414e01483814a0c0808201e9ca20263023149e524351808d495835050cde464345808da51f3
  | 2, 0, 2 => 0x2e1480b482014b093505350548d414f38a360da500301a0089518369100c07ab2a9414c945835181ce050c3
  | 2, 0, 3 => 0x88070e94583811c4c0c982814b0db8d8389474d16033694c4c0471278c98dec08381100da8003784bcc0a882
  | 2, 0, 4 => 0x684269110de02f34d460d345835183cf350c345848d1d18303330a251f365460c06582
  | 3, 0, 0 => 0x6a251840225353894858478b026402285830225003000880202050538142f1401461c36e2518450b603479462f401e62f379162f48142c04
  | 3, 0, 1 => 0x1e537302e2d836d415840007882791d98401b51837b05054794166450b612401e166302d505389462640226263791504401e4443a542d84
  | 3, 0, 2 => 0x814158481151846a05184020458301ee1837942dd401e50c301a518300078c269151840008582794148401a4583794177401e148301e5083
  | 3, 0, 3 => 0x202c037b6505401b50538b65184794637401e21837b0518489461c47b045847916264b51518402d45836ed518401e4753791500401e4403
  | 4, 0, 0 => 0x1ed942d8501e5056100791518400079160de50b626500079414c078b626402d50b6100022518301e50bd5007942c0400078b00c08142d84
  | 5, 0, 0 => 0x7942d84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 16
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x550000
  | 0, 1 => 0x248030
  | 0, 2 => 0x495e6a
  | 0, 3 => 0x591dea
  | 0, 4 => 0xe9a9a7
  | 0, 5 => 0x532fba
  | 0, 6 => 0xbecd17
  | 0, 7 => 0x2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ff007
  | 0, 1 => 0x71f7
  | 0, 2 => 0xfffe3f
  | 0, 3 => 0xfb9fff
  | 0, 4 => 0x3ffb7
  | 0, 5 => 0x1ff1ff
  | 0, 6 => 0x1c7fff
  | 0, 7 => 0x0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 3 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 3 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 57 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 57 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 57 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 57 then wireAt i else 0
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
  | 1 => 77
  | 2 => 223
  | 3 => 144
  | 4 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xcb8bc626cac421fcc97d7690c72139a2c40afc90c28c07a3c211fedbaf7e294daea670baa90c965da3532fc1a0e8ab618c1f37718c0ad0af8b7971128827ccdf87ee6ad18354b70282209c347e7f23957ae116e8792600b577eb53cb764d94b1763d48f172007ad66f5a90c36d1a49bd6c523c016bbb46c76a3191f968cbac256709a153637a6031632e51196028c78f5fa34ad85e99f55b5a578bc657046516531fee42512f065349a75800466e91e541bb146a40a161043eb5e931394edb0935fa136935ef51b835901ade34a60cc6339be1083010dac72ea86c712d49a112217ffe4e1ecbeff017f3ac3617a57c41149cdaf704b1a5740122645200ef4de5
  | 1, 1 => 0xfe8f271ef29ce26aedc0b5e2eb94a637e929f7c3e8a42bcbe1185750e111c591df5fdf86df0cb769deb9e9adde465c66dd02dfbc
  | 2, 0 => 0x48dc345f46ec5b5d457d3240455875694529a73642d923864240ef7241edf11e3d02fe8a3ba132503b9896143b5e37443b4734cb38fb56963704217136fc0e2f342ced6833ab91553046223d2e213adb2d81cd3e2b71288a2b555c812a4b30c329f28c1c295ad741288ff9fd2821dd5726c02a822588650f2504f3bc24fb9d3a2175b29a217096f9200f95fd1f9ed0341f2ec7011f282b061e5562671c88de351b9d24c51b68314b1a6ee3371a0c4eb2198f082517dd2b0a15eaa41a152c728114f97cfe14269fcc131c740e1247ddde1040dec00f916dcd0e781e660ddd3d5e0d6df2a80aade23d0a5393ea09e2ec6703cd60f302d79073022f20c900c3adc2
  | 2, 1 => 0x8c36e59a8c03c27c8a4547fd89bf816488f3532d88d7b2d888b555a6889e1c4587c7f9de86b5ce33850c1c6b82cec304826b506f81fea54d81c497467e3991057dedc4b57d3238ac7c0b997976d646907596bf937552614974f1521673583ba372f4b7ef71527ac87141a55370bb3c6570a54ffe6fe225076f1aa1fa6efbdd246e5352d36d1a49bd6b70d6e3667f306c641e3019641e052963c9997862990eb0620e62b25eecbdc55de292075d941dda5d5620535c3835f75c04622d5ba5f14a5a578bc659cb1a1259a54b5d5988a44658a693bb563bd8f054fd1b2c54ba0c94503c8e134f4b1a904e9ff8ca4e660c3b4d67b1194c9adcc3495e773049083881
  | 2, 2 => 0xd442454fd09fb284cfd217e1cfd17795cfaf77a2c9143fa5c7c8e2b0c74eb6f3c735a7c6c5e121cec4b1ac1fc3feedd3c233be5bc139553cbd58fabfbd0e2f73bcf641e2bc9268b7bc4ecf01bc0e5b29bb42fffbb8c3c8c0b88354e8b81d3f62b5af11dfb5213f96b30c8d39af8186f8af7e294daf710064ae51cf70ad1bfdd1ac24deccabf245d6abeee82ba990f790a95baaf7a936db7ca5633c10a50a9769a472e28ea205e4d29dd1d88f9cdf58349be6ac4c9a442c4199e171b19898d70f982817e297ce00329696bdc496530ee094a52a7493bca79c9344313892c8089f90a002ae8f95d6f08f3b889d8f38c77d8e3875498e347f5b8dd04e3e8c62b919
  | 2, 3 => 0xfecf87fbfe210b48fb4481baf63ea7c1f43f9ae1f3ca070cf34e3481f3444b15f03f00cbf00309afee734725eda1335aeaf54d8fe9c9debce9a5bff7e964cf94e55fd284e52033f7e0c9f6fae0a2f758dfce2789dfc1df9edf976bcedf8f0414df4337c4dd02dfbcdc457db4db2cad9fd8fa9d54d86e2ba0d6e06166
  | 3, 0 => 0x86a1e9c682ae15677cc41cd67b2a345b78c6701c75e1360873d78d9173d762a16dde16496dbcc2e76a5310086a31bca6683504f06647d2c26643dcd460955b6e5e1f69b35c00296f5b724b845a9463725648ee7e5628e0715517b2a952bde83d518cac684daf109548b4b40e45461aab41bb146a3ee37d193b9aa8653b2a7a3e3abb6a6f35a75a9b3447937032b66cda321c545a30fc646a30c96d603062c8292eb69c3b2d0c78a52b2b95fa2a91f9b929c5ac2a279688822792fc3a24aa3a3c24763f342407f5f91ffa3c381efbb8d6167d0d901290edeb0f05e7aa0f018e6d0d36b40007fed83806c0215d0651b5c50645f5a0056514640534bbd701da0e23
  | 3, 1 => 0xe3b4261ae320eb30e1f249e0df8ad50dde6ded5fdbffceccdbdcbe6cd93b6aeed8708daad4ec000cd4e1356dd49f0ea3d4978941d160f9cbd13972c5d10c8300d0af3a8cccc78cebcc90d529c93c86aac8f52917c7c7d243c565fbeec4da9d0ec3e92c39c05e25f8c00e7903bd6f2ffdbccee4d6bc8372c2b9e819cfb915086fb79e618db6a95e79b5488751b4135b4cb1fac10cb0bf65e8af77b8e1abecb2a0a93c6af2a73b2b9ca71a5834a28166179ef65fd69ef224f59bf043129b671eb49b62ccb89a431bd49909986597d7c677979dd2689730d1d793cc893193a5cb9693525d74926b019a9224ade791b802c58fc757338edffb598e961b5e8e2cfc84
  | 3, 2 => 0xf98ce1b8f96e20bef8d5e620f73e247af05a5bb4f0528d4aef48618cef25c14deb9e541beb9abb0cea898d44e7a0cb46e73f2c5be6fe8703e6abf171e699bede
  | 4, 0 => 0xf6b7e47bed24b62fe49a92e5e0c5e078dbda296ecc3cd03aafb7cc9ba79123efa20b34f19e9958d19e4f78d69c3a668198af60407edf20c87a0c6d8077ee626874635c27614609e057b2db944b5405dd4ae3d7b63ae4f3723759ed3133c153712e5ade2929c5ac2a26366b0822ab64c718e3986409463f3009277e36
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8c234413010a134803014003885300c003885301000000000300234402000030085200002344120400028412040003840200000284120100310812040000000001002144120400000000020010408201000000000600100852008003885301003048420400214402000023041201000188120400038812040000000004003204120100204402000000000005003008520100030852010020085201
  | 1 => 0x4110000000021010000041101000000610000000851010000080101002048520100000021040023441201001040a2010021402201000288020100038412010020441201000008510000000081010003406200000000a10400214802010003885201003048520100000811000000085104000004110400028852010013480201003108120000000401000000081104000008410400000401040001840200
  | 2 => 0x2100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 1, 0 => 0x283100c40992224078e0c3448c142c50512241080e182840608080
  | 1, 1 => 0x366080f1410d061228504066450d1418c102e54b01201c8151434494
  | 1, 2 => 0xa087cf9e2e74d073270306
  | 2, 0 => 0x48d3901298d0e4c292864629223222449020244901239109428080e
  | 2, 1 => 0x3e249033e6082c3e38110242891056955240ca4489204012612a0123
  | 2, 2 => 0x2090828608049f048d1900c24330461872f4ca04905c0882d2424812
  | 2, 3 => 0x208d30e209880e343890914d0489665d8b248498a314408034840110
  | 2, 4 => 0xc7d2365a90497221848e3498835521c72d1cb4fad1c4082d1225326
  | 2, 5 => 0x50c482d5224526149832812dc82d66a0806124031f1c28f9f488c814
  | 2, 6 => 0x25d094a181833e0d51f065dca53e85283048cf8e48e18233e8c30a
  | 3, 0 => 0x5419e860cf832874f5d283e7d23d3e9083d48f1e2a761988676e953a
  | 3, 1 => 0xcc54900cf481f74edd3b74f5ebd764893b7a9123d48918860ce923a
  | 3, 2 => 0xca918676191a37eede9224ec83b48f492476198867a90f927a91212
  | 3, 3 => 0x4891e923e4833b76f522a48f58a474ec33b0ca81b10c19d0650e8fbb
  | 3, 4 => 0x749153d8038806461923d4891231
  | 4, 0 => 0x7cf9f3e4891f3e18f9f0c189122448f9f3e489123e7cf9f3e4891f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 4 s ws hint
  | 1 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 2 => checkCutEntry dom_34 roots_34 1 s ws hint
  | 3 => checkCutEntry dom_17 roots_17 1 s ws hint
  | 4 => checkCutEntry dom_50 roots_50 3 s ws hint
  | 5 => checkCutEntry dom_18 roots_18 1 s ws hint
  | 6 => checkCutEntry dom_48 roots_48 1 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_48 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1_0 : ∀ i, 0 ≤ i → i < 16 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1_16 : ∀ i, 16 ≤ i → i < 23 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 7 16 = true)
private theorem z1 : ∀ i, 0 ≤ i → i < 23 → Z 1 i = true := (range_split z1_0 z1_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 16 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_16 : ∀ i, 16 ≤ i → i < 32 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_32 : ∀ i, 32 ≤ i → i < 48 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_48 : ∀ i, 48 ≤ i → i < 64 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_64 : ∀ i, 64 ≤ i → i < 77 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 13 64 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 77 → Z 2 i = true := (range_split (range_split z2_0 z2_16) (range_split z2_32 (range_split z2_48 z2_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_32 : ∀ i, 32 ≤ i → i < 48 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_48 : ∀ i, 48 ≤ i → i < 64 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 48 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 64 → Z 3 i = true := (range_split (range_split z3_0 z3_16) (range_split z3_32 z3_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 6 := by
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

theorem low_51 : Lower dom_51 roots_51 goal_51 6 := S_51.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(16, 17), (20, 21), (20, 52), (32, 36), (33, 37), (33, 49), (48, 49), (48, 52)]
def r1sG : List Nat := [16, 20, 20, 32, 33, 33, 48, 48]
def r2sG : List Nat := [17, 21, 52, 36, 37, 49, 49, 52]
def mpG : Nat := 0xff
def pool6G : List Nat := [36425955550225, 52983054476305]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd212a53f004ba59b
  | 4, 0 => 0xdd81e049c718bdfc6f7e33ba4b506e3334e74be613196f7a
  | 5, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cf3000000000000880088008800880003300330033cc00cc000000033000000330000c000c000c000c22003300220033
  | 0, 1 => 0x33003300330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x154332104
  | 4, 0, 0 => 0x26154326155832155021574321575006153
  | 5, 0, 0 => 0x32154
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c0303ff8c70638
  | 0, 1 => 0xff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e4731bfce79e7b
  | 0, 1 => 0xff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 2 => 2
  | 3 => 10
  | 4 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x11f7a88207e2d59b
  | 3, 0 => 0x7bdde1f95eff11d154007e0d531db19e46934ecd30c22fcb244357b71ac097140e5c501400159230
  | 4, 0 => 0xa7355e989f0353f59c09c6a78ae29d825723f541531db19e4e6092384e565e094b6d7431327f83aa218c661015d5e50007e2d59b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4084100001840400a1010214400000002012040400a100d018804000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 26 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x10
  | 3, 0 => 0x8870605432
  | 4, 0 => 0x90909909900
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 1 => checkCutEntry dom_49 roots_49 4 s ws hint
  | 2 => checkCutEntry dom_17 roots_17 1 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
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

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 6 := S_53.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(2, 10), (8, 10)]
def r1sG : List Nat := [2, 8]
def r2sG : List Nat := [10, 10]
def mpG : Nat := 0x3
def pool6G : List Nat := []
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 1 => 18
  | 2 => 45
  | 3 => 24
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xd70136fda883314b714b75247067c29a6d5ef287682309cb5ba5831e5876c86c545cd8f250e2bbf14768f9973ad6133830e542ab2a16b8a3259eecaa05d1787703d1be50025918d1
  | 2, 0 => 0xf2501b9bd97520b2d874491ec231394bbc695f76ab917b39a7b829579d48e4d4913b342982f788ba7d9a06f87baa0a897067c29a7000cff86d9320a5698945c3654e67d6638d20bf590fe83a5530ce8f545cd8f24f9a4bcb49834b8c40f147003cc8c9ba3c3eaabc3952cf2f3682027d30c257e92c270f9929b10daf269c979b1e464fe618bbd7e8185b46211796fefb1514be4614e3283214a903b1108294710f16e4ac0e5b05430c1fc86c0695506e010a7636
  | 3, 0 => 0xc7b33fab9d4d2755844df0c5737e8cc46f589c2e6a0aa8f15f6dcb8f4ee3bc2c48063f504174f6b53e41ca4535be0c7331bb003c307435922bfb55a82ae9bd94259eecaa1bee84160f7eff2c0b3152e10a7fa5090994030207a617d002909019
  | 4, 0 => 0xf3dfe6f78a9a258e89d82666636b5f0d1d5f388d10d86e84
  | 5, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a080940014001400140282828282828280000000000000404a0008000a00080000000000000040682828282000200000000000000105
  | 0, 1 => 0xa0b41414141414100202020202020200000000000050005a0a0a0a0a0a0a0941414001010100202020202000200000000500000005
  | 0, 2 => 0xb41410101414101280028002800280c04040404040404a0a0a000a0a0a0101010101010101682828282828000500050005000400
  | 0, 3 => 0xa0a0a0a0000000000004140000041602020002020200504050405040504a000a000a000a0b41414141010101282828282800200505050505000500
  | 0, 4 => 0xa0a00000a0a000100010001000100282820002828200005000500050005a0a0a0a0000000b41414141410141000008080000080d05050405050504
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x554200e14d221ce215224022391240f2380234c22ca224821c6214420c220402
  | 1, 0, 1 => 0x138f2
  | 2, 0, 0 => 0x2c650db19432d350da188369320c06832019589851732c550c000a1007408059020051c8518d315334d11843
  | 2, 0, 1 => 0x7908018220163087182302350a24d4318f10c0391219408c71a1316050c07de214718c015d215c50c550f3
  | 2, 0, 2 => 0x51d1344634c098f215134d198f30113498816361670da4ca300e949350c32d858c000e1
  | 3, 0, 0 => 0x650f3018594301152430189c9345c19447c6508444650f47d350840001c62007586389a9c6401a9e4315119440074463007194301f5083
  | 3, 0, 1 => 0x62771448a7194400046620184d436161944000067200061621531944
  | 4, 0, 0 => 0x44650c07d6194400062750c001f9e6301f9d4911f9dc1945
  | 5, 0, 0 => 0x7e71944
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 16
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6923
  | 0, 1 => 0xc1c1
  | 0, 2 => 0x5990
  | 0, 3 => 0x33d2
  | 0, 4 => 0x17b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffcc
  | 0, 1 => 0xfcfc
  | 0, 2 => 0x3ff3
  | 0, 3 => 0xfff
  | 0, 4 => 0x3c33
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 2 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 2 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 40 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 40 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 40 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 40 then wireAt i else 0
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
  | 1 => 58
  | 2 => 82
  | 3 => 58
  | 4 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xfafef3fee73a8bb4def40a56bc951967bb684ce8a19ced139b57ce6b9814219e844df0c581401ab17d2ad49076cf594474a153036c65d5be6a48396a6a0aa8f16881d0df649d245a5f6dcb8f5cf361795589761452841cf6526eedc04b6e150141026a8e3eef50173d02312c3bcf8df43952cf2f3804277b375bf17b35038c3a331a62af2f670b522e7e51392cb9fe4829a6811828d0ced1235e9fed22b3111d1d155fde1ca71df81ac06c221902aec0184da17c151a4fc414a903b113723bfb12f9311411e9ebb4118bc4d210829471107c013b0fe6c2a908f3d9a805fb467f05777e2601502f29
  | 2, 0 => 0x70ec71ff6fe3a673673674a866d1e10a6428438a56cfdecf50f007ea4f588fda4f3767734e0629834ccea9114c998a16489cf6d24705ba1e46aaf2b9463eeb9a403d47d83fd986a73e6639ea3d02312c3682173634f225882f7a34182dbb31232d4077472b41bcf42aa0091128b21ddf260a5a24259eecaa2493d45023900eb3216a4b822016cca21f095c521dd937d51d155fde1ceb0ae51bee84161b9550251b61a2a81b59fa551b4f67e91b20373218c74d401844fe7f13f7bffb13edbbab139b5aa412c1c42a129a0aeb11df72b710c09d070f47a26d0cdc436d0b637aab0a7af19509a532e508d75a8a083983200757463d066a4ba80657ee970195ec19
  | 2, 1 => 0xf5800a5af4b5b35ff3dfe6f7c2290a0abbc4b398af1a89b7a49392ec9fc1602b98ffc3a59814219e8fb0136489d8266682dccab27c0937f67a1b4cc472af90427241307e7174c3c4
  | 3, 0 => 0xf1b77933d5a24ac0d2fd553fc4611061b23153e1b10713cda1467852a04e41999df449089438c16475fb252d7524dd007419986d6c256fbe6afaed4d6a2820d466551beb60dc70ba5e7423445a736b08515e9ec6488200a7476075654658deed3fb5be113e27c76c38bfe1403759b0553566d15030a41ef42ed593742b7559b72a892bcd2a47554d2a3100d320d8c33920d8832f1f4ed3361e671e7b1bc899021b082f5c17c53799171646d715b3e5f1154bcfad11b12e8b0df868010c4e80730bb62f770b3e12010a63835e08adae48057cbe0104e4c44d0313d77e021daf2d01ff328b00f1edfb
  | 4, 0 => 0xe3ab8e9fd2fd553fb6f26b9773562fac5f4bd11c4c3906574b42de0645728a333292ae142736583c209909ff20264dad1bac6aad0e37e3e90d863f3a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18a40900000000001406010a400002840202001c40901800e21480644688060400388520200084090180c520480c06090a400002841201018242900800000002000000000600000000100000000300c121480806010a406010085203018840901800000001c02010a404030085201001c4290000c420480802090a4060324412000180429010041204804000000000000000004
  | 1 => 0xc204000041102000020081000020440c000080206000085102000042881808d100808046882400000085101000003080008110480400290a4040000411010000248808000204408000102200000041100000042880008d10080c000000004001081202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 37 (i % 32)
def CV : Nat → Nat → Nat
  | 1, 0 => 0x3463555131d349140f38d04730b2891880061c61440c2040
  | 1, 1 => 0x601df78f05d71b00f0106990106000c0557584
  | 2, 0 => 0x8e70120649a188496140d19091f8cd8d06cb04a28a8a168d
  | 2, 1 => 0xb2402388e34f40a85eae142a2de4c094f7a540f4d0a66028
  | 2, 2 => 0x638634aeba2b635580638d08d3
  | 3, 0 => 0xc30cf1bf341094fa2fc110659b0072990072071bf0c1006f
  | 3, 1 => 0x73870c33072ce3cf2cecd738d1d01050ce6b11
  | 4, 0 => 0x21861061850061461851461
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 3 s ws hint
  | 1 => checkCutEntry dom_50 roots_50 3 s ws hint
  | 2 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 3 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 4 => checkCutEntry dom_34 roots_34 1 s ws hint
  | 5 => checkCutEntry dom_18 roots_18 1 s ws hint
  | 6 => checkCutEntry dom_40 roots_40 1 s ws hint
  | 7 => checkCutEntry dom_24 roots_24 1 s ws hint
  | 8 => checkCutEntry dom_48 roots_48 1 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_40 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_48 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1_0 : ∀ i, 0 ≤ i → i < 16 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1_16 : ∀ i, 16 ≤ i → i < 18 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 2 16 = true)
private theorem z1 : ∀ i, 0 ≤ i → i < 18 → Z 1 i = true := (range_split z1_0 z1_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 16 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_16 : ∀ i, 16 ≤ i → i < 32 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_32 : ∀ i, 32 ≤ i → i < 45 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 13 32 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 45 → Z 2 i = true := (range_split z2_0 (range_split z2_16 z2_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 24 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 24 → Z 3 i = true := (range_split z3_0 z3_16)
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 6 := S_58.noCircuit

def isoMv_46 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_46 : Lower dom_46 roots_46 goal_46 7 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_54 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51

def isoMv_57 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51

namespace S_55
def pairsG : List (Nat × Nat) := [(16, 17), (20, 21), (20, 52), (32, 36), (33, 37), (33, 49), (48, 49), (48, 52)]
def r1sG : List Nat := [16, 20, 20, 32, 33, 33, 48, 48]
def r2sG : List Nat := [17, 21, 52, 36, 37, 49, 49, 52]
def mpG : Nat := 0xff
def pool6G : List Nat := [22076469814308, 36426172403985, 36370591781156, 36370591589393, 52983053226257]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 12
  | 4 => 40
  | 5 => 25
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xca6a09654baafde639fb813d36691a562e2b80a11851d613144fc16b0f3c85f3087fc0cf06e17a2f032ef559007b2b79
  | 4, 0 => 0xf17354f4e636eb6fa43c25749ddaa6f0877f20f77c84ac20781fa2086743dc34641ab4a7640b7b48597b50f1596013e8595cd004559e7377508b37ff4f6e837b4aa5fc864856e2fa47aeabe34735cf2f467d3b0545a9394644954289425de06d3f82071137162cd735a995082aee61832545d9af2505df3921d667121b0ce9d916b021ae14bcf62410f5e6b9105797e20b900f530b5014dd0aea99be04510241
  | 5, 0 => 0xfd064db2dbecbf19d04b2f33c3d41e43bef43589b8914d6aa52812d9972f164d751f5829700c1cb15a3bd4ed5543a5b842084cab3e888d6829cd67c81f5fa35d1c7a415816bc180e131e236610c5cecc0fda0d6e0b75035609f08f1f0925f6ee0219892a
  | 6, 0 => 0xa7f84cc59d33653c9355bde167d0cec247380f172352f7d6
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00000000ff000000ff0000f000f000f000ffee00ee00ee00eeff00ff00000003ff00fc00ff00fcfc00fc00fc00fcaa00aa00aa00aa
  | 0, 1 => 0xff00cc00ff00ccff00ff00ee00eef000f000f100f1f000f000f000f0aa00aa00aa00bbff00ff00cc00ccff000000cc0000f000f000f300f3
  | 0, 2 => 0x3300000000ff00ff00003300000033aa00bb00aa00bb00000000ff00ccff000000ff003300000000330033ee00ee00ee00ff
  | 0, 3 => 0xffff00ff00ff0000fc00fc00fc0000ff000000fc0000ff00ff00ff00eecc00cc00cc00ccff00000000000011001100110011
  | 0, 4 => 0x110011ff00cc00cc00cc0000330033003300001100000011ff00fc00000000000003000000030000ff000000ffee000000ee0000
  | 0, 5 => 0xff00cc00000000ff00ee00ff00eeff00ff00ff00cc03000300030003cc00cc00cc00ffff00ff00ff00fc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1c634440c604041cf30b41c631041cf1404386344428630b41c630b4286140400920031c614440c20404
  | 4, 0, 0 => 0x1d218c015e1c6740500f3004d001dc04041cf31455473c631456c718c1147185680500064c60c028620041cf3005d40300556400731455001c631440063004d0048c0114
  | 4, 0, 1 => 0x1c632901681c204050063049d000a3040400e3048500292300400748c010098c02541c630491428c604052863007d470810225001021590000c816329218c014718c11f5
  | 4, 0, 2 => 0x1c6200454718c017500030094de38630451c63049d40180a96400702a850024c0114
  | 5, 0, 0 => 0x718c01151c631a01f601e286300500018c0114000019040300f18c01650001c631840000263003ac73c63006007b06304500028c021400018c11640001cc121400e1c6304501e1c6040502b2863005
  | 5, 0, 1 => 0x2b1c63005000386304400fb4630050000073203ade1c63006000289300400c68085651cf18c015600a18c0115
  | 6, 0, 0 => 0x73c6300500064c6804000286300478718c68060001c6040400731a0215
  | 7, 0, 0 => 0x718c6805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8c70630f8c70630
  | 0, 1 => 0xc7f8070630f8c007
  | 0, 2 => 0x7383807c70730
  | 0, 3 => 0xff06c6ff00c0cf
  | 0, 4 => 0x7c03f08c0383800
  | 0, 5 => 0xc0f7fff900ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfce79e73fcff9e73
  | 0, 1 => 0xe7ff9e9e73fce49f
  | 0, 2 => 0x3187b03e70373
  | 0, 3 => 0xff9ee6ff00e48c
  | 0, 4 => 0xe41b08fc001863
  | 0, 5 => 0xe4f7ff6100ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 46 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 46 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 46 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 46 then wireAt i else 0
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
  | 2 => 19
  | 3 => 127
  | 4 => 275
  | 5 => 158
  | 6 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xc7530f5fc3d41e43c2e02090be6b1d1f8427d2487529316262c72f534a6a361840bd92af38fe213137660ad2262bc3151b21d68b122d80d611bbeaf10efdcf5a09ea93e20619bd570039353d
  | 3, 0 => 0x45e24fa740bd4745402060413fbfbaf73f856a9b3f1796673e888d683c59a5e63abe03933a8d246a391ea51538deafd236ed2d08361faf8735b48e8a353c58f435378b3d331a0f22308d2abb2ae35f2e29f8729328b73a42281a617c25c214f125029d8923a05e3e238d4e3423072604229f275e21c66a04218af86421649b941fcf87b31f83f9cd1eaba68e1dbf2bec1cfec6871c7a415819986b1617acfee114bf5ec414bcf624149c051714823c1f13f53cf911bbeaf110c5e3a80fedd5ac0fd17aec0e1fb4880e0db3150da275a00cba338d0b36197d0b0d538609ea93e2091ca5ff08b15d32088f3a280854c6cf073c7cfb0619bd57040c698202a0932e
  | 3, 1 => 0xf7740294dfc1d1a2dbecbf19d7fd646dcfeb2b36cad7efbec3d41e43bb2a188aba72ab59b9bcb82aae6a1d96ad0b41c2aca20c9babf67c8cab39ccd6a8881bdaa84517fda58d5f98a4c1aa78a3beb6369f4864cc9e111ac69ac680979891e77696b4fb528f89b06d8eb827968bbc500b89a7864389a4ec1e85c2061a859300ba857a41ec854b464f8170275d7f5bd6af7b0c9b95782d0c457751c31377390e927481950873fb8c75713cc04c6fc783f2699654dd66a094ab607389d460338f5e5ff686875e0e265d5d91875a5ca4adbc58e6304b55b4f5f3559e7377508b37ff4cdeb3e94c4f800e4c2396de4b147cb2487eaf384785b2db467dc502
  | 4, 0 => 0x23a2299e238d4e34237c428d22fea7ec2213f71021c2cd95212245e62113ed742104bc512076a2281f8bc9e41ecb39a81e3abeb61e2e902e1e1fe5931d7533581d636ed71d18d2041c79d36f1b26bfcc1b21d68b19e5309519c787df19c426b818bf7f5716abbe3d161bbdc914d55ef214c5b1a912ec8b5c12d727c61207940511bbeaf11169c76610bf60d910535a130fe88aed0fd17aec0f0fed340f06513b0e6f60320cf9c1580cf949400ccdbb3e0c0cc16f0c003ab40b6ad13b0a6ea1b70a02369709a334d60604b15205dd75a905a6f0c005128cdb050097d303b19bc302dfb54c0219892a017dafed0165dea001410d7000b2ba0300847df00076753f
  | 4, 1 => 0x43c3364643bec94143508c9c43085b8c42d92ef84163cde540bd474540952ec23fbfbaf73f856a9b3ef94b153e9db8b23ddddd743dd54af23d4867cc3d36159f3ca4f05c3ac6d2183a9c470239f1ffa7396ea141392c8e4a38af121e3833fdd7382b19a337e41e5037680dbf36c8a74136c6f1883662610e361b91fa355dae0a34f5078c34a008583462302033b0ce0333ac0aa532fd4a4d3254d247324979843228882f32244467316318d8314008962f869b1e2eb68a092e6c9fc52dcb978f2d83045d2d2d9a7c2d059e6e2ce65d252cbfbfbe2c964b642c317b632bd624562b9bbf6e2b89357b2ad507122ad0b8cd2928270b2911d90728b5651627d321ad
  | 4, 2 => 0x6c203ee46b5d00066b4b095569cf768a699b4da468da68bc686f1ca767ee6d9d675c9b0267446e96669f50c76637cddd654e71a864fa3d2e647def9263d457b263c0995462f2f9216105f0145f5a67d95d4d68de5a8d5382599a600258d488d35703539c56d19780565abab8559dec475561bf51552ce7a653d0880452921cf75286dc7451e9c83351911e3a512e30e750d9fc6d50b5c8fc5019ac2e4ffe78c14e6124e84e5198ba4dbb401e4d9b5eb74d7c61264cd2f25a4cb7c6c04c4f800e4aee1a6048539f1648226a2147cb57e547aae5e8476829c347380f174702df3946fb4123460dbc29451e3f4444e9048d44b9fef144b53b9344b3f1b443ef8dd2
  | 4, 3 => 0xb61d15afb5d6f5e8ada01da3aca72d36ab5985f4ab39ccd6a7f84cc5a7cad954a5e2e6eba1a4a2b69f48cb169f374a629e30426f9dcbf1439a5ae7b29a5055069a240eea970d733f96e9520b9682118c956985129547ac3a93c90d8d93c894b2937c71279355bde19106b3578e9352fc8e7f949e8e7f19be8e50135c8cb6480a87eed85a8763e3ee85c2061a850d594c84ce086783d7961583a2437d8330b7ac832128607f5b97f17c14ba9c7ad8a77879f74ef777017f2476e5a76c76a65f1b75d478a475284500751f582974dd88a074b8d52c74aac28f73c4d77973471e8972f8e122711c8294708761dc704490a36fadeb3a6f2b0af36d47700b6cb869b5
  | 4, 4 => 0xf710fa20f624ff01f456cc03eab1ea9ee365f760e314b4e7daaafd3cd93d9cdcd6c3efc5c55474fec5224353c5114345bff443ecbfe28643bf92913bbdb05e24b8d40a42b8a6fc16b7285869
  | 5, 0 => 0x2a78abc32a4b8e6b288679492866334e277a71f025685db0240a878023cd1b2723a05e3e231567d82273a8672232fdde21f37e3720c65b7020835d341fcf87b31e22a7ac1daa59791d7533581bb2774c1abda9cc1a203ff1186f05ca186a9eb317d82db116414ce4162b4daa15f3423f14a6b234145f2cc2135bb364135aa6eb12cdb26312972d501249c6e81129ccf010ea4d4910e614c70fe011240f801d7d0f5830270f415a950efdcf5a0ec656c50e2d2d670dd33d760d50ef530d1976be0b8f36fb0aa9465e0a75a22f0a2e1f1d09c8234f095d3c2108e2f8b20619bd570609f4f705381bf6046cdd50039f63a4025a374e025175fd01052bed0040b74e
  | 5, 1 => 0x9b48f53798ac3393984bc6ab97dd2c2c9527c13691a82221908e91a98f028b4c8e3f9a288db26d248d86df228c8478018c2987918b41233886d0732086983090857a41ec83a937c783a890b5802b286e7e83fa537e36a1b879d197a0785d6ce974ada41f747110fe6fc783f26d2fac366ce40a3a6c8c5d6e6aa8638d6a2b35ee69e6349c68da68bc688ac3ec602887c15f214d135e80a7fb5d0d3f9d5b852baf5b832c80567cb6dc5628f1ea51f3be584e72fc2c4e45fa3b4865c34346c34c4c4312affc3ee3d2773e1aaeae3ddddd743d452a9b3d019f603c2765e83b54bf59368bc243341aa5da30c55ec12e45371d2e4487542dc06de42d7f5c7a2bfc71b4
  | 5, 2 => 0xf710fa20e5371376e2bc474ae02a4fbcda684f32d58bec82d3806238d2103efed1024eedcb68a13bc2e02090be053fadbd6db01abc436a2eb37e11f2b27b5fd8b1d895cfb1d6efa2b1572bdaa980859ba7a0db4aa5e2e6eba2fe7ee7a274e104a26e0e1aa1b33360a191384f9f48cb169e30426f9b9df883
  | 6, 0 => 0xede69525c9533b61bf98b147bef1a836ba2e0454aaf62263a5e2e6eba3f876e69661eed3963660d18c5812648c2a344e5ed8739944608fe22cc02b602932dee32659db28236d2b7b218af8641fde185d1249c6e811927a610f1467160ed4e76f0eb976a60893e084003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4608240a0005901320c08000001c2090280055048c13020000000090202000000000000c00a41a22098180000000000070012a09182604000000002840000a818a051818014c244053020011a4880a6040035412204c08004a8246298180000000021046c82c4880a8040005891014c08b20b21a40a01304550488d4020c82c8690a80719058c9015008320b1a242a018000003406201000002681440899058d110500d8a0a82464a01800163444130300000000000000005909304c08000000000001000000340a200
  | 1 => 0x1c480826060015412234c0c00051a220981800550488d302002a0468826060000000124400000000005080800000000a1040002c6480a60400058d1014c0800000004208000016434813020029268882606000590d214c0c000b00a461810000a34005302000000508240800000001244040000000000028001504885303000000508240a0053491014c080000000000008000000000004002a06480a6040035412214c0c00000246290180000000000060002c829186060005891314c0c0000024409010000000006101
  | 2 => 0x420400000d020480800000000000400000344052020000020814404000008d014810000000a4610100000000c9108000000010a20a0000101324808000012202901000004148c2030000080990404000009110480c00001a22090180000234c1202000000910a40600000c921480c000011a6290180000104c8203000000011a21000000c90148080000210609010000000041105000000710240800000000144100000024609010000a04841303000000710040400058c9204c08000b192429818000000085100
  | 3 => 0x911a406000004102880c0000122609010000000006105000000908240600000c102880800001a242901800000008010400000869024040000109304808000000040882000002344120300000028144080000081038808000011802902000000000e102000000001420a000000503880c00002106290180000000411040000062814406000010c2048080000192409010000034005202000004898a406000010931480c0000120629018000024041203000008690a40600000d1204808000000a071010000004805202
  | 4 => 0x508180000000c510300000001902040000000028420000000002881000000008c1030000000192204000000023440c000000020881800000000a10200000001822040000000230420000000042881800000000e108000000010220400000003204200000218429018000000005105
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0xf030e0d0c0b0a090807060504030302010100
  | 3, 0 => 0x2120171f171e01101d1c041b19031a1903180e17121612011514011312011110
  | 3, 1 => 0x263016032f1c1b2e122d291812252c2b121c202a292824272621252412230122
  | 3, 2 => 0x282821151c393818372c172c1a36352c2c12341c20191917243303322e31142c
  | 3, 3 => 0x1a0345441717431742112a28132d254130403f143e26333d3c281c3b201c3a
  | 4, 0 => 0x34f554645034921552854534f521a2851215150104f4e4d4c4b4a4948034746
  | 4, 1 => 0x6725664e62655c64636261452925605f5e5d5c5b515a285958214f0335572156
  | 4, 2 => 0x54382155616c244f6b5929641b036a2d5c5564666a4a665c4f696828684e661a
  | 4, 3 => 0x731629610372712803462951700368524f6f566e1a5168676a03244d5d576d55
  | 4, 4 => 0x55792560552901686368785055776a0376756a285b285b03741a512d55611d50
  | 4, 5 => 0x25036762697246697c7a5367605553621063036c297b7a28465d4f5545764663
  | 4, 6 => 0x725728744a3a247d4a4d76776b62724d4c29457728604a6953035d2d59030376
  | 4, 7 => 0x4e5156455525722d0172822528812455255180257f24287a457a2d77107e6b03
  | 4, 8 => 0x614a755d4f29452557295951815025452d4f51
  | 5, 0 => 0x8783888583821a8357878783708387838985838788878201868501842d838329
  | 5, 1 => 0x5887828e8428908f838e8d85834b8283838603858c878b8b8785878a58288383
  | 5, 2 => 0x28575d8b28912884460186838c8b828885908348878789878582287029754690
  | 5, 3 => 0x8f8d83038528848e288c8f918e8b1a1a28878f5d8970888d8e281a2d4b2d8d89
  | 5, 4 => 0x2d8f1a8d907558858a838d2890282828908d858575018a2828708d282858
  | 6, 0 => 0x1015d1a285d01011a0101285d5d5d5d5d1a0101285d1a015d1a01
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 1 => checkCutEntry dom_49 roots_49 4 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 3 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 4 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 5 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 6 => checkCutEntry dom_17 roots_17 1 s ws hint
  | 7 => checkCutEntry dom_36 roots_36 1 s ws hint
  | 8 => checkCutEntry dom_53 roots_53 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 12 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 40 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 40 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 25 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 25 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(2, 10), (3, 11), (8, 10), (9, 11), (16, 17), (19, 27), (25, 27), (26, 27), (33, 49), (43, 59), (48, 49), (51, 59), (57, 59), (58, 59)]
def r1sG : List Nat := [2, 3, 8, 9, 16, 19, 25, 26, 33, 43, 48, 51, 57, 58]
def r2sG : List Nat := [10, 11, 10, 11, 17, 27, 27, 27, 49, 59, 49, 59, 59, 59]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [47464542449930, 56294858887441, 3312276541706, 47464641007882, 64021504658186]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 13
  | 4 => 73
  | 5 => 139
  | 6 => 80
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd45a2385d314fdbfcdb56753a24f457589cb25427b1c024c77efa1f272c8c2fb49b62ed62c86e63d15af051f0f4302fb04b593dd
  | 4, 0 => 0xc41db247bba062c2bb6bbb60b94d6dd1b808480bb2a8b19fb10aa10aaf703bd0ad8b88df978a40678b104b088abd775f89cb2542886201ec86b5be6686b1777a825811e77d3018877beaf2c17bd1afb47b56c4f47859152a77961f8a76ac1572768b5c5570039eed6ebe6f8e6e995c326d82a1c86aab9909662cb740654c029d615be78f5e2987a459f517b75785ae3755b7f5625431102853455fd54dc5f53f4bdae32c4afb549c4a72148549b62ed644789baa426fa9fb4084335c3e6308cf3c888e3f36c6a66d3568ce992ad51a7c2955671927a924e6273136b425dd9545245edf61187c9f9b11be1dc00c0bf9ce096e7c8b06d249b405e689be050a2e52
  | 4, 1 => 0xfaa24f6bf5d329f6f4c8480eee482bcee22d4c8ed26b0e42cc652ca2c77ead1dc4fa69fa
  | 5, 0 => 0x5544ca5053277bdd517b5eb35119cf794fe533e44dc7e5714dbe07844daba989485e71184603a9e6448e48fe442637c94270fa8b40fa42333f2eb2923d0786323aab3fae3a96112735367abb2fee9ee82fee20152fd698362f11ccf12ea979222ea8fa4f2ea7a7052cf47e7e2b74ed2229df8fd5294963e329481099278b0a2527882bf8271230da1fdac8951f173dc11df278fd1df125b31de604c91c4674f31a50a7f019c37a2b19b7a755187107f61863d27317b916b6176a357f146313c814145f09141180dc12f75a3412281c45119b8bdc118a4cdd0e60bc6f0b5e14230875fcf00874a9a60803dc5307dd39c90799491b0698140306799a12049ff2f1
  | 5, 1 => 0xc8327981c72096dac6dca62cc677b91bc619ea27c4775e2ac47013c8c0835d23bf107d5cbcda9d9dbbcbe4d2b541a61eb3b99276b15876eead818379ad32a242ad0cb207aacf0151a1b31f39a0d86af4a0ba1f7aa006dbb39f93452e9e3d16699dcc49169ba92f34999b26b297226ff19709c8e3968135d4953c100e9522cd0194eb541c91aa327790e73cd78b3a077f8ac66b4d848ec4d37f7dd48d7d2eed717be0ed5b7ac2f2157aad04dc7a4e6cc5700395546fb0c1ab6ebe6f8e6c36a7456828a2ba66d710d963c331d2622362d360de3d0d5ee104c75e2fc5fd5de2dae05dce30a95c5b867e5b9f5fbe5b8025f35b7ea6a15a5950b7581b4b7255d9ab8c
  | 5, 2 => 0xed560f12ebbc2b8fe8235bd3e156c416de4b8747db02a3cbdac67442d9bd7e05d791cb54d5ab1d4bd2ff5cd3
  | 6, 0 => 0x9ddfe2209c9fa1159bdfa12a9a34f06a987a57cc97400aa996800abe91fffc538be91fc38747e9818663251d85cbb5408587c4927b7480207a2f5a5a766ca3b6702d51cb6c78992a6b26dd0e62f5f89a60d437a75ab6accd5557166153e72e74500c6cf84bc13e3c4a5c7d114a002b7b493f3d624927b583480b13b747fa179c47f8c4524458468f43231049425e8f3f3cfef8d33483af6e3469d83f3452812731b4efc031a80ded2c4877812b7939922aeca9292adb6a2a28ec0a70210d0452210762e81f895b731c2b91e01a29c5071715e60012b0cbe010bdf9210ed2da210e5af45c0b5e62b50a8b09b908b4e6c406a72c5f04ce12e101747920000777cf
  | 6, 1 => 0xfaa7e163f9565e14ea8afbc2dfc8d668ddc13115d71450a6d50c53cbca1aedeac64a0e62bff5ee17beb0c851ba0b3cc7b7f2a71fac96227ca7368c10a576a76f
  | 7, 0 => 0xf5b1436df051ad01e4fac21bdf9b2bafcf7e460ebc079af2b5f0be627d6da2187407ca1a5bafac8c38da78c02a0f166e14446f530d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808000008080c0cc000c000c000c00000000000000f0fc0c0c0c0c0c0c0ca0a00000a0a0303f000f000f000f00a0a00000a0a0f0f303030303030303
  | 0, 1 => 0x303030303030300a0a0a0a0a0a0f0fd050d050d050c00c040c040c040c00f000f000f000f03a0a00000a0a0000f0f00000f0f0000505050505050000
  | 0, 2 => 0xf0f0f000c0c0c00f0f00000f0f0003a0a0a0a0a0a0a0af050f050f050f00c0c0c0c0c000c005050505050505050000f0f00000f0ff0f0f0f0f0f0000
  | 0, 3 => 0xf000f000f000c00f0f0f0f0000000ff000f000e000e00a0a0f0f0a0a0f0aa0a0f0f0a0a0f0f0000f0f00000f000000f0f00000f0ac0c0c0c0c0c0c0f
  | 0, 4 => 0xf0f00000c0c0000f0f00000a0af0f0f0f00000000f000f030f000f03808080808080c0cf0f0c0c0f0f0c0c000000000000303f0f0f0f0c0c0c0c
  | 0, 5 => 0xf0f00000f000000c0c0c0c0c0c0c00a0a0a0a0a0a0000f0f00000e0e00000000000000f000f00f000f000c000c50505050505040400f000f000f000f
  | 0, 6 => 0xf0f0f0f0f0f0c0cf0f00000a0a0000f0f0f0f0f0f0f00303030003030300f000c000f000c00f000f000f000f0ff000f000c000c00505000005050000
  | 0, 7 => 0xf0f00000f0cf0f0f0f0f0f0f0cf000f000f010f01000000000030003a0a0a0a0a0a0a0f00f000f000e000ef0f00000f0f0101000000000000505
  | 0, 8 => 0xf0f0f0f0a0a0a0af0f0f000f0f0f00000000f0000000f000000003030303f0f0f0f0f0f0a0aa0a0a000a0a0a00c080c080c080c08000000005050505
  | 0, 9 => 0xf0f0f0f0f0c0f0cf0c0f0c0f0c0f0cf0f00000f0c0000f0f0f0f0f0a0f0aa0a0a0a0a0a0a00505040405050404f0f0f0f0f000f00f0a00000f0a0000
  | 0, 10 => 0xa0a0a0a0a0a0808f0f0f0f0f0e0f0e000000000050005a0a0b0b0a0a0b0bf0f0a0a0f0f0a0ac0c0c0c0c080c08f0f0f0f0f0f0f0af0f0f0f0e0e0e0e
  | 0, 11 => 0x5000500050005f0f0e0e0f0f0e0ee0e00000e0e0000f0a0f0a0f0a0f0ae0e0e0e0e0e0e0ef0e0f0e0f0e0f0ef0f0f0c0f0f0f0ca0a08080a0a0808
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x403013001809090c04c10a1e62430e3123441891820c584146243083040439860214c104066080803
  | 4, 0, 0 => 0x4a9020a412087234447c20a404105214407c20a43c0820a43a10a914044c51140410e1140410d9a40410a9941208c1542e0820a42c08215412502084044c9114
  | 4, 0, 1 => 0x640820a412c42304085551145e0890041218905404b8a91412b40284041091a45810aa8420243084042802b400243083121092a412082294085542740018aa63
  | 4, 0, 2 => 0x6a0970a420185054001850534a085344120840045e08500420cc20a4121871541218505404540264120820e4041051a46210d914001052a3200970a4121052a4
  | 4, 0, 3 => 0x120823b41208a8f4120870042008201400082013120820141210aba4720821540428005412c421b4202430e41218ab84002430e36a0850046ecc20a46c540284
  | 4, 0, 4 => 0x41008540c548c040410abf420280284121968547c0820a41218705412f42154041053c4
  | 5, 0, 0 => 0x8e259842ab1c2155045528214008aa544105285411810414a94104151541042a4622c31208a8056e2410424a8048424a150090412129012116a852024a8050a004845aa1128282548a806c08a804
  | 5, 0, 1 => 0x4a1092822a80104364540090c560200041054446e0821522a802155045504d0410aaa51210da85980821522ad4482092d4482082a22a5120824a56b2410414a8048208c150480410aa8020243124
  | 5, 0, 2 => 0x12082120aa000100c28c01012185210120820856e4010414b3e48208294009044c92001208208400dc1041480100414a12789041092899c0822d50040315228dc48208295009082942a512cc2125
  | 5, 0, 3 => 0x11314602782082904822a0202a0120821b500241131493c48208294025661052501210aa854a2598414a404822401400226548a090410aa159e0821522a784820855448226548aa56610a915
  | 5, 0, 4 => 0xa2241042aa40482140144822a015a9004105055000820a0a8da702085561c71218aa82085489a5a0b01042aa80104244544820838aa9004540115120820a0aa404828255502c0410aaa512902155
  | 5, 0, 5 => 0x6e241045aa257822a0148096610aa804a18d9148e24a8050a423020829480904b8aaa00410511500944866094c4b1085544b20410aacc120a915520241041ca241042ae140090410720020085004
  | 5, 0, 6 => 0x11c315228241042b555a8904540280202432d46b1810414adc4b308554000121969a5124802854a2414200ad44825c5552890412a2b51208242500bc115008404862a1540090c542a251208ab45
  | 5, 0, 7 => 0x4a25984b0a241045a1544822a002a909c0820a54024104aeb3e68208554025140142004a1891144a2450050a9411b00456b090410aa804a2431b44a5402822a241041c15528904c002a59008a805
  | 5, 0, 8 => 0x96c8208295f090410aaa544cc20a5009430a228241042af161901218aa8208548c05010c4862a82410424ad63893a10aa8000d83153
  | 6, 0, 0 => 0x992448208558000200820a4009448224014010120820a500241042aad6489056c215600000250c28c0100410a9154a26d02085580004a2430a44a88482096180471208a8054b64482085580090410ac054a884b3085580004a18a914
  | 6, 0, 1 => 0x804842aa1404c12082155871c482085580004a0850040094482140152c6120821269826e0208559053120821566b2448208558025045401154a24115004592a21210aa864118482085592890410ac562026e020855a3c612082156
  | 6, 0, 2 => 0x941043645404f120821554b784820855a3899c082156009448208c140258c0820a54b184820829800020243154a11c48208559289b808a8060001782085512c60410a9166e404820855a7c912082156009415d0855403712082155
  | 6, 0, 3 => 0x2118482085580259c0820a500801042a454025120821b500969890c5552899c0820a640241042a4580470410a9154b381042a4592890410adf6008048208494010120822d500404822a0148090410a85600241042a1552899c082126
  | 6, 0, 4 => 0x944862a4540101208212500012890c4908099c082156009449500a140008e2431544b701042a4592d31208a80600941041445619012082156010c48208555ac6120821560001b0208550000400820a400804820829402504109115
  | 7, 0, 0 => 0x128208290025120820a500941042a4552890410a916009448208494047120821554a26702085592d3120821564b18482085580251208a8050040482085540004a243154012448208555289056c2156
  | 8, 0, 0 => 0x2512082155
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x208e280003eaa361b32cc61bd55c
  | 0, 1 => 0x5571b6f9a42280cb31860f3c2490
  | 0, 2 => 0xfa83cf06dab6dcaa024950c3fff0
  | 0, 3 => 0xcb03f03cb21b6e6dbc30c0c3aaa3
  | 0, 4 => 0xc0c30afc033cc288fef30033fa3
  | 0, 5 => 0xf302aa06d83ce000ccd239244d33
  | 0, 6 => 0xffcfc60fff145ccb032cfca02490
  | 0, 7 => 0xc3ffffcb700106dacd23f3d0005
  | 0, 8 => 0xfdabefc040c05cffe9a68aa88095
  | 0, 9 => 0xffbfaeff383fee6da2491ff338e0
  | 0, 10 => 0x6d8bfef0045b6effeaaa2fffbfeb
  | 0, 11 => 0x1047ffbe383beeefafbeffbfda62
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xebbfaef003faefffc3aeffffc510
  | 0, 1 => 0x1443fffebbfaefebbfff0ffc0000
  | 0, 2 => 0xffbfff0ffebaefebbc005003fff0
  | 0, 3 => 0xebbff00ebbfffffffc00f003faef
  | 0, 4 => 0x3c00afc03aefebbffff0003fef
  | 0, 5 => 0xff83aefffc3ff000405000014510
  | 0, 6 => 0xffffff0fffc510ebbfaefebbc000
  | 0, 7 => 0x3ffffebbc010ffe8510ffc0005
  | 0, 8 => 0xffebfff0000010ffebffaebbc005
  | 0, 9 => 0xffbfaefff83fffffe8005ffbfff0
  | 0, 10 => 0xffebfff0003ffaffebaeffffffff
  | 0, 11 => 0x3fffffc3ffffffffffffffffa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 96 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 96 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 96 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 96 then wireAt i else 0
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
  | 2 => 5
  | 3 => 85
  | 4 => 520
  | 5 => 798
  | 6 => 322
  | 7 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x3950eb612a4fb8af192f72a518da40950e1c2c1a
  | 3, 0 => 0xa473df9ba1453a369f93452e9e5654c19bd956ff97b983bd9728933d8fd0a3bc89fa909289a611e6847d7db5812adf6b80b0860d7dab0d577c689d437beaf2c17b08c2c57650f9c4764102dd716c5a12715030cc6af1817f68d2aaf365d9127d6133c7575fc386a35d7c5faf5d5af8255544ca505387d16852a208ae4fb9b0f44f6f849449b5b00346f5c7ba45e1d03042b5da9a4182811e3f6b95153f17e6493a9611273950eb6133f154f53389554f32b46a752ccad3742b8fcbda289a6a0f2631db91247b323f21deff681fae90371e4435ad1e3394061a64d7b31919d1b9160007ba10d2a98b10bdf9210fd4fdc20e4d388e0ba4d54a09e9b656031199ca
  | 3, 1 => 0xfedeee23fa349023f30f7666ed77c3f6ed030608e9164f63e8f5366be5adba14e0071faedf2a67fbddd4985ecfe59a28ca7cf184c20567a7bf5595e3bf29c1a1bc61014ab758e4dbb3ccf9bfae2d8fd0a961a1b5
  | 4, 0 => 0x13c23f6713bb0fbd137f04f41371e7fb131dee021298cd90124696be110170f810d2a98b10bdf9210fff6b360f1a23d50efbd3c40ee82ed90e62a8fb0e5f78c80e4d388e0dc05eb90d19e2020cff3aa70cd101de0c8a5b150c57b0b70ba1da8c0b9afb450b73131f0b5e62b50b2edc1c0b2525dd0aea61d80a40dfe60a198ab70a06ef5109a432bb097ce04f0970fda9092e89230913a610088a28eb0862c4c6081afd1507931d3606e24f0d06c8e143069dd2090689ab4805d5060c054f405604df839704c864d204a2e69304a1da8303a7f309036b580c0315b25e028576ff020d1ee50186060c014e87340145d417012a14dc004aefa6001c2839000777cf
  | 4, 1 => 0x2bc4f87c2b5ca4ad2b5c25da2b4629162b0729422adfbfde2a23c6d82a0f166e2a0c74fe29e70d0328b4eefd289a6a0f27e9d99a277138fc27712f8d27003b0526c84afa26aeba852686d5942631db91259bcbc5249005ea243961512382b2a4233ad3a323109207215a55132123316c204caaac20400cf32015374a1fe47d5e1fd7f2eb1f895b731e4435ad1d694ce11d2ec58c1d2043ec1c3ae3311bca694c1bc39b001ba9fd791b5377ef1af761381ae6ff6119a8be3f1980e1dd191b4d6c1919d1b918e49f4118d17e6718b9ffa918494f05183c506417a7b4c116f72a9e16684bfe1647b55416453d231597cacc1587700f1577ec47150af3a713f0f616
  | 4, 2 => 0x4456199742f6558b42b9b12a425e8f3f424e4271421f980e421ee68e4143bfe4414174894120119f4108336a40d34942408f337a3fedceac3fb3df3c3f806d433eb4941b3e316b0a3c646c073bb018753b50f7c83aa860923a9611273a5448d039d8baf13950eb6138ff2eb138f2ba7d387b1bb43867e1a5383f41b7382a416637cefd15368019b5361e687535d5abd435ad9b22355d5da43557d8263536c7ab35367abb34d02fdf3462cee0345a8c3c33f154f5337dbdaa337088273311d264330e5a3632c5cc6a32a9a2733276eb3331a9e1f8317c78be30c8bbbb30a570a82efd5dea2ea979222ea8fa4f2d041f0d2cb727c52ca841902c9702912be53a26
  | 4, 3 => 0x5f32ed7d5e2742545ddaa66d5d9168985d7db03f5c06f7e75b995fe35b2aa0f15a7d88ae5a1ad22a59bd9e035886cc66580bfcca57d271af5774f8dc56f1cf6856d86e07565fa45e542b0eaa540844d153f7390153e72e745299304d51f7f5db51d94ebc5178d79b50ce68fe50c763be509c6d3b508e4eea507d4605500ffd4e4fdaa7684fa1e89f4f89de674ee7ec5c4ed7856d4ea77f244e744d414dbe07844d8a8eb84d22f82a4c985f6f4b2683a54afad5c94ae34dea4acc5cc94a5c7d1149b5b003498855f0497c727f490045904897c0bc4801343247dff14e47c361be477c9a06475775ef4681a2d64621ecb54562d58544e0e92744dea8b044b6d0ef
  | 4, 4 => 0x7616a95375e0274275c36281758ba68f746a7c7b74683dd7737daae7732801267323181172c285437238852171754e00715030cc70e36441702c10236ffa04bb6fce11de6fb2b3fd6f1c301a6e5960f36e58bd7a6e4e073f6e3431916dc381a56d88975b6d760ce66cd8eeb56c3b42716c36a7456c2bb2f86c26852d6bf09a606bc489936b719b196b34716f6b2b10ba6af1817f68d49b2568cbe2f167b8e29666b91a8265f53d7b65d9127d6591eb1364e7917a645eeb17645675b763fc5ff26340b7da6306cd5062a38c47629e57a3626c96bf617a298e6171d4c860fd4f7860de3d0d60797c116046e5076013cb8d5ff5875f5fa061785f87fb0e5f64fc43
  | 4, 5 => 0x9a3963599a01a35a99390cf29922988498fc9881983ba325981d576e97ad6c849779a89b953edd03937b422793677e7392f888369272a409917de4048f0796838e54ec018d6be7b98d4a0feb8ce3e86d8b3a077f8af0076a8a6537d48a1baf6c89fd25fe896729e7894af64788d689a688d179018788160a870feb008638848284868f7a843a80a38376f33a8335586e829f6556818b71618112119780b0860d80a731808076ad0e805c32577f5b91f57f2b7c807ef0331d7ec38e487dab0d577c0e66157be0ed5b7b5646217b54f2d77b50efa17a3d963a79edba7b7996c80e7928fb4379084a3978ef909478dae65d7820085477683c327743cac576d0cc55
  | 4, 6 => 0xbda62710bc59fffebc1811ddbbc6d52ebb0cca4cb9f5ff77b8dfae89b7f2a71fb77d3a07b61243f6b541a61eb52a744cb52218fbb5121f85b4f7a609b4d28c81b4a7dc66b4a4e799b44ea91ab3a4b32bb380181db22f25a5b1938c31b079b08ab0525a02aff809d0afb5df66af6191acaf4ba375aee01db2ae9f1491ae7aee09ad87550dad4d50e8acf297b1acf14467ac96dfe1ac96227cab7fd1c1ab5ff950a89176d4a80bdae7a7944737a77b8e0da773720ea72c3cada6e3b2c6a6b58548a5b90561a4c3ae2fa427d283a41d0beda3d91b3fa34baddfa27ac785a229ba4ea12f994a9fd4c7af9f9b7a879f3850c29ed99b119e8bbc609c2e53fe9b704eb1
  | 4, 7 => 0xf5b1436df3abb3c6f36a9b78f34082daf32726edf2d1b8c0f2608bfcf039e0a1ef3ffe90ef18e373ebd134f7eb2f4d27eb035508eace7399ea8afbc2ea5b7529e9a28542e7edbe8de78ff593e6f2dfdae5adba14e1846ecfe1269fdbe056ade9df8413dedf27da6fdf19be24dca148badc4c9157dbaa3ae4db5684f4d8a6b330d7730ff2d71450a6d6d89a86d69e7e80d5ba1dd2d58f0cc1d5784e8cd56797efd4a8a892d1962978d171193fd1547c65d0e3775bd03993a4cfb384a5cf7f0f2ecaa94545c8df41dac62671f1c5329355c51bd845c4312458c2d550c7c28a4beec1fb6241c1b1867ec10d4a0cc0a82ca1c06c60b8c025f50abf6c5c31bf5595e3
  | 4, 8 => 0xffbd77bafc8ec5e0fb5c1b04f986adcdf9583cfbf84676e5f713045af6f25da1
  | 5, 0 => 0xfb50d6c0f9aed230f45ee530f0260ba0ec04c210e60351e0e4df5c20de500e90d8a90a80d32ab200ca3887b0c3a6d980bf82df10bf385510be0cb7e0bc0e94a0ba204d10b8605ac0b2525dd0ad862650ab45f690a46b3ea0a4483960a3568b709a459de098afdee0983503608fb3bec08edb31d088bcf9a0886f90b085ae5b107c8b79807bbe70507b6459b06d6500606476028063d90f3063d11310616080f0614b4c505bb7c080578cbf905498668053ff4f80522524404e4ed2a04d42be304ac3d3b04a2d7fd0423914a03bfc3b603a9936d03082f1a02f3a28f0267331a025c58e902138e3801c4ec6901813e6c014c9d95014403f8012e2d7d011cc0a8
  | 5, 1 => 0x1e03d84a1d328c031d3265f71d2ec58c1d2aefa21cf8107f1cbc75591c5820521c3c86fe1bb98d3e1b89ea7f1b8897351b7a35661b484fc71b18baf21b0163da1af548061ae93e771a29c5071a01f1a219bbb47919a4346f1990d0cf193f88ae19308bb119271c95184770d218051cb017e8197217b6d166175103ce16f72a9e16dcf092165a058a160007ba15d73bad1562be8d15272c7e14a6c7e714449e0314446f531418e5cc13db7c2113c9118b13b54dd813b3fa8e139a5c801370828d134d2d1512855f1d12840bd312705e30124ea32512031ee711a8f25e1197943210e49e0810b842c810a0714e10437aee103973621008635b100328210fdd5e30
  | 5, 2 => 0x276193dc27175ea52710782426dc7e012696647f264c32ec2634bed526221f2b2619da2826135beb25c9986325c6938e25a792d62597bf6d258029722559da3d253c66e624e8c20424cf671e24c8022e24a8ed88247ff969245500c624363f942405051623f4854e23af297d236fc31c2356531b2348de192328b4a9231d872d23135609230ab1c32304ddb822f5500822c21af622bf99d82298535c2292bad322176aeb21c1570b21b3e2132157b6532155808b213d6557210612532044421420336c5a200fbcca2004ce7c1fa0388e1f9a6b001f9594711f895b731f6fd0b21f686bc21f293b8d1eebe3c91eb1259e1e6a7c451e4435ad1e43c5491e30a0e4
  | 5, 3 => 0x37c7fd58373dd31836eb402736cc990836bb4fab36105b8f353afde2351b869934fb1ac634a4953c33d1f8c2338667e632f9db8c32dd972732db0901329a2e74327020ef32229bb4321a6be13216427631f3e6a931a6b73e318ba9bb30b0c52330a570a8305ba9d82fa638652f215cb52ef0e0822ed5a54f2ed003712dec53182dd47dd02dbd81942d9376182cbad5752cb6ac0a2c94503d2c700e902c4720d22babc9582b97b40b2b7f2bb32b6976ac2b49df182b0729422afc136c2adfbfde2ab256e42a94899d2a69d11d2a528e452a4ea43f2a23c6d82a0f166e29ef61a129de22a229d1f2fc2967aa10295a5ffe294713af293dc2df2874e76427770157
  | 5, 4 => 0x4b85bdd74b72876e4acc5cc94abb888f4ab779ef4a54494b4a3a958949a4db4d48c8d99e4897c0bc482b01644828bf6347fa179c47f4546a47e10c91476d2bdf475fe10b470fa89c46fb76cb4621ecb545f95edd45e81fde45c5583745b7d9a04586913d457f9204456cc65d44be3f4244ad43274493abc4444c7f7e43f8c02443a3b50543721d8f436621c6435d924b4350466f43382a5042a684664294bdfe416ce032413af6e7410b721a40c25649402ed2f140086c0d3fd7f2e13f6362333f0e1c763eece9123d8a7e9e3c475be73c19ba063c14189c3bb4c5123adb84f93a6e0ec139d8baf139665497390d231e38da78c0386d54d83826bc4137cbabe2
  | 5, 5 => 0x5ab6accd5aad5e215a7ef0db5a712eec59fd238559d95b8e59d545ee595b88235917977558f63d2058c7dfd4589f12d5589667f85870f53357d83c8e57b5cf8f57976b865771a4cb572bcf6d56d86e0756d1d93056677010560e64d5554dc7b5550300d05479c5225459ced953f97ddf538480245372ed92527be1a752695732522a7a0952120e5f51d5bfc151cc390151b8fef25178d79b5138d5535107d9a450ee6c9e50e554435060f4c85027bbbb4fd137024fc447754fa531e04fa36a644f9065224f768df34f5f36db4f31ef074eb9ebe64e05b8b04dbf2d3d4d813c214d4827ef4d0f90e14cc49ba24cc1a5744c4a3b4b4bfabfc04bf779254bbbd577
  | 5, 6 => 0x6d02442a6ce07d566cb7d3236c4e553d6c3b42716c0a2aaf6c03354c6b27b03e6b1922ac6ab6fe5869f6412f69df6c37692bc4b5680a7d1b67f89c7167ccfd7e679ad76666dbac05666ae8ab661cadf066055be365c765096569f75a656932c56561471c65545332654f7ca3650ce12f64c734ac6466d9ff644edc41644bf31663e37d6963bb01ff6317c96b6306cd5062eb5cfd62cd8fcc62b7c6d562b445da623e14e261fc3ff661aa5c9f6158631e60efde4a60d437a760c3122b60a8933c5fd0c5585f7513ee5f64fc435e8a125a5e3a8dba5e1c458f5dfea9415d8763325d54af6e5d3881fb5d37d2fa5bc416a15bafac8c5b70b55b5b6dfb415ac7e746
  | 5, 7 => 0x83fcb65682d0972782a86fc2826c4dce824206e481d2e59e80fb9e5b802e7e3f800a37cf7f3fc3417f2cada57f293a7f7f0df4ad7e38aec77e02ae4e7d4d7d3f7d0cb7627d04d68f7caa79ba7c91d5277bf4df697b58db327b4dce377af7154a7acb46db7aaef2d57aacc2817a9da7a279c9a4137994ea88797d4f80786e8c73781af7af77a54023772169fd75c3628175a2832175652e78754d2c1574a058887498212a747bbe3e73fae0cf73b8e53c73b709c7733123ed71e32bbd71c1d391708746aa7063cc157042ecb5702d51cb70298b54700dc3d36fe351b66fbf783f6eebea786eeab9456e72b92d6e47bb3a6e3e40936df6cc346dc4c34d6d35d7ac
  | 5, 8 => 0x94e1d36294d3178594b85f8994a929b294a7636e94a6102493d367fe93ce0f0a9365d2e2932930899289336f92409b34923ff9d791e8b781918a2a2d9179596a91715b7690c93ba88fd5894c8f9417fa8f73fa238f2055418f147fce8f0796838ed869188e6e789e8db95b248d4a0feb8d299d038cff25338ce0636b8cc9c3478c74355e8c526aea8c4df43f8b79f1ac8ae3d62f8aac4fad8aaa0a5d8a65208b8a34818e89a8001789123ae98903d14a884f74768846172f8808062e88052baa87ea797f87e8168187a9dac7879f248c879a00de87854ede871d049a86ee5dd386a7cf09863392c28622e39685da71138515a6e08479bfc78471262a846d8b19
  | 5, 9 => 0xa871af07a80438cfa7d46140a7c89b13a7ad1b9ba77b35fca7025b26a6f5d577a6a4d0caa6617b9ea63c4668a63505baa5f03c71a55fab04a5448d1da52a0f5aa4a611cda44d108da36cccb9a34ac786a341e515a33fb4c1a33099e2a2d8d292a299715ca26effaea2549f35a227dcc8a227a6f3a222964ea1bbe277a16fdad1a101e532a06023bca00f0acda00014989fc3f79c9f8542849e887e6b9de24ea99de01e559dd2f8d59ce29a989cc8465c9ca7b42c9c5c4c0b9c244b169bc61f929a6461309a34f06a9a1563479a0569d19a01a35a99eaf05599c5d6cd999831e59955cb2c9941f36698736269979035fa977dab8596b3896295aafa4c94f86ad3
  | 5, 10 => 0xc40d0870c39a0a4ec34266a1c2526fd2c1f91cf1c13fdba3c1069110c0ccab5ac0a82ca1c09d8530c06c9630c006a295bfb7ce64bf467ba2befd0353bee60abfbe14cb7cbdc33359bce686c1bc998685bc665a3ebc079af2bb91c8ccbb489635bb23c6b7ba7ffa56ba6b98d8b95c2de8b925e4fcb8ec97d4b8c7be6fb8639cedb7eb7bbbb7ac56c9b786f055b727ae10b57d2bfbb5271f1cb4a6cef1b40ce3ecb3fc977cb24db5ceb24cc05db24a49d8b18cc072b15103f8b1429b9fb12a8bc5b0c9d09daead4d80ae877c75add28c26adac7c1aad692a90ad644d53ad34ee19acdacc68ac4d589fac49a583ac30056fab08ac77aad4f938aaa42389a8a5ac96
  | 5, 11 => 0xed49652fed3ae09eec744041ebfc069aebd02188eb7cf594eb25bea3e9d2cde3e98ab0f1e904a1f2e78ff593e68f0615e63bdc4fe61d5f28e5797901e4fac21be4b0c206e292339de2491804e2305f27e019e295de94ccb2ddf04b0bdd8241a5dd39c131dcc3e38edcbf5f7bdc064ea6dbf72daadae9e425d9e348add89efe12d85de5c4d76bebf2d73e284dd6440ce0d517f27bd5131579d4c2f7afd43348dcd3b8cabad0e5bdefd0229773cff69f54cf7e460ecf636143cf4ebf75ce4e8185ce37b446cd9fc667cc833fdfcb961005caeea0b7c930cc18c91e41a3c8f9a0bac8a1fd0dc87869adc84d508bc69f3fc1c56ea528c549f835c527271bc429c98d
  | 5, 12 => 0xfe9c69bffd2f9ab0fc68ee9efc4bbcfafbea74eafad58c1cfaa7e163fa15d985f9fe3df3f8b589b3f843a555f5b1436df59daea4f509d70ff4c801eef4290245f3ef1e10f3db7925f355f347f3482be6f34082daf1f284f3f051ad01f02e1090f0222668f019097fef9266eaeec96bd9ee64385eede8957a
  | 6, 0 => 0x24076732240505162395a0e321ac02fe219a6f6820a80f5e2092ca611f67255c1f65d2121ea56eaa1c3ad8fc1c311d641bc5544f1bad76361a20a81e19c45e54199a058918b614d517423760170db62d16d7f0e015ba0beb15862d3b154ef4241366f6d2134e83c412c7c81c12948b9b1227ae8811ae1fc110f79ade0fef5db80fb6f6d10f0260ba0e310d2b0e2ff8a70de7915f0d6831b00c6a4ba30c57b0b70be91c260bbb60490b2302c00a625f7c0a21e8d2097343b5093102920921c386091720e5090c8210070ab53706e7db2b06b4a157068985ba0657c9850620e99a04c3773b0456010303b10fe60323eb3002ba013b029e0a34008aabbc0062450f
  | 6, 1 => 0x46fc9e734677704445c12bdd4581d40544fce6a544dace2544c40fa443e5a6ea42ab7d4b429830fc422b1d463fa0a86d3f6af7753f6479383ecca5da3e7591563e20846b3dffed743de9876c3de31ac03d5622633d45a29b3ccb86da3c64ef173c55fb053b5aba5c3aa69dd83a9ef4f83a63e2f43a4112013983e33f396d0f6e378eeb79370558ab35fb23f0358da44b34996d14344e5289330cd1c632f551bc32e1ee1c3107eeb3308138b12ffd2de82fab22d72f5125072f4793972f3f7f6f2eb3dbda2df7e5342d1c09af2ce79eb62b543c342a9d977c2a72dc5029dfe903295980a828f5374f2788084a272849dc2683c86d253f1e2e24bd8a782418405d
  | 6, 2 => 0x6da414f96d6dc0656cd59d716b7b97566acdbb5f6a367190696d0a136969470569647076691564c2675f981a670f24d1641c84cb6216d57f620001ae614571b760d1f257604c94185fa23d215fa00ccd5f90f1ee5f5742815edd3ff35ebcee5f5dd032dd5dc1e8d85d0e41fb5cf4d2525cb73f135b725beb5af908cd5a4076615a1c0919592b2ba858f87f215862526c58550ce056fd873c557a90f65557695053de03915366037951be7225511efd4450fd74fb503c5d74501b7105501afa8a4faa48a44ee98b7b4dd2106e4d507cb84d3053484d0b67864c9a59724c2eb4744c2c264e4bbcd9454b4503f64a3a6491495a244b490e0b8c48727a0247979cfd
  | 6, 3 => 0xa2b67da5a24e5fb0a0eb1e2ba01711039dbea8669d56e739997712ac995d763a96f5447696e8f65a961dd611949eeb8494177c4093fddfce92e607d592cc13e39257979f91a276059195ae0a8f976dd58f147fce8ca065e78a37d76989d863f789809145895ee12089405ad9883e11d288352f618832ff0d8823e42e8715e09a8557603884868f7a8403303c82d598f582d368a17f2b7c807ebb14a77ea399d07c8380467c70f5d17c3005ce7b15429579cbe61478c15956777c7dbb74bf188e73fae0cf7361c2ea734caeea7344154d730a829272cd56d172aca570721ce74f7218fd2171677faa70298b546e9b4a636e74fb2e6e6252366e541e1d6daaec26
  | 6, 4 => 0xfc4496c0fbea74eaf83f52e5f6f66933f68ade7ef61500dbf280084cf196d2c7ee6432c6ecbc01e4e63fe7e1e6374e44e5c2d51de13f0746e0633eb1df9b2bafdd36efa1db4a3a3eda90f8f0d91c4c91d88f1b14d83b7632d76bebf2d637a40ed3bcb625d35782aad2dbdfc6d2ad4b35d2a3c54dd0fd7416d0c36bd4cdf7ec3ecd4983b4cc833fdfc723a973c6ba47ddc59e75ecc5700b44c1f0687ac1a61b66c0ea77f6bffd4df6bfb298ebbf8fd7bebc90d20ebc5f363ebb78fa15b960281ab8ac1506b32afe92b29310b3b1857134b0895a51ae815e66ac86a2daac192ca2aa1a58f5a9415935a745ba1ea61ae094a5a38837a4b69174a3fb27aaa3f04d9f
  | 6, 5 => 0xfeca964efd9ee951
  | 7, 0 => 0xe292339ddd329d31bc5f363eb23cce00a6e3b2c6a1841c5a9d544d899374a8b28c1e741e89a9dbc07e50c0867a230fa478f12a1a771306256ecbae43638b81de4638bc0343cbfcf33d562263104786800f0260ba0bb58c45
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2084019260200058c9200c04004002464980800d502880302ca9000919280400054d0028c0800000000000080080414c930100022680146040003884008c1000a81820518100054048c930000288608146020010012324c00006a10a4018080095048c5301000000008020a0000000000000004818003182000503000a3040000c841826020042480314c040000100031018005502880301002a062814602000000a100814002a01c6018200084038c030400028071086099520012325006320b1924020080012100c9300
  | 1 => 0x2c629006020005412324c0800240220718200095048c1301001000918a60400038c0210c10006810003180800111200e304000aa091826000004484038c1000689004298080114018c1300001086490060400540c9008c04000000000003800d402880302002280518260200018c9200c0400400246498100108300c53040002a0919260200058c9100c0000052086098000108008c5300001a001014604000000a100818000018042902800840440e304002280119260200500c5028c00004020864981000d021002304
  | 2 => 0x6490040200000c91008000040212629810000a0440e3040000c070046080000080214804000001c0510100000424c5200000000010a20a00000d121480400001084010100000410c92010000005004402000008420080400000000000280000010c92000000000100210000008031480800002004290000000420c520100000091824020000000000028000008007100000003240a20100000000142060000040028800006a0142018000000048c9200001006890a602000280c018c1000a8182031800014032406301
  | 3 => 0x4001c4020000100314800006490003180800000300a204000000000c21000000c9200808000018801100800003200620200000841824020000080038808000018a40100000000080e204000004201c40800000c420481400001086090100000120c02040000009192402000000e008804000018a011000000003880202000000000820a000008400881000051800318200000100c9200000246018a60800000480088100000180421020000000080103002000518a6000000048038810000000c0110000104300c9304
  | 4 => 0x480824020005412314c10000000c01100800003100a201000006298040800540c9018c10000000001081800002148020100000051004040000104304800000010064900800c003884304000008418a400000000a3048000000000000018000e300063040000062004404000000a100800000001842102000002000a201000000119240200001002148040000188401008008403802304002906080c60400324c0018c100000192031000000034481201000006000c408004100e204c10000000c60900800001000a205
  | 5 => 0xc20600000803148040000000000030000031080202000000301c40800000c5008804002a824649820000001880201000000500c4020034006008c10000000000001000000440e20400000011084000000011028804000010003101000003100a2020000005192402000000e3008100040212629808000003802200000000000420a0002806008c1000a019203182000003040a2020000080192402000010032480800001a00110200000018c1200000004218040800000001004180000120011008000020006201
  | 6 => 0xc0881c6080000012314800000002460900000003400a2020000001014402004100a304c0000002086090080000400852020000007108408000008510082c00001900310080080048c530100000031804080000108314808000018005102000003248420100080648146000042100314c10000a81c421820000034441201000006281440200000d10288080000000010840000031480202000006480440200000c101880000000180310200108038c5304000004801c40800000c52008040000188409010000041081200
  | 7 => 0x10820400000123148040000108011008000003880201000008298240200000000000240000000020830000e02806304000000518240200000c0214810000019001100000c9200063020000024182408000000202880000a418a0118200000210c9202002a06280460800000c900880000000146290100000424c1200001808299260800000000000100000180071020000034441200000000001021000000c90188040000004629010000002880201000000000420c00018d0204c100000202649010000032040200
  | 8 => 0x182200000000001840400000002608200000008c52010000000100204000000002840400000000108080000000c110200000001022000000085008810000000042080000000000a1000000000018208000000e02881000000000308000000000801000000042182408000000021440000000000000400000300c52040000000014204000000e00881000000006488080000000c5100000000718a40800000d02048100000024649010000034441204000000001c20200000853008100000000648800000031402204
  | 9 => 0xc20a00000000084080000000648810000001881204000000001c204000000a00880800002006490200000018c1204000000018a20400000001044040000000200800000002841204000000518a4020000000008400000018203101000000440a202000000918a408000000e104810000000042880800000004010b0000084182400000001220481000000002088000000000c0104000000118a400000000e01881000000006408080000000c110100000001002020000000314404000018205100800002000a202
  | 10 => 0x4208000000001840800000004288100000324022040000068082408000009110481000000004088280000414c9204000008418a4080000000018410000019201101000000000a10400000821924080000000320400000001c649020000001802204000008498a40200000000384100000000408808000002806202000000710a40800000d1204808000000062882000003240a20000000841824040000101314800000001403102000000000000b000000019020400000c90188100000180649020000001802202
  | 11 => 0x1044100000000420820000000081104000000010a208000000020440800000006488200000000c1104000000710240800000c90188080000000070800000002802200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x10040200
  | 3, 0 => 0x1007c3c1d0e06c34190c04824170b054281309044200f07034180b050241007030140803
  | 3, 1 => 0x1000054350f0d06632188c05e0e170005a12070b0562a148a04e26128904612110103221
  | 3, 2 => 0x450011086420b104803f1f0f4563c0f0ec74031c8e06e36
  | 4, 0 => 0x3017cbc5d2e16cb45a2c960ae5629924aa540794ca4512813c1c4e26930964a249208e46
  | 4, 1 => 0x10144da6c3503cbe5f32118d651079a840690794450683393ccc5f32990a40f0718cc461
  | 4, 2 => 0x4220c1c82409a1007f3f1f4f8703d9e8f2783b838ec75291cce873391c4c07037928486e
  | 4, 3 => 0x350c92a9449a49221934a411e73272310a8e3a9a0f48d46090d28b39a29127e4421d0c85
  | 4, 4 => 0x3f2ad544b54aa0f4a732a994aa451a84f4a242285409f4b2789a9d4e145369a4ca612e96
  | 4, 5 => 0x2f8c4c2b32207564b139a50d08e51aad129618ac08ca746a60ca8928a355e4c572b41eac
  | 4, 6 => 0x6113582bc2c17c9cc03209146bf2faf97a4c4aaf0a2315dae926245cae14eb75b2d4d0b4
  | 4, 7 => 0x379c1901d65b2992c86383d2cc627314b4695c110120e621a89ca307ae14ec31017c4a51
  | 4, 8 => 0x418ace64e62b08240e4d92d448318945a4d158b418e0e679812c7e22288dece66a3862cc
  | 4, 9 => 0x6d364b40f6c195ae7732b34e6614b1441e483bb58eed564351846547220e69169a296496
  | 4, 10 => 0x689dcbee1279a8245f20169c00f2d179be5e6f03d2aa02fb74eecd2317db8772436d4e0f
  | 4, 11 => 0x2f398aee528b90a42c71a21c0c046389bc465a225225f0783c625f122941e5f470b0d044
  | 4, 12 => 0x16179d8c666a0ca2b23fa216aeb3f2add4c807a0dbae95d865d0cd46b08f48941b9ca2e0
  | 4, 13 => 0x67a58d07a2f138d0c52f2519a191003c1e735903d1aa7341e8bcf077a9c1e6d77221da96
  | 4, 14 => 0x4435df6247d1441eb2743e5d0b23b97d28b27c251eef67abd04ce0509a1e6f22f285e24e
  | 4, 15 => 0x703c92517b9a0324f3529cbe2066b1dfa0f7e03ce6a75397d4e6a261101e194a080deb5
  | 4, 16 => 0x7bdd64b27f250d08c
  | 5, 0 => 0x87c3a100e07434d50c688c4a30b85425a308838c5bb0682c12070181406004b6b978a2ff
  | 5, 1 => 0xcc054cea8c45e2d088ac30caea6ec50a29980922265184449a31148c35681985c422064
  | 5, 2 => 0x2fc3237228645c9d1b7546a42fe762917d208fc263d1d8699622d707472371a749ea1919
  | 5, 3 => 0x75145d524071461a5e2fb5dd8a45448e111f28ca650198146e47279349648bd8448d68d7
  | 5, 4 => 0x3b94646195ac36190a2f1aa5a0e9611e2b132bc624cbd95cae512388ca8a31b8ec4c940f
  | 5, 5 => 0x9a144cb080c94666ea91ba5560e8448e3f1a994ca47110703e625141a82612f5ecb92451
  | 5, 6 => 0x32c8832655a190cb1f28c24ee5118c221f1f63c0a561986a44d53785c066d105f4d4ca5e
  | 5, 7 => 0x735d7c518fc8e2d03734fe113e9eac6053c994eccab43247d7d238cc3d25029d4e63338
  | 5, 8 => 0x41c25d34598c9a8865a3cdd991a2451a7b0828c6a8b448c4621f43a1946845175504a340
  | 5, 9 => 0x2fc057a31a59aa892928c9a940fa49956b08a4132471a96c2dd451254d57b2384c52353d
  | 5, 10 => 0x2f83e2eeaa7c8d6b358c97c1d4e55c8289239f4629a19a24e488eaa65161b3d8fc797a91
  | 5, 11 => 0x87194a2d70c9aa0328774d646b1a13aa6ab486a89d5239f4d60465919aa361991946290a
  | 5, 12 => 0x80a0e47095e945a508074e21051a883a231e6ba0e30b49f45162a18427e6a51a80660451
  | 5, 13 => 0xcaca490b48cd602659243dae199147e129149246340e0746cb5432554aa50b8fa38a309
  | 5, 14 => 0x7c6e471ba2cc8cb24074dc1cbf85c90a32332c6e8ab40c944a251929a81f3228c46290f
  | 5, 15 => 0x86d56646a8d3aa8b197524603358d86649543546e64b5a82463651a9b5cca6a9aa0e6552
  | 5, 16 => 0x2f48d07509a944bf1928cd5c744921466483488656a193d48968838cd36260fab35e6b1b
  | 5, 17 => 0x28c7e465184c7a148e5ad41af019ac1969199320ca2518fc7e5b3599238bc916bc2a6b23
  | 5, 18 => 0x91c39070128cd6b0d732c067a838f83a351928ad14a51849469c51abc4e0335351aa3518
  | 5, 19 => 0xa3d4ab6bd07c8e571a80c8eb509acc066a31a0a8a120f6b9966b4ba45427c838483c1d19
  | 5, 20 => 0x9348ccaa72646dd3504194647098d186350f9954228e9ae93d1d5c91a0c32d7925066b26
  | 5, 21 => 0x28cd5060f91ba592ea992941d37af1a9af25774d4cb23853a9693207d04a283914f4a335
  | 5, 22 => 0xb09a8a2519ecb1af5f87ca54ab48535ca35b4703e9cd7264caa13541a3a4935b057eb726
  | 5, 23 => 0x5a2d6116335586485184b5daf028d584cb0a2883a52d732d354b6274c8e9b0107c8e9a51
  | 5, 24 => 0x232ea8143dd5096bcb168a587a0daf299a83ca2ea52cd4a20e41c90a30b8d03daf35
  | 6, 0 => 0x88ba81d545aca202b5b2d5033540c94692b59bcca0366afd9432ea5aad6c851858661b54
  | 6, 1 => 0xafc8ea891075909549aa48c1d4eb459d6b140cd26cb28aed9ea964a246a50190cca24564
  | 6, 2 => 0x9f1441d090cd52ceb50c864320ea4ad6bf32754dca328b48381d329ed525124a4d9dd518
  | 6, 3 => 0x70c6d31828ca29d6728c881d280cd3abf110c8381c19ab4781cbd0c83a8919874a29d5f
  | 6, 4 => 0xcd9e7d1b0cad6500eaf946ca0e070663528b253aceea0742ebf5e755a923288a422cf0e
  | 6, 5 => 0x80ca03309288669c0e0742ebeb50753abf69918669d28af946d00eafc6ca356a748c3328
  | 6, 6 => 0xb403a514e9446c33280757ed1188d83a9cea0703a9d1f5aca2034e0c838320e85da032b5
  | 6, 7 => 0x75a27a515a83a3f69b4066c8b58fda6ac0e8a47ed00e5a9441d69949457a51a74a01c51
  | 6, 8 => 0xb4d3a9d0dab03ad30828cf8320eb4d7ead5675450a20ea75a6300eab420a2190cda6134e
  | 6, 9 => 0x73aa6b28750666b28a25929d01073a81d4eb20669c510703a6b6928ba81d5607066beea
  | 6, 10 => 0x2d335
  | 7, 0 => 0x1c0e073a9d4ea753a9d4ea75065d4b5753a9d40e0cba9d419
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 2 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 3 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 4 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 5 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 6 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 7 => checkCutEntry dom_56 roots_56 3 s ws hint
  | 8 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 9 => checkCutEntry dom_18 roots_18 1 s ws hint
  | 10 => checkCutEntry dom_50 roots_50 3 s ws hint
  | 11 => checkCutEntry dom_49 roots_49 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 13 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 13 0 = true)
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 73 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 73 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 139 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 139 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 80 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

def isoMv_61 : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_61 : Lower dom_61 roots_61 goal_61 8 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

def isoMv_62 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_62 : Lower dom_62 roots_62 goal_62 9 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 10), (3, 11), (6, 14), (7, 15), (8, 10), (9, 11), (12, 14), (13, 15), (16, 17), (19, 27), (20, 21), (20, 52), (23, 31), (25, 27), (26, 27), (29, 31), (30, 31), (30, 62), (32, 36), (33, 37), (33, 49), (38, 46), (39, 47), (42, 46), (43, 47), (43, 59), (44, 46), (45, 47), (48, 49), (48, 52), (51, 59), (54, 62), (55, 63), (57, 59), (58, 59), (58, 62), (60, 62), (61, 63)]
def r1sG : List Nat := [2, 3, 6, 7, 8, 9, 12, 13, 16, 19, 20, 20, 23, 25, 26, 29, 30, 30, 32, 33, 33, 38, 39, 42, 43, 43, 44, 45, 48, 48, 51, 54, 55, 57, 58, 58, 60, 61]
def r2sG : List Nat := [10, 11, 14, 15, 10, 11, 14, 15, 17, 27, 21, 52, 31, 27, 27, 31, 31, 62, 36, 37, 49, 46, 47, 46, 47, 59, 46, 47, 49, 52, 59, 62, 63, 59, 59, 62, 62, 63]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [33115122967562, 60710286594321, 47464608703498, 33115222380810]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 1
  | 6 => 16
  | 7 => 28
  | 8 => 22
  | 9 => 7
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xda8d5e8
  | 6, 0 => 0xabf2ec2c8874d7d5855998d2711a5d086daed77761d91fd64923519e3a777460280fc4af22649c5e1d31115a1d11b6e41b663ed10efd143c0d28939206071a81
  | 7, 0 => 0xf075c0e7b5e1844ea33be3049de8fb80965c9589910a122a8a7a9db88277192471c312f1676ecbc258ab8d1050c083ea4b59e9114a058ddf49ffafd248eaf000448e9c833c0964e839f7320a348c5788303247ff2535577123b0b5071de93ccb197293191082e40b0cfdf231061ec7a9
  | 8, 0 => 0xfffdfc59db70c79ad2c7c583ad7136f2ac94d8bea8065c70a0b2e0ed8d29a2818969c35555da71804ac49abd43cfd0223d41059b3bcc4b8e3a9cdd1a34bd92e3315f0dca28a5bcb41d3ebfa8196939d209d69a7101c0cf2f
  | 9, 0 => 0xeab44034bc1d1430b749d50ab03b1c5f5a4cd62f5a0813573ef2c930
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0ccccccccccccccffaaaaaaaaaaaaaaaaffffffff00000000ffff0000ffff0000f0f0f0f0f0f0ffffcc00cc00cc00cc00aaaaaaaaaaaaffff
  | 0, 1 => 0xff00ff00ff00ccaaaaaaffaaaaaaff33333333333333330000ffff0000ffff00000000ffffffffcccccccccccccccc00ff00ff00ff00ffff00ff00ff00ff00
  | 0, 2 => 0xf0f0f0f0f0f0f0ffaaaabbbbaaaabbbbffff0000ffff003300000000ffffccccffffffffffff0000000000000000ffff00ff00ff00cc00cc00000000ffffffcc
  | 0, 3 => 0xffff000000000000ffffffffcccccccc000000ff000000ff00000000000000ffffffffffffccffcc0000000033333333ffffffffffffccccaaaaaabbaaaaaabb
  | 0, 4 => 0xff00ff00cc00cc00ffffff00000000000000000000330033ccccccccccccffffcccccccccccccc00f0f0f0f0f0fff0ffffffffcc00000000ffffff00ffffff00
  | 0, 5 => 0xffffccccffffccccffffffffffffff000000000000ff00ffffffffffff00ff00ffccffccffccffccffffffffffffffccff00ff00ff00cc00ffff0000ffcc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40c20405
  | 6, 0, 0 => 0x103207298610321728561031ca58960040c7040511520728560c728525464c40c20456103081152610728544c60c81ca150610320228061031ca14f60c81ca38b61c534930b61031ca00961032071856
  | 7, 0, 0 => 0x10320728595c40c81e4285710320228549d31032078c570040c888a15a180320728571031ca14949c001f1c534957841ca14931c000704530b510320714d75c40c81ca15c76c420728531c420728531a76440c728525c01032022856
  | 7, 0, 1 => 0x4c40c704549eb20728530b7a840c81ca15c01031c115264c40c714d25d9103a4728570041c5349318020714d30b66c4a081ca15c01271ca14c64c40c808a15c098320714d6
  | 8, 0, 0 => 0x41c114c5b931032072858b04bc32072858644bc320728580000007c704540001031c534964c40eb20728580000c81c534b602e103207285700020728530b6004ac81ca14c70200c81ca14b76ec10320728580040c81ca16d701310320714d702c10320714d7
  | 8, 0, 1 => 0x4c40c81ca15280007eb207285601b10320728570040c81ca15270004c40c7045600001f20714d5
  | 9, 0, 0 => 0x40eb20728574c40c81ca15c010320714d6004207285318001f20728550001031c11544bc32072857
  | 10, 0, 0 => 0x1032072856
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 52
  | 9 => 46
  | 10 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6318e7330dc3e3520f8d2d62caabffffc0000ffc00ffc0318c639cff300e0d000234b58b2ff
  | 0, 1 => 0x7c1f07c3e34b7cb2afc8f072b7c000ffc00ff00000ffffcdc3e3520f07c1f07c3fe0f83e0f0
  | 0, 2 => 0xc6318e733e34f5cb2faffc00ffc0000003ff0ffffffffc000000000ff07c1f0483c00003ffff
  | 0, 3 => 0xffc0000003fffff520f0001f0003c00000000fffffffcbfc00000adf0fffffffc3e34b5cb2aa
  | 0, 4 => 0xf83e0d0003fff8000000000003400dc3e352ff370f8d480318c639fcfffff800003fff83fff0
  | 0, 5 => 0xffcf8ffc3fffffffff00000007c3ffffffe0f0ff3f8fcbffffffffffff83e0f8003ff003f200
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe6b7be7333fcfe3f2ff9d6d67deabffffe0800ffc84ffc039adef9cffff3f8fcbfe75b59f7ff
  | 0, 1 => 0xc070340275b5df7aa00c070340000dec00ff000007dffffcfe3f2ff00c0703403fcfe3f2ff
  | 0, 2 => 0xe6b7be733275b5df7aaffc84ffc0000001f7fffffffffc000000000ff00c070200000001f7ff
  | 0, 3 => 0xffc8482003ffffffaff0000300000000000000ffffffebfc000000500fffffffffe75b5df7aa
  | 0, 4 => 0xff3f8fcbffffff208000000001403fcfe3f2ffff3f8fcbff9adef9dccffffc82003ffff3ffff
  | 0, 5 => 0xffffcffffffffffffff0000001403ffffffaffff3f8fcbfffffffffffff3f8fcbffff213fa00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 57
  | 6 => 229
  | 7 => 481
  | 8 => 240
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe655d4e0fe73591
  | 5, 0 => 0xef7adb88cb583ba9ad5a96cd9caf73929c6ab0ba864118f880074c3b7b1902bb79315f3b78ec9c63767fe955762ad54f76162038715b6efd6d28f7446c0b826e6273faf861d6e46e616ee05f60f729955e269c055bc570b85a4cd62f5a08135758cc0c4f578fd9f353c81dba501e38254d96b35b4494d55041214af44019a5c13d4159cd3d30352b3d02c2463bb545b83ac49b6439dfd90432d6c5fc2df839d12d7a86d42b33fbc628f10eb91f6f71031f57c3db1f296e9912dc60ec0fe735910f66f33b0f034c2d0ef15f980ded98c00dce3e4a0bde035f07636ea703894423033e411c
  | 6, 0 => 0x20c3fe2c1f6f71031ecc5c8e1e8b879f1e51fc2d1df965a31de8a87b1d7d44981d78015c1c7927f51c5d637d1c07a01a1bd23bb61b8bba8b1a8b687719583faf15af3446146d3c6d1352314e1340d5381328f37e12eff2801294b24111219f0210e50c5d0f84f8b50f43b9250ea5c4310e6101590e454dd50dff82120d69a5870d12f01f0c7b3b9f0b4eacba09fd5d8b09ea57a709c66a41094e06fa09134cc808f12b640893335608265c8d080455a607522af606fa181906912098067eff1d05dce0d005a800220557bae705250efe041a0a4803a4bb7c02f3025802ed76e00242b36f0207ae47018e002300faa89900f8abef00e3cfa400ccee94006244bc
  | 6, 1 => 0x4a1479b149f537ca49e4dfe44968147647e68fbe45ef58054535866e43cfd02243aebfc643885d6e429df009425f016e4256b7444168d31d4115074140fa4e5f3f7e6b503f43c51c3e242ad43d02c2463c307b343c1670773bd1eaa53bd1ad9f3bcc4b8e3af4b34d3ae13f3f3ac215453abc37383a7d526d39d0f87b39a77766354b23e9351d0b2f3513d77f3506611134bd92e332fc7e7c32df778132ba57c831bf7a592faf50962f3232f72f28a87a2ee1095b2eb1aa0b2c8129762c398bce2bedc5d12b81699d2b14a1a82b01238d2ab3b97028638cdd267509d9264e9b8b25f551be2582335c252ba235250ca35b2369c365226b720421e6011521dc168d
  | 6, 2 => 0x87191cef860824c785c1d1bf85b310c1834ed9828243c5a381c6999080e3aa6f80ced6487dfbe9957d1f1d3f7912eac1782415f176ae568176376e6d7452eaad71fc366a715f1fe0715b6efd70f71bd1707f65076faebae76f700aa16c0b826e6b4dac2a69cf090669904ec969163f9a67b3db4465f4f59964dc5874647c85a76350592c6341b5bf630a56c26263af0a623ad77f61e2cd9c60fac0da5f331e5b5ded11355ddf45dd5d1eeecd5a876e6d5a0baac5595285b6580349c1578fd9f35532c42f5490e5da5230d9b050b794a05051d1fa4fde0d8b4fdc1e444fd3c4de4fa1e1334dc8a91d4d35b9f34ca79e034c31858c4c11abda4b306e564a7dc7e3
  | 6, 3 => 0xf1506d2fe76c150ae132484ddfeb2275deef5b40dae0771bd50e2f67d0437e02c3844ce9bdffccb3bce2d23fbcba1884ba39020eb8a6c9fdb7dc4f80aea8cc9cac94d8beab7d951da8cda3b5a8065c70a65948dca0ca1f21a0b2e0ed9d13f618980023d095c9546a93f86a6a93b3a7929250cd5e8fdf8f478f8f87ad8ea582e68c73f4aa8aa13e2d8a1e043e8a16b9ce87384ba4
  | 7, 0 => 0xb5d18c30b45d6cd0b2d75cb0b1e92010b0d46330ae4e73e0a5db90d0a5a9dcf0a3643350a25c1380a200d4a09e0fe6009bdbd2909a70464098a34cd097f425509521c57093150ae090b0c4908c73dae08c04d1d089ef0bf0886da09087ecfc3083591010816162108028ac807df30ec07b8fe0d078c515207793dee07404a5a073325e006f680ab06d1977a06a471e50672c3e80620bd3c0618503a06178e6d05ee8e6e05b2eac5059b8dba0500dd7704fa6d9d04f3a60804e90f2c04d181470485a0c004715e160462e135044904a90394ffe2034aa84a0331cac6032cfbd302d823c30230346701dfe0b301be086c01766d81016bde7f00252651000c4031
  | 7, 1 => 0x193d07bf1935b49819324a89191d8142191c8807190eaf2f19051c8118917f941883ea0118828941187b1584182077a4181b6ec817e17fa417919cb6176707ad1747ce401742439f173f109416e4f06916c4ecbb1682538b15cc3d4a15c0800a14fbddd21429475b13eb846f137dad4c135b2fff13413a99133bd65512eff28012b09446122391de1182c6e91179981a112ec5f510e50c5d10b37918108dfb001039159510338af40fcf05c80fcc143d0fb89c5c0f5e8c8c0f4449ac0f07ff480ef2837c0e61175a0e5684bd0e41de8b0e31ed450e0f50970dfb470e0dd10bb00dc46a8a0db684360d5e83790cd48c5c0ccde82c0c991db30c3025590bd00f4f
  | 7, 2 => 0x2a3349942a2da8412a26561829c7eca7297400f8294ce4fd292a4ddb28f74cfd28e07b21289b7f93289b6973288b1e252870857726eb1c2526d836022608ac4425c7b42e257d279f24c4815c23efb985233925e022b12ef02278eb6c21dc168d21d6d2582161cccc213b82992118d8ca21090dae20b6d82820a9da7420a75a5120814bc41fcd7c401f9138c41f864a2f1f7a48501f5fa51d1f296e991ec8714f1e85d81f1e51fc2d1e3c98db1e15d2121df5c4f81dc7c5df1d64beba1d1a31a91d15552c1d0d8e921cc963cd1cb356241ca1fc5c1c4e86941c4adf0d1c47a89d1c1582c51c0377111b77905d1ac82b531a690afc1a0a201f19dd7b8f194ea5b3
  | 7, 3 => 0x3c05e1c63b1437703a695910395f96ae38f7929f38a1e97d386b48a13837a200378a23b6368f69023622fc1e360fa01236084de935db239335d968a535b9acd63564cd083532e67c3522acf034c730bd34b3dda734aaf62634824e4b34245379338b1457337098c032f5b1f632caf5f432c69f3432b9e32c329dd2933289ba433274e0bb326b5b43320a7eeb31f3ad76316e3c8731174f4230f1220030341d6c2ff39f242fa0d4092f8869d82f56ff032f04aef82e1f778a2e11824d2dfd8d012dd5e4112db8ca292d0b08af2d05800a2c60eef42c321ed52c2921d62c281a092c20cee52bd49bf52ba9181b2b5964802b14a1a82b08aee72af160712ac1bcd9
  | 7, 4 => 0x58f9f4ac585ac21e57df346656f51c3656dc01615638135155e3586254617bf95431b23f5365275d5359b3fb531098e051e1ba9750af841c508bb8e3508168075047705c502eaa454fb213c74f6674a34e162c9e4d49206f4bf51ad84b9c124d4b5a26174b2460544aee95694947c66d4934c1b14879a9734807b8db475b9b1e46da15bd4696f8e646758a0b4652360e461aff704600690545a23f7343ff470e43f8662a42bb8ad942385b3b420f252a41f6660e41bcb0024197cdb1415c140940a1669c402e8521400269673fcfecc43f82dc623ef2c9303eba6e693eb167ca3e9bd0123dcd64f03d7683a73d71fd593d10b9f73d0ae1263cb7623b3c7bdb08
  | 7, 5 => 0x71faf0d171ebea7c71b6340071946f4470bfb1a2707653cd7008d5c370022b466f2eb18f6e9e54fe6e7696f56e73d1506bf4543e6bdf2d786bc9cd266b1e547669cae70769ba931e6993e63769904ec968badc8d679a9a75668991ab6635611e6438425e63d45e74639e8896628562b1609c15fe609ba3ab603fd012602d7aff5fa1e2d95f8b3a0f5f8387e25f6459b65f1383455f0fe0325edf85f55ec0bf925e6d15f35e2b0c335e1ed2f35dfc82eb5dd89b4d5d98136b5d50dc685d41ea945cdc36d25cc01deb5c6db0b45c5b92065bb9c0fe5b7303905ab8a9c85a96d7c95a4cd62f5a3cffa55a0cf6085a0813575a060355599cb52359834612595e66b8
  | 7, 6 => 0xbc1d1430b749d50ab54c23f5b3aebd22b0ec7e09b03b1c5fafd59b76abeb2c1faab59f25a1f7dc63a1d908d0a0fcaa9ca0a92bb19e7b41be9e2dbe589d5160249c44bee19b50ca8499871cb79507779f92fb6e8991cc011591358e138f4c409e8d8425078d52e9ac8d431e908c6295d98bd6858c8b499f9089a2c12e8833f55186cc3636860eb729857ae707841ff6a48243c5a3810bfb1f80e3aa6f80074c3b7fb1a60d7fa33d1b7f18940b7dfbe9957de629e77da1670f7d1f1d3f7c6b304c7a264abb7a2269da79e743ee79e187e378ebe05e789e7b0c781b10d1774757157733040f7579e848756b61907452eaad742adf0b7425546a7328641772929234
  | 7, 7 => 0xf8393a7bf396896af0ba83bfef2e9b0feab44034dfeb2275deef5b40dd9cce27dc2ceafdd73b9f91d64732f5d5220327d4380fe8d2f25bb9d28fefa3d094225ece6d11dacd43454dcbe88c28c83b65ecc76933c1c722d832c71fc81ac3844ce9c33f8a11c2b6abc8c0324461bfbd57ddbf05e6eabef99761bee9f73abd8f671cbc354bae
  | 8, 0 => 0x161ad833155b070714c25be714a2396e147be17a147387c81444561114352eb4140ddc3213ec0a3313b478a2133606d912b5374512653cad11f546a6117fcfcb111d5c611106cdc71101c9f510af5719108a262d0f66f33b0ecd7e060eb2ba8a0de1f81f0db6ae630db3a33c0d7a66490cda57470cd4669f0cc838990c536fc70b203b970b15b6280b0770120a9f6c030a25ae2509efeca509e0eb4d09cecc9f09c8d28f08bba70d07852a5a07636ea7075d3abb07540f0806f680ab06940e550626d8910606fdeb05a02dba04be9b5d0499b2c10426a5410404e98e03e5727602f5fddb02c7e1c6019bcd0d011dc73700f8abef00f26ece00ccee94002f4827
  | 8, 1 => 0x387f886f386dc675380b1a5e35db23933547dfa8343759be33e83ed833ac4949339b9206335a9b0e327c9e7a3263f9b8325683a630b17a1b30a9414830797d6f3073f2ce3069bd2d2faf50962f6a8dbe2f55b7b22f21b87a2f0e85a12ec9c2c92eb1aa0b2d7c3bfb2d7a86d42c9d909e2c60dac62c519f3f2a82788c2a5066c529ac83962900b4f727ded557273fec7026f479f926c74c06260748fd2547379b23b78f4823937e852373bfe12358f6eb224f4f822205790021f40ce020c3fe2c20bd10b41d7565df1c7f660e1c1160c61ae5543519959b0d1917953718b98c20180f157b17c2485d179ba568175be9b2172dcdb716ed45d516c885cc167ebc1d
  | 8, 2 => 0x75cd0a45739f2b396fb5b6716e04382c6da70e656bf5ec266be3cd786afb3f026999900369904ec9690b8184679e3ab86722ad006716b47367108e5264ede0156438425e62a89ff76271ccbe61b3740a608a602b6013f4555dece3b658bcfd2358652e3d57f3a3ab55fdc57d555e780a53fb90b353ebb6ee5365275d52b235145169512f51529dc4509f8ca34fdd6dec4e6fe5354e240b844cfebf194c11abda4b0d46544a5c96ae49c137dd490e14d747e5621746cd9c50455fb1d04541e84844aae8624433319841cd32dd41a234a64192ba5d414c634940b9cff83eca17bc3ea8c8ac3d99f5103d88f5423bb15d483b8c25f93b6b92a33a4a87f93889bf72
  | 8, 3 => 0xefab95d4ef2e9b0fece046c1e6c3db03e37b8882e27a972be2182b15db2c04c2ccd2dfb6b4b384f3b165c8d8b150ef50b084e60eb0316723acd99b96ac584a90a90f5829a38b2ce1a0bdc9859c86972a9c4dfd449a8d182a9a7af97c98e639c897a2ad8895f2f05491cc0115909436918f8f87ad8d8425078d452c7b8c6295d987a34c4386bb3f8186bb2776868acfaf864118f8861b4d8584f39d0284aeda2a83b31a7d813e6f728047ed1480032a3c7b7c8fb07985c0977673e45e76374ac7
  | 9, 0 => 0xc43bc065c0a94172b313685395c9546a9437159c8f8b65ae69904ec962a89ff75df820a759e4d2204e31041e448b58423e51fe3b3d02c2463ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d0566de44
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1b20b212606000000e2108100000000000000000000000003050320b18a8040002812038c0c002a81c011803741a52505402000aa071006000025412304c00000000000001760d504881401ea2120700c8059c018d5425008000d1a24218100059058d1303000b20b1a26021d06915325004004002c8698080194324123032e83468900802000690d028c040000100071001741a35501401000002881c400004500a304c00000902a0718280012058c9301ec192090048025d0694940500400400a20718020059058d1401
  | 1 => 0x148a982602002100e048c080068014031810018835505302002a00518a604005100e424c08000021060900000000000e100000040901c602004140e028c080000210629020000004806205000000b1a24040006416324c08000001c0910180150028c1301000000720a40a000010c0188140000000050838001a4348030100000090124000006416324c0c002a8246498000099058d1305420320b21a804000000a008800004202c689811741a34402401000140101c600000000e2008003a0d21a42201000840440e304
  | 2 => 0x1080901c604000000000001800a401c809808001a52505302000000501c4000000000000020000002c6090080059058d1302000320b21a6060061149344c08000000c071020001a3550530200318a4a0a6040000002028800000502c60980800004200e203000004081c400000010c02880c000001409101800d00180a302000006800c40a0000012324800000002c86902800c10480a30100034688146040004816304c04000002405101800004240e2030021805004602000004c028810000521a011808000000006107
  | 3 => 0x42000054006324c08000302407182800000540e20300310a0a1a6020052012304c0400000242490200000059092030000407024602000000803880000a401c82981000000440e200000000b21a4060053006424c08000020064900000000000a104000004a82440a0002812018c08000029884901800000000000100000a81924060006949314c08000501c091810000000000005000008a992406000014c414814000001c051000018c51509302002a001192602002000e048c04000c82c62981000000540e205
  | 4 => 0x68902400000014943480c0000004071000000a03806304000000b212404000000232480000000140710180159214d1302000320b21a6040000011038810000502c80980800005110d205000000001c20800028d1018c08000002407102800004100e20500000000000080064149304c040000014031020000a03806302000b20b212602005300a404c0400a601482981000000480e20300000070044000035412204c040000190091018014003909301001000901c6020002812008c040000014629020000a03802301
  | 5 => 0x7014402000000a3148080000000848818000043480201000000710040200000120388040000000030828000003881201000000b20a4040000141324804000000c6490100000524c1201000006800c404000000031441000000244210100000038852020000009100402000000000002800001aa849010000000080100000000101440200000d121080800000148090080000058c9202000000001c2060000000434414000010286100800000380a203000008a9824020043002028c0400000148690180000424c1200
  | 6 => 0x6880c404000000020440000000000508000000214d12020000009004402000000e02880800000140110080000000c5105000008a992402000001201880800002928290100000000c1100000000720a40400000000184100000218401008000005909201000008681440200000d54148080000218051008000003806202000000021a206000000e21080800000246290280000008c92010000000024206000001202880800000000908280000000851040000062a124040000085340808000001c091010000002905202
  | 7 => 0x1220000000120388080000000420820000000000009000000918a4040000012214808000001c4290200000454c52020000000218206000000e42480800000008608280000000c9100000000301440400000120288040000024649008000034084202000000001c20a000000012441000001a205101000000380a204000000001420c0000016434804000000005081800000390920100000a498a4040000000324410000021a0510180000525012010000007004402000000a018808000001c8090080000000c9103
  | 8 => 0x1002020000000048404000000080880800000010910100000000122020000000204404000000064881000000000e101000000b18a40a00000814348040000000000038000043402201000000b192402000000e20480000000006888180000454c92020000000190212000010c00880400000008288280000048c120100000a29a24040000000018420000002440900800003400a20200000a49a2404000000a304804000002c8090080000048c920200000249a04040000141424804000001c09100800000000a109
  | 9 => 0x82881000000008410200000001a0204000000002840800000000708100000000d11050000000192202000000004840800000006888100000000c510200000000042020000000214408000000060880800000000a101000000000c2040000000434404000000084881000000010c101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x200
  | 5, 0 => 0xd0002a170c8602e170b0542813008442411008401e0e06830160a048200e06028100602
  | 5, 1 => 0x2c05884562a088942e291409c162612890460011084401f0f074381b
  | 6, 0 => 0x180248c45220b0864220844803d1f8f87a3c1d8e872381b8d86a34170cc6431180bc5c2d
  | 6, 1 => 0x2e83cb8382d968b22c2c15cac5513150a6111d148a2312813c9c2c26930964a248e89047
  | 6, 2 => 0x38138c26f1b9b8862a36874126d359b0d66a349a0ce6632898c83f0498cc46130088be5e
  | 6, 3 => 0x4a083c0741204a68018988c0333f8c4fc7d3e1ecf4152e9e444783b9d8ea74039cce471
  | 6, 4 => 0x7a38583e36a3486434622c0e431f2291288438b8e4221f219067f03a14d884161410622
  | 6, 5 => 0x1325cba0f4e02472334da0c9c9a4ca609c5e078e022974b255282649a48d80948a411e3c
  | 6, 6 => 0x7a0ce6a02725d046837139109e39a0086883ba0d043e0aa7d3c2c1f0cc449d03a185c32
  | 6, 7 => 0x1c1108944a1
  | 7, 0 => 0x49aed745a5cae16ea55b2d568b3592c55cb0578e15cad5617956aa54aa14ea647a9548a3
  | 7, 1 => 0x65325905a63ab88a15631c070c54dac42aba53abc5cc45fb0d54c260b017ea55f2f43abc
  | 7, 2 => 0x59b757ecd63b1db8db6d369b2d85d35dacd56a23da6d268ab588d067af50ece66a9198cb
  | 7, 3 => 0x65a9dd2c548969d0d973b99cada19b918ee37138954e16b305c0c06e9c176ca69335bede
  | 7, 4 => 0x5eaf1e8d16eaa978f36d375e0b56abbd9ef2653c5e0e977b2ddce3768e18aaa613b1d6ea
  | 7, 5 => 0x7cb314ea032be1eeaa0a871c6e76cbd976156037cd0e37a8bdba5e53afdae8d62a3dd45a
  | 7, 6 => 0x7ba9558387f3f5f8db639fdec686bbec38de4432df4ea63b2d78a56b179a4f45334d5ae0
  | 7, 7 => 0x62afd4edd76bd606d966c097cdf65bc948ca343c962c580bf56ee280375fecc5cb403af7
  | 7, 8 => 0x53b5158cb6139136c084b2d970878b1d8ea5542da0ee0539643b06563355ed582b3d7f04
  | 7, 9 => 0x362ce1ce78623cd8a460438ff0153b21767f7e28d70a75a37a1aa71c072187358c2e14ce
  | 7, 10 => 0x7bbe968ba621a20d0f583d15ea853ac1bcc761aa578ac752f174e18723cfebb0e8e1581c
  | 7, 11 => 0x89b0578f768b15c4bc892f5b2be5dad1965a6cc45826c6db605cb071a6a12ef83c403aaf
  | 7, 12 => 0x2cbdc38f4562bc66aa5a3d54e1e7a299ef147a1a1ecbd790e1faf768ba5a25e653282aea
  | 7, 13 => 0x8a36e2ea66f2ea2ccb8aabdd4bc5db6470ac7d0703c1d66075787f5d235ea1c4429584e9
  | 7, 14 => 0x130e156b82732e1e1d5e39612f757af110de74bdd54f7533a5dcbd6f389cebb36455e0dd
  | 7, 15 => 0xf7
  | 8, 0 => 0x5ec35e921903523eac360723d1e8ea9d588f0e3d43b1c0e46e34a636074d11947c61a41c
  | 8, 1 => 0xec69731f9507646ae8f1b24acb94ca24e6893496431a2f492331c91ba5de158ec89a81d
  | 8, 2 => 0x93474d91c934a63e6895c96301c9707246689247e5d2496cb2531e948563b2b0e49a4518
  | 8, 3 => 0x9487038c590311c1238e494d01c971a0d13198c843a1c912ca411f36312612d904be4f29
  | 8, 4 => 0x8ecba34688f8763ca7954c0392134492352d9523c391d0ec99c11e8f97a57220e4691e8f
  | 8, 5 => 0x3429e3cfc8f4883b22929b03b2393c98ff253fc9e570d8ec62352a92b2c3b268ebf1ef2b
  | 8, 6 => 0x47bf6446865c69bd266f0743b1e94a4e561c47c81b01c98472411f96c8a411f8c0763b2b
  | 8, 7 => 0xe3a5f9220e47a441c9847deef7914603a8f
  | 9, 0 => 0xd81c47854d86c36070d815361b0d815361b0d86c0e9a03a1c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 4 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 5 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 6 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 7 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 8 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 9 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 10 => checkCutEntry dom_25 roots_25 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
private theorem z6 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 28 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 28 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 22 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 22 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 7 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (14425803871096065075 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_126082__k11_aux

theorem PEqualNP.Outside.V_meta_126082__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14425803871096065075 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14425803871096065075 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126082__k11_aux.upper, PEqualNP.Outside.V_meta_126082__k11_aux.lower⟩
